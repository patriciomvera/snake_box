import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 139104060407996) (lf 548869) (lf 548869)) (node (lf 8560118005452542083208) (lf 12482723857) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530236715075) (lf 14832804045)) (node (node (lf 5570256915) (lf 3293473) (lf 5570256915) (lf 5570256915)) (node (lf 62125695672361) (lf 131953475846196) (lf 62125695672361) (lf 62125695672361)) (lf 8560262142083443769540) (lf 1603340847750594596)) (node (node (lf 50029859659795) (lf 3375433) (lf 50029859659795) (lf 50029859659795)) (node (lf 136902151184553) (lf 136354743648356) (lf 136902151184553) (lf 136902151184553)) (lf 114912858317001) (lf 9150666052578913616040)) (node (node (lf 10805829785) (lf 3391859) (lf 10805829785) (lf 10805829785)) (lf 7084401006900703232156) (lf 999917878962077846) (lf 140203773452463))) (node (node (node (lf 110512261243017) (lf 3293443) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 1916945) (lf 1417261) (lf 1417261)) (lf 125358554284229) (lf 17114587355)) (node (node (lf 117108525703317) (lf 3162411) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855301943827497320592) (lf 109964048269376) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128657491853515) (lf 1062977070777794724)) (node (node (lf 2214830101) (lf 3490133) (lf 2214830101) (lf 2214830101)) (node (lf 105016045559979) (lf 17047683192) (lf 105016045559979) (lf 105016045559979)) (lf 6107619411) (lf 68727060930637)) (node (node (lf 1017911383730471076) (lf 3391869) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 106115691405471) (lf 119311307448473) (lf 1657386792527724592))) (node (node (node (lf 1679517) (lf 3244301) (lf 1679517) (lf 1679517)) (node (lf 15906250925) (lf 117657945423896) (lf 15906250925) (lf 15906250925)) (lf 127008023060679) (lf 14967087313)) (node (node (lf 84023517438318590189256710) (lf 3408183) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538661720085) (lf 15705112648) (lf 33538661720085) (lf 33538661720085)) (lf 15906513101) (lf 131407143526599)) (node (node (lf 14832607389) (lf 3244383) (lf 14832607389) (lf 14832607389)) (lf 68723839311931) (lf 12544200348022960848916) (lf 132507057823949)) (node (node (lf 125905692598437) (lf 14630469637) (lf 125905692598437) (lf 125905692598437)) (lf 1441187619047702576) (lf 122610379350171) (lf 1085497268139327664))) (node (node (node (lf 1695919) (lf 3277077) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 125355600674856) (lf 11879702699) (lf 11879702699)) (lf 1477224663142137864) (lf 6913040483)) (node (node (lf 101715631349911) (lf 3408193) (lf 101715631349911) (lf 101715631349911)) (node (lf 4228276263) (lf 126458199326806) (lf 4228276263) (lf 4228276263)) (lf 14027448523) (lf 128108608430249)) (node (node (lf 14966595743) (lf 3506535) (lf 14966595743) (lf 14966595743)) (lf 106115557187765) (lf 990910679573102740) (lf 1648378493358686254)) (node (node (lf 26940786663461) (lf 14227767303) (lf 26940786663461) (lf 26940786663461)) (lf 869299194305118368) (lf 51133398294557) (lf 16712007896)))) (node (node (node (node (lf 172037) (lf 17114710238) (lf 172037) (lf 172037)) (node (lf 163830319906859) (lf 13422362641) (lf 163830319906859) (lf 163830319906859)) (lf 55530505183301) (lf 16980353181)) (node (node (lf 46730922074131) (lf 3309861) (lf 46730922074131) (lf 46730922074131)) (node (lf 91882494649641645491191824) (lf 105565599039546) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8560262142083443769480) (lf 128108474425541)) (node (node (lf 10404368998033204142098) (lf 3490121) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1116998273120764072) (lf 131956831289446) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 132505178595529) (lf 130307900137643)) (node (node (lf 12953329821) (lf 3539315) (lf 12953329821) (lf 12953329821)) (lf 9298010295745849426076) (lf 136903762043093) (lf 9372026984762365821102))) (node (node (node (lf 237585) (lf 3449251) (lf 237585) (lf 237585)) (node (lf 3288703013) (lf 16643981329) (lf 3288703013) (lf 3288703013)) (lf 47833655337027) (lf 14967038111)) (node (node (lf 116558702772373) (lf 3309867) (lf 116558702772373) (lf 116558702772373)) (node (lf 3959857203) (lf 125357211287616) (lf 3959857203) (lf 3959857203)) (lf 5436448837) (lf 56631493189671)) (node (node (lf 6241361941) (lf 3424599) (lf 6241361941) (lf 6241361941)) (lf 105015911276715) (lf 6107586579) (lf 13429734148748914294828)) (node (node (lf 55528894308389) (lf 3506557) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866543) (lf 16711884953) (lf 132507192074449))) (node (node (node (lf 385041) (lf 3162383) (lf 385041) (lf 385041)) (node (lf 8707709976289488486564) (lf 15704719384) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 126458200129735) (lf 14966988961)) (node (node (lf 14362591383) (lf 3522871) (lf 14362591383) (lf 14362591383)) (node (lf 11363464594523139899412) (lf 17047289928) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8707854109071898132676) (lf 1044962122311188646)) (node (node (lf 2214846487) (lf 3514795) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 119311307530389) (lf 139104127590605)) (node (node (lf 1368103) (lf 16107044869) (lf 1368103) (lf 1368103)) (lf 1441187618913386528) (lf 122610245066955) (lf 203416228479026))) (node (node (node (lf 270353) (lf 3424537) (lf 270353) (lf 270353)) (node (lf 11745452199) (lf 136350717116456) (lf 11745452199) (lf 11745452199)) (lf 110514274869385) (lf 15504023779)) (node (node (lf 119309428007061) (lf 3547567) (lf 119309428007061) (lf 119309428007061)) (node (lf 170428463464486) (lf 138552827412566) (lf 170428463464486) (lf 170428463464486)) (lf 13893198023) (lf 136904835899593)) (node (node (lf 12819095703) (lf 3342701) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 52232641372183) (lf 132507192090799)) (node (node (lf 1333091880732508168) (lf 15435874311) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 4765294659) (lf 68725718556701) (lf 136904768684216)))) (node (node (node (node (lf 188423) (lf 140203706269886) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 14362001425) (lf 12550774955) (lf 12550774955)) (lf 97926681079912863791333380) (lf 1826911)) (node (node (lf 29139004497941) (lf 3309863) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849705) (lf 119859250413626) (lf 132503030849705) (lf 132503030849705)) (lf 50033081278531) (lf 130307766132901)) (node (node (lf 120409073901723) (lf 3178833) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 16108044400) (lf 1531963) (lf 1531963)) (lf 16174948557) (lf 1071986469458690218)) (node (node (lf 1400997) (lf 3424633) (lf 1400997) (lf 1400997)) (lf 35738356244527) (lf 14564384921) (lf 62129856946257))) (node (node (node (lf 368645) (lf 3383707) (lf 368645) (lf 368645)) (node (lf 7315234853) (lf 2080785) (lf 7315234853) (lf 7315234853)) (lf 56630687899719) (lf 140202699612375)) (node (node (lf 1677910035) (lf 3309873) (lf 1677910035) (lf 1677910035)) (node (lf 3959840787) (lf 136352327729216) (lf 3959840787) (lf 3959840787)) (lf 7315497029) (lf 1612345298024710182)) (node (node (lf 10537361557) (lf 3359067) (lf 10537361557) (lf 10537361557)) (lf 855787295844221082) (lf 119861130461395) (lf 132507057873101)) (node (node (lf 10773348927599370608644) (lf 10200743941) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1144019871287689374) (lf 52233044189259) (lf 132507057856689))) (node (node (node (lf 647199) (lf 3293455) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 17046896664) (lf 4228259887) (lf 4228259887)) (lf 40136939708425) (lf 14564335777)) (node (node (lf 18143619768329) (lf 3522875) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916265447589) (lf 126458065109076) (lf 103916265447589) (lf 103916265447589)) (lf 6376005711) (lf 136904835916005)) (node (node (lf 4228112411) (lf 3391845) (lf 4228112411) (lf 4228112411)) (lf 68723839311925) (lf 121510599237829) (lf 8855504637150434525356)) (node (node (lf 6912598055) (lf 139271) (lf 6912598055) (lf 6912598055)) (lf 106115691389105) (lf 999920078253867210) (lf 15168323762))) (node (node (node (lf 1319057) (lf 3195163) (lf 1319057) (lf 1319057)) (node (lf 16040452263) (lf 105565196386356) (lf 16040452263) (lf 16040452263)) (lf 128107668906183) (lf 1892579)) (node (node (lf 7969822190145161576596) (lf 3178821) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1396149972701069334) (lf 15705260122) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 16040714439) (lf 136905372803241)) (node (node (lf 1318945) (lf 3309935) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 1540282755446259734) (lf 140203907735759)) (node (node (lf 101716705222821) (lf 16912449543) (lf 101716705222821) (lf 101716705222821)) (lf 5033746499) (lf 14832853197) (lf 208915598770236)))) (node (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772016811) (lf 15301640209) (lf 15772016811) (lf 15772016811)) (lf 125908377215173) (lf 1576312102422429726)) (node (node (lf 83417800140907063963435012) (lf 3424553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607917) (lf 131953878499386) (lf 132504104607917) (lf 132504104607917)) (lf 129207314784459) (lf 1062977070778040484)) (node (node (lf 2214830107) (lf 3375445) (lf 2214830107) (lf 2214830107)) (node (lf 11584834534455804051482) (lf 136355548954736) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5839167571) (lf 1941613)) (node (node (lf 1466535) (lf 3539321) (lf 1466535) (lf 1466535)) (lf 4228341807) (lf 14564368585) (lf 1657386792662171696))) (node (node (node (lf 1286289) (lf 3293449) (lf 1286289) (lf 1286289)) (node (lf 12684992683) (lf 102264782405656) (lf 12684992683) (lf 12684992683)) (lf 98530627489893313900199942) (lf 140202699579599)) (node (node (lf 5838675991) (lf 3473717) (lf 5838675991) (lf 5838675991)) (node (lf 1482805) (lf 117661166649416) (lf 1482805) (lf 1482805)) (lf 14832738507) (lf 128108608643271)) (node (node (lf 12684894365) (lf 3277149) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 51132995510293) (lf 130307900350637)) (node (node (lf 12148121765) (lf 12885426181) (lf 12148121765) (lf 12148121765)) (lf 35738356260913) (lf 12765570287955624935450) (lf 1085498367919587504))) (node (node (node (lf 1433745) (lf 3522835) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 109962437656616) (lf 7449468971) (lf 7449468971)) (lf 12101424440460528091144) (lf 122060556337312)) (node (node (lf 1261025489527685128) (lf 3211583) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 846777897163571348) (lf 138552693194836) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449731147) (lf 132506789404873)) (node (node (lf 6375858207) (lf 3359079) (lf 6375858207) (lf 6375858207)) (lf 68723570810909) (lf 8117540287063797563540) (lf 1957999)) (node (node (lf 127005338443943) (lf 12080021511) (lf 127005338443943) (lf 127005338443943)) (lf 106115557171361) (lf 999919527894007962) (lf 3080313))) (node (node (node (lf 1812111379) (lf 3178785) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622121) (lf 119858847760436) (lf 35737416622121) (lf 35737416622121)) (lf 128107668906181) (lf 59930162520101)) (node (node (lf 1269787) (lf 3162439) (lf 1269787) (lf 1269787)) (node (lf 101716973658265) (lf 17047437402) (lf 101716973658265) (lf 101716973658265)) (lf 62127843434569) (lf 9150666052579048063144)) (node (node (lf 10625612834976808796176) (lf 3441009) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 139101174472877) (lf 999917878962176198) (lf 131407411994799)) (node (node (lf 128105521225897) (lf 11274616849) (lf 128105521225897) (lf 128105521225897)) (lf 6644392003) (lf 139103053766869) (lf 139104127525053))))) (node (node (node (node (node (lf 548883) (lf 139104060407996) (lf 548883) (lf 548883)) (node (lf 8560118009301034123400) (lf 12483436602) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530505150531) (lf 16980353237)) (node (node (lf 82814444134824463330082835) (lf 3178789) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62126769446957) (lf 136351522422836) (lf 62126769446957) (lf 62126769446957)) (lf 7969930299079227113608) (lf 1603336999258325028)) (node (node (lf 50031738740763) (lf 3408201) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184537) (lf 138553766936676) (lf 136902151184537) (lf 136902151184537)) (lf 14027448525) (lf 131407546245323)) (node (node (lf 12953329823) (lf 3424627) (lf 12953329823) (lf 12953329823)) (lf 9298023808194401697964) (lf 999917328870719638) (lf 9372026984762366017742))) (node (node (node (lf 92369178460297) (lf 3326211) (lf 92369178460297) (lf 92369178460297)) (node (lf 3288703019) (lf 1917073) (lf 3288703019) (lf 3288703019)) (lf 125358554316997) (lf 14967070879)) (node (node (lf 117110136316053) (lf 3195179) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855301943827497287824) (lf 116561118134336) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1679437) (lf 1892455)) (node (node (lf 4093911069) (lf 3539285) (lf 4093911069) (lf 4093911069)) (node (lf 105016045559963) (lf 17047715964) (lf 105016045559963) (lf 105016045559963)) (lf 5839151171) (lf 68727060930605)) (node (node (lf 1351717) (lf 3416479) (lf 1351717) (lf 1351717)) (lf 140200686117051) (lf 136903762026649) (lf 132507192107241))) (node (node (node (lf 1679533) (lf 3260685) (lf 1679533) (lf 1679533)) (node (lf 12684992677) (lf 119856968712216) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 14967087265)) (node (node (lf 118208171548823) (lf 3424567) (lf 118208171548823) (lf 118208171548823)) (node (lf 1387141674136125476) (lf 131954818023496) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 14832738501) (lf 131407143297191)) (node (node (lf 8117414157133615939732) (lf 3277151) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504365) (lf 1531274456545656852) (lf 132507057823917)) (node (node (lf 125906229469349) (lf 15301640197) (lf 125906229469349) (lf 125906229469349)) (lf 1441187619047702560) (lf 121510733439179) (lf 811091))) (node (node (node (lf 113261375897744) (lf 3162391) (lf 113261375897744) (lf 113261375897744)) (node (lf 11879702695) (lf 126455112319016) (lf 11879702695) (lf 11879702695)) (lf 114912455614661) (lf 6778806339)) (node (node (lf 88520954912905) (lf 3440961) (lf 88520954912905) (lf 88520954912905)) (node (lf 3422871575) (lf 15705227350) (lf 3422871575) (lf 3422871575)) (lf 14027448519) (lf 136905372803301)) (node (node (lf 10671579287) (lf 3539303) (lf 10671579287) (lf 10671579287)) (lf 106115557187757) (lf 1761367) (lf 132507192090855)) (node (node (lf 22542605918217) (lf 14362001415) (lf 22542605918217) (lf 22542605918217)) (lf 869299194305052832) (lf 68725718605901) (lf 16712007864)))) (node (node (node (node (lf 303109) (lf 17114710206) (lf 303109) (lf 303109)) (node (lf 11745468587) (lf 13422960712) (lf 11745468587) (lf 11745468587)) (lf 55531042054213) (lf 139103053717709)) (node (node (lf 29139004465171) (lf 3162407) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318524526761) (lf 109963645616186) (lf 97318524526761) (lf 97318524526761)) (lf 8560262142083443753096) (lf 128108474425509)) (node (node (lf 102815008792731) (lf 3539273) (lf 102815008792731) (lf 102815008792731)) (node (lf 1116998273120764056) (lf 136354877866086) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 16174948559) (lf 131407411962059)) (node (node (lf 12953329817) (lf 3252619) (lf 12953329817) (lf 12953329817)) (lf 9298023808193998979228) (lf 119311441764505) (lf 9372026984762097385646))) (node (node (node (lf 368657) (lf 3482023) (lf 368657) (lf 368657)) (node (lf 4094042157) (lf 16644186232) (lf 4094042157) (lf 4094042157)) (lf 56629748359235) (lf 17114587343)) (node (node (lf 116560313385109) (lf 3178801) (lf 116560313385109) (lf 116560313385109)) (node (lf 3557187603) (lf 126456722931776) (lf 3557187603) (lf 3557187603)) (lf 6241787981) (lf 61029808136231)) (node (node (lf 6241624093) (lf 3473751) (lf 6241624093) (lf 6241624093)) (lf 105015911276699) (lf 14430150867) (lf 13429788191944442740780)) (node (node (lf 55528894341157) (lf 3539325) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866527) (lf 136903761928345) (lf 132507192074417))) (node (node (node (lf 647185) (lf 3211535) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 131951596797976) (lf 1433647) (lf 1433647)) (lf 126458200178887) (lf 14832836817)) (node (node (lf 1253401) (lf 3359035) (lf 1253401) (lf 1253401)) (node (lf 1387141674136010772) (lf 117661971955796) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 1695823) (lf 1071984270166769830)) (node (node (lf 4228128799) (lf 3228003) (lf 4228128799) (lf 4228128799)) (lf 68723570860061) (lf 121510330785989) (lf 139104127590573)) (node (node (lf 3154452519) (lf 16643981317) (lf 3154452519) (lf 3154452519)) (lf 106115691421881) (lf 122610245066907) (lf 1859795))) (node (node (node (lf 401425) (lf 3490073) (lf 401425) (lf 401425)) (node (lf 12819226795) (lf 138549740404776) (lf 12819226795) (lf 12819226795)) (lf 119311039013063) (lf 15772459235)) (node (node (lf 101715631349897) (lf 3359043) (lf 101715631349897) (lf 101715631349897)) (node (lf 170428463464470) (lf 17047404630) (lf 170428463464470) (lf 170428463464470)) (lf 14966972619) (lf 136904835899561)) (node (node (lf 14966579351) (lf 3162479) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 1540282755446358086) (lf 140203907735783)) (node (node (lf 1333091880732491784) (lf 1916935) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 5033730115) (lf 12839352759550854397980) (lf 2072701)))) (node (node (node (node (lf 319495) (lf 3162371) (lf 319495) (lf 319495)) (node (lf 15772000427) (lf 14362484822) (lf 15772000427) (lf 15772000427)) (lf 97926681115943859833552900) (lf 52232909938767)) (node (node (lf 46731190542357) (lf 3326247) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607919) (lf 125356808634426) (lf 132504104607919) (lf 132504104607919)) (lf 1486230763086635074) (lf 128108474179749)) (node (node (lf 102265185861787) (lf 3211601) (lf 102265185861787) (lf 102265185861787)) (node (lf 34638710399003) (lf 16644915320) (lf 34638710399003) (lf 34638710399003)) (lf 16174948553) (lf 1071986469458493610)) (node (node (lf 1466533) (lf 3449251) (lf 1466533) (lf 1466533)) (lf 35738356244511) (lf 136903762043081) (lf 62129856946225))) (node (node (node (lf 368669) (lf 3178761) (lf 368669) (lf 368669)) (node (lf 7315365933) (lf 2080913) (lf 7315365933) (lf 7315365933)) (lf 47834057990211) (lf 122610245099679)) (node (node (lf 47830433718291) (lf 3375413) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550840499) (lf 138551351017536) (lf 12550840499) (lf 12550840499)) (lf 7315628109) (lf 1612349146650951718)) (node (node (lf 12684861595) (lf 3391835) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 1744981) (lf 132507057873069)) (node (node (lf 11611218085) (lf 11274616837) (lf 11611218085) (lf 11611218085)) (lf 1144019871287591070) (lf 51133398278171) (lf 132507057660081))) (node (node (node (lf 647215) (lf 3326223) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 98967321215016) (lf 7449485359) (lf 7449485359)) (lf 44535120453641) (lf 122060556402896)) (node (node (lf 18143619751945) (lf 3178813) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916265447573) (lf 15705210964) (lf 103916265447573) (lf 103916265447573)) (lf 7449747535) (lf 128108608659657)) (node (node (lf 6375596059) (lf 3424613) (lf 6375596059) (lf 6375596059)) (lf 68723839311917) (lf 119311307415701) (lf 9298240007368015970476)) (node (node (lf 10847144907794660253702) (lf 1187847) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 106115691389089) (lf 999920078253867162) (lf 2039929))) (node (node (node (lf 1450129) (lf 3244315) (lf 1450129) (lf 1450129)) (node (lf 16040583343) (lf 109963242962996) (lf 16040583343) (lf 16040583343)) (lf 119310502125705) (lf 1925347)) (node (node (lf 7969822186296669536392) (lf 3195205) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288703145) (lf 131956025983066) (lf 106115288703145) (lf 106115288703145)) (lf 16040845519) (lf 132506789159081)) (node (node (lf 35736342749209) (lf 3342703) (lf 35736342749209) (lf 35736342749209)) (lf 106115557138605) (lf 12617996332616565440534) (lf 140203907735727)) (node (node (lf 101716168319113) (lf 2080775) (lf 101716168319113) (lf 101716168319113)) (lf 5570617411) (lf 16980353243) (lf 208915598639164)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3227907) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167055019) (lf 15302008932) (lf 129205167055019) (lf 129205167055019)) (lf 125908377247941) (lf 1576312102153994270)) (node (node (lf 83418980732527781374738436) (lf 3457321) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607913) (lf 136351925076026) (lf 132504104607913) (lf 132504104607913)) (lf 129207314800843) (lf 8707908163813707907236)) (node (node (lf 1946378261) (lf 3391829) (lf 1946378261) (lf 1946378261)) (node (lf 11584825526706189451290) (lf 138554572243056) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6107603027) (lf 68727060930661)) (node (node (lf 1859751) (lf 3187075) (lf 1859751) (lf 1859751)) (lf 4228341791) (lf 16711885013) (lf 13577312605488510795824))) (node (node (node (lf 1417361) (lf 3326217) (lf 1417361) (lf 1417361)) (node (lf 15906218155) (lf 105563317338136) (lf 15906218155) (lf 15906218155)) (lf 98531217785703672605851654) (lf 140202699579551)) (node (node (lf 2080563219) (lf 3506485) (lf 2080563219) (lf 2080563219)) (node (lf 33538661834789) (lf 119860189937736) (lf 33538661834789) (lf 33538661834789)) (lf 15906480331) (lf 131407277777095)) (node (node (lf 14832378013) (lf 3342685) (lf 14832378013) (lf 14832378013)) (lf 35738222026805) (lf 1531274456545771588) (lf 139104127639757)) (node (node (lf 15369347237) (lf 13422362629) (lf 15369347237) (lf 15369347237)) (lf 35738356260897) (lf 12765561280206010400794) (lf 8892402629997261095088))) (node (node (node (lf 1695889) (lf 3178773) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 116559507521576) (lf 4228243495) (lf 4228243495)) (lf 12101424440460528091144) (lf 122060287901856)) (node (node (lf 1261025489527668744) (lf 3277119) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 828761849185206420) (lf 17047388244) (lf 828761849185206420) (lf 828761849185206420)) (lf 6375989319) (lf 132506789404841)) (node (node (lf 10805829787) (lf 3408231) (lf 10805829787) (lf 10805829787)) (lf 95507501207548606221221916) (lf 990910679573217428) (lf 62129856897103)) (node (node (lf 15503581351) (lf 12482723847) (lf 15503581351) (lf 15503581351)) (lf 106115288670369) (lf 1810525) (lf 3080313))) (node (node (node (lf 3422724115) (lf 3211553) (lf 3422724115) (lf 3422724115)) (node (lf 62125695688745) (lf 125356405981236) (lf 62125695688745) (lf 62125695688745)) (lf 128106595131529) (lf 55531981545509)) (node (node (lf 32437539397651) (lf 3211591) (lf 32437539397651) (lf 32437539397651)) (node (lf 136901614280873) (lf 126459138850916) (lf 136901614280873) (lf 136901614280873)) (lf 62127843418185) (lf 8855486620552901755048)) (node (node (lf 106113677910173) (lf 3457393) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472861) (lf 8191327264458147414166) (lf 140203773485263)) (node (node (lf 6789194545579406164104) (lf 11275477032) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97322144410151951708749891) (lf 121510733455517) (lf 16980476124))))) (node (node (node (node (node (lf 1161964988953313284) (lf 139104060407996) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 8560118009301034107016) (lf 12885426193) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042021443) (lf 14832803997)) (node (node (lf 1220629) (lf 3195173) (lf 1220629) (lf 1220629)) (node (lf 62126769446953) (lf 138550545711156) (lf 62126769446953) (lf 62126769446953)) (lf 8560226109437932765320) (lf 13134568224772871192612)) (node (node (lf 50031738707987) (lf 3424585) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614182553) (lf 17047519332) (lf 136901614182553) (lf 136901614182553)) (lf 132505178595533) (lf 131407546245291)) (node (node (lf 106113677893785) (lf 3473779) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401697948) (lf 14564384981) (lf 9372026984762366017710))) (node (node (node (lf 109961364504713) (lf 3350935) (lf 109961364504713) (lf 109961364504713)) (node (lf 3020251173) (lf 16107044881) (lf 3020251173) (lf 3020251173)) (lf 1026937276964864197) (lf 14967038159)) (node (node (lf 117110136348821) (lf 3244331) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 117660629778496) (lf 1466419) (lf 1466419)) (lf 5167996997) (lf 61029808365639)) (node (node (lf 6241394717) (lf 3359063) (lf 6241394717) (lf 6241394717)) (lf 103916399648923) (lf 5839151123) (lf 68726792429645)) (node (node (lf 29140078370853) (lf 3441021) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117039) (lf 16711885001) (lf 132507192107217))) (node (node (node (lf 112161730035856) (lf 3293453) (lf 112161730035856) (lf 112161730035856)) (node (lf 15906218149) (lf 125354526933016) (lf 15906218149) (lf 15906218149)) (lf 117661570236615) (lf 14967054545)) (node (node (lf 10604445847) (lf 3473719) (lf 10604445847) (lf 10604445847)) (node (lf 1387141674136125460) (lf 136352864600136) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 15906480325) (lf 1071984270166999238)) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 121510599237843) (lf 139104396091597)) (node (node (lf 125906229502117) (lf 15435874309) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238779502624) (lf 121510733439131) (lf 811059))) (node (node (node (lf 1187857) (lf 3375385) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 15704850472) (lf 12819243183) (lf 12819243183)) (lf 119310502125765) (lf 6913024067)) (node (node (lf 101715631349909) (lf 3473729) (lf 101715631349909) (lf 101715631349909)) (node (lf 4228177943) (lf 131955757547606) (lf 4228177943) (lf 4228177943)) (lf 14966989007) (lf 132506789388489)) (node (node (lf 12819095707) (lf 3178861) (lf 12819095707) (lf 12819095707)) (lf 106115557187741) (lf 52232641470535) (lf 140203907735787)) (node (node (lf 1333091880732508196) (lf 14630469639) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 869299194036617376) (lf 68725718605853) (lf 16711876792)))) (node (node (node (node (lf 565253) (lf 17114579134) (lf 565253) (lf 565253)) (node (lf 102816082665643) (lf 14227767313) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 139103053717661)) (node (node (lf 46731190509587) (lf 3211559) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751783085) (lf 116560715481146) (lf 106114751783085) (lf 106114751783085)) (lf 1663051) (lf 130307497681093)) (node (node (lf 120407194837147) (lf 3162443) (lf 120407194837147) (lf 120407194837147)) (node (lf 1116994424494424216) (lf 138553901154406) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 14027432137) (lf 131407411765419)) (node (node (lf 7084274890716363292816) (lf 3375481) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1564735) (lf 14564384969) (lf 9372022478413690945710))) (node (node (node (lf 630801) (lf 3514795) (lf 630801) (lf 630801)) (node (lf 7315267629) (lf 16912449553) (lf 7315267629) (lf 7315267629)) (lf 47834058006599) (lf 17114587295)) (node (node (lf 116560313417877) (lf 3211569) (lf 116560313417877) (lf 116560313417877)) (node (lf 483379) (lf 15705047104) (lf 483379) (lf 483379)) (lf 7315529805) (lf 1612349146651181126)) (node (node (lf 85837127663781805736280084) (lf 3490135) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911211163) (lf 14698586323) (lf 132507057873125)) (node (node (lf 10773132750418941878276) (lf 3383707) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 864796144299262110) (lf 9150562459341049888920) (lf 132507191877809))) (node (node (node (lf 253959) (lf 3244303) (lf 253959) (lf 253959)) (node (lf 3288719403) (lf 136349643374616) (lf 3288719403) (lf 3288719403)) (lf 1646665) (lf 14832836769)) (node (node (lf 18143619768341) (lf 3391803) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973740181) (lf 119860995244116) (lf 101716973740181) (lf 101716973740181)) (lf 5436465227) (lf 1071983720075411622)) (node (node (lf 6375612447) (lf 3309923) (lf 6375612447) (lf 6375612447)) (lf 35738221977645) (lf 121510330785941) (lf 9298240007368016167116)) (node (node (lf 56628003282983) (lf 16912449541) (lf 56628003282983) (lf 56628003282983)) (lf 106115691421873) (lf 122610245001371) (lf 1859763))) (node (node (node (lf 663569) (lf 3522841) (lf 663569) (lf 663569)) (node (lf 16040452267) (lf 17047027752) (lf 16040452267) (lf 16040452267)) (lf 128107132035271) (lf 1876195)) (node (node (lf 6789122479188201341064) (lf 3457347) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 170427658059798) (lf 125358956118106) (lf 170427658059798) (lf 170427658059798)) (lf 16040714443) (lf 128108474212521)) (node (node (lf 14966841503) (lf 3211631) (lf 14966841503) (lf 14966841503)) (lf 139100906021045) (lf 1540282755446358038) (lf 132507192058063)) (node (node (lf 101716705222823) (lf 16107044871) (lf 101716705222823) (lf 101716705222823)) (lf 5570601027) (lf 12839492372788972978204) (lf 68726792364093)))) (node (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 129205167038635) (lf 14630469649) (lf 129205167038635) (lf 129205167038635)) (lf 117111747322053) (lf 52232909938719)) (node (node (lf 46732801155093) (lf 3375401) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751766697) (lf 126456320278586) (lf 106114751766697) (lf 106114751766697)) (lf 1486237360290627659) (lf 130307497435301)) (node (node (lf 119857371906203) (lf 3244369) (lf 119857371906203) (lf 119857371906203)) (node (lf 94902964506261946789871642) (lf 16913350780) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 8855378520966094717072) (lf 1062978719843958954)) (node (node (lf 1859749) (lf 3473785) (lf 1859749) (lf 1859749)) (lf 4362592303) (lf 119311441666201) (lf 62129722499121))) (node (node (node (lf 630829) (lf 3211529) (lf 630829) (lf 630829)) (node (lf 11879686315) (lf 92369177608216) (lf 11879686315) (lf 11879686315)) (lf 56630687883331) (lf 140202699612367)) (node (node (lf 2080579607) (lf 3391797) (lf 2080579607) (lf 2080579607)) (node (lf 1482931) (lf 17047224384) (lf 1482931) (lf 1482931)) (lf 14027432139) (lf 13208364209366475784230)) (node (node (lf 14832345243) (lf 3440987) (lf 14832345243) (lf 14832345243)) (lf 846779546229620890) (lf 51132995625029) (lf 139104127639781)) (node (node (lf 12148088997) (lf 12080021509) (lf 12148088997) (lf 12148088997)) (lf 1144019321196232862) (lf 12765570287955625001034) (lf 132506789224625))) (node (node (node (lf 9961593105864873607174) (lf 3391763) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3154468903) (lf 102265856147496) (lf 3154468903) (lf 3154468903)) (lf 44535120437257) (lf 999920078052524192)) (node (node (lf 1261025489527685140) (lf 3277117) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 103915996881045) (lf 131955623329876) (lf 103915996881045) (lf 103915996881045)) (lf 5302214727) (lf 128108608659625)) (node (node (lf 4228112407) (lf 3457381) (lf 4228112407) (lf 4228112407)) (lf 68723839311901) (lf 121510330671253) (lf 9298226494919463764140)) (node (node (lf 11745435815) (lf 10200743943) (lf 11745435815) (lf 11745435815)) (lf 106115691323553) (lf 999920078253801626) (lf 3080313))) (node (node (node (lf 1712273) (lf 3277083) (lf 1712273) (lf 1712273)) (node (lf 8781505959783715651750) (lf 116560312827956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311039013061) (lf 1876069)) (node (node (lf 7969822190145161576584) (lf 3227973) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115288703129) (lf 136354072559706) (lf 106115288703129) (lf 106115288703129)) (lf 8781650092566125297862) (lf 136904835670185)) (node (node (lf 35736342732825) (lf 3375473) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138589) (lf 119311441748167) (lf 140203773485287)) (node (node (lf 128105521160357) (lf 10200743953) (lf 128105521160357) (lf 128105521160357)) (lf 6644359235) (lf 14832853149) (lf 1711436585126035516)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3260675) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15772115115) (lf 15435874321) (lf 15772115115) (lf 15772115115)) (lf 116561924391109) (lf 14967070935)) (node (node (lf 83418980840616371454885892) (lf 3506473) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7084346957107568115856) (lf 138550948364346) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119860593524939) (lf 1044961022799544484)) (node (node (lf 4093878299) (lf 3424597) (lf 4093878299) (lf 4093878299)) (node (lf 11584834533905444192282) (lf 17047617648) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 5704933443) (lf 62129722662989)) (node (node (lf 1466539) (lf 3219847) (lf 1466539) (lf 1466539)) (lf 11732417495893935505438) (lf 14564368537) (lf 13577312605488510795824))) (node (node (node (lf 1679505) (lf 3178765) (lf 1679505) (lf 1679505)) (node (lf 11879686309) (lf 109961363914776) (lf 11879686309) (lf 11879686309)) (lf 118211393167559) (lf 9371950412022486253726)) (node (node (lf 5838659603) (lf 3522869) (lf 5838659603) (lf 5838659603)) (node (lf 33538661834773) (lf 125357748158536) (lf 33538661834773) (lf 33538661834773)) (lf 14027432133) (lf 131407277777063)) (node (node (lf 12684861589) (lf 3162463) (lf 12684861589) (lf 12684861589)) (lf 35738222026797) (lf 1531274456545771540) (lf 139104127639725)) (node (node (lf 15369412773) (lf 14227767301) (lf 15369412773) (lf 15369412773)) (lf 35738356162593) (lf 12765570287405265141786) (lf 1085498367919390896))) (node (node (node (lf 1433759) (lf 3195157) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 117659019165736) (lf 7449468967) (lf 7449468967)) (lf 1477220814650114056) (lf 120960776274080)) (node (node (lf 88520954929301) (lf 3350935) (lf 88520954929301) (lf 88520954929301)) (node (lf 846776247694688404) (lf 119861129461846) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449731143) (lf 136904835915977)) (node (node (lf 10805829783) (lf 3424615) (lf 10805829783) (lf 10805829783)) (lf 95509714830349899919622172) (lf 972894631594852500) (lf 62129856897071)) (node (node (lf 126455515512999) (lf 12885426183) (lf 126455515512999) (lf 126455515512999)) (lf 7121298999747529801888) (lf 51133398294605) (lf 3080313))) (node (node (node (lf 1812127763) (lf 3244321) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 126455917625396) (lf 62126769446959) (lf 62126769446959)) (lf 128107668971721) (lf 59930162274341)) (node (node (lf 50031738724379) (lf 3227975) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614280857) (lf 15705342052) (lf 136901614280857) (lf 136901614280857)) (lf 12396576851988690042896) (lf 9150634525732254580904)) (node (node (lf 10805829789) (lf 3482023) (lf 10805829789) (lf 10805829789)) (lf 139100905971885) (lf 999917878962176150) (lf 140203773485231)) (node (node (lf 8560118009301034123428) (lf 12080021521) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 139103053766861) (lf 16980476092))))) (node (node (node (node (node (lf 73733) (lf 140203773386943) (lf 73733) (lf 73733)) (node (lf 1400875) (lf 12886089792) (lf 1400875) (lf 1400875)) (lf 46734412161093) (lf 16980353229)) (node (node (lf 29138736029715) (lf 3227941) (lf 29138736029715) (lf 29138736029715)) (node (lf 91880723694654925561987088) (lf 17047126068) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262138234951729288) (lf 1603340847750348836)) (node (node (lf 10404224882845128286226) (lf 3457353) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 864792845361676440) (lf 15705358438) (lf 864792845361676440) (lf 864792845361676440)) (lf 14027448521) (lf 130307900334283)) (node (node (lf 10805813401) (lf 3506547) (lf 10805813401) (lf 10805813401)) (lf 9298023808194401632412) (lf 119311441764553) (lf 8855513644349823500462))) (node (node (node (lf 109962438246537) (lf 3416479) (lf 109962438246537) (lf 109962438246537)) (node (lf 7315234859) (lf 16107315312) (lf 7315234859) (lf 7315234859)) (lf 1630279) (lf 17114587351)) (node (node (lf 98966516727957) (lf 3260715) (lf 98966516727957) (lf 98966516727957)) (node (lf 434227) (lf 119859653066816) (lf 434227) (lf 434227)) (lf 7315497035) (lf 61029808365607)) (node (node (lf 4093878293) (lf 3408215) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 6107586627) (lf 68726792429613)) (node (node (lf 55528357437477) (lf 3473789) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117023) (lf 14564270233) (lf 132507192107185))) (node (node (node (lf 253969) (lf 3326221) (lf 253969) (lf 253969)) (node (lf 15906349229) (lf 126454038577176) (lf 15906349229) (lf 15906349229)) (lf 126457663258823) (lf 14967054497)) (node (node (lf 14362542231) (lf 3506487) (lf 14362542231) (lf 14362542231)) (node (lf 1387137825643986964) (lf 138551887888456) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15906611405) (lf 1071984270166999206)) (node (node (lf 2214846491) (lf 3342687) (lf 2214846491) (lf 2214846491)) (lf 68723570860085) (lf 119311307530437) (lf 139104396091565)) (node (node (lf 1026919682631073957) (lf 1916933) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1441187619047604256) (lf 121510733373595) (lf 679987))) (node (node (node (lf 139273) (lf 3408153) (lf 139273) (lf 139273)) (node (lf 16040468655) (lf 131952670539816) (lf 16040468655) (lf 16040468655)) (lf 128106595147973) (lf 1594330349893869634)) (node (node (lf 119307817394325) (lf 3522881) (lf 119307817394325) (lf 119307817394325)) (node (lf 1396149972701069334) (lf 136353804124246) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 16040730831) (lf 132506789388457)) (node (node (lf 14966579355) (lf 3309933) (lf 14966579355) (lf 14966579355)) (lf 139101174472891) (lf 47834326425623) (lf 132507192090831)) (node (node (lf 1333088032240467976) (lf 15301640199) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 869298094524989600) (lf 68725718556749) (lf 136904768684216)))) (node (node (node (node (lf 73735) (lf 140203706269886) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 14228267092) (lf 129204361732267) (lf 129204361732267)) (lf 97926090784102505085681668) (lf 9298154428528259072156)) (node (node (lf 46732801122323) (lf 3227943) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751783081) (lf 117660227125306) (lf 106114751783081) (lf 106114751783081)) (lf 50033081294923) (lf 130307766132933)) (node (node (lf 120409073885339) (lf 3342667) (lf 120409073885339) (lf 120409073885339)) (node (lf 1116998273120665752) (lf 17047535718) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 132505178579145) (lf 1071986469458690250)) (node (node (lf 1368229) (lf 3408249) (lf 1368229) (lf 1368229)) (lf 4362592315) (lf 16711885015) (lf 1974385))) (node (node (node (lf 237573) (lf 3547567) (lf 237573) (lf 237573)) (node (lf 4094009381) (lf 16912621692) (lf 4094009381) (lf 4094009381)) (lf 56630151028807) (lf 122610245099727)) (node (node (lf 1237015) (lf 3244337) (lf 1237015) (lf 1237015)) (node (lf 417811) (lf 131954281152576) (lf 417811) (lf 417811)) (lf 6241755205) (lf 1612349146651181094)) (node (node (lf 10805813403) (lf 3539287) (lf 10805813403) (lf 10805813403)) (lf 855787295844221098) (lf 14698602707) (lf 139104396091627)) (node (node (lf 10773348923201055662084) (lf 1187845) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 1144019871287689390) (lf 1794139) (lf 132507057856721))) (node (node (node (lf 385055) (lf 3260687) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 138548666662936) (lf 3288719399) (lf 3288719399)) (lf 44535120453701) (lf 14832771233)) (node (node (lf 13745439023113) (lf 3440955) (lf 13745439023113) (lf 13745439023113)) (node (lf 103915996995733) (lf 125358553464916) (lf 103915996995733) (lf 103915996995733)) (lf 5436465223) (lf 132506789404901)) (node (node (lf 2080595991) (lf 3375461) (lf 2080595991) (lf 2080595991)) (lf 35738221977629) (lf 117112149942421) (lf 9298240007368016167084)) (node (node (lf 6912548903) (lf 2080773) (lf 6912548903) (lf 6912548903)) (lf 106115691421857) (lf 120410684874907) (lf 1728691))) (node (node (node (lf 1187977) (lf 3162395) (lf 1187977) (lf 1187977)) (node (lf 12819226791) (lf 102266661453876) (lf 12819226791) (lf 12819226791)) (lf 114912455614601) (lf 15772475619)) (node (node (lf 7969714099905612644488) (lf 3490115) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 170428463366166) (lf 126458467762266) (lf 170428463366166) (lf 170428463366166)) (lf 14966972615) (lf 136905372803273)) (node (node (lf 8191210140627843104918) (lf 3285391) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021037) (lf 1540278906820018198) (lf 132507192058031)) (node (node (lf 128105521160359) (lf 16643981319) (lf 128105521160359) (lf 128105521160359)) (lf 6644342851) (lf 14832853205) (lf 208915598770268)))) (node (node (node (node (lf 1122313) (lf 3195139) (lf 1122313) (lf 1122313)) (node (lf 12550791339) (lf 14630920282) (lf 12550791339) (lf 12550791339)) (lf 125907840344261) (lf 12913148743045081579550)) (node (node (lf 46732801187861) (lf 3408169) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833321) (lf 15704997946) (lf 132503030833321) (lf 132503030833321)) (lf 120410416455883) (lf 1062977070778040516)) (node (node (lf 1286173) (lf 3342673) (lf 1286173) (lf 1286173)) (node (lf 11584834534455804051498) (lf 2081002) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1728595) (lf 1071985919098699946)) (node (node (lf 1400999) (lf 3506553) (lf 1400999) (lf 1400999)) (lf 4362592287) (lf 136903762043033) (lf 1657386792662171728))) (node (node (node (lf 9887797121271134814212) (lf 3227913) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11611234469) (lf 98966247473176) (lf 11611234469) (lf 11611234469)) (lf 56630687948871) (lf 140202699612319)) (node (node (lf 47830836387863) (lf 3424565) (lf 47830836387863) (lf 47830836387863)) (node (lf 1532083) (lf 116561655005256) (lf 1532083) (lf 1532083)) (lf 13758980293) (lf 131407277777123)) (node (node (lf 10805813397) (lf 3490139) (lf 10805813397) (lf 10805813397)) (lf 855786745484361882) (lf 51132995624981) (lf 130307900350669)) (node (node (lf 15369314469) (lf 12482723845) (lf 15369314469) (lf 15369314469)) (lf 1581121) (lf 12765570287955625000986) (lf 1085498367919587536))) (node (node (node (lf 1302673) (lf 3490067) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 105564391079976) (lf 4228243499) (lf 4228243499)) (lf 1477224663142154308) (lf 122060556402848)) (node (node (lf 1261021641035644936) (lf 3162431) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 846777897163571364) (lf 136353669906516) (lf 846777897163571364) (lf 846777897163571364)) (lf 6375989323) (lf 136905372803303)) (node (node (lf 6375596055) (lf 3539301) (lf 6375596055) (lf 6375596055)) (lf 68723570810925) (lf 990910679573217476) (lf 9298240007367613317292)) (node (node (lf 15503532199) (lf 11274616839) (lf 15503532199) (lf 15503532199)) (lf 106115557171377) (lf 990912328639266970) (lf 3080313))) (node (node (node (lf 1543675923) (lf 3522845) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 117659824472116) (lf 1450033) (lf 1450033)) (lf 128107132035269) (lf 59930162520133)) (node (node (lf 7969822190145161560200) (lf 3342661) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 136902151184565) (lf 138553095848026) (lf 136902151184565) (lf 136902151184565)) (lf 1712209) (lf 9150666052579048063176)) (node (node (lf 10625473221738958618640) (lf 3408241) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139101174472885) (lf 122609976631495) (lf 131407411994831)) (node (node (lf 101716705222793) (lf 10201735192) (lf 101716705222793) (lf 101716705222793)) (lf 5570650179) (lf 121510733455565) (lf 1711436585126035516)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053944579064430763) (lf 15436226662) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125358017413317) (lf 14967070927)) (node (node (lf 99516339658901) (lf 3522857) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855234388183685070992) (lf 17047175226) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128656686547147) (lf 1062975421309026468)) (node (node (lf 6241361947) (lf 3473749) (lf 6241361947) (lf 6241361947)) (node (lf 105016045559987) (lf 138555109113976) (lf 105016045559987) (lf 105016045559987)) (lf 5704933395) (lf 62129722662957)) (node (node (lf 1859755) (lf 3375485) (lf 1859755) (lf 1859755)) (lf 106115691405487) (lf 136903762026697) (lf 1657386792661942320))) (node (node (node (lf 1417373) (lf 3195149) (lf 1417373) (lf 1417373)) (node (lf 12685025453) (lf 116558433779736) (lf 12685025453) (lf 12685025453)) (lf 127007486189767) (lf 14967087321)) (node (node (lf 5838725143) (lf 3359031) (lf 5838725143) (lf 5838725143)) (node (lf 29140480991253) (lf 126457259802696) (lf 29140480991253) (lf 29140480991253)) (lf 14832771277) (lf 128108608413863)) (node (node (lf 14832345237) (lf 3211615) (lf 14832345237) (lf 14832345237)) (lf 35738222026781) (lf 1531270608053633044) (lf 139104396091621)) (node (node (lf 99517413531813) (lf 14362001413) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779502624) (lf 122610379350219) (lf 1085498367650955440))) (node (node (node (lf 1695903) (lf 3227925) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 119858042454056) (lf 7449600047) (lf 7449600047)) (lf 1477224663142154248) (lf 1859683)) (node (node (lf 101715094462613) (lf 3375425) (lf 101715094462613) (lf 101715094462613)) (node (lf 846777897163456660) (lf 125358687682646) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449862223) (lf 136904835915945)) (node (node (lf 12819112095) (lf 3457383) (lf 12819112095) (lf 12819112095)) (lf 95509714816837451367415836) (lf 990909030104334484) (lf 1648379043718479918)) (node (node (lf 1384489) (lf 13422362631) (lf 1384489) (lf 1384489)) (lf 869299194305118384) (lf 68725718605909) (lf 136904835801273))) (node (node (node (lf 5570224147) (lf 3277089) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605737) (lf 15704948788) (lf 35737416605737) (lf 35737416605737)) (lf 128107132035209) (lf 1603340847750594628)) (node (node (lf 32437673615379) (lf 3342663) (lf 32437673615379) (lf 32437673615379)) (node (lf 106115288604825) (lf 131956697071716) (lf 106115288604825) (lf 106115288604825)) (lf 12396716465226540220432) (lf 9150666052579047833768)) (node (node (lf 106113677910169) (lf 3359091) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971869) (lf 972895731106496662) (lf 140203773452495)) (node (node (lf 8560081976655523119240) (lf 12080783412) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734143692867) (lf 139103053766813) (lf 16980345020))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dac4e74c35801a002c67489c30d0630d4675c65f03921b1a674c669083206f434e4bdb8016001c1428bda99bb0bf43f24cbf85fa1f8a638c9cb08b226c466e89b5197e26fc5d6800b00120c0c18289b913660a9c16388b51176209c4168897124231c43f085a31945339e3b28808997f11644d88597197d31c6005800718e1339641388b51771338e4d188969253264c4944ce196c215aa66fc9ad124931c663881e699bb11644d88cdb85fa2eb266cc28503d5335e5d9894e99ab1b5c3718cc488b302e422c46858d0a270a669c84f12de236a668c5030991333e21886ac999b19ac3e84cc1801600241538c16991f070c373866b0e5a1a6222cc0af198211644e54c2d85e630b249ec99b127911664df800d0012001c3ec898f132a265c413882b105a246c483886b01b605c44e786271872323c4de858d0a7e150c4dd85170bb6160c32c842709ee1162665c2b306c20b5a429c1cf1869209602a882510a5323e61c8c8f1379330605c8cc099930d1c18c4cc78f9a1c42646c52f191933164e28cb1138533064df858f1981330e3e3853e998326fc65fc0af139e26bc31385810fc220344048b990d76057c6214cbd854e0b1a647c00d0012323a65dc36d100532e63a08044996f0ddc3ff489f905e227a44cc993113132d665487f2996730445d84cb1801a002c5f64caf88321a5a656c7410f8132ae3a28c8699532cc445b4ca78cc21ab2652c6610d61328e63389bc9943322444b4c9f8c7232763bf8808993711043624c9984de018a64bc6d70fc1325664888e091a720b44cb87d886bb234c1ae4c9385ee1f92648c9a31169323e29f8bc50a2e2704646c61d0af9322e2c787e49913268c4a84c878e8e0112642c997190725244354c8198ee1f5a63fc6ef0fc131f620a855698f722fc4d688de98f320a44c8486f933621ba63bc9911326238a63ac6f5180931ce159833090e326744384c718016001c0e781eb138a0a1436b89c898df1c6c5d74c6d85360f92635c61f09361752634c36d0661319e006800918bd31963b8850b0f79318e0e186ed0d3131864ca8b810d5d317e28c853e98bb0d043f94c5b9056226a62cc7c9116626b44bf4c578c5e126c2ec4c558e960112629c6df18a30c043f14c4f916a209c44b81e6989b1dac4054c4b8c161fea624c7db0fe6311e4c78c4593462682621c58f0c4e196c2c084e30fc211b42234bc5801a00245e24c33917e20c46194c418a5615fa61fcb47116530f61d18b409877209c4ad4c398a56161461bc6270af930d6005800717ab2f540f34be997d2226a619c89503cd30c61748c2f97c622fa616c29b07cd309e2968c2698572ef41614c2986760c5a613c5ef0ba522f641788bc984b0c0414d82029847163c3f04c218a7e307e48d8c1d904e306e4c787d898330de40224c178fb6263c4d188b5058d305629f8c13905a2482608c53f181f25544be891e981b2484605c949117530264818c079346246a602c2fb0fcd300e3418c0196ee22e25ebcbd708b92ffe17981c303f92ff638d89c297f71ab45fccbb313192fde3418bf597121f6a5f9c99117e3264c4bc4bef8c62160a40fc81f02112fb6330868297d7241c5f4c97d13292f9e40a88a104112f962cd87e0911f262c44748cb9062232a5f1c83117c326343ed4bdf85522f760058009058d2f0e2208bc297b707ac5eacbd511352f6636887e0921320b44844bd7920e2f5641589950fb52f0639a87fc8b27003400580090b2611044c78bc3104e26f448d89510a7e1f0c3418bc097a7167c3f04bd1886e15ac26f86ac979f0bdc3f14bcd8c52196a5e3c4410d9123f64c588fc8b27164c5e34bcb886211725e4c5210c2610dc2b54bc78fb6272a5e2c51b0a7d2f0e29585870afd2f064e186690da61b225dfc58d0c4e196a5dec7db170f2e1c45a48a786ee0f9a40fc875103e229c1044bbb86ee1ff22c9c4410dba164c36487cb0afd2ee6154834705852ede33285230f912ed615381cf058e1ac44598bb3935a25625d8c40b0d052ebe3308680975b16a43f24b9189722e425d5c52b0b1215f25d4c69d0d3213143a18044974f1a7434c8ba5898a10725ccc4f117312e8e3c084f100c52e8610e8716973f075c36f86c8973b1d8c38b4b9b810a068c16e4b9984e6018a5cbc217066d2e5625d85d6972726b444a4b9189761fea5c7c7cf064a174a5c6c20d06652e2e3b88808971325445c3c9a3131d2e1605f80bd16712e0e4628b8192fa257a5bfc0850a792df60d1869e96f70eac31d881096f3265433f8b77905625525bac0b905d52dce205853a96e3073c1744b6f817202542b6853d16c32d844924b6d898e1c3a5b5c6370c6a018a5b4c827116a0b125b3c66f0fa12d96413891b0a792d8e047853c96c320c448c4b4b800a06ac5a54b5f8bfa01125aec37116892d6e3888717048e12ec0224b5984de06825abc1c9034606825aac77d0ef6018a425c84b107f00dc40cc819107d2d4e409800496a3023c5a7c097169b00145a5c0371026266c41e4b49931a2d1e4d688be968b1cf439d80449687126c31a85d096830acc1b08330967f1c6c59ec3510fe12cee22085789673074459bc00500aa205c4ce884a966b212c02a4b338fde2cc641489a4965f1f243eb897f135a2632596c1d70d912cae3e780a3165306d416d4b2781461572592c1c30d39) (ReplayFast.packedGroup 6 0x2ecc4cf4ddb85da1f143574dd98fe606a46ebc9ab117a0b0a4bac9ad12e937563c5870e9ba7028c07b4dd19a861f5a6e7c60310552e863398ba09b9b0a9c1614dcb871a202a6e1c0851b8537261c68dc78eb2202a6e2c30901460c3a6e1c3fd0ab937060d48bae905720ac6dfc627146536f62cb8cdc9b7701d403986d70f7d36e638c867e9b6f14ec5d989189b6b02541634db3839e1aba6d8c94f1b5f20c44bf82a70f9130ee61d89809187264c461495d932625726d6c1a9058630045d84d379a6e1f6a6d2c66f0e1d368e4968949118d367649389a313012d8628c8431081615ac5b0853a9b1b3634511482b8c7e20aa5b9cd9513ed20ae5078a13105628ac6d185190c22176c5b98d9993ee33866ce87d896e701c403780ef010a3662415c82b0fc9225619c87f29057368c5098a0f0c22176c038806f105627fc44a89f701de0c1404289fb054e1f845078a1316e6286c0d482c7117620b641689211af92dce28c86e90da2282c50f843119c235f244ac82b16de27fa415c51905fa0bec17b89f713f6281c05c856d124a24ac418882b112a24644af87e11b4a282c00c8dab16e6286a6d5c6d10dc6287c5138da9839e369e14281e89b4b01d403786e90dba286c50f8661039e14ec35883fd084e120a5b7c51916dd368e02b80c89b431464469856c9b3f337c4c64d9d9b2226326cdc5191b29366660f8d7c9b2f015c01c81149b2b02e42b64d93854e0b12469c8d31259364605c8831124a15b26c1cd830589363e1b683ac9b1b01d403987650e5e1ef26c5c2850f3136262ed86589b0f188432c4d858a3214ea6c1ccdf116536063ac88089aff0bec3f14d7d8a3214f26bdcbf50d0135e62f987fe91cf127c2ec482f905e239a6bbc0b913ed35d605c8d73855a0baa6b8c7f516632cc44a94d6f88621ac26b6c4090cfd35ae29188149ad302e46b3c38f05d5359638c88029ac7073c3584d6196920baa6afc8bf135a21926aec9d3135e0194044809316992fc65f888689ab715bc22880d69ab305d404880d4902f267440b484b909601526abc0b90add355611782290791354e05c82ec9aa30a9c1754d4f81220b1262fc09518bd353619d83c29a97274c4d78065016202d459c4d4985520cec1614d47907a00da6a2c6110cb1350e59989909a83146404a853c9a7f102c33f4b53982219fa40ac81516a534f6218856a9a771f5404a8d379a6e265a69cc9a91a6f304c29e4d3586a21fca699c095058934c6205867f181e14ea62bc52f18ad34be4cd890c870b12dc2114383870a00fc1c14d2d8a5a174a625cd2b18321d146254d2b8ffe1ff43068caa995b14446564c1986f63062694c4c1097a1a5a693c1db0d913496297852b0c1d348e3b781db0d8d347e68f8d218c0e1d243fd4d1f98aa34763fd87fd0c12306268dcb9109393466404880d074e2e6267ec44319f9345e26380450c121d5268ac4c30839344e2c78ade9a2316942c78ab89a13130c2114cff8ede1efa67cc07100ea284c2c7865a994731043a4874b194533c6334869c99db31043a3874519472d7c0228c7186f61ffa620c7fb0ffa0de45af4bcb8032036a5afc5ff16bd2cae3b885090f7d26ce17f818b01e9226e2d3865a90a70ddc16c4685887e1b122c9cc7119fe11644d88c710b2626fc595885319ee26f405789af004e1a144dc82f501461674079485388b226c434289b918e2164c4df8cf7137a168417a8d108b2731c42c98c408d0b11644d889af1656214c01380af18e226cc4dd8ca3137e33dc4de8685136a028c67880ed02e2002c00387db132a20ac44d81eb050a2724006890708ba109c5e589c503ce07244c8882911c60b9467683c30d9a0ce43e682d899e331c459589b310a626ec65189bf0d0a26d400580070fb62654415889b03d60a144e4800d120e1174213846109ee2f2c4e2827703ce07244c7882712a211644d88ced0d961ef467c8d08994731c44298c41937611644d880af001a002400387dd131e2654413882b1236241c22e842717b626f429f8bc50a2e27042c18631139d2f6e2c58c4090a72cac4d98c7110a626d4342c00d001600243ec8bdb131e272441388b512a20b2c163833906a21f144e687fd0e321cfc3424c358c4a194a429cc71165626cc00580070b2626fc67b89bd0fb6263c4ca88271056254444d81e703d6073c14289c513921b646768c348b2731c459589b3015e002c00387db10a626544e2882b0b26226c0e481e690a731c4595885313652cae6388cff18e233c44df845913622cac4dc8cf7137a167463887dd131e209c48d8ca308b226c417c8d11815e028c679c18b01e12cae22c89b119e226fc6388cf719e631c422c89b105f202bc4d78cf7137a028c59580f10ab615740b8813b098601143ed81bf13220b6c16f882905660ce447189b7071e0f0a678c459136216446388cff015e32344e08cf1137a2f1448d8827131e1f646384cf188b226c417c80af01462cac6784c878276131c6434d0f8016002465e4d0d8f82342e13387b69a131c6434389c29a0f33dc4de4d0583aa0802681cc790fa934064be890699ff33044da4cfd8eda1b1267dc7190d2d33e6005800705ea0be44dc89b303d6079c14281cf13921b3c4e24cf7983e319a67ac4190ac133ce2ce89bc979700340038bca99e303c42ad86430af933be121804499db)) (q (ReplayFast.packedGroup 6 0x37ce70b8a2f0072176c70c8df3143e1f54297898f131a268c4d689a1117e387a710c40b0a85387e511866f015e1fcc19c8e1b13fe37dc1538a0305d60adc1c68e1d843a0cba70dc2b50fa137ce70c8e17145e00e4297819f0bb615e451987d71b02109c02b898f132a268c4be89a112be1ab435986610392073c50d89fb018a01cc0378e1b05f20bfc6f94e1b836e07ea70cc0390a5e067c2be4e178be600e270ac38d078d384e3b588089c2315ac3568e0f970224aa5f1cbe312b138362ed8de29c17075c363490792fa241c22e4e098da21b1a703cc1d18b938162908d3c9c07234c2b54039807237c60cf8ded80ea01c432d4de5884e15aa6edc97d12f5373e1fe811c99f311540f548318dca32ba032c52b0af100e650b819f007200f40328a1319f21614515860f1b9e28cc6c685db0b0a283c2c68a0b0a36352c50d8a33114e20c2605c66903861b5434e48318b2227dc2c28a0f106234ec4ff49219242302c16248318b0a283c02c805b0fba263c4d1891b0a760ff46bb88310cd61e1a6e7c19f1b7f20245194d77837a1a7a6a5c40b023b307c29d4065942e067c2ed852100ca28ac2cd85a5141e282c08e8a1b081614ec48c89ad12b228cc40487591062287c6a1c431194d229e39a8a228a8b368c175411d9466019451585a913ee00f401c859b0c1e283c0cf85db101a0e3408e88a70a8a27fa453c07300e20bdc453411d807a00e40328a2b0b36183c0cf880d071a20242d489f7141e158c02c805b0bb60474501854513fe0acc1b687fd0e7e1cd43c386690a621f422a2c0b9012a0a9c6be82eb168e246208ec19f101a016402b8311075901960cf85db023a15140328a0e99c71b943e04065942e28cc30a86130a421f644c78995131a268c4be89ad1236257c45f89251afa14ec0328ce293a71b5434b40659a860e34407875900ca15a44d7c2e50d6501964e98065135e15bc21884351416169c4fb80891672376a6a1c9d300ca26bc6a1856f05de0bac21a82af1671350e4e98065135e15a405c89f70b4e282c1ff8b8517f71ac43e282e8921b0bac5c282e8909b213402a4545942e047451986130a42067c2ed85450b32167430189f7145e01d40398df1121a20225dbc4310add24365058a2714461f544c789a313421fbc38d8a1b0cd626344d68925132a25f44af89810eb21dd43e88a1f054a10c45db86b31a9615ba41ec4311aad113e5fd87d4823b047451943f18d9e1a5a08eca170a42067c038806f0bb61f644c78995131a268c4be89ad123625ec492856b0ada02bc08e8603141e35f429d808507fa20f42d380ed1416102c218844f1436287c3348809101a1d646f38a270f3e1e5c38c87fd0d2e0f2c36a83f1140d20f64c689ad124a2dca1f8c28513f5047650b8521131a26b4492856b131e268c49989a100ca26bc2ed8a2f0fde1fcc2da85b7094e047411984d507e200dc41e899b121a124a671ca1f106220224c8c73f0ff920c63ba8a22905714ac59d48298bb6350a413cc1d1a69170638d867e833f2644515882b17ca176c308882b1b7e284c6e78a2f132228ac6f28829140e37b45138ce313fe209c19c834114060acc4188d77142e14b42e087d1033e0cd26bbc5211aee1fbc38d8a1a906326445158dbf142620ac308899f106224942cd85ef19ba285c4fb8dab8a423652413cce313fe36ac4fd82850fe6268441388e112ee0f041c6838f14060acc40587590f321c6c50d8a231aee19ac700c5170fa1338e1a882a71b5627ec1428ce31bfb32d41614dab93a626bc03286eb0dbe1bd450d8a1f14161c6c21886610fee267c418892512b215ac2b886b10d5a148c3ad8b8499c706a46718a1b14161b4450f81cf086236ac2b589251062267c3f94dab8f861fcc6ee86b099c71b743748a1f1436073c38d81a90fee079467189a09aef166c3f08cdd0dd21bac4fb8a0b13f6365400c892f113e36aa414cde5132228ac6e78a2f1b7e284c41585db10520e341d18a03055a35dc6fb87f313fe0ce417b8dfc9aef267c41888bf1aee37ee2cd87e49aef0c0c6bb82ea905336fc5098de5132228ac6f68a2700e601c41f283e305ee0c04181833913fe27ec4fb880b054e02e43ac8dfb133e26844d28831104e20a445f8977116e0bb416181cf034606a40f08a1f14361e6436886691bff1c6434c4dfb8672373c5178d978bb61fca4c8cdbf1426373c5178d97140e37ec4fb87d9131a20c449288bf132220a44d286110bb601cc0388d9501721f1c3f982eb06720e341f14dfd80e601c41f34dfb9bf6365c503882b00e201bc05182f50c7e03da6fdc9ff1b2e281c6f285db1b9e28bc3ec898f104e26846fb8a03074601cc0388df9912a0f8a6fbc3470fe5365e60e8dcf145e37b45138de51056176c02d803d18ba280c3f78d350fe61c6438d89ff0672286c51182b30cd637d46cb849d0e1d365e4038d9718e537d629687d09be7281c69a89fe9bd301d40398de89bdb176c6df8a131bca373c517807500e637b45158df19bce1ef46f7c7d50e32350a6f6cde7145e01d403987bf0f7a1b5c37186f10dde1c6450f8a1b13f6282c0e7866108621ac44ac8831133e1fba6f5c82713421fba6f4c7bf1bcf1d945114b938f92079c5c9897e9bcb36fc415805b00ae17bc31e4de38fae1c6c6a14de18672312260ecc1d1341377e3308d629bbb) (ReplayFast.packedGroup 6 0x13943df4ed78f72139c3e04ed584820f9a769c1c918613b4624d866f0eee1c3a400c80107462b6a767c02101ed3b360e484270d9122de4c988b69d27070434c4e8b825e0f82708c7370e1e12dc34b4dc78a422b2a643c5110cb12d563fe8c870ffd2d063988733008925ee5a287fc924b085419748b5888613d2424c84900a9200656d8e1115ae200417f8a3f0fb226344d689251d122b2c45a8521159a22fe310880c916b3654308880c90d710c473948019c222b5c4358b4114ea1f5c4c78995131a268c4be89ad116a25ec45f8e8915963a4c13b828f052a3a2c1538a0f1b8e1e7c3cc84f70e322d544008ad896ab1c64507871b159e2b4c766818300c62d54315880e9d9b19ac1f0833906ca0b0c02281a31d9a2d54316865909861a7a749c2a7141e0f7c1f2833903160b0c51f8025034602e474981fa9d9b19ac38784b70d3d2d06507836116820f7c1f0815b051e018c765c62b10193b2611882c29d8f0d643f94ec584be09741744ec381220d641624ec182520b12422c037128a211275fc5210ad53af619c8ebb983a1fc275cc7991d6f340c4bc4eb58f9e0cc2759c7190d3d38467088ada9d5f19443e04e698f7213043df4e119d5e2b2c180886b156e39f4567880b1cd21984405880d0eb218442188e110c4239d2758c2a701720bb46d185709d5f0c046454e798b2e1f924bbc9770f2d21ae73c830115ae0bfc51f82f314ea077c226886b15b53ab60c483e29d5719845674e7785361bcc738486b854e39dc05c87db131a265c4d68949117e249443582ed1d560baa40bc81700093aae05c8a0d137a2784507880b101a18446ca85710a4614942908acd16d61e045688437000a2ce4409814b13360364419801e90330a1c01b88191159331e663832e91eb262c47a4ea984a2093c1744e9f86720cba747c085058923ce4ce88f29d0b0d9c3fe4e818dea16ac3f44e799cf20a3c740480186ce396c4004e81941e2b6c405880d0c5a3a3a73cce851cf228fc05c83df07ca0ce41b0817114ea0a9c7548ad70fb6263c4c68997134626b44a488b5117e21ac16182ed1d3e068c7404ea98dea1f8a73cc0210b4e062c07b8e7907c13a9e26987a09d4b06640cb832e9d4700842d580f49d4302e451f4e9f802e008451f8e9d817203624d0c9a313421fc274dc237065d3a6615382ec9d2f1dd44084e958eb22042749c1c905d93a46286865499a71d6c3ae805519a60e72747c4f300c53a36159832e9d170a6c56a4e898c4e2032743c1c319953a1656d8e779596283c405880d0c7639da741c63110213a060e481fa9cff060c088816e9ce739cc3564e7d8dd61f8a73dc71b0fe125d638d8e6e92b325d44ac4e7986c20d940564e7796aa2b4a73ac521159939ce3e1856e9ce3144c3df4e6f8f3225de3f88c4512ed39b620b86969cd70cdc197813316b532e638c87a08e9f1d0c65c474d8e9a010c3a748f9933623e2734cad10eea2b4a733c6810d0e198c2074e65808200fc3a84e638a5a17e43ff8d2d1cc317441238133172201122a2c669087e1b221d8c5451aad0ebe1d8805d075d397e21887d51b3e15c272ec60d0c16011272dc6070c12011272cc4cf0ad5395e020804307012fe63eb8bf90d61395616d82d7027a02a2729ca9706822ab2698c6611a61363e1bb8d8e9ca30ab4727c38f05d139363788d7e9c97268c28d898193021f22724c40b1575391e0db8698981314ec604845c9c8b1dcc1d4880a9b1b0a443b987be9887363472087710ee61dac031863b101a057c0b48c429c871b8c3504e418c4e202271fc52b0b12156a71ac1a91c6a370271ec1690b0538ee24f85d49c7319845834e379942079a61dc4310f9230ec35648499336212271acc010585335e3568cd70cfd38ce09e8caa9b3b1f246ce856a92d7266c4b54e3185520b0a607c53b181e1a0a717ce0f0ad5246e38f8680807300e42f9891a9c4f0d1c4d287f49b7f1c643f74a27850a1e824afc5ef007125560e786b2923700e42f78a2f0d36389c50f819f00ea01c42ed8a0f0a32196c2d485a513ee282c2188955144e257c6df86ad0cca246c4d189271aad26a619c87f4905b025441689a89237246c4d0853b0a7a1fbc20387231ab936fe3ac8dbe92bf14644af897d1256355a4aaca1f0a3210c44aa8a1b00ea01cc37187c11c5b1cb4511495580ea01cc330840b0a76246448d891f135a268c4be895912062554356845d1c3e1d6400c8a2713f61bc43df4e2b8b861f42714c919017226b4492856e9c4f067c5118df31465389638d8e24923b264c48e4e25881614ec599cb33123937ae3cb8deb12ed37ce3ba88089be32cc434049539326254a434c99310d11a6e6f8869b1456163c509490593262412415c5871055281e61782ee9407269446182ea8d37284c34d8a32919323a446449518cd61a5a34dc69b144e379c0cf88088d3700e42f780390be6283c6f980390bb628bc2c68591141627dc4a88a1f13ee283c3e9852f00e601c401e87d5131e288c4d1866f134222d43f787f31bc61c6419c8a1b1c3610744ff82a7012a34d41638a0703460f9c34d86d50619254601c852f0bb61f544c78a231346254470f8a1b0cd6280c70d89fe9c4714bc3e84a038faa263c4d188b5134201cc03882a7012a37dc1628a0306720d4450383e3074628ca70fc6610e3634fa70cc7590e21))) (q (q (ReplayFast.packedGroup 6 0x24e27f8c1291fdf2ef41624fed8fb227ba7f5c22504113fa659887f09fcf01dc292856c9fcb0a643e044598012001c22c80d69fc710643504fe188c228227efc4190aad3f761a18b4c9fb7149403e856c9fb33a3c2ad4b638a3e2d8a7ebcb8110b13f563308dac9fa713742b54fd18126036a7e7c7ff0ffa1d2c5af4fcd8db2326a7e5c07705d53f2633188168a3b147428f88169f8f19ac34c4fc58b563ea27e1c51915d53f064908d7c9f7f21dc4a786809f7b1654220857e9f77019c03581ea9f73102c29d8fb78f862ec27dac25304ba07927d9c3ef12653ec628f808f1a6d3ebe29d865f07fa1a7a7d6c40b0d0d3eae4538a1a9f531ba43f04fa78bfe31c273cc3031cf13e9633982130e213e8e28c856c9f4314644754f9f85520d147cec09705893e6e0b083e29f3300640f44f97831e1a727c7c6690e5a3e3a7cac66b0e721a7a7c9c01908c13e463348f8f8d9e1a627c6c1a91f172ef47184f8783521a1a730c7ff0ff639842e94d1d9e6617f42ff8d1c9cc717e43ff87fb048e14b47318f870e6a1d240228133027a175c2af8f8989d63bca7c3c5f90ffe1fec123852d1cc63e1c09e804517223bfe77f85d69f0f14b42fc855b0abe167c7c2c4c5083d3e0e2058a729f03199459b4f7f8bba3cba7bec7630d893dee39a8b1686870aa41a14c3f987e25fa7bcc51d0a3e20527bbc52910353dd62c487e09ee728744f4884a9ee306a46e1cc8919221a0c6e182c69edf149c4994f6d839a2cda7b5c1a31a910d0e1a188f9834a0b0a478c8f911e13d9639a8f651cba1fea7b4c5290a4e040c59b4f67850a1e7a7b2c74b0cd61ff411c87110e2a13b468d4f638a7e0b1c7b0c3fd034633c27afc18f174d3d7614283c09eb70c0c3f44f4d94263d327acc4f108893d5e33486d10d893d563ec8af49ea702842b04f51977a25fa7a7ca2b1e822c4a7a6cf4115c53d2e15688ea9e9304145a64f478b463cd27a2c38f15693d0e36e87e09e833ccc306860b1a3b2d1468e4f3f92b636ca79ec2a71265285e50b806292970a144a54f3b8cc22bbc3ba8af09e730ab44994f37855224ca79ac3030fc93cc63308f3089b3136459a4f338ff61ffc1bd8b449e63005426a843b000a23fa797c40d0a753cb633089329e5724cc3308ae09e532b8c3ba8ae09e4f14842b6497f867625fa792c2ad05d13c8e10787129e43139427784889e3f0e3c1a083c09e3b08747354f1b952e2ab41c783189e3315b405c8a489e2f02941ba82d89e2b02e42b84f1382ce0452788c01903d53c3e3a780451e1b106c34f4f0b84da09c40d04f0983b61b32783c21d16821c42782cb410e1d3c0e36c86c49e0313bc2254eff82ce044a776ceed1621377e5828a6d1bbe2c3a77ec6731c353bee6d182ec9df310542414ef7856a1f440ca82d69ddf0ad416c402780de009a776c71b15f931ee05c8a42935b157409f8556934708d4388499d8d8e1b34238870093370d1c38d8983132732a43f8498b8cc2073c4c4c9330d62159e2b382ec930f1c3c4a68756930b064434f498383522ee24c0cd47029221224bfc2a903520b0a4bec38f078125be37487e6929b1c3c11d871692970ab41c781cf05d2252663d83c0928b069c5d74937854e3bba46ec2611dd90076033801c8037019c00d401f80ce007a00ec00f0039006e007801a803f003c00f403791ba00da002c8dd0009224e46e88929077237441d4055928a0152410c945104122064a288809073251441c484392de210a411c96f104520764b7881c8ccf262c333481b9316206a443c98b110d217e4c5885e906f262c41b48a3933a228a442c99d110921764ce885c91af266c46b48a193362282445c99b1115218e4cd886291d7264c475493393462602041c9a3010524c64d18932919b268c4664877935a21da428c9ad10a123a64d68930825b23a4096484f91d2213a468c8e911a121b6474886c90ab252442a48479292211a496c949126d23be4a4892c87f725f41fd47c993121f22476c9870f9123ae4c187c890ef25fc3e44859930a1f22333c94b0ccd215e4a6866687f723b41fd485591de0fea428c8eb07f504b643b812c81072154041484f90b2020a423c8570105015642880549087213c02a4037908e00da420c841006d208e4218036800b208c00248219042001240ec81d0009206e40d800499af198466b4b8580222e1259cc01316712d560388b549027002c4094bf98cc22fe2708c66b1c213a061828e808a8b1b4c2a24c518dd63142751c3051d4531a61598c689a4719c46914d278ce2349a060c01101810a260358288973b19bc5ce417980d205e20bbc06902ed026e004809a813b002404e428780d60a1a0d8c00b036106b600581ac835f002c0d741d38026074a21cc015087110ee00a843a88230034208440f801a103a209c00d082513f603684fc973f19c45cf401d800e007200dc007003513fe03684fe803f001c00f40998012026277ac2f719953bb60398eec9d0f0bcc743451580ea145214fc073053d0a76039829c854701cc151418d80e20632150c07305413bce25b849e9de31bac3f348138cc2199400281af1026266c4414eef8f8a06b43404eed846a0a82775c04307153ba601080f49dcf126c38a4ee586ce35e2771c4430d993b8632c8653031616b276fc72f0ff93b7624d870e9db706141f34ed989e6) (ReplayFast.packedGroup 6 0x43428d9c8c905d946c62908b2ea343146c8d051af87a6195a8d6c303175946ae38c87f6a3532d1c17651a7874e18ec406435b904623541ad51a58cbe24ca8d1c3a70c5a20328d0c09521c9467e1d3880ca33b21dc4c64c61839e31843eb519b87460d9c197519997063c928cbc361065d4656133829ea327146c29e51919d521e7a091c3c702460f028c7c4a9095636128c6d18b078604940908d7ca31704ac0938d7ca2ff1f3c8bf51898a3634ea8c3c27d1d8a1e628c2d0eb0add460e1d188bea303023c162517f8b2215f28bec1ab069a0b0a8bdc21b0e2145e662286770fdd45de29a8932a2eb19ec29f51738a720b1a8b8c7631f9919de60389330cee14ea8b7c18b07cd45b60d48d7aa2d718ac5c551698b1e324a8b3cf79110606b28b2c6631029424e0d4840b17620b1c3e19092a2c724842a151618b2e457e18287e4a2bb0a140f2515b839e07928acc7c30a7d455e2188019012a146445c88b31176340466f8c131906117c69e853d179613dc30891558bb605c432c499393260b128a9c71b2291454607b80f3030203228a7c28512f94536218914b91da23bc6ab4d838a3202546c18d94a29306a414290f911c60f028a3c9271b29451636e8444a2870e8c4065141881a10145a6513f90ee267a89ec4eb0bad44ee0b283aca2730634323815f101944de39383530fed420e2c29082a26b1ce439b8044a267073c33282ed017a206a898c0a305b144be020803f0ea944b619c82dca25715bc70786b0877b073c05c84310032355c495892f18b621b446481e901b20ef417751298dde122a893c4e30895449621a8437166d448e1be837f008933be3fe87fb0d320504677511f86de0dc488f5121871e444c175511f9cba011426287fa9cc7398c2fc87ff0ff60dbc1b884c50089447627b86110ca5446e0c3865ca2331cb43db51178a320254490853ea22b144c32e511392662302601c2a718060b0a888c0b914a1443e09a833496d30bac5b488c0a21b2ad41c78a9ea2170cc411c8336a2130a9c3308dc11c6a073c4a7835117662d1c35782ed05d205546695107956a29b4882c3411295440e75b8796a203056c32a50ff83861a62479c4fd11e6244a87ec35502ea0f2287dc2eb21b20e5c42450738fe21fbc1aa8353095641ca87cc953116e43de34090f58f8a0b0a850c6030ff61ffc12390a1008a1304329865d07b243ce0b0818ca14304e409e90a0a1e3102c28d9091a12219fa877c1c30e721cdc16b82db027a01127bec66f1ef943b61ab87270fe143ae00a883f21b943a62c28556a1cf25643cc50e5868e177c1628c0d0a79438e17a8ccaa1c31dfc40850df82c6031286ec4db21b7056459a50d985d6096c17650d78a4610a42b750d5810e0aac16250d38dda008424350d1831603da867c7630d8d43363ec8ad6986b142c61a50cb8afe43262778446a18f0ff42ab50c5858e30045f643f188360fc27f0c06d00ce3f82861c5110cb9430639f87faa17f146c2db50bd85321ef285dc18b07c142e62918932a16f180c2f78af6a16b3fac18b50b3812a3fba5c3cb87058937fe0d18dfea163025406b425984b22cd2857c71b0f4142b638d8796a077211481d50ab8bb637da854c8d11355429e60988eca14b09f41e050a38316195a850c6030ac2197432b84e5097a1f8423b8514a13f091c1c04e3f9c7e1574300909d88ce107a84dc52d0bde156a84cc4e90889425e30487fea12b195c32e84e50a29424e606853ea103163c5714f339e661824840509196ee2162847c1a903cd4236036806b0f3d1a6e03880750d36196262ac74918a9422e7dd81a9143141c68388ca315e142260a48178a10f04dc32e4ded880e115a0cfcded00e201d40cf865ca10b180c841c52b0ab54206799897b06f2396a83fc6030ffd41f600a80110add41ee419801ca0f307ac0f3824f051141de283865aa0eb17cc30e8656a0e713f401b8916a0e32f041bd8d1ea01f19a4807461790862cd44a186170a3620fc20385dd0a7541be24c8514a0db25fc576506b812a14fa834c5990bde14b47ef4b3b8b1a2cea833c6ad0f8615aa832c34b0fe5418e1a490618e461fc282fc25304ba07a282ec2310fe1416e0e78f24a0b312dc20f48f391e620fc0d38e66a0af404c2af5039a072115a82ac51b0a7540fe214903ea0a702142af50518cd21bfa827c661161d41362c5855a84a309440f45015a02a05da825c5ab12dd412662288c0a08f1a6434f86e9083932a66548df6a08b32a41625043810a145c2ae50418832157281fc5230ad50a0614087230f3140f61fc8492a077259c394503999be240281bc7271a8d40d62cb87e6a067109c818c5190ad540be6a78343107d40b619d8f5ca02f405c2e8502b8e5a1a5a814c2390e21409e6238df6a04b1a7c811c1910e2940860a482eaa03f1f6458f501d8ce61f4280dc4930b79406600c845ca02f059c2eb5015908621fa809c131014d404646688e09693073c3eb8b491e49402e154900aa01f1b4c64d500d8e6a200a805c3451d814026504842708bd401e39a869e9a9f0aa41a28d4ea00b006c22f500397021aca800c2070e213ffe1a487f1044e0c5a7fec727128930c60e78c309ff727fc0314ff98a5615724e8c493121e00dc4e880049fef053c03e81089feb006406c4ff382aa052c06c493984ae08222f5c5eb1046)) (q (ReplayFast.packedGroup 6 0x361c5058611257a285c6ae9146a55f1b443f14d5d8a32301c622853d0a7647b43f7840707fe35725b9c03b145e263c6228b730c2201d403886590bb6385c28c8c0713ee14ec4c68cdf017215bc1f4853d0fe61fbc2588d5d846635728bcd17908212dce4c68cdf1c2e14645b952638766065c19b51d3904a251c30c517586a61c8c75d4fd389be3f4a7d5c1bd05b9336600c8cd899f70ff467d4e178d3628ca6ddcc1d23d936662ef8dd09b230d043f84d8f8f9e02a416e49ff86a60f024fdc4d109be1e5a453c1a3175d00f68ba8db4807728cc70b87ff0d36015c02c805b1c2e361c50b852100ea01c432c803b145600f430887db131a2d1c66f856b084e288c9178775249e07241c6805900ae016c6c782e9054e3fea01ed2d51f5600ec5158a1f0d36015c02c805b1c2e361c50b852100ea01c432c8611033e00f42cc91d3141500f650f86610d36015c02c805b1c2e361c50b852125aa1c6403a80710cb218440cf8a0f007a169c9578a0a807b00ec515869b00ae016402d8e171b0e285c290807500e219643088d9880774b5438c807500e2385c32c8611033e163c2cd85a50b5227dc51987ff13f600ec50f88a72562286a01dc339256e364401d8a1b0da227fc3f1403b9b76016402b803b007a19d43a88d8f245d36465078a130a32282c38c805900ae016c7fd80951b222d4c50d4d91a56e1b445d38a0f00b6016402b8ffb012a284c28c81a30596364445949fb9416284c38c89fb1f5527fe1688ba693f7283c28c89f7081619845118a1f245e1dd496b89f700b2015c34381a324c627ec7c38d8f13fd498e95b805900ae016c36f92630d8a363c0e484271d623fea96bcd91129d4b5670b87faa5a721e40bb52d186da3592967c40b17ed4b368598cc3812a330a965c22d07814b2621885211aad4b1e39787faa58b148479e52c38b32107a960c7d514554afe29091d3a3a61f5295ec05900ae016c2ef8621142d4aee28d811ca5671c6c95952b98bbe1fba95bc67314454ad66ee87f6a56719fc5bb89a70fdd4ac62cd85a50d36283c5058519255f10c4205856b0cfe4ab664489269b771dac6dd469b9426189c34d52ab926623045ba52a9819203d2953c0a30ab54a9634187c5058d4a8e2258488a0230a6c3dc4e8d86da3a322b3c7c70acd25f61c782ad12fa404418b52a1843a1c5294cc2db05ae04f494c529f85660b5c94ec36906d6011294dc2b50cda0b6c16b86990d3a04f42629299848e011294bc82512e52d663398703048a2d6473552958efa2042949c21b065e09cc38852918fde1fcc390834b1a8d419e5d98cdf20cd4a3e17d82fd00453ae61428eb8a51714ac945528d8cda1a7a945c5890aad4a26263814100893dde2938f76a50f04bc08a52858c4a13d2941d27f0c12396c655928186de1ff293fc7ff0ff60dc4655527d8a362cba928d251168949ee28985990ca549e60ec86c69adb1c946b6527785361f02727cab31c9e2a7293ac00d00161a1a939d201103549c633c90f4a4df1f3c408858302d2031289ec52d227a34b28dcc2a7237149b615382e8a24f122c8938486a4d704f40535269a4ce0ba417581cf0172291a933cae120b62a3a932c4791a292d4e2058b52a4c701cc03781ff0fbe07ea930c2831095361e03a80711b0d497e25b849ca4bb08fc150525b8266044a92cc6030ff5495e09b83e2a4ab04d408a5253854e30aa86dc4d121b549461bf87fea49f19bc366524d86a21fda925c40d080a2d2a42ac18d0cb112565e88435092a2152924c56f09b615b2923c945169949160e68fb50d5d490e05b856d029a03526a2c56d1a8a0352920c1a7169948fe28c853f0352101416382cb0f8a0aac8c58681103608cc420523d8172035291dc6ef245148e62d28f429823025460852378b4a472a91ac6f10fd148ce3248482995332a45dc52318cde1de48bd522f8eea202a8fec01923fa3e4a916c163022948ae3d286589823102c6089092a45316943f05227816e18547d1522584fe069c0f252238862102c80c521580324852096c175012604b2910c33b243f0aa471a521d8bbe0472849c1a921261f145d8521b8802198c341521988aa1e8290bc50b0f6d4856215845ca4271744279870ea4230ffc29f520f850a0d44737520d87821fc4905cc4511c148262ed87eea40f060c32a520584b6093c1e050078cd6401a901cda30add4806157851f8a3e24ca457c88f115d47fe23091fd88ba133c27f51fb9d7a0b728fcc3ff1699456620591591a7d47de31588089a8b05c46a251f5871a31328f9c36d05b947c605c82eea3df1b8c3f051ed8bbe1fca8f5c51b0bbe14f247cc34d11f147a61a682c323cf08a41e051e5844a2d327fcc58b1ff1478e44381aea3c323848efcc451a69477613983b2a3b7176c32b51d9854e0e5c05f82eaa3af06945a64f9d869e3e728eac7d918ee0f0a8e9cd9f1a7935361c78d4ca23b263466f89951a0210c469e911d08ad356e04a8519222e0b1445988bb19be320c6ad4f139e2620328e8c6f1060d248604a89211a81473e3f287e10dd60c1a8e6c0d71abe0bb28e5c6ef0fd1365e19c8d96a39313a436651c78e4a3e1c25787eea38b01e408351c386ae41828e0c0b505d546fe3ec8d9f0add46f6296855e91ab208c46a51bb886246e63308d9ca36f179c3f751b5817202545b450d18b52) (ReplayFast.packedGroup 6 0x2d6a5a2c03916892d7601c8b5ca7bb08cc1ad5255866a495419753db83220cd492ac16524a94f6628c8b2ea7af06ac5d7823305854f5601c85fb0bee01129e9c7cf16514f461548b2ea79f04cc08a53cd848a0b725b5c03916d54f2e01c81c321fe1a742629298a7932ecc5a38d630f8a0bb29e3c6570cb612fc28a411f823e1f5a9e2c6271d12202413983ad268a057c2c0846d0cb54f0e01c86271d1220241d58b99278303142c0529d80724a729dfc24302820e1a9dec247048a0b7a9ddd20b1b214ee604f82f51ddd217642e887aa76f1f649dac38f023d4ece01c8b450e214ec6276852f0bb22fbc2e893af826a4e529d6c0c50afa14ac0544e3787520cbc1368810913f38dc5f6435d839e19840d48683129e255c5d98b47113e22f450b86b105d20bb492281e505860b1c26e815504560ee4093884906b940e681c856e986f163c61b52c38ab64b0c2af53ab807218043028044a75349cc42053a78ce61c3a9d2c38f12194e8e01c85fd0bfe448c4bd53a1807249443fd4d1d807234729cfc03908323f7c34b869d135a131c1228044a46b0c0491a539d89d21272427c039093201142fa810d0ba503ee36f86c6811b20fc40b808d01f6213a5e3c6e1178d4e6e0db8f0aa7331e0440853978cae19642c68514a72b058c089539381ba4e4609b818ca71f1b3c363538d8816115a9c5c6d30d8d4e260878334a70f08543885385826e19529c1c43d0af14c8e3799322a7031d74892537f9116220a9bec2ad1c954dee0e781aca6f3054c18e537786a60a0c1e0537589f6102422b53739a8e21044248887126e461a9b8c18b0cb52f9e4508d46823f2664417898d168e263c4668c4506820ab462e8d9120c63c9418c83170966047c6a3920517cd47162dd85b502a647129b7c6f30f813fee1d383a51ff54db614c83e6a6d714648cec2ad23394da638c84f70f6d4d9e95181f7807207dc0115365860a3b3a9b1c5150ca54d8611a829ca6bf00e4324818916821ef29aec1d704014d6e2c78578a6b31df453f53578072144c2d291cb0ca60c0c18080231a1244a29aac40b26a710c466b53518a3234c29a7c2ad14dd4d3625c849ea69744fc3f7534995322a4c52a8a951402276c8845347952606a452a534582d20eb29a1ca990e362a4a994c039101a4ca44045341950229d453e8e1f14e54cfe0d48dcca67b198433f533b815a03da99cc639266f1dec40453358efa202a999c2730f0d35161538519017202545ba88c1118e301c64188ef0a7a176c6a2533198b225fa997c44b265b121c24484bd08454cae38c870f1dd94ca60b48b98a64f1dec571532595be2a945728a5d06a21c6c71a53238042080a990c27100c54c7e38d8ae30eca2b92872c51b21c9363e2958d8e9b070a9c6c14785807204c402247838f0601843c248f380da23ca939c7c524e549060059240a497002c9255125802a4492872c2a921c93db60098f6ca3430aa48d04f73938a3dca1f8c74107e13cc61fc8f30a1b701b486d50dd802a4372784c6711e114c7633992a0a6371dd492750858b0a421298cc22704114c5e27484468d1b1a347c2531580c64c4e3bd8b068d0b1a14031531180721dfc5d18c990d91018e01c8062993300e464c530f81aa4c364368922996b32d46e6530b86ce1ffa984c1a307fa1a82983c2ad05d94c160de8e54a6070d446e653018a56107297fc2b70fa14bf629587d0a5f7021c16352f98346494a97bcef30ba115d62ba87e0989f00646278db4a5eb0ce492952f38dc62f3a978c34713254bbe1a0914ea5db028c975c2f905b54ba62228b2ca5cf0d1c3f852e583864b8e17982d6a5c308bc11581e4a5bf06643e851b3a366258a96ecc4516794b6e28c8e24a5b30d046c8920b229d23560d48f87180238c21afc8d506bd4b5e04282dea5ab087438852c1817a0bb295ec0a305b92fbe2978beea56f072472852b1815e35ce1c78d72a4c30be42d080a31d9d442638d9108a28f0e8c4055061926216d2802c3530fe138b694b87609c2f0ce416c4de7856e0cba6ebc98f0cc2361e644867e986730cc1764ce1854e2dd25bece7901892dce206811c9467115406d4a2b906a007250bc6610d5d284e19c81a305ad283e38f8d4693ef06a44afc2a7033f0d446eb8b3c80eb1c645be4071824a0f0a02dc2b30fa101661a88d9280af25ac6a3403992be01d403886590072188451940398072283c0cf85851426166c515859d13ee01d4038895f0cb2184402c805700b6285c2908ce092bf00e44af8a0e945f05542b64a2386aa287e2f487f29437179c203853a807300e45194a0b86a6418234dc27d24c101ce39182830f3101be04c8177029a3f9a01dcc1f1b0900e601c803b145e01c4037819f0d3616a42d385191456282c5b98073023a1f5451183fd0816263c4c68a1b180e31144988cdf0a7a02146c38a1f086215bc0578de701d937a641990049bcf4adc6df86970d3e07d437f4d87807628bc95b805900ae016c3ba88090c22188450b8d5d8b6a1fbc24687190e1d01ce5b9869b0072067c2d48a2b0b4e282c28c8de900e6287c3678d4b143501ce5b98039033e169c505869b1bce01ca5b9c03b145e01d403885db257a1962039c07300ea1ef438c85191a6238b450d403996e64b04519819f1c2e14644fb803b145e01d4038805900ae016c01c85a50cb2)))) (q (q (q (ReplayFast.packedGroup 6 0x56c2f98114a837131c1208045026a506615b83309bdb463c6f654178a3246faa0ac09f05b1504e2ef85baa8230dd41b98044a81b50342e9540f8a5a34b4a06c5d1021e1264022537f83a64dfc0d751db86a2238c4d283c31a6a05c48ed540b86de1f3c3fe823b24a950263e59407832e1c5aa02ccbf19ba16ac37d4c958782325416154018b120192879c65d21e6194a9f2cd2b27ca5002a01c59f18fd50063fe87fb27ff182c89153fd8472087a9fdc2f71bf54fde0db869ca7eb18145a053eb836a0b5a9f4c7ff0ff64f963a29122a7c725fc3308c589eb31b1c7ac86c8823f14ac08f8aeaa64f3c343b98771256f468c031411f823e14ac95b83a5074e018c9938f0ca56f047c2958f0d101a13cc31680630a971df457143218046120a08fc52b154a152c5748321151e0d0408f8f4d8e323aea08fc52b0a962ba45528321151e2b8c50889bf1e9a1df43b2877b00c62b94316880d071a047a7a6c7cb10121c44315862d1e5308640314f0d9012202c0b6862b074a018a2a5c52b0a963d34552454b8a562bac2958321151e152c56f8f0d1e5229dc3eb898f131a23345a392b70a562a3c3e793e306720b742a687fea7c71f2c3e781a1040e0e3c795c2ad062d3ca63e785170f960aa419d8f2b0342081c7c68d030fae2974467898f062e24cc1c6866115c22b8c79493e326361b1c37084449f172ef46a44f0d8c0614ac7c58321151e1ffc53b81a31e193e2e29581b91cba3e2c65b8aa49f1714ac0da8a5d037239747c58ae506422a3c3eb8999105e1ffc19c914e9f1714ac92c872f15c53cae1548f8d0fae29744c781d71e55152e2958321151e152c0de8a77034606ec72e93e910063c3619c8f8a8a9714ac78693e90f96200c2a5869ea7b71b3436386d308893c3629593e91e19466e3c0880a9e1b3c340a087fa9e1b14ac5ab8a7706422a3c3e787cb1e1a08e41bc81a1154a07243ee898d168e0e3c9364b5796ae0df41bf8f0c96af1f3c16e8b570a9a315440143218a560c845754d1b866a151e0b28114864314ac3e7832127ee14ac68d8adf23364fac3e7852d0642500402287d9131e32444c6838d07462a942a381a3037a4f6c53b927f1b9a0d445744547968e14ac3e787cb27ca151a5abc7cf014a0b722a3c335034204c40e49402864314ac68d8adf23364fac3ec898d168e263c64887cf0f960ce494e8a770a8e0e341908dcd16ae49b22a3c3390a56346c56f919b27d61f644c78c450a5a1f3c3e593f506e20504099813915d20cdc3f881910e321a7c34c854710161ea432e53f58e9e4fea9f5c52b0a5a1f3c3e5804100863c3c0d18191037a4ffc97a8a76a33714ac68d8adf0fb22664417898d168e265462d898f1922311429687cf0f962b948cd93eb15d24fd49fe87190fe20ce4a0094050e6e2b8aa02c0450ea608740d0832f066a07241c6813128070b749368a76a80300fc10893ff865e0cd41d58114a7fb1f3c296852b0fb2263c6228c91132a316c4cc882f1a362b7c572919b27d62ba49fa87cb0d3e106c9fdcae3043a1c4498e877b09394fe61b2836300894fde9f2832ea7eb2b7450889bf034606440db81bd14ba29dc9fa8aa507464bd419753f5a3862cf414283511a6a1c840f583c107920b2c2f288230296034c43f8176a7d714ac68d8adf0fb2263c64893eb034606ec0de8e5d14ee4fa440183391b994fae9f593f0a7e71b4c34253f18f961a7c20d854b27df200c9f6c37106de01129f5c52b27d31cd4571531f8ffe1fec1b88c549e1b1f2c0228c551e19466e2958aea9a3714ac68d8aea9d3f1f2c5d0871116ba091c25d87569a3714ac74f8ae91a363c4e93f8d2b06de397268dc52b1d3e2ba49f4852d0f963c4c38c8ae30e224c743bd8d1a9e2714ac9f487cf1d3e2ba4296919b065e0cdc1b88f12a33714ac57293e90f9e3a7c574919b154a1f644cc882f131a2d1c4ca8ddb131e32446448a1113c626fc1c683ab0752018c265931f06720dc41b6836f07860f040228a77050a0a0c25182a7058a0bac090814926e54c7e3e7852d24aa1ffa74fd3e90fb2263c6228c890fa614ac29687cf1d3e2b9438d87f10fde0ce42ed8335065e059408a813107462a9459f8a7705ba0b640d181b5061e1a1c2ce83fd0ac13a7e3e793eb0ee21dcc98f80630fe20eac74f53eb8f962b8c3888731174212742758808a7d314ac9f253e785ae371416e53e5843a2b8a9f1c7cb0efe204427786cca1c318ac87053e188623672965c2332595479e11791e6a7bf08441974b598f962cea01cc03916b14a2601c9288a51f00e4947529980724a6294fc039253d494601c9250a50700e4941527f807249fa94dc03925353cce01c8f329cc700e4731511f8072447a891c0392245315601c8c54a0e300e48385135807244d24bdc03912f53d0601c8f40a1df00e48774cef807233ba850c0392141398601c8e609f9f00e47e74c4180723102787c0391e1d3d9601c8f649e0f00e47834f1d80723c72782c0391e09397601c8e5c8e9f00e43a74e5b8072396a735c0391cd52d0601c8b409c6700e47194d2b807234aa68bc0391a2d32ae01c8caa989700e46254ca38072328a68fc0391a3d346601c8d18983300e460c4ced807233b25afc03916bd2e8e01c8ba2975300e45d440238072008a012c03900492e6601c8b98808b00e40224b5b8072) (ReplayFast.packedGroup 6 0x18c135866d034209cc15a82a50e220e34a6c552782da05946965525850a2aa2a91c52d0ab65314a4c5515aa2a54863399512aa2b0174a5f852d2932044ca6280412a02107aa5fc6bf297e545433686932a36547c031811102da17547798499043a107438886d30dca1e2aa8fc2b704de547610b81a0aa370ea4a8bc3ab00c55456a5f86bf070a545ca8a55199dda2c52a8bc16d00c60ea4a6d5515a63a1754088950b80c60ea458b54bfa97e1f2c344950788460e1402094f39dfe1742a5fc6bf2a0e11dc23c94f30d261b4c37686e92a163bcca8994bf00c5544e139826b0e21542e1c695032a1605b40318c9904d6068415286212a2329b45878c311641542e2ea810d00c6326413581a10f9e1742a79c6bf2a0e119c23c83fd08460e14a8280412a06010c03182730e1e542c78494f30dea071c64983aeaa1f364455a550d8fae2c82a85c1130c421752a84c2ad2121541e210841d0cda1a4c02084b72a07540ca82c16d02ca1752a81c0631932044c13585d729a71f3c0d054c58262044a35fc05f0d7e0184a6283b4843f00fc10f4d6f95d62c3c6b78ac8a98b5314296863529a5540623c855a99930aa466454ff868e2352a6ccb1529b2263c4668a7f19922a5aa6ed2df0d995316a6e849709c213aca62841ca9fb2b5428c8ae4a9f714bc2bc54dd8d7e018402f94dd076953e6569853f0a322b8aa7bca8f0a322a32a6fc47908ce15e2a6ed4dd0d2619b435f806100be18d489e85d102261f3c020803f083a119c23b86d30dda13d43bd821f29ad537635f806100be108c1c2804102260ed489ec6350ba91afe03082b70d7e537489e832d29be19b434986e70d9e535aa78ce390d0629fca75c1a914c9537e35f94f129d6537aa7ac2f52261537ea6e852d29be1742a79c1a31c722bf45fb8b12a9e318d4a6094df892e537aa6ec61f0d7e53c4372841d096e1b3c37386930cda0adc03094dd0ba953c635f8385263a530458b54efa9de2a1aa60c6350ee25302a77cb2114da2c140d48bf6a9db1baca6b54eb89d6536aa74cb0313e228b45868a6b150a0d76153835ca9cf28c44f98a6d160a2c3c8848a86a9cb19c43e854e388622b02a70cb0908622b0aa6ec32d29ad38e671c8afca987254ca6154d783ba068235fc2b729ae19b46fa861f29ae531c35f54bd88ee194a35fd4dd0d2619b4a5e82b7083a1afc25b931d0baa1e0c19686bd0341537633682b71c45535ea6b913d29ba125c2e694df89c2531420f54dda97a536e98e8b16a9b31f5458954d78c3e10842118479097a194aa6ac61f0ba1533e16b82dd05f202a2a64cc0714922b8c62f8ad2a97b0adc0308635299e5324a5e866d0dd21a4c36886eb0fa2077429681a1083a0cb425b85d4a97b18d4a5e852d29a753442e854bd8c6a108c1c28421097a530423c94bca99f533c24b93eea99f17541918802a9930adca64866d1bea5324349866d0c6a0adc0308c9d299e1bb40ee81a1065a1754a68c4ed1011533e349866d07460adc1c6841d0dfe12dc25e931d0baa0cb419181a103de0b5c32c94cd82e229fc58a8b130faa266441794591559532e1538c308d7f1a4c33682b7083a12dc25e85d509ea0cb422486bf0341532631a8c9d0dee531e23b94c588f2194aa61c67f15f953062e8852d0846108425e846709e952fe311815f0ca952f6a268652a97711d425e841ca973047c7ef54b7839e354aa5acb3905d13c1602284991e0952ce15987110e622d049c4d29d271152c60b48163066d52be13783b2a95b058c06454ab961a177c57754a98862146422b890911d9529e07b8ef1004d2f8e5f18a16a94b0e641cd8b34a947070c17982dea12f0ad415b8a87068e2a7a68fd0971a3d43262bf90c90af95286314862500c5527e25e84c30cb9527638d8d7aa9370df43a387fca3e70acc8f954998a5a44f477985d6a92f0ad416e54958b3a2942a49c55f010a3fbaa48c5f90a5a3f3c3fd873518aa04cc09e913d0bae3bcc2af548f8f7a1edc13082350dce0a72a46cd850a76146c56e5415808a5044a0a548b836a4d72a44cc1d167d521e26194109137144c44d54858dce4f2aa32c59928c9520e1588876a8af19a40eb9456993719bc3ba8c9aa90319a436a947f836e2e9aa3ec58b28de028c2ad84c31cba448ca3dc1bf05bd51e62bc857d088651de0618062a8eb047ca39c58b254d51c67a48318a8df028c7fc546d8cd21b543634f4981fa3d22a35c0dd018951a63138e12a7e719a49f95467806e25a439554658cd21b4c9cf5463a1520c62a30c77310154e0e2c39382a8bf00940fd545d8aba26b4053545b851e07ea872c09515124394559545986a20f0aa2bc6d50d91515632e86250a29514e60c8804a8a309943de544f891a16d2a26c4f302da512e13980629fa305d47e8544986962062a23c089248151163bc877700c5510e3b6876f00c551063df87b704820a72a1fc887108150f63b5880ea8770a14737543982720632a1bc13f015150d60118488a867047c2ad54318406080411e82a0a85f011420d8556a85b010409b85150ca9321600c87dd190a035aa15c01917a9385e70b87f2a85308f414f542789c61112a12c59d2756156aa11c1bd05b550863bf878100c5507e01380f4a83b10f42c0484f8c46213a9bfc255044a4dfa679c2ff19e5506e263941b07c604ec022823b0666)) (q (ReplayFast.packedGroup 6 0x1744a808384ab735564310958b0ba2174c23c8477070a19540ad9500a09f1f544c78c890b832c1482785c0ab6f1df479155b583aa0682ad9c05d0f16566aad8c05d0f1556be1078710aa474edc55446bf8d7e14b46848423084210941c2804108f2548caca55ad8f02076436655a5902256a42e846bf9b8a569435f8b16ab5706fc16b55438c3a019277fc65902b6063235fc3fd0d7e176c261841f0dc238e4aa146bf9dfe188435f55a5ab4a2c5aad4c4ed1de5569e30f8062ab4b371438084791dfe556435f94990ab618dca624eff9a120e141e74dc5ab2237143e5852d1a1210841c2870f0e2a1d9c7948623298d3716aac8dc51dfe405c82c84792a0f060c88a4eff9dfe541aaceca9f16462a1cabfc34706353716aac8dc4a0b719cc82d4dc59b8a3bfeabf86f3008212dc77f958aab370434ace4dc5ab22566c23d84792a0e405c1c2855b1b8a188c2e98131272a056c07a8efd014d541eac895072b471da43b38062ab43073c5f15507ab22566c23c95070ab6564c24d959f8ce63ca4388559d9f4a0112ac9c5d12b26175aacdd0590dfa1d8c6d25599a98a0b72acbcae9161a34f4563534f854e4d3aacac5d52202044aac9c16729895646ac48b16ab1f175432a815b2a5556362c28c8cab17416420f84c30ba1562615188beaad306a454255498bf23422aa2c2930f792d2654e8ab3071e2d2235fc5d12a02017c77943cf8c421742194c38f15510c7e30f84f485470ca41e786bf0986561c18f95490d121a4c36886eb208e14b49ea82a32ab90c7e35f84c30652551434486932ad10a8e1d483a305460c7c3e855458d7e130c1949587079e176c1fe8423083e15542fc93d50dea1b74ac49544a98738e4a61558983725502aa2d51906225514a7455878dc61bbc20f558584d60994124558395a62b8c01d8b12ab03085438a4ee79dce2b6a194c6bf0bde0ca22e0cb05163a1704591557f8dce1bcc20f5511950e0a9ca88557da1be1602a7dc63129f62e64404557b95d22a146708a4eaaf32c4ca8c95778fae263c6c38afcaae31d9438854fb8c6253eaaa0c2b32a810ca635f83cf0986342468a86890da61b9419485f5008a2c5caaed513042a1c4438a849b0f1553360b48062a4cb29fc69a8aac8aa32d7c1b78fce86531afc6848d150dca1bb423b86930d1215441e784c307520e8c15183290bea011410a831f0e2a170c6664329898618842f983a3071a4994a66865a863f0ca418f8248a4cb0e8c159929d253e0b7418780e50cb50f3e35f84c32a921a2434995690d7e17bc35f83cf2a920e3468a86d30dda54da773c03b15d515462a89264879f0f3caa486890d261afc261955d1dce55a62f79046aabb16fc403870e9dcf0f3caa486930d121afc26185db07fa55c42fa85ef0be63454932847b08ee1b4c3768ee6a0b7084c38a4ee7808a544c1c695771dce05a40af83a7061203d482d8b48a2c72a6c6fb8a82a0b7416c4d291630fb25574ab48c5d15453b9ea898ee6aaef55cc1d693712822556cabac0a905bd55ce0af865aaae30f3caa486892a261afc29795710aa24f542be81691dcd55c668a926508ce53eaab7ca872adb34cc528556b8bea0112ab4c98f131a301c5a38d8524cd0f3ea9183ceaacf2b6428c8ae8a2c72a6c541834715ae2a6c5268a83012a0aa48b1556598f25432ab1c13f02820b721e7c6bf0bde0f3aaa5c05f2a95558653f8df7152d557e54780b91471553ea0894a2879f552434986890d7e130c68a9265208e119c23b86d30dda1b941e7954eaabb2a34a7b811caab70f4c32d554f871a54da1e7c5f30986411c2ed838d07fa17d41e780852a9e145c0549371162a394caad554faa9e53142ec94d1a9a23bcaaadd55b15b2047458f555b8fe626944d5891d105e150456a8a5b1eba2a8a1e7c4c329f617d402285db071a0ff458a83cf0f9e2c4c3eb955d131e263419c8c07168e0b74aad43cfaa9e0e341fe8b152abe0eb432d83d303160f3c16f956115ae2b9c5418d45149955863ec955d131e26346038b472ab5557e1c6826b04ca092419c955d8fe6416c4d2555ba4ce361453f8347151955662f78d089dcf084c03186731dcd555e8548316aaab0d1c1a08a7096932a745868b1f169229aaaa9ca9318ba2aa282dc8c318f21f5c54d8a6920b62c2aaa4c6bf0bde5522a28c27328a155463f98b14aa9b197c3668e38aa87553460d95192a85553e02f81651de61762aa6cb01163e4acc58c554b80c20ed2aa4cd090d7d551e72987f2aa8b38e43f794c3a9862692aa1cc450fde2c52aa0d29d05b9539ea738b1caa7f145432c553d825e1952a80c52d0ba2174c82c94c52a012e1e54f8a870fae0aa45c3553b84e64e9aa9cc5830af2165c86f5537953e0ab4a885535896e1072933d26714b926c6a0882dc88b311644d8553385520cec18c5531867642ca5efcbdf136d54be03083aca68f4d1c537552b8a5a54ac2ea552d88ce1112a95d4c50ab545261a89148aa530be416c552782664e52a91c621162d548633f909116ee53dc4d38d90aa2b3bb43f84b3196623642212c477097a1092a6cc04100860e1aa5fc46708411afe35f94bf2a4e018ca9094d8aa172aa41a88a7aaa0706e412454d9a9b252fc35f95272a15536635f94bf2a4e018c13582732a2a19b434987112a463bcca4c950301f204cc401859b1932) (ReplayFast.packedGroup 6 0x5832b04c20f1baa166c84d88572ab214b4b04960da0b2564ab04c20f10ae56241fe86f52c122c1454f8b23163a29b4a7f8a86a9e729b454394f3156958266ea820f0b36324c1078dd50b36426c052852d10ae55649538df588ee43ca6eac20f10ae108436e86ef070a3424ac483fd160a2a7c5918b0f163a198438d82ad2b223f0c84848579baa524442b4dd590ae17bc42b841b0a5a083c37486eb0da21b8c34495891baa58346fa859b2c12156a6fac59b0a5a156c2968df5088e550cb0756119b66294ab07c52d1bea021428a865d03164d3c5758b0f14da2b2452881cf003202e48e6560d841e1bac36886e32b12581ab05c94b14e15826296959329323bcc02f94c4ac0f441c5914dd590ae106c10786931baa0bdca0882df0aa6324a6eac8570a5a083c36886e30d125624b038dd52c1154ae28a805f09ca54aab04c52d0d26526480b959324b6156c3ef82de9bab56f46fa8dd4ac0f083c34988570a5a580c779805f09d6138415a96070aa61f7c16d56078ab64a9c052818d0ca9441e54f8b0f220e2c72b02c6890fa1580e2968efc90af083c37486d10dc61a24ac48d1510ae2c5a9a4d34914dd53fe38d94feac0306a465455ff95f6298c555897f14f957f638d92d8abf729848828aa8abf30e3c55555f7871e2ab2afac8b32be32d1caf555ef94b62a8c53a94f38e364882a6fc2dd05ae0bf405446bf8f9e53ca107d5891642562410786bf29be17bc68a55ed888e1602a6fc5db07fa1064773852f0c3a537aaf5c1cf1ca157a63f995e1aaaa576453755d596923074aa3420f8ff6083aae7c7b507c9570e30f8652ab671674953559d824a0f227c9c7d517d63e4aac8c52f0c3a174277fc61d0baa194c2c88efea5c75044971554f8672021416e55379462273c54f8b1d2bd22c8aa93d3910cad3f9e31185d4841f083cac84fc39f862b6a107d5370d7e1a247f39527041d54de35f8fe70836509410755278a5a37d4a93852d1bea567aa93c76900c550963118d2d2b36056c909c7a90cb13f9e35f820f0dca1a24a9a841d0e1e1c5425e876705163ca267bc77900c5083e35f86892b12083c76886d319ee0ff429685330b5e1f4477e950d16462c844c78995188a32446808fe1054a575454f8a87284a402c6fb4cf7aa6a1074ae184bd05150e1e9a7950d131e2334ace428b8c4617540ad8658841f56241c386bf0d261a241fe8cf70dfe215c20d92131fce54dc696852d0fa237d415a8063041e01140c4828b010a2c841529527212e2c8aa9bc52d0a6616bca62954f0fa2044c08b8b21269e1f544c78995188a324468095d51fc2509659190972bd5484e7f3852d29aa1f4415a852d00c606740cc959f04ce0924af08045014250927f3c52d2b6537d624d9212841f083c146824899ef37d435f84190dda11dc23c958907fa481caf794d52b9e18743088adb2a1a2bac4c6806319be092c590851919ee54dc6108fa30ad63f9c0aa95ecab9f1afc20c95cf0ba557be6fa847708f2481c35f84190d261a243e795e70936187cae785d49beb562435f86ed16922c84233ca311be90a2eade85cd02860114107828b04910e1eac486bf0d120e1c23386d31da20ff4af78533083650449a7950d16462c844c78995188a324468095d52be157ce11f8388abe30ce43f9934f0b5e3f84af581292a4d57be20e95c3097a188c635c1830cb1119e1c395890d7e1a241fe846710ae106c63555279fde2a1a635d4110a5a14cca6a95b3088e31ac92d8d2d0c222c849a783390b5e1f544c78995131a31146488d012baa3f84a9387590e2208e40228117164657ae3f887f3096617ac391823124a62a02a93cb0f15d62b242189066a09f402c2f54c6b8c3a1614a934857aa6a107438787152b7a0104827805f0f15119e1c395890d7e19d41fe847908ce11dc20c86ed082e5044903950d16424d3c56d898f131a324466f95d52bd62bac28c93d920fa308463587cf29aa496c2e986112a6e3e8c7f3856b02aa215aaf6ca31224a2c3a42bc3f500c62084125885714624492af5c61d2a4d31ae349868924b631acaf34df5939e2a7caf48b1c870f536435f8689070e37d420e55e9a76e2ad26fac383056a37d2a93c52f0ba6549c2c043878d7e11dc23c83830d12531c32e8139070e08e438a85c91df956cea6a86232b66174aa6ac49b29a9579e794871126420682903c623240d57962e985d70c6a3bcaaf1c8a112715786012830b03f5577e5708d95148d3c6678c8ae2abbb292ca708d56845b1e7c116879692730c6c49c8318abb71c3410985d5021a0112aecc3511511575e3b2880eabab2f744da4e8b82663a2aae9c4311ac557465478aa5071e499aae7c113008204bc20e847908ee1952ae6c7cf1e15495e09e9256ab97025461055c9953629a45858b19220a2ac2ae3ca0d137a2b5455195c5a76e2a32ae1d5352b7a018aae0d43f035956fe1c78aaeab773084094811caa4b549453055b99e12018aaa4c0bd22492f865f08cdf15d62b6c6cd8a508d7f1afca64d5490ff5371653f87d52992263a35fc6bf1b8a1f2c2968d09084610842128385008211e43878715209e56563119594a2030bcc16d504f82263ca427985d49b8b55646e286232b16174c23c8477220137166e295b92b762c841fe904eab7b1c3c1368714ab771afcadd861f00c61de4acf55bbaab2))) (q (q (ReplayFast.packedGroup 6 0x592655883511505585e02f885782ba4f1a151c857054622fcb0b510b8f9e171488556479f8654b2b22d29d0566537ab0bc19b09860a8cb0b8045021e0504a0c56178546066c3449617162d590e32783e2ac83073c52d563fa9c61aca18fc50b063d0f3eaa082b3046e0f3ab1ec38f153958ee3b8880eac2f56042e39616ac73073c5325637970657aab1ad3f9066558ce5458a59157e57ac550563184da09a436655f1abe22632b17d519162a3744589561f8bde066a773cee71641585e15b910aac0b166c32b559985660d8417b9598ab4b29fc7c38a64ab330cbc13083deab0f2bf45608a6515c629fc5698a4929db146460854d785260f8aa61c2a71c69517e92d95988f6b09243da8658a7bf12cc3f851099aa628fa7c4c7ed1e350ca61948a929d371f546e2c98f188a394c3f84b6b94ea06a452d469386a236b223cc0b91d310f3e94e832e841f146469e419b879e371410783111d360ff4a6b8b6b0672066c2e885d30d262e3c25b8ef3064e53941b782432b0e018423c958b2a321bd4a7494c32a2911e634494ec83371fec0cd4325aaf229fa0cdc20f16d63714a6b8f890bae0c9408790170c220ce41e783111d3653949ef86350c62018c72296050fa206540cd910908461084021847907161f9418195a514fd44261fe945f0dea53a453f8a2113d62c1c57e8a6522122c42af2cdb314c1517e20f86fb00860e2c7a3828f0602517aad2cad32af32b8c6c18a48a7bf535c58b4b6ba9ae371410782a316d61a4c15b93de96d73e2480b82b716d5535e6e2820f29ae55e42e885d3281a2e3c0888243093619ccaf35579854655e410754d7841e0a8c70e43cf879e083c15194d72af355e498e4e1d856e3872abcc5cd29930adca6454d7879e083c6e2940d042a174c08885d109360a8c6f38b8f048619cc78e8f0b00c5530614e87bc879f0f3c58b4b6b865e085cad343cf879e371410782a32bca0444a6b8b6b0de64164a6080630ee6085c0ea829104e92dae10783cf1d360a8cabc82b716d6085cb0f832eaa8b1dccaa255799b8a0a8cad254d7841e37141e796170546188415b8e3907fa1a4c108832f06de55e21e7c3cf162d1a4e2e885d3096e043c02243cf841e3714b0b8e9b05460f3caf2810f0d120adc349867507fa12dc779804500c2132c11082111dfe535c19781c903be1bb419c836316261f5c4ca898d1a022d1c53f8e99054e494c00882e9035e05544418fe110920e54556562d856e0874b14c0632c47044419b561f86724382b0ec019017230cab0bcdc52c1a083ab07c4ef09e61b32b06c67125fd570e15b86712a3a56260ed80629dff08440d04dc5841e14b477f8385263a3712ab4ca3113e62c14536835d150d3716ac48eff0a5a3714a5e84210dde1e0ca5f8385084a1f3c10782a31fce0c7c0318217066e172ca634eff8a5a371410786e92a6a4c743fd8efeaa5b2c3c5368ac915d62ad41de8a509dff1f2c6e2852d0d26411c25e8043008214bca5e86e9089254d4371820f1d360a8c1fe88bf0f0614bc29687cf0f963f9c18f80632a3a085c752833706720e2c2e58659031629fc5698ae31dfe2922a5ec6d10dba1082870cb1314fe2bf4a7592529b8b1fec6e24eff854e445a6e2c20f1b8a3bfc296842300863a6c21086f3038e11e41c284251fce4382987d56914d543863e787cb2b86585a77fceff1b8a083c2968385263a0ff471c95789dff3714296842300863a6c21086e1038e1b6423c94bf070a109410782a31dfe4c743e787cb2c3a570cb064eff9b8a14b41c2820f054643826e2c20f1b8a11e429695350546583a6e2ce9b297a14b4369841d097a0104a9a852f0f9e083c1fe931d1fce3bfca96861f0caa05c40c58dc515ae2b9c5418a4d18be025405c930ea97b1a4ca5e87fb041e14b4a9a8fe7083a12f402180410a5e1f3c3e58e9b0546587cb11838b1dc2187cb0b56238f9e0cc42e58652ac3f14b4a9a820f1fce107425e86ff2b8658663e787cb2c3d52f63e7820f054652f430f86230b962e5c03154c9843a0cda74dc20f05460acca649619098615549ea929d1d365502b0cd4c92c32166c84d80a5054622fc296820f2c52588c82c94daac530accb02562785660d84a7a561985465324107961908f2154cb1390592c1d589e349841b2a8158965608ae3149258ac5325619a99214b42ad820f05465894b1396290db24164ac590172c3158ae05c8c84ac530a8c10794c92c4e14b42ad96252c524164380958b202e187c1598671036a075ca8e56278a5a156cb1292a72c4e58a482c86fd004a562c80b861f056606d4031821703aa0a4419782d303f558a6296855b014a588e1599622ac4f589405282b30dee588e20a9622ac4b0294159841b2c474a749ef8044ac33187cb0c56218fbe16a472a561f80c60754a8e561d8ce2017c02e81110f120cdcb0dc1970d995866159867100c6085c19b85cb0fa1585e031951d1e16098c3de56158b960cda7f3c1111fcd584e0428c20a993083c15194c92c1f22fca6d552d8a5e1a4c344952d2c193bfe34986891dfe194c145861f2a5a58343e8551daa3a018ab06d5b92b9a018a870c62121c217549cc811100c558263108652a9930acc25b8385253a1a4c1978c732a8208443c2420f90ae53241074dd58a5a564c2ad420f841e37542cd909b10ae556429696090dde) (ReplayFast.packedGroup 6 0x2c845878b232aca2694a128339162e365ca6c95f107061fcc3f8852d0bb61c642e8819b056a5b248de87590e1a1c2c16a96d503413bfe15b8efe9b2f2c5c6cb96ff0f5e091cb7b56ff962e08743398b8f2dce1c4408887a9066e5bb60af86589b2f365c5915425aaca26945918ab50af65cb454f8d910e322c5caf8819b284a5bb2af8c57b160a2c8c55a9565134a2a7c6c887270e4a2c3c3308b2113e6273c5188adb1446210444395f10dfa2b240ef840b259e1f544c7898d180e5bfc0d655f1956a1bcc53695f10fad5cb658b972b843a0adc70e833502ca043c5a096e6ae5317cc93f566d8f5e59b46554f9b82da3e6ab93c26b06615c961548876ae3b125cb8e84c8ae470a4c3b4935eae43091494c571f82261752b8ec7a309e95c6e46482eeae3308341975717aad60a6c2fa8b4103655c562fc8d2b258e1fec6558e33026652648de50a38b3a428a1c4d6fb184e4fe4a08813307122d04a124b8987c6191c0c580230fb62e24241571389ee52a2b88cb410ed23c8ab87d3f9073e0f8ab86c2f3037e07eab85c6f315815b9641a96e4ae130afc610570786760f02b82c06d00ce2844218845ead674fe4b59570389ba134c9c657019ada1f0c50d56ff943e351c7bc8877057e14fab7ec29b05e650441ef56fb8e62066cb5856f983a2285ab7bd6dd16815bd62968556ade70da40df82b305ad5bc66c88aacaddf333c57151ff8e4a1fb451089c715822b4c20585e9259a20fc41a8913003647fab76c52d2dd74f54b1d85d109321e148de56e78ce6594cb738062a5af068c96b56e988162a8ab73c7692b3d509629680430bde309ca1294c5258506ce0d98213049155d60df8297007e010c17994112dc655d2b72c01b08c15b8e17f916eadc32a5462e8aaaadbf060c61656dd821e55acb36940cadb7126498e56d9a712126438a56d7821e17629c4c2b327120112b6ac1c917c55b4e3e585c32b015ac628896b0ada3448c3ff521f868e487ab67c2a711d53c7633982b71e395b3698e8e1d09324fe2a07d3d5281d540e109950297132e24b5356cb80d201ac1e356c99a5a46f4acd94c4ad8f133c35656c5a246200a832c5e920c95b0e94e82b32d670cc4197810f2d655b066cb8658ad7f05341e350058e4e4012b5ec7591b655aee259867ead7301ac03396b7839e07a2b5ac04503125992b59c21500895ac639884990be21322038c999105e263c622835500e21fcab57c01500261ac2b56c5f3258d27fe24c84c884ff09fc4ff56ab89621fba50fc359143d5aa63eb898f19125a9cb28c52d0b325942b53c3fd1b72066a8c5c5e923161fcab52c40d0e4a19fab51c5f327d15a860c5889aad3f0d9c402569d82b65a6e097818cad33144c2c68652ad2f46f42d09012881f23dc20755118bde49ea7c5c511008915ee2bd8ca3164215ecb3a8ab5162e19ac39a95110d3e2a7c0d181bd1f162a1a0a7c2ad2a66359c0a7807d16715a5602f86231c7554de6c58a64a5bb1cfc615c5f30ff515ee6158b2325ba2a7c59096752a6e15ec58b866b2d2a0bcc15a968ead2b2a1ca869685131d15ee96e8a9f055a30ac5908b23163a2c3c4f989cf14621bfc53687d71862263c1cd8399188a418c2bd875b10924a448348adb2d2717a42f38d468af72c3c0e78a9f055a1f5c4c68b4705da26545c08c3107320e6c4e78a310d66109c2bd954915d515ee057852f0c3a16342bd569181664492a1dc34128755a3e0e1866b21de1a7ab46c6910e6e4a62b45c09f05bd5a2633286ac964f14b459356878b0611c42be5685992231149738075177126be21889af10d530ae96e9675162e19ac3968d7718555a0e218941698572c8c54f872d0cd659d454382a9068e1a7c5908a87034630aab33c52d014a599ab3cc825122e59e2b40c81d128559ee0ab967aacff0d1c1548316acfb44cc4264251839a0942b3dc14d01b159e622e845f095213fab3bc52d0bde56cab3ac68f033559c654b834714fd4b76a888691162e1cdc89a92dd021e0acc94e9563066a1c24b3852ddaa222c5c89a87390e6e2c8408792dd27f255acb3887092ce70adc19a56718bae1f3cb37c21d06695036a0685d50f9e1c2419a52dd8e324b72b36c1390cb159a61b1823b065d4b763eb898f16462ad496e8a86ac774f54696450583361a7c0de819b0d3e59a43739511032206ec28281912c760ea41d183232a360a7489e877109c21ef2b1dc18f056e0cdc08781112c3e59b403186352c7559b63b9829304e959ae31a8b8aacd3066c34f96692a21141615b8335065e043c1d483a32a36011414e87710a0a1ef2b34c6212ad608f440683a90756319403145518aa21feaa88d511162e19ac15b931d043a59a424c849b0e2206ec022878b021e544ca645669a63a08740d0849b0e2209c43c55667a7aa157ab32d56b2cc1598e1b18ea51dfd598632c847d0cad54460cd86e7162e19ac6bb866b2ca6596c031811129920e34a88541585ea5052b2fc519176d59763e78336acb71da48bd5659a81a55ae2f8956aacaf16449b85655a62e160ab29c49b0ece1c3aa6bc39f29ad59462f78556ac9f0714aa04289909222ac144564d90362292627c2a7039e313ab25c5912145532e5868a6b163e532c542561f84860e2aa98c7d7131e301c5698d7d15c54996622926516290a8ea988a408337587c1518d090335)) (q (ReplayFast.packedGroup 6 0x55d404a8a9f06762e1a9ebcb1d156a2c3c2f9819b204e5b1454387d9133220bc4c68b47131e3244644965115b62c144f989cf1462032caba8a9f05520cec7cf93d7170e023c2f6871d107e21ec6a68d672d5305240bb564bab2646f2af8c5f30336409ca2955758be6066c81393ee8bdb19842f654ef968a17fc5ae87fe8bdb2ebc925867e807b1f5c4c78c91180e02542f687c30f8a00f22f6c7d7131e301c6448d7b0cfe06ac2f65487872e24322f6c40d249600dc2f68b62a8b717f49f687fca0eb0bfc01085f30316169cb3090750c464aa29d1c5fd0ff54e063308d7aa5c7028484d52a7968a200a923c0412d8a0dfc16b82dd03de04c42ea86730e120682919c5a705f2027c0c38ecea04f14344ff4df5a7464e826b7c94d281d170659087d507062c742bd8b0516461c6c5878661139e28c42d7898f191217046379027164615ec5828b0f07062c744c78c8918de170438d866113e6273c51885af057235bc1db8c450fe21fbc117812b095e365c2f54d6f9ade2bac591857b160a2c3c1c18b1d131e322463781a30cc25a9c4cc882f132e320c4c68cdf132a2e046ed8c450e3627cc4e78a3116421bdc22686f903be2ad46c88df5153e2b6c7e196a517a248cc5288a23248e3e8c2b580b701664a9c9c08072a54f351c41f884912261d7427e9102a48f11342d78611247e08846aa81712cc948fe6a3883f127a20d430c801f2cf548ce17c85a7004248fc3088fa30ad602bc213923301e948fe2d382f9092a4a7a8bbcc450fe2288c1a995c09adf15ec5828b0f0cc2263c6448b2307062c7463785c10e36273c51885af1ade409e54381ab188a1fc43f78359057612bc8bb85ea9adf15ec1c186f716462c145878b1d191231bc33085c10e3627cc4e78a310df20ae46b783b7204e2b6cb528d97988a1fc43f7822f0bd20d6c6cb8d469adf15ec1c186f70c3a2c145918b1d188a1c6c37c8ab51b2237d454f92091add477e15f8682a2230ad4a378ee7290e53d2813d111204d46760ea945a927700dc2f6c93b0bd9444620a9650a04f0ad40da92e29cbf08740d04df58b3217bc29696772136155c0528df49adf0acc297858d036a174c24a810f253a533a5c4c13702720b622b8ca391476317452744958be214343294383892a5c5458785710de62b24590838315b6184430e8e5f15d515c62bd8b21092a29b458287db131e15c46768ab48b7f38cc3fd4571ad462a1c648897f2e522a7a24ac4950de62b2459183830c2215ec5828b21161e18745758e5f15b635bc54f85bf0fb617bc29686f315922c3c30e8aeb086218444c7898d1922337c69e85710f8e02bc5c48a87068e409c1628a51010a16746794d6f892a0e0c30f862300c60a443798b210c3a18442bd8b05161e19842df87db073e2b245878aeb086226544c68b8120ce35bc3ac81c904ea086c58b4e5f91a6083a2dfc49507061bcc5648b0f0c3a2bac5908b230c2215ec5828661156a16fc72f87d5131e26346448cdf2d4e34f428b87c71f862e24543835129252e2657595b32221125659183830af62c8437e8a6d17122a7c8ce8b05161e198430e861f0c46144c03191df2d522bac58789f3139e28c42d78adb1f861f6c330898f132a26344cb8c89188a24cc5c08cdf1ffa5a9499e82b1092a10143fa834b248d46765c48a9f164615ec37e8383160a2c3c3308b21156a55943eb8341134a263c4ca898d132e1fcc3f88c891702337c39396a70c3a59445758a9f161e27cc4e78a310b5e2b6c7e18494971346742bd86fd07062c8430f86230a26018c14991df14da2c145878b89150e2fd46e051df85261c6458b87690f792e2630f862300c60e7c5828b0f0cc20d845c487d9084e26545c08ddea33b15ec37e8383160a2c3c3308b210fae263c64496a716421f5c4c78ab51646594430f862300c618745758b050cc22b6c58b96fb23be4a748ce51df960a3224b528c91180e29b44f989cf14622a1ca7791df0a7248fa8cec2b32df6086c19a93890b9a043cb8845bf8c3e188c03185bf0bea55acb888b16871320141f3818519550e0e1c48ced07053b9e2d092a687133b9caf88a9f16460e0c2bd8b05164217bca8886fd15920e24543902721462942813c2a9068e17bc2968b0f0cc227cc4e78a310fb6263c6448c9112665a9c6b693d721aa353c1628d47010a20542ac85230b0a2baa1c4d02707122c5a813d6df185a06240898c269dcf409c56d95f1153e2c8c1c1857b160a2c3c3308b210b5e3b9c3798ac90816467454382a92aea592c57597131dc155d654f8a8705520d1c56d90b314a146762bd85af07062c8caf88a9f204e3b9c58b96fb2aea5044022818918593b9e56d8b05161e198459089f3139e28c437e8a6d2cc2144c0c5865314a216345758fc30fb6263c4ca898d132e32246038b8119be5a947fe84951dce35f420280932906351a24ac66112660ac464496a50bd2351c6978d97092a2052813d5f1153e2c8c59085db233a2a1c81387d4a9073de4a418814a33b0e0c2f89411233a5c5c58b519d870657c454f857b160a2c3c3308b210dfa144c8ce818b0c9a008c3ed898f132a32245c096a70906109c6ef519d8cb616343ec8fc3233957c61c18b172e564fe4a12c7312db506560ca81912db10e0e1c196ad162d365e202853512660ac440a470babd629b21c1c57b160a) (q (ReplayFast.packedGroup 6 0x59d403196652e7344d438185f52e715996335869f032206ec38a8499008a05f4b32573f8cd61a7c0c881c50e2a1264b5a44718ef6126c486956b08e13b763bd8edcae7b55ac42785d0ae7700f4073866b2cea531cab593372e561df403181b70d3e44d43819739821a17529d8c4f127615bae38681a0aa7b1c6489a87030fde04342ed85d4aa4714b4b7594c783823e528bbd177160d1a2e3e6868b05ad47fe3f787190d3e070cab04df985e65a3a486c49b1299039e02b803d0dee531c0738b0d160619846fc9735121937e6b9c8b02921b1f54486898c81cf00f402b86f70df25cacb9d87d52e6a531c0ef898f188a039ca9191ff0efa018c0c196652cc20a542ed8df8aa4709cca9e40e78b5e039ca91573b80be1dec27695190faa263c62287ef0bb6598489e812f2e3d5cae404803ca98f17bc61394c72cc2056cb955735ae6a2032b9cc7d5131a19849eb890cae6f0cec7f7573584e614bc85c8b992762018a9d2c2ad2749548e5848afb15562a5438d8c1d1b21039e6cb898f132a2e046228c8901cd365e4e18a1915fe548c54940e78cc232c4b9a96af01ce5cc438d8c6f267a364497384af140a365c55140e7988a5cd454c8a89167e31146448a9914024d0c63787f101ce4cf2aa9d5532e6b1fbc3f993430e360d04557573385e606d416f5731a9fa3ce25b6c49916d95cbe1d2953d874e018a27ac29507b911c6283805f09ea44f4b8f84712a795cb654c8d91155d243654e8ad9121a2ba2b95c52d0bde309c2cc8559a98a1562b94c041098e5c7a282cad915d2350454240578a0a00f402b96752b062c4ab7bc77325bb0e9440747a388621546af58b831ac5141602b92dd0aa21414310803c8aa31cfc2a8450580ae4b7401e866d0a0a1e8c40456538cd6594a96ec03d0c42015c96e803d2dee2032b92c5d30cb25c5e0ad812f02255c2e0ad94c4adef015cb3a803d2b062c5401e8057264e5bdab82c5110a16127ab7bd6752b061f544c78c4526d620243d487730cb25af60af83aca2ef45dc53287c51861442656896412211560e3b2872d24c94ea62f78d2ca6d7176caa34d2d9a5a46f40b294c4a4cb19ac4c287109adf126c6b750e19682594a02bc03d0c42015c813cce71625243628c82ad10ed015e01e80572dee409c71c8621121a0e8c4078759160e2b8c3ea899517024384667970b14c9243601e890d2dee409c8ffce3922ef2b4c57187d526d62a5a4c4c98d168e26545c0898f039e0ab44c450e1ad7a203a486c03d00ae14b4b7b902715fa2c1c57186210bde54442e88ac120b21f544ca8b811a861d6483a880f074657c23daca1d2e0a2822073c4af045e04ac1ad91770bd5015e01e80e721c247fc3da96f7204e38e43c78afd160e28844f589c7155a2b4c57187d5162a14644c78995131a32246228b8119be5a945e8805715821bcc4868a650bb63ff4ac1840514464ea49ec40578a3210c46a1840b1a7e1ac412e875f2b761c9c02b51ffa9362d7c93f47b5a1c2039c01e852d0c4217bc61395112b661744088810f0dfa063432c87af0f5212d4407929d008a0cb40df87b4a1c300f4073902721c21f5c4c79729121a176c93250e1a1c200f4b7b90270f1e16bc37e81df1c722bf45838a7f1442271c5698ac115c61f54967840b0a3210c44c789950356560cadd8c89180e340469f8ded23fe24ea870d7170de65c548705717807a5c5429690270c4217bc2e89059162a29fc5568351054e524ab89d713157943868138b1514fe2ab41a890e09f131ac4171887681cf00f407386210be63e22b89cafb159e083c56f5711956e2ae453985192e495bfe54a8a8f151653dc69e55d595a22b2c6a18ab6a427017c0308771075a203a7c4c8090f461fea073d027007a039c379890d0bb65752486c5130c425984b0485a72cd644e4020812f1c75039e01e96f7242618848138e390faa263c4ca898d17022d1c66f80e7161a2c0c54e8ad9158e2ba428c8bd11a861d6448640e7a42600f4b7b87d5131e311437e8621204e38e4aa385db1f125bfc2e985d50f9e2024b35849f0f525364b0486590b5a039ca9456ff807a409c31092132dee1f544c78c452a8e176cb7f880f0f52582432c85ad025e060408956ff81f22a5c466838d1ca60ab418c4f89931e3114aa385db131a3e242e98517269e21da7c4cc452a8e233407c934f126653dc7c49666adef14bc74493d7217259acb43c77300c5484e01e86210a5a17bc61395110ba241642af94c502ca056c909880e921b28b44f889cd101e0e34486565594c22aa4af58a92a17318c40b481652caa1762486c2ad21722432b2ad6872ca95b7e31085f52dab062432c56c985fe0f92b53c3a91e39599eaaa87f0aa035404af8c52d0ba653142af4e2b8ce61c44387819d1c5555d601f9666a7af18c44045075874e18dc4075027807a2e1e3b285c18c4220222bdcb811bb61d7450b824f0f31147e38e8d47058e3de433e853e8707023c925403d8af62c14587866107062c844f989cf1462170437b86f90be6147c83a8cb714a22a1c3eb898f19125a9cb288adb162e1fac2d795f10e322d1408b803c8a3f2c5c2bd8b05161e19841c18b2113e628c42e086f7170e1c645a28117204e2a1c3ec898f19125a9cb288adb0bda0aac28f50279bea17025c3cab50be6066cb28902715b65b1454393d714a2) (ReplayFast.packedGroup 6 0x1c6c7a54b319662387a46fd3a911be339c58753a981024ea404086e311be339c5828661153e1bbc56486f114da2b6cb7d93a31f86533ca9e8a86a99f2bac2188fc315b62c143308a6d2c0a533ab8dc0a305fa168c8a8570b9b86256ab40d1571a6559966ab80b92e3624bab26ca5d14ee0aa46d6514b855a452ab0ec8ef11d9581617b94111965573e52d964116d6587451f559b8dde1bc40138303031616a407a865b255205a4ae7553d855206a443b894f1761548e2fa80aca5af062c2d480f5255205a41f04cb3881632cc1528877129e24645d892d70a7d32ce20582d905ae02140d18cb2a99f154455a4cd7980e335c6c253af881653c246fc0810de21b8c37793a311be4ea629685ef184e166cb02970b0ab5335e66b853e91bf237c57153a38b1e14bc6468579262e1be246fcb071c722b4c5608a970a3210c446f8a64a5bb017c02085f1092e5c7a3d1ca9d158e29ac3d18ab2a4bb2324ba152478ef65cba8ffc23d04860f8a8b1c2ad0cc2146442c87c921222e0420684050d5a1abc21b81d1170a023459a4e618a5a17e47305075ae8e2022833c74927453e869d4880e99af04a449d4b698a225042486d74520e9237e15680e79fae358a040c0e701022c4a37cc5d1275e1762040c0812cea039c54d805716322c2c33586f90e6a328c34f8ab1037a2a0c19d9665129629a237cc05701ce00f458f86f92e561dec3be8063233e572237cc0e70df214bc57387cf163e02043359675161600f437681b7158a1a7c218972b0eb21dec3be870500c60684a9e81c9134a257435946f9810259d401e88df1686174c2e884990df21df4031810d16d11be601e88df0ba212642e98b430df20204acd9135021a4b7403148df8df2039c58f80810cd659d454d8057007a176c46f877b0efa018c48686ff2e725cfc34f8a83034632a2486c6f9007a039c46f877b0efa018c1d381450eb2176c54d8b1f010259d402b8b19161627bc4e585af0dda548c5628ad7121a2b9c28c84311dfa2a0c8b18cd7055226944cf84f9123a23ac833861916c61994b404cd78a322a6c51489ef13962a0c8b182a9134a269c48e88eb1bb635f450d8b630cca08b45a7490d9d1200f246fc0810df200f446f890d20ea018a486d2dd0079237e335890d2ad51be60409675007a237c3bd877d00c61be42e985d1021a12645b4c04513ff06ec7ca48df81ce2ac458f8a9b007a1be45a185d30ba203e424c94630e32566a37cc0812cea1be40738b1f00ae572237cd4c72ad502060738b1301025cac01e877b0efa1bde8cf80628103039c58980e715625cac58080570dee1be454d8b19161600f43be808119ae1f2c3e7852d0a5e2b5c5738df511be06d49238b45299e066cb62833924ba0ab41c7849913fe1c542ea847f040e065c07c81fb062a0be44678a4d11862dd246fcae70efa1dec031814515621d643308a9b145227bc4e58a8305520cec1c788df16d24494356895b12c6322464888c91b9a3e7c93681a30bda072438c81a11006395caed4df596be170c39e905a99af02046fa97350102039cb95803d0efa1dec031814515622c2c580866100ae1be40ef86f715362c6451489ef13962a0c154964d15ce335c2fc8b5f15ae088428c8fa111da1f244998877212225e447788bd1192256c4a7840d1f3e2f449b94cd795622a0c19d82a90efa1dec03181450eb2198451489ef1396174c2e8810d09321c0c022819b044247fc1c788df15ae2da48928cd70d5a1014206895b103632447cf8840ae6b02046fa87190336039c5588b0b1602198402b86f715362a0c154964d2e6a174c07c91ff15ae3e841c788cf2a655cd60738ab101022a0cb268b0b00ae2c645738a9b06760aa4580871f0cc216bc2ed85f915ae3e841c78fc1119e238ca99831716d2025c40f48df84fa07441e08a171766237ab26d72b2e6a00f2040c0e715622c2c580866100ae2a6c58c8b1f0e3636441a089a5133e30ac4a988cb18de020433f4383812e0e0a5b4c0bd011e2da2acdd59b2b3d3d2e6c88f4b13492db63e585c316da261aa31c2ad068236441c79462810327bc4e582ad071e0c6418b88eb1fd60fb4040964c9f433e845734c2b84fa1d744ba40e780ae00f40738c2b2b995d5e3a581bb0d3d5d560e2869eaea726345a39742aea30e3c54b574f89da127aba6c7dd131a2d1cba18a96ae972c24ba4caaf2bd6299aba1cb07155a57ac532574198aa200c34f824307015cee5a396bb95c62dd452455cd8be62024ba28d79101a496c99984ed0ba935861c78d609857039c02b95cd0df21cd4615569782660112ae6c0e72b9a59d4b32c7350cd606dc34f55cd81ce015c01e86f70be6598440497170baa4e6e38187faa3ff5a5cb7a481f87820f0c1268147103d45de25796ba9d6729ec3308a7c88e32abc19d8a8081cf00f402b8eb30dfe5cac073847120d25cd4406838d22ed3ace2388b1500ae11c4b95974501ce1bb4b3a97410f961f3c75981c323fe517cae685d509da1e1a759d7452e7614bc54b87cf0f963acc9cd878709ce47fc7704eb38f9659940db8eb2ae83039cb3a84712e861f4454b82b52e815d1e9d893331d115d1602f805d0f0d5d0e33680e6ae831f544c7968514fd47fe2ed8c1d23fd5cee2f795f0accb340c4d29666aa5f017ca974471807a5cac3be80e70cd6015cb9d86ff08e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fecb0187872e8a29948d684ed09ce5b7cb8f85db14fe2b8c99283471c1f383c545532595a624849928a3c9ff702043748e2b117e202413987590dd659d43bd96371ff62a2c0318e0f02be16a49e34ffb8dd622fc404877b1ff619ac13986e90dee0eb4b9c815f0d3e068c0c887150932145432c85db19513fee5378a531ff65554b055325ad0229224a4c94924d9455e4908a4896632cc404084090dd24e8a598c081081259d46f58b230d16020420486eb0dd2009c46f8b3122ae581a598d34f150e2a7c56d8b3115d5455e2d4818b06064f1c02f92a896630d1cab78ac914da455c528440988122cc483ac5ef2ca211dc32c8c2702b6540279fd4cf1629053e1c7814e96631024040852d0bde37aca809059202d102646f8b31081238ae297907488131a2c9a78b3111be020420486f51c562a745818a6b150a073c58a94cf156630fc7274e2b81021bd47158aff15fa533cafd4e2b81021bd49a4934f1c561c6c79f880d10120e343ac93250e36198437a93310a32424447588771266169424a800d119e26944a7895b2d6a31bcb5782212c220d1c6648dc10fea27e42f4916301fe492a998ca77243e297279fca8d14ea487c52d4e2b8cc22a646c08f3e88132cc446f85af081227345168b1b16062b645638ae91b02335a204c8df0d164d3c598808108122b3c5498abd14f62b7c1a38afd299e22fca9788090efa0eb40af93c70b5229145a5c0b91ab51026598868b11be4cc4a7e871b08122a3c5468a8b081636049a944098cc238acaaa871b269e26f450689e114ea2a8c55b8b3f28c62694a9090f925e201e408d840108122d2aa7ecd812e214cc6598868b11be20243ac97110e364cc4547973115194cc646f868b166220243ac97110e3620341d383a5269e1bdc27684e72dbe5c7c2ed92b51c4e29dc55c83471ae335c470f4e278cc214649a888eb1c4e29ca95aca752baa0d1c95a5325abde4cc438d8e6f14aa2a248a48a6e9cdf4c9428c95550e361984b338e6f134a254c4ae88eb18de1abc15481e114a54cc63308a9929fa299c5408aaf05524cc2b88c66115322b94a7e8ac31502350c1548fd6a64b29dc1549324abdf2b54af78a8c9c571c6c3309667134a267c4a98e1f2e212cc604097690dea38ac5985539aece2a7a598c68b11be0204a9c8b23269e5db4bb58b30aedb2c14330871b15b62b247e1840b21215dae5728ad515fe2b0c330840b2e5652a40c584f70cb154e629785d30ba24c5ca9c57698d16237c5918a9f163a5d9e5828a6d29e7266c54354a7963a2c8c54f94f3160938ae7158b16a6832b9456a8aff26a22b0a715c5db0d16237c04094a70dea4e8c9a08301294e237c34585db01021bd49d193412ece19cc7155341960a19849a08b2296632a7c5988b04ab63017cad84e2b81021bd446f956b052a1f443f285a90c9a00941f382471c555d9eab585db0b5e145c5b685c30eb2416c38c9767139a28b458d8b0315b22b1c66b8ae8aecf4d3c9a595e98cc22c12715c19d032638ac0cc871509da07ec133878aa6832a7caf489a512a64d041548fc311d54d069a08a7a8a0b14145275765898e1d5abb1cac925b62baab00c71b243d529e34585db150e2c8c54f8b052c0229b2345c0810d16529cbb0d6751bd55d7e3368e1aac072034404952f266557eeafd8a92a94f1a2c04088df2c061d3476ac19b1bd714b42f7859b0aad1a2ea5380811bd659d446f975f117e2024999974509ce13b4a9792dd2dbe0bdc6499411008a5c7c34581c50c9a3b5434f575fa94e37acb3a866b117e20243be877b0dee0eb4baed7391aed5d6e0e79664ac6f2a645728a6729c2533c0e786b32c6e2abaa53d4a7162d5d6627084b50a29529e6f594a70cd614bc70d5509818a160aa53c0811bd61bac37496752a1244d4a539647056a0bdcb464e0f951e53dc52a8a390862073c6ab8e0f0d654c1615a9304a94f0bf42d4809f030e529aa84c66b1aed37ae6f59509217314bc46f9075901a41d440490b92672512aba3d3290af15cfe2058ac8aa1337ac58b852f1df908f611e823f05b937ae46f80810b5e37ac54e89cd145a2c6c5818ad915d2198459188090eb2335c56386f50b4a29ac6498ab3280b58dc6d94cd78a32102c6a1935312b61c7c38e8cd69bd7237c6f5874d03365424190c081117e2024ba2933317324b7427384ed06420bec3f2952f28225b7c022971f052a19341f343218df650142d28320aa132c5c6f5c08111be37ac57f8acf15262b7c28c8b05117e533c1c68aa906820ab44a58a610dea0bec55e8bad076310c452280b9076137ae04088df0cc237ac37a82fb2a1222fc5d688090eb21df43bd86f7075a0514b95871b1bba26ec5479731a6aa2a2a4ddc71b2e6226ec4ef8a0915722a848b183412e6b0a0c4ba57318e36387c2058b7726a6269c6c88aa49bbb1c6c5468aa32baa37746c8572b95322b94a7e94e11496355cb98892696632c7438d8adb15922cc455a550991be2a7c0408deb0dea198458e871b15b63f0c564840b2a1158160208043093217c4b9e971e9bd7198446f80810df61694b0288bf192620243ac877d075a057cb30865b0bb613dc6f58a992686295454489599b1625646d94deb8cc23cfc38d8deaac0b020446f86fb2c0e54f62d28c929e7f299cb988f3ea99f2034923d24710114ea63bd80629e97) (ReplayFast.packedGroup 6 0xc8295ac66b0e5a44a634b91290d312d2e04092b524522bac9a787e30fc216a418391db26262a245518a3b154229c4aaa8b4aa6274d3c54f955515b629246b488c1192234cc53f52b5810222fc67388090fc21f8cb3587730b4a16a41d6830702ca1bdc3e5947ea48f19ac39691e5837a1a628edc66b0e5a391a67dc095222e33ec978514b837a2e9a894d5352045429e18287e29faf0bf48254e27aa5e20426eecd331491087e406808110121dc43b98ce71c9a07746ee87cb0f9e06f45d4821f034137760b286f78ba64d342ec432186421bdc3498b228def0c8457486f7164535c628c86611fad1bde1908b0d16062b6454e80810fc216a4b058a4e8d2714bc243c58f076315f4994935a86430c842c7961086431a4c04083b106422bec2438aff15260ab4bb694cf15f9121e2438b0486430ec4349808106422a545469343153e2a3c40484870eb25cc2190c32107621bdc58349bb8b523d6a37bc6f7161d24061568347222d1bde92388be864319841d886930102240419087e905ee0c0c9a7972b2eda22fc40483a52ab6139c37b43218cc202042d4972b0e36452c45f8809074a1d6437b84ed09ce5b7c19085db179e4d3c83a92b51c4e0d1c6b88d10920319841d88693010216943f482f706024d3c2438fc3150e1f24a9c88bd1306299a243c5a50fd20c0c1808023117e34648d79559090d0ec648089bb15f62b7c28c8ddd15260ab419483b09bbb1a4c57f8afb01021fa45548a932bf60ab4194830505f6291453d8b751186476a4ddc9010d2602044dd8a9526862a7c54788090eb24d549148a8a937724043498ddd137627144f48a1d16122aac5708abf0e36146420592db1b2217a42f389a512a624747d6867f0a7e1f143318e6f9b22267c4658341071e518c18b807923c926ee6ee89010d2602044dd85a91cdd26ee330972b229622fc404875904e626ec0a283ac9cdf1fa418282fd187e529c40487591cdd35a61568d689bbb1694b084cb18e362c72480c69301022a345688acf15aa2a8c330871b15b60d0440487f10eb226944d38ddd12a625746ed85a50cfe1ab43cb83fd084e13dc240469381024e8ca80869326ae0bdc180830318464d3c4808a9315be29ec5228abd01720d1c6ad4901a69e226c48094f714de295451c8c11151524063308901157229dc8538a5c9203198428c8877126653f44a788b31202249c4ad95ef2d4a32c43da907d17a24c4ca528a59205e29ca44dcae114fa298c52394ed157d1a4e0408c23274654048948a95152653dc544866126ce16a417e8305113629bc9a78a550d262a2a9b3ca89151e2a540408a392a422a2c2d2851326ce196c45f88092cd6057cb435521881610c41de8d5714aa249c17d8c0718be29ba894d129161e339c5835129a7465404040912915522b7c1c782ad0a320ec4a9083051136298455e84310aa238e46738b04aa432b7c28c83b1148a02e45ba88c1118e24cc4778e390ade339c218936715790ec62d285a907622af2894d5212c21226e289889b0ca603acaac9128ac2302043f053678a26196c329813b2ad6063402f805d26ce1f043df87330f1954863309501010216942d495212296339c57155218b4a16a4a9086612296582e45f838d055a57be28c8661255557566d68a5cab1f02541a382a90a3221dc48c899f1166317c973867d059155be218975aaa570a6c101818f0409548615694fca2973f0c5648aeb14a210c48a5550195b6339c56954fd8cc228f452085191faf3f5c98953a381021f8a9b4ca51012a0b144598fc310ed4d065678a7515aa266c52d5331a27e2cfa992c2ad222657aa98ac24300894c4e28c866110b22ddc2058d43295219fc3ac9368815304c40544b7f854a1f1c5bf82d8a333198420588dea173131c25f87c0a14f0d1c6d6507594fa29d453d8a7726a229ca833d341161130fe5338a9916122bfc5408aaf187e5d227fdc53d1f9f0254524468b848a1ff2040c0810d1617cc6bc90670ff61cd462a8fa7826604e471d85d509c21962715cfcf20ce448a345c0810d1617cc6bc87fb2cda091c5018e5707021d4409981390baa196424d96610a29280e6bc85f31f4e30645c884c105165c7a46fd0a70a751a2e04084098be635e43fd912309761304145972886435414b8f408181020c84bb088df064202042f7859b1bd641d482c819b098a54acac7432188122c3454a88df16120204345832114fa0aa41a38a032cea1bac53188bf071a20241398b070cd61dec0319739233e1a7c55581a316630a1464a4a0388122a54586832114fa0d1c154868b01022b4446f8afb117e202450186f5157e38ac2058ae126262024139806302be4f1c2d49117148d280e34588bf101209cc3ac8409161a237c5848afb0e360c8453e8a63241e2aac8cf931486431a2c20483212cea22fc4048273160e19ac3bd975d00c50c86040868b08122c3454a88df16122bec85c871b16620bec45f8bad148e280c3a6819b0641280e4048273071a2b843bd8063055a02e41d38aab14063642598c409161a237c5848afb0e361a2c0408a950df6298c2d2880919261d64a1d8aaa8d172c3c204c081081259d46f588df010210243748b311c561bac45f838d10121d643458a9d158e29ac5748431039e4664359468b91be020420486e9166238ac34586eb269e22fc40482730eb2)) (q (ReplayFast.packedGroup 6 0x20b627388088f3b1aa42b740ff843e0204585879d01fe31042d78661160241c458f8b130cca197c5908b1915360d1c5738ad70a3227bc4e585af105a032c0c58a03134a2414494895d1a72195c32c85a709ee2b14218820f0ade117c0ab80bd103620544a088330c32006c26f89549a7317d4ab591351dba5cbc8ff8698905b0d1c1548ae715ae146451489cb149a0254699882d0172360c74288b30bce17a44c9839919be1c8c8c24cd787b61f02620c65f0cc22c04b308b12969f176cab5853d16c608845a740ff8f3a087c07f8b011a3e087c07f8b010f3a2b9c56b8b1f16262c843358a9b0552146443b899f068e280e3f887191dba5cbc40642c9812a317c98482c881ff1e7410f8a9b010203fc5018c4081ff0aa45738ad70a322c2c4f78a2913962c7c1a388770f922164499894f133e23244688b81124e335c58c871b2d4a4a443fa85e9107e17b45e894a5017a0bc40e88cc901fe2cd266bcad715ce146443b88b31ae22b14b508d3314991e7610f8b0b0f3a17cc66b86611a71335e3ce85f3043e335c69ccb0116261cd43fd4cd78f3a17cc3f5821f15362ac419d82a915ce2b5c5858a29139602042d78d3916322c4c59085c10eb21df43bd8cd700c62b140a28fdb149a025469988b9117632447e08b771702320c470917725221ab4a53893b2d2235627edc5a70302195a69cc5f306760aa428c8d7110ee2b1445985131a66194c2d38a4c8f3b087c8138b1f0f3a2ac2438c41700891e7610f8b0b1626198432f8a9b15ce2b5c28c89ef1452272c2d7968116321a9404b85e91a72288a352c6650a323f6c391828320c626944d3899f1252376c46586a50ade15ac43884df09a21e72438c1570c3224fc4a38871104a3fdc1c895328d4b1a940394fdba936179c7ed549b86760aa428c8d35134a267c48e892911962d8c40d8873114a24e47fb810902a615b27edc33b055214648c088231a8e22cc45b8875114220544658cdf134a24e47fb8fdb2492526ab40c21f16020204b30d661164146066a391811029598639687650f6e1c3c93285132a69409e10f8ab1043e2b5c54d8b1f05522b9c28c8933124e1f244688877133e0cec4f78a29139616bc3f88c5d144612cc81391c31046351c43a88a12cc2526c9248ff71271526e19d87f118ba12cc154949b02a659b61c99532acc30aa428c8933124e1f244688fa31fee0e3ca995027843e409c58c549b8c3224fc4a3883f104a0e447ff5027a04e2c82a48c0970a794a4638f81ab175d39be0058e6ea36b418c9484e85854e46d23fcc7f91d094ee61ba93b880730adc01c547d85f251f2a09c51b28253d96a488f64a7af1dd49eb866f245e327c404863b2cc13486a4d8e5b27d1347e68f8d211831598e3ba88090c4219bc315880b02da598664c86cd00c609ac38b951309764e72a5ac2eb017e02f4a5a5373a4ea4dca737c2ad1cdd147e38f851e811b147404648f3a4ea23ca839c06d20e54f162c693c4ab2b3f9caca4e67a4ea399ab29c03f2db953c633a94f0a143166c8504937a4ea24daacdd59b13750a260358288a2cf002c8b354dd856e598aa16c67129b93a7e10e8e9ea83704fca1647f98ff2506a9e4c1cf279100e610e8038ac6f188cb9c5599873e56621e7c043079d547615b951ca8fb14aca3e52f185524bc2b05c2a71acd4b8e2ce92e2a22314ac88856038efa5a9aafdc2952e1955fe154957eaa871614aa153838a564e0a9c5c669271551d62b194749e0f19cc78346938c3a1a4aaf7c66d2ead55662fc96f4a8470ad4a1155558aaa34521f8c66907e14a1e0ad9286a513091c9445539817e3e8aa90c06900d60f227e3c7351f8d529e3ae92050d5d4a6e3ad8b3499db1984597440980f224e210fc081043e33b494d8d1d0be610246bc87fb1cae2d1409981390fc2175432c85a509361452894c66b0e6a44a29d1c7cb174d4d9e5658aa31ad228fa9b2caeb153e294455a8fc3055a444c6b4529b843e3e9e2f984091af21fec1238a031cae3e9c1c04ced843e5ab410f8ced2d4617cc6bc87fb1cae32ac09c81330cb2142c71d4ea190de0422190cea11595087e0408c230102087c5e783209e7f12ec34b4d6b8a4a35aa707c1bd2535362615a93ca9203130c34b482d905a37da190c21f0642240479f8b22920302044dd934f12022b2c5478a7714820d1c04a82c511662d1c57588bf18a20e3493349019b12383c54f8a8701022b6c9a783470cd626ec4808a5107fa025405c86971f82356c89a85db159206242d286569c1f2c5c6c4d365010226ec45f919f10121f843f18c51074a0f4c2d293a90eb2383c9a7933314fe139c6c493669c1f383c54a5367868e455c569536581024d9423ac9bb0cd61cb495a96530d2e1694289844b08ea50d29b2cb17233e5bdcb358062a62716ac9b24475a46a0a6c23a87c092032b6c543890114a12d2e1de8a6a843f087c5a5832126262c8a5a5c21f0642020491492b51629087e190821f169531d62d28c74843f087c0409229197e591c0e182fb2535087e45f880904e64c4c10f83ac99f70aa456d8cfb14a12d2e5a5936706424e8c54f94a715d5540634c94fd83463732a53ca8701024d3c56d866b2aaa33ec88390a714a14e8e58b936796964c4c190534d8cb25a6c2ea531381021f842d288bf101209ccb0183ad0cd65ce48944b4b9696) (ReplayFast.packedGroup 6 0x2b2458e8b051a7a4ab470f57719d0a2942b69c8b31b995a9e58b85c70c4640742e585c917424774a6448e7aece1a5c25d80448b8f2c5c2e38adb11ce5b4c1d0839f00c6126c98e96a717415b4e10e8673056e2b6cb668e6b2d4f1c643ac96d2ab030a9c69945c791ce171cac0849b2d465cac3e796b32c6b0e841cf8062ab034c74b5385d48b8f5a8c33585f52ad644d410a955d2b02171cb1a5647838a5912473c8e72c8e2c5c56d901d0f961f3c10e977123ba0ecc38b8e9f0b9e5c9abb8d4c91e3a173c3ac931d0e325b4e5878aeb15924d545825647962e591c2fa956b226a5b4cb955647ae56591c08785cf226a4c72b23d72b0f9e5a8c33588e70baa126c28a94c9295e0ecc10d95132e4e068489a81b7027219542d49646aecf1a74122869691cf239c58b4b6d82225d9c7f348e791ce017c02e878b28b62db408885d3043a1f3c74f833496db2db480e506f82be017ca82906f0ca95dae153904491cf5dacbb896470222017c375976d0be255ac0e093a311cd5dc6bb597712c8d2d2e5748b0d158e2d2c52757718cd61baca3f576f838a0b72bb6c1111fce174cb4a95350f963cfabb5c5a900be5da60c093c6aecf195425a96949de30c14778545b8be635e4a2d930b06e24fb42608b910cb2194c7f385a903195d7658e975b8e362c12babc041007e1d5aba5c9c713d6288442557499386279c50c884aac7358e435857398ff24c2a81ac6f120695cc615994df021e5c9eb938334ae5719b497f571f8f821edc133829cae272b645818ac7081653a280ec2b720395c4601b88f708215c3629785790afa4c5cb6e56f5ae962a62b6fcaa92bd6298281ac30520695b7686f85d8adaf090c0e3438b848e0e2a5cac24717295ad637a87e0a9df53bca2d5045a08a1fcab56c191065d3bee1538efaad4f043c89a504b8606412ab51c7372db552ce157881aa84b0acc339821d2d4652cc3b3806302220cd4a12929cad471da410d94b2ad37580c9f04b958eae5d945ca450f8a1e1f02736c7411cd95a260209688ad231a6434e84c52c8a5a2601f8752ad0319ac15981bd1cbd599e01f81c51751598637582fb27955936159929d253e0b640e2809f008957d634f819b0d314a5e94b875eabd30e5413e83c6abab10d4b444f7b8dc63deaac7c3952249552631b953d87562032a95cc452499526e13e8798a8b7516c3fd53e180c60eac9b4c11129914d9624d96d721c125be2d2896e99af087c310861119ae2c3a989c3e704ca0f82882c0bf2a91335e5758fc32a7a335a715c2930ed25c8c1f394112df639a266bcb051592198466b470b843e188454f902b0e1638ac10f8621220a3d2a923c2fb0dd6383a882cb170dc6491a7a5cb172c0e19ac17d86eb1b111c2e10f8621161e40ac10f86210e1617cc9d08b168e17087c3108aeb043e1884af491050a32087c310870b163a2ad45918f4b16091c2e882821f0c42146455a9365055a32fc49986f111821c2a882c21f0c422b6a815c21f0c422a1a7bdc66b20553bee5368a51204e073c05c8efa99af0ab49f04b7f948a2d3e6ca8da31ad122566038c45126622545bf47a3954a441452e46a58f462ba207fc0ff08ea1884590447581fe188423a8a9f0c42187c31186110d4a2d3c5874ca386021bd43f44b4f99462b6c33286610f862bac4f989cf14622c8c0318b05162e0d1c66b8cfb1592083c4938c071922286c5a78f7b0e6e44d428a81890cba16a4883cd8314a13dee32f95bd0932411c0d190f49a1b062c2d492a899f716947d44cd799ae3432352c6210d4a17cc3fd8b0f0cc23dec58246a58c422c3c2d786110c42198467d8d0d15b62bac4f98b1d139e28c455a8b231592083c3528927188a288a686cb05162e1b8c95a4cfb8cc2188432f861f0c4634345758ab516462c1419d86e919f63a048834d0d8cc2018c5828b170e5a343223ac0ff0c422c3c07f8621153e03fc3108611055211d42f987fb0ffe4c4c68e8c1909822b4c9b485a50cba0f643f253138be61fec3ff824706720ae41c08139027a2b6ca958fc315b60aa443b87c911662324989870b15694c4e15493132ad94da6571851911da23bc1078ac088eb03fc31084751645335e6b886ef2a0111d6311861f0c421844a4d8adb08ea335c9b4958f2a5754ac575558f8dd22c129b4c9bb26d154ae15485191b3a10c45645369868e0aa49b44cd785523f0c43b899f196332c49734475a9362b6c1548d7119ae2bac28c88ed11de083c23a86e30dde2af223ad5010a3223b46ce88ef08625c4c23a8ac0aa031694289923500464a8a6b8c9bb03160c0c2d491852a01335e1a382a919ae1bc43778d7114ba36b455c4d71855214646ce958f086228f266bc3470552335c0318d7115720094a5395d49ae3169468692350e3238d452e4cd7855214646b88877133e37dc97385db0e322b242d28513222a335c8e555018de2009c95454a7860254aaa4dcadb15d6146415482b916460d1c476887711de267c459820f2cce018c38c8ac91a1a2c5c58e871b160a1ba433595009a1b1bbc2898d0ca66b34cc522494185222502651cca31a3a38e22a5c063074a152a984c3a5266947fe79e8926a30b0c0c2d591caa0e3350452850279b2a294276ec3a528c134e6afa897e8a97152c4054c418cd61cb4a894a0395720cecb2649558de2429a4a0c6f10f71))) (q (q (ReplayFast.packedGroup 6 0x2c5cb5196c298eb0f5463a81ec9ae32c8c66bcb0f163a2ad45438a6d06a20a140e7894896db1da4591489b8c46057c5b6476995b62bac55a8a8714a20d4474245c7856e5c9a1eac31103da0e2c2e383d508920e2c0f685c707aa2b6c22685af03be2c3c57589cf14622c7455a8b0516462a1c528871b06a20a9c88b89212b02360c20685e9117222ec5bb8ddb19064a444fd923e8b8f0e2c18881ed0b8e0e2c0f685f30ffe1fec74083390e322c3c5828a87298629b22e3ce810893539c59143d58b4a17cc3ff837127da1434879438b99f607b2148d689071507b63e985c703da11d410f870b2056187c31182f725e6335c0318e2b152d07b62e381ed05220acc77a836105ee0b641ea80a903220cd21eac9bb25ae1bc4013429183da171c148838d07420e7c1ea9425004e4d940318efb1cfe142c3b48767220e112418f476994fe2b8c6a28a4887ab1b8c031850b0c3e0c7c3d98ed70e861d3cab5818924550c7e285861f0f7e0a641ea956b0cb10a462e381ed052201746b88eaf284a39fca5387590ed238e4560831f11364ebc4a78bb32ddd529e2e381ed05223abca12805d1ae23c74ac352b5840e09d218fcadf0a322b7c57d831f14f53abe14986e3195a5c3c0c4874f1d5e1f8273fca75054e529a18fc2a718750a462e3831f03da39fca12802726ca0a4403187672b0d3ab656f8abd15f6574c5304e7f8dc64ad43c6850b0c3e1ecc6568ed727f23ab43a747b3853255ac32c83db0fc50c7e2e381ed0f665094013831f1cfe4d94ac354a795962b4455b95cf159d112628590bd033655ac32c844903125c740225365ab36188c6864e7fadf65acc3e687cf1df64d94b16431f8f664a0c4dd8efb294e031c73f80630a161efc3db82990eaa125c18f54a79df64da4031850b220e1edaa12c6f1294e429c01247b38dc626eca12851127f21ecca5481911bcd1ece28893f90e861d3c3d9956b0312043c92b8142a953107472154258f7e1edc14c87410e9e55ac9fc8189021e02ac0a141ed8b8e07b4a128b16a81b4a7419192890976175242ac03f10a93f561598c73065e043c0c894de90ab0914b2241ed8b8e4a0c42a81ed06225c4c5878adb15922ad45828a8714da0d441538fd4863f112418f5107aca62d0277dc61f1d6b188c0314d0b95d22b645818ac7150a29aca768a4e971f2a8c5558aa515424d54554494195d22b645868b0326aa2b1a148c05f26d21e320f6c5c70de2429c01281ed0c3e188c031829112820bec3f482030c8a09c43df49418b8e1bc485381ed0c3e188c0318291004a25048ee87bf171b19143f0494185221bc494187e10c8a1efc15b828a83db171c37890a7004a07b4148894105f6075410149418b8e07b4148805d0de2429c012885525062e348ee94af128239a40ff81a3048a55ac0228755021e503419c8b0f15b62b245828a87081619846014b8d8b8e07b4148805d00c21bc4853802510aa4a0c3f08b8d021e5a745c78b410716342c990922b03fe0914ab54d0b8f7e13dc10b832f054a2b4c71c8b0f15d62b24582840b29512e3e4a08769162d2e365c78d0b2ad64a245c64d0b842e59742e94b8f85221bc44a087c104da0a2c3258b8f06650a2e02e806104da4c8419b832f03fe043cb0f41ed8b8e39342e386f1214e009494181ed0766018c2858eb50bea55ac14b8ed7047609141c581ff03320cba0f6c5c70de2017c088828b02be07b43c6864d0ca219643db87bf048255aa328c5110c965a52326c6f10fc107b62e3828b071a044437890a703da1cccab5864d281907b62e3828b0b8e1bc485388550fc21f8c328829703e207b4b9e87cb0f9e397a328c4212d620e3408887b90f82192c2e995db0f9e0cd4326c33915b62bacbb88a868517044402f86f1214e4da4063878d02de1f84326865105165a5425d87b690ab171c37188550c3e188c77d910700c65e0468591dd04ca09ac65687b90e864e22685d647021e02a43a783cf008a14446858cacac8f0acc6398337253a09846565107aefa171a77dc8550c46187c2e386e3214e00949238063052232b4bb685f5021e3bec19c87e10156191c0a14efb8b8e215437190a7248e184456d8aeb220e2a1a42ac5c70dc63bec42a80610a160eccb53977d1d6a17c42fa956b2c8e5dfab53c50b0dc6429c75a85f52ad61d3c14b8ed69d6b1964b4e818d0ba604e475a48558b8e3becb53977d2f06018c42a97318be217d4b23956a90ab21540de973090ab4a741b5851110a95e0ebbe97818dc65dfe18387e2aefb1b8c2d487e0ad4f5a9c37190a7004a018c1488cad2eda17d40878e3aaedb0a44371874f008a25040e0932103fd5a9e7bd95351a2a107428886530b524d3277dc6e300be01743f08efb2eda1e342fa864b0e9e1eda77dcf7b26d254d468a95048b8f1f4c2e384750e1640ac77d92ad99ae2a7a77dc7d308ea1c2c81582f7043e188cbbe93048b8f171c30f86232d4e3bec32185f12ad6018c146c28d2e1d3bee2e396a70c224c2c9568efb162d5df64dd8303031616a495486eb004d34361818d0c9df75a9cb5193f91df60acc77a82f71d0e56640e2942905b20114bbdc13707cd3beeb5396a327f2171c3088c51004e2c3c5758fc3150e3bec96bc30325ad5de61599726aeef19ac10a91350e295dd62d4915f2ee71bec3f052ad95b62c8c5878aeb1f86) (ReplayFast.packedGroup 6 0x172c931419583da19c40f6819505221b5c3b6850b096e1efc3db82412ad6196432985d50b521eccb4e429183da065491f805f28b64ab4297829118a60c9c36886dd297a1d340138d0d07961da4ac38ef5032206e49c4489b94f61c2e56f8ce1148917165758a8719c229421e5c2b70be255ac2e293f9220d0c9e15b81ed08ea1f8c3f0818f032e16949d184210e9a0c9c1e583d104920cd4ab5810f0ed20112193c475031e12dca6e956b1e7d0a4695681ed032a48fc030805f28b60a4436894bd0e9a1c2c1938769253a0ecc7ea4769892e3342193c1ed032a017c03092ad0e16516c91f82910da21d34a5e86dd0dbe0adc1d9876911365b5c0d083270baa13a427686cc91370adc19783310422043c2e78cd100891da63b48ea48e1755ac1d9910a85234ab415b81ed032a48fc030805f28b611d425b81d7031e065c1d983371d4a171444d870b05221a6244dc74d113610843b48cd125391da619c9519162a1fc44d289530ed1226e2d2843f0a0e1f9c996865501d6008a42ac40b1572350451e47698ed22b4a328c40b035229622e1cadb20e22baa145cacf1d5e4cd20cac1ed032a1b5c14582b71a46018c08886f70a5e1f8c3f085a50b52194442a84450d92065c19a83370796057c18386590be24a72145c6d70ec63df40f996590a5e170a0f9c2150e661c420cac1ed032a4ab429781f318a6226c36886dd088a2cc403195c32b325b5c1454b31856e01741d0878912dd226e73f85c38fc2169422241f3a55a14bc15b819503da07cc36e84450b860a2cae1805d02221e24b0d833485170adc0c7819105161b322e1d2ad0a5e07b40f986dd088a0654a2d86d12a321b7c15b83390b86570c02e878912de2b4c58a87f1134a254c3b4929d2c4217c444d476995fa5cfcad245c3867207b40f986dd28b60654368951903462c542e187f083e70adc0ca81ed03e61da4ae1805d02221e2419a81970d8d1da615b818f03221b1c145cfe7065d07ce95681ed0a5e065473f84450b4a1f9ca2d876903e64a741b582d1251e17c428695c32b2a3bcc24541f3aa320ce415b81f32dae570c02e878918ea0e3459887f1135620bc8158b1c83e70adc0eb80fb0f12099c7858fe703e60a2a3b4c5a528b607b438582910d321a5c0dd961f08c655ac09c86548b8726944a98ad31dca2bf2195c305175906560f6832b0dba58342978445032a018c3bc95b8832b07b4195960d0a5e1b74368945b25ae087415b811107420cd474f86bd0b860684a06836903290cae0f6945b25ae087415b92ad0a5e3fec1d08111066a0ce49b2832b0ed25034b6d929c8ed307b47fd815f02d20e342e1876916622a1c5828b1d156a454c5364b6d988a39ea598cb1b14d62a145818ab3261e0a9c59847699d462db22e1c15f02d20e340f68855004e170c2d4906f2a4603ba2e1c7691a150cae0f692d71ff6057c297832b2c6e169498e86990d2e170c0c7865508c61b229b2c21d056e4b5c7fd8111066a057c2978ba10d8a1b1c74f85c3088a063c67885a5269b118c32a52d7a6d237c2775c0411dd53f3e7e78a7ea47f126c91f52ad856e53940f6523f8eee2e828dcc06100be0eca883c211066940ae55a8f5d14d93fee4a08c9917321b1a7f3c2730f113cfe23a8ea527f2132427384e30d893b967d68ac09d5f0a9c53d4ead95b62b245438a6d14a230445824e7f8d921b1413887889be333dc78e4c758d8e076c0cb962892df1b34adc81972c45250636493210d8921562228b9e8e171b4433481bd2d210cae334844506562e9a25bc4ed09d21b1223ac6c709e21b22196c41727d90cae0c786c8843f175471d84b71e7d07b60f68621043e22fc1d588091732450ca2d832b0b4a1f843f286e90dde546c283877b0ca6196c3a685f5033606340758482865707b4310821f117e1c2c0f68621043e516c19588090eb222fc1d591430d265dd4196951b0ef613b42738e392a324d345c785db0be217d4ab590672c8a068c0df847512a625743408eac88eb25e4a9b43d5aa3238e41ea87f6865b188440487590756546c3bd84ed09ce54643a6934d171e25042ed956b20ea0d4492689a51356247445b882f15a60cb42ec85171ff50cb61c6832d06460f0413b94fd04910cae0f68621043e22fc23a832b0e1759aca8d447583da188410f88bf07560ea48a1880919b6018c27684e72e624d32195c1ed0c42087ca2d88bf0756450c40484750b52546c3bd84ed09ce4d34ab5832b0f9e171468a81bb04224a34148833486571764195866d0fa111d631088bf075220243f086eb03ba546c27386532ad65cac3e581bb1dfd1126271865a87ab37c457e438b886246e20f6cb1703da187410f852f203907b63e981ed071611d4385902b05ee25bc956438b83da0f541c591850dde540430f8cfb26ad0e2e1ea81ed0b4a328c1c582b31dea0d8417b959928520f9c16c8191031602a419a438b87aa3b940f685a519460c441c58449073e0e842d2896f2b4e0e7c1d0955b0a0e018a1c5c1ed07aa1694651973907160c4422443d583da169463f83d518ea2c5ca778eaf1cfe3f9c42a87569fcf17c424c8fe723ba2e8273fc6731cfd3abe33596a31cfe1ce4ab5938904361c247f383b29cff557410e96d898eb31d41ea8e7f1faa4a7458b96db0e322c3c58e8ab5160a29b433089591d0b1d6478e4e7f87aa)) (q (ReplayFast.packedGroup 6 0x2b142058b00a7b74dec174538f8cd24e3a9e6cba9038201129d7d1bf27330b8c3585389910a06b29b4c77310114d9621a84371faa2e142b65335867a0f041118314a5ef0cf441f52e98cd24f6a95ac75d142d44164c68cdf206244147d152ad9b222a32501ca0314ed3f5629287c71faa52d28cfc2772569427e37092f68ab31ffc2ac87fa82270a9c7f7405780ae044c3109510a1173ca438b506981b227d2779c3e301ca0f7a730d09f0bb1309e4fe908b13f12d0e3eb898f19124cf495641139de61884613805720d2398429685ef1686044c03186210bde015c2cc8c2702b6195a089c05d0efa467c08952ad9b2e2c0a94aca6b0e36299a946c70b14f5482e94493cca3932c0c6538b0c88f32ba452784791509044e02e96030225467e020803f0eae567a8c1c6ed27ed3bce02b852d0bde18842cc85d123063bcc2838652a307594402b51538da619a4bb3509f89d21bda774c2ff1dd13e860de928c9d070ea4b8c4b878cd21f42473c8e7152911a623481fe8e170ca438547ad8046121202bc057170e1eb273fc3a525291eb631080570a5a1eb4b0285ef16861454b924e278efa018a5f5ca8b1526350c547490d838a3e523d6c0572c064f843bd849b174118d60e48ca48327418c905937681d32c245f58a9480af18840c9852d0bde174498b95431cfe14b431085ef0ba2309c0c98635121a015c7138e832b525c5cb9295f10a221eb408683a7008a0f8c1b980e89d0714b42f785d11f42203c18f8ef29c4f5bdc1d181111c4e203a486c6211cfe14b42f785d1032624348c194d12be139fe31a8b131582064c3108e831cfe59dc58389c714422b8c5888aad14921f544ca898d17022d1c66f886b886202e46ab90d710d61f0c3e385250eb61ac45ba8fd5872e2ce2741c52d0bde1744b828c270bde582432c859d2d3939fe73f8193160e271c5108ae315822c4453f8aad0fb20d44153898f132a26347f78c9117022d1c66f808523b2426c2ce96bb149226bc05c90d50eb6435c9564e7f8c42398458a46318772456a102c297037e0812074d7150a5a174cb8b95f1237a155c086901301d218c2731c66d03761a62713c77100c5375e62a80451006090c34c4d6f9bae1f52696d4112edd2fae4e28a1d15564edc586496f97d61182473ca7d068e2c32318c3e12be60f922acce65213d127e88f87fe8327064c24f88e70c6215642f78e970cde14b45a185d31a5a0594b3a8ffa8ab3127c0c986311d2e239c296958b0bde5634613858502d21562473c7750cde18c42e58d6f16f6018a24fc1930c6214b4ac68c272a86058c2218ba3093e546c74141938a5a064c2f78621184e2d0c74b8165088a326498d41938a5a18840c9896f1c2617bc73085d10cd212dc77986972d12239a4b7c62112de14b42f785d120b234b440646b78ce24ba20c9c5ef0d6e59d429686690fa218844b785d11a5a064c4084b31963629ac6c58ab28327064cba784bb0d3d1ade3108e130c6a1adc2fc85db2c5d1ade31a86210a5a17442e987011012203435b8165166125be4b7876b0b8125be296972b12de18d438086210a5a17bc61385d1022219c4598cb3103ae1dfc8e4496f8c4214b42f78c270ba204444b78671096d33461a88fee8df30764a364637a7f20cba31ac6350b3e3d0c8a946358d2618d224fc6f9093e1bdc02093948c6b454c73f852d19a2467c31a87751c4e1114a164635a2a618d431b8b3099a3454c73f852d1cc619a436887d11faa3344713844503321b22668c6350c6e3342731cdeb0a5a562c6f58e630c6e4d9420f94990082044a731d153266a325c6f58e63266a1f82731c19b1cc61d329b2c5f7083d4cd68a98dfb0fbe3a8caa484450ce2250297bc1d90d9508de159954106d208dc19a52df888a1b12713c77f1c4d4b5e1a8976aa55b2ce474c5279810a176c2ad52638cc20a9c6b181a92e1546ce335939ea35f01e440f5153a2a63f567ea919f8a5a40724bbc71b12ed454e2cd86212c211a3682c871320b21a3438b4fd58a5a3f5431a880909da17bc2e851458b46457a885cdf10f8e0ef2838caab14762a945508df114ad1a963528b0ca0df57fc54a4fd58a5a17bc6f5862125ed3cfe73195589d4b167cb5a4ea38c6a327274fc3a523352f4e3748bd29cff17bc2cd8621117e46bc6fd4e699be210c43e18d569be310c40e780b92366358a68ec637233d342e3bc927899a311144a04c759ad2293a629c7790e2d2e567928a989663018c22287811e110a2e1458a7a92df19c415b80632a361e0463a47b38752466a2e5c3a927310f2e13481ed064f188445f8291993a546a134c1ed04d219bc58b4269832a188c0f6819504d21b5c14885cd00c61dbc1498cff1cd21924b874269832a188c0ca82690b9614bc3e783cb03d909a61488269032a07b468e861f0f661b4419380628f67187c7fd8df084d306540f682690f9e14bc2e583cb8c3e0f2a134c29103da065430e805b04d21b4436e86df004e3434ac347699f863ab2134c19503da17340318ffb04d24ab43e79614852306540f682910dae17346918eb48b9b13bc27986c4852306540f68291056e539471185cb079601740b694c90f1231d48a2896e8797018c10b83371ff609cc36e84451e110c9e918877904361c5c2e68b950b8d09a6134826d0d8d0a460ca81ed2c1e4b7c030805f0f9e) (ReplayFast.packedGroup 6 0x4aa201ec05700794ade68285a705fe00840bf816b1d9e027c95b846d26e14bee56d8b21282e2baa95bc169204205ac3769162a3c3146c28c8adca2c714342418d090ca9341689d85a705fe0084682805f018605fc7079261265d34162d382ff1a0a062c7674d058b4e0bfc01080a3036a383c6828063019210f4996513b85fe0084370948aa043504427a8044890b10fc28084849f4f269448e948c9d475044a3d80449cff0aac97d4d678cd21b4c34b4d1d8ff6130432e4bef89ce13cc32d4b9580f6049c5a649218a362be245fc7fd0ff622be3039122903b51dc2be47cd8cd62c5a37bc2b305b24a7c05282450089093e127822903a622bc14346b78cd21b4423a92e88d270d4414291e1078118861a885df124106660cc87cf0f9a11d436387790e06405c03145c18ef61dd4223431fa0fe1fec09e8c54843f052c81040ff95b65cfc582408da7c22b5a040cb1700af0234040862100ae07b4751958b1a3a018a046c057010207b475186212b160f2cb3188bf2276170404685c1010222fc02b83cb0c4207b407f821f10121d641c68ea32cc63e9c70986932a321bdc3e587e10b4a1adc22286c903922ab46c8831f134a230c5ca46f780ae02041e5862103da598c45f958b22763a8c37b45c18102015c31081ed2cc6384c58880ff043e015c04081ed2cc60f2c3108fa71c2620243ac86df0da25464556831fa876299210fc08100ae07b41e59663152d03fe040862100ae07b41e596631f4e2c52046cbd90cd2087c2d285f12ad61074bb340818c420c7c99b808d0c420c7c6f98bef15ce015c56b94cf10122034558877d0eca018c1d585c11536020407f8b1f150657240a2834116321d646b38b012e6a20726b3d637191b19ac87f481d96162c6451489ef13962c0438d9162811b0c7c3109337063e02343108e7f256d023618f808d191a18846f9969b17de015c673881c93471ccc4d187b8903b2b5451289ed13922abc5728b09153256fc156881c991b188418f8d67011a339c58d408d863e16bc02b86211be65a6c6b38bef011a4c2495b4bef8c4214bc744937900c605a40b28c8d17de17642c693169acf1884aae880d00c617062f985c1273654126b0c28304621e6240ec7d9131e26340388c45119a2d1c66f8c5d1ffe179ca4342f18fae0ab46b0408d903a359c5528a89140a2a8c4ee89b91556146415687d5131e26344cc8c4512662d1c66f906329de46dc3328815017a505c046924905e1359eaa18d67055a4da26b3c7d9133220bc4c68b47131e23349d88341071e064c6b38071062e0c6403e881ea763550c9b4c9b713b628045478e61152920765868ae915662b6451689cd13e22a7428c87d5071e0ab44c78995131a266460388cd1bb62e045a38cdf105e463472782eb03a202fc05e91252062474c7e989fb2baa207425884b3007544f636a90fe9fef3fdc18e4e61a2ea44f2193c4f7144d0c7e589862129f6398418f93b110110c7ea7d86211cc23a8c04084cb064e015c5698ae3152e2c1c9b4831f055a146451089eb138e2c443ea898f131a26646228933168e53bc83191b70cca205405e9417011a0bc635494a505e14da602b8e6129f60c9c3109368863f1dc418f880ea6d31fac90994d09cc34da431095991d1239840315599864e53ec9b48ae300c62a5c8d182ad00ae2b4c51089eb138e188455693b7071e1f645888071131e263462288cd168e337c62e8fff1012179ca43876b160d552651c958114dd53ee9b486212a9256642978e891012018c5cc94fb09da2fbc2c896dcab331884acc9143155956669b4954900c63a8c193966b162245d45838b1100ae2b4c5718a2113d6271c89ec7d9131a337c5a389951702263c622913cab2b13f43cb53af84f6212292dc9fb1cb21e5a89ed13d236f1c848db513d988a288c28c8841290e49cc3e28435275d35e68398a26864f2c54aca93690c420c9c6bc95cd1c7745ac0314d79ab2a4da40318621101a17cc2e084ed227a0c8c6bc4327ab2a17cc3108ea3064e35e492d85d5172238eaacac621101a17cc0b2950517225a52ac6c33b1f3e460280ac285039640541e34ceb926633ac174555d8c421704139880ca6d318849bc936916254de6744827310114da69b4955d0c42562c040937916221dccb7b880f1ca609947a687b8a6f34da4aae80570fd61884ac5824b0f1e53441d2880f0eb22b4c4e389eb14422a5c5718b07055a1f544c78995131a441462288cd17022d1c66f906329de2284a4c820907364de29b4d55d26d22c52ac5c78110114da631085c126d21e04ae6555d8c420ea44065543937a2834ae255378cd2386aa68d4d1137e28445478ae5154a4edc57454d195a62c543ea898f180e319c51094d11621521e28c93d90cca53740289486aa4705fcb645341a6822a32a6fc6df1afd480eab194de86432b2c546832124064d9aa88c8ef0add0c56154833b0629540617c81fc9cc314bc0b481651cc22fbaa77d0632d2646d2a4cc2ad2baa35aca4c881503a20e6405e82f0a9db1d74b7c5335855a33b240ec2ad05d602f440e94dd10ea042499a482990521f62a6ec8411a8e206ca4c80bd21b1534655693b7152d530e0e194bd85f20b5aa54d08d18ce1e643cb918f0d35529e15393d8a933212440a80bd2491516e9bf8316a85b0054008941713c550362058c20a7c3)))) (q (q (q (ReplayFast.packedGroup 6 0x30e4313865702ba51aab7dc627101d421e84390f2aba7574c32956f9815e30e2b79c0a32ddf1674b0156dd8a364d2ab6dc8170a3a0fa429f56d985f21bb470756c980ae09aca8987170e6e4e72b61c63b0c72018ab25d3d52c955af600880131d3131b617f8c6c9147228c40b810512715ad63768caead4f148461d56a3a3464c24b4dc063266f18ac99b50c58352180cb018557010a0ff48625379ad223a2431393791a3e54bcb4ad6bd278d5a466828c550c120dc43ff4ecd98b634046d38ecd08b9388617b87e89b7319ac39a87fb0d2e34462618cee98271e4c1e448bbad2a3cccb2a833927620a9cac088bb182622cc5a388b916ee025415c8db915162a847108d691a221f82710cb47019614cc6dc8d691a221f9418386df03da5a426dcc40b1c42176c29f87fb0f8636e2b48cabb2d222afab4ac5a51e665ad406582b92d270c1c3f256918cc2146c43b56558ffe18244bd506d954e41b452f47678e5e4b1c30385f30ffa396c11f82392caa1d9c339849d0e29595638987bd0a16127292ad2c71cb61cbc3fe82390be61d948b58ecaa407230c47586612ca93b2e3fd87130c0e12725bfcadf15522dfc54945f9aa5e3b2a134c36d0ffe480c02b85f904d1480e1b687fd0ffe0acc92a823b1cba06449014d1b85660db468d8e8cacfb2a2c55c8b4f147959e69849339234f469c03156778c4e4de2b37d1b7107d59ae00c9678accb0df43fe50258e6a19ac812507b931a2d1c0e78f2507320e6c1568cdf179259f44c449af931a2d1c0e7899517021abc3e282ed05d2055433286b319be316c4d780b9017a449440a907b04a13ebe6038faf1265597636a86690d91596649b8932aca33ddc49942a184820a82b23c38d1d114ec69d88d04ac8b16ec25387eeac5f337c5a38b7501721f1c15791250add58b63ac8712ac532f242908d3d08622edc30a8b84ac432e14b0fc6651f11234e4698bb6ac2b0a9c6da53b196ba4ec2ac7c6eb22514f8e15493e29c5f38bc359510b85da0bbc157958e864f0c9c24143bda2161f0c1de51ffa3fe355a612c6f1184939a60e782a7017239a46d18e98ac23180c963560f871a49b2b04c0a1030e03bab02d07f0c06091c3fd4ef98a1a3be2b01c6030ab557fe2cc86031fbd4ece01f821527654e1e39c9386abf713bc21e970cabe716342208580970b02f45c286b30eba2cda748c6011d21393e72782ad153957c6a1483dcabb719ac57853bba7763c7a7e6c02309153ef67de8fcd0186510a790d2a300be3c84aecc6530cb6574e09d818cab9f0214051853d15b557362d28ca2ab8b0bccb7955ab942a56a602b8a30a2f33114603851b23da1fbc29d8233024e12c46a38823006e218447b89692b5245e404c82bd136624ca8bcc00300f645e2ad4cc070a3614ec258840b0e51569e0018079282642fc26bc4d70925567e295975ea2931c6c8a4509b8b36426aa5fcb1700ae2bc297bc33f25ed4b7e33884b7896e4b7a7e1cfc300ae39d27bec5df15e135fe36b8d7f179e308c3f085a5297e3df2accc335065e05948ee54bf888a509c03094be9ceb39d48f08aca9efb1b5c7be86710d8a55963b58b16aabb3c94aaf82eeaa0b31ec56e54fba3d614fca7bcac708162c0aa68c5df15a552fe3b694409ceb478473a54879566177c551547794722a3ca7b96649e8b3d147924c058de23012a2ec6270ca51f9e7db844700be031223dcee701460bf429585610fce11ecb8d543b839e10bc3ad86b2a84b4bc4aec8992a83b180c24f53e1956a2a1c02c8b22a73705ac062533f8bb64a2a883c2b7220d35966b28fb6a19756ac0224fb78b1214ac7db506b8b1214ac7528f75228a1b7c6b28fb7a1962eaa6b2c0c500be05ac2239400998714aca2e4b5196a25592507c71d141d2d465a8844d01fe2b6c58282b912a64e6c8358ab5161e509436b8a6d137606a47db8eac96a3113407f8adb160a24744a98a3113e6273c58e8cc316465c0438d867f0d0e1f0c33181ab16a214fa661cadb160a2c5c22680ff116e3ccc55a8d65198616a48af933f14d9359663c8b0515b61f6c590844d01fe0d4419d8b23153e09a457c851b1ac94ec63ff873d1cb5359619c891d12a614fc29d82c10bb635947d6539ba736113407f8adb160a22dc4a98cc312aa29b40d490f51761330e45b891d14a2330cab6506b95b624744a986a30cc207b45d88af90352146c536895520d629429cdc35106762c8c9418a9ea6d3257449488c310d54cbe587932d839e3a62942c1a90e3643e2930c8b72b022b6a8cec42b085e2cda8b1cbaf0f3208a40f095c0a2771894a0e5021854e49f2682c7fd0ff60dbc72d49b3a2ca1ca23c1c6df0fc5140656d8fc30a7d03762d380dd004226ca1c2c6270af1037606e838524c2030c89d8d050dea00f42d39021022a0bfc01085010f060a3c13781b503f51e0e1da8361056659ba280c3a5084b4ce403143858b4e341489d92610dda444406186f305fe008428081b5084a52fc1c2919d00c61e0c31c93708f071e0c942502185fe027c0c28ece81bb498406185a705fe008406e8501856a06d48ce8063087a120c280941105ad037617f902101ba458a95bd5fb0089458e15a8b28a04349848888d050dda52fc06185a705fe0084767809f204206d48ce80630c4a458a930d2b724c205fc06452b78b4e0bfc01092b70316) (ReplayFast.packedGroup 6 0x2a8a695c23f0dae5c540f645bf9a56180c2df9602971b2b7c5bf852115d91f8e02f805d0f1908fe3f087e3171a08fc65597d10ffe0dec9f497b2971b08fc65597d10ffe0dec93f8b8d221a1cbc3f0895527d20ce42c7859b2faa5cec45957d5a69e48aab9dd34f2e7548ae53f8a491a662b4a5c6d7d1047e32ac3ff8139171a48ac4044b8dad2a2e346c657d3aa922a32be8c23f0e8e1cbc0f88d16ae3f202c0b68808a4070e9c1f14e43952a2a2c6988a8c92432a7c1548a868c97248456d44bfa69e22dc901906e847f1fec3fe81410fc2181c022823f0c961f020f8c6e30e7e5f443f187fb0ffa050411f83d7008a130c25f8e4303e25c7a688cd110ff55f4639f86e30f821f8432587fa84c709c413187b89a370acc1b691f3066a04c468d53638c4e202435d858082774f1c020813b26c539b63728e6caf9f0a4c1d283e4af1f131c944978ea6db4db472d541f83164454a0f536d86f24db2be6c18b0b4e1972be5c60310095a2e17c968aaf23032c0bb577b81fa0c629ebc37f2f214de6611858f0dd24de2823d3d714fd40968129046a29719b48a5575f8a625d7a777c37719561ec4bbd8eeeaf935efc1be837f18aa5f1e72d87faaf7f1ff43ff874b1cb55a5631597be8c7748e4744858f0c4e59dc31d8c9f2d295f165cc8580af871c847a457c187c20f9c132829ea08f19ac39a8bc10ff605040228243208d409639d87fb1722130c81257bf8c5a018a277c4ef02d6018aa88d51111d95ef63388f58a367167c8d957bba4be13b4388502b956a0d4438c872d226a2c7459e89ab105e40ac1c68e1d0266532204ec0d901b601dc04e57b98f5219740b086528d7b063c35e8698a59b213c80b451f8fb2263c6488c07012a1c7cbdc8c21259a1f1c28f57b9812a19f473f82cb02564502b63c75b2d8e1e5abdbc66103a559be47189a526ee288cb374403902e100c41f57b585660cd2bd9c5a9060d5ec615691131e495ebe944922aaf5b1f2cbd5c71109da1c52771c7771dc5109621282b300c2086c1978273203a57ee3e5852f129b1c4438b84bb093910964a682b3043a0cbc19a83b302ca10924a6c2b31dea0d8417b819105b20cbcbc08335073e018c09880a921be045429585890afe2534afd57a982da018abd3cc6f19424572bd2d01306615e8e05081410ab503ce2d182fd014603cabd0c6f524515e7e33085dd0bc2458c8a0979f0d05458e948871f22c55e7e15395c0af3b0ab48cc579ba7425e66457965487670cd4197816507655e5e25c939caf2b36e458b57938a625392bc8ce650ff918ee64f951b193e20348cd863b00c55e3e1989669026a0112930c1ed156a2be4528835123da49844d2522d80823bac9168330af1b2c3c55a8a6d2bd62a7a8fcc51b23d614ec50d8093011247e2bc5c21d2ce53dbe3328f6eaf13068419781c92c1d5e163e5977f8832460a13ac06303b63ca43bc8274a85f19c40ed8f0b0d8d501e9d5942ea45f1a6434b81c50836011272ac0a50c0a156a724ce5b0ca64e843fd84c10ea1342668486410905315e33486d30d7f17344a043cd8daa0f321c4c7cf1ca908963378775280e4c6a046c08d0dbe26ea046d77f282212ec1b09289067203ec06e8389245e44d438c82250d7e02325bcd2751385023638c978918ae2de472487f12b26269428b891d18f214fc3ea808c96f32c7c58194f72f0a1f543e18b7898af1c64bc480851c922c7c5638b030faa263c6448c569c931c64bc487f1134a254c63c87d516022b1462bcfad03464402112c3612822128c19c80dd0572077c72480092f12315c3ea898f132a322462288cd1bb61fc451689f116362b1c5818af729ee2a7469f8fad0a3656ec3e286632b820894114831706361e643d08103020a097c27c8b3698af2c7c57a851b18ad392619c80dd1c925e2428d8af51d762bda724ce492f0a3aec56b578995ae3aec56c578782d64aa2724d78518ae1f54610898f180e47ac7248aecaf0b2c7c56c94f718415e061d0832e98af2c645808c571c4a2b12a1bc5df15b94f2e1d08062a45f010401f8375013e528c3ab438986ee48bc1c493cb168a027cb99438986ee0bcc14d8cab185a04ec1c453cba45e0ddc65b84c7279604fca518e64a797011414a96e2a45f0bcc91793bd1cb632da917c0fb286e32da71ec16d1c790f3633493ca81f70ad486584c7196e0ad486584c518160bcc38c977f0672075c0da867125da0684bc1874d0e0a03ec36386e1004a07ec1e6922f2f015e0e36d829b03f95e0659087d5131e31143f88b22aeff0ad4bbec2f327d55dc643c8178a1970bcc78b941121955dbe0b283dcaedb1d8c33787310f7612d4387576b9b322b6aba7c10d0bad5cfe2ef8adaae7b2b6cb9cc5df104d5cd639885110f6d5cc636d97278ec619bc7055725a7f20e841f14ee983163ba228fc12b0a3d3ba62d38ee8980302540d482a71b6a3004849571d8b52325ab8bcadb21c3177c57c4c5795ae177c57a45ad8cb2195c28985ac929b315c24d862f0a5e174409a87770cde3b444a690e1168a5d92781c43f1e05433e2558a26894f19bc8674227919e24d44d28319062e16d43fa83f9094e089c7a457138cc22924b318a46ae1b2a545558d69148d08d611a829eab432c24ad08a66ae170ab454757058b323f7a8e0c2ad0f2e1e6427c8ea9294a470459a546b8b0a)) (q (ReplayFast.packedGroup 6 0x71c2bb8625191515de93087cf0f96018c0ed81a12c62082c2bb8e5b278e0f643ff41c7838e5b5c34542178b1e2e7c93087e50602308c2ba852b0a5e1f3c28b8c4f0da21aec2bb862500c656e410b877913351aee28b852b018a14bc3e7858119161aec0318d2b042e266e608899b14c930465278ad918222b1a4cdd341245a2a5c57e899b14fd498602f81830c524f1a627c6fb0a5e14ac3e787cb018a313c2c09317088e138caad865b0ca60f640c492870bb634543078331098e4d3c34f902303462b4c591956114a249844d24c4f8df614bc29587cf0a2e1f2c308862500c6085c9a78b171a563c2c0d18c4f16462b6c52885df24c61a442da848d2045498e49a9261916e36d4543522d95e6292c54091a11531085e10b839f20df0cdc9e7832e973f308c83786250c52018c2c787cf0f962e7c36f86eb0de2075491687e503ea0684b0c8f290416396c2ac51d18a5e34aca2694c9279e3872837c58f2d26308c8e8858f0de241bc2c09617018948b62ba852b15b62a1c9308b22a3a3163c3f086df0a2e15d429586d11d59322e02f8c8aa14342848a6cbef09ce574a889d0a121e3057c9e34fd18bbe1a4a5b2cfd10bc22d9443350e58a5e1f3c3e5821d263a1c44bd69317093a1e2c139922d0b0130465428a6b18222c0a850d3c702760632837c44709c6017caec457596fa15d4744858f2cee189c9e193452a5e57b2713c66121e1368e5218a3d21e229126b2c7e123a21f925c5c639171534e65518a3b14e243945534cb586a232d2695cf292bf534363bd8e269917110c9e0457596fa15d45cfc307191515d636f8575173d313e5218aef159a2aec53c8c4f14bd2df68d18e890b1e189c7868b7d2f89310ea2a8656978f3d948124bab8cda51fa5c9c1d7178d2dae3758c228acb07c42cd90a10fc90d763088ce6847f0aa447641f19a560d745b58d0d0aca08fc37786d70de207c473c8c4b159e2adc52d8acb0cc210c46b1895b25063ccc690934f07150d76686823f0dae2b446258d0d047e1b5c5688f130dde2afc5b586f1004e2e4cb8d835d161d2e4e5b5852b17552dae5c9823f0dae2dac68693e515a12e4e5b593e516d609a4686823f0dde1bc40f88acf156e296c51f8a8d0cc20ab46f88acb18862b6a5b5cd0d0aca08fc37786d70de234e46b28f13156e296c5688a3f14ea2dacb20866100320a9c5c94d659a1a08fc37786d71aca2afc5688b0f18960d726b2d34f1a7234342b2823f0dde1bc43308d65156e296c51f8b6b2c82368a6b2c23f0dae1bbc6b28d390cc24d3c2b286f120de296452e914d146941be11f86d70dde359469c8661269e15940e7906f157228f405c911305d941be11f86ef0dae359469c8661269e41bc51b91bb9be229da837c23f0dae1bbc6b28d390cc24d3c2b286f1035241bc51c93e3189641c2837c1cf1b4700645c94d399a1a08fc37786d70de207c453d8a61157a2bec5678a451aca39a456f4d0d8aca08fc37786f103e214cc6d18d391d5a34ac11f86ef0de2009c73c818b060634342d4959b26da05aca0f4d39847e34e469550018c0e30626d1cd2b1dba38ec8d18d2b9a56368c9418d2106bb310c2b2823f0dae1bc40f8835d269e18444048ce70eb238e443b9603116630ec8374da38aca08fc37786d71b453bbe1c797b09b471bc40f892831a424fa2695cd210aca08fc36b86f103e24a0cb8a45659a56159473a8c430c9534e617b83771dde1ff2501caed0a362b3a2b2cf130a2e34ac11f86ef0de2009c36b81f1189634e42d18bab14065c6c290835d15da297c53c8aef0aca498a5d5c5a3047e07c46de87e506ba18445d5806501be156c2ae860b213934e611f86ef0dae07c43788f13189634ac4ee8d6514072a9456f8ab914ba2b8454795eb11aa4f9453b49dd8f8e1f0c2908abb14be290c6f88aee8ecf2bac2908af8871738e4499435d83e20e2c6218b05047e1b5c1c58c43161e08fc37886ef0716310c56487eb0ece280c69c89dd140a295c0e78f4515120d7478996e89a731d9c11f86f10dae0e2c62186ef03e21fac536978d2bd63c4c07f9568940708fc3788a5314e257ac9418a6e8ecf280c3b38a7e940708fc377838b18862b2411f86f111aa1d9c53248d5918a2e0462d88c1191219840e78d630352423c2288bec871734ac11f86ef0dae1bc40f888d51e264d3c1c58abd15722aec55f96330a421984889438b91aa3c4c11f86d70de207c41c58a6115262b7c5548afb08621544b088e3887172354789823f0dae1bc41c58a8f14ee2a9452e8d3915c10e2e46a8f13269e08fc36b8d2b0de207c41c58a7d152a2bbc555906f2bf2148419d88b3119623a443b83170cbe38e410392c70e5e1c542ed944e871707c411f86f11a5623547898a03086219846b18a5f14a614841c54a0392b63244501852114f241b45484a0392c223bc69e48d5a50634ac73a823f0dae1bbc37881f1269e5cec6d188d5151e2a2c8dd8a9491ab39d493f93e91cea368c9a788d50cc246ec5018aa491ab102c9a78a7d1556298c83795f9067622cc6d688d51196197c71c8719062e1d948004da395262b7c55e8afb2dbe368c69e573b83e208fc37886d71a5639d4b8aca87160a2a7c55a8a6d27c62c3ab01cadf151e29dc5528a5d27c62b829f4cabd14e62a2c52c8aa127c62afa93fcacf151a296c5688a7527c6) (ReplayFast.packedGroup 6 0x1c0c30e806308fa07b497180ab213511f60ed86b6815702ac2cd97610fc1065689a810f133606541e592e3213611ae935978a832b06544cd9135021e015c33586230c3e018c10d846b0e060adc2e38e6b067232645908a8725f25472235d4c9289a2e820cad135021e5324bc581410baa126c38180570e6a1cb439c963b032a1cdc9fc813906720e344cd87190cd6594c32b851508d652ec23e91830d8a1a74a6581a31d762a0c4af8ab0933744d40878737253a5e2a342c0630eee1a123a5c58d227514d63e187ef0a6a19fa2e0c26528510f564ca898d135e2e045a38cdf2792358c05f87c30f8a44cc7e98ec510990ec607d913c80eb16a41d880751bb20f548af899a87631f846ec807503da2bcc56a8b1b0bbe146c1ea8ac31612032c51289ed13920ec4572874b0b821f14218851b124e256c9cc856e8e9701d456a83d515860ec45728dd9161210c458e81ed15e62c6c2ef851b144a27b44e4919915fe1bac5338cdb235a2a0455783511f82025c3a588c112b6299c58481cf24da3724359474b86a2146c6038c911ede286c47c918087632c741ea8cdb0c4e071c1d845c1980e45e429e407588f6168c3f0832b163a01d41ea8dd90df61a3c03a841b0b5e168c1ea85c127562c4499b925f2b6e5a54bb480628b83168c3f285af00ea0f5423880e5030e156c0228b1104265eb492f905a88e3195c32e862b0a2901d603a8b1b08e23d04588447180ea2c6c8a285a307aa37642e088c1192211c22e0d6f50e965dca238c07516362ca4540914514ce0a9c2d185c10aba021416282c708e206a454c874b15fd17062d18075163655645948a81054e17045ed8561010a02841628339254d2f6e3058e5d0e7a416c10997ad093901d61ea9145004e37645848b291502168c5618dd317b602147fc855d0ac23dc457287cb0bb60c0c2188aaf06a230fc4cf88b30fea01d46e64c3f9612299c0e78bb3168e1accb7a926d0eb20e3478e8b1097b745145948a8107aa009c2d18bdb0ac23dc42ed8303187d2f6e5948a81228a299c6ec8b09039e0f5415385a3163a3d1c3f28aaf01be0d4416288b911662e045a3926d071a202c3ac86b3084e53845ed8ae49ee33fe48a84dd39bb20f542d19772987f4b5c5574b2987aa03cc15a80a3165103ce17e85a3004e374c079815d1b7a032250bd0591f0a1c3a35dc2a70cc23dc223dc47b15e516ae0e7908e87ab0f5418185ab0fc911ee02b8b1c87ab3a0435d8aaf0b5637645848a67163a015c5798fa9071a3f1457f866107aa176c2ef8ad508f63a245408ae506a214847a243d594ce37645848fc515fe1aec5578fa9072a0e5c1c68b1d00ae2bcc61f81cf19162a0417e82b307aa2b5450b91ed06725ab416b4a17944a27b44d2895d142e329426e9296891f123c8e24fa98d76299c6ec8b09039e2abc2d58cdb15020d4493688c1192237340d48fa915fd0f562d582fd05663f5c3f59131014611ec19c929d05b6131c25c81a3263a0f527f4c05d076530fe6ec85ab19b61f843748c3e8d772c6c6ec8fe91d023f1435d8c3e9fd316ac66e4fbf8c1a0dbc5ae8e5d0ff518363ff860d12f537666ec8b1c9e8b0a9c0d488772da53ab615381a91f7d3766b318b10992b0e8c1f04c8b86a20a9c6ec4c4f82da3fea608c589206a330c2c48c04979b3fa43434b2985f62ca25d6c13d04860b541c04291852220323fcd30b07461fe25cfce812ee91d2e98f8e5d0e964a022e0c1f1162115de13781dc842f08743e787cb0aed071e10b8e79038d15de0d086912f59071e10b859722be15dc0e386a3042e165c29585c103e2266e3498b108b83071c2bb82170b2e266c58e8627175a20242e08b1093371a8c10b859718461b8c4cd8a6d0d46266c54386a313362c5c5cf95a30f5206045e64b9f8d46266c58b8b9f088e34ac06186290b012e7e28b86a313362c5c31291b9173e3c749f44b9f8d46266c295852f173e160422384e300c213c432d8653030e183c02184c729812e7e0e780af1d322354582499ba2d6189cb3b84470c77018c06185808aef085c2cb915f0aee14ac3c781c70d46085c2cb863b162e1a4e3f090250df515de0e3878f0d46085c2cb915f0fca15dc313880d101217049998bef09e21a4a2e0c627267217049e3869381c216022bbc6a3150e1e3c5368b23156a2c5cb03868b043a2c1481590e52f5a18a48e841c7842e0cac2bb869303e218ec0e38b1c8d774ec458841c78c7629b431d81c7156918ee61181f10c764de437d41c7838e308c29786bb0da22c3a35dc285054e2c140d486bb192a44344bed3b1162d1aee19c833b0ffe2a7ca058e5a838f308c0f887cf0f9629c453e8a530da218ec14281c714fe4ec4b2a8a6f0672453c4be88e3040e230c0d081c91e891a4e10b85770b2e1a4c53e971d0d762a1a349c2170d26298c4cd8a6c8d27085c6088b9f0a5614bc3e5869313362b6c57c8ab51646177c1a8868b1a6a2c144d286d1174e22dca7e46938a5614bc5688aab161a52ac58796470d2530462958c232e3a1b8c5688aab157e2c3457d8351081606a46018b0f1c721d947204b9f96122c744cdd71d0b2e1aee3f08627175a4d8c64f80e1278d1a2e59f8351250a26922bbce79042d15d63758baa842f15d429585170b1e2e7c61187e50602085c3718eac842f2e7c2c787e50602308c10b8d1f0df6))) (q (q (ReplayFast.packedGroup 6 0x2d1c174907b19a533d658d87db132a376c09f8b232f9a13dc28387a12e5e09dc92b4cf399ea33cc09f8e0899eb2b1c2188a2d13e227345358bd787aa1f6a5b5c73515d22c7c5b5859d0b4e2b64b418ac696d744d40c3873515d22c7c0ca8af716d632d456c8bd70faa263466f8fa3164618449b886570a0e4a24b9783e0996b02843028cf497af0bd417f87db150a29ac4c682a7039e46a25b5cae90a422c7c4698ac68ad3061c5748521161a045c38c8569014218142ce856108322b1c2188b6b015e234a5b5c0a10b3a18142b083fd2c12005c5eb456995662c6c5748b0d0faa263466f8bc9168e26545c08ddb131e301c56c8521145a27c44e6888129521d74426883716d615a4a0b86ab221515a666f8bc90a4215a4b104b6b961a1f544c68cdf168e265462d8ad901962ba451689cd1f46083cacb856b015e00742d3842726ca369c535802121a603bc1fe961291031854a9c4691832a1cd438c866b0d2204ec7a58b6b10d22c8c375888113762a1c65a81a30d3a0ff457c8adb156a177c6ec4cb595f22b6c55a85df1969220644095cd150e2b6c57c8aeb14a22ad4153862091032b6c73a8b0f15f22bac2ef8e2890d31c643968735226a045c0ca869102763d2c5b58e750dd61cdc3f096a3109e1a542d285a9071a54bc9a78d390a2a3514af087f1134a267c4d5891d10d222dc46188cb105e1164be9936706320c5cb6583c3078248b40a3827d050608244548881108a05dc50d8d3314e535165428ad915d235145274e29950e2b2452885c3086238a25b5cb6b02753d5e15b8ccc9e9704ec75bc6eb17c9388e09c812f2f1535c603a8a4a830b02148f5413b8e6a065409d86910e3235c40c28e2316463d2c75b4e23830a35c409d8735032a1a4489a87370e5a1c647118b231d6f2c3c5438af914da2b6c2ef82a70fde41245b84185830a3adc1c68d7102761a4439a87191eae1cdc9fc8e1c9eaf1194591418599f6009c1c68d71226a061418183e1027a434275bcd711d6e3d2e374859f083246cc825852b0046449a75bcd71226a1cdc3968e238c0a166c704c189212935c639a813b0d221cb46b8910d150e40ac5914e03963a380c59189f3139e28c45878a8715f229b455a864b15b6177c15392d7072e483c1ca934b011e1d6c7c04e0396462a1c57c8a6d156a3f4456d4dd99f4e49326e9d6c32a7a018a6e4c171079130fe69e8aba8217042ca644b898bb61582494d5df0ada34f405c8a3c82771a4489a87370e5a5a8c09d8dfb0c0a166c5e983070c8f061c238413b8d2a213cb518195226a1cdc396866b0bf2191c2d48fc502765a54403826b093a1c5a323c6910d2a4d3c427838d2d46065489a81170e6e1cd43968719239e163c494864702fa20243be83ac8d230ad43484b298f462b92494cfc30bf2169428a86b7165226944d3891d118624a46ed95d12e1a5bd4b19907d221210c469e856f0c2227ec0ab88090eb252a2594cb4b16521844904865896532d2cb3e87ef1b221a1451c8a55077a2a3a3d1cae915c21e8c547495f8cd606f4b408f1d2a3e077234ac84f07560ea4b4d46918d2a44d439b872d12be1ba4348968d0fbe558c2388139026e0b724cdc1bd0341257e91487e10b36452a427c80d10161df4b4a46b795562a9451d8a572ade2a8234ac6b70d2a1cdc94e8709856619ac10e81bd1c3a547c1d946b78cd61a5415996610e6e4a7489a872d05ee3bd45c485c08d2b1cd43968f4b0e6e504417b8739226a1cb45e786eb0d220b7c09b97c08d0b52ac56845c187ce17041f04465953e2b6c5288a87012a4bc21c3cd0b0d09065602b80ab16421cd402b8719070e06542968ccc870f0e1c5914219aad64b320ccceb72119065610c805715b62bac38c872d0e6a44d408b8057032a02ac0cc8465163a16bc59085190fb2263c4ca898d180e31146ed8cdf18ce2a7c59195ab161e46dc83194ef107e24f448986b713f618640ab856f2cbe1a5235bd031041e10dc34ac6ab2b29119602b872d163a11940cc8057161d119602b8adb0e321cd42d78057032a02ac54f8b2313e62c84ad589cf0fae0ab44c7899508ca31145c0839b073253bc424875b220611f626786b288cb0ba446489992a19118eaf08eba84331ce4ab591350e6e1cb4297861d29aa174c097939683331cd402b80ab0e3219ac10c849b0e121c0c0cc806303b61b1c591869103422c841c3d0971d75066610c87030936066439c956b226a1cdc396866b02fa188c427852f25d2063c1c38ba719e21b1423184650ca90e1e369953e84331cd402b80ab0e7255ac0ca866b2b22086423e8717040e06440cb819d25d2017c30f85d501f2517c1c3447d8eee58dc03142198432314a0ccc7392ad644d4335852d29aa0664ba786b683331ce4ab5852d29aa213c384870300c6076c0cc85570b0a4ba20ccc66b2cea1a540cc81a0818f146470140ab832a015c89a873708fa02ac15a81bd25320bf417b83af018e07b4052909a818f06f415a866b0fa21b44a178e230a5a257c9d180c70d0a05f40b7447d8e7255ac89a87370cd61e14086909b03da1b440cc87d10b9e1adc3bb940908e902ae39c956b226a19ac055852d0a5e07b4368895f0baa126c38192df1c123d5c23e85a5031e018c678817d2699257e311861f0b921ade0318f2918a502ae39c956b226a175c2e994d5109e) (ReplayFast.packedGroup 6 0x2a748258a391246176c3fd8a9724a222ec5374923951a102c28d8d310a761c6449187fd117a0ce445f97d29c872a3428d8a932686177c721504baeea412654981ed15222a340f88a9d0bbe2a2c205851b152a34c429d871912322a5c66f88e919ce1d94308880b0b6a5bfc246953b2d851aa602b8a9e8a2b1f1435482ec89cb145402f84e52a4d3a0615c8a99153a0d4459f868b134a295445b90491d023a94be95049952a19d454e934315322cfc4d28953267a0ff415c89b714022a2c70f8a8d0b365dd451c8cc326d22a3a815c5131fa93f5e9b893c099df31546774fd58de63632765d65500ae5f1c11c91f71d953f4684296550ff604f45a24b73a2ee2dca7e2c5db25753dee7bd8a969f83146c2db85b52b4e041c02884929f53161432b4fa78536144c3798e770f821cbc39f87471956345c7c0d6d5031213cc7cd944b07c53dc6656873f18323e444028f4b8382396a5abc1bd16ad3cee31480c32be538a62f48e09812634da6fac71f069a06ac87b4dd9980e45e48f54da5ad2a2032310cc23151e07c454e805715221f8491d859b0b522a2c5468a390c4239346bf8a55077a2a52310ca6f269e18826a2ce130db61dac62685f92e3e189cb4a8c991b1a1b2c2899426912322440e944039f92100c33f4d39a26a48ba695d0a92cfd138e28a84e30c4a0192146c6012756190c1464b4dad5e2d325c2c0bf170933d6154958c96cb00d48b1469383e21a4a291c5231fa92ca61db8b289367024c5b24001800226ca621c7c5226524a62b1892897f71984b634b9580122e524acc66112b12f6e296964a93370ad44cd4b6b9bea2f6a18fc603063d28ce3ba8da4935b015c79d498194c6291c55f8b0919b22aaa4a3c98f188a55422b4d487154d141689a97ac899b05c432a43278e6a1a4458f850515662c3419389ad19ea065457b8ad90a361cb42b18b1b145a27c438c87d5132a376c26685dd0ad233cc08e8a270f421e5c56383fd14d609f43ac8b230eb61bb430b8627130228cc5b58145104a251c30d4b6b8cd6018c69596c90af128ce283843d090126063ea851b0bba04742529061131d185e4c08b22899b1cd43968b1b0d222c7c58689ad15b214143ea89951bb60c9c67a8719164613343cc8617071a26063138e948c2f1cd43968b1b161a26546ed87190a0a1e643ad875d133220bc4c68b47226a2acc51689f1139a045c1e383c10c2e2a141a689811aa1185e3ac87350a0a065457b89ad15b2146c58686171886257a30bcb6b1619133639a8b1f1646133439a87d5131a2d1c0ca8af70a36189c74a838d0c2e109c3558581015e0bba30bc7351d2a0e345b5898d168e26545c0898f17f607243538933054e5a0454244cd8e6a1cb458d8a2d13e2273489a8117156619d438c8b1f032a2bdc1418841099a1a6c3ea89951bb61e5c27b8037122e243c5918999105e265c641898f1262301c28d8a330c22054c27e8d390c2e061c32a85db023a35142dd46178c221cd43968b1b050a29ac141827d0c2d28ce39a872d163628b44f889cd226a045c55986750e322c7c0ca8af70506210426687d5132a376c3cb84f7006e245c4878b23133220bc4cb8c830a3613f43138d3910220e346ec85db0caa05c40c38a33149d37663ea898f1262146c08e85b51a8b0ffc24944cd8faa26546ed879711ea263c498851b09f227ec26684cf089e19942de8411103601e46104cf58e6a2c8c2c687350e5a2c6c58f8ad90faa26546ed8ab3032a2bdc51689f1139a44d408b8719158e33cc69c862719e934e63ac877d0ef61e5c3cc806309f2051434d4cf58e6a2c7c0ca8af70e5a2c6c5638cf30faa26644178997190626546ed851b156628b44f889cd226a045c38c8811071a16445278cf522061e6427c82830d3605cc519c3c31a722a1404a8a332b9534e64e68a2d107e26345a389951bb627c438c82b923820d7a67ac7351566293c396838d133220bc58d8d3902e60f1c1e1828519e934e639a872d16361d6c3ae8a4f071a2664417899518b62acc51689f1139a44d408b8b350d3620fc1e091e719b233d66218a6a99e7146c2ee84070239310e19c898d168e1cd439c87370cd62dac15b81b72f1608743c2978905ba2a125b5c98d168e26545c08ab3153a393c6b986ab0d4e3e2230bc735149e20441c68563145a27c44e69135022e185c0a681570786035419c8085012a2a140e182dd16d649ba4d6c3270b0a0c9c29591350e6e1cb44d684190c0a420c09b8c4296d7065439b866b273a067438b45058e6a141419345698a361774254811c8a0b59e459143278e6a2ba43488b1f0ad2293c0ca8af70a421cb458d8b0d145a27c44e691350e32407c4c78995131a301c6ed8b471646337c5e48d950172234c30886150ade2b1c1938ab316d626bc2828a6b0c0a5e14b824b6b8eb21d74407838d2c5d14160c489951bb6263c6038ae9145a27c44e687190f2e26bc27b8a6b0cb2176c944813f29461412193c427149e02e451689f1139a045c193910b15b21aaca5443278c0a5c1420c97850b3229ac01183268ad31cd4574819515ee2c343488b1f0e5a44d439b87190ad22dac67985a716361f545748b0d158e10c42908a2d13e227344ca898d1702337cb0f962899e702bc1db8187163628b44f889cd19e63ba45358cf501e20bd43ed8a85131a02fc0e782a7135e)) (q (ReplayFast.packedGroup 6 0x5b04830505b8536416a24aceed21a22b4c08b8045012638a428c91eb15c62bc42c68494a1a34eac93d505b8a264dba763c5e51d8d37861da8b0698db3bb40c5905b15a631b4b5090e521460a642ed90d122a23784b715151876a1f4c77687190dfa31243dc878d067209cc1f150d1a0b62b4c7768c6d214616749b8850b0bb6439414c96f700c637848304c6d83163bb43e983b50e322c5cb4a8293074a31b48685133a17a4eaa82dceed0e32020489985130b4e416c58b5133958244cc57850e5a756428a868d5450ee6144c37e87b898ff3bb42cd923514ca0ed457e8b07039e2924a0193fb158229fc00c8e6903522b8c63f889e9dbb102c8c283030a36255401390d1010a150448f8b7719b653c262ccedd1716469a324c2a718b256021daceed2aca2c5c77683b516261b5c02b8af117a635fc611908f15a629fc9a78ae30656177c1a3971d22ad0ed677683b5155a2c5c3b5908f152e0e3c1da8eed162e1dac6408eed155a015c5788649211e2a5c4e391452d964b2c41f887b0fae263c4c68c45168e551c3f685df1ae60f0c56980af2d5202e461c8ae2a11f39144e8d6951011192603887d8876b0ed47768b170b7318b487243b5876a3bb438c90d2876b0ed47768649162e1dac84b43f78a36102c90e43b59dda0ed48478b16876b0e3477686db14ca19243eb898d168e263c4668a97055a0ed479281cb162e2bf4393838d228a015c1d38af100c6132cba5834b2ef50ed657e8727138e2a5c1c69145028a0ed402b8af10fae040c02882ad131e26344668931168e0c6417587ed069602ec0ab85b90b6e0fdc4e846498c920e9458b4649962e3bb4149876f0e32015ca1e908f2a8a2bc4b7d86490a222b8c1f18521067250443ed8a7f269e263c4998c9124e22bf27fac0b91fe945163928afca27747b456951338bbe146c08e840b15f9442e319862f00c51e363dc8ed70f1944263138064a1ef0a649d550d3a886485c86950e5874e50f2869d44300c6431e14987b8a18b06d4bc146bf965a15fc2bc80c30ce21afa596c7cb165942a657e87272e95426e2d39114a12f5a54407508f8ed6451a835c585088615e2830c1832405416e9b8904baa8a5a5214bc29726dd400e6a38a0f03561a1a7f9c035096612ac2018f872dc93dee20587c317ee34fc0d481ab1ef220cc6a384b3095a150c230809500353d863ea8c47143d3b0615383591d8231227adc6db20213b362ce85609d6f19846448c45126631bc752c2bb0fe1390e0c58c6c9bf70d448f64beb8cf645ca5e9c59b192d2f3ebc2939e93770e5c0b983c69293170416f4865897a138a37ac0190cd2316c7668f6119b11aa605980890c4314fc98680d686570cac54b9663153d15d6220852f0c3a15e21ddc6a915210cae37a8cfb0776336c2ba83bb065616a454486f5152e219454c86e30c422a7a432ca6f0aea2a2452a8a95039e2f3c1428a9f109e1a4c1c68a9d2bc225221ddca950aea2a245458bcf151a07b454886f5136e28044ed8a390776163c8f78a9910ca491c52a8019039e369c44b8c07188a2a5c5e38a9d0bbe47b41a991f890cb473c37a43bb8aea2a2451c8a8b179e2a3454a81ed1522146c37a8a8f2abe10c41de856f14aa249c4979247192221b44648a6f2a92338404a83bb247915d65458bcf151a07b4548851b0dea2a542ba8a9903e21b8c54e85df184626ec547955f086215bc4938c071b0a0ff47bd4575a35a2a545e983b7179e2a340f68a910a361bd42ba8a8b1472295400c8a8f086228044ed81cf2abe4f246ab947710ca24ac7f98cd320052f4e54a8a8b179e2a3437a91690b1e314473c8a6f038e295451c8095269e00640e791cd015e43225e7cbeb14aa37ec5448bcf152a1bd45e98a8b01e628e41de959f151d37ee9fd8bcf953e2fac52a8a95179e073c37a8dfb1e8e2a5c54c8a89050a29bc7b28a9d2bc225241c6884e9bf71bd45e98a8b17d629545378a95147239a454785891d02473a5e7cbeb14aa1bd454a86e328061f847ba8bcf1516168c5478a6f1cd228e25e7c6f50dc62a545f58a551eea2f4c5478a8b01e628e41de8bcf1511322e2d18f5a97d73adc37a49238b361fa237ac9230dea41ac37a8a9f12463a94545832b14722a5402b8a91151e557c29084310ade24ac4978b8111922fac3ac880b071a2dd46fd82fb269d248e54f86f5152a29542cd8c8b0aca2a747218a89192629bc9a48e811245390e6458a39153e295437a8a9520922a3c7219403077a2a2a824c62718724ca4a004e43952a29540e783b715261bd454f8c8b0aca2a742cd87e1136e2a6437d9343152e11349e28959109e1d6c1c6955d118223146228ddb1af1322e37a859b152a2a4c52a86611e8e336c5448a6f269e4d1c6458a9d03e24314bba85171c85322eaf08c8b1e8a300c2ed8517218d183630693ff27413a06b3c8a9698ff0ff46614923951e28e4734923b15151bd654f892320922a7437a85a51926328c63f93488deb2a240f68a91151a412454e85df12462a5454986611402276c2d287e124761bd454c93432aa63a0452a92b3152e0a144d289ab14de1034202884f12a6230c4178cdb071a2ebc9e2812324d20abc9205049951a07b45488a951526146c4918e438cc2169454b87e12caa1bd419c8a551e8a29bc45793a0924707b45488a8d15262a5454590491c86) (q (ReplayFast.packedGroup 6 0x1ece54083a525b229c2148c2910f665a522c4ca6f150e1a5453f42979a5637da0fbcc89188a19fc3f783fd267d05f60be8b131dda162456080cb0dde167c1da87191eea1bbc28985a50f821fa40fb8f2084ef05f45898eed0b1248ec560417d8b3e2ab46f083b51c72271c8a28b1700ae2bc45b087db131e2654622893117025abc14b817d15a6177c28d91ed18ba047469b89330466351c43791c507d62e520bec2770fb6263466f8b61162e015c5788589158237848a28eed0a2616640be85db0ca65174b4a8ae304962f2405b90a882fb162456082770b322c5c06583b50b3e2ab40be87db131a337c4ca8b8118b6263c6228a6516c2015c57887d31bc238e48a28c491a6a551c19c8a7f05664f0c5718bc9016e42a492281a327cd02de2908615016e15b213bcb61052e0ed471c8de10fb626545c096af131e2c5c02b8af10b122b044e38eed0f1e292435a8ad30b4209da35ac5df1bb10a5e8a280470092012c85442778b3e2ab43ed8999105e263c6228b170b122b0477687190a260a5c53f83511a6a176c329865d2d2a05c43b9827707910a5e58b8eed0b122b042898719052e176c32996950ee65144405429781463bb42c48ac10a260ed42cf817d0fb626545c08c5b131e31145328de11c721c64624954706720acc16e81a31b66073c3ac81e504ef09dc3de417d9dda162456086f3162e015c578859f155a0ed471c87190a26363414b969521a22b4c2ef851b104e29fc0be858d15c61f6469b93d9131e02141528c450fe60ce40da82dc82fb2c5c776858915821bcc2898d8d2d2a1c643db877100c60a5c8688ad300ae2bc428d87590b3e37841da8e390cb605c40be8181008a292459387d9091612044c78995132e005c21389331702320c06c82e30d692d8658b805715e2167c55685a386aa179462445978c4a4e0a2c4cb170b2e0ed42c48b131bc238e42d18ae312471f542188995131a2e0466f8f89176d168e77683b50b122c4c2cf8aad1bc238e48a286270fba26545c08e89101259dc5c5838d0eb2018c03886ad0d5e051421781d12151165e2d18597162e015c578851b0b0a2b4a318c6b104ba1ab22d1cae30a4252fa2cbc5891626158c2cb85db162e015c578851b15a651aca194597a97e167c5568589162631241a88a7f0fb2263c622954705661f1c28d8ad30b2e167c556835114fe0ce42c48b130fb2265462d8de12262028c17c82dd14ca068c3188c308b2f1624589859f0fb2263c622954727862c5a2c4c44d0b3e3bb42d18ae312462bc42cb8b61180a146c56985891ac9301653f859f155a0d4452483b51c7219246128ad296c3168c571858f1dda30145b04c258a560ed43f38fb727364d6a5b0cb6114ca0ed42cf8aad0b462b8c6f08e391dda2c5c5da832b0aa2109c8844c11a482079a5dace451716374a5b0c5971492299400c859f155a37844918af1138e4514569851b0bbe26cc5b08afc923f247c46f4b618e4e102c8cc89eb1442351c48fc53b055e247c40a8d012429165e2d18ae30b2e2d8466e8a7e96c337841da8afd0b462b8c2cb859f155a38e47768b6107fa102c33e8ad3260614ac608855d117229940428c5b176a11442d54b618b3e2ab41a883b515fa168c5718e391dda300c0d4903514c92c9e0208511098643ca491c7190b462b8c1da81ed1daa308a2d1d4bf1bc210c42cf8aad076a38e429085a314ca358c1de895b149224cc1538cdb14fd168e2908de108620ed471c8eed12aa29246ab89271c9a3cf453f459f9bc2248c560849516262d84593858915c610c42d180251492167c53f8c651dda39a47588a6503923092593c9231582167c53f849516262d847768de1076a38e44e391450e3248d453281cf054e2c9c5718f751cf22924661801903363edc57880af1d3230cc46081a9192224cc7b789e714323b0c29491d6964f12545898b611dda48d453289231582167c53f8de11cd23d1c5244923892a2c4c5b094031dd9167e5b0849516263bb417b89231582167c8e54923892a2c4c5b082f7164e24ac5c089231dda12545898b611bc22dbc5718431076a38e43789638964f12545898b6116de2b8c6328de10e3234f4636852114922bc464585a303362c9a636cde1092a2c4c5b08b6f15c610c46328f1496df16246494b61892a2c4c5b782f715a60ed40f68af10bbe31946f08eed15fa45a491b8ae316c22b025b7c49516262c5c53f8ad3076a07b4578851b0bbe31947768de11c7231645718b6f054e29246ce918529c5319658b8c6518da125463f8b1298db3bb424a8b130c22450c02b8af1076a38e456985df0a362bf49ab8ac1081614ec48e89a523da0ce4b3882f71965319602b8af1092a2c4c77683b51e8e461457e8ad31582177c76e44959dda1c6424a8c650a26412c58b4c65892a2b043ea898d19be2c5c3088de100ae189c5788e0515c512567768de1076a38e438c8b1700ae5bdc578849515821f544c78995188a2e046368c6500c65cbc0c19061101e0ce43ac87f323da333c2ed8ad31f522b8a636cde1092a31b45248ac10faa265462d8eed04ee0a6c53280192d6d125658b805715e231b45248eed076e37841da8e39138e451438c851320b629943eb898f132a301c6228c5b22a209dc14c90d115a647b42ef851b092a34ec49981cf055a07a403393dca2a35bdc63280630306) (ReplayFast.packedGroup 6 0x2aa40f3832b06760a2c8af96df15f6598c57e428b84d2159414546f595fe09a453d8aa92a161bd419583290fbe598c1da951527762694a9288c30dbe308c853870a8fbf2bfc37a832b04d229ec0c9805715da3abc4e189e714322bec4a5863f0f0e19943ef88b711860b14161960b00ee204a3efc8cf134a54ccbe18b3c8f0f064cbd8893311d621dc0e888e1119e26944598d4d062e2cf4162812104121c845f3463f80ae18fc57646f584d2015c5768eaf05221a5471c9515134a23ac31fca030a42412456f426984d20c8634a8afc84d309a458181e719262aa431f8aff06421f9417d8a6119b62914195952f06824bbc4a588e315f6230c91c8d692226189c56f463f83ce1f9417d8a6119b629146498aa9192e48ec57d8abd077a2b7c3138ce715f90c8640681e72d2a09a4581884f04ee1f9417d8c9310161f4ca30875915f638e457f95e52a4a439a134c1e719b6324c02b856504d2280c31f8e890642203231fccdb0aca015c501826903ce324c14f82732cee2024190c61116fd0a7e13481e7192617e445f81f119b65a5440491131c9248e439e878683cf015c2c7859b03ce0a7c15a9792853f25840f39663053e0e342c7859b1f860c8432f86f5269e4aac57143218642079cb31858f0b3616942d4863f0f06561a31fc96103ce598c14f858f0b3616a437a8ae30fbe18fc19546f583ce598c2d48a488c7f4d3c1c68fc301722dd446088c714fe32444778d950ade18442138c9d12820e9c556833b24550c860f3858f0b36169433482c98da230920f3c9610656163c2cd8fc30b4a16a402b82c915722b745658a4115c2079c53b91a1012a2ba435b8d13064218fc3fd832715c51ade330840b182a08fa0f3c58f05922584b858ae10b5229042cd8acb00ae2b742d28ab9053e0e347e181e715d25f2445f8d130e32389a0f3d70b15c2278c4df8a110bbe4664689924714ba00640e79267118223146038c5b172a079c11481e885932584195829f071a163c2cd8fc30b4a16a402b8b8b0592219c46089271252184419082ad11ce491c628957b2e1a4d9c35b84590dea27d452186130bbe52d433283ff11bd239e7e188e714b228d441e8a6291cf0cac15692688643258414f859b03e2202468f85f9204a4cca164c321160e166c2c7896106560ab47e183211266197c5c5829f0b4a16a443496a32a265c3455596951186339c4718b090592298c81292ef16950b2643485a9148e166c5688c91180e25842d292470dd6563c47382c914f90c865c5896106560a7c1c6858f0b363f0c2d285a900ae2754434866b06425a8ca898a3d15421adcb4a88c319ce238c5618b85248e563c37a8ac6970b29649779025158d27561568c05149224bc05c88c905d50c86218896106560ab46038b8b0b1e0a7c1c6859b1f8616942d4805710d219acb51951306425a546338ce713aa2d8483e856f1aae54144fa8f6f17922e144b188c92969275614f8b8b0cd621a4a89969519ce301c2c7859b08623f0c4b085a92d460c84633832b055a32441c685a500ae24ac4978d0111921adc4fa89d5148635c451d8f6f2bd637b451a92472b1e55ec51b819319e91ade6b48ce10d6e491c5384b8b8b1e2584195859b1f8616942d48b8b157a2bec5228431055a355c493892f071623246b496a315512e2e2c7896106560a7c1c6859b1f8616942d4805717162afc5688a47081602e41568c3318cb23041754c3395a2301c1c5948d18be176c34293a114f92e2e2c7859b1f8625841958661055a24cc4b0832b0b1e166c2d485a51f862e2c15689290c220a7c1c688c112b630cc5ba8a3c986736046a14b8b8cc2249c4b0832b0b1e166c7e18f38964f2c245b08661055a58724b0c6950522163c2cd8fc30b4a16a4593896111de2b8c6028b0696c357745724b278b1e1a5457185a50522163c14f83a92d2a202434a859b0b523f0c1c68759164e2c1c602892f199e23243e296ba964f169434a8ac0853f163c2cd85a50b52015c4278b27053e0a4440587e9101a5d14b4a863f04da0c94159906e864b20343088ad3064a29fc58a8a490ffe0ce46c143259f8624a44938c0715a6015c53f8a491efa350214fcb27109e163c2cd85a50b522d84192829f0fa60cac7e1805715e22e2c53e8ad12342291a612cf5f1eb11bd655d8a73156e468451e429f984a0c945b08b27109e166c2d285a900ae0a7c4938c0712562c1c5788ac115a62924a6f85df14ca36142058afd255e1b4417b86f515590a7e6128325164e213c2cd85a500ae0a7c6038b0715e22b0456985df1b0a102c57e86d122950a7e2d4884f149223042cd85a90b1e3f0c5938c2516c21e3c195884f160e537c78c8d690c222ab440782f70f021dfc031818307c20f941b9829e984b0c945b0832b164e213c2c7859b1f8616942d4805717172e2c602cac1107a29225cac5df23f12e2e4938c45180e27ac51089c715e22b045698a490bbe47e41a487230fe90c964278b15164e2e2c427858f0b363f0c2d285a900ae202c40687590c2218fc3ff87fb06721c6456983252f9232dc5c68aad26aa59f25c5c7d3109e2c1a5b0c84f16220cac593884f0b4a16a42cd805703e2313458a8b0715e22b045698a490bbe2d848d08a7f1c9a4bcc53283bd15592d8657e827726a12c9e42790808fd339146d247d3a33636923e0d66314fd))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d3c527435d80ae39d42b28ae90a422bda145c1e70fbe02440cf8c9319b609a43f087e505f6015c113823f1afe2354308966306560ed41ae828b0a422bcc96c8a5e86bb297496c8ae485170ab45a79713146a35c449988e125dd08fe19582ad00ae1bec5778ae11556291c2908d6911822d3c1ae838a844f0cac15686a30cc21bec83881f1071e1a9411f8341071e198435182ad039e49a499288c1118a277464488cd18b62b7455c8a1113c629046b683190a4e14a400c80fd1821067e40587df03ce024464987e10fca0bec91d86dd19b6067c134814f0656015c156822715de2b84b868b0d0a422304bcd838a844f19843ef832b055a079c64987e10fca0bec91d86dd19b6067c0a78809071a184402b8227051649a446388ef2f362ba45278dab15ed0e1632084770ac2155c16687cb03410a2e0f387e505f6336c02b823e844f0cac1568057044e08fe52f8a3514ba1484955422786560ab493488c711de2b8c5248b151b361594569419f8fbe4f120a7c0570656053c1c6884f2bed053e0a78a57154e2aac55281cf0a421984bd8414f8fd62ca40a7817d15e6299c58485210cc24c920bec71b1b21053e1a089a51356230c41796f507820a146ba8a34812318fc048814f1c822b820a7c63f0122053c55587b300ae2bbc0f387e10fbe0cac290817d0de22e7c46a8a470c222d3a0bec0570c7e024457785210fbe0cac53e814f15560cecafc8269143a27144f487b303ce1f943f088670df60c1c53184bf03e23d144678b0d0cbe38e4b3f8ce7040e184438882270f5e2d042ed911a829f015c31f80910f662afc53e81e70fc21f9413491ad0602291c37d8a63180207c41458ad1161a213cb7d817d1c722b844ee8eac81231ecc0f387e50fc2219c31f87df065609a402b8661012246b418086fb03e20a2c42796fb029e067c52e8ae90b3e487a0cfc66113ba08fc42c887711de2e04459819f14b2260c563419f8862355c6b18a34829f29cc51b91bb14a5024613486610f66079c3f087df065602445398a71029e1bc45298551264a109c2188517070a29da0a7ca710f66015c53c863f0fbe0cac0f39775146e2354308862714ee14845a7409184d219843d981e70fc2219c31f87df0656015c26c86f1173e23543088627029e39d42b2842f15ba2b945208aa5157228444f18ae90a4e0cec38d8b3f134a264c0cf8953012235b4737442f8a422bdc50a89c115e62aec5538a43167e4da44d2414f86562c9c330883d071e053c55c92ab1479053e3308649085e10c42158a11137e23ac4998eef119e23040a74649871e0cec3308d9d148228444df89330c921e1c46093670aca2ba241ecaa1147623b4477883d15492356407952f2225136613487b303ce1f84433863f0fbe015c37d88d509b2189c0e396fb186e339c1c680af0716319246ac0570fbe0cac46a81e70a2e148446f86270af2111e909844691ab2aec52f8aa711aa57aa46fcab92ba2235452e44d98cc21bec0f886a50656580c4758859126621dc9f488cf16ee316c5c088c1116610c461d8cd51ada309cb57906d1772260c31881ab14ae0e3c8ec953301fa3d2441f840109b20fea3d9c1e70fc2219c31f87df06561bbcbd087b3101647dc404971f00c6189c1d288df1c7215643018fc3124f49743e448df83ce1f94bd087b310165c7c8fb8063074a0c1c40486270fc259547658b452512061c09e865d08fe032407747b3af42079c3f086ef0fca219c31f87df065609a402b8927109e2024b5186272d2a0c1c03a87b31282298c52f8a5d252a198429088de92835a8c3ef832b128225841a3868b1c6a2aaa4b0cb0d24422aca4a0c84f10125a5413586272d461f7c19580570e321c6c3888af7161a2ba4559865f0a424c923d9ca8514a61c6c3d94927af42079c3f086ef0c7e1f7c19582691c7254645328a7f03521a044ab88bd17722c52473d7a103ce1f84377826900ae29fc57895191c72148443b894f29d61a0246fc877129e267c3408dc1261e2cfc52b4867a69e1f7e405880907525a5231fc291065618fc15487c08c7f18fcb3181e70fc21b7c532463f8c7e598c7208ae28c7f598c53f856310160a44195966304d2015c31f81f1101248e4b4a8e9f0ab2176c3018ac115a62ab4205897f181a523231fc38d0ac60a44195966304d2079c64b8b1513062c444599149168e2ab48d696ba84d309a44278afc84f3060c031426984f209a40f3838d07460e941d3934f2d2a018ca6787df17de13c43bf84e70c7e062c7eb8e39148a4aac56f47df84f20e944e8428b874a0e9c031969503ce142caad87e484f30a2c13c86f58fd2423c3b8951a84f30ca41958269051607c4581950b14f62aa4757805715da270c4f381e70fc2359464b86f101962bec53096df1182230c64888cd1ede238c47c967f2a6603f40818105102e206c43d88a502ee082413c83be8643180c83f856503ce1f94a0e93ed0ac2039468e428b86422bf4195805715da2aa43ef88cf04d229ec1949533020a040c07e833b11c6079c3f28aff1386279cb318afb0516199440b887b0dea54941839791077d1bd6b31884f0bf2079c02b8b9f2f42444c308862717190a2e57d8aa904d229ec19d86f5160618fc7578877264a22cc5308b9f05151f7e31f82691d5e1f7c14886951c7223aa3efc8c3116e1bd4581826914f6) (ReplayFast.packedGroup 6 0x2d4446781e71f5a255c45e897f25fe2a7a0f3c091054e28c44e789f3156a1c6438f871d1a0a0cac886833b0ff636b42f9866328e22be20c6c58f210a180c072865d10ca4a2a075cc2301be39e403a809101d61b7c54382a716462ad45828ac9161e0d4438d8b3d0cc226944c9895316a2021433f83fd1ff103ae04880df164601d455a8b05150e03863458a6c81bf163c3f086d10b1e071c8648091150e024473c80750b1e3bc436880af0fca037c070969101962c8c55a8b0f13e628c45648a6d265e0d4466b8285118223144618397072a32445c088e327c250ec1e4884902424b4a070c0910b1e581c8428693162d02460f3809123de1f843f286e90166336c07581c7186e03840a740eb831a024405981e717b203ac8f7807519b61f9418187e10dd61ba402b89eb1442271c5788ac114ca2c1c5568a7f08620a9c0e781f50fbe5a443ac8b15241e1acc390872312b6258cb538c451192310c69a85e5108107d60e782a7158210c455689c7144227ac1959751067657ac2a888c1118a199464888cd170223e478d83172c7e50ec451810304b1063657180eb812202cc0f387e506061f843748bd923de1a5442788690cd617e4a8980ea829f189c2bc8449278d02ce059814f2d46079c04887e517b247bc404880d26660f4c5f7414f83ce02440598c932d461f8437586e917b2189c31591a3160e2b045328a490a9639a453f40b38122079c3f086e917b247bc0598695109e21a4335952f2a265a5488940b38122079c3f086e917b247bc0598627029e2354ba290a0829f079c9e140b383ce02443f086eb0dd22f645838ac114ca2b8c55683bd149102b63ae929a8123079c04880ad0166324c66d814f1afe1e043bf9695222620320a7c0b303ce1f9417d87e119b6324c056828b012209a402b86fb0ee61dc43d4969500c6196c0af87e9044e08fa059c0ad0122079c059876b0f021dfc3e980ebad2a018c02fc05f21e102ce04881e70fc202cc406827301d61dc43d4957300c503ae0f387e50fc202b404897750df60c04889805f229902ce0f387e50fc202b414580910c2218b4b4a88070efa1dcc138826d2eea1bec18080eb029e29fc0f387e50fc202b437d83012eea38e4145826903ea2b4c059832b04ce0c840c6426788160c9455c41f583ce1f943f080ad0df607d4bba8e3904d21594a8c818d07fa155c3e594d2831b0a9c848414f80ae145c73a855b0aae4e44a4f847081d702b404896950ee65dd414581e70fca1f8437d81f506021df471c826d04ce201c308875904d2176c07595190e9a2c540a793ab04920ce43fa89a512a622dc33f8a7f07fa0a9c47590430589053e71c8ad320ce2e3c83a8b3f2566269448e885481d702443be826d0516159472d80b306560dbc6f340b395a62ab453f833b2af102b604880ad2d2a1df40758a7f053e0cac0f387e52f4202cc04880ad2d2a1df43c087730c5618b4145875904d2336c947814f08ee159445f93d7031a0b4419b87fe85a3448c9448d1c853f079c3f280b3012202b4b4a826d0f02201c315862d05160a7c1688cdb251e0acc197929d2872143432e833788963422168c091015a5a540759358853f0c4407580b3012202b4b4a826d04e2201c2c481e70fca1f8466d82b3065e0da4168836b27560e1487940eb83ce024405696950efa1e0471c828b0eb209a402b829f03520cdc28b87c71cea370c4ad80eb15c50cdebd080b3012202b4b4a877d0f0238e419b832b0552249a19bc29f012202b4b4a877d0f0238e43b982691d5a0c8638c8d052a310c1e05e8846853f5e8404880ad2d2a1df453240b383ce328c6498091015a5a543be87811c720a2c1348057235a0a7c3f587f90aca0d74195934f10b224cc43b8ad318b623044598c2715c629fc7cf96bd01661c643fe83792f8d02ce42c8b7711da424434083830352492c52f8a35020a02cc423429f8516024405696950f02079c649877d04da201c3168057060e4d3c14f4307856e0cbc19b8365022903ae2908db315dd02b604881e7015a533c3f2923b1e8603ac406429f91ce2b8a075d55b0a0e4cca056c091101a09cc1da81e70fc21f94bd08487053e03ac1d6830702be3f6c32d86090c0611fc05680ee81d720340488273090e0a7c0f397a11e8648ec3f2869507560c8499983071732141c5f7865301d6181c2118482890f079cbd08f4324761f94406809104d2121c18886952a360eac71c850717de13c432995d901d6176c66d807509060ff495994e8890f079cbd08f4324760244406827305161d64134832b075a057c32d84f708ee053c66d80752bc225da23bcab3161a29ac3309404876b02441da880d085f09cca6643b58122079c02f850717de576407087e4851702440f386270fca0a2c1da805f0a0e1d2c5f780e116fa57621dac28b0c4e308c4068b7d2a364f12145c1e70122308c1458627076a1e043bf936310ae018a1dac1e70122308c14587e50c4e1bec17d81c7090d0a2e31387730ee21ea4031865b033f057c74440919c82067c04881e70fca0bec3f08cdb19261f7c1348057044e08fcb318aad04d21f7c0f380911926336c3f087e505f6067c02b8227047e598c571809119b60a2c1ae87df0656079c0cf8c9304d21f843f282fb00ae089c11f8d7f11aa1844b3182ad076a22fc2b2871915a62d3cb898da2876b)) (q (ReplayFast.packedGroup 6 0x300c44b895b0b5603862288dde81bf01d458e80df192e038454381ed0c9601d458e8b0f01be04ec53691ef160a03fc0d486611b622fb2070cadb00ea2c740f88b2303da2be42ef864b161e037c09d8ac914da28c44e789f301c236f48b491ef14a22ad458280ff0032198469889b3123e1c9481b40e180ea2c7456d81f1164607b457c85df0c9604ec5648a6d161e2bac075843114a232fc37180ff1b6e377a06fc13b159229b42c785a914a2037c0758b0e81bf29b409d8ac90b52294400c858f1f862bac56d8075163a1b5c6bf8a870ed202543348f591f2e0ff405c862080eb04ec56480df160a03842cd8bd9161e01d457584310f1e2c5c5e38b2314da273c4f981cf01d629440798a870fc20a9cbb08af90ece039c08c8ab52c0e0a1466b838d072e079c74286b283cf0d444ad8963188a23244178d3518860f242f281c790fa05da08cc119159103ae57580eb0f861f1c6f841198b363d1c6498a511cd22a1a03ac0df160a03842cd8bd90f1e2c5c5e3813b00ea079c93080c51f6d038606f8b050232163c5ec81ed15f22c5c09d8adb01c229445e38b2303ce45a454381c723423d5c19541e797b21e3c58b91cf2c0e079c1b5870882333f0c09d8ac901c2294458b80df160a19ac53680eb05922c3a075caeb017210c40e78d57225624bc3e288c9090503863c78b1701be2c145e3813b0b5201d45ec8f3515b62c8c0f68af90bbe2b245758b0f08623f0c536878f1462273c4f98ab52c0e038415982fd01d604644608c07188a573c70b41198f8a073c6218b71072e0e5442683250eb638ba075cd63112a256a070ca6d156a1e3c56d8b2303da2be42ef8b0f1f862bac51889cf13e62a1c70192d71a6a1c843918097134a21044618c432d9d037e3c78b1702762b245368027139e27cc06f8b2327623cccb2a979b06562ad419c8a87050a06a44bf88b9116632445bb8c5b168e232c470921b19b2079452885a900ea4434575960b03960efc05780bd02e203bc40a8821027a21e445483812d52088408c82090629037e09d8ac914da1c6c33a8a31139e27cc070832b01d62b6c07f826915d63f0c96d85e90bce037c5288019055a42443548663102a49046a383491799037e3c786750fd6038419591ad01bd09a63c7813b00ea0cac3f5878f08ca45a406f40eb81c20cac3c787eb0cea037c2cd80e1065629b464994f281c304ec3c78ac90cea2c5c21080eb0cde09a4575857f08921de40704449962e1fac33a8deb0a8e010401f821d0eae13b2075c3110fd604ec3c786fb01d637ac11f876729ce166c09d8e2101e654b2070c42102761e3c5648a6d0e361fac33a875901c22c3c3c584f309e203ac6f594010ece2bac6a1895b12ba322475b897918de2a1c22484be81d72b6c1e580ea81c304ec5648b170eee018c1348aeb01c215fe56d83cb21c24b6a070c7590f1e2c5c536859b01c22a1c1598c93156a0874142897506725662070c59b0fd619d458b813b01c20e840c193c702ce5322134c6750f1e2b2411f8adb0796192c1348af8884304ec33a84210f1e1c6c2bf821d162d15fe09d8b170cea08fc575905907fa2b24346875926a62c3c3378f850e2915960c197248a970ff433a8ac904361a343ac877926a62c3a09dc5a502762a1c64992290dde33ec09d8a87162e5e6c91c8b2314da2c3c0e78b05163a2ad4bd381a30e3625643ac9607162e0acc339821d1e3a15dc0d045479e3a151c283c21d16b65e2a09dd2290dde2c5c67d92390b4a0ae42b280e10a0e4ec409d854a8acb48a43778b171e662c7467d8b0524722c3c5368b232c022c8c15c8cfb29cd13b6388871509da127209dd23b01222c5c54385650dd2106409d89508acb02445828b0f14da2ad458b80e10c063efc7e8832b0ece4f8a2a5c64b2e2909be1979599076609bc36345079e7e07b226cc06100ba18f225fcb1d1b162ad2243cab915d22b2c7128ade8907354c575447f812a2d4a23bc7cb0d8a1b1c221958888971484571444983463bd2211c6890ab9102602b8b23153e1f5c4c68b47131e311464480571bc6418c38d8b790fe24b9c1a58b0f055a31bc3ad866113e628c48bb883f1082529444393da87b32a7c5828b1d0fae26546ed908d1702263c6228c89139e2c8c58793b51bc6418c38d866129da45dc3cc87f11b6651221e9c7630e210ed603081d52a390e161ab905d21e90de63e7855686df0ad416d435d8812026a19bc42907de435c067845c864b184c30a884c8643068c5f64303856e2e1a168cbbd05950a7e1528ccc85174ec453f40b3816628dc538828b14ee35a45378291150d0a2e8238a86816702cc6178a8284d3177c71240b381662a1a133c1c103fd03865918ab5160a038458e423f80ea089c7ba823f04b314ac2c78e3e847f163c3f28f75047e14ac03a809104b20ff4aaa909d0fce3e14020949f097a1b7c35c90f307b2201497f832b14da2c8c5828a8729fe2c7212cc58f047e01d4661423f8a5601d42c78f750fca0bec37d82270d72386a113c52b0b1e4d6c2bf81f58c52031206fc0df163901d62c78cdd00e9079e159866b199a06f410e895f1e1614143c5418da9a22bc2075cb23160a2c3c07f8af90cc2177c95940df96462ad458295fd14d901d603a858f01be03ac3f297750ce206348b081c71cf2024455a8b0515922a1c53681a915b6) (ReplayFast.packedGroup 6 0x22a4466804d04af0d1c15483192afe095c7f5404d988a4b9c6488691177208c41a387f3201623341548bdd096613b44118861108a22a4162853306ba1c6c2f58889006e23dc2d989330a8e1a4c7a48413001e0132349c3471922311418d869125ce2ee411887f3201623341548bdd096613b44118861108a22a4162853306ba435434988890a8e1f644ca8d010e3602140d183ed20324edc55484bf15411a4e62292e719222ee411883470fe6402c25984ed05522f7442288890a8e00541fa8fdc8d23037c18d8ab1071e31140ae80df00ae4b9c58c871b16022c4c3358719119a59fc10387110e2a1dec92f968487171dd4786431b81be0c6cb518b1286370c6c1c58f0d23464ea21c5c31b2d2a32441a382a9188a057416280851772068c5ee805709da2c4457889eb2a2a4b9c3f991c30966176c805818d0716210425f90d51eee420c560893315c61f644ca898d1036340466f8336863732441a382a9188a057416280851772068c5ee805709da2334125930916222bc44f5951525ce1fcc8e191ed0966402c0c68823108a210425f886111523ddc5608feb06ba24cc18d85a90fb23d2400c899507ea0fb4483468d95aa1c6c567438b8bb606348518a4882bb3114973871907160572344d7cf2d2905760ae8c45068e1fcc97384b30f1e13b464882a912662f74805838524e240ea0aecc45068e1fcc2ed8057119a1fac15486890ad22a9c29085b3154a0c64313858518720e34a2e86572df6142c0ae96868d1331141a387f325ce12cc2768c9105521a246a48bdd058a402c11885370bd621044f08f768d1331141a387f30bb614cc34486270b0a30e432b815d2726420a344cc45068e1fcc97384b309da32441548d4917ba402c11885eb108214844f18f768b73198456f45ab93de272c59b438b80ae13b46488c45068e0aa42d5864104ee2bc44f589c715fa260c3fa8bb914ca178c2f281ab10823ddc1c586db0b72434a320c7651e1916ae64883470b561902322c66b2ae1190632083a5874e0e9471d4641901a3e4464883470552189c31596950ee6551428986410c8a0b1404286890d3e158432f8fc312651a2602b80df119a0d1c15483fd24be19245898af115c62c1c5608521223a1f6a33cc6e72021192638982071b960c5a31fcc91068e0aa4938965081bf024406f45a9846250fc2a340df81be16a46228b0500ea4b9c38d8b1d0de22f9206fc0df188a0d1c0488af90b4b47b456d40df8b52311402b807501be1b7c040972719622c1206fc0df19220d1c15481ed0a5a16922d4cc910b52015c31f8b17068e1a4433585ab2be918fe2d4805700ea1bac64886691772068c58b81950d3117362e68c4e8b5318fc04885a88897112c49945a9980e2be42cd858f0b522b6c2ef85c28c7f32446228347055218fc97387f317720b1438c85db0346021434c87cb0cd219ac2ad81ed031918fe375863e88471f2c211463f812201d2310c04f021116ae0d18e308b4b166c7ec43d38cde0f4a276c4ed0b3f28a42c4c091146113b6648834705523a3c27645518e3609a2276cc450b3e2854648802d00520124025802b008e1544ba484ed141a0aa45dc85a5126614842c48a108b4b19e4973459f89da283462283470a5a1fcc2ed855b237a0ff43ec89951a0216647f0455180960124023802d005200ac2a8866b2e95162685590828aff1cb4ba5455189da2834b4283fd08321f5c4ca8d011fc113b662284ed1bed151e33c81ae89db177cad544bf883216642ae85610f96176c8d5869e809b0d1c15482c5010a34cc86a89831a9e40bc7ee887b13c2279c3ed804d002200544ca89971a02320c06c845d13be10640bc8599094b2e2469a43ed87da3eca232c293031645bc1f2928928a11146021803f0c1d10861f785b52062129479884d5082223c421d43cb80ae2c742f98b2300ae089c58280df1c1a2c8206fc5ef00ae01d40f686df0fc22b6c06f8b1d044e2c142ed85f30b4a163cbb18b2281bf015c03a85db0de217bc0f68d7f0fc216a402b8a8703e22c8c1e5892115b6294404a80de844f015c0dd8421044e17cc591442180ae00f42108074844f015c3e680570376114423281ed162e089c9ea446580ae176c59087d72ad6263c0e08c451b7e57d2228c0570bb601d459087d72ad6263c6228dbf1cc51126b878062884b48c403141bb8cd2015cab58b17032a06ecafa42278382089a210c6eb00790c563e78faa85a70b4c29c868685a7068c51889f3010a0b7c17982f514da511c52842c9873e56f424c96b284d31f545f987a084b31a5cbb38752844f0654afa41f78e6a36e480387fb0dda34520f3c823108221d440d83eb238904ee121813d008904665258aaf1ad22b92075c50d082e122a073c66b1f8e1cd40c886972f761c5206fc32b068e411203aca6d02762b2403a8b1d03e22c8c06f8bd30b362c3c07380f314a203ac5b78f7523de1f9455a8b050cc2089c21382591bbe1544169895b0656109413b81f681cf04ec5648a6d00ea2c7406f8bd3161e07c45918a8717ca1b8c58281a901ce2bac21881191bbe2ad44ad8c912605039e5368a8700ea2c7406f8be50dc62c140d48bd3161e166c09d8ac901ce2944661801907fa073c44f40e781be14ac03a8b1d17a62c3c5f286e3160a198453681a902762b242cd81f116463d1c55a83510d76))) (q (q (ReplayFast.packedGroup 6 0x1d459080ab153e066c58e82c9150e19bc04682b505a62c1438d81090fa10b4e38881910d31066e0558a9f00ea2c8417d82d3011a1d8c7d282d30cde02343b1870f0932089c782819b06461d8c337870f09320f2a0cdd575014a066c0bd90d285a7089c04680ab153e01d459082c9150e0b4c1a3852d082612641ae4413808a02941e5c17b2dcd0d1e169808d044e01d459080ab153e29b458782c9150e00f43ea8323068e0d7424c849b02f6018cad190c686bb405cb734347939e27cc51887cb0a5e5b9c575817b00823c143ac89ae82f70114a08810d02f6050a191c07516422b6c0468227056a02ac04283230a2e14bc61096e707fa188c0c196b1282a16b2191d5930932126c3c285d32dce017475a42d380ea2c840558a9f05922a1c046804305325044a8142278bde089c58280751642176c0558a9f139e28c456d87d5131e31143f787f30e4a1c9c1a582d31a8d0c1e337917085a7089c58285db139e27cc1568f790ced0b360c1864f0413568c3de415185ea45ba046c719011a176c0a84195934a31e403a950c811b02ac54f807516420bec03a808d0e661cc45a0871901562a7c2d781950f9e14b429794150412062477d85ac832b02345a083750e661c640558a9f0b5e0654166849b04120864031420980ea2c843ea829304962b6c1ba8117139e28c44c7898d188a23345a387ef0fe2179c1a4884510460624454887507c608241c682ad1fee0baa166c08d16820dd40ca80751642405c2e8861129aa56440318e2b05ea2f820cac195160a01d45908b410e3255d405283fd0faa263c64486870346525a046c195160a1c640558a9f163a0c1404681090bae1c1c70d4109855a01d459085af139e27cc51885170a5a14bc56d8aeb0faa263c4c68de3165e32246228cdf0bd2179c33187f129de0ce449e881505a602f47d192490106054c30c408d81562a7c156830500ea2c840ca8b05163a1c644e789f3146203e404685170a5a14bc56d8aeb0faa263c4cb8de3165e322462285e90bce198c3f894ef067220541698306811b02ac1828075164206543f589cf1462535416687570432010424c9729098a531403193952b2218441258aeb17b62b6c5f087d5220a0bd40c58b0f011a0422166c0ab060a09141b98323292e564c16687070fa10c8e1208373277a53140c1976e860b01d459080ab06032a7c17dca870593013460d40ab856e02aa0a8c0751ba22c82055c2c90e3201d459080ab04360e7c75e832e81570b240ca8b0500ea2c8410e82fb17421d6418080632b4648fc2798b1d161e19840558c6114da0f2ca6a85d50a2e0c8cbbe815081570b240ca8b050e3201d4590978f065e59a4ac88361281e2a1c055949c86030e84b1142fb8e06126c9e58f1c85930adc33996cd263a0b241d0849b00c508fe1798cca840308042f285e3108908063f987ef06aa1c9442241ed808a4eac63e415180ea2a1ca868daf131902ae56d807516422bac68189a50fe20aec9ec407581565e8403a40ab82a201d473e815100ea1bac8538a5101561f842c78aeb017207b45918adb15920bec1808a87156a0a9c1a88d5a83db01d4375979482a302ac56d807501fe054436f81ed05f60c143f08301150e29442c78ab5054e2bac88b835106762c8c4be8a9e83db01d43c18151960a02ac58781ed0cc2192c0a88aeb0b1e0d1c58e8b170fca02ac56d8ac900ea0bec1828a8714a211fc45d871b1645054605581ed0c962be45828b0f0cc22b2407f8adb00ea10c411f81f112aa1bc47268b2314a2009454385df02a2317c607891903462ecc31a8200847f2c3c56480ab15b607b43258af9160a2c7458b823f16464ec4bcd9775153e2a1c52880950d6d08fe2ef871b26a102ae055835d0b362b2403a87e50fc20bec37586df150e2c1411f8b0f0cc22bac3b3843102a10d762cd83478c9a01d20a8c075060a47fc52840ab868e2c140a880ab162d054603a81b702a22c5a1a3cdeb0a5a17bc2cd867501024164a6a8dd5202e56440318aeb0a961c6498e431b8a5a174415a84992195095e28a8d568003002c42289671a8e3de404789330002475a0aec599222901366488c45068e1fcc026900b055213b4672800b188a0d1c3f992e7096616a44998231108a22a44668c91058a14dc2f585b3127101366728c4525ce08c41a387f30966002c02684ed1922260c805903a821303b407885a7004d037e0c5916f0a163b5c3df8ed92f5d013664883471c6205744668c45068e037c02691c30fe64b9c25984ed0bca002c42288a904ae04142d98889104621840d181090a661c6c64882a91266151c59089f3160a3f7416287d707ea0fb4042835d132a12fc6809019159105760848533188a0d1c3f992e70966470c2768c9119ca002c82741518cd657d2084c15d009a2b6c672800b188a0d1c27688cd19220aa4a77886f1142095c1628c45143e4b9c466808f02120544b3f8cc90c424c620aecc45068e1694026c4ed119a324462283470fd60aa4188805702ba0c6c97387f309661a445ee8bb9058a402c1188823108a21d4454804d0ad2095c03c8413021247b4ae34413809e0e4c7f5967e809b32441548c4502ba2f741a387f3201613b497384b3177208c401b8969108214cc2f5804d13da18fc394404d988a0d1c3f98c91201613b41548bdd25ce12cc5dc8231108a) (ReplayFast.packedGroup 6 0x1f644ca8d010f6a117c21397bd0db628940cc87590d9a19bc510422794220bdc504806700d201b4172845f141a109c032811f0b16089c2c143059a22359a17bc3cb144a0bdc3ac819885ef039c4fc8305143a1b840258049008e00b4014802b05ee1b1a1e5c02b009600b40248029008e039c4fc8305143a1b84253974a860b0c145188a050812104c516804b0092011c016802900560f2a209cc8100d601a41e38f1f071a28043f48a3088132814512806b00da0d1c3eb838f132a28045188ddb0f3e0f663ac87de86bb5e147ef430580d601b41ec8a01060a28943eb89951bb61e7c3ac914714610c163ec83d91402265c64180e713f20d744fa8305142216349e18a3086bb0a6c1ae43d981ce27e41ec8a2d0812289437987d901ce27e414d804b0092011c01680290056263c644804d13fa0bcc5ff81fd2e92068c5d78719092a40443b28a308813039c4fc806b00da1f5c4c78995009a376c4fe87a10e321c6c5108a190dda32321ecc3d9067230641bd80e713f22e442048a250de60a6c655850e88130ab4035806d0fae263c4ca88cd1bb61e8484687190eb228c43248a2087b3039c4fc806b00da28c43fe87190fb226546ed83d90f4228921ecc6f305362d54595972f07c50a5601082ff03163ba4954816b02d2439414a952287a7416c7d3874518310f2e92a974a86bb0bfc99143478fb231dcb654323a7da41fa18dc5df1b090c1603380691d390bf617f90ba85ef19bcba542e580ce01b4205896f0fb50b4e3738cac84db06d497640e78b1228a43ea899518b6039a113c0af20d1066e04a8bca81e70d44a9040e7808e0124015804b005200b407396b91ee5039e0258049008e00b4014802b2e9603cc33785891452039c50c8227144a1cb47c881a30335089e035806d03361f5c0d189950d32376c65c40e78b1228a40738a2d00d601b43eb89951bb6089c8578a24844f01ac2c48a2900ce03cc3eb899518b607a40e484a684331cb41e9419b8fae2fa47dd417b837a3f1a073c0f302f62864ad480e682f75e6c0798f33140a05ec51286750cde077c035806d13fa309c44b8c5b11323244472897912fe54843d0908d14020ce438c87592766200c362870f16be5e5a0bdc0f303be19bc3b1872f0e221c3c3dc87b71346098425a829d18323b7a084c2391cb503ce0bd8a290dba282436b8a25005600b40238049009600a4084974903be03cc4fe8c27112e227444c8c91121225e47f0840b141a08645168f41140a25fc9d88a0081e705ec51486dd14121b5c512802b005a011c024804b00520424ba4806b00ce01b407981c903d2227444c890912f23f842058a0d0c1a42bc51640f382f628a436e8a090dae2894337806700da03cc44e8899121225e422f84270d9a1d6484640f382f628a4015802d008e0124025802902125d240ef806b00ce07a47dd80f30dba1b5c512819b120a25e410c965514590866035806d215d066e504806700da117c213931b00e903ce36e8a090dae289419c80f30f9e0acc1678a0103363f841fe840b141a166c2ae419b8672240c4858c45105e066c50283771cf628b20cdc06b00d20e3c1df40f38dba068c36b8a2500d6019c03480f305b60bdc17e8a0513ea066c485886d105e036417283be83372824337806b00ce01b47f0845f0816109c50686cd0c1a1d644ba8a2c81e72824337806b00ce01a4036808503363f8422f840b0cfa109c50686cd01e61d644fa879b17e2036a0cdc08500ce01a4481890b180e21b406d89f501462834205819a82f71f5c4ca8c5b005600b40238049009600a4084974903be01ac0338c2703d23eec0e481a302f61f6c4ca8d01044e289415a82dd06720862113c66f00ce01b43b186d920121b3210cc06b00da086450283770aa228b210cc7d718ee54820bdc10903be309c15a80851f76019c08481df184e00ac01680470092012c01497490cde01a43ed898f132e32246038c8301b627d40518a0d02f619f40cdce010a7d05ee035806d22b2282436c82691449042636886d314121b3c5128a290cde01ac033806d0fb626546ed8c5b1a023eec23081a307fa32e434f403d8ce600f2055cfc3011b0ab4597403d860a00f40468227015606d415a810902f6579a084c1b5056a0bcc03a8b210c465df418d837315b6086428b83892bea440406e808501fe308201ec08d01561fac03a8b2103362c74084803d04da0d1c1698322868f01d43f58b1d164219ac191cb0508120f62136c109161e01d45908a6d0eb209b432f8c6084db04240cd80ab011a089c03a8b21153e0b2454395b102f61e2c15a8f0b00ea2c840558a9f03362c741648a870212023411395b102f61e2c1369321161e068c03a8b2113362c14330949c82f70ad424d94d50c3e17543e592dd298a408c4d84109811a01d459080ab153e29b40cd8b1d05922a1c15a866f1da205ec3bc8063028a04243e8875900ea2c841648a87139e27cc51885170a5a14bc56d8aeb0faa263c4ca898d188a376c66f94ef05f61c6c58286bd13350bee3cc925b275d042603a819b011a3b440bd877900c6188c3378b2101562a7c58e82c9150e089c38681910ba257d4582871b021105ee0468075164202ac54f819b05922a1c11382fb0cde1c3c24c87111da20ad43e885c91f4a3ca40c88197008a05ecafa899d0d9a506c236920685f7)) (q (ReplayFast.packedGroup 6 0x2efc59184130caa18443eb83132e2e3122189c98f126229b457c8a9f161e192cb8b85b7055a0c4c6184413807a11840c5850d177e2c8c02180dd05ea176c62483392f810b3e3388fbc84c30184aa595f0846b3f9c1ee406786ee5f042119664807b1184033803c82d7072c0e88a628193015c17a8c3d07460324745817f02290206130823480cf00a40078057010239d406e82f5089a062c2d3846d01921f640b5898f131a0ce4a088c451262337c286806726e25f3415686110bb624cc3f98af714d62ba44e68ad920f616dc01d8105084105ae02b97c10b82108c1f084512b0a5a5432b40c986c23252040c0a305ea168415a8853092a504420a855d0ac24a243e582db0972408c2ed8339128e1f6201ec4610a1e1434021803d0316037417a844d2f9a180406497c10fb20d8404040c985ea00f4230850f0a1a151c20984652f9a131c2d3818b293e196c06487b709022fbc277863d01e205ac3b18f0082d70b3c16a93fd0fc61b0436181a081930bd4230850f0a1a5f34300818b0b4e196c25c84c70bb6152ca98808501e205ac064454ba74e568c3d5816d07c9151e230850f0a1a5f34300803d06c20bd42988ef68a1f169ca088495007a062c17a844d0a1e144c88a841308a20acca0a450f85ea1f64040964d09e72be459184ed95b62c7458285df1bc502064c78aeb005231144e78af916462b6c58e8a9f0bbe47b48db803b20c6378c156834b07da5c4201ec03d01023ccc591403d807a2c5a232c5a70316144c2329114892b0ad4a7a446186ee037417a818b08c111fe28685f10ca911b60c586892d41118669087fd08470f9c12097c08827169c0c5911526e211941f081d92d2a552c0b6863c87971144be043478e32123438942e583160bd432b82e52f9a1894286806328224c4a0f8c6270cad0766289937108ca5282073c18b2135004e7cd865a80230db483f400f8022039c007401183b227bc61781f113d2004c00882ed054a2d9c4f540e783b227bc08f851701cd080e2ce96050c0641fcb7985572f46447c1c0400f801e27ca00ac29b0db63dc2007c9e103b227bc0f889e90026003c008805713ca146c1a389e3002a275c10189d90796104c4ef87db17aa263c4c681a3180e31145a3853b0a7a0bb41fe840b010a0a9415689e713b619a434f91f305ba1c644d489f088270d1c4f181f113d2278410189d90796015c4f2851b03b227bc20989e70da606f46e78cf0882727840ec89ef002a275c1a389e3040627641e5805713ca146c009800f00221f5c4c7898d17aa301c5a381a30a7614f4176867d010a0ab44ed91f31ba227c2101d6bd03b230bc4f7401583b227bc00a820313b1102622086e1165a2cea1d2c6e10882165435f4015868e278c0f889e9002a1b8464d89ea802b27841a389e30796015c4f2851b001e00544ef83a518110f2e02b89e503e227a42ed85df13e2189c74487fb2b16327cb68806309825bb21a3c34713c10e960f889e907fa102c60589e6868f158c0ec942d13dd0bde28986e522310b963148fda84c70bcc3738e0e83e3004c008801503e226544c68b81168e0bb43e286b0844f161c82042038fae26345a396bc83e33fb40ecc09113e50666048807481e70ad413640e78fb6367c83e406d8146157421185610f9e1a7c90593aa80d71b4c33484410d92063c67840698db233fc1328c4c80cf2a3454e91ed1521012e56f8d571489012639787fd03e22c8460c872f0eca2e449d34047ad8651e2016c5e71e5d00ae0148007001e212a014c59f005600b40238049009600a4ba5802b005a011c024804b005201b4ba487d7131a2d1c03381c900d63dcc5f1875900d228047928dcb146101a60798a05005600b40238049009600a4036974900ce07240358f7317c61d640cb8069144a1f5c4c68b4701ce27e40cc838d05d23c1c153836513fa5ed40989732833300ac01680470092012c014806d2e92019c0e4806b1ee63a145f140f3805600b40238049009600a4036974900ce07240358f7317c61d640cb8069144a1f5c4cc882f131a2d1c7289521068e280419c838d065e331c159872f13fa03cc516406b80d228943eb898d168e019c0e4806b044e2812035c067039201ac5008f2523ea28c2035c0e713f21b6c14d976d0ec619bc03381d903e601140c487bf2e4a080a034c7d7133220bc4c68b4703321d645188067039201ac034880b071a0f1c7928a0507462802036c06704c628940368a210cd61f5c4ca8ddb211a1d640cb871080db1c641318a2500d601b4134426380960124023802d005200ac2bf82e5140a039c4fc86e700ce072403580691462098c1c683c711c6230c72886f51401098e1318da485cb4c9c51842279ca2280437a8a308407142c03140db8c02430a033c3cb144a089c51886f51402036c1c6838f00ce281206dc3cb144a28c43ee8999105e5b2c50283a500cf0bdc3ee89951a023f841fe8a0900da019c22f8427132e320c1728a1101ce27e40348e43053627d401280db03fe080c04281a305e627f49298095067228341f1858500ca190c2b04227808e0124015804b005200b41e58a250fba2654680899719060b9450880e713f21b9cba482270c4e28c21e5c7dd133220bc4ca8ddb05ca28440358069211a1d645188a210c4e59e44088e1514090b9617b8a090ac6039c4fc806700da) (ReplayFast.packedGroup 6 0xce4bc596889053166420c88290ac10d7637284190b32144c9d5835d1f9926be17f8eda935345b4532499d85365b8a4c1d2cb23ce4e022c3c587297125f615696ba8f7b1c449b087bc92f7018c28586252cad25e63908b1092ef06a4b0a457783ba15dc1388f1c92eb0034004854092df02a4bc5496794e6025451e407980f2046c08344e5812a1ad225ed087097a13924b1c2eb1abe035a48cc91911663d8a452c5891149258620685dd1b09257e27e8037122d255e02b866f0eea1b1c362843f032e25324aac427194d240615a8faa8e831d044804951872a15723f3c08f012e1f9a448c59f1121251e4c7898d1ede2d1c36f49418ed21f6a49dd38d0f2234fa1c0c603027a091c0228d1d0982194c0b08381287232dc05343818ca6058409e80452f9a028c07183811df21f7c5d18f009273225404287cb0a9a1a7c40181a306720b42207c7c505561a0c002840e906319b4418492f8f96156a493c759194d142621f85090911247e0d48c1682c7056c0b180f4894b0d4416590f5010a1a0c1fe84a492131b643b58069288117060cc8f5480cf066457a8aed12122a9c0338af718362b3448f818b15e6066457a871b05ea32246038c450fe20ce42e082df010a456406e8aba923f2bcc0cc8af5007a2aec3eb898f19122bc470f838b15dd019e17a818b00cd24265798a5f03322bd43eb8999105e2424485833906da3d741c78a9092175954578490994be066457a8af30fae26546ed898f188a301c6448aed159a270457b871b02fa362c5138a9109a60acc3f8907306723eb45cd91588acb1ef428585110aca018a483c71b050a4832481cea90da123de6668af091e30acc8cb48afa74222bc4bd481b8f8e2ecc66f881a80c301843c092e891cf37e420d90ca91bf03642ae81212ee1235620c9126918b5a5432c48bd8a56413245dc66b1a7122e615a94e491530be4a3d489f8cde227a451c0a32845227e3bb87168b17162c023489dab0a5c6244ac5612bde3972436c0a305f24f4c773486b8f9e09b2434c0a305f2070c1b748679ad22ae2133c24104cd21960eb97bc90b33b143a946a18d3e41443504857814a19b4baa804490ab1f2c6bb4853975a1a7a427c6e51fc521363fd87fd0c163062425c0a1028521262d08560834b06941ab9252847f06d411f484782561692422c2770fdd210e5908b0517c62c3a420c75d293520fe4048e890efa1deca8b483d85ca21da412c1bd21c5208e31a8ca690431f144c68b470ed2190c762856890373e242b748198426011240bc5890ad1205661f8aee90275c34570480796e211b23fcca770a4229e23f4ceab15a116e62dc8ae08fcf15fc26347e588162ec433f82310e191f8e2ae84c68fc302e499647cda5260eca17dc0b90a29003e00794b28053003c01482fa840300a41004001801e00a400045ab805216aa2d4c0290b511ed6014903a83cf003c01481e68f67003c0148f7a864b003c01483248f5f003c0148ff28d6b003c01486b48f5b00a480140ad801e00a405644038052003c20143d5801e00a41ea47ab80522d923d4c00f2db51e6e01492f68f17003c014979e8a3f003c014851e8f0f00a45074785805259ba3c1c029001e475a3b9c00f005246723b8c029001e47023b4c00f005226ba3b3c029001e58a23a9c029001e38b23a5c00f00524502394c00f005259aa389c02926d11c3601495c08a4700a42914709801e00a4a4c4707801e00a4a6e46fb801e00a48e946f18052003c80a46ef801e52a2375c02929dd1ba6014800f1cc11b8e014886a8dbf00a4a5a46dd801e35aa36bc02916991b4601488188d8700a4a33469b801e00a434d46c1801e520a1c1c029001e0e0a35fc029127517b6014800f0bd90d6e014835a8d7b00a400793a48513003c14446bb801e459a35cc029001e529235bc00f00523d22354c00f22c91a9601493b68d2b00a49da469380524f72348c029001e4dca1afc02906bd1a260078f768cef003c939464f805246d2326c00f00524902324c00f21b5190e0078c428c7f00a400790fa8c7b00a486e463580524492310c02921d51476007851c8bd7003c7bc45c9801e3f222d2c0290bd5167e0078820800b003c002459b801e205a2c7c00f00523da22c4c00f103515fe00788148aeb003c0148b348ad3003c014884c8abb00a400788488aa3003c01488248a97003c014884280ab003c01480548a8f00a4411450f8052211201bc029006d13ce014884089df00a441f44c78052351a23fc0291ed911b6007881288cb003c0148cd288c300a459c445186c25e02210c5a70f590c4e1898b0a882700a4007843117ad0e1e9d5908286272a6c558932514d10b961568a9a84c31b843378386846b3b8c67b403d807a0b9479d80dd0c4e508440440dd807a165417285751e760bd40ec846122220374a08850d046a194c261806b09e508d62ba84410469037601e859505ca15d423084411e760bd40ec911101ba08d662b84f281bb110479d85950aea0bd40ec818b01ba0ad45ac82d7277206e408a8191031e0cd43668261232a511411a42e585ea00f40ec818b0b2a0374172861d08fe0ad4a0885c105ad0b9617a803d03b20c4c1b082e48797568457f41d9831616540ec9114862700f4189941105cb11840c585952222037417a83cb05c90c4e230803d031644442ca80dd0a1a)))) (q (q (q (ReplayFast.packedGroup 6 0xc5c8d795328a93066457a8c1d03322bd42f38549104e29e22a4c5e718ba2a440cc8af50fb2263c60385e70a920acc28b87ef0e4a23dc0c745498bce5aac29d45458bce00ec3ec84b12a56263a26cc0890a7d11ce38d819915ea32246228535180e068c29989c114361fc420591591a7e0ce4117853b2b760214160866314f21c3432682df000e022455382f5148511be4c68cdf132a376c7e989fb1cb2440a16dc19915ea14cc0e182db05ae021419c89e71a6d10ee02b819915ea270435243f58682066457a89c1050a31243eb8007131e26544cc8533188a376c417906313c60fa64f285a4874f26243b4875b10410a8e335805703322bd43c789c105660a8c55386e90fb22b344ca898d17022d1c66f83a7038609b452186e313de5ad455d43a78d460c7e2bb968085470e8c743836111e2086c040909720c24ea212cd6a315e106ee587805715dd063e5768057160904ee05f82eb02b23682077c53f2b760262001c0610da6113456d800302763f0c077413b83761b4c334900f088214bc36482712216160c86f85d281df294457580b9150e025403a8b21054e1a8c48c8b4719be17144ea9027249215bc0ac856911fa10ec1f48c2080072a1c0308adb14a2025403a8b21054e273c36986a3089a2be432580ef1232337c09d8aeb0172409c05b89d5249215bc192857511fa10ec0018c1f0f5104ee369806115b60a9c04a80ef0cd2403c22086c9039209c417680af294257ca077cb47123102ce15b8e5e81230184334805717265d7c03086690da6173409d931117263f0c1d583a702be09cc3b580b3071a077c351844d269e03bc048830b04b2063c0e4965d286211cc237865a84b32b9c5658a77151e0a8c552418fa69e557412c88c7119223bc4cc856f0172063a12cd55d1182231c464893311de26641fa818f0172492421d88ff1076007c4b18fcf2199063e3ec8a4c81df04ec36986692622015c2e6816902be008403086d30cd23f6c2d380eb01de04fc677860e82771b4c33480e38b9a2022059c775014f075ca364061a8ca018420c9153275616642b04061af0a10643698cf1031e4e2c3348caf0a92018420c874f0f4a02847e64061863e33ec20c91532f0a1b4c6788ce9031e4e2c8ca8549010a15142958669195e1c642a68061014e1cdc89a82750276028409b810b061a4d3c59183dd284a02ca053c54908321b4c6788ce9031e4e2c2a2852b0a5a19a465787892d12096426c80a701d6038c74840618da61064678818f0cd232bc4ab80612d1209640538d290916038cb4a8e908a9b15242a684190da633c40c785450cd217347fd815f0cad28061798d8893fb19b4bbf49f9836e1b549ae49f585360f7c616901102be510a4f9d3e51e264d3a0ced2fd033a1c424f8c60324a127be38c91351d76029489649358bc624d2496c55b0aae028420d866d1bad23b662289311ab90d1e3e488ed11d6234449689a5062e16d43fa8207068d27b652f805714d924d649a89a52c8927ae0e8839505d127a62f384ee93cf06340cc8ebb15e927864cc882f131a2d1c1cb821f078506360cc8af5000e297c4e087190fda1c6c4f0818d15da19ac9298a79038643fc34f86ed2a6a1a9498e8a9093c32b342f489c10bce1c8c27988870e36066457a8007035d27463c980ad02970f040a583c8922701cc342d1e309e5192656685e90bce31144e089330b521fc215dcacd192258540cc8af5159a025460389c10a7e274404a8c070a7a17a42f38c451922470c27988f5110e13bc43d84c7057643542bf42bb8fb2265c64180951922301c29e85e90bce14fc1a882bb12662fac20881af179613468448c84899f142c28896fd282230b40af818919324ada140d4371595013e0e78a06800f013c14287d7133220bc4f289951bb6278c62d8007131a337c2ed89e105023d9c6c584c709de13dc3f6887b12260f240b8814b02ee134434297170bbe192426784f920622aec56e86270b1a1952324c9e70ab91346489864909a2279e12d8f9909f91a1614287d7133220bc4ca8ddb13ca27846c587ed0792052c4f18c5b000e0a04277887b02ee05c40c684c71ece263466f87eb2e2e1a1473a8acb0ad615b426780d10aba096c6d3468589ee0e342ed86270caa3a5c2c68685156e13e400c82510ab927961aa959c93c31f5c4ca8ddb13c60a1462d8007072e27824f1c721219d001e003800b03d5278612f838d0fae263c62289e113c6157450584c693c72b343f584df0eb613743429717018e063474b862715b927863eb898d19be26546ed898f188a1fac2ef89df144e1c8c26384ef031a157405684df09ba1a14b8b8e970c4e39d42b58aca809f1f5c4cc882f131a2d1c4ca8ddb131e311414283c126ee048c1e387ed1b16289c25584d30cee26f46bc84c709de25ac43d89e1009e052417781cf0ec119de3eb89951bb62664417828507821fb46c58a2709a612ac1a883c702464ddc4c68b47131e311460385df138235e427784f310f6217c4f08173043e1f1c1578677013248424f0c7d7132a316c4c78c45050a05dc4ef825d1f31277e3c884d30fe215741a984c693bb05dc1e441f18b22062c0f849db8e464b843f849d98efa5b0a4ebc25f0ea5275615390d893a30a9c1f649b38dca10642cc851306ba122c0e0802290531c6441490130fae263c62287f1014e) (ReplayFast.packedGroup 6 0x2bcc0008a7903322bd412c8aa700221f644c68b47131e233462289c115f2348457b8a2304ca2aec00f84f705462b74449854915220d041c782ad1ae63ffc18c89e1098e01f475042a383322bd400887d900ce27041518e1315dd0a8e28c898d19be265468084312cbe0f546ab845708be02f41ff801b0b3620d200fcaf91a422bdc0cc8af504b22a9c3ec8999105e263c6228067003d099657c8d2115ee066457a8259154e1f644cc882f131e31140338513003f1e9c1a08c5d071e45541e1400184b22a9c579854d152200049418af6800309645538351054e066457a80110a661f644138ebb131e17a42f38c9100b2373429b823100021922008c259154e066457a89c1002229e400f8af706a2494c15388271d7620547f7401f802229e45668af900ce0964553860324b241fc2a68a9106460dc426086530cb2167489c4011959a2be41328af300222a4421d8af724b227c45784011803e2bb4566826515e60964553801113cd007e566826515e6066457a8af92f922bdc21d8a910566007c57782a3023e23da151caf705462bc200fc26515e62b3457c97c915ee066457a8259154e45d400f843b15220acc2e08999105e270433492fd037a27bc36a8a5f050a4f9c19c929d1892128c1f449ef837a19a415988650d3a4f9c20d929c84cb066457a87d915f21e9c4c78c4515f2348457b806704b22a9c4e0834118ba0994578838d2bad279e0038af692c74a7420d8d7692131614a0345cd850a3e1c0d48cf9144d148e020859d0142107c2b0449f931a2d1c6a882a7133220bc4c78c9119120f0c16289e1019a01dc0bb840310f509964c7899904ca311441792cb0fe109964c78071188a4f7c2d2401f959a09945778af9003e1d640338808886f001c576401f83322bd43eb89951702166403389c1003e173452f81cf0ed21acc213849e803f066457a8259154e1f5c4ca8b81132e320c4c68cdf168e263c2cc844d00ce27042278db30d5e109c52f81d1093e575421b852312660a9c1578a790c6a166c07988351486007cb3d8d94893f066457a8add023e15e2132cacd00c22bb412c8aa703322bd413286d90dc22bcc52f80070fae2bdc4cc880d105e0e344b1426583322bd412c8aa7159a0184576880d071a242457980070fae2bdc4cc882f093e099452f89639eba0ce483f449f84b22a9c0308aed000e2bdc85b87fa84cb2bcc0308aed04b22a9c00390b715ee019c415859915f241fc1c08265093e1582484cacd00ce144c57c876b0f6e434412087be915f144c484480d80ce203457c4815825212cc11885a49017078c3ec47a78dea2a420f1c999105e26345a3898f119a0e3c0f146bd843619ac735443b84b210ec553406795f2019c3d3880a83c70ab41a08e511e3e0c5c0e4919e80cf2be40cc8af504b22a9c0f18af312c60e3430889c10c4e0ea456e8a91055a019c52f881515da001c3eb826515ee263c4c68abb168e337c6b4903f14861af457788af0ad6109c8d295ac915f145c1018e748d7b1f5c4c68b47132a2e046a1875b0d79205612c8aa7131210ec57b426583322bd412c8aa71522153453c8add000e1f5c57b898d168e35a45219233115e2bc2033c19915ea09645538af30a9a29e40ef83f515ee26243eb898d13322d1c4178d691eba290c19c907f00cd078e4b1838d03322bd457c83a915220ab40f18abb0a263f540348a5f18622bba0f1c19915ea1e9c4b18af90c4e2b744f38aed07522a441568259154e0994125838d0c22270422687db131e26544c68c891a022e045a38cdf1ca235a46b9903f017e02f40f189ef14be1b6c57788151a8610c436f86dd09a637a24f7c259154e066457a8a91131a2d1c6b980bd017e35a44c78c91138225fc2bf8a7910f2348457b834100e205dc8ea41e3a07e1ee43df871909ee15fc2c488330ad210b42b5845f0f86006c0f1868093cf310457849ad8a261b943df47a78f4e2be24c4c259154e5f24b488a790a9a2a423d3d6950efa2bc23d2c7a50f4e1d146558c190c123e024c3cc8728a50b4e14d82d292c75a5457c425984b22be24abc0851909246610f817891ff3a7c8d18f0d0efe018a47ecf33177632dc1228d1683eb20ac0fa8bc291df151c43f48c98316167406d9411092911ce4c7871b08e632247d648c7853645ba449cbb515f120ee1cb85748f5319bc3ba83b99d2e39ac10d9694800f066457a8af90fb2263c644871b0fd619d43c78de3000e128c8bb84ab0cbe19844d6910315e21ea44c384cb0939001e4e0819915ea1a9454887d9131e311438d8b3d14f20acc3f883530672378c09589951bb626345a3883b230e3224277888d000e2ebc44981d305d20ee41cb879913be1e82449c19915ea1f644ca8ddb0e36362c51384d30f51001e1db80069077066457a87d9131e3114644871b0f8a378c3f88681025620ea3d4c19915ea1f644e086a515221ea41a88a790566378c3ec87a906a60d541a88339131a2d1c4ca8ddb131e32241db871b11261f143409177000f1c340d181df27ce001a449c71b230e1d843a9896d12e60e5c277889305d2278c0e9483b83322bd43eb898f191208bc38d89c10f8a0abc6f1867f0e9645dc42347a996da263a3c4c12706b5192e376866b179d173632f866115da1bb45e7454d871e0cec2e08999105e0f0c154898f19220b1409091e9119a)) (q (ReplayFast.packedGroup 6 0x2c044e18b7f15262b7c3ed8613055a251a171c1990cc20b8c4c687d705ca2b9c9558a4c85c72d1c66f88772aba5c2c15682e3176e2a2a454c76523ed226e4c68b47131e4d3c796889a8c8b1d94786866b0eca1cb4387864500ae523c285925f2b051916396864491270ff46c3483f82aa1192411d6951d2d15463af855112e520560cc901e901b14ec29e80930e951fde0cc8b12887751bc261843b25da51f494e93be8f6706643eb8ab08f5f168446a424f855a44820f0c1e1049d1e9e02b80008f2f1aa43c346fb801e13ca37bc8eb0b761afe1fc85888d771c14acc467b842a379a33bcd0d23b902ce33980b28c934a7437b432b86562a6a03ac0751641170609d85748a9b3ed43a945498ce64b5203dc07b1f9514de3e1867b184111ce279874b10be03ba21dc0a32a5110e61fe933c886f14542b743f5855616221f4c12105890d3e3378ed31dc50b4635786b30cca10e212cc36707464c2c3fe8e5d0476379a0c6c54b128501be10e97ac800f26345a389951702073c6b1842b0afe0abc05d82ec8003000453c8259154e15340038a9080cf1f5c4cc882f131e3244019834f1f3a025c16887c70556308469b840b07fe04942bf83c911060a140d740118fae2654680898f1922301c6448df508161eccae58c21023a023c3d786be8003001c0cc8af504b22a9c0088a5f00021f5c4cc882f15220fd48a783e915ed001e578800700ce20fc57c4011831a5f240c680110e3222fa008caed086e2a440378aef0cc2077c15c819915ea09645538011071e1f641568d7b131e266441791e70d7624ca21bc06f15de19840c681df0572066457a8259154e0004008853305660db42e0898f132a265c4cc8c891bb62e04641882f037e47cc68d82d7010a0be4a768a4301520994634838d130610dc5d78bfb271215d221bc71919762bc415dc2151cb506fe0d181bf0d02396c968418d84b22a9c0008af7086e066457a8259154e004457b87d7131e31140e1818d15761bb415d8d911522576c59283fd082e55040428c210a2e016a15dc7192bb643fa0c6c1c303322bd412c8aa70002004457b87d7131e3114603853305761c640c68c5d15e22a4433582b30d3e0ff42a1954f18910aee0cc8af504b22a9c0008af70fae26546ed898f188a01bc5778d9106fa11cc578866b08760aea239c259154e00440cc8af500022bdc3eb898f188a11cc0378aef132a376c1be8d9115220acc2a481c3132e320c4e087990d361fc419c82d705ba0be40428265148511ce2f483550fed10ee548875915e21cdc96a42bb83322bd412c8aa70002004457b87d7131e31146c88a91132a376c0378aef108215240e1899719062704aa0929f010a0be45218a2304ca1a6c15d437d89f21d6c3cb42bb83322bd412c8aa70002004457b87d7131e31142a489951bb6270413489df0f3109960b980b501a901be00380110a66019c2048abb00de2bdc1328aed0cd2302c5d2913c84cb00040cc8af5002211cc3ea406f95e25e649d08af0800f0aec53c800715ee0994576806f0946448c0cc8af500222b741918af084cb0aec53c800715ee01bc2519123006a066457a801115ba478412c8aa700021c7420687d50076263c4ca898d0bb612ac6448ddb168e337c51387970cfe1a1c52f8fd315e21f140d181ad254e220cb458c7b0c7d01be0cc8af50faa099452f837d00de0aec53c800715ee4944578426583322bd412c8aa700021f544cc882f04ca001c57b8f5d07d30ce448540d38d0234fc8f3895e80df066457a801115ba0964553800107d21f544cc882f131a337c4ca8c5b131e301c57682bb000e2bdc13289c1231a10ec2ed8e5b007635f4110840509de13cc43d885f06fa297c14283c700de0224069864d03d50df64c78c0700222b742ed8d7d010a001c57b82bb14f2396c303898d168e0964553837d037e550463d8d73152110ee00387fb15ed0df62ed8e5b1afa0df404288a887d30aec53c80072f922bda191d00d0bb6396c01d83fd12190aee12c8aa703322bd4008826500022b743ec898f180e2664417918d131a2d1c6488c89000e2bdc2a68a911aa2338415380bd23d20aec25193ed06465aa443d97bf07d10c8e0cc8af504b22a9c00087d9133220bcaf4832287d32704576871d08050c8e008819915ea0964553800115ba1f644c78c070576463c4c68b4704ca354405e91d9133220bc8c68c89000e2bdc8f0898915da1c742f6846f0ea6440a15dc01103322bd412c8aa700022b743ec898f192226644178265054e47a44c68b471aa202f467091d9180e463466f89951702001c57b91e100ce2704277887b02ee0f1caf4869b1fa62be44c48aed15e2208c6f98aee800f09940cc8af500222b748f08259154e000429989c10fb2263c4c68999180e2d1c417918d26ee001c53c8d510a8a0aeca2c82db91de5aa2003c19915ea004400089c104b22a9c56e87d90d2a2a4457c8999105e263466f899518b6263c603800715da09948f082b305b6297c14286771eba35f419c8af1010a0b740d181e50392073c0e58aef26361dd421392e90ade031c26581570df50b6e0cc8af5002200044e08259154e2b743ec869515220acc4c68b47000e2bb413291e105b60be463d82ef237e072421386e92cba2bba151c15502b23e8a132c38d101901f68ef8c20803f144c2c695d88003) (ReplayFast.packedGroup 6 0x2082505c51b227e47b2078c2ff07ce04f407844ad8f3212b43cf426b8f8609aa018c033006127d636d89f487030e0492c481b8f8a206a036c59d00d90f5621883d48c4b146ca7d460f8c4a282a2ebc03f2eed16be2d7860e822b16bc08a45318b5e14c2250c5af094112762d7849c8003175c00045d38ba600022fbc5f7000117ee2fd80008bff17fc000410d821a0002087c10f0001044608880008b9f173c00045fd8bfa0002319c6330001188e31180008c3f187c000461d8c3a00022fac5f5000117ce2f980008be317c400045ef8bde000224dc49b000118be3178000892f125c000449989320002297c52f000114b629680009227002c489426b8f8a09aa0f3c00903cd1eae2ef8fc0806300c43d5416182c21fd24fac2f313e912f6aaa84bc87030e0483f48078f8a201a1e5c3cb0ff10a562d08294880749d420140678bbe569a017c02f00cd284629595368c0f181c68e4a0f8fb21d92074c0e90df91f9e6cb864485df0bbc44d41ed8b3207b23c1c6e72799120600487e688435e047f4416d8842120202fc16d00bd1d2e00587828e1b00343a5463980161c3211bc043046d093e31c824e8b0f158c2c34a0d8a562192284c6d90a110ec633483b0846b19bc11a45a9801616a2228c2b308a10ed602e83b4941714ac8354a098b4232d23b6c76d1e05281e3378ee2940b0bcc7514a038b323be24f8c59d2c1127be3378d0a93cf19bc62942278a56089a4efc76b271d266e336899a939719c45c949c18cd244f24c4cd071135210e660889a8ba3174400045d58baa00022ecc5d9000106660cc88428d430664350483d833220f2172c19905c916ae0cc85aa8b5b06642d6494d83324bea4a1c1992c91242e0cc8ee091ef06645a448d583325722468c19927cd22a60cc8f4e861f066418748a7833229a244dc1991395202e0cc8ab086170664185430983320c22186c19906191fe60cc8b188feb066458f47c983322b123d9c19915cd1d960cc8ad68e0f066454147018332293237fc1990dfd1bf60cc8b0a8c8b0664580443b83321c0221cc1990df90d1e21c8556862706d4ada42ef801a26f401d89be85b710d4140c63508c20e541774137886a04dcaea424f887a16542bc422383322c7c54e8b031ea229aa0f1c43b28e905865869335160504de318875e80af0664322876500ae0004720864124aa04dc37a8c4d02c2078c5588a8915521fe455241e38eca1914720864124aa04dc37a8c4d02c2425c02b800103c62a745748b03071e14843308223264a144c7ea8a6a83c7078c0cc87650c8a39043209255026e1bd46268161212e015c0008ae715362c04290838f0cc2088c815831283c71d943228e410c82495409b86f5189a058484b824b00ae00043c787d9131e26540f18c89188a2e044db8a8f1526148433088d50a263f5452a81cf1b663ff45fc84dd0ebe08044b841618332425c5858b0d1556202c54a41378dea04dc32087652a5e0584555819900ae000409b87651c821904a97816115c2148454a82ad1616191457d8b0d138a0e341a0824f00c605143ec8ebb131e263403887270e4a2d1c66f893304d7198c383424f8eca093c3088808849f04dc3b286412a5e058454a8b0d0682015c0008e4115c2148415689c5071a09ac32f91a50f9221dc1a3824f25562384468899f0bca178c16d426b833204dc5858b0d1e9a544a0b0c0570cde37ccb4a826b129904de0cc838d0c821d94720864500ae000435188a92a3649541118513026e0b945738ab115362c04290866112660c4c4608d69077e293209bc7650c8a19041c688a92a36495411185131c82015c0008161136e2a745478a891526148433087d900e2263c4ca898d188a24cc5c082af026e1fbc89b87190e4a131c3db857f0de610d452a8f89009d04de1c688a92a3619040b087651c822a3c92a8a9d0c8a088c02b80010bb6177c4858a8d0b3204da0b0c7650c8a19041c688a92a36495411185131c82015c0b08ae92e161fd461885db0502297493d8fd52d2905863b286450c820e34454951b24aa088c72080570002148447b85db0f66242c09b85990fb626345a393670bbe31d209bc19900ae00042908513071a197432990f302c250e43089695026e3f54a28830f0e322e343eb898f1136322445382de9217144c2d3865d0ca6061cb4a8b4128a11ece02b80010a4219143208aa90cc20ab43d948f7855a23dc55486610f6724cc4c787b291ef0ab428986a31c0e2c0c3309325255629ac52783bf8de600842d392a28447390402b80010446176c1df890b11ee2a3a485c7f511ef148447b88d48ff30ab42d947f595d2381c55245b38cc246c21dfc19913960b945738ac515622a6c58f8b010a4210c41a08661126621dc475834712b6253c4cf88cf0c2618543188d6d0fea0c642ae872701fa131a111c19900ae00042d980cb0ff2272c1728ae7158a2ac454d8b1f160214841a086612f62093c499887711d6074405f80bd11c2253c4678d6d062e0c6407e890b10f2131c0bb8223077d242e450857f1fd6486a16dc34107863ffc16d47f98b6623dc46a85170a423f0c5748a8f2b660b243fc48f78d461f142dc866113861f544c6894719be2f2246ac8d51246023454548d5ae162cba2d9c2e303321f1c2908ae715d22a3c55287db0682263c62488cd0b660c62171c19905c6))) (q (q (ReplayFast.packedGroup 6 0xc3a364d7470af9199e29594728ad7105442444698316167406d41b78f1e166430187cf0f9601d458b80d11e662c143eb898f1912044c4018719267a1a1c7c38b0f034629b40eb86e103421c14363411399222ad415c87cf0a2e1f2c19c8113010a158420a93ed153e24846a4897f1266068c5368661161e075c37081a10d9223742344113822601d2068cb1700ea1cd40688ac90b32106449c40d1962e2dac80683390e6a3ccc03a87d7133220bc4c68cdf132a340455a811f0a2e199c22b845d0ad615bc27b861101a20f0c1e4828514da06dc9f8910c81a305c406894950ca9199e33a82b900ea1f5c4cc882f132a316c4c78ab5162e109c218842d08522c3ca2b8a6d050a3d740a589d708a6369c0f581c904b6068c05985691242199c49949d780ea1f5c4ca8ddb13ae1e7a517ca6d032238647b3415982b228ba0bac1750d352bc603d809a90770e5441d4aef8faa2634a8c871f0e3a1c644e387a70a363084add84c7117e0a2c04786a917ee0afc43b476f88821dbc78444eb8ff61ffc12385d10ba62e44b4b44b989361742250c4b909410f9e28582b71e0e2e8410e8e2306ca13ac887865880833c1c5d080410939099e05289c10daa302c20d804503ae099a0fec5f11442504414c8733059a0f9a0fdc1fb03fa1bcc0124aeda9ea1f3cad94ae78f9e4faa56ec4990e29239e15a88e695af177cb6e4acd86c2266c918963500c604446394ac5821e3c1a55dc72703561a02078c6711c15037e36d829b0316231c721901101be510c217862901e10d9e1b38e42946f2fbc2b2413f8f4e00840c585a71d9e2aec51b92a9027e16bc316850d26e12aee2d3818b1d9e07c409f859500424cea4f3c99b093200042e8816713cd2ae624d963493a719a44e9477d84361df438849d9ad8627648bd4ab187463a222c5ca0d0b151dce3b986b2954f06dc0eb80b29537062c541963515360d8c27a4a9ba63a12649fc8a9194be0112541c49b263929f6088816e933719bc3bb899a94f31c3c24c8044903b528440e4a738d0e08bc31c437b85360dec6554a7180ae1fda503c1d7140d279e0318f2913cd29be05f80bd0b55022e44d855d0b56022c2634a69810a3b3252fc10f2f1526be11587f08f0300844fc46f98f021be21bdc37b135d2966022810f0ba5294e24d861f0ba12936a0380a1070d290e1b18365280d261e24c85d086cf30641bd836719564004288954b28a25ea44c340f18536595c2c885110afa195c0788c191a4928de07a97870cad28d631785d09337126c38747af8dda018401087ae841739544cd820b280d24562c489149463176c8c985f2945b010c01f85ae944317c42fa8044943b122427892a28e8305043678f910e824c5250cc183288526ce08886230306174c29785ac8d43142c30f8658883b17cc65d43058a26338a138c6e70536060c656972484875efcbe3824300860c144d9841d0d4107fe4ce86e7053619e4012878d04e207fa4f2c2d905ba070c18749b38cd21b5474945ff8bb614ea2fec5ff0bf919f62978b868bfb17f4022463383225ed2210c191084114fe04a8f9d1b6a131c33e85eb0a7d18be319862f00c51ff63fe87fb0bfa3062476cd930e0d213e34484f290631f644c78c4529a2551a414c9ef10450c16369866906091f060cb931a8f0b189c3078b7b0b96018a145c7c1000d067603d8588800f06743838a1914e21f5c4c68b47131e3acc0038a6f269e35cc057893314421e9a003c28b033a29ec53f805715022a1438d8707143229c453e8eb3136a1e9c3eb8de31af6263c4ca85e30bca31146ed8b810af61fc45fd835309de131c2ba864b000e18e2325cd790c71067650e819c86bb0d74504874f10610d764d9835d0e86213a0ceca7f105229bc3c28a85033a1c1c5408a7d0f4e1f5c4c78c450c9629d42ef91ed1ba20ce438c972b00df01bca8d8e1c8c971c1c3d3864b023e3d5a325c98d19be26545c089b52baa1da43b38a5314e61664325482994322a043c28a85136a1c1c3528a708f0b2a0453e8a7f2f7e0ce4b488a6f143229c439a8f652f8e090c4a581f714a506763ac8a7f0cd6067439a97c720522f020cec7070fae263c6228a85033a2a0453e875d0eb61c1c50c8a71136a1e9c4cc882f0f0a29dc30a8575105237443f885e30bca0d4c27748298f261c8c39084ef06aa27946244785833a29fc3358a8114fa1d743ad87590c2220441c68999105e31e45428a1914e226d43d3869514de1ce453a85df0f0a1fbc2ba87932d7d1ce615b92fc833b1d640ce8e4114ed138e2ef851b11d906760ce8a7f0eb21c1c50c87a709c61c6439a8327226a366453a8a091052118a271c66b0e0e1c442718a750faa263c60387a7130a0ff46c285db0bbe1fec54244e38cd610644c2419d94fe1d643838a7d0f4e29cc2718a310cd61c3c388819d2a6a2612271ca2d14e629fc3838a7d0f4e1c641938739226a1cdc95f8a770c4e138c6cc8a7489c74eac1c384e3270928b65408a7d0eba29fc3ad87590e0e286453889b50f4e28b438c8327226a1f5408b898f131a311466f87ef0fe2177c2f1835314ea13bc2c2859d0aea29dc05b8a36945b29cc38387a7145a28c695f8a76945b19ac38785852a6a4992514c6b9186128964c6866519be2ecc3b34a218a36148453a8c3914ed287602b8a7e94335a8c53f4a15817e) (ReplayFast.packedGroup 6 0x3fc5828adb15921f544c68cdf168e2654680898f180e322455a89cf2e0618b4355885313ae1c6438f871d118a13bc41d492d8a36572a462c02f2b762a1c28d841c8d57097c56d89cf1f862bacadd82a30ea615743c3933c8c5b2b2405080ff01422b6c58287d5132a3404b818311133220bc4c68b47131e301c6448ab5139e1fac3168853161e275c33089830e3a1e4c49d83c102461aac936835e90a72ad43ac80a115b6273c351866f2766016c4298a870e7600bc15387ad1d8a22564b587608c5b2c1456d87d5132a34047e18aeb1a9656ec3168b0f13ae10c43c8938c8c5b1f544ca8d012e061d641888999105e263466f8b4718b6263c6038c89139e1fac35188650e76220434d875307823b1412e82a70c5a48941af48658cde4ecc4e787eb0e8a004436f86230c3e2a1c1b8810f2ef2018a42ec1df0dfd214e72d861d0a5e181c2e98499021e0112381c7790eee1f0438147e58aba1e1c37747c18c46018a3a8c6ef0d361c7c3a4c95f0f3d1d162f9866f0e064ecc36447038ef21ddc03181110baa126438193ee80b7016c78e91b9043a57ea385c7870e151cee28d8f7e8e1713f434d87a08dbf2d1453c46c9974212649f68a908d1f1cd430d931d09324fb2323c61d0be614bc30385d30932043c9f692a68c5b1f1415391770fc918ae72882ad050a3d9c8a781cb078e13e43cd821f0ae9186e2f988028c1b18540a48da08c17178470446078c3a17cc2fcc52f0ba1173600785688ab71dd42a443e98daa2834b95434585520d141f445598cd61dd43888a330a4742643e044e98daa219206ac08701620352238c1032cd90e461c890a488d711b4002859b050a25a40568799095a1caa1c0ce39165d0dfe5728b090c1a2f247b786de85c713a424e4203a9da2e0c4f5418d831a186a0dbc2a7051504f63ec898f1c723cf209cc4990002034656281112b45028630180a120fe1fec08980d1195604e40ae860301421fec83f811301a238cc8609611036e04f43fb41b78c062bcc3fd413d8142044c068961125062a5c1bf860321821fec83f8e330e8a27cc19c828b0fb2263c4c68b47251a3e349618517126638e46a28a64822714ac2c286270d91034605086030ff6581483f87a701a216641c08561125e106420a911f0bf201143a8849d0272195c3168d0d2115034605086030ff641fc3d380d110161ecc29087f72cc62d1439a8b5d0e761bf409c832b08e20e3c2ce82e281a3180c05087fb0e320dfc145907f01a2598c5a2873516ba1cec09e8139269e1f5c238898f131a16745a388130e1619846b783fd0abe145c49940d18142180c3fd80d10b3a044c62a87490c8d044e10187cf0b3a180c3fd96050f4e0dfc3a885591cca13043038653030218acb4a81152a362e5a068c37f0c061f644c68b4701a24c7c9a78a972bee5aea068c0a120fe0ce41bf828b0c061fecb0287510ab2399426284c121e60a9c929949303461f2c3e787df22723c2c46240a18c0611ac2ce80d10142144c32e818719561fea050c07501a211ac2ce837f0c062a1c58e82a70a462c1458b87d7131e028408981b7254e0ff47a945238b3a57fc20c8a0918aa24e2050c6032dde02140508523254d034606896110fee0344235860321820dfcb08859d0c0629fc2ad85611f0a1fea2add28306fe4d3c04280a119565f2c291c3391fdd034603a846b0b3a0dfc3018b170a46403419c85cd269e2a1c58e8fef010a156c44a83fd01a1173639a900d06fe17349f6841b12722a1a291cb1708d6032c1bf85330fae26344cc8b47105e2a1c55a82a70a46443454f8d51067635347f781212d52217457845238b3a180c29192a7168a0ce47f780850ac224bc82c92a08b9b155c496841b0d1e4fba235c6030b9a1664235851321e6197409c87fe88d701d41bf860b210a021458b846b269e214a305cb170b9a16641bf86030fae26345a38a87163a2c04235855b0ac20ff40db446ba02611aa2e6c5cd250616fc30580748b7f14ac2c285be8c1744341bf87d9131a2d1c2e245cd80ea180c3058b170b9a14ac84285850aae2c2c806866b0e6a106c09e8045163308e4589c7152f561272585c37f24d614ac2ab8f851005173658b860b06fe180c3ec898f131a265c6488b4719be320c22c85cd201a0ce45438ab514a22b2457585c521aa02e446e90d715eb166c41d45cd86fe1f644cb8c8308b2263466f8b47131e3244644860b0b9a2a1c55a8b0514a22c745758b010b8a37d405b88dd01720e549f6855d1ab2128c26345cd86fe2c5c3058603254e200c08b87190fb2265c6418459131a337c5a389951702316c6ed898f192232245438ab5160a29445648b1d15d617142e68df50dc602dc46e83950d221d4c27d910290a72a1c55a9737153d182e1bf860b0fb226345a3907f160214b430193ed1722447c82b80008c1714b430190850c3a404c2e9437fa0fe448c305837f0ad6214c57a87fa82eb0f041e1817302e923763ee898d19be2b24575842d885a184c75f460dab7e2a621bfd07f2246182c1bf836d11ba22fc30684c1152e43cc2c287dd131a2d1c4bed5f712f92c0655a8a51153e35a45754af9893a1c5a57bcbf50d0d21263e7884895eb028c579c59d1f0a15824ebcb051ade2c3a2b5c0a30ad5214e891836d16ae1d2420d866d10a6157a46ec60d0fed212616e82d9036a)) (q (ReplayFast.packedGroup 6 0x2d1c6038c89139e097458786610eba0aee66f8075139e4f64a53920110362a1c31a88810575097618887eb0d4600bc440873b0ea609f41ca825d1d8a0f04091926d0f8a0d7c20ec22f12350f162568748864715d42ae84ef0f0e103499e431d896212cc6c242bb86da17cc20e82bb254e1c1408797b48577107439e86c8854714bc59d425b87063fba12ac441213e5284204420f8e3a1c7c28f853f0f8e34ea0e3c663090104ce3089032819f24443854011802201d2060c2b306da32ec15d87cc80b719bc159836d00b60874acc402f8cde17cc3a287030c46187c9d986df00c60dc408785c680232c5c0508adb0faa263c6488011005e0304067910d06721cd41b68a8701de53f480340efaa6a4c72017c02f162e004433a80a115b62c7456487d5133220bc4c68b47132a376c4c788cd19222ad44e787eb0182033c19c8f5d14da03bc58781c7153e04cc28d8c21041e2a1c4908d4908e24f440478f6f23d211aa107c0850672070c15a8d7325d60f0c0668a50826719ac39a80a10be614bc303861d04aa174ca9a81332e81071e55a80a115b61f544cc882f019e0ce439a898d168e273c34788c506da146c6798a872b960f041e182830a8e21fcb548d5081df2b6c3ea8999105e033c19c8f5d14da1b5489440cf8e6a40347e2861a81832c5c008866b0e6a2c7456483fd200e1a5c0d180c10dfe070ca638a871cb64bd480640c18faa265462d8ddb018100be00880a115b62c7456487d5133220bc4c68cdf132a34044c78c07156a273c58b8fc315d6096c587820f2cbe10c40ab8ded005e03bc280811d2b76115c22e80cf0bb613e4806869b06720c8a077c02f01422b6c5758ac9163a1f544c68cdf162e004412d8b0f132a2e044e783ff221a1d9c347402f95d6028456d8b1d15921f544c78c07132a340458b801104b62c3c2188ded131a337cb2f820f02ae3f0c3358735133220bc5c08ab5139e00bc1fe95350a020474add845708ba1c3c03b80cf0bb613e43ac900d0d36575419c83c50b12071a017caeb01422b6c58e8ac90faa263c60389951a022c5c008825b161e10c46f6898d19be597c10781570cd61cd44cc882f19222ad44e790070d2e068c37f81c3298e2a1c72d802f1a92403454f83390d1e03bc1e0425b863a443457580a115b62b243ea898d19be0c741518fc30e6a2664417898f180e2ad44e7868f19e6096c08e95bb0bb6403465d8339150e317c46e869b06470f240bb895110f1096e57580a115b62b243ea898d19be0a8c3518735132a316c6ed8ab507fa401c4e981a314da237414281e503d6096c22a87530f3d0c7657580a115b61f544cc882f156a0c748948a9f0daa29b47ae902d06720c8c543431d95d602847e18adb15921f544cc882f132a316c6ed8ab5139e1a3c67980c1023a56ec2ed900d067247541e088dd0c1a1a6a060c66b0e6a2ad41fe900713a6068c536828503d611545174011818244340608a9f014203fc5828adb163a2b243ea8995170234044c78c89131a2ad44e78b1700222c3c4eb866101762bac2c18ca708560c7438c87d5131a273c12a86c1150e00bc3c345838faa263c64489951a022e0405d8aeb0e3219844cc882f131a273c3c9893b2e0e10ac5438255063b146cadd86c10f0d09562f9860709325b1205dc6611a8610c449d401181822a7c05080ff160a2b6c58e8ac9156a1a8c00880bb0faa2664417898d168e26546ed898f180e273c1568e5104aa1cec28d862b281a56ec597807b0cc61aa44488787230d09563ea898d168e35cc0578e51055a2654680898f119a273c2f9852f0c3a174c2c1857d01f2109c2c88319063a4e349ba8a510f36095427c80b50ae902ee58b80c10cde2a7c0508b0515b62c7456487d5131a2d1c4ca8d01131e322455a89cf2e061d6435182ad1ca235cc76281c90ec21d4c366896d0176109c2e4893a80232a7c05080ff160a2b6c58e8ac90faa263c6038ab5139e1fac7e18aeb0a0218b400840ef91ba1a6a008d5bb0faa2664417898d168e26546ed898f180e0ab46b4807b0276004439d88dd0d361bbcb83871f08e50046add87d5131e301c0088b2f01de1aa442d462d95922c1456d87d515d61a8c54f898d168e2654680970305830ab4762813b0ea5030605080ff160a2b6c58e8ac90faa263c6038ab5162e18b449c86a30cde0b0435588650e76146c0508adb1a96176cadd940d0ac61f544c68b47131e322455a89cf0d760e541cb8a87054e1eb4ae5808f10c6222c35480c1259e0bb40d481d28d570b0431680a101fe2c1456d8ac90faa263466f89951bb6263c6038ab5139e3f0c5758d4b2b760a8c2ed86ab072a23743f242c1814203fc5828ac90582214a49ccb05163a2b243ea89951702273c58789d70cc2329c38c871f0e3a4b3c21588c5098e068c2f5940d010a12048f98a868583028456d87d5131e301c33788650e76146c0508adb1a96176cadd940d0ac61f544c68b47131e322455a89cf00f61aec5438d51054e1eb4ae588630d52030496782c113c11aee1b682b319761aec02d48658c3a1d12429c62d0622028407f8b0515b62b243ea89951702263c6038ab5139e1fac7e18aeb0a02352cadd8d430bb62c3c35587d5131e301c39d8999105e263466f8b47132a376c46e88810d361bbc1e0871f06be09ac16092ce8d571c0c432462d8142) (q (ReplayFast.packedGroup 6 0x53b45e480351559017e008966305222a5c004934f0fa654bc145836d04b6189c720967728d210bc1d695f300be1f6c2c8898f19222ab419d8ddc84b700443d3836d0a36598c1488a9700124d3c3e9952f071a096c3b58e132e3e184464c87db131e26344998cdf15c63794aa6425b955a2bf4145833b269e0dc45888aef04b6494a1b8c33b269e2c443ea81f31fde263c04b8c89192237d424f436d8022598c107423b9a424f5c11d432dae8a2dea134d52f09390026004979b0fed055e335877514661c440cb938b2a6a3e82004d7c90011046e4cc882f131a337c5a38995170234046ed898f180e322428d888108de1bbc34d87a101a61d4c05d803481a70e5476287c501a50026bcd800915f9033e1568391229e0c64082889080132ab400887a7041e34849eb823b152e22fc38c8157065a146c6a587d91a6e263c4ca8009180e24c45888ddb0a761cec85f84050236041408186b70afe0a0c067826909a61e62196c0110f4e083c69093d704762a5c45f87190bb617842ee832d0ffe189c19c851b0fb2263c4ca898d133232245888ddb168e337c417975115c6453c1e0888108de0a0c348415780221e9c1078d2127ae08ec54b88bf0e321844196851b0fb234dc4c78995131a00246038ddb168e14ec2028b1113f65d441568d7300f6461c0ab8816865b004469093d7047622fc2ed96d10ffe130419c865902e21f644cc882f2ea20f0a11dc8bf0f4e0db43ff8e5b04763a34bda82c18756045215dc4df0aa10a9628d8c07126214f403c90be82831cd43fd8bc1028219ac388870f04722e44022400b801a002400592a5136907ce42189b4837f319c4df417b85520cec85a8d4882131b0426340c18a361784a48402f8032417a008c075002202840178b171a42042403580c115b62c3c543817b16090306690872f250619ac5e080c11cae2c4a0bdc661204104260088b170e5e1d8c337871101834b1c084965480d717cc297861d09d500be0088b170e5e348401792830cd62f043fd8e571cb62c642f9405b893a1c52017c0111a42028402d87d9131e26344cc8c89180e32445a38cdf105e00bc886934f156a2b6c5828fc315d62c3c54391e90cc204ec5b982ba80b7004458b8d2100b61f644c78c91156a5cc45828a9f150e25fc536405b8cde1d8c397923103e6396c40293ed0a225cd436d87bc8063044431185d2805f4a0c008c07500b603040178011221a2c5c018806b269e05ec5878c3114d905ee0358011005e2c5c33587350dda0a947e383390346494c543406b802200bc060805b162e00c40bd86ed0fae26345a3978c806319ac39a858d201e1b4c220806b0eee3f1c0188417093a408a02dc02f00222c5c02d81bf2b6219dc3478e1d06e20454a6442a590063d2c34c4235820a11b2116d18f12bd083e0508ad2818301d40178011162e030455a87d9131e26346488b47041e1b4c376978c841f2a7c0bd8fc71ed62a1a060c02f162e19ac39a86750022113405087eb0d1e030402d8b0f156a2b6c58e8aeb150e1f5c153898f132a26346038c911bb62d1c66f8f9d027627ac5e4855d122225940df87590dde0c7439584fd045906fe335873527661c4472d8985065a4032063c2a7294e3dbc2c480bd086d016e017866b0e6a00443698d671f8e105c9f682b703221f32017c075005e2ad2018c52f0c3a15e2017c031153e2c140508adb00222c5c01787d7131a2d1c4ca8b81131e16341568d731ca202bc0e4805b018e2c3c3308ca7084e1604725861c818f57cc02787792941016e0088b17005e02843eb898d168e00c454f8e51039235cc5828adb0b1a1d640278b0f0cc202bc54f82ad131e24cc28b851b0c3a15f2027c441249d00c6582805b161e198458b802f0c8e028456d87d7132a2e0458e804f033236cc53689951bb6263c64480310cc2146c4e78c071266480415282a70f1620345438a5106da06fca5e404f960a004458b802f01422c7402d8b0f15b6191c2b1844d0fae26545c094ed0cc2146c4e78999105e263c4999201054a0a9c54380c7072e083c5368285009e05241e3420f86da265c641898f191206fc8f982d7010a0be41328a50818f1d6c28d89951bb6263c4988c07191202b40c680350b36178420285b70236150202dcb0501422b6c4e78011162e00bc3eb899518b6376c4c78c91180e2c74220866f00b6272c5438a6d035245740e486cd0eb208d46c58f3b041e2942017c02f00ea02845828b1d15d62b6c3ea8999105e263466f8b47131e301c7e180c700a211bc38f871d05772a7c03a8ab5139e44348c682ad04d64f62063cb05005e031c03a80a1163a2bac56d87d5133220bc4c68b47132a376c4c78c070022113454f8075156a273c886918d055a04ec12ec7510e3a1bba063c07501422c745758adb0faa2664417898d19be2d1c4c78c0719123f0c7e980c6806b15741918035019d031e54f8075156a273c886918d055a0b0409d8ec513060c8a017c0a1162e2ad458e8b0504ba01d45758adb0faa26344ca8b81131e3f0c0178b0f0cc253b415d402f80ea028458e8adb0faa263466f89951bb6263c6038ab5139e0044226802f11021cec25687510c2611bc92480c70f0e02f4219857e895b00bc33780a115b6045c2f08b451afa030404b8a8684bb01d45758adb0faa2664417898d19be263c7e18fd319be) (ReplayFast.packedGroup 6 0x2ec47dc921b21ea12cc119848083e72c1411d8a8703e61f644c7898d180e31145a38cdf21da287c5758fc3005a0a9ca538259827609aa121c3391e9908ee0048b22841f14bcb0641f78fb207cc0e3c6b5131d037e57e801514fe012406f81c704ee3aec19c8351133a2ab20e3c2770fb6263c6448ee50ca2569206fc04904ee1f6475d898f06a2311442285db01ce2ab2055cf3b0db20b3ca2184768093012402b8ad30f4e1bd402b828b002a29248d08a96814318741514049809201d2035c36509f9012656d8b05150e2c5c5289731009229b202dc7630cde1b642898e712e6a268c149804514420624b6a86a10f81005658a800980b60024bcd87f701563484004c009002a22a400a80091896096200ac0091e6608ec0048f330fee083c00a8a6515fa4a0c9a78ad314fe2a5c0d4851b0fae263c6038c911e6e1cec1a181c7058d01265de8976802b002468f84e7002a002469080490f662bac53b8641189623fc1538fc3070101262738009014214840248b17250623fc9a783810fed012600483d30092312c320806b09d502863d3824280d700240c583671339005627380a101be01ac00486e71b721cfc33c801504e5037e004837716aa30b2035c00909ce037c625806a81bf00240c5837b05fe16449b690c328a5028662c800880d7037c273800907a607dc3fb8e3900d61f6c4c78c8915a6146c27889330e32028475744f1980e002428d89331d5e4d3cb4f85db146214ec205896684e7002414d87a50f1a49dc13985111832590ca2944eb950e2b6c07f892d14a1083e00487fd0e8e32ac2fe8c7081bf139c2df84e709d62b4c27384eb15fa13c427380df00120f4c275820f00d5037e004837b05fe037a27ed63507c5083e28d820e89e3139c3fb84eb80121d8c3978f5a89cf0024799823b8fee02ae004824304b232dc47f8d1f2f3608ec3018e39152e02ac004825906ee090c5dd8cb71cb609048308d1f11fa1824bcd88ff1d12189c7208d192666139cb2b8d8f2a1109660048d1f04b1137e2cc848a858b38e44d4425984860a2c12c8aff054e137c58486611622090c0048f412cf23f0c597425984b2137c12181f71c720a2c3d387db131e26544c68c89180e2e0466f82c515a6030457e8ae3160e1cec5e48881252253b4ba542c5931e07dc00487a71d120e8c569934f1c9509661218009051621347a084df04b238e49a7907f0c060ce460c84c51836324449982c50a2e414a26fc24311fe0022260c98d168e26546ed846f10b21e6225cc52f0c5e10ba256c52f093f19bc70d44338a565392217c4b90ba6044403144178a5e17442e993172af90f0657085212bbd0dfe2e4867e86e30adcbd24083855a146c08280b10112020a126c2ff0f01090e0048f33162d08e65408b09054e3cb2107cfcf281a2b020fbcf33001106de28d8dc681431f14153867f1f0629d202fc5210172234a02dcd1f00110046277850f107615d444482e9039606ba004c05f001200443d396912f7e395c02d80a10fed05061c78d4d078205dc14188ee8143306c0508141036e00443d3851b00be43042ed899106721cfc004828b192237340d18fae836f00440508057041d050600481b70021028600480110516017c3d380a102822a8c28d96912f7e2a2419c87db0552263c4998c07192243d455681a30499050612181f680b71cd433581412f8e1dec11c805a848700443d3851b00be5efc19c969100124d3c14587d92166263c6038c9101820b0c0d18243049b1cd480387fb07fa17fa121c00900220a2c3ec898f00be5efc19c87a72d224d3c54b9751049907de02f80112f7e0ce4b48800904860a2c0508ad115aa2a344a5925314b6068c0fb8ad284b7096c3ec898d168e26546ed898f180e11bc42c86ee84b70c74361834d1d91090e02f86692f7e090c860873f0e81090e00887d3071a017cb4880092f7e0ce43d39663152e4d3c14580a10486315408b8ad318363244ac08aad049b233418c8103062e32443ec8999105e0f0c1e08177049a21e4450817a80fb37d43ec898f180e0304644825b165e0aac386807c86db015c56943299ede162212dc7c50fb2263c6488c070e7645f43318203890214dc163405f80221e9c050805f0eca146c322880b1136002414582a704b6015cb3193b10ff21bf419582030cc221dc475838f0676253c45988cf058a38c418b8f9d011e3fac2f688a10f0d096e02f87f6846b06ac1a68dcc80bf017c004801105161e9c050825b00ae1f6c4c78995131a26646448c91119a2e045a3882f198a4ec49a783291d1239041c686770eb208d449985170a3638f4567895515a108d61b68aa915f62a4c5b891e91a9208d4a99436d8cc20db458443298fb6263c6448cc5131a337c5a38fc306fe2664417898d19be2d1c4c788cd126616e41b68afb06522f244a3436d8cc619845558a9506760e3c0678e5085231fa4499425b80be002400887a7014238e412d934f24fa2b4a12dc01104b63a241c68e410c4e017c004828b0f4e02845da951b099613c43ed898f132a26346448c0719222e045a38cc515a603041538aad16222bf45838df505d653b419180af016a16042c88a4884b7017c71c800900220a2c3d380a11f86096c941934f165d096e3ed898f132a26346448c071bb634045c08cdf198a2b4c0608b1115fa2b8c58380bb1102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39e64481a918de19849228c45238e43b42908ec71266131c073896b17921d7a04bd5a30f6e1ee4285809682bb14b42f7803124f6057430f972300c5088e11d800b14fe09dc16241e183ee4eac30087330532078416697252b450786289913303ed039e3308ccf2baa103a009c5990db2144c07382cb2756091c12087bf2886060c009400b8012002c58181e10516088c1c5950b07021f640048b030716542c3ba866f00ae0a2c024898f131a31140268b470fe22a4c38c932b04c21e14918909910464c6c1c681c91d5e0ba21c0c0091552015c57f8b0314c21f5c164898f13322a4c622882f0fe23d7438c838d050f48c4411422395fa002e0f0828b0f4e012414387d7131e32246228c910016088ca44871b1bc6123c8e18ec70bb6131c3eb898d168e26546ed898f192232243518381071613ac26f42618dc209841d5882889d706a48b68f870f8a1aa41fe891f1cfe02147668a3a870323fc556422380120a1c3eb898f131a2d1c4ca8c5b03c20a2c0248223002a0e2c3ba8ab307060e041dc8c390f0a02bcb1e8d508773002421387750cde263466f898f119a0a2c3d38ae921321c5c75f82070c223a5c1c683b917422a721dcc2a918510e0600487750f4e1b841c0882915d20e3429082a719d50e0e337931b2b5a0724b078822844700243c7828b14d64c3c58a838b0cde1dd4559822322ba072498d86c7087610fc15b8359aa360ee2143c28703c20d6402443818c4e20aa1acc28b0f4e1f5c4c78c45192201341ac8b1115320e2c3ba8aaf0f0a0d4459e8ae524e24b121acc0570dea2a5a143c00903c20b3c58d41e180121a8c0248a8707022c8c58294890e36378c3eb898f132a26346448c45009a376c5a391c30fe20d641c184ab095e471c8bb90ad0f421a1c3e2825303c20a1c45582e91d32235c0aa839c8707002459187d7131e31148e1898d168e26546ed8c911912273c6f185db29121c6c35184c70706137e15384b38966240c3cc44b38a1e25c476286d11d4e1d821c1c9cf03523e1c8b683fd0f8a1aa448f8e7f0705123e39085e31ba1115e4f782b72942018c2be821d29610e0600489cf160a2c745918381150e012429987d7131e3224622804d21da2a7c58b84572e621c6453687f1091e3742212c99b0849088e00482231565123e8e38846891b1d8c03e44578ec615221c0c381163a5cc458b438187022c121e9d50b1d750e060048a87009214cc59189cf14da06a43eb898f132a32246228c5b1d8e43b48e3850f09e622c447a838113ee45b46e88af71cce41e43e285db07fa006448f838394d229421c0c009164629b43eb898f188a43b44e78c89238e3b1c2798c9103520e0455a8351094a49c4161868307ea10042cc8ac8870300245918a6d162e19bc58e87630e321c3c24689cf07020b2c56443818fae263c6448c45238e43b4763854710ea13cc4988c91059206a490d83f5123e0b0c34487ed23890b2e36c80e70a263f949d542038db2144c26f4129825204ac165406b831201aa0f9c45511e506ae095868122ee08bc2d240e78db2166407395070046510c2848e71012f0a4c031407d8a261b643db4049809201f4322809700ea1fe400487f50eca1e9c2ef86fd0cc21c6c38392b30fde26944a9891d18de0e0c00487f50f4e47ac3b24097801201f43fa86450e0e01243fc871b0eca07cc3d385df0fde26940d5899f11d2269c6ed88c3116e24744a9851b0d46226c101888d0fee0e2c40589430d1623b41539187012e023c56b81d30d52198c728926d098e162441d8873091d080e28e82030bd2025c1bb8541055610142cd420393d213bc201840d011e15020f9c07d00e906ae1ab81ab21f101f6004804900fa29d45678ad915aa522438d8aa303e61fa48b68a5b10020b2454641f380fa2b3c0248ad500122b6453a948915462b4c1c58ada80fb07cc03e8a7b00122aa45819739031d01f60f9804907020a2c10180090f4e146c58d8ab30fae263c6448c9100f907ce02483d3051607cc57f88ff15f6002458187a70bbe270c28d8dd118921f5c13b87210e460d644c7898d2cf213cc5a38cdf018e2b7a0f9c04908ae0f4c14584b30f4e177c6f18b090cc20a2c4e481f289cf59e458a44b380122c343308009002a59e4a538ae888af0f4c1c587a7009200542ef8de316210f4e5828381950e08ec101c7d9131e301c6488c4521da080c644800b03e5080e3e287c30cc600b4101437b94e201d2024c04914e2012403a437786b217a404b904486db1f544ca8d01165e0aac139c037098e245c2bf84ff080210ac22b404980920db456d413d86b23fc46244049809209cc3d380570516146c09e436780ae2c1a1a1c5df05de071a167c057162909ce1398b0485471874b4c427380922a1c11d89cf161e19840f941f78b1a144cb4c865d2e4652820f9c7d5131e31148768c891ec25a9426385eb165e0aac386970917ed071e0e387d48093012453880750093012406fc057002a0a2c37a80571836013454b40ab8ed6015c36c85a70a2601a43df87b72d2a090468b865280932b6c54380df0092032c3c781f301565cc43ed898f04e601341518a9303ee083a151ca87009207cc05580df2e621f6c4c782731922301c64480ff159229b40d48f8717623ee43f690f484e700246488c0719122c0c56394f7001229ac98790931f0e) (ReplayFast.packedGroup 6 0x18cb1a82931de60882075c563023e161452186e703c2180c61a94332c6a0dc2035c62d0dca0c1431b806b0046076432093f907ae42e2035c3050b1a0d743728513091203ac21e85af00c60a4c0354641ad42062ca6b94a08c6f0c142c6835d05a60a6c73b85af03122fbc035462f820a205a316c1830a261892315c74f0dce1e0c335878c8c4b18a42c6865a8c2318143a793ab0cd6568c85e850b2b5e018a301c6050e9e398c9d545458dca025c58b43df8c1a08ea182c58d0a264454329818929421d3c1498304861b0b4c9fc899c84430c341ef410b80ea0c0430885fd15b608ec4e78a870c062ad41a8862515d615143ec88271d7626642f4882f162e1c6433a878f0cd62a0c98e965b0f6a12640318221259601141c6810a8c4b306c297861d04762a1c55a8c451a6a176c2e980d1162d180e3018b16877f144c1df46038e5a2a0cb1a8602860308ec18080748c372b2458b86e50a261cb404b83050306188c14c8a210cb1185e30e96990c2e17d43a746178c3a5a6418282991441184603a85fd04762a1c3eb898f009a2a7c58b852d1ead105e2f785850c3a105a306c7d9131e013454f40978e5a025a304c21903223e3a303c3d3009a2a32301c0d1299117fe37391da8bfb038453880e100e917ce9d5818b08d24fe402289f1295a212a2f6c66f0b9314b497f415382a616d2004c009145904fe004813e8b5f00242d745c7801258f20b0c00902c116fe0049756890f0024243458380121e8a2bcc0090c2d15c600494868acf0024312455180124f822a0c00929ed14fe00495668a7b00245a1451f8012472228ec0092af511e600484788a13002477540e9801203a227fc009166113f6004968889e30024bb244eb801215c2273c0091029137e0049518894b002447b449180125362231c0091c9d113e004912e889700244e6444980121fd221cc009156510be0048a84881f002452743d380122b621c0c00916350db60048b0c86cf0024563435780122ba2167c0090ea90b16004875685570024581429580121d32139c00914d508c60048a9c81c3002400580e113862c0c53d8afb04e62bfc3eb898f132a26646228c91170220bc8e182310f4e123c76384f30a8e13bc43f82951552542c59e89d105562b7c29095d507ea2cbc16183290b52435414282b782962772155c0090016038457d8b0304e62bfc3eb8999105e29ec4c78c452386270c11887a7091e3b1c277829515522cf4a8589d1131a2d1c64880490a56161461c86270af202bc757842705da4c0c22781cf0b510a5600482310f4e03845818a7b00162bec1398aff0fae263c0268a9307463a2456f8521138631148e1848f1d8e13cc4c68cdf168e26545c080491d5e2cbc7b783290c861d9c05e8a61157a145414a804a81cf17bc11c842f0932086c073427380120384581823100ae09dc1e980e10462015c0058e391d5e09cc3d391b115bd09ce62c8230847314b42f785d08463038458240018a5a03441188ab9000108c609c80d127f250620d4c3570fe208c4929419992662f4409b83f482bb3b140e88198827317dc09c41298ace2fe2070c00b009214cc07087a7051605740d482730fae263c6448c45198a0aac763812921da2abc59e872509e61a2411c42ab8012012400580e1051605743eb898d168e26545c082ab0c4e14ac2c28c390af202bc2138ca7058a185a155c0090fae263c33087a7258a2ba2139c1a90092002c070828b02ba14cc13982ab0c4e450c15b8c1a858b0e346a842b799120134662812915310aae60d827301c206a4024800b051605743d38533191233140948ae50a4208e611c871b1d6d09ce070800b05160574004828b054e1e9c676852109ce2ba20d4c00b01c20a2c0ae805704e606a413b82ab176a118a155c05705161e9c60d8661191231145d78ea5089509ce070800b0516316460d805702ba19843d382a70895088e00482ce8353002416780e082bb002458683671612522455596a3160d038600580490a6608ec0708a870fae263c6448cc5161e2c74094c6610fae263c62290ed19121c6c6f18eb70fe245dc095884f108d039e15b863681c308ec00580490a66038411186610fae263c6448c45192233141658a87156a2cf469a872501ce3b042d240e78fae263c6228b3d0e4a198464482cb1d8e057427940e184760384005804905362c5c1118a87025214b42f780e7159206a457587db131e26540268b81153e350c01880d10eb20b12094ca8704462c5c070823b0092306c4e78661191232440268a9f03c20db4575812915921f646b68995131a34041558abb04e50aae52882a71d8509ce330878f09e61a2449982ab07ea09cc200842b092221421b6c7db131a19842908dae85971c9c3f8822f0d010b162e9800126be187c24c84488447002c58741e1933a11a49fc41a98b0a17bc30e90a324f6105a0aec6891e7904a60fb93f520b5039e2cc8e772a0e568a070ca87044608ec00580490a661f5c4c7898d191231146488cdf198a43b45878a6d0cc206a48e38c6f01c22ad41a88d35094a0b0c09485850b321f1c2d28aeb15922f241b640e18fae263c6448b0f14da06a46378b1d1b821c645f68c45238e013454f90ed198a263466f89951702316c29983b702ba3b1c07384ef15d622b40f0907901c22b220aec52d0bde05740188439012d)) (q (ReplayFast.packedGroup 6 0x26544c681a5126224cc6ed8c5b168e337c247813d09de197c1ec81d900a6184c7b9825102d609ec22681e50f321bfc6ff4053938a07642a388db10ea13cc29082d100a60e746a880bd020e1afc2de42d1938a13bc53182a71ee609440b5827b21b20b1e81f81e5017a1d2a0ecc615017e3c9a0aac07702662c3c1d1810101aa04d40ef82a715c214844e287d7091e2cbc09e898f131a31145a38cdf238613bc0a7833905fa291caef80b919c246fc86c863c829f494c2d487f0820306ec03bc0d502660c440708675026a0edc3eb898f132a26346228c9112622e045a391c302aa123c7638d0f098e13cc0ec8d2f05a21484aea83f5065224cc08086431a1e13cc1fa854710c2143c44484ef11b206bc0a781ff058e01dc57890d9073907660aa813301aa04d43ac82d10fae263c6228ec7091e470c4c68b4709de02b40ec87df14da02fc99741d9826a1d643eb898f026603843ef81d885a32bacb518ae284a315d413d83c48203148402886150202406a0ecc759162e02b43358615257e138c56489fd1001055609a87d7131a2d1c06a813306220edc3d3815514da2bac4e7932f054e1da405f8465186105563d381350fae263c62291c31922035409980e10cea077c57589cf1d820c0456d91b7294e19940a7c50f09e622241fa8481035e0b1a06ac13315622c3c0998ab101aa158c1888135076e1f5c247898f132a26346228ddb18b62e045a391c31d8e053c536932f139e073c27782a705d2236447d8155073a11940298ea904a21acc0ec82d0829f1f5c4c78c451d8e470c4c68b471922123c55880e10cea01540ef89cf09e60a9c7b781ff14a2053c06f8ada829f16442958a430b0a27f4295853303be19d4065818b05a6053c1c689cf0a1e151c444886115e206bc65e42d38b0a14ac0c582ff09ea293206ac7a701aa2c3a073c3631c39035630e852f02661e9c1888135076e1f5c4c78995131a265c6228c9117022d1c64191c305a6273c536932f297e073c1538c311d8202bc0aa838d08ca039c6d986b315b6199421391b7061a1604263887b0b2215fc48c80d514a10b4e09a87d7131e31148e18c9102661e9c070867503be273c76094bf04e20b4c5288adb2c2a46dc342430da38646dc50f84ee826704cc147c007150d04ce09a83b7061a04cc3eb898f131a32440268b4717be2a5452a8a8f269e07060e78c310ed220fc74c4133861a038409a828f03821f5c247898f132a26349a78c45192201345c08b4719be3dbc09e91c317be2a3c3b384f30a422a2c06389fd02650c363eb898f009a2a5cb3c8a9e851f1e9c30641c185922a5209ac05516122a0414787d714ce26345a381c1149604d43f08ae4860b00c45298062826b015454087d7131e272409a805516122a0414787d7131a2d1c53381cf1d3202bc61c8b1c85a714ac2f79705082d070602a8a81051e1f5c0e0898f13920b4c09a805515ca2c2454087d7131a337c4c780e114ce27241808bc90a420a9c618893302b22082180c52d2e550b4e02a8b0915020a3c3eb898f14ce03840e089c9054e30c41c682d3026b04d456a42d38b2214ac5268a430cf62c42147c05515021f644c7804d15320a3c4008055150227243ec898f026b04d423d428f851e01543ec898d19be038458e87a702262b9429089fd16c10a3e02a8a810fb2263c0268a991392032c0c582ff163a1e9c1d186b507c20f9456a8363051e5a54872427185fe2a6c89a836514bd088600a8e950cd60c9c4ec41ff8a1e13cc44481af1cfe16220f0c52f130d0766229879e83830b2454c40df8bbe3ec4194405581be29c402a40e38cd21b3c3b580e30fa502463b588af0a260244034909681bf037c02a419f988a47b4099401f8a26007c0cf862483332c1c4e38ae31582104c532405f95c62b0402f8a4882df5b0ca1e41338c0e29d202ac5fd00aa042e3048b1680d7144c2c68441081250d202ac075021617f4035813302de08ec54386750f1e2c3c4e78ab515d62b241a8852108621f546248ebb131e26544c685e30bca31146488b8119be2f2469e8615038215a42ba805509de25c41c28198838318c41c287b482df01ac08585fd150e0d7411d973d156904ce035810b0ac608ec5438ab506a21f5c624898f0bb6177c6488adb0b0a50cc042855081d70db45689739155501ae180810b0bfa2c3c4e78a8700d62bac075827114da04cc0b6c413159104ce290823b0a261b941ae8adb0bbe00ec69d87db07fa29444c6816d2d42337c09940eb95d614844e7823b161e151456487db131e26544c68c0718b634045c08cdf179234f430a80eb15b6177c2e1830d07aa29b2075cb0f15d62b24218878f02de07045288a6d01871ca400c81cd20be1aca035ca8704760c04085806b0742036c0618adb14a203062ef918880d717f4085830100d62b24543823b01d62b6c2ef851b0fb634ec4c78a51180e32440c5830d12f6030450d8b630a7629b4a6b83ff054e0ce43a582c281d703ac0ec8611162d070616985ff05364fe40e0860503125c3c0f041c185a61d3c02281c103fd078614d86e705a6018c315850b1db25b520b7c59d03c2062c234802727f217cca6b8743053228dc0314135980e13948f540c38c52060c2c880c32cae195c0b78511026a16ba06dc6290306161406d865721ee5c920ecc563023e16145218c352866) (ReplayFast.packedGroup 6 0x166c23580ad1ac1037e03d8003010e001c3d380e701d501ee0708087000e1e9c02a80df08960db41c087d9054e01ec1ab80150a4204cc193866b027e0d9cb5a827280f7037c06c8087000e038403d833b0462035400a407b81be021c00382a71fde005406f80d906da021c00382a70fb226345a389eb0f4e263c7b788cd1922112c07080d50462171c0bd807b1149037e043800701ce0a9c06f80d906a203843d380550fb2123c624925319a204f44c785db034602146228b3d210612fc38c8b0715c219ac8d8869910ba053a073c0df010e001c06c835101c219d43d387d9091e31244c78995133217946228c911bb620bc8e18b3d1a1e13bc02e887b054e3dbc1618913050a1d2c1e4814b21aa05da06fc087000e015415389c901b20d4407086750f4e1f64624813d131e178c6228b3d03521ed206cc003010e001c3d3805508722aac55789b90fae0a9c247898f027a31148e184f301b2037c55140d9800610e43eb898f010e001c0268aad1512038406a8087000e000c21c8055155e2aac3eb898f188a470c64882a7027a1e9c7b7848f1372038433a8aa50a4204cc09f8aa114ae07fc3d78a3a81ab14ac7ab40c18bc6179426386b72bc5026e330913f02f9021e03a80550006038433a823b150e2c3c58e89cf156a1f641a882a7131e26544c6899913c23124929813d188a376c5c08b47105e470c59e89eb0e42017427984ef110e15d40d781cf08fa3d9a02ecc1313a20494277405386c62492001c0030fee5a8c0018074807f1cdc24c931c8077002c2eb849b2c6a039a005c52f0c3a28840f08a588007000c47f8052800708ec02a8053076e002c02e803b150e2c7452889cf14da1f644c78997188a320c01f8adb061a3d8443d819b00062b2201fc055163a2a1c01f8aeb007629443ec898f188a470c4cb8c83131a337c4ca8d0118b6017453682c9153e273c029800b076e0184564828f0182237476380b709de21ec2ba817904f62f2c7888087057e1d2c19b91b080772a1c06a803f00aa2c744e78aeb0a421f5c164898f091e301c622893123863b1c01b8547121e21d404d8adb0bbe47ac8f6803b238a0af41f684930c261eaa04dc9cf00aa2c7402e8a6d0fae263c62291c301aa123c763854710ea13cc42f84ef098e263466f8b47132a316c6ed8931059200fc57585210196014c005853300c22374153893303b215d476290d91d52072c01480bd03ca041c3a5809b07f23fbc3f685ba81ab2a1c0c5805d00a600fc02a8b1d139e2bac53687d70592263c4ca898d153e301c6228c9118b62d1c66f82a71d82036456481591f862b6c06a8a1b061a04ec2ba893f21b23aa40e58619058d056616480c1153d036602a8b1d00ba29b43eb898f19223b041538c45238626345a389951bb60b2454f803f15d6273c029800b089a018456d830d027603542ba8ec504a1035601f8aeb1f86015458e87d7131a337c02984cb249211bcb1a80af0e322c5c212862314f90176543805d00a6002c01f8055163a29444e78aeb0fb2263c4c68997180e3114648804d168e337c64191c3153e000c2e28ac9054e02e476189d501aa030405b848f11ba1f8a06acaeb1f862b6c50d8159249200ac85840c18bda2c5a02eca8700a600fc005824d03be015458e89cf15d60a9c3ea813d131e26544c68c45126201346ed8b4719be470c54f80d50a42123c46e91b1029e13bc01b84c7121e21bc0ec85751d8a436475480bd0f32041c3f6903d0b7500fe54381c1007e0174029800b076e294400189cf159203041538adb0fae123c09e85850a56263c4c68997188a01345a38c8323862a7c277887b12320a34536801901b10a3601f81c114a2030456d858500a6002c29587d7131e013454f860f0daa115c58b40d99796036404280af210615f414694a0851f1c8427d8dd1095e3e4a01fca8700a6002c0e0805d139e0a9c3eb848f027a263c6228931009a470c54f80370a8e243c43a803f15b6146c2ef811d1a6e0fb48e2827189ae1eaa107c3a52901070654380530fae263c026820f153d017602a8b1c807f1644307852b149a290cb1a881d007e083402e81150665066e04a84d103350696762919082d72b8c2ad8a8e82ab1b4c80784410b2a349c3bf96c30c7504fe0e7898f131a1da44998b470eb628541764133a36228943ed405380aa014c1c0836d085e04cc20787d7131a337c5a3899517020edc09f831102d60d5c0aa87a70a4202dc153851d10ee119405c85151ce505ae09f8053156208ea09fc05306da10bc099840f0fae263466f8b4704620aa40aa87a7027e0d5c290887708f202e43ce413f80a604d6b3c801482670154029838106da10bc22583b7026609cc3eb898d168e04d4188815515620a9c0e08356826b01540298381085e04cc3eb827306da112c118823b055230c41cd80152cf20e9c1ab413380aa014c1c0836d085e112c09a80e102aa1e9c55882a7026604fc1ab415580a608ea09ac05500a60e041b6842f089608c4154813506ae038411d87a7026604fe3eb8367131e26544c68f6f1702337c3b3413583160154029859101c208ec0998627278e2fbc404413385fe27f409f41018c9e16dc082857e81ab09c458b405380a60a3a03bc723135e1e62029c1330622038409a83b700aa035403b89c515c204042908b0f054e05543eb8a63131e))) (q (q (ReplayFast.packedGroup 6 0x1d9438380550006112440580750f4e177c96b80950e0202144a191ed135620bc02487f9000e05542c8820f114e0c2401382851b9203da008c04d000e0124334867500361c1c15380550ff2112400189431016226c03087c90e721ecc02c88a7050a01bc59e8993241e26944d389ab116e230c6ed882f260623e48ec8a270792134c27d8121002101be003801b00ea0124334804d0e72018438c85590fed01660248059000d013602486750036001c03a87a700aa1fe4001880b0e0e1124351832b009a0e3c46088e1205a01bc3b285df19520a5c9bf926c80df001c024801b0656000c40587070892013447080550ff20e3c81688a700b301842748049000e018400d80750df21b54001858b061600944fc40498036001c03a804906561fdc3ba87de8093006c03a87a7089201543fc86450e36000c4059463020a1c1c59f89a5116e26ac4178d4d068a250c1c8899f119611c41c782351186254c15389930d16001c351840310f622340bb81d3019a0b9a00dc01b05162a1a00dc003003601641e9843900aa01241ab87d9131e32441538f9d131a2d1c8ec8c070a7e0e0422580e10cea001c351825a8093006c02c83d304761e9c15380030872038433a87d7131e26544c68c911bb62d1c7ce806f06ce33cc02488f9089613bc4b681df00aa0e040018439000e1a8c361918709fe289c26987608093006c3eb80e104e6012400a8aa7000d01264c68b47131e2334648801b054e000c21c80e10cea001c35182310b8e118c19d804880df006c11d800701c21b4c64d801480b3006c00a801b00b20d5c00180e1000e018402a83810fae26345a3823b0f4e148421c91d9054e26546ed86a30ab20ee438c838308de216427f405980b20384003852b0605016600d82a7000601541c080e1000e1f5c4cc882f131a2d1c4c788cd192210e433a86a30462171c231833b229e0126a2d8d488037006c0248351000e1f5c624898f188a2cf438c80590f4e177c0cf855b15a5016600d80550fae263c6228b3d0e3232441a88c490bb6012400383df15b65cf458b82a7084a55b43118181263a3f6cbac86588093012403980070f4e01bc188805901c2018400d83510fae3124247898f131a26642f28c451922337c4178b3d2386343c38c854709de05ac2ac83e910fe148453282851eba0a9c4f083c9107605dc05c924880e701bc02c80e1000e0184299801b06a219d44e787d5054e312409e9253131a27848ba8ebb168e1c842d288dd002101be02c80e1000e018400d835100aa2c7475d87190ab22c42024c04900b314ac00d83510b0a0a9c62492791fdd012660d80e1000e018400d8351009a268454f87190ab22a5a00dc003000e1f5c4c78c45009a2a24024801b0ae21fbc55a87190ab62ab2024c00300aa1f5c4c7804d15122abc62291c3131a337c153813d1372038400380610036123c01b84c712e62ad40248aa50a4207641f48a57155a038400380610fae263466f8b47132a376c35185590e3200a42378ec50ec1012600180d51559006e00187a71569001e02a8003010e1e9c003806f0892226c40589430ff21bf4153801b00921d9433a8dfb0bbe282c4d289a713564b5c6fe86651186376c417808f0afe166c441805900e606bc403807b241d01ce9bb807300f71d6c41d40598e421c8c240401b810e001c03782a70dfa01543fc80031016226c22487a700f61ecc29080c70c8a03644d289a7116e230c482895d11d6376c981805913d6476432f86650346037c3e484310e26006c1be856914de221c3218e99035e1a9c039401b8f92068c32286fd0ff2112438c87210e461a7c073808b07fa2224a1d84f91072006c22d40df8cbe476415389eb1136112420c869d0d3e1bb438c88a7241e190c3ad856881b301bc04380070892000c40580550ff21bf415387a700f61ecc29080c70c8a250c44d91c3167a34d476387190fee1c8433584f3098e221c06c87c90862037c3328589017a039c6e688b3168e337c31f86130ae5039e0d181af10ba1a6206fc8eb1876238c02e40d980de021c3d384490006202c00380551a6a1fe437e82a70f6614840638645167a1fdc33585db0e32036420c85992e0a27f4657898506f215dc10b87152a361274284832e81b301bc04380070892000c40580550ff21bf415387a70f66148446a832b03be01341c788c103262dd46a891d9017a03644d288b711d611b498140d9810e001c0378449009a238402a87f90006250c405889b0f4e2cf476387210281031e330933080f701bc03d80c701aa1fda063c087000e01bc224800310160cac02688c12df2582a03dc087000e01bc15386fd00aa1fe422480031016226c3d386451872198438d8b3f015e26944d388c312ba23ac6ed8d510a52149c5fd8af480df021c00387a701b201ec06f844b06da0f4c3ec851b054e263c4c68b4719be27ac0378357179204ec063856880df021c07080df06da01541c087a700f60f4c28d80d9000e1f6400a866b064e19d4153898f1ede24cc073833b04621df419c806f01d633cc2ee83671a761634207824f103903ae06f8087000e036402a80e10cea0db41c0807b07a60a9c3d3851b0fb2263c7b7893301ce0cec118834d19223e744ca8ddb08961b0c24084f3197a221c0d78c311b160e3411040e78fb226546ed82a70896494c4f08fef011e) (ReplayFast.packedGroup 6 0x52e4c78c892cf214ac0268afc82832914330804d055a145c597408b803e006c3d3848f0fae263c6448cc5188a2a5454993430cc2378c3f885e5011501960018599007a007c4c78c89198a26545c0801b15fe2c2454c8a4b0cc2015457286270b2e0194b978427124e203a09fc7d7188e5452094cc630005042654c8e07155d041e3d3851b02c10406001841901461684820856110aa4a2448040f59392071c56a40e1936e2a6454691b700fd007e00d8057003e005205ac2ad1e4a0bac05a8460803f042400d805701c2007c3ed898d168e25f454b40c388622f24061401f81c2042400d8627003e04042c280f48203006c084805710621e9a070c0e10036015c09481010332000c0e186e70cda2ea487f82432d15040609480cb0212038400d80570f1e1e9c080813f020e5d4c3ed413f8dce2eaa09ed485000504a6001810901c2006c02b96d92e99049601e80028213006c02b8109160d030e05b80c28213000c00d810901c2098c02b8c590fb626345a38a97149204865328ae3055a52da084c0cb01c201ec00d80570f1e1e9c3ed898f180e2b4c5e281c6820f26dc083401f8c4e007a083c1c7151904166e88d910ae103863eb801b00ae038413b8dc48203167431380f5888e0192075ca8f1516148449140e795264df456740e1a64e006a06ad37b2ab9022e0038a9305960d6a00dc23b0116119c001808b00362c3c54f910d055a30c45368c8f162d023e001872d0cd61c3c0de8fa10d321b94a9a408b8476006c58789cf153e03540458b1d0fae263c2478c451262418c0478adb0bbe146c06cc6eb20ca34bc27982ad1ede0ca4082810109ae504a047cb17161e2c743eb89cf010e29b4156807915d6148409f4079800614ac2c28e551176033403c86fe8117000c06a8a9f139e2c3c00d826314da022c56d85df011e2bac3ed894107aa1d6458b82f71591023e53681cf055a2b6c28d808f1592009c3ed898f131a301c4998b47162e14ec32f93070e5a0ff434f80af03460364a158a50811f023c58b408b8006006c1318a6d139e2c3c0458aeb06ba05b206aca9f139e2c3c06a8b1d0fae263c4ca898d188a2e045a38cdf20c60ab404a8adb20ca46dc37584ef01c22bac09d80ad0e11038606a8a9f161e2c743eb898f188a006c04a8adb20ca273c83191b709e613bc37582ad132a2e04603867501c22b240738a6d287628a2073c61d01ce17c40f08b1681cf000ca0882b525c9038600188f5139e113401e8a510bd62cbc332841109b2162204ac095162d037e237822c81ab000c54f89cf161e006c1318a6d01aa2bac3ed83d50c35035653681cf055a1e3c4e783b70c2e2b2401387db132a263462d8d0117022d1c5b8930707320e6c05780d914a20354a1540d98006062c17a859101e903567cc80b1003208a4144877309ba134c22f40cd8006106c021866b0e6e033442a81ec819b000c917869f03861bfa063c1bf1379025e0528900812b000c2968efc811f1b94316809680f3000c20c858700f2089a045c0030a56161472a940700860dcc0e2874f0532092415a81971362082c42b94a10aaa30d413c8656810f239c001407b80060bd4451407990ae01ce2ed8dee80b30ac42bf401b803608ea02ac2ad01721f6c4c78995131a24cc5c08b4719be14945ba90d9073618d435682bb1e29006e582800700362c3c4e78aeb153e198415687d7131e26346448c4512662d1c165851702521b74441937b175e004413b401b960a08ec02a910d00362c3c56d8a9f156a19841a082ad14161f5c4c7899900e2322462288cd240220bc1658317103e0c6202acb0500362c3c56d89cf153e198402a82ad0fae09dc38d8725131e265458e92011266340428d861d00e601e456480ff14a2009402c807b14d90166001827705e60a6c26781fd18d6016203fc00723da1e248f5407ba42a24548fe4079800618740c582f50b2207f432b40738006187413b858d0a2618b40fb865b00b20f6c0fe406f8a36177c8f580891019015633087d7131e3224b528dd10bbe015202cc719041209da02ac7d7131e32243308c45059626346e887f1267a0d2c42384050211006e00d87d7131e26544c68c8917022d1c6628b0f153e2c145368ddf055a19840e78b7102ba0bb46d98933073613741f9807f102d006e00d823a809306d4001401b8a56161454f801b0fae263c6448c45119a33145878b05055a19847b782cb009a2c740248ab50682030462e404d9bc61c6c2ed83468093000c3eb88c90536263c62280490aae176c9d58dd1108a0dcc38c82cd1859012600187d7131e322414d82f30cc20ff499e86830e3209dc0d1905b03f641640e481972c5a2f8a00dc52b0b0a17bc2ab83fd0c3a1f5c4c78c89161e063c99e871b04722c74151905880233bf400140078572000e02a801b0ff21124001894310161c1c44d80750f4e0a9c026831100221d9428d91ed0bbe0ddc4d2899f13564b5c46188e9105e025404780070f66476402488a7050a0f240bb887910fa21bc03c86f68093006c22480750f4e00443b2800312861c1c153800714161ecc8f689a5123a177c0ef804907de3612024c01b0e0e0a9c2248003128601d43d380110eca177c6fe8007101647b44d288c30f66476496b808f012a26ac4178377009219d444d859b0afe21ec44181771aaa06ba003c01b0022)) (q (ReplayFast.packedGroup 6 0x16e0018e77143230b202ac0130ec6016c03e87192e7e1fba00fc6d900d61dbca5040138006004c07d905a8037015402f801f06ae006c0418230810f10d431a847f2569020e20787a70a420db405c82ad00cb1f6c4c7898d010e24ca00fc05500be103c00f838106da08c4225801b0f4e01941b3813508721f744c78995131a26646ed8b47105e03141e98cf30116171c15680831ede0ca405a84f325960df2032c00300aa08c400d87a7026a01941e987d90a36263c08384a5055a1bb449980150cbe0c9c87f408b81fa178419f812c80cb10e461c80af05e1017e00f805507020db4118844b00361e9c02f835700ca04841b3405f8006007c00d805506da08c402f84390c4e1644032808b07a61f5c4c68b47020e12946b982f9015e00548bf857d2d1e530c24893008117000c051946f0cce0e1c30082b5083e09b490586ff1cc50196001801b003e01541b6823100be1e9c15a82ad00ca0f4c3eb84a50a36263cb6c89330cc20aaa032c00304da129202fc38108961e9c092808b06ce04841ab40558006036400f80550fae265c641805f08b2006c3d3808d091e263c622806501aa177c28d91ed1a6e551c27596e10fde0ce40428093011208cc18a84f3053e0ca206ac01f00aa017c00d87a701aa023206cc01f00aa006c3d3805f019603d424787d7131e24c46228c0701ce177c28d91ed12ea5b843f7823301b2001c8f685df0fde08cc28d8a89144634dc2a3803710c2243c033809881cf006c3d3801f00be015406580f501ab550c551408d95aa177c084406f89de28aa02ac01b2d46015400d805f00de1e9c54b87d7091e263c6038c4520c62b4c2ef851b12ea41942798a49160e0ab4041832880ab006c00f805f00de1e9c5848a9913922b54525851b02822b9405c87db00aa2634043cb4719be10da037c00300360edc032805f003e1e9c17a818b024a01bc3eb898f180e3114043808b018e3f0c04685df1a6e47b4042833929462522046cad1156e0484565408b8316189c2c89657105a4f1a043c01f0fae263c6228c0700be006c3d38a8d01c2177c3918dd080df006c00f96a31621019602f801f00361e9c03287d7131e3114aa985df0ae22a34567817d15a9019602f801b0f4e0edc032806f076e007c02f801b0f4e021c04587d7131e26544c68c89188a2e0466f8cc5011a3f0c06a85df1bc604742438abd07fe1d9c57d40d5855a0a42046d67903e2176c422408795fe2c2454c8ad51586177c28d979c80df0edc02f801b0f4e0494032c065091e022c3eb898f132a26346448c07188a2d1c66f8cc520c6021c7e1808d15f6291c0378ad0811b31148318c89011a177c6f18a4501ce2b7c17d804a811b035456740878fae263c62287a72cf253444224065803e017c00d87a715fe2c2454c8ad50cc2146c046405f803e006c3d3805f00ca021c3eb8995131a265c5c08b4719be320c07480f701d6204c22c811302321a545528121855a04ca08cca3d10ce2a82089ca8914722a2c3718a8e81d7567c00140e98006007c02f80870fae263466f8b4700ca006c3d388690dfe009cb1996f501d6044c2c1852101d22edcba180af13e222ea089c00300ca21a400f805f0fae263c622866700f24daa075c01f00be021c3eb898d168e5bd4b198065152a26dc54b8a5500f20f542c140878006019402f84190b321f5c4c78c4501d65c142b08855014a44d40438a9681d7000c2ed93ab121a551a043c003131e31142cc84192e0a158442a80a50e3244d4b784065803e017c00d87a70fae263c4ca898d191231145c08b4719be3314aa985db0bc6179403287e7010e03dc38d81130036007c07b87a7152a2a2451c8a8b0cc214f437180eb07fa047c87440878006167405195b30ac221ac1fe96f50e3635bc074406580361e9c00f805f0fae263c62295530bca178c6448cc5131a2d1c4ca8b811bb611342cc87e7010e03dc0328113a0c605f42798aab0d124cd207bca99155e0464062d2b11871021e00187e7089a554c2ed80a310da1584b7a83fd00ca1c6c0be933d155501960038cc5152a2a4c54493430cc22fec63782cb0c95017e032801f00361e9c08980f70fae263c4c68997188a2d1c66f8c83010e123c0909063018a116402f8a4715c20f0415680b70172184c86c8f730aba1794327405f81ee03143d396a300bd031607b858518724984062412180361f5c4c68b4719be03dc3d38a9514723a040758a8f2abe1f0c12b408781ee052c0438b108227000c00d80652d4627f401e87d7152e29240898b07131a2d1c090414b96122a645258a67055a073ca5b93072df22b920a0d67916210196003801b003e0edc29987a70fae263c4ca898d132e32246228ddb168e320c6628065029e123c045906301ee050457d8a47157e1c6c6f182ad0fe2179427784f310f61dc442f89191d8a027400c8a730da248620a0c01b00ca03dc00f814f0fae263c62283b70116418c3d3848f191233144c68cdf168e26540a0814b01aa2b7c9648abc81ab001c5c08ddb0e36378c6378bfb0bca13bc27988870d7203520a5c5850295050652281410cc20ab42c291b1148103de001859d01460bd40c582b501ee09b4013414f8f4e2bfc5848a99055a16cc0898ae480cb006c00f87d700ca263c62283b70116418c3d3848f19123314b518e39027e0d2c27986890119) (ReplayFast.packedGroup 6 0x5d6c6e887f10bb60ce457680e682332ff45bc41138cde4bf2086c01b01d203dc1c584ed007903a60838057007a007c07487db0213263c60380ff95b603fc18d8aea81d3000c00f801b01d2041c02b83b7007a1f5c4c68997168e337c64188c9153e2b245368aeb14a214841568d95017202dc00c8613190a436446f4107807a015c07b801f15b6146c2ef8b051a962b2207bc01b00d3000c29588b880ab2ad458e817d160900f602a87a708ce1e9c02a801f0fae263466f8b47131e3114644803d00d21c645bc87f10fde04ac0838a9f06922c745828adb01fe2bac8db80f6820f000c08387a700aa007c3eb898f188a01a438c87f106721fbc6448b790a6612541dd8349108e2c745648a6d051e2942083c003000e1e9c02a801f0fae263c62280690e321fbc3f8812b1912006c0ef80fb163a2c1456d80ff236e29ca07ec40b14e501a601e87a700aa007c3eb898d19be2d1c4c78c45180e322403480c7153e2c745828adb01fe2bac83191b70e36419407bc67f055a0962034c01b0f4e01543eb89951bb6263c6228c890a6601a43ac8b05163a378c38d90ad00ee2de43f884ab108d03c60548a0480ab1e9c00d80550fae263c4c68c45168e00f4078871916821fc419c80f71602000c3e785f5030e027c0a182dd0b9e06445ce40f780aa1e9c00f87d7131e006c622803d01e21c643f883af067226345a38b0100062d042fa8a53030e027c0a18b41021a018c3b1844503b609d43d886ca81e300f400d801f0ec619bc38787112132586a02ac7a7003600f407880f701fa1c645a08055022e007c3ed898f180e031c4cb8c83131a337c5a38c4519121fc454f8b0515b62b245368a5115d60d24b808d3f0032366cb3d826a81fb000c01e801f003603c43ed898f180e1d8c3d3866f0e1e1c4424c8191056a504416e808501fe140207bc003003e006c17986db05365db4a08899d004a522a078c0030ec614b40348731168202942fd92c280d3000c33780690e22064415a89b1014a2062074c0030ec603ec7ad4055a772000a01ec003095a006a00fc01b007a007c03080550f4e20c4055c7a70da619a43ba8e1127161b140cb843f15f1015601e87d9131e3114055871900a902ae001801b003e1b4c33491e48123000c15a867c803f02ac00f803d012102ae05587a7007a007c00d804f01d21f644c78c07188a031caa985df0ae22a343528ad481d3000c055801b0eea19bc00f803d00b61f9c3eb898f188a2334aa982b501aa1fc419c88d1032206e4388871709760b1206ac71926861fb438d87112b7e081c795404f8eea19bc3d38441009e08940cb86270e223a5c25d8268815700f400f87e70fae263c6448b1d0e362de454f86a515690246729813e80fb53443f7403d803623fc01e405b8dc21dd4078403d8036016c38c807d007a0184bb5403d80fa016c38c976b000600f403e801f003607d4073407d8006024402d8719003e00f43ec8ebb131e26344cb8c45168e320c3f78459025601f454f834915d62c747e18adb14a211bc2f380b9055a13bc09d90d90ae90246001805b003e006c030852d0b7e0a5433787d7056a263401e84ad168e07b410981b90342072454f8a51055a120a03ec0a10035016e58b801b0cde01f402d8003003e006c04884ec80b701f402d801f00360184055802301aa039e3eb898d19be2d1c4c78c45139e2a7c5758b05163a29442908de3091e02e41568dab0ade179486c82eb20c6188206ac0030b321104415852b0b2e280ca508e5503da12743bc8f228157000c00d82b500061b8433790cb0c02105428680490992075cb7580f080fb000c00d866f00fa024636991e480fb016c00d807d003e1f644cb8c8308b226345a389951bb6263c6228c07089a028454f8aeb160a2c747e18adb14a21c6c016906308de38a411682ad09de06942e0408b800606d41c4407d8006006c337852d1c3501a629685f713cd016e06e8002803f006c36c8513003e016c02b876b115e0244034825500fa1efc0559695212e090486883ad02be345c2d6405b803e016c38c8ebb1ca6007c00d808b0fb226345a383071601022e0018513003e022c02d85a701aa1c64035874f013e3aec06cc3391201035638c976b1682061c2fa865c818b000c334966680b7000c00d801f091a016c03540b58ae2177c956408d80061b6417c80212915022e001801f0036018415a808b011a02d422780c500460c3c10184152e420b3a062c003018a091412392bc818b000c9d5856b008902d6001801b003e022c046806104ee0ad40498023040619c43e8854f1d7a2122049c0030a261b6415a80930f76510c0628003037202d495e40c5800606042cc93ab0ad619540228167109602d619c81950fe1024e00180a30db20ad411e8d2305390236046848d00061d8c33786d90b321cc45a08e55094e1db424e9408811b000c2cc852d1caa2d04246408b80362c5c36c972680d709dc74d4055aa1e2a7a00fc01b11fe000c00d803d00261f644c78c4500aa022c38c87ef0bb65cfc00186d90cd2599c73680450312007c009806b0d42510c03182931359022e001805b837a3e4202ac003003600f400987d9131e311402a801f04ee211475d85db0672016c011808329a201aa041c6d92886434c738844f05260a640228063098a1212035c1830c4616b202fc1a706b5)))) (q (q (q (ReplayFast.packedGroup 6 0x35ea03dc5f10c3e125c2ea40718a56242202dc00314a6126c2fa85f101e2176202cc00303ae4312027c1e3000500f600188c905260a640148a2100b22da448540298c3e1f02012c68115f9007e00182f30799006e00f8231003600a43d3804f004a0d5c03d8367007a0e043ee898d13322d1c66f882f085a01c421c84630b8e35a46b981c9081e02fc02d8273050a048c378405b80061b544e081c30df20a84a804025809e19d401487a7003e08c4225801b00f60d9c156807d07021f744ca898d1332376c5a3882f004a09cc07b83d319e601c421c84630b8e0a148a781cb078e048c19e879b043e15d427c86c3144d0096001807b00fa006c02786690daa270460581c3098a4c0402d8ba70006270407d802480fb006c00f8029009e19a44ef86cf039233f43ed898d168e118cb978d2302dd01ee00d804f0052007c0558014809f00a43d3801f0462112c00d86a305560ab401e83810fae263c4ca898d133223346ed8b4719be20bc02783572362005433180710872118c2e38d730392033c05e931b067e1aa42c484270f0e461c1928ebe809f006c00f8029007a1f5c0278367131a2d1c11880710872118c2e3807b05560e043eb898d168e10e46b980af0392266441789951a02263c46682ad0f4e112c3518933002a198c067931b067e0cf42138c3926ea0f4c279819d281901ee28b801500b7127c001404f803e0aac01e83810fae2664417898d168e263c118801b00520ab43d3844b0d46013c1ab85211266005402d8273071610e42e38d731eba0a1405f80bd067e1e5c260404f803e006c01480d5009e0052038c38b002900f600f8223005308ec00fc029007a007c00d807b0f4e038c03887d9131e311405a8719012a0382038cc1d00e200a43f8807d1ca5036606c800280fb000c038807b003600f4334801f00d244d4052807c80e3038c00d807b005200f4334801f0e3201a44bc8a97155a0e3c15687d7068201c44c7898d133231144668b47105e3ffc18b8d731e4a164c90284c711424c62071c01b007a038c03dc0e700f502d605a87ee81cf00f4085801a804b000c4e08c0b10d213f42628025008a0ad4133824713c90366051890080ab000c36a81c31176029402a407d800603643f8407b8052119a02ac2b523f500a603d8055003e006c3ec898f188a00a43d3838b00fa03863d38931188a301c4bc8a9729a21fcc119834b16222b044e38ad30c9e13cc28d91eb1a5e039c08e402980f61f644c78c4500521c643f7973f162e00a438c807b00aa00f400d913501221f644c7898d180e31145a38cdf018e2c7407080e9153e2b6c5288fc315d61bac1568d9b08de04ec076c93d0c3103a6001818906ea0bd421140e1800619a436a8a00805301ec02a83b70fae263c6038c4500522b6c2ef91ed1ba208cc070801f0fae263c62290650bbe37448f68233180e146c4ba8931163a1c843278d2f09e62b2408e91eb01cf0ffc03385888053000c0738055007a006c4e087d7131a337c5a389951bb6263c6228c0700f61a8c0488b1d018e2a7c5368adb1f862bac37582ad08de04ec01440e780aa2c7439087230006007c01e801b13821f5c4c68b47132e320c4c78c45180e01ec1db8091018e2a7c5368ac915b62bac83282ad0276151c43f817901ce3fd452840e78006006c04882f52846000c042850107fa3e8204ac157000501ee00d88ff01ce1c6401e807b0036007c3ed8997190611644c68b47131e311404a8dd10fe217942f180ed1422000a014c8590051039e00d88ff003e00f400d807b0fb6263c62280e70fe202546e885e30bca176c4cb8c8308b226345a380e9210603b654f834911ba13bc5288aeb0d7235d2074c00300f60ec40428a1114da2b24528962b15d5039e00d88ff000600f400d801f00aa0ec43ed8b170006031420d82b501ce4eacaaa8d2c81cf000c20d82b507fa265462d807b01ce26c458e81a314da2b245288f930f2a3c42073c0030836504415a80a50aa601140de950305ae0f6c84a40c59f42000a04ac7a7012901a651987750e2201a429140558006006c01e801f0d9e01548a54097800e1f5c4c78c0718921e242a140558006006c01e83f128221b3c0628097008900f601e805501ab23fc00d40c1a9a23742035c00704ee2bf45698ac12e0203f201ec03d00d5016600182f502a2062c14982990d420f8403181690c4603b4485809f1f15015658b803d8006030402a801b0eea0164337801f007a10ec36384b72812127a01ec05900361f5c4c78c8901ce3114466805501d204643ba803d2aa6178c2f2898d168e26546ed866f0d46077c08287e701aa364483182ad0965041602c801b0fae263c64480e7188a233402a80e9018200f4aa985e30bca263466f8b47132a376c5449343151e2a4c8ba852108de076434840e98eea554c3378aff01aa5cb2060c05500361dd402c80e7003e1f5c4c78c452aa6176c01e88cd0cde1f9c06a80c1020a03a2060ca170b0a0de497e405580b21f5c4c78c4501ce015454f4059820e039c02b803d003e1f5c4c78995131a31144668cdf139e2a7c55a8b0515922bac70383411b22148439380590cc61004214903f0b620fea02cc5e50bc6131c02c80c081d32a2c54683f71525039e00d838b021a007c07387d7021200f2073c01b0716000c08680e90fae263c622803d163a) (ReplayFast.packedGroup 6 0x1c840378da882c3009c03d80cb0bbe178c2f285710fda26f456a8a5b0fb21c8c14289990a8e20bc43f82b6824f006c01380e70e3200c406a810501c206f40d8866d06721a7ca9a931d1b762b4a018c1050f4e00c42f88a21026a03a444e8211076500c6297861d0b22041405a85d30062195c329810f096a138409a819f008a018c07280e9041a05a412440e78b22009c03d801b024e039c0b3816103c237443eb85df0ae2263c4ca89bd15aa2b6c52d8c451bb6289c3138d8b09a641cc2e58759089a011c5bd843b08ed078605f8161003604143ec898f188a1fc419c80490231059e0738127004e01ec0b081e11ba21f5c2ef857102ce263c4ca89bd15aa2b3c3f48ad1050a32246228ddb18b62e04513867f2c822fec0f4845520e507860b080e7024e077c0c3cdd102cf177c2f185e5159e283c3f4898f1af6058e6448c45059605aa0b0c12701ce01ec34685df0a36032c07a871b0e421c8c4e187d91892263c4988066804302fc01085490ef63434a8d81632991039e00d802700f6055c6e887a7004e14bc30e801b0b2204142ed80b50062195c3298187096a138409a804500c6083419794af162e039c05941578f4e041438c84df0016085407f86730f99049e03d80270036041405188bd070e176c3008167029e06446e884df02c2055c0b286770ce61c4204cc0bf0359019e0658d37024e00dc279890f10be019c04c41d994ae296c53186e914b9001e0038a7280072b9c00141d38c66000a0e3c8550005071656680028387279400141c18626000a0dfd2bd000506f6a6180028373001c23941b592c6000a0d8d6d9000506be4fa8002835b0f3400141a990d2000a0d2c8f100050686480800280db01b4001419fac9a000a0cece0f000503ce0798002833709b40014195862a000a0c9c4510005062e1b78002831330f400141839176000a0c0c2b5000505fe72a8002813b001c04e417ba296000a07dc0fb000505e64e0800282df5714001416d8c92000a0b5c0070c7105a611e800282cf482c0014161846e000a0afd68100050576003835a82b35a3c0014157879e000a0aad2eb00050546ad98002829f5504001414b91a2000a0a3d4970005050e98280028283001c349413d800e0d7a09ad29d000504ce94f8002825b43bc00141259e2e000a090ce870005029605280028147028c001409f813e000a08cc2d70005043600381b08217001c0d6410985ba000a083c2d90005041615980028133001c04c40ff86d2000a07ec36b000503de1b0800281e30b5400140e9838a000a073c1b90005038e0de800281c3070c00140c985e6000a05fc2f9000501ee03d808f8dea006a03dc23b0006006c159807b017e1e3c065808f139e29b456487d70192071c56d80d515d60f540708b0e8193000c047807b0126032458786cf22950326001801b056601ec05f808f0fae2b2453689cf07aa2bac58b8003007e0344064800a81c3000c05183f1253a240206ec31f000503560018591014651bc2958a4d0836593a05fc00305f219b409e408f80f61e3c0658101017e023a067c177029a051c85f408f8006006c03d81012db203540678aeb161e273c53687d70ed21d640478b16819f19a406740d58a5e5caa067c0030dca39b4b33929d008a027c480407b84761e3c065801b00f6273c56d8b17038e00f203dc00300f61f5c4c78c450036028c2ce80cf0ac241647c294da819f000c15985db275621141b4920b047a540a049c0030bde14b4ad9407b8f1e032c06780bf000601ec01380cf0b4e1e3c00d80a301261f5c4c78995139e2c145368ab5161e32246228c5b170219847fe8db31bbe080426e897101aa1804aa0875f0346491206ac003014615ac2b0954107fa0c82049c003014601ec013801b05661b6406a93ab2416123413b809281ab000c05185a7056615ac497929d2a82064413740cf803600f458b40c9a53a0854bda407b8476000c03d878f0196006c159826d017f273c0e38ada80f7006c03d803d002901ee03d8003003600f413b82b304da077c3ea898f191231145bc884515a62bf4046c0070bce3aec0958a730a6a3b9420285390a6e08bc37d8b2e80f7006c03d8277011902d630e85f8811b023471c86f30042169c289848b07fa55da03dc0030de60be4010820524660114046800b01a201ec1df403d8006034410e978b0ce64a743988adc804f000c00d88250036009c05780b5007a08ea05ac00305ea0d843d38c3d074623c40c8808105be0f7404f817f022900f600180270036589c1db80cb01ba00f407a80b515b500f65828003004e02bc00d80dd2c4e2b6c3ea898f1912017c01e8ac880bf04644e4403d800e301c6449701081631141db801b062200f42f480bf04ee545402f8ee4817f001c6038c892e02102c1db801b062202fc38d8ebb1f5a017e02f8a72817f000c0038c0719125c041db801b0622299c05f8b09159a1c6475d805f1f5902fe2058c89039e19845f68bf9240210ac32640bd980e311403f40b58bbe146c00d83110faa378c08e898f13862af42038c07188a01fc39192b8815f006c04bc23f000500f66248dd10466006c18887250816025a013c0030036032411d8003003602bc064962705ea0d8409280270fb6263c603818b02a2535c1f083a112f603fc01e40af8006006c17a8361118d01f60018ebb1426)) (q (ReplayFast.packedGroup 6 0x8ec03783d312c2005413085412b76046a037c01b020a066a027c02103be009c03d80170fae266441789951702376c4c782ab070210e4225801b020a013c1e9806700de0db400a87750c4e281ca8d881080df32243308bfb175e4cf490084050b3e166c444883b23ce042a010c07b002e006c38c84df00ce008403780d3807e005c1ab852100f61f5c4c68cdf132a2e04155838108961984a768877055e03cc1e98881018f18d440d402180f6005c033801b09be1c6415580210cc201be2ad836c80431c6403d84df004e005c3eb803f00ce006c082804f07a6146c1c082ab0e3e1c744c78c070896032c90081b92b7615042ca802080cf005c11d403f802e00c63d3823a802f00fc01880270196006c0828067002e06dc07a806f1b32262455187d91ba2123c4c78995131a26642f28c451bb6337c41787f106720d4c2a384ef10fe034c56781bd018e296a069c03f004e019c00b806f1b322a8c6e885e5131203d424787d9131e31143f883530a8e21fc279888f110e13bc2638999105e263466f89951bb600c40db80cb0126031e6c58285144e134c41d83c702ee052430a856c81271f644c78c450fe20d4c4c68b47132a376c6448937165e461c35497b72581005e033803f0062009c03d801b020a028c0cd859d0fae37444c789950bb6311462d85610fe20ff419c81bf01b2068c0c88af72ce60cbc57f952514c252b40b281eb022a005c4f8406f80ce00fc0188d991595019e01f806f0062006c38c80930e421c8c063852101a619a43eb898f188a24c40728989021e025456994d100cd043e01f801b006201bc06385210e461c8456d973f00cf019c8f640e581460242069c01b00f601bc38c84df0ab65d72063c71915c6156c57540938e3200fc037807b003603d40518b1d0ab6137c3348091a5fe071c071841b029d00fe04880930f4e00c401380cb0fb2263c4ca898d1332301c6228ddb19be20bc063810f007e37443f8812b01a646dc55a89ed15d63f0c1a98d8b050a151c2778fd310fe20ec1e381772d5205347d140d382562a8c52d89e306a6169201fc10f01a600c4049802701221f644c78c07018e26644178c4500361e9c03780cb0e321c843918adb156a27b458b8a23050a00fc2128547026a0514088887f283205dc70a40d38062024c01380910fb2263c60380c7133220bc4c68cdf168e26546ed8c4519121e9c03786a3021e03940938dd10fe246dc0c78ab513da2bac7e185e906a63ae451384c71fa6034c44a4127821e02440498027154626f452d8acf0fb237444c78995188a376c3f8900513c6211a048c06f0036041405f81ad03be024c3d38031004e02440878127031e2ad457589cf1f861f546e8898f132a26342f385e91d7645d42378c891bb62d1c00384f30d221014007813a824f024c3d38ada821f1e9c0b3409180de006c08280bf035a0392037c031004e01bc0488127021e03d40b08aa3137a2b2c52d8ad10fb2263c4ca8c451bb61da4209875b1af10586087806f1b31043e087812780de006c051859d024e37442ed80d90ac2106c09a41278b3a028c048806f004e01ec00d81051ba2176c3eb8561131e26541fe8c4518b61fc419c81bf03462bdc57f8afb2a4a456c530409180de006c08281df033602440c3801b020a066c087c031024d024600d810502d201be018810f01221f644c78c071262031c0bd81b701ea058439087231892019c013807b021e02440bd8161189200c43ec898f180e031c07a81d9132a316c0658acb15a2104c037417b80620244093c0270fb2263c60380c70f4e059c55a81bb15b61ba457540f580f6032c07a4091821e0244018801b020203740cc410f81221c64018801b020a06a407081b10cda055434f808507fa54d43ea898f263a301ca7c409181ca0244018802700f6032c3eb898f132a26344cc8c8918b62e045a3882f00be039c38d87232a4a2aa456f8afb14c2104c6d481cf003a079441a88850219039e644805f188a2bfc5578a6716122b941e587270e4a08044c58661039e25c435884dd086a1d7c007825304be048c27940e580f61e9cbae40918062009c03d801b020a066c34680910f4e177c17780e50e362aa456f86e915f5039601880cb0685024603d975c8063006c2c880e70062024409380d5004e01ec0bd8dd10fae176c2ef85e30bca15c44c78995133226f456a8a5b188a376c41782851b16289c3f884f709a60d4c2778adb1076189c26683c68063006c073812701aa009c0bd8dd10fae176c4c78c450fe20ce401885df01ba2b4a018c591020a18742978031016a174c32b84bb021e067c02280e501d204220bdc1270036039c08281699d7a06f2093c01b01ce035403d80cb020a1c640938669012203d439087230fb2263c4988195012a38044e38ad329a2019c6244127824e006c07380d500f605a437f817a832b032c00d802700f6039c38c803101aa03d439081270fae263c4988c0702c231241198adb0a3625d403341698036039c06a80270e3200c4093816118920ce4082844d02d2189c71b972b03ba1f2c0ca80e3018a3bfc04f887082d3006c013807b01ce1c6401880cb01aa049c0b08c490fae265462d806f0a36263c60389750466059c390816906aa13cc41b801d161e36a45364169804e2ad20b3c07b163901be1198aa3137a2b5452d8ad106aa) (ReplayFast.packedGroup 6 0x9c02380632b460f9a023c21d0325000e00180470f4e012c02dc2770181012e02387a70096003628d85df00360c443ea8021189204744c7835506a600346038c45126247ac3f784b1006e151c4878875238a0fac138404b8006011c02b87a703be2b543468acf0fd21f642478de31af6263c2f28162808f011c71c82770006077c3eb8dd1131e32246038c450fe22bf456d812b0a6a00b4165816b1af5011e023800303be002402d87d5131e26346448c07188a2d1c66f8cc5009629445758adb0a32462c03385e7017225349248ab52eba3aec1a984f3098e221c31f800f126e10d457d40678faa263c622806680b7000c0258adb0fae263c622805b0bbe019ebae87ee80b7011c025804f8fae263c622801b020a013c3f785db0972086c33981c0809f055c00d404b80061e3c00b87d7131e32246038c45198a2b6c2ef851b23da1fbc11986b5004247ac82a8a23011212c440687b4808f000c00d83b71002012c71c827700360c443ea8ebb131e32246228cc5108a17a42f380468097006c01380090006200406483b7020a008404583050052288402d963500a500863ea898f188a177c01087ee808f05741658afc804f0e7c10d81a48043146c2ef801b06221f54624811d131e08cc00684b10179000e01387a70006077c0108e390fae37444c78c89188a00fc57e4021804e1e9c05780210006077c00480570fae26544c68dd11bb6337c2f185e5008e291457f8afb15522b7c05b917510822f24ba4404780121f5c4c78c89198a1e9c6e885e50bc6263466f8b47188a011c33085b9148e2c2455580b722ea09aa023c7a71ba200fe2f285e3008d009e00181df007e38e43eb8dd1131e322462287f10256009c57e4047859605ac340403f815e008400181df007e2bac6e887d71d7604ac4c78c89198a011c55a85210bc60d4c27984c7110e223c58e80931609011e00d852d203900fe05780210006077c00b8ab50fae37444c785e30bca32246228b0f198a1fc41a98b0515d613cc3308521110e5962010c00300420044004801b0a5637442ed86270b0a05fc37a9083065a4eb2010c52b0006011c58280031ba2176c3eb898f188a1fc40958c890a56077c01f85e3004100fe2ed801b03be041425c803f0436197c0e040479c722bf42c28dd10fae176c4c788930aad00fe62287f102563224013c681059645dc0b54021800e0ff487440038012000c39087230e3629144e18afb004e2b7c3ea8995131a26645c08b4719be20bcbad87a70a4202dc0578aa9009602e428a843500ca0abc36b863504fa43f2001c277001200843d38057149627245848aff0e4e19840088ae50faa14844c78995131a24cc6228b81168e337c5e480b700062abc1008971026e02e415782811035000e3d38ae50a42002400d810501ee03240b78125000607b45b04021804200243eb898f131a32245a38cdf198a009c0578b0f156a2bac5288dab01721484309861500ca46fc15782da804f09dc008c52b0021008613b801daeba005e01e801a801301ec00b8381004e10e400d81050012011c01f804f06ae021c4ca898d1bb6316c66f823b003a0db404c827309fe289c269802107a6220400a8753012a44d439b8fb5013e068c0a74021814606840718135083601b4678401d809e021c4c68cdf132a316c6ed801706ae00fc0238009004e01ec1c084390896032c420802104e613fc1ea8da90eb600741b3404f807e011c0048017004e01ec1c084390036041406a83d30fae26544cc8ddb18b620bc0338669013209cc27f87590476403c5bd836719e6189c07195c31022110c1c686cd1eba013c0e492e080cf006c00480170062008600b80090036041405f8021025a0052023c009002e006c38c8067010e01bc1b6866901ca011a043c01709cd01be00b806f06ae1c640108273007e0024013807b070210e422580cb132a26341ea876918b6337c1b3875d0eb636a400ec101003a0f4c41988810ab901be00b87190042002400d80d500ce00c4023c095002900c606e80148043002400b801b020a02fc07081b10352067c336869f02aa0f4c1fe95350986021461083b50a2e146c51a853e8013005c013807b070210e415587d7131e26544c689991912301c6ed8c5b19be20bc010827300de13fc513875909a600241ab823b0f4e00c4023808707a62584440804f034e1532043c07b002e0e040138439004209cc3eb8999105e0aac4c789951bb601bc27f8a2709a60a14644801b0062011c7ae83390246316c0828533037e068c57b81eb095207ca023c395072e1d4a018c017004e01ec3eb898f191226344cc882f004209cc0378381087226546ed8a2709fe1d64269800906ae2d1c5c082ab0896073c069898b194a0e5c1578086801313dc0138017087201ec1c082850556006c018823b0b22189c408838d0752546c1e381710caa034c1b6860f008e22d400487cb094213c410e97aa81a7251499e84a9009d01be00b802104e6009c03d87d7133220bc4c68b47132a2e044c782ab070210e4225801b0e32137c38e871f009e0e3411d8395072e0a1c1b68661039e01bc6d98ca506ae1d6c21a85cd131501be33085791b65013e0138017087201ec1c082850896006c1888f5d024604f2010c02700f6005c3eb898f180e0aac1c084390896006c01f8021009e0d5c069852106da))) (q (q (ReplayFast.packedGroup 6 0x1a8c033800d0faa01b455189bd147e2b544c789951d760d541a9848f188a376c62d84ef12da008452d8a271b16134c3b0802f1af10086011801a803b006c00080030026005c3d38009020a007409f83390042077c187814b020e06440e980a505820cba010c0010036000c009801715fa006c08280030002004c00b8277001200746e884330f4e178c09f812b0fae263466f8b47132a376c4c78c45191200fc3e187c515c62c445248aad1b5611bc1a991870c2a5d2a00ec00111fe000a00bc7a70cde156c3ba85bf1e3a0b042834013811e000658b80130096000400480130036041400b830f003a3aec19c896f020d005e00d8003000f1f544c78c45004e071438c87ef0bb60c1407b821d2f1638742e7889f2c69000600480130faa263c6228001004a5454422812b0042005c4c68afd04ee077c4cb8c8319be2d1c4ca8ddb19122b4c2f38535000e14e45288aeb163a2ad4921846f06a61a42012c01b0006008e33781050092075c72f40218012000c00987d5131e311400d83b710020324010808b162e006c01381c50e321fbc2ed8304802f077c00987d5131e311400b884515fa534400180130faa263c6228845000209dc644805f014202345694017802e0004009804b009d005e0ef80010006004c3ea898f19123114603801b076e200401080172a2a211409580a100d5005e00d801300060edc4008021004e071403984b880272c5c00080030d46002400d81050622044c0098023002e1f5c6e88a6d160a273c5288aeb163a263c4ca898d0bca178c2908c451bb6316c5a38cdf1d7611bc05b802502ba09ac1db8052804b08bc2a680768047004c00d81050006044c000800903be005c04b87d7131e26544c68dd1191231146ed8b4719be17942f187f1163a2ad41a98b0514a22bac290846f016e1a4200bc0012eb9004e00d85ed0005000658b80170036000c3b180010012004c18780870a92006a009d731000500061db80010026008c0108ad2804700240008013004a008c00182771d761f544c78c45108a04ac2ed8c8916f2265462d83b700360c444d98ad30bce0574115822f01063b945228a611e222af2012c00301920162009c0170003006c07b8003020a0004012801300721f544c78c45108a00a401680850212041c0c880f7020a074c21081a5288604541cf83d1089e1592014c5db003603dc082852d005a0214084855f032241640d285d1073e00a201cc0030026009413b801b01ee002406d860f00c61f5c6e894d7132e176c0b88c83210602145248a6517962b02016c0092c49009600d80f701f606ba000c01b00061d8c2a487191ba2176c00083e70081000e01687a70006006c0828039009a09dc71c813f0fae374419c898f0bbe322456980470296068c0124047808e013601c802d0f4e000c004804d00ce1f5c4c78995132e32246228ddb1702320c662806d1ba21fc42f185e50bbe15c456a8a3f159e2b4452d835317f64cf4513857b09de13cc6bc84550aea217c0b9809c80db0034346406780ce006a026c039003600b43d380030012041429987d5131e26544c68c89188a316c5a38cc500da01346e887f10bc6179419c801100f6068c0c8832f00de0e345228a6115f62b7c0e791f080df002400d831100de0d4c27988f5175e399c226898080f704140a5406f94ae2aac7fe815c809b000c004806d0faa263c6448cc5133220bc4c68cdf132a316c01c802d0f4e01340378a4514c22bec5548aff15be54948ba848f016e2f2487e974909e60734443810d22b901be001802d00da01343ea898f133220bc4c68b47132a2e0401c87a70e36039a026c01b020a0132036c01b005a019e07b83a31c39013633992fc807300b402b82770006002400d8e39020a00e41db8066805b006c0168e3904ee000c0048105009a019e57e8053861e01f2026c02d008f0edc01ccafd0fb6263c6448cc5188a38e413b801b0622374475d82cb22ee04ac0ae402d805a012c0168009008e2944001804d156a1f5c4c78995131a26646448ddb19be20bc662803915d602dc5368b05161e5d7458e82851ffa362c24780ad21fa13ba026c02d0012011c528801b00060c441db87d7131e26346448b4719be331401c8aeb163a02dc5368b0f0ed2073c23291f08073011c3eb898f191214ac2c28b05161e013458e402d8012011c528800300722bac3ea898f132a32246038c451bb63404662805315b614648c5802d156a29b45828b0f2eba2c747fe922301be289a016c04700722bac00187d5131e301c622805315b6462c28c8c89198a006c18883b714da2c14587975d1ffa00b40ae87f080a7011c3ea898f191233146228533160a2c3cbae86610fe206ac6e84039808e006c08280530016055c07f82151ba219cc2ed87cd097200e405a40538faa263c622801b020a009c25c85db0fde1c640058053042a58d433997aa808f011c00bc0170097003456d40478f1e006c00480030046011c3eb8995131a316c6808b8119be01b40258b0f061e019c2ed807b00de021e398816c80f700245368a5115d6030c564406f8b32144c2a495a32f722872025c1050a5a04e40688135009659ca036c0470036000c082852b0b0a05fc5a0857700ce176c841867301660874b2d80f10765019e001801b020a37446248719067219cc94983b3009706440a540478036) (ReplayFast.packedGroup 6 0x7eb51800a8037005400087f880332ccc82a401580020dea006c00306820e4c08183188017000403a400980021fda003c0011135000e22480018032005400080030012001c00d8105001900260048019081e000400d810500062e1c334806125fa047c1b384e901c609cc05c800b061e255c0c54019800e000400d810500062e1c3d380190a62002c00c8003000200240a1830f13965202006cb870f4e0034298401d8eea041435e88228033000400d8105000619a403092fd09d21f6c4c78c450016008c00f401381c6156c39b80132269000e00180150002000c193866b0032002400d80311c8e050c0f7815e8033006400a80038036001c3d38003003a002c00487d7131e311489d8339000204140e18085180e47ac569401d8006002c00d80010012041400e896f03850076005800700ae1f5c4cc882f131e3114000866b00061e9c00d8339026a47b43f987f109461cdc56889bd15462b542f2872309e6017401480e1025203bc34f4003800219b400d8007001600243eb898f188a1e9c00081050046070c052800307560ea4a8d93912d2a045488393ab008a140c32c40038032002c010801b000e007400080090fae263c6228023003e27f400187a7132a2ab42d18997190611640708105038602944c68cdf1bb631e41978331032e03e45718521125202dc5b089350c2645d427785751dfe011420d80c50e322104583402386721fc438c81b48043006c37a8006803f006c000810501c6052a00ec01b0002041433692fc8033002c00380010012006c0828057001e070c05280cd030644d402280e9042a007412481f900f5003e09a80fd0199002e000801b0242001c1d181a5001602040c480f70f4e41841f1812f0229002e00d8007031203dc0008009001602a40d0400b800e006c1d181a503121e9c000800b025e056c08a400b81ee04141f182990cda064408480a51e1d001e11d8b1700121f5c4cb8c830002002c4c78931188a301c00d8311001a294457580070a42003c55a85a300322b6c2ef91ed1b3247ac82a8353063a02240f34019801a2bac0048a510cd2006c0828061005a2b2453680190172035c04281c301221cdc09a400f800e0004005800914a2006c3eb8997190611644c68cdf168e263c6228311076e008458e848f001e2b6c8f68d99004a0502007c00d15d60024528801b017214848138105003e29b4030802315920e3486b91f116ea072c0078324800f0004005800d15d6002452887d7132e320c22c8999105e263466f898f188a006c003803d00662ad458e8adb1f86409c8ba8027144646dc05c84c7249203b2019c01b0cd21722016c0550e3205e2011c0f71c39001e003801a804319a410c86cf0e5a1d8c0cb81c50e1e1b2c70882e2801b006c004810502262e1c553814302be08740ed830f0326018c07b85052f1604c40d0400b962e00343eb898d19be26545c080010012006c08289cf161e294458e800b15d6333405c8517005a01942b79249016e1f1415784350c6a11843ae86ae80171f5c4c78c45180e0004004801b020a002c019802100462b6a010c00d00660004004801b00f2161401080e113fa03fc7ca84bd028d00ce0068b1d00360004005848f161e273c3eb899518b6263c6228c0706220edc0908a6d00f2073c56d89db00fd002e33581050076002c07f82152b324e1a016c10502be08742bb81d5005a048409a83b2805b19ac39b8adc8053296c0048a3f0fae26345a389951702590463086b30cca16240588514804f002400d810502e60e5c13283c3067202140e14023a3da0ce40c281c2801b003458b40218a5616140bf8070803b010c0748132802702940a7400d8002006c2ff80dc8007002452440018002005400e800d003604143ba866f0006132c1ac40038002004c1e9800d00060e04004840f0faa266441787a70556263c603873b003a006c47f843900420094644844b0622008c1ab80270e3e046a013c4390702112c263813d0aba05d4125838d1045008e3ba801b0012103c22583110c4e2dec2e58e9700c60e341a781750f8a107409e40218012103c3d380250036112c1888051072e26ec0ba82830279007600080150002004c00680030702002420783d30faa263c1b6802108721e9c1558025133220bc4c68cdf132a2e046808ddb180e3224225801d00460d5c5e480bb04ba1d7401a40258a36182a00ec0010556004c1e9800d00060e043ea898f131a337c4cc882f06da1e9c28d8661165e008421c8023132a2e046ed89311912112c00e875b0a3e2f8c26d84d5039e48043c585b4803b000400680030702004c1e987d5132a009c2b1898f004210e46ed8c890f4e0aac225801b062215742ba8025003a00cc2268034804f2e04a7682aa804b32242a5818d064621d42f082a4804719843d38009081e301c39d851b0036112c188814500a2489c68683570c4e20441c6898302ea480409e812b1019008600d83a301ee387400a401d8002004c1e9851b0012103c3ea898f180e3224155844b0a82159cadd80890f0e0dfa009c0010036000c009800d002e0052009c001002a0004155800304761e9c1b686610702002420787d7131a337c4ca8b81089600441ab8521016e2cbca7682af018d0036000823a8007000400a800100ae08ea000c0010f4e007402d80130012000c00e80010f4e)) (q (ReplayFast.packedGroup 5 0x40028645001619bc1c580f310161c040be89a5118635a43d9818125f9006671287c88023006c001800500021c6438d81790c89003e35180058006000400d86fd0042202c007876500221f2400c8009001600143d388a70bbe1fbc4d289a7123a22646ed8da9144e115482a40058006000400587a70046041400c800f0eca177c3f789a5123a001433580e120aa0ff40ac93f703de02ca011c01b0002000c00386fd00221f2400c80211016003c3b285df0fde269c6ed884106fa267c465851b06560b9441e9463001a19943174019802a006c00180010dfa00440078765000a008440587190fee19ac00c88a700161bfc14281cf0f4e1a6434b85df03460ff40f28897180e415200cc003000200143fb866b0e320044007876501c21a7ca9a800b0f4e177c38a8207263a0004001802110160cac1728341071e555c62e401180021fdc00a800100060014010801101ba2352008c00300020014335800f0eca1bb409493f70e320ff400587a70bbe0062007c0010fee005400180010042003c46a80dd0009003e000801500220014335802101c206a4380977f0f9203ac3d980230656041400781c3023202940c180cd226a01140fc81b28047001c00d800100061bf4010880b0e2626946c840118002000c00a80050cd6008438c801111aa009407286ff061e0672008c001000e006c00187210e461c64002866b0042202c37e80e1035204a434f87010f9206041fe800b0f4e4bf43d98521017210c43898d572072238c49587950f2213e46808b81137643f422e86b303a200aa002c0070002000c00d86fd0c8a01d438d86610f4e00443b285df15ae4acc3f782af080a10344d289a7133e00144ae8ddb0af623a44878bfb0b56124c00185df0a36054ca09401180021fdc001801b0002009c08286fd0c8a198438d80750042202c00887b30046229c1428959039e1d6401680290346052c09a80ff01fa18040f681510f920ef438040298006006c38d868119420792011c0010036000c00380750f4e00443d985210dfa1914330871b0042202c0ef80f30e0202e401187c908621c4ca88912b11c6269440d82e126ee08044a78889126d008e00080270dfa19143308075004200a402480b3039200b43ac877b0d5e546c4ad8c45004500b600a87cb0f4e3c742a483ab0b7e045428340298b3203cc082817f03da085407f8e83066a0cbcb4a969d20ee546a013c0010006006c00380750f4e191438d802110161bf419582e502fa0d04a31809b134a269c615895d1bb62fec2c74025800210642cc87190fee071c4ff817f03d9008e000801b0006191438d87f106723872010c0010fee) (q (ReplayFast.packedGroup 3 0xcac00587a701561f2400b801f10160b9497788e311c2239446188cd1bb600345138d8b09f2216200bc005002a002c055866f0e3201a404a4015800a0054008866f0016005c00c951b00424c6c23a843f08750086001801b000a000400a864500160e2c4058011114e00641c68017120e0ce41d587750f4e19bc0cb87112ce616fc08a4019800a002c00b81050f51005e00280030002006c195800b0c8a0044453838b2bfa202a008c00500161dd40538015000a002c00b800300360004322800b0f4e004419580210eca146c2ef87ef134a230c00c80050002002c3ba866f0dc21b1c0e4801f1ca2202a010c01b0006) (ReplayFast.packedGroup 2 0x900060014000801b000e003c00888a7002a003400587a70eea004c3b285df012a1c6489a87ef022e26944d3899f135622646ed88e9105e007c405801d050a0e341d4951b07560f1c13f84cb27e61f245138d8b09f600dc277897310f61d8401780ce801b00140008003001e006c00a8011114e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h44 h52 h53 h58 h59 h61 h63 h64 h81 h91 h112 h122 h123 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3208 u125 125) u128 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1001,Z3987,Z1001,Z1001⟩,Z1696,(R u112 Z2366 112)⟩,⟨⟨(R u1 Z386 1),Z3473,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1176,Z4059,Z1176,Z1176⟩,Z1846,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z593,Z3652,Z593,Z593⟩,⟨Z1419,Z4150,Z1419,Z1419⟩,Z2038,Z2699⟩,⟨⟨(R u112 Z772 112),Z3835,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1528,(R Z2221 u123 123),Z2850⟩⟩,⟨⟨⟨Z187,Z3325,Z187,Z187⟩,⟨Z1057,(R Z4005 u53 53),Z1057,Z1057⟩,(R (R Z1743 u66 66) u97 97),(R u112 Z2411 112)⟩,⟨⟨Z460,Z3517,Z460,Z460⟩,⟨Z1213,Z4090,Z1213,Z1213⟩,(R (R Z1903 u69 69) u97 97),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3713,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1456,(R Z4166 u63 63),Z1456,Z1456⟩,(R u57 Z2076 57),Z2767⟩,⟨⟨(R u81 Z840 81),Z3874,(R u81 Z840 81),(R u81 Z840 81)⟩,Z1563,Z2264,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3375,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1099 70),Z4022,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1780,(R u112 Z2463 112)⟩,⟨⟨Z496,Z3574,Z496,Z496⟩,⟨Z1286,(R Z4108 u53 53),Z1286,Z1286⟩,(R u70 Z1947 70),Z2632⟩,⟨⟨(R u70 Z679 70),Z3753,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1485,(R Z2142 u58 58),Z2791⟩,⟨⟨Z884,Z3921,Z884,Z884⟩,(R (R Z1609 u28 28) u64 64),Z2306,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3417,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1139 71),Z4041,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2490 57)⟩,⟨⟨Z559,Z3615,Z559,Z559⟩,⟨(R u27 Z1333 27),Z4126,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u71 Z1988 71),Z2683⟩,⟨⟨(R u71 Z721 71),Z3791,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1508,(R Z2169 u122 122),(R (R Z2832 u53 53) u63 63)⟩,⟨⟨Z952,Z3957,Z952,Z952⟩,(R Z1636 u128 128),Z2336,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R (R Z1027 u5 5) u17 17) u53 53),Z3991,(R (R (R Z1027 u5 5) u17 17) u53 53),(R (R (R Z1027 u5 5) u17 17) u53 53)⟩,Z1705,(R u112 Z2371 112)⟩,⟨⟨Z425,Z3495,Z425,Z425⟩,⟨Z1187,Z4077,Z1187,Z1187⟩,Z1850,Z2570⟩,⟨⟨(R Z602 u5 5),Z3658,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1423 u91 91),Z4154,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2043,Z2736⟩,⟨⟨(R u112 Z781 112),Z3841,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1532,Z2252,Z2856⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3333,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1069 6),Z4009,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1748,(R u112 Z2415 112)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3524,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨(R u57 Z1223 57),Z4095,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1918 6),Z2610⟩,⟨⟨(R u6 Z651 6),Z3719,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1465,(R u57 Z2083 57),(R Z2776 u53 53)⟩,⟨⟨Z860,Z3878,Z860,Z860⟩,Z1575,(R u112 Z2268 112),Z2891⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3382,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1105,(R Z4027 u53 53),Z1105,Z1105⟩,(R (R Z1796 u67 67) u97 97),(R u112 Z2470 112)⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),Z3579,(R (R (R Z526 u67 67) u73 73) u91 91),(R (R (R Z526 u67 67) u73 73) u91 91)⟩,⟨(R Z1294 u58 58),(R Z4112 u63 63),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1952,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z691 7),Z3763,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1490,Z2147,Z2796⟩,⟨⟨Z898,Z3931,Z898,Z898⟩,(R (R Z1613 u28 28) u64 64),Z2313,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3434,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1148 71),Z4045,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1829,(R u121 Z2516 121)⟩,⟨⟨Z569,Z3620,Z569,Z569⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z4130,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,(R u71 Z1997 71),Z2687⟩,⟨⟨(R u71 Z729 71),Z3817,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,Z2188,Z2836⟩,⟨⟨(R (R Z976 u28 28) u52 52),Z3967,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R u1 Z1644 1),Z2348,(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u81 Z1035 81),Z3995,(R u81 Z1035 81),(R u81 Z1035 81)⟩,Z1716,Z2382⟩,⟨⟨Z433,Z3505,Z433,Z433⟩,⟨Z1196,Z4081,Z1196,Z1196⟩,Z1863,Z2580⟩,⟨⟨Z622,Z3689,Z622,Z622⟩,⟨Z1428,(R Z4158 u53 53),Z1428,Z1428⟩,(R u112 Z2051 112),(R Z2748 u125 125)⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z3860,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,Z1536,(R u112 Z2256 112),Z2862⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3341,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1076 6),(R Z4013 u63 63),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1754,Z2420⟩,⟨⟨(R u27 Z477 27),Z3550,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u57 Z1235 57),Z4099,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1924 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3733,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1477 u125 125),(R (R Z2112 u73 73) u97 97),Z2782⟩,⟨⟨(R Z870 u17 17),Z3903,(R Z870 u17 17),(R Z870 u17 17)⟩,(R Z1583 u91 91),Z2278,Z2898⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3388,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1118 7),(R Z4031 u63 63),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1803,(R u112 Z2479 112)⟩,⟨⟨Z532,Z3596,Z532,Z532⟩,⟨Z1306,Z4117,Z1306,Z1306⟩,(R u7 Z1967 7),Z2675⟩,⟨⟨(R u7 Z700 7),Z3776,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1494,Z2154,Z2802⟩,⟨⟨(R u27 Z916 27),Z3939,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1618,(R Z2323 u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3443,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1155 71),Z4050,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1833,(R u121 (R u81 Z2529 81) 121)⟩,⟨⟨Z576,Z3632,Z576,Z576⟩,⟨(R (R u27 Z1348 27) u59 59),(R Z4135 u53 53),(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u71 Z2003 71),Z2691⟩,⟨⟨Z739,Z3824,Z739,Z739⟩,Z1517,(R (R Z2195 u44 44) u59 59),Z2840⟩,⟨⟨Z988,Z3975,Z988,Z988⟩,(R u1 Z1653 1),(R u112 Z2357 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3320,Z161,Z161⟩,⟨(R u81 Z1043 81),Z4001,(R u81 Z1043 81),(R u81 Z1043 81)⟩,Z1733,(R (R Z2406 u48 48) u63 63)⟩,⟨⟨Z442,Z3510,Z442,Z442⟩,⟨Z1204,Z4086,Z1204,Z1204⟩,Z1886,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3707,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1451 u61 61),Z4162,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2067 57),Z2753⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z3864,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,(R u27 Z1545 27),(R u112 Z2260 112),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3357,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1091 70),Z4018,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1768,Z2425⟩,⟨⟨(R u27 Z484 27),Z3568,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1269,Z4103,Z1269,Z1269⟩,(R u70 Z1940 70),Z2623⟩,⟨⟨(R u70 Z673 70),Z3746,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2135,Z2786⟩,⟨⟨(R u81 Z876 81),Z3913,(R u81 Z876 81),(R u81 Z876 81)⟩,Z1589,(R Z2300 u61 61),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3410,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1126 7),Z4036,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1821 u44 44),(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3608,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R Z1318 u122 122),Z4121,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1974 7),Z2679⟩,⟨⟨(R u7 Z706 7),Z3784,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1500,Z2165,Z2806⟩,⟨⟨Z931,Z3947,Z931,Z931⟩,Z1625,(R Z2328 u125 125),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3469,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1168,Z4054,Z1168,Z1168⟩,Z1839,Z2548⟩,⟨⟨Z580,Z3642,Z580,Z580⟩,⟨Z1415,(R Z4139 u63 63),Z1415,Z1415⟩,Z2017,Z2695⟩,⟨⟨(R Z763 u48 48),Z3828,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1522,(R Z2217 u123 123),Z2845⟩,⟨⟨Z995,Z3981,Z995,Z995⟩,(R u1 Z1659 1),Z2361,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3209 u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1002,Z3988,Z1002,Z1002⟩,Z1699,(R u112 Z2367 112)⟩,⟨⟨Z391,Z3488,Z391,Z391⟩,⟨Z1178,Z4060,Z1178,Z1178⟩,Z1847,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z596,Z3653,Z596,Z596⟩,⟨Z1420,Z4151,Z1420,Z1420⟩,(R u112 Z2039 112),Z2729⟩,⟨⟨(R u112 Z775 112),Z3837,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1529,(R Z2222 u123 123),Z2853⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3327,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u6 Z1060 6),(R Z4006 u53 53),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1744 u66 66) u97 97),(R u112 Z2412 112)⟩,⟨⟨Z463,Z3519,Z463,Z463⟩,⟨Z1214,Z4091,Z1214,Z1214⟩,Z1905,Z2594⟩,⟨⟨(R u6 Z647 6),Z3715,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1457,(R Z4167 u63 63),Z1457,Z1457⟩,(R u57 Z2078 57),Z2768⟩,⟨⟨Z845,Z3875,Z845,Z845⟩,Z1564,Z2265,Z2886⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3376,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1100 70),Z4023,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,(R u112 Z2465 112)⟩,⟨⟨Z507,Z3575,Z507,Z507⟩,⟨(R (R Z1291 u28 28) u58 58),Z4109,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u70 Z1949 70),Z2639⟩,⟨⟨Z682,Z3754,Z682,Z682⟩,Z1486,(R (R Z2143 u44 44) u58 58),Z2792⟩,⟨⟨Z886,Z3925,Z886,Z886⟩,(R (R Z1610 u28 28) u64 64),Z2307,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3422,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u71 Z1142 71),Z4042,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1826,(R u57 Z2496 57)⟩,⟨⟨Z564,Z3616,Z564,Z564⟩,⟨(R u27 Z1336 27),(R Z4127 u53 53),(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u71 Z1991 71),Z2684⟩,⟨⟨(R u71 Z723 71),Z3792,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1509,Z2170,Z2833⟩,⟨⟨Z954,Z3959,Z954,Z954⟩,(R Z1637 u128 128),Z2337,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u81 Z1031 81),Z3992,(R u81 Z1031 81),(R u81 Z1031 81)⟩,Z1707,Z2372⟩,⟨⟨Z427,Z3498,Z427,Z427⟩,⟨Z1190,Z4078,Z1190,Z1190⟩,Z1851,Z2571⟩,⟨⟨Z609,Z3660,Z609,Z609⟩,⟨(R Z1424 u91 91),Z4155,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u112 Z2045 112),Z2738⟩,⟨⟨(R u112 Z784 112),Z3854,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1533,Z2253,Z2857⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3335,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1071 6),Z4010,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1749,(R u112 Z2416 112)⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3545,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,⟨(R u57 Z1226 57),Z4096,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1920 6),Z2613⟩,⟨⟨(R u6 Z653 6),Z3721,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1466,(R u121 Z2093 121),(R Z2778 u53 53)⟩,⟨⟨Z863,Z3879,Z863,Z863⟩,Z1576,Z2269,Z2892⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3384,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1110,Z4028,Z1110,Z1110⟩,(R (R Z1798 u67 67) u97 97),(R u112 Z2472 112)⟩,⟨⟨Z527,Z3589,Z527,Z527⟩,⟨(R (R Z1295 u28 28) u58 58),Z4113,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z1958,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z694 7),Z3769,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1491,Z2148,Z2797⟩,⟨⟨(R u27 Z903 27),Z3933,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1614,Z2315,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3437,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1150 71),Z4046,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1830,(R u121 Z2519 121)⟩,⟨⟨Z570,Z3621,Z570,Z570⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z4131 u63 63),(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,(R u71 Z1999 71),Z2688⟩,⟨⟨(R u71 Z730 71),Z3818,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1513,(R (R Z2191 u44 44) u59 59),Z2837⟩,⟨⟨(R (R Z977 u28 28) u52 52),(R Z3969 u53 53),(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u1 Z1647 1),(R Z2351 u48 48),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3317,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u81 Z1037 81),Z3996,(R u81 Z1037 81),(R u81 Z1037 81)⟩,Z1718,Z2393⟩,⟨⟨Z434,Z3506,Z434,Z434⟩,⟨Z1198,Z4083,Z1198,Z1198⟩,(R (R Z1875 u5 5) u53 53),Z2583⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3690,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,⟨Z1431,(R Z4159 u53 53),Z1431,Z1431⟩,(R u112 Z2054 112),(R Z2750 u125 125)⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z3861,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,Z1537,Z2257,Z2863⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3351,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1077 6),(R Z4014 u63 63),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1757,Z2421⟩,⟨⟨Z478,Z3563,Z478,Z478⟩,⟨(R u121 Z1249 121),Z4100,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1925 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3735,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),Z2117,Z2783⟩,⟨⟨(R u81 Z872 81),Z3905,(R u81 Z872 81),(R u81 Z872 81)⟩,(R Z1585 u91 91),Z2283,Z2901⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3390,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1120 7),Z4032,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1806,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z538,Z3598,Z538,Z538⟩,⟨Z1307,(R Z4118 u53 53),Z1307,Z1307⟩,(R u7 Z1968 7),Z2676⟩,⟨⟨(R u7 Z701 7),Z3778,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1496,Z2158,Z2803⟩,⟨⟨(R Z921 u17 17),Z3940,(R Z921 u17 17),(R Z921 u17 17)⟩,Z1619,(R Z2325 u125 125),Z3052⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3445,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1156 71),Z4051,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1834,(R u121 (R u81 Z2532 81) 121)⟩,⟨⟨Z577,Z3633,Z577,Z577⟩,⟨Z1412,Z4136,Z1412,Z1412⟩,(R u71 Z2004 71),Z2692⟩,⟨⟨Z745,Z3825,Z745,Z745⟩,Z1518,(R Z2196 u59 59),Z2841⟩,⟨⟨Z991,(R Z3977 u63 63),Z991,Z991⟩,(R u1 Z1655 1),(R u112 Z2358 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z162,Z3321,Z162,Z162⟩,⟨Z1045,Z4002,Z1045,Z1045⟩,Z1736,(R (R Z2407 u48 48) u63 63)⟩,⟨⟨Z443,Z3512,Z443,Z443⟩,⟨Z1207,Z4087,Z1207,Z1207⟩,Z1892,Z2590⟩,⟨⟨(R u6 Z638 6),Z3708,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1453 u61 61),Z4163,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2070 57),Z2764⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z3866,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,(R u27 Z1546 27),(R u112 Z2261 112),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3359,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1093 70),Z4019,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1769,Z2427⟩,⟨⟨(R u27 Z486 27),Z3569,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1274,Z4104,Z1274,Z1274⟩,(R u70 Z1941 70),Z2626⟩,⟨⟨(R u70 Z674 70),Z3749,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1482,(R (R Z2138 u44 44) u58 58),Z2787⟩,⟨⟨(R u81 Z878 81),Z3915,(R u81 Z878 81),(R u81 Z878 81)⟩,Z1590,(R Z2301 u61 61),Z2908⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3412,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1127 7),Z4037,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1822 u52 52),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3610,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R Z1319 u122 122),(R Z4122 u63 63),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1976 7),Z2680⟩,⟨⟨(R u71 Z714 71),Z3786,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1502,(R Z2166 u122 122),Z2812⟩,⟨⟨(R u81 Z937 81),Z3951,(R u81 Z937 81),(R u81 Z937 81)⟩,Z1630,Z2329,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3470,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1170,Z4056,Z1170,Z1170⟩,Z1841,Z2551⟩,⟨⟨Z586,Z3644,Z586,Z586⟩,⟨Z1416,Z4147,Z1416,Z1416⟩,Z2023,Z2696⟩,⟨⟨Z768,Z3829,Z768,Z768⟩,Z1523,Z2218,Z2846⟩,⟨⟨Z998,Z3982,Z998,Z998⟩,Z1661,Z2362,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R (R Z3210 u122 122) u128 128),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z1003,Z3989,Z1003,Z1003⟩,Z1701,(R u112 Z2368 112)⟩,⟨⟨Z421,Z3489,Z421,Z421⟩,⟨Z1181,Z4061,Z1181,Z1181⟩,Z1848,(R Z2566 u58 58)⟩,⟨⟨Z599,Z3654,Z599,Z599⟩,⟨Z1421,(R Z4152 u63 63),Z1421,Z1421⟩,Z2040,Z2730⟩,⟨⟨Z777,Z3839,Z777,Z777⟩,Z1530,(R u112 Z2250 112),Z2854⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3328,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u6 Z1063 6),Z4007,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1745 u66 66),(R u112 Z2413 112)⟩,⟨⟨Z466,Z3521,Z466,Z466⟩,⟨Z1216,Z4092,Z1216,Z1216⟩,(R u6 Z1912 6),Z2606⟩,⟨⟨(R u6 Z648 6),Z3716,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1460,(R u57 Z2080 57),Z2770⟩,⟨⟨Z856,Z3876,Z856,Z856⟩,Z1569,(R u112 Z2266 112),Z2888⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3378,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R u70 Z1102 70),Z4025,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1794 u67 67) u97 97),(R u112 Z2466 112)⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),Z3577,(R (R (R Z521 u67 67) u73 73) u91 91),(R (R (R Z521 u67 67) u73 73) u91 91)⟩,⟨(R (R Z1292 u28 28) u58 58),Z4110,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u70 Z1950 70),(R Z2641 u123 123)⟩,⟨⟨Z686,Z3756,Z686,Z686⟩,Z1487,Z2144,Z2793⟩,⟨⟨Z889,Z3927,Z889,Z889⟩,(R Z1611 u64 64),Z2309,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z315,Z3432,Z315,Z315⟩,⟨(R u71 Z1144 71),(R Z4043 u53 53),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1827,(R u57 Z2502 57)⟩,⟨⟨Z565,Z3617,Z565,Z565⟩,⟨(R u27 Z1339 27),Z4128,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u71 Z1993 71),Z2685⟩,⟨⟨(R u71 Z726 71),Z3810,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1510,Z2181,Z2834⟩,⟨⟨(R (R Z973 u28 28) u52 52),Z3961,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R Z1638 u128 128),Z2339,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1032,Z3993,Z1032,Z1032⟩,Z1710,Z2374⟩,⟨⟨Z428,Z3500,Z428,Z428⟩,⟨Z1191,Z4079,Z1191,Z1191⟩,Z1852,Z2573⟩,⟨⟨Z610,Z3661,Z610,Z610⟩,⟨(R Z1425 u91 91),Z4156,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u112 Z2048 112),Z2742⟩,⟨⟨Z786,Z3858,Z786,Z786⟩,Z1534,(R u112 Z2254 112),Z2858⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3337,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1073 6),Z4011,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1751,(R u112 Z2418 112)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3546,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4097 u53 53),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u6 Z1921 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z656,Z3722,Z656,Z656⟩,Z1468,(R u121 Z2096 121),Z2780⟩,⟨⟨(R Z866 u17 17),Z3881,(R Z866 u17 17),(R Z866 u17 17)⟩,(R Z1581 u91 91),Z2273,Z2895⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3385,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u7 Z1113 7),Z4029,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1799,(R u112 Z2474 112)⟩,⟨⟨Z528,Z3591,Z528,Z528⟩,⟨Z1298,Z4114,Z1298,Z1298⟩,(R u7 Z1962 7),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z695 7),Z3773,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1492,Z2150,Z2800⟩,⟨⟨Z905,Z3935,Z905,Z905⟩,Z1615,Z2317,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3439,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1152 71),(R Z4047 u63 63),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1831,(R u121 (R u81 Z2523 81) 121)⟩,⟨⟨Z574,Z3627,Z574,Z574⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),Z4133,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,(R u71 Z2000 71),Z2689⟩,⟨⟨(R u71 Z732 71),Z3820,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1514,(R (R Z2193 u44 44) u59 59),Z2838⟩,⟨⟨Z982,Z3971,Z982,Z982⟩,(R u1 Z1649 1),(R Z2353 u48 48),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3318,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1039,Z3997,Z1039,Z1039⟩,Z1730,Z2395⟩,⟨⟨Z437,Z3508,Z437,Z437⟩,⟨Z1200,Z4084,Z1200,Z1200⟩,(R (R Z1876 u5 5) u53 53),Z2586⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3691,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,⟨Z1449,(R Z4160 u53 53),Z1449,Z1449⟩,Z2060,(R Z2751 u125 125)⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z3862,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,(R u27 Z1539 27),Z2258,Z2875⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3352,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1086 70),Z4015,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1760,Z2422⟩,⟨⟨(R u27 Z480 27),Z3564,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u121 (R u81 Z1251 81) 121),(R Z4101 u63 63),(R u121 (R u81 Z1251 81) 121),(R u121 (R u81 Z1251 81) 121)⟩,(R u70 Z1935 70),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3737,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1479 u125 125),Z2122,Z2784⟩,⟨⟨(R u81 Z873 81),Z3907,(R u81 Z873 81),(R u81 Z873 81)⟩,(R Z1586 u91 91),(R Z2297 u61 61),Z2904⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3403,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1122 7),Z4034,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1812,(R u112 Z2483 112)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3602,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨Z1312,Z4119,Z1312,Z1312⟩,(R u7 Z1971 7),Z2677⟩,⟨⟨(R u7 Z703 7),Z3780,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1497,Z2161,Z2804⟩,⟨⟨(R u81 Z925 81),Z3943,(R u81 Z925 81),(R u81 Z925 81)⟩,Z1621,(R Z2326 u125 125),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3446,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1158,Z4052,Z1158,Z1158⟩,Z1836,Z2541⟩,⟨⟨Z578,Z3635,Z578,Z578⟩,⟨Z1413,Z4137,Z1413,Z1413⟩,Z2005,Z2693⟩,⟨⟨Z751,Z3826,Z751,Z751⟩,Z1519,Z2198,Z2843⟩,⟨⟨Z992,Z3979,Z992,Z992⟩,(R u1 Z1656 1),(R u112 Z2359 112),(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨Z163,Z3323,Z163,Z163⟩,⟨(R u81 Z1048 81),Z4003,(R u81 Z1048 81),(R u81 Z1048 81)⟩,(R (R Z1741 u66 66) u97 97),(R u112 Z2409 112)⟩,⟨⟨Z446,Z3514,Z446,Z446⟩,⟨Z1210,Z4088,Z1210,Z1210⟩,(R (R Z1900 u69 69) u97 97),(R Z2591 u122 122)⟩,⟨⟨(R u6 Z641 6),Z3710,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1454 u61 61),(R Z4164 u63 63),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2072 57),Z2765⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z3868,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,(R Z1558 u63 63),(R u112 Z2262 112),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3372,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1095 70),Z4020,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1777,Z2434⟩,⟨⟨(R u27 Z490 27),Z3570,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1275,Z4106,Z1275,Z1275⟩,(R u70 Z1944 70),Z2627⟩,⟨⟨(R u70 Z676 70),Z3750,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1483,(R (R Z2140 u44 44) u58 58),Z2788⟩,⟨⟨(R u81 Z880 81),Z3917,(R u81 Z880 81),(R u81 Z880 81)⟩,Z1595,(R Z2302 u61 61),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3413,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1129 7),Z4038,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1823 u44 44) u52 52),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z554,Z3613,Z554,Z554⟩,⟨(R Z1320 u122 122),Z4123,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1977 7),Z2681⟩,⟨⟨(R u71 Z717 71),Z3787,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1505,(R Z2167 u122 122),Z2813⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3953,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1634,Z2334,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3471,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1172,Z4057,Z1172,Z1172⟩,Z1842,Z2560⟩,⟨⟨Z590,Z3645,Z590,Z590⟩,⟨Z1417,(R Z4148 u53 53),Z1417,Z1417⟩,(R Z2033 u48 48),Z2697⟩,⟨⟨(R u112 Z769 112),Z3830,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1525,(R Z2219 u123 123),Z2847⟩,⟨⟨Z999,Z3983,Z999,Z999⟩,Z1693,Z2363,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3257,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1004,Z3990,Z1004,Z1004⟩,Z1704,(R u112 Z2369 112)⟩,⟨⟨Z424,Z3491,Z424,Z424⟩,⟨Z1184,(R Z4062 u63 63),Z1184,Z1184⟩,Z1849,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3656,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1422 u91 91),(R Z4153 u53 53),(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u112 Z2042 112),Z2732⟩,⟨⟨(R u112 Z778 112),Z3840,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1531,Z2251,Z2855⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3331,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u6 Z1067 6),Z4008,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1746,(R u112 Z2414 112)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3522,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4093,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1915 6),Z2607⟩,⟨⟨(R u6 Z650 6),Z3718,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,(R u57 Z2081 57),Z2771⟩,⟨⟨Z858,Z3877,Z858,Z858⟩,Z1570,(R u112 Z2267 112),Z2889⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3380,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1103 70),Z4026,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1795 u67 67) u97 97),(R u112 Z2468 112)⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),Z3578,(R (R (R Z524 u67 67) u73 73) u91 91),(R (R (R Z524 u67 67) u73 73) u91 91)⟩,⟨(R (R Z1293 u28 28) u58 58),Z4111,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u70 Z1951 70),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z688 7),Z3757,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1488,Z2145,Z2794⟩,⟨⟨(R Z897 u66 66),(R Z3929 u53 53),(R Z897 u66 66),(R Z897 u66 66)⟩,(R (R Z1612 u28 28) u64 64),Z2311,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3433,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1146 71),Z4044,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1828,(R (R Z2511 u17 17) u53 53)⟩,⟨⟨Z566,Z3619,Z566,Z566⟩,⟨(R (R u27 Z1343 27) u28 28),Z4129,(R (R u27 Z1343 27) u28 28),(R (R u27 Z1343 27) u28 28)⟩,(R u71 Z1994 71),Z2686⟩,⟨⟨(R u71 Z727 71),Z3816,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1511,Z2185,Z2835⟩,⟨⟨(R (R Z975 u28 28) u52 52),Z3965,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R Z1639 u128 128),Z2346,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3261 u125 125) u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1034,Z3994,Z1034,Z1034⟩,Z1715,Z2380⟩,⟨⟨Z431,Z3501,Z431,Z431⟩,⟨Z1194,Z4080,Z1194,Z1194⟩,Z1854,Z2579⟩,⟨⟨Z616,Z3670,Z616,Z616⟩,⟨(R Z1426 u91 91),(R Z4157 u63 63),(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2049,(R Z2747 u125 125)⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z3859,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,(R u27 Z1535 27),(R u112 Z2255 112),Z2859⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3339,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1074 6),Z4012,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1752,Z2419⟩,⟨⟨Z474,Z3547,Z474,Z474⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4098,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u6 Z1923 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3724,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1476 u125 125),(R u121 Z2102 121),Z2781⟩,⟨⟨(R Z868 u17 17),Z3900,(R Z868 u17 17),(R Z868 u17 17)⟩,(R Z1582 u91 91),Z2276,Z2897⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3386,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1116 7),Z4030,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1800,(R u112 Z2476 112)⟩,⟨⟨Z529,Z3593,Z529,Z529⟩,⟨Z1301,Z4116,Z1301,Z1301⟩,(R u7 Z1965 7),Z2674⟩,⟨⟨(R u7 Z697 7),Z3775,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1493,Z2152,Z2801⟩,⟨⟨(R u27 Z907 27),(R Z3937 u63 63),(R u27 Z907 27),(R u27 Z907 27)⟩,Z1616,Z2320,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3441,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1153 71),Z4049,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1832,(R u121 Z2525 121)⟩,⟨⟨Z575,Z3629,Z575,Z575⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4134,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,(R u71 Z2002 71),Z2690⟩,⟨⟨Z735,Z3823,Z735,Z735⟩,Z1516,(R (R Z2194 u44 44) u59 59),Z2839⟩,⟨⟨Z986,Z3973,Z986,Z986⟩,(R u1 Z1650 1),(R u112 Z2356 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3319,Z141,Z141⟩,⟨(R u81 Z1041 81),Z3998,(R u81 Z1041 81),(R u81 Z1041 81)⟩,Z1731,(R Z2404 u48 48)⟩,⟨⟨Z440,Z3509,Z440,Z440⟩,⟨Z1202,(R Z4085 u53 53),Z1202,Z1202⟩,Z1880,(R Z2588 u122 122)⟩,⟨⟨Z633,Z3696,Z633,Z633⟩,⟨(R Z1450 u61 61),(R (R Z4161 u53 53) u63 63),(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2064,(R Z2752 u125 125)⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z3863,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,(R u27 Z1540 27),Z2259,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3353,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1089 70),Z4016,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1763,Z2424⟩,⟨⟨Z481,Z3566,Z481,Z481⟩,⟨(R u121 (R u81 Z1260 81) 121),Z4102,(R u121 (R u81 Z1260 81) 121),(R u121 (R u81 Z1260 81) 121)⟩,(R u70 Z1938 70),Z2621⟩,⟨⟨(R u70 Z670 70),Z3739,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1480 u125 125),Z2124,Z2785⟩,⟨⟨(R u81 Z875 81),Z3911,(R u81 Z875 81),(R u81 Z875 81)⟩,Z1587,(R Z2299 u61 61),(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3408,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1124 7),Z4035,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1820 u44 44) u52 52),(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3606,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R Z1317 u122 122),Z4120,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1973 7),Z2678⟩,⟨⟨(R u7 Z704 7),Z3783,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1499,(R Z2164 u122 122),Z2805⟩,⟨⟨(R u81 Z928 81),Z3945,(R u81 Z928 81),(R u81 Z928 81)⟩,Z1624,(R Z2327 u125 125),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3458,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1163,Z4053,Z1163,Z1163⟩,Z1837,Z2547⟩,⟨⟨Z579,Z3641,Z579,Z579⟩,⟨Z1414,Z4138,Z1414,Z1414⟩,Z2011,Z2694⟩,⟨⟨(R Z761 u48 48),Z3827,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1520,Z2207,Z2844⟩,⟨⟨Z994,Z3980,Z994,Z994⟩,(R u1 Z1658 1),Z2360,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z164,Z3324,Z164,Z164⟩,⟨(R Z1054 u69 69),Z4004,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1742 u66 66) u97 97),(R u112 Z2410 112)⟩,⟨⟨Z459,Z3515,Z459,Z459⟩,⟨Z1212,(R Z4089 u63 63),Z1212,Z1212⟩,(R (R Z1901 u69 69) u97 97),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3712,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1455,Z4165,Z1455,Z1455⟩,(R u57 Z2074 57),Z2766⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z3873,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,Z1562,Z2263,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3373,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1097 70),Z4021,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1778,(R u112 Z2462 112)⟩,⟨⟨(R u27 Z493 27),Z3572,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1277,Z4107,Z1277,Z1277⟩,(R u70 Z1946 70),Z2630⟩,⟨⟨(R u70 Z677 70),Z3752,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1484,(R (R Z2141 u44 44) u58 58),Z2790⟩,⟨⟨Z882,Z3919,Z882,Z882⟩,(R Z1608 u28 28),Z2304,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3415,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1130 7),Z4039,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1824 u44 44) u52 52),Z2488⟩,⟨⟨Z556,Z3614,Z556,Z556⟩,⟨(R Z1321 u122 122),Z4125,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1978 7),Z2682⟩,⟨⟨(R u71 Z720 71),Z3789,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1506,(R Z2168 u122 122),(R (R Z2830 u53 53) u63 63)⟩,⟨⟨Z951,Z3955,Z951,Z951⟩,(R Z1635 u128 128),Z2335,Z3098⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3472,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1174,(R Z4058 u53 53),Z1174,Z1174⟩,Z1844,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z592,Z3651,Z592,Z592⟩,⟨Z1418,Z4149,Z1418,Z1418⟩,(R Z2035 u48 48),Z2698⟩,⟨⟨Z771,Z3833,Z771,Z771⟩,Z1526,(R Z2220 u123 123),Z2849⟩,⟨⟨Z1000,Z3984,Z1000,Z1000⟩,Z1695,Z2365,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
