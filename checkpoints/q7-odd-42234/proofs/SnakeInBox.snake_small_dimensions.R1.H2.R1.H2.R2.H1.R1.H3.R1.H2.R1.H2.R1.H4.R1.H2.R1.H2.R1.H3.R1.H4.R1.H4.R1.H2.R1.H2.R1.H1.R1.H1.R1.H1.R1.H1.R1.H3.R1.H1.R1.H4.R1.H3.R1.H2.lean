import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140754603065534) (lf 155653) (lf 155653)) (node (lf 10773132750418740527108) (lf 16107044871) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 12819325087) (lf 999920078253867210)) (node (node (lf 918828892453732484) (lf 3277083) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 136351522422836) (lf 129204361715875) (lf 129204361715875)) (lf 56629748359235) (lf 6913024035)) (node (node (lf 117110136348821) (lf 3195211) (lf 117110136348821) (lf 117110136348821)) (lf 16174686377) (lf 100344827939109294114947140) (lf 16175177963)) (node (node (lf 4093911069) (lf 3506557) (lf 4093911069) (lf 4093911069)) (lf 101716973658265) (lf 51132995625029) (lf 8892402629997261095088))) (node (node (node (lf 1335443) (lf 3162371) (lf 1335443) (lf 1335443)) (node (lf 10846892702916925472774) (lf 13422362641) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 17248542909) (lf 6241820749)) (node (node (lf 1695879) (lf 3408169) (lf 1695879) (lf 1695879)) (node (lf 7315234853) (lf 131954818023496) (lf 7315234853) (lf 7315234853)) (lf 44535120453701) (lf 1612349146651181094)) (node (node (lf 1253401) (lf 3195229) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 7449747535) (lf 9298240007368015970476)) (node (node (lf 1302559) (lf 1187973) (lf 1302559) (lf 1302559)) (lf 94905178124558541550600218) (lf 121510330671253) (lf 25233924152))) (node (node (node (lf 581639) (lf 3178761) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 17046683665) (lf 26940786647049) (lf 26940786647049)) (lf 4765294659) (lf 995415378645057692)) (node (node (lf 1812111379) (lf 3424565) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 139652607492186) (lf 3288719399) (lf 3288719399)) (lf 128107668906181) (lf 136905372803303)) (node (node (lf 119309428007061) (lf 3539303) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163456660) (lf 16040714439) (lf 132507192058063)) (node (node (lf 14966579355) (lf 15436128358) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 118761350283414) (lf 8255135803))) (node (node (node (lf 237573) (lf 3178773) (lf 237573) (lf 237573)) (node (lf 128105521160357) (lf 109962437656616) (lf 128105521160357) (lf 128105521160357)) (lf 46734412128323) (lf 140202699612367)) (node (node (lf 46730922074131) (lf 3178821) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 120410416439491) (lf 9150666052579047833768)) (node (node (lf 102814874558611) (lf 3424627) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119897) (lf 6107603027) (lf 9372022478413690945710)) (node (node (lf 6644080675) (lf 11274616839) (lf 6644080675) (lf 6644080675)) (lf 139100906021037) (lf 51133398212635) (lf 139104060407996)))) (node (node (node (node (lf 286727) (lf 140203706269886) (lf 286727) (lf 286727)) (node (lf 99517413499043) (lf 16912449543) (lf 99517413499043) (lf 99517413499043)) (lf 2089151) (lf 990912328639266970)) (node (node (lf 253959) (lf 3211553) (lf 253959) (lf 253959)) (node (lf 1053937981860438178) (lf 116560715481146) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 113812943986883) (lf 15637979301)) (node (node (lf 7822230220957885309060) (lf 3359055) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3557187619) (lf 15906480331) (lf 16980484331)) (node (node (lf 85837127663781805736280084) (lf 3408255) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711622825) (lf 12544200348022960848916) (lf 1007715))) (node (node (node (lf 1089541) (lf 3227907) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 14630469649) (lf 11745435815) (lf 11745435815)) (lf 12685090993) (lf 8389369885)) (node (node (lf 927837191354318982) (lf 3522857) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 119860995244116) (lf 11611234469) (lf 11611234469)) (lf 12101424440460528091144) (lf 131407277777063)) (node (node (lf 31338296188937) (lf 3375457) (lf 31338296188937) (lf 31338296188937)) (lf 11363464596172608782372) (lf 6375989319) (lf 62129856897071)) (node (node (lf 6375612447) (lf 11275378728) (lf 6375612447) (lf 6375612447)) (lf 103916399648939) (lf 990909030104334484) (lf 141303956185273))) (node (node (node (lf 1630343) (lf 3195149) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218145828) (lf 102264782405656) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5033746499) (lf 1826911)) (node (node (lf 82814444134824463330082835) (lf 3178809) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243499) (lf 138553901154406) (lf 4228243499) (lf 4228243499)) (lf 8560262138234951729288) (lf 136904835915945)) (node (node (lf 7969822186296669536392) (lf 3342701) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819259559) (lf 7583965263) (lf 140203773485287)) (node (node (lf 8191210140627843104918) (lf 16107217008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 16711885013) (lf 68726792364093))) (node (node (node (lf 630813) (lf 3162391) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 15704850472) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111478853827) (lf 1144036915530023070)) (node (node (lf 46732801155093) (lf 3162439) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 981897982156300482) (lf 131407411765419)) (node (node (lf 120407194820755) (lf 3424633) (lf 120407194820755) (lf 120407194820755)) (lf 12416622761) (lf 6107586579) (lf 1657386792662171728)) (node (node (lf 87650737709102135901454371) (lf 12482723847) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 16980091061) (lf 104576584825608357357895706) (lf 69826438225983)))) (node (node (node (node (lf 548899) (lf 141304358969585) (lf 548899) (lf 548899)) (node (lf 11611218085) (lf 10200743953) (lf 11611218085) (lf 11611218085)) (lf 12819325087) (lf 6241869901)) (node (node (lf 647199) (lf 3424547) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 131953878499386) (lf 1417261) (lf 1417261)) (lf 127007486189767) (lf 15570862244)) (node (node (lf 10268893331) (lf 3424597) (lf 10268893331) (lf 10268893331)) (lf 12550840499) (lf 14832738501) (lf 139104127639725)) (node (node (lf 14832345243) (lf 3539327) (lf 14832345243) (lf 14832345243)) (lf 34638710399019) (lf 1531274456545656852) (lf 811059))) (node (node (node (lf 565253) (lf 3326211) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 1916945) (lf 127005338427555) (lf 127005338427555)) (lf 17248493729) (lf 121510733455565)) (node (node (lf 401425) (lf 3260715) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 136353669906516) (lf 12685025453) (lf 12685025453)) (lf 1477224663142137864) (lf 130857454854310)) (node (node (lf 10330428896601853558792) (lf 3490145) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464596172608667668) (lf 14027448523) (lf 69826438291503)) (node (node (lf 4228112407) (lf 12483338298) (lf 4228112407) (lf 4228112407)) (lf 105015911276699) (lf 14564352151) (lf 140754200232120))) (node (node (node (lf 79791760605864921497911300) (lf 3326221) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920724719606218129416) (lf 126454038577176) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 13356277955) (lf 8523604047)) (node (node (lf 14161191059) (lf 3440955) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 16913350780) (lf 7449600047) (lf 7449600047)) (lf 1486230763086635074) (lf 16175145129)) (node (node (lf 50031738724379) (lf 3375473) (lf 50031738724379) (lf 50031738724379)) (lf 104465954128038) (lf 7583965257) (lf 140203773485231)) (node (node (lf 10625473221738958618640) (lf 16912523388) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11658617006051033448476) (lf 16711884953) (lf 1711436585126035516))) (node (node (node (lf 1417361) (lf 3408153) (lf 1417361) (lf 1417361)) (node (lf 1342097980676988962) (lf 139649252048936) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14295802051) (lf 6241787937)) (node (node (lf 99516071190675) (lf 3342663) (lf 99516071190675) (lf 99516071190675)) (lf 11216124826914795126800) (lf 5167996997) (lf 1071986469458493610)) (node (node (lf 981871590655615122) (lf 3539321) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515673) (lf 14295916739) (lf 1657386792527724592)) (node (node (lf 11476983971) (lf 14227767303) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 122610379350219) (lf 14093884496544365527102)))) (node (node (node (node (lf 1597573) (lf 17249050873) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 12080021521) (lf 1368103) (lf 1368103)) (lf 17114325167) (lf 68725718605909)) (node (node (lf 1433745) (lf 3309861) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 116561655005256) (lf 3288703013) (lf 3288703013)) (lf 15503777987) (lf 61029808365639)) (node (node (lf 10671546515) (lf 3359067) (lf 10671546515) (lf 10671546515)) (lf 1466531) (lf 1695823) (lf 139104396091597)) (node (node (lf 12684861589) (lf 1106053) (lf 12684861589) (lf 12684861589)) (lf 34638576050203) (lf 121510330785941) (lf 1720498))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 16643981329) (lf 1384489) (lf 1384489)) (lf 1153025970829394080) (lf 139103053766813)) (node (node (lf 1450129) (lf 3211569) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 15705260122) (lf 15906349229) (lf 15906349229)) (lf 119311039013063) (lf 16175145191)) (node (node (lf 84122774184073) (lf 3359079) (lf 84122774184073) (lf 84122774184073)) (lf 846777897163571364) (lf 13893198023) (lf 140203907735787)) (node (node (lf 12819112095) (lf 14228168788) (lf 12819112095) (lf 12819112095)) (lf 855787295844221082) (lf 14161600663) (lf 8389615707))) (node (node (node (lf 7379454313395251101828) (lf 3260687) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289447) (lf 138548666662936) (lf 128104984289447) (lf 128104984289447)) (lf 945866985711370435) (lf 12913288357382577569822)) (node (node (lf 14161240211) (lf 3162431) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 139654083887216) (lf 16040468655) (lf 16040468655)) (lf 129206509478091) (lf 136905372803273)) (node (node (lf 10404368998033204142098) (lf 3482023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465551376534) (lf 941365585509941392) (lf 9372026984762366017710)) (node (node (lf 725166411895472272) (lf 1187847) (lf 725166411895472272) (lf 725166411895472272)) (lf 16980091067) (lf 136903761928345) (lf 139104127525053))) (node (node (node (lf 1679493) (lf 3522841) (lf 1679493) (lf 1679493)) (node (lf 102815948431523) (lf 119858847760436) (lf 102815948431523) (lf 102815948431523)) (lf 14295867589) (lf 1585318752055590944)) (node (node (lf 117110136283283) (lf 3457353) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849705) (lf 7315529805) (lf 68727060930637)) (node (node (lf 1946378261) (lf 3391869) (lf 1946378261) (lf 1946378261)) (lf 16711622809) (lf 1728659) (lf 132507057856689)) (node (node (lf 1351717) (lf 15435874311) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 121510733373595) (lf 141304358887615))))) (node (node (node (node (node (lf 286725) (lf 140754602934462) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 16107233392) (lf 95119098552483) (lf 95119098552483)) (lf 17114325179) (lf 8191345281055680184474)) (node (node (lf 253969) (lf 3440925) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 138550545711156) (lf 129205167055019) (lf 129205167055019)) (lf 56630151028807) (lf 1594330349826490402)) (node (node (lf 6641530511650192507012) (lf 3260747) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855234388183685070992) (lf 14027432139) (lf 139104396091627)) (node (node (lf 6241394717) (lf 3539325) (lf 6241394717) (lf 6241394717)) (lf 136901614280873) (lf 51132995624981) (lf 9445818464107209818288))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 13422960712) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 17248542905) (lf 8389369941)) (node (node (lf 1433759) (lf 3424553) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 136352864600136) (lf 7315365933) (lf 7315365933)) (lf 40136939708425) (lf 1612345298024710182)) (node (node (lf 31338296188951) (lf 3342685) (lf 31338296188951) (lf 31338296188951)) (lf 33538661834773) (lf 5302214727) (lf 1957999)) (node (node (lf 2214846491) (lf 10200743941) (lf 2214846491) (lf 2214846491)) (lf 94905178115550791936065562) (lf 990910679573217476) (lf 25233924152))) (node (node (node (lf 1122439) (lf 3211529) (lf 1122439) (lf 1122439)) (node (lf 31338833158153) (lf 17046839422) (lf 31338833158153) (lf 31338833158153)) (lf 5033730115) (lf 1135028616763703452)) (node (node (lf 5570207763) (lf 3473717) (lf 5570207763) (lf 5570207763)) (node (lf 4228259887) (lf 15705358438) (lf 4228259887) (lf 4228259887)) (lf 8560262142083443769540) (lf 132506789404873)) (node (node (lf 6789122479188201341064) (lf 3178861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819308723) (lf 16040845519) (lf 132507192058031)) (node (node (lf 12819095703) (lf 1916933) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 122060287819926) (lf 2072701))) (node (node (node (lf 368645) (lf 3195157) (lf 368645) (lf 368645)) (node (lf 6789194545579406164104) (lf 116559507521576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412161093) (lf 140202699612319)) (node (node (lf 46732801122323) (lf 3195205) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 129206509461699) (lf 131407546245323)) (node (node (lf 120407060603027) (lf 3252619) (lf 120407060603027) (lf 120407060603027)) (lf 66524279021593) (lf 5704933443) (lf 1974385)) (node (node (lf 2886000675) (lf 11275395112) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 52232909905947) (lf 1153060608667254972)))) (node (node (node (node (lf 548871) (lf 141304359002361) (lf 548871) (lf 548871)) (node (lf 11611185315) (lf 16912539772) (lf 11611185315) (lf 11611185315)) (lf 17114325167) (lf 999919527894007962)) (node (node (lf 385031) (lf 3244321) (lf 385031) (lf 385031)) (node (lf 1053944579064430763) (lf 119859250413626) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13490512067) (lf 15906414757)) (node (node (lf 1237015) (lf 3195219) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 14027432133) (lf 15906726093)) (node (node (lf 10805813403) (lf 3441023) (lf 10805813403) (lf 10805813403)) (lf 16711622809) (lf 1531274456545771540) (lf 1007699))) (node (node (node (lf 73733) (lf 3252619) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 14630920282) (lf 127005338443943) (lf 127005338443943)) (lf 17248526521) (lf 68725718556749)) (node (node (lf 1187857) (lf 3162411) (lf 1187857) (lf 1187857)) (node (lf 12684992683) (lf 126458065109076) (lf 12684992683) (lf 12684992683)) (lf 12101424440460528091144) (lf 128108608413863)) (node (node (lf 84626873552489231146975240) (lf 3408225) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363464596172608782356) (lf 7449731143) (lf 69826572574799)) (node (node (lf 2080595991) (lf 12080021509) (lf 2080595991) (lf 2080595991)) (lf 103916399648923) (lf 990910679573102740) (lf 136904835801273))) (node (node (node (lf 40134926082057) (lf 3244301) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920688686960707141640) (lf 109961363914776) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5570617411) (lf 6376087631)) (node (node (lf 10134659219) (lf 3211577) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 139653412798566) (lf 7449468971) (lf 7449468971)) (lf 8560262142083443769480) (lf 128108608430249)) (node (node (lf 7969822190145161576584) (lf 3285391) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819259543) (lf 5436448841) (lf 131407411994831)) (node (node (lf 1318945) (lf 16643981317) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 14564368537) (lf 1711436586065690716))) (node (node (node (lf 630829) (lf 3211543) (lf 630829) (lf 630829)) (node (lf 8560118009301034107016) (lf 131952670539816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13490495683) (lf 6376104017)) (node (node (lf 46732801187861) (lf 3211591) (lf 46732801187861) (lf 46732801187861)) (lf 62125695688745) (lf 1053955576194228418) (lf 130857723322570)) (node (node (lf 120409073901723) (lf 3449251) (lf 120409073901723) (lf 120409073901723)) (lf 12416622745) (lf 12470404363979179180050) (lf 1657386792662171696)) (node (node (lf 11208532131) (lf 12483354682) (lf 11208532131) (lf 11208532131)) (lf 16980091053) (lf 104576584816600607743361050) (lf 1720444884832075870)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249067257) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12148088997) (lf 10201735192) (lf 12148088997) (lf 12148088997)) (lf 17114325179) (lf 8389369947)) (node (node (lf 647215) (lf 3178789) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 136351925076026) (lf 3020251173) (lf 3020251173)) (lf 15503794375) (lf 15839297700)) (node (node (lf 10671562903) (lf 3473749) (lf 10671562903) (lf 10671562903)) (lf 12148170915) (lf 15906480325) (lf 16980517101)) (node (node (lf 10805813397) (lf 57349) (lf 10805813397) (lf 10805813397)) (lf 34638710399003) (lf 121510599237843) (lf 679987))) (node (node (node (lf 1122437) (lf 3350935) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 1917073) (lf 15503515811) (lf 15503515811)) (lf 855787295642878112) (lf 139103053766869)) (node (node (lf 663569) (lf 3309867) (lf 663569) (lf 663569)) (node (lf 15906250925) (lf 138552693194836) (lf 15906250925) (lf 15906250925)) (lf 114912455614661) (lf 127558852591782)) (node (node (lf 10330428900450345598984) (lf 3514795) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 101716973740197) (lf 14027448519) (lf 13503521126143398363182)) (node (node (lf 6375858207) (lf 13422362629) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 14967054535) (lf 136904768684216))) (node (node (node (lf 110512261243017) (lf 3162383) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335525) (lf 15704719384) (lf 101716168335525) (lf 101716168335525)) (lf 13624713411) (lf 8523603999)) (node (node (lf 10403111059) (lf 3506491) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 17047568510) (lf 11879702699) (lf 11879702699)) (lf 1486237360290619458) (lf 16712016073)) (node (node (lf 50031738740763) (lf 3408241) (lf 50031738740763) (lf 50031738740763)) (lf 104465954128022) (lf 132505178595533) (lf 140203773452495)) (node (node (lf 10805829789) (lf 17046683653) (lf 10805829789) (lf 10805829789)) (lf 12685107381) (lf 136903762026697) (lf 141304224653533))) (node (node (node (lf 1679505) (lf 3424537) (lf 1679505) (lf 1679505)) (node (lf 1342104577880981547) (lf 102266661453876) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 117111747322053) (lf 193520355475536)) (node (node (lf 117108257235091) (lf 3375433) (lf 117108257235091) (lf 117108257235091)) (lf 11216124826914660876304) (lf 7315497035) (lf 129758144315562)) (node (node (lf 981886983818403986) (lf 3187075) (lf 981886983818403986) (lf 981886983818403986)) (lf 2039993) (lf 14295916691) (lf 141303419363565)) (node (node (lf 12013854883) (lf 14228185172) (lf 12013854883) (lf 12013854883)) (lf 9298010295745849426076) (lf 122610379350171) (lf 1720444884026638398)))) (node (node (node (node (lf 1204359) (lf 17249050865) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 12080783412) (lf 56627600613411) (lf 56627600613411)) (lf 17114325151) (lf 51133398294557)) (node (node (lf 1695889) (lf 3227943) (lf 1695889) (lf 1695889)) (node (lf 4094042157) (lf 119860189937736) (lf 4094042157) (lf 4094042157)) (lf 15503843527) (lf 61029808365607)) (node (node (lf 10671546515) (lf 3391835) (lf 10671546515) (lf 10671546515)) (lf 1466515) (lf 5436465227) (lf 139104396091565)) (node (node (lf 14832345237) (lf 139269) (lf 14832345237) (lf 14832345237)) (lf 94902964506261946789871642) (lf 121510599237829) (lf 2039929))) (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (node (lf 31338833174565) (lf 16644186232) (lf 31338833174565) (lf 31338833174565)) (lf 1153025970560958624) (lf 139103053717709)) (node (node (lf 1712273) (lf 3309873) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 131956025983066) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107668906183) (lf 16712016103)) (node (node (lf 119307280507029) (lf 3424615) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163571348) (lf 14966972619) (lf 132507192090831)) (node (node (lf 14966595743) (lf 14630469637) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 14966907031) (lf 8389615675))) (node (node (node (lf 237585) (lf 3293455) (lf 237585) (lf 237585)) (node (lf 128105521160359) (lf 139648178307096) (lf 128105521160359) (lf 128105521160359)) (lf 1613893) (lf 14967070927)) (node (node (lf 7748434236364146507923) (lf 3277119) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 138555109113976) (lf 11745452199) (lf 11745452199)) (lf 120410282221763) (lf 136905372803241)) (node (node (lf 87421711769747) (lf 3506545) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 1080978823360118928) (lf 8855513644349823500462)) (node (node (lf 1335331) (lf 1187975) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 1117012018828214424) (lf 140754468831452))) (node (node (node (lf 1417373) (lf 3162395) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 126455917625396) (lf 129204227498147) (lf 129204227498147)) (lf 7822338331541218279556) (lf 193520355377184)) (node (node (lf 99516339658901) (lf 3490121) (lf 99516339658901) (lf 99516339658901)) (lf 16174686383) (lf 6241755205) (lf 68727060930605)) (node (node (lf 4093878299) (lf 3416479) (lf 4093878299) (lf 4093878299)) (lf 12416622761) (lf 14698569923) (lf 141303419314353)) (node (node (lf 29139809902627) (lf 15436144742) (lf 29139809902627) (lf 29139809902627)) (lf 1432179320012783646) (lf 122610245066955) (lf 141304358756543))))) (node (node (node (node (node (lf 548869) (lf 1153061708313116862) (lf 548869) (lf 548869)) (node (lf 99517145063587) (lf 16643981319) (lf 99517145063587) (lf 99517145063587)) (lf 1564847) (lf 999920078253867162)) (node (node (lf 385041) (lf 3522845) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 139650057355316) (lf 129205167022243) (lf 129205167022243)) (lf 12027628456416746422278) (lf 15906709701)) (node (node (lf 7822122132367603810436) (lf 3342667) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1466419) (lf 13758980293) (lf 132507057873101)) (node (node (lf 4093878293) (lf 3359103) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 46734814781461) (lf 9445818464106941382832))) (node (node (node (lf 1597603) (lf 3195139) (lf 1597603) (lf 1597603)) (node (lf 11342766243) (lf 14227767313) (lf 11342766243) (lf 11342766243)) (lf 17248542897) (lf 6241820701)) (node (node (lf 1695903) (lf 3457321) (lf 1695903) (lf 1695903)) (node (lf 90673421238059478307651620) (lf 138551887888456) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 44535120437257) (lf 1612349146650951718)) (node (node (lf 18143619751945) (lf 3162463) (lf 18143619751945) (lf 18143619751945)) (lf 33538661720085) (lf 6375989323) (lf 69826572574823)) (node (node (lf 2214846487) (lf 10201636888) (lf 2214846487) (lf 2214846487)) (lf 94905178124557991190806554) (lf 990910679573217428) (lf 25233924152))) (node (node (node (lf 1237127) (lf 3227913) (lf 1237127) (lf 1237127)) (node (lf 31339370061833) (lf 92369177608216) (lf 31339370061833) (lf 31339370061833)) (lf 5570601027) (lf 1135028616763637916)) (node (node (lf 1812127763) (lf 3506485) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 131956831289446) (lf 7449485359) (lf 7449485359)) (lf 7969930299079227113608) (lf 132506789404841)) (node (node (lf 7969714099905612644488) (lf 3195245) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416606375) (lf 1712209) (lf 140203907735759)) (node (node (lf 14966579351) (lf 1917061) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 122059885166742) (lf 68727732019293))) (node (node (node (lf 630789) (lf 3227925) (lf 630789) (lf 630789)) (node (lf 8560118009301034123428) (lf 119858042454056) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11953832472922519257092) (lf 17114587343)) (node (node (lf 29139004497941) (lf 3227973) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 129207314800843) (lf 131407546245291)) (node (node (lf 120409073885339) (lf 3375481) (lf 120409073885339) (lf 120409073885339)) (lf 1405189058262794264) (lf 5704933395) (lf 62129856946257)) (node (node (lf 6644097059) (lf 12080021511) (lf 6644097059) (lf 6644097059)) (lf 12685058221) (lf 104576584825608357357961290) (lf 2089087)))) (node (node (node (node (lf 286739) (lf 141304359002353) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 17046683655) (lf 12148056227) (lf 12148056227)) (lf 17114325151) (lf 1810525)) (node (node (lf 647175) (lf 3277089) (lf 647175) (lf 647175)) (node (lf 1053944578930204834) (lf 126456320278586) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127007083520195) (lf 15839592644)) (node (node (lf 1252017190627065862) (lf 3375445) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 3959840787) (lf 14832771277) (lf 15906726061)) (node (node (lf 10537361557) (lf 3473791) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 1531270608053633044) (lf 1007667))) (node (node (node (lf 172037) (lf 3260675) (lf 172037) (lf 172037)) (node (lf 15503532199) (lf 15435874321) (lf 15503532199) (lf 15503532199)) (lf 17248526513) (lf 68725718556701)) (node (node (lf 139273) (lf 3195179) (lf 139273) (lf 139273)) (node (lf 15906218155) (lf 15705210964) (lf 15906218155) (lf 15906218155)) (lf 1477220814650114056) (lf 131407143297191)) (node (node (lf 10330320810210796666888) (lf 3440993) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363446580124630417428) (lf 7449862223) (lf 69826572574767)) (node (node (lf 4228112411) (lf 12080685108) (lf 4228112411) (lf 4228112411)) (lf 103916399583387) (lf 14967054547) (lf 140754200363224))) (node (node (node (lf 79790579942186610048679940) (lf 3260685) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724715757726105608) (lf 116558433779736) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6644359235) (lf 8523604059)) (node (node (lf 10403094675) (lf 3359035) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 16108044400) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443753096) (lf 16712081641)) (node (node (lf 7969822190145161560200) (lf 3309935) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12013854871) (lf 62127843418185) (lf 131407411994799)) (node (node (lf 2214846489) (lf 16644087928) (lf 2214846489) (lf 2214846489)) (lf 68723570810925) (lf 16711885001) (lf 1711436586065690684))) (node (node (node (lf 9887797121271134814212) (lf 3227927) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 136350717116456) (lf 1400875) (lf 1400875)) (lf 117111747289283) (lf 6376103969)) (node (node (lf 83418980732527781374738436) (lf 3227975) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695672361) (lf 1679437) (lf 130857723322538)) (node (node (lf 120409073868947) (lf 3473785) (lf 120409073868947) (lf 120409073868947)) (lf 16711622837) (lf 1745107) (lf 13577312605488510795824)) (node (node (lf 11476967587) (lf 13422362631) (lf 11476967587) (lf 11476967587)) (lf 16980091037) (lf 104576584825607806998102042) (lf 1720444884832075838)))) (node (node (node (node (lf 1204357) (lf 17249067249) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 11274616849) (lf 12148121765) (lf 12148121765)) (lf 140200551866543) (lf 6241869853)) (node (node (lf 9961593105864873607174) (lf 3195173) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009387) (lf 138550948364346) (lf 4094009387) (lf 4094009387)) (lf 13893165251) (lf 129757942939812)) (node (node (lf 10671562903) (lf 3490133) (lf 10671562903) (lf 10671562903)) (lf 12148170899) (lf 15906611405) (lf 16175177933)) (node (node (lf 12684894365) (lf 1105925) (lf 12684894365) (lf 12684894365)) (lf 33539064487963) (lf 119311307530437) (lf 1666398938913718322))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 15503581351) (lf 16107044881) (lf 15503581351) (lf 15503581351)) (lf 1153025970829459632) (lf 121510733455517)) (node (node (lf 1187977) (lf 3457325) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 139652204838996) (lf 12684992677) (lf 12684992677)) (lf 119310502125765) (lf 1071984270166769830)) (node (node (lf 10330428900450345582600) (lf 3195235) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101716973625493) (lf 14966989007) (lf 13503584176538181550126)) (node (node (lf 10805829787) (lf 13422862408) (lf 10805829787) (lf 10805829787)) (lf 102816351084699) (lf 14967054487) (lf 1153058409375531192))) (node (node (node (lf 6198790635083801870468) (lf 3211535) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 131951596797976) (lf 128104447402149) (lf 128104447402149)) (lf 14161584323) (lf 69825364451407)) (node (node (lf 12013723795) (lf 3522875) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 136355548954736) (lf 11879702695) (lf 11879702695)) (lf 113813212455107) (lf 16712016041)) (node (node (lf 50031738707987) (lf 3441009) (lf 50031738707987) (lf 50031738707987)) (lf 101167016493206) (lf 132505178595529) (lf 140203773452463)) (node (node (lf 10805829785) (lf 17046741118) (lf 10805829785) (lf 10805829785)) (lf 12685107373) (lf 119311307448473) (lf 141304224653501))) (node (node (node (lf 1286277) (lf 3473689) (lf 1286277) (lf 1286277)) (node (lf 102816082665643) (lf 109963242962996) (lf 102816082665643) (lf 102816082665643)) (lf 13758963909) (lf 1585318752055590944)) (node (node (lf 99516339626131) (lf 3408201) (lf 99516339626131) (lf 99516339626131)) (lf 11879702701) (lf 5436448837) (lf 130857655943338)) (node (node (lf 1286173) (lf 3219847) (lf 1286173) (lf 1286173)) (lf 12416524441) (lf 1794259) (lf 141303419363561)) (node (node (lf 12013887651) (lf 14630469639) (lf 12013887651) (lf 12013887651)) (lf 1564735) (lf 121510733439179) (lf 14093884496544365527102)))) (node (node (node (node (lf 1335431) (lf 17249018097) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 12482723857) (lf 56628003282983) (lf 56628003282983)) (lf 12819341497) (lf 68725718605901)) (node (node (lf 1302663) (lf 3260711) (lf 1302663) (lf 1302663)) (node (lf 7315267629) (lf 126457259802696) (lf 7315267629) (lf 7315267629)) (lf 8486430125394151096454) (lf 61029808136231)) (node (node (lf 1237139) (lf 3440987) (lf 1237139) (lf 1237139)) (lf 12550824099) (lf 5436465223) (lf 16980484301)) (node (node (lf 14832607389) (lf 1187845) (lf 14832607389) (lf 14832607389)) (lf 94905178124558541550665770) (lf 121510599237781) (lf 3080313))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 31338833174537) (lf 16912449553) (lf 31338833174537) (lf 31338833174537)) (lf 1153024871049330848) (lf 139103053717661)) (node (node (lf 1204243) (lf 3375413) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 136354072559706) (lf 1433647) (lf 1433647)) (lf 119311039013061) (lf 15638257865)) (node (node (lf 119307280507017) (lf 3457383) (lf 119307280507017) (lf 119307280507017)) (lf 828761849185206420) (lf 16040714443) (lf 132507192090799)) (node (node (lf 10671579287) (lf 14630821978) (lf 10671579287) (lf 10671579287)) (lf 846779546229620890) (lf 122060287918278) (lf 8523833435))) (node (node (node (lf 368657) (lf 3326223) (lf 368657) (lf 368657)) (node (lf 101716705222821) (lf 98967321215016) (lf 101716705222821) (lf 101716705222821)) (lf 42336097181763) (lf 17114587355)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 139654620758136) (lf 12819226795) (lf 12819226795)) (lf 129206375243971) (lf 132506789159081)) (node (node (lf 102815008792731) (lf 3359091) (lf 102815008792731) (lf 102815008792731)) (lf 31339638497305) (lf 1080978823360086160) (lf 9372026984762365821102)) (node (node (lf 2617548835) (lf 10200743943) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 1794139) (lf 140754468831420))) (node (node (node (lf 1679517) (lf 3195163) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 15704948788) (lf 129205167038635) (lf 129205167038635)) (lf 1630279) (lf 193520221159456)) (node (node (lf 117108525703317) (lf 3539273) (lf 117108525703317) (lf 117108525703317)) (lf 11879686313) (lf 7315497029) (lf 1639371844329504812)) (node (node (lf 6241361947) (lf 3441021) (lf 6241361947) (lf 6241361947)) (lf 12416622745) (lf 14698569875) (lf 9445818464107210014928)) (node (node (lf 29140078370853) (lf 1916935) (lf 29140078370853) (lf 29140078370853)) (lf 1564859) (lf 122610245066907) (lf 140203773386943))))) (node (node (node (node (node (lf 155655) (lf 1153061708313116862) (lf 155655) (lf 155655)) (node (lf 11342749859) (lf 16644104312) (lf 11342749859) (lf 11342749859)) (lf 1564831) (lf 999920078253801626)) (node (node (lf 647185) (lf 3178785) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 109963645616186) (lf 837765199746654370) (lf 837765199746654370)) (lf 12027736546106338197510) (lf 15906709669)) (node (node (lf 7822230220957683957892) (lf 3457357) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959857203) (lf 14832738507) (lf 132507057873069)) (node (node (lf 6241361941) (lf 3383707) (lf 6241361941) (lf 6241361941)) (lf 12416524441) (lf 1531274456545771588) (lf 9445818463007429755056))) (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 14228267092) (lf 127004935774371) (lf 127004935774371)) (lf 17248542881) (lf 8389369933)) (node (node (lf 1695919) (lf 3506473) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 139651399532616) (lf 11879686315) (lf 11879686315)) (lf 1477224663142154308) (lf 131407277777095)) (node (node (lf 31338296188949) (lf 3318163) (lf 31338296188949) (lf 31338296188949)) (lf 93089501971846011145191444) (lf 7449731147) (lf 62129856897103)) (node (node (lf 4228128799) (lf 11274616837) (lf 4228128799) (lf 4228128799)) (lf 105016045559979) (lf 972894631594852500) (lf 141303956185305))) (node (node (node (lf 1368199) (lf 3178765) (lf 1368199) (lf 1368199)) (node (lf 89462576903014139050622984) (lf 98966247473176) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6644342851) (lf 1135028616360984732)) (node (node (lf 5570256915) (lf 3522869) (lf 5570256915) (lf 5570256915)) (node (lf 3154468903) (lf 136354877866086) (lf 3154468903) (lf 3154468903)) (lf 8560226109437932765320) (lf 136904835915977)) (node (node (lf 7969822190145161576596) (lf 3309933) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416606359) (lf 5436465225) (lf 140203907735727)) (node (node (lf 14966841503) (lf 16107044869) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 14564368585) (lf 68727732019261))) (node (node (node (lf 368669) (lf 3277077) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 126455112319016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11953868503918561476612) (lf 17114587295)) (node (node (lf 46731190542357) (lf 3342661) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715651750) (lf 129207314768067) (lf 130307900137643)) (node (node (lf 102815008776339) (lf 3408249) (lf 102815008776339) (lf 102815008776339)) (lf 1515701) (lf 6107586627) (lf 62129856946225)) (node (node (lf 6644129827) (lf 12080701492) (lf 6644129827) (lf 6644129827)) (lf 12685058205) (lf 104576584825608357357961242) (lf 69827243532351)))) (node (node (node (node (lf 548883) (lf 17249067261) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 17046757502) (lf 99517413531813) (lf 99517413531813)) (lf 12819325103) (lf 6241869909)) (node (node (lf 385055) (lf 3359011) (lf 385055) (lf 385055)) (node (lf 1053944579064422562) (lf 15704997946) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13893181639) (lf 15839592612)) (node (node (lf 10268893331) (lf 3391829) (lf 10268893331) (lf 10268893331)) (lf 1482931) (lf 15906513101) (lf 139104127639757)) (node (node (lf 12684861595) (lf 3506559) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 12544200348022960848916) (lf 811091))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (node (lf 11745419427) (lf 15436226662) (lf 11745419427) (lf 11745419427)) (lf 17248493745) (lf 105181121517887267174711324)) (node (node (lf 270353) (lf 3244331) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 131955623329876) (lf 11879686309) (lf 11879686309)) (lf 1477224663142154248) (lf 130857454854342)) (node (node (lf 10330428900450345598996) (lf 3473761) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464594523139899412) (lf 100949364644900102929465414) (lf 69826438291535)) (node (node (lf 6375596059) (lf 12482723845) (lf 6375596059) (lf 6375596059)) (lf 105015911276715) (lf 14564352199) (lf 140754200363192))) (node (node (node (lf 79791760533807327459983364) (lf 3293453) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920724719606218145800) (lf 119856968712216) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 6644392003) (lf 6376087583)) (node (node (lf 12013707411) (lf 3391803) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 16644915320) (lf 7449468967) (lf 7449468967)) (lf 1663051) (lf 16175145161)) (node (node (lf 1269787) (lf 3342703) (lf 1269787) (lf 1269787)) (lf 12819161239) (lf 7583965261) (lf 140203773485263)) (node (node (lf 2214830105) (lf 16912449541) (lf 2214830105) (lf 2214830105)) (lf 68723570810909) (lf 14564270233) (lf 1711436586065559612))) (node (node (node (lf 1286289) (lf 3277079) (lf 1286289) (lf 1286289)) (node (lf 32438613270563) (lf 138549740404776) (lf 32438613270563) (lf 32438613270563)) (lf 13758931139) (lf 6376005665)) (node (node (lf 86321931657363) (lf 3260743) (lf 86321931657363) (lf 86321931657363)) (lf 11215841098488869093392) (lf 5436448843) (lf 1071986469458493610)) (node (node (lf 837756402579759250) (lf 3506553) (lf 837756402579759250) (lf 837756402579759250)) (lf 1515689) (lf 14698586323) (lf 1657386792661942320)) (node (node (lf 12013838499) (lf 13422878792) (lf 12013838499) (lf 12013838499)) (lf 139100905971885) (lf 122610379350227) (lf 1720444884831944766)))) (node (node (node (node (lf 1335429) (lf 141304224751857) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 11275477032) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866527) (lf 51133398294605)) (node (node (lf 1302673) (lf 3227941) (lf 1302673) (lf 1302673)) (node (lf 7315234859) (lf 139650460008506) (lf 7315234859) (lf 7315234859)) (lf 127007486173379) (lf 1892455)) (node (node (lf 1253527) (lf 3539285) (lf 1253527) (lf 1253527)) (lf 1532083) (lf 8707854109071898132676) (lf 16175177901)) (node (node (lf 14832378013) (lf 1089543) (lf 14832378013) (lf 14832378013)) (lf 34638576115739) (lf 121510330785989) (lf 1728691))) (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 16107315312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1153025970829459616) (lf 139103053766861)) (node (node (lf 1319057) (lf 3178801) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 126458467762266) (lf 15906218149) (lf 15906218149)) (lf 128106595147973) (lf 130857387475110)) (node (node (lf 88520954929301) (lf 3309923) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 16040730831) (lf 132507192090855)) (node (node (lf 10805829783) (lf 14227767301) (lf 10805829783) (lf 10805829783)) (lf 855787295844221098) (lf 14967005335) (lf 8523849851))) (node (node (node (lf 7379382255801213173892) (lf 3244303) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824393) (lf 136349643374616) (lf 97318121824393) (lf 97318121824393)) (lf 13624729795) (lf 69825364451359)) (node (node (lf 12013756563) (lf 3277117) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 138554572243056) (lf 12819243183) (lf 12819243183)) (lf 120410416455883) (lf 15638012073)) (node (node (lf 10404224882845128286226) (lf 3457393) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954029718) (lf 132505178579145) (lf 9372026984762366017742)) (node (node (lf 10805813401) (lf 139271) (lf 10805813401) (lf 10805813401)) (lf 12685107357) (lf 136903762026649) (lf 141304224522429))) (node (node (node (lf 1417349) (lf 3490073) (lf 1417349) (lf 1417349)) (node (lf 129204361732267) (lf 116560312827956) (lf 129204361732267) (lf 129204361732267)) (lf 14295834821) (lf 193520355475488)) (node (node (lf 117108525670547) (lf 3424585) (lf 117108525670547) (lf 117108525670547)) (lf 11879702697) (lf 6241787981) (lf 1941613)) (node (node (lf 2214830107) (lf 3375485) (lf 2214830107) (lf 2214830107)) (lf 16711622825) (lf 1728707) (lf 141303419347177)) (node (node (lf 801734203301724323) (lf 14630838362) (lf 801734203301724323) (lf 801734203301724323)) (lf 69823216705583) (lf 121510733439131) (lf 141304358887647)))) (node (node (node (node (lf 1597575) (lf 1157564759124410608) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 12483436602) (lf 56628003266595) (lf 56628003266595)) (lf 12819341489) (lf 68725718605853)) (node (node (lf 1433735) (lf 3375401) (lf 1433735) (lf 1433735)) (node (lf 4094009381) (lf 15705112648) (lf 4094009381) (lf 4094009381)) (lf 1646665) (lf 1612349146651181126)) (node (node (lf 1302679) (lf 3178845) (lf 1302679) (lf 1302679)) (lf 12550824083) (lf 6376005711) (lf 16980484269)) (node (node (lf 8117414157133615939732) (lf 1089553) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178124558541550665754) (lf 119311307415701) (lf 25233924152))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 31339370061861) (lf 16912621692) (lf 31339370061861) (lf 31339370061861)) (lf 1597507) (lf 1135028616763703500)) (node (node (lf 1543675923) (lf 3391797) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 138553095848026) (lf 3288719403) (lf 3288719403)) (lf 128107132035269) (lf 15638257833)) (node (node (lf 119307817394325) (lf 3506535) (lf 119307817394325) (lf 119307817394325)) (lf 846776247694688404) (lf 14966972615) (lf 140203907735783)) (node (node (lf 12819095707) (lf 15435874309) (lf 12819095707) (lf 12819095707)) (lf 855786745484361882) (lf 122060287918230) (lf 8523833403))) (node (node (node (lf 630801) (lf 3490067) (lf 630801) (lf 630801)) (node (lf 128104984289445) (lf 102265856147496) (lf 128104984289445) (lf 128104984289445)) (lf 46734143692867) (lf 14967070879)) (node (node (lf 29138736029715) (lf 3547567) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 139654889193596) (lf 16040452267) (lf 16040452267)) (lf 129207314784459) (lf 136904835670185)) (node (node (lf 120407194837147) (lf 3391859) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119913) (lf 1728595) (lf 9372026984762097385646)) (node (node (lf 2885984291) (lf 10201653272) (lf 2885984291) (lf 2885984291)) (lf 139100906021045) (lf 51133398278171) (lf 140754468700348))) (node (node (node (lf 1679533) (lf 3244315) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 131953475846196) (lf 102816082649251) (lf 102816082649251)) (lf 43435608825923) (lf 6913024067)) (node (node (lf 117110136316053) (lf 3162443) (lf 117110136316053) (lf 117110136316053)) (lf 16174686381) (lf 7315628109) (lf 1639378441399271468)) (node (node (lf 2214830101) (lf 3473789) (lf 2214830101) (lf 2214830101)) (lf 16711622837) (lf 1744981) (lf 9445818464107210014896)) (node (node (lf 10773096719422698307588) (lf 1917063) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 12819325103) (lf 120410684874907) (lf 140754603065566))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26ac413887d02ae0e5c5cd4bcd8c921faa5e5c63b0fb52f264ce89950aea1974302860b0b8a072440484570a0e14e458284ea978f1e8c5e0c7cf1743259c44ec97b12f1000e44e89cb0006048c0d5810b00c200044c9810d10d221ac4368823104e20ac45b887d10ae055c5d08158977f17243d94bbd86ee2ef25dccbb9177d2e86017802d00562e844d38bc7137e201c4e9864d1782201c4e9899d132a266c017802b0052264c5a98bb3046a08cc2038ae70152146424d80950b8217244db8bbb121a243c41f8835130a22843fa82c5048d201e1b9881308120d4c1ab8797046a201a5e3c9a70242018c4cd802f005a00ac34b8bbf13a619345e289ab060e0cb445e88bf107e20d44c288a10fea091c392873105e12f161b9899500520c3c5a98bb305c208dc01081eb06720cf41f38421020a2f0e2e487b0978326ac183832d117e20d4450824c977f072c4ca8373102610241a9835708760c6416a823697430ddc5d089bf177b08b4364835516de12645714ba1933600bc01689931772274c3268bbd13560c1c19688bd107e26143fa872f17412ef64ce8995133600a44c98b53176608a4112840715ce02a428c80950e621fd44c2883f121a2eec4db8b470b9214fc2e04bbb806200b45ad4bb986ee072c409840906ae10ec12c87ae976f0dfc3d74bb58ada17025cec5cd0f59227600181230356042c030800113260434435886d104e20ac43e885702ae2e7444e89be975719343f7489d913a2eaa5d9c30f06ce0d4a44ec22d173226ac183802f005a08b444e4b9d973a2eae5d889a6973b2e74182830713560da41a984091756274a5cec36f1756274c2048353061e2e744d54bb1805e00ac5d7c52f04992dd65ba88a4975b197c2e24bab9336264c3d08965107e26143f787ed0a5a2e825d4c2130671201e4ce8995100e199433380a8900f26744ca85c509361ab4054840d100d2e9e59a8328974b139c3054ba3895a26ca5d0c731012922765cc889c918f20f44634b9f905e243a44ecb9b135520be41a858992ce1e82163c3eb010108865c287a080070b1c4d38219024606ac0858061000600044c9810d10d621bc413882f10fa22740ab815904421f041668b9913560c1c5ce89cb06ee2d5c1ab88bd118a20fc41d8985122a10242c487ef13a52e76017802d17371e8c4b3897b117e0cb25ccc30f06d20d525cbc83b12292e5640c87b096e3204c40c8b7097270cb45c8c915126623125c7c8f5171b25ec4874b8b8f7e274a5c4c7a5170f1fb45c2c9651707261c4c24b818d3e24e44b24b7f92d225ac4aa4b7d8cba17125bdc8b102b12de630987ce96ef23e45bac95912d92dce41188ab04e12dc64e987b7139d2dbe4ca802916db0c6c18c80269137258c44d4b6b90322da61b987ae96cf2d5c4d548ef873a233641f88cc8a3b26744ca837306ae101c20280a8864f203c3ed42c7858e086409181ab02160184017802b0002264c086886910d621b44378823104e20ac417887d10ae2274477815702b21f0428e89cb16a626ac5ab88bf106a2284193825096af0c1c484c02f005a0cb2453c3730f610c9e10c8b5313560c1c4cd8993058202544848327107e229c1fa837306ad242617481cb07820f1c4e78373103210f2453c2e9039623344c2839d07820dcc5b4843c8bc3124c5ac451d933600bc0158993114e087404a851d04a214be5b388a48a3b22dc3d2896512d225b441f88371072242449688f90a3a26cc031899b05e2192c39385490ce61784307852f136e11f45ac48fb88ee1332453c219006200bc01580050006264c4df822316ae024c16089b3090e094425688fb114d2da6409881d13a6271c39587ec91f720ec47d4b67907225b43d14b658e121f725abc49316ad2d8e1bf881d0f5d2d8624986b296bf0254243885711db258c47642c783560b1a193c02f005a22f44b2832713562d4c3d189ca96bb0d9c5aa42c7858e018c0018001132604344358827115a09c25adc5610b192d662b685c70b812d5e35e86b2966b1e8c2f1cb35117d1626018802d0c9219b42f18b470b1226da28ec031005614725aac3e9087922c6440882f116209c25a9c30f06da0d525a8c80f07d21f7228ec4ad0a3a12c25a7c94b11612d3618383c706512d2e45e8939930e24e22cfc4790b3e0cfc1f38b4987ca020259ec50716792d1e2b685c90b7d2d16348868f0a261c5c0404b438d221a3c289847a967f150459f4b41850a1bd259fc2e501512cf628487da967709d41dd4b398e8a2cde40687fe966b25ec4b34b3392b224f2598c0dd0b152cbe1948b2d83f21a4a595c4170cce2022594c5730f312c9e06e832c964b0ee40e38604964705b43024b2188260ee258fc41310112c7618b83b896371b943fb87dc96330ebc3cc4b178cc619840544b15906a243c2c54b1381c6162a588c83f12192c3e349868d0daa085a586c63701012c2e18e831f004d2c2637686f5057214240404b0788260eda582c7510e9e02a2581c855160301b4424c82710912086410801295ff139c3794afd802601b44108973108d2bee4b9882095f31c44387808095ef1394330860095eb0c441e983b895e7124c2de4af180260254412897510a92bbe42a809495db1f2c575c83712f92ba622986ea95cf15dc2bc802695cb045c2e04ae3845a1aca570c035019a06340b780970101) (q (ReplayFast.packedGroup 6 0x163448a883b118a0cb44d5837f00522c144e9882b17d1000e5b888a68003042c0008123000614761ad87af0a3a30644d5451d86b61ebc28e85cd136617244db8121006200b401589950b22243c41a88f5096215444e386db0d822f124cac60d0c4622a44e7451d86b61ec2001c0030b9217344db89b3006200b440c881d139e271c3118c0e800700c40168819102620744e789d3138e000c4db86230b22243c41a892b0cee19243268b1680070d6c018802b0ada2d1c2e086490f6611f400189b30aa212b433d8c0d11ed000e09086c70dbe269c1ae8bc513550006000810b0a3a26542e489b700060fd4014c029122a20ec462837310562c6c5b389ae80532674018802d005216443068623139e1f7c3ed83ed07d61c7404048078f261632001c5c9136e2f7c4e98003100e2ee25efc5c9136e17344d98031005a00ac0018bdf0b222434487883f106a261447a87ef0c9219bc32684a9137611f42ba85c497bf00bc016860d0c46273c3ef83c107d20f644d589af06620c1c41bc8c1073e20dc4684003806200b4015813510e220d448785910c1a188c4e787df07820fa400149958a3a229a44fc451093914760858031005a00ac28e85c90b9a26dc4d98819102620744e789d31842271a28ecbdf07ea042c018802f005a00ac40c89cf0a3a26dc3118591121e244441a883710e222844be81350f9e072c1e083730f6610cc36a82e904a2269a28ec81d138e204c4e98819139e26744ca8031005615b45a385c10c9211f429f889f1366154425488f7106e24b4339860d0c26168c4dd84510cbe127405482350a39227e5a3856d0b8214fc3248493113e26fa5efc10b006200b40158819102620744e789d3138e2f7c2e485cd136e26cc610c6230aa21644487883511ea24ac254867308fa19243268c210b892f7e018802d005630ac4d9855117be26dc3118591121e20d447a892b095219cc23e86490b852f7e2a88031005615b45a385c10c9211f42548bdf11e530ae3698c2986e61eca613c36d0f65309638a808091530fa43ef483d907a22a25ebc7010f01227e39287eb130a20fc44f83730a3a1ecc10c8bd698471cbc3f548a392d6228a58bcc210b7d0006085814f162e0002610c5751375307e23b868c983b1c643c34bfd8e322ff260dc409176530661ae8c1895d72bac4604c198daa269a5eccaeb12212e6636a87ae96431aec4df499b8ba621f636987b290570ff45ec4827845a1ac2002c3171641000e3f889aa8003000c0d5810b0002264c086886d1056215c002887d133a26544cd8993104e0d8c1b089a713562e641168229176626fc204840713a602a428c80950e62305e3f68c15930a20fc4b2879c977b1d4c3ff4b8f895226ca43ec3f510fa0d6c1b08353061e26aa43ec003104d21ae24986ae904f00b40158bfa80c308b45cc400580c206ac0008993021a21ac413887d02b2055c001810b006200ac4e5800507ea0e4c58d89ab0fe20d6c1ae89a7177a26fc60a87af0f621b7c36d85c91366271c4db855117762e3c2584c159032204c40e89cf13a6271c32686130e4a19dc609c7eb16b72e0c49447f1805e00b40158135066201966008870800b272c03081ab0002264c086886b104e21f40ac815710da20ac42b89010006042c018802f005a2d6c1ad87f10f6217244db860f0ac21644486890f122a20fc41a883b123224ac462800513a6102458d835306ae26ac182835d065e1ebc4d383c104b210d2002c065000a19342f286750a361342608c2e10151303e2c88551122219f4606c83712591fc64cd89931032204c40e89cf13a6271c32686130cee24a441f89850fe21cac396809496232c444c24b5b806200b4015813510e221cc41a8837117e243c4968b5713562c6c6068c030b922d6c4db4c0d881220644e989cf0c9a184c33b4c0b90ee20ec4b787a098131944603c67b180b14843f54bd7805e00ac36f8bd698070dfc3d84c0192f622fa5ffc2210fd52ff638d808097f71e8409a8bf992de2fde4998876970f1e7c3928b8697eb1c943f646d98db21eb25f9c79f17e320dc4b4487b92e621ea5f7c7ef0a5a1fb25f6c3110771215604a815910aa2fae4ba887c962f2c5c20483fd13a62fa63df89ae962f26744ca8be9139e1ee43dd87b7137626bc4e98317077e2f8c401835905b62c5a5f4c99d132a2e8c4d787bf0f82274c4e189bb101e20044018751162d2f9e5ef88bc97cb135422c4be3862e0d4c21583b897c32ecc4d54b858f422e143f74bdf907e26143f74bdd87d20d9c21b4bdb860210ea5ecc31706a50cde19b869297af09344d34bd584261b5c3474bd388f2020258dc30f06da0d4a452c8391149000e00181cb029e042c4ce899516362c144e987bf0f7a26bc4dd89c308020ffc2ba80a91793196c272860a960b26744ca8403081610344d780a90f7619944e789c3101e2c143ff4b1b9636274c3df87b7135e273c5d1c3d916392c6e5e489bb0f821ee44d789cf13860f6440783bb10062c6c40043978e3e0202001c00307ea048c0d5810b00c200c4017802d005600044c98397021a0dcc5d9886b06a626ac41383050f2e2dbc196887d117e23140ac8835107623d448a8bbb136e17242e0847d09162e8a5e8c6230b212f3e3648b9b87121eba1cbc00307ea048c0d5810b00c200bc01680011326272c0868bb310d6) (ReplayFast.packedGroup 6 0x252c44681d08b27343c52187bd0c9a164a498c3670865164e52185930c1a171c2e48a23147632943eb80b9016e206c51b8cc1125a24c44b5893312d2263c3d287ef06b60fd42194ca5948628ec5098ced017602e405b860d1a26332c4b48a3712d6262c3f587ef0e460fd465287829a270d843d04d118e261e0a687c83f1a113436496867c9a1730343d24d09901e30d2683c933126134162b68af29923008c0b68c90993f1ce440443ab87560c5c1dc8d05193e1e62682c5f70f31340e5d087d08a3b1e5c2738aff076a182a1d5c83f13b601cc03789a10fae14743cb8b0b0756191430584e7146514763eb807300de191c28e86449a03157c3cc4cff902602e405b840919fb0dcc21d4cfb8f760f1c3e74cf980e601bc3224cf78826200241ac83512f21f2a67ac73914652bee0098afb110d33ce39287ea930b26144c3895099c31d7c3754cd3878210ca41fccd3147620fc3ce4cd196e21f3a58ec7cb16e21faa41fccd119c228fc52187b70c92183405c80b70136025c4b28967107e20d44c289790fde1f3c1fa83c10cd210cc2f9836714360f1c58e4cf195da1e7a677cbf312f933b6655879899d71c94674cc150fd5334e6688a4319c2334c2b686490c1a026c04b83730cd217c46548a3f0f6e02e405b8a1b19d2261441f89770f9e0f041e3843307fa287a674ca3f0f6e02e405b807100de1fac3f7872307ea28cc21986f507e60ea43cc4ce7913a24aa672c0b7016a045c671c37902953386669809b012e18cc3344cdf804e336618c879899a3334c306864919b228dc03780730cba191466f8a3b1996288c2e3856d017602d466884770989334604d8073091613a46684cdf901633762e488a699b703e419f4cd980de01cc32e8645101a327266bc11717692e3e2e88b8e963b2c7450f4cd5817602e43c287d30f01334e039806f0c8217c42ba8caf19a328cc04c80710e121bcc3cc8317199f0c641434ccd8d761d7a665ccc1199330343ce4cc789261b1c2e684ca998b17343d94cc381d20cb2660c5510ce524ee4b5893a997f1c0c3b04cbd816e02d465dc11706e2052a65cc0e9196f319c3d14cb3816e02d41ad8361196532d63818a329967284c08b814a996301bc4d08117023a04125aec0b9016e2d72657c07300de191a632c80f18c932b603889a103de085a655c30f1435327664e8a3299530c3c3cc4ca78f761f3a652c7d908713036606896899470f043e74ca186c61e8a64fc09700de03640b84c9d817602e439c87030f05326e3918780993302e405a837718b1325e1c187ae992b08cc35b4c9384661aca648c4eb0c15323e1b6830f067132362a88768991715443b84c7b817202d463d4c898c1a16a2643c6f70fc132162b1856515f9320e1898315004d320606e833c98ff27644ce80ab01c2039c57e4c7d87820ce2412c97510492c0e581809498f70ddc1354c79870609aa632c0b9016e319263bc0e5065531d6324860498e7211c0364c71817202dc1ad8c6f87fa10ca576caed12d131b62018438904703a42c5482190462082635c3f5078210e2634c79d01d2319e4b78b970b153196204843a98c703a41954bc98aea2f22630c0950e66216c493894c98bf25cc47f4c5d8ade18125e5c81b18ba0b1c38c8bca98bb1f7c3ee863d17f9316e1b78c59845a09a2163c3ed058d315e287850b0d1931563a182310d61314e1b7835098a32cf42744be189362f82627c51108f531362bb84990d5e17143a18741023e02a2624cc450e3a1c7c6244c4b988a1c6c38c8c49961a0204623c3ed0fbd31163ed87dd07d62c32621c35d009604d2620c5c9156930fe3268abc987b15d430586010b8a034c31c816e987716fc25c85c4987306dc0e18438961b18e45864c378ada11c424a8458986b10244014c3387d20cea45fc4910d5d228645088be976b172c5da4c3184320932617c301086930b62358690985708941aa4c21921e20d460cc9670f39303e60a87ee980b2fc43ce48f992b223e25f4c30f06792f964b6879c97c31d043574bdf8dee1a325edc2190d6d2f4611983548b5711dc2d54bc5971a259a5dcc2b501012ec61bc87b0971f0e143d84b8b84320d525b8cb8312ed2d9e2e887b2914325ec4504b1b96221faa582c7090fc1236e04a83fb10b2252c46d487784321a9228ec56f0f31000600089cb0216147443b835b06c226ac4158bb3135e2c145c548778002272c3d0851d021600044e5887713a62c143c6802f005a259c41a88bf065a2f8243bc78d005e00b43de89bb0f4215d44b38835117e0cb44d587bf135e20be18887988a3b042c00089cb0a3a0d84417802f005a22fc5ab832d135e0c1441583fd06de0d644d38219176120ee24a846f17c9147600089cb021626ac5d9840913a60c3c1b3835507ea14741b189a7045a26fc3ce8965107e26143f68725138e270c10986d110731c04347451d8002272c08589ab176610244e983f5005a00ac3d0896512ce25b44b7883f106a20e441d8985121e23e443b87ef0a3a04d258bc51f180926561bd8bda924b25cc492491585ee10ca42ec031005a2f42419c31107a60ce228ec031005a00ac324866f0cda19342c889bb136e15d42df85c50b8e11f45c74123812a20cc42e4029878e0e7a001c5510cf50006085800100062dc428e400396e21e343c58031005e00b400185c9136e))) (q (ReplayFast.packedGroup 6 0xc5c6bc4de780a6052a6f2c4e50c01378e27286f29bc3126c35b4ddf8e061f726eec77f0a6e1e1a6edc4e50e961baa573c3fd15cd25e64bc87a09bb3014c0a64dd78dca1a3a460c96b11813756108868e9ba7062c21b4dd188d611626e7c70b0dd61414346497992f2259a6e6c1c10771372e06f812e9b931c1438380809b8f2be43ee4dc584fa0eda429c8530129370e15682889b8312bc258844108cd36fe31483cf0f9d36f632987ee9b7703941e7832a9b73061c195484f80da249c4274db7980a25526dac6f70d2536ce3098aa892af255c4ac892e9b6311f42de4daf8f6e1f32412c825002536b6085847d0b852126177806d109222e2472c96311c936ae14183b691c725d44714da987b21f726d3c0cd031a041a6d2c3d9103d368e0f981f1076d36863dc86130f9525e64bd89790f99367e3a488089b3b1c8c4044d9b8a121c826ccc285076d327618f8c9c9b2f19744044d958aea1e626c9c1b50316076236dc6db0f5d36461e087cc9b1f1e3c3504d8d8dbe33126c5c4950b793626271845895cf27cc1b7831706a226e41128ae70f312ea61b7831707a62ea26c3c76b0f9a361644e89529b0711d43464d81877e0edc0c78b089aff0f4c2194d7d8dee1dc2612c717184935ee177809510a622da474c97311d135e611683509aef08cc1ac4d758ade18cc3ef8c5d0c020ae40c78b3d01012d764be892d0c522d743e74d738a821e026b8c78d174d35be31e863b010135b6215842106a135ae19e8339033204126b4c40702260d4a5a1cb431acf00e4348495f92be1e526b2c2070d1d30460238c109ac7104c65f4d618e8e10544004d5f8e8e357620c88009ab700d401c85a69ab31b3434a4d578836200a032c065065535562b685c90b49354e20d86671005354650380a89a9b070c2e2485392e6214a6a5c45309d5351e01a80390b51351618383289a83202c3ff4d39903a1e1a68dc7b70f9534163e587b719fe290a67ac30f067533b65ef87ca99bf1c045194cbf862e0d62641c9a113b6320a5ebc0bb01721cdc5eb48fb8ba623ea488c96b122130f63db8834927b164c49e85750f32276c41f8cbf012e268461e4cbf907e164c2ba8d4c90e725ac4394cb59a8a2db422b860a995f204c3d84c6b903a300a4b4c7930b1524f649e8a3b0b2615d441f806f00e6191c2e48b470b7a17241b987b319ca04742ba86bb11f601bc4d089db0136227c2d38ca9020523de4b588f6927b24f44b4879c9617171c6824969947e18346358a430f6e259c4bd89790f9e0f043e586f712d225ac4c585930aea2c2c6a08a1a96171edc05c80b7013201c44d089db06ce10cc1fa87ed0e462c2c5194b5d830219da585c7990dd61bb42738b0a927b164c2ba883f127a17142df8d4b18d6164c1d58a370aea20fc4ed809b16ba32fc25d8d4709392d761d58d38927b0eac51b811d022e284c657847d19be206c51785930c66289c3068cb516ba1e844b68959127a1a7c3c78d1a99bf164c2ba8cde995f28cc2c98575107e33b2635c3ab146e33d441f83ab146e20543ff43ab9466164c6578633147e1d8c3cd8575017202dc30687990756290c40f87b70f3a259c4bd89790f9e0f0421c834308790eae1d58a2f107e1d24487c40910110eae2c98caf121e171c51185510c6628fc2cd85750c1a1e744b3896d12d225ec4ac896b12f2255c4c58c6b081220fc05c80b70c1a20241d58723143e1da467d87bb0dee286c3e783c10d2610cc199879898d728fc3b1879b017202dc521881f0f6e1c943e78c6b0fd90eae41f83ab1005353e04b806f1a8532be2c98575107e32bc6a6cd490aea351e22b8d470c1532be41f8593195e28cc2ba8ced812e26844ed8cec9a9712646a4c79916db26844ed8b6c9a8f1e646a2c09700de0c5c6a1c31b02dd30f661e8a3299db1e6461ec5750b8a047418b8319187a139c013490f8b2615d4306890f19da15d451f8cb30f3e259c4bd89791a8333ec69fca1f1a4b0c5c3cc4d0f8e461bb266fc9a113b6337a67cc9a113b6320c3cc4cd5870e10ca487c5930aea20fc2df8d0f1486183441f85930aea18cc513879d12da256449e896712f6243c4d089db022e04742de8a1308fa33545178cdf8932337a66ac7250d3e1e3c2c5879901d232aa64ec0d30771164e03780730c8220fc2c9860d145633e469f8a3b193a28dc66a8d09148533563268cd5145e1c946924cd58c9a332c6828a22993b327440d8cf8993b34fc51d8cf91456335464e8a4299ab1ef43268cb519d132fe05d80b90132026c66a8cbf0f0d33f605c80b707ea33f269fcd3f0b26229a65ac0bb017232d269fc81919f134f61fa83509a771aec35848fb8da623ea69cc81b146d34de3268cca91f702ec05a88fa9a2302ec05c8d109a6b2634699c76f1a6325644ab4d2f8f3a2f142c34d2d813601cc01281ed09d21bca695c6cf183d34a636687869a4f1934692c7bd19d1348e2b685bc9a43084c68fc6bf0d21347622d85869a372d7438987dd19720fa450d4b9f973e161a68cc70914652d5605c80b706fe2d5268bc6bf0d19215e42b809495db2bb43ce4b8197021e725d0cba10f39345627884d09a171ae43464b5d86c22d7450d484780da211c47fc97311fe13422c9ca2b00de01cc32085930c89333e6858cc0996b1c8c65a878296172c2c66745938b96164a652c09510b2) (q (ReplayFast.packedGroup 6 0x2b12751c5a301ba1a1419583c10fc53a1674287ea9d43341c3394e9f94fa3a763918e969d371c8c74ccab91d2f1c24748c6eb0fb61f7459e8e909d2b1c946098cc09d271c243ed87dd0d1a1444748c19d0c813a3e074860f0b153a36366868e9d171aec3698a9c9d132a7c4da8a231cb53a1e35d8b689d0b3a043928e83959a28dc4e48e5a9d0327045178e5b158539fe35d86ae9cfb07f46394e7b8ae211c422c4e79916a306273bc5511ceb0bac3b74e7387f239c61fb8b029cdf0d7c3d04e6d939a28ec72d8ace9cd726f45158abf1cb62ae2734c15515f9399e2eb8bb09ccb294c50989a51cb502fe18386150c2231cc1e1832f1a8a02fc1ae80ec9cc70ba40e5843a9cc315442574e5f93aa290c72d8ad29cbb02cc057867a9cb7392c31e863b1cb32be472bc2c70fb93956515801f003600744814e5388ca004c4734e5188ca23fe47f88e09c9f0694062817702ad39363df87c11581392e3ed87df07da2be2724c319046d391e0e88831111924060e884d112022232722c88703a1390e2b0860f0ce619dc58b884d111a07440bb817f0bce162c488891c9c832fac5774e3f8cee30243108b029c7b1efc3de8a8a9c77169c22885c09c73184c55e4e378cca199c00f45358a6a14fc2654e35850a3602719c9cb140a28e456a8a570cee19cc0e781cd1c63153c2a48b029c5f0404716c3e7067538ae0e081709c530d8c02582509c4f184c5604e25984a0204711c4790d25388616f82e303ed387e11886b69c3b0a146e486ec9c3737243754e19814e14ec70bc6f512ea0a1a70ac7bb151d384e29f853b08b1384602480450b81383e3dc8ab89c1b184c55c4c37838205ba377c56d08e2168c6fb85150a0e01fc3778c37050e028c3344d67806e359a705c01913b637e2704ca5b14e22a9c703c551009612ba702c5430cd2028c0e2875f0d4e1702701c037006a0cf2700c3130f3137fe334849d038a17023bbc7750eee1baa6fec7bb0f6e2a5a6fdc5710f31016605a80589bf315bc23884e70b521bac4ba86090e162b82505c02503ea13a437a4963940e282c4b149e78dd614ec4f34a0b94161f2a6fbccb50c8a168a6fac03908e227ea65ac5a70336168a5d1c3151651276e41f863113b5283e08e835294171f341e3861314f1281e3dc87bb1515280e18182b3054e1bb24ffc613120527ee022804706ad27de01b8035068127ce02480470d6d27be49b81f106a127ae3cc85a50b460c1406780dd08e20cac18c892093cf25ac4f1c6ed0d2625ce0f6897293bf15bc2d385a50a22276e2f8863512ea02024b1c96315161ee43e549a18ba6266636387b2930f0c6418d892692f7139c22c49758dd60ab437a49738552085a4b5cae908f213a437549638c262a2a4b0c67912bf255c3b8495d8f2e32d2013c9c9004d252e4dc894a928b27444a24937939a24da49ac9d5126924ce4e28932924f26d44934921935a248248dc9a5123524664e08918921726a448549079362241a481c9bd120525661fe8ba28153268405448dd93422372021c03300850166019805880ab00cc02a40578066015a027c0ad009d0136056804c80a302b4028404f8076013a026c03b0099014601d805081532664054401f803e02a200ec01d0151006e00d80a8804f280c013494b93e6009a4a2ca0b004d24de5038026926b283c013493393fe009a493c9ef004d24864f380269237277c013491993f6009a485c9e3004d241e4f58026920727dc01348dd93b6009a04fc09f004d027604e8026809301240134047808e009a021c043004d02860508026808b0114013406d91ba01b2009c8dd002502564938094909b252c4264831929620c2416c94b105924064a589029053258c414489792c6225a436c96310d921964b18864908b258c422468392ea1a0a2b5c9750ad5237e4ba894491b325d449048d592ea2402456c975115922564ba889490c725d443148cf92e62362455c973115521a64b988688f2b25ac3ca41e992d607a245ac97b12bd22464bd891a911f25ec467485f930e217a42cc98710b122164c389188313237c0c4488391be235243cc8df10f1032649980c88a03256428042a592b20a923cac9610f29217e4ae87948d0724d4341485b926e1a0a2b5c90b0ad514064838500854b22d415241e9912207a242cc88f03d10626442818890a3220c0c440c990be032204ac85b0129213642c809480db2144036484b909601b2418c84d00d9004e4188012905b20b400948299052004a2cfc0390b3d313600f8c4c992315f46484c4b9036312a5f1c41317c537ce36a8b9a9aef0c646bb4d6986e235a2178c0b105e10bce05882f283a302bc0e840ed805a03b2177c0b105dd0806017820083ff00bc0ff410d807a0432111c03f044512160208484890f0104243446580621192233c03108cd013e015804e809b00ac0264051805601426f8c7b70fd937be3698cc49bdb20646d44b5590322d52672c5d119c92f5e35c8bd6913f012444f4c4f8072313a64cc6c91931157605d855c893b012424e4059808601622acc0bb0ab1156e05d855a820700d40814105806a0412083c035020d0c0e05c830280ab010c02a40578086015a0ecc0b703b12cfe0248b3e88f700e423d4109806a042211bc047046d085e01b82169b2702dc6c94da7806a369a6a5c5051a9537ae36a87b29bd3) (ReplayFast.packedGroup 6 0x1a663d586bb0d9a12bc21e8acb15b21a64174876e9b5b296c53887ad0da61b345538ad9009638246d681309d07183c2b083071726208c0fd81fd121a2e34442885f1256179c2f2867302a2055422784ef15f9250e05f8e4d1d06250c1af8e9b0c9a194c3288aa9137627d45148abf0f42259c4b2896f171a30045c18d071d922bbc42b8853110e3a4c75a8ec71046161c2c580eb160213d46284ec78c4a18845804eb586be3a761838eb49d272aa451489f513760d7c18385630aca20a40fd832d1a8a03ac074858307860744580867d0a96153c54d8abb0d9e3a4c55c4e9b9d060d7c74e87a112ce25944b78b831a0e1fac7638e9b157d3b1e3f783f707f239744488b8d0ac2183c7588e430bca161c2c586770016023427880eb12013a76741835f15661e844b28b831d393a5e3088b00928739344a18ab3157e2b6c3268ec70fde3ac474b4ec78c1e15844c5891110463a5e73e8a5892870c1c72689431d2e19343298651155226ec4fa8a29157a3b24577885710a6238c4368e7d149e0d740748ec71d9a3abc41181fd1226245c47c88c706560f1463988a70b9a2a6c02584631d9f152c2584ecd81d20d74183866d0c4a188463983c303fa0cc445e88c510be2e5c5fb858d18863b2e22384649d8f1944329864d0c92157c3c785630aca27d44dd882503f60c1c1ae80e9065a3b1c46285cd17ee2a6c025810d02613b261fb8e9b0fd93b1e51489f513761eb42df85bd0da61aec085847d15362adc02587850d4604c443c89409d3307ec0fe8c849d2f39343f587231d2e3a62762c32d1d772e442c84e979c9a1fac3918ebb1d2e2b3a761c5c10b7e126424a8669014608da75dce4d0fd61c8c3f78e9d1d62229c2e88e9714a53ac63078561060e0d740748823121a245c44288c70bce0e4c1954eaf86ba2e4e0748b9310453a763f587231d2e2ab24a1c98911220e3c4a18ab1157a1584307864d0bca133c5678e970e121f743ed86f3033a0aac16f8641050e14440f6869292872634698898b1d3a19343298651155227d451489bd14563abc35d86cd0da62adc55d8a9b15721c942a887690ede1c2414e82eb0fba214c163894309da1bfa757ca2913ea26ec460887312220c1c3d687af0ba217341ad8a4f153603a4196832b188607ec0fe83c50cda208c2c88ead08c631ca74ec98f1a0e3a7455c8e930e121b3436987db15762a6c3068cc09d5b158c2b288209d5718847324e9d931e341c4c589111d3a15843078823114e17442e6867314a6292c2a88e930d9a295274eca2713722ab47498e4b0d9a1b4c74e4ea39982295257dcafb03a13a763068e89955e330454c4e8394de29943268e8314da30543f587231d2e29a2742c117028d3a0e532864d14c6183c2b08a691d0624345c18e9d0fd53a0e74287b107163a0a742c5d11d07162c0748a449cfb17445d845698ad220a2736c441090d39ae2e487ac9bff28b44fc8b029a2315b42e586ef822e16fa05fc0bf0dde19347354cb38ace22d2628c1d10cf91e1610e821b15e102fe05f86ef93aa290c7568ade817f33747268c511506282451e8a6f15b60d7c3c28ac90f3e259c4b6896512de300445288f917062fdc68387ef0fd6308c1fa83f907ee1c8c392885315de2b5c56887011a561c044e78a3d157e15b42bf838f154a02fc52c85cb06e2045c2e083530b7e0c64377853f1bfd02fe470835f00963ac42a2854b0f0602fc17486771cfa38a23c2cabf0afe39346598221147e1fac391886b0d5e1ac4552847d0936126410c82350466315c4a2879d0636006c4b68d69114a23e452c804b095e093c2a882e90f0a2b5a659c9cf147a282435c86bd0f3e2b5c552896d12ca25bc665855111f22e0c68386150cf6349c3f7872d0e560fe4429888711c207440258eb098a331444d68a1b1d5629f2628ce4d19663144688898b17e21e747364e818c223992688c6970fd63a1439187131a221df43bf82ff1ace3a02736c9cd14763aac5674c5199663a0c6284e658a9619ca628c6971c9a1fbc3f58c231d0a0fe41fb87231a221b3c7368e890f3a259c4b6896f1802229447c8bf71a0e31444d48eab14d131461af8b571a2215b46288d5b1795314672e87130afe172c6288e65157227f4025885710a62bbc4728eb10a8a152c3c180bf05d219dc1288e7d839e39f2659ccb31d07262c5f88ea2996732cc72687eb1cda1c8c757886b0d5e1ac423e849b18ae3aec7418e890aa208cc3ce896d11f2129c760c45b1d7f1a443468ebd856e085a75dc7130ef9315e62b85589d5f27045178bcb1d093a066b78c571d7932ce7578e810d721af46598e829d471e747364cb38ada356c1838e6d0f3a259c6008ebb0b463a8c23c868519663af616387e29d7718342c98ccb1d562a7a751cea30b493ae61b88eb7822e0d4a757c5cb0b8e3aba75ac3c303fa0ca205fc8630c2a19c4580813303fa02fa759c251049e07741114eb18ce618446e04eaf8afe3a0435c8e8318a22b3c4e18ab914d22a7c7538a530f3a349c665804b12da1cac30888f9095e12c46e08441090e23a44704c518e1231443ed85931ade166c01b86929d5b2b4c755c70918a235bc3ed4ea98ad2159c0a98af09d4f2b342a88a9e98a31c7c3ee82b505561a4c37686f308e214f462848478f2a17942f3867f09de146c0a888469d4b1aec3668e8b0aa2)))) (q (q (ReplayFast.packedGroup 6 0xbc41234f09815a02c41284f0784de0e8a111c22304913c162e786ee9e070b1416782489e030b2c5814eff860e177401781fb03fa3bf43d0896712ca25bc5c68c011706341c5f3899f1dea3be441687e907f20fdc71f8d7503a203a477b8b17184619cc3108e99109e216e45a858d088e216a77bc7a112ce2e3477b4ef5932e2764624482d8f4225945c187ef0ca2194c3f6896718022f9c4478b8d03f600bc183882d111e2e340fe81fb005e0c1c3108ec71d32213c57788b50e620b2c42d8447073a0c942c6499f933e02ac624482d9dea20b42b185871df7111c45a482d905a20a4440885702b23bea77ec9cd1476312277dc2cb07493be63d0896718022f9c4b28b83171a1fac3f686530ca20fdc77bc85310ae2bbc6398ec708c220a477ac56501c632da230c56308c2161a776c45b0d253bae2a584a69aeb221c44488531d8e346658b86728ef31de463a835d1dd633f66728a128ef31de467e87dd0fb60fac49e8b0d16d21aec36689c90e4a270267ecef31ae91de618387791a321fb467e837316d21ec477b80e9065a230c6988ef10dee312400a801700321b4c3668eec9de31f743ed8ef107d600dc5864eed939232344934d19931623046a283c116e71f7c3ee893d1de91de65b9865318ea0c1c0fc802f03fa34643f683f519fa0dcc5b487b11de21de43ef83c11dee03a419588c3118a34c45fb8c49002a005c00c8eed0da6073c62189269def31242e889a48ef3311c3ec8437086a0acc3bc8303014617440ec4ef18fba1f6c1f58b0d1ddf00e43494d1998ea07f40178b730ca61924183898b13122634460888f1a622f9c68c8eed189224f43ef8575078218140a78cfd073d311e31c8c469ddb1bdc4cb899f0e263ba44e44d198fba1f6c1e083eb127a3bba5b9cc75060e1fac4c588c11d3a34645b98d45065a0f0407487df127a3bae7758c4896e70fe43f5808f0106262c4608e9d17ce0c1c484898f1a0e262444781fb1de23bb43ef83c1073e0e740d186770c422dcc6394eed9dda1faa778c3070fb624f47784d19860e346467e87eb1de23bd66248ef38e122712778c98b11821f743ed83c107d63bbe1958b0d01d23bae73e89a49a3317743f5898b1312223c4608be7060e3bbc1e08d4506560e7c071815911023bac49e8d190fb53bae62481f9131623045f38307121200e44cf88310c423bac3494eef8fd61f7c3ee8eed8c1a24f4775c6f7131e341c4c68d31189200cc01c8713139233043b489b50a8a1b4c2e684cc9dd31dac3b482eb1c61397e13d86ec98eb26a450b8ae114d12f9e18383c501d60caa337c66f0f7e2b7c72f8ab48cdf02fc3378c7517ce2b7a773c1bb08713b8600f801b008d2f9e5f38bdb94de2b6c32886530c920d7c3d0896d114a2f6c7704edb865605e41cf4bdb94de2b6c1af8ab31db61c8c559856f15a21e6418c831b17b6251456484e70e4a1bac3808ad68ad715ac45a4ee58096093a770ca6f15b60d7c3d0896712ca2e0c7704ee3824a093a770cab31a22296451e8a090fda0fdc5778a6f15b630041af856f139e0c1c2ee8edb065a037c568879906320c6c4a2843f09ce39ec412856b093222d43408ac89db715bc0fc8ad10f320c6418d894508e2139c73d86910d26126424587010dc12f6e5858aa51a220c6418d8a59128a012c24c8bdb04992f9e5f38ada9d7b1a4434681eb1d792f9e5598a6f06be1e844b28b830fde0fdc1fc87eb12ce300475a896f1a0e25b447c8d31111e177451e8a09060e3b645f38329065607ec76d8ad11dbe2bbc611872b15923b5c56b4edf97d622b413883a31dbb03040ac4edb8fde0fdc1fc8a3d1412061c0bc817f074619e41388b17115a2bba5f3c7ef07ee0fe41e083c517cd3b66391856f147e27440fc832d01ba2b444b986f50dda137c386868b010218d42d44be78fde0fd43f58be718461cac5648ad715a23b5e3808ec897cf273c51e8a090bba2bbc4298b01110e2b4476986930dee1c045f38ad70396153c21c82e90ee13b4e7698ab29dab1c343494ed388b611dc5f38aa503a23b462a58ecd809612c2764c6b90d1d31d674d8c749d3f074433c4e9b8c661f6c2b78d471aeb3464624466f817e19bc6ba4e838fd62da43668e718d76396656b8725159135d666e8ab297cf273c51e86770cf613dc491c06d124618ba337c66f14862f9c55a466f8cde31d242ac2cb10a931d64dc8a27155a2b8672586370c723962337c307071e15bc31987df0fb60ae45f380731aaa19bc5708c7497cf18cc3ef87db057215bc6a38d750e121c74040818f033218242d4853b1a9519be15c83c11a8e17246aa85a30f6203740cc851306b602041958cfd17cd02fe72680bf0cde2a145418e8315021e7453c864d12ca2e0c7384e8394ee29e4307864d1d06263c6838dad9b5a2da2741ca790c9a39c674f87ea9b5b1b4c3668a75198229fa4a1c5610f42259c4b28b8d11222e0c2c385e70bca1fbc3f5815309e2149c738466f817e39344a18a7115be2ad456085610c1e19bc56e835f0f42259c5c68c010b0e36b46a283c116ca2b4a6d6c45b03f21a4c34cc70915a519be55a860f0ac229c45208a0d13a60c1c73e8a5b06ba03a45c988231d0607e44868913122e192442f8d3111f221e4463832b078236b42e68aa70096310c09881cb0cde042c34c8691168615dc749c4510b89) (q (ReplayFast.packedGroup 6 0x1f3437b8cfb0c4e0fd42ee8307071e045c79c87eb1e661c8c5808e9d052e231c1d1897102b21e8405e8ab1139a2b3c2e58d1106e21bb47058e1103e20d5a799c98b125a22247998aee9e730fdc1fc86490ca234445778ab116023cde59a8eb49e6b262c496888110f6213444386511e672c5c0e8867a9163013c4588a711e633ccc1af835d1e622b72799c62319f625f45f888c1060e0f1c3d0832b15ba03a4798ce7d14b5398e2318aa69163013c1c78dfd1cc622c2797c8b304e13cb6183897d12ee23043ca88cd073e0e740f3827100ce07f40ac80e3065d3c9e18383c7109a214c4408f2719f61f34315862d18e623be74e829711de22f2793c30712fa25dc46088cd1e520e7a458c307078e188c67d8977119a2e0c1cf839d0fda1fbc16588930c4633ec4bb8b830fde194432987ed078e0c1c466839d05960e7c4be88c11222177442e8b13116228544f0884d15de22040ac80eb065e162c0ef8f149163244458987ef0ca2194c32487ed059623042ee830711620d741238a1113ba3c9a795c0eb065d3c9e4268aef11023c9a458c7ef0ca61fb416588c10bba351474e8f2903f622c2449c6510ca6188c67d897d118224442ee8307078e3c6c50a89e110a62bbc4498beb1626056403380eb065e077c0ff4f1b8bba3c6a794c30717ce0cac07181589e37188c67d897d1182244418383c710ba3c6c1af8a0514722bbc5f58b131e4f05640758f25865e162c791c1fb1e292c4e2b28b129e37188c67d897d122221744c08d0712ee2e0c5f888c1060e0f1c3d08d4517ce3a741958a05147207ec07187789cc70e3c0278dfd1e360fdc1fc85dd078e188c67d897d12ee26044888873118223345c18d071cc63c8c252c37313c2269c50a879b060e19bc4298aef10ae23245f5886d06ca03a4411832f0b22159478a810d03be0e8c0ac8def039e298433e84a502593c8e183832b01d239f45224e639e460d741ad862319f62604683897f1a620fd473e8b690da61b3435d8a4b14aa29442a887250ede398c33e4f238c4633ec4c08d0712ee2e0c4be88c112220fdc1fc8307078e24246a28be71d3a0cac0fd80e301d239f450889dd0ef13c6e78d8a6d1e43188c78fcba119f53c7613883a29e370fdc1fc83f50f860e3c3118cfb12fa25dc4c0893b1706341c68c835b06be0d745028a3914ae3c64290c6770fd619cc0e58521086e10ec42982b1110e0fcc0ba81d09e3327341fa86490fd215d408b835306ae171418c831b13f6086423e84990d4a2b1a68cc62319f626046838977170625f45f888c112220fdc1fc8307078e35145f38e9d12120cac0fd80e30f42281451c8779817e19be3288d18817f214c3bc8aee809f02fc027866e9e1b38c43394e8394fe38fe3928a7a9a671b0c435466f8cde2a0a5cbc85315de3b1c5cb8f15196d2e5e07380e10ef331cc23088248cdf286c4d68ae114f9013e05f866f0ef229bc56f804f14b238fc56d80e906ba1efc4e78a3d14120c1c699832b117a23144668b83172e3c340fd81fd1d06194c3288f1715de0fdc1ce82cb0fd93c5e76388231e2b158c2b288249e1b03a4183835d0bba38fc56d8d33065623145fb88bd1706233446188a50f7e28f45048f0d073e0e743f787ed035e0b2c32486510aea2bbc5f58f13188604bc552810b0b9a16fa789c1af039e19b40ac85651d5d3c46062810c9e1b0fd41b9835d0f621734552804b1886398c1284ef9988619c42584d3381d21efc1e08d331df13bf673f849916853be61b98b690da61b3435d8aa515ae2b242a887250fda262c4c688731a62310c77c876e9a670fd41b98b69086a10dc36986cd0d760ba40e58aa515ae2b2462185510e4a34cc43a4ef983960ba421e4e3f81d20d743df89cf147a282418385dd071e344c4b3896512de30045c18d0717ce3a74195832d078207ec4168ef907ea0fe41fb87230fd23bdc71f8c230e56072c5648ad115ae10e417f82fb0e021ae437686b103cb07c4143404f94de013c1af81e487231924123c5750ba21bba027c5dd14de013c0f2ce7d15b5013e3d08967180204844e78a3d141231146a289cf147a1e844b38c011d3a1efc5048121188a3c2c1fb83f912ca2e0c4b78d0717ce35d43288aef1d8e214c63988411dee0dc41fa896d114a2e3418383c1072222d421a81e505d2091c2c38463009d31163d0896718023a745f3896f1a0e25945c187bf03f620b477c83f907ee1fa46ba43918f1e1e844b38c011d3a2f9c4b78d0712ca2e0c09087bf139e28f450483071e160fd41fc83f7072235d43288371022e3bdc1ab821910b11de633780bf0ef21efc6224c4781d6038c639884b1042211410d804f04991de63bc8c45948627546238c4515f22b4a63ac319063624d23bcc77918e9267e08b8f0c8ef3267c3bc835f1df93c3e2ba8eff0466171432d8ee09e1b173c24985c09dff08cc24d8ee09deb19ac253499f8ef20c1c2ee8c751dfe3bf43d0896712da25944b78c01114a2e0c683890917ce3a7419680e9133e3bd478583f907ee35d4328885315de210444388b718e63b1c0e8867d0a96153c02782f104a135d66ba81d11c7d3c2e18387a112ce300419680e901c63a745f3890912de341c4b28b8312da229444787ed0fde194c3288f031dee214c5778841110e22dc6398beb1d8e07440ac867d074a152c2a781e3009e) (ReplayFast.packedGroup 6 0x25dc46088cd1db53d8e4f88a25136e177418383c71ec63de47bb87ef1316262443988c1113a223c67d839f06e6189c79d87af0356068c09986d300962a627bccdbf15d636ea7bbc6510ca60c1c1e38f7512fa25dc46088cd17060cac1cf839d0fda037c42a4f758ca2194c18383c719f61f3431388ef1602213c57789471eea1fb44c589891182223c79d839e9eeb1cb437e48ef860e23ba7b9ca25136e1774558835f0f423dbe18383c712ce259444e8c01111e2e0c67d8dbf073e1fbc31386531e7500ae458838f009e37f40158a631ede33745364e658c4e39927b8c1df052609c27b7c5dd017a0d6c1b083f51edb2e845318a450ade26a467d860d1e7f172c5da40bd93c2269c50a83f707f20f1c05e87a112ce25944b7889d1802223c5c18bf719f636fc3e68d450c4e0a846e58b01109e3cfc3f540bd93c2269c50a83c70f42259c4b2896f113a30045c18d0719f636fc3e68d450c4e0a847a7402b91620e3c0278dfd017a33740154f5581ba0cba015c02b1ea30d747b14f4f96023dac5774f3d8d9a2da2799c6b10dda0b5417f8233050d02f6027838f1bfa22c4015835f15620d7452b8c07147228141ad83f707f20fd418383c70f8602f446088f71e7a25dc4c08b831a0e148430686270c523cca79ec38f1bfa0d6c1af835d156202f447b88c107ee0fe418383c719f636fc306862706ba0d7c799cf4f1e653cd60fe832e9e670d7c558856f147228144e58f511e9203742d18aa3065e116c0fe8243160212c42a38aee976b045c1a98bb506ae0c6418d85a308a2011a05eca57180e15bc51c8a051476272c1fb83f907ea177418383c7071e23444be898b16ba3ccc67d87cd0fd63cd430686270dee1c8c5808acf052e0e8c0a781591bf2317430480bd0dda14ec49b81f105020d5c089801c980f1924688402b805611fa4c8c9ed11070dcc4cd402b80563374512402b87ea177401588731146301c441803d007600fc0998373039610ec174824e91070f1c18388c1065636ec6a281fb1d3a24241fb83f9110625dc4c088cd1706341c79783f707f20c1c1e386271ea9220e1e38307118236ec74e8d4512120fdc1fc8cfb0f9a189c79d8c73109e214c4a386511eda0e8c44189911e7a1faa7b6c8c1121236ec3138c7311563d960fd82709e9b0dcc6f74c0791820f1c183832b0bba301c4c08d071eca3d34314817f0cee192466e8f609e9b301c4c08d0712ee2e0c46688c11d3a0c1c48483f707f23d347b5c6510cde2c5c3138e470cf53d4e44681d09e9b0f1c4608d4503f60c1c1958e9d1ea5301e1e388c11a8a07ec183832b1d3a24241fb83f919f636fc3138f3b18e62c0441888ab1112219c0e880ed000e214c32882710746234c4418d071322301a015c5dd11a225f44c58cfb0c1a25c446188bd118a22945fb8f4d005600f401d89f102621ed606e8d548057000467d8627078e1f346df85dd1b961ed2000c02d0056000409847b58fd60f1c3e686f70bba1a6c66e87b49ed3137c2ac4f67909e251c37e47b5955a0dcc3da469b87ee0fe44268aef11021a6a3dac7230a32308c3958aab155e1b04357877d0dd61ed428184b90ab1372e1fb83f9060e1944336884d15de1fc4440886f16020a5c1d181591e22372a7a6cf4d1ecb27c473389dc9e9b17744b888c3114a22f44be8cfb0c4e18341e387cd1b7e262c46883f707f23cd47a68f330fd63d8c34d8e6713451a6e67d8627078e1f346df83f9060e2c040fe8297053a0e8c0ac80c7001a003c42f86830d3609227b1ce7d14993d361fb83f9060e0f1c324865115de3d847a68e7d13453d861238a4c92e325f418389091e9511fe4b8897d17e211fc7afc7a1147111fe4b8897d118226046838977170623345f8893b11ee11fa7aec4770d293d6e08b81489eb30fdc1fc8307078e19447a9447f878e0c1c19587a108fe18a46dd817f14ae19dc7abc3711e3111fe3d083c71a8a07ec183832b1d3a17747ab860d0c4e11fa7abca0507ee0fe418383c71eab19bc7a9cedf15dd25c667d8dbf0c1a189c7a08971118223dc5f8847e9ea32ac4254c56f0b4911fe7a0830712123a741e3832b01ba2c041fb83f90f422ac4502856f15de16942d4845b08ee2a8c2a38f4f01be012c7a3847f09513d3e55885cb14ad3d0618383c7147228942b780ad01661e844b3896d180223e419580dd0b52116c23b8b6f896228824b8c30716de25c4016802b000224244628bf7026125c64688cfb0c4e0f1c6df83f707f217741838971001228143d0896718023a74797cf3b1e5d25c62ee8f4b118e25c44c588d1078e1f3437b8cfb0c4e18346df838f0f422ac44e6856f1e9e1fac3918acf1e820a446fc87990dda0c6418d809f050d3d064c587eb07ee0fe47a04f4f87ee0fe418383c70c9219445778f4d96020a5c1d1814f18b93d2e4688cfb0c4e36fc1fb83f9060e0f1c6a28e9d1e7607ec797c84f1e5e0e8a5b7ccfb0c4e36fc5b78a5713ba268c79cc3f707f23ce27a4c4770b453d1e6a28e9d1e8b07ec57e4f398f42259c6008e9d16022bbc3288f3296df33ec30683f50aea2dbc79c89f106e237d62e5811706a60c6418d8df50b452dbe4db85cb06e2045c1a98b6f1e8711c42d14f419602213c79fcaef128e3cf639586fc9e770c1c74e832b1062030444081589e730fe41fb8dbf1e6a15d44c588d1078e))) (q (q (ReplayFast.packedGroup 6 0x13c1af835d1efe3dd27cfc89d19f53dd61c78dfd1f3a3dd455e4f7f818a0d741af835b0056013c7cf8cdd018a0d6c1af835d009e00ac7cf8f7f07ee0fe41fa838f1bfa1f0c71c8a05147233ec4bb89811706341c2904ec38ada045c1ab835306320c6c76189fa9f3f0fdc1fc83f5071e37f43e18ed11b6633ec4be8977130222145c18d071eea19343f58f9f144a27c42904f9f8c9a24441fc83070ac21e542f285e70a4e113c0a889018b0e19dc33984f512013dd673e8a4e9b67188c6d94ed187ee0fe41838ab1157a38e45028a390ac2193467d897d12ee26043ca88851706341c2f285e70fd6149c227815102462134482888d09a207442778678818b00ac183804f078e0e3c6fe8ed1142a269c4f08a650c2619347ce8cfb07f20fdc4be897711822fc44428b831a8a0cac3f587a114da0dcc0628bc314c503162b080e30f2a17940f080c49da300ac1c7804f1bfa3b4476d8f9d137627d45148f6f0f422af47cf88bd118e2e0c4c18f750fdd3e7e7ce8a2913ea26ec76d8307078e0e3c6a28e9d03f639f45278f770fde262444e888f12c633ec1cf839d09fe1fc2768ced119ba3e7a722ce5d0cde19dc429817f1c893e7e1fb83f907ea0c1c1e387c3071e2fcc3098cfb12fa25dc4c088c117e222145c18d071212351474e832b03f61e845028a391f3e3e967bc80df1f413e8e2b685a69f431934337867315de2c0441284ef0ace17927cfca39140a193452b8f2786e214825f9cabd19de28a44dd8b3517e63d2a768c307078e3b447ce89bb13ea28a4554862319f625dc4668b83073a1fb43f78bef0596194c7934f9d8c26193467d8b710fdd30fe3118cfb12fa25dc5f88b830f4230fc3f74ed191623b4455486130c9a33ec4bb8b830fd62da435d86cd1dbb2aac3928aae9da30c1c1e3862319f625f44bb8981118222145c18d07121235145f38e9d065607ec0718ed10c9a15843f585e50f2a149c2278edd1df31344482806d13ae004a76ec4ef0ce53b46071862319f626046838977170625f448883f707f227d45148778916334645548ab10f6b184c7cc40c58a4e113c578402b916200ac5388ab5018a06ae1af835d1f3e2b72062c8b100562ad42b78a711482274c2ee8307009e0f1c1c78dfd0f6a3b6c7cb8add1da2230c45e88c5118e23e44668bf713060e7c1ce8cfb0f9a0a5c3138831110203147338a5b1df2174c553804b026604c40e68edc818b06ac06281589da32ad47cb8add071e37f476d8a4113a60c1c1e38d451d3a0cac0fd8f9d12fa25dc47b88cd073e0e747d08ed10fe13e8655a8f9f9cce296a7cec3c7060e3e6e19580dd19f618346aa4f97966a3e5c7ccccef19f53e5e1e383070656037474e8ab5071e37f476d8a4113a618343138bf30b52212c468847710ca0e7c3d08aa71e7603044b781ab034603b45fb804b02651ed6458802b156a15bc53885dd060e013c1e3838f1bfa112c56e87b512fa25dc46088f7119a0cac7338a5b1da23de418388c114e235140fd8e9d1482274c7c8884f074622cc7c64f959c122b62768c0dd156a31042d3845b08ee3b4455347b5956a29c42b7844b15ba0f1c67d87b51186231447c8bf7156a399c52d8c411df13e4e161824e836306c40d381329df318342d285a31e92037422d8aa700963be23dac60d060e1ed41954f91835a3cea225ccef071e37f467d8dbf0c1a189c59a83c7156a0c1c5f988d1148228344e9838f1bfa351474e832b03f6212c42780dd10ca22cc2d4845b08ee1e84553896712da23e47c880ed1e8e012c256844d089622d27c8c0c107463e36164827096f705f41cf48a183fa3a7414e88a104a1215659a832a805722c42ee804f071e37f40158b7b14c615bc42a835b1f1a1fbc4c58bf10f3a3e2a7c7c01d12153e361ad8f7d1f172f0c5364f7d86c23d466038a4490ab269c50a8307078e3b6c42a87ef13162624460889d111e35141958cfb073e0e7414981df0182189c4278831116622047be815890ab3b6c4f08a15060e0f1c32986511ea225f44bb88c1119a2e0c195839f073a1fb406088549ea3194432986491db627844d38a15060e0f1c67d87cd0c1a189c3358f010f4229b42e48d551cd6168c69180dd08b611f425b832b14c2230c47c84a69e030c1c4b389651802223c5c18d45073a1fb41508f0096f70e3c6fe8f5116f60d6c1af835d1efe1fbc4c4889d19f6183466e8f899f0a295a7c3c32f018203b27c2ca3b139a15bc6888f3f1f07197c32d84051aa13e0600e89369eff33747bdcc0714ad2dee7a885dd060e0f1c76d8f4116f623be76d8307078e33ec3e6862711de01943f7898b1312263c460888f1a0e24246a2839f073a07ec72e87f1909e3dea032ccfb0cda19243068307078e1fc47bf80ad1a2235545a38a1101ba042c03281329eff33ec33686530c920f1c3e688ef0c4e3b6c1838f751062001c01e803b110234440ac89dd073e04cc43988d09db70c1c1e38eda9ef73cec4598f7c9e83177418383c71e822dee4be8977118223345c18d451d3a0cac1cf839d0fda1fbc0fd80c10596194c5bd4f418bba0c1c1e38cfb0f9a183431388ef1e823dec3f7898b1312230444789091a8a0e7c1ce8c7303f63cec4558f7d811e09c27bdccfb078e19243368f7b0fe31fc468889a29ef73dbc7ba8f638f4228127a8cf731ea23d8a76dcdbf12fa) (ReplayFast.packedGroup 6 0xe3c0278dfd00562a140628a77025a337452e8a81182a2a0453c864d0c261f0c1c787ef07f20fdc4ef897d13022fc46838ca10fde0fd450c89e51e4e291a4efca790c9a1fbc1fb83f91502184c50c89e513560e3c4b187cf05460f2c4ef83630f3e303418649df950228644f289ab0355250e1e487cd052e0e72295c72d1ce913ce1fc83f715dd04b6015804f071e37f454284f30259148658b852b095d13ce0628cdd14ed04b6015812d0743262c5f882a4873310147ba42a58f3a2a02096c02b1502013c1c78dfd150a031453b8a1913ca26ac52e812d06c61e844b3896d12de2fc444e88a51a0e0a943f787eb16ba0fe41fb8723061a1834313839915de2c041e487cd0dee1bec14e82a114fa29fc71486ed14ea25cc367868e87332a146fe87eb0e461fbc1fa87c30a323024611872b039629ec53e8a7f07320f043e686f70dda0aac1f98199031e317450d89ad0cbe3dd411a86b70b66277a1ccc9ad08720bec7ba856f0cbe047c3008c5d1aee139c0b4809c861b1fbc1fb83f90f9e1f2c339866f079213e458142a594ba0d8c3d0896d114a259c4478c01113a177450c89e5135619243298651054a18343138629089e1fb41cc8aef17d62c041e487cd052e0e741d0830d02b10e661b18398889f0d8c2b78a1913ca26ac1fb8aef16020f243e6829d054238a453a85c713d50a9632886530c9229741b187a112de341c4b688f9114a259c44e8a1913ca26ac3e787cb07820f241e586f7054a1fb4391839915de2c0427c86f909fa29fc53e86ed12e61a3c3678ecd14e90e661628731059e29ec1278b0b009629d2152c6f70ca2194c2b78a1913ca26ac1c783f507ee2bbc58084f90df219f453f8a7d039610e43cc82fb05fe0c6418d828715fe2482096ca811742291c0628a770ade26b4096860d180e1fbc1fa823d86e23cfa096ca81018a29dc50c89e513561f3c3e583c9079604b43f783f907ee06ae66481aa825b301c52340c5943226ac52e838f0c46031453c864d0ac204b4540823d131626244c7889d1122341c4b187cf0bce179415184f307960e540368795120a113c268851b0ce508f653c864d1f561faa096c5610c9a188c50c89e5135608f4096898b1312263c488889d1122341c3e785e70bca0f2c0a983950a421e5211ec5610c9a188c1b187a1196e259c073889d128607a61e487ce825b19343f783f707f228644f28e43125622747b440c594ba3ebc54080c51312263c44e8d071e6639dc7d440c59f5e2a0452e80c51efe3ed44be897f1302260c6838fad0c4619bc698812d1b59062613782a4825b27941fc8a1907ee215c4368aef10e6244431189ab0fd23e547c583cb01ce073c2c581890f1e1e4c78a83991e2204b4121823d03d13ed652e8faf15023ccc73b87ee9eff3ebc7bf8a809f670e443f74faf818a29741b18faf182a291c3118a1913ca26ac3f687ef0e4619243298575022e16fc2e285cf0f3a259c4b7889d1a0e1f3c3e583c907961bdc0d587310e5a29ec53e8a7f09361ae43be86eb1f63140c2ac4faf97423da27d3c575133d3da61fb83f90c4628644f289ab0f9e1f2c1e483cb180a24b44c581aa818b29740628a811f4e3da44bb8b831f5b1fb47d5cb690d9a1aec7414f6994ba03145408fa71ed21fbc4c78d071f53188c6d64f759436006c00f801d12413da652e80c515023e9c73bc6510ca6188c3e586f70f9e0f2c1e48a1913ca26ac1b98f7516022bbc7b487ed131a34c46f78b6914ea1b3473b8a7e9ed31c8c398872d14f629f453f86c11ed13e9e3118a5d1e6625f44bf89771302260c4398d311706341c7bf866f1b5a27941fb83f91432215c43686230fd23e547c583cb01ce073c0c48f11025d3e561b98def16d229d43668a7f0aa20bb43b74f8b93ca286457789ab16023dd45b486cd1dd229fa7bfce7d148d3cce1b983f707f20fd43118a1913ca26ac1c787cf0f960f041e483cb0dee10dc21a81cb1eea2c0457786510cee24a45c187eb18461c8c3958a7b14fa29fc3608f329eeb1be479e8a7e818b188c50c89e513561e844b3896d12ca25bc5c6889d16662e0c68387cf0f9619bc1e083c907961bdc06287ed0fde1c8c3298f751dc61cc43968a7b14fa29fc35c8f698dd61df45f0886b1ed13b8e3d0896f1a0e25b44528967171a188c5778853012a2e5c58088b7129a003400886f909f213f417887330cfa16443c28ee29eeb1e844b28b8312ce2e344b68b3312de341c311889d0f9619bc3e783c107920f2c06287ef0ca61fb43918a1913ca26ac0d582bd0e621cb453d8a7d14fe1bdc1c786b90d6208cc376877f054e0a1a0d5c66f10a63d3c44384f918a1031637b8623143227944d5838f07ea0fe41fb8aef1602118437c84f909fa29fc53e86730cfa161c3f481cb0f1e159478a843903b60bfc17d82870dda1cdc53d87850d4100ae027802b018a06aa798c5410ebd06ae5388f31156a06ac5388f31156a389c67d89811a0e25f45f888f70f422b747ba8b690da61b345538cc115b13dd6324856d1cfa172473585bd0da61b3423e8f94920317942f3815102a6148622786730a362402062c02b071e013c6fe87c3018a0d6c7ba8a1513c229943098f9d19f60fd41fc83f712fa25dc4c089111706341c7bf8a631f16299432689e1142a0d6c1b085209eff19341ad8561104614827bac0c50056)) (q (ReplayFast.packedGroup 6 0x17743df83070056013c05f87ef07f20fdc6d68a6f142a269c4f08a6d14c60d8468980e91036259c4b78a6b1802341c5f3832b0ce60f0c7184dad8f7e1fbc1fb83f906ba078c55989b7144a27c45588d131696206c4b3896f155e30046838bdf1e19078e1ae87bf0fde0fdc1fc87eb060e03a442881e315b6272c502881b15aa1cac2798beb1b5a0f0c0fe8e9d1d5e22f42b28f15119a09bc1d1806702b136b650289cb06ba03a442881211c6624b448888c11e2e31de0fd832c83c70d7407488510f7e344c420896f1a0e19ba05fc307017e29bc5368a6306c2344c0748967171a30042c8832d08b607e4534812f8e121a4a05fc6510ca604842ee87bf060e0d7405f8ab3136e28944f88ab11a262d2c2ba896712da25bc600888f1a622294683881b155e2f7c09787ed0e461cb45568aef1c622fac456867d03c60cb40fc87090f321a4c37583190636114c4a541e386ba0c1c06f812502b20e7c1d2832504e2078c126412f93e2289432886530c920fd41fb87e910a604ba5efc307078a31da097c9f1144a26dc4dc8a271c6231cc33e876f09da072c17482c708661e6418c831b068e252c2df85c50916176a05fc35d0ca2194c2ee87bf060e03a4428812f0fda022c56d89cb140a206c56a872d17be24444608b131d3a2f9c19681fb017d2f7e3df86490bba0d7407488510116272c4e68a3b140a23442ba86530ca22bbc73a8723060e1c945678bdf02ea0f1457c8dad07392f7e5678a0506ba03a44288aef17d624b446889cb0bba0c1c718867d0d063c4c1d2886d84da20b638486ec8d0722b45f5830703f609c478a8f17074a24340ac885f001e1a0a045c0e906ba194432987bf060e344c420896701163004416832c90a302cc05780ad0cfa04d4439892c825f0fdc074835d0ca2194c183884115b6272c50284f310362b5409789111182208c791832c825f194432983f71082281442b886d01d20d745ef83c5039e2f9c42888c51e222fdc0974bdf8f7e1924329865107ee21044e589cd14762814279857511a239d44aa892d0fd203a41ae83070ef221c45ef4e75860e0a441e181fd161a3abc3028f15029e3c1a5efc575140a272c074835d02422c047188bdf021604c43b78ee9048213f47624bdf940a272c2df85c50bb612d425d8bdf1dd11de63df8307171a30045898e9d065a07ec3bc484181d20d741838d131696259c4b78b8d18022fdc5ab832d03f62e5c01e803b0261013e3df802b009e29bc50b89a914da291442087ef0fd60fd41b8881b14d61c9473b8a66908329144f08a150f7e192432986510aea045c2df85c50b9e11f45308e750fda210440d8a6a90831544396879d10a625b442088f9009a12ba73ac6490aea045c2e2847d1352285c1fa87e906e239dc1ab879d14ce0864628c96d16661a92027c7bf0056013c3f787eb07f20fdc3918c511566289c4dc8a2513e22ac41af881b155e2ab4395879f10a62fc44438e7498a33c2c51c8c511cb93c2e3df87eb0fde0fd40968adb139a28ec52b837110362b543928ac71cef15d408b835306ae35dc18d823513f63c3c24c8bac9ceb0c1c468892d0cee07440ba83c502ee2be41d18dad84da1bb2096c7bf0fde0fdc1fc835f16963024737896712de30046838b571aea19dc3398a0903a2206c4448a010a9e2c02027c307005619240278ab3144e26e45588a4d06be15d408b87a10b7e17144b3896d12de173c23e8c0111f2341c02c8a9906e2206c55785510cfa129c0e5845b028603746d3832d0c0a182c0fc8b0d0c6e115c29c8ed509d5013e3df802b009e1fb409680b3015e28e4686c67d18a33034737404f809e314405980af1a192c5e2ba86ee825b19241838dad118223dc5f88e6f15b6295c2ba81170b7e17142e7847d154604b41e280eb17ce0cbc1218b17095d04b66d68bf11cde295c3248575022e16fc2e78aa30b8a11f450289cb15b6244458988f70ca2194c2ee87bf060e04b4495881b111e2b54396855115de129c5f5846302b22c041e1839e9b5b1c8c32487bf060e23446d683c518120e741cf8adb14ae09b40a78575022e181430585c50fa618dc22b85390dda13aa6d6c5dd1b5a295c4d189dd00c536b6496812d8ca2194c32485dd0aea045c2df85c50b9e11f46228adb140a2a8c40d8ad50e5a1544429812c988b0d7c737896712da300447c8b5700c600ec50489ed10363984500406386be1efc6228f0a809f3144031804e98a324ec5f88e6f1eae295a031cc0900c6295a604c35f0f42178c5f340638aea03ac1e283f50c92045c2df85cf00b20dc42ba81170b7e173c2e28175125a0d4c18c831b020e050c0e5867d10a2053c3058457124e27ec4a2855110362722027c92d009e15d43248b4b140a295c08b85bf06e2173c0314b4b86be3cda031c92d07ee19443298853110e074433e806306be2b6c5518b178aa2206c56a406380d6018c3df8f391d3a2d2c78c49df9c623142027c04f006200b44e5859106be2e445ab404f87ee1944329804f06e22774062895d90a638c4096c88718a1013e2ba87e907ea19240278041132e00fc50289dd06be045c3d083530b8a25b418c831b13f62ccc24c86a513f1013e1fb83f50ca2194c32484f310a62c0444381d10cfa38c42a5804f018b296440d8a54809f15d408b83530b7e17142e7895d154a26d46258aa08057) (ReplayFast.packedGroup 6 0x15ae1b08c0117be2d5c44786490f7e0c1c1c786331a2a31740a783a5073e15ac05780ad026a0c94784456b8c9218cc2b78c5d05961944329864d0afe171c4208f1115de22b4138800d0022079c2b548419d2e2104434c81b1401210632886530c922bbc6dc8b00868f2d2c1b087a112ce30045ef8b5712de341c4b688f9114a34c432886530c9a19242bf802b07ea1fa4420886913ea26f4515856d09e6206c5808abb09da153c1638dcb1dd21dbc33e84fd05d2072c2198799068e16fc2e285c708fa129c54d486986c22f7c5ab8649060e0e3c7838d1490830d843d0896f17ee02bc02f80ad108204d4099862f01be247c434810c9e0f171c7838f0d1e23010401d8e6113d93c36324863318ba15bc6a387e90ca2194c2798ee916021bdc2768db90fc2288c1634f078c9218cc62e856f07ee194474b804b1b723b1658088b909e60bc401f824e9d2f206c5504db98242012c2a584af096211f422d85c50b5204740c681029a2b15bc3198d470b46169462e860101ba0634066816f08a6141419580a5012e0f042758af90fc10a4e02782930c9a19240158c450c923d4468a8dad9a22284268ac649106e0d7c7378967180234345ab896d1a62223c5a586490c1a31740a7866b0ca2194c2bf87bf060e34543f683a505962bbc43188ad04e200340fd80ed065934563248dcb017d34361838dac85271934324802b052631166888a4e85271924149886d9a222962149c8410c9218cc62e814f0525210605980af1a1a2852149c6490526344452242938c920a4c41bcd1113b90a4e1af8e6f12ce30045ab896f1a0e223c5a586510ca619243df830705261fb41cf83a5078a0b2c426888d13be02fa149c6510ca619243df83f709e6213444688ad060e02fc4ef83c51a8a078e7b283a2817f3444062408b8d7a21aa027c7bf060e00ac02780630fde1fac1fc83f7011629bc50a89e114ca29b453185610c1e206c535872b09e6235463480be81171efc3f783f707f21fac045835d03c62acc4db8a2513e22ac45548d1310362d2c4b3896f155e3004683872b17be13cc5808e310c2219ca0f1c7bf0fde3ac40f18abd0c4a1884420408b8f7e1fbc3f5808b156626dc51289f115622aa41af881b155e1cac3cf84f312ce25bc6008d071d6a0a4c30a8e96852727c451289b704471efc3f783f707f21fac395884d111a0c1c6ba8e45078a0caa045c7bf0fde022c30786250c4226ec4fa8a29157a0d7c7378bf11e71022e3df87ef07ee0fe43f5830701162b6c55e8a051472206c56a872b09e604b646a80bf8ac2390c496892b12221e5444885870bca111c68a408b9cde04b44b78d071cb9018e32686530ca226ec4fa8a2914ca2afc5548abd01162d2c7378c0900c625bc1fb84f31a0e2134763888d1036074455d8e310cf9013e3df802b0bba013c05f87ef0fd60fe41fb822314de28544d389e114da298c40d8a6b0e562bbc5f58ec7106e0d8468985e3052520de3df87eb0e4a299c3f789a9142e0fd46228a4485270f0c18387a11a8a3ca44b38293111e0e8a111c7bf0fde0fdc1fc87eb0c1a20dc1ae82231566289c4dc89b7144a27c45588d131696206c4b38aaf155a30043958bdf15de2c04276885b858e2c12111c35d0f7e1fbc1fb83f90fd6177418386250c42210456d89cb140a28e440d8ad50e561c945678aef10ae2fac763889b078607f41768e9d118622f445288cd10b60e8c0ac800d0445216e391886c908303a41ae87bf0fde0fdc1fc83071a262d2c4b3896f171a30046838b57065a39740fd8841109e02346118e9910b520de3df87ef07ee0fe43f58307106e2acc4db8a2513e22ac41af881b155e1cac3cf884d12ce25bc4468c011a0e3ad46ba8dad878a36e26bac1d11c6219ea41bc7bf0fd61fbc312883715b6295c40d8ad50e4a36b456348378f7e1fbc1fb83f907ea1fac1af8b4b1cde259c4b78c011a0e2d5c72e8d75132e276450489dd10360dc4416ca011cee1c944fc40bf8c1a1efc18386490ca6194405f8a15134e27845368a630aea1804302814f1b4e20dc52283611a2603a44b38c01111e0cac1e18ec709e620b43f648379352285c3248eae905b0e941cf829505963b1c57740bf8cd61944324860d0f7e0c1c05f835d106e2acc4db8a2513e22ac45a58e6f0aea259c4b686051802223c698814f17be206c5578dcb0fda0e94391826d105a2ab26e5c7e909e61da427f8b00906f0d7433680e9106e02b451c813517f239ba41bc35d0ca2194c324860d0bba1efc183808b15b6272c50285750c0a053c6e587ed10362b543968aef1d8e0f0c41b8e9c9b97022c50289cb0c4218941ae866b0ca21efc3f484f31d8e206c1e18e9d15aa230c45e88c505da34c44668bf71b961db205fc6490c1a02fc51389b91d8a2932757c575022e16fc75785c4817f19ac324860d1e0e39bc05f896d015a284447c8575022e16fc2e285cf08fa3c2e2578a209e0f273451d8a571d8b15d408b86010c0a16fc2e28da71d5f173c22b853900b2127473ac11706e2050c2138e769b5b28ec4e683f5188b0dc473b40bf8ca2192430685dd06be2d2c737896718022d5c76380bf00c601044ee8575022e16fc2e78c44817f0fd4279899713ba0dc42ba81170c020d4c2e283190636115c024408b8ca2194c42083f70115018e1af8e6f12ce30045ab8062809f))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2e2f08b0b0b8e071433486bd0a6936e67378a6e940730540274295852a013a062c04f13162fc40628a6f1cde2b6a062c04f182a03142778a569247154466081830cf50a4e27f8922818b00ac0278c15131e341c4c68d31131623044c4881b15aa29b42b786331a8e177444780c5158e1c9414940c594da15bc3198d470bba223c1c780c505272b541ae8e9d17be048451c8a051476272c2bf87bf060e36e450140c5947615bc3198d47018a0a4a501ca031dd21bdc3f083c1058e0e7c2768f3a85270a4c5674db995aa048451c89cb011e0734719867b0a9e248a062c56f0c66351c39180c5159d280e51c8a3b139615fc1fb8e33124613b416387e113cf1c2456744ef8c6615bc2e585a501e6168c6a381170b82114466c8048852b262c5f88e6e852718cc2b7860113ce137c3718294844705442f340bf895e39b4766404f809e0a4c05f8adb071e1efc3f5802b0fde206c56a8725158e2b3c4e6872307ea088c2b6879906360c6427789f293cf15bc31987990c020c6c18c84e713e5088e40d80c50ada1e6418d8319044627ca062c56f0f320c6c18c8e0b13e502fe149804f005602fc40f80c514b20dc46888a590f7e27443f783f509ee29643df8a3f13a21fac39187ef07ea15bc79f86350be2386c56840c5817e29bc149802b103e013c062856d157e0d7c689896718022f7c4b78d071696273c51e8a090f7e1fbc4f38ac9184613cc58084ed1d022a942e384771bed279e56887bf1a2625b447c87eb0e461c0435c808b0d1a1abc552845b08fa1dde02584ac818b02fc537835f1a26259c6008bdf12de341c4b688f916961efc149802b103e273c51e8a090fd61fbc1fb83f9009e15fc18385dd0ade03144e8872315a21e6418d831913e6139c24c87770d5d03165648c2309e621345688b01111a1c047698ed90d2502fe149804f017e0312434c1c10c11031601587bf0fde206c5358a690fd61c94533872307ea0e3c062856d0f7e1fac3928a670e461e6418d8319121613be24c85c5069a1ada1a3c3191215031640d80c50ada1e6418d83191216088e70c84990cd21adc05181bb068a280c21987d513cd03162b786330f320c6c18c8df9121502fe02787bf05261fbc1fa802b06be02fc1a380c50f3e259c4b78c011a0e2d5c75a84ef0bd2088a42dce311d3d17a64cb89dd06e213de2e58ec289df0d7c3cf896718023ad45ab896f1a0e1efc3f783f50ade18cc6a38223047a2772062c02b009e0a4c05f83470f7e1fbc1fa80c509de15b42e58d5b06e23b0a277c56f0f7e1fbc434835f07ee0fe4737896712de2fc46008d0716ae372c72e8f3909de213444681d10cf613dc33b44ef8fd6146432f8f26868f0d7c3df87ef07ee344c5a5896712da25bc600889111f2341c5ab8bdf1cba216c43483471b723a5c2798b010c2219cc27785e50bd20e4c75481fb1a893a5e3f58519184619a40e2854b1d2e178440d8ac48a97012c29043478ade1efc3f78d1312de341c72e835f12ce30045ef8b5712da23e45a587eb0cbe196c79384f316020d1c74b854b1e533b3427d8672868f18cc2b783469e4f1c8c611881b146e2b143cc831b0632009c24c801f1e1b08d435b4ec5960a2b32515c45b1d99216e1af8d1312ce30045ef8b5712de341c4b688f916961efc3f587230fde1cac3928a2b10b63c4404589f8945715bc3198a2b068e3c42515c56f0c66351c72e8c0117be0fdc1fc84f31c622c0433984ed09f63b3478683478b8e3d2205fc293009e00ac1a38a2b017e0d7c41b879f12ce25bc6008d0716ae3ad4111ce5d044528ae1af87bf0fde0fdc3f5802b1a262d2c4b3896d12de300445288f91a0e2d5c5ef8e5d145636e47938e97009614847408ec49e4f15b42e38d5b1a4616fc245811d19b23842789c22f06a136e640d8aba94570d7c689896718022f7c5ab896f1a0e25b447c8b4b0f7e1fac3f7872b0e4a216c7888b0b13f1216e72e83f707f238c427986731602183430884ed137a28ac42d8ab8868f0d7c3df87ef060e0e3c2b786331a8e180462e83470242344c5a5896712da25bc60088f91a0e2d5c5ef8d151e0e16a42828db91e26171c7884f1388b639741fb83f91c623b3423b8f0d9446216c54f4db990d21efc3f78d1312de341c72e835f12ce30045ef8b5712da23e45a58db90fd53c1e0c680cd020536e63df85c71d2e012c6dc85211ce5088e3df87eb0e561fbc1fb83f90445372e3df87ef07ee0fe418383c51a1a39141954bdb960207442a5867a868f0d7c3df87ef07ee0fe43f58307071e02fc395879f12ce25bc6008d0716ae3ad468a85cb1cba2774111c223109a34344468d748527013c324864d05262b6c55e89cd147615bc3198601159e137c42d4295858e1f82149c64d009e15fc3df829317b62afa149c29306c21e844b38c0117be2d5c4b68d31111e1944329864d0c92013c3df830700560e3c1a38a1513c229943198d1518ba171c0a78a611b961fb41d2839f052a0b2c1e08aef012a1f8458088bb0dee206c2a582ef0ee229aa6e5c9e1142a194432983f70fd2025445d881b14d6247e2a8856b8ed21dbc14e82ee868f0a4c1b087a112ce30045ef8b5712de2fdc4b688f9114a1944329864d0c92013c3df802b16960d1c3f6856b13ea28a440d8abb0e4a1cb47188ab710ae2c2c4768a9b1083012c2578e6d0961) (q (ReplayFast.packedGroup 6 0xd6c11f888890db0d6c46c835d14b2175c4e78a3d14120c1c436889291b30bb4444c8890edd224e1ae8a590bae273c51e8a0906b638c43b7867905d208fc0e5843307820cbc4cd80dd00b20532436c56f0bba15fc3068a030b4a037442d462f939e28f450485dd0afe1fa4395872513ce13cc564806700d623644d0862f19822a9242dc30707863cd223fc02b009e02f44c78d07131a34c44c4888f131623dc46083f5103220741b98ad710b619243f4847f10d9216e51e8a091d3a0c1c48483f707f20fd42ee857f0f7e224c4f38bdb10b60f14195890182fe19e4444c5511201216e74e8307121238c442d876f0cf2222417481cb08660f041958d4503f63b7a5edce9d060e24246868a0385263ba24f3ca3d14120fdc1fc872b0e4a13cc4298ac9110e2684552892317b5224e51e8a091d3a0c1c48483f707f215fc5ef8e3111263ba414986729203266c5524893947a28241fb83f91c621cac39284f315922c044d08f29154921a62e98f48817b1efc1c78869017a192440c824714b121a61fa87bf071e02f432487e908ff04842b7881d10320dcc56b85c9168e348c3d9811d08fa031431a81030b4e114425b8945154a0c6435d804b0aa212bc1a88ac911e6086449c86a4818b35547838c5c817b15bc3f58723017a18c449e86350c6627440408ad10f3225d418d831909ce251205ec7eb0e4615bc40c8ad10f320c6c18c8df91289018e4348600809f1efc027806314da02f41ad835d018a2ac423f8abd1da23e7223fc62319f626046838977170623344be893b118224441e387bf060e11fc3f787ed073e0e745f7865305963c6a23fca57147228144e587bf060e0fe41fb8f191c8a19bc197858b1e4613ca062c06314da013c05e835d078e3dec0628e3919f625f44bb8981118223345c1847e8f6b1c0434640c580c629b402780bd06ba0d6c0628989113a33ec3068f88818b018c536804f017a0d747bd83c7018a33ec4be897713022304466847f9a0e1efc3f783f707f228e450283071c8a19bc33b832f09e6214c0fd81fd115a221c0e881771e390316031804f14da02f41ae8a5706b618347c240bd94da0f1c3df8307017a11fc5588c3f0c4633ec4bb88cd17060e7c1ce87ed0f6a1fba05eca39140a272c53683c70f7e0c1c0628abd1c7219347ce8cfb07f20fdc4be8977130223044428b831a0e2d341958e9d03f63e947224063809e018c1af80bd1e42298a3dac2cb112502f6031835f009e02f453286131e3d02f660a835f1efa0d841ad87bf0fde0fd42bf8f6c80c708840278063017a1ed453240bd93c2269c50a87bf0bba02f43f78bef0ca61e843df8edb078e259c44e8cfb0f9a189c7804063809e22c43df806308fe3e747b98aa89163188c7cc447f8f7e22c468c847e80c7013c3df80630c9a03145f987a1137628a47b740c58afe1efc23f8edb0afe1efc23f8f4080c715fc3df87ef08fe1ed45f9404f809e00ac0628c1514da2b6c4f3835b06ba295c40d890100c6280c68a490195aa2ac468e898f1a0e2624448898b12221efc1838d15157a15843078901116939d63498e3392e61bca68ecab1131e341c4c488910f7e347455e85610c1e179466084cf15462b3c38486f30d7a36e64b9868e9a3b295c501ca3b139a36e47c18e7693cf0314015804f182a2ac456d89891122262c48887bf13ce018c55e85610c1e17942678acf0e121bcc4b98d1d0d25279e015804f018a30541838a6d15b62ac44c588c117ce206c50189e714ae192468a8db9822e0dc42ba8a3b139a36e473b85c51ad20d542028efe9b73045c18d83190b8a126449b4a039036280c68ac575159e1c243cc831b063224dc57f89730d1e1a4c23586e096173a642c0854f0ce5280e5368ab110362b544c588c117ce0c1c4f38a57156229b44c588c117ce3a7451c8a3b139a272c4c78d07140601645518cc10aa21834763867b111207440d083710aea39dc73a8117080a369c787860506aa196c18d8319003e24da501cfa714ad279e51c8a051396262c460891101d20cb40fc884708b6279c34948478b2216343108e988b5715f4111c31b0f310316027898b11ee2304183802b071e0314324864d044629b456d8abd0ade18cc7bd8605103604841ae8f0715aa34542d485c708b62a8c14ac5511d99088e027898b17e236e4027898b17e2344c062864d0c922304183838f052a3df45228a650b963452062c04f131a34c44c588c1060e00ac0628a0314da2b6c4e68a3b157a2c2c52b8e33158e206c56a82230e4a0a441e181fd05da35bc197876f01ba154455185d50b55088e52b8a39140a272c56d898d1a622624448888f131624ec3df8ad50e4a3a5c45a8223108e2b3c340867f0c1a1844639884f160a20844a386ff0782055477483f9073d3a5e3c7869f15f711f466b4847931e341c4c4889113161efc45a82230bce211c340867f02aa054c57d86789c672c2c52b89cd005615b44cf8d8f80b2172c1b8811709ee109c0a542238c2a088a585cabd14da00ac40d8b0b158e0c1c3df898b11820d745ef8e9d15aa1c942b681211472272c4c78d071312224449d8e0b1546171c7a4860d1c6619cc10e8d8f108d39b62a7876e96172b54536898b11820d7474e8a3b024201545ef8abd1472272c5858aa31c1715fc4c78d07131623dc6fbc04b0aa23a0442588e51b81) (ReplayFast.packedGroup 6 0x25dc4c088c1119a341c41688d309e622b433b81771949234e05980af0cf120b634189811a0e0fdc1fc86131452266c4268a9b111a2402341c7bf071e33ec6df89630c4e184c37d89bb145239ca255c02b009e02f4096823b103a1efc4e48a551576175c1c58f9d07ea3b0a11dc81d078e0c1c1ae823b0956262c4c488c1113a3e6a255c7bf0fde1fac39584ab13ea26443098cc119ce33ea255c3f707f21efc183835d1ef212ac43988c100023a744cb86830c261a6e67d8ce70ce51a0e514869a895725f4341861319f508ee3df830706ba3de41e38a01138e28d455d86131f3a33ec1fc83f712fa25dc4c088c1110a2e0c683832b169a3a7406f81fb1f4104b6027802b103a15fc05e83c70f7e15bc096882d131626244c688c111ee24ec44e888f1a6233ec6df87cd0c1a189c46986fb06e608ec020899313ae002c01d89dd1096175c7a488e513da119c2a884aa84771efc1e387cd0df61bdc67d86270c1a36fc2b785dd060e3434477839d0b92169406e832f005e08ec11f8d190e4a1a94350876f0cfe02cc2a48551109623b42424d198ade18342d280dd065e07ec01787b31a323a943b74d1984da1c8c39682711166213c3768a309a1b1efc1e387cd0df615bc67d860d1a8e36fc18383f507f20fdc2e489db0b4a265c06e832b065e08fc3b7872b0e4a34324cbc0b31c61234e4e38a3514aa175c2d280dd10b63d9a416c81d0f7e1fbc3f583f506e6234c4cb89d9105a2772469c7bf06e61fbc1fb83f907ea1fac2b7881d11a61cac39285c919fa356c686897d12ee260446088cd1a0e34645088e77145934661fb83f907ea0f1c3df84f3115a3464314867702ef019c183817f02ee078c1974d19994a19dc68acd5b0c1a189c2d289db01ba216c5804d0d8b921ecc6ad83c719f636fc3e6860d0c4e1bec4ed86bb1bfd276e79f89a292e33974652867a91a71efc3f587230fde0fd42b789c914aa344479f89db159904b62ee804f017a0f1c3df830706ba3de4096898b1312263c460889d111e341c5a689091d3a33ec47781fb0c4e0fe41fb8e5d1e5d04b6027802b103a1efc3f5812d14021c941b985c908ba27e2096c04f017a00ac40e85dd0f7e1fac09687250e560d743f783730d0621cc46080010d3628b4444c5c908bb1aec3d9412d8f7e1fac3f7830706ba0f1c4e38a3506e6266c550804b025a230447b8b4d065614840fd80df09e6209446c845d1d9d1a6e1ae8b4d03f63a741e3830706560fdc1fc87bf1ef213cc71888d91dbe189c75088d28d070fdc1fc87bf060e0d747bc83c7125a25f472e8cfb0f9a214c4b886270df623146398bf7000104b63df88d112fa3d2c46188bd114a23e4290869a817b013c01580bd103229ba05ec04f005602f440c812d15650e461bc8b66825b207456b8391157e1934307812d131e22246838a5919820e2c6f78aa4825b183c326881d15ae28f4504812c8723207456b89cf147a2824341898b122221cc46088f71a1a3d34552855107220c1c1ae80e917be3b34621832d08c619b474c88229a1b263c683888914b20e2c61f8059154a1544671c67b190f072c5bd4c3f87162fce2ec887c91132634698898b118224444e78a3d14120c1c1ae80e917be0cb40fc884708b61a4c34886f70da61aec5528ac90ef3154439287688d071774444868307230e4452c46838ca2194c40e8ad7139e28f450487bf0ef21fb4391872d0e4a2bbc0918ac911e227445528551090e23d4600888f0d05121e025848693a31b1c43547798ca2194c40e8ad7139e28f450483f70fd213cc1b98def154a15443bc4889903a2b5c51f89cf13a228f450487bf0fde1fac1fa83730e461c945648bf3154a222473b8a5897e728fc4e886c70d5e1ac42468491046608d44a28ee1063604641a9412d8f7e0c1c3f787eb07f20fdc758872b025a2bba5edc8eb09092dee08b85d1029526662ec89989407045c2e88ce293cf176436383790f6524062a8867b12460742450c5510edd121e76684af08be121a341c0e906ba0c1c5f38e9d0d060cb23bcc9010aa203a41ae892d12aa1dbc1768ec70cfa073c3bc8b0111ea2282444c55100960d743df87eb0e5613cc4448901918223dc46c88a188c63b32444c551125a25546608ec705da22843b8462f8b9a2bca05ec0bd0c5e2afc4e8804f0056222452c8d8f009e02f4317802b157e222452c838b1335222640e8ad70c9a273c51e835d1112262c4608bdf1d3a220c7058aa49113207456b864d139e28f4504857f0f7e1fbc3f5837307f20fdc391872b0e4a048c2798ac911ce2684552804b0aa2222446c88c311f2370246cc35d17be3a74580488980963a0449688f710db12bc23e8e7e8527073458140bd809e00ac05e862f10da262c4c4898d131e23dc6988d07103a222452c838b15ae223c4e78a3d0bba15fc3df83070722240446c899b154a1544660876905260f145bd49018bae39c43d948898ade2b5c1b985c90f662224306899b154a012c2a88cc1095e224e324847d1a4522262d1845b0da60a54552486d8f7e17243f786491a462d1c3f6886d103a2b5a436c56f0e4a2b2424c879901aa0c644a2462f809e2064015447f990e1daa05ec04f00560fd41fc83f7017a262c4c6898f118234c4683847f06b60d7440c8a59103a2b5c317839111120d6c183886d078a0cbc0c389009113))) (q (q (ReplayFast.packedGroup 6 0x5de4d38a15078e0c1c4c58989118222744478cfb1b7e0e7c1ce89430c1a189c4258831109e225c44088b302ee056400680c103fe0cba0bbc08f04e235540ef8f5480d3013c03280bd078e1efc0158373103a29ac0bb8a450bae301c3d9806919f625dc5c187eb0e4a1aec533417780ca013c015881d14d60dcc1fb83f913c226a450b8a15017a04840bb86490c9a19442b687e914ca214c45b85c91a462d1c3d980c5023a1834318863519f60204081897f0522169c69882ef096e1dbc2a88a6082ef29ac1b983c70f7e01a467d897713022e0c68387eb19821c9453089a114cd01a653583f707f20fd44f089a7142a1efc1c7860d0c4e18a43098a6500d226244c6889d1a621f3437d8e73132e213c39588bb05de1dba034c56f13521fac3918a690f320c6c18c8df913f5019605e804f0056019403487bf1f3a0f1c0bb84ab0c92194c328823f0c4633ec4bb8b830fda1484137830712ee23341ce82cb073e25f446088ef012a213457788b311023cb42b28f1502b207ec795423f82ee12ac32487bf1f3a08fa255c3c70f7e0c1c3f7898b1312263c460889d111e341c4778cfb1b7e1f341cf839d128612ac31386231b661bdc136884b10ca2ab457f86f309be08ec0fc8f8684771a3c34986d308f505de3df8f9d078e0c1c11d87ef02ee188c096824395d633ea0bbc35d02ee1efc1838f791f3a26dc4f88f7684770d740bb83071ef20f1c4c589891182227444788ef169a3a7467d839f073a07ec31387f0825b0d746314069903a01a4324864d025a08ec11f826f048614864fa824713b909be51482471421090e324864d0a420c1c1e38cfb12fa23044778977119a244432883f707f21efc279885717d6090c07180eb02b20e8c2f4826f1e2a20a43ca84470b0d17a61838cfb078e0fe4075865107ee2134446897d118223bc4c08d0713bd148652a82471575090e4778f24847f3d84554423b8c463d846d9412d878e0c1c1ae8177025a27c431180e919f6078e575832a82ef289431180e910a104b63df830706ba3de432683c7025a33ec4be8977118223345a6832b1d3a08ea096c7bf060e0d747bc87e90ca2189c311866b136e17a45574069825a0dcc11f87bf02ee25dc5c187eb1302341c34181771302341c3df897717061fac4be88c107ee0fe4034885b1c8a0fd43118db3144e26e45578a4d0e4a39dc555406982ee260468384ab0f7e25dc5c187eb060e0f1c4be88c111de23dc48881e3105a20dc03480eb065e090c0fd852111a619bc27948d39222238c78a87951d96163a290c7bf0a42162c78a84f2906f1efc18383c7118223bc1fb83f91ed6329433b482d955e29346608bf31531078e31481e2847f05dc4c08d0709561efc4bb8b830fd625f44608e9d047e1a0e4f889dd1402188c3928cc113f226644f644ab944a188c469423f878e0c1c460832b11de372c3df87eb07ee0fe472281e38c4e188c739872b155d05de1fb83f9078e1efc67d8dbf0f9a189c31189b7144a27c455786fb1ce620c4395888d0fd6263c6838d74825b0fdc1fc83c70f7e0c1c1ae8f79025a25f44bb8981118223344428b831a0e23bc5a6832b1d3a1fac0fd80e901be28944f88aaf0e5613cc7398edf0c3a3e82096c7bf060e0d747bc83f7078e33ec3e686270c46184c4db8a2513e22abc37d8e73109e1cac45987eb13162624460888f169a3e440f1406788ee169a032c04f017a00ac40e812d0c9219340328abb188a193451489f51376194432987bf060e0d747bc8f770fd21a0c279897d12fe230469888d91d3a1be47744065903a15bc03284ab02ee1944329864d0c920f1c3df830706e636b441b823f19f625f44bb88c1119a2e0c1cf839d0fda1cb404a884d11662204416815900ce05e413881fb065d20b600680c110b609c211fc5c90c9220dc6d686510ca60f1c3df83070c1a189c314866b0b4a037441687ed131626344608d3106560cbc11f876e905b0f1c3df83070e5a1c9457787b3105a1f344be8977130223045c18d0711de216c7a7482d8df62c8458041778c9205da255c5c90ade19443298649078e0c1c1c787e906e605dc6d68837095633ec4be897f130223046988d0711de240441681750b921ecc5a38d230ade045c08f811d1212294c0b78103093e1aec5e4889f0b4d24266f78a4a92030bb437d876a91df00b4017832e905b0fdc4ae44ab87ea356c30689db0cd618a431386491b5a1fa432884f31ce612ac68a41779a222952032c6530c9a20741e387bf060e0d747bc8177105a01944be8977118223341958b4d1d3a0e7c1ce80df03f605644408b4f17061fb43968270905b0d743df83071ef20f1c4168cfb12fa25fc4bb88c111ee34c4466890906562d3474e81fb11de010401d8e61132123be3f483f70ca619343df89971eb222b6058876e905b0484324860d018917a62798e7311b212ae17686fb118634c43b6423b83f63d620bbc7bf060e0d747bc81210ade194432686491402271c51a8a3713923ddc2e48d23168e13cc23e8373023a1ecc062860d0c6218d467d8103010225f42d3829111ee116c25b8b011dd62a82096c0bd009e00ac096823b06e605dc4c4889d19f6184c5278613137a266c6c741778056013c05e812d04761efc3f783f50bd212ac3df87eb0e561fbc1fb83f9009e02f4096802b04760dcc1e3868312fa) (ReplayFast.packedGroup 6 0x2974015839b094a29d432c8a47103629fc665864d09de29e232cc7a112da23e45428121103629fc2a88ccb1d9a1924326856d08b629e431984ab8c0a12a678385a8894b2a043df86830c661f4c53c864d0f3e25945c1881b0fd629fc392827114f50e6e0bb8a81150a279452e802b0c1a0e6c523868314ea1e844b2896f1706341c603881b14fe1544225c7bf0fde1fac33d83f907ee1cac0c18970873718342bf8a850f7e28644f287a112da25944b788f917062fdc3418a750096206c53f8551095e3b34220845b09f6119c471856d0b52037409a866d0fde1fac2a584f284e31af460f41778056013c0bb8a7108962b74138881d15b20d7452d835b17e6016455384a507362ad2252c55114b6112c56e862319f626046838c870cf90e6e40e839b15b11136673867887370d6c1ae8a5b0bae2fcc55385510736301c34d439b8c1a389c2b785a308e20b2e63a879884e329c42258add078e0e3c6fe82cb118622f446288c711f22334683898319f636fc3e6860d0c462ad4713856f10d22a9c37b83c714e2290c4ea83070736296c2eb84a90b4603cc07e845b08e211e449a808104161a3c3668ad90aa209c444984a68737188c5388c410c1a188c55a8e270ade0e6c40e8ad884e3389c3118ab50ade1bdc313860d071e37f452089d3103a2b6437d8831109e2234459844d14b6175c25485a31e9203cc2388aa7126a15440ed867b03a2023c0d38271073911361cd87a7094a1a321cdc4a50b450b2e538844b15ba113455a862319f625f418383c714e204b452d8b4d03f20e3c6fe82cb0c920e6c48883070656038c5f38a41141a274c2c3879508b6111c3488f470da6398a165ca710c4633ec4be891117ce0f1c18389811a0e04b440e82cb15b11136538844b15ba2d340fc844d00b212aa2f4cce70cf912ae2b6844b15ba2d340fc83c7060e0cac06e844d154e15fc40e8ad90aa2310425485a719f625f44c088f71a0e129433e8a5b03960e2c0a644a98c1a12a4713444d8da611dc348444b86be3e641af88b1156a389c309856f08963e5a0bbc04f00562b7c40c8176873715841238ac084df19cc0d4867c82ef013c56f802b1036013c56f826f02ee19245388add1cde25bc683896512da2ccc47c88a51a62259c4478c01171a2ad46048b4b14862754183802b073618343e9844d0f1639342c58c690b0e2b4c58680dd14b6116c76a89731d5e1bca226ca7115b20d7c5388a4113a62b4c22684ab10be161c223845b0d2625cc37687230b0a212c42788e5128e119437f8c8c8b0b153c27e8768895703a452d8649148228344e9855f0f1e15842b18585095617a42a8854f154e311c2e78af3159517a652d86490cfa06a40e88887124a1964294852d0d3e129c5658aa70b9e2bca255c1fb1d323ab42a7888709551136196859103f23bb21cdca7115b219246048b4b15be290c5208a0d13a62754183844d1c9a2b4c3848b0507820b1c27684df109e1bcc3758607128e09b4391814f0dfe0e6c0d98ee8889b29c4604869915a60d7c5218a41141a274c4ea8307160a0f041638329065613b40fc80e31d323d1c349885f089a116c23a85871dea2a9a255c67d035207420bbc04f0056206c0bb43478ac2161a0bbca7115ba2ad47378967171a30044b78d0702ee30241af8a4313aa0c1c1c78ad90596183430780bd15821f541f582c70aea2b4c26f86f30dd6180430482df0382196c00e82868597296c5208a0d13a6330433b8673154e072c2a785cf06e2045c0a380dd065a3a642c5417798120d7c5208a0d13a60c1c074812d065a0f04423881b15b22c2c0bb8c6884df013c56f802b1036013c56f826f0c92013c1658d1114b50b2e0278add15b200ac16586330fae2b0432783468597013c538835f0f3e25b447c84a50ada259c60083070b52037419583c1017909be0278add15be12ac0278a7106be2b643cf896704de18346658aa713aa290c6b78c01060e0b2a137c04f14e209bc2f4468388ee14822f4c04f14b62754015856d0b963d246c7426f86be1e7c4b38c0114862754183826f0c6615bc1e082c7065611e406e85a88957013c56e8a7106be2b643cf896d11f2259c6008adf060e00ac25284ab07821f5459744ab809e29c456c8add06be1e7c4b38c011d6a2b7c25589d3148215fc4b688f912de341c4b38c0117be37dc5538a4313aa0c1c05e8d6f059715b41658ad28a4315b42e385a289572b7c1378ac0894b116c23b8295154d0d1e0278add024215b4538835f15b21e7c4b688f9114a259c6008a43148228344ea830704de2b043258ad3160a1c246b782cb154e38242a88ecd08b6110476a868d03f21b84714869705d62d7a165c4770b8e3b542d381f9164d09be31980bc847f15bc31985a483cf15bc3198f4882ef183405ecb0515a501a60f3827080cb1be43b4404f809e1efc183802b017a1f0c1e38065142a27840348a630c4633ec4be89771302244443988c1119a2e0c68381771f3a0e7c1ce87ef17de1fb40d782cb0c922bbc5f58a650aea053c53186050c16141c3238175162605620bbc7bf060e0fe41fb881d14d605dc324864d14ca091c52280e9094a0caa0bbc7eb19821c8c3928a6113a2299a034c065017a013c015806902ee207453541778f7e3e74532856f02ee1fbc3f686490e4a17246918b4714ce12643cc80d5068d)) (q (ReplayFast.packedGroup 6 0x134e26985008bc703a468985e3065521465d087cc908f07840ff483781d204c2250c4a10b191e5633f8794905b13fc7b347f18c3a187c739472f92ee22142f246fd86e23a1234cc78f0d3d19e63f58725158519b605988ac8cb31efc1fb85ed8e5a1fb21cbc71d072d152e38480371ddd13de01b80391de61a4a064c561060e038c0aa80c8894b17b42f2815502a2185c57e444f878210da225c9671cdd0e861cd8aaa817f0ba4219402b805606ac40e81ab03ce05dc54287bf143227944d58a5d005629fc05f864d0ca6194453c8f4d14ea15441d0844b10a6048c1cc88f112fa25dc47b8b830fda1c944208fb3148d112e39682eb08950e862a8864d14f215d432886530c921efc50c89e513560fdc3f48853048e291c025839912fa25fc47b8d311d9a12bc3b4845b08fa1bdc2de87a70d190e6611e824518e60bc631386f90f95091631483cb0f9d07a618c8f12817f079c0bb8a7f03562a143df8a5d03d2127c2a88059017e1fbc4c58989131a263c46088f7113a34c4683823d07321dbc3b489ab14321be41788a470aa2248c660884b0c1a188c30987c911ca29dc53c8dc10bae15bc12289ea87331efc53f87ef1312227411e898f1a0e07a42a88a1913ca26ac396872b0526291c1c58ce3148d0a4e2a88cc11cca19ec3148292817f05dc5428a5d03ce06ac53f81e9093e01642a887bf143226ac4d683f506e602fc3f5898b131226344c788f7113a34c4683823d0ed21be41788a470ba2045c5bd83530292072c0eb8797063619e4083860d17690bc62a8804b1d9a330425784410c52188c167c46711ca212a05fc177150a0fdc1fc83f514ba079c0d58a7f03d2127c02c85511432279450d89ad0e4a1cac53d812311e20bc4523804b059e02fc4be42f186e6174408b8e7716f60d4c0a484f703ae0c6c08342cf8f7e08f41fb89e514320fe4395885313560b3c47b82a4859f1c9453d87230aa2012c43642a5925a2d747328c72847b0f24100c6fb0f9907a67a68a748357079c3e18177150a1efc52e802b1502207c3b181e90402192432686530ca229e42ba823d14ea1e744b28b830fda1e744b28b8312da23e44528967113a193453c86510ca619243df8a1913ca26ac152873115de214c46f88b705e20b3c5238d1114ee188c3e787cb07920f2c0d542cf86c6012c127869d095a12bc27a866b0f9e1f2c1e486fc854b15d450c89e514f60a941cc8a46854b0d8c02582a5058a0b3c12742a590a6215c45b889b05e23aca11eca810f7e0a944b38965113a2e0c3f687230f7e28644f289ab14ba113c53d873114fa08f453b86230f9e1f2c1e483cb03560d8c771423d8b8e348c2df848b091e047408f89211eea08bc17d840505020b9a100c1e90f7e0e843f741e98ec62a043df8a1913ca29741fc83f7047a192432686510fd229e4279885310ae15d444a88b711360a944b3896d171a22744528b330cb2291c1b181e914ea012c1788e291d661f5410083c905421f32178c2f1053a0f243e641e994ba0d8c50c89e51356113c53d87d5094a29dc31181e9172d129653e86cf0e02307a227ca1b0d86124c6268c930b8a0474490423d87ea2a043df8a1913ca26ac4d68a5d094a1e744b3896512de2fc444e8b831a0e2d74186860d0c46184c53b8a790ade113c11e8a46889f1efc4d58a190f3a25bc68389e517e22d744b28b8312ce2274186861314f2188c53b860d1cca1fac4b688f9114a30041fc854b089d12963df8a5d054a25945c187eb14ea2a043df8a1913ca26ac2528363148e1e744b3896f17e222746838b5d061a1834311861314ee29e42ea856f1e91129653a8a810f3e25bc6838967113a2fc43df8a1913ca26ac5ae830d0c4e188c53b84a50e5e39cc1e487cd0dee34aa252ca7b0d861292277c94f0e651296391886a83cf05dc0158a831032079a225cd350fd902fe47b80be83cf05dc5418a850056079c2528a8114ee29743ce8965170625b459988f90f7e28644f289ab103629fc22586490c9a29e42ba84ef148e19643f6872514f60e6608b8399093617121ccca1b135a0dc473b8407073119662ba8649143626b41fa87e906e2045c73b85c506ae29ec23e887689df154424f81210096176c6d884ae889715443ce896f1a0e25945c1896d114a34c43df8eab19821fbc3f5862508961cac73982ed1c520a843b844a582ee2a0454181e714ee2974542802b14ea12941ad83631036291c53f879d12ca25bc5c18d070cb2291c3df8a1913ca286c4d687ef0fd60fd41fc83f70e4a390c53d8e7714f112960bb8a7515022a0c542802b0f4225945c184a5148e206c53f84ef0cb31924326865889df13bc53a465994f215d478244a582ee2a0454181e714ee29d4542802b1506206c53f86590c9a29e42ba86510ca6192452e87a112ca2e0c4b68b331a62259c5c687bf1432279450d89ab135a12943f683f70cda29ec3ea8b9705222c3434c86008fab1a0410d86a08d33286c4d682ed0ed61bdc3f08a7d09be0b1a336c4930d7a1acc2e2834d0f3119663d08965170613be3df87eb094b1c8c3928a7d14f60e6e38486bd1b721bb20f3c17715022974542802b07360d8c40d8a4714fe079c53a8551094a301c66544a582ee1e744b78d0712ca2e0c52389e5150a301c22541e79502175434181e70fa629e41388e3f1a4d0e6e0bb8a81150a) (ReplayFast.packedGroup 6 0xd44fb8077007201e401b84a11772359c36a86bb0056241c1b983fd06a208dc05382e305b61a4c39087990dea0efc2ff84e8894300cc4e684a11392204479e44a1881200cc4e68763007200dc25086928a970b8c11b403593ee00d401b836d067912866b386bb036a27dc03b80790e421e64250835106b21ea42db88028943006400b8079046e029c17182db1012152c37a41b586ee01d64098b988067006400b8015006613dc4a285fd1c7d00ce0da8039006e00cc4e086930dee1a4435e89b50032005c00a86b9004e128448580750e4626b43d285b992da34c464641b593ee1e6203ac039006e00cc4e086930d221ae403b8019002e01e400a8075036a13dc14389450e4217f437a89d5101238642a5c5fb09d106d64fb82350d6e16e41ac407580ea00e401b803313821a4c34886b913ee01dc03c83b9036a0f6439041b5836a00e401b803313821a4c37b86910d7a26d400c8017002a1ae4013854b128a17f44ea88090c9227fc5938cc08bfb06d401c80370d261bdc00c8017002a128448589ad136225e203ac1b5007200dc34986f70032005c00a84a1121626b44fb879900ea20244ea89b10f3e259c44e89c50a961f344a241b58066270401b80390d22006400b80150d721a4c250879b13ee01dc01a83c1067e2484499854b128a0f1c48383fd0f320edc1dc82830dca0c0c0da80751012207a03ac075002a17f471541b5878201d421c8435036a0dc40ec403380662ee44e440a9902a342a019c019002e0054250890b135a1e7c4b68b3313ee26e43c489b113aa10240548b490d3e1a842a2821906b2128423e87630d2e1e6c4fb8039006600dc34887990dc216c426240a9936227542048019002e0054250890b135a2bac490879f12ce22744fb872310122004499880f128a235c4ff87b9120e346448182830cc202a24dcc019002e0054250890b135a1e7c4b3889d17e624cc2a589b912892d2600c8017002a128448589ad17e62682575c9f7006a00dc1b3833c935b27dc1ad835f135926c600c8017002a1edc70544a1936212824dcc9ff0f9526c64fb89a58ada1e62250c017003200541b78b49004e347c48c879d12ca2e0c4fb84a1022e0d4c41583f5081226c44ea87bf17e912863cd8d670dae26e42ed836f09422dec4d244a1802e006400a836f1c62248468f89191a2625b46988b49004e2bac4da8d671666259c5c6836101d227dc01c80370d261bdc25087230e4a27542048799101216dc1a94b4986de2d22250c36f006600dc721826304321a844d086a50f1e1282721c9f705d209643b58c530e4a38fe20489d495d700e401980370dae1a5413584cd0dee2baa718c9f7006a00dc1b4833c9c1713dc4a24d1f807200dc68f4e098d721a42701c6190f721f3a6fcc5610c32162a6fbc5cb1f45372e14183be9b7b225c0ff4db985b61bb26d8c283082a0efa6d6c1fd1e89363e32487fe9b0f1b243d94d7583c61f326adc81b0fb92f9e060815684030f3410049ff8032005c00a8be713fd351e3198d358ade16a2699c64d0f7a1fbc2f383f5029e0ee2617c81b185d347631587ca97cf006400b80150c462f9c2b7894a883b0cf420e833e9a2b158468a4d19876e1bb41e086f70fa1235e00c8017002a22c467d894b0c1a27fc2b78d4687a320c446b83d087331eec1cc4d1581d2251a686c3d9076d26b670189ac9a1710244004ce38c923422643c7bf07f236f2631c3610bc527de27b89f6972f173c2df4b4f8e5619443f54b0b87520a1a4fbc019002e00544a289f716152bae17485450ee127de4fb8b4f12fa2fc45754b4f8f762fcc5a787cc93ef1eec5f9835b172e259c44e87cd07820f1c4fb4c47878e25e2604c229080a0d5a5f9c039006e36d24fbc9f713592d3e1e38b4e97d70a0c3764be78032005c00a860d0c46351c4a54bb9807200dc5dc869297a71cdc6994aeb8032005c00a8aeb0f4224da054c66301512d263688b4897731c044e24bb58696050a5a4c033006e2d225cbc019002e0054575879d126d2d2e0e381c107752d26180826a95d72d3c00a801700322d244a28aeb16952d2600c8017002a359c5a486d3124d2e463db87251b0d2d2600c8017002a359c36680270d76246401b807915d608ec37b855117221da45a48725102627525c8c019002e00546b386cd004e2bac4dc8623006e01e411d86f712a6256c44e8d070f9633ec66087b7120e192459089d49693006401b807915d608ec37b87690e461c944ea87ff1002199c3328b4896f700d40198f5a96df188c67d4b5f90321eba5adcb5b19812d3e18789ac969701e401b8ef304752d2620c80a8964f339c3e84b218806204c4014b0b862e241a42fc85f12ed2bce29d860895d71e5c2e48d5a93d71c34385808093bf03fc19d49db87de0fc404049d78fba1f6c347819d177127462b08e8e937b059430449a987720aac1df49a18ed226465bf879e9307084c34749718f220ca24b1c2130e1a1c2c19c833d033202024aec36d06a1251e1e3861906562e442c549258cca1d4c4044923902639f2484cdbf0f1a36ea477c0df06160caa46fc81d1e79234e2d285a7033a2f4a463ce2f1691231623985209187007400f8044917b195461148ad8e6e1ac244dc5c10a7e227a44ac4791a15224e05980ad16dd221e38987da90ef15842f3485b8196040a280c2ff0f05)))) (q (q (ReplayFast.packedGroup 6 0x34fc51d8c791eea01bc081802316da2ca263cc6d5017202d463c4b2980de0c8459481029a7f025c04c809b1dbe284c7cb8f751a26259c44e8da11caa15bc69f8edf1426026c04c80971f2e3dd46898967113a23ec3e68fa7078231bc50f4c238ca2308a76fc8fb070e3dac47d8fa9040e237407980b7016a3b7a7d4cf6b11f602e405a8fa901e623741ba822504c53ea647d8375016e02d42e5814c9f2f3dac7cb8cf89ed701bc01184710ae224f42d185a90b963daa113c6bf017202d4103822698f3084c63c4fa7878e1f327d2c2131f470dec19c45d78bae3e861c687b29f370c7c3cc48fb942e23ec7cd8a3a853f0a7c14d82489f2f026404b809b0ade3e5c3dc8e549f3728ac7cb8a2b0f32026404b809b062e0c3c50f8f7506be311a7cbcf6115d928ae04c809701361ee43dd8e551e7a287a47dc5c9142e0dcc22e8a2f11f628dc36687b291f723ec5118ce5142624f42a88a2b1b1f1544496895519161da417582ed0e462764055899d0e4a1c9c52182931026363a515c8f714563992733c8131ccd3e5620483509f23115c70b4f8b850a1bb2428c3c110a13e262ba8b7c9da302e405b807100de3b4421e4f87844a0d427c2c021020d34fe3dd8d3e9ec3026404b809b0c46184c7b08a269f07203c454494f8af215dc46e4735929e1cd27bfc3d90fc131be05c80b706de31ba7bec56f195135fe1b38d7e9ef3008c0814f7786ba33f27b9c7b7017202dc21d843d07ea0f047b7ccd10fd93db63118d1a9ed732a40814f478132025c04d86490c9a39547a386049ed313fc27c867c9e8f139c7a34f658c9a1faa7b0c56f1ca93d6e187895c9eb3026404b809b0f7e1ef450f8f579caa3d5618b8d949ea315f42bd88dc9e9702e405a826b03d609a27a3c09700de3d1c010828502dd3d1e04c807111ba05b41434f4588ae12727a0c7030fb53cfe396876e965b1bdc59645958b2a11c46a44f3d8ade349279dc61f0c3a2c0279cc9d90156236a79bc2870ebe1bb279ac02102dd35fe1fe8d7e9e6718b43e74f2f816e02d4037814d0296032c0834f2d982a37c2724c3531c920d5a795c68d0d2609843704f298bca1f2c26786f70dd53c9e35d87ae9e4b15ec3cc4f238da6288a790c36f1af12c8e2be8b229e3f262c4c48911113a099c2c34f1d946618042738cf89e3715d4302860109ce353e3cc80d71a9e0c7446e451f8a3e14b43b44f19960a28ca78ac4e70c013c4e3968aee9e1f1afc5714f0188aa1e6277fcd951ca9201e19e80cb1ad5178e1b085e301d2201a77ac1cd0ced3bce40d88a89ddf1f6c21087e09dd70d6412d83528b2718cc2c94ee182da0ef276fc10f02853b6e5198739102a1e0a76cc5611a5d3b4e0b6860898db02e405b8c6c9da310ec20183f298ef0c2463b4ecf8ae23d0a676c45b0d19099e22d8cec844f089c1334d7f817202dc6bf4ecb8e1611bc375854108b13b1e1fe8ec3031a2bd2761c36706753ace180877e9d630d5400b83529d5f066c6278eab80460412754c2850de53a7e19e833903323a7a752c3db07ba0202750c313067a0ce434786910332144c74fc2b90101253e091894e9d2f1d444044e8585060edc17286ec8bdb0b0c2f64e778f961f3c37c83cb18e539c61eb8165033d39962b685c90b45398e28a819d010115a62b38568919f08ac35843fb878e0f341fd88cf18e5398673286730cee151c0c08b029cb7203c6aec7551ab9395e40d83010f0d2bce2b78af318b9392e509801d003e006c48d4e458982313a068c33d01a235aa463c7490d5d005600a88c693b700544ed48c3802a230a1cbc015072d27ae00a89ea9b8f00546e34e43802a396a4b1c01512c5275e00a89d691a700544694ae1802a2b8271fc0151dfd38d600a8ee09c6300547874e25802a3892715c0151c95387600a8e1c9c37005471a409f802a027a708c0151c35027600a809c808b005402249fb802a27ea050c0150141011e00a80469c1700547084049802a01224f9c01513e535be00a8d6e984b00546124d81802a36026e4c0151b9135ae00a8d6a97fb00545fe4bcb802a2f2a624c01518910b1e00a82c6989700546254b0d802a2c325a2c01516892c3e00a8b0e810300540404b09802a2c2257cc01515f1347e0ce819107752c9e5938d1e9acf17540814d1f802a1e5c02280491a3e009c6b3860d1c1624dc3ce896f1a0e17145ac86491982249a6dcc0150f2e36e2705cd6711ba18ec00a88191cad359e3ed8d670fc137a628284e896170aac5854db98b9238426b3c015084210ac4fd4d1f802a23745e54d19831e05ba653c7230d6d0a3e14782ba97eb066c32085a10b3a13125f9c2a9050d2dee00a8b7a978b0fa40cb87de9773064c21c4b8b832e07625bdc7230e4a27cc48c4b49802a011c022830f06ce0d52593c70912652bae10e8f030d4127fe1b783fd1bd127de20489d586de0d5a4e6cbc50b19090e1218b4c93931d345f549c58d8a209a4e0c65f0b7d26e624e85c4936b047c1ac49b18fca00aa4d6c23705c636e23bdc43708661dec40f49798fba203c01548d782162e2a408c78b0f8a34ba2fec80d100517ee40987ae89ef188c65344a18cfe1a0441440798c0201de2a186ea80731d3c3308808806f069c0d487ee806b20243ba880280670dc400cc1171055005627b8014802f0b8411b4015802e005400c8033139a) (q (ReplayFast.packedGroup 6 0x28ec0f38a1b0aa21e745f8893d044e28fc09686f90df63264519422787d23c620f3ca3b0642090451f87c51956079c51b82270f39079e51f80bb0172026404d881b0f061e1c36886b903ce1d8450f83d916c9089e51f87c5148632ac0bb849f013201c40398a33118e1c8c39286ed15d228bc23d85930fc20f6450f8287044e079a463c965170628fc3e28a431956026404b809b1a4e395451f8a4314661d8c49e85750fc20f6450f81e70f7e1fac5b68cb08f8b24f46558326848328ec05d80b9025a1bdc63d82411db628da120c12d0dee05dc24f809b00e628cc12087230dd62ba423d84e90ade3522120c55102ee116c0968a330f3a25b447c84a709622ccc698896718022fc437d86f9015626745158ccb0f9218a43e28623054a213c4188b010ede226445d88671086231c177835f1d9a09041948331061603b2515c12d14661bec37c855102ee116c3ce896712da22746008d3111f22ccc3b78b7d1b7e20445158a2696fb15440bb845b094e14a423e84b113b202ac04c8097133a026c4278c731602226445d8843118e214c177864f1d9a39545098575022e2df2463c47d05d60b0450b804d06c2339451786bf118d33964ec899d09021a843c8868103fe208406fc0df065931ee51d812d13b202ac4ce8a430f6e1e744b3896d12ca2fc444e8d31170636fc6728a370aa21be437d8b4f18f631cc329885319fb17b479f4ce59476290c1908ce5009e287c67e83211486013c50f812d0dee28cc3768285129e349267ec099012e026c3918d271ead3396521879d12ca2e0c3db812d0dee05dc05d80b90132025c04d86d10f021c8c3f58d27127a192472a85750c0218142298d4e9963026404d8a430ebe1bb47a386ea82ef05dc3468cab946631c637b870918e12ca62048b2916ab0c5c2098350875335c43e7417782ee28dc1d48b55143531fe187811706d60d525aaccdf0d2608344a78ca8875305dc51b8cdf0da20ea243ac11706e239221d4c32100e21a4c65682170f3215d46968a3284a324f4038806f0ada1a4c2d185a9042e172c010810282ef24f41d48a3b0daa1aec7328a2f144e09444aa898b16aa285c04d8099012e3dd42a88cfd02ee012c43a88f9095e120c67f8a431eb21c9402787eb0fda1dbc0d982c31e712d5649e8e65144e28bc04c830f06da2d52128c93d075228ec73286bb0daa32ac128835b144e28bc04c830f16ab3394682820d16aa33fc11b8eb1147e290c65886230e4a0cec6b68f7284a30ea451d86d50d7624f47328cab11ee228c4398a27145e285c2a88cfd061e0db4672804b1d9a118c22f8d0503f20834128824d1d620bb410d810b18fe04c2682c30f1ad6201c0108eb0995721cc5138177942e026c04c80971eea3ddc67e80e9009604c40858cff06e620ac0bb8a1e875330141d44c71825a28fa1d4cc710dee311c51f8a330df61be42a8849f188e28fc3b180b9016e026403886931932290c65586ed03da0a1c201894f0f320ea4188843304c225ca655c6930f3602e405b807100de1d243708f2b0426081c768894f0ff210cc69283f2993324f404c8097013631ec324864d1e36395263dc98b0f6e2d3c49689d9015626745ae867b0fd62c0401b8f12988f1d8c49e809901361f0c1938a33160a311c1f483d90ebe287c35f81e698f3008c0b74c7192aa154449e812d0ed228fc3918a33188f026403887090dda2c1434981ed07b20a1a2ebc62319de346a2cac6cd16c504b62ca8a2718f228ec2eb837f025a188c623897d122231c43cc4c799742311a638c55f129e162c1068c80988f04b404c80970136368477f45d78bae311c1ad8595144e188c3e18c711a36290c4098ed098e3311c2ca8a2706b6026c04c80971eea31c47bb8a1698e333fc52187b711be28dc4bb8b8312fa23044888623017202dc36a8c9918f628bc0fc87250fda0fd467e843301d2208c1e08793065d311e04d8099012e3dd451d8ba10b2a289c3118cfb0fa2287c1e08c7096db02e405a86bf18b5175e2eb8a3b16da24444be8595144e188c6824bb583f21a425b6c09b0132025c7ba812d0b2a289c3118b6d1a02208a5b6c5d719fa28ea2ebc09b0132025c7ba85d7143e20d63dd8c468baf1654513862319e204b42ca8a270c46026404b809b0f6e1ee43d08a43146639544b3889d0fa20f0420183b7050a3d443cc412d8bae026c04c8097025a28ec1878f75106a284c2ca87c300e201bc1c787bb07e6311c05c80b7016a01bc1ad831b0866041c5da483599561654513862306c203a43d08cb712ce1e2c41a48fb8f760f1c6ba412d86360c3c47d8a170b2a289c3118099012e026c7ba8cad18f2284c0748d3f1b1e1a4422d8ebb11f6285c63c8a130b2a289c04d8099012e3dd41828b6d0259363e36686d30d7628dc5118d8f145d34fe1ae80e9060a188c4ec80ab133a244446088230b2234fc6dd8e9908b6118c791869098f316543e1806f020e02e405b80b500e20e2c0a1834b062e2ca61f9843291f71654513862300de02e405b80b50132025c04d86d518f23dd408388fb071209ac13481f90f9625f44608b291a7f0c14074832f16db0f1c2eb4b2994260d340a148fb8f76175e18b8a1e8b2b34fc51d893d0bae23ec59485a90b2a1692594c6d50ae215cc46e83891e95175e69f8a3b11f62ca436a85d69653026c04c809711f6) (ReplayFast.packedGroup 6 0x158445f404f8642013a2c9c6bb0b251d6618d8a0e8eaf01ac0c680808c871d5c05387588c7f18fc03e864291bb1edc7a744a58ac212921fdc3cf07f5231e11c802a917f0c1c4a348bd8f76250a44ac02f1d3120fe3dd8f9c809f1f940274785807e1e123e2c4d51d951a661838d148bc702bc652459381163bf22c6c5711c750ebe4df8dfe848b1eec12243ab8e2a225211ec7bb04790ea62b68df484a3150c70c41e58f763e9a0d5c7bd117904b61b78c0881770c5c5834069852e01a205cc2db03c902de29c8f44816b07b45f940ab80d6007400d801f1231026e45f809980d6006c00f801d13e5025e0358c1080e7007471a406f8c461e944b38b8d113a1f3c3c5858680d701ac51d837300dd01c61ec87de80df01ac2c98a3a80d701cc511806b142e1b5c0378a27195602aa037c0731446026c04c809707563dd42bf807100d6285c0398a230dae02dc51f806f146e026c04c809707563dd405c80b516da0dbc5178c6504d609a43d28a4303f208644b3896d0e4a300459986a1146625c463883c1127a1f8205bc6230f3a259c44e80b70136026404b83ab1eea33ec50f807314461b5c05c80b506de31bc13583c103f20ea205bc09b0132025c1d58f750afe01cc511807186b60d845858a1280d701ac0388a3f025a1bdc0558a270c460eac11c868f0d1a32b422d80b712ce2e346808586816f026c04c8097075639bc7ba40ab80e6307c511407180e2287c11c87c507561e6c0d5406f817602e466f881b0f0d01ae04d8099012e0eac7ba835f04721e6c0398a230d9e1af451b8a2f0f3e25945c1806b14861d7c0d58725143e01bc51f807187b224f478c406f825a1edc37b8a33127a1fac37686eb1e8e0a144a7406b80d601cc51186cf146e026c04c809707563dd41af86bd0f3e259c600889d047202ac037899d08120dc450980b7147e04b437d890900e21bdc37c8a33143e212c18b8251085600141db8285046e0d6464e88dd02e2253c245846b12f509460398a230136026404b83ab1eea0d7c35e8a2f0f3e25b4599896718022e3411c89d9133a31b440083c10e4623bc3ea88290cfe1a7c22085e3144e11dc12840b7881201cc51186bd0d9e026404d8d09101e20fc3ed880118e21d6a038c09b0132025c1d58f75060e01cc51183c719f622c4195860d1ec2289c06e84770b5101ae0398a230d7a08e41d580b9016e0264038806f00d608dc1d78c6516510ebe0398a230d9e0eac11c879b0356287c1fe80b9016e10cc6d2843a80d7076c5be806b118e289a035ca1300e6288c3678a370136026404b83ab1eea0d7c35e8a2f0f3e25b46988967171a2764055899d01d216341d784410d3201ac2c28f170e4e2f6a34cc09b0132025c1d58f7501d230045c6807313b202ac4ce846511c2239c756882110460c2c312832d03fa01b21d7c09b0132025c1d58f7506be01cc51186cf146e1af4517879f12ce03a42c6845b12de341c4b68b33146631c46238a3f0c460ebc34c8c688b1b30045c6809b0132025c1d58f7513b202ac4ce858d0b221e4c31086251d320cb25bec8c7144e0eac0398a230afe2c2e2e78f2e87570eac5858a1687570eac1ad8073144602e405a82130dae09aa585cb0b14760eac0398a2306c6284c2e78cbc96170eac1ad859380e637bc51143ab80e6288c1d584f786fe37ba1d7c12d0df6188c4ec80ab133a1c9c39487650ce619f40d481cf1dc50eae1d78a3b0f4a259c4b68b3312ca2e0c1d5889d0b26289c05c80b71afe0d9c2048a1f18ca10cc51f83c109ed164e1d78a3b00e6288c3d2896d166625945c183ab0d7a1b5c04c84770b2628fc09686f70d26083411b896b861e0d9c7ca45938b263e0a1d5c07314461af43678a3b012e026404d8a2f146e290c3928d271caa0eac3508219061e0d9c7ac835107ea1fb21d5c575146e0eac5178a430e4a1e243f58a3318e232c21d7ca3b00e6288c1d7846b19061e641d7845b118e289c04c80970136157c2ba8e550c1e2e7a1d7c073144602ec05a83ae918f24f40398683144516be06e833a875f133426385af091633e2113c021041a35aa0f3cd07198105de18e879880e732ac0f380bb017201cc3668d3880e728cc1d78227013201c404d896b0ebe01cc37681f511ba0c7c143407382ee089c1d78073093e11ec04d809912d61d7c4634a1b8c9a1fac4c78d070481231e04d88c692d705dc039849f075e11ec0f386bb0d1e25ac2b98d4892d71aec49e806f11ba08342e48d550f660e2c08143af844e079c0bb80b9016e0264038809b004a114c655896b143620745198ae90de61d7c1438b0b0d760c441d7868f042e0e242194a1b9e0205da4b5c025044e079c0bb809900e2026c4b58a3315d21d7c35d87af0d1e0dfc5e7821692d702ec05c8d28844f33fc0f3c17703ce286c113847119062692463c7990ade25aa113ca3b118e28fc113817708b6127c04c809700de026c0398a2708f6191c311845508a634bc2b08e550cba1802463c7c5044f32ac52181e71436089c51b88c714570fa46ad48c7947e28cc521893d1476089c51b8bd7145e1e744b78d0712ca2e0c4b3889d0f6e04b40f38a1b02ee27640558099012e267404d88c70fd61c8c3988a2b1caa184c3e78677054600dc7304a2b8aea2ba467c48c78132025c04d86490c9a39542ba8f1c848319343098672844f))) (q (q (ReplayFast.packedGroup 6 0x1fbc4c58bf10f3a2b3a7e2c22503ed3f0e285847a9f831bdc3e54fbf838606f41df4d558c6a35527dec07d00fe0fca78ac57b1e293eee109837b06813d6600e8f589ec30bdc202843a8e370fbc38d87dc9ea315bc5798d4b0c1121562d480dd10a93b6e0408ebb1db53c8e2bc811b0b8939a61038b429c3f03fc6fb4e078d7e1ac20a8c1511cd12526333866500e51bfe03689490dfd356e18d8319164d1fe652c8e0715ad1ab635687f78cce19943fc87fb0fee026433386651ab608d470f83191f4e1ada70fc23506b23d842dd8e1e9ab70c6c00d8235173d1fe635686650cce1fe408e831b0036106467c47f99a161ab433387550e92356c79189328d5b1ab43fc8c348d5b00847a886ad0832106c79546ad9ea20c6c40486ad173d1fe63fc880916da3e746bb8fa70b8a3bf43cb804706b11fe620c841b0ff23c8c795809901423eb47dcc34f0d6d3ede18c809c97cf171c5f34327864e1f7c1f683969f6b045c1b883569617171c5854fb38832106c00f41038b4e32d40814fb1822e34441ba8d5b1f5f08a41ab4ae38d9612345714fad803e125477e4fab883604641ac4fa982260d5a7d3c49900913e7608f8f009ec326d41ac8b9f1e023e3c02249b5883626d27abcf571ec12ed622d8bb49f2f047c20383589e8f126c20384051e8d3e560258dc09f1f126435b4f8187fa0ee27bbc9711e413dce16b87829ed7064c0ec4f61838e150c1728f598036007c49a4f578a86071c172801c9ea304742bc85c49e9f0bf41454f4b880e025c1878367080a230c1aa4f47803a3caa7a2c74d0e96230a79fc89710953cee333811f0836028c6bb86ad1dfa17142bc809c9e73139c6324f2f861e0da46bc4f2b8932126c00d80489e4708cc00e87531bc13c7611a8d8f0b893c6e1f381d89e331d3c4044bf9913a36823d2c36300961e945fc81309e2f0d8c0258bae9e270abc1814f018ea61d544614eff842a37d43494efd9ab615dc2e24ef1862a0c4c49a4ee385aa0c0a381c51510321c0c21c8435032e0e2c04082ad1b260eea381c515056602040c88d1f07720b4c18e83030e060a2276fc389086a10dc17e8197010135861b8882a8e8b3584400874511853b463ec8ed09db703ec19d4ed1867603ec5fe4ecb8c3217aa75dc3e707ca0202752c5610c1e32da750c56f18ba18040b284df01013a7e37a897501713a661bb80549cdf17246914dc587c23712731c3770f65390e1b4830f1be938fe3ee87db0c76276a71dc41916d938de10386909c6b20646e447198fbe1f6c38c89da97df1bdc64647f1841a1a4a32ac7c112ce259444e8b830cb22fbc3f8872b0caa1faa3f8c3f9047a1f043f888531ced2fbe4b28b830cb2259c44e823d0f821fbc5f7865710a62bbc79d8e769c63083419e4e2388320072140c2810039386611982250dc116662cc83ef07e238622ccc797067e388c2cc83970fc138ae0f583589c4b103c00e4e238f2e040419f4e1d87ae0f54040409b8d7a026a70dc3e307c2020270cc081072e388a708c3fd06a131863f68bef18c137fe39d873d00352de62ee8a0716f101ae0358e629beb01ac74f4dcd80d63a8200ac06b0029276e03589da872f01ac1cb49eb80d627aa6e3c06b1b8d37260358e4292c701ac4b149d780d6275a469c06b11a52b860358ae09b4b01ac7784d8f80d638fa6c2c06b1c6136060358e249aff01ac7154d7180d638726b7c06b1c3535ae0358e10803b01ac00e401b80d6006a00fc06b003d356e0358e369aa301ac6b74c2580d630926a7c06b1b0135260358dc8989b01ac6264bfd80d62ff25e5c06b179531260358c48858f01ac1634c4b80d6312a586c06b1619167e035859e968b01ac5a2405580d6015202bc06b00ad2cfe0358b3e810301ac0404b0980d62c2257cc06b15f134fe15183d09a7301ac31a8631010134b61df8d29831e05c268ac3751d6d3406035801f1f0133fe03586610cc6354267cc801128e0d62672c06b1ade1c8266fc06b0426260c34885131d3d32f60358ea499630ae415b8340898701ac36384c70986176402a4cad80d62be43764cab80d6007c7c7497180d60d5435989710d6132966c28768993b14f464cc5750c163e243008c838322288a63dc415076e0b7c4044547838e3732241c4830a8e12ba638cc6f15be1ee45604c6f8f6e1ef455f4c6d957a1ef456e4c658de61bac16f8286988f01ac00e801b003e241a608c3e916c9302616e828697e701ac40c8ae097cf01ac23b8f490d1a1a4465a8515056e02025edc53908ae13a25ebc02509c60a225b0c6cb16c12e7e08e835896fb081c7104b6d8eaa2022511c1bd14452ca635c86b0963b186468d4b0b891e16f20d7c5eb0bca06bc5f34b078e8a1ffa298c5311f61290e3db8b1c947f00ac5394a3b8452314a51bc2350d611fd645a89890fe9149e5c188850fde1fac2f282d10a4e3182519c50709d528be3058601032205ba513c07b0c8d288e069816e918701ac00d88c2943f140c30586010322143432345038a62140c2ad4a17832214443234a1384520d42507c1c5128d276620c89d893e719943a787fe93b31d4440049b185ca1d6a4cec06b003a007c00d894492e3070c59f494f80a609aa4a3c2e300e701ac039494380d6199c71b801d0036011c0228358927b36cc3e544a58f82129248cc321118d242611c89b0917f) (ReplayFast.packedGroup 6 0x2e0c3f68723080e397c7fd49878056311a3feca9319f62a021a1cbc10f3904ee2bd813a84ff1e647008315013904ee01184e70275005605580150bde09fc25f83428a03206462444bf8daa0d2e6548fda868709fc7f5834308d600540e380ab0c921a2430683f50cb6007c25f82dd05ae0d2c58682bb0fae3c942808add15462b545ad87ee8a031e744b28b830fde2a9c6658ad8869700547e3827f868609fc00a434381561a241a585a106861404301836d17d114061a180ab069618cc7e38014868702ac1a58d390b3611dc00a85ef0c1a1fec3308799097e14043d883430f3114063fe87fb0a02071c32484191c460c6c4c38d011996009a1a5c015015617bc6278e45096e0d2a00ac0ab002a008c2bd8ccc962f33ec53e43e38336067419f40158156144480583e3002a2c5c3448fee962f18cc2cd85a108ee1a2430683f520561b848168b171f662b3a816c36917d140ae35f8f7d1fb500561f180ab20161a243688fdb0a2200521f1c0ab201615bc1f150278f3a259c44e8ad1204729f467d8a8ea0373aec7dd43e388320f8a805c0ab1fe7313c7228fe5896e3f727ebc30f1fad3f465448ab5009e29da7d9cfeb203a1e744b39013113a29f467d901b15a53dce4078c489eaf0dac5f443e387c62c643cc4de384f6378c00e4f2d99b2070c0df809d0636036a792c2e51ee5379600f801d1fe53336229813a96330c6418d80a087c70f8c6a5801b02750f8e05281bf1a96182a1d8c8191cf90d2e6ca834b0b8104ee09d860a84ff19847d9413b832206fc0b740ab87ea09fc09d8de51fd20f8c05584710ade3f9466683b11fa202844a289350f6e409c36686bb0ebe2c62666c56f07621ff458ccb190dd90ec62b78c5d07621e621f1cb0507c20f8c1d380810a0a1bca055c13b1fd2379413f83f5204602ac0e38fd1199a1b4c2358935128a1edc7924ccd8156071c09d8fe9204609fc1fa901f0dd6150c7ab801f133a1edc66690268157408c09d8fe90d12379413f83f51e2a2c8c8059021014224d44a284df203e08ec35e86cf1a0202ac01387251e5932f665e833ea047104c6f2500b8c0e0ecc3794de5a01611e47ec900b08e209fc7f2813b1fd21a2423c8de504a2006c62383f5128a1eec8118935002a3dd481390298daa013a813c01b1e49408e8058fe5027609fc344847108f219746f2c56f1fd20fd462e86011bca053c0b784e5120e01ec0c78c090fc21bb44a287230f76408c49a80151eea00a444789891be133363668ccca047379402280491f11402e09d8fe904fe408c0e38251003e402423a86d320163f644ce500b838e006c00f8c470c920fd43dd865d201540962ba8ffca04704ec7f4827f1e2a402426084b72042379402285c29bcb15f46f2801aa04306fc04e857d0c09402680f847b00fe3192792c9350c92402209dc27f1e4a04ea805c937181e24d2804c7ef182a24da7e8c01b0a763b4a792c31720161e62777c3171e493b4e2be8ed282773bbc3448409027611e47e88fef802a180a7e8c13b04fe10248048fef1fa1400e561872515993f462b7900299b70c5466d4015861e0d9c00a833897631f3c48dc623155904ee20284090d1209fc48d86bb0daa08dc301837316a60c3c19c8d0517d2108409d8bb09237102470a83f51fa2246a80bc75d01313fbe32484051c2a0fd432d801b1fde340248dd0090d1209fc81087970af615f480b8907126e252c4a28047008a24841e3830706aa318c1b8891aa04309fc801501f8a0a114c23d501d95be2b2456d8ad7150629641b08b86a0372a343928a90a033288c30350179fae0d9c2828be91fbe181a80aca9315ba013c540501392ca2e0c3f68ad2a0233aec19f4223844605ba807c223013d403600089a2a01715ec2be8932a01302946a58fe6a00f3f8c53e500580562a5a5abcb57135d400e3cc86050c02035c800cd4b08a602827ffc81d114d3ff632d801f0036382a7fdc5bf1a463fe6461811d092a012225fc4bf0a1615627fbc30f18653fd62bd857d01413f1e70a8fc69fe7006c4994fc78c920fd47e34feb95a61efc5474fdf819a3f7a70ace1515a1135e2bd857d013d09fe26b827f1fca007416e80970d123faa7f2c1c7037e317213fc4d7004a3f943448ff104fe00740b581c70c0e352c26f828508f61bb435e86cf0ebd09fe18e82e104fe07da7f8c415082e00727f7cc0f15a53f3e7e58fce9fcb135c3448fe51a963fa4203801c9fdb37f43df8a949fd30b9416e86ec9fcb3f947f481c7003a025c16e8feb863207da7f4c60702be007404b82dd03ee1e5c3004fcf9f9e2b7a7f2cfe51fcf071c0df86069fcb008400e809702de0b74304879703ed388e20d8e229fc7013c547420986323f5c080820901013f7e0c6816e89af3f7c26b4fe18da23f6a7efc56f19b1180e36a8fda827b0c643708e190c060dbc1aa8057027204f42d24f4f80562a52301c3190dc238641b781f71e9e098a014c3070051135e012860309ae14e429d847b09823f724e6c9cd0f39052e0a4814b0326041a7eec5750b793f6e0158a8e8c070ff432d86029fb30b1c3f04fd79d763f561b3833885170c64012847b1c320a2a301c0a5004a00842ba860302de01f423d8fd3898212dc2de428b83ee01fc1454fd18c923f1e7e38ad29f9f1edc5684fcd86fa277a7e5c7b715a53f2617e82ba9f8f)) (q (ReplayFast.packedGroup 6 0xbec21c84330eea0b9c1a28798a0a73bbc80b504d8af6018c03c9049003d366618e8d989fe70c747f941f7844a0d4413081f6a097400c3f5503182d60efa817c3e10fc140ae29f85430d6d405e7aa8108a01f0c7404f80a1013a405a79bcf37155d40261dc83bf05560f5c0404ff3850a0efa7e9c6eb20921d7a792c56f1f8e16925dcc23506a112de39286a48213042425b86d5177215bc792905a99c3412403c8ce09e4b3df45dcc1090da61aec3668689096e08ec627904b00fa1b4c62786d51fb61b4c80f8f250d120dfc19e85751f8d12de08486bb096d2d6e1b98cae896f04245dc856f002a1e6440988a710262d6c3d584b71e4a374c3044fb399822a7a25bc7a70f56200c40090530cc619843a884b69773042400a86890d9a1b4c11d8c4f203e01f479287991026200c40086630cc22ee482a875a9e6f188c56b4f2d8c462b22792c7970c12018c6a1410982122d6c2ba879906320c6c7054e459bfa1f3a485cdfd06851dee1b7843486930d246cb85410939130608988c28213242c08487e10ef6130435f904c89831dec567890b0ef604243f0801518ea130480f847b00fa312c7f58ad320061b843ce896517061fac32486010c0e1e5c796477ba0c21dea6adcd5b0f311dee48581090fc213043bd86d1209631d623c82c68ef71f842608c4b0dc1130623a82c68213242c08486d10ef63f6c485877b02121ae436880150d12130423c86891fad13067ed8367061e3adc68244b780e6230c1ab413d8a7e1272084c1090ef6242c34480150aea12dc26086e118ea0dbc3ac905703d204f263ad01f08f601f43708e1515a62b3c8018c75144640c43034c759dd62c6472244c18aea0054260811d19b20112260cc751b0a405c58c8358896f15d426084b70d7a3f4c7d9835b0c922b4c8019047159d391679286010c1219247228bff045240aa792c57d205d37fe548804f14fd034e069804498eb35dc11a809f06360d62084c77b02121b3c35c80a51a960a2c24e8bad8aea2eb2579ca950c462a22084c77b014a352c4858015021215bc031428b838a0a2a48cc1bd0b890a2e0de8606821302946a580a30d12042436b828b013a15f403141099f6e028c344891908f60a2c03e809d1ad215f40b4811901b62ecc08449198d1211d47eb8fda8ef72bcc2b7807908f2242c3bd86d10d1231d47eb802b1232311c7fe900e92331cf46ff8c47195624647ba4c7595e615bc7924af38ef61b3c00a901f20121bac37981f10e760a040fa8ff320be0d62490c0fd0b4901e6272807885eb09dc17a82ba8ef731d4485801512424184370904b06de11e440f877b086a0bdc17e80811ba6074c5798f36a0c3248448580150d7e41842b78ca920b541866ed901f2012415437983191aee3fcc82fc1c50c0d01de27280769f470c3c7d1492192161a2436b84751fae24846ca505d85620fca825d01f08f6402437586f3209201f4010904b014a1d7a821c575014a410c32f860498eb242c00a8c750d7a1afc82e8ebb061e0d9c28283510d521baa82ecfbd08f615bc82dc9210f3131d6485801520b61b8463a8fbd08f615bc82c8798a0b70f0422d84770dae11d475d8fd1005640547a78a5f14e60d7c03750598632416263acebb07ca0c3c28286f318ca07c4629492198ea0c6418d8907009e248281ec3a3206f0e740d6815892173dcc485502f8f2e0d640399037008d0a763b7829d0ed1242e2ba890a9f1b0e8c7c6839e9ea31eec817490b92163c967db87989267006c0b1903d0101242e792890b126611dc00a865d1ea1416618d905786de27ea7a8c56f15ee20246cf89470ea21b8446189d49e4b24cc39c80151e49374e0c78dd284b309642194933921615bc7a8879901ae0c64499490b8aea242a81bc797045e0d625dcc7971c42135a4e6c1991771242e81b8af720aa1b5c4858798928b03a44e6490b99520c6418d8921128a252c483893712160d7c4585055a03e4024824801ca06f005432e9036a0a7352c81986611009414626f8fd8a09f032c022504d87d23f6a825c16f0502150c30350498dd60b7c37950479fda2ffa79bc01d1e6d41161c38148a087028c3af8feea083028c3af503f952233ec53f503d8ea209dc376503b82d202727dbc31b1f6d40e60f28a7ca06f20248198600a06b083c19c50338a7a352a818c64919d140be1e383a2a0570d6c1ab500b8b82032c7054ffd85021bb27fdc27b0de53fbe0af81691fde02027f9c1bd02d20d640f8809c9f8f18047e386089fdf397c04e4fe58e7202a27eec35306a2011411788c29f8f07047ef4fb38cb6197c2e08759118607a47054f2d94463baa792c8151001391600d816e9bc70be411482e6999b0dfc19d4cbd863a24ca5e0c27d0de50d2632e8fdc82770c4465e401587fa0052055c6ed0de613943af40158156144434480151fd2102409d83490476168469c856f0daa3fa47968ca90f32378c63a8b190636241c0278f748277009409d8251038e007a1a4c0ab16b60d242b785ef1fca313a1a4c0ab16b600547f48bc11a720d240e38de31ff92f060558b5b081200547f48c4f096e1af43678fdd0be21bac2a1875e96b7166c72243498812005434480ab1fe616842cd86331a723fa46548b5b1e5a378c1b782fd0f320c6c1a4804304c52d6e1fa802b152a2a4c52f8a9714e637f41af87a312ca) (ReplayFast.packedGroup 6 0x1c2410689db09be319250bcacf0366285c187836707d20ce43438215161a1f8250bc1f71eaa3fac0d98a17182a1b5c801906920960fd43248c4b0dee1e744b68d31159a3a9c3b44c4b98920a3c62587e107da338412a869299c3275451186050f2e35b2625cd011619285e7aa900683ef312c0d9c28f03ee285c0d9830f06d2234456941b39eaa06cc0fb8add15a62a1456f8ba10aea2a5c14781e50dee414c1654a1783ee3d5483690048c5718b43158c7283ef0a3c50b8d7b03ee0c3c12cc36911a107de6bd836f0aea09645408a171eaa2a4c56d81b3051e07dc4c4889d03ca1ff437b860d20a6338403c84df208632447f481e90eb227ea0fbc5751af6285c12c8ac703662b543928f551fda0a3c3f687eb07ea19243ac8e5920b227bc0fb90569cb3139c80b8f151c5b182c0c889ea9af73d5412c8a93009e2a041b3825903663d54549804f15020c3c50b828f0c86414c3498215041a319449b84df010203d47164a1784b22b3a468c21312c61a4a12cd06d04b1043e08780448c871a1c3858df4869b03ec1a042599eaa06cc12c834d0dae3d3c0158fed0dae37fc1478a8d14be29cc392835f208e192432140ab935a41c411780aa8977171425d85be8c87297c539835f0f3e259c44e8642869b1e747aa81b304b21b84468828f1fda15d43cc8305069a0fd482c84e7202e11644f58d7b142e18026bdc5bb025a417a68ccc01113a3bba468cfed051e2a543ce8a91151a1c944b38965113a2e0c3f586490c8715d43cc83190636241c78a90170c1a3f021a6c96517061fb47418e5912ce22745f883c703ca1bdc46842599eaa06cc7f690070dae2a3c11c900304b2282451e8aa515ae15443ce896d12ca34c45c1829d0ede19646438b4f1af509667aa81b31fda401c5478fe106b61e742ba86d72006190c147896712ca404c44e888f17060fd458b904b0eb2183432486010c0a40e412c80b7029e1bdc3e48305063227ec2e283a30d2613841a6811f04da097c1738a2684b30fd4775811f023a2c5c3068605144634640c582589fc31e7c4b38c01113a0a3c53e8ad11ddf07945968b4c974f418469c84a883673d547f081b320da2b7c54b86d10e020a3c5428307078e1a4c56e8a71150a0d7c0fc8ba6836741b40d94d0f8ade040477741b39eaa1b440d99014905b061c41648d191a2262c1ce87ed04da343a0d9cf551fc21c0436786d1051e06ca838c1f1135941be1e38307073906ce0d98f9380562a320d9c02b0365278e1af8363148d06ce4f18a7314be0d7c3cf896517062a1c50e89e90aea3fb45ff87ed0c920fd40d98a49022e171405b904910e906ce32881b306be1e7c4b688a50096236c10e8f9293c71c8c4f14fe19fc241b62ba8ca8851f1a141474fe19eaa3f82835c35d0261419e385906713d541a680187eca0cf0594831ce1d1f030c5c7c050619a723172583c661160d41562a987829c4b10447124ee1863e3b82829c57b202f139c22c86eb201f15047e94eef9a7216a276dc48b08b136962bd86050c02059426d80809a0308443494b2382da2c8c4d483b90c1634e40ce85070c8d32f653e835f14d104264b98109042d32661be8eda9923006c6804beb8e7a2faa5f6c5c5022a176a5d6c0b70b89289e00f88c313712166272873b0dd517be1e687ce84371cc442941fb83f60c2410d8858869701fc513434597da0ef416e828882130ad41dd4015802a0a3c1a281091b3e202481987530d4e2db41a58c990d7a144464884bf189e15bc65e44bf8af6007c0b5860a82130d141a58015097e15bc69c847102122eb42fc85ef04fa36925d6c34b097e0a3c23881090ade34e435c83450c162f040b6900f0f3112fe14786bd068a0d2c288901f08f6008c2bd84510c1606447778a23175a05ba147c4bf16760a3a50bc1910c150a3e25f8f731eaa0424011834b097e18e4229857b068a182c0b780a3014a2c3423580250d12144462582c70dc23f4c17e828e897f3d5408484530af612fc1a28a170695242e1e0890aa003154454c4f9ba0062b4a50bca170c153c3639c8ae88bdf182c82989a9063e400225fc34b0ade005423881090bde12fc6d2cd390de617e483145ef88e234e42b7827d097f3e6c65e43e185561bca1a2c65b0cba0d141f0834b0be217bc35d87991fa60c5c25f4c379c3a0eea59dc8191b490f863668345a0c2197400a834b0be60d14586901720be0f8461b8451159e3fac59d86490f3a25945c18ad30fd61c8c7864b3b8c9241521f0c3e1167530de6258345a0c20d2c2f78649068a197461b505b95da2b4261bcad31eaa30dc35f905a986f2b4c7e78c36868b418480b905f069614448338647033a065c03d80250bde00547aa828d0689419e2389016a0cb17cc69c9063862e26a2830d017069617c4824905ea0a70c7413c83be997b32f43cc50178696042418b85ef0f310d2e80b857b08a6180432e9053202e114c826834b0af612fa82fc65b0cbe007a629c5430eb90d2e80b84530af60d2c300425986de0964629505595a630de5678c1520950d2e32e901708a6414c826801506951dd6180836f08650d2e012802308a615ec3048c3700f60a340c580631a3211ac3ba90550d7e0d2a82dcca9200d415632186e10cb6007c17b843304b60b9a3bac0250046114c2bd8609186e01ec146818b00c6346432d801f068b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ec0558bb70f5e0ddc7ed4b198f0e37742ac44bb9a1204161b9810483ef43547ed4105820a07dc56842cb8d1a366c22c41f7820a12ec6fe80ab0f5e20741658dcd0f6617446f7805715a6400c18789b9217a3ac40fb8215008a2b3455686231d4e329437b868d203e11bc75d8081067606340cd86069373084c7d1842d04d512ee05585fa85970b2c56880ab05961ecc2e88b19175a2a3a165c0ab0f5e17ec3d985d11bde015c2ba84bb0f322d0c0f789b9218227ec2128269059526e62ba80d701aa2f244dc4bad8c4629f481183c7060e25f448888c114a603a41978bb50b212c660558def0aea2ab425d8799168607bc5d6410581561ecc2ba84bb0b561e6418c89fb1632027c08250db84263e8a6e6c20d1b9943661098cdf0d2211ac77850d78a221a3286ad0d50e021a34347901f1c654356380868d0d1e407c108820718c9434e39485e2a1a308345a150cfa03e433682490cb816a1bca5d6c31b129504162ba85cd144e06fc0e18bad0c150336066818d02093e862e88fa0a1930c143c98b310675089e28a850d0f0d046e0748a52815702ac280811a83ef047475840ab844e046c0fb8a8d15961b5405590c3809e29ea055c1f701562b0a0fbc11b218e046c36990c303ee15d408d86d5059728fc165804f1fb612ec3cc83190636241a165cad309760b2a862c437087a101418150839bfe2b62820cad70e4a2b7a4aec0a5208123ce1bf8cae84370124050908283ef086c08d828f061e0db40fb8d391cc9091e18780a3080e08dc4ae421b8436089e863811a843702ac56880ab15a602ac08d86d3153e431408d86d30daa02ac1b69003159a0c3c12382271d62047402290bd042a0a3c1238e15151e270c4fe8a3114d2246c5298ea70096329437d86f9219211f425788f511e622745c1821b0fd54326187836d0aea16f422c87a709c2136c7a580811d7641ec21b40ab823643140554b538626089a055c6d5051e0db41878ca90c8615f42bd8693015608340228b52a17b0db485e4ca5994a1f2a863c81318694316366811aa187172485d50c183d6011a85fc30f1e963f7285dc575217616fa85ec2471a0942ee2de80b7190542263ff90bb1005088e38e90888237088c08d8acea1770d244d84c838c02320c30550b984220aea2facb0d0bea1c447fd503b9e2a40ec30250b78e3e082c34950b5842a1a4a859c53d09d50cde19b87e0a05b084c816422384463dcc0d950b18c66425a857c4191011429e5828605056a42760c780809ffb047c4614ae1901e2b8264ec4df0dd5135e05280a30eb50d262a08c9c8447046c7fe828f006a088c3ad834915a21e744b3889d1c2a429c84e84d6a14f1e744b3889d123632a481143499ffa00d408d82230eb6028c1a4422382363ff405283490f3a259c568889d0a7a029470a828f04463fd484ec91b0f961bdc349820d2045088e30586010322088a1a4ce15051e425c3ce8967113a429c568411b86923ff40d987510e9e0a3c08d44bb9e2a0d2e1a58e2c823715d476d84bb0f32230c0de811b008a182c0f786e30d25410e1548afe869306cc14780350dc2410c7fe87510e9e42b41a44bed8dee27ac37187cb02be18343034349836615d4513909d1c5a12745f683489c5b139c78a8e2d1e71410e2b79043215b084476a4ffd921e06ca499cffd1266027a853c60d214e34e2855c6351a7227ac76a82a90dd9429e3e586f70d260854811497589ca25d2851c37b040a0d02849c2fd086520163a3840b100900d60d9865d212600d2591c417013a2c1e2be8b22806b06cc32e81b3006a06cc853828f2146106c20c8b071bc942a67ba83c7188d428e39c8701214541be3dd906ea14f20540d950a598ba34d40df8fdea1473fa437680b50d2542062729080a1431d1c054509f902a30d248dc91b15a1427632e81c3037e182c25d8baca1372e840f25099882a35bc04f50978ade18147ef85a8a12b104c64f504d89ce4132849c1b3082600d2687c07b1a1d25ee2bd897a84df1ca43b2826f15dd3b8613e8ee115fe24d2848cfc71a69140e281855b0a6e1baa847c79319854236539836114913b8613e8ee0a11717542d150898c6e1f6a843caf90fc1421629e875ea107156c262508192ea3a8283fc3c11f4541f637c86271a3541ee0c98195067541e618e83bc9dcf071c773507785ba0ee283ac3f520e70dbc838cf870eb2415a7c3c3191f0d3bbe70e8eea990b16442c380eb1909086e3db86510ca609147778c7304361fb282cc79d12ce22747b650478f96079457950439a72418430084df0eae34d281cc8592072007279cc0251e7140e639e8ffc8407080c13d82baa02f137c75450138c46252a6b7c31d1add2c8e18f8b229d4334e47504edb89ce3b6a799ce1d07fa3cca7f0c03314e53f0605980af0cf93cce18b8eea9957006c6554f0393b61f8277fccc91cb93bbe1228e729dd70ee41db81651cb109267818df105860b341244e5984fa02026bdc041007e1a8a670c3cf1e65285e7a5835283ef01fc77f41b383ee06cc1478ce10e123d543498a171af64012670c1f715a5312e07c8d34942f312c67041f7851e06cc50b87090d263d540fb8d7b840e08446328b0d20a107de14781b3142e1c2434981f720a634044b986ed0de6137c2728fd90ebe2c3410585ab013d34061f48ce1842a2c345824c4b856a) (q (ReplayFast.packedGroup 6 0x409c32e87551d4240bc2018fb3207b44ac6b1502f8c661c44817503390a60e62813c65d0eaa3e763a8890e9b4b15bc31990b108f2429c85e4c83901e3722583c26d20792bb66d88d628eab449c5678c830eaa18cc5838e15013219740558d390c1a2b4457686f71adb08543474c9b8a8a326a641c7550c662c1c63dc60d204d2c1e04c865d0eaa34e43188c830c66100c58383d5121e0c5c05d906318f61d6c13c85f90a8239ec0504c83880620544014ba782d6358a48cc20b0d1d1d563aa80990ade197430080b70c0a17140de88c30a7a243a3aac56f0cba180405380a31a96102c6cb8803128e0b7c84b84bf862e35b405d42ad8702337a06bca7b078e2b2204cc0d70132197489f8d9f0ade2bdc30290a5037e44ec88940998e92197488f90811656026206bc65d0ade035c39f86b91b2e2f84898911281af19742b791410ea61d5415680d71a7218cc25f9103056e320c2cd85be897f450432e856f0d4e3e7206bc56f0f32180430290332166035c84b8fa712310ab62b787990cba05dc18f83111f4e2dec2e28471097e136c00f81151b4a2e9c35f82ac9f3b3e742e251418cba243a89fc7491b3e34e44ba8e3b227b103404c5103a206352c34690ef21bd44c60529130a16700940f790b30a121a4a89dc685002944e66658aa4a26f03e409d42ad8ade1e64188817708e2007c20b816b021230dc1568692a26b0c745934da58ade05dc34682b70f3233946d2831f008d33560ea8cd4a267320c2758a3300fa288a09dc31102760f6c15483bca26320240df8a330c16115c357512f998229d25d3c56f174d44b63308663003d44ae330874f210144a6386868ea24f19748634b6990262da26abc8130cc6355a467c74d119d44965a18ebf042e01fc23d4f77845a0ddc7bb5123a206115c88251218e9a1bd24ccc3851331447e20a8b6ca23b1d4c24b86ae98ab315400e4cd18f6e33443f5511b8a7e150c35749a993520efa88cc2d905aa1ac288bc2db05be1ac2383c27d0e0e1bb208dc11b14f9445635d8104a227441404b8b3f0d614446360881d16d1011e02380490d65443e24884c2a21b20645e7510b903201c2884c01f003a2dea883c6b30d5e0b8c3ae51058d66251c35751038a7a14e435751018d62150435950e785a60eda5b8c7b70fde2dc46d74f6f8f6e3dba5f5c70117d5438613e89eb0de5437e15b868d0a12020215bc691056e1a327d9cfb302d62c1c7f9809c9f67028c05290de97e7085419f4b21871a37aa082c1f70cba2c8408249278826200a0fbcf4d124e1b6c7aa86cd0b2a07da493cf55124e041432485011f65249e7a68926930f03a4197497b85f61014870492786e63d54082865f0cb615d465487990b560c648738927051e261c04f840509ce25ec2dd9100924f439c2ba8799063216ac5f98ca911be0dcc7aa81050cb61ecc75f85b5203e3f4c3858927080a44061ab82db05c61bd2873c5750f320c642d58bf311be0dcc7aa81050cb637ac36a85b5025a1d7c6e789269f673f3c5698fb32095417e4e189fd14622c0a809c5150e412dee02480450b891b6e1c4881d0db5249e32f865b20be3d644ce8927004e404c23d87b70aa22dec87350f5822e0de487a8eb6a1ff0be41148268a0ef41dc1de455b81d204d2285c5630b2201b447384648997132c264850b0ab543f61c28b669f67263c6838aad159a2b443118fb29467182c51986049f57196c32f801d1f55284e18b840f142543ee31c8b0d072e375287cc5750b7a02dc3004c2b822e30aa87bc2b51d0943d604b8354a1e701140238354a1c310ec21a8ff5832a07620f1c1e30f9d1c0e76f87029fe313947fa860896473fc45918d629fe336c400e8ff121c143c638a8d82a1df01f403d87209da701ec10a8b44926b3b4c49a50ed8daa0e0c66f50eb8d2600543474d6380e6230c6b149a993520a22874c3771bd5439e34686f71949439622d84ac96e7157c692422396e6088c70d46258c4a438e0e78676a133105c8704db1a1320c7c0b68db0a1c305ac7f98b238146198c59190df89ce12fa84cc7510506426427386f4a1bb1fbc3f583f50e4635ba86ac7bb0f7e2b7a85fcce719813ebe1ba8fae983b237c54849278036007c00e892697371b7c5cd450f8a1e156a4a7c2fd0422253a2abc5571839411607586250b154096075858a9cef08f473b49b980a626e27d5c65f20491c0e3818dec9d9715847654f9b8ec63e6a763c31b1f552e7e18d8b9e87bb0f74763430d9cba0c32293c7bd0a4d398672e8e609dd319b47744e778f7639da4dcc5d52089086e1b389b88087010c10d47d986ce42fa1a2c31106891c0e3ec8702928719944a149098642242210fc681043d40860e3902097571ef45d54ecb8f723b2a47dc30711f5361611a8d84a1331d4484c4f9b8d2e3e6a76dc57b1db507ee34081fa9ea30c1c7a840298f7600a2585c56d16153d861b78f6099cb14546724c7786be31da763c30f1d8d2f162138bc49b1f08d46c74805902a20127fbc3671fed38c61898e3097af029c5eb4eaf8b423aba7f6c7e51fd937a62298de880d70ae4035485f860e188c3dd885f19f5253e1c3894ea19f161423250bd8e121a3a10fc729043e1a826cdc72715dd21663808858897703047c64105820a2fcc25d4bb58e121a34867868e975b0e341c28fda897712ec40c81048977) (ReplayFast.packedGroup 6 0x382c2388937143d369656f864d157d365e3268ab89b072f6c3754d679c4e2b7a6aec8790265355e47b8ecc96c7186455646c18d822d8a6a5cc7115be41043f54d1d8c9a330267fc7bd15712d1e81a808091372a1c6608a90820717242b6889b168d032e2b685a70206032c0118b47027a17020a5c1170295337e50184271d6d336e10a808096c308b45b04c7b8e2634aa625c31f22691b6640e86d8988f18548714bed9b662afc3078ab297c71b243d74bc98d923dda5d3c8271e1e101c59f4b9781020e5c6c140f181e22d225a1c6d7061e337a59bc40719a90ab636b830f05592c9e0eb8dd8836700d40d94b2384560bdc1344b038f3a2b6a57bc0a701460bdc13480970865037e1b0830b01bd2bb635e868c95c315845604a3387d220643ee46df8dbe0e0c86c428f956a310473287b308ba0a3a517ccd92015287e3cb8f42941700d454548fb952623ec54049b18b7a1704332866701aa01144618751141524de4f58693042a08346328507010124ce319864d151520168218f388eab00d40d9913b1cca041209cc1390b8516ce01a865b0b66441a330c03515a519760ac8f8c8b5f1afc4c1416f84222d12021c6f91a3900d601a865d008605bc08286610e9239fc2d78035020a124401a81050d7644748808b430b564302330c16f1aae19840b78035020a010c32e8bbd1bc91986409816e896b3cec4da43498e2e1e020b7cf550cba05bc1a4914086971ae4357416f8aea010c32e866302de201484c86610156106c08f88031f1216fc1a58933091612d47db835306b20dbc2188237039207ac0af89eb0d290d2e84c8575006a04543aa8f891e460d2c24e4933806a176c85d480595c205ba3aac115172d198632e80430b5e05be32e80430aea198c0b788031b2e1ab4330416f8aea070c0df816f1f11198e00d91088cc320543ad462b847a18ac73b45af9b3e1d2489e455986ce0c3c2d744c782b20e8a25fc0f120591056154828887e708b470342cb88c62c0a021c03507e619747ce865d100a19740538415097e15d40518e3b215e02ac4d8894705b23ed45cf8a2f1a960b2c05391330086027a165c575006a287c33085bd0bb6131c02a836f09f60b2a25fc65d0cc63e7432e84150ab2203c8444415882a028c053865d1b2e200c4a382df097d1d1e5a282110101198e3a38b368cc315ec22b8a2e8ab3197471d44f58d764412255c6c9119d0fce08288131ab9065621a843b1c3a3aec15c819507e502668008aae806b00d47f28098883304cc508422f971610e204cc099213e00d20b7c4ab0c15026633186611bca428401a4043883208bc18c835880730dd402990fe806b00d423b80430072026489f8d3902de02ac15b416f808600e404c816f0c6644ac591416f9f3a010a04cc039008615bc57b8f150c0a02646878c4b02de2e9c84b8e01013905be0518db102dd026601c8099006900e60218755007217c469c8635215627ac76a8751219500e63aa80430ade00e46878d351f8e137c513808080731d542ac86630cc200d4893856f0b46175401c8cff133a311c7ba8e4b21520c1c27a40cf8dae38da01cc0430eaa15bc69a8fc709ce1e640678038906b2b2453d883515191d56331866115da010a2accc83008514e60678b2680873df401a8477008513ee10882648087449c0218ace895714e422b8a3280873cf42ac8035008602621edc4d717d904ee1c38de6813315bc84584aa8087449c567803508ee02643068d390c6613ec0218e15042a1a4c37b905a808717cc3188d39006a0c4409d913707b641dc2ce804289f713ec04c85598c6631ea021c6630cc244b400e804289f702642099064813315bc654803508ee15bc7a485d51ee6026453e8ad1151e294c18383c709eb0d8442a44eb95ae29fc1e38a9081af035c54640998ade00d423b8d351e921754783860909d6198c330841501320c7c0658be319f1026623b8d350ade3d242ea8f070132418a275c6630cc200d4896801b013213aa158c1cd132d05a627d84f50ce5026603e84730ade168c6b38d34806b449c01a902f0132197405587550ade0ac405181690c6a34e44f58919056e1a3c2388211126e08dc76341699e2a180430284df02be05a404089eb123224da158c7550ade0ac457b874f12ea34e2158d127006a19743aa8f9d192100e666c809e806b19743aa8099224e00e439c803517923694158870110b21ed47698dcf0d1e1bb47869061126602d2158c56f014a37ec31a8d390c62352472f85590f020a9c15882af15fe336c04e4dfb9e2a180430284df02be35247f74da58eaa00e439c8099224e00d45e4870110b2315c34786ed0f0202d417c897297db06fc4044bc98eaa197484a4a27842a3b5201cd02717da36946fd87550cba02642b790bb144e27cc57b8bc9007218d42ce8d430842108c19d4dfb8ade0c3c6fd827ea07b1c8c4874da597da409c3aa865d1d420f6c03f83111dd6105c81e4beda04e19743aa80990ade40bc0558da522821c8c3a78a270f3a259c4b6889d1a62429c791860d17da29d467d8a869e473c54302849d037a3e225f6c7550e9e1c8c04c865d015642943dd8bed1e4512ae2b784aaa14b429454850a7954a2b5c852c5510ed21bdc791c68d0d1e269444f847103de3c8c04e503b913e1a326d2c0990cba02ac3aa856f0c66369466c903aa05f))) (q (ReplayFast.packedGroup 6 0x11c408180d5063236e211fc709212e42f476f8e330b9215b43d98799066607bc29c8c4b047e422a719c7090d1a42f45da901f061638ca76fc7090d1a42f4238846f08a62ed41858ede9d1f2444746caad14a62ae44e88a7c98a7294455b8e8f14f525264a48c528227006c08984071c911d160e287449c2b19345544d599536158454c4d1f94ca15845314b11949a15845274ae1814a028c3b040db81b6027240bc1911a3e0ee40fa828882332a5c1838a84808b046402247ad9622208a25eca8f0f822ae2214cae11569089e40b86cd0e26089c3d784290fb9089e38986cd102e1e1c3d687db0fba089c0ce8b19010212f415a8d588c5f173436384930c5e150c70a4803902633da20dc41b100536161878c7f022e35a46c2497b814625ea5eec6cf21e12916187835317ba06dc7bb49f394ba0d8452289f31d1a297c01588150812357c35688749d1b0ff41ad8a5d06c23a345224c0d8f0210b43be49fb8f3a303400149f386b629741b08a4513f600d44f9802b14be3a3618b8eb693f729744f98a6b14ca045c75b87591f6a35843cb831913f6297c01586ad1c920b8c85788010c92203c5378613199629846a9c48b0b9e2b92153c3170866331c15383b6998f0c5c873830293e710241fe8a71009e297a1f1c3f100f61c24582812f07c60e061898e8c869b0e041a642b18cee0ac4339470f93e627646a9801a84771c3c11d4385971e0e1429bc30f19bd132e2e686d3198e124c04585370995429e01290d0a14b193474a50a188de020264bc6d5192d42668178d24862b0c4c18a809c81f703ec1b5833a81eb03d404e4fc38e3e35b2259c4b31f85425e40c8df2a12b336c19c4e8d86220c54632845301390f863808e8c8327064c862423b8e122d943ed819d01020ad41f0823a9dbf1bcc86689731c363b7c58246c98d923e82387c70f0fb6157659e85111295145e31f85170aba029c29b80b50de1355e6ab892c863f0c7c04e4fa986ea3ea2848c8ad15a5422e346868f219a25cc6f4853d0dd94226142868d206a37a4754507982ee1e6475f831f08e20272832c73b0e7a006a82ec48b15c9416e8178798a0af1cf439d9043880e006a81ac6ed0a7a1bca6f0c74b1bc140ce2bb85750a131bb437a850909d140be2bc85770139389e1b7882a9b97103c6e5428f8c1a0a3c71350278c1e2b025cdc8191735402e486858aa003199c00d4edf9eaa18fc1ec8ded103214541fe8ede8e07387440c87029487193452140f781ee02727f7c6532065352e6a58ac89f132ad4554809904813b8e1b68dcd04260c3c7588ee3184d3df6348868f0a2637d23d5c5d10f5617245a986bb061e3ac4771c5b1195110ee771843a9eef41ec0ec4ba58af62e927bac28520f132ce39883f70fd91cbe3978da0881b19fc659440b881a102c00d42e78ae615c404e80cf88ee033a118c01b04620a043a682e69c2b170470a85bc9ee71a3c346821508f2020279cd11b220903463cb80d09c9714245ed8e4a92c70dec18789629e471f2c56f4f0d8c9a2a9a5ecca070f99163e5ec858e9dab10041db4c098e961d3400d42dd98120b746a6c40100351d7607d8ff6812f3e9c35b8d4d012d028612f843c813f1ac4880875c80c30fa418780611f46027c08e8205014215dc3cc4ec78afa15ec04e4e778b8a16fc24985da9ceb38f43f54d4d838e3532730c819176d395618789a4813f3d2c797409d813a027a5a3c37b1c5e3aec5a3409f8142027c00d4e4b8dc61aba6f2c56d0b5122b611686c51159377e55886191579374e3a187410035358e21b843b1ba64172699c2a7060532fe1b58eb69957241c7304c9181721bd20e1c3f3008e08b47878b3f03860d5424c8fb6969300d45a486ed0dd6302403f8bda969300d4385870d17b6302437a49d79a724242483c7eb05a21fba461c6c9009d1f6636b8c1e8f0b15443098ca489eb1c243ed868d0a22275a20dc41b00350f7e1bf8b9486172064185434597062214699430b86220f7c3ee87df16ca0e5c38f819107c608341a24309902627644f98d53009101ce0b48586803b1e44184830b10521e1442b87310d41006e00f801b003a240c65584f51eb2230c03987d91eea2d24484890696930ff465f499d976600aa4a5c7091ce913d60248c91003a007c00d899d12961e744b38b8d006a3954461801f003a01cc00d8b4909ea3dd41b889d11c9526766ef899d1ac60124648879d12ce227401a8e5511862de460d90a89bbf320c6f24903809232443ce89651706377c7ac801f003a006c82b83fd07ea241c3df89029c1719bc2f186769bbf230c03989f68cc70dcc27ac40906ad01264618073003a007c00d8ddf00920dcc87983570f2e198c204866909ea04126efc5c90ada382a656c07b04fa32b25bdc81b1bbd240e00f801d00361fbc5d58649120615d45bd4e3b98e23f3c69c87370e0d38de55a862315bd044608a811118aa011270ac5bb038a4412703c6c9061e3dda5cfc70115712df63c983610655011e7878499045a1afc88083f3173e011c18c8d7716fa3ff2681cd030f390f86035819d0d26144422983e10101379e2b884710b5201ac3494935a09a24d26ecc03515763f9455c4dcf945200d45204db1913a2e343dc85611c061f2c2c382a3030a13f47b345258f72003c0608ecb10ee14942684a1f8ada2e8c7008799105e) (q (ReplayFast.packedGroup 6 0xf0c4cb483594a229ec1b08834832b1bdc0ca8aab15923cb406b8d02832b1bdc4348195152e38dc54283c71a050656434879b103e2fcc37b88fb07ea06541ad83870bae3f4247dc725182d065637b81d7032a10dc17483c1172121a63cd881f17e61bdc56f90411e9e1e744b689651a622e0c3b587ed05d20e1c1fa8194818b1e6c01a881f17e615bc69c80c511f621a43cd80351e9e2b2456f8bf319d628bc80e48fb806a316454b8a8d14e61c9447d8a49211a344c4d08bff12ce19ac61e4c59806a426c5428a7b182727944d58a190eb31e74675896712ca194444e8b830cb23fba0fbcd1314a1031656b8c131521009e01a870120ce1c340628ad503ee15bc5f18cd90b56009a062c0350e12419c38689eb018a23ec0828ab115b62b745498ac7202a2a042ba87250c460f1c6688f6f070e19241fa87591d6e38b47da81f3013923ee2b788698b962cfa062c0c5006a1c24833870d0dee04145588adb15ba2a4c56390151502295c2ba87250c4603a41e38cd11ede23ec32483f506b638b483840c5806a1c24380906717e61c344f586f71a7221a4062881f15b62b745498ac7202a2a0439281e512ee2e0c3f587ed145f19241fa8c5d06de062c6b140c58b923eac06248698e1a419c5f18d390ade00d4384870113d61c2c0538c5910d212742b785c9145e3552657ccd9013931665f986f7103e2b6c56e8a93158e4054540872503ca25dc17b8b830fda0fd41b78194974715bc5d18e010139304e84d8a7e82c7058c04e4c119b9a03d419d4bf3a1aa37f454a4be38ade139c23889d697a30c7c3cc4bcf89ca38925d6c5a117e634e218fc31d063d2e4e7c185150fb90b5e16b8f12938303fc7c1837d1c7e32c46a845378ba214da11dcc11047514de1c889c1187e0e2c08b882b152239f436a80590a6e00aa59fc0fd0c6a169259dc5710c7635443888ffb04f640d42744b2d81fe3d5a590c1170205290e3098a4295fb191428385150dd6403c19949c1871632ba0bcc5e70bca05e42218afc8e67023c0488732812f0de408b80970f2e2f44817409786f217443778ae5012e16ee3ac85ba812f1744572849b0dde071c87a8b3f06320c6c04b48c3a226440488d88c2922f3d1c20386b31e72230e1a78f1c91370f9c21945bb9f4e16ec6bb486b8ba22c82301c1050f6600d44358f3d0c0521ae082856f0f6644ec2d18d3907ca0854647462f8b92398a212cc59084a3cba243c5750ba204544e0438d8c5e21aa11fc38d090e18dc586823f020a00d47aa8b3b10320b1c1598bcf10f20dfc7ed4879887a10d40dc8b8a871b121c31b8b0d047e041401a8f5510f22cec40c8b95058e0acc1c6843d027e32c47ed4879806a3d545d645ad86ee361a243c23f020a00d47aa8819179e22a47ed445f89321aba11fc8191d3501c603880351eaa3faa038c4bd059601c411f438d871a2f8a165ce0f15a101c640580711bda100c28a8702847f33fc569414b8c9a1ef474a40e7805640148418a87214a2a2a06ac013205e1e5c1bc80d51856016206ac5d10ada15e41bc814a802716b42b68013156a157c81785770aea237c0738ac114b627445c6892b154e2b642a8823f0ce619f4325864f01aa073c55a89d1122623e46988aa715b215445208a0d13a6228414e81a31c6629c20d1c2eb05963b3206ac5ad0026296c2ba856d047e2ad42af902f11be039c56089d1171a24ac5538ad90aa219f40e786730c9e192c488897d148228344e981a315963e6c3948aef01aa31c4820804304022c020d1c5ad00262b4c2b685ad00262ad42af902f0aea237c0738ac114b627445c6892b047e2a9c56c85510ce624444be80d518e236947918cfb0dee2a5c35d90888027157c81785750ada16b446f80e700262abc0d18723155a1c94555845f0c1a2fb440c8d7e88bf2aa43de8e150abe3a2449588910bca133c5a08e9f1512230c35841a395521ef470a81a318263a220d1c60d17da20646bf8aac8027157c81785750ada16b446f80e70026293c0d1860d17da20646bf8ab8834715d454d8abb0ada15dc817855f003a38cc532401d8aa2208c5c6892b0cfa073c33986510ca6244c47c8d31121a24e451489f513760d7402584af1d9a110422d8463034623c42438725003a1da45968b92834701b4091872d0539004e2af902f0aea15b42d688df01ce388c326860f0f7a076c44d81a313ba28444d18a5519821544496892b125e24444488d31208a161c58985e508be118c00941a38c9a183c3de80e913a2243448b8b8d1706221443c892b0bca179c7e086730cee330428d81a3140229ac1ae804b026200ac4838e411c9d226e3de860f0c9a292c4e8890d171a2e0c495802b1136437454f4e238ada15dc719902e81cf076c50c89e5135629fc5238a7914ee29d454285510f7a183c3268cc1125a24ac4978911112234c42c3858b0bca117c23180e701c2004e0098821120a388c6394e338daa39a2711c29d0e561342694c3bf1a520eda702ca4714b6013c5244ce799ce380a3c2c7b90f0936e681782812065312e3a78751003524de711849b192916b640988a70b5a431a29cc60f151508fe8138ab481ab425c06a823f103208ea199c5bd0b82071470286690a761baa11fc0d5047e30443d4830b96a640bc65440d5847e1aec2e4856d0f32035473280cb196a0c2c49b40d58d76) (ReplayFast.packedGroup 6 0x275a45fc6231a050f6e0e083da90fb1efc65947799c762fca3b5c31918551c0e2b78b3e8ae715cc59d40fb861e03ea31fc7032215147628e831e8c2f0c5c6e545f5861e32fa2b9c5f51d8d0c6e57180f8820f15c418d40f98632041a04ec0f9013905860b0809c82b7056c04e416782ce027208ec11d013903be077809c81e703cc04e416d82da027206cc0d901390c6e2b9809c820f0c6c04e40238046041a0b9c02302e505c60118170804300840b845b986e6070a2d8cd1f1ab23b34588457994de3c5c5524577819232a229cca5914de1e9455244bf897e0272064c797019210241a9452d891e173c2e142998f42259c5c68e8c81af37bc06a40c9a05e15e43cb8035023e03242098b5503e234b46d140c9853240bc2b6811716a6157c064908d149229cc54480e9196e15b454480350a71032608f8579022e16dc085902f03b615b42bb87970abe10244048f871fba3c043a78a7d006a12f4529830701922aac6318d0901ad03261b083070f3e259c4b789fd15722ab453489c3081a03240748c69128a1e9430b8e52853316c4817856d022e2d4c14c85b7023e15dc2bc879714ae2ac4540852d152603a401a8abd1a12102456d8f87117e0d74536452d806a104c4f78d28853321f406a41e7840e098c13286d700ad05d6296857f0e021c242be8ad71592000455f8a3d1412273c4f581750dee16e439190410e521c9c0f389a50c1a1844182863f0b96171c52c8b03154a259c4b6896f0aa2300469888f91a0e1dc4174876b0c92199433d840b0396073457788e3160237041768299053604a45378329119e2a0a3b5c7010e1240f4820463f934a15b4000870b1e923d0c4d88bd1093a18fc3328f188b7315b456d85b9196a11dc5528db7191916e62e38b030b722a920f3c7010e122b5c4f5904103ce192481e463f80021c2c5ed8b4903ea1bd20f3c56d15b6079c65a84772271079e2e38b03154a079c4b7452d8e021c242be8adb159200043ce896517063104384870115ae2b6c3ce896f1a0e25b4698896711222e34559800117da18fc55f85611412273c4f581750e161bdc29681cb03ae19dc52c86490c9e1de4537903d0ed60bb4774452d8e12000455f856115b6162c06e870115ae28244e789eb02ea1c2c37b852d18d21de45418a6f1d76067c0a78c3d0ed60bb41758ee90c9e0ac261ec70900022afc391903d0c92199c33288771b721f044178a948a5b15842c580dd15ae28240ba86f714b21bf45528cc10aa23234296864f21a619f237ec5cf0df9233e1bd889a8ef331a42c58a8301ba406a2becc3d0f0a1b542be80010e121c0437b8fa117da316487485cd01aa34944678a0712fa25fc4c089111a62341c1848f8917221de42b08c5313a229fc54290a514e91de63bc8ac097232e4452d4c5995062afc5598a5913a224345c18309188336946a54c3d8f0a305e2e490e8963b29e40278a8a8f0b27ac0c583730ada172465a86850f65062e38483090afa1c344f5870b0e021e147a7837307fa418c70e818b198e10ca3c2c8fb0e1200041848c710afa1c0437b878514f23a0c53b8b1d12ee304e5c18f64945f157c2b08d2515151e167a688fb00021c0437b8a2f155e2aac5548a990e4a1e12517c70100b223ec3848001061227ac37b8a2e97c714dc52a4a2f98e22fb43e5897d12fe24446988a2f01d237e43bcc779157528be6388bed0f962604683897f1a622e4429b8a2f0ef31de455b4b91949620d47514a2f92fa24441bc85d103ae05344d0c0dd1bf123ee3848001061231c42be87010dee2b7c5428ac11e9a23ec55a861913421f2c4be89111bf203a42e88a5a93432b0456f8619154e2a1456c8c710f9625f44c089111a0e33044e880d50c921bbc52d48fb9e9a27ac47d86851206035465a49038afe310247dc57f06e631043d947798ef22a6a073cc7117da039c7c948cf940e1f2a2bec30f0af921a63268ab6906b1934527457d8e160db43218ee31be90b5e21e82d7086d0006000870b195215f42bd809d041a3f5a2d5cceb1591167e2358eda89d700d400090670e1a27ac384860d1c6e15bc5f18d0f02023bc4345859f0b4908c656f9041182d0006833870d000215bc0cacbe3004f16ac6574001800200d4384906717e61bdc013819504622b6c5498a811562295c1e3830701d235d41ae8a6d09571afc5d38046846300d4384906704623d3c37b8709006a419c0ca80010d7608c45f984eb15e62a245398a490f9603a44be8911104616442af84aa89d700d4118802a89573364760444f8c46208a118d06700021c3435d844f095601242ba8d950cbe38b47db4195804e000483381950462121e4f38035202908c60ca8027006a419c80a81950002419c38686bb090e113c8898049222e4464890823109ce4492227c4e50e9632448804195818a0002013c0350e121bdc0138a851506416453b4027806a1c24380879b103e000483389eb004e2a545598f4f060e1afc7878827119e150448180c514b22e9c0e9836f089e318a062c3750385009e01a87090dee419c5f98ba1208d000601a87090e02419c38689eb0e161bdc01380c500022b5c2758f371a0500065f981750dee065441a8001150a2a0c6098a7280031e744b78bf712ca2e0c4b68d3112ce22745f9904715be282454a8ab320821964643876914b20c1c1b0800118c6)))) (q (q (ReplayFast.packedGroup 6 0x2c9400787c318e20b3c56c8a6b155e193402584671222228c6fc8db101ba0db446b8be9078207e4701897713022e0c68387ef0cee0fd40938c311eb5119e496897d13161f3c3e582a30b610b3e2e485cd0ba22c94007829508b61f0c6388551059e2ad4214846302d21924233892d12fa19f43e787cb03960dcc1e086f70d261a343d382d688cf29c402585c9156a15442e8891111ee27446fc84af150a037423e836d16a6235c81785c5023a11643d583e721bd05a6660892d1256244447b889d11221f3c3e582a302d10b3e2a8864d048224b44958929122223dc44e889117061f3c3e582a30df205a42b38d1f0ac21fac23387250e562384474884082d30f0401885e70bca05ec2218169144a0b3a0b4c55113a237e406e88d714322974036804b120a12bc29184d0801f1f0c6388aa1154e356454c8a4b001e05a4496892b122222744e88df90f9e29d406e889e82d3146c48889d11bf229d406e88d70782380c4bb888502d1146e48e8168801f1f0c638829513da2a8478689b314422a9c6ac8a991496161c4868b8d12222e0c442892b12fa2d7443b85e50ce630ac3e787cb0086146c3b282a318e61fcc43d8c5f1ce613440078156852b0a54526809914c6355c7c442958f8631c42b08587121a244c5c68911170623e4495897d17221f3c3e582a30b6229c414a8ad88b6330ac3268cc11402271c655401d964a17442e68b911f82299455d8ac1137627d454d85511982194400e8ecd11ea23dc5c6889d12aa161c2958fef145d007659285d10b9a2e4455d8a9b0aa219f40e789f5158229947e0845b08c6062406a8a791a4a00741ae8895048602420c4c3730f8631c459285c90ba22d4c3d5902f0d1a349437b87cb012237f459285c90ba217344be897f12ee260448888f71706341c7e08f8910ba2e440158d030ac6159468f84290ac23564643866f157627d42a886590b6219f43d5885315de116c23181cf0d221a34639882503f21bdc17683c90311340e2e685c9164a02444be89111302341c7c4802b0b16161c06e845b11ae1eac68141698c9a17941208cc102d2110c28d8e5098b331640134d038d1a0f9c4f5489b86e6226c052811f142d226e1878373020a3ddc44d8d291772006a44dc30f06e63d542ba80a70cb6126c2e288071e26226c7dc853d0c0e033451183e711ad226e1b98f5511361aec8819018964b17245928db31eaa0244836802a98b3172488a4b259b6616e4082489f8782235a3afc7370dd916ee2dd90770c0a182429d801a8b7705ac59245378a6e0dc466b81171a2214fc6948a171d6e16ec18c889f016e1d7c3708ebe8ebf335c688853f1a520dc475b80f9063216ec08b8d61025a3ec43af8e1715992cd63cb85a291a70fa416b83388ba7172435d86d301951666266821511a6169c19d84710629133619e8599068112ee076800d0975132623b86d30ba6133426485331a05235e1878ccc8b33379c18a4337866e0fbe6a883ef16690cde2cc8337072e04041f885a90d1611c462c43379c2a383c19b47a58f4a235c78b4e158b3216a4707c4791e052cd631e8d51072e085459a833f1beb0c546e5c4710d252cd66a882150c7a0e5c2d0869286632cd419845ef8c2617ba6dcc02b1b6f3d540484db195762f8c4e88a7e9b37187c4254d878e52366a34ccab9155a294c53e8a6906ba1a6265dca4f01d22aa25a4c619169131ae3148bc68a6b1724635403986de173c029876b007232ec81781d50dde14d400d4d758cca40024cac4090bea26526aac65f0cb6006a3b0c77f1bba1d826a3c02b0121044624c849b0221107e75d841f20a934a62029042942f0c3c50b4cf79e9617d20b8c8150e7e33da069c0d3037a0082069c0d3037a05c24b8c97106a132fe35f81b285030a0408e4c298d8a0c042f8c5310f01024604885f10d8f17343638c28812317c435d8d55152a35d46a38a91197e2a5c5438d29151219340484d75951e2a2c6b1c575004f000401388050d1d35562f886bb1a522ed45474d4b9bde3a642654d47a22217c2248c6bb0ba611dc26484cd0922340a696c107195134a62f88373111130760f5821697931b1c2ba838c972b0c6c5e44a1b9e2a0c543cc45f186e637bc2f840918c1e3304496892b1222227444880908be330745438a8d0be22a240828a8b143632fc54b4a1b8c1e38f485245f1951a0dcc46f899b15222a1c2a88d0f0b922d6c5ca8a97152a32c439285f114362a2a687c373177d340e2878c1e99ff1c8c6854cc78ba62d6a65fc309151d32ce22d80ca990307e464045f18c0602ac3aa857d0be243348754b3f8ade413447144bd967e12f2658ca9517e600d45034c759c7a3fb4319856f0fca3fac63a8d471f8e137c0008caf8c663f6263ac6331fd6000463a87e099232be48284a0b8ca2192c5058a9698b30c5419f452589ba3192048c9af0ac2183c2c587b90f9e06142c387cb09fa28741518c7318be21ec2f284430ac21ee42f385e50a4a055c04884d0932b0c0440a840918361dec4ca81b71e351dee204877a8b3316641068106988308cc0224c3d8ca600dc33b4c2b8ca63bd25a4cb8d1b6237e259fc0351fd52cee4f58f72962301140ad80da95c7202c40049ef8aa22b5a186c7b7061905e601681788eb31edc3ac4935806a24d24ebc0351dc126c601a905291c703e43cc48cf8ade) (q (ReplayFast.packedGroup 6 0x37040258a5b028204fc21e45938d1a0adc390451b903e2b7456c845b0b26359c71b913b08e211e423b8aa70aa21e744b68d3111f21324253847d0e460b74357851a85bb2b7c3ce896d1a62322c174896f1a0e259c44e856f0c1a13ac87586ed00f207b415482dd010227340b18c5d0c92000c0e58e71033e2fcc6c8459388b62b7c56e8c0512fa1f2c3c585931a5e2ad22c9cadf15b22b74602897d0f963f2c6d08ac100021f441e08dfd12aa11c423c8477063e3bac5538e850802332c264801b0c921c8c84045178d7a06ca287c00121d513de1828b2e899731c46b387cf15bd13065dc84c106a512e60c08185026912363b38a96890f00942ec4425840e0844040816320c10e366388f5517e501c627b8db9048e30fc03880e68703193455d4247831636e41c6818b8da60dfc6e6818b0f0a1a3c346821508ea11ac1c08ebb048e02020c5c6d3061e0dfc7be821508ba062c576848d0972143c3a58e7e83171b4c1bf8dcd08ea11ac75d818b01010e363698425071a124c649902e884b1b4c3c2868f0d1a25cc23a846b0bb101c603884251d1e262c6cb87ea87171b4c5ce4385a17a1c24866868d1bd211d423580a7016a17620c5c0f511ad039e07386d315a6062c40c84f48317039c36988df15a60e1434781f90d1a11ac23a84c314e22b7c71b818b150a25cc1c58a5b06ba090c0488f550bb10e2e56984c30da61a342358475090e17620c5c0e70da60e14346846b0d1e0c54106818b1d8e1e620c5c0e711be130c55a86d3070a1a3423584750d1e0854040820d01ea2b7c0c58e3708b610a42c3891112fa18ba1c2c0e711be2b4c47d89e700aa132a147c50d0989062e2c98dfc82d3349480240e780b205a42e880e7156a15b404b8b2106f2335c50181170dde02dc0dd853f093a34a4334882b004a3ed44678ad30e1a26b2073c16900b20e140b485d1071611742bf8e7d103a2b4c0c5828f020a2d9c06a80e717a205dc19980b708a22f04587428f876205a61478169103208ec569429581222fcc34c424781ea33320b4c28f1c6e2b7c55a8aa714b629c41b9829508b6118c46f8ad915a61a6c542830f20da2d4c560842918e2003c81781690f66117469286490c8634141238eb10b7a3ddc08e80b7092a145c00d8d291d763d6c16a84328d372b7c52d832106ba03a40098d2501222fcc08c8699878e078a14ac28f1c6e2b7c55a8a71154e296c025869910e21a6c14a8a848d370dcc1ae80e9026216440858911105625f467d8090852b0a3c71b8adf154e41b456088df05291a665c6889d0b22161c06e80e90f1618bc542428f8d3239bc2b685c90afe229c1b98fff10322b7c5538ad90aa219241478d2501221a6c6548a848d3315b42e4857f14e22a9c52d804b08fa1a6422d8451095a23d444e88a706e620645df8adf17a20a3c23c868901223f5c3b3ccfb15091a662b686990932238a34cc5c91caa032a317c89f0f9d17ee5848f748bb31bb4379853d09d116ce6c186ae8b5b0edc207c411081e006a2c9cf5518e1121e2ec879b020a3d544cc85ad090d130e61f84c28993323456c4383870637aa261c99b07120154264443590320dfc1f48435087a06e45e281d8891b0dcc261910f091a34a407c8bb906a20d4c620801a89231a64048412786e6049c21285fb15a5055e44081570bd5117e1bf85fa884b2b342128097200510962d98ad100e2109453e845f125a24ac48888f7113a12442c987cb03ca36dc7064593a0061c8c37b8765031239fc138845b08fa129c54f449195a2246c7468f552045117e80185b92006049c3918491084a117c6a585931a7607ac8924491884a294c317805514fa29a41ae85b315a228c44e189fd0e561cb4801872300e239fc248847d1a762a7c7538219009612bc47a88fd113a20f46df8201049e0a4c3b386530f96189c82f462f824e18ba212d003024e225402b8bb706fe21b42128a68912b049c1bf8cc490db049c529837f0f6616cc5688a9f1d4e012c43688f9125e090455c8bbf11290bb617686fb191522562d9801d15a121b67538a9f20061c8c43645b396d6049e09386bb20050ace6a8806b056621e2093cad30e46049c2048ae28b630c3c52288d3080e3dda093c6bb024d159e3098d1b0c9a42fa093d003159a146c01a81268a373e6c56541278da62b345688ac30daa1c8c7cd88031c1a024409389230d321eac47941279f361c8c40180911cce17244798a7d0196049c67d446786ce0c3c2b7833b1f8e139c26f820901390b3e8208ac8803b00d459285d1020a2f2403885b9059e0074093c97d11ee049a167c00f0b9204143e185d10d7616cc08286bb1eaa062488182b721de404c44d86071d7e288c6bb8fe71e69062635d868c824f116c5348ea7153e3b34529401d8b923d5404887c30ba217343e787cb07821bdc00e8b171136235c3d58eaf0d1900767aa857518b1003e2e4800f155206240938ab9125a00720c4c00f0b922aa44c08d07003a2ae2093c00f1576173454d8a650aa21744527804b11ee12c422d87c30b9227d45148ac1155231c459287cb0dee2ae400e868d125e24a435d8d3117062adc29587251846062474a802b0fda194c46d400f8f8631c459285c90ba21734007812714b620d452a8a4d198224b44958911113a37e43e780dd0782235c06a8d251c09049e2e485cd0ba2) (ReplayFast.packedGroup 6 0xd456f87a112ce2274130848d1c8a084c83f4261913a2e3401a8ab515be0c5c15b87cf0782098215bc78b19da161a133c169006a2b7c05082671bfa3f2c5f588591eb210446aa8fb284cf00d416e816915be2b743d08967113a028415a860d0f9e0f0415b8ab504ce0c5c130c66117d621647ac841104c1099e802830f06ce0cec06e8266856f00d40b48adf0c1a0b7456e82d70f42259c44e87cf07820ad469c82b7200a0c3c1de42b7856a00d40b482b701410b5e0b4803515ba2b7c16e860d19de0df215ac03502d20c8c35d86b9014105a601a8b0d05ae42dc76382b5064632a435f8168864700d40d9832301cd0ef610a8bad0d2905be69c863502dd0df601a837c84cf2b7c56e87a1196e259c3c58b8d113a099c2c8437d8dee00047e787ca856f34e431a82b70e2e0f545a2847112320aa40b6831f07790c8e36a81b285bb0c8c01a82dc864700d41be8a85070618348758211161a34e456f842515ba32fc191868c884b00d455a90eb03f22a140828f55012204641e3848d12fa23044c386c914b50e0e0738a7106be2b721bec35b006a0e0c223821504262c3407380a1058a0df4212806b21ad111e2238340870700d42408add01ce0e0c2ce81050b5e258c5694481833600d43cd8481042a2c3404085150a220284162868c890300d416e90ea888f01ac87544259d760df61ad8cf4864744ec3cd835b006a0d841af8a5b14e20c8c55a8d390c6a08445a280a0864744ec3cd857f0a2200d40508647060206740cb84331a5215d408b80390cb63a4c62742d7a2760ad6586871f123200d487590fb1f860ad480289d715a50b1635c81b2851f0c8c4b442618a8e3eca0edc6c5036506be2a4864b0ce505561f48141861e3f52050cadd02822b4c0508155180a1bdc60f85171ace11dc34987d915be25f42b685c70a4232d4322807f0a0e06bc1068054835f1234754821680ab041c2e38e1f0a42169c65a8055013a0204245828e82ab028456f814115a62b6437d86f90dee2b7452089d3141a2ad471b8c05123a24b44aa897d058a1e744b3896d171a2ccc0aa81af0d7a145c5658ac10852132c6fc864f0b0e06144258b0111ca361c1be41af956a1bdc346845b08d634bc18a8d950851055656e8adf0dee38dc5c68649156a127c37d86f91482274c5068a85091a098467d817f14b631cc425815510f6317c472867d035e1d9428b851d06fa1a346978591190a11ac2af80dd03b605b408780da858b2b6456e8141156a38dc60c8b8d15be028437d86f90dee29044e986730cee1d940e5879d12da34c459982c5150a0b5c52d8625109623941be858720da10a21bec49f08b6433c576844708821a7c56542d7913a2e340a08ad3014238dc37b881f055a0df4212845b0d1a1a4c28b82d70782132a212cab50b0e16442e7842901ba051c2cf8e31021d0b1655a889d171a0c84162848d16e6161a162c9d31482127c1308a5b0346212c47284650f3a158c4b7858b1a0e037433b81cb0df9098668980e906c2259c65b8b8d02fe142a0d7cab515be2b0463884291bf2192c0d78587088613420d1cc1902ff2e3444e8ce10f1641120aac83103523d4a050cadd154e2b643ce896d11f2154440f814115be2b4c050845b0962129c4b78d071666259c4488c01171a1bec37c86f71482274c506817f0f921f1c665867d0c9214a40d4818118e6212c4188c5f10a6225c44681d1009604945388591156a11c423c856d03462b04130868f0d7e2b2c10f848103fe15a441084d101be17ac0aa83d084c32274109820b9a4a12320d1c42521d505fe56c881f02822b7c56980a108b62b743ce8967113a1bdc26590eb02fe2ad471b88110f9d05fe56f814115a62b6456e8aa70f3a259c44e84cb103e028489d896d11f2154422d84b112de341c4528c01171a1bec37c86f71482274c238847904c2296c10581a310862a1458086291b7e332c0bf867c84c307e40258a71130608441038a8501020d845a6816320c62a5a105ca5b009a08e40d18f332009068e1be831516760f9c4ef40a195be1bec37c86f7014218346b38b3f1c6d028656e8aa70f3a25bc683896d11f222944b3889d171a154456f8a4113a6332c33e81cb035205fc3e783c10302212c41888e5111a07441058ab51482274c506868d0d2607e40508a71009638a425785290345082e4e9857f1b821a34349804b14e2028613080a082ff192456f878b1bfa31c428e817f156a3a8487582b50416275a0bfc1a91482274c506858b01ba05fc418888d03a203a40928a85095e0f4c7dd833f0a5229c40fc81a31c51050656e8adf02822b045d08da08283050416e851b15ba2b645208a0d09d62a9c2a88ccb0f3a0b14346896d12de06cc65f8d311a0e1a5c53884c90a3e19f417581a90e6913ae28b868c85bb000456941418a36359c0a08aa70a2e1a346b384eb15a50b163ce8b7f0ee1050671b851b0c1a359c2b785a31a6a2b7c31386290c46207c56e8ad91482274c2a8879d12ce25b444e8d3111f2322c26482c50e460b7403f85931f9e1f341e0829b1092212c11c88e51b82012c52d8141027e43122c9c4eb19390b7656c8add15be18342b785a30f3a25b46988c8b0aa234d431386290c46164c275904d05b9164e1748add0f3a25b447c8967113a2b7c52089d30b263f3c65f87cd14e20f0414d884b11ca))) (q (q (ReplayFast.packedGroup 6 0x70e75d8466834b0c3c76141878186061c56e4195862a2d1a0c3ca8502fb030460c40e7862e039c37b817d01862b740c3828307fe21441db418781ce1f0c06181871dde1c140504187830e3b1c07386f702fa1f0c0618add08023d6427281950dea0e9c1d985bb0c1a2e84791419581861f0c82b80a0830f039c06187c3050a061c5a0819520ca02820cac4012061061e37184e51a9a35ba073c7c30186039c050417d8f8631c47e58dfd0186028400080e782d221645f5904d01ce3d6418f84df08023bba076c131034a04d2073cea91269030e07680c31cc6039a076c6d501cd035e2b78f150c020c5426f8b468187240c07380d717362b7c06186df1509035e2e880e7212e015c073838915be1b540618b9904362a12063c4e7063d030e3e18e37156a0c8436a837716ce035c0e18a5b020a03a4214858b122225f410540c185ba0adc0348add018230041e3830707060cac0168a711d6a00bc01482b5113a1eec0f2882d0f9d03060608239005a00bc15a888f113a1eec1e38307071e2de40f287cf054213fc25040c1913a0912034c89d0f760f1c3e78629113a07943dd83c70f9e13fc01682a1005e0ad444783071062213c44088b3009e08e420888b5018201a4061800d03be0e741d183f902b1030e016889d03ca0a843dd83c70f9e13fc15a802f109e22cc4188881111e0c1c7c680c702b2023c0d684c881831eec1c78007011200245bc865c80d300b444e81e505421eec1e387cf09fe00bc15a84471b3500b66008307078e0cbc0168029056a22743dd81e50f9e13fc0c38f67078e22743dd87cf0c46300418383c7065e1eec447889d03ca0a5c1d180c1117a06b43e781871a8a0e3c034836101da218443d8b7902b101a66008307078e0cbc3dd888f113a079414b83a301821f3c0c38d45056e0b7456e8ab100d203b443188cb12120d92034c17d113a079437b82dd159e34ac183888f117a0adc56e83f718020f1c19787bb052e0e8c060814f035a030c06e8d4506b60ad4090835d00ae29b421286d1115a01a4103868d21fe2b1c23888b50d0219fc07c848d01b61464022801a8187300418383c7065e22743dd87cf030e07946a2802905ba0ad4447838f0abe160c06182c905220a5c45e83a3035a177c0ac887f10ca03b41b08acf1562065455e42c9830e13fc0168f6682fb00a41e38c011a8a0b7456a836114aa0c1c197889d0f760adc3e187cf0c1a0e3c190908301ba0d6c4478f3700d2172c2d240698f2e041c10383bd1f8900a616e82b5111e300444e87bb078e0c1c0f287cf040213fc014857f00d2177430f817d1a8a0cbc0168831109e219c45984bb06c238e20bec069111e22741e382b70f7608043e781e509fe0ad430f802f109e22cc16485df11320c1c19088b5118e211a034c2b70642231c034837d113a1eec1e387cf0402223c0be4069913a0b740f286f70f760f1c3e7860d157a2b3c82680f91b2900a644e82b505ba131c4e582b7156218ac455887b0f76338456e84a7078e1f3c0f2888f18020c1c48484cb065e160c0718029116a01a41cf44c7894e227415b87bb04020f1c3e7888f06fa131c55a890902fb132c0be8f510592077c6de88ae899700bc44e81e50f760f1c3e784ff04020ad44478307094320c442784111102226445988b503fe0b2406384a0898f0df4017889d03ca1eec1e387cf09fe080415a888f18020c1c670862b109e21ec4558899059200a4195835f03fe0034250c1df206d00a644e87bb19c20f1c3e781e5111e0c1c2c180e3116a05640d6802886fb22743dd83c7056e1f3c30681e509fe1bdc10082b5111e300418383211a8a0cbc1ad835f06c200b40c389f31062213c425888110ce22cc25d858301c622d401483f500d228345698ac1209a03e46bc84a1159501a61fb83f900d2131a014d06f00520df403444a7913a1eec1e382dd056e1f3c0f284ff04020ad44478c01060e1774701861f1bbe2ad44db89f11062213c4258867116624242238d45065e0d8425d4447913a1eec1e387cf0c3e079427f82b5111e0c1c22384a689933dc483742c98f760f1c183839f1ea20b247b844a7882222d2246ca0513962bc2240c6d11d651096368830106de09aa15bc2b7084a00d43878ab8888f177c2b481df1ea110961e3838f113a2de43e18035113a1eec1e387cf17da15fc16e8e3903ca13fc37b82b5064226ec6df842506be0d844f9881515761bec580884b0f3a210c472896d0fb2013447c8a9b0aa23702212c89d0f7600d46df89bb0f860f1c3e78bed0afe079427f86f7056a223c6008307169a0cac150884f109631cc459886510f62ae425d88ef1a3211e42388b070bb110461508f3f108d0b76208803505ba2c947cf441185ba1eec1e3889d0f861f3c2e48bec85bb0b748748b5b01cd0ef613681f11a7a0e721bec08f02b10b7616e8c17009d0c8e2d4847111c50b7644e8b6f05ae1f9444e87bb078e079437b810506420e3c0c486bb0d1e2ec48668fd1172a407a16bc89d0f862fb467d42b5856a289444e87bb078e0e3c5bc81e50f9e28a437b860d167e28c215bc6131f3d0ad644e8b6e84cf111477d4261a05e267a00bc30f18fe005c75b416f88d23de42d341698c1a00d40b48adf056a05bc07390e915a600044c1868d0b3610920b7c26702d200d456e82b505ba183405082d702de) (ReplayFast.packedGroup 6 0x93c10c896a8497042c20c423b92da22940818a351482032c51c80b1015a0d7c0ef824f143a0864209831706b220543a289268207032c51c8103147a373c0ddc613024f33247e041039482032c51c80b10166203c0818a1906be1e7c4b68d3119fe1dba081c80f016202cc7c183e90c1a1f747e086f712bd032e0dd8a3d1032032c041808500ba021c02d805f047208ec82f40cb837628f406585c907bd032e50c810314220d740654103824e288405680b302062bec2574103815e02cc47c892f180e19ea065c127009202b40578a110b92032c150810311fa042c6ae4127837628f41258a41101600d46e78227146a02c405780b3050e1c8c0938d410c920a2c512860f12c21bdc748428b837628f41258a41050e089c6418126850f06ec51e824b1482373c1138a350cda256c6838287198e2892143c0af0166183c33e424b837628f411382390fca090626180708417193482541bb851606ec47b88df146a020c042805d010e016c02f8049075e02b4059820b14821edc392866d12a2256c6f78b831a0e28843f58241095e1924514847d1cde0412105c8df146a02c405987e51b9e184c7e0892f1a62082c3b741bb83760db450c420b851623dc45188df146a020c042805d010e016c02f8049075e02c405680b3055624bc69887710dee082c5108893095e116c34e824b0d25082e14588a311be37bc369835b04160a1a155c7e51b9e184c7e0428b91be28d4041808500ba021c02d805f00920ebc05880b3051506ee46f8a350106021402e808700b6017c02483af016202cc0dd828b92aa1dbc0938725061229020ddc2391e9a0164190804905160aac164810501aa1bbc5018ae50a7e06ec5ad86688593012446f8a3505560de47a6828b04720c8405880af0166035466b8b210dde02dc2d186490a7e18344b081130dee412451842ab80923d3414588f710e6288419080af14220a5c51282a19966224a14bc0e918850a2e43980ad015e17442e48a11144a0d742ad4287946a02c405987710dee1a3a125c1f90495091e1888c8f1eb607ac11b80a705b616b2105c1f91e11012604380850106017c02d805d0092417a102c4690b45062e1af830f143103d61b18c0b015a02bc1b1813481cf0d6c1f48338809303d451e823901ce01240c58a3903df1e744b78d071cba3f04324860d0c26188c5148a250ade286a0c5c0b101660dfc22f86c10f6628d40f2892d125e23dc69887710dee062c0c4845b112507965928fc08093012407381ef03ca1a3c10282ab13d61ac41eb80b883df07bc0f2c1e5146a012407a8a3d01ce02c4059820b0d1e1c8c37b800114521db45fc895284170124073868f0002392c37a41ef81ce08140f786b0840b01240738dd683df039c88b804903e207bc13e8f81040a1d2c37289470d2a059c0ae90a0840b1abc10289eb02c2057424b801a840b1a5437584510a0a05b45ed41ef83e244a414341e580923b5a0cac7010ebd012611c89731432039c0f280490f6a28d2024ca19047225cc0f281f901ea28f407380b10166065451c8ebf03123af40f786f70d62440439187490e9a030c024876d12a6227416e8daf143a0f0476a41e583f21a2c07a8a3d0ebe065451c8239040a00d40318aff0de607942b78247203d07965e881e4840b1bb4379874b1bd107960278a1c81eb039c85e870909ea07e4346845b103228e407a8a19032b0d7c0c3c79f16ea3c2207ac3e91a022c14514860d07de3b6451240e781ce1ae451a86bb147202c405680f514320d7c3d1896d1a6222941278219194e19b207ac6bb0d7a288435c81870d7628e41b180f51421061e51a8a39016202b405987a312da34c445288f91e1212c40fc845b1afa1a4a07ac0e706b60c3c3218d6902be1aa4119823501ea006c19e833b042a0f4c75d8169850e1364378415f8d6e3d141aa40f58d5208cc11a80f10036138c37540e78d5611f435e8a210d7628e407a8a1906be039a07ac0ad016612bc47c896d0f460d8c63f8a1081cf02b405987a316ee12ba050c5ed05dd018e0738a97030e018c0008169209a039c0618add0f86079476380a1041e433426f8ebb032a020407a81630c0a067c32481cb1c6e332433b40a18f86030c050816900020794763807900c64134180820507ca057c15d42058002018c0f2837b02d241340738c6509be3aec0ca820b06810796031837b000205a482687c3018608140e181db060209940f886f309be3aec0ca90a30406082a0e1c0c30141018e3e180c300c602820afc31506ce3d2c5d9834106a207c4827406394e2039c54b80c315ba018c0ef8a8480c7018c00087370dd6137c3768ddb02d2413475d815f05fe397c13b8ec7003640846fd81bb1261057e031800102d241345d1820b0e6e1bac26f8ebb209a0c54761406394e205a400080e7152e030c56e81df150a07940af856f0386137c031415f83ca00040b4904d01862b740738a9714e2077c54283150366082c145806309be13940408ebb02be3d6481c906505f6058c19d877f0862067a031c06320723192145cec72072057c26f8fe705162eca0afc0811d76057c0e9819e8417030c56e879d12ce2e3455a800102d2039c3e180dd0416157c71b858a841741347e384df01021d5c07a86052072028c6aa41e581862b740738a9714e2077c54281b3000235b20efc0c10895)) (q (ReplayFast.packedGroup 6 0x12ba033c9dd00ce27941b0803b007a0104689896d12de23e45998bf7024e04c450089fd01d21b4438089f11a5627b487287b480cf1e744b68b33024e002c5004007800e00fc02080d712ce25b444e88911666049c6bd86a5141a1e243c7872313fa00d440789f51412184c6d086f70dd6133c2f28649121d001e0588a051402001c4f2803f0076002c4f0808d00d227b404481f9042a055c033846b08ea0c540408c1106b62eba0abc00713ca01a44f68bdd1d75023602480b1140a280440d8a09102a28343db89930d9e0b144f689f50c9a184c3ce896712de2fc444e8d0716ba346c3e78e8105463d9a044c00713ca01a44f6869108ea3f5a034c0b1140a00ec020879d12da23e4256845b00cf1ed44fe400b84263e8c368821307ce2d12004c5c700cd001e06b804900d2283401a89f5101e28243dc8613102a2804046800b00120224003899312ce25b444e8891056e2ccc6d085ef1b7e35ec37c8ef910621e3c0ab406980d2035a093c03f008212da06bc0b10f3a2812034c0b1140a035c1ad836113ba00644f4803f0082259c4b680691666282440d84b71401035e0dd8a01103628243db812712ce25940348b8313d20c5c4fe80d70f3106ee0588a05007e01043928c510f3d049e0588f6282071e643da847101f1035e817857521ba19344fa40b1824e035c0588697007e01043f2881914121edc40e802b1402024439286a5166626343f586490c9a27d408285c90986348c87c80b70c6a34e487089fc81af035c40c8a0881af035c30686970c26188c4fa89f10eaa040a06bc0d7024f204c50640d78d2e035c4fa81050b92040c3aa87a9227634e451386028207172461340d78c9a0db43db8def13da3a5440e8a008163425c5048813141a1edc34b8c1713e204144fa8619103a0e245008def0c9a3a544f640ad9eba08446a840879d8e058c06d4085940e1f0455f40838f121ee434f8ab680eb0a1413e816702ba1374040405f8dba3aca02ec90509a1016e67d83c712fa23044c34049815a28e40248a150712016c03a8a4080b7040c51e8049142a02b451c838900b61b6c51a405b8fca02b451c8083010a0174043805b00be035c1d78049142a02c43928def1bd628840f289571141040e0248a15015a425c51c40d78092285405685b9147102ce36b8213067230b418a40af82c20202056c049142a0dbc0938a1901ae02b405780b3147a06ec3d08a1d12de20ac00c8bf7049502ce06b87a112de341c08180b3146906ee06b82b50b11061e060858881eb14fc69440b3815e02cc07a867b19c62902081cd07015e02cc40d81030cf5049e0568049142a0da40c382ad144206ec4b688f9016612c422d830f04262ea44688fa3165a055425e83c1144a28f43118126830f012450a80d7015a02bc0c38a108377035c3d04187a05a03745fd412b86d22d0a06bc0d7146a061c51e812b101e290407ac0f517c9062e1098154830f035c51a81bb0f3a373c4b680f59a6223e407a866c81af035c51e881b02573bfc081c6491a1229043268c491451035e06b8a1906c228441ad810314821edc77f8c07144a00643118a1d078e049e05780b30bd21f3a081c049142a0c0405780b30fca205461a877b1b9e19241e086130f7211343e740d781ae01244ca8a1481af012450a835b020604ac51e80af0166049c30686130c4628a4512879d12de341c518867b0c92035a095c3011fee0fa440d8c2f087a101c7b541039482012450a830106b60c3c0958a3d02aa0fa43ae881b185e083c5fe8d291932154c081412b8092285415680af01661e744b6896f11f2341c449867d08b6188c70f8a2482071e6c0248a150f061e1c39181db1a4e28a207ac7230092285405680b30e4a28b411686b7104e11f43658f0a81cf3e4407c40cb81f211a459a4049819628e407a836314220d7c50c818b06b6012411c8c7f002e07ac0738a3d03de28c207ac0f514621c8c05880ad019628e411d8223147a1e7c4b688a5049e086408183671432077c3808a1d062e0ff46b78d4f0dd63e5c1ac811d0506138c00d41038206284405880ad019628e411d8223147a1e7c4b688a5049e08644b78bf7030e07e40578133143a077c50c830f06a20d54085812b01ba1072099c3171c21040e05880ad019628e411d8223147a1e7c4b688a5049e08641b88c7f003228640ef8a1c81eb040c0658a390476088c51e879f12ca2e0c6f883f5016202b44b688a5049e08641438a251f6a284405880ad019628e43cf896d114a093c10c896f17ee02bc07a813301d2042c50c830f06b10a1e05880ad019628e4081823b044628f43cf896d114a093c3db8bff0c9225945c18df107ea08644b78bf70fca08e40578d11142204cc0858359062e0c3c0158a1c8477040c041808500ba021c02d805f00920ebc0658a39146a1c944c8866c8447032c51c852f044628641f480ad019628e41878f0903f202bc19c833f06d603745fd8a10844708ec4b78d071036040c11c804f143a088c514864d1cb908ee0658f5e820729040818a35047628f440680cb14720a1c1ad818b06be0d8c50c8a1111520fa476887dc850f08ec51e8103146a29045e58a251b9e183c0658a39015e02cc3d1896f1a0e338c33a423b819628e43ce8a41019628e411d8a19050e0d8c508811718350a1e11d8a1912da229452080b1015a) (ReplayFast.packedGroup 6 0x1b402e43998c763544163871f0fb90e2e0ed808c8707067c046404980923d9a1bec0491c8d0de60248b48800f001c0248d8686eb001c024875886d3001c02488da82f3001c02481788563001c158433f800e01247f7433d8092001c6d6432b809218aa186c0071ca50bee024884885df012437f426f800e012413742d380920f42164c049000e31820a8c00700920542162c049000e195215bc0491a7d0ad600380490a4d0ab60038568855701241fd42a580920a92150c04907310a56003804909490a4e003804905250a2e0038eac850f012446c4271800e3ba212ec00700923bda127c007009213ca126c049000e39ca125c0070092237211fc0070bc508ee0038996841f001c18641ef800e20920f2c0071051076e003882083a7001c0248aee8377001c0248856833f012400388528247001c024812282e3001c024884c812b001c024809482b70124427406d809201b2059c049109502960248b00811b012463940858dea14ec284406986f602ca033c085196100fe18a803e8083075408a8146807f03c419d403d85a634ca01dca070f9d00b6003890716ba382a003c1e5007a001c72a89e4800f0234504800713f200b44f080a500ce28143d081ef140200b44f0800713f2019c502836101ae2772016c067140a0d7c3d1804113ba019c502835f03de2804016808d141200f400389f9007e00ec4b3896d018222944f4824f05d20eac61283fd06e238740eb84328083019c50289ed03de280400389f9007e01046508f1712da07e447c81db0eed00b64f68069005902964b380c113fe27a2016ca01000e27e435c8ec9014a374c0cf802d17c2315a016c03d000e27e435c868d08e23b241d5802d0efa1e0411d8301085e020410b8157862a3042052c171007a001c4fc86b90d1a11c476483ab014a315c016819f02b627940ab8f7282b707e401e819f03762784108808102af074c0ad402d800e27e435c803d1d9207e41d5808d1412019c5028ebb1c3a30344f289e90e7e00b401589671a26055a0cfc1f9040e08344f081bb13c9056e07b815b033d06ee033820f140905c601e800713f21ae434685970b42166c11f860d08e23b240fc83ab13da02345048067140a00fc0b889e90486279476985af062a32644f08f1713b905c601e800713f21ae434685970b42166c11f8ec903f202340b88a0d0ef208ec69c81bb13e908fe01e8067140a0d6c2cc89e506be0d844f0815782ae27720ddc64d00ce281400389f903762e144f083f5008d08ee0338a0503f2001c4fc86b91da608444f289e1041f0d7c0dd408d807a001c4fc808d04e2083c500822390360eac35c82c716321f8c17f8d50841f001c4fc803d011a09c40f7c06913d9079601e856d000e27e435e8be683b7116c70441bb80ce281401f803b175d00f601e89e1000e12ac4fc4157800e27e406bc6c5045a27145d38fa91ba500f606b8a0d00ce281400389f9007a0d8c1af89dd13ca36142fa89f507ea04c660a8baa807b019c502879f047227c44b78bf70262279401e89dd006627a406b804f141900f601d803d106d04c601d803f12da229412681f912de2fdc4b3889d01ae28344f88067140a001c4fc803d02ae27a43df836702aa28240dd89f51b0a277409880dd06820f043118bc683770c3c4f88c7d1c05055e01d803f12da229412681f9000e27e41e9830f06ce006409983dd07fa0d041a982331d560472093c49301161af43a986b31e76441206bc0070d5a27e2034c06700d22812046c70913f9019e1b9800713f202344f286c10d762efc03389f51eaa15d422e8027003a08fc504408d800e27e435d8bbf00ce27d47aa89e9006a15d45b389dd13e203a418385b9004e278411f835d1412188c14a4067800e27e46f789ed1e4e1aec01d80410b72019c2568f1108b628040c486c10ee63af45944067800e27e42dc86bb177e27c422e860f0ac217745b389dd11ea2e344e8858b13ca0374360845f061e30cc0078a08800f019c0038697007e01044fe857d011a1a943918127141a1c9450086cd07c21dfc3d7825d0b2a035a093c8010ffe3fa46ba40d7871639ac346868f203e25cc378408d928220f403380070d2e00fc01d808d13ca325c4f080d7049a07e45c7836d1786341206bc00700ce325c1ad87af0f561ec2046c93f17ee02344f88067000e00ec01e8e7d1be627744f080e920d50236033800719b902266af8d7480cf28140338a0d000e1c3c4fe4069893e1e745bb8f1080cf1a5c033811701ae1e5c81780b113c201a4044835b014e39241fa808c81af019c06b808d07ea049c18c80b11d6e27841ad8068824f035c033808d07ea029c09389e106ea3adc18b8156811b02343ce896d12ca27f447c8b831e222eac500885913e9055e08b80f9092a171412889fc824f019c34b823900d208dc1af8c7f13c9035e06b89e100d202241af830f13c9035e04689ed000e00fc01d80410f3a25b447c8b33095e3c443528545140227f439187010da21df2046c067022e02343cb902f01622784034808906b60d54296902f0a76150c4fe8b411d3d02c61ba876a811b019c2e78ae50916123c07c808913c234a468a408980ce01a41ad8d291d6d019e4ee806713c20d8c034c007007e00ec02087a312da229447c8b33049e049c35282e9140227f439187010efe1e0c36789ed0a8a))))) (q (q (q (ReplayFast.packedGroup 6 0xaa4568856d0f320c7c23886bb0b92113400089b084830aa42e686d921d2090215dc1eb046d0aa61848ad084ef1c5486b425f9be600aa12ac6bb105e02aa126c18f01a506ce07180eb0715051e063814715f204047fb4147818e0fa43f08d51028e0aa40aa4147818e0c3c06383e90fc2354431e8c8317963f340a381b31fed076613b838083671bb4379895d0a7a076400d82f505b20cd4219414799062f2c37686f31fd24212063cc831c6a2f2c12f81b307b2031c0a38c6d15aa2a8c5638abd0e4a19343f58e95131a18346988bef1efd051e5e58e351906372412a825f03660f64063879d12ca2e0c4b78d07049a18346a88291028e09f43e9896d1a620d5c54d8ab70aa21c943b782e9057610bc10886e086af34dc1ab4147938e2a8452a8ac507022aec0a38e81185606ac6238731070509360d983d91609031e2b78633210e05944de80c7073906ce5e58e3504aa097c0d984111c7a1e744b2896f1706341c1f889c715422954562838115222aec5d58c23188e3a0412682911aa203ca1f8cbcb1c6a095412f81b308220fc41ab80f30c1a34da208ce3d0f86272c56a8aa3158e2af432685510e4a3a543f586150c2226346988c8d07f70a7417743f19c7a2a6c55b8abd14f2293c54585510e4a344c1b0890917fe25b44b28b870ca619446988b8307ee067c14e876f116e02821abca9d0e4a349a12fcc8317962b6412f87091c6a2f2c7bf8d510c7609f41ab86e1085d0d5e1088430836738d40d94255979601020d9c1b3085d03ce6e48e3517961c242178b050dc20fb4210842b058e11e409790cd040e095426e81070b5203cc42d835684bf320c71a8bcb15ba0464542856d0082296c1b0825f0c1a2c141e082c708f2215212fce3519062b74553879d12ce30045428bcb0082296c1b0856d12de341c2a890050cfa072c1b78709085e1e6407c847104a204bc27b8d2904be334a13bc72510d105267268e3d152d051e56a8abb1a4e2b6209ccbdb093a150437540418ada37246418e350b960fec09c82771aa218ec31987d7028e01048028dff0c1a00ac80a8a871266332a0a3c27d178217645ed84e30822348a09ccdc90ada172c1fd8c8302923dfc1ec8d510c7618cc13d827d02720c7c079810f076e109c21181468273172c2b68469091609446fb8503082204e426241498b9605242b68a73152241746e4856d0b960fec1f880fd01e609ec22543f199062a5c2e58447151619343de8e35152637242b683fb0b4a09ec08785e1151a1c945ff835f1372297a13bcdc90ada0fec3f0842108560ea2020c56d00821f842d185a5058e11b428280f30de607d43cc4041870e15b42238c831b92354431d827b0fae0bf402085a101e6094459b801b0cd23fa4824909317b604dc2e14251892a3622020c3870ada37dc020825108a22b92128c10f0bb209dc00d82510b7d05261c7844708920e1c02983f115f20524225d087118a0b1a0a4c63b04f6140c2258df7029211a4087444b81e6122c5fa4449990600aa1f8c0fd07e1111e319870319223c92217c709217a1a3423c8471058e32bc2ec8b050552354213dc63b1aa218cc13d848687e30e1c59343898c9a19246228aa885af03543ce8abc848f0db42178b5e81ab091c1c48d8d05ae091c5d480d51a490cfe22b8446848f0fc4409881d089601c416b8819157e0dcc1fe800f08ba349406a83d3048d0b5e1f882d7067e086e1bf8def0daa3e8402b821a867f0fc440980c30892194c328844b15520b5c1bf8def1536207455d8551012220645f68abf1376299402c845f067e067c0e9897d12fe260446a89111a62341c33e846105da072c04681cf1406293a230c5510df2118423184d288bf14ac4c286588893112c1f882d706fe37bc54d881917da207455d8abf102631c40618cc11256227472283c1191e084c007845d1d2a2ada16bc4490b720b5c55c444987e2204c22442d788be0fc440c8abf0122112c5f68a7919f625f4460881301860b5c4c48307078e2aa440e8abb156e15f4392868f009e39d40fc8fa1130e20d222fc3f11026030c36a8b1c88970fc440c88130186207422586d50f4e2ae422680911caa013c53c444d8ada1aec4178bd11d9e11c457e819b1bee174a225c5c907e2204c06190e90f660dfc211842b163a2ae483c8d99020d0fc61f8830915710fc63cd8abd1be60fc45db87ab1805112658e80c287e32af46f98d47157a37cc1f88abf11be003c4534447892a3f4a21bc4091a12229c5718d750b6a0b8c33143f1957a442c6f6851507fa18fa181cacf101e1f7c3ee8dc70e22065c2048437087227641b783028677066c1f8833a887b0b1c582422398f6088a12cc25908f22d1a21ac0b90de21aa42a54431858e3f22111c713044510be113836d02aa206421a825f0b6110a61bf8888883b01b4473441981f2047475843f387e61342208cb4b0cd1100607c8358815b1b5c31e839701590fee3e9892115f10aee3f082bb1aa10bfe5fe87e31aa20bfc43c43f391aa074a1a4c4991cf50abe03d8349055e2d121f2c56d01fe0dac2e5859887c30fd45d543d199b63f5a1dec101216a02021d9d0cd0d250ebe5f08dd3146e006a1d3c72307e6400a1d1c0a706de34a448a439f84fa30da1cec56f0b7500b6496802c80bb224444e8bed0f961f3c2f385e50df61be40bd84490a46) (q (ReplayFast.packedGroup 6 0x115e3fb840908ad117e7df8f44812f0c3c04b845f18e2328a22fc30f105e40bc11982851bc216b222ec2131a4216bc2898e4288af367c55c4333823e1712102c107040a0cca226c12309dd112e18b85ad049b09341df444981aa2af46378b84888f0dc418b84c082f339642ec40ed949e00fc06a8abd13762aa465d8d13196e259c2b180ed171a22742c88ce102f102be17281c70a86006a03ac28304fa01d400d84d917ae02ba218c03f070100a60148588885f0ff41ee4427819a3e02211c00b14c91046817836716a50f9606a8abd007e1e845f887c313762fb410743dd97660f740698af48537035455e803f0f4225945c1896d16660c3c14d878b0abe1e3c63f81170bea08646b48c1b07ea2b043f786490b8a3c7423e86a3156d0a6e06a8abd007e00ec55487a112ce2e3414d80d5157a00ec1a18aa885370a6c2ac858a853736cc01dc03b07ca293a01dc367061e38bc1e880d5157a00fc53284111536012c3e1803b03f22ebc10c896b18e204d456087a112da229471482c112ca2e0c0908367137613b414d8bc70c1a11e41878de501ba1e9214dc2e906420f0414d81b705a6029428c8c8703a504d63d0896f17ee12e4635403b8096035455e803f0f4225bc5fb896d11f2259c44e8367061e0ce44198be9078203745ec803b026a1bdc3388eed1d99104606a8abd007e1e844b3889d06ce0c3c208833910663f5c1e084731b6a2f62208c0d5157a00fc3d08967113a10440d283c11d760f4c01d84730c1a1482208c0d5157a00fc3d0896517060d9c18787c3082207ac4b58ac118e20d441fa8d290fde19245854411813a11a410a8054836f0d9c1878d2908663ddc0db8a16865719640cf832a86870f041e98422807f035455e834314ca0d8c527841106b600fc1e08ebb07a6108c55482d701fe11e44b38e31113a041c644803a8847188c213403f8822035455e834314ca0c3c1b18a4f06b60ce407d820d07a200fc2378017022e33dc2fa8f47205e384c2e243438822084c06a8abd08462aa43e18bed205a3e8c06e83c10f3a0d0c4b3878b1629109e5d0803a884710441878259157110766c98774882329e406a8abd06c2293c1ad801907e32a2c060896705ad0e762fe8b3908150e462bf83251b66259c0608a8b0f8631c4560889d19c22e342bf89bb1a36162c2c8856309fa00cc0598a4f11ca03b4232438b92ce03045458c01171a15fc1c587c9006632ec4b4832c871b1a040f2438b92ce1f0c638889d0afe36cc3e7438181aa1e8455e4377870e03bc0a1436da05e171218dc36d0ada0c6c3cc436d8d7a11dc4d2830f06323afa1a0c6bd092640bc08f811d08d6448c22c4333820e168c2d2847301ee020217ac96f1a0e06b43378368805b2fc40d6802c8553184c665420f8f6e24b44be898b16ba19cc3e587cf041e13e415b41dd89fa0122076cc0113762aa406a8abd01d20d843c985630aca36ec19680ed15760aa423181dd067a1b4453242a9971a0aa20eec1f908b62e7c34a40ed98022aa407480d5157a0d843c9832d03f22df41e68dbb0aca158c3c7878b113a2e344dd879d008625b44b782a9067a02940598b3317ee116c2c08a6503ca1f2c0ee86f70d2a1afc55b86a30d42128c076800685532aa40748db30b210a7e37d829f0f990a961b18ee484831d446ba41b5812a22ea0d6c96f1a0e25945c18c3c83270d0419c81930629008e011810e82f3107423240978e921e646cf8937205d01c63118ce71981007600e8923003a0c2400e81b50afe007401a8b6902f22d6c3d58490803b237c00e405d8c9a2e0c44287ef120e308c2f381ad06d100762bf805d003a003c10d8df2801f04141b6830f00e2003c02c8c0319be2d4c82d401d8afe0174703801c80bb188c154805d12fa26044888d07054a025c3638db90482030a152c05d12ee2e0c4be89110552030c3e1857f071a041406a8db10ac2193417a8cf318a5017615482a500ba0bd60198d46854b0aa42bf801c80bb030c31187c30afe0e343e78d1b054601c42bf810501aa030c02e82a515410aa606187c30afe0e3431183771b1a0aa468d87cf054621ac2dc810501aa19341528a9d154229d4525872516362742152c0c30afe041406a864d0ac21f0c1c6862305ea271c5628be31b6224345c68911170624ac1528c23120e30ac0cf42f5998224b44888e9518a50aa643589811a0e25f448880c30afe16e4082824181aa36c45c8864d13a244ba0bcc80310260dcc49381331056150c507401d8d760dcc5b4845d001e00747aa8d6281c3366484c405d8f721864120857f0ac217743e1864d01c2294454e8a670aa23304025892d125623dc02e84ae81c3193430c87b90ac21c9474a87eb149629844c58989131a244449d889d112234c42c3858b0faa010c48080e102f109064df90a51365064e755807b032506260b383b88273241c0e940279c02027200ac8df04822a9456b8015027216e4013413985520e3456f8ac9020a2fb46d28e94804f1aec1c88ad704822a9453789ef14b2012c0138d3111f21fe4258847d08b639fc0c4872317dd009e49782a904822a9456b801502723d542ba86bb004e2b4209ccbed1b4a330200acd0f0d760aa42b685c904822b442be82f508e211e400a813906650bd635d82a905ea2b442be85c90ada399465a869315fa0cd640288e285eb) (ReplayFast.packedGroup 6 0x2adc01d8a7900de2a2c023804e80df06cc637809b0342192406a8abf00222adc55e803b14f226ec0378abb05ae259c4b2889d170636fc10087eb120e2d3c39181d30116029454d8627199501be55c8011156e1ae404d81c7038200ec3808ff300de1cdc5e986eb203e30a40848694813706dc334854300222adc24d8519014e06cc6388ac10c92035455f803f157a26ec04d834b2056446c54d8abb0702086435f89fb1996259c4b6844917fe29940c181a70c4e227445282d1053e0e0a0dbc01108ae2ada0d9c011156e06dc0f58ac1007606cc58e8ab903f619a42a1853b168242620fdc011156e00ec0d981b703d62b0458e81c112b107ae72d8d74836f004455b81a9007606cc0158a8b01c22ae20d9c011156e052455c41a9901e396c5de841a829308b46f08d291e42275407c811f1e8a3e3a070c3d9015b0ff40704011815a0ff455c8011157e02b41ec80e0818f1a84352867f090902b60088abf015a203c0af8ab90e122d941638b3d0a220eca056c011157e00ec545802b015a2a6c36b8385157102b601d80d5157a2a2c015823902922b040568011157e127c3ce8ab912da25945da8d3117061b4443e8c8718462aec04a87250aa222ec2b540ad80222afc34b803b015a031c55c4179901e0e640af40ad9516004455f803b015a1a0a0afc80f064d02b66a880ad07d61c7c4bc4011807629e41f880111552025e2b68d2481070b341b4406f810a1c043da847108f20c7c0bc81612011013634787810602085a00cc5f10dd5004600887c300323764638401981aa2af401d8a79007e1e844b38623113a004455d87cb0f9e0f34150839101aa2af401f87a100760e2c53c401181aa00fc3e18abd007629e43cf896712da25bc5c6889d1a62341c04b8aa917da05fc008854f00860194339867d0f161c9c39481a9089e08fa008c0d5157a00ec53c80971552006401f879f12ce2e3444e87c317da06dc55c817f12de341c4b68b33114a25941c78697137600440ad8a6511660134037893d0f121e2c2c58587064a2bac13981fb036611040af808280df05fc04680a50f8e07640f587d5051501364dd80d5157a006401f879f12ce05fc0528b8d113a06dc589896f1a0e25b45998c010d2e01bc5e388bf0652076419e8441010500661e686fb117d004606a8abd007629e401f879f12ce227404b8aa9157200643e18c7108062fb45c6878b0b0e162c2278239036e05fc4b78d0712da2ccc47c8d3118021a5c4dd80b3108a225c0268011036607fc21f844106520c7c04183c107720edc3918d9900ea05844f586ea802302cc47280a50022087c23282fb090622841378c8a8033035455e803b14f200fc3cf8967113a025c55487c317da010c10080ed070e00620f5cb8d116a162c340867f03650766393826e836f1e3414787ce80cb153c0324097862e2ae404b879882bf0c5c1fe87230e4a2b0458f815f12861994141844a82bf0ff4400882b085603ca04bc085020d00ee0f58abf036e076455d8097007608b40af409783d606dc22b8c711582076455d80d5157a2afc01f879f12ca2e0c5a78967113a2fc455c832113762aa45f681ad041e0cac3248097151507660db8457158207ac55f8ab906420354456803b05360f943248bd303b210442ed82350b7906de0f58abf086225bc6838967113a2ae44dd81d9036e2b046ec8409183617d41ee811f149e2a2c6258245047a243c3248d75057a08a4158803b17d906de55b81b704f62aea0dbc1d906ce07ac55f81b7080a002c01d829b057634120dbc1eb157e07641b380d5157a17d4005803b1a0a0aec55480a705aa0d0c0db427b83d631bc55f803f01aa2af44dd8375170e2a2c1fa83dc83d72ae413d8abb061e05540af81eb20b50c4e0cd8ff685432054044909e84ff0834704423586ce126c24c8233046a3cac0228a1683b32ae44b58ac104820fd41b381331c7a31fc16b896517061fbc324815f157634a4187835503b209ec55f842306ce035411c803b082216f45a985db023a11ac128427b87d22dea0ecc495023a02145a9415f86ce04cc4b58ac11c7a090469483f5061e3e5c3b182d712ca2e0c3f687ef1572076424d815e84830d9c1878350840f203c387418fa05e0a1481a40f381762c7c067c2831ae9021606784090109033e06783fd0109033e0678a8a810b0214079818f1516081c53c83131349081e06a8abd1906327c55f8abb007e00a20c7c0f30632009418e8d6f050a36647f987511896063c7df89eb02f211e4349820705760d62079c319004a033c545831d1ade36647f9818f004227ac0bc80a312ba01fc6c0820705763e5a067cac1063239341208abf02ea033c13d820d1e0611e409740cf958239341208abf063205d413d838f0056033c079424181aa2af401f8589007e035455e8319156e26ec44e80c114f208343cf89651706321c611887d033e0a8455d87010d2611e47eb4085810a36647f981c103eb063c0104085810a0c640fa82410a86257433441f595161c8c324802520ca1ce45608e750ada26245e58abf018209fc53c4085804a02140fa89a48633115c06a8abd15820c641fa845f157e00fc3d08965170637c43918f471929117e01284628633009418c8d7704660d442318abf08c22a2c6b7828508bd118e2b68d5a88c30d6c06a8abd0f42259c060836714f1))) (q (q (ReplayFast.packedGroup 6 0x312c20b80631fe60112031c00100ce0c7c6388015189606f40b3800118e200543a7806700221ee43a48c4b082e05d47548de91c561a4a023c31f031100560238015000231c403380cf0dd9013637680750dd5011e000804700cd007e07780da802b000400887b900ce31c40ba87f70135000601a8bf3002a007c18f816d050a000437a8bcf1a9d000600a803517e6007c0b6831f02d6059400090671d5217fc80b80790102006c87b8e20803b003c5814015803e00d45f9831f00ee00547ba8ec70b76013400e4015802a1edc01a8062802b01dc01a8bf31c3a137c5a0801480ef00d45f9831f00ee139437486e3077e3fa46a64077806a2fcc03b860b0c0e3b1c14286f300d63dd203bc03517e60c7c0578090809b1edc0314001806a2fcc000801f02d900062fc803517e60a1400086f2803b007c01a8bf3003a05b42fc8b40803b00d45f9801f063e01340ce819b0c6a3dd400e8086809b00d45f98015050a17ea00fc03517e6007c5d286171aa9007e01a8bf302d605942bd84e720ce438482480810f8a006a00ac03517e6005400f80990039007e7638ff10c12103c26f84e7063e3bba00ecab3006a2fcc00e83fd001e00d45f9831f0f1a2b6c57a83b915060f04631810f14b1007601a8bf309ce2e9403b81c5081e02ac00f4015806a2fcc00e8099009a005204ccd3901aa18c41cf404d801e0374306878b15b6013455940159d8e00d45f98015006a2fcc18b809881570a0c8248515186d026601a8bf300ee103c5d28091877e0a0c6aa4077974a000403b401d9d8e00d45f9860909be139c18f8e1d0b75005618f80da80272b3c007c0ab1caa02ac2ca801301560ec400a801d102643f410d86bb001d007673e801381560dfc009801d002a089c40c8e6107d2425c0c986871465004e05585950f3608f40558013048e0052009c7e5038e127c04c8aaf149a26dc05580130122030c0088f890ace24b449586fb0df223dc44e824501660c3c87688e51f2a298a061d06d015706a405580c3221a03ea0d4c0ab0b72081400a801d0476030e40980c2820b07ac0d440c39d0e02ae0fd80ab0db600d407d40ab83f602ac082856f0026143c0008334815707ec2808015006a030c0db8013012202ac8258a7d05ba2622055c1fb020a004c32480ab1a1d07ee3cd801103f6081411a864d047b0954042423583f6081411e823504ab0c24556423583f6081453b8235002908f655581c7036e089c40c8aaf155a0c246bf80c30c1a3a5211dc0131fa108d60098091018224ac0e3849f01863e2436d804e840b172411a8013040a024211ac5c916b50816874802a83f7007400a81fb003a005440c801304be02420e3c0130122071c7a68a99003a00541028235212e00aa11ac1c71e9a2a6400e80151cc23a2c0e38f4d1532007400a83e906fe089c5508205018614040088f0d0c1e35640db80130e4a39d44c58989131a263c48888911a62341c2c390c90bca06bc13384f111fe433a102c1c71e9a2a6400e801503f7206421b41c79106071c1848a9e838f15b42e489b3036e030c0e3853506fe0f7c5508bbf002a07ec54e872521d2298410287eb131626244c6893b1a621f5403282350022184c448889d036e004c048823d048a02cc5bc82ad0bce0e542068150846b17242b6837f0b32040450f8602840b19243268255002107ee0618429038f29d41b98bbf002640a404841c183f235120dbc01301221e6c3e087bf002200d404241b3806a004209cc60f1a3903ee0098d4681db07b420a40d58ade103c7f884e51a72182c0578974804307c46d183bf1f7e0f5c01040139eaa0ff40198f4d07ba004c692409381222a4a042c0c315b901be6a88204809b30842c54047963e31c201fc36b061e276c07d90948077123c00d4011957200ec53c81b3157e035455e803f00222adc02387a112ce03045458965170622744dd809b158231c46df806f01da01346d783cd02b62534042809305560b22049c011156e011c01d8a7903662afc06a8abd007e1e844b380c11516026c0378abb137603b444e8c711b7e2b040268daf079a02cc47681390c4625945c1896d11f2024c483866b17a62a6c1c489ff10822992042c6530e661faa026c1b302722fb4042803b14f22afc06a8abd007e004455b80470f42259c0608a8b013601bc55d87370e0e1bdc37586b9063614c4026413980222adc023803b14f206cc55f80d5157a00fc3d0896701822a2c04d806f15761cdc44e8c710f961f3c37b83c102131bac376828500ea3e02076c011156e011c01d8a7903662afc06a8abd007e1e844b380c11516026c0378abb0e6e31c444e84ed0c4e1f2c37b86b90b6501be0d98c71157e035455e803f0f42259c44e82f100222adc0378ac10ca606cc55f803b14f2035455e803f0f42259c44e8c71040225945c18b4f1b7e0304545896d114a34c44dd80a503a61cb42f68df1059a27fc0198a65149e14ac152866b15360c6c076406f83662afc06a8abd007e004455b87a118e22b044b78d0712ca2e0c0378037035a000c5f6831b153501be06a81b3157e2af4638803f0f4225945c18ac1120e00ec53c8967113a08046df896f1a0e26ec037823b014a189c339409b8806367a037c1b3157e035455e803f0f4225945c18ac118e22d3c09c404780222adc02384571581011e04d81c70022) (ReplayFast.packedGroup 6 0x7146b8816c838b0aac37540238dba089c0e2808103ae008a1c2c1d50709074644581d0875f18842c28590873f0a0c3a886ec855b0ab43ca81e4873b0bf41ea827d21710e666988b8303690e464e48f8b0dd60b2415582a7081e006c70e804686ef1d2c1bb438b8dd61c1c153808087131fac64d867283333f94009414d840e004a09dc5610f3a183c63340238b9e014c09d8385029a006c011819915ed0e1608a813b8b9e04ea15cc1d519aa045415c909d039106d632986510fce1fa43b7829d0bda06d4050402d92ca2e0c326861300590e0e15381ea87030fb45cb414f8e4a1e745c08e7919d625b42b185650a52194c599814e80473e14011437785921baa1b6c16500210d7e190835f03e900a65668029151d091e36b824686d7103c1dc43599aee0db21a9cbb91ffa0d4a11bc80f1a12102468582371f6904f666b813d1a210be61b58dcd002d08f6882811f047908b618f801b18aa445c1ac422b989a0b2c1d741fb88d62e5c0eb8376813f08b404f41ed8d7e1d0c11582f90d6a1e040fd868c82cf1e643478693076a1b5c80f81c682af11d42358ebb02ae0f42076c0ed075d057676486b9123207b462a808102ba0eea076c0a302ce03b41dd437f88e21a321b9c6bf1ba90b0617882c080ab15b42e384770a421fc465a83ef00aa01fc194435982da0efa1a8c47515d90d0e326820e82ef0a6c78385a908e205dc0b642c398262432160c2d101010afe04d85bc85530b2c159801a852b1f743ed82d1058d09be1ae8086804f172c2e28f070932009a130c409006a0c3c3fb892510122db425a801a830b09bc52c41798926324c130414f890a23ac47881ef043e048a044c80d01120e72093c6190ac222744488f28806b00d453f80459fca29f201ac0910f3a053c53a812714f606cc4b38179171a22740008a83008a1f3c01a8245030a29cc6fc8317134a29da01ac1791506259c44e81b3008a29f400087cf1b420a8c4b78d07135600d408b811f148e312c48786491aea0af41584035935605e45418967113a06cc6d086f9000201143e782a3011a317c47482b7014a25bc683896d166622440a78a75081206bc0ec80c704320d644fb80350f2e0c1452e8b590b8a10343ea8a770c92134414a414f812210244d581b30f3a15444b3896d12de05e444e888f1a622ccc68380011506011433e8da105521f3c53e81af03960a8c37c86490c9e06047ce8d9f10123c6404682b7003629ec391819f023e228416082c303920afc350814f0f220e920bcc80f12ce2e340d9815f02f2183453b85610b0e116c53e8b650e1204bc16383d9167a433219fcd75023e04742de849500350cf61908361040a030452c42f3846625c2170cc7f05c217d2050c0a105e508c60008230866b126419f428b87fa0a2a0cec07b033901367c5804c8477203c11d43298bba1912193c5dd0c8105ce2ee8172863b177427440118c12004218cc605002105b60b6801082c7058c008430d89c20042184c63100210c0e31a801085e318e400842e78bf2004216fc5f3002105960b2801082d705ac00842dd8bee004216bc63300210b5626d801085a318dc00842cb8cbe0042164c4e500210ace32d80108557139c00842a789be0042152cec700210a7e2ba8010853715bc00842998f8600046df428f8f8600043e74231846202ba145c371054d0a163dc872e84f71f4c159405b860e016a0b7c57102dd09ce210841e84df15e4057411386e2044a133c539015d06760ce881684bf0004791425b881633e200fd02f003d0956368874684a703e4588401786d6005a01cc6dd007107de0fb8076805f00bc19e403180620c32126c4051475092e6948446848f15b45f3423d86ce285a11dc3e9172508de1718948846b203c4e042278dae253a004c56d001101d61428074843715cc0834205a11a024a0fdc451096507d64f980d283e31e7466589fb12ce25944b786290c4e22745c18d070402241c01b824a83d7180400841c78c1600420e2cd2b08ee17541738cb5184906f62e28533187612720dbc0c3114202aa0d4c7bf0fdd066e08b8fae8327000456b85ab015d007e087801e83130d441b3836f0055003e007830281f7003c73b40ef801e1ff206dc00f202903660078e1881ab003c7bd40d3801e29b2067c00f1395030e0078ad48177003c40f40af801e2b6a055c00f1545026e00785da8133003c5584091801e2a02043c00f14ad01e600786e080ef003c5634067825a10144ce40458c262a0a01ac48f0916102c20040218b9603f42c640159aea1fec6d5400588260c5c0108359002a368c05d800505b6370c07687990d26115406c4015862e104c0108359002a07c416d83ad135100560108e270542008418b8413077e0d6401a8067002a01140538925046d019e18b83db096a2caa022c31708260d4c2158cf88043104c18b8035004209341db40218042104c18b8035008a0b7c58f85b71a49018e22a8692808b26a4144807b01a5008618b8035082600845aa835b022e10bc00989a5006a0a6200ac3b703ea0efa000c001059600d47e74001800231c4033801518961d443a48417008a009418b806306b20d4c1b7823680c700046388015023e312a022c00100221ee463880150e92019c625841702ea1d440318ff3008a0c7c1ac8353046e096c129868e808b00040338c71002a)) (q (ReplayFast.packedGroup 6 0x1e43a686a718120a7c08a41838062009c16b837101e905de16b8147160a0b1c23c82a7129500c60188177155e02d630783f2806305dc0138121016a060c018900707b20c5c145838503ae25cc1cb8f7f0d2611d41934031997a00c20c1c177016a1ef43268183031633ac01380330809062e38486bd07362bb485e874b08ea11ac4b9831d0de5060e0c58414816b02d40bb87bd004e1c240a480530f3a25bc683864d1a4e33ac76e84131539014e11386d700a6359434681fb08d6043a0bbc17714fe060c1af83e48307009c0bb82470a6d05de0bb81a7197a060a0d3c1770e12086c4b986ed03171c8c6934183804e048410580318c9a1ef401883a882ef051c05a40318e5a1cac54f89fb199e303c0d38183047d009e013803107d2055410a817705823b120bbc02714aa00c40c58a6b06c63fdc06e8ea5066e2aba018c027006205dc0f08dfe82ef009c0bb803100c62b320bbc031004e295453f8d1312ca2e0c1b0836d02ee12f484181bf074e2f32018c02714aa29fc6898967171a0d844e883e5155d009e0188155041a009c066c2a51951009e01380311fee03344ac8155042a083406e8367061e05b40c6c13b155905b61f48709160a319419d8507064d027e4ac8317070a05940b583971efe0b0417382dd04ea09e400d816d09123742018c18d013e00c480381e192b205941cb8f7f05ba34920c6c09f0062401c013809f03ea1e844b2803107b20c5c1a28aac813f00c4013809f093e2d840c68a7d029f12f45478307155a294c1b08d1318c610044b3896507860f141fc83f718022e0c6618b57169e09740f0814f1585073e1b08836813f073c01883a70472015c04f879d12da25946988b83089212f483484310cf1073e01880b4831b0dbc1ec83fd12b20c5c1c28d930746424c7c38288816b0e9c6934031804e1c2405a807500c607d40158fd10f4229cc5248a5f01d2259c4b6896f171a30046988bf718ee073c24f8263080a1c941d7818d160a18342c88b1318d21114018418d87820b1c23a818c84c71c2435e8aed217a116c0fc908f1289073e52f8a7301d226bc3e18415150e1c8c14b8551191a0ebc0e783fa80c701d41b7814900c61b5c85e821105820b82031c709052a015c1318b0505820bc416890ad0422407c23d806306af1bac7e9895d0a8631e40e34263858e0fac21683b5054e02e48668262816b009c3de80b503ea00ac3d089650c9a2e0c3f589070fde33ac39182f5082a183c1d040b58e120d5c36b90bd0d1a084423a846b07022e5c5828191032e25641d190cd016a0f521abc14906ae1834210c0e106de1c246bf8b05058e0fac21090711f0e1492013c337004d10be1a484d5064734a41a941bf85ae0a6c18c8f070645009e0df802702ee10bc80341bf804e05dc60a81be82ef0b5c0bb8958837f009c2178247037e015c04f836f05ae0a6c63a86790c9241c418c84710951009e217843d03ea009c105c31b0442082a013c43d03ea19343de842f0f4225945c18027169e29f44838a9f009e0da401b89fa887b19343de842f074e33a204fc36f0d7e2c8c04f442f8e12051c19b821b12e610bc1da82d7087910be3848147066e086c4b986ed0e4607d41d4421b8e1204bc6e5847901f20b1c3cc821b16090f96566836d828e0cdc53f8dff06da0f9439183a887c71ef47b24331885e0c541f48fbb0426051c1f18eaa85c30e0458241478e121f64198814680df0524037814685770b8415d8c7e882f34a4260438587fa343201dc117082e0e14096803a882f02c42e7902f15c901d61ec83fd12b20c5c6cc8dc51a1a0a0c03a841688930dbc1ec83fd12b2364c0b284332126020417482d108fd105e0b58165054a006c57c80810dd6150c20b44478c92193414f85bc80df15b42e38cd900de01ec0b788e288870ff41ec8d990883041c69242b58c1e0ad43d044378aa206d21f8c29f05520fc21a2c5610c1e0d121b6c2d706d90fc61df831902d6006a1b6c3d906da421c1f882a486db0f643f0908706da0aac16486e7063e103c68644319d4e06d20fac9e303e910be1f48fa4871b10341c688b48857183c15a43f38f3a0ad632685610f7a259c4b2896f035a2e344488b83056a341c03985870bca241c0d5844307e510a60ca81ed0169108e39b8b2880e71884039441f85a21f8208ac2a9022a1712179c2f30549106e38c871b0581105e1688382882b1c2437686eb12e6407c09744138c1e3302208c29f1a49082e3de820a8817158430d9024880b430c5464401a0062e221ffc16306310fc60b28f7487db0c144d243e58e123e2c65681071aa21c243f083c11c3611e42d480dd03190cfe19f85be81cf3364073879887bf137437543dd854e00441d8c3b102d641921ead03506390ea63de864d17fd0cc668b837308f235447ec418d8d2607e419840f59a220ea407a8cd6804f2eac14d82d7031a0b1c1ec83ed18ea1fbc3f6864903d60c6428282a71446168c2d48027200506360c687ef18ea2eac14d8d24831b2eac16b87e1053619240f58319072e06342d484531ab506fe16b829b07ea0f5463a87ef0c9207ac18c81bf1fbe16a428282c7160a1f84834868511850f5616b8f7f07fe0b5c14d82a9063205941cb43bf859207aa1ddc025014e1f14144426584c6099436e8056876b0a9c3794259842637d412c43b182ca) (ReplayFast.packedGroup 6 0x4f210bc965170619343098bab04760a2a026c2210c9a1c045d5816d045e0fd43918707009a085c6e58d81063e0f5c1dc413d94be2a3c380856d027a372c471413d8f3e25945c1896d114a07e4124813d0f32433415580f8827b25945c18613051604c207bc0f70ada040e368810314f903de07b813d027506f63808018827b15b418086d106de094c238847720e604f402b83f51a521094134813105661a2c1a785c5037a35ca129c6d10f6a00c2020c04112cd03de04b80f682c31b4438087b51aca0dfc23c825502c2418a07bc3010da21e7c4b380c1151e1c043da8d6506fe11e460f810704aa03dc129906500310b1e37b8b708353195c0d4403d87fa0c5c0198f81076e364c01e8438858702bc060898920ea06a2156c3171c4e09347fe400180020ab20c2c001071100b6000802c801f003c0c241278002049a160c00f065107c600081f0852f003c19e4193801e064a14ac001181d06b600081ac826b000409a428b80020bd202ec00100b90a260008cf08387003c0e140a18002028213ec001184509ee00782ce84cf003c1334231801e08c213cc00f13dd09d6000840c84c7000474a425f80021fd212ec00f04bd096e0008bc6847700044834237800233aa11ac00f1c6d010e000804283c700040f1422f80024372113c0011949088e007891a84370004670401d801e007210ac00f15e5082e0008bb0840f00045ff420380023e32100c00f1e9d07ee0078fbc83c300045a741d180023c7a0dfc0010bd900de0008036834f0004100418d800221da0c5c0010cdd060e0008b8682ef003c4e7416d80021faa0b3c0010fd9059600087ee8177003c05d40af801e02ba0afc00f150505560078a58829b003c5594149801e2b5a0a3c00f159104ee0078ade825f003c5524119801e191a08ac0010749041600087ca81f700043e640f1801e29ba06bc00f152900462b6801100be103c15980d681cb00041e383070c5203940f1401181e2017c70e8c37077209f418f808105560c0c008409f8c9a027a078c3090e0a0f72075c0010c260172070c649038d035e16481c6818f000467e40bd80021be430e8cf0813f00044b78d0712ca2e0c4b3889d1b42184c37b8388808f011c00d40898002184c678407585060fc2037c8a1018d01ae20e8f80804f009c06b805680d3014c0184063860e00cc049406180020f3c31680eb03c5017e0b28d49076100fe01f879c80a71624020c0c1151d00fe1bc89668063003c568402786021b1462d40018002003e0078027061e0d9c018881b08363bcc515833b0a2a0c9a018c3e910363f3471782fe804f003c0188a7d001e0224018881b0e2636a401f80268063206c01f8b651e82157416340279fc62b4a007c0270026009c018800f010a055410a820d1fee03741b3830f07d22c1419b860d058202640b68561068a402a007c02707d2003a01fc03f10360c0404487130da213d472b805f00760104029405f90361c4c58c850d110d010601f86d10e2635948178e5710360c046ee84810446374c1b98c5707020102029c3010dba206c2ab82c700be1d843f18ae105ca08ba020cc391dce03ea01fc02700620fa400780690026014c1984031804e053401380130062009c01f8099004e021404880db07b20c5c0198075068a021c48689d0807f00c4013844301b500c601380850122030c018814900ee1c9421080e10c1a024c3df803f007602ac852818a807f009c04c8085010e018c16189d0806301040374027804e00c411d8f83036600fc1898326807f009c018836716a23e0c11a827a8063009c407870f006a00c41af815f0812342411b8d0b1aea19943338b8b05b21e8421c896707820b1c0358c010a2213dc12d85b70f3100c60138d09101e10244008543020a081c26b875b03360bdc7b08ff50ef5009e013803107d200fc55a8ff702aa037410a813b058202f201fc03107d2009c1f780bc8063009c018900503c200c40139005062e0e144b98a8506be1e7c4b38b8d07b200fc55a85610c1e27446978a5b08b60a2c34981d7072d00fe0188027200a0c5c1c2897304362b4a018c027006200fc030809f044e0b042108ad2813f009c018803f00c62b4a030c18b15a500fe0bb8ad28063009c5428031154e091c55a85610c1e31a401d8a5a8063009c56c8a8509562b2c4e9879d0aa2259c4b78b8d1a0e00fc52d8033152e04643e08031156a1584307840b1626330433e838d0c9e074201fc9d1156a00c60a38ad2804f009c01883e9066e3fdc0aa803f01ba083410a871d01e21e744b28b8300c2063420f40618e3a2c141ef82c10e460f8a029c33707d22c143848fa500c2084c5d48797062a0d34097901f08de2ba47e9832712ba150c6a181c68063009c0188183013e2b3438480751bfe014c0c5409f982a00c40138115013e069c0158a7306be1e7c4b68b3302ce07ec80384050e1206fa0fdc7250fd61fcc3c483f50d4208647da41bf86e20ddc5768d29098211ac07c41a78062045404f8027044e0b0421083a7097a1fac0b3c649053e3c1208ac1830062009c0b3802b03c204545474167830600c411c818b074e059c25e87eb0fda1e744b68d310861059e4ac831702ca0e141cb8f7f05820b7c16e821102cd062e384807502920a5421082c105e21f5c85682fd0406407c62782a506ad045603a8415176a)))) (q (q (ReplayFast.packedGroup 6 0x9ac1148057055201442e2811f023a006c1868010803f008403b80850122003400f8039824202bc0198093009e20fc060823907ee0fe44c4836504fa067c464401f810a00cc01c8093003e013a029c0510b8e348c154824d01f2032c181816e8073045c019806701250086006802103ea1b44180805300b22a1401c815e80b3014c006802103ea0c04368836114b600e40aa4053801a0d6c01081f5060201ac368829f00b2017c0298057013643fc15485bd0b7e047c7fc4053801a07d402e829f06b60c0403586d100a200dc08f8053023a11ac008830d1a52006c4bd822909f61a3414687731bc501ae11281e680a7047c380906500a607143768555050100de14f80370552171202fc29f001a040c0fa4059801a00840fa805900bb0ff40354059808a0032029c70120ca1e02028c48b091e34a48394021801a045c019803700422a140af8a3f0da20c0400f8039813e1e72010c00d0066045c01b802106be007c3b18039009304ec05a814c807305f454b82170f39007e058902f06021b4408b82a90b8a00e46948541092a14cc07c8781184a058c00f4039807202c481781170552171405b83010da241cc24a81eb003640ec13b82b8808b0a5c60c4021801a0d6c08b8d11006603d466b853f1a523adc07c8021006e0aa4089801b05820c040fd8cd4806f04b4033835f14e5006610a8a891492158465c401189163742006c00d1fca004c0068fe5006200340228fe5000a014a006c019001a014400c8011013200dc04280cf015e003435c830100261c0404a4011803200340088050806f006401b800d00920146023801280930124009403780320034008802b00be024a008c31b0602004400940198ec6006409d8051006e0ad40a64037803204ec028864d001a1e844b6896511f22e0c0b68723006e0c6c02c80f1025e0eac35c8be116520d2c62b847d055e020460e869108b61ddc0aa85cb03ae03f4088814480a30064006805100ba011c018405d809200c2028c019001a00dc015805f01ad006600686970ec601d400c87a112ce01a455a89d306f10066006801900ba011c03a86b917c208ac207822d01460b2c02840758032003435c83ab0f42259c44e804700ba387402f8da10dee0dfc7648be1081e057407640698c2625bc6838965170619340b6823b035a062c226405f85361ae41158bd080bb003400c80470f42010451f4047832a25cc76b4019801a011c84887a112de341c4b28b8306021ae404f804900322b9c31185d70dee07b40c2864900a32f8414f840f003605ac0e38319033a141c08c40498e6e1c041c884291dad011e00680378636009a00cc7a1008229f2008c6b90e6e06f2006c011001a00ac00c8091010a026400980af0c46024c0678037131626244c78911113a05fc6838f6d051e0f041e6805e806f024c057862300ee09f402385610c9a01740b2823b12520da401b8676803300340088019156a04ec4e98235150a40143d081a312ce25bc144825b171a341c03440198022003401580750032080401880510f410066008800d005601d43d08967113a2e345f887630c46175c42e828f07820124070820f0c92193453e829f003103864b3889d0c460a3c1e082a3171a21744b78d070ec60a6402f8967113a0a64311828f05462e3442e81dd0b2200cc08d40498f42259c44e8623051e175c1518965170625bc683818b035a2e3442e896d166622940158a5f1f2629cc14c804909fa3da42c385910f1e03a41928aeb047d01d60a68a890f3e2ab44b28b83042e011a006c011001a026403a80238046004a04ac763012a0de44c440958c9a188c0b681850e46049c4954075815e188c04886d10126090c0fc883900250036008800d156a04ec4e98235150a22c43d08a9712ce25bc5c6889d02fe341c12e828f00d30a8c1e08ad300bf1d8c02484f909fa19cc2c386490abe158400c40478e020ff4023405187fa25945c187630e0210ac023c04700be1c8c8318ff302da0a9c15280e0801b0034008805115cd011e02f8ff30dda1bac1c581c505060b241eb804680471c041ce83fd055a008c839818f206a0eec70e405186021b443d0805100d200c2035c29f055a008c8398e1d061a1254237845880d325bc683896517061d8c380842b053e017c034864900320c640e385071c3901a60b681850e46183403a86ec80a3259c44e8623051e0f04011c3fd006601aa00cc05f038e0aac164831f06d50036006806914f9003618086d100221d8c380800d135629dc0af8a7b14e61e8431185d7013e259c4b2896f035a2e3444e888f1706341c1228e4504fa21f41e083c902e2012444084fd1ed2161c0e587930aca1dd40ac83f51a5204541369034801b1c0418086d10ec6008c0c38147029a1e844b3896512de10ac6008b8317ee0a7c13e8c8710fa02540b881bb113221bc422800d00321cec39e90650552047c81d85c4801b08e424f8051060e08e401c815518c6073c66183c3021a00340ff40238e021b443b18a89042a1e843da868f1aca10ac4b3845b04222e342c88c6501d2407c16482a714920e1c01140118022024409e81618056025c049413d810a04f40b08012827b024c07bc013009b15b436887010f6a35941bf847905860954324864d06060ffa008c0f70022025c802401181ee00ac09e820100620134008413d812e) (q (ReplayFast.packedGroup 6 0x344c4b28b83038607844b78bf712da23e4698800306c21a5c25580f104020ff4011812f04f2012c063884111e2048c32981b102c9008e04580350e461924103401f80061ab400c8003018a013a00cc0030d5a008c015801906be3f840fa4019804600ac00681c30006007c4d58a7f14e629743cf896712da25944b7889d1a622e0c68381e10066291c0148a750aa2012c176852b026a0a4c329801880531e7c4b28b830085007e3d0802912ca2e0c022804112de2fdc806800d0046341c4b68d3112ce227401581c3042e0a7c69281e1034e292452f8a870aa214ac00f8653052501060018023001a070c34b806900810116001800d0386010e04587231be205b41fa8649006b124c35e8c9306820d62014c023005600340e187a112ca2e0c4b68d3112ce2274090800d000600cc6ff8a5f135e00a4543855103e214ac329801e80531af40bc40238956000a00fc1a7053200660f081d320fa029200ac29d01421dba002c1a70086086c0524003800a057c00f8155001a051c0a4801501e20064204879d12ce2e340d989d1029a30041b0856d1a4a035c74e879d12ce2e340d989d1029a15b44b78d0712da23e46988c0106c22f7c00180230a9e184433986491b3a16147668031025e3a5c2e38cd9067d008e1b08bdf02ee0a1c00382ef04e1006600a800d000a051c0a4801f02be05541b081c3017609ec10082370752192414f803d006238740ba82a7076a0eb40e34015800a057c00f815506c200340a381490f3a259c5c68019036627440a6836f08123e1c083823912de341c4b68d31180241c4026843f08e2035c1838bdf0046005414883c31a8a21540fc869302ea3392011c1b30a9e1844339867d0c92072c6ce8e6d0ed20ba437b84331b960f040e0401582aa1e744b78d0712ce2e344e8814d000625b45998c0102ee02940ad80b31172226400380230c1a06bc0e9821f0029008e3ce896d166634c44b38c0102aa0d843418de5025e037448f832d043e07fa001c177011e193c0e682b100061834341812e803308e4002815f003e05541b0800d0292051c0e1827b0462008c1d483f5025e0a7c839803700a60044155814e802b07fc06f81e4800b007c0148035081200540d9800514ce29440fb81df12ce2a345c6831713a226945554005808a06cc30981f50512096c37b83c10032001418b8d9901e626b44da8c4a803307d43cf896f1a0e25b45998967180206cc309825b078e0f3c14486fb0dee02f400c8a49135e297c2b680a5011a1e640ec830501f21f5413a8dcb03b607e406f404583ea06cc00689c7008e1e7c18b8967134a0de455740158052005401a801f008a01361b78a13000a10241568d751e310056014840920e606cc309804d04b60f040288005062e0ab438780151e3101463cf896f1a0e25b447c8967180200d40d9861304b60f1c1e782890df61bdc05e801f003229244d7857f048e372c0368a8707da07e447385511b820cb4092867c809b00a4204836f1f0e06cc00689c70c261e844b3889d06f240fc2208ae68053007c00681c3017600a44d58e8314f629fc693823706ea29f43248a73006e00f40fa83c11c3a096c306829f070500a60148051003e07d4015800d0176070c0268405007a0f0412d8623012e2aaa026c1f50f3e1c940c1896712da25944b78207113a34c45998b8317ee194c32881a705320194806804d06d1014600f81f5005600340e1879f042e010600681c3082237fa014c00d0386007c014836114aa29444d1872500820dd410240419a4e00da014c00d0386010400f802903ee061c10b8037151900a611c800d0f3e1c940c1896712da25941d4820707ea03046988b83053e00dc21b907300522a1c15580108083007c0068a551a26061c10b8a91006f0ff4156829f20e60acc1868495002239ec15f401f803e00dc020840906e221d47da81e9006205d44d6404f80660802026c06d037e0b34478806e806f00cc00f8041001a00d402381b30c260d7c204837110ea03247da8eb705c603e440486491996354c01b40479522077c5354041803e00ac020835f1fc10106019800d0386007c0158dff1f261c940c1820707ea282c3298875057a0da201bcf99150d007e00f8027881206cc1c3800d0076045c0198fb5033641cc7d68d751f623bf422881d503920f6c05b8da702e60ecc0a1807d04ae0ae200fc00d0386009c00f8a7b001a29fc4d5803306ea29ca00fc0270066007a013c239004600ec0974023828e00340a481c30f3a09e4118819312da0e644b2401f8046045c058812d205e007c006811703861e744b380c1042e003401b8f3101cd008e00681c3004e00cc0118030804f00340e180270066008a013c00d038609ec0a381750292060c1d4820707ea19248398117053e0cd42e240238472003401d879f12ce25b44b280c11a622e0c5488a8d150e060c21b82368037278c1378090801b0034009801b0042011a006c01b001a00841af8035001a006c010835f03ea0d6c0158a73049604cc6b087410466043c24b834a80432d84013401b8542006a00fc0410f39006e00680210122007c043835d01a6008c0108085003e006c057861301220034043835d01a60814077897d1222004c4e8804d0131006e006835b0122021c1ae80d3060201ac81786d1015e017410280f70132188c02d81f904ca) (ReplayFast.packedGroup 6 0x42c10c82671902003a011c015001a04ec00086bd06ce3734011902f122d009603382a900a10036001801504c200f400687a112ce227405d80250dee0414111801f13d5009601e8015001a1e840148967113a000405d801f07a201fc0228367061e16bc0128b5304160f040d290c51d563ddc0dc904f176500a64b38b8d00862eec023402580020c3c1b38417014e35a405d801f07a201fc2d7804504160f040d28339218a083409b813f1e560a942e0400d800600341308014801b003401e879f004a048401681c2804b25bc5fb803d00510036000802f007a00543cf802512ce227407d83c1009e0004026851308e21a2c006402f800200f400a879f004a0a244b3889d01f60f043068049005e013e1068140805f0a6c017804f0b51009600086f70092014c012820d0fe20c5423c82092021014e017804c809f000404e83bd05aa0d22026c001036602ec14d830f06ce007c1e883090b5210bc04e4049800206cc05d801f1ee500f600a803d009a005402b804900a6005402486b9009a1d8c34b86f70d1a116c3cf86131db2013a024c04d0092005400086b9214e0332026c001002a0eac75d86b90082013404040578d7201040ca80b90845014e5b1828880a300041b3830f06aa2ecc2e284071b1d010e4db8042809f01a455a404d82020692024c04d00921bdc044404d8002005435e830f009700041b382f31951010e55a804315110126000801506ce1af40ab8aec808f2fc400281c2808b00041b3830f06ee0c8a014cbf10052070a021c2c5155d01067698000807b1cfc054403b8d86124c0008be1047900e65ea8000802b005401bc00106ce15da00ac0150276004401b827b075100de00a80110ec60024024403587ea02ec0134015806a00540e14035802a1d8c54b800900022ad44e982350f3e096c144896707820f2c1e48b8d034a03740ee8590805f000423c84710d12003200ac79f12ca2e0c0048011002a02ec5d583f5004f00041878367003e0f4403f82411d722ecc08f88071eee084c21d4015802200243cf896f17ee259c44e8b8d17e200040138aad1c060f0400a40278002368437b800b004e00a68068004804f00041b3830f0bea33dc15d873b04e60ce200fc00106ce0c3c03d83e720f6436c86240058006001200dc00106f6084c266810113d6096200ac9a103490046000829f1951003618a809d2021002672a8000800f34a40c440058c260d0a001c321000300143568003000a000425580d3003e006a002c0070366000c00480990ac200340028012801b000c05781b30c2600040488087003627440698911009a25f407740098002001c1ad80c9000602bc0d98613001a030c0488d250126030447a892b001202ac2a880130f32336407c84710022009c0438cc10cfa1924094890f095e312c23e83328023003403c8ebe8013000c05780070366184c000835b01923494077897d1182024404983c7060e002423b85c701ba148465a832f058207e428a8692800f000c03b8003015e001c04c8623001a030c04287250002024401480150022024c05580c1078e24242a8826312a626240da8f6e805302bc31180390c9a158404387ad02d9004600180af000e0264311800d01860214392800106b6024414f80150126036c1e38f6f07ea41c400882ab0025005600080030066006c01b80d2800f003400180c3010a1c9404880af012e024c06d80c11212091c4a98989015605b421b8166800300043568014800b06cc00180af0c2610240138fb51d7221d416d81f31f3a1d444d6864900521bd2000c0030026005400084030366000c01d80990ac202bc309800d00ee030c04880cf000e034c0198087104624344898b8d122224e4698892b12fa06bc6d080050dee23ac0ec839f1aea202462581a103a60bac10e806e8053133c37b8284800f00040268014800300540d98003007602642b080af0c26003403b80c30122033c04980ef060e03041e382430052217c4be897700c2254c01a80e30cfe1a044668087000207bc457802701a607f4017820300ca054c003403b812e000c057800d002a06cc3098091012600a406e824303f203044a980c30ada002405580130f32102407c84711b96379c2d486910dee27ac03c8c8b032e0dbc05f402b8df215341134015801a000c00a80db0056026405d8091015e00cc0438035078200f201ac0e90c460a3c0f1897d0f262444227402b8006058400ac4ab001a000c00a80db005601dc0488035010e00ec04c80e9015e188c06180850e4a02ec020803d0782078a020c6230f221e4c227890d171a2e0c49c892b04fa059c3508c2b010500ee001801502c100d60018015003f00cc06d4015800601dc0428091015e007c04c8623002a021c0748029012600dc4e8856101d62432014c307078e078a00ac003015e007c04c86230472021400680c300ee1c9404880cf0242018c030803b0156154413182270ca61be437d837d014a19f445c892f125234c45c18014803f000c042800d018601dc05782470156007c309814a803f000c03b800d0186091c0558551047202143928091019e02bc00f80870052024c07280c112a626240db829d00ca196417d4029806e007e0018085001a030c03b8725012202bc0908097012603044c480d502d900661fc81a88007000c356800d003205240af801f02aa))) (q (q (ReplayFast.packedGroup 5 0x1400580c2800b002c0cc800b001a021400480990c46001400e8011000e3db44be8911068e116c022905a800f002c00286b900821bdc00981950e6e108c02580b8800b002c0cc800500120044005800d009a005404c86190ac2005c1c780850c9a0d144868977125201cc7b68e030cee060401740058016004c026800d00160214380800f0022002404c86190ac200144888df90b0e037422d80430f6a0004005902f01260074011803d083200c426e8251086a001a027c00b0025013600580ce801b02bc005c04d0016005400684270079013604b800a8097005408440018fe20002024c0550001011e86d8000808b09fc0004043944e000201fc3d1000100f60d2800080772cec0004035a05a0002001c00305a500ce468800080633aec000402f80060ada016cdcd0001009e717800080470d9c000401d861e000200bc311000100561e98000801b00cc005c001001a0d6c2bb800d0016005400b802f003a0d6c05d802300022d4c0148027205e126c1fa89170d7a0a5404d844680470004006835b0016005400e801716a602ec000801f07a2009c20c902f107634a200bc00d002e00b41ad8023027500b60058017003a051c01a8230802f00341ad80170016008c0e140258e16011200bc001002a002c006835b038602ec00f83d100020c3c75b8c7f022e33dc00b82bb05f20fd406c833908ea14b41e086930c920b1a00ec00d002a0094017801d0f3a00b40084025800200341ad80ff1c6234b2010c0a70e9605a200ac00104260054010800b061e02ec0e1800d06b6002404d879d004e0344403896507ea16fc5c1864902c900860958000802b0004187800b038600341ad8cf71d6e045c05883f5205e0a5432485c5092a12fa005c00b0ec600341ad8009004200a43a0849b192a40bc00a813b13a62a5c0178ab5022e00fc0124015801600341ad80210046005400e402980020c3c191401580160084006800906b6008c014809b0f3a00b400a83f51e8e111c14a401580020c3c1a9824117660054119811c805300ec005402380020c3c75b8d6918fe045c1fa8233052a40bc3248f1c803b03c41b1815480170004011800d003a05541b1800b01e100760008023027600744b285f519ee2e0c1fa813102ce00c43918028805f29c41b18a5a805b2fc4016800506c6269a014c29f05660b240e383bf032235aa011c001001a0d6c00780110012184c1858001061e00341ad82bb12160ce200ac29f0566362a007c00b0001003600686ad002900360068023002a00a4000845d0276003c11083e080530004187800d002a0d9c01880450c86012a007c00106ce0c3c5d982410bea) (ReplayFast.packedGroup 3 0x11e40008029000601fc0104009800a02ec0028003003e00fc4f58350800700dc0058013000a002c0118011000602140048079001e00140058007001a013403b87250156026430c802b0ac201e401680d3083240bc692843f012607440d581670032093c19588d512fa25fc4bb84d1127634c44428ecb0faa24040a8400f80460074013803a8013002c0068023003a006c01a80470066026406e83c108b6158430c858f1c05000e003800d001601dc0428725002219343098a4302da1bdc37d86f91316262449d88910072034c66887d50006012404c4003800e01343928561031a05ec001839302a20e5433f825e800f)) (q (ReplayFast.packedGroup 1 0x1ab4002800b010a02ec00480050016000c00680070156007c01f80250c26193400080990ac204e4038892d07822444598803c8003000c01f89eb0046) (ReplayFast.packedGroup 0 0x4f0002005405640018006)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h48 h52 h53 h58 h59 h64 h91 h96 h107 h112 h113 h114 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3259 u123 123) u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z870 u50 50),Z3971,(R Z870 u50 50),(R Z870 u50 50)⟩,(R u96 Z1563 96),(R Z2323 u125 125)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3446,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,Z4060,Z1043,Z1043⟩,Z1749,(R u57 Z2503 57)⟩,⟨⟨Z466,Z3663,Z466,Z466⟩,(R u96 Z1207 96),Z1926,(R u114 Z2780 114)⟩,⟨⟨(R u6 Z647 6),Z3878,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1415,Z2122,Z2908⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z919 u27 27),Z3991,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1617 96),(R u48 Z2340 48)⟩,⟨⟨(R u71 Z310 71),Z3509,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1076 6),Z4109,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1800,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z527,Z3743,Z527,Z527⟩,Z1269,(R u7 Z1968 7),Z2803⟩,⟨⟨Z686,Z3902,Z686,Z686⟩,Z1452,Z2161,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3351,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z963,Z4013,Z963,Z963⟩,(R u1 Z1644 1),(R Z2377 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3566,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),Z4139,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1839,Z2678⟩,⟨⟨Z569,Z3792,Z569,Z569⟩,(R Z1321 u122 122),(R u71 Z2003 71),Z2838⟩,⟨⟨(R u71 Z727 71),Z3928,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,(R (R u107 Z2220 107) u123 123),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3412,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z992,Z4036,Z992,Z992⟩,Z1698,Z2422⟩,⟨⟨Z425,Z3632,Z425,Z425⟩,(R u71 Z1153 71),Z1889,Z2698⟩,⟨⟨Z612,Z3837,Z612,Z612⟩,Z1391,(R u57 Z2070 57),Z2858⟩,⟨⟨(R u1 Z802 1),Z3945,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1516,Z2285,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3263 u123 123) u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z876,Z3975,Z876,Z876⟩,(R u96 (R u91 Z1567 91) 96),(R Z2327 u125 125)⟩,⟨⟨(R u7 Z292 7),Z3470,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1053 u69 69),Z4079,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1773,(R u114 Z2583 114)⟩,⟨⟨Z473,Z3680,Z473,Z473⟩,(R u57 Z1225 57),(R u70 Z1941 70),(R u114 Z2784 114)⟩,⟨⟨Z656,Z3882,Z656,Z656⟩,(R u96 Z1419 96),(R Z2139 u44 44),(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z35,Z3321,Z35,Z35⟩,⟨(R u91 Z929 91),Z3997,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1624 96),(R u48 Z2345 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3515,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),Z4114,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1821 u44 44),Z2627⟩,⟨⟨Z544,Z3758,Z544,Z544⟩,(R Z1291 u58 58),(R u7 Z1976 7),Z2813⟩,⟨⟨(R u7 Z695 7),Z3906,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1459,(R Z2168 u122 122),Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3373,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z973 u52 52),Z4018,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨Z391,Z3581,Z391,Z391⟩,⟨(R u7 Z1124 7),Z4156,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1849,Z2682⟩,⟨⟨Z577,Z3817,Z577,Z577⟩,(R u91 Z1359 91),(R u48 Z2019 48),Z2843⟩,⟨⟨Z735,Z3932,Z735,Z735⟩,Z1490,(R u107 Z2252 107),Z3178⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3422,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,(R Z4043 u53 53),Z1002,Z1002⟩,Z1721,(R Z2432 u112 112)⟩,⟨⟨Z437,Z3642,Z437,Z437⟩,Z1163,(R Z1900 u69 69),Z2742⟩,⟨⟨Z619,Z3860,Z619,Z619⟩,(R u91 Z1403 91),(R u57 Z2083 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z814,Z3951,Z814,Z814⟩,(R u96 Z1520 96),Z2300,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3295,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u114 Z884 114),Z3979,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u91 Z1572 91),(R u48 Z2331 48)⟩,⟨⟨(R u7 Z296 7),Z3481,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z4086,Z1057,Z1057⟩,Z1778,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨(R u107 Z504 107),Z3710,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1249 121),(R u70 Z1949 70),Z2788⟩,⟨⟨(R u70 Z668 70),Z3886,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1430,(R (R Z2143 u44 44) u58 58),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3327,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,(R Z4005 u53 53),Z937,Z937⟩,(R u96 Z1632 96),Z2360⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3522,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z4120,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z551 u44 44),Z3762,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1295 u58 58),(R u71 Z1988 71),Z2824⟩,⟨⟨(R u7 Z703 7),Z3912,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1466,(R u107 Z2200 107),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z164,Z3380,Z164,Z164⟩,⟨(R Z977 u52 52),Z4026,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u65 Z1670 65),(R u48 Z2390 48)⟩,⟨⟨(R u65 Z403 65),Z3593,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1130 7),(R Z4160 u53 53),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1875 u5 5) u53 53),(R u114 Z2686 114)⟩,⟨⟨Z590,Z3826,Z590,Z590⟩,(R (R u91 Z1370 91) u123 123),(R u48 Z2028 48),Z2847⟩,⟨⟨(R Z760 u32 32),Z3936,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1502 u32 32),(R u107 Z2259 107),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3433,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4047,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u114 Z1727 114),(R u48 Z2450 48)⟩,⟨⟨Z450,Z3651,Z450,Z450⟩,(R Z1187 u32 32),(R u6 Z1912 6),(R Z2750 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3864,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 (R u91 Z1407 91) 96),(R u121 Z2098 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3957,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,Z2304,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u96 Z3303 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3983,Z898,Z898⟩,(R u91 Z1578 91),Z2335⟩,⟨⟨(R u71 Z302 71),Z3495,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1069 6),Z4102,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u107 Z1786 107),Z2606⟩,⟨⟨(R u91 Z512 91),Z3733,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u121 (R u91 Z1257 91) 121),Z1958,Z2793⟩,⟨⟨(R u70 Z676 70),Z3898,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1442,Z2150,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3335,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z4009,Z951,Z951⟩,(R u96 Z1637 96),Z2365⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3546,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),(R Z4135 u53 53),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1830,(R u114 Z2674 114)⟩,⟨⟨Z555,Z3784,Z555,Z555⟩,(R Z1317 u122 122),(R u71 Z1997 71),Z2834⟩,⟨⟨(R u71 Z720 71),Z3918,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1477 u125 125),(R u107 Z2211 107),(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z190,Z3386,Z190,Z190⟩,⟨Z984,Z4030,Z984,Z984⟩,(R Z1687 u113 113),(R Z2408 u43 43)⟩,⟨⟨(R u65 Z412 65),Z3606,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1146 71),Z4164,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1881,Z2690⟩,⟨⟨(R Z602 u5 5),Z3830,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 Z1374 91) u123 123),(R Z2059 u112 112),Z2854⟩,⟨⟨(R Z787 u112 112),Z3940,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1511 96),Z2269,Z3204⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3439,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1035,Z4054,Z1035,Z1035⟩,(R u114 Z1736 114),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z457,Z3656,Z457,Z457⟩,Z1196,(R u6 Z1921 6),Z2767⟩,⟨⟨(R u6 Z638 6),Z3874,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1411 91),(R u121 (R u107 Z2106 107) 121),Z2898⟩,⟨⟨Z845,Z3967,Z845,Z845⟩,Z1550,Z2311,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3260 u123 123) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z872,Z3972,Z872,Z872⟩,(R u96 Z1564 96),Z2324⟩,⟨⟨(R u7 Z285 7),Z3454,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1045,Z4061,Z1045,Z1045⟩,Z1752,(R (R Z2511 u50 50) u53 53)⟩,⟨⟨Z468,Z3666,Z468,Z468⟩,Z1212,(R u70 Z1935 70),Z2781⟩,⟨⟨(R u6 Z648 6),Z3879,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1416,Z2124,Z2909⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z924 u27 27),Z3992,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 Z1620 96),(R u48 Z2341 48)⟩,⟨⟨(R u71 Z311 71),Z3510,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z4110,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1803,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z533,Z3749,Z533,Z533⟩,Z1275,(R u7 Z1971 7),Z2806⟩,⟨⟨(R u7 Z688 7),Z3903,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1453,(R Z2164 u122 122),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3352,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z965,Z4014,Z965,Z965⟩,(R u1 Z1647 1),(R Z2378 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3568,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1118 7),(R Z4153 u53 53),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1846,Z2679⟩,⟨⟨Z574,Z3810,Z574,Z574⟩,(R u91 Z1349 91),(R u71 Z2004 71),Z2839⟩,⟨⟨(R u71 Z729 71),(R Z3929 u53 53),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,(R (R u107 Z2221 107) u123 123),Z3158⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3413,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z998,Z4037,Z998,Z998⟩,Z1704,Z2424⟩,⟨⟨Z431,Z3633,Z431,Z431⟩,(R u71 Z1155 71),Z1890,Z2729⟩,⟨⟨Z613,Z3854,Z613,Z613⟩,Z1395,(R u57 Z2072 57),Z2859⟩,⟨⟨(R u1 Z804 1),Z3946,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1517,Z2289,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3291,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u114 Z878 114),Z3976,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u96 Z1569 96),(R Z2328 u125 125)⟩,⟨⟨(R u7 Z293 7),Z3471,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1054 u69 69),Z4081,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u107 Z1774 107),(R u114 Z2586 114)⟩,⟨⟨Z474,Z3699,Z474,Z474⟩,(R u57 Z1226 57),(R u70 Z1944 70),(R u114 Z2785 114)⟩,⟨⟨(R u70 Z661 70),Z3883,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1420 96),(R (R Z2140 u44 44) u58 58),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3322,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z3998,Z931,Z931⟩,(R u96 Z1626 96),Z2346⟩,⟨⟨Z315,Z3517,Z315,Z315⟩,⟨(R u70 Z1091 70),Z4117,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1822 u52 52),Z2630⟩,⟨⟨Z548,Z3759,Z548,Z548⟩,(R Z1292 u58 58),(R u7 Z1977 7),Z2814⟩,⟨⟨(R u7 Z697 7),Z3907,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1460,(R Z2169 u122 122),Z3098⟩⟩,⟨⟨⟨Z161,Z3375,Z161,Z161⟩,⟨(R Z974 u52 52),Z4020,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1655 1),(R u48 Z2384 48)⟩,⟨⟨(R u65 Z396 65),Z3582,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1126 7),Z4157,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1850,Z2683⟩,⟨⟨Z578,Z3823,Z578,Z578⟩,(R u91 Z1360 91),(R u48 Z2022 48),Z2844⟩,⟨⟨Z739,Z3933,Z739,Z739⟩,Z1491,(R u107 Z2253 107),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3424,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1003,Z4044,Z1003,Z1003⟩,(R u114 Z1722 114),(R u48 Z2437 48)⟩,⟨⟨Z440,Z3644,Z440,Z440⟩,Z1170,(R Z1901 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z622,Z3861,Z622,Z622⟩,(R u91 Z1404 91),(R Z2086 u43 43),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z821 65),Z3952,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1522 96),Z2301,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z3297 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u114 Z886 114),Z3980,(R u114 Z886 114),(R u114 Z886 114)⟩,(R u91 Z1573 91),(R u48 Z2332 48)⟩,⟨⟨(R u7 Z297 7),Z3488,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),Z4087,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u107 Z1780 107),(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨(R u91 Z506 91),Z3712,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 Z1251 121),(R u70 Z1950 70),(R u114 Z2790 114)⟩,⟨⟨(R u70 Z670 70),Z3895,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1431,Z2144,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3328,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z939 91),(R Z4006 u53 53),(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1634 96),Z2361⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3524,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1099 70),Z4121,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1826,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z552 u44 44),Z3763,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1297,(R u71 Z1991 71),(R Z2829 u53 53)⟩,⟨⟨(R u7 Z706 7),Z3915,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,(R u107 Z2201 107),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z187,Z3382,Z187,Z187⟩,⟨Z979,(R Z4027 u53 53),Z979,Z979⟩,(R u65 Z1673 65),(R u48 Z2392 48)⟩,⟨⟨(R u65 Z405 65),Z3595,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1139 71),(R Z4161 u53 53),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1878 u5 5) u53 53),(R u114 Z2687 114)⟩,⟨⟨Z596,Z3827,Z596,Z596⟩,(R (R u91 Z1371 91) u123 123),Z2040,Z2849⟩,⟨⟨(R u96 Z768 96),Z3937,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1508 96),Z2263,Z3198⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3434,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4049,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1730,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z451,Z3652,Z451,Z451⟩,(R Z1189 u32 32),(R u6 Z1915 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z631 u69 69),Z3866,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u96 (R u91 Z1408 91) 96),(R u121 Z2100 121),Z2887⟩,⟨⟨(R u65 Z832 65),Z3958,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1532,Z2306,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z3305 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z3984,Z902,Z902⟩,(R u91 Z1579 91),Z2336⟩,⟨⟨(R u71 Z303 71),Z3501,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1071 6),Z4104,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u107 Z1789 107),Z2607⟩,⟨⟨(R u107 Z513 107),Z3735,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 (R u91 Z1258 91) 121),(R u7 Z1962 7),Z2794⟩,⟨⟨(R u70 Z677 70),Z3899,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1449,Z2154,Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3337,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z953,Z4010,Z953,Z953⟩,(R u96 Z1638 96),Z2372⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3550,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,Z4136,Z1105,Z1105⟩,Z1833,(R u114 Z2675 114)⟩,⟨⟨Z557,Z3787,Z557,Z557⟩,(R Z1318 u122 122),(R u71 Z1999 71),Z2835⟩,⟨⟨(R u71 Z721 71),Z3921,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),(R u107 Z2214 107),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3388,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z986,Z4031,Z986,Z986⟩,Z1693,(R u107 Z2419 107)⟩,⟨⟨Z417,Z3610,Z417,Z417⟩,⟨(R u71 Z1148 71),Z4165,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1883,Z2691⟩,⟨⟨Z607,Z3831,Z607,Z607⟩,Z1375,(R Z2061 u112 112),Z2855⟩,⟨⟨Z792,Z3942,Z792,Z792⟩,Z1512,(R Z2275 u112 112),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3441,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z4057,Z1037,Z1037⟩,Z1741,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z459,Z3658,Z459,Z459⟩,(R u96 Z1198 96),(R u6 Z1923 6),Z2768⟩,⟨⟨(R u6 Z641 6),Z3875,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1412 96),(R u121 Z2107 121),Z2903⟩,⟨⟨Z847,Z3968,Z847,Z847⟩,(R (R Z1555 u27 27) u32 32),Z2313,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3261 u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,Z3973,Z873,Z873⟩,(R u96 (R u91 Z1565 91) 96),(R Z2325 u125 125)⟩,⟨⟨(R u7 Z286 7),Z3458,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1048,Z4062,Z1048,Z1048⟩,(R Z1768 u43 43),(R u114 Z2579 114)⟩,⟨⟨Z469,Z3670,Z469,Z469⟩,Z1216,(R u70 Z1938 70),Z2782⟩,⟨⟨(R u6 Z650 6),Z3880,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,Z2126,Z2910⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3319,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z926 91),Z3993,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1622 96),(R u48 Z2342 48)⟩,⟨⟨(R u71 Z312 71),Z3512,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1079,Z4111,Z1079,Z1079⟩,Z1812,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z538,Z3750,Z538,Z538⟩,Z1286,(R u7 Z1973 7),Z2811⟩,⟨⟨(R u7 Z691 7),Z3904,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1454,(R Z2166 u122 122),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3353,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z968,Z4015,Z968,Z968⟩,(R u1 Z1649 1),(R Z2379 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3569,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z4154,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1847,Z2680⟩,⟨⟨Z575,Z3811,Z575,Z575⟩,(R u91 Z1350 91),Z2011,Z2840⟩,⟨⟨(R u71 Z730 71),(R Z3930 u53 53),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,(R (R u107 Z2222 107) u123 123),Z3166⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3415,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z999,Z4039,Z999,Z999⟩,(R Z1716 u50 50),(R u107 Z2425 107)⟩,⟨⟨Z433,Z3635,Z433,Z433⟩,(R u71 Z1156 71),Z1892,Z2730⟩,⟨⟨Z616,Z3858,Z616,Z616⟩,(R (R Z1400 u27 27) u32 32),(R u57 Z2074 57),Z2862⟩,⟨⟨(R u1 Z808 1),Z3947,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1518 96),Z2297,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3292,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 Z880 114),Z3977,(R u114 Z880 114),(R u114 Z880 114)⟩,(R u96 Z1570 96),Z2329⟩,⟨⟨(R u7 Z294 7),Z3472,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1055 u69 69),Z4084,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1775,(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3707,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,(R u57 Z1235 57),(R u70 Z1946 70),(R u114 Z2786 114)⟩,⟨⟨(R u70 Z664 70),Z3884,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,(R (R Z2141 u44 44) u58 58),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3323,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z933 91),Z4003,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1628 96),Z2348⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3519,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1093 70),(R Z4118 u53 53),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1823 u44 44) u52 52),Z2639⟩,⟨⟨(R Z549 u44 44),Z3760,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1293 u58 58),(R u7 Z1978 7),Z2815⟩,⟨⟨(R u7 Z700 7),Z3908,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1462,(R u107 Z2197 107),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z162,Z3376,Z162,Z162⟩,⟨(R Z975 u52 52),Z4021,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1656 1),(R u48 Z2385 48)⟩,⟨⟨(R u65 Z399 65),Z3589,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),(R Z4158 u53 53),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1851,(R u114 Z2684 114)⟩,⟨⟨Z579,Z3824,Z579,Z579⟩,(R u91 Z1362 91),Z2023,Z2845⟩,⟨⟨(R u48 Z746 48),Z3934,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1499,(R u107 Z2257 107),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3425,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z4045,Z1004,Z1004⟩,Z1724,(R u48 Z2439 48)⟩,⟨⟨Z443,Z3645,Z443,Z443⟩,Z1176,Z1905,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z625,Z3862,Z625,Z625⟩,(R u91 Z1405 91),(R u121 (R u107 Z2093 107) 121),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z824 65),Z3955,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1523 96),Z2302,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z3299 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z889 114),Z3981,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1575,(R u48 Z2333 48)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3489,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1065 6),Z4088,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u107 Z1783 107),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u107 Z507 107),Z3713,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1252 121),(R u70 Z1951 70),(R u114 Z2791 114)⟩,⟨⟨(R u70 Z673 70),Z3896,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1434,Z2145,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3331,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z942 91),Z4007,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1635 96),Z2362⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3531,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),Z4122,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1827,(R Z2645 u123 123)⟩,⟨⟨(R Z553 u44 44),Z3767,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1309,(R u71 Z1993 71),(R Z2832 u53 53)⟩,⟨⟨(R u71 Z714 71),Z3916,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1471,(R u107 Z2203 107),(R Z3103 u123 123)⟩⟩,⟨⟨⟨Z188,Z3384,Z188,Z188⟩,⟨Z981,Z4028,Z981,Z981⟩,(R u65 Z1675 65),Z2396⟩,⟨⟨(R u65 Z408 65),Z3596,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1142 71),Z4162,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1879,(R u114 Z2688 114)⟩,⟨⟨Z599,Z3828,Z599,Z599⟩,(R (R u91 Z1372 91) u123 123),Z2043,Z2850⟩,⟨⟨(R u96 Z771 96),Z3938,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1509 96),Z2264,Z3199⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3436,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1032,Z4051,Z1032,Z1032⟩,(R u114 Z1731 114),(R u48 (R Z2457 u44 44) 48)⟩,⟨⟨Z453,Z3653,Z453,Z453⟩,(R u96 Z1191 96),(R u6 Z1918 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z633,Z3868,Z633,Z633⟩,(R u91 Z1409 91),(R u121 (R u107 Z2102 107) 121),Z2890⟩,⟨⟨(R u65 Z835 65),Z3961,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1534,Z2307,(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z3308 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z3987,Z905,Z905⟩,(R u96 Z1614 96),Z2337⟩,⟨⟨(R u71 Z308 71),Z3503,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1073 6),Z4107,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1795,Z2613⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3737,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,(R u121 Z1260 121),(R u7 Z1965 7),(R u114 Z2796 114)⟩,⟨⟨(R u70 Z679 70),Z3900,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1450,Z2156,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3339,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z959,Z4011,Z959,Z959⟩,(R u96 Z1639 96),Z2374⟩,⟨⟨Z368,Z3563,Z368,Z368⟩,⟨Z1110,Z4137,Z1110,Z1110⟩,Z1836,(R u114 Z2676 114)⟩,⟨⟨Z562,Z3789,Z562,Z562⟩,(R Z1319 u122 122),(R u71 Z2000 71),Z2836⟩,⟨⟨(R u71 Z723 71),Z3922,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1479 u125 125),(R (R u107 Z2217 107) u123 123),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3390,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z988,Z4032,Z988,Z988⟩,Z1694,(R u107 Z2420 107)⟩,⟨⟨Z421,Z3613,Z421,Z421⟩,⟨(R u71 Z1150 71),Z4166,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1884,Z2692⟩,⟨⟨Z609,Z3833,Z609,Z609⟩,Z1389,(R Z2062 u112 112),Z2856⟩,⟨⟨(R u1 Z795 1),Z3943,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,Z2276,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3443,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,(R Z4058 u53 53),Z1039,Z1039⟩,Z1746,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z460,Z3660,Z460,Z460⟩,(R u96 Z1200 96),(R u6 Z1924 6),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨(R u6 Z642 6),Z3876,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1413 96),(R u121 Z2109 121),Z2906⟩,⟨⟨Z856,(R Z3969 u53 53),Z856,Z856⟩,(R u96 (R u91 Z1561 91) 96),Z2315,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3262 u123 123),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u114 Z875 114),Z3974,(R u114 Z875 114),(R u114 Z875 114)⟩,(R u96 (R u91 Z1566 91) 96),(R Z2326 u125 125)⟩,⟨⟨(R u7 Z287 7),Z3469,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),Z4078,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1772 u43 43),(R u114 Z2580 114)⟩,⟨⟨Z472,Z3675,Z472,Z472⟩,(R u57 Z1223 57),(R u70 Z1940 70),Z2783⟩,⟨⟨(R u6 Z651 6),Z3881,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1418 96),(R (R Z2138 u44 44) u58 58),Z2911⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3320,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z3994,Z928,Z928⟩,(R u96 Z1623 96),(R u48 Z2343 48)⟩,⟨⟨(R u71 Z313 71),Z3514,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z4112,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1820 u44 44) u52 52),Z2626⟩,⟨⟨Z539,Z3756,Z539,Z539⟩,Z1290,(R u7 Z1974 7),Z2812⟩,⟨⟨(R u7 Z694 7),Z3905,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1456,(R Z2167 u122 122),Z3095⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3372,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z972,Z4016,Z972,Z972⟩,(R u1 Z1650 1),(R Z2381 u112 112)⟩,⟨⟨(R u1 Z386 1),Z3570,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1122 7),Z4155,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1848,Z2681⟩,⟨⟨Z576,Z3816,Z576,Z576⟩,(R u91 Z1351 91),(R u48 Z2016 48),Z2841⟩,⟨⟨(R u71 Z732 71),Z3931,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,(R u107 Z2251 107),Z3167⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3417,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z4042,Z1000,Z1000⟩,(R Z1718 u50 50),(R u107 Z2427 107)⟩,⟨⟨Z434,Z3641,Z434,Z434⟩,Z1158,Z1895,Z2736⟩,⟨⟨Z618,Z3859,Z618,Z618⟩,(R u96 (R u91 Z1402 91) 96),(R u57 Z2081 57),Z2863⟩,⟨⟨(R u1 Z811 1),Z3948,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1519 96),Z2299,Z3227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u96 Z3294 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z3978,Z882,Z882⟩,(R u91 Z1571 91),(R u48 Z2330 48)⟩,⟨⟨(R u7 Z295 7),Z3477,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1056 u69 69),(R Z4085 u53 53),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u107 Z1777 107),(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨(R u91 Z503 91),Z3708,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u121 (R u91 Z1246 91) 121),(R u70 Z1947 70),Z2787⟩,⟨⟨(R u70 Z667 70),Z3885,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,(R Z2142 u58 58),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3324,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z935 91),Z4004,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1631 96),Z2354⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3521,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z4119,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z550 u44 44),Z3761,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1294 u58 58),Z1979,Z2823⟩,⟨⟨(R u7 Z701 7),Z3911,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1465,(R u107 Z2198 107),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z163,Z3378,Z163,Z163⟩,⟨(R Z976 u52 52),Z4023,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1659 1),(R u48 Z2386 48)⟩,⟨⟨(R u65 Z402 65),Z3591,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1129 7),(R Z4159 u53 53),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1852,(R u114 Z2685 114)⟩,⟨⟨Z580,Z3825,Z580,Z580⟩,(R u91 Z1365 91),(R u48 Z2025 48),Z2846⟩,⟨⟨(R u48 Z752 48),Z3935,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1500,(R u107 Z2258 107),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3427,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1009,Z4046,Z1009,Z1009⟩,(R u114 Z1725 114),(R u48 Z2444 48)⟩,⟨⟨Z448,Z3647,Z448,Z448⟩,(R Z1184 u32 32),(R u6 Z1909 6),(R Z2749 u113 113)⟩,⟨⟨(R Z627 u69 69),Z3863,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 (R u91 Z1406 91) 96),(R u121 Z2096 121),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z826 65),Z3956,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1525,Z2303,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3301,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z3982,Z892,Z892⟩,Z1576,Z2334⟩,⟨⟨(R u71 Z301 71),Z3491,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1067 6),Z4089,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1784,Z2594⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3715,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R u121 (R u91 Z1255 91) 121),Z1952,(R u114 Z2792 114)⟩,⟨⟨(R u70 Z674 70),Z3897,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1440,Z2148,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3333,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z947,Z4008,Z947,Z947⟩,(R u96 Z1636 96),Z2363⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3545,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),Z4134,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1828,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z554,Z3773,Z554,Z554⟩,Z1312,(R u71 Z1994 71),Z2833⟩,⟨⟨(R u71 Z717 71),Z3917,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1476 u125 125),(R u107 Z2209 107),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z189,Z3385,Z189,Z189⟩,⟨Z983,Z4029,Z983,Z983⟩,(R u65 Z1679 65),Z2398⟩,⟨⟨(R u65 Z411 65),Z3602,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1144 71),Z4163,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1880,(R u114 Z2689 114)⟩,⟨⟨(R Z601 u5 5),Z3829,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 Z1373 91) u123 123),Z2049,Z2853⟩,⟨⟨(R u96 Z777 96),Z3939,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1510 96),Z2265,Z3200⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3437,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1034,Z4052,Z1034,Z1034⟩,(R u114 Z1733 114),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z454,Z3654,Z454,Z454⟩,(R u96 Z1194 96),(R u6 Z1920 6),Z2753⟩,⟨⟨(R u6 Z635 6),Z3873,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1410 91),(R u121 (R u107 Z2104 107) 121),Z2896⟩,⟨⟨(R Z840 u113 113),Z3962,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1549,Z2309,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3311 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z3988,Z911,Z911⟩,(R u96 Z1615 96),Z2339⟩,⟨⟨(R u71 Z309 71),Z3508,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1074 6),(R Z4108 u53 53),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1799,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3742,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R u121 Z1261 121),(R u7 Z1967 7),(R u114 Z2797 114)⟩,⟨⟨Z682,Z3901,Z682,Z682⟩,Z1451,Z2158,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3341,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z962,Z4012,Z962,Z962⟩,Z1640,(R Z2376 u112 112)⟩,⟨⟨(R u1 Z370 1),Z3564,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1113 7),Z4138,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1837,(R u114 Z2677 114)⟩,⟨⟨Z566,Z3791,Z566,Z566⟩,(R Z1320 u122 122),(R u71 Z2002 71),Z2837⟩,⟨⟨(R u71 Z726 71),Z3927,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1480 u125 125),(R (R u107 Z2219 107) u123 123),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3408,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z990,Z4034,Z990,Z990⟩,Z1695,(R u107 Z2421 107)⟩,⟨⟨Z424,Z3620,Z424,Z424⟩,⟨(R u71 Z1152 71),Z4167,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1886,Z2693⟩,⟨⟨Z610,Z3835,Z610,Z610⟩,Z1390,Z2064,Z2857⟩,⟨⟨(R u1 Z798 1),Z3944,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1514,Z2283,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3445,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4059,Z1041,Z1041⟩,Z1747,(R u57 Z2502 57)⟩,⟨⟨Z463,Z3661,Z463,Z463⟩,(R u96 Z1204 96),(R u6 Z1925 6),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨(R u6 Z644 6),Z3877,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1414 96),Z2117,Z2907⟩,⟨⟨(R Z868 u50 50),(R Z3970 u53 53),(R Z868 u50 50),(R Z868 u50 50)⟩,(R u96 Z1562 96),Z2320,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
