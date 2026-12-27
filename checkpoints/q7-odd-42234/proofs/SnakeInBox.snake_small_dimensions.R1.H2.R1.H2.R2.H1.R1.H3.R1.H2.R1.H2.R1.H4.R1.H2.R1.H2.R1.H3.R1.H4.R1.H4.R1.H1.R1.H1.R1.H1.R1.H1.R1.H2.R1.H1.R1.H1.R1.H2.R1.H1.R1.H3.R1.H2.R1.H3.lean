import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2472306 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139104060407996) (lf 286725) (lf 286725)) (node (lf 3557105701) (lf 1736839) (lf 3557105701) (lf 3557105701)) (lf 68723839311925) (lf 122610245001371)) (node (node (lf 385055) (lf 3277083) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 12080185396) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728441) (lf 811075)) (node (node (lf 10671546515) (lf 3195211) (lf 10671546515) (lf 10671546515)) (lf 91882494649641645356941328) (lf 58829979623499) (lf 1941613)) (node (node (lf 10805813397) (lf 3449251) (lf 10805813397) (lf 10805813397)) (lf 66524816023605) (lf 8781650092566125297862) (lf 132507192107217))) (node (node (node (lf 1597603) (lf 141303956250817) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 11275477032) (lf 96218610196643) (lf 96218610196643)) (lf 106115557138605) (lf 121510733455565)) (node (node (lf 663569) (lf 3162411) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 138550948364346) (lf 4094009381) (lf 4094009381)) (lf 6644359235) (lf 195720318304292)) (node (node (lf 119307817394327) (lf 3539287) (lf 119307817394327) (lf 119307817394327)) (lf 3557187603) (lf 129207314768067) (lf 8389500973)) (node (node (lf 6375858207) (lf 1089543) (lf 6375858207) (lf 6375858207)) (lf 16711688377) (lf 6107586579) (lf 9445818464107209818288))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 31339370061861) (lf 15704662122) (lf 31339370061861) (lf 31339370061861)) (lf 4362592287) (lf 6376087583)) (node (node (lf 12013707411) (lf 3522869) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 14631469146) (lf 3288719403) (lf 3288719403)) (lf 5167980613) (lf 9076843046387410583718)) (node (node (lf 50031738740763) (lf 3539301) (lf 50031738740763) (lf 50031738740763)) (lf 33538661720085) (lf 13758980293) (lf 7584211051)) (node (node (lf 10625612834976808796176) (lf 589829) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 34638710399019) (lf 990909030104334484) (lf 2023655))) (node (node (node (lf 9887797121271134814212) (lf 3490067) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6789194545579406164104) (lf 131951596797976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738221944865) (lf 17248788697)) (node (node (lf 117108257235091) (lf 3473729) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 136355146301546) (lf 16040452267) (lf 16040452267)) (lf 127007486173379) (lf 13355938164705535475786)) (node (node (lf 1286173) (lf 3375473) (lf 1286173) (lf 1286173)) (lf 12416606375) (lf 6375989323) (lf 131407411994831)) (node (node (lf 3422904355) (lf 1187847) (lf 3422904355) (lf 3422904355)) (lf 855787295844221082) (lf 1794139) (lf 1121531562716496056)))) (node (node (node (node (lf 286739) (lf 901182) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 15436144742) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810909) (lf 990912328639266970)) (node (node (lf 1695889) (lf 3277089) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 128654940913716) (lf 129205167022243) (lf 129205167022243)) (lf 141300197695665) (lf 6913024035)) (node (node (lf 13745439023113) (lf 3391821) (lf 13745439023113) (lf 13745439023113)) (lf 132503030849705) (lf 12175328513094859710530) (lf 62129722712109)) (node (node (lf 14832345237) (lf 3187075) (lf 14832345237) (lf 14832345237)) (lf 35737953443865) (lf 12396576851988690042896) (lf 132507192074417))) (node (node (node (lf 172037) (lf 3162371) (lf 172037) (lf 172037)) (node (lf 127005338443943) (lf 12483436602) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472861) (lf 139103053766813)) (node (node (lf 1712273) (lf 3309867) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 126456722931776) (lf 11879686315) (lf 11879686315)) (lf 14161584323) (lf 1892455)) (node (node (lf 119309428072601) (lf 3490139) (lf 119309428072601) (lf 119309428072601)) (lf 1482931) (lf 1679437) (lf 132507057873069)) (node (node (lf 14966595743) (lf 1089553) (lf 14966595743) (lf 14966595743)) (lf 106115288703145) (lf 14698569923) (lf 811059))) (node (node (node (lf 1122313) (lf 3178765) (lf 1122313) (lf 1122313)) (node (lf 10920688686960707141640) (lf 16644186232) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12953575611) (lf 778271)) (node (node (lf 12013756563) (lf 3391803) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 16644735096) (lf 3154468903) (lf 3154468903)) (lf 116561454579844) (lf 132506789404841)) (node (node (lf 102815008792731) (lf 3457383) (lf 102815008792731) (lf 102815008792731)) (lf 11363464594523139899412) (lf 14832771277) (lf 7449960551)) (node (node (lf 10805829785) (lf 14630469637) (lf 10805829785) (lf 10805829785)) (lf 11584834534455804051498) (lf 5570617367) (lf 25233924152))) (node (node (node (lf 1286277) (lf 3277077) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123400) (lf 102265856147496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779502624) (lf 17248755921)) (node (node (lf 117110136316053) (lf 3457347) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715651750) (lf 138555109113976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120453701) (lf 13355938164155175485482)) (node (node (lf 6241361947) (lf 3482023) (lf 6241361947) (lf 6241361947)) (lf 12416508055) (lf 7449862223) (lf 1076488969238724782)) (node (node (lf 15235063971) (lf 10201653272) (lf 15235063971) (lf 15235063971)) (lf 1548349) (lf 52232909905995) (lf 208915598770268)))) (node (node (node (node (lf 1204357) (lf 7382745150) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 16107233392) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115557187757) (lf 68725718605853)) (node (node (lf 1433759) (lf 3227943) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 105565599039546) (lf 1417261) (lf 1417261)) (lf 9445602264933595480224) (lf 15504007331)) (node (node (lf 10330320810210796666888) (lf 3178833) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 132504104607917) (lf 120410416455883) (lf 68726792478797)) (node (node (lf 2214846491) (lf 3416479) (lf 2214846491) (lf 2214846491)) (lf 11511056563710483300376) (lf 16174948559) (lf 141303419347121))) (node (node (node (lf 1220741) (lf 3227907) (lf 1220741) (lf 1220741)) (node (lf 15503515811) (lf 1187912) (lf 15503515811) (lf 15503515811)) (lf 9298023808194401697964) (lf 16980353229)) (node (node (lf 3422724115) (lf 3244337) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 138551351017536) (lf 11879686309) (lf 11879686309)) (lf 15235342531) (lf 1612349146650951718)) (node (node (lf 7969822186296669536392) (lf 3277149) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1532083) (lf 5436448837) (lf 139104396091565)) (node (node (lf 12819095703) (lf 11274616837) (lf 12819095703) (lf 12819095703)) (lf 136901614280873) (lf 117112149942421) (lf 2023635))) (node (node (node (lf 756683911430455428) (lf 3293453) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318121824421) (lf 98966247473176) (lf 97318121824421) (lf 97318121824421)) (lf 12953575583) (lf 17248805085)) (node (node (lf 15944596496403) (lf 3277117) (lf 15944596496403) (lf 15944596496403)) (node (lf 7449468967) (lf 131956025983066) (lf 7449468967) (lf 7449468967)) (lf 4899528771) (lf 131957033582760)) (node (node (lf 120409073885339) (lf 3391851) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447589) (lf 15906611405) (lf 7449927759)) (node (node (lf 12953329817) (lf 15704342533) (lf 12953329817) (lf 12953329817)) (lf 11584834533905444192282) (lf 188021991850006) (lf 136905775456473))) (node (node (node (lf 1679517) (lf 3408153) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 119858042454056) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421873) (lf 999920078052524192)) (node (node (lf 7822230220957683957892) (lf 3227975) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62126769446959) (lf 1477224663142154308) (lf 130307900334251)) (node (node (lf 4093878293) (lf 3424627) (lf 4093878293) (lf 4093878293)) (lf 1107989974287270054) (lf 14966989007) (lf 1657386792662171728)) (node (node (lf 15235113123) (lf 12080701492) (lf 15235113123) (lf 15235113123)) (lf 68723839311931) (lf 12765561280206010400794) (lf 141304224653533)))) (node (node (node (node (lf 1335431) (lf 17249050865) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 16912539772) (lf 56628003282983) (lf 56628003282983)) (lf 103916399665309) (lf 14832853205)) (node (node (lf 1187857) (lf 3424553) (lf 1187857) (lf 1187857)) (node (lf 7315234859) (lf 126456320278586) (lf 7315234859) (lf 7315234859)) (lf 4765294659) (lf 7315677221)) (node (node (lf 10330428900450345582600) (lf 3408215) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 8855301943827497320592) (lf 129207314784459) (lf 7584194605)) (node (node (lf 4228112411) (lf 3539325) (lf 4228112411) (lf 4228112411)) (lf 12416622745) (lf 745555) (lf 132506789224625))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 14630920282) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808193998979228) (lf 9298154428528259072156)) (node (node (lf 5570256915) (lf 3391797) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 15704342600) (lf 15906218149) (lf 15906218149)) (lf 1613893) (lf 135805726941383)) (node (node (lf 32437673631771) (lf 3391845) (lf 32437673631771) (lf 32437673631771)) (lf 12550824083) (lf 7315497029) (lf 1135037413930401964)) (node (node (lf 1318945) (lf 12482723845) (lf 1318945) (lf 1318945)) (lf 136902151184537) (lf 990910679573217476) (lf 1728691))) (node (node (node (lf 237573) (lf 3244303) (lf 237573) (lf 237573)) (node (lf 128104447402121) (lf 14228324376) (lf 128104447402121) (lf 128104447402121)) (lf 1581121) (lf 17248805073)) (node (node (lf 10182728842672787832836) (lf 3309887) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819243183) (lf 131956831289446) (lf 12819243183) (lf 12819243183)) (lf 6912811079) (lf 61030211084387)) (node (node (lf 120409073868947) (lf 3342701) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571348) (lf 5436465223) (lf 132507192090831)) (node (node (lf 2885984291) (lf 16643981317) (lf 2885984291) (lf 2885984291)) (lf 103916399583387) (lf 14564368537) (lf 136904835801273))) (node (node (node (lf 385041) (lf 3522841) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 136350717116456) (lf 102816082665643) (lf 102816082665643)) (lf 106115691323553) (lf 1153042465383121056)) (node (node (lf 2080579607) (lf 3457353) (lf 2080579607) (lf 2080579607)) (lf 62126769446953) (lf 1477224663142154248) (lf 1071986469458690218)) (node (node (lf 10805813403) (lf 3252619) (lf 10805813403) (lf 10805813403)) (lf 1107989973884518550) (lf 16040714443) (lf 1657386792661942320)) (node (node (lf 2751766563) (lf 12886007872) (lf 2751766563) (lf 2751766563)) (lf 68723570860077) (lf 121510733439131) (lf 140754468831452))))) (node (node (node (node (node (lf 548869) (lf 1153060608667254972) (lf 548869) (lf 548869)) (node (lf 3557138469) (lf 14630469639) (lf 3557138469) (lf 3557138469)) (lf 68723839311917) (lf 999920078253867210)) (node (node (lf 9961593105864873607174) (lf 3490077) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 14228553780) (lf 102816082649251) (lf 102816082649251)) (lf 106115557105825) (lf 811043)) (node (node (lf 711652314142883974) (lf 3244363) (lf 711652314142883974) (lf 711652314142883974)) (lf 106114751783085) (lf 58829979639883) (lf 7584194667)) (node (node (lf 12684894365) (lf 3473785) (lf 12684894365) (lf 12684894365)) (lf 31339638497305) (lf 1712209) (lf 132507192107185))) (node (node (node (lf 873787397950718084) (lf 17249018049) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11342766243) (lf 12080021521) (lf 11342766243) (lf 11342766243)) (lf 106115557138589) (lf 139103053766869)) (node (node (lf 1187977) (lf 3195179) (lf 1187977) (lf 1187977)) (node (lf 7315234853) (lf 12885491776) (lf 7315234853) (lf 7315234853)) (lf 97322144410151951708749891) (lf 195719646969892)) (node (node (lf 119309428007063) (lf 3359067) (lf 119309428007063) (lf 119309428007063)) (lf 3959840803) (lf 981897982156300482) (lf 110016824881924623630434348)) (node (node (lf 10805829787) (lf 1106053) (lf 10805829787) (lf 10805829787)) (lf 12416524441) (lf 14698586323) (lf 9445818464106941382832))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 16107044881) (lf 26940786647049) (lf 26940786647049)) (lf 4228341807) (lf 6376087631)) (node (node (lf 14161191059) (lf 3178809) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 15436775526) (lf 3288719399) (lf 3288719399)) (lf 11953832472922519257092) (lf 9076870068535266164902)) (node (node (lf 50031738707987) (lf 3359079) (lf 50031738707987) (lf 50031738707987)) (lf 11363464596172608782372) (lf 14832738507) (lf 7584211047)) (node (node (lf 88521357631641) (lf 1089608) (lf 88521357631641) (lf 88521357631641)) (lf 34638710399003) (lf 990910679573102740) (lf 2039929))) (node (node (node (lf 1286289) (lf 3178773) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123428) (lf 136349643374616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 96716463925156082222497824) (lf 14832836769)) (node (node (lf 117110136283283) (lf 3522881) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226791) (lf 138554169589866) (lf 12819226791) (lf 12819226791)) (lf 113263053914246) (lf 13355938164705535475754)) (node (node (lf 2214830107) (lf 3408241) (lf 2214830107) (lf 2214830107)) (lf 12819308711) (lf 7449731147) (lf 131407411994799)) (node (node (lf 11208532131) (lf 1105937) (lf 11208532131) (lf 11208532131)) (lf 855787295844155546) (lf 52233044189259) (lf 1153058409375531192)))) (node (node (node (node (lf 548883) (lf 770110) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 15704342535) (lf 99517413499043) (lf 99517413499043)) (lf 95507501207548606221221916) (lf 999919527894007962)) (node (node (lf 1302663) (lf 3178789) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 131953475846196) (lf 837765199746654370) (lf 837765199746654370)) (lf 7121298999747529801888) (lf 7181459523)) (node (node (lf 18143619768329) (lf 3440973) (lf 18143619768329) (lf 18143619768329)) (lf 132504104607919) (lf 12175328519692063703115) (lf 8389501035)) (node (node (lf 14832607389) (lf 3219847) (lf 14832607389) (lf 14832607389)) (lf 66524816023593) (lf 12396716465226540220432) (lf 141303419347177))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 15503532199) (lf 12885426193) (lf 15503532199) (lf 15503532199)) (lf 139100905971885) (lf 14832804045)) (node (node (lf 1204243) (lf 3457325) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 128655746220096) (lf 11611234469) (lf 11611234469)) (lf 15235326147) (lf 1612349146651181126)) (node (node (lf 6789122479188201341064) (lf 3178845) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550840499) (lf 5167996997) (lf 139104127639757)) (node (node (lf 10671579287) (lf 1187973) (lf 10671579287) (lf 10671579287)) (lf 106115288703129) (lf 14698569875) (lf 679987))) (node (node (node (lf 40134926082057) (lf 3195149) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724715757726105608) (lf 16912449553) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691405487) (lf 14967070927)) (node (node (lf 14161240211) (lf 3440955) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 16913170556) (lf 4228243499) (lf 4228243499)) (lf 954875284410613892) (lf 136904835915945)) (node (node (lf 120407194837147) (lf 3506535) (lf 120407194837147) (lf 120407194837147)) (lf 11363464596172608667668) (lf 15906513101) (lf 61030076833839)) (node (node (lf 12953329823) (lf 14630821978) (lf 12953329823) (lf 12953329823)) (lf 11584834534455804051482) (lf 6375923735) (lf 25233924152))) (node (node (node (lf 1417349) (lf 3211543) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034107016) (lf 105564391079976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238511067168) (lf 14564335777)) (node (node (lf 117110136348821) (lf 3195205) (lf 117110136348821) (lf 117110136348821)) (lf 1450033) (lf 40136939708425) (lf 131407546245323)) (node (node (lf 2214830101) (lf 3539313) (lf 2214830101) (lf 2214830101)) (lf 12819259543) (lf 100949364644900102929465414) (lf 1974385)) (node (node (lf 11476983971) (lf 11274616839) (lf 11476983971) (lf 11476983971)) (lf 35738222026805) (lf 52232909905947) (lf 208915598770236)))) (node (node (node (node (lf 1335429) (lf 141304224751857) (lf 1335429) (lf 1335429)) (node (lf 810742502202318980) (lf 16643981319) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115557187741) (lf 1567303803656044572)) (node (node (lf 1695903) (lf 3309863) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 12482838586) (lf 3288703019) (lf 3288703019)) (lf 9445602264933327044768) (lf 15772442819)) (node (node (lf 10330428900450345598996) (lf 3211601) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 132504104607913) (lf 129206509478091) (lf 68726792478765)) (node (node (lf 2214846487) (lf 3441021) (lf 2214846487) (lf 2214846487)) (lf 11511308769138242289688) (lf 16174948557) (lf 132507057660081))) (node (node (node (lf 1351813) (lf 3260675) (lf 1351813) (lf 1351813)) (node (lf 15503581351) (lf 1736721) (lf 15503581351) (lf 15503581351)) (lf 9298023808194401697948) (lf 16980353181)) (node (node (lf 5570207763) (lf 3309873) (lf 5570207763) (lf 5570207763)) (node (lf 12685025453) (lf 1736776) (lf 12685025453) (lf 12685025453)) (lf 14161633475) (lf 128108608643239)) (node (node (lf 7969822190145161576584) (lf 3318163) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1466531) (lf 6241787981) (lf 1135039063399416012)) (node (node (lf 14966579351) (lf 11275378728) (lf 14966579351) (lf 14966579351)) (lf 136901614280857) (lf 121510599237781) (lf 2023603))) (node (node (node (lf 237585) (lf 3326221) (lf 237585) (lf 237585)) (node (lf 128104447402149) (lf 102264782405656) (lf 128104447402149) (lf 128104447402149)) (lf 12819325103) (lf 14967054545)) (node (node (lf 29138736029715) (lf 3309885) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 136354072559706) (lf 7449600047) (lf 7449600047)) (lf 56629748359235) (lf 136355080093864)) (node (node (lf 102815008776339) (lf 3441003) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447573) (lf 8707854109071898132676) (lf 7449927727)) (node (node (lf 7084274890716363292816) (lf 15704563818) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105016045559979) (lf 188022797156374) (lf 141303956185305))) (node (node (node (lf 1679533) (lf 3424537) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 126455112319016) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421857) (lf 1153043565163249824)) (node (node (lf 7822230220957885309060) (lf 3375433) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35737416605737) (lf 12101424440460528091144) (lf 130307900137643)) (node (node (lf 6241361941) (lf 3473779) (lf 6241361941) (lf 6241361941)) (lf 1107989974287270038) (lf 16040730831) (lf 1657386792662171696)) (node (node (lf 8338730055520019054755) (lf 12482723847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064504365) (lf 12765570287405265141786) (lf 141304224653501)))) (node (node (node (node (lf 1597575) (lf 141304224686273) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 10200743953) (lf 56628003266595) (lf 56628003266595)) (lf 139100906021045) (lf 14832853197)) (node (node (lf 139273) (lf 3457321) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 128655343566906) (lf 3288703013) (lf 3288703013)) (lf 5033730115) (lf 6644342821)) (node (node (lf 88520954929301) (lf 3424599) (lf 88520954929301) (lf 88520954929301)) (lf 1466419) (lf 120410416439491) (lf 68727060930637)) (node (node (lf 6375596059) (lf 3383707) (lf 6375596059) (lf 6375596059)) (lf 16711622837) (lf 680003) (lf 9445818464107210014928))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 31339370061863) (lf 15435874321) (lf 31339370061863) (lf 31339370061863)) (lf 1564735) (lf 1826911)) (node (node (lf 82814444134824463330082835) (lf 3424565) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906349229) (lf 16107044936) (lf 15906349229) (lf 15906349229)) (lf 42336097181763) (lf 9076870068535266394310)) (node (node (lf 32437539397651) (lf 3424613) (lf 32437539397651) (lf 32437539397651)) (lf 1482805) (lf 7315628109) (lf 1135039063399170220)) (node (node (lf 35736342749209) (lf 12483338298) (lf 35736342749209) (lf 35736342749209)) (lf 136901614182553) (lf 8117540287063797563540) (lf 135255098540210))) (node (node (node (lf 368669) (lf 3260687) (lf 368669) (lf 368669)) (node (lf 128104984289445) (lf 119856968712216) (lf 128104984289445) (lf 128104984289445)) (lf 35738356260913) (lf 14966988961)) (node (node (lf 10182836931262867980292) (lf 3350935) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (lf 6912794691) (lf 61030211084331)) (node (node (lf 837756402579759250) (lf 3285391) (lf 837756402579759250) (lf 837756402579759250)) (lf 828761849185206420) (lf 6376005711) (lf 132507192090799)) (node (node (lf 2886000675) (lf 16644087928) (lf 2886000675) (lf 2886000675)) (lf 105015911211163) (lf 136903762026649) (lf 1153058410315186392))) (node (node (node (lf 647185) (lf 3162395) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 138549740404776) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744817) (lf 1859683)) (node (node (lf 10256524826167014998022) (lf 3490121) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 91880723694654925561987088) (lf 1477224663142137864) (lf 1071986469458493610)) (node (node (lf 10537361557) (lf 3375481) (lf 10537361557) (lf 10537361557)) (lf 1515577) (lf 14966972615) (lf 1657386792527724592)) (node (node (lf 3557072931) (lf 589831) (lf 3557072931) (lf 3557072931)) (lf 68723570860061) (lf 121510733373595) (lf 140754468831420))))) (node (node (node (node (node (lf 155655) (lf 7449862207) (lf 155655) (lf 155655)) (node (lf 88253503491431971867082756) (lf 14630838362) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723839311901) (lf 999920078253867162)) (node (node (lf 1302673) (lf 3178785) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 119858847760436) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728417) (lf 7181492323)) (node (node (lf 1253401) (lf 3293515) (lf 1253401) (lf 1253401)) (lf 132503030849709) (lf 58829979607107) (lf 68727060930667)) (node (node (lf 14832378013) (lf 3506553) (lf 14832378013) (lf 14832378013)) (lf 66524279119913) (lf 62127843434569) (lf 141303419363561))) (node (node (node (lf 1089541) (lf 17248952513) (lf 1089541) (lf 1089541)) (node (lf 127004935774371) (lf 12080783412) (lf 127004935774371) (lf 127004935774371)) (lf 139101174472885) (lf 121510733455517)) (node (node (lf 1319057) (lf 3244331) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 14228652096) (lf 7315365933) (lf 7315365933)) (lf 13356277955) (lf 1603340847549022244)) (node (node (lf 101715631349909) (lf 3391835) (lf 101715631349909) (lf 101715631349909)) (lf 3959840787) (lf 1053955576194228418) (lf 139104396091627)) (node (node (lf 10805829783) (lf 139269) (lf 10805829783) (lf 10805829783)) (lf 16711622825) (lf 14295916739) (lf 9445818463007429755056))) (node (node (node (lf 1368199) (lf 3178761) (lf 1368199) (lf 1368199)) (node (lf 89462576903014139050622984) (lf 16107315312) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4228341791) (lf 6376087583)) (node (node (lf 10403111059) (lf 3277113) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 15705210986) (lf 4228259887) (lf 4228259887)) (lf 117111747289283) (lf 9076870067985174806694)) (node (node (lf 10404224882845128286226) (lf 3408231) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464596172608782356) (lf 15906480331) (lf 7584211023)) (node (node (lf 10805829789) (lf 1736709) (lf 10805829789) (lf 10805829789)) (lf 34638576115755) (lf 6376022087) (lf 3080313))) (node (node (node (lf 1417361) (lf 3195157) (lf 1417361) (lf 1417361)) (node (lf 8560081976655523119240) (lf 138548666662936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238779568176) (lf 14832771233)) (node (node (lf 99516339658901) (lf 3547567) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 136355548954736) (lf 16040452263) (lf 16040452263)) (lf 126457193447558) (lf 13355938164705535279146)) (node (node (lf 1946378261) (lf 3441009) (lf 1946378261) (lf 1946378261)) (lf 12819308695) (lf 6375989319) (lf 1080995317913600174)) (node (node (lf 11476967587) (lf 1187975) (lf 11476967587) (lf 11476967587)) (lf 846779546229620890) (lf 52233044189211) (lf 2072701)))) (node (node (node (node (lf 548899) (lf 7382745150) (lf 548899) (lf 548899)) (node (lf 99517413531813) (lf 15704580202) (lf 99517413531813) (lf 99517413531813)) (lf 95509714830349899919622172) (lf 1810525)) (node (node (lf 1433735) (lf 3195173) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 136351522422836) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545776) (lf 15772475619)) (node (node (lf 31337759301641) (lf 3457357) (lf 31337759301641) (lf 31337759301641)) (lf 106114751766697) (lf 12175328519692063694914) (lf 7315742797)) (node (node (lf 8117414157133615939732) (lf 3375485) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023577) (lf 14027448525) (lf 132507057856721))) (node (node (node (lf 565253) (lf 3195139) (lf 565253) (lf 565253)) (node (lf 11745419427) (lf 12886089792) (lf 11745419427) (lf 11745419427)) (lf 139100905971869) (lf 16980353237)) (node (node (lf 1543675923) (lf 3178801) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 131954281152576) (lf 12684992683) (lf 12684992683)) (lf 13624729795) (lf 1612349146651181094)) (node (node (lf 7969714099905612644488) (lf 3195229) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148170915) (lf 6241755211) (lf 139104127639725)) (node (node (lf 12819095707) (lf 10200743941) (lf 12819095707) (lf 12819095707)) (lf 136902151184565) (lf 981901281160872082) (lf 203416228479026))) (node (node (node (lf 79790579942186610048679940) (lf 3244301) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724719606218145800) (lf 16912621692) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691405471) (lf 14967070879)) (node (node (lf 7748434236364146507923) (lf 3522875) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 126458467762266) (lf 7449468971) (lf 7449468971)) (lf 116561924366468) (lf 136905372803241)) (node (node (lf 102814874558611) (lf 3539303) (lf 102814874558611) (lf 102814874558611)) (lf 103915996995733) (lf 14832738501) (lf 7449960527)) (node (node (lf 10805813401) (lf 15435874309) (lf 10805813401) (lf 10805813401)) (lf 11584834534455803985946) (lf 188022797254726) (lf 25233924152))) (node (node (node (lf 1679493) (lf 3227927) (lf 1679493) (lf 1679493)) (node (lf 1400875) (lf 11274879016) (lf 1400875) (lf 1400875)) (lf 11806208974138999439392) (lf 17248755873)) (node (node (lf 6641530511650192507012) (lf 3227973) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737416622121) (lf 44535120453641) (lf 131407546245291)) (node (node (lf 4093911069) (lf 3359091) (lf 4093911069) (lf 4093911069)) (lf 12819161239) (lf 14027448523) (lf 62129856946225)) (node (node (lf 12013854883) (lf 11275395112) (lf 12013854883) (lf 12013854883)) (lf 35738222026797) (lf 12765570287955625001034) (lf 208915598639164)))) (node (node (node (node (lf 1597573) (lf 17249050873) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 16644104312) (lf 1368103) (lf 1368103)) (lf 139101174472891) (lf 1567320846287716380)) (node (node (lf 1695919) (lf 3375401) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 14228602938) (lf 3020251173) (lf 3020251173)) (lf 9445602263833815416992) (lf 15772442787)) (node (node (lf 10330428896601853558792) (lf 3342673) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 7084346957107568115856) (lf 120410282221763) (lf 8389533805)) (node (node (lf 4228128799) (lf 3473789) (lf 4228128799) (lf 4228128799)) (lf 12953526453) (lf 1080978823360118928) (lf 141303419314385))) (node (node (node (lf 1613957) (lf 3293443) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 1736849) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298023808194401632412) (lf 139103053717709)) (node (node (lf 3422740499) (lf 3195187) (lf 3422740499) (lf 3422740499)) (node (lf 15906250925) (lf 14630469704) (lf 15906250925) (lf 15906250925)) (lf 15235375299) (lf 131407277777095)) (node (node (lf 7969822190145161560200) (lf 3514795) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1466515) (lf 7315529805) (lf 1135039063399415980)) (node (node (lf 14966841503) (lf 12080021509) (lf 14966841503) (lf 14966841503)) (lf 106115288604825) (lf 119311307415701) (lf 1859795))) (node (node (node (lf 368657) (lf 3162383) (lf 368657) (lf 368657)) (node (lf 128104984289447) (lf 105563317338136) (lf 128104984289447) (lf 128104984289447)) (lf 12819325087) (lf 17248805081)) (node (node (lf 29139004465171) (lf 3244351) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702699) (lf 138553095848026) (lf 11879702699) (lf 11879702699)) (lf 5302198343) (lf 136355549880488)) (node (node (lf 120407194820755) (lf 3457387) (lf 120407194820755) (lf 120407194820755)) (lf 103915996881045) (lf 1695823) (lf 110620845065368920025317422)) (node (node (lf 1335331) (lf 16107044869) (lf 1335331) (lf 1335331)) (lf 103916399648939) (lf 1540282755110715414) (lf 141303956185273))) (node (node (node (lf 918828892453732484) (lf 3473689) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994520702001000833058) (lf 128654135607336) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744829) (lf 1153043565163184288)) (node (node (lf 1237015) (lf 3408201) (lf 1237015) (lf 1237015)) (lf 62125695672361) (lf 12101424440460528091144) (lf 129207851638955)) (node (node (lf 6241624093) (lf 3506547) (lf 6241624093) (lf 6241624093)) (lf 1107986675349635222) (lf 13893198023) (lf 13577312605488510795824)) (node (node (lf 1351717) (lf 12483354682) (lf 1351717) (lf 1351717)) (lf 33539064504349) (lf 122610379350219) (lf 141304224522429)))) (node (node (node (node (lf 1335443) (lf 17249050817) (lf 1335443) (lf 1335443)) (node (lf 10846892702916925472774) (lf 10201735192) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 139100906021037) (lf 16980353243)) (node (node (lf 270353) (lf 3506473) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 131953878499386) (lf 4094042157) (lf 4094042157)) (lf 5570601027) (lf 7315431461)) (node (node (lf 101715094462613) (lf 3473751) (lf 101715094462613) (lf 101715094462613)) (lf 3959857203) (lf 129206509461699) (lf 68727060930605)) (node (node (lf 4228112407) (lf 57349) (lf 4228112407) (lf 4228112407)) (lf 12953526441) (lf 679955) (lf 9445818464107210014896))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 15436226662) (lf 26940786663433) (lf 26940786663433)) (lf 4362592315) (lf 6376087631)) (node (node (lf 10134659219) (lf 3473717) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 16643981384) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 4899512387) (lf 9076870068535266394278)) (node (node (lf 50029725442067) (lf 3457381) (lf 50029725442067) (lf 50029725442067)) (lf 33538661834789) (lf 100344827939109294114947140) (lf 1957999)) (node (node (lf 35736342732825) (lf 12885426181) (lf 35736342732825) (lf 35736342732825)) (lf 9150449853405299277976) (lf 990910679573217428) (lf 16712130791))) (node (node (node (lf 630813) (lf 3293455) (lf 630813) (lf 630813)) (node (lf 128105521160357) (lf 126454038577176) (lf 128105521160357) (lf 128105521160357)) (lf 35738356260897) (lf 17248805025)) (node (node (lf 86321931657363) (lf 3408193) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 138553901154406) (lf 11745452199) (lf 11745452199)) (lf 6912860231) (lf 61030076801099)) (node (node (lf 981871590655615122) (lf 3309935) (lf 981871590655615122) (lf 981871590655615122)) (lf 846776247694688404) (lf 7449747535) (lf 132507192058063)) (node (node (lf 3422871587) (lf 16912449541) (lf 3422871587) (lf 3422871587)) (lf 102816351084699) (lf 16711884953) (lf 1153058410315186360))) (node (node (node (lf 253959) (lf 3195163) (lf 253959) (lf 253959)) (node (lf 102815948431523) (lf 102266661453876) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171377) (lf 843875)) (node (node (lf 10268893331) (lf 3539273) (lf 10268893331) (lf 10268893331)) (lf 91882494582086001678942224) (lf 1663051) (lf 1062978719843958954)) (node (node (lf 12684861595) (lf 3408249) (lf 12684861595) (lf 12684861595)) (lf 35737953542185) (lf 16040714439) (lf 132507192107241)) (node (node (lf 29140078370853) (lf 1105992) (lf 29140078370853) (lf 29140078370853)) (lf 35738221977645) (lf 122610245066955) (lf 140754468700348))))) (node (node (node (node (node (lf 286727) (lf 901214) (lf 286727) (lf 286727)) (node (lf 95119098552483) (lf 15435874311) (lf 95119098552483) (lf 95119098552483)) (lf 68723570810925) (lf 999920078253801626)) (node (node (lf 1433745) (lf 3211553) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 126455917625396) (lf 129205167055019) (lf 129205167055019)) (lf 106115288670369) (lf 6913024067)) (node (node (lf 18143619768341) (lf 3342667) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783081) (lf 12175256455500821782594) (lf 62129722712141)) (node (node (lf 12684861589) (lf 3539321) (lf 12684861589) (lf 12684861589)) (lf 66524279119897) (lf 62127843418185) (lf 132507192074449))) (node (node (node (lf 73733) (lf 1157563659344281792) (lf 73733) (lf 73733)) (node (lf 11745435815) (lf 12482723857) (lf 11745435815) (lf 11745435815)) (lf 139101174472877) (lf 139103053766861)) (node (node (lf 1450129) (lf 3260715) (lf 1450129) (lf 1450129)) (node (lf 90673421238059478307651620) (lf 119859653066816) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13624713411) (lf 195720318058532)) (node (node (lf 119309428007061) (lf 3440987) (lf 119309428007061) (lf 119309428007061)) (lf 11289668610479358230546) (lf 1053962173398212802) (lf 132507057873101)) (node (node (lf 12819112095) (lf 1187845) (lf 12819112095) (lf 12819112095)) (lf 16711622809) (lf 14295916691) (lf 811091))) (node (node (node (lf 1630343) (lf 3227913) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218145828) (lf 16643981329) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 11732417495893935505438) (lf 778319)) (node (node (lf 14161207443) (lf 3359035) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 16107864176) (lf 7449485359) (lf 7449485359)) (lf 112163408068740) (lf 136905372803303)) (node (node (lf 10404368998033204142098) (lf 3424615) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363446580124630417428) (lf 14027432133) (lf 7584210991)) (node (node (lf 106113677910169) (lf 1736837) (lf 106113677910169) (lf 106113677910169)) (lf 34638576115739) (lf 6376022039) (lf 25233924152))) (node (node (node (lf 1679505) (lf 3227925) (lf 1679505) (lf 1679505)) (node (lf 8560118005452542083208) (lf 98967321215016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208975238779568160) (lf 17248788641)) (node (node (lf 117108525703317) (lf 3359043) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040583343) (lf 138554572243056) (lf 16040583343) (lf 16040583343)) (lf 126457663250566) (lf 13355929156955920744490)) (node (node (lf 4093878299) (lf 3457393) (lf 4093878299) (lf 4093878299)) (lf 16577454265) (lf 7449731143) (lf 1080995317645164718)) (node (node (lf 12013838499) (lf 10200743943) (lf 12013838499) (lf 12013838499)) (lf 855786745484361882) (lf 51133398278171) (lf 68726792364093)))) (node (node (node (node (lf 9518817198302440767492) (lf 7382745150) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 774711505958748292) (lf 16107044871) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115557187765) (lf 68725718605901)) (node (node (lf 1695879) (lf 3211559) (lf 1695879) (lf 1695879)) (node (lf 1053944578930204834) (lf 138550545711156) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595545760) (lf 15504007363)) (node (node (lf 18143619751945) (lf 3440975) (lf 18143619751945) (lf 18143619751945)) (lf 132503030833321) (lf 113813212455107) (lf 7315742765)) (node (node (lf 1302559) (lf 3391869) (lf 1302559) (lf 1302559)) (lf 66524279021593) (lf 132505178595533) (lf 132507057856689))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 127005338427555) (lf 589841) (lf 127005338427555) (lf 127005338427555)) (lf 7084401006900703232156) (lf 14832803997)) (node (node (lf 1812111379) (lf 3211569) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 136352327729216) (lf 15906218155) (lf 15906218155)) (lf 14161600707) (lf 1612345298024710182)) (node (node (lf 7969822190145161576596) (lf 3244381) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12148170899) (lf 7315497035) (lf 139104396091597)) (node (node (lf 14966579355) (lf 10201636888) (lf 14966579355) (lf 14966579355)) (lf 101716973658265) (lf 121510330785941) (lf 2023651))) (node (node (node (lf 684626317392527492) (lf 3260685) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920724719606218129416) (lf 92369177608216) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 12953575599) (lf 122610177917086)) (node (node (lf 1220629) (lf 3178813) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 128657491050586) (lf 4228243495) (lf 4228243495)) (lf 1630279) (lf 136355549880550)) (node (node (lf 120407060603027) (lf 3359083) (lf 120407060603027) (lf 120407060603027)) (lf 99517816152213) (lf 15906480325) (lf 7449960495)) (node (node (lf 12953329821) (lf 15436128358) (lf 12953329821) (lf 12953329821)) (lf 11584825526706189451290) (lf 188022797254678) (lf 141303956300009))) (node (node (node (lf 1417373) (lf 3277079) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 14228455464) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421881) (lf 1153043565163249872)) (node (node (lf 7822122132367603810436) (lf 3342661) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62125695688745) (lf 44535120437257) (lf 130307900334283)) (node (node (lf 6241394717) (lf 3391859) (lf 6241394717) (lf 6241394717)) (lf 855785096216887446) (lf 14027448519) (lf 62129856716849)) (node (node (lf 15235080355) (lf 12080021511) (lf 15235080355) (lf 15235080355)) (lf 35738222026781) (lf 12765570287955625000986) (lf 1711436585126035516)))) (node (node (node (node (lf 1204359) (lf 141304224751809) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 16912449543) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665325) (lf 1567320846287601692)) (node (node (lf 927837191354318982) (lf 3408169) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009387) (lf 119859250413626) (lf 4094009387) (lf 4094009387)) (lf 1597507) (lf 1053968771877191842)) (node (node (lf 10330428900450345598984) (lf 3359063) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 8855234388183685070992) (lf 129206375243971) (lf 7584194637)) (node (node (lf 6375612447) (lf 3506557) (lf 6375612447) (lf 6375612447)) (lf 12416622761) (lf 1728595) (lf 141303419314353))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 14630469649) (lf 1384489) (lf 1384489)) (lf 9298010295745849426076) (lf 139103053717661)) (node (node (lf 5570224147) (lf 3375413) (lf 5570224147) (lf 5570224147)) (node (lf 12684992677) (lf 15435874376) (lf 12684992677) (lf 12684992677)) (lf 8338874188302428700867) (lf 131407277777063)) (node (node (lf 1269787) (lf 3375461) (lf 1269787) (lf 1269787)) (lf 12550824099) (lf 6241755205) (lf 1080994218401956012)) (node (node (lf 8191210140627843104918) (lf 12080685108) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184553) (lf 121510330671253) (lf 1859763))) (node (node (node (lf 630801) (lf 3211535) (lf 630801) (lf 630801)) (node (lf 128105521160359) (lf 10201137176) (lf 128105521160359) (lf 128105521160359)) (lf 864796144299262110) (lf 14967054497)) (node (node (lf 29139004497941) (lf 3277119) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 128658296356966) (lf 11879702695) (lf 11879702695)) (lf 56630151028807) (lf 1925227)) (node (node (lf 120409073901723) (lf 3195245) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571364) (lf 5436465227) (lf 132507192090855)) (node (node (lf 2617548835) (lf 16107217008) (lf 2617548835) (lf 2617548835)) (lf 103916399648923) (lf 16711885013) (lf 141303956054201))) (node (node (node (lf 253969) (lf 3490073) (lf 253969) (lf 253969)) (node (lf 10994736874783114616866) (lf 131952670539816) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691389105) (lf 1153043564894748832)) (node (node (lf 1677910035) (lf 3424585) (lf 1677910035) (lf 1677910035)) (lf 62126769446957) (lf 1477220814650114056) (lf 1071986469458690250)) (node (node (lf 85837127663781805736280084) (lf 3539315) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1107989974287171734) (lf 14966972619) (lf 13577312605488510795824)) (node (node (lf 29139809902627) (lf 12885426183) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860085) (lf 122610379350171) (lf 139104127525053)))) (node (node (node (node (lf 1597587) (lf 17249018097) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 11274616849) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 139100906021021) (lf 14832853149)) (node (node (lf 401425) (lf 3522857) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 136351925076026) (lf 7315267629) (lf 7315267629)) (lf 5033746499) (lf 195720318304324)) (node (node (lf 119307280507029) (lf 3490135) (lf 119307280507029) (lf 119307280507029)) (lf 3557187619) (lf 129207314800843) (lf 8389501005)) (node (node (lf 6375596055) (lf 1105925) (lf 6375596055) (lf 6375596055)) (lf 12953526425) (lf 6107586627) (lf 8892402629997261095088))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 31338833174537) (lf 15704342545) (lf 31338833174537) (lf 31338833174537)) (lf 4362592303) (lf 778331)) (node (node (lf 10403094675) (lf 3506485) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 16912449608) (lf 1433647) (lf 1433647)) (lf 5167947843) (lf 8781695141208057757862)) (node (node (lf 50031738724379) (lf 3506533) (lf 50031738724379) (lf 50031738724379)) (lf 33538930286629) (lf 14027432139) (lf 62129856929895)) (node (node (lf 10625473221738958618640) (lf 12885991488) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1531963) (lf 972894631594852500) (lf 2040055))) (node (node (node (lf 630829) (lf 3326223) (lf 630829) (lf 630829)) (node (lf 128105521225897) (lf 128653061865496) (lf 128105521225897) (lf 128105521225897)) (lf 35738356162593) (lf 14832836817)) (node (node (lf 99516071190675) (lf 3440961) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 131957099724906) (lf 12819226795) (lf 12819226795)) (lf 98531217785703672605851654) (lf 61030076801067)) (node (node (lf 981886983952621714) (lf 3342703) (lf 981886983952621714) (lf 981886983952621714)) (lf 846777897163456660) (lf 5302214727) (lf 132507192058031)) (node (node (lf 6644097059) (lf 16912523388) (lf 6644097059) (lf 6644097059)) (lf 855787295844221098) (lf 136354006204568) (lf 1153058410315055288))) (node (node (node (lf 647175) (lf 3244315) (lf 647175) (lf 647175)) (node (lf 129204227498147) (lf 105565196386356) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171361) (lf 876643)) (node (node (lf 10671562903) (lf 3162443) (lf 10671562903) (lf 10671562903)) (lf 91882494649641645491191824) (lf 50032947060803) (lf 1071985919098699946)) (node (node (lf 14832345243) (lf 3424633) (lf 14832345243) (lf 14832345243)) (lf 35737953542169) (lf 16040845519) (lf 141303419363565)) (node (node (lf 3020234789) (lf 1736711) (lf 3020234789) (lf 3020234789)) (lf 35738221977629) (lf 122610245066907) (lf 1153060608667254972))))))
set_option maxRecDepth 524288 in
private def p2472306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1664de802b0052009c3e4897d130a20e441f88b910ee046402c8b69136901663e48983107a226c4de8059134a00ac013899d06522ec41ca843b06ea202c40482150c8e0704442882b10aa2e7c04189cd058e08ac1224b8f8d0a2e1626c86aa8d4b21d44ec802b0052009c3e4897d130a20e441f88b9127221dc08c89c5170a0d1c1a5831b0f520fa422e8401101620244ee863f0d4a20644e489d50b461d0c3a087bb139a1a344e84b8590ea27643e489c5136a0ca44bd884312da03d45c28b8f0876202c2e3863f0f5a272433d85a30f752e3e1948b8e96d32da41a389b906362f54224839d06f226c410a8bac9753156c5fe4b9f86522e7c21d8b8f86f20dcc10a8397175d2dce1d48bd891f70ea45d4485f8656103c1ab4837810620dc42f487581ea21d41bd88fb17962d963df87de927b0fdc1e548fb91f626d41bf8c1091f72f245aa8c1108760e245c789b090eb03d407c8bcf179621d2352c02d00561fec38086a490eb1efc43a8b6503721efc5ff89b5005a00ac01480270fbe1f6c1d289c1136224f41278897113a20e441f88b911f60d2c27d84010b06277433c862d138924f6015802908c20be41a589d5117a1b1c41e89cd127a30aa43ac7bf10ea2d965b289bc90eb009c014811910ea20f447c889b0f7e00b401587df074a27044d88b5109ee092c12782ed09b22dca5e7c823102a207c4de89dd13aa301c5e78c1713692f3e3df802b0052009c200834b179e22e421d843d08be20e44dc889706620dcc1bc83a5042a091260bc81f13aa20544ee802d0056009c5e48b55087608545c789b10496225c41c8939182d301e40a89dd104626f40148027023221cc43a883b107a237c44d8c07136a2f2c61e4c078802301a61fc7b70df130f63df802b004e2f245aa8329073610ec10a87e108ce0fa4125835704a626c261dc39b0fc130e60ac83e6986f10943fe489f9082227a61ac751100d22664c08898986730943f64c318f8230be4e687c512fa20e449c8c2a985b1c043f54c2b805a00ac5be4c29842a092a613c72f17e1309657b88ba98470cc41f04b6396c6252a610c4d9183f1d0c60ec67d0d55306e26c8c198cfa1aba60bc7150d4d305633e87430d592f562248bd4982708ac35e4c11904626f2607cbf3112d30363a98808981715f43d14c098e86201a603c02b0052009c08c834b180b2fdc4384c0385c6025a600c6c70fb52ffe1cd87de97fb15744034bfb875a1f7a5fcc877107e26143e44bf7932222e25fac8f517e7264449c4bf18e6201d25f7c98517db24d443b4beb8f8e2fa641d897e90f7262443d4be792fe260446f4be5901615a4404487d931621f25f1c331082a0f825f0c63f17bf10ec4054bdd8e8a201a5edc425072a123a5ecc3130925091612289b097af106c1f04bd586620dca5e9c63f10152f3e015802908020d2c45c8bcf11752f463a38808971f08ac5c789cc979f20e441d88dd13262024232876d0fd52f362c887a09797175c4e24bc98f7e0ca41cd8372978f0fc43f64bc5907a226a5e1c7ad116e266c4b64bc1898a16e25dfc6cb076e1f725dec63b100d2eee31a87f8977325f45dbc991131d2ed641187da97670eb43ee4bb186520e541b94baf93622eb6015802716b72d6c1254b7996f2226a5cfc9a5133a202c4048569173d2eae31d880a97530c4c24a4ba78e7a1af25d0c5a317412e96319807497470ca41cb836e970b1ea45c24ba18c3218125cfc7530105230642088c0973b25f43e44b9b884e01d25ccc02b00521f2c4be899111720d1a5cbc329072e0dd25cac3b10fc12e4e59388bc971f207c5c74b918d0a1d243554b8f93aa2e363a18808971719f45c24b898d562e1e5a6897a970b00b401586a317072cbc3e54b818ef22dfe4bf898112c9135e26b86aa96fb19f43514b7b91f22de64b4898296ef10f42324b758bae1f6a5b9c9a500022674041821f10b222464bc889096e3205c5b7c3a10fb92db61e488c79086231a5b5c5cd0ace201a5b4c31d16cf00ac014834696cb0e843ef4b5b96b6226a5b1c4f716c320fc47d4b5f89ba17342b486aa96bb1cf440448f190b225e4478463d8b3218f426e85cc96af0e545ab4b5b907a260c3e54b5992f61f2a596c7cb165a22e25a8c02d004e2d425abc42509292d5619487bf07360dd25a9c81f0fb52d4627b855909f5229e440895b114d2d3e18e83f706852d364cd8942969719f43504b498e361c740304b338a862cca59cc57d16712d1e14486fe968b19fc38186e296871d5c37f4b418f7a1eea59fc67f0e161b8259ec67f0e162c043708b3b931a253e4cd894e96730b9c04b4b378cfe1ba259ac545055e01d2599c5450ff12cc63dc83d70c092cbe49c8b2d932225f2595c96912912bf657e800e965305643024b27907a24f2592c68d0f752c8e31380749643107c5834b1f8df21bfc15d854500e92c7603081bf10962c6e4c588869633215c58bc061162b20bc4254b138e7e1ab2588c829001d2c3e34985210df92c36349869500452c2e0078b0980c220a44c48848960f1cb43958074960b0cac20783e095e31edc3d98af096071c54580c4010fd52bfe28d84b695fb020c416898b10ad2bee42b808295f31fa457bc83b13252bd64b6899b12f52bce25584a70ded2bc611586c095df08241ad4aed81d216fa575c031017e05ec0ad808500e9) (q (ReplayFast.packedGroup 6 0x19c03281f5105220e44388945105a292443b8a2d117221245108201144a2bdc195835b06ae033c20d87390bba28741c48b0901ea1efc1b9843b10121cf43a08a451637207c3d04af78cfe07d44248a210402289457b8a1d0bb628d257bca2d14422bdc0678087010a0e24584832901ea1efc22b837295ef07d460848b9905a292445c839b144923e641f8c96917308041d28a2090ef20b45248877076e0eb45108201144921de4168a4910ee208c58d4877948207d433f8829107225144168a49109228841008a25014e029403380650fa612542498425149a1ce443b86c7148a226e3a08c8290ef20b452487d3105220e44b18945148202a40538089010e21dc6358a4490ef28f43858a210cfe1cfc35682390ee5212605380a304c209ac10a86cd0d9629145898a3c907f2bdc49d483d87363282416cc3d105120ae1ca8494905322e45108201144a20b44148395145920a6520896f131e22e45108c8b149220b4415883f143a080451283e906f61f2c4c1883d11f225fc41d88df03f207fc49c867f192e293420d8a29195a328c33f89e1134e02640de8a31009620a241fc20107322892415c8b9144220b41008a2510560e6450e482b917228841008a2503ea32a46458a4911722884416837b0f96261441f8877130620f447c8201144a07e40ff8939148219fc4f089a70132033c65780f7072a28b444d8119037a28c4414ccb5001e20a4415884900c232e63868cb789821a7a65ac4bd09a213da44dc8b911362882658c59b162132be1bd8b09822a226e0258a30905b22e45108201144a07d46508a351916292445c8a21131e25bc52083e9195e20b4526882f8e161fba416c1f5040228946588a1d071e1f2c4c2883f10ee260c41e88f9113607e433f89e1134e026404289e5084a106c5168a29195a28c4025832906b6033c0718119022a040c0c98b0909b2134426a8a3d001e1f044168375105e085442b824d05da020a584c04b09ee13e42988b08995f0fa445c8a210402289451a8c8b1492263c4b78939148219fc3068c9d084a106c5168a2907161f2c4c2883f10ee32b46578c9f0d3e29143808cb390321fe2658c0e9182132be3068201144a07d425c8537195e033c0748b09143932b62ce8cac995f0d6c3dc85c0993b32745204b09871e080451281f903fe27844d38099084a28b4518804b097a046400781bd161132b619287ac995720644014ca986520d72653c4b90b8132963808800994710f42334ca186520d5a648c32d065e008a645c939148219fc645869f0e021c2c3818a4d1922291263ac0a9014e1c043818c74993b293464bc70b0fd5324605480a70112021c40987a50f421b1c3b44c8b9172288451a869d040228944c781f50bb602144f2839b06520d6c1ab80e307d2040c5e48c97010e021420d842508ad22e60fa80a70146322c51e88b914921b2c64848b9991628f449c81f51482029c05188b9193a324264fc67f0e061a7a64ec67f0d921a7c3818a449173322c51e88b903ea27844d380a7014602643e0822b04c20dec1ce8397074628c43e68a2d144a287426084bd12f625fc4c281fb0406210c41d883f122e237c43b8c9d193e0184424882b1052003c2ce80d30ba213ac08a4c9f837a035c0894c9d93c2269c04c80f501ee003c414882b109201840de80d707fe0d14233831b193710ec1bc4c99931620b258ccb190105325e3f58a4c992308ac1324c8b948219fc6458a450e061cfc49c869f192a29243e2897b1086250c35681d7192132562eb8a34992308dc4d387c512f625fc421883b1286259435686ab0ee21dcc24c853109d2324441788eb0985324616189e1111e0872374c6e90dc614bc2834c8d81ae0d12645c1f5148219fc05380a319162924646837b04c2085464886ad1927250c421897b0f8932463a48a40991f1d243564c8d948219fc0fa8a31191629243e5897b1086250c3a48b849917029c05186cd074a09aa644c381063a0fac1a14c8783ea1c045a54c8590920182641c43b10113206200838118ff31cc3f64af995f225fa63ec3870f9131ee404843b07bd2c464158b1098f310ec1f4849098ef13642e64c758f4a2912639cbeb132531c63f48c6f987a263a636c4010fd931ae3b487a092bb020c3aa885d12662572634cb930d41203621e880c91ff262447f4433894e15042654431886601bc218436983c60da41ad4c678b4618125ddc81b18ca2e6c3978bba98cb1ff43fd8637184d318e1ce8c61845609a25cdc4291735317e3af822f0d7931761ce837098b7154403a86330e7131662a684ca98af314c398872f164601d462ac4290ff9314e3fc87fb084e2c8a628c383189f012c08c4b238c522c8a626c3b503a204ca625c42506b12e7e5cf88b8989318ec6224c478d8a311639e880697e306142a88bf098870e043e44c41965e1f1261ec839186325f43e24c2f97d21f1260bc96911f13046194835a980f23e441e89830f892ff625285b8979f1c2c4e84bcb87661f7a5b1cb630d552ebe10a8374975b210c4a186ae973f264444b4b8b9302246a5b4c99b122d2c6e3df87dc934b0be412748d7969a24da43acc2b1399016607a887513b201641c78387136226d46188b97045630ba352c083088e216c4ad88d680b321d402c89d90f822e2c4e6405990ea276407c80f50d4a0162122cb1b1259) (ReplayFast.packedGroup 6 0x104403a8ab31ab218ec31f8ac10b26074430d85df0cdd212e6b487c1158619f43df8ac90e862acc26c884a929309b45a24917922e209456349179ad203d43df8ac90f822b0c3a187c5130625ec4b4899b1292245c6b384d91565359e6b386aa9ad30e746b48ac9104635bc5638d738d9a1f726b7c331073a0dc410a822b158635a45648823182a25144c8898f1ade1f726b8c3e90fd535be1ce833106e2095424683e9082a2b2c6b6c7150fd5258638a8d64928725844a14d6b8b322b026b4c39d06620dc41158ac3042a2f5407a87c5130625ec4b4899b1292245c55984d90d5e359e3d385d09acb1dcc3f58bb712c51cd61f383df02fa2c7a399c73300e61cd26b1c6a10d4e1a042614d6184560dc26afc23106f13576038806f0e6d356e2d186230ffa319c1bbc603057605f4599807486df0ddc3d9836e98271f046094d5989b2355e3e28cc50ba53556324880a987b1a443e08c3c81970cc43dd83df07ca11540654d5389c615bc2be879e9aa3115459c4d4f8c6e18d403a4ba58c622e926a6c48108ea0dc26a5c07100e610ba6a4c7050ee1351e3e38b870d5d35161ad8357030e03ba6a1c45101fe0dca6a0ca9b07e22aaa4b7c96f0f592fd65fa84f6980701146014d3f806200d42df4d37840234dc6764d3d8c0a181c25985249a7719f433f8ad69a7305f430448559312215269bcb93068534d6253852491af1aac46b869e9a6700c40c38c2699af1eb466b85cc9a6300c401a85c09a5f0c741a14d2d8e161fa2695c7010fd134a617c877a9a4f0cc41bc4c919356279464843dd87ba1eea692cd250c71172e2e584f89a4b186451a4d238c3a18e249dc981127521ce4c0887299f31c5460f8cf90fd134864c988f7930223da586c08700ca26ac4f28b0c9a3f038c1ac46f58dea0f9a68ec7430e8228f43468a40961b07c4586828c9a3702140318d169a33021403183311a2f0cd40ad4d158eca1b12671c3290f75328e19887ba96930ed424548399906122a31cccfb0152029403180670c1a28e441c8b490c7219dc65187f50fe2338c5244b498c5a2d22689c201068d344626c8d0f8b9a1aac670cb2b1239332605380a5087633f2600c7bd18012d2641c8a3919f602a4052860d0cee2d246708a48969320e467d80a9014a19dc6648b49148a29343068d0d8e2a31c2685c63f0ba92d26412881f145a29241c08b48999333ec0548839014a19dc51c8a4d0c1a338452487c712fa26444c787e90fda1c041f48cc899c31664526806500ce207c522873b0e2a18fc3f4898d1336248c2f6880711c613f439e874319c1342611286bc99eb012c1254ce98f821aea673c43b087a33a2671c7c5199318fc2cc897d12f626444cd892519c617bc405831b026e10ec1e38ce692cf25a44b34ca3902a19da5edc63f11c52e26277824e9693332451248399072328a4bfc70310ed16b600e80210b5920e651c863f107120b65208703105a21da42cc8590105215e26c85d090972e243e248399472166433089e10132269c306897f0f9225f44bd89911336263c49289170bde201c40585cd0b9e0b4c2b3819d0106215c4c5884b146a18b452688390fd21fb45228167169125fe3308a390c1a33d41bd8599014e02944bf8981124e17bc40581370876124c516838117b628925abc38d070e28b45ab8a2499eb0dec330806300ce18e42ec8cf5143a0e345164d078106216c4ad886f01f525fe4bf87c49a0b1cf43d04d038e92201a680c7050fd121c600f815910e133fe59d86e299fb0e842494cd587ee1fb2664c38d19aa287407e80e9199133ee51a8089010a186432748398152029c3e3897d1072263c40387e90e7a1c043d04af98f8e1c5457c4cf9969a26324b0c99b12c133de074813499eb029c0528bdf092533ce57c87c699e30cc41ef4cbd899e32f2677c0cf097216fa676c201169533ae5ef83e099d3308c5144ce787c228a2672c7010d3d23c64788082928f26044a34ce3924625b42f687ad100e13f433d86dd0e7a1bdc5204ce1947a290466fc68d0ded337621e880a96af029c0528b5697b70ca40528bdb145a202c21e8bd71451336e19483e099b3007400f869699af24644c8896e99ab0294051837b071a04cc50e4cd387d21fb2668c2010695333e26c8a30999b0be41264ccb871e1f2a664c0a5014602144f28103198f0e6409a4bff8f7e2ffa662cb6912f5032e065815c998702144f280c70205210e099884301ea245c2e74cc185f21dca65fc3e9068532f639e86aa99770e946304caf874a0dd241dc83b195b2874654c5d91469322e1f48800907720a441d8c8b194732545244c9d87621f72645ca4118eb19fc620cc410d412bd63d68af50f9531ae11886c4987b08c43604b098c3a1ff257bc741127310f440448e38e82201a45cc7c912fa20e449c86a090ef19fc350483b94821c2c3818a4d148a206441d48718a4a182a41dc83b0e0229043858a4d0e06291408280a9014e02240438c750f42200c3b485b30d8e177a41dca4110761c043858703149a2914438841b084a28a451680a9014e10f4404873d10321e82438cc9514920fa4067882910e120ee64a8a4907d2033c414883b10e328941c38b2d069520ee1f48a410cfe1a8449c893b107220ec4be8993193a1094516838d0f95210642088e2909320ec49d86a09053290433f80a9014e))) (q (ReplayFast.packedGroup 6 0x1f7c1d083a714a909be0ff83ed05e609bc1534dff8f7e176c6fec3a70fbd37ee07a83729bf3050c5854def8bb637ba478c8671099137e01f8443100e159c47884de9bef37b431b86351beb2c1c5cd87fa9be728e400d8017003224926f8c31d121537be1dc87de9bcb37940a242a78e1e0a9a6f6c7f90ffa10a45834deb8886341a6f4c7010ff1379e33e890a9bc71a046f14de590fa2bea6f1c68315f937862cc85ce9bbf377c1c5838114cd377e535838514fd26461f589909bbb0a2439a4ddb9772325a6ecc0eb08460d626ebc38f0096093a6eac2e105ca07ca6e9c22f0d8937461448d9b0df1373e6cd86f69b9b1bfc4c4828a9b9715ec2bb84b6991f1a14647473f8e7e1b826e4c1af02b5371e69d870b0d3d37164b48dc38cfe1a7a6e0c7150e162b7a6b7c03300620d6a6afc695065a1eea5f1c5a50d261eea50cc1b30205285634786ba94230d641af832d041d01460518050941b014409a4a0994f22a7c4f88a8c940b1a4c34a802294030cbc2d387ba93fb0aa437c49f9894e13144ef49a3803a0cbc4d149f58daa1af24f8c3f70e2a26ac4f6cc250fd527a6021804506dd2796038815a93c7011c02286c493bf1bdc4c4873a935708045a749a381c6267e1ad835913370adc10745f58b46148428c85f5098e16e24c8c31d06fa08041a1498b8a4212da4c4c6f7055e1bfa4c0c1ff1695008e4eb802292e7271c4b94971937e25c24b7c9df12dd25b64ed896c92d3274c4b4495b9386256a4abc9b712ad24d64d789349267273c499492d936624b2494c9bb125124964e5892492f31f046af497788922f8a04bc9ab012d248e4d58922923f26a448f4041805e010201bc9a1006d236e01288da92eb00cc6b74051805e0142027c02f009d013604d80390099025e4d180968037006c04b40198032025a00bc017012d008e508802292e72804011497193f2008a4b7ca19004525b650a802292d32834011495b93fa008a4abc9f1004524d64f4802292672824011492d93da008a494c9f500452496502802292472794011491f93c6008a046c08d0045022e0458022808f011c0114045808a008a020c041004500de01b802291b7267c011408f811e008a021c0430045018646d8060810724cc041400f9266003a482c9331209213e4ad884e906b256c41a483392b620ca418c979106121b64bc886c90cf25e4433484792f2211a193c98b064d243e4c58956921b262c496490193162402451c98b114522364c5888c90cb262c43248a193122282455c9811155242e4c8896e90bb264442e490993222492464c9911191220e4cd888290a7266c42948e59336248a466c8e5119921e6472887882ef24d40bb40bb926a02ea474c9351251239e49a891e8a7b25a429e44a392d2128a153c969054d1eb64bb87ac916b25d43d648ab92e21eb2441c96d0f5921864b987ac8ad7243c2b5453d921a14f242ec9090a79216e485853c894723a4251485391ce128a193c8b5064d0a9e45582a682ef220c0bb40bb90c202ea041c85d0105213e42d808280c3214c030484d909a018241ac84f00c1003e41a800e906720cc00748319062003a6dfc55100e92d1e34a8b4691af19f446b4bf1814a2fc26a9c0471aa521c62d5887098af206c62b4d478cfa351a1b4c33306d136f639f8b8e9aa3011c6a84d5f8666357a6dcc7c11b7135863e08d609a870e7c6a14bd786562f5a62fc69118bd0bfe04f82fe96871a345a142fd813e0bf2180c09f0601070604e81c0837f02740df40d98052036206dc02901b50bee04f82fa840b00ac10240fb807603ea10ec03d0439087e01e821e89bf00fc26f44c3805a130a2c4c0a10b110136013804c8b1702842c54d6f855635ba6bdc8171af536ee1d6885e98b300d462c44e3808e138a272c04709c9139e02384e6899300d42644051808201422cac0a90b2903b601880ec81df00c407740f1806203c218bc0a7062d0c56053831483a702940e9404f8082013a59cc0471671040e021810281e700c40794319814e0c62109c033042508d60228234899700d426544c7806a131a266c035099908460198210841f00cc1074d77806235da69ac5411a6910ce01a84329b730cc46b04db780e610e26dacac51b671d044044db18a3e180a6d7c6750cde07442ef4dad8e4a1fea6d5c57f0ae21e8a6d4c79d0ae61e92425c4491095369e28f868d0ec21bda4aac96912a9263e4c787c89b4b0d0c45dc9811175368e31f8ac092a326444a84da182f2123a5dfc7bd177d263e4c7897c9b3f06bc1f04d9d8b2619d25f8c7fb17e21ff26cdc7270e5201d26cccb070ff5365e14083de9b2b05cc3f6485590aa020a6c9c2af0519364620487ec9b1f035c20483449b1b05cc1a2485180c224cc4284d8b8c7e16642e64d89985e25926c3c7b907c1361638287ea9b0719ac3d24d81839e124264ccc99001d35fe17d8b1580c22c544574c3f987e0f7a476c97911d935f614383de91d7262c4754d7b882a1fea48dc9811236173a6bcc703158935d639e88051ae935de05f817b01e135d62e984cf0d7d35be0f2821083db07b40f583de9ad3133c35d498f9322263c3f54d6785560f7a48bc28907bd212e1ce884b06de08546b487bf15921f04561867d1566136464986ae9097245c6b480f5073a1efc56487c1158628d44e3884b158e0c4c249848d0306) (q (ReplayFast.packedGroup 6 0x74431d8bf7063a10ec4028acb073e176430c81350ce2033c2c18f3706893d1e1c289dd1496285c7a04f45911207027a1cba90aca13e27a0cc8d009638a432486471e7e20243a3884f15f6222477981c10b0e172e2e581169e7f201470585870ee214e427d4ee39e6a26145f6897b16d2260c60b8bc512fa2afc5738ae913ba292c50b84591016201c471844508861cf43a18745109e2bec44481df15ba1f045258443142e1114427886f15c61a3477141df97ee0e1418e804b191a3bcc0e08587022e13e425085c903ee242c0ef824a9e7b0e141be8aae9e7738b41f58f0f91be237445d88c91c5234bc1e58f0f079138ae1f58e2a9e73076c13b4f378ef20fa4175848a9c5b2abc1f58e2c9e6b381c5744f3384021c5c1a386a101a63a02798c6ab0f4e1732797c7bd0d8e1f82796c8ed10993cae1fc8f298e3a1faa793c2ff053e0fe43f54f258886111441b8e0b12be0fe43aa87130fd5322e3068c8a9e471a2410b86ac9e4316e478fc4a71e3b15042634f1b91d62c5c0ff8d629cc71ebc7314f199daa170278bc4d11e11329e06785c0994b168c3118ca719493c56162824c9db33b640df4e9b8c8e19247898993131a24ec45d88c707960f2440487470e822bec45182010e2a3a6c74086a09e270fdc6b64f1191760d1274ac85111520fdc18e8e949e1f2f9440481f703360b34763cafb0e823b1a786cc2519a93c2e61283449dfb2f747054e95969e3a5477e4f098b36173274dc009015e3a6c13b4f0785ea1c743b94f05805200ac1a44f038f7e1f82780c09f0ef139c6136873d0e8e09dc4548851147e39c451d4eff96d223ca77ec3cf03ee09da77dc4cf01f53be62cc890a9def0dbc10a8c149deb33745584ef3870632347148b169c3710f41f58e1a99df242c2cb8cee9d370c741f98e9a9db73b6c3014ef184020d22777cc991d753bb62d583350f753bae33f8ae08e0f161c38387709dd30ccc773c6950f7532961c28e591ca60fa46524ee58bde14b42f94ee381f6133c770c6d50d753b7e28485f29dbb012c27b4edb835e182276cc84f11113b5e11986c4894303dc64c859b121612842e64ed582f602fc0764ed3960e131c0bd85c09da3168c3118d310b7216f46338603019e05ec05f815b094e15041a28093010a0fa42928b0710013b3e0fb80d9068d363618e8d8c9d833b047034ecd9d763b342998b169b1b0fd46c64ecd900a3aec3b88ecb8a762c5a764cafb1d8f228c13b4ec5899e13e45174ec383ee0d1a646c31d07ea3232760c97d17ee344a6f5cdeb0b9d3afe40d89d69d270e147494ebd87f21fac14c83c89d7711142218afa9d732ea42b384f89d6f1c844c04eb587920f3419281469d670fe46f1c7210fd50f1e4c9898d11ca17bc2f68143078e158c6f188aa9d63289400b801b0032255a27fc4ff0bd93abe4be88c9079617944054ead833a065408b4e9583323a52755c87d028d2db618e83f719aa1fac29d8b6d1d5205a40b983cb068a301645d88ca973f0c741fb8cd50fd614ec5cf8ea902de05cc6c78c0502313aa6309883512612e7e0fe8e29053e2e7c1274ea782e63a9659683449d4700644964ea1803225b25b6c31d16d923c647880d881f7174c2e680b701f53a7e41f87ea8dbf213c36f88690012036274ec74915b53a6e0fe834896cb0e845b240278052009c02c81149d3327dc4ff89e70f7e37ba36fc84f15f621a472e80d9016602bc45586df079d3a5e56485a30b793a5618e8e29068a20d40578881028d3a4e5968e4696db38a414c8b6d116d3a461c28e5896d7191c5b54e8f8ace1732746c64718693a2e13b83ce9c9b188c3fc87fd0b4639341bb4e898f7a1b12743c67f15113a165458743150d3a0e544874115153a063418681193139fe0f5828a9bd711146f54e7d910624dc3504e7b8136027c1274e79826e181273bc2c705a2091a73ac3e90ff939ce2cb88829ce31a3437c4e6f937e309c5838e6a9cdb1d0c55448a7828e229c13b4e6b95561d045564e698c523152733c68b1155399634a8e6384fe1be2730c01b002e011272fc04b0499397643e88a304ee0f3c057814689f7012c27d4e5b8cfe1c343714e41840219f467687531c81383e33f874f1c1d39661008e57965a34ba72ac8e315c9394e10086a69c9b10a45cd8b330a9e182472685c09ca32b9c3a18adc86ef1ff43fc83770c09393e66e8aa49beb37b431386291be9356e2bb8d349a73188c3fe87f90576168c6988d5b1a72061c03a8b330c12393605f8dc89a730aec2d186231a6217042a784c700ea129c69c4e4b8eae1aea64dcc9b101139263a788089c8f0e14714c31d1c51391666e8a7e9c8716844184e418d462bec29c8b169c7f26fc5168aab0ff61ff431b8b069c7b1c8c03089589c7733745354e39888a202a71bca3b140e2c62677cbf317ee1a8c67783469c6b1a2c719c59f121538c610c821715f938be2c187a09c5b29e470d8ae49c570be42324e2987e6389e0fe83429c4b093c12681d7043d388e2d0859f02822bf2710cac51c3f238c5634e1d95ce302456e4e1b85f20df42324e1987721f8a70bc7bf0fb52dbe3df8b6e9c2b15f42714e138b3238464858c309c1f1a8457d870d162d38361fa8e0b888a110c58c4e098f6e0dca703c3850f9138164ed8a491bee2b82701c67f1215380636387dc9bfb1efc6fe42a78f7e) (ReplayFast.packedGroup 6 0x3d5456445e587ee0c741c287c712fa260c5db8bf71192259c66a87eb1e563c141a18e0d1b1a1c0438d870503ee17941e488090e8639c22f2cd8d063a0fdc78288051dc2321474a88a10bca3a2a36dc3c90db62022504ca3914122cb45b38f4713e23d6e1c18a631de717645644d21888611145238a131d7612ee42c8a47142627641fb85d9157a298c0698ef310621c6c2c384bb0fd6348427d4f4787ee3a425b3c3f71d222b92504cf3d1e8e33745048aaf1456202c5b388069eb3183466a4b678e8a1d0c714831d16ce110c1fb87c712fa260c5db8bc519aa1fac6c6871b0eda21347058ef1912200e47124b2d94722cb44f883850706298c0e883f71de223044cc8d6c9de327c41c2838314c629241bd8ef1019e2832778c3f7063a3bc2792c60f0c22382a71dc98d11ca17b2466c8cd133128261df88c1130e1f1c5044cc9828604fc06c4b2d95ca2b1c5968cc910152cb61c28b2c99930e141fb8a4313aa283c18e8345019e3d545688abb0b320e143e3897d12f62edc5b48cd50b9a201c0b9860f09b213547924a3983be28e453d8cc91c7639d62eb8a6e9c7718ec40a83bf1c763d6431f8a709c7720545b24e2d83a219ca664ca77199238ea715c8150c5a170c33c86730ae2151c2ca4cc9902a39d251cc1df063a332451c8e2b142e292c5738ab1087a0fac1be8e2c9c5718ec1df88151eb638ac30e87f90ffa352c15d842f02fa060c30386750ada16527afc383054d3d76561843d171938ae18e86490c8e18fc5538a03146e10f41f5837d1c56237c46e88bb119234bc1a28e290796383440481f702ca2bec3a08e5c9eb73bd440a863b077e3d6431f8ad09eb3187433987f90ffa060c787c2bb085d28e651c8f0e9eab168c30c85bc94733d4478085d70bba208c31d863f14723d547abc38314b13d567aa8f57117a2c9c4bf4f578e822024100897f1a5e24dc1e0894f16893d5656289c71949272e4e58b09159d272e65287fd0c3a272a7a8cf011deb175c5634e6f8e922022664c1df19923bd466e8e6f0bae2a9279ac4ad0aea138a737cf4719ba0efc40a880711c62a9467d862d1c7e1fe46a58e6f030619cc33c85710b2933260ef8cc91e1f3c042eb8aca9e03208c5b24cc999923c024bfc20112fd3c064118b650bae3882664c823101633246528ee396ca175c4e34ec9900e238c3a18ad69c6b175c3ef41df83be287c4f58a7914ee38d45358ddf087a202c706880917ca1d041f5831d0f8e25f45fb88c919120f241e581fb0406066c7644e3583be29ec40e8e3514ee207473ac9b31442238c53a8df714dd38d64d98a2114f60efc31f8a711c9a29ba652cded0c663d4226fc44509bd077e6528f3d1e6a3cf418e81de9c5b3c3c7154ca580a238b422c8e35194a3b8c5744ca5877e39d46528f009e972bec75d8bd09e672c9c4304f019492276c31f8ad31c9a2b2277dc039007a08041254ee181423c02706c44317a132961c287c712fa2fdc723831d16ce260c5e289670c760efc323863f14723d4c6528ee11df61d0440487071c1a39347994e0d870a280c7068e58994b0e143e3863f12fa2fcc01889cb194a271a77dc63b0c7e28e41df8efb1e962b127a9c2011cf53d2e31d863f14723d2a799c3850f8e202421d8983178a25f45fb8bf31cb23ccc1f48a591e9f07441cf848e9e9737d45604efb9c9a37dc5674ee18c7e0efc55a8e4d156528e605280a91472187433a4e7591c639d47028ac89ceb0e14770862d1cea3962770c3850f8e25ec40387450e861cf44058443088a2da44c18bc512fa2fdc5f98a3313fe388456188591e963ccc4368efa99f733ec7a74ed1806200d44e3862d0b8533ee05280a919f619e271acae71c6a2b941c287c712f62da44be831d100e1cf455d83bf1da2173448584cf09b219ec56c87c11dc13cd65738ab11e6a10f45f38e2a9ea337b46cc842717493d3e05280a90ced3d3631687fc9e8300fc01d85d09e7f14c47054f3b849e092c16182fe9c6b275c52283bf0c7e38d279bc58900c22452799c383191a0c745b38e29040239ec4ff8ebb1e66382a768c9d7148a166471acac71c9a2b42716c31d1e6e209c79e81df83be38d47168ed11426291c557843d1e753b463e3897d130e2fdc4208f3f1c56295418e8ed09e7f10f452a831d17ee3b4631d83bf0c7e2a9c55285d91da138b671a8f3d063a3cfc5098a47155e2af421e83eb05f2012c71688df11ba226445d88c9049e093471483cb07922f9440481f705a2066c7634f3f863a1f1c4be8983130a261c5fb8967182e2fb44208e2916ce323479f8e2b145627dc7a08aa29e7f10f451589f71546012c7a18f3e9c6b3cf418e8ae5141e27545218aad087a0fac3e3897d17ee23247148c89068a0f2c1e48be5101207dc0cd80af02ca0b34041884f15f63264454888104ee38d40a341df9e7a3d1c66e8aaf145627dc3e381df12f62da4405880711c61114221873d0e861d145558aa9109e21bc77d8f4b8f821a3477041df8f8e33744be898312f626144de8a2b13ee2a8c5e28c1716d22fb44058807088a110c3a28ebb109e22240ef4f4799ba2ab279bc05108b220745748ae71dc73cd455f897d130626145fb8967182e2fb47718f4714ca074431d838515ce18fc56a8f3710121d045718acb1e9317642d186190c0619c428f85190b293cde31f8ad514ca)))) (q (q (ReplayFast.packedGroup 6 0x110c2228abf0096283426c84d510b2020c44888b305fe3892506c4f909ee2ea479f49cb903210f44e589bf145a319455249cb903210ec51c862d0cc6187431c89c709220c445d2492783a20e7c24982b3086e061c506486b870a0fa472c485b8b2619e2419c1d1073e04d21a0c43d078e0d044ed8a4915d22b245dd8aae894302f40764341878e0e1425083411cb22b2c1c283f507e60f043e3897d12a2206421e8aa5138e28d44e289ff1466201462b8ca515822b143218e5b1c150d061c283411cb1168631f8ad4868310f4221844508760fd41f983e90b420e143b584df14961b7455f804b0f8e260c4c28bc5182e2fb47a1884f0106222445981c105fe04641a08dd6894310f41e384a1135202645258a33177628aa250c385078e128472c47ff819e3a9236ecab114ca20947a746d986221e82250c385063a0fa42d086d917d6128236cc3851731168650b89ff09bf20647a644a19c0e1284403892707860fcc1fa8385063a25f45fb84df0db23aec70588651dca16842cf80d91d86326236cc56309db16642f944df887610f41f484a109da0fd44198ebb121a185426f44ed9596296455288191e9d137e3b583f3088610f4222808311660bfc1fa8e0b12fa2fdc1f48385063a1ffc59680cf068e07dc40387490886111442c8891109e21bc4bd8b6913062f144be80fb10d6137c418859d1c4a242c27684eb0db21b7442d486b8016166c6f547ff909e21bc41b895f12f62da4403876b0eaa1ffc55f84d901f520ce40384450ace0fd41c2831d12f62da44be8bf701f61734435886f0b3a166c4328ecf106512867038807124e0f0c1f983f512f62da425085990b9a17cc2f785670a5a382a3ffc81919f6272c71f44a187ea0fa41c2843d0886111418e87ff1d76213c44481c10942033c5968acb146a271c5528c5715812cb62f28f5515aa28e640c87fc894326145f6897b16d225f45fb8347022607dc25047ff92f62da4403874d0ace17342cb8a3915962b0456288190c3a1c943ff4a3992fa2fdc1c28201068e033c2de85e58c5a186456a43c79472035453b83c7165a17925cfc9f107912cb64f589b1143e29bc2ec85d7149e29e463e897d173e202a2f2c9eb143e0fdc18e85e514f2202c706880917ca1d043a18a730f7a3c4c4c9898d1176231c1e483cb0336213c0418869115227c45a7834906f602bc0b280d90fbe0dfc4118a6a93e3076414a82768bcb27ac4d88a1f10162e7c61843c7887a29ac1e38e751e0112ee63787ea878f29e46378f1314ed035651c84bb078e179406a89f106fa0e0c5968d211cb92cb64e289bd165a26b272ec8eb07ee0c7474d4b9f87ee0c745db88c919aa1fac7958f4907961c6c0b48ea881ab10f42f283c7173e0e0c06a8d219456332650d8b2d1465035621e838311d620141fb831d04021c543f58d651326265417a893b1176259c3508e531e0a0d243b88ba90a623aec58b80d51d012e7e4f885e496db161c29e4b67904637ba504cf01154917961e385e51dea282236dc8cb0db528265638a0906fa0e0c5568a61165b208c6ff4a09958e290c4ea8a0f07ee0c745048993131a22ec4638b4f068a38a41e483cb10122f940fb80cf015e066c1668859010620c47aa88a915a209dc2f58e669413290c4ea863f16d9179677a85e4878f0f1c2ee85d7158e3d5c4f84921822e1b7e43c8920878f0f1c40544ff8e2a1dea1e3ca091e26201c3a2874311c626544b384ff0706110c2228cdd07ee1c5447583c70142027c3bd43c7932624ec10086a10d021e9c72988bb063a0d24782898d11ca231c4ca896715f61b7c4328901078e332429b8ede91d727dc4118e988dbf24ec10086a10d021a0c72988bb063a0d24782889915f621644758e811122035410f86df00be0bd4261877b09de092227fc443088a33741fb831d16ce2e7c6908b2d1326263445d88c711ca2d3c1a28e29100e238c0fb874515f6228c13b83cf02ca02bc58b8e5d1932183c71184fe9a433c045154b2d87ee1fac382871b19aa3cac66e8b9f16ce2cb477e4b9f9e0226f25b3cf0113ed2cb62218445063a36340b488bd116e2f1446383cf100e1d0c3a2876d165a09dc45488a51de2020a596c1f703b6091a504c80b0bcb10f47808aac897728e45048b670bca2cb431f8f5b0bca2e7c5238a1307ee0c746908993131a22ec4638b4f068a0f2c7068be5159207dc0cd84bb15f534862f28e8b173f18fc7ad83f7063a2e7c4c988bb169e0d140fb8ac90c8e34825cfca4713b22b242ec8abd14c6012c5cf4b2d965a3a5431f8b670bca18ec1fb831d15a639c44c688c7079604dc5d08ac89ce32b4c79e83f719aa1fac30687051ce22b8274acb2d16ce17945238a1313b20fdc18e8e950c8619147a48993131a22ec4638b4f1c520f24706880903ee3b1a7a4c6450c863354795860f0c222c5c7a54e9596ce17941fb831d15a63a544c988bb068a2b240678f549d2b2d9c2f28e8b948e27645b64b2d965a18fc5b385e50706298c745899512ce10f455781d1100a18ec5698ac90c3219c42c18e949d2f1c543b84e959ce235245704e8b948e284c4ec83f71d152cb65b385e5148e284c4ec83f7165a23044cc8e8b99aa1fac79587051d162b4c3218f249d172b84306843d155e18ec738cac91d2e319c76a81d11e912cb62f283f70c7e0c741a280cf15a6) (q (ReplayFast.packedGroup 6 0x17647db4f7386f6005400980112012255c805893507060dfc4d9897120023f1c499802310d600540098011102e3dca805c031005e37fc2ed81350cce137a804cf6d1add401e3df881f0fb9401660a8022a00720543fc5001805e00cc6f6c6cb1bd93ffe1158d611ff209827fec6030afe1bda7fdc195032e202a7fcc2d906313fde048810285c70b8c11a4ff585f210046b24ff388ca3fc63f58bb711b93fbe1cf81d109153fb60d581029fd708d41bc4fe987d2105469789ba9fcf0b3c4044fe3859e3f8a7f2c1dd03ae0d0a7f1c2c308c915662ac858a9fc326dc7b6803100663d227efcf6d006200cc7eec41b06b93f6e26c895a9803207c6004e2787fa389a7ecc3fd06860a6e14d84649faf0a1c1f34fd585ba1be27e9c40108c93f4614683e497cf1f245f384669f9f191c26a85cc9f9b1b2c3f04fcb902a1ff27e4c023181224ca7e3c6cd1f053f163a08b449f871d3442a4fc190361fea7dfc71f1ca63ef629b87e89f7702bc0a24f29880e3ca27dcc4c10a6613c27dbc3b51cb53ed63e48cc50ba13ece01a80310c463ec62d185c09f5f103441a88d083bf0054009801103be255a768c011002a004c4b985d91da13eb600a8013002225cc2eb8ed09cb700c40178e5a9f57177472d446f86b611bc1ae4fa98936141a7d3ccd307c134c62d18d309f4b20d4468840a9f4713644e14fa1884a0d727cfc2db062d3e761ea828a9f37191c5ee4f99860e0ba27cbc81d0ff93e561fb898e9f27089c227836e9f23080c1fe83429eef10f47bb4f8f8a3e025a7c6c2870df13dbe3e4896c9edb005400980111ede25b43dc803500620ca44ab89730b8218347b6896f0f8a25f45db8cd51eed3e2e0e884929f13074424a4f83805e00cc7c14f87840222e27c2c1b5035e0f8a7c1c31304d52fee4118bfa9f030e9c3f04f7f8d021a0c5884f7d85f2091a7bdc01500260044411881f137e008c00287151602273c4c986cb1ef33bbc4964f6f9ede271a7bbc33112511b7e36f81149eeb19d43e9867093db27b41a24f73800a25ba7b8c0930b293dbe3dc8d3f8bae34fa771c8231dc53db63dc8f6d1a62271a7b6c62d138d3dae27186c49ed300140114f678d5e03e47184f658e2a008a7b1c6851a1d3d862bb86089b7f1ecc1ac83570ff61ff407282b91b7d3d6e10188769eaf0ecc7a7c0e906b13d2e038806f0e713d261f4835c9e87174479fcce10d5d3ce626d84dd15f93cde215842d00e93cce20e841f1a9e01d42a787f89e4f34e431187fd0ff2107420f854f00e93c6e0a886089e0b264c3f54efd87c20ab41f34ef58ee22dfc3e342c98592076c13a4ef399b60f9416f8d929de30be43bc4eef88020df4772c2011c953b7e33f87410d3e3b3e6608ec797e6258a761c67f1e6625fa74dc5891e36244a74cc405037a11b274ac7eb0fd2101420185331e6d392e49d88bb1c571a846f1c7a9068517d62d18f550c323b5430285f50c1111fe31687f90ffa0aec6f180750a9619bc33c847f035306a40e94de38306061c7154cf99e661a7a4a1c683063e22aa488c68d1c9523ae2038de288b71a0c18f890a800b1c5433e87431012201c0d0894312221aac46b8cf9128a252c4a3802d0a6e2fcc5db8bed12ca2d2c3f58ee10ee21dcc0ba82a110a221346428ba908b622cc433885505f6001401d8039007a33b412080db1a8e04544758a1292231d0c40489430876201c33e8715122225944b1893b128e2fa45db8b4b0d3e30ac60a87e90fd6085429b817505423a2c2e287c51156291c18d833d14461efc749c39b06e13a2e01f8e8a92231d0c403856509b200fc4048943034219f438a8ee10ee221544888e930d3e2c9c4ca87e90a661622749c5650a621622745cb171ce1250e3a18715059e0b1460a89430ee539d6347869112d139c62b28e6783422bea72ec59b09a217426f6c22b074a099a6e6c0d306420d12690c40106fe22ec49d834b0686035c06987a9063e1a84351871f0e4212f45854b138d0a2c4a493c7b71b990d061a083f7078e249c7a38d211de637b26f4c0190036010a4e5c4d109aa3bba493c3c7077e0d043f289cb0862209467d83f7087637a44938dec9cb7074409a4e3f8c8630d26f6ce9114c528263ab86bc93970d041fb843d13963cf472c8aae93970f1c412834107ee10ec6f489cb1cb228226f4c3c70682348621e84430ed634841c183f7063a22f445b88c1178a231c4cc898719aa1fac29d87cb13b2291c55e804b0402325c390824b049e3c9c45688af11422c5c0b48f39079d34861c189aa94133d3c53149cb86f60e1424781d114c5137e01880350b850d0621e83c70682207c26f8ab1159621ae2eb8b6489bf137c40f843d139628242eb8a35138e2a9462b8b6f1bda21aa504c43d13960fa440f831d1da230045048d2115520a9c1c18de91a6d37ae25c85b89a43207c67d8bba89bf10f426f4b93868e2e4c5be4a0d903e2d9226fc81f09be175c51a89c7154a315c5b78ca510d72b0436386dd958a18fc6818ac289bf137c5044341878e1dac1a086dd10d62ba45658e071306305c5e2897d17ee3a4c1c285d9141a2992435c43d10d62abc5648a4913b62eea5ccc4f713f52cb63218806939718b4318861d0c72271c5cd8aa48dbb10f421d876b13962ba436e83851c0e3a4c4be898317ee2f1460b8a0d991a27745258a17087a) (ReplayFast.packedGroup 6 0x54009896f1f66249410089a91342009472986a10d061a04007883111a6213420685370a5617c41e18bd293873dcc00a8013002200bc1d0896d073a24b43e6897d12122fdc5db8bf3040200d44e789a9134200944d589290892270c35086830d023efc58549c38022005400989ab12520fa47b687010fce1c5438589d712d20f841ef87570d1a04dc14386f709fa17c449281571f1d137e1f48f73002a004c008802f12e20e844b6839d125a1f344be8bf3040226a401287a90d421a8c380853909be1024275cc85203640744ad44df80260054008897112de20743fd4035806a271a25fc3fd04060d2a01ac015002600440178035074a25b43e2897b16d2260c595897d17ee0e5c4ab83a3126a08dc27589bf0cfa3dcc4d489a1004a270c26c8d470d560b4411c89251f6625bc2008dcd1fca087444788931932166c72e8b5f18ee067c04142398b3218fc63b403589d626fc01789a9134200540098025002224b401a839b074e255c49a820112e6175c7d684df12de183463689931a42256a01ac0150026004411c8035126908e600a8013002225b43e2897d176e13ac4df802f0732255c7968972806b0054009801112da13ac4df802f1eda00c40198105077a0d741f48d3f037606f47ed80350b2e00540098011125a19f43e28983165625ec5b48b5f130e21044be8bf30f6213ac4df8f731eda26a44d080251a8e174410a821901ea03dc57d83791c6210ec23282f304722c5c25f8b7c9a7f00d47b68031006600bc2758105077a0d741f48015002600444b687c5130e21044bd8b690f62165c4df8f7308ce10ec7d18d470ba2085407a8378806b13ac4df802f002a004c00889731a7e25b43e2897d176e00d44ab83bd1e5b3b442ec896f09be18346364035802a004c0088f6d006a00c4019835d0b820fa4306862d0fda25ba77bc2f303fe091a771c3eb1fc139060258f7a9c6b18443f6490f8c8a202a275c0150026004401783a112da1f144bd8b6912fa0e544ab839f126a26a44d08025121e202c40382d309d624942cc8fc708b6173407c8d6f81ee3ce2275c0150026004401783a112da1f144bd8459072a255c1cf8935073a24b4100867d1ee63e1c4be8e8d121e2fcc5be8539130a2fb45b4898316562fdc5db89a9004a13ac6b780f91ff635642e9811309b6130c06b8f2c921f00540098011005e0e844b687c513062cac4be8bf7176e2fcc1ca8f73073a0e7c49a84590c8e18fc324892509d70054009801112da19f44ab892d1f0e26a44d084eb1ade243c356880904321a92487c743121d35be00a8013002223ac698cee312dd243e4d489a10ea62bec487874904022df429c80251c821c8c4d9c40901ae0d2a275c015002600444b6892d12ae26a44d08025068232347238e41101100be7b680150026004471a8d310f7e1f046b7896d1266255c3e2867d12fa25ec5db8b69005e10ec22489bb063a202c44185c71eb225ca017ce35005e13ac41289d689d700bc00a8011002634c43e089331c6a001440e896e805f005400880131a621f0449987bf12da1f144bd8b6913062cac4b3897d17ee2fcc7b68d6f12ae38d47b9802f006613ac4b78f8313663ed40118c150e863bdc10a80f504c23f1c17589250ee61c048094f83840233b43808fe90ff513ae27580150022004c69887c112661efc4b68e351ee600144eb8fb51f0624b27dac02f00660c4c4e1826109b240627c1cd310f821efc11b86d289d7005400880131a621f0449987bf12da1f144c18b2b12fa2fcc7b68d6f12ae1ebc71a8f73135226840128f83125a08046768b7d0e023f541b780f509d6270c26c8d59203a3ed432386490b3a38c2275c201178a0054009801109d6256a7eac0150022004c49982151cb6323c4e94e5b9cb608d27c1c02f002a004c00880331f053e9e16b84929dc73ecc4b94d319a62271a72dc2e51fa934c671a8d310bb2396a698c01500260044771896d1ee61f344bd8b6912fa2edc71a8f6d126a407c80880f502060db40d5900912ee25bc7e389251a6218347d350098026004400a900912ae26ec7acc015002600447e389251f6634c47ac896e9f8f16647e35011802a004c0088ee312da40244ab8f730f9a25f45fb8bb71c6a3db44d4802517aa0dcc4dd843b191a2f4c4928fb312de23ac1fb87ed20223e52771cee31c69407e7b6801106e20dd4802c45102053e0e133822b1f060854802893289d7351c275824aa03b12f434086a2a03726840128321063e2c420efc45903be103280cc2151a8d405e1758464a02b11542298096975f03d45d750138c3a1fe2807c5910f35402e5d4858aa00321140264f7b89a613da71ace35138d3de68008f789c6b402c71a87bf0026004400a900912ae3eb42eb896f1ef61f8271ac7bf1c69402e00a8011002626fc805900f12dd404638f8ea8a01f0054009801112da3dcc3e4897d176e25ec5b4801300220054804895718da2c04475860d0e3e270c8068d31124940364d489a1004a16645e986111f9e10fc2208b18a0170054009801112da3dcc3e4897b16d23db401a80311f6618b449285c10b321ec47db837301ea3f1e31f85ce9f6f004400a80131f662f844924beb97d6237a7b9c015002600441bd89731ee625b480489571f6e0e044df4fb786f60054009801112e63dcc4b6900912ae0e144d98387135e))) (q (q (ReplayFast.packedGroup 6 0x8c58380ed12d2176c4b68c93992636f2240cd310c5a11d43dc8d3f0bb61f4c68a84810ff934fe3168d3f0ffa34c423a87b90bb23454240c5c1030e12026dfc7b90e5e34cc6524d3f92da34c423a878b1663008c32a8b309a6318b423a87b90b7234562a784c6966300443dc862d08ea023c4918b310b32249430286030a8a3b4c2924ca5898e1702598c0110f7218b423a89230f8a25f45988b070e56131c2e087b30f7218b43db817b0c0a24944df89da96630c6c701896889030d3407644758c5a1fe440a8011011a20046528b310ff211d44b88b5300461ecc3dc87b7008a011c047896d090217043e28983165634c437e896912b636f468a89329a6315042914ca5855a3e7263dc2b3063112061a6848112ae2fdc4be8c42966300443fc880108ea25c45a980230f661edc0458b310c7626fc7bb880e89030fa418d80cf069a255c1c0834488eb004423a848113d12cc63dc860516622dde0be815a96a718b465949a9903a26a24e7c2ab051526fe00889be93532d4c4e78425186e1fec4d482b50aa21cda5a9c4250ffa00445a98425008a010c491839506520dd41ac8dbf0c5a03ba5a9c425105610940c287fc93b718fc40349d7830212424e7c395139d274e0bf815c939f248c40d8425139e0c4c18887fb0022309c50881890ff9273e008881b084a2fc424a49c78ab6399a4d4c0110e4a008c022804713521cf43a1893313871a343e086c4935326bc4d48970937f1cf43a189e3126526ee1ac835d0762083a4dbc011008601145aa49af924601b6008806c93530044491893912520cac20d89a90e5a2c1c4d7880f17a618ec492815107ca1bcc5918606935f004420d832b008a010c21d8bd702f60dbc1ae8397041d26a6008808d1b2631ea4bbc6490882203a435c0f90c92173a0efc7530d59025e07c85cf032e044a036c81d194901ae1ce84491b7101a60fd831f068d00d61ce836e805f1b343f14025904621aa00ac6cd16a5004e7868b4e8023005400980111ee600bc01289af074e0e641d1896d12ae24b401a89d30cfe3e1c3858ed112dd00d60088015002600bc01289af0732255c1d1892d04020e7c4df83a712da3dcc3e6897d17ee32244948bb7006a273c3e0868d00d20d8c80a87610d8a1af42ba89770da901a60088015002600bc01289af0732255c1d1892d04020e7c4df83a712da3dcc3e6897d17ee32244948bb7006a273c7b6806b00d201b40ef87011b4e268404b815707c225cc7d9843893431a343b18f8c83bf00540098011160234c2036c011002a004c0178025135e0e644ab83a3125a08041cf89bf074e25b47b987cd12fa2fdc6448929006a273c3468983178a2edc3e08f6d00d201b40ef83e102ba024c07f852306f2085412382f913ae1d5c4bbc6f70e021c94580896e83bf004400a8013124a0fa431f8015002600440178025135e0e9c4b6839912ae0e8c4968f7304021f344be8bf706861ea47c387010f560d2c0588925073e26fc6448035139e1a3448489a9134201b44058807088210fc39e86f709fa148c2f685f30aaa05cc6f240318c76174a012c02f004a26dc1ca89bf00623f7c4dd8015002600444b98fb3124a00ce31f8cdc806300944db8f6d006200cc7a481de8ab3012c27d855909ed077e00a8013002225bc0178025136e3dcc1cd896d0f9a25f45db87eb12b60054009801112de1c7c4b98035139e00540098011005e00944db8395137e3dcc1cd896d0f9a25f45db8c9712d21a340ef897b16d21f047b687bb0b46249480687ec83bf3dcc00a8013002200bc01289b7073625b43e6897d176e0e544df81df12de13ae39084df88061faa0efc015002600440178025136e0e5c4968395137e0bcc7b9839b12da1f344c388411fbe26ec7718b76804b0054009801112e600940ef899309d6137c4df44eb840600d44e787c1005e3dcc00a801300220e841ce896d125a1f344be898317ee2f14723892909d623ac4b744eb88923db403480111f6610544bb815d0356068c1bc8215048e0bac17a8ebf0921077e0178f73002a004c0088be903be25c41d08f6e83bf2fa40088015002604147b981df12de1f242754025804a137e0088015002625cc08281df12de00d44e787c11eda137c4e18fb706f1270e0088013002a04140ef896f08b20cec01a89cf005e08ac7d683bc89bf004400a801312e604140ef896f09be13ae7d689da89bf03d4008801500263ecc4928f730f9225ec5b48fc6893b1e0433a41df88b20cec01a89cf005e077c24e8993160112760178035139e0cec22c81df1ee60054009801117d23dbc00a801300223de20efc0150026004438087150e16275c4b487570d1a077c1e1c6c91825077e34687570f8201ac00a83bd0d8e244435e8233062a354a012c011002a004c0178f73135200944b883a1073a25b449682010f9a25f45f98bf703be0d2c1a180d70f521a84351853909d5077e7b98015002600440178971074225b41ce892d0f9a260c5e2897d17ee2fcc1008973006a273c3e08f6d1352009426f834701ae034c0ef85970f4e1a843518539093a2c5c42688af11da130c0258dd704960b0c17f897f164a25a20efcf73002a004c008802f12e20e844b6839d125a1f344be890917e60cec4e183c30e02242c0088013002a25bc1f489a1004a1a0c340800f11a63f040ef43c38022) (ReplayFast.packedGroup 6 0x1a8a31cc085010e02243778df31a3a29243da8639149a348c2dc85c110761a3451e87c512f62da466746ef8c72293469187b50b8216e441d86950d26248c05f86050c121bbc378c6550ff118e651a86390de13f7e0ac83e48de31bc405280a91fbe19c2808c70b0d4140265c387c89fbf28d40448087010a3f7c34a90091a3a29243468a3d0f8a25ec5b4869312461bc43da85c1017e319c6678df2a01b183c3f44ccf8b32333c31f85cca013019c5fe4d9597ee2edc2048d9506953f7e68e8a490cf64022378cd1d149219ec7ef86f10d1a402652088290e163102378cd1d14923f7c31d80a9014e28f400287c5148a25f45f98bb7100e202c61a873d0e9229043788fe78caa1e82378c43b0f6e19ec4f08099134e1c0437887e90fd61a7c35083e902ea0a8429b83df1c1628a27efcd1d0aba292268ecc951a3935d65e98df29a3b33ec68e881f1489347669280a9014a19c431d8d1d100d344e31d88e299d305643044cc789b2235a5fec4ab098d272e2558d1490df18fc6f945bb86622f8c3dd85a7124515764e58ce90b92166c2ce87ab0f4e165c4378a3d17fa1f144bd8d251fbe25f45f98a311306305c5b48a351016201c169819d17ee021c0428089198e3ac46ba855d0e8a13c452284b90d9216ec51080cf1a2535d64f08099134e2bec42c8c9910da07ec07d86a3070e12e403480cf0b7533a64378a3d0f8a25ec6928fdf12fa33a451889cb16d2202c40382d30e7a06745fb89e10132021c04289a701123f3c2e68859099e13443e08cc70d8a3ac4115845b144220c41c28201015a0c841a34cc790de28f43e2897b1a4a3f7c51889cb13062f145b48a35101610ec4c28bed01ea1f04194837906e62ec410a822b06f60e645168a21143a331c025824d019e117c08c4ce990de28f40338ce897fb21bc51e806717fa33a63da868f1a4a131c2dc8a3497fb21bc51e80891a4a3f7c51a88070e7a33a427185a517f9272e51a86391fce21bc51e8fdf1fd2173c2e985970f4e16742678807101635d411589cb144135d639e8d750d871ebc3614fe991ce26143e24fe790de28f40338d251fbe1f14403897d12f61cf45f98b690ba6173c2cb87a70b3a28d44e58a210d9229143a08a410b7212e42638ce515e5272e4378a3d0f8a34947ef880b12fa2fcc4e585b89a270e1468949cb9462278404c89a700ce12e426386a3095608040fc8a25139628a41958fe18f821eea7efc0a9014a18ec3384fd58ea63f9c358486f90de33ea6b7c06500ce20046338aeb08363b52663ccc7143a3f546b785bd0c73186431c4d6f93c202640438085134e02242cb85a70b4616946f989230c7e2f4c7e381d50b9a110421f8d6e9fab021c0428089147a34942de85a70b4616946618df312462f4c21d8978998f02940518cc6974703a42de4b0d8d461ea41a3486f8f8a34944bd8e8d1faa2c345128b6913062cac516867d13c202a40528099134e19c431d880b0876110421f884f10de28c426c8d590d5e03ec7b380f5042a2e8c5104fdb895a1bda586c98316563f545868a4d103229146678c1e961b0cec4be8bb7145a02a4052808500ca018c04487e508022c046368c9708721c043068a410ce218ec327880710161cf421d843d19ce28a468c860107be056458686f69fab20744128a4d000a29127dbc4491f6a05ec5824fb5872a0d627d9c3130f3931a61008c6913213eb63df86cd074a1f727d1c41b06560f7a7cec7030dc10b8e1ba82e306e53e3e00f80ee9f070a2437e4f7786b60d5c0c38f769ef70cac1ab8f79882e106403a4f77857601d25e8c2c517a13dce3658b949edf1fa43f6871b07f632127b6c7b307c20f9c0c582ad00e93d9e5a68b691e6217342e987510f4e166c2ce8f669e632d345b48f309ec31a644854f598aa2062c03a4e438b3e390a7a4c17902b93cde7998633174a2cc420e87fa9bcb17cc2f6819902d23792799c7fd0ff2107c598442d890210b43fe4f2d927622ec6f186a29e4f1c7c65b4f0d86221232784c81b06261e92771c80917ca3fec1638afa9da700b401586a69da31a646f14ebf8f8e2cbc64f4e6781c603ac0ae4e618b463d846334e4d818e286249aca1d0032006c00b89349c071ee43d8837106ea06c40814df7830e03b26fac35b01862eea6f4c2f71631377624c8f08802300447934dd180223cca6e7c0111e6d36fe0088de89b3300446cc4d9b802237da23fc01108fd0dde00883769a9f00446fa4c538022314a6a2c0111cc134fe0088e4c9a6300446e84c6580223772046c0110119316e0088dce8117004404540438022010a4f4c01113d1023e008808e808b004402240478022011a4f1c01113c52fc60088bf098af00446a74ba580222e9239ac0110e69309e0088d9a977700446a24b9b8022319259ac01118b52cc60088c26964700445dd4b2180222e6a58fc01118ad2c1e0088b228f23004459a4075802201d2244c011163d12060088b0688eb0044590434d831605fc1f142659a6209942eb896c84cb0044316834d0ffa1ee423a8d150b82011402387b30f6e120436089330e02023402087c512fa2fcc5a581f5166201bc075895719da24b413282670f22122418c4b31802234c4316834d0ffa11d44918c2716610d3600887b90c5a11d468a85c112b6011402387b30f6e120436089331a62248c6df8187069a)) (q (ReplayFast.packedGroup 6 0x18e614e82fc8abb0e641ab41238882202a060c67d0d5902a61948e9281471c2c33f8c970d4202661f481f506ad025e0f1820e81130e2c3e340878e323212033c7250ff1018e51880a31492018c0438097149a019c51483f1146a02644d3843d0111029e31d8cdc814b05bc23340a380ce28a4031843d014a34940548a350bae37a2044c55d0bb22f9c4c787c9143a06f44be8987176e21045e38bd308ca14ec14f8ea8810f28d405280a306f60e341c08a1d144a02162ec8cf680cf029469280a9146a021452485d70ce218ec0338806810b029c04b806308b21f0c413876b149a019c6928a3513c202640438085011215742ec8655143a0e343e4897d130a261c5db8bed1082201c40489770662191c31f843b087e325442a8df3121a22b42d18603145a030409187ed0a76184c02d8e9902e605bc62782fc824702644d383e9080a100c1ef8b170e22324452040c1946a34940538655145a168c3018097149a202421d85d9143a0e344c783e9024632441ef4067946a019c520873d0c7202243a48331147a1f043dd85a70b4a330a033c0c1146a1cf4510863906621eec03387c11479019e053881f1492018c51a855d0bb228741c687c912f62da432a8a211a4a021c0428089047237cc3018a2d0a42019c4914a2d82b2319a033c4d9014e207c5248097149a018c51a855d0bb228741c687c91306305c4be8bb70c7202644d3808900ce0a245a386f90a461c045b685e10fd210142018fb91d51030603184590181288604480670b46169c2d28523168e248a2ddc1731d510306522873d014e349451a80970c7202a4052808501121d0c4138a3d0bae1ef4338864f0b463d542dc87bb018227e45ab40658c22183c58b4063814e28b44128a45104629246928a350c72021c04280890aba1954510863f1be6168c03188090e821d0c5208a3d0c06319c2908b591fc1018e51a8085010e02240538a2d144218fc6f985a30c92191c4118a490aba176432a88250f8a349440280631452180c6338159145210ec4c18967014e28b404b8a4d104a291451a8639010e02240328bd10ee61c043828a410a42248c2dd828917b901964f080990d49018e51a85a31306259c4be8bb7012e29345228d250c72278404c8087010a019403189a701120efc2218f2b10aa3dbc76681750fd61c043828a4118ce34640ad87bb003a1f041458bdd8ece1be2510ca35014e28b44118a490aba176450e8655104a291404b8a4d0f8a25ec5b4897d176e278404c8087010a269c044880710162f743a38a211be616644358855010623642238f2b1e4a3dba510c0a7104a29144038743147a238c5208d25146a168c30286030a422d645104c79803a056a510c6391fc1029e6928a35012e293405480a7014a33ec33a85d70c7629245108a4518f228b43e2897d176e201c405873d08761e8424887011ae131e65108a45012e293405480a51a4a19d480d8a350b46178467d85d7149228c42ec8a1d0c7618e40538099134e0e343e4897d13062edc60b880710161cf421e87a114521c0419887e90fd610142018ea90f7614cc29b87c109e2136451e4a21815202946928675146a33ec2ec863b100e202c47187430876290451e8a21145a10f42dd8a289443025c52680a9014a349433a901b146a33ec2eb8a490c76176450e87c5101610ec4c28bed12fa2edc2f08a31014e02644d38c79092612441bd83e90fd61c6c38e8ea902e605bc08c804b073a288280dc0a9014a349480d50218c92202c80fc19d0b9d31e605380a512fa2edc3f68c79101535562208d549bd32eac33842f185e237a280cc43b16b93a3e2d487ba9a472c0477789929a37177c3384ce78e3a1fac14e8772995b0e746b04ca98ad23a3a5b5cb6916d52ca62d58b28992b278404c843f08822bea606c43f18192696025838913493246290901896db1c0404b898f14992d660648d1b16af0cdc4914aeb87e21faa481c40308c920b62ad85690ee1025e0528d230152025c40a8a49103232a431d8671148a18e4043808500ca0224033863f1be61f144be8bf3105a28d42ec8c670b46180c29084c719ce170438087f30de63b545758c911f461eec1b387c106ae28f40fa8b4a90531484301409799f63254524809716ae32b204bc0a9014a348c33a87fd0c76025c51284252041025e64a8a490152029469186750112021432787fd07d2178480f87010c7633ec5ac8a350bb2168c50e8a310f9625f44c1898517e62fdc5f68e2b1b9a2da478b87010fca278404c89a7105207ec10186d70e4a32644188a4512062f742868b6d068a1eac40380970e8e2bea5b6c92f146a02644d380cf01ae1704426861509722db2811c2f908d9325664a8cfaa043106c5168cdd1451407e69187f884af1b1435d82570da9406e33a80850112193a6b7c6830409339e69180670b4635bc65241239482021c042806512fa254440489390876339c5148d1902b20f7c136828d0dc607b43428a3d0f82048a661c92309c631aa091c97906e2048c0814ca9948a157440e880b195228b421e8a2908761f144c18b2b11c629043e18a310bbe16ec6108a3c8b770cc431c87c10f7616ec6618978a0330a2449150158e063102809c35b017a2eea31cc6391469347614f8464999f1c043b6880107d2119231cc06717fa18e241dc37904ae0dca377c7c5165e) (ReplayFast.packedGroup 6 0x4426115839d0d9240ac656510785b21e82882cecf0d41440e2288c0306520e54227903b06e944063b18761207543fe3ae875f207543f63d1879b056a0c5287dc52120fd414682883dea1f30ca41cb8d60a1ef0be46b250f58306074a879c329072e436a73ccbc70796183473c431984d2099c1588318a1e31a443478042a1df2eec07790ed80de083a5f7c38f00961f345f78114a1d70e3c0258b5aa1d315bc27150e78bb242142de50e580a204ca871caa5152a2b0c0358a6ea1c30b5c18b434d8aa2205c1a68491030a01d415783e307be068c19c861d02b90d362a882b500ea05fc1a683e105aa0cdc18b87250519437e37d86f703e20a2a7e1c74f1f8543761cf8bd49e131b2478450db84561f041ba50d98846108403a50d5a1aa181286bc5a318ce435630181510a3201d2765c40111be264c7e98467160231b414f8ee302de3b2a869c7b50dfe262473f4d97883a365a868c39706523dda867ca5f071a2aaa0d4c679035219ba866ce0304460112861cb9b2186432e3fd87f90c6a373a864c8171b35431e1048356a18b1ff43fc90c38e5e373a5e1c9910cfa2f0a7b7c74310193c964be8bb707ee0c747578cd480cb25f45db8e0d00ca3c94795c74516593c962228f2b1e4a21547b740659c1a25f45db8f2b10162f94322885515f601947b750c18c222c6285fc7a9079142f61428018a1771e5433950b987ca06b40ae50b788a6006285ac413082201d2859c8012163107c857c41d00e942b63da8b470df211d415d85450e753cde40c8f3699ff19fc64b870b19fd28764418a1c9c2b1af470a86c0a15711241b850a98c7e34424aec80917ca257268ec2a51a390a6e150829aa14f09f41ef4f598eb21d6c00b406380c63d627b6c0631ed93dde0318f769ef7018c7bd4f3780c63cda799c0631e6501b6031806c8023018c0084dd180c637426e7c0631b9d36fe0318dbe9b33018c6cc4d9b80c6366a23fc06308fd0dde03183769a73018c69c4c5380c6314a69fc0631a7d34c60318d3098cb018c6324c5b80c6316a00cc0630031005e03180168037018c00d4c5780c6315a6a8c0631aa12e960318ba48e6b018c39a4c2780c6309a699c0631a652e6e0318b9a966b018c59a4b3180c62cc2591c06316452c860318b20963f018c58f4b0780c62c1a3c8c0630f21013e031804e9673018c59c407580c601d2244c06309111206031848088eb018c23a49d387ca0f7c0d689d2a14b080c5a582a50685428e0318d45002e006c00c80470d7d428603186250c4201d284fc0e9030606147a787b90b7904e6426813910b1404633f9010a13b0adc108509b80c6013c130509986fe373284bc0631b9e1fec84ac2b906b93a86031801b1d41424e64c8b17063e389a7bcc0631ef1424615b908f831610d2846c2bb05720d7a845c0e507562842432c865110d422603184810df11dfe28a8602893b1dfc24e4ea380c6006c751502b80c61f041ba86c120561af2843c17f2079367e0da8d9ea10b018c315862f00e9420e19a801d16aa0e6c05e899ea1031884304507f8dfa1bdc170828aa0fb018c00c8017003624a283dc2df051510b6031842d0ff1353e03188171a9d3f363de8fcc805f0edc410802e99c333842e950798aea12b429150778042147414650758f7a1b2c35e507381220254838c4e320df007c081503d835640f2836c18103a541a60da9068a0d719fc64b870b1a5a1d3c3508f2702ea0a8441a8b1712622bec3228612a0d306b4302506782a20f92832c8251f65418e2c384c109e141860e886769f7717c42f6819b1f752bd633f8af4a0bf0c4424a505d80c61e743cd83110b262e945908802a0b706c406650598b061e6a82bc005151541561548314a0a7018c32d81cf184e1e8262ec22718b9414613686e2a09f0894133504d84661af2825c74915113e660f18f99042507860f08276a0931924405819d0ba9411e27e86fea08b150c2925043840229a2820c60b0c0605fc0ad503f8e2a2a7281ec0c502b540ee03180171b7d40e633e869ea06f089c1b85035830e10e2819c3a520630f9c0f58234a05f018c00c801b002e25ba816c7010dee3702815c1b1167140a61728d4580c635121a0c33b0681035611b80d49dbf1c0c76f4dc78dae371a7adc70f1eb51b0e031817b00e91afe36186be9d37028474d4341846e0d0279cc03f1e710f1e19d83c69c6300f47185027870a3e1a4fcc4ab13f138de4e68e369f3b19fc7ce4e2786fa389a4e3c0a1138d39c601f8e709ba71a446e94f838d2a3e0a7c9c39d1f2539fe16e8e7e939f07944e74e758d1a39d2812c0630032005c00d8932a037018c00c8017003625c27f6c0c51fd940560318017003600644f14fb994f208ac56d4c0380c6300a6a2c0191a893cbe20a87fc9d9b320c1b84e99866e1eea749c04b0712093a6f4c01d01d934961948bbb202600741714d19803e056a67dc3f713d9330e3df87ba992b18ec5ef4c9181d22f9e1d7835a974f0e5c1ab4b6d87ee1faa5acc5db07763c0a5abc2a1053a091a526c215174d29262568926948b07941074a418836200251ec2890df128d6111837094632fcc5fb8e2a945b119c23682c505f928a600e81e31775075e34181d70d41289633f901494431d4c40482cf0181287645b834293c3007c07649a7911e087a4bbc5db1e5d248e14f82a508d9))))) (q (q (q (ReplayFast.packedGroup 6 0x31b45485227a3aa489c53e526381fe40ea930c9830e921a145958b84a23f1f0488f87baa38f09b48e3525f99ba39b4403525d9c621aba08ec371023a0de292dcb8717094966549843d1545495e2ec8ba2a4ab05bc236524f8c0e493c0ad5253988a45c2928c63b2497201c405924b23fd493e2d58602a49b351481d836ea4971d2491d52498f8a2dec27d524795322db454352458e0a1dca921d1f3100d49062d59224a47f2a741e38a8aa47b2a6c1e38a88818b0314021523b953210f45545239836606ac30352358c9a48d430352378c9a319c90981a30f0a1e1c33a5235834619d2919c0e70b793ff628f8ffca46309ec18182bc9cdb39b45564ba786522e9a917c2b3086d48b628f864b0c0548963dc87b106f235149128044a0472aa48118a72a4570f3c1e582cb04ed48a626c86b0a44f100454849e9873a27a26d0c17d1b4148963dc87b1045a0de24ebc18713ad488e037814f011a0a2a90ed0151ba6278a8cfc0bd00850a3e908828ea103487456544338dee0b8437e428fa33e0a3c21986ce9ed3005c817902500323da283fc20703e53166048876689972a7466a8a8a8867369c34684331e3e131c90186f7210201c43b181af23f510ce3468da718b2132c21980730dfa3b6c85e907ea33f48449114dbf9b7e089c1b883790746467a911c28f2326474426491a9224a06bc26386cf00e240f468b9206a44308341ab521f800a2ab290ecac7000a2b0a90dd1a9224a48342de428fa4220a3a90ccf1f1db5485e1fb83ce99bf1a5485e86f8851f47441478cdf098e01c403985410992480c30492151db6372400e8f590df60a2c2de83091fcd484e0a58155242601d2890c37906e244840214cdf99be0a3a90ac603241a182266fcf1f0da61d5c66f52139cca022a147c28f2423168c264520f86e60dc4021822d207548360d7918aa417481c369839723b6094c1b752078f821eec3598378a29725f45f98dc722950a3e90191f92326131c0388073051d34d63af830b22e10a3e3258d350c9a18ec90386d30c1237248fd801d0612089c1479209988a0ba2903c7c10c1240f468b91fb04660de26dfc0171b7e35141bc52058c0e19c40d191a2a4073c7c263854d0c054806550843d156147fe54d843d155547f61008a8ea3f7005c0ad51f98c3231628a2c201228947de3f68d2d1a8147d640491f3a3e61d0c3a08ad6a3e72b643a48adea3e316a42558cc2a39f192c2c04cc38662330a7e8c45306623f428c9d1930c32473a8f7c5a9095647b61988fe0a3d70a0437e51c9865647228f4c3db0c15479e0d8903aa3cb2a7c66a8a8ca3c72f1c55251cb8b52472a8f0c7bb1abe0cbc04551cb803e14848e551df8c3e01d28eec18903160d728edc3971821458e1949162a3b32a541e38a82a3af0e6460851ad865246b28eac3f707e229fa883c2e7220d474e11586c498eb1c2c63a51d18a9a131a8e5d1cb0c15473e8c9854d0999463e188918ea39b45f44c951cb82fe06b40ad51c99ef20d728e3cb5d0df136c62d58db1002d47160d6808b0b5618128c2d18515d146c659491b10c05470e00b857719d316ac6744b6380962d8a36dce6f15320c741fb86db16d947063b29014a37f2a643a18a9ca37b2a7c546831d079546ee55083c7151d46e67278a94a36f0ca48098374804f009c4d651b595462aa46de8aaca3670c741f583caa36334d4253808ea35f410c53e51a38b46468c303504ba0962a1a8d6c395133d464e8c9843b175646a28d5c70b131d46a62d191a79e3e180a8d2c3a50fbd468e8c585bc9fcf194c7f351a1894a138a8cfc0c502054676571919b8e922b728ccc0170045464e21d9192a32f238c0115193975610cc8c986028f9f1f3c3dd51958652312a8c9c5a9099146462d485ab011d463e40d87a0a31b2ddc400518b817e45aa8c4c5a90b5602328c3cdc10fd5461656d800515c9279626484cd003e27928c1c547099946062a387a0a2ff01c40398434a2fb24ec34f517b8f42151c26351779b8245da8bcc28303e545de571870315cd45d617382df0df145ce53c8a9f01aa2a328b8c8250f4145be0028a9ca2db0ccc8b180eb041601d28b5c17b02b545a62bc87a0a2cf459c573493d863a24f28b3cc9f15c545963828d64a2c743648b0c39506ad457e26c8b90a2bb1a8c6e38a89040229d28adc3ab1e9d3a7674e8ae0a2b3377c3e6515795c2340c56d515587620d5a8a9c6911681454664786b109b22ae27b1cad915be453c3a48f62a29f2b6426c8abaa29b2b8c8a5cd0315b9452611181f2a28f289457151458cfe1bba8a1cae711c62b8a8a0c41f00e926fe4df87430e8239d4499513f86f60dd289ec7730ee21fac3f4858702ea0a74754513b8a663aa289ccbbd0c0544de2a886f6a26b01d428c8c5aa0cf3de48335133836206ac1f3513184020df41255061904a4182804d009018144be19c83e6905316a4414512d84321d2e3a586ac90b7209442d512b860e44a62278492a24f10ac39887fa9fbb0cac7ee51258b46398469a86088fff1ffc2e0504f8412413a891c20d06bd37e609f8df8a24303f41de511f866a0ccc1324ecf92fe1c0c767511d87ee2db446683caa2370e7c1b75119916628b288bc5c1023e16e2328c6550ca216e288ac0ff06dd444e29086f6a2231004233510f87460144096510d873a436a885c44907c1) (q (ReplayFast.packedGroup 6 0x395633e8b8499c30c4485a82bc93cb42d41f144a7971e136467043d5902e314a0f8c1f10a9a186426641f183e216a425383d50c0524b61d392388957175c26443d5925a07c425384ab051e0f5472a8dc9094e16a404889e49cab16a42eb921a81531efc0544def8afe1d926e4c64b0c9a006a6e2c32b0f75344e8da8aaa96ef2ddc6e18a8896ef370c7298a7493cb2794304492d83e247c41eac3d503e2129c2d48602899342ec33843d583e2129c2d4801f07aa13243048edb23191e5e29d87ea899307c425385a90c120f54255828f1db6464c4968797097218ec8a1917709921f144be8bf3176e1fac6e18d408f2f007c6e4817916ee1b54325801b060e1e5a496d19303e20f542d484a71db612ac1478609003e2ddc6e48179125a1294928864b00361d7c5eec7c11dad24b6412864b09220c2c00d4797873a122a1eac1f1095616a41ea91ed0d9d180654185b7840229ba2b8c801098a42ba1eacf3703e212ac2d491ed07a9132672a8ae087ab1b3c0f884a709560a3c2d48edb0c120f548f781510c7612e426483e907b215c47bc84c5158a23e48a6457189720fa43cb8785232616dc2b890b48b6f4a8c8ae864b0036089c17444c9a326132419583df04da34ec25c85b715d22b8456d8dc70e161d2449b894f0dc516de19583df0c7612e42db84c5158a452c3e245b780ea09e4325801a89931e5c3c2919309721b4c325801b099201d42b8c4c50c7620945628571100e412c3a48add08022aa22b8c80711f2466a264c27925260af21eec20114f10f561ea91ef03e10f5e2b8857f0f410f560f884a70b523b6c31d864b003607c425385a90c1205448c986d306120f54184822724110f5613c82e1230201d2147c5a91db63ff4219801a83e3484490183d520060a3c90883d503e20f746ad860907ae18048a9863b24860f748c9828f0b6e48441ea81f10c02356c30483d702a23b6c67486cd098e132403985470872084c410892d0afe45ec23e8cc30f5e07bc1b8492d90424a143d78def01da175c2de46019ab618ec3008bdc83e30f741ea9211051e464c40081f123624a8419b90a683e3356c76d863b125a2f7419b81ed07be0a0c0f880190af615fc744924297bb356c67484b90bc225a446d891f12de008c3a087051b8a2c9c5f9895b132a258c89e492d9ab618ec300833707be07c466146018d8e4a721eed211234e0f548019193051e180449683dd23260a3c30092111e3e33a4954868d24e90f764008bdd23260a3c48b83d524223c7c674860924ea1ef434683dd0df92f768c9828f122e24b61478f1f19d2010c0229211240618ec263807300e2464c5ee43d5a4a624b4908828f23263c7430091c31a260f5437a8ce90c12023404783d90ece1bea689c92d2386464c14792531e3a180468986f51002482e67492749a27494c9088ffd125a470c8c9828f1e3a180468951c3851e494c78e863b2422470c263854124161822300cf830c02359a37ac7b70c021bd28e1cf1d0c76494c1479193122e131c03880730a8233a4022804317bb2f743d78fc98f6e0de25eecc452269245e19b891687ab4aa42a092a90c02359c7fe863b07aa0f9c140828700ea061c7e492a723850f5619c83d5011a2f72689c63b24fa18041f087b31a254aa630483d90df9359e19b8d66a54f06cc0664f1da4223c743015253a54e0a3c79b9252a53f08841745253a4220a3c9548d5b1db64a7c19b919324a60f7c141864b0031494e95392ab098e151c03985b7051e48449548d5b0c12054431d84390626494a955c92d0da54aa69089202a2bb45644be8bf31a7645748fe86a2a54f24b436752a584460dc412e81f2a5472b8447c8ae8a543180c302854102a201d294fc92d24220a3c8d8863b1ab64a7667489331a0625a294dc15707cd4a6620e8800a52f0ce43dd492da42224b41478e998d1a47b2689c339004626fc403492da4220a3c6898f1f0b6e1b246748e99097224b2689d211051e132489281591a263a663e086911d314a562bd857f0d8945e619b869122f208bc00c528d84fa07ca8a2c5ab0f721ec4946492d92da255c496914512d14a4e12982e8a3fb47f453d51c1811a023c04591c0a5231d04573528f904a36ba946c04500860de293dc9510dc5481e2008d849acf0a241f345b7851e464c19584c9240e15342db90a11ef2359c8e452078992481c2eb8f5501c6464c2d192571e3e49ea945c32b081e456a905c3d9188a1bea903c4c90b46481c14785b51e3e33a4195919324ae48e490552898e162aaa903c4c90b4616f40718ba3051e0cac8c992891e3e48e49034d1392d246c46898022a513168c2de80e317461b3c78f86d3009e480c76d864b251202341cb924ca5130cac10480190506088418483df06a60982930cae915ba2b8c55f92610f894a1e0fa86a691f323e46e35285803245e46ea82d70f414a0e5108b18a503055c3268606a4ff46241465179a2f2006293ec6f708661d9a93dd239179149e66d98ae2a4ef168c90a85bca4eb0234047808b1ed147e61198370851f0a3c26485d71eaa47e42d192739e3e48528d1c595012615c48d15239a472040a3eac7d5074e06a2938c5dd17f549be5398aa913222a1a936c329073630443dd81e9133d49ae17c8960a4d30d741ab83b301dd345e3dc86091db6345a933cc6f0fd949963f691d514fa) (ReplayFast.packedGroup 6 0x309c394878d0f1618ec07685a321424a14301817b1e3e3ec2076c63b236209fa060c0c103e218ec0e280ed159507162d190a1250a180c28c86c31f6103b63e280ed018209ec0e2478591d632120e2c93303e218ec97091b100ea1e144bd863b152a25cc34a825d038a052c26486050b2e1ec43dc85df15060c7444188cb0cfa350c91d427b818209ec369425d8d2a466c12e80189267008434990fa84f707c431d92e1236201d413d87858b564ada13dc63b236220a40f892e100ea25cc13d87850f0e09fe3378675039a177a13dc69523360cb41048cdf038a13242ef80e517cd09763ad8cde840f209447d40c181da18ec06480c082ab1a4c29084b7197a316a064c5a300e618645d08829246e462c65240c1978e03b436987c501820c3c037863b12f6081c2d58605245a40f40aa80c923f63d6413d86f90f5e3e4c21882bd04a609741ba42078c7620a4187806f040e209413f86951cca466c3c3875b0cea072c00c427f92ae022c4948933063a056c33e88830b2e1812103c43112e6081c13f82bc818318ec63780c10f8931be106830f00de01cc1d4882521b24524669923106be36c407740c193062cac31d882918de25cc34a827f065a399483f873d042a2024060923a98df08342d58605017e476a5e3c0ed0da618345e38acb18de1834187863b24ca1fb441283e919021a4c29091cb233610cc24881cb003532063069265061e46d40e5866519c245c464087590eb600628dac30f0c1a499441287ed07d23e261ce849499c3072c3328f5922e1334e1da8f88990324a466a8956978f31bc36980ed159608341878cd3178e0af4349827b2336338400d4bc7841a0c3c31d8cd3057a09fc13d8bc70b563204305851f002e33866709149904a072c47d4ce1a3c62a52640c32f25d52f1e494808b011e01040228bc704c20ea480d40ed8c7603b43948c2721ae05443e2897d176e2b2c38087e90fd618341f492a298e705448d892a304bf060c33a40ed8da6097c2d1863b1902178430c8ba1245a2ca486a815102ae0a4497e92ff1266236c4ab895b123e25bc0768971070231cc83340ed8c32168c97e830f050207c497088250822338412e849503a203b465250678cfa2c041c08c6d0e3e1f1c754898325ba2cac4028b84a0b710ec1f34f8d867246d482d801699031a4c290919b1f1a44f2587c32b20ce01d212fc1f125c218ec369825f161e46c403a8829165243540a887b512e60a246b390190df12c3e31d8281161e212c6408b2912e61a54103833722914bfe34a8f8d003132063068acb154a3204541425f83e2097c970c59325c1097e97f825b04be3dea97ec417061e4bf297fc32b1ef24bf403a91b102a220a459490d507ca1ec41448043008a2e5a97ec281041a0af2675c32b1ef233aa8f4cb1f155d444e19885a323d24bec88987590eb63a840ab8efd2509444e632896d0d26444a8f4c45508a63a8428f875923d21bea632c695066e319297dc33923694be645d8eca89bb1d4426e86aaa5ef11542298ea0a5eb3adc41f84eaa1af428486b52f3a3e201d2978c32b1ef24b8a909c09d013e11aa8b5cc6710524b247d8921322d54bbe39288009d47005c7515141a5c6365c8a052ed9b9e2002975c0bf06b9452e613914aa5c70f841ef815125c54ba673b8809058a0b3c123498b8d26262a973c2190ea60302972c53b0d3d4b8e1408074a5c31c9c28c92df8c36154a96ec987108225f45db8405014a1fb27decbb717e61c7c7de9038a5b700fc01e86aea5b3187440c806692070bcc4814ce5897233940f84a4585562912468c83511a23214403880b0e9a3f0c705844108154b5e30e881921893a2e2b08fa89b8f25f44c18bf3176e2cac8088dc71a5a325c5c88a211cde0a8429b81751d15028e5f98bb701454b560d1817903a545d6198844922e94b4e1009010a38725445db8d2d23862cfa968c0f517614b3e41283950b261e642c890d922061232966d10306e54b2e1c5838d149d4b260718fb0a58f2a5449c8aa4a58b024c3268d3ca1ef0fc487b52c381fa010a960c6870d552bb62d18aeca57f20b42b28965128e2e42465c97d176e2fa41fb8b6d0e02232a95eca9315322a746498a9aa573022c95c52bb8c76356295cc971011a0e5492651f18b4603ac8f852b7829e18128e3c837122a14c2465c8cb238e0f2295ac3f7063a0f22959c385071e294278ac2191e2914c627b84f90a62162a408c64910214ac60de8b18a55f168c30c9256a55b29d48af8a6ca55714ec75452a9868239ba953c3e9097533ae1f286f30c121ee467552a3a1aa181c3dc86f307c94a8620882af07bd4a7621d91f4a52742d4885c33122154a168508c66a4eb12dc046525389b22afa928c58f0f41486e20e8b06a16f115485b52118c76340a7efc3391fbd482619883e4a3e342842e051ef8b52477e302860302a2145403a51c38c1a13f430151b582b22ca477e91b0a2eb09b41ef4ea1802e3a827c6c75b1f1935f68ba8d7ca363186c8ef519b8a3e1d6437b511b8892446a8c9c6190b71463677e90a0a303215445682fea2f71d4c3554d0f8e92343a8aec51b0035453666d83e505be0a328a5c6d900e9450e51f8a0b13a23b2c571513d8b52006c0ab860aa1772abc2008a8ca15f0e7424950a78f7217e477e4ffd8cca124278eca8918da2aaa76bc591239d))) (q (ReplayFast.packedGroup 6 0x30d426c8d590f8a03d401d897d130625ec4c38bf3176e3ef460b8b2b1e622104615810b12da28845c88c191016085421d819d06de00d40418afb06f60e5c55588b3162e412c78e84010a6305bc516414f9a062ae2085c72118820a843f54109866628d205bc6d3016e03040848a9f100e202c66e873d08761e5455741098da602dc55e8adb029e18642d180c9018224cc4658a8d09b21864574867d186a291c50982370ed6201c405873d0ea610ec13f85d90cd6298c55790bb06fe11044278837010624c448a88b30aca237447a89190a6231dc2e9810b02121eac516872113d9159657485e117e62edc7938c6d1602184c380816122261b6c03a40b7816e0304405843b100e1cf42b2814f0da61f1441f877f0f2a480241fc43b0f2a48ea3bfc9831656305c4be8bf30192202c21d88070e7a1b5c11b876b0bc219f461592db12da33944ab879512fa3ef461a898710822edc403880b05a6270441f88eb0efe2a424e0ce4514f9255e30c85a30b723ec40758c2700ea45ac36dc30f1fcd05560ce8d58816f15940a780c10da6032446585a30c3224cc064815515ba2a3c5258a1713ba18643b58807101630d439e8753087609fc2ec866b0f8a2994558897d130625ec26c8d59070e11045fb8c1716d217348e380b710b23c5c0848069106105562d186191266032411b876b0bc2201c405873d08760b4c13f85d90f8a25f44c1897b130e2edc5fb8c171656210433581551476281c4e68a8714ba2aa4475838718da2c0429d8ea90db6363c3d58b6a82ab2edc5f9880710160b4c39e80c90ed619f461a8fbd185625b44ab88eb02a925b6050809b09b213e20aac43b0c32168c91680c90bc20cc497183e90fd61fb43808ea902c201d40aa82811dfa48dc37c87af1b7d255e33e92db087608dc5118a5109b2356460c80f5033a085404191c7006a0cc4459810d021629fc97184eb07d228b2499c1f11e3e3c6c61348cb81da24ca2b2c0c10da62afc4ab856515022a4c55b8a2f13f6270436b8c351195255e369814f0182255c5408abf156e19f40648be70f8e25f45f98bb71f7a3394475896c97cf2a041c08aa306621124587d0b525c525b630c8a81157e28bc4fd89c1046e1dac2f08c35100e202c39e8753087609fc2ec87c514ae261c1c388410db62a8c335c313104a42d4248866b039e452a36dc4010db5255e07680c9126742849788b0f00ea0f6c8f88ceb03e1053e0a78ac88f2b0e7418980c9104a124c24681cf0396074403a914b009e0adc2c88261044e35120a7c0c10da6053c561879515862b2c36b8c3513fe28cc4e28a951506232e3e2883f863a0fdc4be8bb717ee23247de8cd51d66202c75d8e0b114605cc0b4834903f648aa3cacacb0cfa08dc3b585e10f8a25f44c1898717e62edc7de8b2b1082288461a880b18564b6c519884b15062a94475877f88020e0436dcc6d08823aa4142c08302de44620a7c14f01821b4c064880b08760a148dc45659526032466e880b154610ec142c3130752209486c848c829f0304405843b25e2032639381f125c1030606080c915c2053c564425d9eb620fc475414f95b61d245748abd119625145c740c981822ba431d86d30aca168c36d8a8d0efe2a7c18e80c921424a144148603026e146428f80750296053c750896d0eb60c24142929f04ba10ec380911c819318ec064477f8c76435c39491128db715942d1863b0db6428441486032406146497946db8da618ec2b286db01931ca406446db81da435a2b2c0c11591134e39e893881db1ca497e40c1818234ec36982370bc203b450b8a4b15ba2b8c55f919d0f8a08864be898312a22cac6478b911cde0b3c2b28e7109a6068442c890111221ba40ed821c81db03b406086d304421f1213fc5a30b7109ee20b820d06560d5a110c5a31a7618ec4be8bb704421c043f4860d04f61ce42a2860284f725f45db87010fd62fcc35081f504f6232c13f82bd95120fdc54d427b80e64342110c97d17e633945db85e104420af413d86db0e16491c4be8bf30e163b4c5db8c9712a21d246e38e6f0dc60f0451346db92fa2edc51f89d115ae2ae454d8a891d661e541899067155509ee850897d176e2fcc8f8807504f6404464b81f5126509ee7d880e9130e210413d82eb06262aac8ff90cf1a82119213dd2c90b4618ec13d82090efe25a215ec97d17e633941108951176e2fa42f08291061e255c3ca870b2022325c0fa83e9057a09b4371904b100a1b6a3cacad715722a6c544897d176e335418e83f71f7a274451f88c917ee2f9c8338ea90f2a2aac6c6816906f60e1c1e58a5f08763e2a4abc97d176e083413d8c9712670fa45d3427b95722b5c4c18b2b255e013c26c8c19042a24ca110c97d176e168c31d85e111962b5c55c827b21424a14594860323be05440ab896900ea14fc2888019061208844ab8a8911d62f9e4e88a3f13062cac4be8bb720ce2aac8b88bc78e7a2e124abc2091f6203a40278933872e098213dc97d119609ec13f48cb976e2fcc2d1863b0e16470c76987490e9a28ec503906b156d09fe4c18b2b12fa2fdc5db8ad715723ef45108a8913a2282c51f830f052208dc2f09067155610444128cd314be0e1c323864909b2216442a8c19112232142048fe5043909ee20b81c5841a2e9a076c0c10f8a2b2c5618ac5146627146e340c18182) (q (ReplayFast.packedGroup 6 0x1f527ccc7bf24d935ee81d8f9892eb25d4108447f902a11fa1a6c34d1af5108e211908a98d71f046354fb788323eda893c819224e2e948624e0f8e9a383a74dced31d353a560508e949b0720946c14f8d82b23e32771c09f1dc5358e7698d6298e701bc63947d587421f527cccd45227d25d64ba8f9888ff175c23f519b872a47c28c0c9b92335453604f9180a15b0cac8a6505386664a927b4c01b1ed11fde14490ac869b1fdc1a6465d8cba414a84bc073212d422e037908a9de70cac77940d5867603527b2c01b1ec9488e04792b8a38b06d48e2512d8b524902887c685225904be887812ea0bb209482e4cfb863a33ea110c30d044147e63e091f8a42f0544911518f8e62463a8e5c31d242d46568e5882898d71a44635512b873a44aa7dbc3291f6d34c634a8d3084ff188c13f4e8b8a563a2a83bc39523293ea604a90769e9314ac7d441a383463d22031c2bb00c5468e04e809f08d9401e057922a91a3401c8d188d11a9e205430e8c8116121fe46a5848102fa060c264c4c90c0d2346803881511a148d62a2873691a3401c30e8c8116121fe415d83771a96234421751a3a00e204c8d1861d00cd468e8038b1f2346204c30e8b090ff2352c598818302fa19d42c88d3c9963167465852318bba47ea902c81f22393e063df85dd1f0147ee1dd87e2a36b10cc4e786fca00f401c5654e199046177470c511d8f7e0e6c3ee5007a102401c1d08a9507360e9491845c78b8e2aca6c1c31304d209ac0f1909d0422125415c8d82a00f097c8034f119e223b2a701c0ef06b20d6c8bf91b497770ca42d585a91c0647ec5dd40ef817e05ec07745498aa215243d248d182fa060c69e86070ada19d2264c6750a3e16521bbcb090c3a39a45908b330a9648d4927425f816e132412f83a506ed097e26480b70da2204c468861d04be1fe2640c8150c3a2c243fc8dcf0a8a152c91a911c86ef205430e8dfd19020dda8d1c813224e2c1c86244c98956132405b86190bae48dc78f81f10a9e468c90244c989922b0a90cc48f092a113c18b514b99ca48da264c0b70992168c30c92372432452a62cc09318b149862a8873aa48f07c491bc5a30c32175c2dc519980324662916c56d0a7e165288cc2b105660d72264ca35095702dc2558ac3016e12ac56580b7095602dc88c84c9245a2a5436692309bfb17746fe5231938a28cc4ff8a6f15062a944c8837d087a4be2916d119016e207c3668d36a407239c45a4d378f7e2ffc1cd91e90bba16ac2d492031a49132654a80b701921b349168ab30bc2132436685c789b219f44e28a3313fe29bc541860114b20c741fb83831a6e34bc00987210e3e22dc45f8ea91ece220c5f680d702de171c08944c987421b3402881d10bba04cc09a84c901fa187c078522d875a1efc8f4916324e216ac2d492039c0647ee0f18044a3e30ca4881920ea3d30e6c6af832924da1eec1718693233d446605b881f016e44642d186190bae19bc2dc878d03e14466561911923d1457e49b8b4d22bd47a65528a9523be24e288cc0b70d9a12ac8f48ac28957168c30c8ba10bae12ac88c85bca3d32b2c5598d3b23be2e144a28bf307421efc562901103ea18049388d24a3c7006400b801b12e5477e3a48ac4a10f180c843860aa37315e429251b5856e229e0be80748583119423382c10322229a8d4c53725c9469e33e8a868e7f1a1439f519b944e3e928c6c51f1311462e28f89dea2d7122415684349ecb005c00c8f64a2af0ea4104835ea26f146489b514ba352319a8a4ca9d15d62ab288ec0710aa2493a88cc1a32315444e2a1860aa0fb3ac41fb907c98cf319c8c58fb0a1f70e144d550d1947641fe4b68a2ea0d71c3c4c050698bee4632833cfb1133e0d6c10590a09f172b0c72a8ab29eb3073c33a4f1da3aa1faa147c6930a420a3a78dc6f90f6e0f9a732c7b306b1262e2d4898a9a7f3cbc69f4e458c46168c3fe87f90836373c2a78545242a3ec26e3c4810c5211d43fe4dbf8b8a201a6d8ca7d070e294a675c2811fbd338615b82b304c1337e2408800997b42348504c818b5216ac8664c6f851207ca05bc0b70d9d30ae34a81f297cf0e045284a35958e001456549ed9a661fe24abc39d08920dba499c0b301b1234640c8b0891970cdc946484f866e0f9212fc78d04be2cc241fc2df07c11e5618e88828f17188c5cd80670ff22cc4699817d224a3ec23bfd0b50896124236dc01d01dd08861d4820d04c1042e66c9296816f02dc085822115c22b6c36d8a9f0e9224e48f44221821602dc110863b1e6e1594591924a8acb18ec5618d031589088605b861d04421e54561422182161b6c36980b70c3a34ec11b85e10efe20fc3a485650b462c8c63391a706ee3ec43e2878b02f6462c4c18987100240f48348b2b10820fa496d8c8f1a060854110836f013a027c515837b08d915962f087c50e92260c59592db0aca340a41fc10b016e187456287958b4620641bb477f82161b6c05b861d1a762a4c40c92d715020c743e2897d1216165c1bb46db9e6e02da335c8051ca915965198220829f228c48082c90dd1042e96c80b681830fac1c08464816f030405b91570ed61b4c06080b724c234ec0a78a3b140e273455b8ad70e161f14620897d12f62fcc5db8b691e4e042c6968c971e2e05d44688c8503f60cf4588859d1105053e69d8237029e) (ReplayFast.packedGroup 6 0x3e2e2d592969eeb011402386c095ff138457f4f6f86562d027a5c5790aea31aa78dc33722a5232e11888ca9daf025404985a922ba180a727c7bd046215f2496c7bd046231ac4bc83710af224b26c1cc650ec6006269bcac719b31d045624c738d7a08bc0f5929b214530e63de8e89243a07ac94d4bbb8f7a08c4635897906e21d941d38ff6961f47b40644a198d8240a435d49d78af215d435d457d8d7a15f436048d18bee2c3a3c3d0b5091d1ce640f86cd24611a5e1d290368bef01cc30d90d48b8f03bc1f24565a6222992272c6850dc5133693c8ae6890f19349624279a362149413c410b867230e2064c7c30b8e17dc40f80c902160cac20783ad06b211242078b05091e0744077410b8192112408541ed8b22192c3d1831108f246c433a410b8bee032408580950122275c0f6427985060f6493f860883db1efc1d08d7317aa4bec08141e9903e0c448d886750c06121c952410b8bee032440f802f0f7e0cc41d08dfd17aa0dc47f69030805f207c366802f2462013a064c5f7103e482c0f481ed0bee207c06482e105ce0b9434b40c984f2325413c81ed012a139c2fb881f0216194c70b80c90ac90c163d987af03df0a1c39a410b84f207b404a84e70bee3cdc40f83050192024404a8f37103e1efc1988dfd11a2042c50c837905ba0b5c1ef83e703de1e82064c28701921e1c2668f1b02b21392182c7a30f360b5418287871e961ce496085450a9e0f7c7ef87b70f720cdc93a47878e4e309c2668151225e139234bc7bf066237f41bc85fb9fda0f9a13cc1ed08a607b404a84e70bee4bec13c918309ca17dc79b92fb03da024404a881f0f7e0cc46fe8acb020644b41bc8cc305ba08b434b84b507be180c1f4860d0fda264c4a38ac323be3e2a13cc091103e360c8d88279060a1e840318cf089cb31944c5808c83df054496041eda41617dc40f81ed03d30cac3df8dfd1a6e0e6c5dd8d25198607a466c41ed83de1cf464181ec83df17dc90593131ede3cdc40f83311bfa393c8f1859109ca1e8418a82b300de0aa40f744e58b223cdc727881f1bfa0cc46398f4b262a4b040f7c1d307ca3dd42fd85f91dae330c25884e483db17dc90593131ede207c97d81ed0f0e49346c191b1214e1efc1988dfd1986040c1bc81ef046907b62fb920b262607b26c1cd830bba19ba98acd930f22008400c84e51dad31ce6398c2683db3cdc97d881f0f7e0cc46fe8e4f261a478c081859106f2360c3d0823500c607b2989c64b0c9a478a7b7c5f7103e44742fb8f3724164c4c40f8e4f1ede10ec8f1859116ba43f27b7ce4f06621efc40f92fb02060de47b782351a8a05440f68591258210e415987a4a62717dc40f8dfca61b0c5415482b307bd493604992c50ed1482e2fb91ef903e3eb2726c2b9042137ee8d891ee9b0f1ec47b686049b0719d496a81d30c0a060c6c348d19c9a44b22fbc7c30bee171e2e388d11b06192c3268dfb15053da654c8a9d000a2a820c0c181092935ce4118f0108920e8432b849324820b5c92645f7a61a192c6b985f70c3a46c41988f691df935ce986863b24860cc43df930d0c9639a46e38f691ae61bd434a920a9b8f20546e34d73a61a1934325833119863bb473485ff1ae54c4652e800514c14c3e8d890d4a61b44f4840530b96ba1bfa90fd21f15514c267fd84669ae74c2421d90b71ae54c266b3804324494b16819815725f6359c04550338122024c8194e4f82ae024419884551ede0f9c77e92fb07c203fc8d891ef2472022c72781eb258a02a40388438a27b205430e8b09227a3cbc20f90b10a962ccc33a866f250217740e94cd9933e1eec66c90eea60f01c4037873aa60b477c561530393a2282c51f8b189ae7008c4df8808876f0edc4108d72a603205c1a68f2ea5ff115c92643098612089c134483f907e0f9297ecd211d954be63858a889dcf0cdc77352f390263eb2975cb5518062f22822c60b208a1812972cae3151e2ac45738ecf14f5414638087f320a140de1988453206d4b863818cc0a5b320042a990b09ed3114c22a8f68a5af0adc10952c98572084a960c2bb08714ae62a784cc9b8f371c89e52b7808601141ba52a58f621f72785cf0b0fd94a8e4108b6e9b6b36d4563529fa3e6203a4dbc7bf1dda39a44db528da322330a936cefd051949063df921b86620dc28fdc4db258147c63df8331195d44fe01f803b007a3d0a89ec7f924361fea82bca8720ae2a3a845ceef14e540ce290913c9f4f136c2614f6f8f7e0cc41b9903306f13a3e405880708761cf46324e698d263a3a727c5210512022a6fdc3ad10461efc780832922060dc432b8fa72499360e54a8d8311a218ec92f88d10c76207c7d68d372495360e468863b13812c7e10a80a8946b03d448d480d8cfa2b0a2e3c5c715851f6636691fa8b8f2a543ec864b0c9a18ec2e3861d102a1fe43fe82bb101a353c58f8e69246a345c8f191df158a2acc25387bf0742113c6fd480d901a2a947b78ac6901b205430e87f90e4a2a948ef880c8b8f1f64325864d0c760cec2e38e4e93af208c70c81d1077217743668051026a04cc07e903b01e20c2c22789d68b8f478c5658a350bc20c2c41185c703a20ee489445c7809e171c366802f876e360c017495b802e006c00c895a9c5f0acc3d04c5385d638ba430c95510c10dde1bb8c528fb3234456447d58fb2)))) (q (q (ReplayFast.packedGroup 6 0x46661c3832101a60d1a19ecbf3202207ec7ad8bb70cfe34b464b91a9067a1024485884d1c863aa28cbc1f5236a19ec35151918ff2152c33c518d8ae615fc33b509f81d60ecc2ed909f0269462618a82d505b20f7a8c1c8150ff61fe48aec6311b9d3dee19583591ef603ac15c8074a2a71ecc3db91d2a28f3c7c93b5145952e2db45424d3f903a187469f49fd8e5227f43ce4ed9856a0aec2484b97803646620c8d03b1a8a2e5a0b1c19102c63b624b4c01b002e00644b4513d94d60e3c52a4e959d2a34a2897d1d514f944b63658c9ca08b47749345041895a138a7b7c017208a410400b8f6f0a49444e0ab9044a1fb2b2c6868ac698e345dc63850ef8cfe3842384c691133d0a36155828c85ef0bdc38487729bdf0ca407f8dee9cf31a44112857c911b0fc473c4205911a0812178d21305e22c5c1f68464a1af0fb458b4b979d622e5c75150d58076341a84acac9158a46ac565503194de3fde1f58e9099d71ff467587f89b7b2b1c5598dbd15853e2e7c5860a9feb288c7a98a1e9bef01d46fb815a9fbf018c84a4f8d983a2b727c5c575095a41127b7c0710a2a022c0ad4b3b8dc22cec8c34f6b95ce2a2c1fb8a9c9e374bb46e790949e1f19fc5714e4f8d1e1a440464e4593c6435a60dcc1b157d38b6658890a9bef188c39692989bdf0e641b94dd38bb238b2187c30f041a09aa6e4c0510255371e1ec87911001360e187826b05721e7a6b9c48f245e124a675cd5d1e1d33a66e887fc997b2a3c8138a7a99471a3c348808a99072b9c53d8cc1156131ce8a38ae698bf2edc4a88c5f230e2cfc6a04c5f95ce3e745714aff8d1e2bfc00d430388220c0c2454b49838e2d2261ccae10e162ba25ddc4011d492ce685a83de961f0cac8e4841705560f92576c4ad142928661999152936f1acc1ba497186fa293a496c5db0b462e8c07483b3197a176c1d98aed03e21f82465cf1f0df63c7c4e586fe90e30ec413d427fa4de2a62008c01104fd19662d186231c8a1ff40088df70b810b8640a87da8507275c2568a1884f343bc4cf41ed8f7a3f3432a87dc83d31d8c37f410b819207a40f6868f0d221a340858157036a09f2085c0c902161b1c0f6868f03d2192c98984e30ebe08cc35f410b819207b434686910d1e1edc3de810b08920e848fc92b702b2194a085c0c903da0a0c35986cb0d1a1a3c3db81e90c76192c1708159002e20fc0ac8017210619642298db702163bf413c4659902a18748588487966633a2170c6910d1e465c73a4283819207b434686910d1e07a432584e30506300c7ef86be85070a0c85186bf011a0b7408542839bde0b84085808c83db07b432681e884fb024404583390ca507b60f681e90c9635ca0f6c1e90c7603243de81ed0d8e0a0c13e833718be00640da8c4518e509f606481ed03d219343de86c705062ce42438f75002e09f408544878f7a1b1c141801b0ebe17e440f84870f450a0e2bd857f0d7507b60f480c90f7a07b47c5865900420cdc8a985ff050602440da8d670eca138c61c465981921ef432c8f8b198616a46e391c08cb307b40f480c90f7a330c3dc85a90bfe19641418091036a0f9c6b381eb0eca3daa141c7bd00320a0c1f382e70fab138c6e94659998616ac2d487b903da07a406487bd23123fdc8e086cb136e19346e4801720363ac480a902f1d46008c39e8f651fe9194e93683e68bf30b6c16b86bc890f194c32c87da84fb0b7417086bc83db07a406487bd252a330c118919083d303240f487b50d1e1a44346827d0d8e207c24385f9011e1d740f692fa890f207c3de86c70fba1a34348868f0f6e1ed4243887109c643c402286bf0e7a326a243c81f0d8e0254047875d0b224bec87e836306ca47c213ec0c903d21a34348868f0f6a09f424385f990e225ca243cc83011d09f606481e90d1a44f48bb86910d1e1ed43de827d10e239d4046808b004625bc4b88765137e428c8e186cb12c63304751427d819207a434686910d1e023c3ea92fa83d303243de848704fa1b1c40f875d0b22275c3d1879b056a46c433a866f0c0e17740f492d484fb03242438bbb194609f46758b0f1e96181c0a885f90fab10ec6da45f984620cdc00e9241125a15bc3ea427d866e46c42fc827d07ca0adc4654ceb9776032472784869947444c5dd4c8388924bea5ddd28d090d2c3e86a851f0ec246348c891b10c05121e06484870d8e2c3c01084e318792c3e06487bd090e1b1c7fb8ca293c70a0439486f8890f278c01080c909c6121c587917901221d946354b0f93c6008406484e3090e0cdc00e81e31d123f7c5dd49e3890e03243de9031161d1fde55d87411571121e06487bd090e007401084e30fee00643b1921c8fef03242438f1b0fee4b146c1448781921ef424385a90b56278c39e8c830b524512243c0c9225a44f43de85f7261e16542438ceb1ede1d8c8f14ceb965233ac00b806313413dbe4f1852113bd121e987806f01923dbc0489033090e022c7c681a7067203cc3e785dd0ced44b689e80c90f7a3fdc2fb912d16724bec7ba852100361d8c4ef512d81921ef47fb9033252e022a438c15910e22ca26dbc0711b6d435628f90d4a2270cdc8a980c8a1ab1d845a350a789c212da438d11310e11fde0ab833708760a241f28b5d0fed40c62d485ab23813fde2d485ab1ee92ce650c8c0316721af27efc2e70ec9) (q (ReplayFast.packedGroup 6 0x1924737896917a6249431d8983182e2fa402088db2076236449a8973174218642d192af0bb2180c75881cd0a323b2c6fb896e91b3012c8e3415b91b2006400d801702b601b44b748d98036005c00c892b12520994750814f1d46056c4b789a91d620e143e58983165625a43a4910f100e2364737492b84ca053c7518017003600640ad896f13523ac44d792a912d1056e00d8019002e056c4b948d983420efc22c801b0032005c48f8037088e2364323808290df006c00c80170876488a0adc86f04ca3a840a78ea30f8a25ec5b48983165625f422c801b0032005c48f88db006e40ec6a2892b1d1a056c224911b244624d4758886b13d3379c0efc7a9063e0c844188e3103be21620adc01b002e00644f487b31252056c758831d16bd056e22c801b0032005c1ca92231bb210ec0ad880b17a618ec5d0892496bf006c00b801912520994750814f1d461f144be88c917ee2edc48f88db1d6241f41c28b5e93d3006c00b801910de0994750814f1d461f144be88c917ee2edc48f88db207635148cd8eb1070a27a43d48b5d125241f45afc3411e4a24f47148cd51f2a3a940b292aa96bb112469349e9921637c418d892908920de2495c01b002e006443782651d421f144bd8b6913062cac60b897d20763514343890b063624ac8cd83791d6211246f8892892571a1c005801b002e00640a78ea3123e00dc3d78b5f09b647ec5c885d12092173439e87430ea625a4683863b0c7e2e5c4928e450c32319c4ad84b91c8121be3d382651d42053c75187c513062cac00d8019002e247c46d8e8d0b3a166c43786490b8a4972437c265002e006400d859b0b3a3a840a78ea30f8a3a344c18b2b0f4e247c46d880b12b613646ac86af033a38c20c8cc9b24e9053e4f4901b046e006c00c8017123e00dc81d8d45263625f44bd8987176e2fdc4848b691082053c8178f6512d2064421d843d088210fc494833106de0de41bd83a3072e1f0449a8eb1204a31b42008b011d1a373429d885515f622b4480886f0ed626fc495805b16b924ae495853b0c2526fe2cc863f1bca173424f850890df409400d8019002e008c3b38c090e8644e443741918032006c00b88090322008c4df87430f8240920c8c01b0032005c01b88db123e099475089e920364c6c5f4814f205e478c405863b202e115c0c88d74a3c70e0476541919eca25a411b8eb1032203b43d8930ea02f053c817931b17d227a480d801b0032005c48f88db006e40ec6a2836f06f60e5c7658eb09ecb405c6d98e6f172e3d948125017829e40bc98d8987108225f45db89e9203608dc00d8019002e247c46d80372076351421d843d088210fc494833106de0de41bd83a3072e1f0449a8eb1204a100458092071d1a1c443898855190a22b45aec1bd1459053e4f4901b2076006c00c8d45002e405c0118b5d087610f41b78929072e0cc475883790f8240943b38743100e18fc492814f227225a25aec019002e006c80b8023008e35145ae8db312d2270c97e501793d2406c00d8019002e0bdc5ae901685ef10f417b5017a636261c42082651d4227a480d8f65204a39bc4b48725224e3ac41c08d751032187405b88030f3a0fa480b4f658032006c00b80471a8a1b245ae86be93d3006400d801724f227a4492931b12fa4c748178bb71eca1b2418991e29ecb40ec7b287eb21e601ac83e531d8036006400b8d3f12e54c6e13287c51d4127a600c801b002e27a45e9527992b60994750902524f237cc97fcfe9047149e681282650036006400b80411a8a02dc93c8b97062609a293cc743101227a621d89e8a3c7006c00c801700823514134c39d04d1326e23a927884cb478c80d8019002e006c1328023207635143df89bf127224a41988c9aa5fb2e3481248bf863a16640a180f701a6373405dc0bb117d2f0e18e8bc2a3c73c042eb91e284cb006c00c801704ca00944b94265a07635145aa8eb10f7e006400d8017123e236c01b901b25fe24d41bf91e3103e3eb44ad8ea3040209941988f3706f240bc21d92fc84cb406c00d8019002e247c46d8037207635144948457087a26441bc88bb04ca3b2c817531989b2256a97fc3a725fd4c5e3168066a5ff006c00c80170f7e4adc19892fe839b039c0e6812ca62b18b42de4dad80de0a0484446ad903636b217bcf371251053e00b80190036247c01b8441087e1f043df90251d421a14621897d1306201c4a889671656191c17b86ad23f6053c57d51398f661ec43d7843b0e6a0a0498a80750a3244dc89c5315887601c40a88bbd1b0d2c7e21d8b1e83a719bc33b818503a54bee3df8c3a965f1f2c5979010a58b0ea413d52b18c7e3022952c54d0b793c167258f04a1af175c7aa50a387de435a651c6911946393c04790a2a537168c5a05299933e02f413c4f758f6a16a42d58f75044a3852902c6c724094a5e5508c9715354a3656a870b159d070e07f81c301ca04aa8e8d1d10b7d40d677e903507c149fe3168ce8a443488403a40878e2e021a93cc7fd0e5a2e92170c5d705c149de10087151c9549d63fd87f9083a2e92936cb1107fe3212788c4011e21493603190caa4631ef436587dca45f275c292520b88ca119c17692b0a3e309a4133830d0421477e3db87b9096d477606f89a8a3ab19f462051d3800a2b428e1c2510d81470686c912300e946ae104822304cd) (ReplayFast.packedGroup 6 0x8be00b822f217a1d8c174425b8a961cda12ad1010dee2684289801684530ae410741c78f7237d2022c3a91a1e037c022808b065a431a022c0451a1e2e5c5a492b90d1a12bc25681c705720d3c9308229164a1ef437f82551db648541438afe84ab212c6a242298d1a1ae43dd41c787523282022cd0f01be2e5c5a492b90d1a0ea40e3876104b620e43628225008a14748ef8356838f343c06f8b9716924ae434683a9038e096c41c86bb0d8a1b2c1148225008a095400b898b089a35165658a3313fe27145638ac915822a5403287c490731ecc1ab425b857208246a2873b01161ec42a284b6838f343c06f8b9725721a341d4873d0dd61d8c00b81c70f621ecc25b83570412022a0e3c68d0752071c1ab87b923be47820e3c1c70d1a0ea441c825b238535d63b08763002d343e0e883a916924c1c8e0854506be4234732868d1a1e096c128857d0119351635d82530d89343e1d4848b22ae343c1ac4d27889a005a687c43b0d1a0cac83d930a9a0f039483b4b49903a02f212ac22904aa2d2400b4c4b93b62b4a05ec3a9017a312c2128329045643cc87c9077174e046c815825b0929335603a830d19a5312e3db868f0d22477462540bda1e643e483b80bd2009326e2d585a90115319e3a08ae497b32b3c5128ad0972f0ca4047854f0aa22f641d48b97004208243488c91219a3f82131c6c90626098a5ecc0e30b4e17025cbc329011e153c2a2808b0d1e169425b84e1011b1f0488190f88117022c046408f8752376486c9220811b023c04680169727153c2e04b5f8eae1a34393879f16bb14fc37b414b82961822504c7270b261e6a4f4d0b5089a12424e9c7c104561b244b449bb8bba30024d7c75f0eba005a4d4c5df0ce5204675d881115f525ce40e8b21091d25be2998d2892d31a34504495b85520c5a49ac0eb00e924ae07489298bb24c52478c1fb001201a41a1817111e12496472898c923f201c169880a876b0ed45ec4143828648aa48ac2010c5a4c542dc80cf09722e4a46dc63f1a1d23461d28a74919f1db4236486f8ffa18cc6cc4767954e264453846c18df612243d084b50b22148a2fbc54f0b7104b640a812c8b8f0d6452285c689bf2f4c568440ba5622b1a17bc39b06b1099668a85c2829f16e42de854f0d8504b620d87fd029e04b40adc6230215053e20d87fb0ffa1544195801d029e366403a8ef3017e425a0a7c06f031226ea096c41b0ff61ff42a8832b13a60abc62b8075208a06240f289ba808f3f3452240418656106c85c8fa2806f385425786c0803710ac3fd40178082409400c801b002e011c81d8d450816056c39e8037138625a201bc2651d420bdc81787c5002e351400c801b20760104812840b025a202c0ad8649029e3a8c1c592dd130e2104481897d17e6247c46d80371f8632144ad867f1e4d102e1328ea105ee40bc3e2897d17e6053c751840b09be4b4c4b444df8bee406c81d8d4516ba137c403863b101210ec2fb901b0036006400b87b10f66276c4688924881717dc1328041204a053c00c801b002e011c6a287671012202c39e863b0d7e2f4c492840b12d221bc73a901490df1ebc3d8930f13c61b52205c2651d420bdc81787c50ece202c40486490032006c00b85f7077e25f45db8bf3029e3a8c48f80371f86233c64b8d2d202205d40ff840a8ecf21bc75845f784ca053c751801b0032005c49485f708760d049118eb08bef006c00b801900824094023880910161cf431d863f124a17dc3e0921c8bef0104812801b00321ed43468f6e85ef0bdc80d85f700da25a2379c347068605c41528fae8bef17dc0a78ea304ca005c00d801905ee406c4d48eb110120d044948415029e3a8c1328ea1002e006c00c89a91d62381c4be8bf30cfe409c4bf87011f822e5a2fbc0170036006417b901b09be25a43a08b97164625ca26fc73d09bd0bde02090250036006400b903b1a8a0bdc39e815a85ef0bdc26fc041204a005c6a280190036011c4e142f7802e351400c801b20760104812812d12d2056c3a08b9717a6249440c878b12e504b621e812c82b724e4404812d925210ec19887c106f101060a78ea304ca3a8400d8019002e247c01b903b1a8a1aa40ad901b07161f344c18967165624ac21d843d088210fc494833106f201044ed8925025a191c41b891509be25bc17b80230ece3bc466091390a6a25a45c7858889bf056c80d892b087e110400d8019002e247c01b843d025a191c57d890111460994750814f1d460e2c3e6804113b6260c59591fb1e4625f44a88bb70bee25a434286e904ea0a6426f45f784ca3a8400d8017003224ac21d903b02b6406c21e892911b600dc0a78ea307161f344c18b2b00823c8c8fd843f0882247c096864715f632642ce863b13b62494912897d0bee4bc44f48eb0825b201c020c01b002e0064495815b203610f421f844104ca3a840a78ea307161f344bd8b6912fa242448f80370ea21d243a18afb172e24040208df31f8e166433e890b016a0bdc4df8fbd205d01066a2801b002e0064495843b2076056c80d843d12520cc41bc87af0e9225a439e8743172e278c39a814f261a0dbc9128265008244d4038921725e2450497190351eda361c30483bd03061bcc7f3812c92574c644ad82651d42053c751815b20360e2c3e688090ea62f9400d8019002e00dc48f880b171a))) (q (q (ReplayFast.packedGroup 6 0x24941ea8817177e35743fe8c371a2e4b5c3dd85a901161eec2d483772626192c6ea87d4924b019c243810b124a205467549a78d1e1a44045497180e235749764925890e1d9408592391902192c32692ea922b0ec45774765a006019c2a2873705763f2a141c28315da328c91742838af21d948dc80911c9e0a0a1aac187056e0d542174487890e196640a8d38890f20540adc15b021600443fe85db2162121c32c48c186fa2c0c2009277132522fe2249300902724942f747ada43e2ac23c5ca8b225e49ac533447f869a29544b88a50869b0d341c1837f14d50d3653f838914cd0b7e2698a7c83031a3416f8bdd208207a2080c0670bae11fc3ef40679026019c5b285d7102637f41a68a9503020404366860115061b1c5618a6f156628cc4e2806708b224543b58a590706012c18e867d1be2220c44b8945126e22dc12792e70d4638a464682ff09822c521a6c06702021b344098449069a3cca0c0c0670742204c5b281010d9a10940c08c691005019e79b89150f16040436386cd10262e6c0338a9114d22a5c54c8a950cfa37fc52987ad235e012c26c89b913e6289c31f88db1a223d9c54d873d112a23cc3928e9318a613e23d6c81321862a52033cb9b122a1e2c08086c70d9a019c5608ac30cfa27b472290a880cf24543c581010d8e1b347b7806714e22b345538bc31509019e5cd8f6f102637fc48a81010d8e1b3403389cd140e29cc52e8aa924de2a1c0258201070622f446083eb063a2f143d688bf22623a4c3418e8105da269a033c1010d8e24545cd8f6f09b2204c3df863f0c5a175c03387df1a76344446d904b11a22f0c5554f3f89b23cfc63b4b9b922a040436386cd10262acc8618b9a9edf204c8614c698cc610da5f8cbf109290486090836e922b1e2c6b588132186175c40987bf0f56165c3c581010d8e1b343ef837b0b3229c4542891515992e6e5408a9314da2a8c5e18ab693db2a545378ac315062f0c552478b82021b1c409878b01910b965cd862d13da4c52080c81302021ff486292f305ca1c947b78b3108523ccc3808ac514de19fc5528a8318d22a527b7c8130f7e2dd27b2caa7087a2a5a76fcbd315090336066808a82030b9439287311669010e080804285cb1efc1724ecf8c7e2b32172c8130ff21fec0c587db0c6201d4159865f0f490b5e17282d70f3937ee3818cc112ca2fa40448ecf151a29f46fd8a851eca12e476f4dfb9d9e36cc21f844113de288c3818cc112c625445a28f9d0a062bec4518dfb03fe07e413a4f65a46e042a482c56104ea22a448280830c8a3a2a6fdc67f0e064412424c84912c92c4e0e88825092909563858a748257299c1c38ddf06f604ac40e882514f609543e0825994ee0014539425594ce377c1bd83870256207453d882514ee0f1c5348f65149e0cc40e8831707d2104485a84131a8643741b880fd042a09540ae825914ea36144c9894711c618ec6fd808b04622c4c5394259a3620cc41b882151ede192c3e2891b130608c4595825914e53dbe1988e69241d09561f381eb05ba08d4329868d04aa1c0425d43178662122c18b82a907bd0c5e198831705aa0f7a095ca4f03a2299c0958f650926123c17582b3062e3e7c87083e91eca29dc1e38a69066210548fc837114f629cc182874322ca29d27b2c449078e29a2095ca4f03a23d640958a6f0bb2421418884950926018c22880170b220f5c33b44379ede2e92095c1d11eb23d947d7801708a203fc247849306de0acc7e085d900a204ac0c3843701e2437400e87c104693f060e890e49f5f07447d74f6583a23d647b280171f5f164433c85d914dd3dbe213905e9edb200c23883d69ecb074422889730c621cbc3fc4f59861644a2792c1d110360eac21288fb092a108c1888b31174a3a82778c68912160774357406980d212fc936834a9d632a740198ad0995718b46554ea38d1a3f82750c4251ceb20744014a118e7a12223c7c42d10de018c8c14181884a2cc4398878f03022842732c32d065e022a722c743224e2b1a072c0e507320d62720c0ef06b12ece4118bb286730ce40454c0b89c643a46054e3b8af606cc00b4d8384561b246b090db036240ac87f90f10d221afc07e90e9009e360c10882669c2b0e8c88a40db80421a4470a40ad822e046405680da9c671d643ad80169c3b20546fe4e019c761fa26fbc7bd1c0137d619583e49be71ed437c85790df9379e37c86ff0a8a148a6c3c4531fad35de2ed83b301d204c26a2c093012a115a578caf121b5343e66e8a9c8fa710b48ae886e8fa3175c2ee87d10fa60ec41948d0f2026094c6a24d0f8d96175c3e9832901921f4436683b117920dd421d825322aa373c3188d0e9a8b1b2c06486cd076246dc054820d08762e94687c42d1b464a7a650cabb157e001455b4b299fa20f82592c43b1b71150e2a1907893171cf44ed491b90522ca40454259800a453c60c41a3903e490c7c085dd103e0cc43df8b250192202c4038e8f08761cf41b8837301ea03f46b5808b0d261f3c39a84b305ba1bdc11a870104b2094c4ef8071034649a41f48e1d0fd6246c4c941a3931604d46db81a307c12c9619887bf17c6202c747843b256e03f41b9498b9aee40d2427c97d13062edc7de8b2b0fd61fb45108721218120e6144884e8d731d4c22188088d0f20947ac434f8d0e38ca174d2bd153d) (ReplayFast.packedGroup 6 0x1b2483241238c8a048a32cc1d1104a0ed21b0c361152916c640a87d28b5f175c60043618cb227b41b042ab8d1a0aaa1b0c5af235e1f545348a7d14a6009454889b9144e27cc3f78361134a2a843e789931a422a4a1b0c659046203c42d78a6914fa00943de894113321f3c0338a9d12fe175c54d868d0f760d842d887de8fdf1f5432c87bd0fde266472287cf804a2a442d78a7d0f9e31b455047ef8b5e29f43ea8a53004a2a441bf87cf0cb21ef44d28aa11c06489c54e86c712d22a6c38587ef1dca264a4d2c89f0faa294c0128a9100ce2a744d28a929337175c5da49778d8e4a8a3eac5af0cb2121c1d38dff12ee00942d8ca7d153a29a454888151c0516be32c85af0faa16c435947d58cb20e6c242804f240a0ca43de835918220adc727899b0d9644b487c8c610faa3fe2242c39b0652121c2ed8dff122a3d5c02882b7213e33dc03a8485102a45fa2d7c39b0cb21ef471485db1bfe03a497d85c30b5e16fa714c5d71c51393e1cd83290f7a08c47274e298cb20e6c5ff8e290f7a4bec2d786b30b7d28661c48ccc8d670ca43de8a190f761a3c04545af865203c42d786b306b230446a687f50416423a714d2fb07360ca43de85b91d3e03c23e7c6590f7a183454a85d71c524bec194839b0f9e16e42e180f101d23a7e3598e4f86e22d54715c1b102051f3e3e78659152a175c6008a9d1c522ffc40a8aa10e2a2a4c19485a914d2009454884b9098e45fc41e8f5703ea294c4d28c0f0d4d1f3e54a85d71c522ffc32c92fb06521a3c2d287ce9c53196454a85d70b5229a47158a7d1c52196454a87bd1c8b20540804e2b952a009455086590bae300453e8a9111822a72714ca95004a2a4432c85d718022a742438e1d14d2380e4608aa09abf357c0454bcb8bba2f2a6d2c0f50ba910b631b924d08592c2e33e8bf31e4e4074585463d89b2166447a89190ba218f407c91c696172fcc5fb8eb7136637345854659952a009454a85d70cb22a5454c881f00ce2a4455089b9144e27cc5ff8dff1f5a29f48d78a5308fe29a469192f515261c7c3858d211536264c7658c6d1d1a355421f8afb162e18442fa8a968cb32a648b78aa11b4a2a5c32c8a949b4b369454c4dd58bb61f826d2d2b11539361e0e8839f092515a62b482c710a90a161428d4f9f7a4a0a69cc71907fa080c7154d1f8e8e345e21f88089a1f0e043e38bb9160532be3478691233d23365b688cd25691ace3598231194703c43dd4c9d8cfa3cfa4d3c029134d321e1c4920a96771b5c59d4c8181c6448207ecc9b01f9315e3e1834084fb054c13e40e5865203922d3c3311b0d0cd66a7837681e3169419a40e3866603c2045c0e3011505360a6808a82a7054c04540dd81ba022a070c0e10115037e06f808a82b3056404540c38186022a19ac5a7011502fe05f808a81e30cd404540c7818e022a055c0ab0115007e00f80f082bb007c0ae415f803e057a00ec01d02b9040e00e810298a729cc52e8ab715b226945544c3794f643ac55f4bc395ce29ec55889a5157d2c665328a7b17de2afa502ca85078e2a5a500c80724be46fa0bcc18302f220e23ebc02314c115465008be301150ee633887d70ce90ce65738add25622b52155c7c11dda3ba40454019803242f40f44189866e0ce2020c18918ae188c07182ab0081061622484151e5e1fec2a8848f091a061415a807481fb03fc07e83b88047008c56349a389b2236e2cc81a38d0a236a011c025004637fc91b8ad10c7e387455683a70766068c758491581d2475a011cdff102a0ecc25c8abb15b2008c8bb91f3198d008e1d985db0f7e0e9c3f086d1004a008c55689151986343c31d863f134524565028bfd01c24a92011cae7074e1efc1d98ad90f72169c2d185a50b622b442638023122a18fc0388db70212088c21d8caf24be39bc07f916f15be057441c49f99e3e27e468a86f68283050458c49a78bde17b40b2849b161507ce64381f29347097c568441d8c6e107423a8c570ff118de3fe86371b3104c66198130876737f43de8bc315160ecc2ee88151f9a2b9c0288ac7125a03a44d18cf715a2269c19491d70cce3d5c0fa89db0b860fa439e84b91e3e40b44db4c3381ea3f1a5e1cdfd104637f45638bc3155a121c53b837d04020cec91f84010f7a0e9c1988f050e0237043468be31986169c045823105120dc46f990b6978720545734b9b8bb61f7a58ac66719ed2bfe619834295df3b2c2008da495db47bc141c28306ee1ccc92383a50506175c78149ed8bae16a24dbce9f0d4d24963db8d1f134d1f56630847b21f116ae06d91f084230844243c5db07763f32141c28301920cbe3658f8085070a0c06482118d961ef402783a5045637b463080db05620842141c32f076203243b287bd0d96327490286550cc2013c7ba904f0116180c28a8282865f0ec406487650f7a1b2c64e810b06ee16ac19786550cc2208c701860484f31ef41cd8329143209e43dd86b321050ee657f808a86ef1874033848701921ef40858377102a17743ef8bcb077233aa1bbc81506ed1d963de8f728b530e947e643d584561afa1bbc067090e03243de837707aa042c675912d0b561fe43fe82bb246a48547cc43d586ee16ac033848701921ef408583d5102e35743fe8b211666182468b903d0f761ef41d089b716dd0dde033848701921ef40858765134e)) (q (ReplayFast.packedGroup 6 0x25ec4c28bf7178a2da45f6857b25f23fd477d85bb088e285420485cb18fe18ec6c686a51015111e3e184d50c8e2f9407d8341088e21b446a45bb8f9626145f68983182e1c7c02585b3142a13545d484f88b67102406b8c7f02de31422bdc7011b82300423780c50f9e09543f280fd0f9626145f68983182e2f144bd857508b21c7c3b583950af6285402d85b3176a012c58e81f51bae2d6c01e914c8b6703141ca83290e02370423787cf0fca03f43e5897b16d220943e08d4303a22e6c7ac92cf002e16cc31d864b10164a3421d92d11f8d16ce6e090610bb2380a2bac7e50e023704600846f018a1f3c07e82550f820afc35f8c390b761f2c4c18985178a2fb448f92e90c7618fc0fa928d0b964be41948395163a2ed46a18017173608fc2c8857503e216ca58ec04b06520d5c60883e9019e31fc481c16f0231172e6e08825081231fc701860d02de05cc6e98c51176916ee3e585bb13064be45e2820125d116ee38587e50f92247c31f928d130a2fb44c18c1700f2116438f8dc10ed627443908b17110e244c0e0900b0b762ed402585ca8b774abc70140c58fca300438f9289018a095407e86bf18721f2c4c18987178a21046aa85bb25f22d4403c82ed087e11ac96e880912060b443a7824d13a2012c58e4b518f9625ec4c18c170af6355438f8b51142a1d7e2028c7e8af72da43f284d50ebe15ea5a8c7cb12f635544c28bed1306305c3f2853b1a364a343af8a1502de05cc70192af189e2ed23afc4d5175213e4701804b255e2ed22ddc7cb12f635545b48983182e2f144be8bf7176e31b47a9853b0ebe10fc68d8d531f9e2d443d58bbb1c4e16ea6a9c7cb12fa2edc636853b142a08046ca4d1b8a7616643088b6b14291d7e4be8bb718da14ec5f487e525ba450c5f288090e9e285235fce091b8103162378dc10e021b241e183d50f6e1a3c6a984e3018a48141d28d8287ab1b241ea45ab8f8208cc7e48bdc88df370470487e51b8226bc0c7875f0eba1cf460087c10d521c2c3908a0b147e20244ed880708764a3431d86471a362a6c2218859112211bc8ff86c90456385487c839d009e16aa237c44308761f9461c87c513062f140c78dc10ed6095407e8e9f08b20d0497c914d1bde2ed40258e24818b4a243f28c391cf237043ae80950f821f246aa80c5078615f435d82550462138474f80e308dd15ee6c5928c818b4a243f28c391cf21f244c3884112f62da417580950f6e1a4434780c504aa11bc74f40c58d1e1a443db87b51b821d743f2822b0d7e15ec75880f5018a3f1c7c5928c9d6308ac3e090f306f24be421d8fd29cf337043ae87c10fca03f41c683811cf20f0c5da92f90d1e4b0c879446f862a0acc154930d07ca10ec0ac846e9d3f25f45db91f70a761f9c4c3884125121f9494b8cdd087a191c96e846505da285269ec9af18061afa68dc33102ae3bf43298ba1236225e49408d3d01fe069429f8d1a8ed31e746d487689c531c2c56b4e098b5e380a5cdc825135e403c5cd4daf87422f525cdc9af002e0c2c3ce4a158e161c84981423f904a16448e7864b0db2144411f45b3904a4b7c36c823f80ea46c434340fda2ee1c041bd820b0b662e6c7048c39065208fc3e08d43135e36bc5d891f906e203d400b82312586138450a87c512f62da47e3928d03e203f26d7c70122ee16cc5cd823f0416382419487c11a8626bc8818e291d3e10ec1bd8bd310164a3431d81d11b5d3a7e86c847124a136be1948f4f10560c442c891b11b5d38a62d9882522ed08fe11f8e03047e382461c87c512f62da41bd820b0b662e6c74f8329122a3d3c0fa83e9084238a404b85a306ea30cc9464e9f86521ec470189151e9e07d41f48e2981d234ec3e2897d176e1fb430685c109721bba704c5b3041645dc4108dfc973708fc10585b322ee095497c8385187220841bd87bf1736380e3858ac498031c2c55c423f8b66082c1bd917714f608fc547838518721efc4108b9b159508fe2d99177104a08fa49fc44f08a2005a46dc329259908fe10585b322ee0dec11f83290f821c0446d837104622b2c074899e91b70ca43e08d43135e0dec881859122e211c47a78aca847f2b748bb837b041616cc60086d3157e0ca453d8f0f15c61c0426c8acb122a03a40fa823f16fa12e483388db251908fe55f84d9126e24fc5a68b6118362e1411f873d20b213e2600c7bf10422f2a2d9c20b22ee16cc53d8ab107160df461c8a8f0f7e207c5e545b384aa082c8bb870b15560e2c61c8ac50b1f207c6ff446f97a64a32105c58f04aa2ed41c492890b1e2ed412a838325f20e3c61c837b22ee1c044108df708de082c600446f889e114400b88211bee28343df832908dd163e1bd91770e0229ec532838307120e3c5478ab118720ca490288210f7e2ffc701910308a211be1058e09107a11bc8b18d2508e2163c2d985b522d2154a704c20f012e040c5aa420b8f7e4814194807322c6082c17180252531380e5328a7b07122ac48bb838f187220841c18a8f06f6380c2108f0c9c0729ec532838f18720e0c547917707122ac41bd920518031efc01280a9012e34925dac70b14bd269641290d9091e12340e7831100e925064a081ab0039250606281ab02b9213e3d78e08850b260c5958a21130e2104142897c8fdf38fc42747d590324c5a3e9d02b06e1135e3a884d68f9f) (ReplayFast.packedGroup 6 0x19fc8bb894d141e275452187d7157629dc568874f0e9a27444c98997127640446e18f2702461e940fc81ff097a21646428831080a18440de813d01a205da4e8ca4313aa283c3f484eb0c22183c3d28c84929b47cc365874109d345dc56f8ae314ea2b3c55587450e8e13a43f484eb0c22183c6aa930289d32b7c55c8993132a263449d8b8b12ce2394694858709d21a7c35381ff129a18440919302929b1a043d38a3f13a2282c0919303106e2bec4838e810a1204f42f844e9957213a46c5491b82d638da46ac5d7248e1f82359c6b31f310b5e1cd82d690a7186442946f58f7e0cc473486f490a748dc2eb91468deb168c3df8cc31dd2246c0ac85a70c12398400b91c50de9064640a8190908f24fc8fc801690871d5c37c44cb8e823e720cec84309962b4455d802315ca290c507839f0bb234fc957884701ea313402487c51306305c403891f10163ae421d819d06de471c115914e908f2b9c55d8ae51ab22b640358f6b108e133c6ab484784561f14403897d0e7a2edc4e191869087132c568802315ca0e7c53b80510f8a07442ec92af12f604cc09a923f15162da407a80cf08920c5c1c285cf07d21eac75244cb80462b941cf8599099601443e281d10bb2210c4bd44cb80462b9455d8599108e2b644298c2f13261764194806b11aa183431684cb15cd235607187b704561f043f784a5188d214e55d8599108e2b645f08cac908f3fa463b47ef8f7216e23f1c43f1c911e9609188551f862cb226fc33b0fc62b9c26f8ad10f4a0a0c91f47e38f7e008c72244df8bc22b7c33f87d70bae3c04556837f039a325c4c9898d127622ec6e681230d3e12e43f185bf019e33ec26f83608fc7239433f85970f2a290c4ea8a0f0b2e250c31f8bd313b6247c3a68afb1bca141464c44df8fca0cec0118ed5066240d421d84de8f4b0cec011810b0bae48dc30c90d71daa17d4892478b9daa40d2004c0d90012401a3b4d29b02151afe26c8aa285ef0ca417b464197de2ebc87545cb8d221eea2ddc005118229ca2d9cae71f8a2b8a2d5c2e723cd162e489858a8af71c545754125824a4642234cb41133e071c06190ed1f1d0d366de8ac482c748fc1b091bb0e2a0f1c0b1854d1e39058e1b0923f078e299c51189ef131a266446388411c1a153422392270f1610f417c8d550e8a1194234885515f60d340b18af7110a228c1e583cd037e016c0f0454d804a2a0a237c6cb1825111e1e38a7e876b1a341988cc3134203c47c182891e9642dc00b913312f10b5e19480a3128a323c58f8e6e857b0ca40514269903e175c3f1423f8b32190407c85ce839b30043f28269018a08fc61c81cd251211bc69d8bcf0e3e1f1426c913f12fa260c4bd8e111d1a305c5958b6912da3bc48bd8b911aaa215c6c58afb016a240464c850b097a214a142c441261109a606287e5047e30e40e6928908de34ec5e78dc10ed61f1426c859b0b3a25f44c18bb7182e2cac4b692db170a1abc16884d71aaa1c847188d4f10b2471c20288470fda01341c6828484ab0e647a741a980e2164c2a681a8847f08fc97c8dc1103e2ffc2eb8e02847f08fc8f78dc0847f11bc3f2825501fa08fc01e821704d22ed402581cd2512100423784d9018a34ec5e78dc10e021c2c1008a3f1616225c47a8945049e13e45c282eb0b061cf458d42699b82163c701423f847e09a45da8dff1c0509a6062825508de136469d86af129a227c0e69289009644c211fc81f1b8107363f281cd1872380c2eb87e5039a30e45068dc084431f940e68c39018a0884064863f251908863f281cd004a30e20aac155101507361108c01018a1f9407e87c713062cac69d846f182e2f1412a81cd176a370441287c30e021b4c11f82eb1bae09a45e3879a84d3160c34e84fa847f07345da87c713062cac0628d3b08de13744c28bed1b82209438f87010f4a1e743b485930e7a0afc17388071012068450a85b325f20e544d24221876a072c0e7823f0876370418987e5039a20943e1846f018a34ec5e78701009e1f144c18b2b25b620244058e6f0e7a28fc7d99171016e164c2c8928d00ea005c60186450896088415e87ee847f370418987e5039a2ed441287c308de031469d871f0e0209a41bd8387091a4be41f490d9081e164c11f91710f4a1cf405b928d18021f144be8983176e2cac3f684d70d7220243088445142909a61da81cb1b82073441284470b22300402780170f9a03143f287c31b8209a405b857b251909a6189870105ae09a22bdc97b16d208e423745758c223642237c0c51c51111e6e083130fca20943e180c50e0245c43d2873d016e276c94643b59b820c4c41290af08763704189870110121cf48b88591127d07366e0882503a2380c2ec81cd088e374c83083110c1a1644237893f076911be06287c31b821c043f280fd0da631fc3ce876907d20b9c24841cd8e023704062882503a218ec70185d90f8611bc403873d039a19e436c9084839b176441285930b221b4c028879d06220c2c03a801703660732237cdc1104a074431d8bdf0769111e8428dd2847f1c2c54d40c59b821c043f2846f018a1f3c07e86bf18721f2c223897b031e19245b48b9b1016408421d819d0b32174c701928d099e18640f8823f002e2f742d58caf1f61111e2ba87e50e023704600846f018a1f3c07e825508b21c7c3e5897d1306)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x210c5078bb716da0fdc3f6853b00120a8c015826911920c74754816923960764007c2a3005623245db8c970d3248ac48588a90b3a166c007407f908600bc03f8ae5141e29841a78bb716da0fdc3f6853b00120a8c015826917ee0c741c38d8f1d5101fe0048201005e0a3c03f813f14f220941ce8308851f01fc09f8bf7176e0fdc3f68349051e3634003428f904a0cec1bd83090255001e18e8269001200ac5db83f70fda2db429d869912160a8c42888a911923aa41a785e7000e0a3c915434997ee43ea03fcbf7069243ec017807f13ce293c1a78bdd14b50d3e0048bb716da0a8c1fb87ed0a7600ac134878480ff00245db8b6d05460fdc3f6853b005609a45fb831d070e363c3ac8ea9109a01fc0534349801200ac017826911922edc5f983f7063a284c1a48ad307ba29e43648abd15b6080c0fd834f0cfa242c7938e431bf22294426922b0c2220ba1eec20100110d265ee83dc827f20942c8834910c600bc5098555012600240158269176e0fdc5b687ed0e0214ec151849d15a61844705813f15c238cc10087a1062629e2431c555001200ac0178269176e0fdc5b687ed0a760a8c24e875913ce296c3c2c611014e21323acc009176e2db415183f70fda14ec015802f04d22fdc18e83871b1e1f1c75489831d5e2cac22283411c16110c34c92db13d61b2471b449d8e0202dc6d381cc869316444128bb716da1c043cd87590399099601082648533074414c8b1286130c4c49f84930396005c0278308853316446d487a31b56018c24e400997ee0c741fb8349176e1fb40b98b6d0a7622340148d2f005e09a446481cd001202cc14c80d9070e0e0c5098a7911d6274c56d87850796382c3a88ea90bc2312a3c2c5e71d510a665db83f70fda2db429d826911920c74431886910f620d414c8ebd079e11142f3814680132fdc18e83f706922edc3f6817316da14ec0148d2f005e09a44858009070e034c5098f7f0f09002618e8bb716da073436b8bf707ee0d245db83f70fda05cc5b6853b005209a4464831d11d60022446cbf7063a0fdc1a480291a5e210c017826911922edc5728b6d0fda0e1c29d8173039a23ac36b8009906a214443488a90011210e5db8f12814f2edc1fb87ed16da232418e80a71ec11d9e4f892b48b6f1c54563428f976e0fdc64b41419426276457e413f805e2764509826911924ad449e8271027e0502053c5e71c8607648e5402f851e00bc0538bb71e262ab2017c02f014e0a3c40f85d717ee47bc5358f5f13550a3e012802f8ece0a3c0648bf7176e0cec7898ac70d8e38640178a590b6e0e0c5374767814e2a92147c0a7154a0e8414745b78b6e2d3a147cbb7051e208c7898df7158d0a3e561831d0cfa35ac48540a791922edc18e8b01087a31b438092b5127a09b414781cd1086029c56180c90cfa314456040a7887a23245db8767063a168c053888c8ecf2edc6368b010e02232421e92b504da0a3c0e68843127a11643b387bf16e91d9e5fb831d06760efc3b38cfb04fd2dd614786cd103e2dd2421c68d10850a3e5db8b0118da14ec464843d127a05a418e8ebd04d20fdc5fb92b5051e00a44268867190a02bc06c837f169e076434c8715141e38b2147c34506fe2c0c3eb4269976e346c51582691606290a134cd1b145628cc1478a4717ee0fdc18e843d1322287c3668d53019e0d141bd82689aa72f4c86b8a369a3728cc1478025148d33ee33e8c518bce242a147cbb718a22fdc87d8a1f013e028418e828f146e1664485867d0cfe28ec51f89d31486336638a87fe98c31b247d9428f94662edc1fb8b6d0fda0734306828f0b4601ec03c807700ae014c02a82ab1c6e28bc603896c98a31c045b64b7b96f64342626d2b11c6d311e3088c7e980720746cd4c0187463fb25fac3f118fd1dfe3bf801681e7268400b401f81e6007c96180e306e52f7636480b6979f0fd49154b7f865245823ffc7c516fe1dea191c6830646220a0c5ce730ffd052e64d818b030e052c29080cc978f1f048fc926306e505b60b6817102312c2e010869516152eee767863f000a2b525dacecf0c7e474c56a4baf800a2b325cdc43b20a12d060648c9b16812d460c487ba965b16942de85b901ce12042b8463d89b222f45fb8b2b22f618f258fcbf516f928563df8cc306622f8c0788289161637cc50a446987360ca4727846893d3072c4f44b1d835a007258dc32b0aa20a24244883896171be437e85790a4528566db8a0c802300440644a0d87be11544a6c453002d11be07c80f715f90ac63de8ded08de08ac1d28c610f6e0dc41588ff891a3022c1ac42e18f6e1a44347808b0e11034646884df15ce47cc3de80d105c2234456344df9a6e03448f987bd09be266c73544df89be283474144df91a2100426f48d19a6e1d048f987bd01a2175c3f088d10e82253457180d123e61ef44cd8e6b141a23047414a0d81a247cc3de85d7187527463478691011506ee22081bb2221265e5ea8fed221525360688cd923e61ef41704921874e3752068cd3701a20094735412592423f1a068d1f31a6e03441bb81770f7a18fc0808cdd06c104062eb88150fbe18b493f8f4d0202170c09290b089d32f841b8417795a21d0456740d181a21ccc9238d3681a303440bb8025158905de06887411ea104f62eb8bfa81a347cc36584e9252239ac8f986cb09d2) (q (ReplayFast.packedGroup 6 0x2edc08c837b07120d5c51583e9084a325c525408981d228ca03fc05500ae01dc03c807b00a6011c1248a4b00fe4c0c3e28089130a0fa45f68357019e026c04e837b02320e6450d4249849201fc067809b013a1f144c2898717da210408c8a1b0aba0fa421291a3145509261bd838b06ae1094515407f8492286c1c7842314963e841ae8a2b07d201fa211c24914360e3c023835d07d20bde0e6898e84930924515838b0f92261c42091a307d20e641af424987560d6a044cddb0f8901fe5f591a2808f1f04023824900fe0224523809b01421f144c18967182e3b1434689110d76218c521424d813e028466c40898f7a2eca03fc24d148e28ac03f8a4b013e0284044898312ce0bdc27f8a4285ef28ac12685b1148d09363de8a2b008e0934134c37b07121f842ee8a1a849b09249028a430f7a28ac023807f14961a3412691a324260fa41f8843b144e245c194855105ee3e040778cda849301fc525809f0142108c52187150ef601fc5258a230846290c1008543148e1ef438a80470d1a027c04d896512c6226477782691ea609245158a2706f608542be893f2435108e2118a23046e118c3de8a47070a381c5bc8ff488c701fc525804712d2085435686b51456100423146b580fe292c0238969042a1ab444b8269144e0cc45e289830d1a11248858e07148e1da41d0882117aa11fe6d0894088c72f14470837d2345108e2118a23055a011c3e089691cfe011c03f8a4b07d21f044b482150d5a2f144c18897176e381c52387eb0e020ed451944238eae288c03f8a4b008e1a3435a842308c611fc356446387d2027c04e8897178a09a44708a270e6a122421d841314560df423146b5808e01fc52587b3122225a45a184ad042a06243568a27000e225a211c757144601fc525868d084608543568897121209a451383e5168604dc27e86f9184e054451b85990c7e17ca356c201013e026c1244423808e108a332ca230a870e1408fc7c716f239ea03fc0470cca291c3de811f06f601fa08fc0470cca291c3de8b711456047c521809f013a150c0968a27049a10f4235424d808e1a3404f809b11be238444c8967049a29347704543808e199452387bd16e228ac08f8a430d1a08dc04f80a114463fd444b8bc511322fdc47089651322468c3bd8ee1144e0fa4380873d1b5a200435d86f7160e150a332c11f148608dc04f80a10cca28ac35686b50f8e260c4c38967178a21043bd8ee11fea1c0435b87fa8d6b0e3c1c28a1b1446341c2128d988d5b199440e8a2a8ccb047c52180470d1a027c04d838b0f8e260c4b38bc51dc2093439e82150f821af208fc047046e019c523811f103628ac2d8c38b008e027c04d87c713062f14126847f842a108e3e08968823f1a343ab87250df21bdc3ce879b13fa0b5429f831516421ab2023c237023e011c2118a4700da20542d88dfd08fd108e023811f06f61f04346823707160e3c1c28a2b1436288c212907708460ca41ab84811a86291433286990d6a4222023ca4b023e0dec3e08237008e291c1c5838f070a28ac50d8a2308461d9c2ec8a328ecf0ca46a181d10d1a1d9c3808715148620949678f5900a2418400b88330cca4a523b3c3291a86027c05087851326265447b89670ef6290c3b38c2700a21994419478586521fac1f482551465011e08f837b0f82027c05086c714861c543bd8963176e1e143ef80471046288c1be8a2a8f0b175c51940478fd60fa41bd868d17f628ac1c48aeb14360ca4513883d01ca1da402380ca823f1e1452386c7148608dc08f8a231fea225c44c8bf712ca28cc4178a4b219228ac4c88191144d047e3c28a470d8e290c04f809b0142047c10a824d11322594519886909fe292a434c8150859047e3c28a47145e1b1c521868d0136028408f889d11322d844b284f9099e3a24431c73d1dc1047e3c28a47145e1f0473d81f5023d217e40a886e905f027c05084fe823f027c04d809d01420ca441e80a907362d541f4843b03620d6c07a8699099e13e447e88791082045c2318a1b1456047c6a68b648f0b1f0411b809f01361f0c3e38983178a305c12682150daa1d9e346809b01421d5c3accec50d891ade04e83e9084a233c51546998d1a1b1488083748ccb1a3435b82310466037c00b851d0ded179e5e882fa893b46747c643dd8b8212e48cb434f86523ed21a4c1cb0cca0c26719917085470eac589428f8752217a05cc30d00e901fe40a87dc801f168c41486031cca146404740098972170a003c0b9176e0fdc03f87ed16da00244648bf7063a001c0b48d8d23960e040ec89f7001d02e65db802f00fe2db41fb87ed0012232418e8aaf087a4ad449e81d902d21a6448585e70171029e30c8dd280ff04fc03f800911922edc1fb87ed051e0c2495a81d9176e2db41fb87ed0a760024151802b04d221340178a13063a1a6405380b912150c26004802b176e2db41fb87ed0a760a8c134807f027e0a3c41a88c510d200bc082845917ee0c741a0869907260d14499890a851f00bc4218ae511922fdc1fb87e5063a0cec1df816102d236341e5837b104a074421d8d72827f01fc4648bf7176e0fdc18e833b0fda04fc00381691b1a0d241e5812b0876196205cc009176e2db415183f70fda14ec134802b10a222a441a888111920c7464b922b0172051c04081990ecd04fe4218a0f069e) (ReplayFast.packedGroup 6 0x8ac87c839721e640ac657835880f30a2414081530292145c03a40778126283202bc4250ff50156568806715a5014e34686bb231641044ef4047945e011c51b8089148e0ac406492370972435c06785d7023e01dc03c805500f6014c02b8e370136027405084d909e623d447e8bf310f204641bd87bf0fc219f467240478112291c0238a1f0b1e47bc521411f856202245238047143e286c08f80c9146e1ce4332411f8112291c2ed8047143e0924525807700f2015403d805300ae0ac471b811f0fb215f208fc2b10112291c40f8a2f023e290a332ca430b1f01dc03c805500f6014c02b82b1189909260448a4700ce290c15882488afb001452142db887643e2158c047143e022452386cb074a16a411592310bba208c40f804f19760c6416d82b08abb03ac8e445438b22005a231c62b10b500de3da8036829b1c0c77a413f8e5e2c8204fc14d00e902262ae813f1456118c511809f0f92261c42091a307d6289c0448f37149512ae1b88c0106f10c26157814e849b272c3dd413f88c6288c04f807b00f201dc02b805300aa04fc1988a270f9625f44bd8007149601b4981867f0f2a166451b8d3f146504fe04f87cb08c6288c04f8047143e026c04e897d130625ec4c28c1716d22fb409f8449127e289c0038a4b103a41fc51d910d01ea045c50d81d11f8e28dc30e864b1dae19d496185730ade31aa09fc97d008e287c1ce846314460c24525824d027e209452143098aba2c8c519413f813e011c50f824d027e290c5138313091a124c1f490b50396263c2c9870106120732231c4ab1436027c0238a1f0136027423190f301ea2fe408b407f89fe01fa14ccbab0ce9027e1bd809f01420a6450d8387071a288c51585430afa290c6c487788afb150c0238a1f0afa292c2c782210f8916c63ae808c84432094189897d176e2024403843b16e612340e583e91c6608843f5458f904a011c50f857d14960c4c2a187c512fa2edc404843b134a12342c983e9185a1e822a1c047143e150c521873d145e026c05087c51306305c27c84cf07aa43422bec825062609a4212820d10562e940e78b311d41150e603854285330a642aeca430f8a260c4b38c171dc2150e39e8047143e026c05087410e8628fc51d822b0f821a343ac41098d1a08ac3e086c500d632b40848a4901c50a661bd84ab14460e0451587c3008e287c03d807900ee015c02980550626209432c8b130876112449f83e9144e0a6418e86c917ba1f1471b8a3712fa19f44648df1079617ac40544ab808e287c19484ab146613fe648820901e112ae0238a1f065228cc03fc0e919220834873404780fe291c023846396f61f1216ec331215509a6194842522c101fe03f8a4b00ce09a203fc07f04d3290c0238249945e047e03b807900aa01ec02980571c6e136404d80a10e863b844ed8965146e23dc0649237097213d2044c401234501fe02390d100fe28ac0448a2311ea23f4003889f144e0e842249241042a1ab2044c07f145620843f2807700f2015403d805300ae011c71b8b6f145e19f408f844912da022426c88f3042a2da45aa8d8b01ea28dc2e9863b0955047e03b807900aa01ec0298057008e38dc33e8a2f01520854044c96d09b22eb4479407f80fe0e2450d858f146501fe03f8a23008e08dc04491a324260fa41f8843b144e0cac41e80a903c608d404a82dd1419022646f88f700ee01e402a807b00a6015c023907f1c6d01fe11b833b06fa10048d188df11323fd2023c07b00f201dc02b805300aa011c98182691446118c5158543148e01fc0338a4b0e16022203fc543148e011c5218463145609a4511811f00fe1ee43db824912d621048d183eb09fd150e134855d1445118e1348a2308c616c227fd1ed144d118e1348a23023e015403d805700f2014c03b8047260625dc2a14423904237da134c32900fd047e03f811f00fe09a4523805500f6015c03c805300ee011c981837d1456108c40b88211496290c3828462884701fc1348a4706f6015403d805700f2014c03b8047260637dc52180d10e0613fa134c385023f0ca4511407f80aa01ec02b807900a601dc0239303013e028403f81f50cfe047c52187030d422fcc4b1857c823f09a4523807f03ea19942118a4b04d2291c03f81f5023e0e2c1c78a2b1e4a286a211c05500ae01dc03c807b00a609a4523807f03ea011c63a930284d3011c03f81f504d2015403d805700f2014c03b9303013e028473d889711322fcc4b290111496019c52180d10e061dd2134c05500f6015c03c805300ee011c981867f00fe07d404f80a104d21b1c52180d10e0621243ba426986f61ef43ee8269104628aa03fc07f1446108c2d8c55d148d150e2a18a428afb1d043ba455d870a080408f45439ea6303c4bf44ff80aa01ec02b807900a601dc0239303013e02842a144238846292c0338a43008e01fc511805500f6015c03c805300ee4c0c27f8248884701fc511805500f6015c03c805300ee011c981870b013e02842118a4301a2150e3bb84ff92ca24ec4bf4463811228ac1c18cc8884716bc519408988020df47f891a280ff011c03f8a4701120d6c1ae837b075a0fa451591a311c2259c211408980fe291c0238089084709249028a4284931dac0688ee08113022450d80cf00aa01ec02b807900a601dc0239303013602744b2896310e6))) (q (ReplayFast.packedGroup 6 0x20fa482c53704f90d4e150827d82ea15da093c27d024e168c81985210d263b6c850828123d60aec7c2427d824e00840ab81eb81220cc422a8652829707343f4412782ae049c942818908aa3bf2093c1270312168c0da81b320d2052c76d41278b4606240499113036a41a476d852500e2055c1f3827d03d644946cf81b30b8216e41a98de9024e0dba1a9c35306dd23f66338ae091ef325c574414b82ae0f8477e85191ace052c03a4713851230aa388c7130e22046a478d27b12c5239e2ed8a5c91b30b5415848cf857a046a462c2630235227e542889d84722a0236fc6df1f8d223685a848c828329dc53892b114e5011e02381408c7b011c89d400f808e003c31e446f801e011c23747a5801e011c3d24569808e003c2b446a5801e011c3524881808e003c6a74879801e011c4d34873808e003c5774869801e011c4824863808e428a043c047010d216602388f09023011c007881080d3011c007806883bf011c00781de90ab011c00789be90a3003c0238f10909b003c0238c86867b011c007833c8de7011c3794849801e011c46c42f1801e0bc241ec04721a920de0078cb0906b011c6bf4831808e38f2417c0471f4920ae007914c902f011c00791c68fbb011c007895c8fb3003c0238df88f7b011c0078eca8f0b003c7bf4777801e011c7e14065808e003c0324139808e003c09c4775808e003c8494767801e011c6f2475d801e390a3acc047001e3d9a39cc00f1dc51af600789c68d6f003c0238d208d6b011c73846ad808e3ce2332c047001e383a2e9c00f1d01163e00780471d7515f6023800f1c1515de0238ea889ef003c64c44f3801e011c71142d5801e20c215ec00f16210ad6007804715f50ac6007804710b1098e023800f10a9096e0078047106d020e007804701050926023883483cf011c4284061808e01820d4c047109906060238b168237011c6424117808e38c2088c619019103160628cf2816f1e848838314814f0dd471583708143421449a8ca480fb16e40d484c6807f2d540548dfd1c5500f68088aaa80731bfc2bb8de68037109490c8039003500ee16a895a8073125415a9218801f27ec0c08a13007a285c05089f713fe00e401d803f014e1f144be898312f626145db8bf7182e2da45f684f709f217442e984b90b0e165c3d585990c76280c30c80b70bb2279c03e89ef1f62033c5f7811513d60dec00782bd141501f6023803d142e060450980a1007201f401d899d1e520e1c6c78249022d02de8c989fe814f283c05089f713f620940c08a1313fe00e401d803f0f8a260c4bd8985182e2da45f684f909ee17442e985830972166431d8a030c323ec40538675019e279c0dc8110807b27fc05089f7103a18b43fc80a113ee20744ff862d1e5e27cc08d89ef063a00f44f58d3f1406300c50580b7140e0e7412d891912fa0ac4279854f04c6393415c802103ce360c39b44f393fe00ec01f85b90b2e342a131c03d13d602844fb89ff180620741ce80b7140e08ac131854f16421cdc1868cd321350ac64ff8181142617643e5838713cd096e33f8ef8823700f44f589ff0c5a02844fb80b7140e2e5c750403d814227dc4ff862d1806282c33f8181142600f401c825b13ce0e3c08d89ef1d42109438084f30562092a279c0a113ee225c5f986a1056307d45bf411b8302284c1c7803d0072046a12dc181142602844fb881d13fe18b479789f31806282c33f85d904b627bc1c2831d04023bec677889684b727fc31685d9014227dc40e81d10cf2300c75080e91e4a0eac846825a823708045ad40a18302284c08d89eb071627fc01c803b007e0ac43e389e7130626140508c1717da165c2cc81151406033c30c85c109722e62158c9ff0302284c01e80390f8e260c5e28efb049627bc0fa89148237060450989fb13fe02dc5038039007e1f144c1897b182e2da427b8d8b0972280c30c82b113ce0e8c08d85d90fde436a158c03f13f6060450987c512f62da46c58a0313fe186401d85d10b2e00e44c18c1709ee12e44c28bed071a329c08a411b93fe06045098039007600fc3e2898312f6305c5b484f709f2174c6c584b90b0618ec50185d90c3219c408d85c2849320d47a2418193f613cc50b81810492279c4ff80b7140e1ef45b389f7090e27ac3b582b1118227bc4968a03090a276c1da80d089e7092470e89e6856327fc05b8a07090e01444f581810ed61ef450b873311821a344f7892d213e35dc24280ff1282440458d424993fe00e401f8105049218ec31f8a03246e18642d190d7097213dc47e889f05623b543024249807600fc2e9891d178a09244f782b1830227fc05b8a070f7a00f401c813d0bae27dc3b28a1913d5092601f803b0ba624745e2818113fe02dc503803d007200942eb89f70b520dfc66689ea830327fc05b8a070b5e283a08fc489051245aa05bc0b7023e280a05bc0b7142627ec01e803b007e1f144c1897b16562da435787a710ad02de05b86a9007a00e401f80c9246e12e40c08a0f0e861ac44a58b611731004606485d7102a00420c0c0c90bae207c70b40b7807a00fc05b8a130cfa30644a28bf313fe047c8a58a02823f00fc01e8c191296239c01d85991a1502de35487c3016e280c2cc8fe91e8102863e58cc51e8102761cd87b90f621ed4234809ba5320b8a044cd4508ae0b9c0c0407b8652) (q (ReplayFast.packedGroup 6 0x2a9219cc15307c104460888aca8633048c48f82b483e3088c389416384561b2c197804f063104460f88add0cfa058c3b5811114ca277440f83331f5a2a3c8fe8abf14f6012c9298b1f097212f4260923700aa16842cc875919ae3444479831f06421d4427c84f70b1507c62d78163804a0ce40f881110d66058a19cc5d70b5207c2141c4c30d4507c619c8add0cfa39440888a65246e494c25c895314f6235c91b85d70f7e1c048bb81f1172a17d2088c4cd090e2d6436683bb0f720cc407183390506044486b852124290eee26684870f7e2d6436683bb067209362d188d5049a48da266c4cd1bfe1efc490881f0da113360128dff074e1efc49085db0d8e01440b1892d0652121407489151aee427c67b89f1133e29144a086670b4a0f9c2e1843b216e34546f984cc82c71efc0b1875b06620ed434693072582328c3b48289019521b606889da90bf03243c4cbd300a91d6e06892e48d6f228c15a447d82fa2502029c05300e244dc28c924f21a63b6a218c21501ea3d0a0f9c7b90f6a395426c873d18321be410a81f288233a144ed42ef870a3b0216bc7b50b790ade1d192c306e904f60f388b2825b21b4158411f80aa1f1456940b78d2a047a02ac0b706c227b453887c3139204b402a8ad5056e2a9c7b2813d150a080418e837d10e504f60968ad106662b02096c76b0f7e0b5c560813d02590b5e05b89ed140904b61778a5b025a02dc1b089ed14e22a9c7b283891b662b3c42f82d685df1dac09680b713da1efc5b38f651b662b3c42f8ad5000a28142428acc85af2b541f885c6825b04b415bc025158104b61f480b713da0bbc21882d7025a02a415b809685df02dc7b28aa706c227b453887c300aa019c40a8e1d05f2296c1c4846511be238445d896713222a143c78acf01a24b8216bc0b71a8a2a9c1f4836113da10c48bf8329073604b45228355056e267c04b802116aa148c2d582d7103e00fa16bcad513da29c4568873b0e2a1bec06890f6825b0e6c5538ad5016e3d944f68a71182204b456885c70712296c0748ac0825b0e6c3df881f240a0ccc5e58d24816f27b4538812d15aa0b5c1778a851142104455388c115a2207c691870108fa11542298e33002e164471780b688fb1044553812d15aa0bbc54289ed14e223045688d230e02207c19888a11b6e0b5c3df847d117e1adc03a82811dfa1b0458589410eb63faa35bc12d15aa104455382d713da29c41778a8511822b4440f8d230e02228423e88bf0e3e1c8455a8201139205840be8d670b4e08d492083a714b61adc4c9857718d911f619882b3261a10e40be85a6882322841f489ed14e20bbc5428201025a2b543df8823082211f456887151e0a0dec1c18a5b05ba11248708d8688fb228420990b510460b5c4f687bf1416284c23e8789141234c4363830b046a0b723c4c7bf0f12266c5604a138e4e164c41191711c66072c67e4a0ba16a1c9c226844b08e238cc4f4d1710b22164c4f480169143228440f89ed14e20bbc542820105ae04b456a89c908fe2a9c1be8401156a348c3808a0b087611542298e33002e16443d082eb08ca237c6fe86b714b5282e198881f0f7e245c1ef83e105020a1c8c488bf046a0de40d58e33179a005a45fc6c70eae1e7223fc7bf08fd22861778a85025a2b544f68a710f7e2b444608aa7104611fe1d08bd5089211fc88542ef87360bba2e3c71505f23fca177c9ed05ae0bbc553832b025a2b5453887bf1582175c3ef881f15a21c5400282f9159a1a344f5855706b237d403b8e668aaf0fa420c8a111ac90076195835906ae29146fa807701de05ec00e815d01bd0bbe19587bf075a103c6dd9271027a171a16bc7bf05de2a1416b8aa7027a2b0216bc2ef150a0cac567812d251a2b544f68a7105ae2b349028ad101a233044b1839b01450bbe096928d159e2b544f68a7125a62c9c4ca82ef16022a9a177c12d15aa27b453882ef15a24b4c49b8b4d0f7e155c5668c8f042a0e8416e45578b5e2b02177c12d15aa0efc4f68a7113921d044bf825d126e2c9c5f9894f132a258c5a284cb1a0236149228e970a5a102417785570236228447f8275001a141a096c3bf13da1f0c02a812d0322282c45f8aa6941f1d1415a4a0b8ed627b45388acf01a237ea503cd291d8e394a4f6c7bf158227b42eb91a493db207c4f6881515a927b656091d313da2b32501c93906c127fe3888777100d27f66d98ace93f70ac4448821c920705cc48149f7964239d24f9c72f100527c658a8ba293df2f0c53243338bae207c5ff40a78666029a2fdc5fb179127ae3df832b0512328a4f3c9690a11272e47f811a8b971efc722432d865a172a4e3c32904a926fe1d79122934f022c2de499d8d1a25b2359c6b31c9e03c24b6c7610dfd1fc63f89233090125ae01b911e884b10947cb44ff8f7213fa4b4c901056900de3e080f1046200da2afc55f0aae13e24aec8670351254e55f925316c523c62c985528e7f038c3dd429795122f6c545427384e209cc237423b8d2a1bf2001c0030e864afc403400391c6000c6178952800723c45c681a10562224412d8907056a1d0c39f84e50006264c4ca894717d2259c64787c70ee6076c11d821c80071fac3f48175052e14b42f181810006141a478c6850e8636cc5e882cb11e249124adcbd10ee523f606888fc926b082414749119ef2) (ReplayFast.packedGroup 6 0x13ce18f832111763cb44728879069513261948ea288871a346e24431a59644f21dccfed07c50ace2029254854f1c6c4b7427f871e397a125c1d10732103c224848f104a0c5a0f9c97d10860194542406780ce092c56d4067846e0cec22c806717ee25f48ac4067846e019c0f9833b08b209fc1538f3715b90a9e29d837d0f8e25f45fb8bf30402273420087210686378c1a5831f06421a8c0b981a905aa12f455b406783e61834100837d046e0cec22c82a71c96264c1598bf712fa1fac8ac8066856708041be8de3204e348c033cadb00ce2b72153c3e908022b740338adb204e4bbc69d41f384020df411b89cd15b20be40f9853304962b6c3e3897d1306261c5f98bf7178a210469c8f7d049e0a9c0ba806111de0acc8138e530d0213bc26142b3846e0df410085330f8e25f45fb898710822fcc69c8983178a3df415388c105650a9e22c82a685671c046458adc8497116401c41f395b20be411b820106fa183422c81f3049622f44b38bc50ef234a473b87010e2a14ec38c8add1002333c1f490230e8a11040b78e36849707cc56c82f904020df430689cd04961dec5038965097214dc49d8be91c961a843e3817507fa1ea4341868115b606a41a382d51586033c06988e70b85092e100837d046e183422c87010e2a14ec38c8add0496259444c8f7d10020fa4153cfe3054d092e17c820106fa08dc30687791a5214ec38c824a854f2734811834b1fca05ac10f88910351092e38084591002333c1f482d320460d2c3a28441123507ce1be845911be2fa43e38adb007300e400841a3810622ca0bcc3950b26164449f89a48283463c5d240bf8626334a03ecc6d131a23944058441123e100418c82b110fa1d742f780d11e160c840a2403d923e1a92007c039243e00e455489bd0b42175c3df876b103e3eb43ef82a714d62a8c100837b009602fc007807d1556457c01e407d8bae1efc40f87df06f6080433e8dfd067617d403e805506c200bc18e89ab112e251445b824b09ae4b9c4638883042e13cc49e400f809619f44de85970b4603c402a863f09b2003c0d18d8b0eb226ac555891d126e0d841448b2b03e502fe40f8fad154629ac2eb82a700961efc3ef837b0cfa1dac21d80bf0b2e168c07880550c7e13640078d11034626ac39e8aab18ca0d8205fc5d70f7e207c3ef837b1f5a29ac100833b028202fc3a48f05155601f49134141903e3eb45518a6b0bae0a9c02587bf0fbe0dec100867d0ed60cec0e6872100fa0d840178443088a225c4a2824f09ae20aa05fc81f1f5a2a8c5358ced126e2d3472a4039807213242d085db00aa02fc91d8bd2819722ec3de40bf8b4213242ed8055007227342eb87bf0fca0efc1988be3017e00541d28ad916062eec4c9898d101616645c5894311ca10ec21f8e8f100e0dcc055874501ea1d9c18c85d5093e13da05fc5a10992176c01c833b0fca29cc2dd8d2315b21c0403e87b5142900e626485a10bae0cec3df87e5017e207c3ed87df0bb6032c1b0833117c601f43da80f1142a0a24613877d0f1a00e43178179077101f63df833117c6176c40f8dfd0bae330c03e862b0c5e42145fe8c27050216fc76a83e707ca11541598e330d81032e0198054817f132421883c706c2168419d87bf0fca02fc3da85a301e2285414493072582032a05fc5a1099210c41e383610f7e0cc45f187e50bae0cec7738cc3017e050431d85fd0b7a2f7c81a41418b42175c21883c706c213243df833117c63b9c66180bf0fca2e8465086d100aa2ed426c8f810bfa4c440a085b90972362c77f8edc817f1f940ac8bb5017d17f68428bdf1df902fe09b8159017e015416b85990c1a204c63644318b42175c00a84c90f7e1f9465084d9074a1f842ed8055176a1664500833117a610ec41d83710cfa10c22edc619246e435c2d186f524e500563df8014899316842eb87bf0fca132400a8aed176a490a264c4c9039a2c044c98947127633b495644c9839a2c044c9908b23de2bb426480548b432b0c0648aa50b4208dc33e8ab31ad6368c6aa8e8d09b232746888cd705a207744fd45a181922b042d0860f0c222b0c55289c514de303497a811b0b97048c71f82628b43168455245a5a03a077a2d0cc6d13262e2c0648ac10b172b0c11c8ab284f34a6446d409d9c9e027413c44f98c7e19f45a68b6911ca1d6497384dd10d617b426d89e689bf275c82044cd8d221a3c06f87088993137c4ed40a9865202245a082310151014e3df86cb00a641d2243cb8b1f8d11fe143905a87771be482a87a0866b072407f8132855718fc4728b6b063217bc43e814483331efc1d0844908fe0dcc1b884131282359c2d382348323245c1448b1d07c9056e5ef80a8828f23944058807123e17b42f781990ac61a92080c1372215034605781650289006e0a3887d056900661fd857c8023044400d810106c210f4068878908b22054033861d00220ddc58490031a9612040be818302b6132464d868d0c9619342fe801882b7182429082aa81a320543c7806701a2280a080c111102a056c02a819100ce21b200dc111102a1efc00d8101154a056c20a847e803704441dd83350f7e2ecc5fd83ad1c3a205403382690fa21b4400d8e4f0cc608a47504335804a0cd41b08a83063a35ac0368ac50cfe019c56388151d86242c5378945177e0d321ddce1d0b96)))) (q (q (ReplayFast.packedGroup 6 0x4544e4830712fa260c0f98967152e319438a82a880f30a1c1408079002e144c7d4809e85532edc3f482990e862b343468ac101e247b214cc05515a61df44e4880710120aa44ad8298840f0154569877d0ed6045454289c9159e1c14183817712fa260c5db895112ce3ca46c28d011b66238c204820705960a64154c5330ee10a660c086bd1de9081e37186e50d1614b42b089cb0a0d04fe3b58583027e2b54183898312ce0aa408a813f15aa272418381f3152e2ebc4be8bb70ed6047c10387eb07d20f8c34684711ee20a62238c54b16b90f8e09f8ad5175e1a343b5807107c615b44ef43e380e216521a9c075002e052488543078efa18ba154cacf02ee352214cc07513120a042b6852302ba0f8a103c68d0ed61c0491686f6827f20742c1876b023e01545698115150a04fc52d8387040e29c43e38a0512fa10541988bf308e20aa44bf8491159e073c6cb8074840f04fc52d811f022a0e7405c804f040e0e7405c8073060e089c4ba8260817320745908973091a073c05c420780aa2b4c08a8a85070e20742c1876b023e01cc2c6854b0a7e11c400b84150396437c24987cd02ee0bac5c0413f903a1dac08f805515a60454542839f03a2361c2478973082a109c2c6854b0a7e2a5c55a83c7060e005c86f8e15159e08ac6498acc823f01545698115150a081c1bd811f070a0e1c56a8a7114b62074227893f03a204fc56882210212160c2c68b2113ee125438082eb0ffd088640e8633174a18c42138cd4821307440848674827f2074189859122e204fc05f4207822a2a1402a8ad305322b54110820715a216442268a97000e2e72103c299040d088614c822115a2081e3178ad5022a27240f9820684430154569829915aa088408a91710e0211da14cc22108760d4c14c8ad122e205045988bab0d0d0a661a9843b0532091640e824488f301c43188803090227f214cc81d08762c84239863105310d4e21d8353127d11c6318854b100511362258d2686a720742c8858d15a22c8412242218442160c23882d908f601545698115150a0aa418985910f321e4c538801720ba113456a8f47152d0aa6175805515a62b443e3898312ce1dec3bc87010e2a1d0c0bb8ad5159a200c34686f905522e92110c47108f610ec02a8ad3022a0884568835315aa1c5423bc7c712fa2edc224914486a72b44122cdb310de2b3a110cc95062629c423c847708f601545698115150a19dc33a8c6915aa381c4be8007040f112454b41938cfe0154569877d0f8e25f45f98f27176e2724567814b192e0d4c8084115822a2b4441282450efa015456981790f8e25f45db8193062608848b887a30a3a1b243c68207159a10ec0e78e6f184e2b3a0c9c19304891e3e02584d910921d4c78a88088f1b0c4c1d4848c84430ea4110451d87d243643f585930e0245c2212c71f030104562128acd0f82045454b8449038104563b58245084a2b3428e880902ee1cf41df83291582045487c808d172e43cc047807f08a2144c081807320f61bea28ec43b21f2064a212c005048b2b541348ad500af20740368057084a0ae459a41c197623edc4a08b0483272b0408ac395065229c43c68f4f069e0d5c52d80cf03ea064c8b6808b0452291455a805515a60e543be804b21d6332c5978215130a2b3c5f68693022a03d41b7893f0a3a1bf20c9c1f514b611643be805515a627242948245156a012c6658983130a2f145f68dd7022a05b408c829d0326070412488888f1b0e5453883e921b21e3452d878f019e14a4122c4590efa01545698ab51996012c4c28bed0232045407c8c7f02de184c12281c08f1f296c29483950efa015456989c9182207d455a8ccb009625f44c18985176e2f145f68dd70fd631fc14f89030aed1df602a8ad306f6047c560875b154e1df4538838f14b61e360e885d90f13014467b442181d201fc3dc90e7084226fa3bec11f15821d6c553805515a627243e2897d176e0ca404785290efa1fa43f5827d05420fe454b91d500d62b323bec77d0e2a2b423bec11f15821d6c553837b00aa2b4c412876914b60e3c538832902f20c4c04787c512fa088405187a10e4e2b3a1ebc329011e18ac0bc8769104a216c33781cb07ae11cc2fb822302060dba2fbc0f1178217521ebc329011e0c4c2468357127e08241eb80f10bed1da60e885d908c633dc86c820700a11d6e02a8ad307160e345388a5b0e930ca403f42218e7a088238cd02104c51c4e33e84dd1101047e542805515a60e1c52d838514e20e04553837b023e001c54b84491b7219645668ad1156a1364384c7c513062cac7cd8743181220245c286b10c921a2416789fa8d9b1a8419f87ea821318ec403880b0e7a10ec32c8ad102ee1d0c0848acc8ccf2a5c003811f92fa047a331c0071861066e1df866300aa310c569401b87d60c7446f88dd117623241a283c923660b340cd80af02ca006a331c6670cc51b0645682fc8ccf01545698381152e0c741f5897d17ee0d144c38841119211647b2864908ca119c8d9816b0e7202bc755466399ba2a5a317c0550f922b4a2fec33718dd0db61b6902a8af31bf437c8c590af240a22fac3c714cd175607889a6834f0c4c24688fb1f66069c4d745bf821a205a2ddc67d183245ec4fd45a1819e170a03ecc6d184a100457f801306961eac18f85ef0bda201c0b2856300f9) (q (ReplayFast.packedGroup 6 0x2a141c087c712fa2fcc5fb89511a72068c1f490b1040e2b341108acf02ee062c3818ebf100e132c33f86e31a3e0c7c43442218f820cc4395868d1d4603c401b8f8305121b547a590b720a5081e56a8197152e0154569809f154e2ad40cd8a8507021f1c4c18b2b1e6e308456841a380aa2b4c04f8aa7156a066c54283810f8e260c5e2896712fa2fcc0cb8a9715822b5479b8ad10bca0cc4400870103e629c40d181f5040e3afc81c8acf159a07c40788ea2840f027c553805515a6065c54b8ad5158217940cd8a85034607d455a8f3715a20e043e3897d17e6260c4b38bc510021c040f98a711e9a2cac4a883310d36081c0f880f11d463084566420795a22b3c0bb8b9b1b65068e56088010e0201545698f3715a2027c5538381156a1f1c4be8bf717e634e44e48a31203a22e435383ff0f5219fc34184c103520d1c56782d519be034c0d18a5a83e70be47298201171234a20cdc197152e2b0456a8f3715a217941988ab500aa2b4c04f8aa70eb6106c52087c704aa1c044c18a5b12ce2f140cd8a7105f233046eb817703ea337c395855c8337106c02a8ad3072e2e9c7bd81f50e562f620cbcab500aa2b4c04f8aa7158227240cd8a850eb61f1c4be8983130e2fcc4b3884103e6065c1f483f107da2b5411082071116046c260824515a2021c2c3869f0d4e34a46b7424599561f543808dc3159d088604f8d55154d081e04f8aa7087a2f9449c82630eee383456787d515a1065e21e87c717ca337449c8987108225f44648bf308ce11940cb8739058e098c480890d110a22b40df82070442046c14d8d1d052642fc3504221858e1f1c4c18c1712fa2edc02f84c105fa3afc2bd876f0eda418c30a853d09a21432103c7c717ca260c60b8bc512fa2fcc17c878f05e61f740c0867f197107ce04f8aa703362a141948ac10eb610f41f78467037206f452d85d9073201fc3c441a380e2176407385c3165a131a0c9c97d130e064c5db88411a3a1faa0c9c97d25ba2edc3cb8576829b1df402a8ad3013e2a9c3e3897d17e62edc27589c9159e07340a58c97120a370a0a0c7c718fe25f44c38bb71f7a2104275861305fa0aca084c331141a11f41f3409f813e3124084411f8b3a242a08ac39f06622f1a084c10915a2045456a8715023d045608a881d02821fe208ac05515a61f14380811f15aa0424568809f0e7a0454542845912fa260c0a68bf312ce073c2408acf12fe238c6d98f5b0ee620b40d082c50346179a0a6c701023e2b5440e810915a2027c39e898312ce053433a85830ee1053640e810915a218cc5d284811db2226c567411f82122b4404f873d022a2a143be805515a633cc3e3897d13062edc4b38f290fd6102414c4109813e01545698115150a272441281090e021e040a68ad50efa047c30681930cea1a1c0e58c27135e1f1c567898f159a25f47de825d04f9064e31d8c45013d05363c08783104a1cbc5988b210c66073c248867505ce06d42bf8016823f1df4084870100aa33cc5694109956a042456a8141022a2a1408f8a71040201540848ad503262b4c412880307d2105472b8a96823f0534566867d00aa2b4c04f873d022a2a1408f865914b6496c63e411f82122b54412809f127e15fc0a0880308e6047a0c9c825022a2a1402a8ad3070a0e1c5388a5b0cb20744110893f1eda047a0a6c09f022a2a1402a8ad3135e05341c2838714e2296c2288658829b042456a805515a6209408a8a850282200c4fb83e9082a164c54b8f091cb229c20a0c62d1581047e4128d9d13ed042602a8ad3013e1cf43be87c713062cac72a8acd0eae042205cc1a10d49027e05c8ad5156a027c084c193159d027e08a8a8501722b5408f809f15a20c1c4be8007152e260c5e281090efa20940a08c3f029a0a1c14085910b260d4a0a6cc3f122e01543cd87a105d60c4c53886d30402091c34682150dee01e41f087b3031212b43624141822a2a1408f809f15a202e456a830712fa2edc08488eb17e620944e48701184e1fac3f481cf09220c4c538813f9f7e09f2084c0b915aa027c5688115150a04242c990b50ccd04261f481090e0202e456a877d00aa263c569410987d2027c56880b915aa1df4412805515a6045454289c90f420c4c53887c718fe3d1c4be8a97176e42d4294820111d636542bb40b9823e027c56880b9104a04fc0a081090cb61e4c2484141827e027c5688825023e01545698115150a050440187010e4a2cc456781cf0cfe123c248837b06263e1c538413f813e2b44412805515a6045454283e9082a2c8454b85930e5e1e841898e9114e102e641280b9164218c42c9872f0cea120c3d040b9904a02e40848b310f263602084c593104a41744fb87991ff902e6412814110061a1c598409f80aa2b4c08a8a850ed6027c56a81f3159e02e41df84150cfe1c0c0bb810911723afc3e3880703f6080c4be8951048a3e745a282cb10d102e605c8109813e2b5440e813f022a2a1402a8ad306f60e141c38a7114b60744110912b021102e654b876b022a2a141e3839d022a2a1454b831d03e62b3c04f8ad5103a1dac08f805515a6272405c85290c6205dc0c5814d100e0fa41f983f50ab615f423c418b959e0154569867f1d7e1f1c25c897b03162b020f9c09f00da2b5204fc115150a0c1c4be8bb703e63ca404f41f3881235b204fc207023e) (ReplayFast.packedGroup 6 0x267c5e480cf01ea1b7a0ccc5d70012058c02a419180120d840c88195806601520c8c00910a5058e2d18f550c3249cc91b415b82c6056c55641638f7e175c1bd87e10da200241b081630322111a0b1c7bf0bae0dec3f086d100120d840b185f503231214359416380120d8400883f1087a1f0c17c8961101623f431f85db00a9056e3eb838914ed051e00887e5001e415a093c1e50519044635b82748217368c40540f98b32480c2e7401d8a821702004c01d001203e430c86f481f300241bb8331003a03e41d083a70736042c3c590d6821703e41cd8009074e00740938453002e042c76a90d68217186473040f9803a002419887bf04990026004801080fb1a542fe40239d1e490a00fc99301ea121a00ac581002d002600e87e5003e002400a80230b5e0ecc53b86b31516348c00e8701076a0732011c7e5003e002400a801d004a015401c802320ae2a1c533881f181a18fc6fe8a8114a2227c26c8c35123a355460b884880471f9400f8009002a00741998023176a490c1cd801d06621efc8f487b501e227ac05385fb0af2078c21d880f260e28441ab4015803a00942eb80550f7e16a400a8039176a415c2cc88711ec6421403e4009803e007401285d70fca1efc3b58005001216a401c8ecf20ae21c48428ec900fb0cc45f185d5041207c2004c76b003e007401285d70fca1efc004803920ae1b4461d40098e2a007401285d7066201f43598255122a03a41f4841703ea26dc842800880fb1dac3f28055003a0cc43e189db11fa0ed4751930701e24b040c8401f803a009402a807d103e2ab490f801d0bae16a4012863f003e1ed4078823101f2056c53f40f98462007419d88e315560ed496485fc80fb007401285d70fca01543df87df17fe0dec1d28a7f14d6003c10085af155a1c5431f8f0507d2007c07888e315560ed448b8839260e2c7200fc3311d46238c555401d87da007c07c801d02222a0a00ec0f9003a1efc085807d07de058c198839b013504460888459001d03e600e83ed0222007c22c87bf021601f40b18a6f0d1a03e4902875713c61b1c541904d0d760c545af90790dee1c0469140f982222b1c2348146803b0fb4088801f021601f46d18d6b02c629bc1d380f90d1a26ec56382f9028e007438a83e90aae1fac1e98993146a2f220a3ca6f11822a0a07cc3a707da044400f87bf021601f41f7816314de015419882e301fe4b0c34987bb096603e471989e30dee083c38087271a463ddc54140f988162b0a00fc10b00fa0fb40b18331154a007c0cc88212101007e3df810b00fa0fbc1f68aa507422f5407c92c306621a4c3dd84b31a8611240e081630846440402886f7260e007c7d540f98f7e2a941d08bd505ba1124085807d07de058c1988fed0b4e0f9c11a8ea30846031c01d906f034a208c249407d8216058c6d18ac500fa2a0c1548e1e80fb0efc085805502c60fb40888d6b1b4601f456280f9024b2f6c56340f9821601541f681110c22058c53789c5077e207c6fe8ab314b2012c1c180f9024a276c5e98fc70e9e1d340ca89190d4a2edc4ff8b0081f3042c02a81110c22183c0b18a6f138a1efc07a80f701f2051c6d78aa4828f27fc5808993131a22ec5c58b6b1e2e1dd418c407d958a29bc4e28e21028e207c6fe8ab314b20e241548a830fc631b44c9898d171623945b58f170b9e01f40fb846e8553207c6fe87bf15662b14902839b05522b0c98280f5094d051e0a3898d02950fbe2d68ee882c7058c1f6c7e50021058e8f7816287c738fc18c416390961efc34b83a502c642021a9c361153d0c1e2828501119d0b9e1c08f90858b080481382ef068605c404342a986520dd451482e285331a5451e411f8d5a0c8408f4293843a076c00686e881cb0ca46e780e52441091621e873908c221f40c082931d69088619082d4840f0b3c35241a3881e0cac1ae83590752083a0cdc60d0295065e1ca832906e1064e07a897883170c9416a4177885607120a9c98316561d0c7cd84d9170a1ac434489fa829b3a340a0c4d90213098c8008816813f14d429c924880ab04240bb809f154e0154569877d156a1f1c4be8bb709d6260c5958bf7029a065c54b89c9159a19f47de84d7144200140a983e90fda064c2bb844102e60ad4131890d115a05046688a85082e062c3358e8e83172b04078805515a6027c5538177159a00143be8ab50f8e260c5958a210cfa135c4e4815307d225f45db87ed0326110413188ad056a24340a084eb1f7a15dc0b0860d182e2f143f2843924ae1e3c52d415382ee2b340028ad100aa2b4c3be8ab50f8e260c5958a210cfa135c4be8fbd013e2a9c5db84eb130e21040cb8a97029a0cc456089c903161fb43f5860d032615dc380843b08820584159891707c20f7c15a826305d60a0403c890d115a01d40a08593046e154c36984c50f3e054c719418b800a0154569877d0f8e260c5958a210cfa135c4be8fbd176e13ac4c38841130a2fb456089c9080a100444081a903ce2a142208ffb10ce22cc12a846b14b60bf402580ac8213065c54b8177029a0cc4560868d0f823a8c0788289046204241f48a0d1e9625b2084c197152e0154569809f154e05dc0a68ac101e20a243be87c712fa2edc19889c90fda1fac0c98701087637cc084837882ef065c54b805515a6027c5538ac115aa179479b8ad10336))) (q (q (ReplayFast.packedGroup 6 0x129a2eac15900a9173e49c83528b8f268c0dd45af89fa1452253c4a700e9049e6fa883f024d16b6048812700ed16a620d8fa317ae03bc1ac835d072e29122d1c2b5120219fc59b86e9093e2e422c0c7fb0ff2129c590457f870606422bcc93903ed15b621e81ed1cde058a2aec515241a01522adccdd06a5155e8f686910d1e03822a6c163001239540dd42558662106c12a453f832a0dec17183ad046914f60f6870303c914d66bc8ac6818f029c06383748a4f1a44347832907324b0c86d802e888f111c5324523839a2baa290c6851fc61d2a28fc33b070e06b40038a64833f1f0434882310fa500c65518a7f070e147c171803115521afc0cf42e58bb21194172419f8ed61f144c1897b182e2cac5b4819f0f4e13748bd810902ab19240aa419f98ee215c7e7819f1faa042228fc03115522a8c26c8a7f05c600c45548aa30e122ab2180c5e70601000618f8000834f1b240d3431788920c5a1b5c0731e35009614c802486cb0d941b540038e0a000a0e1c399038514762f0864e82bb17840ae415f8bc2057a28dc5e10b5914662f0852680ab182402a45158c060152288c60500a905660ac80548a03146c02a44df8c42015226bc62500a913363148054896717fc02a415182a201520abc15700a912c63118054895b145402a44a78c4e0152247c64d00a9121e3258054890b187c02a447d8c3a015223dc61b00a911e630c805488ef147c02a44738a220152238c52100a911be28c805488d3326c02a44658b460152000c00110b10f5e3f28c70834f0ea40d34317873e0c5a083c10706a500661fc801884e70ea41eb405980b209ca225c7c10d31111e61b81c088730e0469c443796320702172c81905c910ae87e8198884731cc0e0436d997a07021b5c36b06d910561c78c4e856f038c15b440b80b211ba1f7c81d086d0fb60398b0e866f113c62e40e5873203920f8c33703e1045649f811487570eac3b443e7866228321e9c39511b50ede1cb91aa86070ea48e041e988960c0a0dac68d03d101e61448078835b36c41a9412da19e07b2095c12b046900c61bd8ddf14fe0e1c52a822b006203fc70a81b5035a436c21d84550f72038c1db8aad13a61b240968af0876f10ec6d98bd31556465402a403186f6377c53f822b00622aac1db83bd155a1f144be895117b620244038055087618ec6b08db906de1ee484384fd09950ef64d783ac876f0dec39e83ad1cd500c61bd838714aa08ac3e087c512fa25ec5b4803115220cc46dc903721b61a646bd8d511e6a13845a392c2806308ac1df8007156202246b0836f01c603d48808fc713860154267861d006220a21dac60700a90ece6ef837b13822c9440543b18c160152096cbd31f16015207dc7c509b225ec5b48f3101f61d443a9812c875b1b241ea8c1309621edc6c1400980123a721d3c00911ed011e0048046874b002477543a1801226a2174c00905d10e6e004909486fb002461c437780124bda1b0c00921750d06004928e867300248c24333801246f2197c00923c90c560048c8085f300248b942ed80123ee212bc00904ad0b8e0048f3c855300241a0428d801227d213ac0091c09097e00483bc849b00244134235801229e2108c00913b107de0048aae83db002457041e580122b920e0c00915d106ee0048abc834b00242ef419980122b220cac009151906460048a6282c7002456d415b80121b3a0a3c0090da9042e00486d2820f351c54c40c981e2022c8e885d4815300245748aa11fee29ea04ec4df0d75026e0048ae915c242ec47c40539a761f1c4be89510dc629d48138a88807f00245748cff15c100e60c48338804b1be403c86f68023096c4af400f984e1e6a004c00f004a00443df8009001e49c44118039007e00241948011001e1efc93883ad013500fe00483290f7e003c9388823075a28a401f401180221f943df800f00122ecc36583b72101002600480530152003c411809d177e4762054c00f12ee027604e80c9020e18640544107813a175c06440a9813a03242d180090b7a49cc2dc409d801e1534007809d004a2b0a04ec05500120d840088007123208e45598053804a003a01cc09d223900be3db84cc801f00443f2800906c21f0c0078aa5087a02a40178a830762217c90286cb03da24e4405873d11fa368c3468052805f02a40078aa5007200bc1978a58805f00440048361005e237436583f1087a04141bf846505d6013c65d40a980120d84008800f154a29bc0548a83007200bc46e8e1b158e041c4dd8a58820f0044007800906c22a9453780a9150600bc46e8ab3087a0fc41be846505da119c48c831d138a06ec5f2887310a20ac40fb80d3020e397416a40a9801e29bc552800906c2051c1bd838914b237f42ee881f158e2bdc0288ac5066a3d74007800906c22a9421e868d0152042a0a3c011001e29bc0048361154a0fc421e815b240a051a0adc00f154a00241b0843d10bd051e2e38ac6801f051c19985d70f7e051c40f87db002216bc007800906c22a1c53f843d02b62bac40589930c762e2c12f889e82b700241b08011028e16bc0078a7f087a1efc40f85d70fb61c049238ede828f175c004816300120d8400887e50bae056c0a38765032a1eb20a3c15b0422051a0adc01100120d840ad8191154629ac90f8447090a2954025819907362f4c1948e4f0876) (ReplayFast.packedGroup 6 0x1fdc65484d108b6102c319415d9002107c0208ed50b6a27846f492d902ba14620c9c46501e22f4c31f8fc70876064c01141eb9aba0cc4316804100ee13a43f990b119d2152c2e08ed51bd207ac83686750a3a057604a8be10ca501de198807700e6153c2e08ed51bd22ca203bc33100ea0abc1f283e700ee3b54652815d085919de78f8bfd0df919be2328f210a29192e237864b0c9b3e0c07045018c5a11942dc93151daa1402317c5151daa18ba29ec4650a7a054478f86358ca214422edc465030e05f42d6c5010b81159e23285110a021942274c4650c5a42c43268b331ba23c6402a426b9daa1442088c111168905de19284f6808305dc6e78635008203a420d85d90b5a09ac2e182d719663c7c48a91b5096109ee2b38d8a8083449c0bb8dcf0a52106c13d80410cde1f344c1897b16562da427484b10dae176c5518a55155a2a447cd8e0d0b323f1c6c5832309a2102a2edc5db0d0a1f344be890912f63cac33b46858066294a33bcb69088210fc21e82b512023f1c07b88548bb710f454e44e982ee373c31a841b08ca16b42ed855d095a022c2748d13087a0ba2337c17717a6373c31a841b08ca16b42ed855d095a022c27491f48bb7373c31a841b08ca11bc2ae85ad88ca18d42e0864b0a9e432a2a2cb830d4d15067a5899c8a0301546ad851089ff1eac2f841778c5a05dc40087250e02337c075827b008209ac3e68983178a0ca41ae835903ea0e5c0a3822900421a544b591d518a512c628084fe82ef449c258817709ff2aac5ed8aac82ef12c489389710a0205dc27f8147006e13f2280c63f17a633748ff8bdb153913fe400912712e20ca425a8d150b82022c27484fda3e6276a274c7c1065912d60108ef302ba02446c98076896309ec0208801224e1f344be895112e21c043fe832908ca12c425a8d150b8219442ae808b0a22151463c80930a4912d625a851500aa06bc68c44b589fa12d43dd87c11a7647cc8fa86e123fd12c62328801224e25c43fe8177028e12c468a85c10ca2022c28a87911e6a3e8c61e929c89631194400912712e21ff40108ef3085a0f9c6e382af0a2a19540a7442d8a021612135c0e90bb224ac13585c284f707dc13d842d0962106c6e787f506a610b421e87d503ca13a45e9846489d313240b192b108de157432544b184f60ca43ea81e50c5a200466f872d0e5603ac1ae8359072e051c10780210d2a32944b584652562058a13dc62d03ee449c13d841b06a607dc47e893884f723f42e788fd03da07944b88177046a4b846d98963087625444a48fa282ef0ca41cb8177174e08241ac8625215a16b40ae827a871317dc03a435580660d4a135c4a91a29099e5f18d5f06b9036e0a380db041d025e52b838d15450106135807306520dec020891500fe24ac04b82558f6213a423240418962106c893862d04d601041bd843102f609540fa835509fe17041c684b90a82153c1c486ef025a19ec8da425584d601cc1bd80410862013c258912706523ffc027815b04aa099c1138c7a89ff01048938a6106f610c40bd84b1083618b40fa83550b8212e43778a250cfa04b42648a5c8963449c316826b00e20104194837b138e0d5c66f81f5025a0e241c68a2514c10e265128aac84d70104194837b1b9e271c1ac835701d601d4106843084ab013c0ad826a82f71ec407884ff014f088c053404183ee0dec1c4832913b62f4c21d843d06a6106c12a8cdb1f460d641ab8fed02f6291402090f319be00221c4c1f706f612c4232866f01d603a40c88389046a449c0f2827b06a6157421e8db303da337c2378dce84f703ac23284b1083609ec2ed87fd0c4a01d42a284c50ca21452337c46509620ca41bd83590b7a17046e78f1f0a9e1bc428a466b801239540b1446383a217642314667889207446c385d91066118c18886c32525196e0d0901e8c9f08c4053464d88ca192c76a80550a221504328464b88ca16f42e086550a821452319ca61193e297a2b5c6350bb220740e8856b0a961fe2318c4b108ca337c0bd862f9e3e1702124c249126118a63fc87fd057614542888b33114d125623b8514869311ec2f390d906221ca41a484948c4f1b9c371874d0a0d189673290c70115188e3db86950d262342310d15b0f72495a30fc46f0df918760a8861b1a62056230dc4710d261bda30cc6911a11184e237927c886711dc22640dd83a2179c219846f216a037403a443388663e0c00b8469091e145201cc9a10d1a0a6437b847708e211bc2268017216a00e2305c747141d17fe34687610bfd181e30386f68c131bdc4f1860788de01d217dc74705f50c360e8830d0e6518165f98bb70d990c3640e830d0e6e152c2b540dd82a220e40c6846901ba180e2388054840b0a7441a83011e4e13044578683040a1a9a186c30d0576334a2ffc4770ded17f62f384690bf711dc2c2c4870a2915ae40e8ba50cf114f60a880548a070cec1c2812a825304a429e44d591fa276a266c63f0a0613542c28fcf171615aa255c47d09990f6e1ed84aa8bcb0564288437d8e022d4a094c37d0e02179465941218cea19bc87a8129024117d648f87a48bcb17940cc45e788f6121403a45e58c5a0df22f0c22b0069177e4d9813d1e7517762c884870ce9176e23e8a408baf18ec28844cd88d2145210dc685191e137410d829282230b2c08844a7899a)) (q (ReplayFast.packedGroup 6 0x18a43d8861908d10d5679b80c2858b141402342078342081a10ec46b0c72119a0eec1dd0439021e3e3897d17ee2fcc13182c513f6075c0438fe4823b171408e431b863e27ea178c63f0be90b964be898317e6254422d89671eb6036a061c0c3002a066212bc7b90c06038a0c3c5870a761dea072c2210685030e06180151549030e07282e5018610f421d80150f8a260c4bd8b2b16d20bc400a8ab3258e39544ed82571586061c3b187610613123c00b42f18f8a25ec5b4843b0e7a1d0c12bca9515861f04198868d0636362c7e384cf01ea095c1b940e581ca20220c3c47d0d1a061c6d68308830f1d8c3b0801702ae0ed423786eb2165039606182e5002a039209dd0f921e606c404440e58e862b0c3468ab3138a1d1439e86d70fca1f144be898710822f4c23e831b152a3554305835506c601c40b0813b07160e341c08a6f14b20394541413b97e604ec0c382f086c71204303413b921a240446487a90d02174c286813b00ba161c38b84c10c2a217209dc86305e204ec1e543558d1a01cc396898925da3cd48ec834d8456270a18dcdad06620c242478487002e0a1c2298734861311f4184846f08e242c403a82ad02a220e2184cb470955004600887548187005456280c3002a0b943a092c685cb0054563411187c242dc2438f4b0769030e1df801503321f144c18b2b0222030c1a6411183322a0c08881258cfe2b12088c7c51306259c4be895117e614d4350820303f62b1c56280db91c636cc3a0882d03420442061c015018611f40928ac481870cac20d8015100225c406d83990a4e0c241ac91ed096a146c06140db8f8225c420d8801065616a417283591fba0dac1cb836301b50c2619583990a4e0d5c8f68469033e08240a342e58db603bc77942ad88d21792110c31f044109ae3e3897b16d208e2132c31d0eba1f644528bcf035108b679a8b4683d707ec377408787fe021a0c3c717196d04863b3874d0dc1047622d811e8017002c24f876680df11bc02a80418c3a055c7194015802a3cdc03782e5030e1764316804101e232cc08e82648083005403782e51e6e01040af83e5024200520c9c63f249505765448a8113462a1a037c0151e6e01bc232815d030f0d540fb415d802a01bc23280f103aa165c0208f37012a02443e4897b16d22dac0c3863f1f8e377448f840a80df010400a8f370c5a064c0fb8353087a01bc5e985c11e3e05720c9c041002a0254090c12109723c7c0ae81878f9225f45f980151e6e1f5431f880b23fe0df46e1415f8c7e27020aecf370c5a010402a8a3916a605f4398842e8243005431685c1023b18b451c8d3316a50256018838d17cd02463428a5480df3b545e985d71015005600a81f700de119431f855b00ef1194078863f13b63a3c47e406f8082005403781f706a610f431680770bb224a42dc8f1f17a6157203bc1f706a610f45e98041030e07ac280406f83ca06ec316806f0bb224a42dc80e70aae12e493f81630e86331c3808129256220042b8864b216101be0f2806f256218fc0b18e9911c607b2037c62d09d213444008d5d00ed005600a846501e21f144bd8b690326024200ac0150bb218b402089290b72039c78f806f0aba12c42408cdf1a9610bc156867680df18b400a85d90b723c7c494927f00de155c27e87f1165a1932037c62d002a17642dc927f06623c7c494866f00aa18ec2478487002e114c03790b10fe61314070822d023a1f04325924280df200418483e6802b1f144bd8b69002a01bc23280f10123276c6c5863f0e7a133c6358a0080df00540ae80410c5a061c0378d4b02be1704652898b00422ff478f88cb15e6262473f907b05161fcc04a80910b2a1474090415f819e09aa037c15d002a061c316863719be01c4037826b019e17042de8ca50cda00840c6815f01220a2c252426b802a05740c387c512f62da44be8bd31b1609ac92c84d9247509ae5b480411d461a3488f831b092e16646c5863f13b63f1c5b5890b099e270448f873d0d060bbc2059153149d061e316804107b2061c6a5842f09020ab43fc86770b8219441354187830e05f42e08f1f00a90f663168637019a3c7c3188634819b157428a86550b7900560ae804109a200543da80f10512033420f898b091103365f08916802b01040ae84d1077e1b5c3e2897b16d225f44848bf70c5a3a64208801510020fa4858841f0a522f4c06680cf1daa27842508de90b4e02ac1ec85b91e3e151c23a906d002e19c42aa863b100e247c736841d063111d621d86d70126063c93e884f06f60d143d58b691b1618fc4ed8b6b229e247c305841d920221521ecc41d0c5a19b4334865508e90336020815d09a218b400a8801083e17042b88f1f1f061f144bd833116d20f6461980cc87b30f64252c98b119511d6400841f21623b542da84a10b4e4b642898017036f11540db401582ba0104268841d066218b4396848108ea1cac28c8ed5029217046528f1f094a14f40a786ed050e19a432a80148a7b232c80c83de8a330cc45f083e089a3107431684e90a7a337a0aec0410f8a25ec5b4897d0c5a0574280829709620abc0c98dea82bb0574258846503d718b40208ceb0caa18bc2b3415d80821f144bd8b6912fa18b4198819303d649d4400866909d20a5c15784b902ba17021f2c38100610abe5f9863f13b63f1c6c58599123e) (ReplayFast.packedGroup 6 0x5a1e4c01515162a3c1e2c6a90e02073438587571502038c1decb690b322f4c4ed90211f9e0b4c008406d80da06621cdcd1f050a0e1615a860b17523a5a036c01500da420400a8acb150601b45638d0f0d520e6c1c2866321c50e6e00a8acb1506343c5528715138a2be43e3897d13062fcc5db8909000e0cf45e288eb0fd62a54204884b14de18047df902725d215dc0c0811b0f4e1ea434087851e560ad447f837d85de142405786450be50d8e74c8469122e0a242a090b686ab0b3c914406d80da066208bc40704063c12036c06d101a00543b589c515062b2c5618ab3009b1f144c18b2b144213744be8bb711d6305c26c82c30b36167460c87ab02aa22041318817022e07ac422838700990d1622d8a21176e23ac7de8007121218fc2ba8bd3023622043b382bd093e4122030c59b0b3a01820f5c4091d4e31fa030c061023623bc15e84c303d50b0e3e28983165625ec51084dd12fa2edc4758b6917ee384422d902106421ab444085d10b7620f4100838513650a560a88c27008109d64128313073a0dcc84d8e33044e150c8b842699d5a202a036c06d033106161d1822b077a0eb480c8e1480db2a0c134806d030a2a0c13487c912fa274c4bd8b6913062f140828ab3002a2b2c5418bb711d62fdc5f989c514de18047df8d9525d2000408d88371f9e1c62071c5ff0c36138c0718c6b08d23a8a134c3e5017a140a0c9c0bd0469061600a8acb039a04948138a6f07363e542008a9510962a920bec41306a901b60368199002a02543e4897d130a2fcc5db8bf717da009c0be89d315062a9452c8acb0c0210042758b01136646641a1871f15660c7c0d4901d05a905f600a809515062a945658401073503e60e68b0080db01b40cc40bd904a0c4c1ce8373077901b600a84590ed601b44e9829b15961f144be8983130a2fcc5db8bf7178a2fb40138a8314de29643008ab311d63efc02585de80db0054027805715962a0c3e2897d17e629bc9698ac480af0c4c3648c62802b015c00a881d01f201b43168f2f017a08d40ca827506a60c740be81e503261664761417d9646005205ec06d002a2c8c05e406d82fa00540368185033107fe100867f17e62fdc06186a31a5e0d1c26083f512ba24ca0c2c0f914de3cdc562818501f207fc2818a8283ff19fc00a81d1103a1f1c4be8bf317ee2a0c10086a30d422a541cf831d07de09a20c2c0f914de2b1452c876b01f20a6c3e3897d17e62fdc0148a830f8e25f45f980c313062f145fb867f002a116410081ff0d462acc64684c1030907fe3e3897d17e6030c4c18bc517ee19fc00a84590fca08043518ab30d4243ac6eb84c1097a0b0c17f86f3044222c20c2c1e7009622cc79d40f981f206140ff82950dba0d8a14ac015073a0c4c364801510360a54590872f0a921fe214ac01510362fc20c2c015164603e605e81ff03da05f407c81630b8e064a0bec0bd033103e605e8295017a06ec1a28195002a20741ce818506a60c740f2819103fe04a40f683a511fa06640c985990c7e33e4266817d01f212f402c429583fe06642ec829486e7072c228849286c7005440d85810e622cc42538c5486ab1134248434596920052186c93f178d0ba61ce87c1014e1a34035822b100e202c39e843b0d8a32b42f08f3520e6249a172c23f0d490b2623883b0858312542888157002d0aee2e9869e85374acc09542958c5a005440e830d0ff10a4e5e882cf04fd07663a08a25193e132c6d988e3168a43bc0ec82cb052a0f1443440bd802a01b405e8057158e0a6c2cc829285731e1408d429b83fe11f402b80bd158e1f144be895105360a4e14987c4855f1f041ce822b221a32b419b844b127e38ec24a429b8b2e2b1414bc8e3099618ec2d7429392f62b1429a8a830cfe1e5417242698e021a7465f880283ff01b400a4057802a015c13440bd83260054601881d0c5a3cbc05e81ff1a760574174831d1c2507fe3e281ff017a064c00a881d0c5a3cbc601829705260abc40189f7084e10a42b5829a855f357414d85d906190a6e1ce897b052e2da44be87c1055e12e405380f10b8212844f080e322190a4e1e3923d208628920ffc0bd03262a2c2cc8015103a18b47978a9d063a300c8778ade817b0054601881d0c5a3a84134870103ea0ae405e8d3b188102f61948015072a09a405e8147033e083a0c9c015103a18b47978c0308ca16047a682bb246a2c842ae8b9282fb218437140c38cfe1c3c0ff86a0805b1ad404185a31146240444982c920d60a4a014c02d005200ac58689b4816725445f98c9f1e92132a00ac0150332030c059817c83070c741f58b9f191102ce89386d7002a2a9454183e5030620343e3897d130e2fdc46488411e6e2a5421e831d07d632246f88cdd23660a6c0594183802a449c5418aa506e6274c8188a9481670f241a281fb016617ac0b282c082fb0d540be8363032505f61aa83630186206423e912706fa492c31d862908d232cc51c8021166205f40c183b50bba14921e5ca8720962e1454043638186005455283631e6e00540198a9486c700545528f3706c50eee3478c0a86c7449c40c8015152a2a0c1f58cdd1d224b1c31d8a6f0e7a0d8a1c0c37b012a377c86d80ff07790df66a589f286e71a343ab8725103226844f18ba5100642c42c98a090d920eea1b5c157091e14421b1c6c908fa))))) (q (q (q (ReplayFast.packedGroup 6 0x21044c18bc5030e02a403684790e02059406b87c100d1035e3ab85ff0c36268414c8309055901a600a91fd0f8e25f45f98abf203a2ac4054833117ee27740368f0f15c61a8c38684b901ae17642e180cf068e0c8403440d7802a2afc8fe8a7b13ba097c53284470c82035c10a86651d9900a60148187017a03943e3897d000e07f207cc7c912fa2edc3f587e911d609f2014c0af030e00a400a806d015e11e4232818715ce275491f8a770f8e08044be8bf3176e2fdc19e88eb1f7e2b7c01c87010fd2027e20e8576807300e44d08d75091e0b02014c06d0f8e25f45db809f03fe1fa43e3897d176e23ac0038bf317ee00a407c898f080e0fa413e867b0a5213047df8b7714d21d5c4f1807502a2442a0ffc701039a05163ab80e281f31f1c4be8bb711d6001c19e8bf314da2ae454982011f7e1d5c6ca80390aee34aa04fc0150f8e25f45f98bf7005226145f6897b13062f14028845914f647f455f901d01f2051453284471bae466404f81d71ca628c416a84c1053a06a20a2c4790835027e6eb829f013e07fa07cc01508f2106c2138a6519a2012c0b640af8f920514057818712fa25ec5f48bb716d2084c07c88eb0aea27545568b010f7a048c38f843f03020ad4321827b100d03e65fb8bb717e600a419e89d301f22aaa109c145030e25f400380af017a07f60358a9c82d70ef455d401196d2166431f89db16d6408448f801082cf1b2438081cd0eae41920a2c0af028a1f1c00a8ae712f600545b485990c7e276c5e9873d087648043e0833104560f541bc84cf1b49051600a8ae7017a02ba072c015017a2b9a068c05b03fa0bcc713834b08da0c840df886501b102c65b4859907de196c5e940af830e02c405786a90f8e25f44bd8bf31da60cf40b3800d99e618443e3897d17e63b4c3078bb711d606a447681e71166224c5808983178a2fdc00640af802a02c40c386a913ba29ec8fe836d0f8e15143d48f0f0cfe1a0c340897d12f60bbc5f98bf7146205c407280af15620b9c0d488ed077a358a057c0150f8e25f44648a7b08b2034405740e5802a130455f40d1802a1f1c4c18bc514f601b414883f316ae084c550821500fa03c474c40af802a05c44ee81e7023622a446982bd081a02bc62b83d110120b3413b40b1830e0394058871f0e421aa43e3897d130e2fa45f98bb717ee242400388410aea00a40f38181023622cc443887b02d610043de8123087e0ad432188070ac6034451681bf1b9a051427640d1840233441a180d10f5617ca0b5c7210e3e1f1c4be8bb70aea06a447681e71166224c4c18bc517ee2fcc0068a6a81630054072818713ba2b9c53d91fd15621f1c054897d1306261c1df8bf317ee24245e2884102d60594058416b80ba14e429d852f0d462c343d386830d023eec2f8887f015e0b520b2c0150f822ac453d870105221c3c68e8ef704262b8c21d821500fa1a343ab89c31fb60c52058c0150f8e048c4c3884112fa24245fb8bf313ba092420f83ff1da233441a186a3016205940b587ab063e13fc23385ef093610fc32188d8883f005409189dd1062046c3bb8d170f49092600a89dd083a0922141c7210f8e25f45db85750e3e079c45981a911da224c4c18bc517ee2fcc00640e588b2061c354806d0f8e25f44c1897b17e62edc5fb8bc5005203942ba870b0e421c7c0f381a9112622cc4768167001b080497482ff048e087c00680010d06375c14141678d520ef453640e5802a1f1c4be8bf317ee00a48fe80e5002a29ec3e38983178a25f44848bf312f61164354841f157e01440b381ff0e1e0ef20b3c97d12122fdc213834b068e059c3d5863f0bdd109e00a80cf01ae29942ec8832883f14e429786a30f4e18fc2f641ff802a2fdc5f9883103ce06a433f88b31e762afc80e804b04421bcc0ff888281cb00548fe87c712fa2fcc5fb8029002a107429d8abf203a185c124892f054a039220ec17302ea0d2a124c2490c2d05f62c881cf02f90f1607085c2830f0054547806d078a1c5457c87c70c1a25f44c18bf3176e25444b387eb07d205d40c3841d08ca0814913829706c62a22102c015151e1c543f5801500d629f47068a8f07f2116411b81750e2a26d431e877b040a2a0220ec0151306259c4be8bb7136a2a3c032860f14fa01ac53f84eb1a3e048c0c08384830f0f1400a8a8f136a299c2088af90e2a1f1c4be8bb70fd605d44c1896717e61dac3e084070cf62a040a3818700be3c1c3a283c8830f2be40ba87c71306305c4b3871504fa18f429b81871d2e1514121873d1ad213d2208caf90e2a1f1c4be8bb70fd605d479580650c1e0f24417811b1a3e048c13143c98f8e260c5e2896712fa2fcc15082f50d4e1dec12784ef1d350f1600a87c712fa2edc5f9897b079226d4547806d078a33cc3f5922708221194203867b23d9104600a8175151e29fc27589b50d52183c091811b15020fbe1de877713b50f1600a8a8f0f8e25ec1e28a8a87932a2c05e801514ce1f1c4c18c17178a25f45db8bf312f62a2c4da8a8f0d5201b41e48cf30fd618340ba8a8100a20fbc203841b14a210443538dd709820a742bb441b904a0e7c0e885d91eb2177419a8016882305d4150869b0c7a13ea203c1750d4246a4150857687df005454081750f8e25f45f9897b08b226d4547860f077a2f4c4ed80c30e9a15f441743d98616) (q (ReplayFast.packedGroup 6 0x2fcc43a8060805323ac56c8a730e2a2be41008fbf083a15dc08d8f2b013e00a2006c0010f8e25f45db8bf310ea261c4208983165601b400680671f7a19f426e8a210ed62edc47580f3040201866ca804d8cfa013403082c281e72edc4758a6b1aaa31b444082630d820aca033caa914e6019c6364041904a38cc3cd879d0b220f62006c76b0f8e25f45f9887513062f14006867d0082013453640418f8e25f44c18bc517e621d4006867d165613744be8bf319da1c04412876b10ea25ec5b489831656001c068846508f2042c06c836b008238cc288879d090e0f6206cc67d009a2a4a068c67d0b32242c1908344801b11643b58bb711d6001c5f98a73153208047df92e9001a119423c836b1c662adc80e8d9501f206040d48701115e219c11082990c360bfc17780ab1bae0362006c2830019021e00a8039003600040369057234e2a1c04380d081af172c08d80d5880a311a068ca7d0f8e260c59584dd1442299c4be8bf31d6e26d40688a7f1aaa22040b0840525ba309c63f843b0c1a18441988465008201bc77e807481a329f44c18b2b09ba305c3b58a67104a014454084d902aa199c4248a50814b0b945e94087802a0efc00d8001150e299c3e3897d17e63adc4c388411f7a2edc8d389b520ae01b40438a7f24ca489c0af843d014a15da043ca670f8e25ec4c18b2b09ba28845b48c170ed6014454084d90472055423c884908362942029c7ab064a4084356825b056a362c48384f70a16128a01cc01b000200e40e68d3b0f8e409c4be89b1067a29d201cc1cd00022a1c5448a6720961f1c804880700a625f410c821717e62edc4a8903913021fac59f8809078221a200dc01500022b7433e91fd14f62a3c4ee87c706da25f44c1897b130e2fcc5fb8bc516562da44208b7d1442137401c801b15ce03547288c1d171a305440384990342077c04386a48037005436b8add14f647f45be85390cfa13745108a8f0ed6006c5588d5504b6256439183fd05e6248c25f80d1021e093a00dc015151e29ec56e91fd16fa14e436b876b0036277422c86f3002a1eac56e867d09ba29ec4ee9253157e41242d2401b802a277400d8e47106100e600a8add0cfa28844ee919d093a201c4048f230342047a00dc3f51d21000600a800101ae1a3401c8237027e006c3b581871a1e1c5457c87c712fa260c5f98bb712ce3b4c79487eb080e102413e863d0a5214dc74b877b0d4e1cf43a3874505d60c040fa89df115a11c423b82630f0a063c055801722f208bc227922681af00e409f801b030e00543b591771a1e1f1c4be8bf3000e3b4c19e80f3155500e600a813f00da0004232801b0ed6061c23c81510d1a00e4238842d0a2a01542478d75002e1bdc37f9307050e346201cc0150d1a1f1c4be8bb71e522fcc3b583c70e2a2be476980d70fd609f429485331f7e3bd4534873d007206244ef873b08ee11349504151802a1f1c4be8bb71e522fcc3b59177230e052c769827d0a6e2dda09fc01b0002061c036813f1f36005423c87c712fa2fcc4a881710d1a1b5c4648bf708ca060c5588d1f1aaa020c454815106d635d43e0822b0662270c79a86ff07b601520c1c4790f8e25f45f9895102e2119411580e3030618ec28a86eb031b3cd44e14183802a1a343b5880710160ba439e843b0bb227e43f78cac81c717fc49f8cad0bc2095c07181ab1ae905c600a876b15c6459c2d984cb11c636cc16585611d1606844b44165802a2afa0a8c01515622a849008182827f0054036800108f2006c3e3897d17e625ec3b589dd08ca061c53d91fd237625fc1b58ae300b61c041b68e53146204fc3d387a90bb20bbc5b58a65157e05c406984c107920ae209fc01514f601b41b68e530f5212e42d082ee81e701ac54d40018002006c0c380c19a1e0302072c71b0c1e33ca060c7c712fa001c057c97b16d23cac034409f91fe1f1c4be8bf31da6260c5e289090402409c974901d0f4e1ea43c2837d04c5000600d87c712f6000404f8b690b3218fc4ed85cd0e7a133c1a640a997a63f1c21d80f50bc1027e00a897d12a22fcc57184cb11c617a40ec4001802a2afc00d876b0f8e25ec5b48983178a259c4be8bf717e63cac0c386a9078e29ec8fe809f13de2ac408284391a3e048c0f98f7d05621c5c4488001043d027e22c80698b3218fc5e9865b007900a63e3897d176e3ca42ba898312ce2fcc7958d0f0e2a2be4769860f03ce06040d488b3122623b42c48d631d2e1dec10082fa8037006c00a8ae7030e00a4556840100da02bc23284790f8e25f45db80070fd6461c54e870106d6016e2ff80f2803701a401480af003601b402d922713a60bda00dc187015e00a403482370036017e036805b88ca11e41b589af013d006e00a8ab113ba2a84900831d07d624e466e8be5003603041428467058e15a445682fd00b6017c7ec8c050489027e36487c107860f5430c868f1e6a1752034c015005202bc0c3806915ce275453b8aad0f8e08042008d2312fa31fc390871f17ee027a034c029015e061c03480a901af1f1c679897d17e62edc7698b0111d61fac09f8a6a815301b42328701039a1a343ab861b0f821cfa034c01500da11e4232818714f647f455887c7015225f4034836d146215143d48f0f07d212e417780d7019e309c2e18151031a195c2884069802a2ac43e38d55130e) (ReplayFast.packedGroup 6 0x60c036804d06a60fdc16187570d1a060c38081670df208d413689ab055222dc46392b480271b5c0068195030601b40b1867d0026011c1a9804d0c7e1664080860f0fd238044c9852b22f90406006806d032a1b5c0b18013008e0d4c02685990306045c33e84590422040411a820119da3c1449b8409169a2da444181a917a63a3451082210d4a136c8244101801a01b40ca86d7104a058c009804706a6013431f8313059a309c0e784131f11013623c804c808f060c08b867d04220c7400383f716da25147828993131a137451081fb127622ac463869f0b3616740dd84c105aa229409c922a802700340b1867d0dae06540c1806d0e021c8438f80130c7e166402381dd059a08d41008265116a2bfc47483e9020217ba132c2350402166431f818304220c7c1908265044206a420485751326263445d8f2d11ca21e466842cd801a166433e83130376344439e844900cd07762cc863f03061c7c39081630cfa08443f38611018206a444781dd046a080413282211439099611a8163104a084426d81bb00a2407433389370eb206420eec5990c7e19f411b81bb1e7e136468882d103ba335a023c63f0cfa060c108835304ca201c3088bd30ea215f2009c00d03061c7c390867d032a01b423c804d06a60c74003894509ba28841668235040226ac1548013116e202c02388830b8a1aba166c00d030606540368479009a0d4c0038945144219f426e88f50e3e1c8438083130376395426c873d0d5e45c42c1804700261a742784047830606541a983f7063a08442bb8d8d02d222dc463888323960ccc2cd859d03b6111402342cb83060fdc161cf050402064a15ec201000e004c15488970c22202c4048be50182191473b82b484cb06540c1821106a60cbc18e8013132626340fd88ab118e167c132428790d2340a0dac287036a11c45a84015802a111a15cc0150a3d0ab600a8f688137005404d403f802a00fa14fc015260d02de00a80b6853b00541d34299802a494a141c015093903f600a80fc84170054105427b802a424212fc0152521093e00a8e50849b00542b24249802a10da122c0150f5908be00a8ca0843f005481a421d802a3c3a10dc0150855086600a8f8c842f00542114213802a320a0ffc01518bd07f600a905683e7005493041eb802a42020f3c0152339077e00a833883b300548bb41d7802a48020e0c01522fd06ae00a89de831f00544ee4189802a09320c3c01515c5060e00a81c082bf0054558415d802a2a3a0a8c01514c904fe00a8aca827b0054573411f802a2b7208ec0150869043e00a8a7a81c3005455040c18e421092043c47901560b04238846f050e021a055c46508f21452037c0e105ad019e412811c809b119414a804d08660152026c029052a42d44f283e10502062403a847109ae0152014c4df0e4e01ba00dc4770761003600a8001001a006c0149057009a019a043c189167101363e3897d17e621d433e804d03d61eac161404d800a1f1c4be8fbd176e23ac0264067802a1f1c4be8bf310ea0cf40038f69176e23ac4c18967046e2b6456b8d0f0e2a2be490f87eb02ea019c2bb84070c7a14a433d8e970ef61cf418089df115a11c423b8785089a3194055406781822b62014c01b001a0004036802900ce1f1c4be8bf310ea1f1c4be876b046e021c232847901a229fc003833d15222aac06cc36b052a144402a863b090e11c44058017031211fa068c7c713062cac510897d1f7a19f45f98bb701f2261c42080831ff6110496e813d0439020e33e84dd14421c4c0418405116614c463f40878f8e25ec4c18b2b0cfa1374510897d1f7a2fcc5db80f916d2035c0688a7e80cf00a400d8b9d00022a1c5548401139a01b45db8007192e23ac5808c6d15322b5c380871f0c1a019c232857706d60a5403781611c6614443048075090e1edc4a68efc80cf00045438aa90ed62edc2008c9700931f24008897a8053019c014800d062620943b5801b000201b43e3897d17e621d4087846508f20124003808701b1012633e87c712fa2fcc5db80f913062cac26e8a21182e0c4c412876b1502136472a8d4702aa1cf410a8713102e05840248c2722e2164c2c88075073a24fc670848c821f19f43e3897d12f6260c59584dd16d20344087411da2e227a42c98287216a30fa087c7c712f62da444e40f98e421fac15086a081e71f1c4c18b2b12fa027c1fd8c46813f2edc759867d09ba3ef4440857d121d019e014800d0626209400d800100da2a1c3e3897d000e019c54c846508f2021e1b582951c66144402a865d090e11bc3bf4067800200a436b876b0f8e25ec030c3bd156d00e641280bf08c642d2014c01b039a000469d802919e61f1c4be898312f62fcc5db8b2b16d221d45a591a90fd60a8413e84dd01a20572014c01b000227345438ad70f8e0cf44be401b802a0004547800d002a08dc56e867d0f8e260c5958a21003625f44ee802915ce394460f8b8d100e068408e4029802a1b5c56e867d0f8e260c59584dd144225f45fb8bf3046e1dac60d8abf02aa096c1588959112227ec0ee81fb03ae1a8c29c90a50e45006e00a8add0f8e260c595897d13ba4674571849d100e20240d086b512021374158889112a2276c10d811e801b000400d80390dae021c3e3897d17e62edc5fb8875001a00a40028a7704023ef40028bb711d6))) (q (ReplayFast.packedGroup 6 0x11542e74031802600ec01c837b07ca00c41c08ddf06620b7c1d6403b8072004c05e812b00760106959857f032900ee0098039017a20941bd81d100da3d642ec846300a204d419a80e7135e005c03a859106221b6433c8063162500e604a8195002600ec0c8837f03ee20941c1823502c6060c0dd804103da19ac4d189450072001c0d6404180260dec412831306e606540c18e330082001c1a9844902921c9c033404189b201b44128919128a08e460c846508f208542fd8078807702540ca8211030606ec01d81ed0cd60cf44a2403b812a058c009819500760b8c11a806d0376136433e818303ee010407183528083176421e800719ba2f4c4a2863b0c92191c23c80ab0b763c7c23881d5078900ee0e880bf104a02540ca818300260dec03685d900760d4c003894503760144085866b066a04d402080e7184d0256009837b02120254412829b06260dcc0a18a5102ba2a1c4da806d234e1f144be898317e62edc60b8b2b01f2288426e81390c7e19242328479110205841e58c270bf6010413a825300f104e6009876b150213640aa85bf1ab104260a18a8700261dac082813900620e2c54084d90f8a055407d89830c8e305c60681088273209403681390c7618fc23c8dd28273050c09c8a868287004c1c3850307ca02fc0a18a5c8293112444641438026140c1f280bf0cfa30c41c389ad02a20dec412850306260dcc15c833d0c0a112452f87011c66019a05fc8250626196405f81d1127e164403685d9231a19e403191708273041454080fb82aa03ea04fc09f026f0fec71a412f83ae2f4a090cc0d01ad045e01981f68203047c135816481b72a6497f8a9281a72edc4a887e90dc218342d740cb8b4e005c24781c901fe06da05dc11f02ca079c5c78186813720942ee893f0925017e058803f8e22403408d40259cde340c1038c8e80270034009802503be0624036800d032a07dc0c1836103ca1c5478281fb1606264c49d88bb133221044ca89670736026c08b8955114600fc06d81ed0d1a0d4c05d805e813708442ec809a8177183423c908513b618fc2cc8e0105021cf4823405f801a060c0ca81f703ca1c5408b83611e0a07ec5818999108226544b3839b114600fc1a9895501b607b40fa88c1046a07c400282ed132622ec49d821100be026e0c8909909ee0aec25e81ba80bf0cc43e083a3056e034c81b801709c2112a01fcd1f087a23346d98276804b00fc354800d0422060c0ca801303ee0d843b580bb06a601b4198805f046a0804691870102521c2c346875701361bdc4f180251e6a3c7c84281bb1386085406585c30bb200440c8889519e9032e067821f19a210ec065405f801a004c1088183032a07dc1b0876b01760d4c01f89d3025207b41d28b011e0a0cf44c98995131a07ec46e88bb12aa239414281850322426402f863f0b322f4c4ed891f0e9a0b14090403f801a004c1088183032a07dc1b0876b017600fc0b1835300da026c31f8599020208d41008d2325ea1c7c097861101820f8a080c237001a01b41088183032a07dc1b0876b01760d4c01f809b0b3218fc0b1867d020101be349806e825f1fb457f899309e62632080ce8d0376355426c8d111e7e335c3a9831a81c708dc04d85990c7e058c0fb81950376136461a8d111aaa3cfc66b8bd305a60c6a069c33108aa03fc0e4812f0ce606bc10f409b88ca11e406c403f801a058c0c1836103ee0654108812903da002404d81171e0a0cf459e803f03f623744a28521050d02ee18e8007087a23744058fd3101221cc1428569058e080410186c0807711240e88463073e1e1a01cc06d007211e4232836b062611241ce848d0176255c01d909a81770cc41b582270446005c329842d02b101e6189839d127e361c84d836f091a0dcc01dc1032139004e22c800d032a060c108806d002604a40f68117067a258c01d81e511fa2f6c4718f9b0ee6119423c864917a2098c456830112fe24dc4a78296807700340ca8211030607b40948117074a00ec31f859917a6276c48f80090e9a040405e823504024b4c7828e7d126e102418f832111ca0c1c3b3403b801a0654108818303da0cf44a28129022e0e942a6803b06a602f411a820125a63c1449b8b2707d2253c4ca8d2d04fa14b48ba86e6809b1124678403b85960652009c00d032a01b400981df009a038c0c181e50e2a01ac11a82011e0a0fa41df868d04221124198910b07be04dc140803b00f23fbc0c880bb0a5206ac03a81491ae902ee38a8f050812166408b8181023606a409c8e7d0f0a03dc06980bb068d04e62cc863f0e2a1ea411086a1126e2fcc5b488e512c63e6c5e9891f070a002c82440e38d1a119423c836b0bf635d400b844d060a06d2026c00d0306065400981e50e2a045c0ef86d7042201b41a982f9063a3c4c1fb8993131a3c144638f9b03f6011c2cc8bd31156163c2e988a30285011e23284790bf624fc071829f195a178481e825680271b5c0068195030601b400980470c7e01340808353027208d402882011e0a0fa40dd86a9104a1dac3e084490662199c88581911fda012c0088379112a30a209cc757104a0c4c3648c610f4605f46134101832a202c1548192809b1d5c3468825030608443808167046a080415e835313421bdc4f48f3505d61d5c354876b0dae270c10a824700222252023c00d032a) (q (ReplayFast.packedGroup 6 0x20941ca8071039e12144d285dd127d001e0118007023e03840af81d7171a04f466e8939025e18ec39e81e7027e00ee000846508f202ac238846f014232943948d5f1cc6022a003c023000e273454c8aa924761f1c5fa897d008e2edc7598aeb17a61c7c2bb4007804619f43e3897d13062fcc5db8b2b10ea03e40038a9500721c4c0238aa4800f000401187c712f619f44c18b2b09ba28844be8bf3176e03e443a898517da3ef4464800701e6119401d870b00720ad438988a307f631fc306817302d205bc92b804714aa044c07b80530f56172491583cf03b63062029cb69119219f4485832303c21ab41e686ab100a1732023c43d25b9001e00080230f8e19f44c18b2b09ba28844be8bf3176e03e443a8987108226145f68fbd1522001c6aa80d705621c4c23288ed080a31fc3068173056605bc92b8a5302321054121823d0d463e9c0834023808e04fc0238101008e047c3e3897b0cfa260c59584dd01c21ae401c82b1031e014c12791fb00463844191818a80a71f1c4c18b2b12fa2fcc03680ba808f011c0298ac300ee00044e6839506521f1c4be897b00ca01e6051806080ef00044e6839506521f1c4be8bf3176e028c7598ad700da2b6457c87150fd60fa413e8b7f0a6e4a1a036c00108ca11e42fd893f072a0ca46ec8c27134a000423284df08de15741ee835a80a71f1c4be8bf310ea011c03681eb00021f1c4be8fbd01e600ec0e68395008220940bc831306160c441a480f30f8e25f47de897b17e619f45db80f913062cac01d870b0e0213745108b69119229bc01c8881056a05841fd88a300ea31fc23781690aa6437c25c873d1e46014c915406d80021f1c4be8bf310ea03cc7de867d176e03e44c18b2b0076073438084dd144226145f683950652119423c92570bf601dc03c824d007222041fd8c7f02e605bc08980f501ee0dbc427806d24fa11bc04740798002073423284790bf60e5402089a5061611bc00b848f015501de21d893f101618ec24a406d842a396c6a381d50d59011e000839506520ab454c867d0f8e25f44c1897b17e6028c5958b691536288426e8a95000205e41ca832908b2376461383ab14a6029423284790bf624fc4d2846f0aa6157425c919706b501060008179104a0e541b98701039a38cc3d0403b8f8e25f45f9867d176e03e4679827d0fd500c6000820d041242141c4401380020ca47748be3011646b2003c2ad153226e43b580d080070cec000c0310002000c003819500260dec1718235007636e421d837700da01dc405863f08f220242fd88fc8077001c1a98007032a000400982e3000607dc35482ed006210f466e893900da2f4c31d873d11fa0634055400d88d2018a003c00300620004003815d14fe2a2c006837b1bbe1f043e2897d176e3e6c1d98d1f1aaa18ec31f825b00da119448384790af602cc53e8a89206e0b02012cd1f0049000e001803103fa001e00083e50019000600080310076004c0f28195030601b403c8191008208d403583530376001c7898f9b1232264c7068095008e18fc2cc8fc71e2e250c2054095806200040f2803b002601e4020823500d60d4c0c181951c1a1c547cd803904c622b41fb845903da23f412e83011ac901e60368031002600ec3e0837b000204140e8807905f20c5c08a82dd17aa42d411892c3098a143c078868f214d01e6000803103ca00ec0098459046e01ac1c9835311863e6c034ce0d0072098a01dc001000700c40ef4001800600c401d815d027a0004281806b0f8a01b44be897b17e625445b480a9008e05c201dc00100d201e4036829b0bb200c454581d1136a000c3e0837b0e2a01440a38335106604cc3e28037195e03d41b2897d12f634345f98bb716d218343f58fc707d2101c7f78e870bf200ea03cc00300d629f40188a8b136a1f144be898300ca34345f98bb712ce0812034c0010062000c22c850300d601b403c8095008e16643e2897d12f62dac0038068812b00c43e2897d176e001c8c38a9b067e2892043c445121d01e63318a9c80cf1f244c28bed13062f144be8bb700de012c033816d0fda05bc0b98414807b2da45308bd30b3218fc11f8b6b0079019e7cd804b00ce01e40c08983178a182c15a8293101101e63e4898517da1924134406f8e3a0bd43f582a11bad019e38d858719e614dc92440018002000a012cf2b01ca2312001c0310006047c12781650f8a2e1c72a40238f8a260c5958dbf0431000e001800d150e140c1c38a5d06f6009422c803100da019c1df8023015e1f12034cb6900d1008e22483310bb2074422c846508f2008c03185fb206e169c0f487af029e0372011c46508f20dac1df87150bb2273456b91f3067a258c3b98f9b004647d45e880b880cf000c54386631531000e001803103f9000e00192b10049000e00680670a06009400187c480cf00943a18c090c92191c3e2845912fa260c0038b2b10122a4c1aa86a480072e34001823710961d0c40381a10c7610ec4c18b2b08ca021c55c9151059e054a031c36b007717ec00b402580622a2c006838714c22b6403687c512fa260c4bd800716562da455d8a9d08b211240ce863b0c8e08e40128465010e2b7a011c47908ca490c01188070bf601bc39e81ef002d00e63248e388063004c01c86a9007600c40ca81f70a7e0b8c1bf873d135e08d417681911c2a) (ReplayFast.packedGroup 6 0x260c5f98bb7165621d4048838d013e2a4201cc001000e0ca403f82370072025a03cca5d071a2aa201cc7c51306305c3b5800700f20e346068a530072053203cc0010f8a260c5958c1712fa1dac003837b1522295435c803901463a3426c8e55102e04b439e810d257600ea03bc15f0716043a036c00706f601b408f807702a20e3c087816500f204fa03dce33184e1e8203cc001062620941b981790652023c00e89a3030e38cc39387a0803b0004194808f0c5609cc0bd8313104a0dcc04d8657003a3e4c00b84730a2900760818fed20de467c00e83b480ef000403683ab027d01b600080070f8a25ec4be832900da1dac1bd807b00f101c63e2897b16d2162a036c077000e0dec3e2897d17e62edc03680b3000205e4412810b008201c2036c00710ea0dec062806d041634ec0a584070fd502ce00080c500460ca4412830b062202042f38075074202cc241801708e639041da40c5800205e441281d11eb2020433a847b0bce436418882a28103121c184407b81b61f144be898317e62edc5958875013d01de03b80010626010441287c512fa2edc3f583e917c21e3203bc001062601040bc882500ee1f144be8bb70fd21fac30683e9068201ec3c6407192fa2edc3f583e900e101ee243893e80ef000418980410652023c3e2852912fa2fcc5db88750fd21fac13e83f90542475454c40718f464064246406f90ea203420340598002309c23791b50aba304202bc3b10a2a05fc62d402f81020b4413f81be800f00bc02b812f005e015c0038bd300e204fa02bc007005e015c09e87c712fa25445f9817101e604fa02bc02f027e00bc02b812f000200bc070815f02ca337431d89390e7a119401d8479043a495c0278001005e119423c925702a2057c07087c712f624e40c3874f03ae2f9466e8983182e1dac0c780071aaa0ad402c810f0096212465a85c5064605dc708405980021b2403d8397061e039a02bc02f027e000401780e1000e05943e3897d17e62544038880b10122f9431d873d17a6119403783ab08f200ec0a8804f030e08746e1874f0972130425e85c1019e00e412d890700ae189c02c824880e3000421d8329195a1f041ca8197176208c407a8077133e033c124406f8e0200bc3e3898517da001c00083ab02a211e441281650f820ca41ca8133017e043c4cf80cf0492105407a81b90bba0f4a024c003152629a40379180808b03c4043402f808a073402480950f8e33cc0ba897d13062fcc5db89671da600bc6a091490e82238c0ff8ce70ee2178c31e402f80921f1c06280bd009201140628095039a33cc30683e9000e04740a38ac700021f041948395033e00bc000839506520d3c1ab9299019e07d45d8889b00e100be00083950652067c23487c1005e0c344eb8584823b000469b82db101103160008049008a07343e3897d17e633cc306809507d2001c31087c106520e5409a80a7069e43e4886808b08a241ba043c0010f82338a02fc1cd176e04aa024c08700921dac02281cd000e1aa43e38cf312fa25ec3088bf3176e3b4c3f58d41018a2bac1fc805f1545031654882f1080600fa043c049008a07343e4898f12fa35045f98bb702963b4c33f84068093047422c876b008a073400386a9018a1f1c4be897b17e62edc76980490fd60fec1fc813b0c1e021c55983ef023504ee08e8045000e0314306813980020ca41ca81790682123c2438846823b047402281cd0f9625f45f98007131e0fa409ac0010f82271c05c4133800216c43e7411d800e1b2402281cd0f8e25f45db87eb01cb0fa405740b980020e545bf834f03ea033c808807180020ca455c8a5f0c8229d2024c1cd1da6052c3f58175153619fc8d48070808b012402280070f8e25f45f9897b0dae1aa40b5811900ca02e40728a688173001c04e80b900921f1c05e804482331c5476940e5800626e420840b98002000c0248119028e001c3e3898517da25f45db897b08b2011436b86a906520e540cf91ad01d2009c0b580e5017233cc3f5861107d20d5c107829100ca20ba08cc0490f8e011408c80bd952a271405e4119800e04560008b970f820ca40468337011e1d8403985130df6273c1458915014104261de8ab28093001c3b580450dae1aa402440dd80020e541948dd90eae20941d58179017e34d436c91ad051601d404585170df5011608a8045000e03cc54a87c712fa2edc2db8aeb1549027609d8000808b04543e3897d176e001c08487010fd61fa41f4860d008a051c000868d0f820ca41ca819f08d208a41af855d0dd60272022c001022a1f1c4be8bb702121c043f4860d0fd60fa400383a9172e011406e8001065243e422882ae81df03bc1814115822a1f1c4be8bb702320474380812b8fd62a541f88aa4823b05140034119800e03ce23280f2822b0424089c023184d04260218006820f00043ab8b970f9d010e00083950652010c2ff830c81e7132400040e78bb60472071c0bd1529037600084690412071a021c001072a0ca43e085ff127e0f4c0cb91f91fda08c400b8469008606cc16440bf8f82193a05ec065158d02e6032903e816720940e5848f074102be03d8000815300042ec80e9138e495c2e181c10952131a050c001072e029a04ac7c71772461a03bc00101d20da48d64071800603e44174053a5aa19d2023c093090e31e41da40238002)))) (q (q (ReplayFast.packedGroup 6 0x69c0004145888600020a1c179000105061d58000827724d4000413993a2000209bc32d000104ce0e2800080ff01fc0004131851e0002097cb7f000104b64e3800082572694000412585c20002045c08b0001048648a8000823b249400040ad800602b208ccb970001023e0478000811b02340004115a58a0002089cdef0001043688c8000820b3f7c00040ff87da000207ec003105d028e051800081db03b400040efa1e60002075d0f9000103a67bc800081cf000c19340e39bb20002070c99f0001037e5d8800081bb0e5400040db81d6000206cc0e90001033e1948000819b0d5c00040cb86ba0002063c35f000103161ac8000817b0cac00040bb882e000205cc419000102ce2078000815f0d4400040ab84120002054c3a90001029e1cb800080e30e64000406f8bce0262028c071027e000401f807100de01dc3e3897b16d203a402885d9013600041cc81308137000423c846524ad01c6037876b00e20244053809b0d521f144be897b176e34b4084409b8122026a053c03f01221844552860f00be271402786a90f8e25f44bd8bb709d6046c178810880e301bc038801a813700fc02f89c50f8a499c5e98aa5158625f44c1840308821014595871280bf2a9430789c514de013c56192f50241006e3e2897d176e001c04d926702960fa414a805f0b4e11a400d409b8f8a25f45f980070c1a02640e680850975026602f846901b1024600080e9000e0cac1cc8915138e267c52283e903c6499c25d82550c1a1c040e685c11e3e08ea038c00101d2001c1958399138e267c1f4805f039a12ea037c06f0002001c195807f012201c2037c06f0f8a260c595800700aa024405d40859da60494203405580020cac076829500be179c234805500c611bc488406f8002001c195807f010a01bc048c001075e1b246dc90f30a4e0d92037c1cd09761f144be8bb702962fcc0374085800203b414a80690bfa032a02fc001052a017a034c001041207c202fc28910721a547bc87270c3d006e0008007052a336c21d84551016005c31d801a807f000401f824b000d012608c89d4807f0004003928b109500e600084bb01323102003c007007e00e4024804f81522a92024c001000e00fc01c809b086100e60008069000e00fc024832900720dec032822b21f243cc0d8845705b2013c130805f20e607d4225821680d30004003803f00920dec0bd83290072019411590f921e610ec6a287c10362029c837808b09c6202c8ed8359089618ec0e0827b0a4a12c428a4065848a0e341264049800200fc02485270f8208ac87c90f31a8a16ac36284e3234212bc032813f00bf1f144be803f013a017a032c001122a271c13d9116809301943a48000808f29bc1c78a58807f0004024803f0072001c1bd80470122021419487c100d202fc23480ab04f101a601c80bd0f89011e0248069027d010e021847701120a7c0f980470bf901a601c80490f8a27140718001009200e401f8069000e0dec194830d028e067c23480ab8f8a260c4b3897d17e62b1c10d80ab0c1a17ea055ca6f0e2a2b1469b9245048221da044c76108ee2622034c04900cb00e40f54049800200fc00380690652024422c803906f6021435487c10f8a25f44c1897b17e62edc0518bc5017203cc0b587151a1a046425d86110c1e01940248a52810b0244988838f04b101a601f800706f6014400081d10109015e75987e9026e183c0c0403f811204fc0008069000e0dec01f87c1007202243e290f908a20ca4886906f0456031c4e28a950876023440588090c762b1c03280571a6d01a60008003011200fc0468555046e116400381050722230c01c8a9500d22b1a044c001007e43e42288329221a1f0401c800706f6022408a80a720de07648cf835923b60fa40fa84bb042d02262108000807f00e401f81ea80af00042fd8477090a11ec07783b0807f00e43e28983165600fc00080390652023c315815b055a015c02783b70bee1f144be8bf310ea2edc117808923e634ec0ec83d7230e276c2034089800225ec5b4800706f605ec36b808904720194008408980020ca4047862b08de02ac06680810cae44aa02bc001065201fc0f5403f823e093c14c82188073000400380af06f600e40588431013e01dc29383290f82014401f87c512fa017c3ab8057178e02240e480ff03860dd46e48c270462186c06f405780020ca46a2848708ee0dc486980568163000419486c9045643e48798d45205606c469e852720e102be0678039000e02bc05880910f8a25f45db803f027202cc0cd40b1819e001c1bd80c5027e00fe01c86a90ed62a543e2897d12f62edc4e28137156604240588eb3007d033e0008039000e0dec05783290f820eac6ec87c512fa2fcc5db80b9184e037205cc09101fa35c405c40b38226010a057c00106521f04364822b22120c4c2d883d5015e35341dd4091821e0e3c0a8406d80022e5c099403980da001c01c8431013e001c21880b3020a1dac3e28983182e3a34552838b181a024453640b394e60e2c55440a9871629ba04fc0010137271c48a827b015100e6000832900da001c01c815f071a054403f813e807301b401c809b000e29641c68aa4813700e411b806d0ed6041456187c513062cac60b8aa5181a19f426e8ab3012335540a040398002001c036832900fe01e401c87c512fa) (q (ReplayFast.packedGroup 6 0x3744cb4001804e001400580250f8a25f45db8189000100be3068062802f1a3405e80ab044a31ba000c00d000e02f405387c101de03ac0508fed08aa41bc8cf8017230e0fa400080c6802f08ac00380bd0f82003405380eb08aa40dc00b868d08964a540d2856f03a5009e002806b000d00960028039004a1f040274025807200bc01381cd00160014354800d000e0efc21887c719e602544be897b0c22183c5f98049006a100c08d802505e205aa027c00d000e02cc06e812f08922f5452283b88073009c0e68005001a001c05e80a70f8203bc07580a108aa41bc04592a7018900be013802f000e0734002800d008200f42188038805f0014013800708ca029c01e91ed023a137c0744027800a006e00380bd0d1a00343e08153051208c405f854100fa02bc1f34011887603aa005c00b004e073400887c5097625f45f98bb71da6052c0ba801b0c1e2a942018ac505e2046a00dc01b0023009c0e6800b0ed60014354800d000e0efc01784310f8e33cc4be897b17e62edc76987eb02ea013c3078011006b29ac01a8aaa809f009c0e6800b001a00bc2188cf30c1a0014003803d88ca1f04043813702721a3c0ac85ac8023100c08d82f1002100be00286c9004e073407284ba804f002c3b580050d52003436b804f0f8a25f44c18985176e2f1460b8bed007a10c4013805114b229bc55284eb02462acc02580d500aa1fa43f5860f030206a44438867015a11742308809005e1f7202ac71f009603040d4891310ce1564056869d1d26117c39c4051800a001c346875713c601ba027c007000a1d5c01fc0bd0d1a1f040a9822d18d500f64e980048057001c01f80288017001c1df845900161f144be8bf3176e00ac0e6814b09763b4c0ba803d009e183c562803514dd013e005802b039a12ec3e2897d176e052c5f980848057001400587c512f61dac35480070dae1a343ab89e3021201ba005c00701660014005802b0f8a25f45f98134806b030c07e402b800e02cc08c88250291002e0038005020e0102002c051000a34ec0e68035001a013c218800b0f9633cc4c78c4112fa260c3078611080600ac595811b00ca0bc456b4051800a34ec0e68035001a013c21887cb19e612ec4be8bf310ea101a005c035001a10c43e5897d17e621d45db8d3b039a001c1df8cf3097603e48d4817501f90016002800d00a2093436b8035009e10c412287c712fa25ec4848b69047e166400383bf17a63f1c31f8d8b16d610fc07b831900161d9c480850900ba183c155400580a207ac0288007006a0104006824d0f8a25f45f98875176e10c4122898312ce001456c8a730e2a3e6c0338e94800b014401a800d0f8a001c02082451aaa11944be8bf310ea2edc218847900c60afc74682631f7a13ac002875f023500164c38841130a2fb44c18b2b12fa2edc006824d1f7a13ac0028577010606f40b98415045d014636b8035001a015403485990f8a01444be897b138a29645618a6f08b23ef402f84f880a3003400383bf0f8a260c4bd8a59101a2b0c5958b6909ba0142034c00700c30a5404c85e701760a049044055800e013c01a80290dae1dac00684310f8e25ec030805512fa2fcc43a8983165601a46798c7f054a10140324069800e013c01a80290dae1dac00684310f8e25ec030805512fa2fcc43a8bb70c1e303427580d680cb048c3894029817a1194014829501d248241f08a45019a0d9c0b0404f806a0136003804181660134522812e806b00d40f58041006a1f144be8bf310ea08dc3b5800d14b22a940348ac2808300d401ec84b000d00e63068cf2806b00d469d803d000e02f40538038806b00c401e800d006a06240328cf3097618341f4800d000e02f40538155026603140ae80db02b601d42628517096e139c0498dcb0b1a41b433a4035800e03b401e80bd014e421425d83e9018a036c0ad8c2700ea131428b88f08063001c05e80a901c604c4059800d0892442c7f6803504a21234245866d006100f638a8237001a001c1df804f008229844ea8ad90f8a25ec01e8069871a0342020c04f001a01a4020807900aa0e3431f80fb012d01563e2898312f62cac5b4805480d3013c0e686d70f8e25ec030804f0f8e260c595897b16d2010402a897d17e621d411b80d080ab003400383bf14aa2aa471f805194420292020c3130081013e0e68701046e0034003803f15b2013c03289d501a22ab2027c465017a02cc054813b011e04540a6815d09be056c3098d7d058213146e5403f80aa001a006c00d027e00fc0068051024201a402781f5043a01dc45c4051801a01440ec813f00d3001c038803f017a036409680b90136013c070898b016d013e00380bd00fd0036006806902ca00fc31f89c50122013c001c00314dd02460b38bdf01d501a600380bd00fe0242006c00702ce1f04089805100b601a4006809b007e2a944e2804f14de1f24679897d13062edc4b387eb09d60a9c13e406981360592006c167000e026c02880eb0876114c22a87c500b625f45db87e90c1a36d4034800c82cf059c0488007017a01fc0b3c05103d505960288ac6804b048c012405b8e02016c0ec411388aa044a093c0bd08ca1eea001c00308210006093800082c3099c000415d8c4600020adc625000105560bd80008193032400041538aa200020a7c78d000105360d180008293) (ReplayFast.packedGroup 5 0x3c4ca89990e9a1924260826f002100360058009000e037409280bf0089002e0058007014e02c2005c06d000d002600480010006176406c80070f8204b4090811307d203a40fa89af0c5600fc2e18129097226da004c141013d001e0008009000e058c4ed800103ee000c00984eb0ea21d4c00587e90fda1014006400b80060014308860f0302002a009c00113262e2c11c81ba801b000c00280c10017355415a4009801600040068163002600a40f6921100060004004812903da11940b1867d01a625142a640138002003405e816300c207b400480010006029c0dd8e5501462512008c8411099003e00191cd15d5003600081990002001c0fb8353087a2f4c000800703ee0d4c0068cdd0c76134c01d400d800215b2003c00b000e166431f800d0002058c412867d019e03740a180e30376042c688873d001e0022006c001000e058c000831301522094067814306e6038c0dd807b134607b2003c007001700040cc4007904a001c0128040800f00040018353028206440b180dd003a08d40dd804b000e07b409480090cd6331c4a2894b12a22d842728b3f04e2157c7a489011021001e06e8141003a008c23c8465002617ec3d7893f0256119426f8058800b0004108400383060006000813f000e0004002813d001a0544001815f071a1f1c4c189670016061c0ec825f1b660044109400b8036001e00180050002047c09e800d02a2057c1c687c713062cac14c8c1e800b00340008151004e057c1c6802b001600140c38007017a0efc3e3897b16d200b408785990c7e2f4c6f08af516d60c6421d80f5016a1f041bc80e7042a07e400a402d80222f4a015c00b000a001c23c803c804f009c005c005001600040f389da8017000408f8005043a061c0068151000e0efc0f3800b02be0e343e38807201225f44c18bf312a22cac510828309ba39bc0d0802c804b02cc2328479007204ec0a78159085a1132005c0070082001c0598001000a079c23280bd015204ec04780c509be022c2568bbd0a29001600d8001000600340a8815f071a0404015400380620132000c00d001600943e2897d17e601240008003000a1f144be8bb7005e052c005918707d20004003860d001a1f0401380470f6a11a4118804f1fda12cc4bc8035216e15cc146404f817a0442023c007004e1f04306800d017a00e47f68047010208cc2298378808f14549168034807302f441f80810a2100d60c48052805f0004005800d004a1f144be8bf3009200bc001c04700062b1a017c00b000e001401784bb07d20d8a017c007000a1c0402d89a102ae11546118d6707d211a40179266804f001c059800d0f82))) (q (q (ReplayFast.packedGroup 3 0xddc075401380161a3404485fc801f002c04e800700161a34021808c8017001c00081de8013001c00081e4800f00040cc800f0012001c005802117c225e408189db01261cf42718c6a8017002c00380f1002647b2008c08b0021004e000800b000e03c474c812903da003c016863f017a04e434780c900224214330865f100e04340828d048023000407885c1194a12e40398dc3041e2c9c065899507d20a72007c007001600363e0846501e6049c09b803d02721a3c26f84d702b203fc03a400b80020d4c00681f7001608d40048191000e06ec007803301e5003e0008003000a10f41f881ed02520e94291893919ba) (ReplayFast.packedGroup 2 0x6407589011676004424b8506802b003c00081ec8027003c0e68002801f0004003800f028e004c0cc800b0f8200dc0a240138002066400083530026045c00480131f362f4c00480010016000c00287c106a61c5421d858f01be007c02b401381e6002a007c00f005a002a007c00b001e005c009800b0002)) (q (ReplayFast.packedGroup 1 0x40cc8001000e003c1a988fd0af2003c0008009000a002c0018007002a004c1d280cf11fa03740dd8f9b014611e404d8963017e1c1c6d9843b0b1e) (ReplayFast.packedGroup 0 0x3800f000213540058001000600340cc4003800600545ed80088007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472306 : (runProg 6 (evenMask 217) (s2472306,get4 s2472306 0) p2472306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h42 h43 h44 h50 h52 h58 h59 h61 h63 h64 h91 h100 h107 h112 h114 h122 h125 h127 h191
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472306 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3209 u122 122) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u50 Z860 50),(R Z3958 u42 42),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1494,Z2317⟩,⟨⟨(R u7 Z295 7),Z3446,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,(R Z4051 u100 100),Z1039,Z1039⟩,Z1626,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u91 Z512 91),Z3663,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1189,Z1860,Z2753⟩,⟨⟨(R u70 Z670 70),Z3861,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1388,Z2005,Z2888⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3308,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z3982,Z925,Z925⟩,Z1518,Z2360⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3517,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),Z4088,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1656 1),(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z560,Z3724,Z560,Z560⟩,(R u57 Z1226 57),Z1895,(R u50 Z2771 50)⟩,⟨⟨(R u7 Z706 7),Z3897,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1408 91),(R u57 Z2083 57),Z2909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3339,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z962,Z4006,Z962,Z962⟩,(R u63 Z1544 63),(R u43 Z2395 43)⟩,⟨⟨(R u65 Z402 65),Z3570,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1113 7),(R Z4114 u42 42),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u50 Z1705 50),Z2644⟩,⟨⟨Z596,Z3783,Z596,Z596⟩,Z1286,(R u70 Z1938 70),(R u63 Z2808 63)⟩,⟨⟨(R Z763 u48 48),(R Z3915 u100 100),(R Z763 u48 48),(R Z763 u48 48)⟩,Z1430,(R Z2168 u122 122),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3408,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z998,Z4028,Z998,Z998⟩,Z1601,(R u112 Z2473 112)⟩,⟨⟨Z451,Z3617,Z451,Z451⟩,⟨(R u71 Z1152 71),Z4159,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1784,(R Z2721 u61 61)⟩,⟨⟨Z633,Z3826,Z633,Z633⟩,(R u91 Z1350 91),(R u7 Z1973 7),Z2844⟩,⟨⟨(R u1 Z809 1),Z3940,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1477 u125 125),Z2276,(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z3968,Z873,Z873⟩,Z1500,(R Z2327 u125 125)⟩,⟨⟨(R u71 Z303 71),Z3472,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,Z4058,Z1048,Z1048⟩,Z1631,(R u57 Z2503 57)⟩,⟨⟨Z529,Z3672,Z529,Z529⟩,Z1196,(R Z1875 u5 5),Z2757⟩,⟨⟨(R u70 Z677 70),Z3866,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1392,(R Z2033 u48 48),Z2892⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3317,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z931,Z3988,Z931,Z931⟩,Z1523,Z2365⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3524,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),Z4096,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1675 65),Z2594⟩,⟨⟨Z572,Z3739,Z572,Z572⟩,(R u121 (R u91 Z1246 91) 121),Z1905,Z2783⟩,⟨⟨(R u71 Z721 71),Z3901,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1412,(R u121 Z2107 121),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z141,Z3372,Z141,Z141⟩,⟨(R Z974 u52 52),Z4010,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u91 Z1561 91),(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨(R u65 Z411 65),Z3591,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1122 7),(R Z4120 u42 42),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1743 u100 100) u114 114),Z2680⟩,⟨⟨Z609,Z3789,Z609,Z609⟩,(R Z1294 u58 58),(R u70 Z1946 70),(R u63 Z2817 63)⟩,⟨⟨(R u112 Z772 112),Z3921,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1450 u61 61),(R u43 Z2185 43),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3417,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1002,Z4034,Z1002,Z1002⟩,(R Z1611 u64 64),(R u112 Z2478 112)⟩,⟨⟨Z463,Z3627,Z463,Z463⟩,⟨Z1158,Z4165,Z1158,Z1158⟩,Z1800,(R Z2726 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3830,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1356 91),(R u7 Z1978 7),(R Z2858 u127 127)⟩,⟨⟨(R u65 Z828 65),Z3944,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1481,Z2287,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z896 u114 114),Z3972,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1509,Z2339⟩,⟨⟨(R u71 Z311 71),Z3501,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4077,Z1057,Z1057⟩,Z1637,(R u121 Z2529 121)⟩,⟨⟨(R Z549 u44 44),Z3689,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1204,Z1880,Z2761⟩,⟨⟨(R u7 Z688 7),Z3875,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1396 u27 27),(R u112 Z2045 112),Z2900⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3321,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z939 91),(R Z3992 u100 100),(R u91 Z939 91),(R u91 Z939 91)⟩,Z1529,(R u112 Z2369 112)⟩,⟨⟨(R u1 Z376 1),Z3547,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),Z4100,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1682 65),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z577,Z3746,Z577,Z577⟩,(R u121 (R u91 Z1255 91) 121),(R u6 Z1918 6),Z2794⟩,⟨⟨(R u71 Z729 71),Z3905,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1416,Z2152,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3378,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z978,Z4016,Z978,Z978⟩,(R u91 Z1566 91),(R u112 Z2464 112)⟩,⟨⟨Z422,Z3602,Z422,Z422⟩,⟨(R u7 Z1129 7),Z4136,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u43 Z1748 43),(R (R Z2696 u100 100) u114 114)⟩,⟨⟨Z616,Z3803,Z616,Z616⟩,Z1306,(R u70 Z1951 70),(R u63 Z2823 63)⟩,⟨⟨(R u112 Z784 112),Z3929,(R u112 Z784 112),(R u112 Z784 112)⟩,(R Z1454 u61 61),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3086⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3433,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,Z4039,Z1019,Z1019⟩,Z1615,(R u112 Z2483 112)⟩,⟨⟨Z472,Z3645,Z472,Z472⟩,Z1172,(R (R Z1820 u44 44) u52 52),Z2733⟩,⟨⟨(R u6 Z650 6),Z3837,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1370 91),(R u71 Z1993 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z837 65),Z3948,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1485,(R Z2301 u61 61),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u112 Z3304 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z3976,Z905,Z905⟩,Z1513,(R u112 Z2356 112)⟩,⟨⟨Z315,Z3510,Z315,Z315⟩,⟨(R u6 Z1067 6),Z4084,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1644 1),(R u50 Z2548 50)⟩,⟨⟨(R Z553 u44 44),Z3718,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1213,Z1886,(R u50 Z2766 50)⟩,⟨⟨(R u7 Z700 7),Z3879,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1404 91),(R u57 (R u43 Z2076 43) 57),Z2904⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3331,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z3998,Z952,Z952⟩,Z1533,Z2380⟩,⟨⟨(R u1 Z386 1),Z3564,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),(R Z4108 u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1693,Z2637⟩,⟨⟨Z583,Z3776,Z583,Z583⟩,(R u121 Z1261 121),(R u6 Z1924 6),(R Z2804 u114 114)⟩,⟨⟨Z739,Z3911,Z739,Z739⟩,Z1420,(R Z2164 u122 122),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3385,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z987,(R Z4021 u42 42),Z987,Z987⟩,Z1587,(R u112 Z2469 112)⟩,⟨⟨(R Z443 u42 42),Z3611,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u71 Z1144 71),Z4154,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u43 Z1754 43),Z2701⟩,⟨⟨Z625,Z3817,Z625,Z625⟩,(R Z1318 u122 122),(R u7 Z1965 7),Z2835⟩,⟨⟨(R u1 Z798 1),Z3933,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1462,(R u112 Z2262 112),Z3098⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3439,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4045,Z1032,Z1032⟩,Z1621,(R u112 Z2487 112)⟩,⟨⟨(R u43 Z481 43),Z3656,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1181,(R (R Z1824 u44 44) u52 52),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3854,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1374 91),(R u71 Z2000 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u50 Z849 50),Z3954,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1490,Z2309,(R (R Z3205 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3210 u122 122),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u50 Z863 50),Z3961,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1496,(R Z2323 u125 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3456,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,(R Z4052 u42 42),Z1041,Z1041⟩,Z1627,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R Z522 u107 107),Z3665,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1191,Z1866,(R u50 Z2754 50)⟩,⟨⟨(R u70 Z673 70),Z3862,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1389,Z2011,Z2889⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u112 Z3309 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z926 91),Z3983,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1519,Z2361⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3519,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1076 6),(R Z4090 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1661,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨Z563,Z3733,Z563,Z563⟩,(R u57 Z1234 57),(R Z1900 u69 69),Z2777⟩,⟨⟨(R u71 Z714 71),Z3898,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1409 91),(R u121 Z2096 121),Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3341,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z963,Z4007,Z963,Z963⟩,(R u63 Z1549 63),(R u63 Z2396 63)⟩,⟨⟨(R u65 Z403 65),Z3581,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1116 7),(R Z4117 u42 42),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1715 u42 42),Z2645⟩,⟨⟨Z599,Z3784,Z599,Z599⟩,(R Z1291 u58 58),(R u70 Z1940 70),(R u63 Z2811 63)⟩,⟨⟨Z766,(R Z3916 u100 100),Z766,Z766⟩,Z1431,(R Z2169 u122 122),Z3052⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3412,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z999,Z4029,Z999,Z999⟩,Z1608,(R u112 Z2474 112)⟩,⟨⟨Z457,Z3619,Z457,Z457⟩,⟨(R u71 Z1153 71),Z4160,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1794 u100 100) u107 107),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z635 6),Z3827,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1353 91),(R u7 Z1974 7),Z2845⟩,⟨⟨(R u65 Z821 65),Z3941,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1478 u125 125),Z2278,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z876,Z3969,Z876,Z876⟩,Z1502,(R Z2328 u125 125)⟩,⟨⟨(R u71 Z308 71),Z3488,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z4059,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1634,(R u57 Z2505 57)⟩,⟨⟨Z532,Z3674,Z532,Z532⟩,Z1198,(R Z1876 u5 5),(R u50 Z2758 50)⟩,⟨⟨(R u70 Z679 70),Z3868,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1393,(R Z2035 u48 48),Z2896⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3318,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z933 91),Z3989,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1525,(R u112 Z2366 112)⟩,⟨⟨Z368,Z3531,Z368,Z368⟩,⟨(R u70 Z1089 70),Z4097,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1676 65),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z574,Z3742,Z574,Z574⟩,(R u121 Z1249 121),(R u6 Z1912 6),Z2787⟩,⟨⟨(R u71 Z723 71),Z3902,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1413,(R u121 Z2109 121),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z161,Z3373,Z161,Z161⟩,⟨(R Z975 u52 52),Z4011,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1562,(R u112 Z2410 112)⟩,⟨⟨(R u65 Z412 65),Z3593,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1124 7),(R Z4121 u42 42),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1744 u114 114),Z2682⟩,⟨⟨Z610,Z3791,Z610,Z610⟩,(R Z1295 u58 58),(R u70 Z1947 70),Z2819⟩,⟨⟨(R u112 Z775 112),Z3922,(R u112 Z775 112),(R u112 Z775 112)⟩,(R Z1451 u61 61),(R u43 Z2188 43),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3424,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1003,Z4035,Z1003,Z1003⟩,(R Z1612 u64 64),(R u112 Z2479 112)⟩,⟨⟨Z466,Z3633,Z466,Z466⟩,Z1163,Z1803,Z2729⟩,⟨⟨(R u6 Z644 6),Z3832,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1360 91),Z1979,Z2859⟩,⟨⟨(R u65 Z830 65),Z3945,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1482,Z2289,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3301,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z897 u114 114),Z3973,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1510,(R (R Z2351 u42 42) u48 48)⟩,⟨⟨(R u71 Z312 71),Z3505,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),(R Z4078 u100 100),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1638,(R u121 Z2531 121)⟩,⟨⟨(R Z550 u44 44),Z3690,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1207,Z1881,Z2762⟩,⟨⟨(R u7 Z691 7),Z3876,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1400 u27 27),(R u112 Z2051 112),Z2901⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3323,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z942 91),(R Z3993 u42 42),(R u91 Z942 91),(R u91 Z942 91)⟩,Z1530,(R u112 Z2371 112)⟩,⟨⟨(R u1 Z377 1),Z3550,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1097 70),(R (R Z4102 u42 42) u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1684 65),Z2624⟩,⟨⟨Z578,Z3756,Z578,Z578⟩,(R u121 (R u91 Z1257 91) 121),(R u6 Z1920 6),(R Z2800 u114 114)⟩,⟨⟨(R u71 Z730 71),Z3906,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1417,Z2156,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3380,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z981,Z4018,Z981,Z981⟩,(R u91 Z1571 91),(R u112 Z2466 112)⟩,⟨⟨Z424,Z3603,Z424,Z424⟩,⟨(R u7 Z1130 7),Z4137,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1749,(R (R Z2697 u100 100) u114 114)⟩,⟨⟨Z618,Z3805,Z618,Z618⟩,Z1307,Z1952,(R u63 Z2824 63)⟩,⟨⟨Z786,Z3930,Z786,Z786⟩,Z1456,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3095⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3434,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,Z4042,Z1022,Z1022⟩,Z1616,(R u112 Z2484 112)⟩,⟨⟨Z473,Z3652,Z473,Z473⟩,Z1174,(R Z1821 u44 44),Z2736⟩,⟨⟨(R u6 Z651 6),Z3839,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1371 91),(R u71 Z1994 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z840,Z3951,Z840,Z840⟩,Z1486,(R Z2302 u61 61),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3305,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z3979,Z911,Z911⟩,Z1514,(R u112 Z2357 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3512,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z4085,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1647 1),(R u50 Z2551 50)⟩,⟨⟨Z554,Z3719,Z554,Z554⟩,Z1216,Z1889,Z2767⟩,⟨⟨(R u7 Z701 7),Z3881,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1405 91),(R u57 (R u43 Z2078 43) 57),Z2906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3333,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z956,Z4003,Z956,Z956⟩,Z1534,Z2382⟩,⟨⟨Z391,Z3566,Z391,Z391⟩,⟨(R u70 Z1103 70),(R Z4109 u100 100),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1694,Z2641⟩,⟨⟨Z586,Z3778,Z586,Z586⟩,Z1269,(R u6 Z1925 6),(R Z2805 u114 114)⟩,⟨⟨Z745,Z3912,Z745,Z745⟩,Z1421,Z2165,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3386,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z990,Z4023,Z990,Z990⟩,Z1589,(R u112 Z2470 112)⟩,⟨⟨(R Z446 u42 42),Z3613,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨(R u71 Z1146 71),Z4155,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u43 Z1760 43),Z2704⟩,⟨⟨(R Z627 u69 69),Z3823,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1319 u122 122),(R u7 Z1967 7),Z2836⟩,⟨⟨(R u1 Z804 1),Z3934,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1468,Z2265,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3441,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z4046,Z1034,Z1034⟩,Z1622,Z2488⟩,⟨⟨(R Z495 u27 27),Z3658,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1184,(R (R Z1825 u44 44) u52 52),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3858,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1375,(R u71 Z2002 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u50 Z854 50),(R Z3955 u100 100),(R u50 Z854 50),(R u50 Z854 50)⟩,Z1491,Z2311,(R (R Z3206 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3231 63),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z866,Z3962,Z866,Z866⟩,Z1497,(R Z2325 u125 125)⟩,⟨⟨(R u71 Z301 71),Z3469,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,Z4054,Z1043,Z1043⟩,Z1629,(R u57 Z2499 57)⟩,⟨⟨Z527,Z3668,Z527,Z527⟩,Z1193,Z1869,Z2755⟩,⟨⟨(R u70 Z674 70),Z3863,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1390,Z2017,Z2890⟩⟩,⟨⟨⟨Z35,(R u112 Z3310 112),Z35,Z35⟩,⟨Z928,Z3984,Z928,Z928⟩,Z1520,Z2362⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3521,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1077 6),(R Z4091 u42 42),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1670 65),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z565,Z3735,Z565,Z565⟩,(R u57 Z1235 57),(R Z1901 u69 69),Z2781⟩,⟨⟨(R u71 Z717 71),Z3899,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1410 91),(R u121 Z2098 121),Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3351,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z972,Z4008,Z972,Z972⟩,(R u63 Z1550 63),(R u63 Z2398 63)⟩,⟨⟨(R u65 Z405 65),Z3585,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),(R Z4118 u42 42),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1724,Z2646⟩,⟨⟨(R Z601 u5 5),Z3786,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1292 u58 58),(R u70 Z1941 70),(R u63 Z2814 63)⟩,⟨⟨(R u112 Z769 112),(R Z3917 u42 42),(R u112 Z769 112),(R u112 Z769 112)⟩,Z1439,(R u43 Z2181 43),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3413,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1000,Z4030,Z1000,Z1000⟩,(R Z1609 u64 64),(R u112 Z2476 112)⟩,⟨⟨Z459,Z3620,Z459,Z459⟩,⟨(R u71 Z1155 71),Z4162,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1796 u100 100) u107 107),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z638 6),Z3828,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1354 91),(R u7 Z1976 7),(R Z2856 u127 127)⟩,⟨⟨(R u65 Z824 65),Z3942,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1479 u125 125),Z2280,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,Z3970,Z882,Z882⟩,Z1505,Z2329⟩,⟨⟨(R u71 Z309 71),Z3489,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),Z4060,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1635,(R u121 Z2525 121)⟩,⟨⟨Z535,Z3675,Z535,Z535⟩,Z1200,(R Z1878 u5 5),(R u50 Z2759 50)⟩,⟨⟨Z682,Z3873,Z682,Z682⟩,Z1394,(R u112 Z2039 112),Z2897⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3319,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z935 91),Z3990,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1526,(R u112 Z2367 112)⟩,⟨⟨(R u1 Z370 1),Z3545,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z4098,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1679 65),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z575,Z3743,Z575,Z575⟩,(R u121 Z1251 121),(R u6 Z1914 6),Z2788⟩,⟨⟨(R u71 Z726 71),Z3903,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1414,(R Z2112 u107 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z162,Z3375,Z162,Z162⟩,⟨(R Z976 u52 52),Z4012,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1563,(R u112 Z2412 112)⟩,⟨⟨Z417,Z3596,Z417,Z417⟩,⟨(R u7 Z1126 7),Z4134,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1745 u100 100) u114 114),Z2691⟩,⟨⟨Z612,Z3792,Z612,Z612⟩,Z1301,(R u70 Z1949 70),(R u63 Z2820 63)⟩,⟨⟨(R u112 Z778 112),Z3927,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1452 u61 61),(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3425,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1004,(R Z4036 u100 100),Z1004,Z1004⟩,(R Z1613 u64 64),(R u112 Z2480 112)⟩,⟨⟨Z468,Z3635,Z468,Z468⟩,Z1168,Z1806,Z2730⟩,⟨⟨(R u6 Z647 6),Z3833,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1365 91),(R u71 Z1988 71),Z2863⟩,⟨⟨(R u65 Z832 65),Z3946,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1483,(R Z2297 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u112 Z3302 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3974,Z898,Z898⟩,Z1511,(R (R Z2352 u42 42) u48 48)⟩,⟨⟨(R u71 Z313 71),Z3508,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),(R Z4079 u42 42),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1639,(R u121 Z2532 121)⟩,⟨⟨(R Z551 u44 44),Z3696,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1210,Z1883,(R u50 Z2764 50)⟩,⟨⟨(R u7 Z694 7),Z3877,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1402 91),(R Z2060 u100 100),Z2902⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3325,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z947,(R Z3994 u42 42),Z947,Z947⟩,Z1531,Z2372⟩,⟨⟨(R u1 Z382 1),Z3555,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1099 70),(R Z4104 u100 100),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1685 65),Z2626⟩,⟨⟨Z579,Z3763,Z579,Z579⟩,(R u121 (R u91 Z1258 91) 121),(R u6 Z1921 6),(R Z2801 u114 114)⟩,⟨⟨(R u71 Z732 71),Z3907,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1418,Z2158,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3382,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z984,Z4019,Z984,Z984⟩,(R u91 Z1572 91),(R u112 Z2467 112)⟩,⟨⟨Z427,Z3609,Z427,Z427⟩,⟨(R u71 Z1139 71),Z4138,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u43 Z1751 43),(R (R Z2699 u100 100) u114 114)⟩,⟨⟨Z619,Z3806,Z619,Z619⟩,Z1312,Z1958,Z2829⟩,⟨⟨Z792,Z3931,Z792,Z792⟩,Z1459,(R (R u43 Z2196 43) u59 59),Z3096⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3436,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1025 u5 5),Z4043,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1617,(R u112 Z2485 112)⟩,⟨⟨Z474,Z3653,Z474,Z474⟩,Z1176,(R Z1822 u52 52),Z2745⟩,⟨⟨(R u6 Z653 6),Z3840,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1372 91),(R u71 Z1997 71),(R Z2882 u52 52)⟩,⟨⟨Z845,Z3952,Z845,Z845⟩,Z1487,Z2304,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u112 Z3306 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z919 u27 27),Z3980,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1516,(R u112 Z2358 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3514,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z4086,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1649 1),(R u50 Z2560 50)⟩,⟨⟨Z556,Z3721,Z556,Z556⟩,(R u57 Z1223 57),Z1890,Z2768⟩,⟨⟨(R u7 Z703 7),Z3895,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1406 91),(R u57 (R u43 Z2080 43) 57),Z2907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3335,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z957,Z4004,Z957,Z957⟩,(R u63 Z1538 63),(R u43 Z2393 43)⟩,⟨⟨(R u65 Z396 65),Z3568,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,(R Z4110 u100 100),Z1105,Z1105⟩,(R u50 Z1696 50),Z2642⟩,⟨⟨Z587,Z3780,Z587,Z587⟩,Z1274,Z1926,Z2806⟩,⟨⟨Z751,Z3913,Z751,Z751⟩,Z1427,(R Z2166 u122 122),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3388,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z992,Z4026,Z992,Z992⟩,Z1590,(R u112 Z2471 112)⟩,⟨⟨Z448,Z3615,Z448,Z448⟩,⟨(R u71 Z1148 71),Z4156,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u43 Z1763 43),Z2712⟩,⟨⟨(R Z628 u69 69),Z3824,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1320 u122 122),(R u7 Z1968 7),Z2838⟩,⟨⟨(R u1 Z806 1),Z3935,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1471,(R u112 Z2268 112),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3443,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1035,Z4049,Z1035,Z1035⟩,Z1624,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u91 Z503 91),Z3660,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1186,Z1852,(R Z2751 u125 125)⟩,⟨⟨(R u70 Z667 70),Z3859,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1386,(R u71 Z2003 71),Z2886⟩,⟨⟨Z856,(R Z3956 u100 100),Z856,Z856⟩,Z1492,Z2313,(R (R Z3207 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z872,Z3967,Z872,Z872⟩,Z1499,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z302 71),Z3470,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,Z4057,Z1045,Z1045⟩,Z1630,(R u57 Z2502 57)⟩,⟨⟨Z528,Z3670,Z528,Z528⟩,Z1194,(R Z1874 u5 5),Z2756⟩,⟨⟨(R u70 Z676 70),Z3864,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1391,Z2023,Z2891⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3312 u127 127),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z929 91),Z3987,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1522,Z2363⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3522,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1079,Z4093,Z1079,Z1079⟩,(R u65 Z1673 65),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z569,Z3737,Z569,Z569⟩,(R Z1237 u27 27),(R Z1904 u69 69),Z2782⟩,⟨⟨(R u71 Z720 71),Z3900,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u91 Z1411 91),(R u121 Z2100 121),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3353,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z973 u52 52),Z4009,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1555 u27 27),(R u63 (R u43 Z2399 43) 63)⟩,⟨⟨(R u65 Z409 65),Z3589,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1120 7),(R Z4119 u42 42),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1742 u100 100) u114 114),Z2678⟩,⟨⟨(R Z602 u5 5),Z3787,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1293 u58 58),(R u70 Z1944 70),(R u63 Z2815 63)⟩,⟨⟨Z771,(R Z3918 u42 42),Z771,Z771⟩,Z1440,(R u43 Z2183 43),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3415,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1001,Z4032,Z1001,Z1001⟩,(R Z1610 u64 64),(R u112 Z2477 112)⟩,⟨⟨Z460,Z3621,Z460,Z460⟩,⟨(R u71 Z1156 71),Z4163,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1797 u100 100) u107 107),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z641 6),Z3829,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1355 91),(R u7 Z1977 7),(R Z2857 u127 127)⟩,⟨⟨(R u65 Z826 65),Z3943,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1480 u125 125),Z2283,Z3178⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z894 u114 114),Z3971,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1508,Z2337⟩,⟨⟨(R u71 Z310 71),Z3500,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1055 u69 69),Z4061,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1636,(R u121 Z2528 121)⟩,⟨⟨Z538,Z3683,Z538,Z538⟩,Z1202,Z1879,(R u50 Z2760 50)⟩,⟨⟨Z686,Z3874,Z686,Z686⟩,Z1395,Z2040,Z2898⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3320,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z937,(R Z3991 u100 100),Z937,Z937⟩,Z1528,(R u112 Z2368 112)⟩,⟨⟨(R u1 Z373 1),Z3546,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),Z4099,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1681 65),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z576,Z3745,Z576,Z576⟩,(R u121 Z1252 121),(R u6 Z1915 6),Z2793⟩,⟨⟨(R u71 Z727 71),Z3904,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1415,Z2150,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3376,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z977 u52 52),Z4015,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u91 Z1565 91),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z421,Z3598,Z421,Z421⟩,⟨(R u7 Z1127 7),Z4135,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1746,(R (R Z2694 u100 100) u114 114)⟩,⟨⟨Z613,Z3801,Z613,Z613⟩,Z1303,(R u70 Z1950 70),(R u63 Z2821 63)⟩,⟨⟨(R u112 Z781 112),Z3928,(R u112 Z781 112),(R u112 Z781 112)⟩,(R Z1453 u61 61),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3083⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3427,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,(R Z4037 u42 42),Z1013,Z1013⟩,Z1614,(R u112 Z2482 112)⟩,⟨⟨Z469,Z3641,Z469,Z469⟩,Z1170,Z1812,Z2732⟩,⟨⟨(R u6 Z648 6),Z3835,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1369 91),(R u71 Z1991 71),Z2869⟩,⟨⟨(R u65 Z834 65),Z3947,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1484,(R Z2299 u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3303,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z3975,Z902,Z902⟩,Z1512,(R (R Z2355 u42 42) u48 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3509,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1065 6),Z4081,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1640,(R Z2537 u114 114)⟩,⟨⟨(R Z552 u44 44),Z3716,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1212,Z1884,(R u50 Z2765 50)⟩,⟨⟨(R u7 Z695 7),Z3878,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1403 91),Z2064,Z2903⟩⟩,⟨⟨⟨Z88,Z3328,Z88,Z88⟩,⟨Z951,Z3997,Z951,Z951⟩,Z1532,Z2374⟩,⟨⟨(R u1 Z383 1),Z3563,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1100 70),(R Z4107 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1687,Z2627⟩,⟨⟨Z580,Z3775,Z580,Z580⟩,(R u121 Z1260 121),(R u6 Z1923 6),(R Z2802 u114 114)⟩,⟨⟨Z735,Z3908,Z735,Z735⟩,Z1419,Z2161,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3384,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z986,(R Z4020 u100 100),Z986,Z986⟩,(R Z1584 u127 127),(R u112 Z2468 112)⟩,⟨⟨Z433,Z3610,Z433,Z433⟩,⟨(R u71 Z1142 71),Z4153,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1752,Z2700⟩,⟨⟨Z622,Z3811,Z622,Z622⟩,(R Z1317 u122 122),(R u7 Z1962 7),Z2833⟩,⟨⟨(R u1 Z795 1),Z3932,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1460,(R u112 Z2261 112),Z3097⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3437,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1027 u5 5),Z4044,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1618,(R u112 Z2486 112)⟩,⟨⟨(R u43 Z478 43),Z3654,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1178,(R (R Z1823 u44 44) u52 52),(R Z2747 u125 125)⟩,⟨⟨Z656,Z3841,Z656,Z656⟩,(R u91 Z1373 91),(R u71 Z1999 71),(R Z2883 u64 64)⟩,⟨⟨Z847,Z3953,Z847,Z847⟩,Z1488,Z2306,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u112 Z3307 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z924 u27 27),Z3981,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1517,(R u112 Z2359 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3515,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),Z4087,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1653 1),(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z557,Z3722,Z557,Z557⟩,(R u57 Z1225 57),Z1892,(R u50 Z2770 50)⟩,⟨⟨(R u7 Z704 7),Z3896,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u91 Z1407 91),(R u57 Z2081 57),Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3337,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z959,Z4005,Z959,Z959⟩,(R u63 Z1543 63),(R u63 (R u43 Z2394 43) 63)⟩,⟨⟨(R u65 Z399 65),Z3569,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,(R Z4111 u100 100),Z1110,Z1110⟩,(R u50 Z1699 50),Z2643⟩,⟨⟨Z590,Z3782,Z590,Z590⟩,Z1280,(R u70 Z1935 70),Z2807⟩,⟨⟨(R Z761 u48 48),Z3914,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1428,(R Z2167 u122 122),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3390,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z995,Z4027,Z995,Z995⟩,Z1595,(R u112 Z2472 112)⟩,⟨⟨Z450,Z3616,Z450,Z450⟩,⟨(R u71 Z1150 71),Z4158,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1769,Z2713⟩,⟨⟨(R Z632 u69 69),Z3825,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1321 u122 122),(R u7 Z1971 7),Z2839⟩,⟨⟨(R u1 Z808 1),Z3936,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1476 u125 125),(R (R Z2273 u100 100) u107 107),(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3445,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1037,Z4050,Z1037,Z1037⟩,Z1625,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u91 Z506 91),Z3661,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1187,Z1857,(R Z2752 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3860,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1387,(R u71 Z2004 71),Z2887⟩,⟨⟨(R u50 Z858 50),(R Z3957 u42 42),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1493,Z2315,(R Z3208 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472306 ok2472306)
