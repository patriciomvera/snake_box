import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2314630 : Store4 := (node (node (node (node (node (lf 286739) (lf 131953275011240) (lf 14967087259) (lf 69826438225983)) (node (lf 101715094462613) (lf 102816351084699) (lf 130307497681093) (lf 3162407)) (node (lf 1335331) (lf 6778691653) (lf 68726792478821) (lf 3342701)) (node (lf 129204227498147) (lf 6375989323) (lf 140203773485263) (lf 138550948364346))) (node (node (lf 1679533) (lf 1387141674337452052) (lf 16980353229) (lf 141304224751857)) (node (lf 102814874558611) (lf 1024061) (lf 131407277777123) (lf 3440955)) (node (lf 1351717) (lf 56630687883331) (lf 139104396091627) (lf 3408249)) (node (lf 7315234853) (lf 7583965261) (lf 141303419363565) (lf 136353804124246))) (node (node (lf 10134659219) (lf 104465551376534) (lf 140202699579551) (lf 3482023)) (node (lf 6241624093) (lf 69823216705583) (lf 132506789404841) (lf 3375445)) (node (lf 56628003282983) (lf 1486246156383649867) (lf 9298240007368016167084) (lf 3408255)) (node (lf 7449485359) (lf 1531274456545771540) (lf 1859763) (lf 128658296356966))) (node (node (lf 117108525703317) (lf 1531963) (lf 15504007331) (lf 3293455)) (node (lf 4228112411) (lf 5570601027) (lf 13355938164705535475754) (lf 3514795)) (node (lf 128105521160359) (lf 14027432139) (lf 69826438291535) (lf 1376296)) (node (lf 16040583343) (lf 122610110881943) (lf 2072701) (lf 16040583343)))) (node (node (node (lf 1597587) (lf 417811) (lf 14899970202) (lf 1720444884026638398)) (node (lf 119307280490633) (lf 846779546229620890) (lf 1062977070778040516) (lf 3162411)) (node (lf 2886000675) (lf 125908377182403) (lf 68726792478765) (lf 3375473)) (node (lf 129205167055019) (lf 14027448523) (lf 9372026984762366017742) (lf 125358553464916))) (node (node (lf 1433759) (lf 12416606375) (lf 1135028616360984732) (lf 141304157634800)) (node (lf 10671579283) (lf 139100906021037) (lf 131407277777063) (lf 3408193)) (node (lf 6778331173) (lf 127008023044291) (lf 130307900350669) (lf 3506553)) (node (lf 12684992683) (lf 16107839692) (lf 141303419314385) (lf 1884262))) (node (node (lf 12013723795) (lf 991289) (lf 7181475939) (lf 3178761)) (node (lf 14832345243) (lf 17114325179) (lf 136904835899561) (lf 3490133)) (node (lf 11745435815) (lf 15772262603) (lf 1957999) (lf 92369177608216)) (node (lf 4228243495) (lf 119311307415701) (lf 25233924152) (lf 139653412798566))) (node (node (lf 1237015) (lf 34638576115755) (lf 1876069) (lf 3277077)) (node (lf 6375858207) (lf 15235326147) (lf 131407411962059) (lf 3457381)) (node (lf 6789194545579406164104) (lf 14027432133) (lf 132507192090855) (lf 131952670539816)) (node (lf 3288703017) (lf 122060287959190) (lf 208915598639164) (lf 3288703017)))) (node (node (node (lf 145138219417609) (lf 1466531) (lf 1810525) (lf 140754603065566)) (node (lf 7969822190145161576596) (lf 8389107771) (lf 1062977070777794724) (lf 3309873)) (node (lf 11476967587) (lf 125358554259650) (lf 68727060930637) (lf 3482023)) (node (lf 1053944578930204834) (lf 13893198023) (lf 9372026984762097385646) (lf 136353669906516))) (node (node (lf 1204243) (lf 12819259559) (lf 1576312102153994270) (lf 3219847)) (node (lf 1286173) (lf 138551150198940) (lf 1071984270166999206) (lf 3490115)) (node (lf 125905424130211) (lf 126458200121538) (lf 139104396091621) (lf 3375485)) (node (lf 15906250925) (lf 5839151171) (lf 8892402629997261095088) (lf 2064508))) (node (node (lf 1677893651) (lf 3825541145) (lf 6913024067) (lf 3244301)) (node (lf 14832345237) (lf 17114325151) (lf 1080992019110461608) (lf 3473751)) (node (lf 127005338427555) (lf 1053955576194228418) (lf 62129856897071) (lf 1245208)) (node (lf 11879702695) (lf 118761551593620) (lf 141303956185305) (lf 139653681234026))) (node (node (lf 118208171548823) (lf 11584825526706189451290) (lf 1603340847750594628) (lf 3162395)) (node (lf 10671579287) (lf 1017924579749298371) (lf 1071986469458493610) (lf 3457383)) (node (lf 1400875) (lf 15906480325) (lf 140203907735783) (lf 116560715481146)) (node (lf 11216124826914795126824) (lf 119311441764505) (lf 141304224653501) (lf 11216124826914795126824)))) (node (node (node (lf 630829) (lf 4094058517) (lf 1567320846287601692) (lf 140203706269886)) (node (lf 1269787) (lf 68723570860077) (lf 1612349146651181094) (lf 3473717)) (node (lf 15235080355) (lf 5839052867) (lf 110016382146554406048989228) (lf 3473779)) (node (lf 7315234859) (lf 16040714439) (lf 1657386792662171728) (lf 125358687682646))) (node (node (lf 1812127763) (lf 104465954128038) (lf 14967038111) (lf 3326211)) (node (lf 2214830101) (lf 4228341791) (lf 132506789404901) (lf 3195211)) (node (lf 125355601207458) (lf 180324605132808) (lf 139104396091565) (lf 3473789)) (node (lf 8707709976289488486564) (lf 51132995625029) (lf 811091) (lf 131956697071716))) (node (node (lf 5704491029) (lf 16711622825) (lf 15369789635) (lf 3162383)) (node (lf 2214846487) (lf 1441185969646010400) (lf 1925227) (lf 3211615)) (node (lf 1384489) (lf 6241787981) (lf 61030076833871) (lf 138548666662936)) (node (lf 12819226795) (lf 1540282755446358038) (lf 140754200363224) (lf 138555109113976))) (node (node (lf 14429708439) (lf 103916399648923) (lf 1603340847750348836) (lf 3178785)) (node (lf 14966579351) (lf 55530505150531) (lf 62129722712165) (lf 3178861)) (node (lf 10994736874783114616866) (lf 5436465223) (lf 140203907735727) (lf 126456320278586)) (node (lf 132503030833321) (lf 119311374647448) (lf 140754468831420) (lf 132503030833321))))) (node (node (node (node (lf 548899) (lf 1466419) (lf 14832722075) (lf 210015244632158)) (node (lf 119307280507029) (lf 855787295844221098) (lf 130307766132933) (lf 3211559)) (node (lf 2617548835) (lf 55531042086981) (lf 59930565189709) (lf 3162479)) (node (lf 129205167038635) (lf 6375989319) (lf 140203773485231) (lf 139650460008506))) (node (node (lf 13691617436) (lf 1387139474911428628) (lf 16980353181) (lf 141304291885304)) (node (lf 10537361555) (lf 8389107741) (lf 128108608643271) (lf 3522875)) (node (lf 2751766563) (lf 56630687948871) (lf 132507057873101) (lf 3424633)) (node (lf 7315365933) (lf 1513271052884099148) (lf 141303419363561) (lf 138552827412566))) (node (node (lf 10403094675) (lf 1515577) (lf 1144036915261587614) (lf 3514795)) (node (lf 10805813403) (lf 69823216705567) (lf 136904835915945) (lf 3391829)) (node (lf 1324083581899038754) (lf 113813212455107) (lf 8855504637150434525356) (lf 3441023)) (node (lf 3154468903) (lf 1531270608053633044) (lf 1851570) (lf 131956831289446))) (node (node (lf 85772108734610) (lf 34638710399027) (lf 15772442819) (lf 3326223)) (node (lf 6375596059) (lf 97322144410151951708749891) (lf 13355938164155175485482) (lf 3375461)) (node (lf 101716705222821) (lf 13758980293) (lf 69826438291503) (lf 125355600674856)) (node (lf 8781505959783715651750) (lf 119311441649815) (lf 68726792364093) (lf 8781505959783715651750)))) (node (node (node (lf 1597603) (lf 3959840803) (lf 122060556288154) (lf 141304358887647)) (node (lf 119309428007061) (lf 855786745484361882) (lf 1062977070778040484) (lf 3195179)) (node (lf 3422871587) (lf 125908377247941) (lf 68727060930661) (lf 3408241)) (node (lf 129205167022243) (lf 14027448519) (lf 9372026984762366017710) (lf 126458065109076))) (node (node (lf 1695903) (lf 12416606359) (lf 1826911) (lf 3162371)) (node (lf 12550660251) (lf 139100906021021) (lf 128108608413863) (lf 3440961)) (node (lf 6778363941) (lf 127008023109831) (lf 130307900350637) (lf 3539321)) (node (lf 15906218155) (lf 5839167571) (lf 141303419314353) (lf 1917034))) (node (node (lf 12013756563) (lf 3825541145) (lf 6778806339) (lf 3211529)) (node (lf 10805813397) (lf 140200551866543) (lf 136905372803241) (lf 3359063)) (node (lf 127005338443943) (lf 13893198019) (lf 62129856929895) (lf 102264782405656)) (node (lf 7449468967) (lf 121510330671253) (lf 25233924152) (lf 131957099724906))) (node (node (lf 1252017190694215698) (lf 94902964506261946789871642) (lf 59930162520101) (lf 3211543)) (node (lf 10805829787) (lf 13624729795) (lf 129207851638955) (lf 3359079)) (node (lf 8560118005452542083208) (lf 14832771277) (lf 140203907735787) (lf 136350717116456)) (node (lf 62125695672361) (lf 118761685827734) (lf 1711436585126035516) (lf 62125695672361)))) (node (node (node (lf 1245321) (lf 1466515) (lf 68725718556749) (lf 140754603065534)) (node (lf 7969822186296669536392) (lf 4094124077) (lf 1892455) (lf 3375413)) (node (lf 12013838499) (lf 1026937276964839618) (lf 68727060930605) (lf 3359091)) (node (lf 1053944579064422562) (lf 14966972619) (lf 9372022478413690945710) (lf 138552693194836))) (node (node (lf 1543675923) (lf 12819259543) (lf 1576329145188204574) (lf 3227907)) (node (lf 2214830107) (lf 138551150084252) (lf 1044962122311188646) (lf 3424585)) (node (lf 125905692565667) (lf 126458200178887) (lf 132507057823949) (lf 3391869)) (node (lf 12684992677) (lf 5839151123) (lf 9445818464107209818288) (lf 2080894))) (node (node (lf 5704425491) (lf 8120639529) (lf 6913024035) (lf 3260685)) (node (lf 14832607389) (lf 1144019321196232862) (lf 1117020816129425576) (lf 3195229)) (node (lf 15503515811) (lf 1679437) (lf 69826572574799) (lf 125354526933016)) (node (lf 12819243183) (lf 120960574849172) (lf 141303956185273) (lf 136355548954736))) (node (node (lf 14429659287) (lf 11584834533905444192282) (lf 1603340847750594596) (lf 3195163)) (node (lf 12819095707) (lf 1613893) (lf 1062978719843958954) (lf 3359083)) (node (lf 58827831877675) (lf 15906611405) (lf 132507192058063) (lf 117660227125306)) (node (lf 97318524526761) (lf 136903762043033) (lf 141304224522429) (lf 97318524526761)))) (node (node (node (lf 147339658756124) (lf 3422855189) (lf 14832804045) (lf 141304359002361)) (node (lf 32437673631771) (lf 68723570860061) (lf 1612345298024710182) (lf 3506485)) (node (lf 12013887651) (lf 6912794691) (lf 110016824881924623630434348) (lf 3506547)) (node (lf 4094042157) (lf 16040845519) (lf 1657386792662171696) (lf 126458199326806))) (node (node (lf 3422740499) (lf 104465954128022) (lf 17114587343) (lf 3350935)) (node (lf 6241394717) (lf 8523341883) (lf 136904835916005) (lf 3342667)) (node (lf 125355869642914) (lf 180325276221448) (lf 139104127590605) (lf 3539325)) (node (lf 1433647) (lf 51132995624981) (lf 811059) (lf 136354743648356))) (node (node (lf 10182981046451145187346) (lf 16711622809) (lf 15369789603) (lf 3211535)) (node (lf 4228128799) (lf 1441185969377509408) (lf 61030211084331) (lf 3277151)) (node (lf 97318121824421) (lf 7315529805) (lf 61030076833839) (lf 102265856147496)) (node (lf 16040452267) (lf 1540278906820018198) (lf 140754200363192) (lf 139654620758136))) (node (node (lf 963857191877664914) (lf 103916399583387) (lf 130307766132963) (lf 3277089)) (node (lf 14966841503) (lf 55531042021443) (lf 68727060930667) (lf 3195245)) (node (lf 102816082665643) (lf 6376005711) (lf 140203773485287) (lf 128655343566906)) (node (lf 97318457409704) (lf 136354006220952) (lf 140754468700348) (lf 97318457409704))))) (node (node (node (node (lf 141841429446674) (lf 483379) (lf 14966939803) (lf 210015244632126)) (node (lf 119307280507017) (lf 855787295844221082) (lf 130307766132901) (lf 3227943)) (node (lf 2885984291) (lf 117111747289283) (lf 59930565189677) (lf 3244399)) (node (lf 102816082649251) (lf 7449731143) (lf 140203773452495) (lf 117661971955796))) (node (node (lf 385055) (lf 1387141673934684180) (lf 139103053717709) (lf 141304291885296)) (node (lf 12550643867) (lf 8389107757) (lf 128108608643239) (lf 3350935)) (node (lf 6778298403) (lf 118211393151171) (lf 132507057873069) (lf 3449251)) (node (lf 11879686315) (lf 14027440332) (lf 141303419363505) (lf 139652339056726))) (node (node (lf 12013707411) (lf 466985) (lf 1859683) (lf 3547567)) (node (lf 10537361557) (lf 12819325103) (lf 136905372803301) (lf 3424597)) (node (lf 96218610196643) (lf 13893214411) (lf 9298240007368015970476) (lf 3473791)) (node (lf 4228243499) (lf 1531274456545656852) (lf 2039929) (lf 136354877866086))) (node (node (lf 116558702747794) (lf 34638710399019) (lf 15772442787) (lf 3178773)) (node (lf 4228112407) (lf 13356277955) (lf 131407546245323) (lf 3391845)) (node (lf 128105521160357) (lf 14832738507) (lf 110620845065368920025317422) (lf 126455112319016)) (node (lf 1450033) (lf 122609976533143) (lf 208915598770268) (lf 1450033)))) (node (node (node (lf 13020446866) (lf 3959840787) (lf 14765605018) (lf 141304358887615)) (node (lf 6789122479188201341064) (lf 1548349) (lf 1044961022799544484) (lf 3244331)) (node (lf 6644129827) (lf 116561924366530) (lf 62129722662989) (lf 3441009)) (node (lf 837765199746654370) (lf 14966989007) (lf 8855513644349823500462) (lf 128657088397396))) (node (node (lf 1695919) (lf 12819308695) (lf 69825364418639) (lf 3187075)) (node (lf 12550627475) (lf 103916332482716) (lf 131407143297191) (lf 3522881)) (node (lf 10773348923201055662114) (lf 117661570228418) (lf 139104127639757) (lf 3187075)) (node (lf 11879686309) (lf 5704933443) (lf 9445818464107210014928) (lf 1966192))) (node (node (lf 801725406134829203) (lf 8120639529) (lf 6778806307) (lf 3178765)) (node (lf 14832378013) (lf 140200551866527) (lf 1117024664621465828) (lf 3408215)) (node (lf 15503532199) (lf 15772278987) (lf 69826572574827) (lf 116558433779736)) (node (lf 7449600047) (lf 120960776315076) (lf 25233924152) (lf 136355146301546))) (node (node (lf 10268893331) (lf 11584834534455804051498) (lf 55531981545509) (lf 3277079)) (node (lf 12819112095) (lf 15235342531) (lf 1071986469458690250) (lf 3408231)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 132507192090831) (lf 138549740404776)) (node (lf 7583703085) (lf 122060220711062) (lf 1711436585126035516) (lf 7583703085)))) (node (node (node (lf 1376393) (lf 12550824099) (lf 68725718556701) (lf 140754602934462)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 61029808365639) (lf 3391797)) (node (lf 11476983971) (lf 125358554316997) (lf 68726792429645) (lf 3391859)) (node (lf 1417261) (lf 16040714443) (lf 1974385) (lf 139652204838996))) (node (node (lf 1812111379) (lf 12013854871) (lf 14967038159) (lf 3252619)) (node (lf 1946378261) (lf 1564735) (lf 1071984270166769830) (lf 3457353)) (node (lf 125905692598437) (lf 5436399685) (lf 132507057823917) (lf 3416479)) (node (lf 15906218149) (lf 12470386349580669698066) (lf 9445818464106941382832) (lf 126459138850916))) (node (node (lf 1946361877) (lf 8120639513) (lf 15504023779) (lf 3293453)) (node (lf 1302559) (lf 4228358193) (lf 1117024664621465768) (lf 3277149)) (node (lf 15503581351) (lf 7315497035) (lf 69826572574767) (lf 128653061865496)) (node (lf 16040468655) (lf 1761367) (lf 141303956054201) (lf 138554572243056))) (node (node (lf 10671546515) (lf 105016045559963) (lf 1603336999258325028) (lf 3244315)) (node (lf 14966579355) (lf 5704818755) (lf 1071985919098699946) (lf 3391851)) (node (lf 58827831894059) (lf 8707854109071898132676) (lf 132507192058031) (lf 1523770)) (node (lf 132503030849709) (lf 136903762026649) (lf 139104127525053) (lf 132503030849709)))) (node (node (node (lf 1417373) (lf 4093943829) (lf 16980353237) (lf 141304359002353)) (node (lf 1270031589472165906) (lf 499757) (lf 1612349146650951718) (lf 3359035)) (node (lf 15235113123) (lf 6912860231) (lf 110016824868412175078228012) (lf 3252619)) (node (lf 7315267629) (lf 8781650092566125297862) (lf 13577312605488510795824) (lf 128657222615126))) (node (node (lf 5570224147) (lf 101167016493206) (lf 17114587295) (lf 3416479)) (node (lf 4093878293) (lf 8523341871) (lf 128108608659625) (lf 3211601)) (node (lf 1368103) (lf 1663051) (lf 139104127590573) (lf 3359103)) (node (lf 3288719399) (lf 46734814781461) (lf 679987) (lf 138553766936676))) (node (node (lf 117108257235091) (lf 136901614182553) (lf 15772475619) (lf 3244303)) (node (lf 6375612447) (lf 1441184869865881632) (lf 59930565173291) (lf 3318163)) (node (lf 128104447402149) (lf 6241755205) (lf 69826438324303) (lf 116559507521576)) (node (lf 12819226791) (lf 1540282755446259734) (lf 140754200232120) (lf 139654889193596))) (node (node (lf 1253401) (lf 105015911276699) (lf 128108474425541) (lf 3227941)) (node (lf 1297054836638056472) (lf 5704884293) (lf 62129722712141) (lf 3244397)) (node (lf 129204361732267) (lf 7449747535) (lf 131407411994831) (lf 131953878499386)) (node (lf 131953275027628) (lf 136354006204568) (lf 139104060407996) (lf 131953275027628))))) (node (node (node (node (lf 1335443) (lf 417827) (lf 14899970250) (lf 210015244501054)) (node (lf 119309428007063) (lf 855787295844155546) (lf 128108474179749) (lf 3309863)) (node (lf 6644080675) (lf 125907840311491) (lf 68726792478797) (lf 3285391)) (node (lf 129204361715875) (lf 7449862223) (lf 140203773452463) (lf 1736788))) (node (node (lf 148439304618014) (lf 1387141674337337364) (lf 139103053717661) (lf 141304291852528)) (node (lf 102815008776339) (lf 8389107741) (lf 131407277777095) (lf 3375425)) (node (lf 3020234789) (lf 127007486173379) (lf 139104127639781) (lf 3473785)) (node (lf 11611234469) (lf 16107839694) (lf 141303419347177) (lf 1867876))) (node (node (lf 10403111059) (lf 466969) (lf 6913040483) (lf 3383707)) (node (lf 12684861595) (lf 12819325087) (lf 132506789388457) (lf 3473749)) (node (lf 11342766243) (lf 13758980291) (lf 9298240007367613317292) (lf 3539327)) (node (lf 7449468971) (lf 121510599237829) (lf 3080313) (lf 138553901154406))) (node (node (lf 116558702772373) (lf 33539064487979) (lf 8634112179769926238370) (lf 3227925)) (node (lf 6375596055) (lf 13624713411) (lf 130307900334283) (lf 3424613)) (node (lf 128105521225897) (lf 15906480331) (lf 110621361578709332567638062) (lf 128654135607336)) (node (lf 7583703087) (lf 122060287959238) (lf 208915598770236) (lf 7583703087)))) (node (node (node (lf 2751668233) (lf 1532083) (lf 14899822746) (lf 141304358756543)) (node (lf 7969714099905612644488) (lf 499771) (lf 1062975421309026468) (lf 3309867)) (node (lf 11208532131) (lf 125358017388738) (lf 62129722662957) (lf 3457393)) (node (lf 1053937981860438178) (lf 16040730831) (lf 9372026984762365821102) (lf 131955623329876))) (node (node (lf 13825851550) (lf 12416508055) (lf 69825364418591) (lf 3195139)) (node (lf 837756402579759250) (lf 138551150198956) (lf 1071984270166999238) (lf 3547567)) (node (lf 95119098552483) (lf 126457663250626) (lf 139104127639725) (lf 3219847)) (node (lf 12685025453) (lf 5704933395) (lf 9445818464107210014896) (lf 2031736))) (node (node (lf 1220629) (lf 8120639513) (lf 7181492323) (lf 3195149)) (node (lf 12684861589) (lf 17114325167) (lf 9150666052579048063144) (lf 3424599)) (node (lf 11745419427) (lf 15772246211) (lf 69826572574823) (lf 117657945423896)) (node (lf 11879702699) (lf 120960776315028) (lf 25233924152) (lf 138554169589866))) (node (node (lf 10671562903) (lf 11584834534455804051482) (lf 59930162274341) (lf 3424537)) (node (lf 14966595743) (lf 15235375299) (lf 1071986469458690218) (lf 3424615)) (node (lf 8560118009301034107016) (lf 14832738501) (lf 132507192090799) (lf 139649252048936)) (node (lf 7583703081) (lf 136903762043093) (lf 141304224653533) (lf 7583703081)))) (node (node (node (lf 368669) (lf 12550824083) (lf 1567303803253391388) (lf 1153061708313116862)) (node (lf 7969822190145161560200) (lf 8389107771) (lf 1612349146651181126) (lf 3424565)) (node (lf 12013854883) (lf 1630279) (lf 68726792429613) (lf 3424627)) (node (lf 3020251173) (lf 14966972615) (lf 62129856946257) (lf 1753174))) (node (node (lf 5570207763) (lf 12819161239) (lf 17114587351) (lf 3285391)) (node (lf 6241361947) (lf 4228341807) (lf 1071983720075411622) (lf 3162443)) (node (lf 94569275629730) (lf 180325276237892) (lf 139104396091597) (lf 3441021)) (node (lf 15906349229) (lf 1744981) (lf 9445818463007429755056) (lf 128658162139236))) (node (node (lf 5704458261) (lf 12416524441) (lf 15772459235) (lf 3326221)) (node (lf 2214846491) (lf 1441185969646010416) (lf 1117024664621449384) (lf 3342685)) (node (lf 1035923583082487970) (lf 5436448837) (lf 69826438324327) (lf 131951596797976)) (node (lf 11745452199) (lf 1540282755446358086) (lf 136904835801273) (lf 139654083887216))) (node (node (lf 14429642899) (lf 103916399648939) (lf 13134568224772871192612) (lf 3277083)) (node (lf 12819095703) (lf 6778560579) (lf 1941613) (lf 3457387)) (node (lf 58827831861283) (lf 1695823) (lf 140203907735759) (lf 125356808634426)) (node (lf 132503030849705) (lf 136354006221012) (lf 140754468831452) (lf 132503030849705)))) (node (node (node (lf 1679517) (lf 1387141674337452068) (lf 14832803997) (lf 141304358969585)) (node (lf 10671595675) (lf 499741) (lf 13208364209366475784230) (lf 3391803)) (node (lf 8338730055520019054755) (lf 6912925767) (lf 132507057873125) (lf 3375481)) (node (lf 4094009381) (lf 7583965263) (lf 1657386792661942320) (lf 131955757547606))) (node (node (lf 5570256915) (lf 104465954029718) (lf 140202699579599) (lf 3449251)) (node (lf 6241361941) (lf 8523341855) (lf 136905372803303) (lf 3342675)) (node (lf 56627600613411) (lf 1486230763086635074) (lf 9298240007368016167116) (lf 3383707)) (node (lf 4228259887) (lf 1531274456545771588) (lf 203416228479026) (lf 139653278580836))) (node (node (lf 117108525670547) (lf 136351858360472) (lf 15504007363) (lf 3260687)) (node (lf 2080595991) (lf 5033730115) (lf 13355938164705535475786) (lf 3342687)) (node (lf 128104984289447) (lf 7315628109) (lf 69826438324271) (lf 117659019165736)) (node (lf 16040452263) (lf 122610110881991) (lf 136904768684216) (lf 16040452263))) (node (node (lf 10330428896601853558792) (lf 105015911211163) (lf 128108474425509) (lf 3309861)) (node (lf 10805821596) (lf 6778626117) (lf 62129722712109) (lf 3309933)) (node (lf 102815948431523) (lf 5302214727) (lf 131407411994799) (lf 136351925076026)) (node (lf 131953275027624) (lf 14967087307) (lf 2089087) (lf 131953275027624))))))
set_option maxRecDepth 524288 in
private def p2314630 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x84c05749c1888e142c49649bf8a9213ba4dec301078926de39a89b6937718742b8861093730f5c24b86d18de21b424dbc7330bc923d611985c28e1f1c44387488f8b8e23d41df46c98d92223c11049b585761812465c31f119526ce27c895e90e3153c18f88710c0526c623f85c28cbb197401349af9102171a4d6c4b9091126ae27d85e493530024056895c934f083c2e149a58ad6186208dc11b0b85268e37984e093430d3c4078281081d267e24484a705e126761228220933713dc2454999882224924cbc2a10bd9265643587308e7b1cf44c9c73f0e1126462c884ec931f23b4301498d8422170a4c5c54b089e125a4b6c31712d924260398908931304a4433498791fa180a377c8fd12d518fe377863f0e86180a4c2c4f708e1260e02b82229137226c38a49818e8625fe39286ee924f249c2e6497d88ba13b231ec63d0e6624924bdc25b07f125e6003800908cd25de36687350e2925d622a85c292e71b2c38f497183de166a4b7c3ab077d25b62a4849692d71534301496984b208f24b3c90510d125961d583c092c7241423945cf8b9e20ec23947e7875616fc3f385cc92c3054c25b495f889211ca4aec351081d256e30e85f892b318742fb495790de089a4aac0070012119c2e146ad85b2191632286ac92a70c7c4a8c557092d1fa63f486e6929f0c7c24d494d8aae12624a5c2ff08e125261d8862a928f13dc20885fc928b0bcc1e945038892140c1818470928714042f349418c4217da49fc449127b13e42384813800a1a0c317c72f0c5d1a1640980268c6b009c32e86350d0a050a49dc4e309c20d5419f49398a021fca457c057115d24de24c880190021baa49ac249040a0a3c10f464d8c9a006a499c2a1049224c645c85e8925f0eac02b83c0925b0c04238462d849e172a315c62d0c5524ae18f83d69253171c02b89278e52190c1e048b991721cda492c2a10bd1248e02b822092430c0448fc4710fd61b9a48ec4fb12371794481c9030e65246634c84728d6f1cb435b42b185ce0d8c18942af8562007415749178bf617e42138536922b05340b6491386da0da424449118aea054425848f9865623e2487c36f061924361b783129217103c20383ed008e108c057481d88462072484c3f107d5241e12485ca920b20ec2e346c387861b0c481c63d12031c842e348ff8c0e23f63a188fb8e46171a35ac7110d69222644485c691f315cc25748f789ee122247ac88d0e4123ce0d9802291e3096c2ee48ef88ba12ba476c8850e6123ae1f985de91d3153c44a48e78ad62142438c87107ad1b3e39286ce8d971cfc36548e590d61b8a471c44f0db70c7c24b466388ae170a31dc0270c76198a31bc65f0c6e1b6c21848e1852e09ba46fc5c109dd2376056840e91b716f41e148d985ca0cba46bc0ad05152356299802291a7158430148d1910a1b8a45ec1dd05a514de29b88bc919f1fa434b48cd8fd21b12465c447092d2326223849a918f111c2a78498918b05342584835841e20d2461c5850c2123060ee802e9043208439e46958e6a1a5245fc7350dc922f629c8022893f155c24f47238c7e1c8a338c72d0ce122ee39187250d5522e631f87230b9122de30383870c0919ce3978672916b142c43348b387ae0e1430145538aa6180a323c6470e7a181a458c20f047522be1d583c2915b10d4455c34d081d22a629e8022914f15c430948a586520fb2451c72111431cd4399489f910a1a4a44ec3ef0bbd226e31e86ec913310e41f64897869e103a449c8930d852256323873d0c09224e31e88918e42172a321c6430d911ba637487110d8d223e370869a911b1cd436146998c821a62445c54f0b9e222630288878e3e221639f873c9107173c440c49710ff21ac38f487d886e0fb243dc31d092d196e32d873c90f31c74342487784da1a76323869c8cb7191c38f85cc8c63009c318865a90eb149c2fc487386460f5c1c384968c6318c4339809c90e31b3c392874290df173441cc8390d2921b61028297043d21ae39f86ea90d30c0423a4867888e11ca424c365109121961f783e890c7123424583710a6a008a430c48d09160dc4186485f8732214a42ec587073200ba42dc18b09e9216622484f909c1215e224850109bd215622485010fe6137c379c7310e7e1bca429c1e1005d214630f8610909f0d9c0d58022909b0b2430c484b8a961ea2424c3670bed211e13c8408908b05ec143484388c2170a420c45b0b8520fe2bb883d8c3a184241dc6e510731cd439048378b921eba378c7110de11fbe3f78004906b0b241424833843e20c6090848e905f083c142482d859a110430c482b850a03ec2044829815a1022320c6410dd1209e18083be904b2084365482388ba170a410c6470d81207e2478489099204da404c0050256202240ec4210045206e155852c903313bc27a81b7102f0d9c01148158c361852409c65b0c9f006c318864e9023152c24c462b8c560012407c463069e13ca406c05910170014404c01b0c561cb432648078c361842402c20f0505200e36588018c8e1ffe38f85c68ffb0b24141452d8a5e14b401147fb869a1fe621d84068fef17043f047f58a161fce15085e68fe30d2c17847ef804e18bc397865a8fdb196c01347eb8bca1fa631f87368fcf1c4c39f871e8fcb0ba417384ec8fc701cc1f547e1829a12ca3efc0c50045) (q (ReplayFast.packedGroup 6 0x2742188057076625941ae83c28cb71d8412287af0cb61d843d987af057609141478acb0f4e09843028607106e1ab439585310c8a2802356c387051e172c493872b01ba1ab257cc7ad0a9a1eaa57bc3ad075e18ba57ac45709152bce08a818c95e30fcc5584aef87561e92576c6c912c92bae108821300192ba657283ed15cf10d40174ae5865600ba571c301077e16e443449278b961c8434a8ad50d3e08142fc85f7051a1044137826d15820ebc029892695c302642044adf88ba13ba23cc30108f12b762a6879c95b71ee42a687b695b311940c084ee95af0eac1ec4ad5840a0a54569c05904410d56270835509c52b4601a809c959f115c295848e959b115425c848a959704a443789d8959304a423c4ac78a9e26d2562c7d50a9e1f1a560c1c70c6128262fd8a090bed282e20e85fb0bee06dc5058ac10a4e14ec01180c7019e10341e98ac387262782560c41d0bf617dc0db8a0b1582033c0118849081a010c5344ac1836e10741e98371061e008c17389e4957f1a8c3a34abd8976131455dc7a90a9e1eb255cc2e507d92ade1268293840a0a4a1dec2230b720ef423a48f187e623c255ac3ad075e18aa559c3f1156301cc1f44aaf828204fc3f74aad87e20f32555c12112692aa62468489036a04da489c91307492a9e0f782d6954b01cc11d42938526049c10f4aa383de167a550c6b70c9926e6227831f13712a7e29884c509152a760f7824505ad2a6e1cc832c95332a3c3d74a9786120bc254ac45509112a4e16182c10d092a462e0823a951f09342e44a8d8df620e44834a8b87ea23c2335c069047501ae317866b00d52a2610286ae950f096c2ed4a858422055a541c6af0e812a0618183be94ff172c38f888514fb0aec30346fb851e1bea53dc17d09e123560c588d494f3076c0ef811e94ef054425b4a758316148c2774a738a4613b2538c02d072629be27a86d303190e9e1c683a6929b113c4a64a6794ce29b63e885010f7d29ae2a584de94d303d40574a678fa229843df4a6593ce298e280847094c311242384a5394a61f2c28087b894a3115c3898a5094bf0e6c2c88a5d8052110a52dc5a30b4e13b252cc4630b85295e07c807a94ab117c257484b90961eaa529c4fb0a161eda528c45706120d3c1e984ed0da6103429487de949f118c39fc46500191cd61e880d107991c4e20d87128e5f01dc11d472d852e179a392c2e7060a1c6238ec8cf0bcd1c6e00f80ae8e3313b436985468e2f13bc24786a582221a9238ac12910d91c4e1ff841f0da6008a383c34f06920ffc18783cc8df708141228129043d1b8622b83090dbb0d3c17846d389da06ac27a46a5834e04da00dc6a5003500163528004804f1b7401346538e0e194a31cc7070c7118ce38e86328cfb1c7433e46678e3a199a35fc72f0df51ae639786d28d631cbc35c468b8e5e1a2a344c72d0d111a0639686808cc31c9433046af8e6a1c5234fc7350d3d197e39f865e8d471abc35142e38dc20b8a2dfc71b0b7d198638b85be8cbf1c4c2df46578e3216fa1dac6bf07690b8e35882e2804f198401346538cbe009a00dc65700351946328801a8c73194c00d40058c720012319c6330009216e232885a93bf111c4ef499f88be267a4aac04b12a929362a588e2893f113c24f4a0f8422283a488c461122127861b189e0949713242ef4a49841e2842523c0d30852291601082b294870d34203473d8e7a1812520c34d09d90e3e2d7838f0b6d28fe19a8598947b0d3422e857d09d91c461a6839c8def1c4437b47338e66172a51dc71f110a25aa34bc7250d2d28e609a848a946f085c14246f58e6a1bd2399c7330e4128d607a82848a47148c2928022946714b42fc4a3183060a0a32cc659004d28be0d5818e942b0c7c50a4a2d817e088231bc637004d195600d86dd0ca928ae2dc8470945313ec2f34a2792d6289647689aa8c5f18bc00248df91be0a0a511c117022a0a0a510c73d0b351cce39a87330bcd287e2bd8618943b075c1454a1b8aae180a50cc18b0505285e21b8618942b285424b49938992176a375c9930dd528562dc83da9427166c2f388a10e1523561458283018e20622a0c53511a914fe29f80210a8128460a68238941f054c1204a0d803e00742a14a0b883a17ec504c409080e06dc06388490045281e18f85c712e60f72502c42f0c0d280e2dd89c90c0928063b087ad0f661dd40f782bb05ad27fe196838b073216c24fec427084a008a4fdc01f00420ab24fcc0fb05a527de148877a86db0db41d247158e2a16fa4fac131091527ce2bc82cb0c2527c6262849093df06bc15649ed87de0f3a4f1c12913c626224f5c0f707d927a6168861493cf111c22487c093cb031c206489b863e16fc44d84968cb31cb432c49e38d32087a4f0c2e706a1277e24b88e508e12776067853692ef16fc4bb83d693b718a430847038e5a1c0a336c02700d6197c383866c93b3081410f46e9877e1ba423a49d78242219a4eac61f0bb1274e28085e493a313dc2f249cf827a126a4e6c4710dcb1b9439a870b12e125ee4bd85da8fd7142c3f548cd919a0efa362c7250d891fae18083bf0fd61b124dbc9b70e151b9e39286e68cdf1c9433749c993921d124e5c4eb081d1ace39286b29103171c223888093931bc424b495d8012011c4ae49c78b8e1c8439a873313312716275828a9387) (ReplayFast.packedGroup 6 0x3cc2074b8b86060bec4054b898cbe1cc25c3c393081903be07780fe92bf04ac4af4b858a5614a40114b8387b61b4424d47ef86420c8c3f748f38bf217dc24580d311e52e0615482ab13fa008c1b885f696ff282c20e85fb0bee0aa4155837100452df6052840c96f70eac02b86c907852de614281a905152dde150824502522dca4e6c4490a9a27325bac35916112dce373869708e62dc62dd821e901304944044b6f854a145c2f34335889a081c35742d58a16111c2a78b6f0c0a0cd424b86ed12fe228438685e705aa166a5b7c50b147f1d04463c8a10fe50cd62a784470a160cd430187430e8a1b9c3878a3f08e11c261f783e6866b0cd42a784470a161c3438587090dce2284442886708e217942f38605033e0bfc06088c70743193c5b343358a9e111c28585990b360e8419a84710dc6190444287390c0a17942f388c716ce03040cd864e918f153c28581c9037e231c375c6eb0b352db621f85850c312dae22f8b6988c200325b3c38301d21fb25b2c14d04b205aa5b1c05104120882408c44f102129be2e08a6e96c315a42584b5f87d60e5c46c4b5d861626b25adc04f10dd20e602b862d1072088239dc24700b5065e082819702f1041e083812c89b71a843a1826d09b61812351c9250c871a8c39d45bf8c8616fa491c24712452d660db82ac96af0b941874b4992fe1b3c5a449b3825226ca5aac60312d6153c3e04b53927e2d46468896a969f0b042aa8604915314ec4544b4d860224fa5a5c44f0d5d2d2618f8b47892e16e41eb4b45897e177a58bc211162d2d0614c8b3f8a26179a58dc1a10bcd2c3e28485e6827f114c09f849896070f3457fc2e715970d8c1874a998812280658a83d28e2b2bac2e146a7898a189232dc0b30f650c6618f8336824710741e640df86322cfa06bc3f1079d02d620e83ce8167081406f8a990ec2048c3d8829714020aec12280b50f0e035c30388b70c0a1c5435380b30e6e1cc439d86970d3a191456a826f05b2038c58d80fc81670aec06b8605048a0a5c2f384f701661bec43687a70242131432d40d7848a0a5c10287430e821d1c34b88a10d3e191456a892504de0b6420980d7159502d612282bb0169280606f8a9902461892353c297040a092c5a086930d3a09bc0718afe821b043458140b5876e02d2149c6970441048e3b0820504c218843d682bb051e091450086ab0d521a9c34b869f110a0a4c4ec826f04da181c45b86050246038c0e387ed0a9a2c3a5a1c30d091d233e46789249683092c49149c98ac20c744e488d2967f0ec41eb4b3d8976177a59dc3ab07ad2ce603a823a966f13b459ac5ef080d2a761478a9c966729a42064b1d8856102255bcb1d080d2a6606f8a990bc2188a54ccab70e861c8c54c87609663123c597c6a509e52cb622284989657084c2e14b1389721154298848a956f2adc3d78a7d0ec210ac3d8841d081202641028a8f0e421a7c58944fd874213f42cc4b2984222c9e23285c2964b0034591c21110812c860078338963f2c542064b1d81ea103258dc6530cf52c660aa84b680ff01a403f4b17829e08e258ac0c50086018a589c2bb16190a561028294956f1ebc53e8761049a1e1c55b8a8f0e421a5434f82bb0c0a22dc1478ac1840a0884137826d00a6038c5604a2d8a4e17f214ac29514592c461af864e961f1a2c0bc4b0d851e09ba585c527091d2ade12685cb10722b524cdc2990bce0664136487785860b043f6436186c20e9232dc69b091518c6476860681bf18c43d9403981be00e404e46319336196c3b082bb048a02d61028297156e1ebc43b87370e621a5c34e8885044209bc3028607116e02d401a871501c618c243bc205052e24942f3835f10ee2c2405b80bf04de088434b86a09613105c31c86d4956f22e414b8205124a179c55b80bf10df21bc1104ab786be105c36b8ab7003521de1028876960f00cc1d983d8960b115c247474f87de0fd43a74b0389ba05e2580c5c109612bf61d9803907b12b2e1028293044218e401a867701392ade4378ab693371ecc32d82bb0ec22b2c4cd8245040a0a5c57e86070e861d0434b86cf11421a7c110892504de015c1dd80df0ea20f64478879695fb081414b80e3085e09bc3cb86a10d2e088402b88f10ea1266e56587611602091410282970e2a2bf43024715840a0a5c2aa855f0ac6071c3d687ab0f5209b422e84bf0d421a8c34b873b13b21c542f3812113361e9a580c761048a081414b8aff116e2bf63a187410d2e228434f8ad505262494137841315fa19c43264aff840a0a5c32986590cee2bfc49285e70826105432688778526066443b869295ff081439b87310d2e1a7457e826e95971d8410282970f5e093456587a7106e1c8438f88a10d3e22142f3826d0c0a13dc26d81710a921a6c27787aa95fb081456a822100a6027257dc3af00a60f0232bc6f10cad22ce21688b2953f117425b49278bf617e429e881c8d5b1134225862e8cb709843d8865b14161e1a32dc7b30ec2081413082bb051e091432d80b30df608844ec87a700ae04843a888f10f2e0eac35686050e861d1c3308645088a2a7c50046ad957a2a1a34dc45508ae10c63d481e98aae1eaa059c245051e0aec10286930d361a5434e88850c861aa4137826d0c0a181c16c82d701c6071c1c380b303d219643f6863b0cf2193433986df01fa))) (q (q (ReplayFast.packedGroup 6 0x19ee33d80fc9a1b17f4685c2ab1a130aa40114d078c3a3062624c2c919021864120825714ad268e22489430a02268a0d1c1a3189134160bf8282910f172444389b49a07184c30a81db1a030e6c0174cff8ada33f62b7802e99f7293c27684f303b615b40174cf98256219c0d1821e99ef14842784cf5883e106c0114cf3840a2eaa04dc65101361972621c449188533c612b8aa499df116422d800c99db10ec675c43d005d14a6280852899d3184c532824099cf008c40e8347080d317e11e84b318be12c2672c39519c7103c43e840719c3032464f4a3581f628d266fc41b0819337627984ed03b6063266cc4ed19b213c266dc56b14e613c43098cd988ca335e0ec818c8da31b441ee4cd5898612c2669c077048129e60988a7899a3002403d4ccf8b0e186264fc0f1193d333607d8cc699970c0419b4cc98892250c28089d308e622dc060819f1611331e0798408998b017c0264cc38aee1842660c171037132fe0fa85b2997b04f46314cbb81ee013265cc38906c132de0d281fa89c305c42704cb5936a32ce476872c99630554258498f931e274a657c31f13bf155c4ef4a638892298a656c34f065932ae18f89de99530d941a84ca78eee04a43ad4ca5881e101c06480ae994700742144ca180ae31f264fc047015d3276223847099370eb4092880c93170ac4207840701920dbc21446578cae262a64cc1490471325e06782b2992b0964145811502ad32461678c90992710fc2c086109923160c3094c8f83c21632646c1d302d9317e07b885e93c71e643cf875f0542142c12289e294cb077c01749cd82b202ca4afc4f913990d0e231834292431364532472f8a0a257a2c5c2130e5d16262c4802d0b1514a62238920816717fc0594343868614a2392c2e90e49308e2248c2297e709145f94b5d8a662d72538c39b14e12546227895094ef118453b4c2188ca3082616c57b153d1ff610787fc821b06640864a9788b22a5a579c1d715e5300e1c88c5e8903120461641118222300a5fcc04717f1322e423866299131afc3f64c87842a170a642c0510445320e4f084069903083c164823898ff001c0314ba784922e9a63ec2970e3931ee2648c7987ea31de12e85de98eb085c2e14c73849a2e9a638c20f0cc531be26285de98db0a845d24b9585422ddc5ca4a2b911a22fc51541f1828e08e20dfc2d905ba06fc0f84c6b889a040c23948139026050a634c5630c0a07246314c678a2a1a124e7c97f139d18264c08608945728ac1df4c6587ea2d120cdc19b03e1318e223849898c3143c326473d8a9a1cf44b84c5f85d60cba62ec5210bed316e05d82d896932d243a1472586121c92609c2a3082a17a217ec41305fa0efa0f3c1e71825316628981ed0b352a1611d8a85047d315e16488b098ab0eac4474bb980ae089a459c6cb110a22ca12ac2551771314e15e85630c0923de17988f698a30d3c20347e1897a1f82627c1ef05b93136004806291b70cf42034839849e20e402b88da98970bb41974c49833a0b5a0b0c24102c208ea623c5c7107611d2622c0ad0511310e2808472988301dc1f64c3f879a30f61e98c3b80ba0fea48fc50b123d30e632087390fe930de056840c986b152c619c4fb17ad30c6174830e985f22fc3664c2d85d23022615c8850aa530a619684ae8d0f1a1c0a145298a520c1c276839905e1246609489190df5309e2658c2584b2176a611c4f909bd2b2e3f28aca97b708f45ed823a9843062c279429b8bca17a4288829b0c992d1e43586cb168d307e1f783cc983b0dcc069802298370aa42fc4c198bf617dc1558536982f1b9c34b8b7108e9252e0a584b0916f14544a541c18c0a22dc06d81c10fd91c0600d87010a312e1e5c38408982b185452b8240982707b43424c1181a603241434c0f90022932606c3d31817033c0314c0986e20c3a603c0c7015d30160c981b89807069c0c64809885e0afc304434186060bec40442e390e60c841a082e298030f6c1c183d897ff04941038222919f233c4364bfd8af6184a5fdc61d0c252fe6078807a97ef1cdc3f94bf5853a04ac1134bf3851e08144f14bf1885a234a5e3c15703be2f1a5f7c5570c092fb62bc8beb858a18625f4c2bf0d092f9e30e861497cb26642044b6589862d925f1c40717c30e6c2764bdf8b0210ec30c40db81b603743034bdd8c32168c30a4bdb83ba055a5ecc54b17af07bc1508a1297ab1724463c8c70e412f4e11c824100e6097a585c1c91615042e0858103043d2c2e0de82d68747115c585437986f20e8a5cbc301172e24b25e8c2cb05052f3e2b58628979b06241454bcb8cfa04b25e4c383092d2f1e0eb84ee978b0624165828a97870a8416b4bc1831e0a22569c29f15a522ee2e588bb05b12efe2a68604977b18e436a84189777130c2ef4bb9854220e25dbc8cf04411b2602b86c9125d17b628585ec976b2bdc3f64bb38aba19625d8c35d0bc92ebe0eb818e967f0a9459f433f92e60f6a16fc2df067d2eb621e84069757197c3ff4ba9849e20e21abc35706b225ba05cc0bd05b202ec05c8964817b030405e8964974f0a5c3994ba59206179a5d1c12b053a087a5d0c18909dd2e7e20e83d2973b093409484490b9d2e6e07d80f5050d2e66225844d0c552e5e2dc83c28e3b1c741104b958e6e179a5c9c30102521ba25c8c4a9047d2e3e1678612971b) (ReplayFast.packedGroup 6 0x36dc16981d303c200b438d8ddb0c4616cc6e587cf0fba1f6437787d49b9710ac6db82d3005a27840e981dd090e0ad46fd8dfd00e608f4101840d0132372c3d74dfd802605a432d877f049237f26fdc2b5048608b46fd82571b5637f66f785c90e4606726fdc25f07fa12f446c83ea990736dc6f58c8305a537e63ed87cd0f421f145f7831f130225426fbc7d109f61f5a6f5cdeb1beb10ec6a54db7805627846db4b0d840a2c32541c7910efe1f343d087c5040a0eac2278a8317dd37ce3ca87830fa21e943e487db040a092422787e69be302cc3ba4def8cb61e0a6f5c71b08fa254c2e18409080e012c6f44d9b8856366a38dc71b12a635b4056827d1bd537b631185b3099937ae2e182e90019366e1798d9a9bd30b9c006471b999a1c6c2fe8d6d018e02bc00489fb061d379e3dd87cd0fb232be3d087c50a0232ba6cdc83b0c0e1d0c37387231b35377603b8a3f864a003238dcddd199a0ad41698c830e3610ac51f471b8e3633346ee82d303c2074c641802d1bb6110c2d9862313da36cc6b64c83805a320a6f2c2e50659378e023807a973b196c3bd87770f021dfc3ad8501173937863e785570f8d377e6ed85b30ba2188a6eecd6d01e6376421d8db49bb70da41d24dd995fe101a6ebc139037137562068dcf815a003238dc71b041e373c188471b8e360ac46db82d305621fe40174977863e25da6e9cc070bf937464fd85fc927f1efc3e8893f0fad1c6e158871b081936ce0218db2947f0bcc51f8d7e9b9f0ba42e14dcd8e721cb238dc0290e35025e023807b1b66025a529c9e70f66181c3a186e7127a294c5aa493d8f7a1f3c49e87d49b8f294c2f34a6794ce1f726dcc7810df61db238dc311062a002438d49539b72254c6668dbe947f294c61c8a3f0c0d30e63df87d71872299a6dcc953199a00bc0ec88c11b8e116c2438db89b97171c390871f0d3e221430388e10f050f7e1ef832c9b83294c6e087bc9b93179c14b87769b8f371c2328dba9b8f00a400580071ada02bc00f830e9b8b0b2c6e1c2cd005d37063e784f90fa936fe162802e9b7b2aec3024dbb83c207642774db98422047a468c8d10fb536de07d80f3081536d6167802e9b67031405749539646254a6d8c4c91b5f196c3ba4dad8cb61e026d5c65b0efd254e01589530016001c187801f015e2e1a6d4c7a5129e1f226d3c20511c1032e0498095019601926d2c44f0931368e3c783ab0f3d36263b983ab0ee12d5623887a692a708544208b5500160bcc6c4830f00420d8c1b487f9080e10d41cd842b18422e1c13a85fd042a321c08c8952985f1b9c4bf8d9d1b41254e25f89e7099600b415a81fb0b66174c11e8069185e181c3a186e712fe36846ce87a30f9e254c3e34d9d93ce36726d0c7b70f321ed46cfc31f12a1367623a89211b2304a43b34c2f8fba1e943e4831f14ce30bc1ee4d89970e09d42fe8b55056a0bcc1648d8908560e4c610883b1b22130447f88d09b232e1c13a8d8916aa0b241c6839b1b21366e2e387cd0f76298c3ec4d918bfa00b40058d9100420c3a468c7cd0f761f143ec8bef11a2248241dc7db0fba171c41d8a669b3318146cbc7b70aae1ed26cac5c70f89364e3ed87dd04920a8445d4d9183f6188c2d94b55842a210410a8843170e09d42fe82c905e636242158435072630843d889e714a6277c3d98b550e861b9c4bf84710f6e1e6452687b493bf294c3eb87c30f961ee43cf8d8d13bd36260058d89080d363e3d482d50f4d363618f87c293cf279c3db844f0f69362e22d89a69b130d141874d878f961da43dc8b9d0fa5361631385f69b07051c08f4d8188c2321a6bfc7d50fba1f3c5a987bc9afb1e643cf893f0f3935ee15580229af30da41864d7780460d245394d75883e27b26b9c097149600526b8c217051535be22a83eb07d20e5c625455b8ab6126232bc44f0cad326e18088bf111a140c4348afb078a326c1df4d6d970e27842064b5b96b60f4a6b5c41d124e17dc29388a91ad3031c0678d67970e10344f083d29acb16cc2d681cf034a131c0fd48b9849222e43fa4d63896e12d422a84d69ac3115425e84b0954f094c5534d5f96d612da6aec06d04bd356e4d984f90dc93566109802f02aa334a6abc02f059e33a26aac0ab005d354e14581d704812fee2bc8bfa9aa30a5c5144d4f8d2206fa6a6c1490481352e1678d4985a200ba6a3c3d10e6a018a220c149047d020e1e98083079910fe6208441087d35161688d4380de08fa6a0c34f09d934fe02b871c9a7b0ca40064d3b80f2347a21fcc41087e00ba047c257002a023a69cc32b1a6f0b14163802e8fc311543f0407f80fe090269ac39b01f6214a699c5730aea00ba698c67d0ca134be2208079095a0fb2696c34f19b913862708282942707bc5094d2b82aa34a657283ec9a4f18a430a4d1b88222b821bcc5791a350ce619c8379067534960b6816b035a07f2691c45f001934860aa82cf0471347e2c28587005d25de1d589769767157c5d949b98aae26e219fc3ab067e171a68ec9f30c26346e2bb802e9a33053411e4bc38b56169c0dc4b118812101c05281c18692008a0cec2a10d561cdc3a18bc305b21fcc492819d038202ec5884a31855228c268bc2590bbd34561678cce8c7f155c31f894c9a2712c454d84b2830f061c0174d118b0e184a679c44f19e5343e0a9814709a9)) (q (ReplayFast.packedGroup 6 0x90243fc55710fe1b6a6cac0bb05b926e67588d950b8e1f343c889b90f413ac638f8885086310c43014eaf8c0e3ab672585571d413aae1cb832e9d5302cc3be4ea781661dea639c78318e61f6a752c77f057637e2751c7db0fa21f242e3844f0e4e1bc46d44ea185761de274ac77b0ef23a543be4e9f81e20fb2577caef0f293a764da87749c1f030c4e14be3869a2f8a0c3c1871c1d2f861a68be09d370a545844e99818e270a486c02b121a10e42044e0f89de29947074e9794ca08fa74aca4d0ee53a4e204840d08762782748c26d01c20272747c6db0f5133ce3ba87a919e61eaa627c761189e1eb2457c7870f2e22bc3a84e8d84e209bc0e28178856338741584e8b9cce320a744c78b12561e12743c7ab10221ea24b9c97315ad20964128ad69d0b015c3614e839cee00ba740c6c3017e223a73fc1ef0ec539f603481609cf700bc53b800c9cf301040064e7789da076c2794a7b8b0629ea5cec14903c525f6733800c856325f45ce82b1099939d6097811e921b00a42c88e6c862702a400642b1947a11741588aff061e39442768cdf0afe03d401742b188ba28f44868313056200842798ab7030e33726f1c02f029208e412082571bc539ce2c3814b096d385630c8e5f080d2e764be827d1c2a37646b680f5061e133400f8b9c9ce301dc0064e619bb235b473083ce9cbf0e544f04b9d993e2e72709cdd91ada0f3c21e8db2973b270c72f497d973a384c4be8dd11c7139be14b82709ccf11940c384ee973b38545ce4ddf88ca06042794b9d9cce2e744be8e39003e00841b183111ca210347358ab714d2001c67f84f1031a0f3c01681f71bbd39b604f80a91cd339a40114d5d848208e46ae800c92fb25f45ce473f87d6170c03b873e9cd7101c730840c92fb2bfc269856912f9399e70a8e669cd32b640064e6784fa2e742b58aff061e13b4278840d003e00842e08af3193e0902732c7a312561f1a731cd6d016a398607a8db2973b2e747098dd1061d397e2e184a504812eb60aa8240973b39445d6827d1739397621a84390b1600bc72dcb1700192e7621582f315fe0c3c188883b003e337c5348c9f01ea012c5ce84c11cb610d46a6802e9cb7379c2e387210e3e22fc44286031b2e378472cc9210f55299e3df87d10fba299c3f489d29caf1dfc3dd87cd0ed61f642248501123139563bb877b194e112423a4e5385761dda728caff061e0dbc2034e4f85761e02726c557136923463bf82bb11a1392e15d877a9c2710744864dcd8c821c9c6e685c70efd2eb613e8e4b15fe0c3c188801f06de337c5d68e129c9715c457f830f0622184c30c801f0042337c2d5843d087602bc4e18007005e06440f184a50b853926724854f0a9a1f02724c7c30aae1f2a723cae70e113916262830e9c8707640e981b897830b141078bc09c83103c06484289c7f0b2c71ec43b005d385e0c184f284fb09f470b8e3b85d2269a71cc4c7061d38de2e18e35842e38ce10a800c9c6311f42e14e1784fa37ec70b4e2f805e33fc1a684f08e2310ec2c087109c5b10dc1f34e2b9b76060c27784f3069a1642714c81d0552189c4934e23903a0aa44934e0d81f600ba6fac2911c1a2492680c009069e366213ecd011bea36c46fa827d08560ad43d785c70e3e221430387b29beb37d413e4e1f8b8e36aa70cce230f5d09f613e8e191c3d38863c68e210f29388e48189251c45389e3c8877f0f9a1e843e283ab12de113c10285be9c4b1cdc3988723110a171c30287da9c471e4c62a87a29c432fbc3c54e1f9a02387623e87149c371f3c3d187c7149a1f5218cc3190f5136266d5865b0ee236244474e0f823e0032704c77101661e52449c89312dd340613e8e091c3603ec1ff8dff1c2e34043f24e0d8c8609b2701c36f1c05382670e8e0f01f6382413e836f16ae38341e383eb186223d2538c65b0ef61ddc3c0850114e1383e70f8e1d1c1e0b4a701caff1c060c3a70fc27d005a27847018e169c3b37d470dc27d1c2e386600482e71b31385e13e8e1586de0c3a709c955015d254e6e089529c231eec3bf87cd0fb214046e686411241383e01580f313c2103a706c27d1c170dbc18a4e098886381e01682d29c0b171c3c8896f0f41380e0048d998dde103a538c9e714e134d63c987a318aa1f62538c5e50e6e1cc4373888514ce11c46cc4953917e22842f2893c8ddf032407980ae84fb254c3778a711a6a11f46dd8e030612333413e8dfd001909f6204827d0cc5380e70280fb14e21bbc69a847d1b7637747014e059bba101a69aca711bb21bbc57f8d351595380e6808acb89e209fc2064a71999a1bbc565847d1b76254c5388dbb1c0129c6538802e9c03290c0174acb9596333416986ef199a2b2c3fd802e95971bbc0f08acb1bff078453d8cd88e3726045f746eb83de152c27d86ea8ddf1c6c6fd86ee9bfb00bc1c98c369bf711f44d34df7905237a42034df38efe1f343ec8d510fa531ce3ee876f1bee31ca6dbc7831b6e1f724dcc3ab137137ae05987809bbb0d8c173830c9b970fa46ee83e69b6f1f446a887d68ddf36dc38d847d1bd60b4c01689e10dde17f420680c7165602ba377c9530e3611f4377830919072cac0064a8380be0abc0dc80228ddf37ac38d8db1190610ac6db8deb05a607740f0802d0e3611f415a86ef1bca12dc6f988ff15051bbe6f58c830856) (ReplayFast.packedGroup 6 0x20143ba87ab14a61d0413182650dea21645314dd3886a10e40174b9d85ce00241848b9c9aeb0e6c2c74b9d85e610347358a691aea2e746e6cecf0f65366e12c8c98973b130c6c74a6194c22b243b34941830e250401e82e705d204041878187099612fc262842b00120bcc5ce8315003e29a474987b31aa3343c32d87430dce39525cec27d007a0b9c0c382e902020c3c25f84cb098a10ac1798b9d07de17443048c39887610f43098c2f8af200ba5cec187007a0b9c1748101061e1314730460998e6182461787431a1d2cce00f8b328c131f3c3e387a31c9e155c30488e294c71e243cc89770f69061e01e82e7030e101a51dc7af0b8e1ec439088bf0f56298c3d34187807a0b9c004830f030e103455b8dd287ef0bcc41d8d9b1ca6393c72584490a0237342384235910a1b2c68787a50f922bbc4954187861e00f417482e70202061c3d785c70f5a1c8445087ab0eea35443d84187830e10ec01e82e7156e00bc21b800b05d204041878009081a29a400e819101860b9413e82350af20fdc0fb8b9c87ef2c6426942358af20bcc18484c707ee005471886130b56078c11a8229012a1ebc2e3872111a322344574187807a0b9c18782e9020228ec0c382f3085635fc6e08c3916a2171c390871f117e228444285e70c0e27dc5308e52830f00f418782e7156e0ba4080840d001229a451d801d05ca23442608623030e00b42ba8ddb1daa12da468c42b05e631cc6fb88d098e71e0c3ee82911dfd28ee2158e831d5e12f46398e1f1d5228ec7534eaf88563962741c42b097239663d987af1bef23f4687ceaf0c0534262c38b1896a31f343dd87d309f22d42682c5fd060a342267dce7309ad07460e881b896a31f343dd87d316a22982610c15503c5200e401893d8f1a1f043ce8363875624aa0c3c02f03f6061a187ce3b0079061e1c6839b0b65040655b8be31d0500f6158803d1bf6394201ec187020200f4158827d158630dc2068279061e17dc2e985c306c60032187c2b1030e0404561840d04f202947188a45061d211e30f89f2900b279c77f8e490c061d0c3a086e71142371c49e4363823208e20c3c101056209f40c38df71a1e085468241879dd20854141811d134d0406158810106c620a420384091622211c05581b3069a0034232818686c709f41588c211baa2bfc13e82b1184232bc331410184fa0ac450c8ed115fe375201ec03d056209f40808c2119f639644028363062139664e28dd499f709f4158803d020230846ea803d04fa0ac40808cfb184330842028646938b170420289c49433085450c4311900a10143238caf0516060c0c48023019e00341888dfc9b532d0c67dc405050a32be10b800c991730dc55b8cfa9913033c0264805881a09ec2794647842a3b6a188c0f90099051621e8217015a2f146fe41019ca20ac401e8b11030609f4402803d19160ac201ecef30b2a3b8c77a8eed02023bbc4f382b104fa0bcc77d842b1586103455b8caf0bc23bf40ac8e3906220d4c2fe8b81051a09ec2d185ab028a00bc1bb8435007a191c3e687c51bf20af415f86350c7d191e4f385c70e421c9c38f88bf0de222143238da1188e11c40d08603039a1ea42ab851b057e322201ec7db049200f20a2c14503c500f62e4872b0c8a1c7c36587270de21f2421587a51b52281c06f892b161600f44094caf85623bec5618ab71dc63bd477682151dde09f41798f03050606140178435107621fc72c87cd195e1eea72cc5c70e421c9c45f86f11cb23682781cef31dfa38e401082b11df62b0c20680a505653c0628087aa9dff1efc3e88ed70fb93bf67778ee309a53bee7778e509dbf3b7c23a4ef99c92180a77bc1471ce93bd677982b11dda09f477a89591d26029410a8ced0af2061414182b303ea078c08c85c29deb09f470a4ef39dde3b8c2664ef18f9a1f6476b87ba9ddf0ac423e8c871dd926e64dc87b29a1f101c2048363014a008a08fc2151a1e047a776c2b11dd737dc774cac31ba93b9e055828a9dc73b8c1588ee588ba269a771c2b11ada02b4510cd81001925ae4b5854d14413b8615485fc823f05fc08f407b80f608ea0aec15d03c53b7e094876c9dbb0a845144edb83160a2a76cc7270de2254243fc7d90fba1f1c3d187cf0b8e113c43f4ed792421fa44a14ed583a216ca342cc690d0926564ca8a289da7152c5094ed19bf60ac266fcc2100192d0e2768e770b210ac670e82b116862bfc187836f1d9a175c57f801f06de3afc13e823b193e337a767c65b1d4e3aa43bb875b0a9a356a52ec02d14b9363e3d987b11b1e277a766ce6b079d3b2e0aa82389d9339e45ed4ec79cd63b166b689e1005636ca4c8ce7717c62642761c2b104fa3b1425d8aff061e0c4400f836f1d7e39ac2e183cf09423b0a762c27d05622d0c70e8aff061e394400f836f19be10f421d8e6b14d200bc1e789550b063b0e2e886128df71ed437d87649d83174c3094b4396860c425f9c75d0a162fca5a1c47d121e37742438b43003e170c75fc40d156e270a75ec64515393aee2e38721114224943d84eb98efe249447689b491071e5c3d487ab0ec2113c4414eb79c5a285c1cc832e9d6b249470d4eb38ef21df43b9802f0a9e241c18f81bb0e4e1c7c5a386f1085a10bc343c6db093a009c22986869c9b39343ba4ea59d4a1f6a441c24d063e220a040c2390102)))) (q (q (ReplayFast.packedGroup 6 0x246032803d082209f41e3841f079633d420e811f02fe18545ee86190ba6152441d83f71d86002417382e9081e170c2688099193e02bc101802b005203ac2c68091101e004c0b881a5034e05a409e87b10c8618f43e18779054218242f6463d98c618f437646438eee2494304c6431cdd0fde01e836f107608d661889a682ff047c032803d06de20ec5ab870902fe107420f841105e608d4158800905ce0ba420780af00562d0c4f387b113be247c3d34235823e019401e836f10762d5c384817f083a09f41798d8f19ea08d40c1880e82ff047c01e836f098a132c618841d08220bcc1fb89a718e629c4756817e87ef047c2628aff007a0dbc2658c311c8a107467a84110fca385c2a4817f9b5a37bc49288ed1d39047e08f803d00ca09f40bf841d1a4d05fe13e811f00ca2f7208fc17f099a05fc01e8cf500ca09f423e848706120ac408f8dcf0185061e70b8403030d05fe01e83c700ca0dbc0bf883b16ae0f9a0bfc03d083a20ec67a841105e605fc1fb8a6710fe24cc6f343f785d20b9c3f28e1704c715243d785c70e421c7c4508885124a3a743ee417f807a107441d8cf500ca0dbc13e82f3056238e411a89e7018602b4006821502fe0a0c1468ef1120e1e9c39088bf1b3a3b7a061c40f01862de410b8de8846b33d40c182350b8211946e78b78846b33d42798403128108ae25d831481df131418a408d835213ca032c08d00ca10dc11a803d06de0c54718820f1b61023601e841d078e08d4032843704c60dbc3048b5718620fac2e186250119023e3b487d50f721df43ab81290496233a046c22b0bb9019611a803d0856104413e82f307ee10ec21e808d103a108c20e861b01de17e430982a9035215245328ec3101e00244dc8065011d1ba637487b68da31d743c68d5b0f11023e3cb87ab0f521b44034823f0bae023c47188d10dd91b463d586d1019a1e2a368c82512dd0336471831f0da1023601e836f127e0c5401e836f04fa08d41fb893f08520334068843d0876098c1ff82f308fa38c40178e77041e023249fc3f70876379421e803d06de20ec49f8c311a1200ba49fc26307ee20ec01e8cf5087a10ec1ff841105e600bc53d8dc113ce254c3768eb50e6e1b9c5aa483b86123b421fbc03d06de0fdc20e883b06291ba66c886e8907708d42648daf007a0fdc531881c87ef00f41b7893f062a00f411a8cf507ee297c261883a94bf00f467a893f04c610ac2088a5f16921ec43d987ab1c92263c3d343f7807a100413e83f6969300f41ff87e509e2060c158493f846a00f41b784c90c120c3441dce3b1b5d182601e840104fa0c2467a83f7830e0ac2187c1a903c5098e11a803d07fe10ac1b7841104fa0bcc26284cb097e2d5c6188315083a0c3c13184391c8e39dc4d38d5114cd0c3e30f8c3884c700f411a84c506de0c5420e84cb186212fc21582f304c6269c3044263807a08d4262836f062a33d42658e45097e10ac3f2880f0a92060c6f7865b1d3a1dcc5a48778846b0c3c1fb843704fa00f4200883b103a098c6e98845046a0ba4172842b05e632fc5a88d730856171c390871f117e221449f86030a922c626b9c42b1ae6171c5a8cb510fb535ce390871f117e221477c893e997f35cc25e8dae937310ec21e8d11005d0fde01e83f708220bcc48e41d183ae074248ec7af0f0e31543cb4235807a0fdc1b783150f5e12e441d830f04fa00f4200881d046a374c422842b1bee247441d84c704fa00f4200881d046a374c6f788458552211211ac91d007a20ec40e83f7061e10041b7827d0469247601e883b103a10ec21e861d1bb600bc2bc8cbe846b0c5421584b9128208d438f85c71d4920ee1fb830f04c600f4215841105e626e470c843710760ba43d989a71ae612f47548dab1b5a24747534d738f661ebc5cec8fd1df126e601e836f07ee0c544dc830f086e098c174842b0972269c72c49b9807a0dbc1fb842901a60c3c2008411062a10ac4dc82f3097234d441a89331c4d26e618a84b91371298e200827d12810fde187826305d20b9401e841105e60c2420e83f7099a135c215883b123739cc67643f7861e00f420e8a6304c60c2417482e508220bcc1fb8ced0af22c6475d8e1087ef0c241fb483b9b8220ec6bf891b16a1298e13e803d14a7100467a8941841e2de2402cb770e6d0c3e13182e9007a0ffc17987e517c239dc2a48dd3005e0c3c21e842b08221ecc30187430d8a1c8c702430f84c600f41ff82e91cee2f84017843d0fca15242158411083a0c3c3ec89870fb90c3e49287370e621c8c44285c70c061f6a131c03d04fa0ac41b7830d080233d40c3c0c3195e2de2061c21502fe0a2a01ec03d00120b9c17481870186101a0c3c5fd081a2adc2e18279180d030e4a0803d05ce0ba40808187001209f4187826301862012457c9710ed920167498a69003e10dc21e843b062a384c1fa85d10bae295c74b861281873a4c0048a6901860b9c735843705e60c24046c4bb0eea1ec42648015052e201412d8d73011a174403486130a92099439b86cf12fe1eac457879f142a1f0a457c4fb10b32f5c3b0426584ca1eaa402c7b10eea0a5c3d582650e6e1b14457426594521eb2131c30f128200f417382e90202061c13e8263173a36c418a801f1d7e366c6e6426388560bcc5ce8dd31b621ec46d784c30f66279c7248ef913be) (q (ReplayFast.packedGroup 6 0x115c06e877f0fb228744dc8a5f0e822284396892509ee1044441899117c60d24486802f1b762c5c2c5800c94c7103c0648b8494bf274450e80dd0efe1f1456387d29427274450e80dd0f9a1f143e9854f0efe37cc39b873112fe22140328a4d1df218145a7831d058618da2c8c291142505e63bf87d90fa637cc4928b4109b2115c3968da713be0d7c27b80b702e213bc2798655069a1a3c2c881bb02f128ee2288496876b00141da4a2589ee1fca4e8c5c701ba287444389d108ae0aec1028a2490631a54450872d10da13dc41849d188ae26e43c085c70efa1de42a787210e3e228444286030856170c1088213001a3144441841113a1289638f88850c0a2b14511c72111421c8c14b872d09ee26fa443c0dd143a1dd41248e49110d28064a08cf5140126fe350874304da18140b889be943b03742638dae93bf0a5c102826c9373120c048447b83560a0a06ec0dd08f6269a4a9ccf5170d250667a8408927f0b245ee843b08b2170467780ad16f20a14159801f01a6247e1a88c36923b37f441448dd84fa1fe218ac43b1985061e06e803d091e131c0c38c87026d061e26386a503661ff206ec03d01ba0c5422b848f11a223744418187103a28b41558023069230dc66f418788ae06cc71581871459237622b84c70b461a9427748d19c4617da18ac31501ba38a46c2447f826a20746c243158f66269c22d84590b820374263847f19de1f343e28315085618fc09e8d5d056a0b1c1628ae71bf10c560568829062a20746fc88cf856a2de223fc9a708fe116c22c85c101ba131c01e88d1119e23742fb85fd0b520aac154802306ea101469b828b175e357246ec81d08020aa45bc8a351c8600ba467c02b005a00346fe80ad119d234622d84590b82234246dc8290019234600680ad1052233e40e8b79056a241c38f8889910a1ea45f787aa90e7085414581e31aa91e9610b8c448623083c14440dd90e6115c06e87a517c20c446dd8e0c86232f845a1834f080a0ffc1a48647062236a20b0c2b502c11e9601e80dd10e62c1422b88830f4a337c4448349069a062c09984ef1622008c2c88dbb18211e9610b80ad102a20a42078e2b1b760d241a680230f4a00ba444c03d001a220e1a782f109da0e645a1487381ba21cc3ee87db0fa21f5c48088a11db921ce06e89a7110621cc3d748838b82392444187d30fb21f34677881510520ad42088a250c09220e2e08e4919de205415a888890ff1164006487388562e7241dc409080e02941a38022904b104446d4815815a20a45bc8285081e33d406987e586ca10a206ec0dd098e00f43f247a581ee1e923f2c457090e190c017848f01561a9440787e5026e0b1c32347e5836604cc65782888f4b034402646438ade2e82038c3ed00e20ff231ecc0307d9121e1a6856d09d9037624384c70ede1f6c3e887c901ba10ac31e87a51d460c7c50385c70e3e1b2c5a380df125615641d98aaf01b203946c9463d886a10e4017820f134e0b1422c845b001a02b450e8cd28c130a94587448781ba10ac3d7847d9d62171a06ec03d01ba11f43ed87dd0b8e1c8445083151d4604f41078999079a0f4c1fd808b010608f223ec4c7062a1ebc3d487ab0aae220a18ac9a702ff116422d817f061b310467742b196f233d213ec34b0019098e1a5802e8347008465140dd898e068c3d980dd0f5e1ea444186010aae200a0d1c1a3080e300c1f6823587ce01cc1fe41a3898e10440d187db12661f720d1c4110c46068c15a82350f8a1f643e685571c4a249211ac249120e1c7c39188850469068e1078a47050a0a0c064842900420dac6b281db031e288c5e9414191fa2fba06ecdf91206092448387210e4e1c7c3958723111a1bc444286cb0c8a08d471087c90fa21dbc75187dd0f4a2bbc6c98c13089e21cc0a087f305fa24ac06e86590346193211ac23517de06743e34235833a1f3a0e8c1b3056505fe60180c391ba0032032c7c512a21f3201ec03d06de024406184bb00ca08ac20f8aff04fa103c0bf8c9f03a2185430c85d31721074604880c302fe130c6d7417f8122030c01e836f097608d2061c03d06de05fc20e83150186019413e80910c2a05fc01e85f3083a207450f86191cbe16145ee8ccf090e12f448781ff001603bc602417f84fa0194061861517ba18a2077c02f0156103a061c03d01de10741b780c3062903be01e8411018603bc158817f04c61f920bfc2f3147503be01e836f046a030e032803d04fa03bc67a8309056205fc20180c282ff03bc18482b100ca103c0568e331c6103be04884bd08fa019401e836f08220bcc6ee830d00120b9420780c9134e327c05788991b11024604880ef1c1600f2077c06504fa05fc0e88815007a07440488dfb1c3a0194172817f08460b9c2078c9f07da0dbc07784c9001202bc01481ff001600ac40e848708fa09f41798b43032606e41468e31150a080c121825b0cb638243b98b7b0e95074670e82e70122019401e836f1c81055e0e881568bdb032420743f7851e09c20bfc03d01221044179891d007a37ec70e82e702fe108c032840f193e2ae20bfcdfb1c3a0b94173809100ca00f4208817f19c60bcc70c417f9bf638741738065081e00f404882e508220bcc1fb87e50a9205fc69a89331d721f6a1fbc40f08220bcc0bf8d3512663a920bfc0c9193e0fb208fc31f0939) (ReplayFast.packedGroup 6 0x1c8438f88bf111a22843a2892d0a2e0c4217ec7b50f161f1c2e387210e4e1c7c45f888d11421ad44428b6f1826180c30381cd05fa19343818565070a0df466542fd916e16e417e431b86361ef43c485c70e421c7c45088850d96180c3038549056a23541b18799143a0034231834f0da613b427a81891ba6220a18dc4d902b21654223831b0f26030c1808967025604940c6835f0a361be437f8ab50df90c6e0ac85950b8e1c84393871f0e5622843a286f1110a191463488d30c0e0c6c19ccb6f0542092449282bf1612009c05d8d4e863722fc2238967125a06844c24311982604943268ab50cbe086c1e140bd8fd21cba008c7af013605cc0ac80bd13ce00443da8d9706221eda008c0bd0136279c0b9815900221f1c3e78de10623171c14cc7210e4e1c7c37a86f1110a25344a88bef03920e0c5b3831b01d2197435888791276060608481428023004405e81810b8d087628b82990bcd060639088a1043a1f045b787211142060210ec8a1117e0edc6644181876e0c42008c0bd013600443da8d970f6e171c393871f0de222144a6895111c62fbc0bcc1c9070603a431b40c3920a2052008c0bd0136279c0b981590b2a171c39087270e3e004445f86f1110a1f1c3e78793102a25344a88bef12ce0c042818505030100463908727117e223445086b502f2030c4968b6f002105e63c581790f1906060e4810307422d9c57b8e808023140428a85e30f1a0c0420a88390c9e192c35e80110671030e45f888d1142274c2f4878d10d20c0410e83c4817b026c3d380bd0a46149427b80c30856026c0c08cf51282101c06289c795fe0f4a0c0c5c70e4222fc45088150e5a1dd205ec0bd01361e9a05ec181007a030c26c842b02e605642ca81c1017a1f1c3c98781088e259c2e387210e3e22fc40a81a1040a04940c6865f156a0d7c37c851a838333d44a0840706921f7c1e940bd8b8e030c0c0864908561c84450892508221dd40e0800d08ca02f24b6cb6f0c9902f639088a10f521e1c1028b6f017a288a0e0c409080e028c0e0456f88ca121c2b7802e8dfb3a0432a46498016118c696456f8ade399a0c0c1810f610ebe231834f05e225b453941818856030c0c0803d02e6271c20483af00860f4a1d7cc5103f20034157812e830310ac04d8173034631440fc802103020ebc006418188ca06045758ef6875f102420380a9069a33fc55c43ad956a1be2097c12f030206e20c6c7c70f26111c18089670b8e223c09287210e4e0ebc1d68633156a223451586b50dfa19241e2851b00ae063219dc01106752606231834f0da5030e215809b018613dc292898f0b8e1c8445f88a1110620543de488389ee220a40ac7c70f260c0464e40c38856026c56280c30f7a171c39088a1124a10444148409080e260400640c382e62054061498181560d344c048158856263c0c18a850856263c0fc8021158a00340568217102a103c1a68623074a16cc1638cfe8623111c3f98249124a14542e48b090e4e1d1c378860101d20af424b86db070618da061c1730856171c39386f115422c442158ac50622062c0c48ad908520d240614ad981a20294207834d001a2abe10b8815197600ba188c42b06222abc2144311814a034c1884ac588c60d3c243864301dd2ae61d28dec955f0d24278856d0ade03ba550c1a318a220a43d48183001a119410a8ad91cea152465e4a8588ca04bc10a8d8293031194321802e831b00441ad833a80cb1f143e68557031a180c4c0806494e300bc0558a6796f2250252fc4631a8128760568217102a22b41458a138872062401748d588ca085446a49d1842e20524c8c737033a0b7e15e82de8fd31fa45b7498f99ea2c42412c825146235ea412c28505060294412498591421d1416f4887856a0aec3b8820f146211fa36ec4630db9220e2f28411162120c61af8470904b060c01147478e56191439088a10546316c2f44745914222fc28a8bb1193902f62238721117e070c38f88850e4e1bc463488a1111a18040748497070602f431b44fd8cb61dda23fc81d16210dfe15e8604863b0d241ba409185e6261404842df98262fa205ec42f0fda193c20a80bd0bd1070e181851508e1063630187410dea22843a186e7131e310c490894310ae0d740cf80c106fe2a8416f41798e421c9c38f88bf11421bc44428c431242274c4a1895118d22fbc0cf835d01820e820b9c09b09a5059637a88a113a6209442b40dd92721ed204dc7b302f226e450e80dd0136115c293848f02ca1f143e9854f08fe1dac3bf87d3136a0aec75e874682cb26e40bc809b0a4e115c2478121143a220c06e883102b204c409a816519ba20741a48a2d0046031c47e8cdd069a05cc2a484ef0492335c0c685c9001a00a4390858b0d2a24d47594173963a180a04dc8870f9a03743bf8a1d0fa61f1472482bb136a1d0c3a087450e8e25fc34f870f0c8a01944a68205161a0a3c54e826d038604240b9814310f213f418e809a921b1c84481c6f50f56137c22787a89063287426a417981ba28740bc87db10621f7448184570f0626e439684f711061c52418c9031b6d127620a84130c9905e64e88a1308ae1f1450e87d30a9e03743bf87d9137220c448687a1063e297c3a187410d9e25fc450869f0db61274229813d02f20ad411f8069142920c612189b510621d02486c9d11426))) (q (q (ReplayFast.packedGroup 6 0x1e241b187988163171c38f86cb0e4222fc3cb80df12b213dc29b896308e224b405882ff1d121cbc09283b3101506fe40e8539037d223e008872910ed221e3c588cb0f0921de18a88769107205418a8c2e90ef18445ee85791a911a2e21b868b062a2f742bc802f102b10dc07b80f30c7a103a3f2c5c7118e1f7e78087a68e53004430e86f98236171c39088a10f621af63ba87a71e021cb235bc78106370a3c124820516b5046e008811b0b4e0c6c4f9856b19da18422d4c613059600ba2a8c2cb063b2354006431b8236148c05880110ad6169c345852109ee184421585c70e421c7c45f86950d96231c3e387bd0f0239943d1844712c63274124820519f20ec41d9812505fe202a0aecdd9028b1adc204411b8aa2004408d8145087a10ec18d856b09a60e942d981f7005d051600882e30237046c01e80110ad618742d48145055e134c35e843b087a183c2b786f902020c74017800d02ba008c02f83d282bb16ac394817d02b91af60a285a9023600f4008856b0fbe3144204831d0d791f7e008861d0f27104475d472982fa2f0a37cc43d087633d41ff8a7b005d1af673686b79b660f4a0a2c011023615ac358843d0c1e15bc35b81450202003235bccf50802060c3ef46b1859226922a8c11b00221af467a8b11028a040421e856f00190c6e00f80210aa106fe40e842103f20e942d9411b802215ac08d81bf09a60b8c21d843d005e07dc2d9831b074a05f400f855085c715ac308411b837e004430e85c70e421c9c38f872911421bc4365811b17ba10ac21b87970b9e24943ba87a70522179c28b82e30f0d173e3e383630f250406231834f0201046e008860f037e187408d82cf0df1046e2b581a3023634040068cd919ae0d2420184ef0046170406887e4837f00442b585cf0c3a1ac430b81bf12b11ac630e86b08b9f00442b585cf0c261ac616586b08b9f15ac35b88151106173c05288770fbd220e2b58a4711be21de0c48ced17b9205616582cd0c1e15bc5628815123a003240aca47001a085c2e187e9815a272c3d2411b88ca046c27747e5809a03dc1678e2e8fbf13bc2e0828a8e07004437ec2c917b91be65ee8cc71c011af600886b78ad6060c27784f1059227145ee46b1859a0c54017468b886e18422a8c55100450b8e1d587a70f520b8c3ba464b814a20d22e7c03d0ad6008c1a4831d159616a430945518692336a0dec6f10e1e154463181bd0b351596286864d17fe088c28dcab508de0f0a282c0530681140e73583d288fb14b4211881b0bf5026e2e48721111a22fc2e784710256026a181cb15079d026e18183410036026c57d43c5925e1d421dec4211a1617e21dcc4f91df218fc4b58743027a079437389d702d10ebe21085f6875b0aec1478205137d0e1637a8c2286c31b4c4c7433b85aa1eb204dc6d708310046008809b09990ce63ea8ac70f010c6e2d9836109e10b8e22386af0416083445f81c3082a193435b831b0c562484171431b85f60ee4357820d041618aa008c0110f650c4620780d10fc90bf610a8288839f073c2d9429983b20a1213bc2050cbd086e0bd828283e3107448b8c5d0bee14dc4ee80c71acd05ce039831707d504be45f8695077a1aba061c97918e900463d787a90022026c0b989e702b2030c2e385570e3e221414c8a1a818700443d540658c960cea008c7af018600440978064837f20741ff840103e104be0df812f0b8e1c7c4428521007a180c3038549056a086c412834906ea16a42fb421b8b8213bc13b85fc825f148440e83ff0802171c38f8885025e07c615481831c2e170414440658186004403281728393086c361406580ca06fe2e3871f110a04be53e877481871ebc04d801102e6030c3d34103851e092416b40c38856030c290803d083a102420385fd18a217dc1e983490b461f7c73682a91b65030e290803d025e1ea4061810282f308143ba41038b8e1c9c378810311961e5a061c41101861e1c1808c54825f10ac097841d08120f341e983f1162904be3d484470b8e1c9c378871f110a0f5406181030c0a125c0bc8c62820710ac20480990b8e0194390869f0c022c343ba40c38b8e10ac22380650e4e1bc438f88850822030c302849718c603a40e48383110e0c044b3888f02062ed2061c81d03f2104422385210c020e1c2b185c70e421a7c3ba87870c6e0c044b380e3111e04842de826f04e60a3466040658a422b1423f82a903f2060c09787a50019004604d8011018607c43dd80650fb102ee05d81be83e3030c008847c8187030c3d741cd842207c2061c09b0f4e23f417e8011018605cc2ca85c70c0e0edc0ac8ea11c9e1c843a288d30e56191445086030c0e073419c42fd91fa030c00882fd0f8e111c2e387210e4e22fc37880910622180c3038549056a235400680ad042e274450e8b79050a297467a891d01f233141594311869e0ebc052841f08190bf6061801102e605642e387210e5619143d486030c0e22840e683b70b2a234c3a283388187030c3d7421d829200ba0c6c74114f9030e26c8011013605cc0ac859505fa0c6c3d384d905fa111c10e879301861e044b381a1040a171c092818d0e420d7c35783ad0a35087622384d913920c443b885c7040a0a5c390871f11421a5434f8745110a249410e860710ee2a4c34580bf016e08940928e8c8623111c18089670b8e) (ReplayFast.packedGroup 6 0x1862486ce490a961f42429c0c9138516463d687ab09f616443ba481590ee17441fec61507fa184440a8c9310a50cee19d87b2890b0eac18088cb19561bb4287850d090916463b0884b0b21043e087800c89fb01c427e88e7099636ba43bc87707d1141672687aa89fb1ea42828071099636b42828071099613f46f746f390ca1bcc38444fd80e2132c282890d00e21314265850509fa14042ab8cb50ee9243632d877a890b2234242896e8d9b2e0c1ed813d0d9a08e410186ae890b12141e1487787ce1bce60181608a771de43da87c10f8e140442b86f30e591416038861f10ed133e20e8a0887fb18441fe8614875f14ec1d74485817e2ef21fec95d191d05862038ce1081d01c603887ae806700cc1d582910bd21cdc3628731040a24bc32f845300d5040e62883130811021e02c8504810b1f0c6d189630f9501c605884d5002201c405884cf127226e40818a15152615240b08a090812101c306833d072a163453281d5010a378c2e38e990bfa13dc48640858022101c60184090c7a38b464f83fd010e02140638169090a17f20b0c011016201c426789391372040c40e8421084614f409a848f0b8211644d886a102c2103a350c39506a1058604c8c9f02c21a824d8c95d139123ee45485fd091e057e0d982ac820700440818071081202c4267893902be0264405c619056a1a8647d89f30d422c32081c0b100e2133c008893902be26e4081881d0a7a108c4ee8a730c2200bc0ff85f30696202c57589b08207207429e89b9026a184430c85f3056a390c40581e511f627cc355810282bf0044535815f080e2a8431e415f8022057c26a4aa1942e29cc03b823304c62104006415f8c2217cc2f78421103a285c4dc8135091e390c2e0845b13920c344058dcb02ce057c1f1823c952710740a24a858f36152c3cf4a7b941a17f2539c2cf0c3129ae40a8a1693bb0b4430c434b805600241a580af081d259e51684090366031c01144cf80e202c44b384cf08ae149c4dc848f0d4a27724b3c071127226e44b3881d145a0ab4531c0c70811290603c802e90630d74418426b851e09aa511c77d0eb630d43bd48e1840a228434f89251a36238250ec6951269285601580290b1927ce3bc877d0ee6303c3bd49dd901e1c524ebc40f1bbe0c4a4e5c5811481258e227827692bb0e64672495b808e25742078365081101c64b180b100e2256c6478d270021272622c8c4b06a2338a4adc07112c602c40088399072a338c2e387270de2256a4dfc5c70e421c9c45086f11d6925ae22b85c315d631440d1896a930b26144d2c4570e2926164b5852b159e07060d3880e80e3004449c89b9016213540e085c70e3e1b2c39386f112c6160c2c0854912ce01c419986dd130a1e8c3e3802f142a0b445758e7c930b26e400885810b0602c426a81c112ce01c419986dd0b8e1c844508457005e26142478131001a02a45f2498589ee2e1427285e5013e10442054071802200bc40a896b065e01c475b496b869e31445318648838307044b3c135159d258e05889db0021256e3d687970f5229343d54959889e29aa49fc41f19ea2e1456781a709dd202e567848f101606e249cc0b10999234630a81e11a9122de1a6871881db03b407b80948e2f0dcc20340b181621eba381c61d03e1061e1678bdc816302c400888b70e0610f426389b90e2e061c06e8010830f004446885a7127e061a468c53111a11c0e38188b6920b0b344e8800c91a31874468448788ae121a45bc0b1002222dc21d843d120a14c430e895912b6207421081af074a30bc2d94905802222dc0588437085626e449087b1086e10ec21e8db512091c5e22b856b0a3e1c5a490c5c7122f1c7c36587970f520d8c3c349058b8e1c844508249124a231c20885e307a60f341fd8083011608ec1018b5a916f02c44dc8011116e14c430e82e312b2256c41f881d084206bc0d983a5091e16cc22c857917ba00bc1a88b8c916f004445b8bdc91bf0d9420748038ad6147c40148b78f620ad42e38721126610443ba869f15c2369a447c40907a603cc6d9480b88b6064a401c4571b7613bc088848e8dfb207429c8c1a82371f643dd87cd0a021f1415087f31de21cdc37386cf12fe2ddc08d876a8d17085c15845ed869a06fc2f687fa86c30d341b045cf83b233dc1ff8c5c85c7187417142f79c0637620dfc523090d02c605887ae82cb15e4309411b8f42056418f82f7125623241d98c6b1025037e1fd83d081bb0b2468e40b18022173c06e8165087a10ec215868b0162046c26980df185e06fc68346f99a0e207429c82a912b5059600886fd0161037626980110b9e1a2c0f880b10236037421d843d185e0b2440540dd8022173c0f8868b0b8e1c9c37880b10236223c06e87c70f7a200c3d140dd8e4e1bc439088a10022173c34580b10236279c06e81650f321be436d41658e42004437c8164911f171c39386f10f6e1f043ce880391961be62a4884c8563100415845cf80221be421b842b0c3a046c44780df8b8e1c7c36587211142200c3cb80df1272173a447c0110df2183c21b843d087618742d180b102360044269880b841e378c5bc8285051600bc67a82b303ae103400f8c490e5300241a846f98022168c42680b180221ca437c81f10b8e1c7c365811b13ce134c345888f085610ec21e893d185e06fc05880df8f6a)) (q (ReplayFast.packedGroup 6 0x340462849c181f638fa4b0c46112c126f622d8a78933b0554572499588ca29d21efc39707bd25ee22a8b5c913f09e474c40eb81d6383a43bc1b7183920562938af48f3307340a382cf1a49121e28f848687fb00d4746406b8eea1ea440a806b10ee0fcc1fe87ad0a9e1e1c0bc8751051e26d444f892280d72054035879907fa01c42f0896b0f5a1ea4354c6a90f4d25ae22b85270912265424543fd87fa1eca3ccc81507fa1ecc72487990eea2b844a7c2bb136a2afc58648f793ce1aba466c9590f55226e17784668f371e6c2fe80c705591e6e1b385428f331e64466806b0bde20741fe8071113604d46d74799882201ac1fe88150bc2279c47b8af10f661eb43c387990756253c3bc86a90eed1e663cd86a90f31253e102859112930c043d348f787fa01ac3d3881d032a104440a87b30eea39244f38787040a0a3c4da87430e821a5c4918c9b0ea9226e44d848a919b0ff440a806b00e2176c12c8a090842108c40e8dcd124e22a40d988f31137124422c890e902b01ac3108071102a2822441c621124e14c40e385f708b220740d981af13e235e42db48158842108c40e85370bf214160d7838f8b6e0e3c1d243fd80d6186c0388a870bb214141fe83f88a0b253c03541c7875e14c4479406b838e01ac3d885050baa21da282c50500d601c42ec83f304c9141603583fd102a187c282481580e201ac2ec83f30bea195e3d8826584ca1e1a2fac61111061852282c5050f6101261f484570a3e170c245804902260032282c1c700d62bc412c87b3016609943b841c780d601c42ef83f30f0e071c3d88265902a1dd20e3c7b100d601c42ed861f0f0e177c1f981c70eea0a4413282050e6e1a5c28241c792d6071a282c9230ea10eb61d9894885eb0dbc244413182620bd21b1c54f19690bd622b851f0912122c6ee8b2e85270aec149406b8f621ea417a80710eea196c46682f50eea071c0388291113601f43c3879702f21ecc1d583630a3e115c24583ad024201aa1b1c7b30a0a1eac5a587408263115c28f84890916377409a813119b90bd63ba8071038e25ec3c382910f2e05e43d683ab063e195c3d5845711ee00cc2088c5110c204844ce806b863e0eac34b86cf0cc208941b183db08a2114c02980e700d500ce18f83ab124a17d439b82f50d8a1b3c4b2836307b6039c01948f780ae091c5bd88f718f925ee4ea861f12f5267639b87f309ee12244cacddd1cee044427948cd8c4a309244dc787102b1d440bc82e185220b843d945f5919a24922b1c5c30226122a149c291040a0a4a170c2bb0525071e3d88563038e1ea42fa8af10f4e1ea417082430eea1eb40bc87510a1632822fac2e1102a1e9a170c78904b229aa0e3c7a91136158c43b83f3038e1e9c3ba87ad02f21d44148850b048e34fa0e3c89b07aa158c3b887890f1e0a4428584470fea08142fa87370e9a1b9c34b8661048e2d8c45a847105c2071a44dc5630f4e1e1c3d488158f5a05e43cb844707562e243fa45638ac6187c18a88d110a10cee3d887a706761ea22fac07111d5158e3d887870eea1ecc14882bb0ac605e41498af10ea10a4e1238057052606722b1c7a90f661e9c22387b10eea1e1c3cb83ab02f22a2433087410e6e3a745f88a7d0fe6304c5b78563085e319a2dfc3f318ed06f61b9836b0b6d01c603881bd0b7e282c20e85d1079e10241e680c5007a14b476345bf837a01c42df85f50c3628222fac071132a13142df8815037a186c49389b9100e152440e85f50366123c22287a90f0e1dd43cb82050756226a4cac5bf132a01c40de861b141201c40de861b0c2a0b4426588070842267464789bd072a3662364c7970d921d424cac99509a11e763cc875f1ab61e724dec955104126760f083b4932b06f403885bf129f201c30d861503c2238641f8d4890430024350840e8b7f01c46d885be902701dc5ed45bf80e216fc0de881315e221dc2e88a0908221e9c3d987a90a9e1e1c3ba875100ae26d441089bc90271e9c2df87a9037a17843d986a98a9e1e1c242c4850f2d16fe0388daf09961eb22c8c5bf077d13f63b78aef17250ec661987c0837b1ea43d88071037a26e42c884fd076213244c28a23102a01c414b88130d521d7c3b3899514991aa614b820500e21aa415a86150ba20f341e88411009e249439b869713391aa647086a91539204e14b82050f3e1da43e58245102617441e683d10822013c5db48138c2a184415a854911c21bb447146cd8ebe30cc3ce45918f6213f403881bd099216444b581bc8cd718543088c9105a20ed62c0802e876301c46d881bc85ef080c2dd8a03056a19ac36641bd80e2270437987b1037a1e9a0e3c125076906f60e384fd09a21e5c3ba850b088e056439687370e721b9c4bf81bd116a0814092866107620ecc31786830286253a0e3c9c309fa1e7c27e87b9088e36343be8071138213440ac81c711961bb445f88a1012224942088409079a0f4c1fa8b14838f0a5c10284470a92184430c85d1056a0bdc1e683d10822013c4928df50e6e071c34b897f0cc2089424d83b10766049440949c189fa270240ac81500e1278e10289e294d71e3c5f9877093831ec43d387870f5a1dd4285872d0e6e1b9c4e049c998a2101c2e18c0308ca310400649c389fa1ec419d87a693630dcc2a3496382ae37fc12049398dba0d2c199492f942a) (ReplayFast.packedGroup 6 0x269c22d84590b8216bc01c83f3001a21ac2108423103a243c68588a9124e1e942e881a7092121ae0568829186e10d41f08351009a007c033478d934e116c22c85c10b5e00e400680ad0f1a10d421c802f108f02b42e28077058a013414280cf00cd1e361f383e912b60e4420746fd868e342a372c423103a22a451c46c987ce300c20346ab83aa05b2321c1b7056516be63880390b5e0cea2e2c20f15e2096c55284351a6d16be4d3847d0b82293c05685af115a0a2450987e888fb11f41de45af8be6342c1a48c368b3f083c4d3825914b21194006858b015a01dc16388ad08a3230411e43db87e62bc403989a7086a312c1f543c58f6a1d8c3de8ed30f6d0e1e13d840d1136170a1a0c8af0fa90c763c4878f0f2a1e3439e875c85ef0d04017429f8aa216ba14ec01f003a1512043c48f007a122a01cc7970f52021c2e28033053a152401c829f0f660bdc3d688470c3e214418a8cea85ef15244258457041e0b245958a5906390a7e2a4854f157a155c34d87ad0f56147c243848b0c8613b4277802f034e02ac1ed8d77042e10cc51a80f9191100e62a481ed0ce600e43eb8e4908ae149c14f40398ce61524234854b0a9e124c01c8457053f13b42778ddd0306062c40f429d88a21d0c39b870d0d561e1c04385c500660a743d986730f621fcc37e8386853b171401988090c0a2fc415e87ed041e0a743d889250fe6304c1af864f0a12198c3d5429d901217140198bf10c0a0af432c86790fda1ae415a85e103da1eb43728761048a25c40f7859f06b60c7c44182f7053a0a7c32742f785ba0bdc36483c50b761b044358e8e85ef0eac03e825b01fa0bdc02c8aec9107106414f8d948dcb083c12c823b0dca096442a8149041e08ec0e689a717f2198c6778d7110e32de40c7485b84b2292a42ac20f04711dce1908a3a8dfb13dc27d87ab08ae15444e585af8b5e00ba372c9a700da33ba36fc2591902269c09e8b2c870f0e1c3d6445192fe171401984511d1d1b6621e82cd0c2919ce30d83af924e0ebc68540878f4e021c3d44479860204a437386c5182e2b8c23c828d128d114622289a6810f11443c38673010e1ecc2f0854f09091aa6107896888a311443d646938dca2622339c7a7010e1714019861b077a11f422887870bc21ea43d6884b09090ef61de85f6810f114419d80870f6116be16685ae810f021c3d345518aa2085c0568bc48b5f02ac3238340810f11442d787a90f5a142c0438bf6868300a421e862b1209021e28586e7088e11c445a86c50f2e0eac330808704120d0420a89648c570d3c07745af8b8a00cc3c587890b5e1e3a2a8c5830312154423185cf869e13d22dac43b17be0d342c087f9081e068c4d8827f09e116be28587850fea1cdc4bf8b770eba0964640813d063e23222cec1a3136111462e2803308a2125631086fd183111463d88797092a1ecc2ce87870f4e00b401585c500661ea410785af082224742da8451085611022dac34d0ada296442d800c8b3b12542e280330b3a110c52e80f501f203ec107823b192a09022cec7b10f2e1e1c24a87b30f4e171401987a90542083c2ce87ab14b216bc2088829001a062c69b828b11aa02ac67e45af8756249439b86c5104d167610785570a02250c4d187370e6205c43738885131218143b082b5051602ac6f144958b8a00cc1c3c8470c3e0c54675838688a30a843d58a1b11da250a220c4110f56101c2ab833d10a910ce01480ab0812103c1b28a47034610a414480d114f20f6c1a8800b031d0f6e1a7818b00190e1e30f88471b861852170c81d081100ce01987ae8263095c22040e78b9e2fea01cc7bf0a4e1f42019cab901ce1ea4019844f088e16e421580390ee61e0c3bb877b026221c43be4131898a04c201cc0330072196c227844705c217841c384c912d61eaa1c3c7bf0d521ee2170c65b0f0e111c31282e1070e1e9a170c5bb0f620b843a840398066113c223865b09961e9c09887aa806710f421d8033088a111c227861b005e1e9c3d585270b0636ec309403387b61e1c3ba87970f621eb401c841500650f6e21e843b07b200ba1b6c5b506da16ba073c0e70f510f6616781658c3e05921c3c25d13250dee3108c2681cf039c55c4363835e16ca15ccc270cb507b6262888281cf1dd421587870f2e08144bb40e385761f6a01cc45308a2113c22383ab01c6144c0f68b410e6e1ce439886cf0e1e1a7415c83db07ae039c1b1803881cf0e1c1bd859c8073039c21986d90dbe19cc31d8039056e2c3215cc49518b1038e147820501c6104c55f82b90d260aec47440e3851e08141d589250e6e1cc436286cf0d3a2bec31986750d1a3a3401c809d01c60f6215cc28f040a0eac55f86390c9a1a4c34b86770d1218ac34e86cb0e6e3a3401c8afd18020ae255fc64d0ca218ac33e805304420894122812c85730a3c2f3892506be081455f80e305722c3255fc4330db21b7c327863b056e266a55cc06b0f5d0a6e5a0829a8e7b13e439e4aaf9cba0f9a409c0071025288e20e8a22892716542494aa18426334a2b2c50f0ac92a261c38ac0950f39841e64a79815a2aba4ebc80f13ad29d62348d9c94d710b461548138426204a04bc0f1012d288e7318122927f115c49f45ed887617b21e5c3cb1d8d280e1028c7c921b055457445518b061542249c493121927561028e6e9387))))) (q (q (q (ReplayFast.packedGroup 6 0xa400682170b9d1b46488802e86e30e5c1cd84ae84570dc411546c9888634f42d745cf90e20a2a116c22d0f7910a60558386878300341a7871886cb00e41b284950782118422e8b6b015a20a42b9840f034600b41a284288ae702b43688828878300e41b284bf0ae6173c1e046c7948e102231ec01f148915ce01c8365097e0f042b9859f095e103c1938dce87830d9431e8039097e0b1c349436580721b2401689a708be118422e800d015a20a4207836507821b060d184298852063c06987a487831b244d3803908c2117c00680ad081e0e441ca845510520d94208845d0b821114016863d056a342c3d28a2f077a31041f384c3094a0c762e9823d00da1ecc1e0831d0d822b6c02b87570eaa1cf43a446c18d8e1b0441387a687cf0ad425a8237029a013418e804f07ce0f0618e83c10d8f368c1d58add0f390f0618e83c10d8e19043608adb10d20c040948a610dd213e43b446c1912a1b0236fcdc10f661ec42f28731110a16dc30246d191be26a2364cd370c791a4e2d788c110be12c2339c07f14f119be0f0858e8caf0c9c3f8463f872a0e444b0463d8072269c2e0845f08c2003405689d110522de440e45f5805a00ac13184068b9f054c2c445c596d6269a0efc4b3095e077c2c745b795f21eca0a8c4b102a20454773802e8b6b096452445af89662994257459f872a0e44257458989620e64259454588aa269a294c70d0e6e25c44d5876689fb00bc270c259115d11f61a3837488f31f1c3de87d50d261db2228c00d0883085c46b44338c0e23b42f343e789fa1efa1edc1fb034a06bc14143c5905206140bd883b0019051e10789a7053211640568147186d0ee6162807f028f0d445bc814686e7094440b848885671fcc70d42999b1621fc4d3426581b60b62128c48d036a12220fec1ed01562744323800c83db00a4015862a828f007c159406b9b820f143dc40398072003c21b806b0c3e17d2035c039001e10dc035825103da083c42689a70a92051c3d881fd04ca16d41ca8dc10f4e101c52383e705421ff40b889a284cb10dc1648615109a29946258c810baa38b20fec02b0865051e01c800f086e01ac1ed8013109a152412882c913a218540f68259028e167c0e688af00f200bc6e087a911ba372c0d185d103fa05bc09087a710ce239436f4251886e186c164861483db00e4007843700d6362c33984370592269c4e8887e834f0dcc2a2417f80e6096c2288aa4812307dc0a4816c801f003c0488039034e0994265817e834f069c0f6800f00d610ac04880390c420dec4788def0f4e343c32d87430ee21d2c3ad825108f1069e01c800f00d602440d3800f1b5d069e21c8435099609640d385de83db00e40078091098a07b40bf8265801e36b401c801504ca0fcc1dc417f8b7e195a03fc299051101de2db85ad03aa07ea007c7b309c211f40488495134e1e1c03b820f00721ea43a887610f56094402b800f02fe10ac21a8439143618fc0178743027a0b14337807e82ff1ea40bf844088fb024423e8039041e29641888529086a10e40178847001914a601c820f14b2269c18889c9148e1fa400644e18b8a00e223ec62108f901de03b87b28623085459341478622096410786a907da18f411d8147081e0b1c46080ad147d01de3d480390122167c03b831106f611063c387a70f621eac2208528862309644578dd280ef024401c81ed041e09644d388af08b2116c00680ad00ee162c02682c71a6e247421a831089271dd43c38751051e248a08ec7a70f5a2d343d54091823a0244312839d06750246048811d823a36ba1dcc07304b6087640980ca812309640488039023a01ac21c843508560ee41f983e10026124c264821c892700bc0a48c8d047d0ee612c811d012200e4035842b1496279c3d98e490f523be43a1897f092e0c5c1f58073043b004c3d987a90f4e1eb41dc87aa812304746d78039023a01ac21c843504b202440d3c3e1043a08f411f85c10422084c16981d903c2173c006409184b200e408e81a700d610ac2ef87a70f661eb43d4854f088e180c3a186e712fe024424b83170dba0fac39f8233155d069e035843508ae149c4b585c3168626e410883ff091e207c0d98a2c823b04740d3833a88071eb43d88edd0f550f8e0c78286834f083c01c81a707e616bc4d3845908b600340568077009a21ac0688066873b09644c94387881e32a420441a7823a00e40d3833a845b1f3c3ea8d5b0ed9069e4d3845908b639c46b7411d8b5e069c01c80c3045a1ecc7248589023a0e741c387a6873b1b443c743878f5a1d843d5830112bd04764d38259115e0e1c6e9811c870f0f8c17686a9028e003208ec259115e269c10783f300260fb403c802f070e0d141778d0b001a051c08e8d25051217442018a08870f101c1ce8421075108b60d385af0b1200e444d822d070e1f243df87d70ede1f442498d5a87cf1f043e586930ecd0e1e72480391ba60b1421a842b134e083c4f384d1189617642ef83eb110608bc3d586030e821bd41f385fd055208040f1811d070d0f9e27b85f109c108b64d383e705da003408e83e9041e134436485d90bbe17cc1168282913700e44d385af04b222bc6e9889b0f6522be10782c51931226e1f3831705da00340e682b50f561ea438dc71b12a1220e40e84010be605ec144478d8bfa0dd468541a78f1a) (q (ReplayFast.packedGroup 6 0x80c2a484110132023c0ca84d9054217a439b87310dce1a5c34e821f194e1bec58689d5056e05c4082819713ae1a3427b867d17ae3274096411f8606033430d806b055e187c1e88d47162a2cac20784e909ce13ac30c81b9059e07fa03ac05500f62ca4066861b00d6187c08f85df00ea10ac21d860f0c16133c199814715fe0f1c392840d001a2fe41098bda828f0abc09c86dd001a084c5ed823900d201041e9841119ea055c27b89970e6e1dd436786970df6278c18f83dc80eb033430f861b00aa01ac03d811f0bbe2ca40a481471402008400e83a912720cc4388800d04262cac5ed816100ea13a4539802e828f033430f861b00d601ec08f85df028e052672883c718a1051e066861f0c3601ac03d811f00261e645008021003a0ea449c83310e22352c18a8aeb1672003208fc4d1099e01c203dc0cd0c3601ac30f83f504b6177c2688071087610f4307860b0e0e00bc766814902fa33d2035c2c90aa20c445ef82f680ab015459180cd023e01ac30f86a3028e17442ea84cf00f62cac55482998612003203dc0cd0c3e015403586a3023e051c2ea84cf0c1e2c8c22285c119de2f6c11c8bf9008204f41ce8411124a1cdc4bf87ab00f61f0c3cf8d8d093501ee3d4854b00f5051e15082990542292c2ef89b9028e1aae12382450e911a8e066861f00aa2c8c08f806b002601c435185d50d8e280435982510b822f6c35581608d8f033430f805500d6047c35183c7080e1aae19e87ad0d5613ec3d546b3940204d40b781b109211aae3f987390dee1eac4ac87a88d4701c415085df0533090c12c814705e60f2c1e78411124a1cdc35987ab0d4613ec14c87a88d471e7c6c6875716421da214ccbd90ec1051e1e683d10822013c4928bb70e6e08144bf8e94823f033430d82c9041e0a6405689d1106a10ec158814680d703341fa825b0bbe26e41e683d100ba0a64038843b087a183c1ff8333005e2a5c72d4055819a187c30d8dc10a7e01541fa825b0bbe134401e83cd07a2104402e89970e6e25fc0358071109a32042a4813d0f5201ee08f879680d710ec21e860f07fe0ccc01781cd0292003411c85c105e10156066861f0c3601ac12c84cf00aa2134164820f0186285403d4055819a186c30f806b04b2133c6e086a3067a1ea43f987390dee233402a46a3819a187c203840f083e2554377892f015d0156150877d0eae08141238054899f10ec21e860f005e052411f82390426295a035cdc100d611e63f9873716ee1d821dac2e51ca101ae150806a85ff10444e940bd887616041a68361081e118c6e7405593ce1d5c3cf87b90f9602f476b89430e3a0bfc39b805516e61984326812507590c0e4a08cf506050c5630c8071062a2f7c1ca83b1881e25546524315805e2994355417d82fa07cc0f140cd819a324418a861517be33aa18acc9105a20c541da8610862b0b4471e40cd819a10ec30a82c9019a10ec26783150c220e54203840f0132104430a8549056a01c42ed82590d8e1ec43518da6819b03346a48ceb0c2903361ec80cc83ab120401e40cd971e2a2c36685c3005215240f08a6503aa076c06683b10c2a10dc52b820f131a08fc00682af0486096436385d71b8214fc23c81390e5a0a440dc8737140601ac67a86e7009e251453a45d786122aa42eb8d468d9b00a42a481e114ca076c0668615086e170460a43b1883a17ec5bf8c0c819b11040668b2a873b3a4c1e940cd92f20e742e08a0b0c2a10dc2158ce900d20ec43e387cf019a1e8a1d8c3b10f861f2c066879e87631b343aa83b10ec91d5606687aa8e9710ec461473f8a7e00f239ec3710b3e103a2bfc57f129515f62be88b68e1b0cb42d746df829a096462f8a108d8f1df43ad877b18661e0224ac59f05d616ba115c039045600f2228c34f19490f8e2bf84f486cb103c20380c90695054e01c806702a610f416680ab0db2287c30d831d042a1b1c142431d81560b3421e802908121b1c0d183e282a7019c01c820f0592054c1b28009015a114422082850876340c017861b0aa20c720a9c2c908c2054c68f8c811d8212c21b2c0670592083c01c8365092a10ec0178d210ba634421b2c06700720d9421d802f0b0e0034360c15508be12c2337c00b005e0cb42c38a7682a3118410a802f1b8a161c0a84495807212ec2288d2308a200e4033838d005e019c01c8585001a195c403898a88a300e4033838d000e02b4414802f081e16141a68345100e1b021c6c2cb199d0d9603380391a4600341938693199e00ba193c585064e12ba033c03906ca269c22f846108ba019c05580fb0dd1019e0338495007212fc4d3845d08c2117c2e08365071a10d45b5802f058a35621c6c44314ba00341cb838d073602b448e84b50b9e068c0a681fb17820f9e43b85b0877b055425a431d8c7a291c48f40678072269c1b28067094a2dac18e84351b7e2a8218ec039134e019c5b5836514ba24744d385c10072117422a8b6b015a11841b28a5d0b9e0ad420884c3094a111436f881d05521e94517831d0779019e01c89a708c2117c2e0836507ce0e5c006802f088602b41f2807f009a033c0bf806687cf00e44d3845508ba118422f85c1088a0d94228802d086a0e6c00680ad123a173c20883e688a31144460866f09691146228802f096a00340eb844088a335d40ed8450877302b41dc8c368dd3) (ReplayFast.packedGroup 6 0x1c3c11c40cd80aa033425c84a9082210740bd8ebb0f9a1f4c27d87d889cf01544ed44a9819a120c057808100aa223c0a283d3079a186425483fb0116351226fc00b02261a841b3848e8907120c01e44cf8812051404f88fa830f101c016802913c20512066c0af010203342b8870317ba130430885ab0b4e00f44478cf5030e0b440178147000e0abc14c40cd80aa128406644ab8b0e276a252cdc111421bd42528dc713ee215c6e444a58faa1f3c61187bc819b02bc2038aff067a015404080cd02a21524228c88f0c3105466e084a50e421bd43d584df08921e9a066c055015e101c57f808102462e7c44783fb0116033430c40af82a202bc25c8136815f054421e843b0ae202bc01786c1077b0cb41de40af82a21c0c02a80af08221142252c5c70f5d11de34a88a1124a36e43de40af99da02bc23b8c09007911de21d843d0cde02bc0068055010230f454340af82a210ec21e866f01020bdc22f8571087a16ac3078b1900120bac255840d03c602bc00e819082a301540a8813708ee1286208841d07cd064e2c3814b0962064c25a4137887610f43378455026e0c24198447782a210ec23b845f065a33b42c383bc88ef054421e843b01020cc42d7849505ca140a0a8c05502a2104420e84519d761eba1f3cdc102f71ebc2e38721114217943d84151887610f4017843b087a19bc040805502a2117c22a81d5150e30f400641518b0e10ec21e808102f6170c1f3832d02a239ea1f3c30907a62c641758e6a82f702040bd80550876135c29f8e73007a0cb417585028773228434f87f3073b2c343c0417b8b0e020451180bd16310546022804b073902f61ef82e505d639ac5cf4081817a02041d4411f88be195c01740818102054421d843d0cde047c67a83ff02f633b4165868b001905ee2b8845f138233b4453817b03ea169c0f1803d09560bc208fc43d087619bc0a8811f19da341c006821707710f7602a802f0c521b620a8c3a90a8a05421ecc2a716110c5645485fd0dfa1e320a8c43b0102015426b81511bca075448d4151887a10ec0178055087a10ec33782cb1a2203bc08f800d015a0e7461d83cc823f117c4d340ef883a18a2040c081062a2bfc077843b087a05443688de50ae216bc52a811e862b11541848d8b195e170a077c38d1ca22bfc19380ee82a3020421d843d158605446f285af08be115418a8dd4810302041d4432788be0c9a1d4c38d109a0b24107858514e1055e2cf846111b9020602a843b087a055c2b885a9005e183c11983d3079a0fec107815501010d961d285b0846733d420d840102f607d41d283e7050d04de21e843b08aa094424685af026e33b442e814b1ac1055e21e843b00aa00bc2c382f702aa18a425884b502ae048a035c777194e11da02ac05500d610dc432870906560ca41b283a9104608cc50f43a982c20d441c3801f193d0d9602a84370e120ca41958d8106ca15cc006436580aa02f641183110aa2085c05e800d19da18aa198c43b087a1c3218ac41b083a30c429f803d0b5d0c0e30c80f3070e103c114c2eb14a906e649287390e1e1bdc4b887ab10ae1d8a0c9c45f065905f622f85c282af117c1ef407b8ae2214203ac5290dce26dc11c406b80aa0adc035845d0af6208c59589a7001a0d3c53786d319220f6467a861b0e4a140a035c055056e01d412d825900f61154595806a80f701d402a807b15fe055c0be843b087a37940c9841b1d9a00bc2ea82f6832730c46848cec82fb2bfc1da8e5108be0d946a585c30c2a08a42e984b282af2bfc02a82b7134e117c08fcc310836375203dc25904b6015403d811f0baa1d2c17b8ceb02fa015209cc74b1a92185208fc055056e04e409183cd07a2351c20d8b150426010408f843b087a00bc1678bac823f00241c38821005a21440c981ff0a7e2a0a03dc25b00aa0b24107807b0baa1d2c36c830280f7048c1e68d470562274203ac055056e01ec009811f08aa12ec595800d0bb60c2403a8aa8823f015403d811f02ae2bfc1e581b9078e35b42038ab70ff22fe418a8de50bb616bc3078a9083732d142ef80b50e7d055e02a807b023e004c0ab81b9087610f418a85db0c1e182c017815516023b2a18ac43d08761744181c02f05ef0b3c68841b980aa0adc68a81b90bb6186c30f853f043e07fc1578299140101ee02a83f5167a01ea15bc21110850a660c98dd6828f051c65242398f56166c73f89b30ec1087e0a68d24837301542e8817d8e962344308415780aa177c1e88d4704262cac02084a50479047e16489a7041e118411d8d2117f2173a03dc05507ea2a2c5a28bbb0bbe186c6e0853f007a0f341e88411009e01ec08f876d0f9e1ef43c081498892246208fc761048a047a0a3c2630c7e0032066cd150b0a12a46a2802e80f7015416489a7041e0ac4250861880ab015421b870907de1bcc16489a705da3ada02ac0cd0c3601543d84075899e1aca035c5d70019015603a805508ae2cac59480cd00d6182c528800c80d7033422b8b2b1652186c0358299130901d602a8b29019a186c0358075048609642ea8139055e01ec21d843d0c161c1c766841119ea106c38985c108c630c400683d1005e013c020896309ee047e50189970eee20143ad407b819a186c59482590272187c2ea824300f601ac181811f05e6394457f800914b21c94628840f08a2))) (q (q (ReplayFast.packedGroup 6 0x46e02480bd08221c0c75d40dd887615e41658232817b0124381843d087610dc215804500aa02c405e802f0376046c06e8d6d06120c2c1d2815d0a82037e0518b24817b01240228055016202f4381843701be055c6b68309061610f421d802f08760e940ae84f718da1ec20aec5790b6207d401180a319de158c006415787a60f3473583fb00c20174677837281bf012438187e50f6103761e983cd07f6018402e854119de122205ec0df158635b461b80a50092011402a80b10e0610f421d820f01ba00bc30580bd074a055c01140bd860a18f405e800c82af07d41b685b10c1e190c23d40df886e01541e983cd07f6020c0458c56819b07e40b781b50b6102f610a802f030a3714141404980aa10dc0228049082210744df87ae8093011402480bd01be015406689b9061235b40ae843d087618a40ab415d94d2003414e845b0ac5055e02580471aad033605e80cc81bf01543d78055086e012405e8a2307f6037c1848b2500aa10dc02480bd14460fec06f8d6d061635ac305860f087a10ec022804b014600bc2e188a9004611142fe81a9035e078c09e81570f861e7c6c688010935055e400813d1d0d037e1e9806100ba33bc47d40bd809210f421d8045017a037c4dc8ac306120c2c6b68c37014a008c0068215026600bc0c28dc508b6122c321828281bf012405e8ced1b160f4c21b8055079a0fec02e808900c2022c022843b066610f4165800d19de0bc41a383730c52008c26a8613026a07cc5328168817b01241d3843700aa362c05e8ac30612375205ec3d3079a0fec030805d062a0032024c0550942012421e8437008a015406f82f31ada03bc05e4147941a2d6205ec9e7017903be4aa8c0714f629a206fc049019b10dc022805501031ebc18d89f2809301542508055008a270402485c119da020417982e908ce0614141828d019a1ec477885c70e4222846e340cd808a270402485c119da02041748467030a0a0c08c8c31004235b421b843d08762e0430588731bc60802040c0490b8201544e0843707a60f341fd8083011608ea024c055008a27044f384370102182c02482f3017a02be5c085fa8093015402289c1086e01246e087af0b8e1c8439388a10de20aca040c055008a279c21b861301020bcc05780bd9b821ebc2e387210e4e22fc3788d7d08e21ed43dc8a4d0f6d02be30980811ada02945618c3705e6015402285c31c6634141408ced060a13dc2a181b103c604f43d789e70b8e1c8439388bf0de211c43da87b910221eda040c0550c520126022843708760ccc02a85c3173e048c06183fb1c66018467682f1080a0d1c4228022808b011421b8081143e02bc4e180bd01be033425c8803078e012206fc045010202f422e85ed086e287c05789c31ca2037c20f85231b76352206fc88f143d02f60228081015e10dc05e80df019b287c22e87fb0812223c07984830d2502f60408045086e287c05789c31ca203ba057c57b08ba10dc1c68361105a00ba040c045086e02bc22a80810ae212e450b88f906061a4a040c0af08aa011421b80bd0b0a161c04080cd19ea10740a383b504a205841e383e8828f011405e8437094e34ec1f640cd88aa170c20384091cbe137c02581451a7a3a7a040c081083a0f7205ec0af008a10dc05e80cd142e11542e18437080e10240c3888f01e6012c017848302ad02f621b805513b6107404040af808a02bc2b88a1705a2011405e80af0ae2285c6da8137886e00b41958c41028d02be057841d00aa3704208817a815f02bc05e8045086e101c2048aff028a03c444c83e906520fc43508021140102be05e8045015e10dc1818137064e394454984e6826f10dc1818055005e12ac20e8186817b011421b83a8815f01542508045086e101c2048aff010202bc2538e9f02b902be21b8450810310dc2048407071a20a4055826314410116057857b08ba02f40228081083e24fc06f81bf1bca04da040c0af0102011450f89c30af611743fd888f065a04de24184ae808b02bc411857b08ba10ec21e8713026e29441968e7b090601141e940bd815e117404080bd143e270c72880ef0bda0cb461682d1118103be50f888f01bf15ec066c61100aa03ba05ec0af0af6117421d843d19da02f406686c1066103362bd845d019a0d3c1968c2d1182075c5fe85a709dd033622e83e314b607645fe40bd887610f433780af08ba15ec3898ced01020154066832d017a00241a78b330781033667d85ae817b0cb417280bd024502be05780cd01be11542e182390ae2186411884b0847308e406f84550b86033405783b5080e33d4128830915d50ed622a859f13c2122414e83728473037c22a80cd015e020420e8407099e167c4f040df819a02bc04080550472107406f83b51ca2380c52a83e78c2a15c431440df8472107420880df0ae201541f340df8472107420880550102037c72b84771201037e05780cd060612a406f430380560c0a254c619059e053401783910969037e0578619010201540b0840f0dde03cc6d9804b1a32095c06f423980aa03340578081080e0cf457f8239111e18642a4857102a108e62038aff081201544dd8b9f15261e6c027802b060600841a8854908be0bac2e182030fee08e427b85fd051a12a43e687d309f21eea254c24910dd08e66c38239120e1f343dd8d5b0ed508e63908727117e) (ReplayFast.packedGroup 6 0x1c7c3658b3b0f2d01ae0218437007a10f421d866f0186059c0c882cf17f6395c48387970e421c7c1d588a10d7a015403541918f221dc43c48a8d0eb9059e165820f02aa269c22f8d5c818713040c9403d807a059c02180390b0e030a0b3c03d008600e40b3861b05ed059e08e86410e72100a061c4bb009311546584045889209da01ec043086e10ac01e8045124200ca022c043008a07dc024881d018611542c38cb08187115429e8587090612f424781b30d4a06b4493860f18410116024843b086e10f42c3803d008a030c30781dd028e12f422a89271ac6170c44f832d05d610320a3c5fb028e17da022c587087610dc21e866f0326011422a84af1bca2aa2022c4370876161c01e80450b86117c1de4045887610dc21e858702aa0112061c43b086e10f43378587007a030c24184bd08aa23ec00e819104023082061c43b086e10f43378587007a135c0a580450186052c2e18b6b08be17f44fd8351081a028c15681f3061d030e26b814b0b0e030c0f181ab0321030e26b81671a4101162e084b7065a0bac004840d1d7e301c53d403d887a10ec21b842b00860b2c01e8a650f0e1ebc124820f04821e5c2e5806912e500f61658043086e10ec21586130c52075c01e8045039600240568217088230dc1a88e9302e20cf41b385c30186111424882310d49072e0e589a683af207420088448397010c67781f6808b00f4165843b086e01140048441065a075c25a4045807a2dac658403d8596011421e843b086e00f433782151082133201ec2cb074e010c21b842b039600f4686837508fa0cf4202800d1ae2085c0b885c3088a086c26a82318f5e171c39087270e3e1bd437886cb127a08c40bd806915ae2a1427142318f0a1e3c526878a843711540fbc7af03eb171c39088bf023b04743c341cb8596184c2f881cb015a28da0e5c2cb0c2617c432588a90b8a13320dfc0f3036b05a420741b18af229ca0a7c2cf029e084412041a58b0629ca0c3c02b069a32920c2c01f003a1c642a3834f12f905ee1678d4c82d30e44175838682bb0d1c00641578596086a0a8c3c517a1051616680ab16f101ae13b878080ab1f3c22487bc809318a417b40458c52184a021c0550f5e010c035856b00921864021806b0ad6011402a80b1028a055c168815082af115c28f84871226122c27785b1022207dc352415182a2010c2e387211142055c4cc87fa82af01ac0a2804500aa02c401780430ad6012430c89c303a63944447841f0836148c1b241518086012403582e30f61051602180490d6104ce22b82508207312c46c8488817b1e5c46587a680d7012405e806b00aa18a4335804280d701140248071008610740358b29020502f60218049131e02f40998581053d04ce02a80430092263c05e86290592185a05ec41d0a5e3b82035c41d15263144728830b12ce2052024c0550f5e02f4179804300d601143818437076e01243d885c7118e171c39386b50e421a5445087970eea249418c893504920d6414a81a1161102f6021843b00d615ac0228055016205143818437087a02f40994145883e33d420d83ff0a460e9427881a50b6104ce2e383330dba1adc46384f70ade30fc006406b80aa01ac3d7411b8c523242035c05500d6010c21d843d0c52324401740bd8aa200ba035c043083a01ac6b580818bee17ec29680c7019e103457f8b9e80d7010c024860b0c1e107421d84370856011402a806b069202041fd8123016a1c1c22b8a2d0906033c06e408180860154022842b086e10ec21e860f0c1601240358349069e020457f84570a4e3a2a040cb9f00ba01842968e6880d7107476683fb0f520ccc3cb8b290b8e1c7c36587270de21ad4390869f117e01f420e8e6b173e0bcc2068099063e281c4958337168e01a42dc85bd07660df424d813d0396090411f866d0b82012c006825701ca13b427a86e109ee05c4139806a809315446764043808601543d74043808610743c940438092011420384091806010c04080bd07da011c078802f06f22374426814516462bfa05ec055017a046c024840713c20e241738e5f01021c0c02280b10812026470a82b515d6170c24085b103ca09242e587210e56228434f8645073a24941dc85e305ad046e05e8049111e01540408703008a02c405e81570092101c19e8409028a0f4c1e68b150116279c6a28619027a152449b853a818b116c099848a817b0204024840901560de442640818086011402484071806102402a808107da011c078802f11ba098c1ca8aeb13b621344208aff15250206024840700aa020405e8e5f13b502f60228049018a01c40408055080e0cf40ab80bd13b503160408055008601242038409015600bc1ca89da8103015402484090132101c02280c500e202040ab8e5f1015037645480230bfa06cc245408195fe0202062c049008610242038829014a02ac1318e33018a0b241418d0b068a00ba062c27b109e17f205ec54902a1010e0218049080e00b44f0802917da0512021c055008618a40248407005a2784014814505961852021c02d0092101c4f0802908122e7c0918145018a010c031808b005200b44268a651901012621d80bd08360e9467a841100921c0c02a8045086e10f4058811b005e1e843e687d90f8a15e40fa80dd063e113c1b685b10efe0a4430784f7035617ac0f189cf0e6d)) (q (ReplayFast.packedGroup 6 0x140198b6d0656161443e843f046e357a024c033006200bc024808505a2046a042c033005e0b4401880330092026c0428071008625ac0188033000a012404d8085142e1524017807910fa0c5c2e381570e421a7c30a81031896300c20784f3013205c42e1820307ed055e3bb88810ef1040e2728b34810b00c401980d5009300c40198005005e02140798a170c2a0124038858d0b4201e443e8103000a00c4019802f00f221f418b80f3142e01242a489e7135e1ea2024c031000a00cc01780f302ae0122079c0f701e606d443e4157806200cc002802f142e2f9c2c6812b9a7634bc43e8a0f154234f204dc47f0a5e060c15487a5101e370c50c800c810b00140198031005e02ac207816900f22262002c7af010a0014018809b025616045ef86110c5205461a685810086061c3fd840f0346028c2918cd8828b2d0424e829a825700c401980050136352408dc619179e185204dc0050236026c22b85271395026e0028085008605143c387970eea171c390869500620b8c2f087a90f5a1e9c02284470256092456a809b0a1a11bc5de8c54828b001408d858100620d34308845d166d04e6102826a8237001401880850066046c02180d500e225aa08dc005006200cc09c8549028a05442f0811b090a1e9a0a8c031006603543d4414580860014018803301aa171c39386f1027215244438788827300c4019814481ab352450f4085800a00cc018808505922f7c0fe802e810b00140198031010901ae2c0806b0c210216164820f17be28c4412802f103a0d24055840a80d70d343fc847f0bde060c2784055813a09c2002c0050f5d01261f38618800b1e5c00285c6808b24d43ba400580920eac02281670f2e0014022803300620154042806b0ae2186415a82d1005e0c9c49984110f561dd405887610522094c2e587330e5613dc28086450f4e0b5c22a81e513fe12ba042c5c70e42228435e84b900d718a409c4055809200140228033006201ac2b880850c320ad4168802f0492172c390869f00aa115439e809907390156124878100aa08143f340b18c320b4425487f8810b1e041d585c70e3e12e402a827680d718a44ed88c311a101160218005006600c442682c90c2a18a42bb802f063a02ac0058386800b1ebc0198031000a01ac02280b10f3d01ae05887ca808b011400280430062035441f806b0efa02143ff406b800a00c4022806b109a152448387270de2238a06ac031006603540a8411b8f5a035601782d117cd02c64708be680d7010c3c587c301aa0eac30e80b100d6241a002c7970086011408d87a9006200cc0ab83770f0e1dd43d5884b0756171c22787210e4e1cac35786f50de21914106820b10221dcc31780050d061aec49d817504ce09a4553814282af16540a8c58d028b352430c411b8f2e011408d40e78b86039c207411b8f52171c39386f1006221342a4811b0f55039e0568cee81ab1be43e140c38b3616641ab81e6808b00c44dd87ad0f5e09243d58043008a030c018803302a2035416880e70c3215243c385cb0e561914393870f0e421a543b081ef154625c40a2835b0eea08141478ad5175218e433d82dc82a300bc2c28619056a053c2e5872b0c8a1d8454e8774829f05346b040458492010c06187870b961c7c02287aa828b13fc0f5859a81cf115425e86e50812027c4548dd101b901163cb87750f4e0eac02240c3806200cc426820f0b0a00bc055814505c100f64a487868067010c019803d007100ce3d78031034a00c40d887ad0b8e1eac01680290062030c01982cf14e629945508ca513c20cf42a4803d00e2010c39087270de2039c2278497062e04f611a887c81cf1bd434a877918461ed46778aab091900ce0198796818700c40d8813d059600c42a88029005a039c426820f0c2a152453281db0186320422085f305560aa41218ce7001a1eb43d585c9080e362c390833d070a1e9a09ec0310596349a098c863026a008a019c031034a01241d5803d02620f540218cf3006504c63d7803117d6152401e87a90aa21eac2e387270de2046e2278e8e81cf15e441e40c382a2055c40e403d9a2a00c6676803d0062010c01c80c317fa186c0b2845d0b06154421e843b086e055458c84b10976174c1968b2b1a420d3c4c081851cee26c475f40d988ba130c2bf40c3808600e422e8583087610dc0ee81d9185a32b427a4031886e1e5c0218437032200f42a880330b8e010c2158437007a15440c8803301b2046c02487a90eea165439087270e3e030c45086f10d960c5c191832115ae01a40a78031029e0b3c26c81bb0bfe1ec4492872d082213dc080800d042608ec0bd8241048604f45e3844509321f9c2b3820b0c661c1206cc03d01ce01240c88193007a010c2158551086e00cc0d58797059e010c2a880d880630eac2e3871f0d9600c4583800d0d860bcc36e40d98b8e1c7c3658ad700d21cac32287210d2a06ec3d4817906460924147849310de2ea40988b07189e036433641ab8186171a0c9c03d0aa21dd2073c5830c3a039a0c8c7af0b8e012421b8797007a1c7c365845d0b0610ac59d8317163101260218786807b10ec021803d0af2012401c81650c3e12fc0e9836c82cf1c7c3d487ab089e09dc3ba406b8e3e1c843bc820504ee23dc22281c680931ebc4838043085610dc48b803d0af201ac25c80488187) (ReplayFast.packedGroup 6 0x17c05a85fd00ce27ea051c007014600e205ac077000e00e4002836700be028e26184bb00c701dc003800500ce373202fc05f04522da403d405f872a163c350802916d61252003c077000a10740038a0b00c6048c60f8b9f07ea1744735833d014617f427b80b5115214f402f8a01085629746ba81030f66392477c89030e8102d620e800700c62e7c73580a30bfa0d9c09183f500ee2c5405a81d28147018c09183f5000e2e7c50585d100ee17c40518491083a39ac58a81d313f602d65c387288147033c0af4063800e282c20e83cb1ada02d44f683f50ba217545fc801301460c2c03180ef0be2031c15680dd036606bc06285c102de2f6a077c41d1ada0c242fe80df1151028e003841d1ada01dc57f8ab7080e03bc20e8007079602d457f8407141627b455b806b000a061c6b683f517f217542e88a9106e1018e20e83090616115468980dd0b86045c00ec0a30019001e3d5800700ee1eb2003c41d00ee00140e583ef07ea07045cf8a99162a29745c38443199a001c0318c0b03a600741438d8b031d001e20e80070379074e0318c0b14f507060e3841d05e635b405281c115fe101c2158b530f4d072e20e83cd016a35b458a825b134e07542ef41c7800a1eca0e0c30b115234320dec005015a085c4148b8714ba110c66685ce836b0974042409b848a1fd4150809b0e6d058e2df807704b2004c0b68d2503a62c5c550800c8293196c3ad407780ee12fc31081f1007101de310837b02c606d460c852109ee01dc0a441bb88923a9a0dcc7671b3e1d7a026c04d001906d60b18539103905263d587610f4e05243ba41638c4217dc2fc80d302c61414011416381a600842128153055901de31084c50a6206d42ed85f70bf2034c0d7802306de0dac4f8816300ed06d629884c50c4217dc0de838e8363130c3fb41ab88aa26b20d3c39b00d5069626185be826f21241b78136833b095c6a1415d8016118468940498c5a1c8434a888d00ae093c28780490d8620e42de815c8093015c1278bff08de012411380c11715064e31782f90c9d06461508bb883170b145e641878056381a0c2c7f71a3105ee20f803882eb017c006416998a2236a0b3c18b05f905961b885ae82c334f425b88c101f627aa04fc09f081905760608564821f0534260845d16c103de0a7810f029a1f8442f80f7047a0ca4575415b880e2adc364415799ea140a0a8c4570a4e17dc244836f11e504f622c85c28273104c28385e4826f149c22b8b30825709240ce411f8bba177c2658624821f1f84194814d097a11542c4814f154200341088a0f137a2902046c87701a6118c247836f05ce0234011410384522da42cf8c2881e71e5c1d5878681e329b43ee40e796f2325c14240d587de345c1f784c301aa01cc058812281ab130c1f7804107de132457f80b5083a2c7a058c3ef16be2192020c3d11a8e010400488651d560faa054c50d18c1026e094850b16e5021626185da80f7167c1a8407581f201ae0028442802300140084049849e08246424043917e1cbc450844913a6250c41883d8806707043244031859e1852002c043006200cc002803900d6012404280d4809300140188043007201ac03d80490066117406a834d147a1c5c2be406b80620014021803900f601240a9806b097611541da85c3080e103c03a8852810b010c01c845509760c9c2c488611656043a03ac043000a00e4024806b09760ed422a8031080e103c0d181a7013e0bd4011406b8086001401c803100d601d4079812b13b901d6035803113d2026c30680050c3e01ac01580490086054c01c80330062262c03a841108122adc042808f85d60cb203ac043009200c44c58549000a01ac0158153007200cc0478085070e103c22f833d0f5a12943858dc1015212cc0a68075045902a66e084c303720d02042c53f01e202a404f8a0f16d60abc00682f102ba008c04284c30fee1b7a047c00500d61524021804902a6370401c8031095a06d4078823f04b6096404780750f61026e035803113b901ae021800502a600e4019809b00d6039c017409b800a010c01c80330062230c017406b80860014019806b0c1a187c02480390062262c08f80b10822101c04d863f1a9502c60218787000a012430f87ad0f2e1ec41d587eb0f4d026e29f804302a61024203802f001a0d14051802301360abc042409b808600e426180b0810b07fc14c406b800a010c01c8033006218642c2802e809300c4002861b0c2a0b440218005007200c430d88c3006600ba002c7af000a00c4024806b0136257450b89db010a040c43e830d11e9046e29a85b0820700c44ae80e700e200ac019804307220c941c58ca5080e103c0b08aeb0346243c05185410b6212440fd816302b608f2042c09b00620014024895d142e01ac4ed8151056a02143c98408810b02642e3872111421a7c35e839c80d700c4002804900d60214591802b0066040c485843f04f9040e0188005009201ac04280e700e22574308804307220c9420385ef121e12442e381210e421a5402240e7805604da042c84d041e0e54073406b8092001401880850b020d3464988ad0ff62f7c03580990bde0ad427881710b8e1c8434f81390ee902160248031107e00ac042809b07620cf42e387210f5a1bd43d587a90a96308c3d3409b806201240028043109a0e6409e40858092)))) (q (q (ReplayFast.packedGroup 6 0x4e43c4814f007103de32a874d0ea6216c37f864d0e9e14640bb84db09ba0eb4330403584860edc01a87a7007203dc0a7c7e1029e062c1728a9a806b09143b040259142249434f82bb1b4e02dc3f9835f13be08144cd8695052e06c401a86550ca2193433f868f0cce19c43d687f5037e2764123805b07760274012810d0d5d06fe082812d124a02dc13081591d523b740cb81bd804a02720d8c221044a091408287ad0caa1fd40d8410788d6041a0dcc7f30fb906c633f812c811b149c43a83a30bee023448741658b82080c419409f81a6033c04f834f0099021e28381648067115c04380330e2906be57c8005000e1f720cec0050b6d064e12d8138832315240a7409b8ec2026c3d3418f841e29644d38b2902d2373c050840d170e00bc66689c4831712ec54a415f8ad213ba023c15f008d061e0c3807f081210341c9802e830f02ac4154185854a2c6c5b8417f80b600041fe417d8cb6054c3ba41738dd629320a4c4c31189024e1fa825b151631942ef861f09960fd43ef87f30e6e25fc04987b70f6a1efc6d0817312a1024e3f9873712fe0fd45ca876502921dbc04981b882cf0afc132404187de096c02041658a12286c5f783a112a103ae075802e8207130408141639b9e0a22075c2c701a1019646985611791006600c835f06b203ac564806482c3171c4518c1282bf096407b415d8406208a0adc3d3079a0fd462640cb819631441a78371156e01aa0a5c4bb12d504ee2168552802b0fcc00a40b19ce202c208fc259023d04e61fa85de820304044d240ed824a03b419a412f88ba032a091cc130272193416f8bb30c09045e3a2868482270afc50240ff8aaa0dfa077c20900a6088a076c5b90b7a04ba075c6ad08e611c4092819280db2b54544401580f60052008c06d0021037e123819081a3029c37440ad934238d2050c20f03150036050800c814f029c006405d80ba0032007c0ad0a56115c064800e81972cac594800c801f032c3d784f70a4e02b400780d10eea1ec43a8878700ae280c121824b167a1d8407b83f881a300140568daf0196003c29380050a3e1ebc31281b48197149c3d884f7015a0342007c0050a4e147c056800f0f52032c27b8c6c8197032c3ee40d1974e1dd2007c0050a3e02b4295845701a21f4c00780c981922c8c64140d181a200e43d740d18a4e02b42958b8509ee33d406487a9000a1ecc3d887750a9e32cc301842b01be1022065c5c70e3e221419c40c9869e0c240ab40ad815a03240a940ad8f5e032c00280ad085613dc06882a108661eca068cb85014a0ad4068828d105d034606584f7174903265c280a50a560322065c5270f61032667a840d069e38d433140ad970a0294056864702ce034c205834d1a6d02b65c280a5112e38d4295852702d202b4006887701a219ca056c169069a103c06480ad00460d0c00640c5875622ca05ac5c1047a04645ed401580e6096c00a821c812f2bfc3928c0909d9024e039825b041e00540494095812a0aa440d89fd0bed02562fd84271465024e11d8095012603b403080fe810b01742e2407b84b60fcc55887e3065601ec07d80850b8205fa03dc58b00f502161f987e306562ac407d817f10be0844109816080f734f41f28a0e80df177c00380050d4e1772036c06309a1019e3d481e90f65010e3cb8e8f00861bb2031c009000a001c19d404b87de047a004c00900be044c00983ef0986012a02fc3f504ba2eea004c05f04ba00e4261800500ce018c037806d118a0b4c004406f898600b40a58cd5096a117c0d2832c80c7017c01c800500ce018c2ba8d3300db09742618005029a01bc0ce818513f206fa031c05f04ba00e400380050c4a021202fc039008f130c12c82b700262d940238914809709640a68b65122a0574023c1ad027500262e08a10800f011c00484210846207403b80070072001403384bb08aa14f424480c50b86012c1b881df05ca243a025c00500960b941a581de809701ec006804b081d011e0038039000a019c03184c3008e080c36f8259029a117c5b58a111a32058c0c3807512b5011e023800500ee001c03387a70f5a1eac3c38b4d0d32124a023c009084620742088077000e00e40028067016a011c25d84550a7a122448782e503be0dc41a540478f0e1eac3d38449060203cc0bc8590801300240038039000a019c15b805f008e005459585c30986053400681b10b120bac0ad405f8012001c01c800500ce017c023c25b000a17045b5806d0476011c11e405f800e00e415b800500ce2cac04b805f080e0dc40ad405f80ee03bc02f409780ee001c01c82b7165600342e18009016a096c0028067097608ac32b80970ba2051a04bc0cb00ea10240758096816b096c01c83f3034a01cc3f188eb002a032c2518b2a81472efc3d54047999a22f2004c0b5014601dc0038039000a019c004840d156e012c0238117121a25a46e6411787f23734089c25917750026002800700ce02d4051800900ee00e407786a106a20e446e684c30207053425a40ef86ce374205ac0a3000e00e422a8b2a8147001c01c80a3016a03bc0058b6b0976170c089886081df12ec5b5800d156e101c0b28371065201aa05ac077014602d450689e50bf902d60518007007200140338ebf016a05f400640b58146001c01c800500ce3afc42140a380ee001400380390146) (q (ReplayFast.packedGroup 6 0x7e4302816f0a9204440668cb909e102665948775000a1ecc21585c30e2a225c1a7809914de15244a74051899631e400980050f661eac04b809b00a21ea204dc259099624542d28148812f1eac04b87a908aa002204bc0050f6601465f7804380021d02019c0050f6600842f086250856054c00f80330f56083c4d380510b4634cc0c9809700861aa412c84fd023208ec1ca82b5081e101c4448dcf08221cc422c89d30f4d010e01085e1000a18940a980330085025e0a9801f17f233442078395070d014601085e1000a18940a9803300a2010e3b080430f5501460a989a7041e1eac00f80050f6610ac265825918f213f4009805117f21aa468c823b02320ad413a827f1b9e222402d85f50e620bfc3d34051881e25041c480cc8067007c215898f19fe0c442928183130200c62788dcf069a028401740218856008401887ab00661dd40828152806700c43d580210856239c15c403180621d8426c803300870144021407188b2373c5334051800a1ecc21587970cb61dd410785c31b16115422c87a91b9e0c7c4a088cf0e35010e3d387df172900ce018800502f900c66138021800a1ecc01084d9033a01c43ba8043196900863d581c700e2003c03880430eea178465a85491576117401884b100421cb4398869d05760a44028842b15c200ca028c59d03462bcc04f403382ba09ba010c45d001e014404b80210692055a007c00f006501c60218031085600140a987b30f5a176403887ab131e0c440b483c702661e9c16a8ee50f5101c600287b30f5a15342ed825910b1010e21584f70f5a13ec28587ab0f4e00cc0568662806310ac038809b097e131402186150c220b342bb803080871ea43d384470856054c1db81050f56019c0214105803e263c1888cff0a4a060c4c080ad09e2058c65c836281371e5c2f0842b0f5a026c3d48005067613243b081730f56198c00780ac8137130c25d809a80e310ac3ba800500e2130c32d40bd817a1ea2080c6550d2103e60b581ad02d900b628f84c709da0e242d64029805a00a403540f795d639c45ed40e38caa1bfc28e40b18f3e1b6c3e1404181620c2402040b180822c8c05840e1861238d2018c06b006200ba04ec30b01390326575822f009902de47c8d33196200ba04fc54915be067204ec5330921007e04e801f03da0d3c2318ab719ea060c70b81b71735027600f800b015600a410782c70b9d00ae3ef85e4803f02ac00f89411c6a0b1c5bc401f803e38d407d80f90562027455b401f9c6a00ac21480fb05622adc1a8801f01560a2c0688115015635b41e683d301f203ec63f808b047d0276055828516f20d24323809f0045016e22c845b02c5015628485070c99014622e84af116e023c38c403f88262a0201bc0011121009638a82eb0b420b944cf4001800a1ecc450872d052e17a41af80250342000434f82050576277c6d38105016e195431c864d0dfe1b5401b86af156a03da01bc1a108d6137428c40258d2a081414b822500021a7c450872d0bd20d7c05f803f08d200dc02886390e0219dc35784dd0049014610288a1000a006c34f899b143a038a01bc03f0d2a081414b8225114217a405f872d13b2006c34f8261077600dc02881950a1206644cd827101c2027433a866700b6093c3e6879108ae0322028c037077602fc1af86390cd21cea01fc695040a0a5c11288a10bd202fc4ec803f077600dc39d88a1052e17a4396835f000a1a7c10286650cd219c431c8b6f0332266c3df82710586027201fc695040a0a5c11288a10bd202fc396835f13b2006c357803f049e01443dd8b9912d900fe10288a10e5a1f7c26c8695052e08944ec801b007e09243dd403f91420a5c2f480bf0e5a0d7c34f820516de0cd431c86550cee19a4347817f029e3a32000c001076e228414b85e90e5a0d7c59f8695007e01541268e9a80ab00fc08688a10e5a142c14b85e9167e28a434f8106807f09842f088a10036165439684f70a160a5c2f484111be604043dd40019142006c00080050f220514344867118261f6c14b85e90e5a1a7c34a8205139a00fc11283bb00a6053c357805504dd000645080050e5a142c59f8297145217a434f810d00021e544e68107807e02dc4ea8139020a2f2c346403f91421cb428582970bd20d7c59f8a290d3e081431c8655020e19dc33f868f0d5e04b409c803f02bd000608688a10e5a142c14b85e906be2cfc514869f0d2a081460981450caa19c4344867f0272053c110824d025a00040afc1051d21053e4508c13052e17a4396869f040a0eec02986af013a03840a7410d852e1a5412489d880ab0b04161810d00a9053e4ef8da7037a043209cc297040a09bc4ea81c5032d041e0d08d31020d006e00d81c6804b09b413880e115a1006e10288a1124a1fcc27b869f0576277c0b88025003611a43ef81391b4e02dc1af899b161104e61db8039006b11740af401b804a165445089250d3e0aec6d380b70fe60d7c27b820513361a5401a886d0caa048437f851909b21f7c566801b076e00e200dc8a10fe6081434f82bb133624941af8da7016e006c36b80f79142249434f82bb1b4e02dc3f9835f082d00d601288a10fe613dc1218245006a03dc3ae86ab0ec60fd463740f7914224943f984f7004a00d412382430b2a1a7c15d8da7016e0d7c4ef820513360a5c26580f711d6) (ReplayFast.packedGroup 6 0x4c29085fd1a1602161a48c8a810703640558cfe802700e404080830a6e03546858085079e0f4c0128aff1ada34141b4840704ea09e40558dcf07be00a40d38961017a0f6c00985b0817b095c0e6408581d609242e587270de2021405e40eb804a2c546b683cc810702946b683d3079a01840124081883a020c0188081028d020e01c841d0492172c38f8885006202bc1e98125079a022c04187b301d60ad44584125883a009401883cf079a2bfc0578e6a819f033c06383d315fe103208fcaff186213ca08ecb03080d046e58a89c682331ecc15d8774822f045c1e740d581aa14dc2fe41179cd63b141e640bd80ce02f208ac7750b6e26d2088ccff19ed03c607881b881f3123c090895681ef008c4fe83cf019e17f2075c41d0bfe00c4504842b0c0d03660528a5f132a373a065c0a30195035601885fa819b039c02640cb814e236a05bc455097202da003caeb000e3b2205ac9091d562aca058c4c70812103c211842100660d443508023071207e408d4077841e269c6c5807700fe374c1868c03081d029e22d89f4814711641848488811f0d4c04783548127373c026408f82e2342c141407b884217f203bc13d1b9d01c602b824715a6260c5ff851b0c9901be2308e368083269c06884610082117c21a80ea80c7113c585855a80bf113c2ac887a805b15b4016401986ba0062016c4570059016e263813080a30e64532859303c20902025c3ed07160cba020c5c108c2055422f80408087116422d8e70808339c41204007800e033201cc0070f5d00c600386268057001c3114025800e0fea00fc007106d006e00384d4802b001c26b4013800e134a008c9a7041e002402680a7005e0b1411d8d4d001f001c12f4009841e046469b8240800f001400f800704b20014004801b0071002606a804a800f00443ba800700ee132c3d8800904b2176c30f80150f65001e00282590026001c19d86251325001e00980110eea1ecc15d8dbd0e8625fc55d8007001e02f2009c00500221dd43d980130f62002400ac04314f9004e00380d900ee005403e80130986096410f401580221dd43a880150bc201dc3d68025005600c426181b50c361ecc15d80410e8626d453e80a30a920144215845d00e22cda020c0150ea20094018805f008200f401587970f0e130c03b86e70d8a04744b7845d0822032a020c0150ea20094018801100be052c003403180561e5c00a8751004a01dc00887750f52001418f87b305762aec6de871b0e861eac4bf80bd099231ec4b5402b804a00543a881a501aa00e2012c005003f00446d740158ea21ec400a878707ea00443ba800500f500461078153000a004452c818f025e198c20e80310675004600387b100221f7c03181148023004400387b1041e054c2e180050f66007c22d845508b201046e78025056a0b14444802f0e6226645c3402588b2116c6e785cf00520092008c063041e054c2e1801107de22740ea8c1f07a21cd401582ed0946312c1cb80f715e231fa015c153003e391c38482c514a500460a9820f0b86018c008845b08aa116405a806f1cf200ac2ed805b078e3baa02dc20f02a6170c0318007000a0f4c20f86250a8227c40e8805a8057116422d8455016a39e400280070f62002422287b3098a120c57c8ef907a61eac3a18411144e25fc0584011800e1ec4004820f02a6170c00287b3003e0044230845f1b9e023c15a82c5005e2e1c20886310055023e1078ecb0b9d004603180070f62083c0a985c3003e02d404782b510aa04642338cd10326024c008408f800e1ec400287a700121f7c10781530b8611143d9888908661b8c398828d08e200ac179841107a6020c58a818680c7001c3d880050f66054c00f820f04b213f403182b5011e064c44e801301f2346444487311332018c0a98259011e2274107801f09fa064c00980f90b861aa408c8b87014a04446e740f9846e2fe407c8952811f132426584c30021018e2708259000e1ec410781530b86007c2da81cd0476173c6e7845905da018c723808f17f1045623c87a68223170c174815a821309245d1409b8fde082404d4003929a050c08480031275034610789a71046118422f80d11ce234ac12040c980e6083c55883ed065234e45528241141e022c06480a7133904362dc846d0d85042e2fe828d16b5038e0d087210d2a1c7c569864d01c6111c0928ab50cbd041e104863281c31c7c44287270de20382082c2bf0c6d03f64b28bf507860d7417d864d0c66082456940e18a9e04ec18f8686819b017412f40ad821618d204fc0fd1175026e1d986ae8133111c0328116812f03840b240918546365202dc5c10d4a016a047c03901260fd412d806e80f7178408f865a80e3167c047404789de32dc2d9401b80f6011a00ac3b7002a1d4400287b302a601c200ac005076e17843d9801b07e6047c00a401b876e00240a9877500360632038c2930ee901462a488ef035d00c6107818f003e29640bd8cf519fe2ca4291818300610036006804c806711641738488804b1704038402180a62032004c009000a1ecc0198df0801300143d980330eea0aec01085e10c4a132c0288039021e0534004809719aa0094259405184b200842f080050c4a132c3d980330eea0aec2158c7900260244028809908ae118c72884cb18f2004c3ba80050f66006c50087410a4a))) (q (q (ReplayFast.packedGroup 6 0x743ee8001124a03c43c18411004a1034204834f069a38d40138dd3005e01d407d86470199009e00487210fba00040508782803b00243d88595003a17243908695054e24c40138129006100762e487211142111c45f801d0e3e221439386f10e46026415f812a8067374c455400380121f1c032865d10f218ec35d87cf1bc2000a013c5c90e3e221439386f118d21c843a28447117e228400e872b0c8a009c06d82bf0e8e04040304027888e01946348099004e0a8c34880bb1261007628b85e7033e11ca00cc0050032008445c87a680331eb400e8021021e006200ec009003a1ef43dc8bd500121ef40158034803b002400e83b700761f543b485c902520a845ca87211262145c28a8695006500ee004802b00422f5401ac4f70fbe11742b484ef09da32e40e7804680672c24018c0bf0182089a00ec0390f0e09243d3801d004300243d8401d8b961c84446869511422dbc00e85bb0b721134225803f004204341114029885e23fc0728a06804b02942918082803f0eac5d58209040e171c390809b0cda0cfa00ec5cd0e4203b42e3872111422dbc45f81610386193455a8bab04122e2c0e48c4680331f7c5ea40159ba600465218d550811002600280390f6600540048011023201bc00a8009002201243ba40118a42020c008842101090046050820f1a160a1414482c7030600bc011834d08462df2007c28d00fd002601c87ab001e113c03780090f5216e400a8531162606ac09082f30492172c390888d0d2a0efc20885fd051a2dc2007c7b30012005400780110492172c38f88850032343c2158daf002a002429884c7003a17045758489060e00cc02d8423080d007600a80090a6202c4263801100322c8c2e1845900860c34025801d062601442d881f913de01ec01140199646083c4d384590086373c00c88db1ba60b146a94019875e17cc03b401192ea02dc575843900f22292007c06f0012003c12485cb0e3e221421885cb0e421c7c44287270de21ea45f78c5301d21e5c3f3820701362542007c0151626048412485cb0e421a542a28044801300e43d985c70e3e221400884310022261c00887a70f5611242a4855d0abe002447f82b500820462004c00901e61e5c2e380090f0e0054390871f0d5e221436582030226181c56b8b3b056a01a401d8317047619b4081807d001d00463d5801907aa00443d48141057e0af431b824907063b642e44011803200243c382490b921c8438f86950d3e22140088775023201b44da40118856004200cc7ab0f2e1e9c22480090f0e006412481790fcd00663cb842f085a002407987a708921e1c2f080190492007c3f387210e3e080c103888d0d2a1bd44428605056a0af404786530cba196436a803501fa0bec02c8419112500663cb842f085a002407984490f0e157c5d986010cba19e4124801f0fce1c843958207111a1a5432280fd0172015c10c809e802b00e40188071002a002429385f710ea034c1d782ad0366023200ac01500e213643d980090bc209242e4871f110a1c9c37887870f5a1ea455d87a701fe111c44580650c060174082401580e200c43d980150a4e21d40a885f7097a02cc3ba81371a1500563d987ad00121e1c3d385c70e421c9c38f888d0d2a1c3c44280150c0a180c08c842b004a006401480c90ea100964428605057e03fc0128796802b15243d687a700121e1c038803d0b8e1c9c00c86b50b2e0cdc18b8a9f002a23ba00cc5c706021c843938a2b117e223434a86b5125a2e5c2dc85bb089a112c05f81091d0a0084029801880e300e447e8071022a1eca038c031075e00240fa406f80121e1a036c28f00d9018616d819b05b101762e587270de21dcc38f888510121c3c3908695111a0eac06280ff0fda197401a8bab15a6114c061862f01de2bec1af80e28093171c124828f11fe1c8438f86950d3e221403689b480531434287804900e216f4494402586020eac5358e810cb202a40614015829a0052004c039000a00a400480250a6210742fe89fb04921ecc0bc87750232042c05988fd0c0a0c2471c8a7d0d3603742158a62806b081c0834029801200942988029049210742fe828d1a160c2c1e9804f12ae03e4090845908b6027426380068053002401280290a8a0022014c4b90a62028c589897b08aa10742fe80dd036635a406380f7006a15a420483df15e612d2012c009006235aa004c0050011004e6e780290b9d00263d980390492004c004841d004a10ac53f87748023269c23089a701a2117c16282c71ce234a2004c7b30026107401284391ba6004400480388023107404a81890062044429083491a190026009841d004a10d400480d7079e0f4c1f08aff015e2df401885371a0a0042004c013083a0024556806101aa342c182805d00de02d2004c41d004a10ac12485cb0e3e221430382b51ba610d458a8d6d081a0f341f0820f134e01046a6800905de001a012c11d0812101c1f8811a8027004c05587b280271074009808118ba14842fe89fb019e0ab44f781a90366047c1e983cd1cd600941a780890116017423288190b4605bc6d740ab8072004c20e8117004a020412485cb0e421c7c45f888501560f4c1798aff1ada101c07a842b00d6069c6878607072e040c729865b0376329c23a40ab8492107408b83c900c214dc20e8775040a042a009c41d0102) (ReplayFast.packedGroup 5 0x44302811918e2013a008c249003200247248c710ee900063d980010017008400580130492172c38f872111421c8c3cb87f3167e29ac28889910f0d002e1db82490012172c39586450e4e1c3c39088a10f66004c00a8b3f157607bc551893301222dd2000c00104921ecc0058021049200242e487210e4e1c3c45087230ec21fcc00985110a262aec3c38aa3073e2642005c019156624241cb83f100e602d46b788d900160042000c159000200563d980130f2e1ea412485cb0e3e221401480ff01c1004e00487ac8003092400487b30b921c8438f88850002083c67882b51b7900060048001008a00c2008c00900362aa2007c005004d002601c8249000a00e40048049004200362a2800c800300043ba400980721ecc007865b0012012423485950f0e1ea401087750ec20a8454789310e421c9c38f872b0826105445086950de2221432287f318a6059c04387ab0e02004409381850f2e037c032801e8023009405080330025003e01c87b302b20024015800f0f521e1c01082a10b9624cc39987210e4e1c7c39587230826105445086f50de22214322812b18a6059c00880670f5610c4227860900aa048c1d086810702127c0c084e2802300843c389330b961c7c36587210d2a228420a841308220a84399804908d2165426c8025005a1c040508013030a0684008879701e61f9c077842b07ae081c3f74013841e028400a802f007e0b1c142400f8042003601b8774801300e43d98009076e01242348595001a172c39087270e3e1bc444287a900421e5c3b08c530226005c227855712a204fc04d400d8012196c3ba8049000f083c4d38d8b08b2010c0038092801300342e587210d2a228402484c7001e009c00082a1124a1fcc3c1841109ee032c05380a3012e373c206839300d601d407d80090099003e010800d0b961c7c39088a1009200043ba84c7041e31c444482b5124a1fcc20884f70196029c0518012801b00340104003806205641078663007a113c001400d809200ac01b8775041e198c007830b0612012c10784c7014e0e3c73881f9004605d4006404f8f52019c21887ab0c0a3694074805f0542018c056400f898e083c2e587211142289405380a30922048409a800e80971504052841f1ad9003e6e78cf507a6032c0278dd3001e255a024c0190071002600480e6808f00246f5404580120ce2020c0091c9d00fe0048a46807b00243e7402b801200aa01dc0090eb100d600487d4806300243e3402780121f7200ec0090f01005e45089250fe60d7c38f888517e2044c62987ed0d721afc28c8017082d00663d380050012006419d80190f5200242e487211142)) (q (ReplayFast.packedGroup 2 0x9242e5871f110a1c9c378872111421c8c00987f3167e14443c3875104aa26442dd806480070004124801900121ecc0088031006a00ec316888b0e421c9c38f8041057e0af437a86f1110a000c00340118022196c1248019000e1dd2008c2490032172c39586450e3e221439386f10e421a540ac87b3006e) (ReplayFast.packedGroup 1 0x390492000c00c85c90e3e221400780010a8a000400e8047032226d2001c0010492003400c4001800a00e43d9800b0002000c3d980210f52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314630 : (runProg 6 (evenMask 217) (s2314630,get4 s2314630 0) p2314630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h32 h44 h45 h48 h52 h58 h59 h61 h64 h90 h91 h100 h105 h112 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u36 := (R (R (R Z4105 u48 48) u100 100) u112 112)
  have u109 := (R (R (R Z4132 u45 45) u48 48) u112 112)
  have good : Claims4 f s2314630 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1215 u72 72) u96 96),(R u109 Z2306 109),Z3231⟩,⟨Z556,Z1471,Z2573,Z3498⟩,⟨Z792,(R u36 Z1707 36),Z2758,Z3817⟩,⟨Z1037,(R u7 Z1973 7),Z2846,Z4088⟩⟩,⟨⟨(R u70 Z279 70),(R (R u26 Z1292 26) u58 58),(R u109 Z2363 109),Z3301⟩,⟨Z612,(R u32 (R u26 Z1494 26) 32),Z2621,Z3593⟩,⟨Z845,Z1760,Z2781,Z3859⟩,⟨(R u6 Z1076 6),(R u36 Z2023 36),Z2887,Z4129⟩⟩,⟨⟨(R u65 Z396 65),(R (R u91 Z1374 91) u123 123),Z2427,Z3335⟩,⟨(R u6 Z653 6),Z1549,Z2680,Z3707⟩,⟨Z905,(R (R Z1876 u5 5) u45 45),Z2801,Z3882⟩,⟨(R u7 Z1120 7),(R (R Z2140 u44 44) u58 58),(R u121 Z2943 121),Z4153⟩⟩,⟨⟨Z460,Z1428,(R u121 Z2529 121),Z3388⟩,⟨(R u7 Z700 7),(R u1 Z1649 1),(R Z2722 u61 61),Z3763⟩,⟨Z986,(R u70 Z1935 70),Z2823,(R (R Z4040 u48 48) u112 112)⟩,⟨(R u71 Z1156 71),Z2203,Z3158,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 (R u26 Z1226 26) 57),(R (R u109 (R Z2325 u105 105) 109) u125 125),(R (R Z3236 u59 59) u64 64)⟩,⟨Z568,(R Z1479 u125 125),(R Z2588 u122 122),Z3517⟩,⟨(R u1 Z804 1),Z1727,Z2762,Z3826⟩,⟨Z1045,(R u71 Z1988 71),Z2853,Z4116⟩⟩,⟨⟨(R u71 Z311 71),(R u91 Z1350 91),(R Z2381 u112 112),(R (R Z3316 u96 96) u112 112)⟩,⟨(R u109 Z619 109),Z1516,Z2627,Z3615⟩,⟨(R u26 Z860 26),Z1786,Z2785,Z3863⟩,⟨(R u70 Z1091 70),(R (R (R Z2063 u72 72) u100 100) u112 112),Z2902,(R (R Z4141 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z408 65),(R u32 (R u26 Z1388 26) 32),(R u57 Z2493 57),Z3351⟩,⟨(R u70 Z668 70),(R u91 Z1573 91),Z2688,Z3713⟩,⟨(R u91 Z929 91),(R u109 Z1886 109),Z2806,Z4015⟩,⟨(R u7 Z1127 7),Z2158,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4157⟩⟩,⟨⟨Z474,Z1439,Z2541,Z3417⟩,⟨(R u7 Z706 7),(R u65 Z1676 65),Z2738,Z3780⟩,⟨Z998,(R u70 Z1944 70),Z2833,Z4044⟩,⟨(R u32 Z1174 32),(R (R Z2219 u105 105) u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u32 Z1174 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u121 (R u91 Z1257 91) 121),Z2329,(R (R Z3258 u123 123) u125 125)⟩,⟨Z576,(R u32 Z1485 32),(R Z2593 u122 122),Z3550⟩,⟨(R u65 Z824 65),(R (R Z1743 u66 66) u100 100),Z2767,Z3830⟩,⟨(R Z1055 u69 69),(R u71 Z1997 71),Z2857,Z4120⟩⟩,⟨⟨Z368,(R u91 Z1359 91),(R (R Z2404 u45 45) u48 48),Z3320⟩,⟨Z633,(R (R Z1530 u90 90) u96 96),(R Z2642 u123 123),Z3629⟩,⟨Z875,(R (R Z1796 u67 67) u100 100),Z2790,Z3873⟩,⟨(R u70 Z1099 70),(R u57 Z2078 57),Z2908,(R (R Z4145 u48 48) u112 112)⟩⟩,⟨⟨(R u26 Z424 26),(R u32 Z1392 32),(R u57 Z2502 57),Z3375⟩,⟨(R u70 Z677 70),(R u91 Z1579 91),(R Z2696 u100 100),Z3721⟩,⟨Z937,(R Z1901 u69 69),Z2813,(R (R Z4024 u48 48) u112 112)⟩,⟨(R u71 Z1142 71),(R (R Z2167 u105 105) u122 122),Z3095,Z4161⟩⟩,⟨⟨Z507,(R Z1453 u61 61),(R (R Z2562 u52 52) u58 58),Z3441⟩,⟨(R u71 Z723 71),(R Z1687 u105 105),(R Z2750 u125 125),Z3789⟩,⟨Z1004,(R u70 Z1950 70),Z2837,Z4079⟩,⟨(R Z1186 u8 8),Z2253,Z3199,(R Z1186 u8 8)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u26 Z1275 26),(R (R Z2353 u45 45) u48 48),(R (R Z3263 u123 123) u125 125)⟩,⟨Z580,Z1490,(R (R Z2616 u52 52) u59 59),Z3568⟩,⟨(R u65 Z834 65),(R u36 Z1748 36),Z2776,Z3839⟩,⟨(R u6 Z1067 6),(R u71 Z2003 71),(R (R Z2880 u52 52) u64 64),Z4125⟩⟩,⟨⟨(R u1 Z379 1),(R (R u91 Z1370 91) u123 123),(R u109 Z2421 109),Z3327⟩,⟨(R u6 Z644 6),(R u32 Z1537 32),Z2674,Z3663⟩,⟨(R (R Z895 u66 66) u90 90),(R (R (R u36 Z1823 36) u44 44) u52 52),Z2794,Z3877⟩,⟨Z1105,Z2122,(R u57 Z2926 57),Z4149⟩⟩,⟨⟨(R u26 Z440 26),(R u91 Z1410 91),(R u121 Z2522 121),Z3382⟩,⟨(R u7 Z691 7),(R (R u32 Z1610 32) u64 64),Z2700,Z3752⟩,⟨Z951,(R u6 Z1920 6),Z2818,Z4030⟩,⟨(R u71 Z1150 71),(R (R Z2193 u44 44) u59 59),(R (R Z3099 u122 122) u123 123),Z4165⟩⟩,⟨⟨(R u91 Z519 91),Z1460,(R (R Z2567 u52 52) u58 58),Z3469⟩,⟨(R u71 Z730 71),Z1699,Z2754,Z3810⟩,⟨(R Z1027 u5 5),(R u7 Z1965 7),Z2841,Z4084⟩,⟨Z1202,(R (R Z2271 u100 100) u112 112),(R (R Z3206 u122 122) u125 125),Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1216,(R u109 Z2311 109),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z557,(R Z1476 u125 125),Z2579,Z3500⟩,⟨(R u1 Z795 1),Z1710,Z2759,Z3818⟩,⟨Z1039,(R u7 Z1976 7),Z2847,Z4089⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u26 Z1293 26) u58 58),(R u109 Z2365 109),(R (R Z3313 u96 96) u112 112)⟩,⟨(R u109 Z613 109),(R u32 Z1497 32),Z2623,Z3596⟩,⟨(R u26 Z847 26),Z1763,Z2782,Z3860⟩,⟨(R u6 Z1077 6),(R (R Z2035 u8 8) u48 48),Z2890,Z4130⟩⟩,⟨⟨(R u65 Z399 65),Z1375,(R Z2433 u112 112),Z3337⟩,⟨(R u70 Z661 70),Z1550,Z2682,Z3708⟩,⟨(R (R Z919 u3 3) u27 27),Z1879,Z2802,Z3883⟩,⟨(R u7 Z1122 7),(R (R Z2141 u44 44) u58 58),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4154⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),Z1429,(R u121 Z2531 121),Z3390⟩,⟨(R u7 Z701 7),Z1661,(R Z2726 u61 61),Z3775⟩,⟨Z988,(R u70 Z1938 70),Z2824,Z4041⟩,⟨Z1158,Z2205,Z3178,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1234 57),(R (R u109 Z2326 109) u125 125),Z3245⟩,⟨Z569,(R Z1480 u125 125),(R Z2589 u122 122),Z3519⟩,⟨(R u1 Z806 1),Z1736,Z2764,Z3827⟩,⟨Z1048,(R u71 Z1991 71),Z2854,Z4117⟩⟩,⟨⟨(R u71 Z312 71),(R u91 Z1351 91),Z2382,Z3317⟩,⟨(R u109 Z622 109),Z1517,Z2630,Z3616⟩,⟨(R u26 Z863 26),Z1789,Z2786,Z3864⟩,⟨(R u70 Z1093 70),(R u57 Z2067 57),Z2903,(R (R Z4142 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z411 65),(R u26 Z1389 26),(R u57 Z2496 57),Z3352⟩,⟨(R u70 Z670 70),Z1575,Z2691,Z3716⟩,⟨Z931,(R u109 Z1889 109),Z2807,Z4018⟩,⟨(R u7 Z1129 7),Z2161,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4158⟩⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z1449,Z2548,Z3424⟩,⟨(R u71 Z714 71),(R u65 Z1679 65),Z2745,Z3784⟩,⟨Z1001,(R u70 Z1946 70),Z2834,Z4045⟩,⟨Z1176,(R (R Z2220 u105 105) u123 123),(R (R Z3182 u61 61) u64 64),Z1176⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u121 (R u91 Z1258 91) 121),Z2346,(R (R Z3259 u123 123) u125 125)⟩,⟨Z577,(R u26 Z1486 26),Z2594,Z3563⟩,⟨(R u65 Z826 65),(R Z1744 u66 66),Z2768,Z3833⟩,⟨(R Z1056 u69 69),(R u71 Z1999 71),Z2858,Z4121⟩⟩,⟨⟨(R u1 Z370 1),(R u91 Z1360 91),(R (R Z2406 u45 45) u48 48),Z3321⟩,⟨(R u6 Z635 6),(R (R Z1533 u90 90) u96 96),(R Z2644 u123 123),Z3654⟩,⟨Z878,(R (R Z1797 u67 67) u100 100),Z2791,Z3874⟩,⟨(R u70 Z1100 70),(R u57 Z2080 57),Z2909,(R (R Z4146 u48 48) u112 112)⟩⟩,⟨⟨(R u26 Z431 26),(R u32 Z1393 32),(R u57 Z2503 57),Z3376⟩,⟨(R u70 Z679 70),(R Z1584 u96 96),(R Z2697 u100 100),Z3743⟩,⟨(R u91 Z939 91),Z1905,Z2814,Z4025⟩,⟨(R u71 Z1144 71),(R (R Z2168 u105 105) u122 122),Z3096,Z4162⟩⟩,⟨⟨(R u91 Z510 91),(R Z1454 u61 61),(R (R Z2563 u52 52) u58 58),Z3443⟩,⟨(R u71 Z726 71),Z1693,(R Z2751 u125 125),Z3801⟩,⟨Z1013,(R u70 Z1951 70),Z2838,Z4080⟩,⟨Z1190,Z2259,Z3200,Z1190⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u26 Z1277 26),(R u109 Z2360 109),Z3291⟩,⟨Z583,Z1491,(R (R Z2618 u52 52) u59 59),Z3569⟩,⟨(R u65 Z835 65),(R u36 Z1749 36),Z2777,Z3840⟩,⟨(R u6 Z1071 6),(R u71 Z2004 71),(R (R Z2881 u52 52) u64 64),Z4126⟩⟩,⟨⟨(R u1 Z382 1),(R (R u91 Z1371 91) u123 123),(R u109 Z2422 109),Z3328⟩,⟨(R u6 Z648 6),(R u32 Z1538 32),Z2675,Z3670⟩,⟨(R (R Z896 u66 66) u90 90),(R (R (R u36 Z1825 36) u44 44) u52 52),Z2796,Z3879⟩,⟨Z1110,Z2124,(R u57 Z2927 57),Z4150⟩⟩,⟨⟨(R Z443 u2 2),(R u91 Z1411 91),(R u121 Z2523 121),Z3384⟩,⟨(R u7 Z694 7),(R (R u32 Z1612 32) u64 64),Z2704,Z3754⟩,⟨Z978,(R u6 Z1921 6),Z2819,Z4034⟩,⟨(R u71 Z1152 71),(R (R Z2194 u44 44) u59 59),(R (R Z3100 u122 122) u123 123),Z4166⟩⟩,⟨⟨(R Z522 u67 67),Z1462,Z2568,Z3472⟩,⟨(R u71 Z732 71),Z1701,Z2755,Z3811⟩,⟨Z1032,(R u7 Z1967 7),Z2843,Z4085⟩,⟨(R (R Z1210 u72 72) u96 96),(R (R Z2274 u100 100) u112 112),(R (R Z3207 u122 122) u125 125),(R (R Z1210 u72 72) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 (R u26 Z1223 26) 57),(R u109 Z2317 109),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z562,(R Z1477 u125 125),Z2580,Z3501⟩,⟨(R u1 Z798 1),Z1724,Z2760,Z3821⟩,⟨Z1041,(R u7 Z1977 7),Z2849,Z4113⟩⟩,⟨⟨(R u7 Z295 7),(R (R u26 Z1294 26) u58 58),Z2372,(R (R Z3314 u96 96) u112 112)⟩,⟨(R u109 Z616 109),(R u26 Z1499 26),Z2624,Z3613⟩,⟨(R u26 Z854 26),Z1783,Z2783,Z3861⟩,⟨(R u70 Z1086 70),(R (R (R Z2059 u72 72) u100 100) u112 112),Z2894,Z4131⟩⟩,⟨⟨(R u65 Z402 65),(R u32 (R u26 Z1386 26) 32),Z2488,Z3339⟩,⟨(R u70 Z664 70),(R u91 Z1571 91),Z2684,Z3710⟩,⟨Z925,(R u109 Z1880 109),Z2803,Z3884⟩,⟨(R u7 Z1124 7),(R (R Z2143 u44 44) u58 58),Z3052,Z4155⟩⟩,⟨⟨(R (R Z472 u66 66) u90 90),Z1430,(R u121 Z2532 121),Z3412⟩,⟨(R u7 Z703 7),(R u65 Z1670 65),Z2729,Z3776⟩,⟨Z992,(R u70 Z1940 70),Z2829,Z4042⟩,⟨Z1163,Z2214,(R (R (R Z3179 u58 58) u61 61) u64 64),Z1163⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z1235 57),(R (R u109 (R Z2327 u105 105) 109) u125 125),Z3246⟩,⟨Z574,Z1481,(R Z2591 u122 122),Z3521⟩,⟨(R u1 Z811 1),(R (R Z1741 u66 66) u100 100),Z2765,Z3828⟩,⟨(R Z1051 u69 69),(R u71 Z1993 71),Z2855,Z4118⟩⟩,⟨⟨(R u71 Z313 71),(R u91 Z1354 91),Z2399,Z3318⟩,⟨(R u109 Z625 109),(R (R Z1528 u90 90) u96 96),Z2639,Z3619⟩,⟨(R Z868 u2 2),(R (R Z1794 u67 67) u100 100),Z2787,Z3866⟩,⟨(R u70 Z1095 70),(R u57 Z2072 57),Z2906,(R (R Z4143 u48 48) u112 112)⟩⟩,⟨⟨(R Z417 u105 105),(R u26 Z1390 26),(R u57 Z2497 57),Z3372⟩,⟨(R u70 Z674 70),Z1576,(R Z2694 u100 100),Z3718⟩,⟨(R u91 Z933 91),(R u109 Z1892 109),Z2808,Z4021⟩,⟨(R u7 Z1130 7),(R (R Z2164 u105 105) u122 122),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4159⟩⟩,⟨⟨(R u91 Z503 91),(R Z1450 u61 61),Z2551,Z3427⟩,⟨(R u71 Z720 71),(R u65 Z1682 65),(R Z2747 u125 125),Z3786⟩,⟨Z1002,(R u70 Z1947 70),Z2835,Z4046⟩,⟨(R u32 Z1178 32),(R (R Z2222 u105 105) u123 123),(R (R Z3184 u58 58) u64 64),(R u32 Z1178 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u121 Z1260 121),Z2348,(R (R Z3260 u123 123) u125 125)⟩,⟨Z578,(R u26 Z1487 26),Z2606,Z3564⟩,⟨(R u65 Z830 65),(R (R Z1745 u66 66) u100 100),Z2770,Z3835⟩,⟨Z1057,(R u71 Z2000 71),Z2859,Z4122⟩⟩,⟨⟨(R u1 Z373 1),(R u91 Z1362 91),(R u109 Z2419 109),Z3322⟩,⟨(R u6 Z638 6),Z1534,(R Z2645 u123 123),Z3656⟩,⟨Z884,(R u36 Z1800 36),Z2792,Z3875⟩,⟨(R u70 Z1102 70),(R Z2086 u45 45),Z2910,Z4147⟩⟩,⟨⟨(R u26 Z433 26),(R u32 Z1394 32),(R u121 Z2516 121),Z3378⟩,⟨Z686,(R u32 Z1589 32),(R Z2698 u100 100),Z3746⟩,⟨(R u91 Z942 91),(R u6 Z1915 6),Z2815,Z4027⟩,⟨(R u71 Z1146 71),Z2170,Z3097,Z4163⟩⟩,⟨⟨(R u91 Z512 91),Z1457,(R (R Z2565 u52 52) u58 58),Z3445⟩,⟨(R u71 Z727 71),(R u36 Z1695 36),(R Z2752 u125 125),Z3803⟩,⟨Z1019,Z1952,Z2839,(R (R Z4082 u48 48) u112 112)⟩,⟨Z1193,Z2265,Z3204,Z1193⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u26 Z1286 26),(R u109 Z2361 109),Z3292⟩,⟨(R (R Z602 u5 5) u45 45),(R u32 (R u26 Z1492 26) 32),(R (R Z2619 u52 52) u59 59),Z3589⟩,⟨(R u65 Z837 65),(R u36 Z1752 36),Z2778,Z3854⟩,⟨(R u6 Z1073 6),Z2005,(R Z2883 u64 64),Z4127⟩⟩,⟨⟨(R u1 Z383 1),(R (R u91 Z1372 91) u123 123),(R u109 Z2424 109),Z3331⟩,⟨(R u6 Z650 6),(R u32 Z1543 32),Z2677,Z3690⟩,⟨Z898,Z1852,Z2797,Z3880⟩,⟨(R u7 Z1116 7),Z2126,(R u57 Z2928 57),Z4151⟩⟩,⟨⟨Z451,Z1421,(R u121 Z2525 121),Z3385⟩,⟨(R u7 Z695 7),(R (R u32 Z1613 32) u64 64),Z2707,Z3756⟩,⟨Z981,(R u6 Z1923 6),Z2820,Z4037⟩,⟨(R u71 Z1153 71),(R (R Z2195 u44 44) u59 59),(R (R Z3101 u122 122) u123 123),Z4167⟩⟩,⟨⟨Z527,Z1466,Z2570,Z3491⟩,⟨(R (R Z761 u8 8) u48 48),(R u36 Z1704 36),Z2756,Z3813⟩,⟨Z1034,(R u7 Z1968 7),Z2844,Z4086⟩,⟨(R (R Z1213 u72 72) u96 96),(R (R Z2275 u100 100) u112 112),(R (R Z3209 u122 122) u125 125),(R (R Z1213 u72 72) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 (R u26 Z1225 26) 57),(R (R u109 (R Z2323 u105 105) 109) u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z563,(R Z1478 u125 125),Z2583,Z3505⟩,⟨(R u1 Z802 1),Z1725,Z2761,Z3823⟩,⟨Z1043,(R u7 Z1978 7),Z2850,(R (R Z4115 u48 48) u112 112)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u26 Z1295 26) u58 58),Z2374,(R (R Z3315 u96 96) u112 112)⟩,⟨Z618,(R u26 Z1500 26),Z2626,Z3614⟩,⟨(R u26 Z856 26),Z1784,Z2784,Z3862⟩,⟨(R u70 Z1089 70),(R (R (R Z2062 u72 72) u100 100) u112 112),Z2896,(R (R Z4140 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z405 65),(R u32 (R u26 Z1387 26) 32),(R u57 Z2490 57),Z3341⟩,⟨(R u70 Z667 70),(R u91 Z1572 91),Z2686,Z3712⟩,⟨(R u91 Z926 91),(R u109 Z1883 109),Z2805,Z3886⟩,⟨(R u7 Z1126 7),Z2154,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4156⟩⟩,⟨⟨(R (R Z473 u66 66) u90 90),Z1433,Z2537,Z3415⟩,⟨(R u7 Z704 7),(R u65 Z1673 65),Z2732,Z3778⟩,⟨Z995,(R u70 Z1941 70),Z2830,Z4043⟩,⟨(R u32 Z1172 32),(R (R Z2217 u105 105) u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u32 Z1172 32)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u121 (R u91 Z1255 91) 121),(R (R u109 (R Z2328 u105 105) 109) u125 125),Z3247⟩,⟨Z575,(R u32 (R u26 Z1482 26) 32),(R Z2592 u122 122),Z3524⟩,⟨(R u65 Z821 65),(R (R Z1742 u66 66) u100 100),Z2766,Z3829⟩,⟨(R Z1053 u69 69),(R u71 Z1994 71),Z2856,Z4119⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u91 Z1356 91),Z2401,Z3319⟩,⟨(R Z627 u69 69),(R (R Z1529 u90 90) u96 96),(R Z2641 u123 123),Z3620⟩,⟨Z872,(R (R Z1795 u67 67) u100 100),Z2788,Z3868⟩,⟨(R u70 Z1097 70),(R u57 Z2074 57),Z2907,(R (R Z4144 u48 48) u112 112)⟩⟩,⟨⟨Z421,(R u26 Z1391 26),(R u57 Z2499 57),Z3373⟩,⟨(R u70 Z676 70),(R u91 Z1578 91),Z2695,Z3719⟩,⟨(R u91 Z935 91),(R u109 Z1895 109),Z2811,Z4022⟩,⟨(R u71 Z1139 71),(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4160⟩⟩,⟨⟨(R u91 Z506 91),(R Z1451 u61 61),Z2560,Z3434⟩,⟨(R u71 Z721 71),(R u65 Z1685 65),(R Z2748 u125 125),Z3787⟩,⟨Z1003,(R u70 Z1949 70),Z2836,Z4047⟩,⟨(R u32 Z1181 32),Z2252,Z3198,(R u32 Z1181 32)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z1261 121),(R (R Z2351 u45 45) u48 48),(R Z3261 u125 125)⟩,⟨Z579,(R u26 Z1488 26),(R (R Z2615 u52 52) u59 59),Z3566⟩,⟨(R u65 Z832 65),Z1746,Z2771,Z3837⟩,⟨(R u6 Z1063 6),(R u71 Z2002 71),Z2862,(R (R Z4124 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z377 1),(R u91 Z1365 91),(R u109 Z2420 109),Z3324⟩,⟨(R u6 Z642 6),(R u32 Z1536 32),(R Z2646 u123 123),Z3661⟩,⟨(R (R Z892 u66 66) u90 90),(R (R (R u36 Z1820 36) u44 44) u52 52),Z2793,Z3876⟩,⟨(R u70 Z1103 70),Z2117,Z2911,Z4148⟩⟩,⟨⟨(R u26 Z437 26),(R u91 Z1409 91),(R u121 Z2519 121),Z3380⟩,⟨(R u7 Z688 7),(R (R u32 Z1609 32) u64 64),(R Z2699 u100 100),Z3749⟩,⟨(R Z947 u67 67),(R u6 Z1918 6),Z2817,Z4028⟩,⟨(R u71 Z1148 71),(R (R Z2191 u44 44) u59 59),Z3098,Z4164⟩⟩,⟨⟨(R u91 Z516 91),Z1459,(R Z2566 u58 58),Z3446⟩,⟨(R u71 Z729 71),(R u36 Z1696 36),Z2753,Z3806⟩,⟨Z1022,Z1958,Z2840,Z4083⟩,⟨Z1196,(R (R Z2270 u100 100) u112 112),(R (R Z3205 u122 122) u125 125),Z1196⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R u26 Z1291 26) u58 58),(R u109 Z2362 109),Z3295⟩,⟨(R u109 Z610 109),(R u32 (R u26 Z1493 26) 32),(R Z2620 u59 59),Z3591⟩,⟨Z840,(R u36 Z1754 36),Z2780,Z3858⟩,⟨(R u6 Z1074 6),(R u36 Z2017 36),(R (R Z2884 u52 52) u64 64),Z4128⟩⟩,⟨⟨(R u1 Z386 1),(R (R u91 Z1373 91) u123 123),Z2425,Z3333⟩,⟨(R u6 Z651 6),(R u32 Z1544 32),Z2678,Z3706⟩,⟨Z902,(R (R Z1874 u5 5) u45 45),Z2800,Z3881⟩,⟨(R u7 Z1118 7),(R (R Z2138 u44 44) u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4152⟩⟩,⟨⟨Z454,(R (R Z1427 u90 90) u96 96),(R u121 Z2528 121),Z3386⟩,⟨(R u7 Z697 7),(R u1 Z1647 1),(R Z2721 u61 61),Z3757⟩,⟨Z984,(R u6 Z1925 6),Z2821,Z4038⟩,⟨(R u71 Z1155 71),Z2201,(R (R Z3102 u122 122) u123 123),(R u71 Z1155 71)⟩⟩,⟨⟨(R Z551 u44 44),Z1468,Z2571,Z3495⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u36 Z1705 36),Z2757,Z3816⟩,⟨Z1035,(R u7 Z1971 7),Z2845,Z4087⟩,⟨(R (R Z1214 u72 72) u96 96),(R u109 Z2304 109),Z3211,(R (R Z1214 u72 72) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314630 ok2314630)
