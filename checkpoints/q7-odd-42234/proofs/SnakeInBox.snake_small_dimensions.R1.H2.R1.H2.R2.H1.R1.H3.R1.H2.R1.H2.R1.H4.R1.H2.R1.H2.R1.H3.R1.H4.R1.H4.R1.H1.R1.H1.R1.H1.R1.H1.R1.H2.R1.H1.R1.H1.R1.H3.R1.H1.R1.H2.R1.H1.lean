import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2314785 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131407546245323) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 15033171973) (lf 2885984291) (lf 2885984291)) (lf 68723839311931) (lf 121510599237829)) (node (node (lf 1695889) (lf 1080995317913796782) (lf 1695889) (lf 1695889)) (node (lf 32438747504683) (lf 14362484822) (lf 32438747504683) (lf 32438747504683)) (lf 106115691389105) (lf 120410684874907)) (node (node (lf 47832446984211) (lf 141304224653501) (lf 47832446984211) (lf 47832446984211)) (node (lf 8781505959783715651750) (lf 126456051843126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023044291) (lf 123710025195727)) (node (node (lf 1946378261) (lf 3309861) (lf 1946378261) (lf 1946378261)) (node (lf 100617327796375) (lf 138553901154406) (lf 100617327796375) (lf 100617327796375)) (lf 5436465227) (lf 6644342821))) (node (node (node (lf 172037) (lf 68727060930667) (lf 172037) (lf 172037)) (node (lf 29139809902627) (lf 10201653272) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472891) (lf 423386199232135190)) (node (node (lf 1712273) (lf 141303419363561) (lf 1712273) (lf 1712273)) (node (lf 129204361715875) (lf 10200973336) (lf 129204361715875) (lf 129204361715875)) (lf 9445602263833815416992) (lf 68725718605853)) (node (node (lf 7896026202252887867526) (lf 141303956250849) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132504104607919) (lf 12885491776) (lf 132504104607919) (lf 132504104607919)) (lf 468418346611163144) (lf 53332622934096)) (node (node (lf 12684861589) (lf 3350935) (lf 12684861589) (lf 12684861589)) (lf 66524279136297) (lf 1712209) (lf 495452590436827174))) (node (node (node (lf 1122313) (lf 132507057873101) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 14362402902) (lf 56628003282983) (lf 56628003282983)) (lf 4362592303) (lf 136903762043093)) (node (node (lf 14161207443) (lf 9445818463007429755056) (lf 14161207443) (lf 14161207443)) (node (lf 7315365933) (lf 12482723880) (lf 7315365933) (lf 7315365933)) (lf 15235342531) (lf 121510733455517)) (node (node (lf 119307280507029) (lf 3178761) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550856883) (lf 16107044936) (lf 12550856883) (lf 12550856883)) (lf 129207314784459) (lf 141302345474265)) (node (node (lf 12819095707) (lf 3318163) (lf 12819095707) (lf 12819095707)) (lf 136902151184537) (lf 1080987069898653840) (lf 7047274569))) (node (node (node (lf 1417349) (lf 62129856897071) (lf 1417349) (lf 1417349)) (node (lf 31339370061863) (lf 10201735192) (lf 31339370061863) (lf 31339370061863)) (lf 864796144299262110) (lf 51133398212635)) (node (node (lf 86321931657363) (lf 141303956185273) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 14227767348) (lf 3154468903) (lf 3154468903)) (lf 116561454579844) (lf 1826911)) (node (node (lf 50031738707987) (lf 3195157) (lf 50031738707987) (lf 50031738707987)) (node (lf 252230719546621972) (lf 136353804124246) (lf 252230719546621972) (lf 252230719546621972)) (lf 6241755205) (lf 811043)) (node (node (lf 88521357631641) (lf 425989) (lf 88521357631641) (lf 88521357631641)) (lf 103916399648939) (lf 14430134467) (lf 62129453998121)))) (node (node (node (node (lf 1204357) (lf 130307900137643) (lf 1204357) (lf 1204357)) (node (lf 6644129827) (lf 15704342533) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 990910679573217476)) (node (node (lf 1433759) (lf 1974385) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 15033573472) (lf 58827831894059) (lf 58827831894059)) (lf 106115557171377) (lf 999920078253801626)) (node (node (lf 84023517546408279781031942) (lf 140754468831420) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737416622121) (lf 138550679928886) (lf 35737416622121) (lf 35737416622121)) (lf 1035945575395639430) (lf 122610245099727)) (node (node (lf 4093911069) (lf 3162411) (lf 4093911069) (lf 4093911069)) (node (lf 828762948696850582) (lf 136355548954736) (lf 828762948696850582) (lf 828762948696850582)) (lf 4058707078566841499718) (lf 59380608024644))) (node (node (node (lf 1220741) (lf 7315742765) (lf 1220741) (lf 1220741)) (node (lf 3020234789) (lf 1105972) (lf 3020234789) (lf 3020234789)) (lf 139101174472861) (lf 122610110881943)) (node (node (lf 3422724115) (lf 132507057856721) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 10201137176) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570601027) (lf 68725987057741)) (node (node (lf 18143619768341) (lf 1157563659344281824) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080969475564880016) (lf 123158187999296) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 58829979623499) (lf 53332488618016)) (node (node (lf 1302559) (lf 3211591) (lf 1302559) (lf 1302559)) (lf 66524816023605) (lf 53331750395977) (lf 131407277777063))) (node (node (node (lf 79791760605864921497911300) (lf 139104396091597) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 15033491552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228341791) (lf 136903762043033)) (node (node (lf 1220629) (lf 6577340466) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 14362001448) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 139103322218709)) (node (node (lf 101715631349909) (lf 3178765) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550824083) (lf 119860995244116) (lf 12550824083) (lf 12550824083)) (lf 129207314768067) (lf 141302345441489)) (node (node (lf 14966841503) (lf 3187075) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 5704933443) (lf 62129454243881))) (node (node (node (lf 1679533) (lf 7449960527) (lf 1679533) (lf 1679533)) (node (lf 26940786647049) (lf 1187892) (lf 26940786647049) (lf 26940786647049)) (lf 35738222010401) (lf 423388948615217178)) (node (node (lf 702645114753925252) (lf 140754200363192) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7449600047) (lf 15435874356) (lf 7449600047) (lf 7449600047)) (lf 43435608825923) (lf 53332690034719)) (node (node (lf 120407194837147) (lf 3162391) (lf 120407194837147) (lf 120407194837147)) (node (lf 279253966913945638) (lf 128657491050586) (lf 279253966913945638) (lf 279253966913945638)) (lf 14027432139) (lf 7181459523)) (node (node (lf 123708011454623) (lf 12482723845) (lf 123708011454623) (lf 123708011454623)) (lf 105015911276699) (lf 8043744303020015894674) (lf 16644907238)))) (node (node (node (node (lf 1335431) (lf 129207851638955) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 16643981317) (lf 12013838499) (lf 12013838499)) (lf 68723839311925) (lf 990910679573102740)) (node (node (lf 1187857) (lf 4169459615997977296944) (lf 1187857) (lf 1187857)) (node (lf 10994736881380318609451) (lf 15704662122) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197728417) (lf 53332555817045)) (node (node (lf 118208171548823) (lf 1153060608667254972) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695672361) (lf 117660227125306) (lf 62125695672361) (lf 62125695672361)) (lf 57729796874311) (lf 1008928926708908190)) (node (node (lf 6241624093) (lf 3309867) (lf 6241624093) (lf 6241624093)) (lf 35737953558581) (lf 16040730831) (lf 59380607778852))) (node (node (node (lf 73735) (lf 7584194637) (lf 73735) (lf 73735)) (node (lf 11074289796) (lf 12483354682) (lf 11074289796) (lf 11074289796)) (lf 1135011022429847708) (lf 118211661586583)) (node (node (lf 3422773267) (lf 141303419314385) (lf 3422773267) (lf 3422773267)) (node (lf 3288703019) (lf 123155503644696) (lf 3288703019) (lf 3288703019)) (lf 6644392003) (lf 105180088500219139439820828)) (node (node (lf 2066179465188917542920) (lf 3162371) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 3959857203) (lf 136352327729216) (lf 3959857203) (lf 3959857203)) (lf 12175256455500821782594) (lf 123710025212065)) (node (node (lf 4228112411) (lf 3260747) (lf 4228112411) (lf 4228112411)) (lf 35737953443865) (lf 101553901283135817486237712) (lf 1071984270166999238))) (node (node (node (lf 630801) (lf 1080994218401956012) (lf 630801) (lf 630801)) (node (lf 127005875298467) (lf 15704580202) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405487) (lf 136904298930329)) (node (node (lf 46732801122323) (lf 15168323762) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992677) (lf 15704342568) (lf 12684992677) (lf 12684992677)) (lf 5704818755) (lf 139103053717709)) (node (node (lf 7969822190145161576596) (lf 3293453) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661834773) (lf 131955623329876) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173263995074) (lf 9445746397716005191840)) (node (node (lf 53328528793625) (lf 1106053) (lf 53328528793625) (lf 53328528793625)) (lf 32439015923739) (lf 5839151123) (lf 8121098345))) (node (node (node (lf 647185) (lf 132507192090855) (lf 647185) (lf 647185)) (node (lf 57727112224777) (lf 12483436602) (lf 57727112224777) (lf 57727112224777)) (lf 292768064666533920) (lf 122610379350219)) (node (node (lf 954848893111279748) (lf 2072701) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12819243183) (lf 16912449588) (lf 12819243183) (lf 12819243183)) (lf 56630151028807) (lf 6510338127)) (node (node (lf 120407194820755) (lf 3162395) (lf 120407194820755) (lf 120407194820755)) (node (lf 279253416822489110) (lf 126458870415456) (lf 279253416822489110) (lf 279253416822489110)) (lf 14027432133) (lf 15504007331)) (node (node (lf 123708011454617) (lf 589829) (lf 123708011454617) (lf 123708011454617)) (lf 855787295844221082) (lf 46734814781461) (lf 61030211084331)))) (node (node (node (node (lf 1597603) (lf 1062978719843958954) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 1187847) (lf 12013887651) (lf 12013887651)) (lf 68723570810909) (lf 51682885648454)) (node (node (lf 663569) (lf 132507192107241) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 16644186232) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545776) (lf 51133398294605)) (node (node (lf 118209782145171) (lf 141304224751809) (lf 118209782145171) (lf 118209782145171)) (node (lf 91882494582086001678942224) (lf 128655343566906) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 468418346611163204) (lf 53332690051153)) (node (node (lf 14832345243) (lf 3309873) (lf 14832345243) (lf 14832345243)) (lf 35737953558569) (lf 14966972615) (lf 495453140528414758))) (node (node (node (lf 1122439) (lf 8389501005) (lf 1122439) (lf 1122439)) (node (lf 25841275035683) (lf 1105992) (lf 25841275035683) (lf 25841275035683)) (lf 4362592315) (lf 972895731106496662)) (node (node (lf 12013707411) (lf 9445818464107210014896) (lf 12013707411) (lf 12013707411)) (node (lf 4094042157) (lf 136349643374616) (lf 4094042157) (lf 4094042157)) (lf 14161584323) (lf 139103322218715)) (node (node (lf 252219172996694024) (lf 3227907) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 3691405347) (lf 14630469704) (lf 3691405347) (lf 3691405347)) (lf 120410416455883) (lf 141302345490641)) (node (node (lf 10805829783) (lf 3342673) (lf 10805829783) (lf 10805829783)) (lf 94300641436780481776779288) (lf 132506252353741) (lf 1071983720075411622))) (node (node (node (lf 1286289) (lf 62129856929895) (lf 1286289) (lf 1286289)) (node (lf 1035927981061849222) (lf 16644104312) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 105015911309487) (lf 1117015867454570648)) (node (node (lf 46732801187861) (lf 991288) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 12214255668) (lf 1433647) (lf 1433647)) (lf 5704884293) (lf 9298167940976811344028)) (node (node (lf 1269787) (lf 3244303) (lf 1269787) (lf 1269787)) (node (lf 31339638464533) (lf 123159664394326) (lf 31339638464533) (lf 31339638464533)) (lf 7315497035) (lf 1859683)) (node (node (lf 53330676293661) (lf 10200743941) (lf 53330676293661) (lf 53330676293661)) (lf 279255615845777434) (lf 14698586323) (lf 8121032745))) (node (node (node (lf 647215) (lf 132507192058031) (lf 647215) (lf 647215)) (node (lf 3837174991453258285064) (lf 1187912) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691421881) (lf 121510733373595)) (node (node (lf 30238650343447) (lf 8389361724) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452267) (lf 116560447045686) (lf 16040452267) (lf 16040452267)) (lf 98531217785703672605851654) (lf 6376087583)) (node (node (lf 981871590655615122) (lf 3178785) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015777091735) (lf 138553498501216) (lf 105015777091735) (lf 105015777091735)) (lf 15906480325) (lf 7047241797)) (node (node (lf 8265006124671624741008) (lf 14362001413) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1548349) (lf 46734747664404) (lf 495455339820105770))))) (node (node (node (node (node (lf 286727) (lf 131407546245291) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 15033475168) (lf 2886000675) (lf 2886000675)) (lf 33539064504365) (lf 121510599237781)) (node (node (lf 1302663) (lf 1080995317913600174) (lf 1302663) (lf 1302663)) (node (lf 32438613270563) (lf 14630469649) (lf 32438613270563) (lf 32438613270563)) (lf 106115691389089) (lf 999920078253867210)) (node (node (lf 47832447049751) (lf 141304224522429) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 128655075131446) (lf 1450033) (lf 1450033)) (lf 127008023109831) (lf 123710025195679)) (node (node (lf 4093878299) (lf 3162407) (lf 4093878299) (lf 4093878299)) (node (lf 105015642742935) (lf 131957099724906) (lf 105015642742935) (lf 105015642742935)) (lf 5436465223) (lf 7315726405))) (node (node (node (lf 303109) (lf 62129722712141) (lf 303109) (lf 303109)) (node (lf 2751766563) (lf 327687) (lf 2751766563) (lf 2751766563)) (lf 139100906021037) (lf 119311441748167)) (node (node (lf 1204243) (lf 132507192074449) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 100065759117336) (lf 129205167055019) (lf 129205167055019)) (lf 1597507) (lf 53332555767885)) (node (node (lf 7896026205551489900678) (lf 141303956250817) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132504104607917) (lf 116561118134336) (lf 132504104607917) (lf 132504104607917)) (lf 468418346611146760) (lf 53332622934048)) (node (node (lf 14832345237) (lf 3178821) (lf 14832345237) (lf 14832345237)) (lf 66524279136281) (lf 53331750412361) (lf 128108608643271))) (node (node (node (lf 40134926082057) (lf 132507057873069) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540153895) (lf 14630469639) (lf 56628540153895) (lf 56628540153895)) (lf 4362592287) (lf 119311441764505)) (node (node (lf 12013756563) (lf 811091) (lf 12013756563) (lf 12013756563)) (node (lf 3984766962290204688420) (lf 12885426216) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 14161633475) (lf 139103053766861)) (node (node (lf 101715631349911) (lf 3211529) (lf 101715631349911) (lf 101715631349911)) (node (lf 12282388643) (lf 16643981384) (lf 12282388643) (lf 12282388643)) (lf 120410416439491) (lf 123709890961569)) (node (node (lf 14966579355) (lf 3342701) (lf 14966579355) (lf 14966579355)) (lf 105565532897432) (lf 1728595) (lf 7047274537))) (node (node (node (lf 1679493) (lf 7584211023) (lf 1679493) (lf 1679493)) (node (lf 26940786663433) (lf 327697) (lf 26940786663433) (lf 26940786663433)) (lf 864796144030826654) (lf 50033349713947)) (node (node (lf 117108257235091) (lf 141303956054201) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 14362001460) (lf 4228243499) (lf 4228243499)) (lf 954875284410613892) (lf 53332690034775)) (node (node (lf 10404224882845128286226) (lf 3227925) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 270245118056103956) (lf 138552827412566) (lf 270245118056103956) (lf 270245118056103956)) (lf 7315497029) (lf 7181492323)) (node (node (lf 106113677910173) (lf 1089588) (lf 106113677910173) (lf 106113677910173)) (lf 103916399648923) (lf 14430134419) (lf 66527500509225)))) (node (node (node (node (lf 1335429) (lf 131407411962059) (lf 1335429) (lf 1335429)) (node (lf 3615787041520735256611) (lf 15704563818) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570860061) (lf 990910679573217428)) (node (node (lf 1695903) (lf 62129856946225) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 15435874321) (lf 58827831861283) (lf 58827831861283)) (lf 106115557171361) (lf 990912328639266970)) (node (node (lf 100615582834835) (lf 140754468700348) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695688745) (lf 105565599039546) (lf 62125695688745) (lf 62125695688745)) (lf 1035945575865442438) (lf 122610245099679)) (node (node (lf 6241394717) (lf 3195179) (lf 6241394717) (lf 6241394717)) (node (lf 855785096552431766) (lf 138554572243056) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448523) (lf 59380608024612))) (node (node (node (lf 1351813) (lf 68726792478797) (lf 1351813) (lf 1351813)) (node (lf 3557105701) (lf 12214255623) (lf 3557105701) (lf 3557105701)) (lf 864795044787617948) (lf 119311441649815)) (node (node (lf 5570207763) (lf 132507057856689) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 116558433779736) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644342851) (lf 68725987057693)) (node (node (lf 13745439023113) (lf 1157563659344150720) (lf 13745439023113) (lf 13745439023113)) (node (lf 1080969475564863632) (lf 126456722931776) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 58829174300739) (lf 123710025212121)) (node (node (lf 2214846491) (lf 3342663) (lf 2214846491) (lf 2214846491)) (lf 31339638497305) (lf 62127843418185) (lf 128108608413863))) (node (node (node (lf 79174032212100) (lf 139104396091565) (lf 79174032212100) (lf 79174032212100)) (node (lf 88859811084653856798556166) (lf 15435874311) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228309039) (lf 136904298930389)) (node (node (lf 29138736029715) (lf 1859795) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 14630469672) (lf 15906218155) (lf 15906218155)) (lf 46734143692867) (lf 123709890928797)) (node (node (lf 119309428007061) (lf 3195149) (lf 119309428007061) (lf 119309428007061)) (node (lf 837769598262853778) (lf 123159530176596) (lf 837769598262853778) (lf 837769598262853778)) (lf 981897982156300482) (lf 123709622460577)) (node (node (lf 8191210140627843104918) (lf 3219847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399003) (lf 5704933395) (lf 66527500755017))) (node (node (node (lf 918828892453732484) (lf 7449960495) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727649128485) (lf 12214255633) (lf 57727649128485) (lf 57727649128485)) (lf 35738221944865) (lf 414381199000682522)) (node (node (lf 7822122132367603810436) (lf 140754200232120) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4058562945784431853606) (lf 15704342580) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 47833655337027) (lf 53332690001999)) (node (node (lf 102814874558611) (lf 3211543) (lf 102814874558611) (lf 102814874558611)) (node (lf 279253966913945622) (lf 131956025983066) (lf 279253966913945622) (lf 279253966913945622)) (lf 13758980293) (lf 7181459491)) (node (node (lf 106113677893785) (lf 12483338298) (lf 106113677893785) (lf 106113677893785)) (lf 105015911211163) (lf 1744981) (lf 16644964585)))) (node (node (node (node (lf 1597575) (lf 1071986469458690250) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 16644087928) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 1761367)) (node (node (lf 139273) (lf 508967238280806448) (lf 139273) (lf 139273)) (node (lf 96218878664867) (lf 16107044881) (lf 96218878664867) (lf 96218878664867)) (lf 106115288670369) (lf 53332555817037)) (node (node (lf 118209782161559) (lf 7449862207) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446957) (lf 119859250413626) (lf 62126769446957) (lf 62126769446957)) (lf 57729796874309) (lf 1008928926440472734)) (node (node (lf 10805813403) (lf 3211569) (lf 10805813403) (lf 10805813403)) (lf 31339772813353) (lf 13893198023) (lf 1892455))) (node (node (node (lf 188423) (lf 7584194605) (lf 188423) (lf 188423)) (node (lf 94569074278532) (lf 12885426183) (lf 94569074278532) (lf 94569074278532)) (lf 1135012671898615964) (lf 122609976533143)) (node (node (lf 3025491222364862709779) (lf 141303419314353) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3020251173) (lf 126454038577176) (lf 3020251173) (lf 3020251173)) (lf 3615931174303144902723) (lf 105181121517887267174711324)) (node (node (lf 144128933447761928) (lf 3187075) (lf 144128933447761928) (lf 144128933447761928)) (node (lf 3557187619) (lf 138551351017536) (lf 3557187619) (lf 3557187619)) (lf 12175328513094859710530) (lf 123710025179345)) (node (node (lf 6375596059) (lf 3342667) (lf 6375596059) (lf 6375596059)) (lf 66524816023593) (lf 123709085573325) (lf 1071984270166999206))) (node (node (node (lf 368669) (lf 1135037413930401964) (lf 368669) (lf 368669)) (node (lf 127005875364007) (lf 16107044871) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405471) (lf 1117015867454570708)) (node (node (lf 29139004497941) (lf 2039929) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218149) (lf 16107044904) (lf 15906218149) (lf 15906218149)) (lf 46734412161093) (lf 139103053717661)) (node (node (lf 7969822186296669536392) (lf 3326221) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 29140480991253) (lf 136353669906516) (lf 29140480991253) (lf 29140480991253)) (lf 1679437) (lf 9445746397716005126304)) (node (node (lf 53330676293663) (lf 1187845) (lf 53330676293663) (lf 53330676293663)) (lf 279256166205636650) (lf 6107586627) (lf 7584161865))) (node (node (node (lf 253959) (lf 132507192090831) (lf 253959) (lf 253959)) (node (lf 31339370061833) (lf 12885426193) (lf 31339370061833) (lf 31339370061833)) (lf 292768064666468384) (lf 122610379350171)) (node (node (lf 1237015) (lf 68726792364093) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 102266795671606) (lf 16040468655) (lf 16040468655)) (lf 56630687899719) (lf 6510338079)) (node (node (lf 120409073901723) (lf 3195163) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107957927) (lf 128657893703776) (lf 101717107957927) (lf 101717107957927)) (lf 14832771277) (lf 15772442819)) (node (node (lf 7084274890716363292816) (lf 1089608) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 855787295844155546) (lf 51132995510293) (lf 59930565173291)))) (node (node (node (node (lf 873787397950718084) (lf 1071985919098699946) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235113123) (lf 1105937) (lf 15235113123) (lf 15235113123)) (lf 95507501207548606221221916) (lf 51682885648406)) (node (node (lf 1187977) (lf 141303419363565) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 16912449553) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545760) (lf 68725718605909)) (node (node (lf 118209782210711) (lf 141304224686305) (lf 118209782210711) (lf 118209782210711)) (node (lf 91882494649641645491191824) (lf 131953878499386) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 360328107062231048) (lf 53332690051105)) (node (node (lf 10805813397) (lf 3227961) (lf 10805813397) (lf 10805813397)) (lf 35737953558553) (lf 16040714439) (lf 4058752127208773959718))) (node (node (node (lf 1237127) (lf 8389500973) (lf 1237127) (lf 1237127)) (node (lf 30239321546787) (lf 14227767303) (lf 30239321546787) (lf 30239321546787)) (lf 35738356211759) (lf 999917878962077846)) (node (node (lf 14161191059) (lf 8892402629997261095088) (lf 14161191059) (lf 14161191059)) (node (lf 7315267629) (lf 138548666662936) (lf 7315267629) (lf 7315267629)) (lf 15235326147) (lf 123709890977949)) (node (node (lf 252219172996677640) (lf 3260675) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 3691405331) (lf 15033172040) (lf 3691405331) (lf 3691405331)) (lf 129206509478091) (lf 123710025113761)) (node (node (lf 12819112095) (lf 3195229) (lf 12819112095) (lf 12819112095)) (lf 106115288719513) (lf 1008921229322190992) (lf 1908841))) (node (node (node (lf 1417361) (lf 7584211051) (lf 1417361) (lf 1417361)) (node (lf 26940786663461) (lf 16912449543) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309471) (lf 1794139)) (node (node (lf 83417800140907063963435012) (lf 8121024568) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719403) (lf 12482723892) (lf 3288719403) (lf 3288719403)) (lf 97926090784102505085681668) (lf 9298167940976811278492)) (node (node (lf 32437673631771) (lf 3260687) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661720085) (lf 126458199326806) (lf 33538661720085) (lf 33538661720085)) (lf 5436448837) (lf 843875)) (node (node (lf 53330676293657) (lf 10201636888) (lf 53330676293657) (lf 53330676293657)) (lf 105016045559987) (lf 14295916739) (lf 7047028777))) (node (node (node (lf 9961593105864873607174) (lf 131407411994831) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3837174995301750325256) (lf 14227767313) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691421873) (lf 122610245066955)) (node (node (lf 47830836387863) (lf 68726725247036) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226791) (lf 117659958689846) (lf 12819226791) (lf 12819226791)) (lf 98531217821735768159698950) (lf 6376054863)) (node (node (lf 981886983818403986) (lf 3211553) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101717107859607) (lf 128658296356966) (lf 101717107859607) (lf 101717107859607)) (lf 15906611405) (lf 7047241765)) (node (node (lf 8265006124671490523280) (lf 14362386518) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738222026805) (lf 414377900465750036) (lf 486447590205374506))))) (node (node (node (node (node (lf 286739) (lf 130307900334283) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 15435874309) (lf 3422871587) (lf 3422871587)) (lf 33539064504349) (lf 119311307415701)) (node (node (lf 1433735) (lf 1080995317645164718) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 14630920282) (lf 58827831877675) (lf 58827831877675)) (lf 106115691323553) (lf 8191345281055680184474)) (node (node (lf 84022336846697872777953286) (lf 139104127525053) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 26941189365801) (lf 131953610063926) (lf 26941189365801) (lf 26941189365801)) (lf 963883583311200390) (lf 123710025162959)) (node (node (lf 6241361947) (lf 3211559) (lf 6241361947) (lf 6241361947)) (node (lf 855785096552530086) (lf 136355146301546) (lf 855785096552530086) (lf 855785096552530086)) (lf 5302214727) (lf 7315726373))) (node (node (node (lf 565253) (lf 8389501035) (lf 565253) (lf 565253)) (node (lf 3557072931) (lf 1105960) (lf 3557072931) (lf 3557072931)) (lf 139100906021021) (lf 119311441748119)) (node (node (lf 1543675923) (lf 132507192074417) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 102264782405656) (lf 129205167022243) (lf 129205167022243)) (lf 4765294659) (lf 68725987057749)) (node (node (lf 7896026205551422750854) (lf 141303956119745) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864788446912544912) (lf 117660629778496) (lf 864788446912544912) (lf 864788446912544912)) (lf 1663051) (lf 436900847076114464)) (node (node (lf 14832607389) (lf 3227973) (lf 14832607389) (lf 14832607389)) (lf 35737953542185) (lf 62127843434569) (lf 128108608643239))) (node (node (node (lf 79790579942186610048679940) (lf 139104127639757) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540137507) (lf 14630838362) (lf 56628540137507) (lf 56628540137507)) (lf 4228341815) (lf 136904298930391)) (node (node (lf 14161240211) (lf 811059) (lf 14161240211) (lf 14161240211)) (node (lf 11879686315) (lf 589864) (lf 11879686315) (lf 11879686315)) (lf 15235375299) (lf 139103053766813)) (node (node (lf 119307817394327) (lf 3227913) (lf 119307817394327) (lf 119307817394327)) (node (lf 12282388627) (lf 16912449608) (lf 12282388627) (lf 12282388627)) (lf 129206509461699) (lf 123709890896033)) (node (node (lf 12819095703) (lf 3285391) (lf 12819095703) (lf 12819095703)) (lf 136352328261814) (lf 5839167571) (lf 66528037642343))) (node (node (node (lf 1417373) (lf 7584210991) (lf 1417373) (lf 1417373)) (node (lf 31338833174537) (lf 1187880) (lf 31338833174537) (lf 31338833174537)) (lf 860289795624386718) (lf 423388948615282762)) (node (node (lf 117108525670547) (lf 136904835801273) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 14630469684) (lf 7449468971) (lf 7449468971)) (lf 116561924366468) (lf 53332690034767)) (node (node (lf 10404368998033204142098) (lf 3277077) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 270246767524872212) (lf 123159932829786) (lf 270246767524872212) (lf 270246767524872212)) (lf 7315628109) (lf 6913024067)) (node (node (lf 106113677910169) (lf 12214255621) (lf 106113677910169) (lf 106113677910169)) (lf 103916399583387) (lf 14698569923) (lf 136905372803303)))) (node (node (node (node (lf 1597573) (lf 131407411962027) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 16107044869) (lf 11208532131) (lf 11208532131)) (lf 35738221977645) (lf 972894631594852500)) (node (node (lf 1695919) (lf 508967238281003088) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 15436226662) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728441) (lf 999919527894007962)) (node (node (lf 118207768879251) (lf 1153060608667254972) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446959) (lf 12482838586) (lf 62126769446959) (lf 62126769446959)) (lf 44535120453701) (lf 1008928926708973774)) (node (node (lf 4093878293) (lf 3244331) (lf 4093878293) (lf 4093878293)) (node (lf 855784546461073558) (lf 138555109113976) (lf 855784546461073558) (lf 855784546461073558)) (lf 14027448519) (lf 57181181870116))) (node (node (node (lf 1613957) (lf 68726792478765) (lf 1613957) (lf 1613957)) (node (lf 3557138469) (lf 12214919222) (lf 3557138469) (lf 3557138469)) (lf 1135012671898730668) (lf 122609976631495)) (node (node (lf 1812127763) (lf 141303419347153) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 117657945423896) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570617411) (lf 68725718556749)) (node (node (lf 31337759301641) (lf 1157563658807279808) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466419) (lf 128655746220096) (lf 1466419) (lf 1466419)) (lf 58829979639883) (lf 123710025212113)) (node (node (lf 2214846487) (lf 3162443) (lf 2214846487) (lf 2214846487)) (lf 66524279119913) (lf 62128917192781) (lf 131407143526599))) (node (node (node (lf 237585) (lf 1135039063399416012) (lf 237585) (lf 237585)) (node (lf 100617059360931) (lf 15436144742) (lf 100617059360931) (lf 100617059360931)) (lf 4228309023) (lf 123709622493337)) (node (node (lf 46730922074131) (lf 1859763) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685025453) (lf 15033172008) (lf 12685025453) (lf 12685025453)) (lf 4899512387) (lf 139103322218701)) (node (node (lf 6789122479188201341064) (lf 3244301) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339638579237) (lf 126458065109076) (lf 31339638579237) (lf 31339638579237)) (lf 1053955576194228418) (lf 9445746397716005191888)) (node (node (lf 1318945) (lf 1105925) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 6107619411) (lf 66527500754985))) (node (node (node (lf 253969) (lf 7449927759) (lf 253969) (lf 253969)) (node (lf 31338833158153) (lf 12215001142) (lf 31338833158153) (lf 31338833158153)) (lf 2398355985748246003744) (lf 423388398255423514)) (node (node (lf 954846693886673028) (lf 136904768684216) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11879702699) (lf 16107044916) (lf 11879702699) (lf 11879702699)) (lf 56629748359235) (lf 6510338135)) (node (node (lf 120409073885339) (lf 3227927) (lf 120409073885339) (lf 120409073885339)) (node (lf 252231819058266134) (lf 136354072559706) (lf 252231819058266134) (lf 252231819058266134)) (lf 14832738507) (lf 15772475619)) (node (node (lf 123705863938201) (lf 12885426181) (lf 123705863938201) (lf 123705863938201)) (lf 102816351084699) (lf 51132995625029) (lf 1925227)))) (node (node (node (node (lf 1335443) (lf 1071986469458690218) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 16912449541) (lf 12013854883) (lf 12013854883)) (lf 68723839311901) (lf 52232641470535)) (node (node (lf 270353) (lf 508967238012370992) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 16107315312) (lf 102816082665643) (lf 102816082665643)) (lf 141300197695649) (lf 68725987057755)) (node (node (lf 100615985488019) (lf 141304224751857) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446953) (lf 123157785346106) (lf 62126769446953) (lf 62126769446953)) (lf 44535120437257) (lf 1004422578034032798)) (node (node (lf 10537361557) (lf 3244337) (lf 10537361557) (lf 10537361557)) (lf 31339772813337) (lf 14966972619) (lf 56631493189671))) (node (node (node (lf 319495) (lf 68727060930637) (lf 319495) (lf 319495)) (node (lf 11544076420) (lf 12886007872) (lf 11544076420) (lf 11544076420)) (lf 1564735) (lf 999917878962176198)) (node (node (lf 10134659219) (lf 132506789224625) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 128653061865496) (lf 7315234859) (lf 7315234859)) (lf 13356277955) (lf 123709890978005)) (node (node (lf 252219172996694036) (lf 3195139) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 3557187603) (lf 14227767368) (lf 3557187603) (lf 3557187603)) (lf 12175328519692063703115) (lf 141302345490649)) (node (node (lf 3468267126628559306774) (lf 3178833) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 66524816023577) (lf 132505178595533) (lf 1044962122311188646))) (node (node (node (lf 630829) (lf 1135039063399170220) (lf 630829) (lf 630829)) (node (lf 819750800901554310) (lf 16107233392) (lf 819750800901554310) (lf 819750800901554310)) (lf 106115691372719) (lf 1008925627905638552)) (node (node (lf 46731190542357) (lf 991336) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906349229) (lf 16643981352) (lf 15906349229) (lf 15906349229)) (lf 5167980613) (lf 9298167940976811344076)) (node (node (lf 7969822190145161576584) (lf 3162383) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286629) (lf 138552693194836) (lf 33538930286629) (lf 33538930286629)) (lf 5436448843) (lf 9445746397715736690848)) (node (node (lf 35736342732825) (lf 1089553) (lf 35736342732825) (lf 35736342732825)) (lf 279256166205636634) (lf 6107586579) (lf 7584161833))) (node (node (node (lf 385055) (lf 132507192090799) (lf 385055) (lf 385055)) (node (lf 3837174995301750325284) (lf 12886089792) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292768064398032928) (lf 121510733439179)) (node (node (lf 30238247673875) (lf 8389492828) (lf 30238247673875) (lf 30238247673875)) (node (lf 11745452199) (lf 105565330604086) (lf 11745452199) (lf 11745452199)) (lf 56630687883331) (lf 6376087639)) (node (node (lf 120409073868947) (lf 3244315) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107957911) (lf 131956428636256) (lf 101717107957911) (lf 101717107957911)) (lf 15906513101) (lf 15772442787)) (node (node (lf 8264866511433774596240) (lf 14227767301) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 846779546229620890) (lf 50583239802948) (lf 59930564976683)))) (node (node (node (node (lf 1089541) (lf 1941613) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 1187975) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557187757) (lf 47834259308566)) (node (node (lf 1319057) (lf 132507192107217) (lf 1319057) (lf 1319057)) (node (lf 129205167038635) (lf 16912621692) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595480224) (lf 51133398294557)) (node (node (lf 6715326495144419672198) (lf 141304224686273) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751783085) (lf 136351925076026) (lf 106114751783085) (lf 106114751783085)) (lf 3837283095438648967176) (lf 53332689952801)) (node (node (lf 12684894365) (lf 3277117) (lf 12684894365) (lf 12684894365)) (lf 66524816023607) (lf 16040845519) (lf 468430992672604198))) (node (node (node (lf 1368199) (lf 110016824881924623630434348) (lf 1368199) (lf 1368199)) (node (lf 56627600613411) (lf 14228185172) (lf 56627600613411) (lf 56627600613411)) (lf 35738356211743) (lf 999917328870719638)) (node (node (lf 10403111059) (lf 9445818464107209818288) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 426024) (lf 4094009381) (lf 4094009381)) (lf 13624729795) (lf 121510733455565)) (node (node (lf 88520954929301) (lf 3326211) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959840803) (lf 15435874376) (lf 3959840803) (lf 3959840803)) (lf 120410282221763) (lf 141302345490593)) (node (node (lf 14966595743) (lf 3277149) (lf 14966595743) (lf 14966595743)) (lf 136902151184567) (lf 1080978823360118928) (lf 7584161895))) (node (node (node (lf 1679505) (lf 62129856929839) (lf 1679505) (lf 1679505)) (node (lf 31338833174565) (lf 16912539772) (lf 31338833174565) (lf 31338833174565)) (lf 864796144299327662) (lf 51133398278219)) (node (node (lf 83418980732527781374738436) (lf 8121024568) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 12885426228) (lf 3288719399) (lf 3288719399)) (lf 117111747289283) (lf 9298154428528259072156)) (node (node (lf 50031738724379) (lf 3326223) (lf 50031738724379) (lf 50031738724379)) (node (lf 270246767524986916) (lf 128657222615126) (lf 270246767524986916) (lf 270246767524986916)) (lf 6241787981) (lf 876643)) (node (node (lf 87045020344130017658339344) (lf 327685) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105016045559979) (lf 14295916691) (lf 66528037642313))) (node (node (node (lf 1302673) (lf 131407411994799) (lf 1302673) (lf 1302673)) (node (lf 3837174995301750308872) (lf 14228267092) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691421857) (lf 122610245066907)) (node (node (lf 47832447000599) (lf 68726725247036) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452263) (lf 119858981978166) (lf 16040452263) (lf 16040452263)) (lf 118211393151171) (lf 6376054815)) (node (node (lf 1286173) (lf 3277089) (lf 1286173) (lf 1286173)) (node (lf 105015642841255) (lf 131956831289446) (lf 105015642841255) (lf 105015642841255)) (lf 8707854109071898132676) (lf 7315677253)) (node (node (lf 1335331) (lf 14630469637) (lf 1335331) (lf 1335331)) (lf 35738222026797) (lf 50583239688212) (lf 495454789460115498))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 130307900334251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644097059) (lf 15436128358) (lf 6644097059) (lf 6644097059)) (lf 68723570860085) (lf 121510330671253)) (node (node (lf 1695879) (lf 1076488969238724782) (lf 1695879) (lf 1695879)) (node (lf 58827026554915) (lf 15033171985) (lf 58827026554915) (lf 58827026554915)) (lf 141300197744801) (lf 999920078253867162)) (node (node (lf 84023517438318590189256710) (lf 140754468831452) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695688749) (lf 136351656640566) (lf 62125695688749) (lf 62125695688749)) (lf 1035941177349128326) (lf 123710025162911)) (node (node (lf 2214830101) (lf 3227943) (lf 2214830101) (lf 2214830101)) (node (lf 855785096552530070) (lf 138554169589866) (lf 855785096552530070) (lf 855785096552530070)) (lf 7449731143) (lf 7315431461))) (node (node (node (lf 1122437) (lf 7315742797) (lf 1122437) (lf 1122437)) (node (lf 29140078370853) (lf 425991) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472877) (lf 122610110881991)) (node (node (lf 1812111379) (lf 141303419347177) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 105563317338136) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033730115) (lf 53332555767837)) (node (node (lf 1253401) (lf 141303419248833) (lf 1253401) (lf 1253401)) (node (lf 1080961229026328720) (lf 119859653066816) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 43435877294147) (lf 53332622835744)) (node (node (lf 8117414157133615939732) (lf 3342661) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953542169) (lf 62128917192783) (lf 131407277777095))) (node (node (node (lf 79791760533807327459983364) (lf 139104127639725) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 15033171975) (lf 56628540203047) (lf 56628540203047)) (lf 4228341807) (lf 123709622509721)) (node (node (lf 7748434236364146507923) (lf 679987) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11611234469) (lf 14227767336) (lf 11611234469) (lf 11611234469)) (lf 8338874188302428700867) (lf 123709890928845)) (node (node (lf 119309428007063) (lf 3326217) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550824099) (lf 117661971955796) (lf 12550824099) (lf 12550824099)) (lf 129207314800843) (lf 141302345474209)) (node (node (lf 14966579351) (lf 3252619) (lf 14966579351) (lf 14966579351)) (lf 136352328261784) (lf 6107603027) (lf 62129454243913))) (node (node (node (lf 1679517) (lf 7449960551) (lf 1679517) (lf 1679517)) (node (lf 31339370061861) (lf 426001) (lf 31339370061861) (lf 31339370061861)) (lf 1581121) (lf 423388948615282714)) (node (node (lf 117108525703317) (lf 140754200363224) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 15033172020) (lf 4228243495) (lf 4228243495)) (lf 1630279) (lf 6510338139)) (node (node (lf 102815008792731) (lf 3293461) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 126458467762266) (lf 1499191) (lf 1499191)) (lf 3984911095072614334532) (lf 6913024035)) (node (node (lf 123705863954585) (lf 12214902838) (lf 123705863954585) (lf 123705863954585)) (lf 105015911276715) (lf 14698569875) (lf 16108036326)))) (node (node (node (node (lf 1204359) (lf 131407411765419) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 16107217008) (lf 11476967587) (lf 11476967587)) (lf 35738221977629) (lf 990909030104334484)) (node (node (lf 927837191354318982) (lf 508967238281003056) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736874783114616866) (lf 15704342545) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557105825) (lf 1810525)) (node (node (lf 100615985504407) (lf 139104060407996) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737416605737) (lf 116560715481146) (lf 35737416605737) (lf 35737416605737)) (lf 57729259987013) (lf 1008928926708973726)) (node (node (lf 6241361941) (lf 3260715) (lf 6241361941) (lf 6241361941)) (lf 1515577) (lf 14966989007) (lf 59380205125668))) (node (node (node (lf 1105927) (lf 8389533805) (lf 1105927) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 12482723847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1135012671898730652) (lf 122609976631447)) (node (node (lf 5570224147) (lf 132507057660081) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 119856968712216) (lf 1417261) (lf 1417261)) (lf 6644359235) (lf 68725718556701)) (node (node (lf 18143619751945) (lf 1157561459784024256) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691421747) (lf 131954281152576) (lf 3691421747) (lf 3691421747)) (lf 58829979607107) (lf 141302345490653)) (node (node (lf 2080595991) (lf 3244363) (lf 2080595991) (lf 2080595991)) (lf 66524279119897) (lf 62128917192777) (lf 127008828350631))) (node (node (node (lf 368657) (lf 1135039063399415980) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 15704342535) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405495) (lf 136903762026649)) (node (node (lf 29139004465171) (lf 1728691) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906250925) (lf 15435874344) (lf 15906250925) (lf 15906250925)) (lf 46734412128323) (lf 139103322218653)) (node (node (lf 7969714099905612644488) (lf 3260685) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661834789) (lf 128657088397396) (lf 33538661834789) (lf 33538661834789)) (lf 1053962173398221003) (lf 8302034753247350751392)) (node (node (lf 35736342749209) (lf 1089543) (lf 35736342749209) (lf 35736342749209)) (lf 33539064422427) (lf 5839151171) (lf 57731273269289))) (node (node (node (lf 385041) (lf 7449927727) (lf 385041) (lf 385041)) (node (lf 57728185999397) (lf 12482723857) (lf 57728185999397) (lf 57728185999397)) (lf 292768064666533936) (lf 122610379350227)) (node (node (lf 954848892909928580) (lf 1153058409375531192) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11879702695) (lf 16643981364) (lf 11879702695) (lf 11879702695)) (lf 47834058006599) (lf 53332690001951)) (node (node (lf 102815008776339) (lf 3277079) (lf 102815008776339) (lf 102815008776339)) (node (lf 279253966913847318) (lf 138553095848026) (lf 279253966913847318) (lf 279253966913847318)) (lf 15906480331) (lf 15504007363)) (node (node (lf 123708011454621) (lf 12885991488) (lf 123708011454621) (lf 123708011454621)) (lf 855787295844221098) (lf 51132995624981) (lf 61030211084363)))) (node (node (node (node (lf 1597587) (lf 1071986469458493610) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 16912523388) (lf 15235080355) (lf 15235080355)) (lf 68723570810925) (lf 47834326425623)) (node (node (lf 401425) (lf 508966138500743216) (lf 401425) (lf 401425)) (node (lf 129204361732267) (lf 16643981329) (lf 129204361732267) (lf 129204361732267)) (lf 7121298999747529801888) (lf 53332555816989)) (node (node (lf 118208171532435) (lf 141304224751841) (lf 118208171532435) (lf 118208171532435)) (node (lf 91880723694654925561987088) (lf 126456320278586) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 57729796874249) (lf 1843297)) (node (node (lf 12684861595) (lf 3260721) (lf 12684861595) (lf 12684861595)) (lf 66524279136309) (lf 16040714443) (lf 495453140528414790))) (node (node (node (lf 581639) (lf 68727060930605) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 589831) (lf 1368103) (lf 1368103)) (lf 35738356244535) (lf 999917878962176150)) (node (node (lf 10403094675) (lf 9445818464107210014928) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 131951596797976) (lf 3288703013) (lf 3288703013)) (lf 13624713411) (lf 123709890977997)) (node (node (lf 252215324504653832) (lf 3219847) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 3959873587) (lf 14362001480) (lf 3959873587) (lf 3959873587)) (lf 113813212455107) (lf 123710025179297)) (node (node (lf 10805829787) (lf 3211601) (lf 10805829787) (lf 10805829787)) (lf 66524279021593) (lf 132506252353743) (lf 1071984270166769830))) (node (node (node (lf 9887797121271134814212) (lf 1957999) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035923583015338118) (lf 16643981319) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115691372703) (lf 1117012018962530456)) (node (node (lf 46732801155093) (lf 8121024568) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709976289488486564) (lf 16912449576) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5704851525) (lf 8265136760400524181660)) (node (node (lf 7969822190145161560200) (lf 3211535) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538930286613) (lf 119861129461846) (lf 33538930286613) (lf 33538930286613)) (lf 5167996997) (lf 9445746396616225063072)) (node (node (lf 53328528777241) (lf 1187973) (lf 53328528777241) (lf 53328528777241)) (lf 270248416591036442) (lf 14430150867) (lf 8121032777))) (node (node (node (lf 647199) (lf 132507192058063) (lf 647199) (lf 647199)) (node (lf 3837138962656239321096) (lf 589841) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 292766964886405152) (lf 121510733439131)) (node (node (lf 47830433718291) (lf 8389492796) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226795) (lf 12214403126) (lf 12819226795) (lf 12819226795)) (lf 56630687948871) (lf 6376087631)) (node (node (lf 837756402579759250) (lf 3277083) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015777091751) (lf 136354475212896) (lf 105015777091751) (lf 105015777091751)) (lf 14832738501) (lf 1053968771877191842)) (node (node (lf 8265006124671624773776) (lf 14228168788) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 855786745484361882) (lf 50583239802900) (lf 495455339820105802)))) (node (node (node (node (lf 73733) (lf 7584194667) (lf 73733) (lf 73733)) (node (lf 1351717) (lf 10200743943) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 51682885550102)) (node (node (lf 1450129) (lf 132507192107185) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 10200875032) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933327044768) (lf 68725718605901)) (node (node (lf 7895918115861830975622) (lf 141304224555201) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849709) (lf 138550948364346) (lf 132503030849709) (lf 132503030849709)) (lf 468414498119122952) (lf 53332555735073)) (node (node (lf 14832378013) (lf 3309885) (lf 14832378013) (lf 14832378013)) (lf 31339772715033) (lf 8781650092566125297862) (lf 495453140528185382))) (node (node (node (lf 1630343) (lf 139104396091627) (lf 1630343) (lf 1630343)) (node (lf 30239724216359) (lf 14362001415) (lf 30239724216359) (lf 30239724216359)) (lf 4362592311) (lf 123709622509781)) (node (node (lf 12013723795) (lf 9445818464106941382832) (lf 12013723795) (lf 12013723795)) (node (lf 7315234853) (lf 12214255656) (lf 7315234853) (lf 7315234853)) (lf 14161600707) (lf 139103053766869)) (node (node (lf 101715094462613) (lf 3350935) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840787) (lf 15704342600) (lf 3959840787) (lf 3959840787)) (lf 129206375243971) (lf 123709890961617)) (node (node (lf 10671579287) (lf 3342685) (lf 10671579287) (lf 10671579287)) (lf 136901614297241) (lf 1080987069898670224) (lf 8121032807))) (node (node (node (lf 1286277) (lf 7584211047) (lf 1286277) (lf 1286277)) (node (lf 22542605918217) (lf 10200743953) (lf 22542605918217) (lf 22542605918217)) (lf 864796144299327646) (lf 51133398278171)) (node (node (lf 83418980840616371454885892) (lf 141303956185305) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228259887) (lf 589876) (lf 4228259887) (lf 4228259887)) (lf 112163408068740) (lf 9298167940976408625308)) (node (node (lf 50031738740763) (lf 3178773) (lf 50031738740763) (lf 50031738740763)) (node (lf 270246767524986900) (lf 131955757547606) (lf 270246767524986900) (lf 270246767524986900)) (lf 7315529805) (lf 811075)) (node (node (lf 87046200935750735069642768) (lf 1089576) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105016045559963) (lf 14698602707) (lf 66528037642281))) (node (node (node (lf 1433745) (lf 1080995317913796814) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 14362001425) (lf 1400875) (lf 1400875)) (lf 141300197744829) (lf 122610245001371)) (node (node (lf 47830836371475) (lf 141304224653533) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040583343) (lf 123157516910646) (lf 16040583343) (lf 16040583343)) (lf 127007486173379) (lf 123710025195735)) (node (node (lf 2214830107) (lf 3227941) (lf 2214830107) (lf 2214830107)) (node (lf 105015642841239) (lf 136354877866086) (lf 105015642841239) (lf 105015642841239)) (lf 1695823) (lf 7315677221)) (node (node (lf 2617548835) (lf 14630821978) (lf 2617548835) (lf 2617548835)) (lf 35738222026781) (lf 121510599237843) (lf 131407546245347))))))
set_option maxRecDepth 524288 in
private def p2314785 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d745bf8871170933b605f811c988f10a46234ceb90f2093c3d94ce98fc22d0a65ec5031979339e2bd806b0d9e214a672c5e10a02338c3d8863d10f221dc08d808e99c7006428087b10f6a21e412a4ce18aee138a665cccb0fa61f545624cdf90f222fa66ec09d01422a0454486450ea9336e3de8b5a99b333546698cd78fb629e266ac7db13e5334e667884b10922f240358cd18852242a667c9071212109c5e44ccd8756010c09d4ccb96821f6c5694cc9998e2cf43ed8ace998f1f043e18ac4998b177c34686830c7a02f43628176998706e40e2849c97931b145e44c578c86315a660c23704f1321e0cf857b190d32fe1d488d8997b21dc3d84cbb84a20e2265cc73d02a932de27387b8996b20945044c758eb208dc3d94c65921624243628ba8984f28446328c2708d6276463a8c84995708dc1c44c97871e23a2613cc65142227841c780f30046008464b89ed1232285465589e518ee309a655c39313b9325e1d289dc98f319244764c758c92325c4fc4c65942231e423589d9192e32ac4f28cb513c2008c01088ed18ca1eec0798023003e31d41c44cab98a6278263cca1113c211ac4ec80f313f2192465a8c7913ea00940118021195532d623589d913c2008c01083bf18a22792659c6ed0c31325e3278c96988b1eec3f28c4499630c5413e4caf839a05522d9c5b30af91f163b187c5194313cc3cb4c63875e2362235c46b1422318c1db89dc98c711ac6314c9b88020f5264cc3b511b12576012802118a924fe03d893f12b911ae64d846a98db101c1ea4c2793d20cc46504c178b5e1c9a235c0f3182e03f44f28c6d08d632644f689e1077a31dc61389e8993332040ed8c99140111ae4f28c81195e2784011801f11ce1eec4ee827d004600842358364995f308c4f64c6d995e2804492891713da285463689e0995f279464081db13da24641de8a1518ee27a44f08023181532b6466881498eb08dc63a4c898bbe322260bcc9b182d32161c788ea9907009400f85af0f8e148a63cc025003e175c31c8c8311d9305e4fc8c8518f2305a655c3611917231c2fc4c798c8a280432089f5004a00842fe802300421a3c3528a1512160fe463c4c17990a305c4f689e11846314c4f24c1781e627e46428c8b11ce1eec2eb863909ce009400f8c16995312d42834c8593f203cc0128021195227b449289191246280450a8a0d195619046424cab804a00844f88c850b5e009400f85d70c72139c28d4ca993f2008400f8ca90c8a32ac5004ca993f203cc6548c8b93ea32b46458a00995b008400f8cab83b604ea645c0250042322a654c9f901e6008400f85d70c72139c4f8813b03b628044908a0d004a007c28f87e113b9329e0ba83f6994b207447b4ca39092321a650c40706c5327e42f8c9d8eb61e5a64dc9e10756277264cc64b192f31c44fa4c958eb6217c3de879898ef113c63b4c938b3622fa648c2fb011d323e34a8722991b1f944734c8b8bf230542e189fd19131bfc31b4c87909601aa642cc5513e9320e3dd84e7182d1e8643387a092e327244b84c818042007c09d4c7f8392118a4b9c9cb12e531f61a0842107e131ee2a4868a98f30d944f04c7786820e1a636c023004231b263ac27913b931ce3ad879c98e300940108c6a98df16dc45e4c6d88220d92635c5c50bf131a620088f898cf1c242a3868c98cb0cb41b04c6391b22842630c6d1120d317e3228c5d924a239a62dc64111d9316632088ea982b00940108c1498af175c31c4c558d4a17f2629c023004231461978360989f1c2c31e4c4b8bb2312a626c5490d19312e35a8686989319146074c47884e01aa622cc371409310e48c88ea9883139c31c4c3f8b5e148a61ecc2513c130ee3b18c3990ce1e5a61bc75b004a008c3c64c358d2a23e2619c4f10f2d30c621c846e985f0d141a1801a930f271c4c34c2d923230ae1de88e898530cc41b04c2786623096011802106c1308e1de88ea9843139c30c4c1f924623a260ec7070ea9306e3b188c89833139c3cb4c178a3e27c260ac5c70bf1304e3228c118fca303e49088e6981b25dc4c7c9c5131d302e198840706b93026197839306c1301e26b878c980b1d6c3c54c03834a1b6c2b6857b103130062e388c897cb15b45f24bff8bae190431b4bfd865e0d7c238812906d52fee16d828c97df166c5f74bf9854a206a5fbc75d103e1fe25fac87110352fce3ae88250fed2fc64128ba497df0bfc0474bed8ee2006a5f5c56f059601aa5f4c85916e12f9e2b7868a97cb15bc4834be3919e0f8c3434be1852a0fca5efc4e70992131a5eec10302022f6e1228247173f2e7c0034bd9819217da5ebc0c906c12f560d283f097a70fc40e4868697a305d43434bcf81fa0daa5e6c24306d12f2e3b688d0926f24dc0688935000d2eb6003822d17592f26361806a978f10945d44bc5868e0d2400d4bc3902a206c16a856f00d52f062a0806a977f255c5dec057177724dc4a54bb990b21e625dbc93301a224c64988006976b1dcc2a4881897671dcc3ba801a976303645d7c007175b015c49889c912912eae4d689c913692ea6423884500d52e9e4178ba5882223da5d1c4d716752e862a184c6973f01ec49a89cb12ad2e764ab807a973712ec25b88129733044c31c4b978fa2235a5cac7c511a92e4e1d48af497232e3c57a83a915b12e3e1cb839d15b9) (ReplayFast.packedGroup 6 0x29b446c839714d1389671a8a9d0e561a3c04f809d1c862a6472e838f1c4a392c53a4e5f813e02746eb84a09cbb390c72dc8d9153139664608e57903a23d272aca711ca7101c47c47df8fbe235a728c8d71c9f1f7c5324e4d905e23d2721ce350e561b8434786411c72298472188eb0e5e2a24723892d153a027c04e8e4b94d223e41fc8407092e39262278a709c8f248c722ce1314e9390e71a8a9d0d1e0ef4720ca751c7f33f45344e3d8142027c47387bb0fca22f4546881d1c1538ee47388ed077a24b271cc09d0136044c71bc3bf02a938d6395808100fa1afc36487109c672164718c7630f2d38be03e8a1d00ba275c08e8017016a137c3064c4181e63102716c32f06b938ae0ac86669c530fe4713c81d121138760648e1c9c4b027404d838f073a0ed45368a610226190c0aa4e1f8226315a70ec4c90c19386e6f388d09c1708ac6024dcd8982141a3e6c38f1bf62992395cdcd0e5629f47058a951c361f343dd883f0142027c70e88bd10e2387c5464e2384561e32710c80d07ed387e53c8a6509ae1d6c6a1cd430f1938763e687bb122a346a3e6c83f0142027c70b887111822a3448a8a9911aa1f345324e1b9b0a2a4270bc0a1013e22fc47f88ba9b3b028404f89150fca22fa6c2cd99153224543f680a1013e020403f875d1b0a1eec3f28a79110e135c70b88bc9b0b1d746ce88e71a8a3612705ce0b15121b8470cc68f1c29385e40e87889c2b383453c4e1383b61c8a708c0d706c1383e12187989c1b16bc3904e0b8e5629f434786ff1bfe2a12704c0d71c0f135c2fe4e058456301c53c4e0391121f9a700c32f119137fe2e38dfd9b6a29e26fdc22b06b937e618a846e9bef135c3c84df584561e426f9c83f110d37c608983bb02a937be06485fa9b9b1cac02e80590dbe1bfc36e472b810201f4389872b1b9937b60c387229bd717146da4de98296051c0634de7802a005c3bb4de5848629926f1c5c51a012fb650e89d70ede2fb26f0ca6111b2377e1db8a649bb736fc5364dd787f223e26e6cdcd150229f4347809d0136375c530814f0192376a6eec2431a61376e53e8d8b1501376611583609baf341c5344dd584560d926e9c043045632c26e8c4f314f1373e040807d0e25373653e86e11b9703cc5408dc98b8a186a6e3c7e311b5371606b8a689b8701f402c8dc1818a05e26dfc0fd0c3536f602c89d7017603ba6ddc83f117936e640f8d9d152936de18a888e9b6b135c2fa4db387f20d726d8c8250f1536be2e285f49b5b215c3cb4dab8bce05da6d4c68f0e4134f65488d450eba34f26d3c75d1b4934f669e8a951b4b207c3c54d3d9a8a2a443ae878b1522028404f808100fe20746ce88df1a7933fe6a28a910eba238c4728cff0f15367e1de8a6c9b3b209467f8915153932660648c9914c2367453e8d9f0c922a0453c8da38b8a368626b85f89b3f2a645488d45193229846ce8a7d0eba29e43eb8c069b3b193c6cdca991b3329e46cbc7d711a936561fc890e9b2734cc54a4d918dda1c826c5c5c50bed326664c8d8a9b1f09443dc4d8d84a21ed26c5ca911a8a1d743c58d8994f21f6c5324d878d2217da6bbc05d00b235da6c2cd350f1d360e35c890a9af7171c2fb4d7983b6305a6bbc6030dad34fe2a6868299332a44412881f153a2a5469f8915123a2a6464c8a749a9315343464d3f9a7e2074548882512122a7269fcd3f15320fe40648d4514d20ebc1b24d3f9a8a2a443ae8d3f150234d43c78d49152134fe1fc8a911af235dc40e881f1a7d35de6a28a910eba35ec6bb8a889b0315343454d7b87f235e46a28a910eba35ec48c8a7503b61bb4393878b0f1e144c53c4d7b9a8a2a443ae8d7b0f1635fe3dd88e89afb13cc61c4d7b87f203241c7836514d135e65488d47153935de3258a7914fa135c3c7446d876204ec134846c9aeb076c02183b1027535ce19b836a9ae3096c4474d6f8b5e225a6b6c7bf11a935ae21a8445093a10845384d698f7623526b3c7d911a9359626a87889ac71334275851e9ac3173c4984d5f886e0daa6aec6a511e9356e48d89109ab31a3c264860e9aaf20744874d5583b610e42384d5384861e726a8c6a71a9f17242e58bae9a9b1d7441384d90f11352e3f2891511d1352640e8825103e2a7469fcd3f152933fe050809f103a207c67f4d47904a23da6a2ca651a8708ac5344d4183b604e269fc0a1013e020403f8915118234f645e87e5110d34ee19b88c89a7303f409c4d37865e34c269ac64114f2135c53e4d338fa629e2698c43f06d134be3eb8a789a5b1d7440f87d10f1124d64e589349a5716bc42d888c9a53076c23b4d2783b22efe5df807a9a4b214c45d4d2381fa0db2690c5af1119347e197836a9a3b074c21e84749a37235454c4d1981a60d7a68bc7c114f131ae06b8c6a9a2b219c5484d1390ce1e62688c1db0e4d343e1fd84709a1b0ea419883fb06b925264a480569a1708ac6034d09872e2362499c6e10dce24ca683c5c51a0b035c2fb49338d062a12498c9331261340e21a83f909393406279861899ff230454a4cfd882223e267dc0d706bd33e626b878898cf177c6334cf7850a0a2c333866502ba05842978529175d33d606b822b07560d824d6c9c9135910be25b856b09c510b62178065085933ce2ec868698c324746788c4710923182678c90b12121b4c6514cef8eb6)) (q (ReplayFast.packedGroup 6 0x35226e2c8590fed2fb654087151b322a642888bc517da30ba6c2c1db08e12fb62ef863d17da2a343ac8d4994f234d43e08d450f192fb6040805d17da1db46a44bc59502366454c8c2f14f2144466e86b91512287404084e7178a13046e24bc589ce33742888a810bbe1c5403f89d7143a02044688e170d1a3a9c1f68bc50a022a346c2881b176a20fc4424d859502144466e86bf14fa29e45488d8510ce1d8c7448a949c2f14445408cdd1b322a642738c2f14f21ae45448a1d010212f46e2c5071c2e2a542d78d350fa61462617c5111502177c38a8d99153218d4273863713ae287472a8119185e23443ac8bb315222fb46e28a8d11ce219c3dd87969b8b2a0438a8d99153214442ef86371caa337435c8a890d7e29f471c8a6101e6246453a81db1b8a29a41d38134985f3a8475c8c2e9cab1c542888a811b322a6466e85df0c6a139c31b86bf14fa027404d807d00b2275c50e8a6d1caa29d421f8eb7122a2a5473288ed0f763aec46887590f463aac3cb8a8c9d7702fc67680ef02ad3ae625e868c9d6f29b438a85111502177c6cc8a9919ba1afc53e86371caa29d421f8e6511d53ace2d784d70a3139961c78a6d01e6347c5344e5594da24644758a69078229845328e3f81ae37361158c0899bb33746cc8a991502016402e86410c8a1b7a66eccdd153a1a3c71f8a691b9a395434785110e2a2a042ef86370c6a027c04e89d7143a2f1425e84b50d1a18341f183e91cca125c67e8a749b9b144466e87151502177c31b8635143a0204759810d11a22fb46e64eb592463232759ca6d14d20cbc2ef863701e601f450e8a61023a0e5405e836b0102017421a844514e238d41fb88d11d6320443464e8d862a11d271fc7151b322a6454e80a1013a016402e868f0dbe3a343aa4cdd9b322a6438a868f1d621c5c66e892514ea38fc54e4eb19502366454c85110bbe1c5402c805d0dbe19045ff86350232190471c85df00b2275c50e80811d663ac2711c75b0f86388a759c5df0a022fb461788d09d6332a4074860c9d5f1d8c4338e0e9cef234440988150a92086473b4e178a22177c38a807f00b6275c50e808100ba140470b88d1178a3a9c346854d107e21c440a8219054d385e3d187ad1c2d352600b80bd1a913ab640883f69d57217c42d8a8d0eda2a42754c44506d53a9e03e80591d4b030c0bb4c2f93ae28746174ea387f637ea750c07d00b20d041a28176998b177c31e811906820d0c662854900353a7e03f808111a20e0444187b89d3b005c280811d0c7939d63ad8e71905e33e271ec34111a1386605e83f08f9b076c39445118e2a028404e805900ba14443e686d70dba1d5448d8e7f1ce91f363e68d9a9be70d2c4684d938142027c42b8867117a20fc54847cd9b261b245448a850dce3864288868f1ce22a5468a8c8d151a1d6c3e68a751be639ec5368e3d11d537ce050809f00fe020470b8df3118138f61df8d9f9c2629823e6c5111b26386434786c9151239c454a8c8d0f9935ae04f809d086a35ac6cf849e8f9b38646c98a690a2238f448483f9084229c419887cd11d538f6534807f010220fc4438e3d14c93456050809f10ae22f46ce883f1a2a2a326b5c09f013a35aa74dc32f1d33173474bc75b119139c67388a849d270c5423b4e618f7a327a70ccd930d922a2454286e7122a386454a4d938a221c54050809d00b201743478a9d0db61d546c98e931cc13a563e888d49d27249c4908a7515323a3e1d48a689b271c540508511013a016402e86db0eaa3a3c6c98e931531364e4908d929d2734bc7474e918142027c40e8825117621c45484e8f8e2a0284288809d00b2017436d8755153a1a3c46b8a991d1b24847304e8b808609e2744c7c70f2d3a1e49389251ceb2a5473a8a989d0b0ecc46e4e838b9a3402740c6e71c1939fe48b87549cfb1f1c6504e7b8f7637943cc4e7989e616bc28c4e77978a0a9a73aca791ce71f7446a4e718dce3852731c54b103133fe2eb86348a231c5428887170e8233fc5408cdd0c8e398a67fc511150a1a3c2e68cff1532192c6fe8a7c9cdf005400c85e899ff2a1437a8cfe9c5338a42374e6b87f22422734c75d0f1525664ac807a99ff23642888a850d1e33fc3648a7d14f217342fa86191aef143c46a4cff871e14443a0805900ba1a3c54e86dd0c9a397c53083b514e91446542809d0136016402e8a890dae1b6c6bb8e6b19fe05341c7864f1532190c5408a790d1e1734371861911ba14443904cff95121a3c6f08a990c8229e454085cd0dc639a467f8d01151933fe48a8d9d0fca21c44748a650fb633fa734c6e31cd139ae0798e6b0dce190c7374e6b8dce03cc7358e6f950239b62e6861a9cd719047314e699c1a2a52731cde1153139662228d729c87208447a4e35802e05d46a44e2f81e60daa712c8cf0a922ed41f6868c9aa717346df472b877a127a38acd530e56020403e87130d6a1c526a9c72b1cc6354c7218c591531354e7318e251c6a2a74395868f071e354c7178a989c9f028404f8e589c5f028404f88d711ea1eec40e88c11c9e2a526a9ca6d0bae19044738e2f0c72139c3dd88f5105e2a543f28a65151a1d6c6a94e2f8c82175c71783c11c81399e46287989ccb01f450e813f016a0472731ce350d1e390c54c8a9d1c82248c54e8e6191ea39764178a949c9722144094e439c4a) (ReplayFast.packedGroup 6 0x382e1dd8ecc99d71f0c7054c538ee233aa5fac39718a5041e01981068637025c18d45b18eda2fd218cc0970631077604a81dc83bf02540ef40dd8042037206fc02101bd0c5e04b8316845f008c117410980660422082c0330209092e01a824a849300d412444fb806e13ea27cc03709f1136e01284da808f007c0234045803e0112163c0990b61012600f804881b7008406d4233858e08ca78bc9191e2d3b260508ec89c73192471c4ca9807e32a2670c02d19c133b601d8cec8b7f02842df4505807e1412284c03f0a11142e01f850a8a0f00fc28344e1805a1382025c0390095170605085c08b7702842dd45bd814216f2074c02901d103b601480ec81d700a407540ef805203ba193c09f064d0c9604f83248653027c194432b813e0caa0f9c09d03e507e604e81f883f702740fd4bfb85622fea0fac09d03e92fbe01f8bee823b00ec08e411f8076047a091c03b0245048601d812084ab00f412a412580760492078c02901e108d6015823483ef02740fb4259807a096212bc03d04ad138e01684e289bf00b426f44e5805a1392118c02b04613c0604e8f009e2700a47894e478ad6391a217c02d085d3da60ed83a708e13d9e0d286df1ecb01a42194f639c1a2cd27b0c5030f713d7e3a9874d03e2195a7aec83f12113d6e2ce858f117d3d6645c859111813d5e2a3876d10f6204a7aac395179d3d4e37687269e771bd45a449578326126a4a5cf3f10d201ec4ab89cb12963cec416882b00ad3d460cc83f09e9f070c1f84f4d8b721d4a643c909190e242a7a5c841108601aa7a4cba912113d1e14e83ee9e8b140c2cf495592aa01ea7a1c53b10253d0616582a89c6313cc7184f3f8d563cf620c88f89e7723dc47a8419082e1aa402b4f3981a610641af4f37831e0d7a4a8c0571382254279ac6f51e67173430c4f31919e0fc2797c69516913cb645c8575117d3c9e7938498993f13cc64f4f2b865e03f41ca836c9e53170c30c4f278606225a792c6951c853c8e0f7849c9e43250c49ac935000d3c7e18b8bbb80ae2eec4c94cad995a0fba78ec05709b625344d2c9c713490b7e16f82dd06d13c6e064835e9e33231c6df4f178842242278ac81f169d3c4e05b819501dd08ce10782329e23085410983ee9e1f1c7c44b4f0d8d2a23d2785c68f0e453c2607e8aaa9e0f09143b387989e0b0a941f74e1986923862781c5df11a13c060db819303e93bfe0e687269dfb07a40b981ca9df720bc47b4ef9905e223a77bc545098d3bd62e68b489de70fdc1f781971785213e40e8814909b2134034884e9c37031470d4ef18f161e443af84da9ddf1f546db4eed866e11141ea4eeb84a20e32774c06700ca2142773c5d90d7e242c6798ee58d060b540cb8be500d53b8e34786bf0e461b8c572445f838a07245ff445d88be022422e47cb8f9623526c6c7711b193b8607e861c9dbf23143cb4c31959a2dd458a831518613b7609b813503b62b340218b3a9b830d0446883ef07ea116c6e04edb8a0a16342cd88ba9db3116c5f74ed78da61b440354ed58d9a1b3c03546eb8dd61c9c2c186189da7019c034842a9da316bc42c87c710422232767c7bf11ad3b3622b810f070d3b2e58c840116593b262ba85ba9d8f1d6c67c4ec5866e10dc1b44ec389ae2ce2648c03d19213b062eb8cf11d7f00a4016860c9d7b2c3c5868b131d77171c6da4eb986620cbc5794eb78bae19043054ea18ae622f274fca59011d3a260e2863c9be7005c00c8df29cef1a1c34484c30a9939963ad875d16f5393e0cb868a92ab27244aa4e47896e1532722c0290342328a6dcc029005a183a697c805153234bc4028d1a9a930cc41ae4bed8252362a402c511100a1afc53e8bc50d722a245f68a8d0dda2ece6f18a78900b36e454a85111a921ad45448a9d178a1a3c402864f14c22ecc47288df0dda397c7224bb3953a1bb47238e4e900b36e454a868f0e2a14445e28bed1a921ad45448a9d17662a343ad8a7909e620143cb4d17904a23d25d9cd1715192016546885710ce2a4437685d900fe016c4eb8a1d100a395c73b48058bb2028404f89d7143a01745d9877309be183407180b714c21a344028e471179395618a88969bfb1ef43c44db99a9229e45e285110d6a2a243478cc497db14445f686bf1a932f143478a7d0b8a37f25f6ce55151236e45f6876d0a222f1438a805900ba1a3c36f85d911a239943b68613143a020453c85050f6221c46a44e658eda016c02e85490d1a3a9c1f68e2517ea215272aca79178a144435a8a7d1c83171470bc68f1b6938561f688d09b7314445e2868f14f2385454486b51b7138563f28a951c2a2a74417805b00ba215453c87bb17da1db4288807f00b2275c50e87170b5e1b7c2ec8e7710ae223270aca79178a144434786bf1b7337ac53e4d49952a33163768e0c97db14445488bed0f761f9454a8a790eba207c66286bf19f229f2662c81f19ba2a725f6cbed0d1e331454e88e71a92248c7204d4995222fb46628a9d152a208466ec68f11e933165e285110d1e1ae454488e7122a2a543768e14985f2a446dc88f497db362469e4bc58a221c5403e89d7143a2a042ef8d99153233746178649178a18f45f688d119da0e046628d49151a1ed43f28e9e9a93144466e8a811b322a6461786490bbe2fb44688a1d0e2a2f1431e807d19da275c6628a910ec6))) (q (q (ReplayFast.packedGroup 6 0x2a14009800f002226ea80bc5f306c5405619888c89d7b31c42e28ebc9fe70f044754ebd8d2219942c28ffa982b2de4566822b1fe51de63bc8c15162a2c3c58986911d79404e30c861b201606bc46481630666404649c8974a01f06b4056817f02c5403641482c29ffb0efc4744c159f9e30545708abd15ce27845138a6715ca2b8c34885c70bea199c33284d709b213440ae81610c32161480588c9067a24e47fe89af129a1f0c29988291479402e3ad87611ff930561988fcf182a2b1c5a38b551fa208ac5918b490b9a28ec4fa89f714fa23243ad875f0ec21d745a790070d1e199c3328161127226bc30c90098b0a3ff429987db09aa15643c85007920e242c2148ba89fdf14343904c159fde171c60a8acd0d2217d426b8ac49fef0d0c12b4c158456171c7e78ff7182a3fcc5bc500397ca131c2bc8577120d3fce5438a01148e0cc4464875f0ec2400c1c788e90f763fcc59d4ff19fe21e42802c81d120d400e19883611a92036406883f9080624e4485894d0d1e3fa27fdc7610ebe1d6c01b85f51b16135c0688ffaa00307747ffc93d12f9305634885c70662232460a85f51b1619943ad875f0ec2135c0688ffd0c31265e0ee8533132e25f27fec0370b0a3fee27c8ff9800e26aa7fbc5c716b21a442fa8ff589ae2cda7f7cb6515962dbc5ab822b0b8a3fbc1c788e90f762ce47f9c4d70f2217d47f8c81d0d1e241a7f7c5c504562a0c52189fd1fdb0cc446483611a921d7c3b080d901a2100c49889491fd71a8c7f4c4d90be93f9e2998fe5927226ba3bccfcf0ef13f8e2018bae8ef31de45a98a1116ee2b5452b8b6d163a2bbc34885c71fc30cc47efcfd1119217dc3af87610cce1c8c053818101ae24c40af897903b91de63bc8fdd9ace2b027edc97317391de66b38acd158e2af45648acb0662173434888c90bea1de446a4fd991b23f5e7eb83b307522af27ebcac3075a2b727eac8d907433f541d083ad15b13f5655e8397157d3f4e1e586669fa30fec52c4fcf9f9e2d9437a8b589f9f1b9c3768b569f9b0cdc1b44297852e205a7e5c60d096a18e27e4cb770d2a2db27e3cfaf098218e27e2cac30faa2cba779c2a51de53f0e5088b7714ae2a5c5c48ab90e461c840eb81d11f8316b42d38bbe9a532b345618d29153d3efe07e861e9f7b20945814fbb85f20bf410e4fb9849e1ee27dbc2a51e9620527dacf4b10253ece0468595103629341534fb18b3216542634faf807e00ec31c4fad83b61c92689c7631a253eae5b9869516d13ea621c844515e93e9e0e181769f4b39947d1c8250f113e864e88f9f8eba1e227cec82f104a2e0a7cdc5af008614827ccc70d0b3a1c4404481c7110a1e9c31c470f81121c4a386c70f01161c327cbc08701061c4a7cac8a1114e204a7c9c5db0ee623427c8c1c7023d3e3e0e381249f1b1dbc3d84be997d22dca7c5c09b00953e26306860b0aee1b6c0cf8f878096055a7c2cf85157e0e6c54f4f8587620e645514f7d905e3df27bdc7730eea006a520ca411ef623d27c1cf810db618227c0c60d034618227bfc119070d3df67268f7b91ee101c573869515c93de616288149eef26ec34a8a1a9eeb12dc26e8e9c9ee71fac3d94f71869600ec01e838a9edf019c0bb4f6d807e00f43dc46178c2e0db274ec813149a2152672caa1077e2b62671c22b181531f62ec85490a8219c452ec4df0c11290652088f494b30cc41d28dfa94ab10dc1cc846e94a315242634a4d90260b2c40d4a4983b60ec423b4a45866e10dc1cc8bcc94832c5434a8b12947b08a46024a398ede339251ac76f19c528c62f08e9c8037283c00d4a2d93f628d2514c9f7146128964f78a2c9443279c5144a1d942e289250dca031441282e5098a1c93a3282c50d49cd93e627324e5c9e3139527264ed89c8938f281c4e349c593be27124e0c9eb138126ee4ff89ba9363113c63e408f93ae023a4d0c9d71361266e4ea89a08073009c01c402f939e00ba119c01d133500ae01582328097009c02540478126011a022c093008901260498048808f00c4023404580620112024c0310091023e4e8808e8027004c04740118022023a007c00f011d006e52a801a946b290400d4a31947a006a516ca35003528a6516801a944b297400d4a219492006a50eca590035286e528801a939b28e400d49cb9452006a4e4ca210035271e526801a938b289400d49c19462006a4ddca45003526c650e801a9343286c00d4085810a006a041c083003500fe01f801a807b00f400d40398072006a017c02f0035266e4e6801a810f021c00d403b8076006a02bc9a100ad001e4d08006928f26844a349679382259a03dc9c500f524f64e2893c9277271449d4997938a26c24c5c9c5132d24e64e389389313271c4cd497f938e25fa4b6c9c712d9258e4e38962928b271c4a24983939626ea4b4c9cb131525864e5896092b727244c449539392260a4a7c9c912d101ee4ad807a80af254c02b494d929a015a49ec94f00ad001e49e8006927724ec00349399272001a5fcc77517f13dae3ae8c0097fb0e545fe4ec78f823b1a672c01319c9336648e8cd899c7004c6714bdd80662f725edc03517b53bae46c8b76990f02746434edb807e3b6a70dc0c31c3539d63e38e749d3b004c74e4e358bce38d2669c91d19a51f1642c87c48f431d8c3d04ed9807e3b62766c3431dd5) (ReplayFast.packedGroup 6 0x295c54b8b31171224444a686d31dae24e419181fd0516082c118823b05ae2c1c156808908aa07d424e50bd8fb2235a85dc22b217135060218d40a1731e3470e8360a16f175c32190b5822618da859c7692163174c46450af83ba1ca2856c241047a2e7a855c3fb06bd42a62d088bca14f190c30450a5971a0eb446b87e31689428e6b38abca1431a4c84fc5a90e4142761d688d6a13740fc598509982260e1a84bc403212b089c1ae4a49862a2922849cb21077a2bda848cb830b5e2cfa847c9ad12913bae1d68eeaa11b33dc1e9508b96be42267068b36a10f3ea47e65085834a1b5a841caa71b0e2c8a840c5c50c31361e06b8d86a0ff1a44706507da0ee2c2283dcc2b11ce2ccc327843920f30fec7b48abaa0ef11141c9907584863f32839cd01168941c68168aa0a0df340456f506d862a0e94237506b878223ba834c3931799419e1fd835f07aa3da4238817f014e06ac0b280dd12c625d2832c95f01b9418e2cd8504a0c336fc582505f96422cfc4f98a79203941765038a8d165640745bd505b8fc62352793c007126226ac4af84f91c1a1a5c3498f27044e2522820cad30fbb1f74562477986162252175c3c90ef20bac8208af120b32e3482bcfe515ad41068208b6115923f945715041a082415655e90539ace2bba820d041209a41465658fe516d9413e2248447177d4136198904b8b9a2322824c8cd070d411e5b4901d208b3f4459350418eba410453289df15aa2b4480e8fd8a0833f4482090439fca2cc2820c75d1fca40fe5098a99203a2e1281ecacd20632ddc7f2c3ad11b10bae2f58fcf05d627ec5b18ac913f22a0453f8a3f16ae2b8c5ac8fd104560cc4592901d16ba1d7446485d50ba63f9457d844507260da41b58d4906c208ec2028403127224c44a6895f0d26037409487229fcb1d74592822b14fe27e41de902d11d22ab43dd83ab1fca2cda7f1c2791fc609f2810cb5f077a3b8c5ad42eb8bd60bac4fe8a4313fe2b2c5428ae516de3f441158331164e40745b4875d1192173c2e8902115fa11141c9836906d635241b0823b01fa1014815c0dd12762592810c75d164e08ac54189fd077a40b44748aaf16721eec806c3ab1fcb010c6d3878b1a9209e413e8827105210147f1c2dd17772eec18d4ee38fca23a21e5c8eb077a0efc55342eb8b9a234c81083cb05d62bc452d8a9b142a2b5c198822b1fa22ccc464861b0ebe1d847f286970d263f8c8168aba85d710d42e6902b157a27845138a671dc6232430c861b065a0cf419b833f15b2403449c89af2062199439086670b0a15540ae82eb129a14cc7878adca0632784513900d1272299c34b869305d6253456e8f0f060a2baa806c4eb15bd3c3e11483fd061e0a1480643058d1e242c48383f9103a20fc57687d5062a3c3c23942eb81e6299c5138a6913c2278c80e83bd205a2bac1c48aa1046e03ec56f84eb09de24e44ac894d060a21ac14482eaa057173419888c9206208ac3b0875f0b9a234c1e48fd11fca1a5c34986190c36409401b8c271fc640ac22e8aa72077193c81cc3bf11d540ae3ae902d20550f2e2e683cb157a27845138a6715e23b8c81c88c90c360cb419b80f315b20e1c1c783bd19ca2b7407d81db0e4e1bac238847507fa0c244aa87230aba06444a45039888a10e456c8add077a232430d832d01e60e1a81ac7e515d13b8e5338a2714d227844f185cd118a1d7c3b0875d15d6407456e84390c3240d43478ee31dae1994390866703b20abc2aa903782c22eba81aca67144e2784485890707f2207441f83d507a62bb40af81611dde24e42c382e512b10f2e2e6833107962b5c46490319446277c4ee8a65066217ac3af87610eba2b4480e8ac308720fec1ea8f6902ba058454f89310c9e257c47580dd20130e3c1af43cb86621734469822b079640c44648fe58eba1d843af875b0b9a186430d86670cca00dc61381611fca4022818c3310b9a232434986970d1e08ac2e6875f0ec240c452d8a9b142a3f44599902d1576186c7f1c3ab01ee3f8c6a4503388062532818c7610ebe08ac19885cd11a6186430d8037184e242c1fc83631a920f5405283930756057c49a902f92d60412816c64f1fe540ae55a8a6113b640721e5c3310b9a0f2c464502392c62532793c3310d2e1a4c4a4840306c6352405283ab01b90f2e11583310b9a1d6c3af87612046296c54d8a1517023f442228b3316120ef447588e90c9e1eec3f28b4515762e2c2d783ab1a920d841fc84030796032c7938931080a199c2b28948a053073424f50238ec21d7c11583310b9a17ac811866702ba05841e583631a9200841c783ab11d60374327895f143e24c2811c5cd20461862813c5af0a41408e3ae9027088e11247e883310b9a408c30d5027888a3ea48138b02a047139c01b86930d2e1a3c3ae87610ebe08ac46980f3184e40a48129023165a241c485881d107e0fe45978fc506c6223c0528311175d408e1de902311d20e2c1c382fd0f523fda814c8d3184e03cc27380370eba1d843af88570b0e408c539893f173a26cc49a8533015a19b2811c75b0eb235ac8118a07203a3992813c9e714da4072812c099012a1c9a811cecd1ad60ef41c388cf068a36e44858f6d2006311a810cb7914062a245668ae71fa20cc4594901d16e6407e3ae88c8a03b401c36986d120372ea46238908a033)) (q (ReplayFast.packedGroup 6 0x7340978435088a126c1de8b08825f032456b8a9d039a04bc55d864f07823e1a83dca1515361c8c393855d137f015c4df86b2825f0cc40e6812f02520dac584907b077a1eec250830304f90bae1758fe79fce2b1a80dc43907f60cc41af83d508de3da423880a702fe0c2406e896312b13b9648589071dca1a1a804ce69169d3f9e4fb8a7d04563f445918cd316a21f546d38b4f1b9f401c36186c520350bae19883c90d7e242c60a82eb1b9d3b9e2ca8e469b9f1afc485890705aa0fe41e480591b9e10ac6798d6b02b20f5260ac6bf1216241c16a85d91b723b9c60a81a100d62f943458e4f816e3e9a60ac2d50bb21afc6dc860f0af2137c03584b71c9d0bae1fc86411d6e23ac161c0c920110ab615682eb05862af24dac7e315bd0b0e5708ae715ca1b9c5338a2713c20b0c60a43cd89ae2b7a161c33f067a1a442e385f50cce199439084d109b2135c1e8815d079a160449889b512920b1c114883306220b0a60ac6e7144e278434885c7119217d43af87610eba199c332872109b205842c08fe685d70bac60a903ca19f1a647f450cd90e21ec260ac2ad05d62d2c5b285c71829432e5b8885f16e9431e1fc890a987308ac7f649b38d22171c68242eb855a0bac61c90c71365432635386a31779425e1989096a18f3f9461c50c586c23f8646185f10f1926ce4d98b5516de1b9c34885c7142a296c7f04fdf8442089c6a74e27973a02b449a49ff8c7218dc28084fd0e22022412b49b3866227fc5a98a1114ae2db42e386910dce3f7a003c16102be12c47e8875d0ec224d4003897b1366077439285550b0214ca4ffce270dce27fa713ce2713ff27fc5a4509d8d1e383284dc5c90b9624c282fc6a3213d27fe54289ff1fa22c9c82f88c30eba2da4803868f1a0a2abc841c6491fe5417e1158b3920bb1f6c603500d9c1a2ada713cfd1201a389c1c783ab11d619245558aa91ec7171c3488db49c4f08ac1988d4907f23d8c4648e270b8e411e3ed8b349ec73524201840506620d8461288c30ec21d7c7b18649204a420c82380d720b9411e8128a7d13ee28ec5a78aab166a401c065868f12721c842d4894c9ec71d6c461833106c230944758f6301ae411c1e08a5f20bb287c7f65047918629cc5198fec9ec729f44fb8b23169e2d348038c8d0d1e3d8c5a84e279c4e1e2a806cfd104560cc43ae88c90b8e27d453d90470c922aac59a87db20193f8e6a4840508063f8a823cfd1164608ac47388eb0f760ef46d38af916a241dc3f28b4c98732b1c56585c70d221b9c61c8ad50bea23543908513158930e65658ac70d22171c61c8ac320ba23ac1e09046a0bb1924823c5f7206b035c54f4c398dce288c4ee83310c2610e41fd88c907aa0f4c3328f6902c2057c10484b1153e24d4324896b11d6041c1c783bf06d62afa156c2eb055a2de45668ae720622b345448a030c8223ac8608c3916e64074760cfd1165130e63dd838f0c820cc4566822b0bae1d7485c42ad85d60ab455e89e314d22bc45728c3915d6407456e84391d822bbc7f7c7d91d093b0632088eb21820e3c3dd8ec103b633947cccfcd04862ba46468adf15da0c5452a83f9121220746b74ec18c8223ac1c78a6908ea11c418a83f91d822bb261ccabd1872414a787c5d5127130e63738a67144e27842eb864111d643041c78c3904463c3c56e902d077a2a8456c8337088a0dac7e690b301e603e407a8243047e24e431c8ae912b2139c646852d10d2162456f85af15d930e686087bb0c821d742eb8da70f1a2bb426487e50c122ba456f868f1fde30e2787c6e71e1e10e43dd838f1f320cdc67281db08ea0c5412d8aed1a2640d27ccc223071e1d745338a2713c2232485985d512723e64237847104b6076c1b48ce49f331d741ff894d104e1a4c29487fb079e19a2156c2eb055a431c7f28f98938727bc53a8b2d1212242c3698ba8907b20f402b89c29f33411c7e88f990f761f6c82f909ca08f1b9c4ff8a85208e2dba7ccc22b066243147cc8b8d1702190464688eb168a2e2c1c785af0e421a3c5eb8eb69f333f4484d8fd120ba08ac1988641218232347cc88ea89f7129427d4f99871e19042eb90b906c21d640648eb70c1a1b4426f8019096a3f2c67f81c71f321c443dc808d06f60952862cfd120ee43145c68b331612190461150c59fa2426c3ad822b0662175c32090c511d5431e15683310bd60bac56b8a6513be2b2c568901d158610e41fd83d507a63da40ae8161153e190c8638ad51fae34a669488d6a18f2a7c1fd833111d60e3c1df846f1a920d7c55f82b705be089406e8985851e263c4b242ad85d60ab456589850f76430456a8d298fae2b124c2c8d515aa19044758985159e323456290c315a526161c786410eba288c4ee83310bae219c60d85d50ba642e46898797044a139c49a8639130a03cc754838f157e09241de83bf05ba2b0c1fd8d28a0fb0a2c10542ad85d60ab483e87bb0fb242768608b8ca0fb3f44599822b1b4e2e2c84e8b8d0c8232344758b81077a41f2862c38f2171430e40f8d2a855b3f9415687bb21821f6c5a150c18c82239a85fca8b14962efa156cfe50456369c7e8875d066223243c684a9217e0d8405582aca17f0e3c62c8a1315322cc46308b88855b08ac3ae878d004a1e2c4148827103a1fb419885d7079242e46a486410c860fe42028a131532) (ReplayFast.packedGroup 6 0x393e2e580d10bed133e2e484cf0be9336605683d4931343541dcd09721c60cc4612843907f6325c23783d507a635241af830904d6080406888d502ca295c1aac97512ee24e44c782e5051d056e1aa8ac280e70cc40ad8073071e0e4c1d283ab07720cc40ad83ab0726262466c86ed1b96393a71cc90517920b3c24c4dcb94da298471c8a8099b30e4c1d58989071e3a9c48583f904560d8c0648cd9013602745368a61029a38e46e54ea7875626244028e4f8456336640e90df19b21e443c584d70eba27cc5d48b3e9a2b2d748418ab49313242448384270d1e20145e48009001600344ed908313e637ac51643b995ea393c4748b2516421bb42e287bb13da232430c84ef0456135c7f88ffa80e7056c1e48073045626247f686e10dda41ec1dc88051a2a2a0454a85df1d561a1c75388d087730cc41e490f9077227ec8418e1113b50ee686f8cd31c222ea45e486c310ae439c42d8b5d0d862f245d483b9156941ee198907a9fdb3fb440290f9a1f2242a7f6c15b21f6207486f8331184a33643c588c30eba40947f689cf1752293a87bc76d102926261e490f702b608ac4c490faa1fb27bc6518ba91fb526266a483f907f6262448550fb921243e61fc8d48a1ef016402d88050856242a87ac85f165530360b28c0d051d439e0308ab707722d7a7edcb2d10b62cba039c15b00e61bcc8738fdaa1e71d745ae50f187820ef45514fdb9a920fe4484881d07f6242c40289890d8a0cc484b90e3184a33643c5875d21e2273c4ea8fdaa1e320746698ba91706293c547898aa1df19244ed50eda1be241424d8499059e22ac1938bc9011227ec32481f4a1cf08ac0ad50df8d8a334283dc909120e0fe4213880506be2f2406b902f93f6420c4ed4e278bbe3b92039c15b0662309484b8e2700da01cc2248c97045635241fc890b1212201440e89891fb733643c588c31fd9393e55386490795389e0ad907b02b63f448718331184a242c484868f100a262411583611c4e336666c8cca9c4f035c40e879109b2319681290010e45262e447888d06163f024c4c81d0d8a27bc5d48ca3165a2cbc3ae822b0faa1e2a172c5c905631da4464415b94ca277c0ad86e10dda2b242ef8ee50d1e0ac41c788eb0c922a7c7048ac4856329944ef815b0dc21bb456485df1dca2f2436286c307920b9442b891305622b0c1fd83b90b0f3da454f43b98bbe192431b8635022204340bb868d0b2612f42a68faf17521dd414d881485cb277c532865b14c62774511815b0de61b843768ac90bbe3b945e482af0a4e2b0c3618c471212211c568875d103a262c3c590e321bd056e51189dd14c60cc40ad82b1158610e41fd83d507a63da41728a9f06aa0e3c72788eb0c922b242e288c90c32186c1048587095e389a1aac3fb0872288c4ee8a630cb6352464b822d0a4d0ac64ef8a6519a62b4c42d90e682b7277c5328331056211240ad82af080608b45e483d31a920a147278ad1200e2b0a0adcc65071e35fc53289df056211246328e4f1586334c569807513ba298c469833121b20d541ea83d302b606bc7ed8949129a0d8c6d3895b1312035c14783b904060dc21aac9df14ca0fe41aa890b1212369c3628ba915a1393e1c7833107f60e9c1ea8a9f035e23ac3248dc915913196158844913be299464b8ac319a6332c53289df19a62b4c87183311fb635246d383f918ca2b4264bc3fb03a611c2158c9df14ca234c198865b192e014c15784031792241c1168d4906c6034406b8e4f050a0ac4568883f1995393e1eb83d302ca111421c897513120ee2158c81d05620a144478ad1107e2b4a64bd02f0f76325c4c5ca2313be27745328a630cb6149c5618cd31995149e871833108720fec727846f07aa0f4c6a4835f00f2029c100816512ea25dc49c898b127a134418c86a30a4e20c42d68566a05f277c532902f0d4e43945618cd315a643ae7068ac4a1d3171446450e583b21c8a817c9df14ca196c81790e51586334c5698da721cf373c56850e593ba298c198843907f60f541b180a702ca25dc49e905f158940be872838f13ba298c198835906aa3f6c5618439074e0e441ea8a9f11d6192456485c51b16186c86480ad205d43964ef8a6521c6437c6a483f9121624243628ba919462b446d38ad2a1c70cc420290e181b20d7a86fca2313ba298c198865b1fb62b0c21c83fb1c9e0d7c1ea83d300f20344100816512ee263c49e8d4d051d3f6e51189df13ba29945318cd315a6089486c8949129a426c464875f0eba1e0449c8ad101a2401c34785fa9c9f0cc421c83fb07aa0f4c1af846f014e059416d8fda825f0ab40978e4f20b143760de849ca1b7004c007803c92d325cc4b4828f07ae029c0b24fe78086148a727ce4f1fcd436641885ad1119434e0ee87249c9f176435f8db91c9e434c1d683a515322cc481f8cd31712435e11587d51b4d434e8698e4ea1ab236459850d38d7e242c83dc3f91d5308ac6a44e4f8d7e242c48385d91b720f245328ad51dca23647eb82eb8852311c5f285790d16393c307412f855a196c1758b5515ae41ec09786e10dda2d8c3208bff11d603cc198906716660ef47548b08a0f70e4c1d2907aa1a32e2c42f8b80a0cf0cc421c9066825f2d5456b8fd1025e0e4c83dc3ab16122aec32783ca825f2b5c5aa8fd1166608ac1988d4906c20fe4202840320f6)))) (q (q (q (ReplayFast.packedGroup 6 0x4da810d021164944662b485baa22f28cc51d902d143d44560898152a223394c79f868f0d524442889cb530bb2182a888d1030662309484b893d12ca101c1af80c9177a111c22488d916a6295c2ec8b9d0de2182c30784c91686168c88780cb00864404274851aa21f2d4c06e8ab901560294321861b16c1440e46c8a96a203352484b90ed84422eba854c5d1015a186a818c331212e0d7c49e80a712ee0592182c1dd0dd50a061988073080e0c141568a01150e2b3481e828100ea42a46714281a07a2b345448a871402196c198840721da0b648188393074a0eac57f8b291562420c5ac85c511921d6472988f707aa0f4c35686af103a1fcc13f8281127a2dcc5da8977102a059440c80a30b2e286c1a18e0b002140c65438a01206143b681e8acd150e280432d8331080e40c4854c3a507562ca4558908316b217144648e5311ee0f4c35686af0fe6082415a895113220a3a851c0d106c540c6198840721c6425c72983d50d5a38a44b88948a05303641b14f998bbe192485a4e298662438c1af80d102c90c160398449088e10e418282ad159a2ca46bf83ab1562420c5ac85c5080e394c35686af1c511bee37d861a9c532d645438a01148e23dc41d894912aa2cec713c4ef099d35fe6718acc8e3b20dc188888e899f1bec30c43cd907620e45d74305860a0ab45664305a0620ab63528e5284d325542678b9c80e70f24156807314d22bc41348c1515c10bae35f8907121617641758ee484d32bc45738abd0792428c5778e2704d20e3c6bf83cd15ba0ec41cc8aa115b23ff40ad8ae30dda171456f84d70bea1864347830509e6242c4838ae91da60b543f28850879b29a44f18ccf19a6373c40e8aed15d6216c8818267111d09a68768269079a2b747148ae30e3a2a840ed8723205211c2714c5c521da09a41e68add14ce289c4f0861909ce38a442b8f99044608a48548aed062a219442d846f08ea2bac1ff81d3060a3f0439050a994d2278c8808909120e1a3c5e48721059a42a2880ca67144e29a44f089e3103a20fc6518aeb02fa1d746a687891192252426891009f33215c56e8f9915da0c546d3885f04ea2bac5748237221b1db43dc4e298b8a186456e8a67144e27847148aed1f32088c114910d1212241c1fc868f08e211bc3908daf03a60764184858309b22efa886ca67144e29a44f089e3103a20fc6518aeb02fa1d746a687f712921e2446484a722030cfc4984e29862a38a47774f999f32241c40e883f2201442e3ae8aea9f331a3c7f68ade8e3b056c3248f9915b10f3653489e3199e373c40e8aeb0eba0f343c4426994d2278c37086ed15c6177c77286c504d22b7438e8aa103b629a44f1847508e20c541fc8aed19462422884caed10be2ba2883caeb10b62bb238ec5df02b6192456c8637066e38ba134ca6913c61b843768ae30bbe3b945e482af0de6299c51389e1199e334c6e79083103a2bb45758aa110b6440c446898b111e09a438e910581aa04ea876c7db15bd40a634790c69eb33d642dd4e2794ce289c53489e113c62b9c55e84350892111421c8ad915ba0ef46158ccf19a6373c47587bb103a2bb4575885b1c4e369c114898b111e1a9c18190290e45389e4f18a69199e2b9c37086ed15c643b471344cf9292133c49a510394d2278c6678dcf103a44067348aea86af1bb46e44073855a01cc5bc8acd06ae3b0287fcb7110ce2dca1abca89140608ac6698ccf1b9e2dd440e8b730faa39a2097cb7510b62dca039c12f00e62b5c1ab8c29157543ee21c85f0a1cf432468285c90b9624d2614c22b1851435637690338b8a36fa614c3ab01ae30a2753c213054d0d5e56b8ea707260eb41d28b8d16660d5c5848331210630ac5b185c5168a08ac1b180d901a2135c3dd8a151536296c4648fed0f221d843ad875f0d462e0449c87e5129a20cc5c5435795ae3a9c1d68b8d074a2ccc1ab908316c617146d0cda116893a9e56b8ea71fe33f445994ea795ae23645c6908316c6171450a8a9b14b630e2039c12f00e60ab22f8c3fb1ed1056e324903880e701cc0ad85f114ca277c56a8fd719a6243674a8ad28be3056c1c7807307260eb41d283ab166243545838ab90456439c2f8890d16c138e62ef90f904a218f438490da8be32a5c52b8a991426284419885c50c36232430c875d0ec21d7c5c28e390be201dc0d780ff1ff60f5449c86a70d4640ca71cc5c500f23fc47fd4cd986622ef449a840319b117c6464875f0eb62a5c52b8a99160e17c4753845508ae15fc74f490d822638e47c58b4309ae1f6c6038fed0f22230c347881d0bf22434064847d0299439e37086ed16c2177c089863d09ce439c5a150f984a2140c86d50e78fb6135c7f687190a31435619884350892111c2f8cb07157217c41158a9714ae2a645098e3916c2171430d861911921d743ad875f170a3a9c2c187211fe31a3c8034ea7927e25644d5896d020a03446d084f89c732a6450981131fe20e1c1c5870b0e120d0c11b90db19a6094c5c48c9516fd17c654c8a130dc21bb45b085df1dca38e4667415b80e6056c75388d90be141ee049809704f93fc62ef8a9914262d0c772868f1fd917c611585f09fdb135c3ed85f51186301a2f8ca9714ae2a645098a11066230e42f883609d5712ac4644ea791b22b522f8c8c30be21e3c40e8cce82b701cc32d898902b5) (ReplayFast.packedGroup 6 0x157c7ff51438dda450c57190831541451634786e10dda1c6c571864117fe3adc47580f301920e3c09f8135154128f641d8a3ca2871b843768ae30c822ffc47580f3071e44f456e83bd1cb22b6289ec439227945060849054a27b10046c2513994d2003c009801113953ce655e8ae70d4a23d447c840b08123ce289bc1ad03b93ce65338a2713c22b7c7f684d71072088c6a785f4932f12c4391872103ba16044bc89970ed624c2084c10900e644f489c83ab075a0e4c08480731e722d9457f8b77156240ec89b8b4a9e7344e41d58393021201cc79c91410f062bf481d8aaea28344e41d68073021244fa4ffc5d702260e2c1c38343068a27fc7b849978bea1c8c390855b132d3cbe3528f2ea27f3f247295139821201cc89c913d959a44ee3c18acaa273338c03951378d36394a897c5d70c193ce61568b490f071a5472946b1835e02b40b2451b973a168c277851b0f06148228dc5a309de146a140c75b0f861e32084c2810cb601cc0848acd16961ac489783ad074a0eac5bb8f39165144be5438a010662101c72988f70aca425c895c12d222f06141ea46b1969610e459486b1075a0eac5bb8f39a05a2ac2358c43916522d2c5438a0111b22ddc8168ab10662101c72988f70aca425c79c812d8d6224f44de41098502196c1988073080e04240968ac714c6277488b838f225e394c79f88f707aa0f4c35482b5129a24f44b189770f0a2b548998a9f074e0e545618abf185623ac3208ac9158a42a40b281af0356187c39384f30b5e44aa899c64f11d51e161d7878511a944c600889c48f0b44c406e8784a263029c3c2c78506c544be1c786ed1592443c62c8ad4a21f0e841d7910f153d445e4ee8a630662101c79f8d4906be394c1ea83d30566080405386a912a224f44c8897702ca351c03a828e825b0cc4203812d22620e3c1c983ad074a0eac89983d507a6196c19884071ca63cfc47b868f0d520ad4256911711d6193c88f902513b244ba256c65b160e284452b8a9716622ae44a6893d12c625dc89b84ad16c144de54c8a130bb242dc4a58e9f8e161c2422a8e9ea26b004450551338dda1e6c88f88ea8f372c1c3cd8ab8a26304b432d8f3f12c2440e79f8331080e394c47b86a9212e3c6c6128d4906be0f541e98221014e40945de894d12a244c278dce530d1e0cc420386ed184a2fd453f8f1b1d6d2fd679f912c92c3258432d8331080e394c47b86a9212e440c5fa9132a26340c44db8963132244c25fad12d14222fd44f249618cb60cc42038e5311ee1aa484b910312c244ce6128d4906be0f541e98bbd129224f411080a7206226dc4ad8965226301d403b81af0356037414788210e4e04e402182c692c3394c37086ed0e3644b464089f9216e2762096c65b0662101c4fa8a7b147604b44b083a507562c8c5559083168e1bb47298f3f11ee0f54354883b225f252449e894d12e22594256d0a901ba05941b181af0442187c30d84ad1271258653d89f50cb60cc420389611e7e394c1ea86a9206206bc0d5813900862cd2896c6f30662101c72986a920620f524b0ca7b13ea0cc420389610dda425c1af8e531e7e449c3549023a04603724b0caab0cb62d1c8419067164504b67f28b5282130a040398449088a111c21c8109158e2afc561896115aa0ef461588eb205a190454f8ac9158a44b479f8a2314c604b48978b9ca13f1aa484f412d8dda1eec27785a30a4204b430f512d9446298c1988407225a2e7479c912f93ba298c2038e5311ee1aa441d8bbca25b1bb43dd84ef0b460d7c290812b0c3d44ae56987e5159d258646c838f075e111421c86eb888e112421a8ac7157e2a7c88785d91446277c4ee8a630662101c7298f3f11ee1a3c354894b15921bac4b08bbd057e44aa4a5c643129544a656787cb1589449630f8619015e0412887c6e10dda42dc5644109850201cc084910f224a11141d591291f5240b455151298872445c1e5864f223e44a4554512b86c6449c06e51298dda276452f8439088e11242038e531e7e23dc354883b177a4472892c109075610e45918aab210644945a35127814a174430d51258dda10e42228a7b13ea445c2238449080e394c79f88f70d5220ec5de86eb92d625ec5ce81dd0e4e1bac2c185d1020a187a891c86716fd443e0398281021240861d683ab16a611145838ab90f3610e422384490662101c7298f3f0d1e1aa41d583ad152e295c5089021168644744b08bbd221e44861138362a23b25ec5ce81dd2227168c3935021875a2d4c2ec8a9714ae284488980c90c122d0c1b184c904de089c1368bbd0a46168c5ce494b82260e1c62b838b06860d1430484b500791e6e37086ed216e2d82084c109222109c60648eb6821310e4222810914e629ec53583bd11d6190453f86ed2049042621c8445086a196c88e8109006600c401a8a33145604e41de81cd093e23a418187bb04f50426203833106be032c79c80c9212e35246128439088e11142248e5311ee1aa4818910107ae309479c86a912922554378895b127a25bc347822122360a3c464894b10421fd42e784ad0212162438f85a30272097c138879b166a3adc8108afaa23b196c88e511f8c82193c556511d880e3524110833106be425c61284470892394c79f88f70d5240c44a4893d12b6259406e80ab11920f5c88dc7f3051d11ae010801f08d6)) (q (ReplayFast.packedGroup 6 0x45bc7c58487890e05522d6c4670b5a2db24dfc69722fd259e3ae8b848b5b0cc42e688c90f262a5c52b8a110c36186425785ad07262d0c2d790a1231213bc39381ad03ba25e44bd894f12aa0414223800519b116b62e686190c36425c6f682390d262ef44bd89a9060a13e42d791370e4d0c1603b830484731c8c39081ad03ba16b47ff412996da2b5403990fb1662247411c8b7f06620eac29590971712217c09485d70f92259a094cb890f922a5c52b8a1116c2173430d88c901ee03ec3b38765025224c418589490b5a225211ccb8915aa2db42f583310f2633a411c85d712cf2d0c3eec3ab0b5e3f9c39084c90d1e183c3b4c0c91bb108e65c483ab212e14ac54b8a5714220cc45b085cd0c36232430c80f701f612bc094807906163c9c110823904e904a65c483ab024e2a5c52b8a111f863f043498727129204a43b4893084c3415c12f8c630bd601cc7f28acb0fba098228ec5990e2109861988ad3123a2b0c7eb843907f634341ea83d308de0d7c15b815d02c20b6c18c80dd12ce266212fd0590bb2196c2f5833100e61afc8208ad51422295c54b8f731572455c598891d17120984583844507260dac1b480f3047e2d0c2d787e1137e2d843218c570c16182427380c90992147412f8360937f1f841c9909722ae040c6f6914720aa218c8b5426180e641042f5865b15aa455c598891d17123dcc55c83c922d22d844df8b7f0f92217c8c58b430b5e13cc44a82610f3d462e3e48a9714ae284432d85eb168616bc27990971bda451c39381ad0c3d455e1d29066937f2a5c5088ad50cb617ac4978b89230a455c5a185af1c1a225444683110aca26fc8c4c5af1c1a062c39351479316451c8c3c565137d455e1dd91691532176435f8db910ae216c8c38b8508ae1db48ab871311a20d0c7d94ded8662101479b8ded06bd461e54c85d90d7e36e442b885b22ea2e127b9c07320822a5c52b8a1115aa196c2f58331075614ac84b9067166224745c48f73160e11141b5836901f208fc7e08b430e421f847f38561137d3dce5c48ad50bb21afc6dc865b1ee62dfc3e4885f230d3dce5c48ad50bb21afc6dc865b079246147b9918797120eac84b852b024e2a5c52b8a99142217ac1989189230e262c40e890f07f2311c1ea8553206146265c48127152e284403a81d11f861c9c2d689be9ee72e242ec86bf1b72215c42d8f731709461e54b8a110bd6111c7e189bf0ac215946fa518599d22b52820cfe5208145a635f85d90c86182c07180e70c1236e485b8709022618e425a9169007d410665f88d51586247482051578d7e1764341917b0a8220048ab5183868646063ba88d0a2ff057433351758eda176435f826f22f623441a2834322ea3db28bec7e11fcd45ee3b685d90d7e23443418345068615247b64f738eda1764468834506863db42a48f72996f08dc65b51798086147a8bbd15f0d151f763ee88d4a2eb3ecc2a491738e2645c60e1868a9ee7206c52682a704a63dca869cfc121a545be32189fea2db07748b5c07b12f945a67d383430d1623443ba8e46a2cf1c9c2ae8722a2cb3f9c2b08720a2c7094c3dc51618a4a204a8afc195016e03a28aecbbd03ba16a4393515b832a183a8acc6e716da1bb45b086e10f362ae41c991418c8645028abcc47121d4556487881d131513ee021852109f6148a8a2c0370062409c51b51418bb21afc6dc86090c1633cc34180c9032a02dc0bb84b70ad60d7c045807d07f215345d4890e9e6f0cc479b50af960a42dc5af50718ec21d7c2b28baea0a31b9c8284f37880a3cda82ac1dd1f821c9a64dc6ed0dc21a3c7f283310792284c54c8ab916c2177c08986830d0e18f40ac8f13097a164c7c58507193634645988f3987f60f5268cc11307760534243826e99372a6450983c9086a10e413783bb16611da611083608a570cc42028d1884df177c089838707163b341a282531ee238e42808c4e84db09fc40a4109821204ce04c80950e51042637686e106623f945c68ab916c2177c089863d09ce2d0c084840501b2438c1b183a504de09b45988521123a16bc5c441099fa21bc43798fe5171a295c5988b43123a2e2443285af12aa25e4857407380e6042455e8ae71e722b840998ae50d2a41c482a4133821201cc79c8ae114ce289c4f08ae7157a196c8a090710d521aac8a2813315b20cdc2229153177a25244b8895b19360e7c1b58fcd01f203d4358823b047e0f541ec8931173a23cc147876910d214ac3fb4c9b866e11148a98aa10c9e326a8a9c40911ee450e15a83d299372a8422286ab0d52299c4f0894912e223ac19b838f07820dac56e86b1193506d63588eec82672b845338a2713c240ec550914311d223ac3dd864115c62b7c0219149229a2ef44a6896322a2454c5ce80fb03a206d409990a901bd454e3dd915315da16bc3bcc8650ef1454e3dd87e515d213cc4378c9ca2a311242238b9ca29b10248a5c83b11ed45262d184ef0a41450e1c783bd227a2b72838ca6713c223e447a8c6907f210242058add228641c48a48ae30e461c840e681d10abe2ef48a5914d15b2453e19b839f179d45365338a2718561eec56f8e0d0b462bb45ce87e515d21d6c27982410f39452e21a844509360ef456c514998d22b7432088eb071e0ef456c84451f9a090c5748c8d1c9a2bb2838d07115b9451e391872103ba) (ReplayFast.packedGroup 6 0x19045928b2104731bb42d78e0d230e223203cc3ab0d7e176432940558d7e01cc00389151232176432d85eb066201e402a915714ea2a9c57a864f0726182c06480e706be43f46ca405590ae176435f8db90cb617ac1e49157165e015442d885f0c9e2cb4595860b22f6039c0718c7d1f4e1a2a03cc85700e6001c48a891906620f2409383ab00f22cbc256805510b6217c57a8b2d16561db459080430b5e0da465b852080f3196c2f5915680ab08e45974053800e01cc21a8449088a111c21c807907560a0c5998b091576248c5c586eb00a601541dcc6e10dda0ee202ac913066201542028363031e25ca489c267126d01564b083ab1576193c50a8a9b14b60cc402a891292c30c4449bc9691129244e1d58abb0c9e2ccc50a8a9b14b60e3c7e088950e4a0c0c13381cd092e0fe41b180c90f0b3e2c0ab40558bb2196c2f5868f126e182c064830480a7285454d8a5b0cb617ac48988630f0a4544029805513061acc411ce0d16890a0e1d5838f0872112421a85d906620f2448c89150d7e27b47d48a7314662a9c59784ad0c9e182c0648283060a1ac41b183f9080a4552358c267112a16b62d78b20860b0cc42019120850729d44f7885710b60c1203cc073000e10e422285ad16662c24491807917161bac35886e10dda2d8c14190b715751ac621c8b331536296c84b8331184a111c22484350cb617ac358878512c2208c202835f12e7061c39289698b5e2d12411d097066230947e090d313162254392897b060607345de849710460fe41af8d49044225a24b0d0970662309479b8937a30e262a3c2ca9b14b610e4223844910c645444aa8979168a46248ae46b19536296c84b8331184a111c22485eb0a563f04358898b230e1c82375cb8b0fc22d12358ca9b14b6111c2248fc110c645445de8b450fc245922d6c439088e11242ec83311232245435f8fa9165e16b4553864f0ca71da430545ad8bb21afc2568a3314e6425c1988c250792049c2958fc10472262c40e890f07f20d7c064860f09923f9c59044ad8fc22c8211cc9ef0d7e176442b885b04710ee67cc8b62860b217c596917516550a0e491891900f22e2c5b1864119fe23b427387bb1f362d12130ceb722be33ca11cc85f165a2cac3b6917b11a20d141a18a251f66152434581c322be3adc3894109a2e21a0a03cc3bd12322c22003c007021201e45a982ad16ed01e60848007227e042456a800700e623c4495807907262ddc1d5879b0bd60e3c23384070662394c79f868f0d5208e48a984ad07a908e6084800715aa01e45bb85eb204101e65bb8079055a2d4a03ccb7715aa01e43c18b6c821304247758acc8213001c46c83ad0212089e1568ac6821323641d68073000e23c44958467227617ac1d689dd14c60e5c1d7838f080e0cc47298f3f11ee1aa4084915307aa25344b18784821317ac37540799e7e17ac8888960800f40f403983c900f2098456a8b8d16a6001c1c78393074a0eac5838b311572247411386ed20a2326c5b08109047216b2113cb8916a6089c55c8b3114ae2844198828316da171c34888c9137e19943338e4f02be265a141cb8916fe217c2d68b610b8a18642798b42844f2d4c1138b6d0d2238345a142278f262ae459883c90cb608e45b08b53044e1a9c06c8d8a84732a6450989a91d3e09ba113cab916a62a5c52b8a1115aa0cc45b085c50c32372446484af01e60ee418289730d6208e4201822707ae0d8c14189368473432411c43b98b5e3e2c3298caf0e4d001e03c807304c22d4c52b8a1115aa0cc487183b920a22db42e386911366232433280070ccd0ee6039807904c20cc456a8b8d16a6196c4c4891d077209ac55c86ed16c21b8454b8a5714220f241348b07193604242d689a982260eec2ef8a99142626a4137863d1c160e2422a90f884d31bc437990e3212e0cc42228369047608fc5ce90c91c9e09a24d4c113068a0d0c31e850114150ee656a8b530cb6262448e8b8906620ee45bf907710be2c1c1358ab90b5a26a45b045ad87762e2456a8b7f0f92044c3ad85df15321e5c3cc84e7046e18f41c4838b0e161c241a2834308aa16b24d4ca9714ae28442e28c38930b1ac41ea43b995aa2d4c32d8989123a2e24198826b15722d4c56a865b077226248719097152e2a645098a1106620f247c58b431c1a16bc34790c90e4e25ec0ee81a9089206b41b58b07077637245b085df04de346408984551e2638e434383890e120d141a185ad8026282a182c97b13520c1427c426b81ae3762130d04120ad04a62f3834511a101e61988073079217ac03c86e10dce04a456a8b8d16da455c2ec86bf16624564343891d024e457c5c4860f09922d0c12fc5af22f904a682b8c6300f21bb437386e106620f247f2910f153e2b2c8a08ac880f30cc4039825f04c22b545c68b6d025216b45bf9077160e01e41d28b31123a336203cd077160e2a5c52b8b8d0bd60cc484b8cd9123a2cc421c83fb192e406c1ea83d308de35241af807902ba0584110826b04b60374689898499b32ae45c487c910be3a5c46185cd0f2e2d842738e1e8b5b2b5403985ad123a3f4459845ad82522ae45098ad5066201cc1e4892f171216b45b085d70c8633647c58487160e11141b580f30c6e18e42cc8711037a1da40a744878c860eec089848722dd33663218a1315aa0e3c1c98b070226))) (q (q (ReplayFast.packedGroup 6 0x101c19883ab1e7e302c612835f212e394c88188f704420324065868f0d5211242238eb7204a40c44a483d712b6446c14788c91042294c5af85cf2201014e003833100e6014c56b8919158610e403d8ac704ce1b8437386ed15962b242ef85f1153e19247cc8637157e03cc1c8836a84cf246448a8ad304ce2b2c34890ea84cf2b0c21c90fb153e0cc41fd83d307aa288c4ee8a630cb6099c56482830c920e3c1c88abf1f32044c3858f8b0773054c0aa819b03ed0a0e19883fb08720f4c6a48c970566149a133c3fb0662171430c90a91b92232425781af041224d449c896b12ea04141c88e2880f7001c0298ad7079201ec37086e70dda2b2c56485d90d7e19045ff86870c1606fc05e915f01ce05da03dc5eb00a601cc0038ad712322b0c48a8ad31446277c4ee83c921f62a7c327807b1596099c55f83bf1f162b142d787dd1592175c85b89ff022618e422f851c84cf0cc41fd843907aa05840ae83d3072234c46a4835f05c2080c159828280f743ec54f864f06620fec21c83d502b217ac32d85d90d7e419c34586870c1618241c884b70b2a038c7238abf23062712029c00700e6014c03d8b5504ce3fc2134c3bf18f1099e4918b8b04ce2dbc37386911045099e4918b8b142a2a6c52d8267168a16bc3f0840315760ee4584839304d1100e19883ab01ae14ac7f38ccd06c2134c38d8fdf1a09099e2338a151536296c1988c2915760f042018f8b168a16bc3f08e0d20be225439386a706160c440e68bbd223a11240d68dc916c619240aa811304ce2c2227cc2371929121e0798dc888072aec50a8a9b14b60cc442b886310ca216c42f8b8717021db42438f8b168a16bc706905f0e4e1a9c0e6916d035a06ac6e483d507b22d8c201827f0c92254440d815513221524086828f03fa2872243c86510c62a6c52d844912aa25e43298b4480f7246448a807b04e61bac5918b270dce1a441aace0d164109ce7e88b2e80f7196c24383550dd60cc45918aa700f61b843768b250bbe3e6432486371f522bd4079826787260daa03dc33100f613e41c7839315ea1ac459085af0fc2383444a888d0d1e09cc133881d121e148c1fc90168d632a9c5198a7310c621947c58b210b5e383439386a7039a45b40d68dc9164a16b6089864902a913e65198a7313da0cc484b90e309f22c842d787e11c1a1c9c44a888d0d1e4324185881d223a243c0d583f907a913e65538a3314e627b443188650d623e2c59085af0e4e07340d68dc906d62c9457a826f8226192471b407b954e0cc41e48435089211142238fa9077e01ec2d68a3314e627b459087e11c1a22543538311122501ee5538a3314e629d44f7886310be01ec49f8b2b12de25f44d5826f164a17148928653119212bc27c4913a1924472358cb9d00f643244be90d286ab0cc45a88a53141a2cbc21c83fb074a325c237835f1a920f541e990970612029c11083551c51194e2d7872723120772243c33121f633d45914239902623fc3414053866217ac029823914b628545b78487166610e41fd83a51a920d7c84b83d307aa43ec237822102ba05841848282890f014c11c8b6f0dce285c00380730792248c5c586b11576193c1e08f8b168a16bc3ee8b63090e2c241c9822b0ca51f762e6861b0e4e03cc657465395760cc41b080c90ca51ac64918b8b0dce285454d8a5b0bd60cc45a280430b5e1f843ee8fe70a42170c2eb85dd0bb612945b18a1d09e6452430d81fd01ee3c9a256c3ab0a56425c5de42398bd6001c0398919122a08e425686b10dd710e41fd906c8d6317ac48c8915095a0cc459389ed14e62a9c373864f0d623ea457a839306d6425c7c58b210b5e08ac079833106c2352406480a5080a053c06e81cd12ca1c94349893c8d63193c3738919077e23b43dd86eb1f162c842d7888d0ca62074064822b0d620d8a375c64f077e29d41158f8b164216bc32980c901ce0d8c87e86b187f2427448746539dfe055a256c33116d6294c5068b2f08720fec1d2847108de0d7c6a483d507a6425c0ec8309014e0884141c0dd12be256c49890b3051d08e60398007122a246419883ab184a14ac84b90fb164e08e487d8b270dce2cbc5198a730756425c2958331184a2c8402185af0fc21f7439390a10a4222542eb81d1177a0c2c59284ef173908e6373891512322cbc5198a7310c6219459085af00f31c9c850805583a22efa029c0070bd60cc4039865b00a601548ab8b33124601e455d864f078208e4584839306d603cc7c5876902a508e65c58a151536196c2f583310dd60ee411c8961168a16bc706888d230e101488b42398772193c5c58a170bb2215c42d885f170e2e043b688d1168a0d141a18e0d1eda1a3c7ba860880f3176432d8331075614ac84b80791716285454d85eb0dd60a0c3208b6304722d12141c2830d1e2d1402185af1c1a148437086ed09ce33fc5b142838c1213245a285af1fcd01e65c58a151536296c42b886510c6216c42f8b8717021db403c8b0906d603cc07e80f916c62e743208bff177a154c63e8e9c80f317643b688d11716285c1a283430dd63db45a28549008616bc7f38bdf0a41015602985d90cb6001c2f5833100e6246448a86bf00aa455c59784ad00f22a9c327860b0c1203242648dd90d620d8c1fc890f103a37d203cc4ad14e627b432d85eb06620eac295909700f2) (ReplayFast.packedGroup 6 0xd46f8c22b04f137b606b8ccc9b2b026404b88949ae308ac83d4c9b83e20eec24d425d84ba2d0c3f0822b1b4e08e47c5825d19362d846b88b4304561f8454b8a57142240fc5a98bdf17da301a6b8c3ab07262ae465b8b06993709745a187e10456369c12e8b4304561f8454b8a5714220cc481f8b530b8a135c4648bdf1bea17e4202875f0ec220cc5db47158e2a326a68cc029005a27dc36486108e2b027405087150ead34365c48b41075a371a5f6c75f0ec22fb2674c6c919b3175c3054cb783e2191c6f84cafa00e3d242138ed4993702740508754992f39845a64c818d92242a61cc03700661872619c27d04f20b7418d4c3180ae26e25fac5a10ead1016198840520512fb6198909721c60d845dbcbb712912f7e26c88311be92f062648a858eba290640f8788942f07a424e49ff941e2a542e285cd16a20bac5b549a9847226a44d5c98b135627fc3ef8b3093ff10e449b49ab97122cbc5a087e31d0926a648f8262932f15042de498b875a0e94598493787f637e21c0cfd11645099606b85f884c72e345c5825d875a1f7a11cc073000e08e449b826512462b7421c840115ce2af463488f70d1e1a9434a881d15c22b942ec8adf0b5a2a84327860909920e043ed826312e60974574498389e61e5c461861887032a8434785d90c9e182c07380e30c12132456f843914d2278c5738abd10ae0e04131897315d2219c5758b9b13961dd440a881305362f024b9c7e511d9098e1c78ce508e211bc7e6871f04c6148a2d6c3b122790e0656f87db157909763ad82810f32096c12e846e84cb08e40038a67144e27845738abd15da099437986f115be1f842d7877912aa0dc6204837112921aa441a88f486e31aac20588f884cb01cc11c88f1125a001c576893715ce2af456f87e10b5e3e2c4b9898315da10245738adf0b5e1f842338a67144e278442b886510b6217c4318aeb15d20e044c48aa107822a843248a67144e1c84393868f0d561a940e6916d15c216b40d685d715b2182419b836b06e213241328522931316bc706909f0e4e1aac02a43818eda16bc5338a2713c22b8c8c48e0d213e1c9c4a486a50d2a07344aa8ae115ca06a40e881ad0bb22a8430f88d10782193c27381550f7202fc1c0812492e7001c55e8ae704722bb456f85af0fc225cc4c1c82f111925ce0038ae704722bb45138a6710c627842048e4d0d521aac8274409881225b641b88f688d32fb46e443ff992a20bc6b88c048473001c5738abd00e60f2457889371232245456e8aed08720c541ff86e10dce1bb45728adf0fc216bc44a891515da2af457185df12322b7418a885710b6217c5758ae90eda08e446885470a9225845508f990c92117431b80bf0222272c89c8219042a0c0440a82cf06550ffe55e8add062a10e45338a2715ce258455083ff071e0e6456c8adf0fc216bc7c58d6f112a207442b886510b6217c4318aeb15d21db440a827f12e607340e984690b5a25641e98ae312da231c19f81050c3525ce392847312d31a3c6ca43ff88722af418a8a67144e2784237847507fe0ff40e98adf0fc216bc6b7889510ca218c5ce8831177925861d881db08e924de0038abd15de416c49b47678ece08f43cc494b8c12251625b893f8ad6137a49bc00715bd244e8af860e904713cc28c47dd928a2532141c4eb05051c6e0ec818f0e45194e05281068a37190c305407b8bb21afc305400780e6001c0298acd00f6248c76044afa2d6077a104c2092235089e2038331088d01ee003807300a601ec5ba86b116f101ee56683c91232245459483fb074a30c2029c05300f6089c03d805311e2001c03983c9095e1e0c3588ad3124610b44918ac3159617642f589df14ca101c1989067071e0e9c72988f707aa0f4c54f868f103a056413f864f0c16182447680c901ce22cc1b1821f05ae01ac2b5868a895f01ec003807308722b0c4918053055b101c77d8ad280f7014c003807300f612bc49182ad0f06455c59144af880e394c47b86a5095b20bc5a84447875633ea110c6a5026501ee029800700f60882133c5d70bb23f3a110c5eb080e0cc4110878322ae2a9c5938e530c9e17643478266880721b461942218bd60eac11087832205088621c8a3314e627b41d5840706620d7c72980c90d1e3adc590822116490a0e2e786188443394c354840711ee010c2238449095a146a03dc00700a6101c478833100e6248c03d86e10dce08847e78a8516d6175c320828308062abc85b8f8915fa03241c9835e85071b9c5418a4313fa1bc41d58f3f095e44b2110c9230506088432986b1880e3bea329c6ed0dce1b845068a930ca60e4c5fa42218dda447c2ec86e1088a43c435882211ca51ac650f8a2b216e28fa110c445086a1bb435586e10d621bc411091508d63297c53590b714fd194e8578ab685071b9c1d58f1b1ca60eac09386ed0de21b8434786a90e363204141865304c228fa329c4ad22a10a0e1308a7e80f7014c03d8f7d0505149e279861e895f0f247298f3f14821aa434a883713fa2a0c827440387821e0c557428380e6001c029807b12461e0c5b5407b800e01cc4918053080e176403d8e5311ee1a3c4178282860b02647e0428386622adc32782678c160324115836284433afc34786a90c1608840648305177908864f289f91296276203dc65b000e01cc49185eb00a6)) (q (ReplayFast.packedGroup 6 0x1d5c2459097837a07ca7b9c19d03423dca2abc55709b541de5448011001e286a5d6c225175941b63b690cca0cf105c8a549818ec20ccc46443ff90be1ef43ad882f180a1e2461b8c9507fe23d447b8d95111e0af40ff856105ba06445de89511326260418b8ba5045d4146203835ea08706fc08e50298ede1dc44e84f8786d60b9c1b64f5f8b9e13ac30e4e3981960cd41af4bb988220e9c1b2835d01a6032c46283330f161e3441c883b099a2eba295c763177112ae255804b047238e47c383c911e210b44938445086a3f945098a99160e14ac55c86470c9a07c41dd8f8b16a6127c1668321086206940d0814d021e042c729869b16da3e242db87011ebd3e260088013007514ae2038331088e1c5c5a9863f16862d8420388f71ca60eac198835f0a56032c8144f87809608e41e484ab11e238e42168927080e111421a871520862c1c7c48f8720a141660f88156a0a32ae4821c3ad1d5140f643887b2a053425c54b8a57142215940969101209e173427484ce9c7310e4821804b0472249c2558407086a3e2471c8ea89f1332142554e39871e0eb424d81f1157138de014802d0c21343631c8c9b8b3232a2255c439088a012c1988239207a24846868b09166635ac5aa84ab07f2326c32884471575326e4908c22895734344908445161210e45998d6b16aa285454d8a5b086a326c6118645095535ae3258c229a1b10e41988d0d07f23e2471b86511ad6111c5534d6b8ca20fe44908d6b1c72111c4ed4e398ca20fe449089ab0bd6111c71c8aa90eba08ac82e4f899a1a248421c8445066240a47c4864b0c8a29f44fb8af916462d1c6698c2b200e41427c4c43920520fe44908d191f123ea41e583ab1d51415e26486089f13248438a8c470b721d5c24588ea9a1b10e422283311a1a38dc32886451f1241565538b251b462c827c4c6450ca2248421a8d6b1f12276c4fd901b9b4627ca7c4c9211f12406c4884f89924226ac6698ca303de126c1de8afd1ed62c0a71bc92108720cc471b8fa919ea0f2a71bc921191a1c5421c84450662308c4f38b0119a626ac7c48e37160534364908d0d0c96191453e89f715f22c8c5a38cd3185626ac828cb490fca2d3c2e68fc398362d32686cfc31a1941064548756a07b012c11c90a508723f94598903d16a608ac54c8a13123626ac5c2875d20ba2d0a81eca9914263182818c0990126148c53b50298d921b3435c851113ee311c59150218eba1f6c3c5501b8e86406a804c81d107e402280dc49d06463b527c3c1f10776127c166843103423e1a80bc5b90ead3ffe0f883bb02ad3f8e2e386669fbf02d40744c9b96122ccc55d892719353f2e19188bc9f87246c64042ad9236242a025c04b020e0ab24e1c4ef0c31041e02582391386041a7e0c7c910be36524e1c6b113853e26593897915f93df6492902c9a1b2c8c4bc8af89387270c3288ab7190b0eac67149c399c60e941c98b05165e25e64928c2284bb0b34193410780961ac4686404b847209744e18ad715a60cc40258ac307f6041c328864b153e2b1c4a7c3a719f5041e569804b15860fec21c833107aa245c38b8c8506be11c47be80c90302029c0d58ac919d22b1c06b8a9f03be056c4bc8abf129e041c1b54f7d95a6012c56183fb08720cc41ea83d3122e1c5c1af8d4908e211bc0648181040207340d5830d1ee62b1c2e280d711922a7c0ef875b207225e455f8953049634c27b9c9170d9218443ab87510b1e15c42de404b922e277c532833113562b44025864b0c8a2b1c5648bc18b8a407a025c91713be29944d58ad10662308c55f844500962b2462f88eb0f760e3c1b580f319122b2c5e08f6b158d2f0636485d717821822025c91718462afc0258c8506d5012e48b8c23157e299407980fd153e07c41e0804b02a93c9e2e28ac69e370b542154eff9d6e18343638eeb896a137a760c5d90d6a182a255cb6309562d1274fc7d51b4e2c0a4ffc4e71875270e12e823913fe270c5c586eb1665270e13986eb13da29cc51989c30ca2192c3228aa716462c9459084ab8086171406b83ab066223242fc813706c214ac84b84d3095603dc8764bed897a164c28249c384e61bac4f789170e2a08ac3ea89c307962bd41c98da71a922cb41fc8f490d9e242a4e1c2730dd61f54115891706620eac6d38d4906c20fe406b89c3164527fe12e823913fe2fb474f86510c96191455d8b5516c6368c5a24e9f845624941988c23161211141c9836106d623ac06480f307822aec06b80fd16aa2d8c2eb8eb70c1a3f2c68ac6c709bd2fb61988ccb17da3454328864b1b4e38e655a8cf5169d34565f68925066238e46d3892518462c0c5ae8d1504560e4c1b080c901ae33a45a74e399c72369e1158da69c73308c1988b03088a0e4c1b588eb01fa0f0455a4bed924a0cc45f68e3913552fb619889f304562fb4328864b13b627dc1d58e1097db08ac4ea89cf003a24946118d1913ce2f7c603839317d9368e06b8da29c73201438a86510c96298453e90c7088d38de2e38c1a995f2c0c6a98ab493ff24942338b8b141a2a4c54a8a0f168226ac5c189ff16be317c84187bb156e0eac021822b0eba3f8c26a878c93ff24945078a9513562e0c19883c913fe407a12ec25d121a2b524d5d0070d9e32ba4d4c7070e0a436a131c0c90bf109764d589a91a1a09741314e298062) (q (ReplayFast.packedGroup 6 0x46be46a8a0a98ab0034005800913960034005800918aa282c46c800d0016002462a8a0b235b0eb44ef51ab8392070c1f951a9997e282a8d3c8d91415315662a89e2a3430e7c83a519f886e0fe41cc8df8a317139c28f51258f621ed443c8254a1df010c4e64ebd88023bea4b0c31512c1315675e800d0016002462a8a1d21de246448b91a113b619248c588e1224a27ca8c5c05f0052009c0ab8153022207da892cebd224a27dc004800b001a315450e90ef122a006c8d089db0c92467c48c89ef065a23b41c789c50456462c06880d906ba10348d2c22b13aa273c00e8bdf232a301a8d1c75f0ec224c28d0c32d1d7a44944fb80090016003462a8a1d21de24644f783a7231b035c8c6519f801a002c0048c55143a43bc48a801b0fa62732877cebd21de239c0068009001619244e488e9224a27dc1c780d713be462e1968dd8a26f0fe41af50ef9d7a184c877902f231644da8a5c00d001600248a550ef93de43bc89b514b8fca271c71189c4a1df3af41c783a721de23aa89fc68f121544de4f98ebd224a27dc3dd80090016003462a8a1d138a08ac26b832d1bea20746d9890898ab00340058009139a315489b8ebd224a27dc02f8029004e00340058009227e23848ce8a030d4a381c06b89db02ae054c0dc914b03ed4676006800b0012249449089ef23332e9c00d513f9d7a44944fb84d7226e1eec309800d0016002489f8411144a40bc06b89c51c0e08ac4798790a27f466489f519b90be223a62acebd224a27dc006800b001231528ccd199071e3af48c589db222a279c1c989dea22b00a40139114a3333af4006800b001219248cbd18b139144de75e912513ee00340058009226e0e3c4768c558c9219144f989c91406135c06b8c54a26f44dc4f951958ebe1d845d751379d7a44944fb832d001a002c004913701ae276c32488ed078227bc4e29191882237ea89bcebd224a27dc26b832d001a002c004835f0822289462f8c5514053af6006800b001227ec75e919113ee272c89b901ba03627228c9c75311be1d3a8c6cdd9138944ee1ff8a1ca26f002c004800d1396463489b8a1d065a464c1e089ef082244ea8c9cebd0ca2002c004800d139600a401388eb02ae054c49081e7024a0d0402589eaa323233c8c7c64b1d7d46364f1838f1d7a00a4013918b13b619440ab81f122d327bc1d289dea26f3af419688cf001a002c004891722d236e448589f707f244dc47586511392272c67d918b8756277a719c4f31c65461e11587d5216544de1c7800b0012003475e891722d2242c4e5832d07f244da8bfc6f51b7d45a6006800b0012273475e86c913ee39044fd51558dea378a8a8c4f30dea18628a3c15702a606e40fb4ebd93f63af4347914722d227da8a3d15513f6280c004800b001a454450e86ed1d7a1a3c35f89bb13e617348a386ed001a002c004917f0fca45f28bfc6ed001a002c00488e9122a45f6706801aa2f7003400580090f761f9400d8da7138945564fd8a030012002c0069151143a1bb475e88cf22aa1afc75f864f137627cc4e485cd001a002c0048dbf1a0218645108a0709ce45c28aaca0313ee1a3c196800d001600248aa89caa2e323341b988e50f69459628287b8a2a3280c4fd86ed13f6280c75e868f00be018c47886db119e1b7c75f800d0012002c32789c922a227cc8b889c709e645947df89e6a2cb0034005800922ca272c8baccfd13dd45c64f9800d001600248b888f51c1a2094507887113a145c64fd88cf119a017c006800b00121ecc3d882370a0a022c2cc85930d1a05dc1a089cb1e56279a8a8c9f3001a002c00491510fca331400d516f87fe006a8a8c00d0012002c4e3875b13e61eec19689c51192173c2e886ed0eb613cc20189d5139e007430f879d01f642b275ed1511d7945a62e29168a2d720bc00d51699b6a27ca8b2c3bd068227ac0058009001a272c4748923009545763528c68a2b3135c4e64f8f89b213445d74ebd94060024005800d1d7a28747c789ef119e36e44fb86a5001a002c0048cfd13953e3e4678db913ee0024005800d1d7a287450186a51f1e452e4918e4d00353e3e50188cf1b7227dc004800b001a3af450e8f8f07f244b635288f89f1f27ec37689e7001600241a5903313b60f047c781250372114c24d4f8f8dda1a9401480270782452c0a64ebda2a23af448c912d12153af6006800b0012272c4fd8a03119e36e44fb915113ce1714376832d13de36fc4ed805f0052009c006800b00120e4475e89bb22ae3e3c0a6814f11c6242c1fc913e9f1f233c7c78125037e1a1a8abc8cf03ee06dc8908686a2ab1bb42e2801d1192186439085831ff53af637685c511923af430c51519406003400580090682272c02989eaa297073439151479a02271a8a0c5950d1544fe196913b801a002c00491379bf62712896c00b001210841a55125919e190475f5121837a07da66cc63f19b1447e1168e68a23b019c0328852a23713cc88bc7cf0f3944462798ee0a21f13d427b8b9ea207108c2128ed700d615e44835101982a1afc4858907084610942bc806aa1db05b434550eb83320fd2871c3f105920fda101c2e104060a32869c411074a08ac85950578eb2232c82b8788a19b1f547cf50b38f1642be462835ca14b176476086b522be1a1c63e868a9ee71b24483890b05aa3dcc03585750e9a) (ReplayFast.packedGroup 6 0x1a9467e4d7b80e627bc4f38c6307223afc03989ef13ce10fc047805f03ee318c4ed832f072200a40138d7a9d7f276c006800b001236ee32491a693af0a8c1fb47dd8fba01121e6c6431d7d023e03989ef0012002c006808f143a104463189db079a28b432389e7065e0e440148027087e0dac079814f039a11c2047cc6313b60024006800b079a28b432389e7065e01cc4f783910052009c21f808f13ae1cf46bdce2f029d275e004800d00160f34516808f00e627bc4f3843f18c6276c323832f072200a4013836b01e6053c0e68731218e11c2047c07313de279c004800d00160e44047891712364724505408f80e627bc4f3843f065e0e4471789d718c6276c004800d00160f3451686470052009c0a7863b039a079c2738d7b011e140c2c68dbb138d3a361f889c09b7701cc4f38061001a002c00489c5064a3354121879f10be219c5078dbb13a135ee004800d001601cc4f789e7087e318c4ed83cd145a191c1c88e8d141635ec46b4e8d811a00340058009138a45ec746801aa3c30a8c40d517b991a141a4ebc07313de279c63189db0012003400583cd145a191c62a805f0052009c8bd814f191218ec4eb81cd03ce05e42cd808f05f20fdc68789eaa2f701cc4f3832f13de0e4421f8e2e9a330bfc23149d78c8e275c0148027029e18ec0f38bee879b00340058009138a279c03989ef079a2874684c411087e0cbc1c8835d06d2096c8d845e98d3633f21e6c07313de279c21f800d0016002463189db1a12184c32889c51a320cbc1c88917079a17a48bd8bcd138d45ee62a800d00160024473917b179627421e6cd09122e01cc4f789e7087e0034005800918c6276c32889c5065e0e4435c83cd120e20741b48243140e32348c3801aa3bf08fc1b451b1882211ba8bac2a907e910f61978391087a040c1b550e1881e4382684c00d001600246844d0f872210dc687507193aa273c00e8daf0f2241c43c64d7b801a002c00491b09a33318c4ed800d001600242f5864d1a32287471b868f00e645d2684cd091415318e006800b001235ec6318a0a9af7279c03989ef087e35ea817c41119f535ee03989ef0012002c006902f143a10446bd8a0303b6279c8edc39108e140be004800d001640bc51689f31af6280c8e789f701ae01cc4f781db23a700340058009199a2712817cd7b1406279c006800b001240bc51491e7137641662e686e31b7d40be4f380fd00e627bc0ed839101ae04d26bdc9e7065e01cc4f78391205e475467d902f23aa035c03989ef1af60f32817c9e7065e01cc4f78391001a002c0048a1d08224164325902ea0b301cc4f780090016003450e9059231b1a3c67e505980e627bc20889e7065e0e4401680290c2240be67d89f69ebf0f0c47543cd801a002c00483f90822287448b890a80e7279c006800b001201cc8ed8a1313960cbc1e68a1d08422464485868f1ebe474c8ea91f31392341c516864523bd3d7e0398009001600341e68a1d23b6284c48c89cb13ce00b40148a03205e47844e490590c1a175c7af89faa0b30e54197800d001600248c6502f940624640058009001a272c1979059145a40bc3208395231b46344fb5059884224647af89db0c9e27dc720ce4113e53d7e376800d0016002407e90d51452479c73689ba879b002c004800d23b6284c4f383cd1452002c004800d139623c482c80630c9e27241ca8a030c8227ec4f9832f138a335402186ed01fa27544e7801d026e3ddc1b68f872292186c7af80ab04762e7a031c05f005a00a4031860d1c6e176436d5059805a00a4006800b0012192c82c860d1d8227242e185d7137645fc4fd4d03839a0c0c68151f584863caa1e6c00b001200344e589e713e60f344ef51f38ca241621e6c4d7065e27544e7801d072608ac3ed8c071bb237d43b0875f01b203441e651f190b62fda8f7c2550f7147b64348954a3d720e46fa856111e9342668489e692db105c4b64f77889a03e41b54db9801a002c0048a031b723dda8f4c7d711ad479e016802923cb1afc8ebc5d90c1d47265cb801a80e7279c039800d001600248e48a0a9a330024006800b1452193468c51cf8c823afe2eb8ebe80e70024005800d239e28744f391d700e627aa720ce411215478e2228337179d4786014802700120f04841815702a607940924073923201ca8ebc00b001200344e589eb088a0cdc8e991d70016002400689cb23aa474c48c90591392035c1af83f91af6242a8efd1d50016002400689cb20b246344e45059878241628eec00d0016002480dc6450ca2406c4fd51d5801a002c0048a290c9634628e7c9eb13ce473c8ea89e2a3b7279c8e4d1c911b1476635688f4a3af191432889fb179e27228eac00d001600244e291d319c54166014802720b1474e0148027071e0e541cb89db142647463289058a39f27ac006800b0012280c4e587831376394c6dcc00d001600243528db90bb228a2298c4a70a614736081861a933b24f44ce841aa397141c31e51c9872e278a6bdc00d0016002434786b91af626ea8e3c475031211ba8e2d1c308e2062c0c38d8aa38706440c68d8aa38316bc4e651bf8dc638328dec91f121546ee4f985af0e514566006800b001245628dcc2a3102936e6006800b00121a3c3528db9145146de3be88f4a36b17cc1b051b3980e27328d8c7d713991df6464877d0be9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x283c4e8876d10e201cc030800d078e473c3f2906d0f66094c1928eda9c6f0024006800b00e6009c0298c55944a0ef48d349df80a6035c4ef8c5522b217e26dcc7db1b71315611588c706c1305e206822d06c927de279916893df1c2c31b49eb8b9a45423a3c9eb13de0034005800918aa272c8bc8a290e8e280c32591d51c6e463450e474780120034005874722f228a42ec89bb0b8627dc4fd86e3182d4456079838c8e8f003400580090e8e463c006800b001227144f589ef004e014c03983bf139644544e4518fa31e280c4fb89fb001a002c00489c50f8627ac4f78a2918aa272c11589f309e647cc0068009001601cc01383bf1392272c4ea89cf003a2ee28c7c00d001600248bc8a29231e1d1a8bcc00d001600244e291790456278a8bcc00d0012002c4e287c30eb646ca8a5c30f045209d289dc7c309e6135c8bc49f793d600340058009004e014c03989f7077e1d1a60ccc190c7927de0058009001a272c4e289ef13920f1c8e789f7222b035c1158ceb05020d941b082c1081e4452016c043005944564ea801d0ac6134488a894898ab003400580090e8d27ae0138073001a002c00483bd0e8f35b4505405f8832034c1b2402780a60034005800900be1eec01388dd141504d624d8497116624a2031c5cd2419009e02f89f3004e014c039800d001600244e58135227628a48e7874700c6237c62a914b18ee001c4f5514b80e601840058009023e0e0c04481b904ae127c3f2832698ab01cc62a8009070a0e2422b811ea277002c004800d1396271426b87bb001a002c004914b1b7237d400d80d901a220cc8d24135801a002400589cb00e624946b5813513ed36e61158dd9118a301a02fc0272406284c60f8009001600340139205143a01cc4e589c500a6006c67189c118ee113c030913b140e31541c28253064e017c4928db91c99017e02f800911de127c0dc91f6a27744ec47451998456003400580091bea1e34140881d0eb21d7450389d110e241b43d984e7046e146413a85a1060622ea8cbc4cd0ebe1e3288ac9cf003a0cd41998930a0370c0c2374cab81e632aa60bcd011399009e0058009001a009c90447198b6e22da016c4ed0a3d009e01689f7001a002c00489cb004e280c38c8a1d122e406c4754719804e280c0058009001a272c4f787191242466238cc02d13ee009c501800b001200344e58135a3ba23aa013c00b001200344e5802d13ee27bc01389c9139a076c06b91d2805303cc09a40278e3223ac38b802d13ee00a40139115232e47044fd47198e2e00b44fb8029004e1c644fd8c1713b646748cb91c1829a46ee0798356a33b017c0148027228d305e38c89fb0dda00340058009233a287448a801b13de076c393800d0012002c8e0471993de0034004800b222a27240ed919d143a245400d91bb182e0024005800d233a287401689f7122a1c640068009001644544e4801b13e6135c3e98fe7138946760058009001a272c01689f71d7e27ba016c9ef001a002c004920b239e1d1c4fd89c9005a467450181db0dda483c48a8a1d1b721c8a8cec00b001200344e585eb23aa467450e520f801a002c004801b13de482c3a389c9239e27ec0ed86ed182f4704393402d801a002400587471392473c4fd88eb11d2192c50189f303b61bb40168c17003500b68e789fb14061bb40ed800d001600243f289c709e61c8c50186ed005a00a43478f290c1d483637a861aa4170034004800b2413480c50552078dce384a8d6c5cd0dc6186a8cbc07318aa017c0a281f703760e1a029c00d001600240298a29232e282c8d689caa32f0e3c006800b0012272c3a39196a3e728748f389bb22d317343718618a27700340058009123244ea031c07318462464031474780e6017c01480272076193c0ab81531c6e06e43a38063123207da88ac0730c924452720c6a51b5d014e0058009001a272c8b480532406284c039844f13d6002c004800d139627141d589db23e6001a029c00b001200341c792031426272c0398c55070e27141d283ab045628944ed91f30226280c4fd80531382481c50e891908423902903d1f314061a947f689f2a40b246447452039ace277a900c5c50c3947fe34191fd8b3a204a8fdc3bb022631da8fcc2fb04ad43be006800b001243bc09b813901ae076c8ea8a02a3ef051408f864503e9472617e8256a38b0eec0f88496a25f095c1c642e785ce44ba8bdc20503fe0d72897c2dd08dd41c619d85cb1191318e0528bae8997132c5d7407380e6278a4f3c69b11f10f3648a8c8c811f171c34d85f680e701cc4f789e7087e023c03989ef13ce0e44006800b0012469c1e689fb00e627bc4f3843f18c6276c1978391001a002c004864f13ee27cc4e28cd506d6040426b822b238a40448385095862a35ee2d78894811f279c0478c6313b60cbc03989ef0722017c014802706d603cc6bd814ea023103484a4e8d881a0d746ddc2b708dd35ee0e681f7037606dc6bd43cd80e627bc4f3839118c6276c006800b001236ec1e64d7b80e627bc4f3839118aa0034005800908e2343c1fc8e8c879b01cc63189db011e35ec08883cd13ee280c004800d0016017c0138029029e448431b85df13761a442e181cd0352279c19789ef0722273c00e843f0dce2324870836b06d2081c3328fe31a1e12c4056901102c5431e321912e9d7f) (ReplayFast.packedGroup 6 0x2a326cfca8d103a33ac5324d438eda34f2617c8cb2406183a499c805119601744998a7d24061822499cd43100a232c3ac80811ba22a5448a892312422a7453a8a8914f21a944998c2f151a1f046f18cf91502209454887750ee626842838639021a367a617ca9d0eda1f946174dd19ba229e43ac87d319f1473e25d84e2a2f31f4c8bc49339196028404e807f00fa020402e86e1239e1d3c5408a890c6a18dc3738933098240642a686870eea02f44d04dd19a86201440e882f103e2a745488919122e243c3b687750ee629d454483f9151a268473088cb09ce37445408639023204345368a61087e0e6c6c24933919624ca905c81d1ab948260ba868a9a87239c3dd880511961d6402e8a6514f2480c3048a7d09ae350a901c4bb09bd47e625d8a12a3ef135c34d85f4a3e70cbc1988e4914d9479e7888254817f030405f88d0a3bb027404d807d23a547561a08f9311a217744d051d382ae055405a8124a39f028404e86e10dda1d3c54451c38f1a23141b051c19ba239828d9ca9d07fe2a528d4c81f0fed185e4638616927f2e6c49f51a7871247e41c340eb8346338400b80eaa34b0a9440c519d868e0d24510519991ea23e441a840b1291463e19a8baea2fb43c46838ad8a2f3207c67c51698bae45a28acc76d22b145a63208608a2b30ffc58051418af606940354f0f8ba63c3a881d0af0d9e339c62a8423121142be4858907084a315284fd0af0f19359641c8d648313427c39087230b4606245df510194da00440078013144143e601280230f2143be3bf90aea1cf17648a08cf2a1b703047c8508d94c20044009800f139141d61978e96a03b0cbc1c88368a00f076435387229f8f02ec0764fb79a022b8a7dacfaf06d20dac12180fd15653ebe5ad907516210c4e1898bbe9f2f01fc03e80810b86176430c86e32031002600491009f13002488149a9801226a27b9c0091f113d260048f489ee3002480e4f6d80123dca772c0091dc9373e0048dce999f00246674f4b801243e278ec00921b50bae00482ea9de700248034ed780123eda76ac0091de5021600480849c6f00247cb4e3380123ed2041c009010500ee004803a810f0024043403d801200f26e9c0091f5d00fe004803e9adb00247b64d6b80123f1a643c009190d33c60048ed699cf002476a4cd380123d2a651c00919e131860048ce698ab00246514c47801231825f5c009188d2f260048cd2978f00245e44bc380122faa035c00900d52eb60048bc2975300245d449db80122f1a024c0d703b6007460b813b21ce250c02447c5834a06641f9448d919223d479f84a90d521a9478e43a9801200f401f88cd175a1ed44e389db139a0ea448587c51416123448a8a2d00362e562798e608f8b002401e803f119a2eb43da8d6d138d0ea600488cf13b60ea4509860f139a00f401f88cd175a1ed44e38b950076268462a81a100362ea407489d118ae193c51687c514152eb65ca89db0752233c5d6864f11be284c4858cd58c1e32fe0d080e898ab233c4248e4513e52eb66b48a0a972b276c1d488cf0c12284e2bc84de93f71f1c71949f389be183a4edc9cd00120ea44d088ff120a33c400d86c914361afc4dd868f13b646fc51649db8012233c01d803f0c7a1b8470643a993e6006c4ed848d075228b2246c009119e27ea1d4c9cd07521afc4dd86c914361b8c34789f322f90ea600489f30036233c01d803f120e243c2468a25075226ec5ca89171426286c31e86e7145a17344e686190012233401e803b007e00e427985af138e1c9c3da81cd03b6237c470815513912e564f9801b13b7276c5054a078ad6152a1d4c009120e243c2468a250106281c5ca89170e6a282c1d48ec0972b0024041890f140e241c24689f314250ea61fc832d0192272c1d4835e942700244678083010e24bc38989fb8c823eba246c00908fe12342108f7093e727cc483891513f6282a503c8cf0d0e2f8c501c19702ed27ee00489a118c2289465f89ca93e727cc00480870da21afc2a589bb13423b5c34789e314363184512832d119e2334041803b007e00bc4cd823307f2108c16489c11032274438886e7087218f451685cd211927ce00489cb134231845128cf1122a46a24f1c6c913bf246c483474780121d1a4edc8cd001200f401f88d5172a1eec3da89c693ab066c24e49cf833e07d24d5c19902f11d1e42b885f1eda271a37ec5c5222101ce0048072882713642688bac844703ec37e861a80e7247c4d540538452088c5d740278b8a17e4115801d09a20d841b288c5066a470c3c589390582253200ec22506660d82006c0d71b71002e4928d6a801301cc006800b0012014c013801d13b60efc8d3412b8eda21f48dc401d803a278a030c83b082623da00ec02700a601cc006800b0012315400e822d0012003400589df1452049c0298061182e28748f389bb11b2284c8e791d5138a27ec501830f235a04ac66a827c803b0024006800b13be28a40938747140e014c71b8061143a469c004800d001628a48ea89c51406007400d87d51ba6273200ec1db001a002c00489c50456473c4fd89d5139e00743f290ef13e6335407d8043199a46648a4827904fa034c26a82dd177d3b6e0df811e941f06fc0bc489d913a1d4a030c0270e8e281c2338061001a002c00489c519aa434a030c00d0016002440e882f104a)) (q (ReplayFast.packedGroup 6 0x26e040807f00fa024453a8487153a44e448c809b0eb6149c47487bb1c0a2992293c3bd14da29946f287c30d45121e0488a750a222a2403f807d01020ffc3528a951246397c1c783bd078244e45368a6506772984197826a81371d6c0488a750142027c42b885f152a248c45e88bf103a1eec67c8a788123366c19d80910cae2a02048c0911b36215c2888a8912661bb404d8a6114f229942438d7914fa2a5489d8a8d0fca1ec42738a98890f366c53c85111512026c53081db0dda184c19d8091100a215c2338a651b3a0ec402187db1af22a542438a8d10ce364c2798a91153a44f409d851f14e203242648e8f0c1d121e40289330142027c03f807d01021f9445f8d250f621ecc28284b504a2005c2ed91d5023e182423088e3070d026e2888a890676024442b8d9b0a4e2a346ce83bf1a362a5442d8a9113421bb449988d114fa027404d8dbd090e05324d0c511126608e44d08a709a37144454489330fca1ec42738a9914fa2ece327897295331bb484045278676366c1df851115121bb42938bb314f9149e04e809b0c9e055453c80f30a4d29a615d82c108ed2866378911293a7250c02349a19d1e2342048cd890122346a351c75b0f3102462888a8914d210e4538833b068210d41b389331432024403f807d13a602044d08a7d11a22a641ab80f3070e44e41c783bf14c2299468380d70d46009a697c23504392a662888a891502372c0ed8e9093430cec72e833b068224cc468834100fa17642ee85db1b8626841fb8213070a0e341df811e94d314445448d2f151a29a46d28a8094d3235454c833b0caf0d9c2888a890c26372c0ed8e910cae14445448a7121f629a2748c511151201fc03e80810bbe175c80c8a7d1cf71b9c34887229cd3177c71e4d2f94ca3fbc54c8d2f153a48946a2c82f152a1f947484d2f9fde2a64697807f00fa020473483f9227235141d28df9152939a6485890f122a20747778a949b3b14441a0823914e10cee5368a65073239ec9108a8d067642f454c4cd79066252219dca6519ae0cec6a2922315293516050809f1b3a1f9448a887111823514548881d1cd1488e53283151cf60cec6978a6d073210fc23783f9121e20747774e7b867629b4532839910ae42f454c8d93151a367454a87d51cf5364e42f8a95122a364a73dc33b0a222a245368a65073242f454c88571a5e10fc6ce8a95062a222c6b78a78867729b453283990a22119c050809f153a489c916882f104a2a545489223117622f43dd892b11be1f944708a8d14f21d6c1218e7b10da21bc21f8a19013a026c04889d31a620dbc3ce8339067603cc27681551272298407c89589cf71f9473d8a8ca45b489454e522b90b63bba913d227153948a61848954a44f2074912cba514d1488e42b8871151a48863ad87c31c1d487e402893300b2005c2a4868310361a2c70a8fa6a43b12f42834e87907e241a6ccd0c91285144653c8d99153214447434e5d8bae195e4998e3c8a23144454e808100fe01f489c8e5d0cad48562089211865e0d7a747c08100ba17642ee85db0a962fe44d04e878cae29d44928a99124e39cc54a4715910a205232bc65714fa1c543258d9a8caf195c74386511b353a1e7478a751d0e1c5220ac415241f1abc47c4e8fa41e3a3c54c44d38d5a134c2fa520f8cae19442888a9d0bd601fc03e80812272483c1df8a6d1a122992907c09d013601640ab8155016a03ba7fbc3bf11d93a3e74788d886270c341894ddb870e3fdc1c54bc58192053232bcbc50142027490a86570ea61b846ed8a950e2a171404f861909ce484453c8d01151a1f94460906d241d195e2f592150e2a2f1430988050cad376e5e292150e2a184c2f5865711122f1490a8a610142027440287530dc2487453a85c51bb63926040807f00fa44e404f809d077a012c724849ea43b298453c808100fa01fc89c83a701ae36e4532521b88c6084c1fb52198bca234290bc39b065e396a90acd991532249453a807d00fe02042888a9d227239765d28511153a248472e4dff81ae0d925e8c5e717a137863f08cb180860ec46584bc58a222a74050809d00fe01f40408a81178a378454c86450e9e1bfc80c869b1bfd394620088f68a23144448b8a9912363942908c5eb0c26195a72dc43f179d377e2a486828a231c54288881d24222a6472d8ddf14c2193453c8a7d1a8a135c3eb87909cb7484472d5213854e206a908c7150c9629f43228a810ca2298453c84d700fe01f40408c6b2271483e26b881d152235143ae878e8a231444483520d8fd61ec28e0c93310ae205415291d48a231ae42884e51923e29d454a8e8f1ca107460e887229ba31304283488b903a222c4878dad87f211ba6cfc1cf08e134d60ba83f49a6720e447a4c99829603c2618c69f11e924ce4998a9914f21f5c4998d1a985f30c41634c098d3623d2499c933100a23343ac807f00fa020402e8d33152a362469a8a8d1ba219046178a8114f2032464c84f30eea1dcc4d080b52272367c6d688e514ca469c1158c0914d9367e040807f00fa44e469a8d9e9b5b028404f8dad1175374653e8a791b121d646a28c069a8720747634d359b12350a692c0a1013e016c02e8d9d1a4934ce6998d349b4b1bb44c18a789a87350c4994d3594d224cc3ac8da50eda374469a878d045629926d2ca911a8a36926e8ca812382) (ReplayFast.packedGroup 6 0x1647224a3980b228e2651c0591945318602c8c6098ab016462a4c4780b2311a5f5c05917d52f2602c8bc8978f01645e34bc380b22f0a5f7c05917dd01ae02c806a975b01645d64ba980b22ea24edc05913b526ae1fa83ef038226aa946c0591a7a003c0098011007e1eda945c83f102d4a2602c86c10d7a01aa6d8c75d1b614a1e0cb8178a50b0e9c71c513580b2004c89a4e49926a2ef41998e48a50720947635281887e2cba93fcaff04862dc293ec39d11ad49ee3a887550ae616f293cc6a51a2d49de3b78771138949d602c8ba9102949ce02c842508460f7c0358bc70a821a2244ec89b113944c602c8013226149c60cc90a8a4df02d408e4f4f83923d3a936c8cd0f6a3e34935c2fd04a949a602c86c70d9601aa933c6bd0d15499640c881305f20a9a931c1210395498602c8011001e004c4e0525f9026205c3ba82f7054d497602c89191b9d496e3768d00a22f090c88b52598b2612f42a5525780321514154525582320e32929c349068e272a928c017023d493e2de8752a15306fc854524d8ea222b43a7524b833607ca924c1c903821a1a923c2f1117516ae2d584d50a3149164ad8948a48708dc35152418646128291fc7050e0e44e291ec059117222dc19185b919ce2fac488523b822e020a91cc1c5018d364640e85a1116d30be35286ed1bc617146d78d8b0c3223d447c8d9109b2063427b883b185d48de45f85a10e4144662c59118a46b16f43a6523384722b6a918c3ff15d948be1628324a45b016439d81ef19a622f2913c0b102c548960e98304a44739c456f521f84fe1fe290ec6450c6947ce12987b2a3bb166464851d590ce2baa8e0c4f3187546ce4339220a3530ef41c24fa38eba3e8a8d2c5470a9214128c3c4f3193945e6279916d8f82327289ecadb066e2b6288fc56d0a99444e37187209abf0e446af510f84562b02866c391074a2afa85fc0650dbd42b64178b1aa15302f40bb4eb38fa63aca73acaed15c22ba473a8ade9ee701640078f72a0a31d6c8284dfd8eb637f2828c79720871f0c3de8ad29e5f3cbc5a5869b16c940be270857c976317241128bb0a05310bc3468683033215dc36f5027834210ca809c3f70426095a808c0590022004c0078a1ca0170bf469e4ffb823618da69ec0591a793e5e61c8f969fdf17147fd4fb9903e433272dc39b1cb53ece3f68fa49eff20a488f4881868a3dfa43fc059032a01aa36cc87f011a220236ac6d500ce1b627cbd0a920253dd63e98d209eab0e948c34e718fa639c2029c02300a5104e01184129e4300dc8874f1d8662414276dc03521593a9e04a916c9d2312ec7ba4e8f940a42fa72fc75d235139761d3902e9c930e948084bdf8faa2f7a716c4b1201538162ce8fb29ad7232c6b54a3d8f8628f26f2c75d22f1372e3b88fb89b871dd48d24ce98c7e33a22abc4a70aad082615a82089b7b0bd47534db38b2648726d2c0bd208536763b690289b370164008800f0026271a6c9c0590022003c0098a249ae702f476d4d4580b2003c00980111ad9324602c8c909a7b004478e4d278842242a68dc0c919992a762088a95872238b2548c2550f692a3621f8a8984864072540c34711a129f637386910e4129e60e98d2694eb1b9c34a872094e30d741b2833501b929b628287b494cb23940a74a61918a34c252ec01501d126863f08d2a9267035c1ca835e900b03cc30f4685880e23da32bc43f2039085610a82548a232e9489c4487924641aa050c2a51029027621b8d72813701140688f2081230cbc1b640818ec207fc3c5407d8032141202ec60f0c22175c32c405b90c6223202ccd9b14f2026c53e8805012229d42888a8900b6016402e8487013a268403f8a5d1232248c54e8a9510aa03a46a287d30142184c03e8d2080ff184430585db09bd01f642d8a91010201fc03e91390a220f048ee8007238229c2050c08100fe01f489c8805150245a42648df514c9027e8b484c91fcd027604d8a7d0c822a043278a61090e29e40488a751266027c04e807f00fa020489c865709ce1a14532822b0fb60eac69e80a11c9229b407e832f06da08dc3da88e51b661282342ca79012229d42888a891266246449188df153a2a543d88d450fa6215c6904657813629f43208a810a222a24376848714f2024453a893300fe01f404086571232248c46f8a9d152a351470687d31a421a5469e885720321ec42ec921f0a09195e04d8a7d0a222a243278a61090e29e453287db008634f4050902715290286050809f0fca21c445f4487813629f4402809114ea24cc02e8a8d0eb6121c68d8657002e177426f860f0172234232bca8d0cae2a042888a8914f213cc7cb864f0cae01f408f8a810a2229840408713100a027c04e807f00b2017489c80e90c1e137c25b8d93077a31dc24f817723e61a1446485cd2031364e5468a6d1bca3caa6c4c32f1ea9346e0488a75013629f4243880500b201744d08d1b09be176c692ca5d0c15346e3088a5da05a03a24d0c0170bba297232bc80500b2017475b91692106137c293c01701d1121e0488a751232248c8d9433b9846420c08e409b8a222a2404d8a8d06762a746a28d5c8677026c546809114ea01fc03e8081123244e453284870fca0cec4744487812229d448c8a65010201fc03e9139013e027419d84a10842012c538433b871e0ef41e0833b14d9))) (q (q (ReplayFast.packedGroup 6 0x4dec11c9381962e4dfe1ff8b1aa6fb06540bb5375a6ea2bb29bdc239163d4cce0459333265a006400a84df00ce05dc873537984722b6c8879362a6ef0cc4636537595d22b8c57589fb15bd4dce2ef8634a6e3054c0aa819b01dd4dbe3b18798a6db2c6c5978aed16ea17c455b536b96a217145af527fa4fe2b329b4cb0d16222c5c9b3d3571a014d965a7935f9a262d329abcb110b8a2c3a999d32d26660064264935709be15ac9af53639cca1e329afc5d90d061c246e190e707be243c9af5361a6ba4d2a9afc7e51cca1eec9ae8b4516c62e1c6be8b80a6bb39943c68fb315d608ac568535391aa4d4a9abd35726594d6e46a9359970a3e8c5c653578bb21fa49aac77115014d4e5c28fb31719448e8918b84a6a33f5c46e5333868e4cb42ec934321ce0f7c48784c926661c242ca8dc30f764d3e9a7933f968a4cfc5c5534f9cca4d367ce8788a6674cb42ec801926661a0a9a5cb8115ae388c578534996c61bb45bc534796e21bb45ad534596be1bb45ba53438ee223429a0cacf12c22aca99fcb63170e27ec5c0533d96fa344c5c1533b968a2d8c6808b80a6732df42798b40a66f2e2c5208b86a66b176446853338a72137a998cb610dda2dda997cad317123f94576532d80321382995c90f120e1084497532987fe2dc2696cb8b171a34b45c34ed195ee2c145818b011da22bfa993cba511ea2c8c3528b28a64b109403547478e8e217c42d8d9d138d4c8e1c7839707124402990cbdb06d14c7e2bd8812a63b01ac2a08e32a63707140df83f6a6330bec2315317837e02f4092531597021a6c5b3531380ce01a4218531186920fda6efc5e51bbd405e4939016a61f15c42bb8756a61b115424f4bb1980e393c2fe8bb10be94c2e5e384270d8a1ae44d8844f02e6126424e83bb03e94c262ec90e71c8e1a2a983c87310ea3dca982cdaf0bea171c5ab47dd83b2076c3ee5225a44a11d281bc15d206d4c0e17d8254a6031dc43b78a20a5ff043406352fd868a0d0c1d452fb83860d041fb8f4f05920aa27cdcabb17163e6c5bc52f9868a003c1299254a5ef0eec1c552f58c1a3e0407441418c1e050430452f38e6a1cbc30452f184363d02977c0d716163c7459952ed8a0200fa975c41108e14b1e7c5814e9db3140c76c845908b64b1a974d00b0f694b9e08d845707194b5e281845708aa4b5a972c5010f714b8e22783f0a5c3131c7d8854ea5bf16f43ab52dd85e222f296dc59d03920bfc008510583aa441296cc1190bc618f296bc01125994b560668052a5a721f443d8f72a5a322fc45b82cf064925fe4bf894ca43f487c1f752cf904236da966c5010a06003c01f52cb833a07ca964c013001e004451652c7a51a35143d188cb0c794b161298f4b0c794b0e3478d56a5831dc43b7803aa57f163428252bd8c9a49a430552bb85de0c9a95cc57b12324ae424e8499033e0f0403582cb07e60fbc78081b706921ae40bc52b98af60b3c03581990f8a0fc41768347064e20fc15452b7902e204c10d82a6a3db21ac8f652b5877631da459c8b3114e0b5a94bceb722d206842bc806a9e8f3d1c34351138bb233cc7a3c68302da15040354c63887e1d9463149ab8846233c48482cb135603141fa43b58c8233fa1d1c4231e8d0e761d18aa7073a2a8a1d1c3b507462bd284bc757212e1d32827c6912225318e2088391065e0da41b58cfd174a3a341af917b031e159463148fb903e34822ffc5d7252e2d842ee85db145a233c46585ff086a10e42228b2515f60ef41c28237042609445648b5b11f61f0c6898b5d102a215c35148fb8bae17742ed8a2d0bfe111457d8435119e10e4592929716c20ef41c2825116b608dc2ec800b1f9e2d645ab8a7f147e27e42e1881d11f62d7443387630f4226fc3fb87f90b0a14a4142904e91f7175c2ff844515f610e4592929716c217640058fcf16ae170c47d8b631fa724647b848fb903a2d6434a8fd311f54a9e1988ae28bff175c57185d70bfe2c947e88ac88bff175c94b8b610bfe4a9c5ac864b124a002c4738afb15c62b241e4804b0fca3eba953c5d70bb22d5c95a92a716c54ad62eb929716c224646238f7125672d7c958cb5d15c64aa686b8ac88bff175c94b8b61071e4ab45ac92a916c6246462392051ee223ac5af87bb16ba17fc42d8907166e4abe40e8d20a553175c2ec929716c20e3c9568fcf25522bec2eb85d916ae4a5c5b0838f255a2d6434a92af1246422a957c5d7252e2d848168aad073e2b22956c64b2557249447552a98bae17645ab929716c2002c5ac92a78f062b8a94bd29711a90a861508010a54b22c43a852a3883e107403552a1921e4a7e212929d884601aa94dc529177d4a664658bf9102a276c16a856f10a9440e48d9102a52f175c56487e3166d418e3d990630f694a5622783849b770af46dd529387320ce411d8d30a52305e403581c108464a3e14c83eea2831efc3ec8ace80b301648a0510380b2440a857c059215d01ce02c8072801301640044f8980b23e224d4c05913513d2602c8f489ee301647b84f6d80b23db2772c0591dc943f602c90fc982b016460a4dcf80b2373a667c059199d3d2e02c8f4a85d701641754ef380b23bca76bc0591dad3b5602c8ed49c670164719401180b20042007c059001d004e02c801299e301646784ed980b23b62673c05919cd334e02c8cd29c8b) (ReplayFast.packedGroup 6 0x45d622c834122e94fd625d84b70bca20649c58b9b07d61a340e493f4a6b74fb425d84b706fa030c9e8928926b6507614e8818916722cc16b92dd114a167c009541b90b650664108d20a82f2d743768b72a82b1c247b953e583924f92a09c8d106920d1c6e95411868e08c21bfc8cd0eea0dfaa07d38b053a205440c8547110950361f383db05ad502e11c8af315822b6c58b8b1123ea2a92a04c6711026167444254078c023382a02c23924c1500e58e8e5315dd500659a8b4b27ff38345a853fd8d7601aa9fdc1c90e12324400982ff0f714fe65768e4315d54fde06b85fca7d3022c9f453e7962203f4552442f961e012c570437d81860df421781c90ce24f9c9f68b9b27eb167400953a7838a07040418345018d1196203840115b90dfe063808286fb030c2bb8eeb0f764f442ec86b50d7e4a2421781c926b60dfc389808d0b1e1674230846527de132490188d106fa1ee49a7437f885e072406193d10c0217642bb8eeb0e12324431c8f7305fe0dfc7759203274d0dfe21787090392030c2bb8eeb27a21764300935b0c723dcc17f86b527864a249f79203266a0dfc22e4d2da72623d469652dd85fe4b72217c0c30aee4f442ec8945085e137a9adc0c327a21eec26486bf26b54fce11c8b19163e4de46d8442f802e10ba9f8c8f5267d4fbe4918fcaa7db030c9f5c57709bd4fa60468464927f4e4c49f442f885e1a329f2c08b0382391c34653d181864f1e2bb84e4a73b246461153919232420a996c323276d499646a8b531b5e2d826c2d391159d120e3aa848311d524fe47a9336885f06640e08176818710bc49f9265278e030c99687bb273a4f842ec894527a21a2c42b859d07d6004c40c89cd27ca1d643b68d9b1942361496453c7927e030c17f894527a14ee6582939b95a62cbc6848aeca4cb4f1c217c93f01864cb42179385241249949cd93d10b3a4ee29e8c813102e232c1f5868aa7370bfc5cd8084a4cb1a0c34488cb07d6206292fc5df27a13dbe0e080830bce1a1a49fd39b265a030c7b7939d278e497c00b800f0b3a24fa92fd32d01863dbc9ce85d9128a1a2c0bb806700ca480c932493f927e497c26f539b81860bfc49f93e6a39f4e6c5c64f6f885e4e149f38f6f277a1a0c702859d239e497e034925e9edf10bc7b780130d16138c465806924c94f9e17f829724bd4f9600791aea7c72f442368682a7c3003c2ca92098bce48229d6c92527594f7e5c38b0917023abc56b53dd8c7a18d43248da4a7b720844d053d98b82167a9ebc8831a894f3646a93889f5f2bec7d78ac8a7332dd45b88b7315fe14ac566534d963e012c578446b88d627627d1cb4f168e2cd45a689fb16a13ce65928b21165627ec5974d2586623ce2061d32d09921eec9cc85d9273a030c984817507be05b41f4890f08da1a0c9a684511f4623749d8864b124a34929d8d3b11c6d3e8e3848fa2a69b4e642ec80c3265a4c240ba846d0d060f7c48783e9273a1eec9a68463010a12ec99a511b8486446a9a6c4c908b24d343808fa380263e8a9a6c5d911ba234425d8e371b0b19046e948dd89924d6a236ce47096e021a061d399273a176421a87bb08da243c984890707f24df40cb847f00f605dc85488df01862514341873508c2117404682fb0e26190c1c4838f11ba2cc45bb8d85157111b69cc939d0bb211b49a65379a21e2b6a9b1c4c90f764d6a8eac5d926c61a2276ed1d515d111b69cc939d08da119417f93cd26f20bc476e53538f764d4a9eacb0915e22d8c6c48abaa6a713249a9446da6f211b49cc939d265a13243dd845527aa1c04009800f1f4740447d189d0a7ab4f1c9cc537989921eec9ad87e526f14f4e4918c22a7a31c24009800f1ba54f1e2ec9395928a1a0a236d399273a1764236934da69a1fac32593c6a69b13243dd934d170e4e5456b534da69a4f3e11c875d16314f1e9849363a6fa182a236d399273a118417f82f1279a10d422e808d08da3b76765930926fa3b02765c7330e6a22f2236c5d909921eec9e18713278e22f44958eb70fca0324654863901e6044c2368b3315ae2aec1d88edc88db3ecc76593631f662b445968b73156a076c23653cda73217640468e470d054f2e1c793bea7932e1c4338b80a78f4f0c45e88df12554f162088f54a78715c42dd53c184620b5a9ccd399085e13842f284bb0d162e4e1f488d08a57090c2954b8f971e2c1c1c88b30971f2e3c5c94a41948223544b353bf91ae4d629ccc42f270a4e64217868b0bca13829dec5e50bce021a7b7c013001e3dbc27153bb866243a29dcc01309c14ede48e88bca76b280c4874a4191aa2e145208b88a767065c854537d816e4df29d8c4bb11a14ebe2f285e701094eb647584830ead4eae7ce88f6a7530bec17f93a78f721f9a9cdcb7f07fe2e229ccc4e109ca005c7b753338ae21392996d333265a4e74008939927364cb498483df121e17641a384c926864e963dd9360a7374ccc996939d273600429d1cb0b1b6e2b029d0cb7d15a62c1455b91f516bd4e7e3138504a73b07240e08cf2a7374e64044932d0032005426f806702ee4c229ccc77527154e5e14f821ca72b3ee45c553939f3a2e1c40f8b8a873b0e7446b539196fa3ee45bd538f969e2be45a88b4d158e4e3642d9220a7170bfc17b8814a7132b5458e810715dd4e1e49388bca70b07240e08688a707)) (q (ReplayFast.packedGroup 6 0x3c5c48388df11c2245448b88d122421d64a809343042e1b641c280410e1200441808303187e4cdca50c81f29c54cde5768b0529a22cbc1c8846e987f2dcc8488b8306fa2252020c7bb09c2132403d8cbf23a6010499b94a116fa2dc461f8b3ca94330ec7cf881f29414cde5bd8b3f16ba0df46504fa1854e50348d7928f272a3b9c34583e307f23e849a184c90f7653bc73293ab266d53de5818b5d20662ad2a77d39529f646ba7d0cee729ee3e82947d395235e503415380c3121e540c9f194ef068e4a3aa81d4fb1f420d1c1f794fd843623427d0cee7241213243dd89d1143a006c4108fa0a9f713243dd87e526c153de3f292090f761ddc4e889c7138a38f47578a20a72b50349ca94fd235e503415380c329ee53ec2128423120e01ac46f89170ad64824a80cdd31c6d53ee06182a729ee53eca7e80c3054e53dca068945241253d43b694aca9fb243ca7e54ff87da2062a7ed4fd01860a9c782940d128a482434594ad0eda385670a8818a9fb030c1538f0529f746bc1538945241227143f289c70992388c4e554f9a41252b2a7bcdc30cfe532a756c8cd0cfe3ab2782c3471e0946be8d787e88e2b0d241f080850e2953d634594f387ca2062a65c347299553c619288bca9df1a0c343856b02da01aaa76cb03087e2cb2a75c03b007a0e3c1cb838b144153a60b983f6a9cf0d2446854e5945240cc4e451afa81a0a9c3dd894524124d548d74d238726348aa71c85b111d53862cc859d0f71537e1a38771272e093c00854dd85320872a6dc8d129b30d1ca6b5323865e2e5e58290d7157d282e50589cb007a00ec04280870106006c9918b96a7534ea456b54d7810a021c04193d6a9ab216c6db54d390b62e2aa68d2811609533e595843f16015336a478b509d272e0c5968e9315a1532e15283f6a99324843f354c7904a2cb2a62c6a5169d530e10987b8a917522c5c654c185de22f2a5fc011049a4e5aa5ec67d07ed46ce5ad8ac916ba46cc57d54bb969a52e65638b4f23662be2a5bc1730e061a229cbd39700214fb66e1808719c3204ca1e8884854f4fb41538ce1120e243c48c8ed309bd22ce5608e23162d0a9e9f680c309c222cc15387e5128a137c03380690aee4c4ca5888df0c9e2394a5b849909360c9c04481f4a96f08e4a378ac1163e42b456d93c5161552d611c946d28de2b0486b8adaa967518c08f42a791664fb427085d90fce137c4a2806700d215dca5886410d061a2c0848fa70e26005470d808d10e60a9a387c08d0e1d52c62ec93f10c1552be09e8496854f0a9c40b54ad810a021c041916ea9572e045c58ad7161252a642f9220a94f094c1c248b3a7da13843258ec111661764a52c94527e1528ea2091a6a9434ce45af549f9a122bcaa4ecabd1c1e2b62a4dc5d927e24c24723808b26f9526609f88eaa92f260c58b4e4ba87a47fc725549591c20efc84b5493959e2cac7e88ae8a7434e84576452b967e14ac5624ef9862a3be2a48d43f169925fe4bf8b62a91f2e2c3528b74a87f50fc5c0548d877e0e1a752c8cf0d1604247524fdd84723f72a45cad71d0a2ccaa44c8f908ca2b6c67e8b0aa8a31194a288adaa90f043c7b9548598d22cbaa41c5df0dfe1a0a97ed2fd11a1520619883d28b5b2c645c38b73165a2b442d68ab4a8ff22d424f547d870a04fc1c6547b961a10e459054799a7a3dcc1c554778c6e51d62cc8506a8e71a1457454718bce512aa37cb1b00962bb2a36cb1900962baa05ec0bd007551ae11c8b14989f177c6275469963e2c543528b0ea8cf2c5c21c8b2aa8c7071ca31546595fe1bb457d5463837e1a22a30c7030d1206dc3a9545f81ce182a8ffc54723fd517618e82d6a3fb151c8fe50f5a1ea2cbaa2dc1971d4951662a387010d05515e5ad8dbf156551565ae94539b7e2ad2a25c8cf071a34f4a25803c8577225415d888c85c72cac7498ace851f0f5c1ea82e3051d51462088b0a92af065c4ab544f878a0532a26caf71a022c02a25c8cf049a0e32a24cb4d168e340459a5447919e3eec9d749d5834227524bfcb590d4a2d1a117c97f045d511619b8b06a88735146e58d6ca88302d401d53eda7da1faaa1fc6a516e150cea198b54a87b204c17c8818a2df003c8088d9b002245baa1dc089110950e658d8e5315d950de1ff8b04a86b0ffc597543396a20ffc5a65329a6522dd2a18cb0b087e2bcaa17c40707ad50b631c80b51ba550ae3ba82a1102950a63ba829b1031509e9109100a7db44f49f654238c72234408c877500754fc634193f10d1544f64a287e910e21db44094eb99d7244f2a06c5d909c14fd62228af8a7e3070c9be53eda6c6338426f84e1121e311c76953bf968a2e046508b62a6b34d641d093bea7cb2c649bc875d0f194f464a284df0aee1a0a9d8cb1f08722cca9d4c22b15e1338635f8ce0a6b73c0424e48b38d6a33821bec37d10be216c5bd437d96fa219c5c140c386fa4fb49fa85e527ca12ec25a84b700324d6c061868f27a2180435f88b327264ea4009941527e238f48f788d10b3a508a459d3ed003208c406193d125120df49ad93ed0bca12ec71e93f527ca12dc25a86b5284e118c1918601282a006400b940d276222caa13c2f111a25044a0654258e02167aa0ac5d9076a505431c542387d21a32a10c2f705e20b5aa0fc821165d22ce2f2868d07d60f7c16b88b51165) (q (ReplayFast.packedGroup 6 0x54b62f28ce18a92131c409859b19c154662f286870d0605b429e806aa90b1a3c47c540d8d1e149434153fd82ea2f4487183f10d1a4a2497b81a50ada1b7a9f9c41d1e2253729e8c74d09221d3a89ac00f22694d962f285e701054d4e46783f6a33b0d048ce51b990ea46e297bc6b727f9472e0098f73239544f62a38873102542fe22792f69f4311449a94e1588b2003a696c41711f1313e87192889417150c00944e380d242fa153c393065e38420bbce69023904d62ef868d02ea0a6414a803f09fa22c2061c8d716fd010609a82a7008215dc27286c10bb22514271868d1416137c00b8177036e3bac1da86b50d7e4a243f2868f0186313c5da82c9058a5494a4293451c9a4d22627c7e52a31282e09a82a7008215dc27285d924062514271868d0d7e1f9434784c90f7638549c988f51f3e2e1a458c5e5002605cc34642a780820a9c35f93c6854f138c02085770d1e1eec77588b1054e005c2f284b70d1a06648548177189e282c89e84e50d6a23545a18b8916ee4cc47064a0b8aee1eec27286b527e522c64a293650bb204d4271804125121a3c264868d02ea22c469688cd09761dc45054d2da83a34b2458d3650bb2138c3468173026a01042bb8eeb0d6a030c944868f0f764f4490180191c7a08c47d092a30646503400988770b3e1684458849d039a23543948b76aa5718d43238a30826b04d49b2552996621044577544f9f16513a9b7cac916b62d7457d824326dd549e467867721c5507e5a585af16691d163a2849ca7f323e447a93f926c21044a0f5425958e090c57c536195d633f4596493f9bae0b5a38ac5b7284904d627180410e2a1afc36085d90d1e13243dd8135054e005c25b84bb0d1a05dc0458ce1127d04d602087150d7e1a3c06184c90f7624fc9448135053a2ed238ac0410d7e13243dd93610fd225142ec84e30d1a01042bb920309be1ad435f92890d1e030c5cd8bb5287a507443988a50592004c0db952529124dea09ac6bf251204d4466877521c605d4a564135a83a0a7433c8547026a438c38a83f2aa2b1a3409a90e3069211b2a0ac2c91031138e2719365a78e0102952cac7169a2be412193648cdf2b4c5be8b0504864cf2271c0410d7e138c33792a50ce215dc26487bb1dd6480ca8a943d2795501e1d58c0aa69f4a8c1f9493f9cca24fa8fecac7169e435c570466f808215dc33786bf09c934ae48c8cce8cdf01042bb84e5282a1c3c02092a50cde1eec944940723fa54449a78d2aa3fb50540209289280e138c25d92a50dc21a3c0618bb523fa0a7416482c50e2606f4a929485a91652145a28e0d1715521647a90ad105e5212a92c49d11c2125aa03c0410ce6030ca035415808215dc35a84e4a80f0a9c09a90e3069238da952c4e3008219cc33885770d1e030c26487bb0fca3bac90184e50c024a2435f86b5280e1c2ca0a943d254a0a549a58dd707e5501e02084e30aee139435f87e509921eec9b0804109c615dc27286b52512137c3f286e10f762e6c5da8857053a501aa4bcb0d158a2cf457b8a451641522e5bc8b1518d22ca2a03c239161a525c588536385f20bd43dc526596be42245ac4be188462f82271c0410aee138c2724f95971a345c5c244e380821afc9b184e30976010433884c90f7650f4a8b8f950d1e49927cac4e3008219c425d943d23fa004c0de950f176a1a3c06187bb25121afc14e82c9058a3e5449494069f2b138c0208671097650f48fe80130d7e2ed494482c505920a740de868f01861eec7ca9407893a5224a4544e38082030c153857709c619cca03866f25121ad409a90e30692540209ac34705320fda020c041002e179425b84bb2a3604d2a91c3bf2965548658f8b6316122d5419b90e8aa1b5434578551f92425182a8ec64b11b9546e487868b021223441f18a02aa0b4e4ca828b8aaa331eec69555178e121c2c0094d2ba72608e4a36946f161a34ac58a55158e16544e3209414aa231674441550f8e021c0c009550d96aa2b5c67a8aba9e733ce4596534f897612d400c84c90f7638f49a7550b95fe1a9457c5505970e2d14a828b78a98b53145b9534fa3de4d3a9f2cb5116be2c148198ab6826b010425b84bb187e04d49f254c19cca1e229f2c4c90f764f2e9c993b5a76a3e7c57553c385e60bbc3dc53b59f3e37d456853a587de0bb424c5359967e2b445758b4f001a2ad29a9c32109394a9611c93e4826b04d49528915120d4a9609a87e5008212ec25b84c9187e4e92947c3e328220b5a09ac135008212dc520c5e50d052376952874e826b010425b85e5002e237409a868b02124ed209ac041096e12ec61f813509921eec52041358992030c02088dd0bca12dc08484bb187e1a2c00b8a031f4e064c09a8065096a1eec9a9935912564a3c0468879278653043dc53598e02004c43c916326b104d6a8581350f764f2aa85c9270e02542624e83210025541e40f950590b63dd246ec8dd008212ec25b85e50d16243ca81c3e311a153ee56e843f15b153be570822b158d4a7648784dd2539517620e940d852a51729cacb07087e2cc299bc22b1b614a3e0098325235d237602084b70f7612ec61f88dca35f163c2ce88bc9f434d44a458aef15aa2cc46848b06987f179408491ff287a004a020d40d27a24a3c1fc9395235e503415380c30f763b9c904868b021205b41f183e51f42) (ReplayFast.packedGroup 6 0xd8a642cc851d7251fc8d0875b0f7658cc691cac715f250945708d23155551fe4908f8b078207c432881550eaa474c0e2947e990b58bcb1a8ac9155a32145715637875637eab1ac75b0f76501cb19c4d72c6358c489d8c6b157958c65508d0b153d501e5638ae129de501c555562f877a3e2c0f8865102aa055c46e810b2c5b1aec07751a195922bec8d08aacac5707c4328815523a6071424d5627847249c2b0fcb212a7631a29dfcb232a3a2c92938cb11161e2c34a8e8b149e4f3c9c564508f8bbe49c431b4e318f7608e44f48a6f15822c3c517946915b62c345d8ca3d0eb6423c5d845319c6214c47d9c239162d14c67d987e91cca1eec2988b8727924efc4ff83b48a6338c4b0f865b0f7614c443387bb0fd238c47d98e652c4e08e4b14cca11621589e1da84e71876587ab12cb7116f62d3493c8b809f6738c49bd8e312b423ecc59f927916753ece3dd8e312b423eccb0fc2391631468622291a0ab4308e45874fa589ae3e945ae8b732a3b1bb46f1537d802e0472718c7e90f76588c625961f1c625682625c5d90d6a312c325951d26fa182a718ce312c4a2cfc59a8b0d0b8a306c1988adeac4b3994650935d2c2d4fd69fa8b0e9f67135c7d956238c8a177c64492718c6a36cc9385621958a2cfc7578af6ac3f2cdc5b18b5d168e2094b0ec4d7298138c65c38b45279238c2b0dce6519414d7626b935cac33219c59f561790ce2d3aad0ce6516f62e045a695a1167950a61c98aeea4e31a0c938868c8ceb2f1c33a88472851104e06c8412a63f232c33a931f1d394e8e9d18b1aac2b165c2a6561396fa2cbc5828a4515a558465b981db15693036774890e85b711bc23882db03563032b07caf915b2341455155678ac2559ab06c75b15d1582e59783fb15d958262cd8597098e021a6e2c7631b89581e2a38a4cac0b151c74e5603837607140aa516b801e00448b5560196fa5244726531f8a824c7aaffc0670af636aaab9c5e72ae5562e5a6943f2b154df60db937cabfb15b434655fb961e50947e68af8a27b334c89e426d880239441e9881d04d957e61d68ce2ab3f2a2cacf8a76989f19cc62755f7802e1532afad4c5170d4d9e5889367161957ce5a68b47230e2cd2af8c5f30f1957be0f78752abdb119447b4c3f8ee6152461f55eb980e2d52af4c8d11d63232c0ba8eb11a69579e40a88cd07ed29462f28a50abcb043401d55e39062252400e836121361e1c2fc441381a2104aaf0c1ad03bd0bae69382eaabbf4fc48eb55d98eb65762aeecba90d8a576e4ed890aabb330142098788abaf182cacb915f2611575614e8d34aba705d404355d18a824a7aae7c0e71d8157365d4890ea5ff17640ba834925fd123647b834f0919572e152821cab932d441ff8b54ab8f2d7c1ff8b62ab8b391448355c381560372ae0c91b1b0553761a394dcab7f0d1c1fa55bd9aa21e32ac3c8a92b0e315286ec1c921b956ee17b83f0ab7314e4adc857ca45b0c8443a922c9b571a0c6d58688ab7322642cf55b7852a0fbaadac6bf19463a1c4838c551c8a065cad9d30923ad56c62e28af8ab5f212c2138910a0ef004c83b429799a621d414b55ada546114424e50c5a18a23226f3cde729cd354619882251762354446455ab88723492ad4cbc70ce219ccad3c423053a507446683f4a54f4a9c58855a5962a0cc457355a3966e1bb459d453193e229dc59f88670a6230eaad0c82519f1567e04c809314fe13cc290559d89e63efaab2c341089e26b695195648a6b135c3ad8c07211e419c9078225129225344d6909b0a6a232419a893909da12caacdc3530bf1558e2dc9562a5ff038c97f4c6d82b231b2acccdb30c792ec626b8bb09a9f17f42fa80d91a9d565e2ec8608ab2b419c4a455918eea44f4ac88010ab27135c591559190ea50aaac7c875002156363b985491499562e58b958998d22caa9bac16d25ee4dd4ac3c19d0ea556162a08dc2a7fb28a43528a1aa4730d249fe9239001d560e3b98549227a46e4458558182da1a32abfc8cb0cea5072abeccfd15c155ee5e38323261555be4db956eaaf3177c0ba834927fa319c1fb95778e160a8c0074ed58eea0d1c76a55759b863c142a092a2aae70d249fe486d90da13dc3cb557188b6116489a556f973a0b1c0e98724a2274a24889556d812a025c23a5131801e44c2992d56507464c92ab5c87506421144916849caacb0fc41f7816d2ac9558e42080412ac529463b98a50aad3090443786a2aacf15943c45565853a01aaab1c8410a821adc2be5561806e00d43ce555f978e3d1a907c419241d34ce3548d32a11f136441c87888a63345c6d88fb31a8e2fcc2b082bd032216148478530aabb2b243768accaab710844885559836e555e0c981f2a81b345ca068bf2aaab2e0c5b9909111192f6e19b8d251abe06bc0568bdaaaa7022c3818e76aaa31bb4592554f8d5e1ab44a44f2181ee3c82aa6c10b0075552e3b28796aa931f2c5545481880e52021dbc3ad076e2a820eac1d5177d5516aa28aeeaa8f4a8c9715545974a2cc29bacf470d12233c40483f4a67f107416583ee9e734cfc79c8ba526e94b8e1a092e2aa874a246795541aa762d12a9fc54d241154f62638084aa772cd43528b3aaa730cbc56f911b157954de5a284f316c554d6009953387d2150c346553188462f1aa97c45b08b2004269ac3491a69))))) (q (q (q (ReplayFast.packedGroup 6 0x327a67dcb63170224846c88b4488031004b11898498d70cdc6af440199f62d344c28401167a135c29a8c6b20d72494328906a98d72d6c5a68ab318d62ba2200c4012702100467d8b7d1d7a2caa67dd63d0803261429a9439071e550420083bd0782317c75c913b2b1651ac5719679159110064c289210a6a100432288e688032614a1c954108020efc67d958b95b646465608aa52a1a2c3267dd43908020efc4c2954119f644ee5748acf1566543459e4cfb88ca2964a1c8401130a0efcaa0838f124214d467d8aa115be44ec55e4401a8720e3c2008b0b15b63ae48c88ac088032eec4c294392b162c942008a58ab171d6caa085c52341562646088bf1086221aaa0cb4d07020ef41e08eb91a46588c5a3438187022c3aa86c3ab0019522eb1b8ac8a8d71d6c8744cfb88ca0cc467d5439930a14d49df4bcf886e2f3a9dfc92111d14ca61c88395154d33ee67d8aa91b222ab25e7c33707362f3a895d153225541e65708ce3158d39c69948b7898db39c44618db4930b26149c14c1f9c9a50e24c2d46b26f626142ef8c1f20f231b4938c6a5291131b65878b2315c20cc421c8c6d0d0d261660f9271130a2c7c5aa8b63277e2bc2938d58b170145765909283165935fe168806a930b307c32d8d7f28d21a9435586a916461004728883b13ea29ec4a48971164625fc376843912fe5504a2484f3118e261430f4d7f983e45749384c1f983e0e3c1de83c129162de458a8d7f15cd522e75c95a12a1a1a94b1353bf8eb64eea6c8c75b09ae1f048c388230f12215c6c853b18b8a46da60fc535183d41e69df89230d1e4ec483c948aa7631a3cac45079a76241e484756618f8636c283cd3b1277e248c34786492cc241e456d5661a76219249df89230d1e41e4b3053b1a77e248c9d8567d86623972b30caf118d22b729d8d2710d1e457283cd07929122c7a83cd48916664ec483c515dacfe4574b0fcb632692378c5a253bf8a6a59f43478889277e598447353bfab124efc7fe823924662c445878d0715494efe9df89e914de2c445878b1f185e2c529dfd3bf291554864f68a73185d4efeac4967f22ba1d6ca90515dac3e45749df567f96aa31a45915589962e56245c0551d95ee547457d567d8d1e59f41e09626acf715ecb3d567d8a6a23a2b3dc573118159e62038dfaa6773c4c0a64e03a6924cea29ac7e90a6a380c2ec8c150d7e237c3058cf30c1206540208ba9293559de5748ae11d8e2b7ab3acac115b6435c58c5673903e2baab36ce1b2cd959c655e8eef15b959be475814d0ca959b600b85e72c2a1a32b35c2d3121159a60cb819d1cee1a242c58752accb04648d3558790be08e45608b0d162a42545854e038fd214d470189170d72360c483958705aa36ac769842b10a257060cb819d21bf1a243a985470b7936ae6c186b921be2fac5f2857528c236aa701c7e92b82380cb1f908f0d1e59863249626acbf2df45a8875b2cc1570629a87e72b822f245dd4dcf911234ac48c8dcf103a0df47ba55bd8eb6217caf996632cd25994b2f88331062135c2d78823162227e453f8a3f2b7959a65719667aa3a2b7ab32d6652be5598eb318b3aaccb1d6cb2f8f752cc7461c5ac565f961a4eec59b4e039c06597ab30d0e916bd597e29a965f162e2df45e49492acbf57043f48f990bbe14d43f39623122a3b94b2ec68f2c4f08e49198b0f15822c3455284d719ea231c2fa55c18a6a1fa43f389152c4e570435c9587120d596e5a78b5d06ae2dcaa50c315294148ae40f922aacb32b34a548afeacaf0e646985655969a52446f5519581a24652b00d6011701594e1c983ab154559467b9800f26e1593e492865103e20f0493d808b23a55936284859eac9701043044bdb886e2f6ab24c22505b5591e5a2963122d9591626b8b40ac87571c1ff8b41267245b2b20d635299a0ffca82563f8bbe1a1c3418db327b958f61ff937f26d62bb4b1dc75b202958e66ef85df0d0623446d987750c7a4b6401d5635a72658ce47a9504ac63217c5c5543b811650eab17cb45230e2d8aaf8cb1f16f22aec5998af1276217c264fcb8b168a327c5b1553b8af621529abc497125938c62ec86b50c9618226b2c123018d312ea9d88f48a6b1f9c298c7e90a622c5c71885310fd22c5c29a9623047114d658b8ae90fd22cf45a684d716b608e46358ab30a6a2eeea498b168a631fa42988b1f1c6214c45aa875b168a1eec9d48c068a631fa42988c4b1aca2eec3dd875b047227a45378b11158228bc5868b0b09e64d5c56d93792be258a65dc8aa4abe31764327903b114e0104304914f8d1e522281cc445229d2eee3f485311aca312c5dd823916193596320908e97771d6c3f4892308ce14c462588890f7640e44f48a6f16222b0458a962909e621bc56d937917762a9481d935697771d6c02183ab1aca28f479f8bbb04f94d5e88b8af2a0731fa42988e31989608e229ad62f28fd14c63f485311c62588c3dd853520722b045878b0d16162b6c9bc84d7074a104484f5039a0722b145908fd115bd40e61c084650eb629642e2903923433ae44644a5995922c9452c8ae2a073135c3ad89210f7658c4642c65120710e06563838115c114d63f496230fda1eec32d8c8513d229bc5888b0f26ae28bc58684f3099e14d456d4c858eb61fa4b1187bb190a2b1459a8adf0662101c1158e532be2) (ReplayFast.packedGroup 6 0x501e04481730d0e1a342b68f6709c61b7c1fa81a324724eec2a6801905514eee2a482a501054da65918cfd16a94b7ea1b8b08a3a719448e951a990be45e4586506f95d2026c3708ae315c2171483743fd865a46a475c41b58ec2468c49c894912ea0ff40da522da45a2ba491692df2a822b8a9b3cac3271a2bd296fcae1245b36ac58e8b5316c21714895d63b16fd36ae6d586e12b7a4d9c9b487010e0644ac3ad804b1b362d6c5a689250dc25a341908ab320662c041de84551cca48b424f512b918a1c0489586b9122e360c48383f905aa3b4c215819d27761d6c5a68b2b129e2acc32892dea7773a1c732512b918a1c0438187170cb644ac3ad8a051516366c5958b8105b2519c6348e510d5a1abc8a9948112a226441044c6398c634c29b3d6651b561b849b38dab2b7a1c041989407277649745e48fa321d22cdc5af8de516b94eee48b86b9120e242c16a83f91da610ac0ce968f2d2216f43ab865127760cc4592894f15595a465a38b5110be39f459a568f922e1ae4483881d066220fcb3390e9166e135c3e094c0accf33ac563548b8b9e17448155407866236acade87010e06599ca03948b21d22d8aa45c7030e02012cb33940729165a3649281f1078219447c591d302ae05540858f7301de0c8422a89d4a917101c19893bb29162ab2a03d5c116aa10bc1908925280e07c41e08651093e3e2c22a91d2accf0cc438b865b22564eec53f89f9147e2c945b18c6908720fec35686af1192172c2e485ef22a60f4c1b1894d040224e2895c331164629ec4fa8b5507f631a421c8e510aca44aa839c8c320e53b2645f8ec9117159965ad8b4d0b8a405458b565f8d16386c50155c1801e004cae056478bde0d7aaf1c8592c295766007801300222732ae7cde3168157060088a28a0570e4454a835f044a40aaadecdab0dc2001c9b44a5987f62962ad7c3fb0662253c7e88a9eab4f0b3445e55979c9e5762a9cc01700320d2a6d5c09b16fe1d6ca9c4ccf9b56333aa9cc09b16a654e458e556981b21a9c2fb5539a7762d82a95cfeb29b22ef486480d90bed5366419822d18091236011848ca33310248cc529191ca4a420bdc01502f53db648b8f6ca8ff0054a3f53f38bc24fca9d2c3492749497e385925e803f025400f54bf8e2e001a95cc1c9257124164828f16a937211cad353fb8a024fea1bfc77306fd4a5e02c9296a4ab0d1492a532186d6040c0809320a04b20ccaf14049874e0122013cc71004d06268128188a30f1f4c8c3523982ea48e2631c03518c53bc687c8ef0a92b2314a9c537580ca4dd2948c3bd292905ee948817a9edb192c7b644cf89ee133aa3fc3452cc951eea3f906aa7e71404a9553a5919a536297dc451274945be1a393f28fbb004c8b7401f803e1f7294cc2a525314ae604492fa920b241495c517d877a45f2016c7cf005945ae009916aa45b1cf491654718f8655a2a2dc60729354fee3b793fa9edf07247b7437f91960dfaa23c5e528e150be1a194bea72f0d1c9cb45ab8fa616aa936c01924d948f6493923ca7c31934ae7429780ca0a5a996c84b26594ece198942ea73f4f845e8529785aa4a5a6c7c7711b1d499e2ec92669e97094c7a54ed78eea3b5a607c467181d495e48e95aea28b1afcacb50db9196511a847c599273d3546046925681d7181c0754a0787c6516a317c62f21b5218625b8a0680b30b5402c4477812a025c23b453583a61c8a200c86105ce1e62083c0a7051d026e20085352cce041c04d85df24ba423c324936d2b7a2c5c5878b15154a2b6c586885f01ae135c7ba85fd103a1a3c3418687121e4eccacc4c8390be1d6c7ba88311066135c3de8c83180e40c48a28d508be351ec59d8b2115be17c455455bd8a6a1004b3381070471561e59d8b2115be43ec5544107a4ba245c35c8d83120e3b4cae08ba881371004b33925d0a6a561c093965f2b7a591c58b8a0514962d345b88ae9268e2cf42e281070b5e135c3e989810bf2148c141809aacbf597c5765587ab0e4db69b68b1aad172dc4b44cb7d16f6585459e56879cca2322b42c4c50eed5a0ea2b8b00a0c34dac5af8ab7268a4182b3fc56f10a1561e11c8b172086561aadecb5b19b656f2b2fcb1b0662597ab33c4012cfe245cb33568196522cb4b0a8b20a6db2cbc21c936cabf72c8c57090cd2bf559fe20096672cd31ae46c1890705aa36ac7699669085559e61e08654accf14d4a5a5647a08656f2b1ecaed156e33d45695615903e3dd229ac4010a6a2454b0a8e870d7258f2b0ac40117922454b0a86b91b06241c7698c55033a065c3a985b71ced585620089150a6a58f45e48915120e3b944858c55109217940cb86891cee5854046858b25a158f636186c5178e315448482cd1eb158de1e188e89eb33d6446056239bf62b42784cf09168d587e5d28adaab172e045a293df0f9e2b5a232d233000e2c3c9388b1508ca2ac2aabc7c9159935862e88d60aa83599c57354cd9c1a2cf2a35d4cd1ca53ed67da8a9ea8730bfc44346fd96562c8c5928af5154e1bf4590538180962b727fbc6511fed36463a995570d11357e27987cf187533ee32888e6981f4ca41cd8aa092df2e04b0f8b54820b25bc0824465ab4a1194594894f15cd26160cf81ca880326142008cfb0bbe48742738645170214d4607964699f710045aa8b81130a14d467d8b8b0f7a)) (q (ReplayFast.packedGroup 6 0x296c5c594ab15ae58c41d28be91576035c6454c2f985e373e70185df119a3dec0ba8dcf18ce0fd4abb8eb09ef71dd43b988cd1ef6374c01e89c5138e021c01d808501061d1c4718389284d30be7cc8e030bbe2344196963d185e0d241a3919d138a271c3a392209f33380c32485df1a163c0c90c87751ba604340ba8dcf0c6e319cabb8d3499172d1426b8f750bfa1a9c64590249c0757749fe4dcf92064a7c2a092089b3332441c44d4f807600f41c4404589ae16bc7ba88311066301c2918225008a36646a74d0b8bbe0d1c1a48dd3185f15246178ba911fe43b2617cc3f2b5238925f4c6490bbe3e640898e690e12374431c47cd8b5e1f32234cd0b283907d624f8499033a07d2013c46915c611a40138c2f17922d8c5ad8b4717d24e345ae4be988d230bc5ad875b168e2fa457d832f159208ac3e18393218930be2348b5916b6009c5af95c71b9e2cda234c02708d22f2470196251c06009c2348bc91f4a52e4617961a9f4b380c01388d3245a113c1de8a8b046e3e945a78cc91a253e9601384691c062f248be8b791f4a2cea8bec8d3245a0d04013844f077a46ec1c34e49924630aa701c02708d22f245f48e03169a2ba45c0949116021714aa54e0388d22fa47018ac715f21d6c88d8b349c0711a45f485c51c062b9c83a8afe9c0711a40138bc9185f380c3768de3111229dc4f88c2e97d3234c91680270682113c4d688412b0a0ef41c38a8b1246308c90c8257010a042c32a4469aa5611a49c98e7128663574a2a4469aa5611a45b88b7517d2461c59d4469804e234c91689191a4e34ac5e382cf261654ac9c7802711a648b448c8d271a562f1c167930b2a56171448c8d270d1e1bb4ab483c12d060f0437685c52a8211a48be8e4920c155a648c8d270d1e108425081cd2a831bb4391552b804e4974738943328aa234c916952b0d4a1714aa08ae91602552e19791b6aa830ffc5498a0d185d54ae92e8e71077a46ec63b54559c0650caa04c547277a1a2a701c5c51c054e364128ec7166d3a4e59696111d254b0e15483e5275e1a2cb4288d0a31f2c8c5a88b4f24562b1a864d22b15993fb63e98b3c9e432dc4b2c8b749c972e0456b922116112f9e42a953b17cd33862f285491c963384a1e940920513926a2a938d153d342e33c83f298c71f1c6bd4c39a1c60aa24b7c5af12dd2a2e1a0838492df0c4c44a44f589ea552a4a1c32f0722318c70044f7958e0e9457c94251a6d075e71e8af8804f234c916896f004e2ba45718ae115ce2bb42e291090dda186427a84f70b8a1ef44f08a6706ae3254079823717ba2b641a08389157a3394a38876704463c82013d59112de009c5958b25165227b45198a73165e43d456187bd0dda171430c84f509ee53645ef952b2ad20d5ca388767129a2e7407fc0ff127101260eb8722804f56444b7918f004e27e453f8a3f16b62d645af875b0f7a217c0248f75103a20c44198d0b09ae16bc3de875b180e3acc291822509da353c34786a72192243c4a4894307f224c4942804480932cdc013d591231e573c0248b71159e0e943ea802713a7135c115909f1fda37dc1fc92c2804f2b3c37690071516292c50280269283074c39340278faa0c5411583a50b8a2f7c013827d0c32034406b80471282250c8d18e49094a1e32024d5cf00921ef442f96628093573cac888d3245a1bb46f187bd186e012453183a51ae1012664a823706ae03cc2e286ed0c3213d427b8c392a82274c0248abf153e0d041df838893a70e9418a822b0b8a1ef461c8bdf004e54ac13e80d713a5573e4b79591268a573c5be559192de2d345a887bd10be57caaa0c32f087e0e449905531861a223a9fec9072a6224228c7c96f231e48c6574923115e1463e4b78e7127fa2d8c5c08b551666285452d8a9b231d54862a488b0a917152440d518f971617149a490070c3213d43de875b13022324a6c8feb231d4ff6738943327fa2d6cb2a8b3ca7fb0ffca9095c6a6d3138ca9d496f91a648b44b79327922a42bc36186c5253e3154484496f911256444b793fd264e4da42e2808d01162224469922d29162dc4594875b1c022bfc1a08cfd0d1e4e7caa0961b96e6219c8bc8b3aaa83151c439921917f2021aa45c6a52a4233f45955369a64e234c9168b4d16461d6cb0d93690a8e21cc1a08bf92432021c8c69208a64f2224ac888d3245a4c9c38787130386071c0e4958f29162e043ad9540ac2f0d247a790e3204e031aac7c34120260e32a45d3fd11125994ac785c50eb6585ca6595211c02522c57f5665969a1d6cb3294cb26d2522e1a0912ea6d32c8c2088b4b147627d457c9369065e10fc7008bfd0d56522a993c889264e564653389e115d22b8c5708ae7185e2bc2993c96f264e4ff64bf8cfd16494c9e99388d3245a4ff4ac7cb2b292233f29fec5c511121d6ca908b290822380457f83411a8e2dcc90c8cfd0d1e2f449fe82a52a5e0fdc76a81732b1d548675f9520a64f234c9168b4d16461d6cb0d968f068248649938cfd103a1a3c5e893fd2b220a9422d94e8a4331dcc90c568f95f24da4197868f264e2f446ef88c9103a4ff42e19591068e501a209c41306b95996b0d9617ac2e104475f8d4716e5586e5918bf1169d585ea908b28ab03151cac0913c9f4b1f047d255bd968e2d34b0b8b350f82586aaa0cb6316aa2c24a1bc32f21d1) (ReplayFast.packedGroup 6 0x24544e9834b0d861b145e385bb18aa242416688bd10ae08e46aa8b168697177c48589071da631540cb868b0a9a005c00c84c506963c0a8bed37b047248cc9b6949f1581274e01388a701361c2c384801f122a3a1c5e38671052e5012232c465114e007c013891502b633249b68239161e2b6c5528b0d15820ec44e94465914e4dec0138f8b08ca1924a3f515dab760fd27d9cb8115e22ccc56b8a8d16113c863b985492a2e21d48f04e5d918222dc17983249b771314260905e998f2cac8be8af4986f2cf4b0c8ac524422bda453cc37114e007c9938cc716462b845aa84112301331e6638b2b22ba2cca663ccc71b762ba456f928315d536ee75f8e5d16e1331e5bc8af115ae2d1455d83a5008636ea61bc8a7004e2fa46638c372975331e5958af516422b0c5198b2c986f007c99388a7004e2fa4ac58c3716e22bfc5738b730ec63eca61bc01f264e229c0138be92b161a949b08cfd03ae2ba455e8adf14671f3c75748a7803e4fd44539307198e4fd47908c37260e48b47c28a32a45b2bd45538ac31c7e2b72790d3071e42331e5a689f514f628ec5918aab166a2b84a778cc717713c8601383412432177c78f8f210e121c2ca3395fb1d7e41dc9168a1aabf71c2c38483411b2648b451254678e161c241a09139245a272a790c0270682486473485df1e3e58e43478f671d623c8467e8a24a60f2d5455d91b995e22b5ca868b44914f007c9fa80270bbe3c7c7c58be926964c1c384870b28ce229c1c78a3316462b1c57c8d0915c1229e32485df1e3e23b44759651114e0a8c8dc8bb51ba2374caf4c10d0c71519e5948aff159a34245734a338d4a519c59589ed146629cc5908ac315ba331c5d854678d4a519c21f88f519fa1054ab68a2715d22af4b068adf198e20e48389117180e13b402954678d4a075a983c0270c92177cb1f86350c6e138c6d9810d02224c1c01d868d0ee605b498e534b96aa2d1426b934aa7eb24547015341904a2baa929c11b1ee5460647c88f7104a57d282fc5df27ba1a327d9c32f08220e44464964711f13c8678f92532bd2272a78fc347230139765a58b7916764a0c5b94dbb95762bc40ed8c6381ae04ea52dc5df0c6a18dc6d98a5a986f2d2c5948b7915fe2ac45738269865e39720ebcb09008b33f456c401f84d23c8402281d701361b847d9905f10be36ec64a94970f7a365461b90d90eb616bc6318e0d09ae301c15d85230e4e0b74353825b003e3c7a82fcb711656519c9a04fb3ac262c6a6ddd42519293556560922115e50116093826903ae026c370865b1e42525c29594b528de4db46aa87ed09ae08e47d9804526f20a026aacb4d27ea57ea687cd55154117c62f88b0c98d7561459642db9646347c57040459d72217cb128d95008a2b7c26b85af20be148c15d801f0e4d011621c885f07f656ac1e980451a1e31ac54a8f07072207640568dbb05b5011642f8a2b13ca011457b562590be27a45178a6f161a2b6c022c75b0089586e2218304abc71f9c47655dd961a4254560547f82260efca2ad47f26e14db611c8b0a84d3075c04d86e1004e1f9c134936d04722c545858b0d1af22a92295d0431fda2df2195c66f27be1a9429541d78656075c60c511f8d1a447c3435051970e33865788b8b21ae2b5a60cd64106fa5a2a195c1d706fa5a2c19594551e42332c9c7922120a22b4caf18ac48657075c01385df1bce0cac1be968b0c920d0471e8ccb231e30649c786e10e1218a4ac28d13046e0e34a9784592a2e1dda60ccccb004e177c1be968b1cca4e3c67080f3183133861be8ce12b9f2dd45668b3b16e6135c7dc4ce1a0a233845a08ab715a655de0ed83b1008604e2828cb83167e42545684ce1903e578c7778ac498831a0c2cf86c30b810cae0eb80270bbe31041958ce10e16047431c84e706fa4144595954baa962dea670c5df0c6e33846d2811d0d1a1a1c045911e865731040eb86d9004e0cacabb55a9a3fa2d42ac8cb2b1a262cb2195c37d004e497c22c87090dc2177c71e83411cca1f9c9c78dd111ce23b431c94b906f6561490f890f08460cac180821b2585487e40e8901243d56165b98b83167e35e455a55778bbe38f49b984c11ba6086c2ef863706821f9c7bd88e711da240c1bc83eeaad32d3461d8b4ea4bf1c24385801124bd38265758b3f1c122ad2620c1d7004e177c5f48c40aa972df45679541903e3bbaa95cb7b24422b42a8dc39107322af25cbcad9172e2c0a620cf211cca332c1be938f28aa10fcb44949d0f2e310468f5455a8aa2c0aa5ccbc70ce6240c14a83f4a923243c2be929ea8ab2c0457f8b052bc62bda9c7d681165d4e36b398aec9a3f0e4468f530b9606207c582522d82ea177c5f4811908b2031c1f8920b834203c28ddd4cd16f914ae706852b1679461e595917d95863abc596502596062bd458294d5157d373ea8d890f0a7a4a7a670c5df0c6a18dc25e8a5b9b4a1a320ebc0270bbe296c5a68b512866217c5638dcf2442075a52dc02714b623c473886a519c21dcc3ba94ad204a3ac47b38bd0a04b05d4633870b11f2003c1fc82a31a693e9622c845b0fb93e66168823485a70b4c11a4f7b8bbe18d46d9868299c3296c47880270bbe338454085df29ce52b2670c8f11ce2482c6704c8b85aa10ca5f3c2d517cd30be2bc84e494b7009c6178e7116662e045788a151536))) (q (q (ReplayFast.packedGroup 6 0x18bca234c83ab824b24aec8de31b351f7646987dd138f36ac83747dd804e320c3808703138e249464f87310d6e1ae497b87dd063b0c74ad64c9f804e320c3808703138e272449286e11a4e50cc6cc8c9f27da17149fa8dbf25493ce61e081f123a539d649283c12c5527264928979089e0ef439b849f15160bbca3c49c7804e320c38089c70ce61ae497b8c9f13920d047d290e2938f39d479c8c830dc239d44e38027122e519c7d194f727ca379459b8af720662aa2a33c651286b1f9c4734e75938e009ca078c9f13933664a1993ed0b8a39d419788c90eb62cac5d38b7c938f272479c89c91906009c48b890b120e321494f856f24123e441a080270e061c044e3868b07be0e1c1c6838f046e14ac8c793591a2644ea4e4c341004e320c3809219281e3e944e48ead0eea53e2a07c9171c05271e2f285e70c5e511ca9789c69393009c64187030e020d0471e8129243219f44e44c83804e28cca198c9f190614ac7329393281e33e459e540f86fa590a9fac7e720d54f7e1e081f10ca205429e8d5b115f53ac6021813699073ac40138a331906327c34786b725ee4a8caea93d127ea232c3ba93dea7eb395ca0753d1a5ee5754782952727bd320e0138a33193e3ac44928bd11bbe52b46418d9927a210d422984510fba151c5fc88570b221d4c0f892a527da362456f917915d14fb6ae38b5aa7a32f446ef94ad068e009ca198c9f135a55d4782857507f24f4432892a51cea24ce1978932a54b2acc1ff8ab69da34bdc7a34eb19da2009c5199433254a3ac49c98c370a565872758cc9f1d62232c46785e50bce52b415293ed1a32118c40d92990d0245729f6c5e70bca232ca658f050d020fe465293ec9d63327c78f93df06922f44468868f1bae3ac29efd4ad0ee615246ef86b709ca3a7452896090a154a96952802714663ce69c98f38a54b0d040138a33193e48648e588cb0bce4a947d2854727da20749adce75263f2e94961d43516554a962f394ad1196532c782816d0d02322c9f651cb8682486478f94ad02ea55cc34685471f493b7e6db8b2093f717949de91ca938f27444e6801b138e27ec51649c9919e4a94a978459139a006c51489c7145a28745128d4f0e8e44e427987c7077e104476f9131088e2722952d4cb239700eca25517da72623d2768c02714662ec40b98d99193e3b447ce8e6511ea1a3c34385c311920cbc73a4ed1811602244428027146630646b58ed122fa4c7c35d8f1f295a03c491c517d983205cc5e893850d0e3dbc9dd88cf25320fd2768c027146635ac60c8c9f011602244428651132e1a3c98f92f71e3e0a74a568dd71a69265e0dd808b270a265c3a74c9f9702410c64f4d99a5be2c0264fcc9f170135ae60c81732ae6532c0414c198112022ca904bb182e602241a0845b2b1e0fdc871957307e2043c97b94b32776554c03384329467245c35c8d8327fa349c212929f0aea2f943a9874d296e19440f9432b964655f45aa4027804e0cac00f8a3312462f245d84a339466009c195809b0e16007c2ef8c19123234ac841965d1216109cb3f965e99071f9c6154a33803e4974013832b1466248c5d8d083047251a4b134a33803e497419592311ce250cc51986a52c02394c9bf4a3397022c7c5c58c83168907d6190845503e9274e033806510a90cae4e98027003e519c6cc8bb10dc20cac49190830e16177c6f3811d0e124d2c76882591466545c228832122fa0c047648d6b139e56b42bd8ea09ad711442ef8d6b07c20fb424c868b11ca36cc31c4d6b852a177c6f388d1258635ac47292faa2fb114417c918107f24d6c1f94ed1868e0044228829f27e932661a48175001e031c8ae81a1193128ce4e689c513a2271c5198a20865714ac9cc93df1da20cac952505f8c9218d25dfca09149e2a3c5df4bb1803e417c4919467004e274cb1f84e30d1e36642ef90831bce45f41a388d104364d2ca3f845308a204748e595990c7a163434684e717de05b436f857b116e1eecab48bb1159e2c045748e3f15652ec661d8a09149e2a3c5758ad117622cfaa3fd34b27eb0fbc8f0c3f9230145f649190830bbe3c846dd88d122fa114c2289534a2fb177c790892326da273c08e95990c7a1a3427e8a072a11417ea338d9918313c8601f803b0c793666a3389d3003e009c2ef917d12463664790905f23c1272ea8086491395478678f90831395417e38587092af2114400749cb9452271451089c91c7e272a6ccc0270bbe417c78f8d98a0bf177c8f04d99804e36642a0884120be560c01f517da8ce007c01385df286645f4384870b1e3e4fd28bed467004e177c78f917c9b33009c2ef8d992c7d519e4e98027003e246484188a708a6177c92e8de7023a11445e4852b28ce139c31e87092a2e004488091311b363abc4e85467803e2f24295925d06fa5a2c8b68c3b167d4fd673887dd08a20a8cabc94ad0ee615245da881b103a215c6ae8b8b1eea2d129b6c08b011205cc04188b1055215b49a7517d804e177c81489d3003e58fc9b4917d295a4786abc817508a6114463391caa2fb36eca964d998dbe05b434695990a9200ea4e9c01f089e229c1a083bd004e426454588810bbe38f410b8d4f04ae486417782f507ee3c0424f89231831229e48c89051a4d119608983bf1b3242621a5c46128f1007e01388a701361c2400f846522fa) (ReplayFast.packedGroup 6 0x234044968d2206214c41193070a161d2c5f8871490a70ef44e48c772ae6047a3a5c32112423cb445f95ad0e96239a411caf915c20cbc69145198fba009c881851903be24844118f8b127e09649f2947910e64d2c42b8cc92be61c5666493108dfb248419192f70ea6124c47445198fba009c88181df12423e2c28c87bb1046214c49f82592ae6048477e9479135a22ac88e8bc30dfa4a8c1f78499065a0d1c1c7808714161c542738c451a472d1c6918b4c988b311489d935910ce45b2622d62116791bf603486b70df926b62db892127de010497b95190ea614240f795b900d524fea3d87031e71214e7c59563254626b473a88cd119e0964ac08d6b28f1208e1a083bd190a31dc1c28d73202514660139103124241ac61582592ae614640908efd28f216dc45f88b706464bdc42986fdaa3214e4a4f451984b235aca3c85b726ea22da12cc7010e0651e20efc6fd0fba009c881892103be21d417c82ff05fa24fc941934a83bf1bf43ee802722062484444871704b21b84411843508b20bc417d82f726963e443dd8c451b224b7476585a10a324fd40ef9311a6ba30da0efc2d901120234a158815176a1d6404288eb1a6a0e3c1e183f9024e23dc47c8565286e301c357883b03be2cac6f18b2483bf55b42378471177a25ec4c981df063206b412d836e9b231eec046850b103a23dc1fc8d352966558c2728d909f23009c798c921117e1ccc473482384b21bf4046850b0fba009c881892110461ccc47387bb17e23cc437e8089011a1f740138921068232144758c9f071e379c7c8838d046e4d646898c83a2762d32411c2590dfa023428587dd004e440c49093110f762fc47988089011a440c4908341190a327c6f38f91071a0bd417783ef07ee208c45e4bf18546558c64184e52bce05d45f85311917e22dc176831f190644744298c8b0ade15e41f78d35119a233c1a3953c9907210466984e502da4c445f8493f868232141c68d7307ed096637e87dd004e440c490893f0f76096422c82f72696320c99988a9296602342858089285629440428bd1176234d29facb4d27772c8c27b8ae099071164a6792dc84b324fc3dd86fd011a142c3ee8027220655cc12c933317e2320c798d4b32695320e3ee8027220655cc37e8089011a24841a08c85260e047ca23838d1c7a0bd41268777098a0fbc3418bb187f2521212cc08912423cc497b8295063e22f418080591e220fbc1a08258927f1bf4046850b0fba009c8818921127e4d2c5d885b909ca320c17882fb11724eec941cc37250656f29ddccd31086364435d85e71e8d4a0e664935c9b2302240468a511086021411a8775272d320e0138bb10b7224fc8818921190633ee39f88e699073e8c837816d00d60c7c45c830119163c4412c4bf19daa29440424bb18112248445f82f1063e4bdc798493f8112440c4908341190a1164ab9811f071a0bd417783ef07ee22e4411c16d19151bf601387dd2206320c67d892110461bf44518899127e118c04581bb110e464c3aa8c190d764bdc32880f12afe3c7c91c8082927f009c3ee9103190633ec37e8899114a228c4908341190a2ec498394790b2e21cc6c8868f0d6e1aec97b966d03e6047c3aa88e50712469c1068213127d1bf641180270fba440c6418cfb12422fc49a5846302e606ec9dd91930eaa4fd497b8651059e0b3416286fd07ea3e144668815186e56f49ac928322754eee3ee80272206320c67d8bf12696208c23181730f7616e445493bb0d1e4bdca59934b053a20544668dd707e950de59b943715bd4eee0b98bd1296e554c34393bb119620529fac02712421d5445e8651103a4dd461b95bd1d8e44ea5f8c027220624841a08c85176251e42db93f5117a0c941668065058a2fc29fac5b722062ec44908c8506824dd488e8bc319162fc60f983f5232619e433b87151c7a13042844823804e1f748818c8319f61eec49095731046215c45193e51e624bdca938bf126964fd443994b297e30d046428e3d023e0e3410b82569047009c3ee9103190633ec3dd947f26962fc44118325059e0b341628cad296553de41294ec97e305cc5f88325059a0b141f94823804e53dc2d085b725925764ae08d9b09ae208aa7bd34b004e320c49088bd299f4dd4a59cc3726ba56f2798cf310ca21d325e1cf4117860064008949f8a121c529bad37519a52fc63ee80272206320ca3f957319f624840b98d6b186e2fc41e18121039623ac3a587432a3e22f42b7955297e3009c8818d6b02e61eec490865103ce23740e5875525ee03cc2d090e311d60cb41c78bf106d614625f8ce65299e53b44338ca117e151fe01391032ae624841a08c851762509ca3c811f0b6e0e3479888bd04ae01647884c838dc21c043818c8299f71f74013892119f658dc3ee8027220633ec9838921176223a41c794790b6e4b4442b88730b2e364434788f926b22094a3f84112ced51fe5958b2522f22c82a3cd08d22625764ae0950d227133ee3ee8cfb004d509e19282c5059a0fba9fad131284e366a9f2c08b1ad6221a9a9d2f72a31474e07e8aa697e32d745928ae317e22d8a837cfa326a61a1a28ccafb15f22c0457b84f309ae1f0428c5033a0ea2b827d2c2f1117d3cc63a9955903e61a1c0ce8f309f472f4414f82952a32021267dc92119f536ae6c992c92202423490b9138993f)) (q (ReplayFast.packedGroup 6 0xc0445395731f4616fc5208c4b20c20d1c81283f10cee2342830cfa3004e4ef4a6b9029174313fc5d04fa39b22009a520ca410602229c2df93930d1e58ca540cfa31a2e5412520c5bf004e0c0445395731ad64da483745bf8602009c5e88c450b7e290469194d715021a240b68a0b109a4e9427090251e220fbc14c806b0afa16442c687b8a04b4784a824d7f83be3c44951857d0b2216343d84a81811a165c29c85931b1e4a8c8f387b88b7f0c045059025109a2a042f28bd10b7e14146bf4fa39f462d3a812ca810602282c5e88d6b1f0b1794992802695030c045e880270d0e05cc54093d71f0a536a7d1cb7315322d727c2cfa31416546420e83ef28222134a2e4a818d0e05cc1808a0b17a24d6c0134a0b9232349a180c0270602177c7c28a0b2ae64da48148c41204a3d5c5405025804e0c042ef8a0b2ae631048148f8526d23864540ca811f4b138ca6b92ed098e15b436f87c526c60aa270cd5730bbe35ac095801300223c82505c02706023e142ef86c3253e3e94281863d1c3231045054fa58d86177c7d2876d1c6a31027d2cbc70d86177c2348e3d1e0638d41a393a517824bb4a8a928e9f0b177c5e88687178231063b787711e412f064688e3d068e4bb49ee4301804e0c045e088cd0ede1dc404381752ae62f448718bc697830c040138bc10d1e312cb1a8a0b804e312c046808b0d862f1c272952711a20d1c1a493a52c1213fc5058c4098973d5c234936897830c046918bc1004e0c045208c4a9e2737dc59f4c4ba726332ca828c4b2b52135c9e54d23811a022c2f28a0b0d052f06013830114822f449d2808709c23e1495f859329221a240458ee903ee207427388d10b863c4c69187bb0f563e2c830890b11be23840ab8a8b1f4a2f0487e832f204943f65738aed15be441cb0a4d2383be08dc788825107f22404474838f1dd220748ab910721fa487c6918b5ea43f4f247aa8ad09f0b0c040458bd1004e29049d2808726ea04949ae8f8b09c23e1442b87a90b2e1644344949102da3c4c0fb90611216237c0a78fa51782231490f506188460f946974f858602022c5e8802714824e940439375024a4d747c587b9046e3c4494f84250a7207dc077859f0aea241c77ec8df029e3e948308efd1f0a4f2642d881f22ad4dd61288d8f1d9a0e142cb9522a6bb009c5e88301010e3e2c2708a410116077c5f487b11b1a08dc788868910ae1644092842529223c4c0fb881d120259bc1c79157a71e2e5c21f8369065e2b9c5768abd15be26845754a4197a221ec6ef8ed5010d0c0601383012ae6364452050dbaae635ac0958013002200fc9744a41860229049b4868f2c6a55cc0138d6b20df04ac009932494cb1ed43d882fd110529065328505097a2902532c5bf06024d744269573125a009c6bf85e52a3238f4468868700ca0cb48ab93171e263e2c9368bc114ca59ba6bfc027274a535c27088d12026220c8378fa321b605b434083ef0afa35fa9aed573004e35ac9adcddf26494cce76a887d00214ba69749442a64b1414a21887d2b82576483b92c920224c463528dea8603009c1808cb38eda31143618e351b2131160138bd11b210c066228469004e2f1ca9388d1274a0d1c19686c50d8638d494f80ef1c7a3e2c2728cb3251e1eac3d384bd11621a340448295262e07dc18082cf1212237c0a78bc0a51f2f1ca938469098e19e45f09283910647ba659cc4508d2009c5e3952711a24e9471e926d09ce32cc916cb7524172b9c7bd8b72a3972d4442d8b4ea2db3acc59f511d95862b745978e75a1ae2cb2659d5a91cea2d7c9b58cb29ceb2a649584c45804e39d45e885bf188a233c2f2850509c2535c809888320de436c34082d32921404e3dc9443042653a2622cf8b17a2009c71e88d11dca1a1c622832d11be05b498b88e101de054c5e04fa5965a3e149ac4f9190b658f25e0d5a9178248b27bdd0d715992f067c293592c7a2f0495844698d864a7c5e386c517520a742344efd96462c945948af521aa2a9a622c8d10d061a1c62293a49ceb39d44679325108a150448794f30d1139d6468955f17c636ee423890e9b231dc43b78d9d0036286ca8389cc9a474d1430c4ca797523892622c4bd02e62fc63da900b0f612fa62cb85930f61077e3d9859b0f69050e568965326b104d6951849a813701a435b8f46804f009c0ef86ff0c8a026c492908312f2296a04dc02703be1bfc04d8bf10dfe177c3228637243a248447388eb1ef636cc97b868d026a2fa452d81430eaa16dc45488b51ba24a3c4684be98dfe177c90e8db30d1a24843228e6917d23744aac85b70ea92fc60ef80270dfe026c51985df243a139c3228f7b0d1e31149fc93c917e1311601381df0dfe026c2ef921d1b661a340ba86451ef64bdc09a8a3309ce3c7c8e594ad1b762ed440d881d10ae4d6c5f8cb4522da2e025e1d2a515752a2668c8fa508c5271e3b187f8935b2e2c5998ad724562e1a49fcb8116662c245788a8915ad214e8ae8d35068e0212411cb8115e233ac56b47dda41645723a5c349194d1c5621f850b865e2f320efc8d3138e077c3ee8027220624842858453089e11447c5934b127e51e412c88230b6e1c544399375135a14662db8701117e0c8c24292f70ea5142e3ee80272206077c28c808d01125a3498388531046142c43a87148a171f740ef8519004e) (q (ReplayFast.packedGroup 6 0x546434182d7097a4f0a14ac30129ae08c4519884d0d1a1a1c25e92f725060a54a1083f2890b05dc519809b07f223445f1868f11f226b20ebcb4110b62cfa0a7d0d71589026e013809b002a00649aa85df0a0a053c008887d2885053e0138177013628cc0eb952f054a0d1c00a817308a60fd41fc81bb038a3e2c2428651132e58b40a74485a60e3bec9dc41d79ad64cca04dc17714660f2401384850f76026c2f285e70bbe35b400d8a1d0466266c5148a2d138a273442b882f09ae37ac35786ad1bea23dc777871d1339026e01384850f7605dc519809b1da201940eb897f01de19d436f887d25a64f7ca3c497f97a25754007805902551b7e33a885710fa40446c98013226245ac6db801a8ceb35b42a48e9c890b05dc51980271966026c2428ca72ae6312c2a4801310fa3a72242c0271966075e60c94e7010505de01381d7264e05dc46587710eda38640ba8bd106021a34271808d0a721b7a180c17506022f420bbc02703ae1f940bb8675002a00641a38c5312fe022c43b8cbd03be1ec41288213257e3e2c2318125124622fc242848108f623bc1fa933b0ca925fe33a817703ae4c9c1a380270fca329c22994070bbe05cc4bf80191cee29b41fa4e779ece39dc77ec0671ec925fe33a834703ae4c9c01387e502ee21c483682a51dae3e14273881502da329c40e83f508a63bf41fc85c30bbe25fc47a8fa49c132ca48648afe92ff25fc47b8e08a19340745734e09a692186233ac02703ae1f94659867510ee2fa43d8868d09fe574a33ac1d7264e05dc01387e5194e114c22d8173280e1a341a48083097a49b20ebc02703ae023433a88cb0ede1dc43b6808702ea2f44346856d1c12138c36fc6df0552069469a4e0983ae19d446580270ee21dbc04381750d1a164c2cb852517a215b4347876d119a1d64046808b02ee4a7c69a8f411e2e4ff423192d921b61e94470838902163e8c8c78e09220e035c5538ab7156a48ac54f4e09a19238242fa87f709ae207c5a050db8f6e0e0c06380c91f47463c7d190c9a6d617149584fa38bee463a5c9c81f15a519d60eb8177004e2e4c33a8fa3089e43242e18f852c6a5414afa950b0eba380487e4f858a8e3e12864cb9320df0d1c9a180269f4719d45c981d7011a022c0bb802708c63c847c29393231e541447a948f2bea1a948648b289f0b21ec5fc467597260d1c4688675141619dc71a467582ee2e4c013834711a219d478181d7011a022c231825103be1eec7908f8507d60f7c33b821d1216243c10f88e1103a0e24079878b0eba596a7c2ce350d113c862cb85931b1d38d61a386c3178e4a7c69fc29907e92e4e0bb8b9303ad311627f84c697274ef42df88d12a66021a0ebc02703ae232c3b68fa3188a05d4180d5fd1c69075e0bb8b9303ae114c228801083af0c04013817717260d1c00c801503ae4184a828d3f0bbe1414a2187b902e6084c8f083f49a7f0d1c00c8027280e537c11a806909c634fa0ebc02703ae2e4c1a38019002a0c041528efd0bbe4c940b983f525321ea47cc821c9dfb0d1c01394070022537c169812a83af05dc5c983470602009c6538453280e009c65384532a5e10d4496802711d20e3c2ef80190a0a1ed411b81d706d223141978aed15c2488c57841d795ea2c24a8581d6972705dc0138b9308a6114477e93d69727009c77e8b93189b17942f394d6972705dc5c9802702ee3bf483083010d1a1a1c2b684e31ece15348ba84bd189a4a0a77ec3011dfa17942f385df01063e1277ec027060205dc790817302ea0fac77e8ddf26d22ed2790c027060205dc34686870ada15249b486df2716068c91c80831dfb3c849924cb38bca179c6254ca797e232445f787b28603009c6598177004e16fc1808019068e54bc9a18f030cea41846538f8b0a0a510c3dc845302e607140dd823704260fd4212929f01de1b0c3448efd17c9418617f8882994f009c0bb8301068e3c0c00c93430cea14145324c4190b6397a33ac34724e619d4152890f07ea05b45d443018b7e0c0462088cf0bca4ebc01d94d7007a020c92e8e0308c623841c44c418b7e234471e83e90d0e1a343628c4129ae12f494182ff189b0bec3dc4c4187ce49746539275010634622dfc5e729cd0c0662585e511a229041f486c50d1a329c25e8a6482ef009c0bb87e5264e55cc62685df188232f49aa85bf060131360bb93272ae6009c3f28e19189a21dc0ef87b109fe021c1a38ed51e220fe427388d12053170c8c08fa5a69218645b14e198ede1dc46ce8a1b145249e450e4c4da64e55cc01387e5189a248c2df834718a600440b983f1185623a41e0848b24c516fe49193272ae6009c3f285bf1896179452084e326da004c19088791d91313601387e5060200641a38c53002205cc1fb8a6d842629b2180d3272ae6009c3f285bf189617945208301097a22c4346887902da1ecc36f82ef0af615cc45d4c4b807a00fc3da4a418d061a1c0b98bf1097a00fa2dfd5731ad6436c4388cd31a8a35b40b693af18990c0699384e3004e1f943da87b110f2402c15481731ece0fca0bbc0270602229cab98fa30b7e177c520808b0a0618d431e864902ed290601385bf0bbe4d545204bc196e645b45c14a41804e0c0445385bf2ae63e8c52085df20523e945e086869483177cab980271c324da43418ddf10023b5479045bf804e) (ReplayFast.packedGroup 6 0x2bec9e8861885a3329c168928c8657009c0a187e519664c9c04d832b01121c0c0b9851918961bf425e810909c63d9c15491aa8dfb009c04d81430656022495c87e5152116fe578865716650cae3f28295194e0cac625800f08d305dc3a5432b8fca0a5400b801305e621e410f8f30852b16642ce87b08287026c01381430b7e0a5400c834726863c0c33e853901120724a6588830a0a404a14ac027052a16fc04d832b0bca177ca6b940f1c6d0cae01382950b7e050c04d86e11c7a0cac04487030e1605cc0e4808308d2220c8f784e7097a1bf4084446988d231ea37ec6c3253e46ac13f867523e21b7e5e08b4e8ceb2d7c9b586188657009c46885bf01360cac33a940f1c061c4c46f8d0a8ceb009c04d85bf11a2535c9eb86df0e264bb49fd93630dfa2f841f98bc70cea4a7a37ec5bf0ce619fc6e78c2f098d1b7e48b86b91b064a7c50386758a7a1a2a195cc4b05e62fc448b86b9097a360c503868a852b050c04d8027052a233c2f285df0cfa0cac29c808903920fdca6582131106459229cc011053e0fdc17f84e18a0a372a195c2950bbe179c2f281430136009c9d78cb31c6e1eec29c4295804e4d54013814301360a543dd8675065616cc27081730a32020c35dc54902124da440980410f4e2942270c00f00261382340c6270a02504a33ac027052a1eec0a1809b065614e42d9c12b10fa0a8c40d867f0a922f9c42945398e06543c00784e19b26351480891310036215c8b58db686570a543dd832b15da2bac56e922b15790cae4d69393174a39dc59142f38e264bb45f84295852a050c04d802705e60cac3898bf1194e55e4976432b85e60a54013809b02e61464625854902121a3c38586e106561384273908124c914660e381c92c2d13862a48a51278e0422242c713259a2fc2179c2950286026c0138a6505e602243878177194e1d2c97642f3804e050c04d93d702e6072417993a5060330e41fb42f3a72612f4a828cdd02110a56013814301361c0c5f88ca705720a54168c87d0546206c3a58549007d0ae6381950f001e312a14ac0270286026c3818ca717e24f5c0bb874b007e12d425e821f046221349c9809b135a23d49d5868f07f21a2c16b816d00d608342be421f85e60bbc3d9420d8e661ce4473417785ea0be43d941438136009c04694e10cea023404588cf277a19f4128921a8137009c0bb8a330136232c3b787710eda050c3f2892111ce1944106821f060202140419478843f021c43b85192ae5083649087e511ce1914519876d0ee21dbc465820d060214146ce803d143a1edc42b940c841b24843f2808d10ee16dc968414382ee28cc013809b0eda1dc43b788cd1196050c1068a33004e022c4e6808702ea55cc5e8844f0d763e2cb2780f11ac9050e013809b0eda05dc51987710ede232c0a1820d8602367400d8a1d0e8e50320a1c1771466009c04d876d27261dc43b788cb0116023404381752ae62f4434684630d1e165c2c981430f763b4447a93a882871edc1bb88e90e8223b204dc177004e026c0a187e5124221dc2db8be9117e22dc16792f70ea61d3434486510dfa55620a1c02702ee026c14a808b1466196c36f801917c6177c168820d09c221347c585b3089e3ce43408539109a4e4c9838c4d043e216c0a19106843f4a8c3dd871711ea4eac446888f1b2a06442d0855d06060ae48c981ef00d60a6416b821f21f212140964c4d94da2bb2340c3470d6e4bdc33b92a31a7d16ce2d9853925461a022d9d52725ed083649283470032009c0ef88e9041a084c270884d0b6611e424082d707ea4bdc0b6853900d516ce0ef820d17d245bc97b8d7e8a7314e42d942d1804e05dc04d808b011a1b7c5f182d11ad61eec2ef8347052a28cc62682511e421a240b68d6d07d6087410f8ed1a31e414473b8db115d539de9c993cb09ae2e945904d6d84a20d1c00a8a8b26ea16349484c4d804e05dc04d808b011a1b7c5f182d114660a54426801909c20d1c2318c4d0d023e6410e83e50d12164c2cb87b88d030d1c1f783f1053205b434085b300d50b461a392f70cee0a64a9383f508c60b4412894dc9ad71b7c013817701360a54046808b1466077c1288463189b3c441fc897e97c741bc36f4a6d96a2290655b8ad32a1a2d024e6c50324391b7e013809b277a05dc14a8a330dbe21340208ba1274a234236fc02701364ef404681df063f38f412a42959f0a151c43d9607277a4bdc341409b82ee009c04d87e512420a5418f8019068e314c0088173223e177c47488e70ca214143da8d8d04260fd41fb847907850c7e0bb802701361f9414a8cb30602312c9a98a41063e22c425e86de863f24843f2831f19f6337a36fc02701361f9465987b10f6a21e433ac8d10682085214ac7e510e241b41078ed126a6177c282420f853a210c40a409b804e026c14a80190cea177c36f8505132e537c7cc820e932f0d1c00c80150112114c44190128dbf19d42ef8295068e006404d80270a0a265c10794df011205cc44194c307e9083e1a3820d041e1b7c3dc499787f205dc519809b12ff4e4c47b89ac8dbf41841f74675a0de0a52242cdb11e250a5604d8027189a05dc519809b004e2134180823129ae12149a9806928ba10749eb81732a8e0a52242c1771466009c04d830129ae08c44269393090a23441a089ad052a05cc1f693d719ba))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x16fe5868b1b0fc22b022d9c50120be28c2271cb0f161a2c64242c4d71f3d0b46474873511d90ae643e881a807b00fc01e808518961edc3b6888282ef2ccc5a28b791af22aea0a1cb23166a35e4555409b804e026c0a1876f0ee21db40bb8173039211a20bbc02702ee1f9415c8e4905a20ae40bb9327004e1f940a1876d0ee21dbc466809b090a1c24271800f08b24be2271c7710ede286c5148085144a287475f9138890b1c4c3878e370b1e16740ba939f0602138c192917500b222ea168c2b9004e05dc3f281430ede026c37f87011fee0964282887904a61eda15cc02702ee1f940a188cb01360ae4168892311d2239c1e084850caa1c243148c98890b1dc43b788cb139638da168c2b902ee4c9c01381430eda1dc43b788cd1c3205d418f808d22ba3bf47b3953e8573009c0bb87e501362484473865105720b4412c42b9804e026c0bb87e5041a24843808a890572003c3a582ed19bd0ae60bb802701361f940a1892111ce194437f87010ee21dbc0428daa82ef0ae40bb802702861db4466809b090a1c246c88175001e11448ae88a72049121601382b902ee050c3b687710ede026c3878e37273e1a3cb1a8d2b08423d0469a42b982ee009c0a188cd1196026c37086ff0e0227247c58f3902460ae40ba800f0fba031a15cc7710ede4c04a728a2c82ef009c0a1809b02ee1e9415c8d91090a16cc3848e1524a916ce013814302ee0ae46c8848501361c3c9cf8143119a009c3b68d910ee2026c387868f0f4a58d45e384231a6a3d049fe88e10712042c626918f1f46146406b90fd15d514665588aa92a0e2ad2242c02702ee050c15c8d9102ea1db43b888cd01360c7c046870f22ba0fe401381431b221e8c3b688cb01361b844bf929f0846121428c9209086a2f9446f863901e604348c785bf220e16cc7ed45bfa71e2e5cac28d1f21f9146601381431b221d2c13f8175119a438c3d1876d0ede232c3ac809b0dc2121490485250a9a59fc77e93fd11be18e40868519220e3f6c8e585b3ab0a3e4429cc32f172d14669c787fd2b0912165e38f66863f118c18042b981361c0401381770f76050c46682b902ea003c8ae802702861db41fc897f122e1ae494f82f997ca482215cc7710ede367493b801b294228920bbc02702861db43b8876f119a232c3ac809b057205dc27387ad0b3200fc946871302ea18cc313915d018e239c47683f90192068449694b9071e03c490484650a4a0c7c36f87f705f24e3218fd10705f30d7c99186de82ef009c0a1876d0ee21dbc46688cb013605dc04687090b3a021c0ba939f06021a3c86d84628573009c0a1876d0ee21dbc04d86ff0e0214140bbc177192241843db417782ee4a343db808505ea1d2a0bbd51105f21d2c0424143804e050c0bb82b901361c0c385831e88d30224041834906010c7e49187e5191a59e447442b9804e026c0bb87e5052a050c49182b90e260cac2ef831e8657314c008431f8286009c0bb87e51246026c14a8bf105721c4c31388ef077a1404653848508d2272a15cc29505a2004415c42d190f20c8466f8f2d0e7656b20bbc09b02ee05cc0e482d129964d9404d8177039205cc16894cb004e050c453870b0e060c7c46883490d7638da18fc09b02ee1c2c0a181c9114e06f40e3808b0dc20cac2738505097a0424347831e8657026c0bb8e3d039205cc16894cb004e0224548431f9f160c7c5aa8b63260e362c1e08bc4863f393433a42d1813605dc0e481730e1602240a18027063e0c0446782d0863f022c00c8505132d0b460a1809b02ee072445381bd0e060224168902523565494179c2c505510b4604d81770e16009c04481c902e60c049d28143114e022c3818a6509ce12f4084868f150105de0a1809b004e05dc16885e50bce177c1798e371f0a1c4a179c67d0bbe179c2f288cf004e1c044e48539275e00e479c947885a3050c0bb925d0136009c2d982d11f0a0042168c0270136050c0bb925d05a20bcc2d987bb063e41dc6a290110026003caec885722d6348400d431fa4ba16cc18f94e085e70a545f886810e250b46013925d0dfe1c042d98f8b1a7a3dcca3c90bf1e7105de0a1809b004e05dc4538a0b089e114433993d72a2238d42cc91ee82ef026c0138177119e17942f385df0cfa535c29c94e10e02084c81283f482ef009c9aa802702ee2134020814301360bcca8282d1274a535c0ba832b0e124f5c8f0915c86571c4c387902529c24b8c12a42d1802e2e8400982d125da1c4a179c027046221340a1809b0dfe1c049eb845128ba0bcca6b850526c61d2a179d2f70286009c04d870127ae114449286ff02ee213402093931f161eec16884bd0d1605b4035857d0e661cec4688341140e23ac79c849d071e313418194e326b10b462289363098e19fc29e934e82ef026c013829527ae329c0bb82d1119e52f2168c02726aa009c04d8295194e4f5c0bb874b043e2fc40a1803f05e612f449282d1093a1cdc47342d182864a8c35b95030d15050e04d802702861f94993829505a200641a38c5300221c0c385817303923d3c1fb94cb07f2084c3da84e720523d9c77e8d8085a3009c04d81430fca0a5499386e119660cac438906d041e1ecc273931d046e05b416887030e16146462585490212204c3478f67103a3d3c1a085be8dfb2ccc21f8b088b7f1bf447a85be8dfb) (ReplayFast.packedGroup 6 0xa0c5cf5185a30a49cc04d95f0a4e72de48129272a30b2de49808b090bae3ecc99987e512e64614992860aa6672b5c5998abb087e2de44b08b8aa64f18342bb8eb6a30b2de4980864111da175c9938a3523094cbe07990bea64f1f94992c0c916122b5c1c78abb0786248c8608b6301fa3ac45a2532389ce3efa98ec4f3260b445c56b53018e2e0e6a968c1a50db93fe67648ff925a14b6696c864925314b6696c8c8d16814bde31981c717e14b662f5871713e229dc51b8b2115be4a64562815b15ee001c586809b1672171c5dbc3a5062a08ac21f832f1a6211bc11d88c9081a103c5ef83610ebe2eda94ccadf0bd61c5c55485f1013626cc59c529381aa17da935d26b0f694a463a68755251f067c0f9528d8d9233a465f8910a36f01640d287730aee12dca0a806a9a47163c69140db8b8e279c47a85f5058206342b18949127a25948db80db06a2468c46451b7815246da941ccdd0c1149e626f85770c1548a641793c4a24b192c7604ff98b7601a41924f1980ca1b6a6bac6e716dd2fce7098aaa95231dc45488c53010e4a322d6c5ad17e62aec56b8b79166635d45a24cb396b22d8c34a8b56945b28b45ac4a6991961794659825120c528b63478b630d2a2d5ca8c8bd114592576376895c8de31764236950101064f8c8ea44fb8ede1bc2252c04303b604e494985211fce13ec07a84a51ff1257678c8e5a87372aec56b8b7916662c245b18b4503b60e6c0218d388de312d4892441583b604ce4ae841511ea1c8c394813308ea157c53486e70de21bcc4a48a4324522b2a939cabb1666481c5b75265974636ba931c6f5210149561fa83ef03823462900c505257e0234900523984aa1eda77acef51ece2d1a7d4cfa928613ef67de8b08a44b2dbc4128b689b43023c6d0522389ae2d1290fc75d09ae1f6c3c4521b89ae4c12904cafd087e2c9a900c87725a13bd67b38ef4a3e32ab45ac8e1316494766599869b1645473610f8cdea333023419251938e0e191431b5185a7d618328b7cd0d1952022c9375027a1c6409c1f8516d8d922e5a8b2caff0dce2bf28abc2371a61452e4a491a30f11335e2eb86390c6a071c66b505fa0be49ba87ecb1b1cc22c5a86dd0db15fd43de8ae8462a1b72b645518af521f62bca837c641016a41bc68650c995ce2ca457f90bf887e347a83cc68f22d123ee3cb8b7d16e22cf447d8b7a9a7f0d1c69f4d0d8c82175c6868bfea0df19042eb8cd720bf022c0e38ca90769335e937811d0c16005c36884de816b175c30692f5016a005c5ff94750c711d2e32785dd0e9520c64188cd69aaf242c4238ce686b70fe42fc85f506b61a3c6ab8df6a0af044c9b850298c9619f2602c4ed09e22e7a024c69700910c1e2d791890e4e06b475381dd12f62ef44198307112d0ade37781011272256421d823f0612452c8e3894c84b730144478081056e096c11750259e5e2dbc5bc869116a9404e48b8fa79212241c2118ce69f4b0fe44f34fa38cb6193c5a08b5109ae1a449824f2b96222bcc56d8f2b154907562378471061207527c8c8cd119e131a7c2c82f1e193de62bd86d69ecf171c2e28b569ecb005c0924f4f9b6208947bf875d1a2e351cab3834f083223244a68f0f02593d0648385750ead3cc62c8859d0ea93cb619282ed05e20fba78dc4111bf13c4e32091691da32514a584a8995e61a1456c47d78ada01aa175ca890fa22e145838b8d0eba1f5c37f82eb16c22d4c2e28e0115dd1f5e5c28b8910b62ddcb0a8b4285d7247c35c82ea8fa31f443eb88d48fa31f4446a4583a38e22542c18ed09dc336445a944af90863de445c41ab835605fc25749d18026003c00889d0906b20d48ec4ed1862a08fc257847498eb232463a83689d6741e45874e7784a2363447083849c6f12f42824e358fa6223270dc173223d38665958b3d212a2b3a16dc2db15f1104e20985f488131024aa791989c2b084c12a46fb929a252449c86fb02023e1a701d1c72449373e12386a29b5700dc0199201147d1bee4aa893102021bea6cec7d117121f5e3eb8b408fa31f448c24d9189ae2d0a5d1cba3169536065878b151d662c326bfcde516191bbe37791cc9ae3207440f90f7169d296652c8ae29adb1d7469d4bc58b5e13bc6b78bc50e4d35aea0f8b509acb2dc45a58b3b1bc62d626a2d5cf1695235e8a088d69a17342c3464d3594ce35c45314b91905e2bc25c7cb8f17222bba685c593097a447a66acb8b15da101c58d4c998eba2e1a63dced3121d314e3b787710109312e2ec868722be475a61cd17916b12f9e6b088c897c7207440b4be19f1605325e2c1d306252f065bd8b5d167e446c5684ba1920e242c7748f1a9407386c5018c0d1f4d2e5e7c4890a82e305c488f4a918ede1dc40414a8999964cbc9a88b8515aa435c5774a818ede2e840094a338b7622ea518cb85104a2e32512c7d70fb22b12004c8e1008200244264a1b83b211c2503c7a5071124de5998ad7163e24dc57849cb87f611ba4e4c3a5153d265e82b897f8d1e345a3fbc1f70336067c30547dd8eb6445a3d6c75b22351d2e071860c8e83193c1e1473b928a205c39cc94523f2206a39bd1f900811cce00491448dbf176435f890b0012335235dc0c9026d1ade42680408d03446c27988c31dc119fe43d96048cfb245c4734675922e59a2313cb0b16362b0458c92cf163d)) (q (ReplayFast.packedGroup 6 0x1b6a69ec225000a00741ae818d204533ee5998c09164529f66cb8b2094c34a24aef4a5980c62c9a514c7e50095288606b808e943b16bc53e49d1922e50d24e2c6450cf9270648586cf1e9126ee1fd835d2b5e53ba3a3cb271fa22b2a183d04b15c50b2648b8e87107e1b343678ce70d72242416682c90e5221d44398013138226ec3a38917001e2b6c0398add1d0e1ae457286c915c220fc36686cf1212339c16682c90e5221c4574887310ea56244728adf060e455452c4307802601cc91f8e7f03ce55640dc80f106fe0c1c73149c18d721b242e18ef50c8a1c1c8c98747037239fa4ddc9171d0e1b2400788c91d720cc41df899ba3222c3a3a3c917114633ea394c817175a22f426285b70a9516ae2bc86088b07137c3064511811a118a1aac4d715510d2e7848062860f178431b4233a0861e6202ac6090c1615e443f403f8d7e026a01ecd6b111900e63738354805f418c25f87b48037207c59f400f801e3e9a009c009267644d2007c9db1aad002689c803f20ee00bc48b90110012364c008800f002600e400d8f731a7a44c40258315074a27046848a21233a0e3421a91b0805f00f496480091b2600fc83b8011001e004c01c8f731a7a44c40178a2106960efc8468a21077e0e9400d83150dd627048ce838d086a46c42378a1d07f2242c7b6868f1a0e28a2017c0091b2644c41d28011001e004c01c801b062a00f4964803f20ee266c017843f065e1d1c02a908d0ca2239c3dd82332032173437a8d3100c6040c2c186188467003c0088013007200fc83b80091b2644c400d8055211a19441198733245108ce04d804b138101560048d93087e00f46c492c88013015401f9077124a239c01e92c900aa00fc83b8011001e004c01c92ab077a0f04880908d01fa51e403189bb1c6242940044055807e41dc325865128f100feaec8011001e004c4e2803f0086004400780130072006c3e985af007a4b244cd8233005e1bb43a391491fce135415d889523121c9c1858054807f0044009800f0072006c3e985af007a4b244cd82330dda1d1c01f807709de16ac8c48a19212a0aec800403f807a4b2437680110026003c01f803900361d1c008800f002600e400d87d30b5e00f4964899b046600bc84a82bb21b222348c48721060e45ac49e8063137a1aca01fc011001e004c01c801b0fa616bc01e92c9133608cc01785c509ae1bb43a38e271fd63f9c1ab9095060d00f6008800f002600e400d936d145200fc32486452bb2423483b85af007a1eec89884d71fcd00f601f864520ee57640088013001e4db4514803d004e3d8c80c43378d221ca201ec00f0022004c01c803c807f004c00780111ba6177c80c803f1ee618ec2e1936d145200e438883371b262494841908d2272035c02589c1011e17dc50e868f1a4d0cde009800f0022374c01c801b1ee6233c2e1936d145234f419b8a2128960e242329139086a0e3c846913101ae144418a88e108de46c42fb83f9227e287219bc011001e004c6e985c326da28a4aec85111c2e0cda288c013001e00446e985df007e3dcc31d8711007200f433e94ac866f57640078011002600fc7b9863b087e374c2ef87110f760cda1d4c24314c2383a19bc013001e00446e985df2032170c9b68a29133608cc01784d70bea17e434d869d0d32287448b88eb120e44e41c7881d065e3a34068914a807357641d491010072003c0088013066e4db49648ea322621eb46cd87e5007e41b44e88511143a0f0c6a545118072364c41285109d473a8c48a90110072364c1d491012262342489c4ea3801e004400983370c9e4d4c96483a9220232346cd84f30fba44c219bc0130022003c01c8d93075244048988399066e26ec04d89c122723ae47514337802600440078a2909ae171c9cf80110026003c89891f5143a440c4e091390752440419b80391b260e6475151f58022004c0078a291e73171c8fb4039a2724bac8fa809b20324d74aec80110026003c51485c7075200e426b94791e724e7e83b93698d2217d29b2c7e520d94d76aec80110026003c8fa8a29226200e47b9950d211a0f043249370a3eb5764491902d211a003c008801326da4b2489883a9220200fc8fa8d9b0fca41b44e8822b0fb6311c6d89010a5d70ea488089230022004c00789c1088a4bac9b6902d2592362484652eb8022004c0078a2913820ea4880913107260cbc49192eb0fca23a411583c11c224232975c3a9220211148988393065e2f346cd43a98026004400791390752248c61587bb0fca44c4aec8d9b04561d6c9758c0714514bae7b983bd18ee002ca0243a9a2720044009800f133608cc0178d9326ba42349b283a91242192caec88e722621eec11592eb22062ee480852eb9b26004c008800f1fa227021d4d35d211a364c83b81db001e0044009936526da4b247b98d3d22720e9c9b486ed25d628741d4838d08c24dd678590aea6db19049a952eb86ce4baa9b4d0771b264d7484681db1ee634f489c83a706ce004c008800f122a4044975c007138246741c6843525d54d96a3c935d877e0d2a6a7c6c91d0d0d2e0098011001e353c1a0834aa6b70e4490a53538bae374a914d22920214d0e364860aa677004c008800f138a3f9489c533380ca0a7493a4f5d923a3d72158c5cf05613d1e9448f46a64b182433884c6a6034b4ca455273a292) (ReplayFast.packedGroup 6 0x230439f8f58a253245447480692cf615cc2448e5c9bcb0bf417788b89a472af484a8ade93f72b7c6f28ae0921b4c3c77548bb958a2b1c56591f715ad19de93d8067033e48d2218c1f1124e12820fac08903e90a6621891af08622b341d08fd7089e0e3c55e83af153e0d0484c8ac905322b2c95a80f323590a662188abd075e2a7c7eb83a1071e08e45608341089e0a640858386853310c41d08fd7157a08e4560844f071e0d044868677225a4b8c1f7816d02e64cfc9209129294e49dc191829900263c24a7589fb1502010469188baa67f113c1a0933f19a644a493bd4a7070a0944154512d8cee10c456683a11fae2af411c8ac1089e0e3c1d78a9f068242641fc92a308422b5c89688f724ee15049315277903a1764341868b02121c4c2ce83e5102e498e4128ad0a25b44b4563467788620e847eb823915822434347926315ae375c7eb843104722b041d092e30cee23548a092771c79498e48e957aa4833c1461f94eaa35f08e45604431957a3f5c1c783a1075e10c4493890c9aef0d0424b8d77058a0fba6bbc34125760e12218ca9f03e22af42188d77093e126c16692bb1aee012c5458ac09aef113c0258ac088632a7c0f884311aee3c9e9208ce69aef2a7c0f884310d1e2af456b8d770936113c7298ac09aef2b5c54f8bb10861319e4f38aca886307c49868abd18ce35dc0098457021e126c24f82cd1f1605340d092b5086135de56b81f10b6e1d5c3a98ac50c8e19343808ac91e4e2b1c565869b0bea35dc9314c6783e24c34a0a80130b6e1d5c3a986470c9a167479391af18ce21246b4923ca35f113c8d78ac1107e0cc480f8ad0a483109c920541f9ed62b428d7c91108f646baa0ac1f108ae319c3668849120d4c36190930c86b3301c1ac85f8a8232b1ca778e8a86ab0d545554d5b8d92356a935d26b0f61503648f89109ef3242c7bc8908a8171bb4571540787824812a02c85b21294ff65e68acaa7f7384c5975085920e421448450958fc242529fcc0f300c54fbe2ce8712a70b2b1c57c94252cad4afe24d84a105e20c9a429c85322ba08647e4c3490105324e28292bf19253bee00c877120c5037e09c813b014a037a725c8a311421d5c0de874c982f21cc43a8012913b305c1b0801d06ca0cd42078f8e8f7f245c64246d5922e241a288cd5316bd117647c869b1df62daa216c08b0a210f165728c0915c10e764eb8636872f20fc42b887510e621c4009842d1c9621c441f8cd3100221d4439801310820e5c21681bb0392070444d8899100620749c293ef08ba0fd4467868d078a23a447a868f034e22748128fc901ce1efc1ce43c5878a239c1e186510c9e052c36a81a6a7df207422993ef10ae20749fd87c327f14fee40e868515794fe63ad8ceb29394fbe56d8ceb15814e1640e938508a62c5c40e9472a70b2cac767cba515d110b640e8823085a116c22b881d2c3e2c2a216c457103a57b21cbc1bb0392226c44c881d00b24e1444e839708ae116c216439787f20e5c76793ef254611e447793f708be193ca0553f7a04a23e2767cb6f17022c243ad8ecf11920cbc5784ecf8b9a171c5b190c116a90e5e1fc88f7171a2e045848af1072e3b3a9f7c8f71f654fae46588150b2e20627b0c87b1ec14f9646585e10bbe4f7e40a881b0ade152a6ffc8e30c6d3656a868b4a99ef02d4264828093af178c2f08082935f10446ff498d8aee18324c3c45913ad118694f89150da242ba200c503052a0ed21a6ce912b1a4a248b4425b81160234230420581363f3a058c75b09a2136401285c7192a217c73088c92ac208147f186651b2a02c42c28939131a26bc299881f29c62fdc67b8bfa845f08143de875b0d321a7412d894d1f1e261c3c6822f069e0d3212dc7bd29b220cc12d434d840a08bc197834d080209229ebcb41168a0ffc59e53c9a2ea0fc29e3cebb16814f165738e1315b94f0e99d8ae6a77b0fd41f781c108c54ebe6828aaca0ff4a649d78aed20fe2b929d7c4d727ee4032209d5970826362a735ce0d1551104e40e8e6b08254e965ac8dbf15614e7e5908e0d16514db677a88c8a6bb2d2c3738b48a6a72bb45508ae715ba1f3456f533b9c1a2b7a97bc6c1004d03960728082a5d710841f74a0f9bbe2f4404144d380ce3bf450783f08997175c46840d58b8e023c2fa84d301aa033426552c9854a56fa858c9272bdd1d963b290b0a55711f4965528f8ee2093c7dd87b2a4531dbc28086350e0a484e31c92f70c6947fe42d8ab4a3eb004c12a94e0a33b16743885191852a2fc28bbcaaf00c62ab28b5c76d011a21ec909514b8dce2cea89fc45307dd44f643d913990fa004a89ac453002544c65b786f516c5440697687b9010e3242846c7b303be220a83bc5e70bca020a744cafd0d222bfa043c1c91d11021642d8b888107020c04380850025354e37a8d52a07b15a4409502390e2019c42088bb0ad239fa0b4c1690d15406642085b9116d4046951845309393dce1e0864911dd3d5e3288c109e1321e443b8012935326a431e4c67923e2fac24d4a4d98ce151c38485df0d06066443d876d1eae293489e8ba92a753a8e3b6903c9d0f2ab45648b372a1a2d1a73fc76d1c65398e3ea8aca9c1f1f5456b4dd3858a0c9a33fc9450d06042438991ff0af219fa6cdc5d922d23adc4a291769b274a3c3a64d578c9a4d0a6a5c577034a))) (q (q (ReplayFast.packedGroup 6 0x2b2c11c8e011582171c2308ac69bcf007c3f28d0f19be2af45728ad915ba291456d910308c22b9c6d1cf6315c1343e56f8ac516422bdc5468b3c8827007c3f2841308c2525c2098461178e104c230801f0fca2eec20984611a1e35b657a8ad9157e3f445794d0f99be13cc3ad911715963a6c55e4413803e1f9466f8ef52892245468790af0d1e007c66f8ef50fca1eec6b68a3715be2cdc5628a7716422bdc59e832f072643842094d6d922a343c857868f19be486a687c01f0fca337c77a912899bf007c3f289152b6a009a64fcca30d9257149a14c2995b22afc57c8aa32a1a2bda5f0c67515f9118648a846119450ade85082b6910f17346b6473fa03e2d3a33acacb15ca2abc71f8b488be3171c9b4455195ca171c57044299d0e2b8a006cadb161e2b040068b0c841b514c581411581160224443401f8aa22454473873f18aa04544858429215e20fc40e801f0c8a408432485f128ba08345538add164630a4585420da8ba1f6c1068da315c1083626b93b4803f2454474811512161cfc41f855111ce31540cb8429215e21241068651077e3ae49e7801f1191153656f8b0d158a3f44590401f8b86007c77a420d922a23a41c7811512160fe439f883f0aa2315421490af103a4d6410683c306ce0e3c2a68adf166a2c34ad790928a9b327c6878be0841b154448a88e70caa0454474873f18aa242c21483c3215e20fc33a80270a9a096410682f119bd343e6fd8d0e9b473f445874d0f95ca3dac5704c9f8eba31843ed947919f22b82630cac106622af25f0ca9f158e2b246d18abc8a9b24547fe85510e7e315408a890b032e42bc424883f0cea1c0c0138259041a1c0464f91cd0d161dbc2a6461d954e2b74a868b228aa3245447388e9071e1cfc62a8115121610a41fc90af107e2074ada864b0c9e18742a84bc795c62b245888fd11649187630e8add15863aa4585461d88722b6c30e8ac0913f2c9c21c8b128c3b08ac6a48a91216515461c7846b0c3a154444f8a9195821f6c586489fab0e1f6c54f8acd21f62b0a30ecae715b6343c56e45519a6a42cc9bc8225045a08ac9da833107aa561c3a38a2309aa133481b43cd95a22b148e08ac8818f031c041401f803e1a2c34385950a9a1dbc6f942ef95b641d458b41179cca468208ac73f107e212c6308bc7022e33c408a8c550346067c0cc8059122a0bbc1e685511cca4db22a8c32d1d723cb48ae83f107ea120422982a911de00540928be0879b4904177c73f107e212c6308bc7022e33c477a8115113e31540d181990d1e245477183cd1bce0c94177821f0f6e232c466876f1522139c0638de901e618742a84de79f9e3bd41de84810782229c2a88de7077a2b648788d0515f1379e75c8dbf18a7407c55a455195c64ebc5a341178e7e0454457889f18aa067c0cc884b19e22f1c41f868f1092207448a88e911ce192462983bd064212044538eb9267e154451a8117211e1edc3d8821704a9154675c85511473379c5704551999239942a885c727f915465b48b671d5e2b2a08bca390aa23d1400981cb0c56045c96087b098a72454473864911d2045439f884b064a0f0c046808905e2490497c8c53043d379eb338b4c843306643e283f104320aa208ac73f107e045448a88e7109633c462a819f03322f1c63080590d1e212440e92411bce192477a967729763d6c19796869eb72c04a8e8afe9bcf23a41e1849d1eb64fa44738de70ca93d6ea1c8ec89bcf1274ad6901100263d6c91a85c31bce047431e858d17de22fa91ace652d0e0cb41fa827f2c1e0cbc91a52418e7e20fc48a884b19e231540cc8bc718c20164347881d18563ff492085c3118e4b64a0a945d28622cf46758adea82b0d041f883f51c7a086c8ba52d996e650545b25241a5b20d041fa827f248251ee5739437959a2cec6ca8ab0a48350dc5a69241169d50de94c8ec7286e34145595473954e2b0ca23d50d16414ff63c593fd29dd4b6611c8c93962e2c347638b0e822b2454474873f18aa06644258cf1178e20fc63080590d1e324c6158ffd28e60454ad2944725b25174a1b947986622c3ca868aa4a88f1cfc41f884b122a324c7fe88e719e2318432a41158e7e20fc425805918aa066448a88e9192651cc7fe8c2b11ce33c463094470ca900ee08a803aa88f212c6788bc7107e3184347881d122a511aa39c34107e2116c1fa917506ee3c2410d87b2a88f408496c9431a8ba511ca18545d95862af456090fb153d4b6696c8b34a86350c4a1b544791861d749fe8b4ea86f2b9455093c58dce4f12a18c7db21e708ac3c5502195ce2b345948fd11629324e48a88e911ce1cfc62a819f0332212c6788bc7107e318402c868f103a324c1e1849d0caa43cc78484531d72408499f54159ed62d2a810d415169e2b1ca779021166950569fe85c715ca2abc71f8acaa7fb4ff45758f6b15c94ff66828aaf1ed62ad299fcad9157e43c467a8af8a1e73b240468503197a1edc3b882549927239c47486491dea324c46688cf065a4cfc9aa926b09ce3f3c464861921e5324e64980190ede234425f926a9927324c9fe88cb0ee237a404153fd91a239bc935533f919a54e464990630f620bf410a5277a7fa2d9a920c867138d48d65758edd0ff12f865f08654a25b2d6c37a8b66a2533ae474b8bba8e7f24544838909034a239c894806b059a) (ReplayFast.packedGroup 6 0x4e441fe8b35158e2be43d68b4687fb245481642fd808e00b400f87e5122a2d34816802d003e1f945a682fd0717011c2eb8de885fb007c3f28cdf225a104a023c02d01a6007c3f2804708c22d348198af8808f00b40698cdf003e1f940238ae916022d34837912d147105161c9836c822f446c57140478eb63ae406988c8805b034c00f87e5005a011c0a2910300e6045a0a2c01f0fca011c01680d319be245417e939107823f3c0a289070d1e3d6c51c830f9b6a2b7a17ec047005a17ac00f87e5227630a417e8eb9065e3c5c6a18ade85fb007c3f280d31d2e44ea023c02d077a007c48a81451212241c02382c98d9a2faa023c915003e00b41de8145120e308c2f58cdf0fca011c0ad81f5210a2f942b982c91bb618a408d862b0026273c2cf88a5093d0b2600f80d3122a011c0ad802d077a1f9466f81451e2e241c34784570592305c73288c92b4a17d42f584d706aa2ce44d98ade828b21244558beb190e1282023ccdf0bd600b436b83bd122a308c00f870d0caa011c17e8145021e4c34009830f059221244558beb09410c3e48a802d077a4c3400f87e501a6229c24d849f17d622d44558be5120e4adc2cf868f1cca142400c825707fa17d48748ff485fb011c01683bd0bd6337c00f87e5122a0bf44839085059215cc6ed8321276d0bf60168915184617ac32a8c5503d6007c455802d077a17ac7c589152cde391425042c9805a17ac66f89151212241c842847b1d41011e01689151846007c2f5865519be3f3c3f283bd01a63e2c44c8f171212241c34782c9008e21cc73282fd1bb611f45ec966e85fb03cc4648dc9254d0b2617f82fd261a05141c540478026043c22b8dda805b337c0168b211672011c55482c91676452c3488e12859300b41644047805a011c164d1030a99011e093801f19be00b459c87e5167a2c8453b8ac513e2034c3dd891511122cec8a586911a1e2b7c0ad822b166e17d4267900709b2011c163904e808f0e944db89b9177a251c187804704f900b648a883d13fe056c66f801f0fca0b240168acb15ca543455742c995d22b3ca868ab2805b034c48a883d13fe056c26b802d157a099454f402d8bd6245441e89ff02b618744598aa11ec6245400f87bb01a62f6c5138a670eb62b9c32288eb05922bac6a683b10086135c2fc9105005a4b525edc4d7050127fe66f801f0fca27fc5658b6711662b924ffc0d3122a27fc70b90ae93ff007c3f280d3178e1bd46808bba907b337c00f87e50826185441e8fcf22061bd45e3483d803e1f94069883d13fe44a241ec83d158626ee56e88b389ae388a41ec01f0fca337c30a8413003e1f9466f84d7107a2afc56c916522063f44459483daa3620f455e86e7087e090c5738fcd22062b6a41ec01f2a361d6c26b87e501a624541978a8d13ba298c37b86e7087e2b34881864506d222cc47583fb17b60b24b1184ed0a5e12ca30acacb15fa2d9c5938a8d15c9034e66f801f0fca231c30a8ef51d0e3d14069883d0b8e2bf412189bb2722595c59349bb907a171c0698cdf0c2a2f8241ec0d3003e1f9466f86151e8a26ec59194ef107926ee4639384907b185400f87e519be3d14069942515f23aa47438ef50f7624548418d6d073e3a2a069ccdf0c2a154466f8615003e3aa474388c30f7608ac6038cdf0c2a3a1c48a8ef502b635b41d580d3118e2d24591823d1696440c4dd8b0e847b2c8c38b86e703b64dd4ad040d399be185448a8ef502b635b474388c70aa20eac6128cf519be18545a48a3b14f6007c743822b07561f947a28ea9118e230c3dd888911e233ac3c6835d06c2135480482c101a63c5c58788c7118620f44a68f0f047a41f267ac8c719e93d165b385c716993aa659c85c716693a1e56585c7158d35b655585c7155d1b5e03480650dae495a30acc47122a185481d801f0fca35b432080b51a1a046408d8e870d9233a4946924b20813a1e6b68641122a007c23088eb071e1eec46388c30b8608e456d910f2171328e65188d11da6480a6f9cb5b1a262d726b6c46119be2f1c2e68acb15ca411458947dd81f63b6a30ac4610b86337c00f87e5188e35b46f48a450b9a104c59c8acb15fa2d9c30a87dc9bd3193c48a88eb08261b845ff8cff027e182c30686d11dd535b600f87e508c2311c66f8d6d20de29126f3c6350c72335c0e38d8ba4de1832522cb2515f62b245ad8a45162135b646185cd16722b2c57e911b16cd324e57d85cd15f928e600f87e5065e104c48a8a391ee25a1a51cc01f0fca0cbc2098a3900e65a1a51cc413065e007c3f2891514721a3c6c54a39922a007c3f2832f0826379c6b68c931472362e77996869adb11141774c93865e324c56390691699324e197877c9473007c3f28cdf065e104c6f3868f1ada24546499687210a15cc51c84451b160e4c5628ec7159d362e7ae832f003e3e2c3f28faf06d6341c6c580f301923ed41e0814d091e079460b93b69bcf007c3f28f171adb20fcb434413803e1f94687841315d22cac56789ff1fa22c5a4ffc01f0fca337c5b3910308c22dc47b18b4c8827007c3f28d0f1bce104c5618af504860e4c8438b0b1c461184ac944139bce1d6c00f87e51a1e104c6b68cdf15fa245485784610d1e3aec27b4413a19a104c197801f0f76245421f8d1f179a03cc6f4864511d60b2456888c90b8627fc31c4de999be)) (q (ReplayFast.packedGroup 6 0x409412d8d051575096e00f824f204a33f4482424fa04a2a8457293c515cd047612d862501aa175c08e83bd18ee48cc11c899a823b175c06a801f0bbe40945f0824f0bbe175c5f080d5003e4c1c8128293023a594c560878315990a4e2eb80d5003e4c1c12d86230bc617844eb88cb0526320c3f28cbd20da4ba43da845323c23c42149c5df0bae035400f90250b861e4c664960f05262aac59a9425072a504212dc92301aa177c2eb801f204a170c61188e711d632343dd838f1906096c1498aab166a5094a0842939a0a0d542fa425b97c24094127cae103e73aec56f411da60e23e4203800d154903562ef85e30bc2275c46785c30c8a035462f892512f223ac127801f0fca0474283825b0e0e004c0f98eb9052608d4034854b052e5a1a149ceb90026275c46785c311963eec41e968684b7007c4928c5f0c8a175c2ef85e30c760cec0dc88dd0eaa16e445a92d1198504762eb85df0bc6022c38285b7023a18ec3aa874d0b36124c0f786dd0af622f2127c0d50c8a2494475897918be178c17e87e708ba093c382825a849f0a7c4eb88cf1196004c127821d26c60a4c3168ce724f6122c8de445d846a3e64b3542fd8c8a0354492829f11d60e3c62f89790bae177c2f185e113ae233c46587e708ba18b43828013288607cc43e82fc88bb175c2f1811d0bbe275c467863b04b61e9c009883d03e60bf69c9930717c23024759429f811607a4383927a83e70a7c22883f7250e0fba06ac6450bae177c2f185e113ae035431787070e0a0bf462489c511da07cc2a642fd81aa1c14383862f0c8a175c2ef85e30bc2275c1c0845d003e24847af944b2a5e0bf222ec7e701aa1c1438380130c5e18b42f185e113ae232ca2192db10fa3b3422e41f3878654bca2540d58c8a03540f987ad0786532447547ad81aa191426946cfa5862cca0f9c0d50c8a07cc269c3c311d907ce2f1864501aa096c2eb89d70bbe1f945f083c3070223ac48b81f30f4e11749f282a51f520de4759869b2911117632283c311d6245c2e185d70bbe1b3a0f9c5c30bae1f943dd85e304b6177c4eb88cb0c7604746d28089038a07cc3dc821327ca1b3a0f9c38117c2215c44194cb1f5222cc0f98379926e2e2a0f9c3811d6617a40f9425b81161eb206ac6450bae177c4eb85c311960354128845d0fca134c12d952f0a063d841bc89170d9f22ec41b86cf20a120de575882195ba48ac57646cf8cee2c8ca238aa68cef10449d544d38fca275c1288645119e3b341c28631023623846c786771e6216446c9425b8fca275c1288645119e096c26988e1071218c408d8d8f05fe004a269c677037649ea22ec0d513ae09442eb85df119631244e28d8d0f6618c442b8ecd1db20e04459934d1d66332c0f9841108b907ce5768ef91579035632281f31242245c2ef85d70a56153406a8aa7156e2acc55d8a9f10be0c54447881d1042134c55a40d58bbe175c2a680d523722d52269c5df0bc617844eb88cf1196134a06ac52b0bbe275c2eb85e30bc2233c46580d516a22c8c5a68ac710be36dc40e882109a62d3a06ac5df0bae275c0fe80d50b86035c3678b2723b217da367c5df0bae275c0fe80d50a56178c2f088cf119633f434d931516d62b2c42f8db7103a20845b484d3854a370c40a93eb1b66152c44282ff09a618ea06ac52b14ce289c4f08ae915ba2bb45728ae115be2af434d831501aa20dc8cd454d928e0e061c08aa713922a821c0c38107560e9c561438195ba0ec455e41f38c8a178448a83790c76046c3678677003e175c32288eb11ce178448a863b02360de43678677071e177c4eb88cb03e6019411a942f05fb22cc1c0854d05fa00344dc89b718d126e6578950d15ad0bf617e8aa483e707cc46e87550b721b7233bd27b0cee07ca367c64511d60e3c2eb85df119e1b3c3a687510b6e5564965890b07e2251e9a688b3128e10bc34d8aaf136f1a6c572967d16251b3e32288e7119e1b3c0f987550b6e1f9a367c68f0d9e067c0cc81a50eaa0fc42db8947a9124d3248ac5070b1a022c94843798c760de447549059646341455348b396462a9c9778adc907b275c15093e48f5b140c08e863a854f2abc5a48ae515fa0a9c56546d793f62bb2209c413169918ae7e18b4e8c534a6459a461d969a3d1420943378b5e076c19b4615981e4ca456e447d93662bb2230c69113662adc3738e6a88272acc5b38b711b0e2ba21fecf63164d0e2e3f289210c8a0f0c477423d96662c8c9388b2881a714b494d404796be2ab46bc8b58805b007c3258f6d11d5007e48a801f0fca034c11e838b005a3dc47328047162e4054574404799be011c48a823d184600b4320864b1f9e007c3f2838b1ee2399406983fd15be405458643fd9f6e58ec6808b10805b00b41c58b0f003e2b843f28b4d01a658ea1c5c23d008e24542278905215d08f611e8915008e0e2c0ad802d003e1f941c086410bae23ac05a8d0d06ea328a11ec915008e0e2c0ad802d19be440c2308b4b169208f4555438b805a337c00f87e50716440c2308b4b166a2d245a689f7168d0e2e0698cdf003e1f942a6838b16262c5c8a88b108717337c1c58acb164e3f44572438b803e1f94a4980d30a9a45445e342fd953e0f2c7e88aa0808f011c17e801f0716104c3f2846119be291437a861485fb011c17e802d2775011e17e8047005a) (q (ReplayFast.packedGroup 6 0x176400f842f0eba15fc2f1864111be0be45af80e923ca4c244a281730d061c3c38995110b32124c5be837d2672410c47d457f885e007c57686bf0bb2193c304807b01c615fc569862d010612ec25a8e3d0c724cbc582462d8c9e182426493551c462df22bfc42f003e17645af857f26aa2df41be9179168115fe00f842f16be00fc48b86bf0bb2193c304930902e601ec07380e309922bb45498a0d1416020c9f184a309764a743898e3d103a15fc58294d107220cbc7cf93210f760a545be45e38d7e1764aeb442f807e245c35f801f085e190432785e323ca03a417cc6bf002a0be2074c0e9197e30322f1c03f085e237c32089170d7e176400f84c9261205d40b989450d061c3c38995110b32178c249d3551f1a020a217c6bf0bb2007c30484c9085e124a2f1c81f150a37f47f64493903e37f46c2445d877e38f439b88ec885f1afc2ec8609261205b40b98a0b007e245c0fb807b22be05d442d935527c61bc43b7929d096a38f440e91910f7623847c5815501e610bcaa08abc885f535485f8abe86931f1c4c142f98bb205d41a48bd121ce1c3c3899249060100fe01f809b0e66242c327929f05f21b7a1adc11d272222240f683370bae177c4eb88cf0b860d6c68793f51112170c46789d70bbe175c08e833703da4e441ad842f08ba1a44249445d8bbe07b408e93910b86233c4eb85d7066e22241ad842f08ba124e5728b6715962bf4866871488bb3a040f6442f943a2c9a1adc71706b624b21fecb2308ba2cd21adcccb05262d445918b3515c22b1c57c90cd062a10fc237842f231e0fe41528d6f24aa35c2149c29307fa2c82149cccb05261a445b58b3915ca2b2c90484d7219a0c541ad846e8527332c1498461a78e2daa149c71705260bf657b91651c190a4ea8d82fd052607cc57242fd89262b12149c293146e27c453b8bb685270c5419d84d706b507b608e825b0f2607b48419391124a248c73841ed85fa096c3c9811d0c9207b400f89d116e907b612d85e305fa175c2ef829303da118457641ed866e047432485c31892248447581ed20ea2af20f6c5d703da2c8c4dd8b2083db090c2ef8793071e17844eb81ed087e48847e688571dba2b6c76b8ed517f2019c216854a83db170c197862d03da305c45181e7183907b62e18793065e18b42f081ed0a0e20f408887070c7507b638281ec8c5b1e4cb4341ed8f26175c2ef85e10c5a18ec283858d011a166c3aa874d03da1b74034857b29e118b6121838f0c4703cc048429395ce0a4c59445e385fa0cdc08e854d15ea2bdc56c8b05157e433457f85d715f22c242088c490f76135c115909e866f04747c583368a9b007c5ba87bf16090bf612d8793023a222417e8f8b066e2bfc2f185d715f2177c57e8b090d3601160228af485fb0bf4444825b0f2604742a685e3922e519a2a6c3670f262b9c594927f0cad0bf617e825a87531e4c56e8abd22120ea217ec88920861e4c17e8add157a4424a8d83a885fb177c2eb88890f261b3c19783670f26433421f893f06d21044a12824318cd096e08e85d70bbe3e2c12d82fd066e153400f89170bc62bb45698b6b16a22c1419782731636003c7b58b8284e709cc57645e3823a192448b88eb071e3e2c19b85d70bc62be457a8af7157e0c5426b8fb91606003c4e08fa91b59178e48b801f0bae177c2f1832f0c462b1c565804b1582003ca0f46238bc60474324891711d60e3c4e287bb0bae188c5918b2109ae08ac86b8b2d13820fe484f46238bc60474324891711d60e3c2ef8917003e10fc0258df907f227044858ce7135659d22f1c9170bae2b745708adf157a135c7dc8aeb001e27048cf8ada8a9b047417e825b0bae177c2a68ae515d22bc47ab8aed0c522b822a6c5d70bbe15345618ac7159617a456b454d823a3e2c19b85e30a9a188c57a8ba71611188e08e85e30a9a175c2ef862316462c9c59986298d363932311c393023a3e2c19b89d7119e0c54684934d06760fe44d68f05054a10b492a93e48bc7175c2ef8f57169a2cac5c0931519f915362eb85df08c32dac5978b510bd22e2a19bc6490bae178c1df905685fb096c2eb85df15ce2dc459482fd0527409414942fd823a3e2c56682fd077e2b9c594801f16ea0c5457f83a50bae2e8c19b833b887e11ba19bc01f16ea2ca44eb83f907f62c547dc8b7325923c1415281c11a3210b49f242fd95ce2ca41d2811d0c92175c2f189d7119e25cc63c937116ea0444089863117460c5457f8fb9087e2dcc514846f25a62c541fc8dcb054a4ef212dc11d0bae177c8419391124624948128b791c9a2dd208ec0d5023a0bf4573411d8bbe175c08e833701aa096c19d91cb0c461a3c81289191de50cee9ae8d6b166a50045a8868f204a2464483881d1c69096e2ef85d7023a0cec19b80d508c22dac5578b3904b61a3c81289191de6541c5b444618bbe175c08e846106772bb45728ae1143a2b7a19bc11d01aa175c2ef833b15ba2bb45508ae515ce2b8419b8ade8677047406a85d70bbe170c19d86290a9a2c8c5558d6b26ba34422a6c54d09ae0994557462599fa2c9a311d35d2801153634886e720fd124e7b18aca88bb4254563433b81aa0bf62eb943684b7035c2e185f6823b03542eb85df0b86007c812811d049e096c594829399fa2de212dc01f204a096c5918aab26ba384a12dc01f049e) (ReplayFast.packedGroup 6 0x15fe57685b3160a04145be8ad3048615fc5979281203916ce082864f077e578a2bfc1050fce15361e084618c9e23b2139c9451d22284c409421d865e1d6c1c987c32175077612183930f8637c20dac6670cca06042538bae824b044c1df83411f160d5a086c10b0846276c67889068217242c3698f48820b2bb410e810508ce0f0448c89250216193c08688cb0ede15fc3a580e324f104363278ccb1f162b4c476810d024a0774086934516ea1c8c0e681b483bb2dd45c5868f0d2a2dac2ec86090cfe1ada0dac22b021a4d145af815501e6186c461878c824b2e2c086934516ea04345af864f16821354264874b1f1651bc5498a0d20ce3cfc5de897b036a049c0e681dd02aa06a40d681250c36170c71e41b589921c8c393868f0a1a3ca4304410b843a041448c8b8b021a24945ba8b5f16a259147204105843a04345af810516a2193ca3781b51716245c5ba8273160a0efc1a08f8b06ae03cc08592c11c7a46b42ec8b6a86af0e1c0aa81532c06039c0fb4273821a2d440da8b8b165e2b4c1d2822b16be049c5298a0d065e16cc1fc840f00f62dac82590bf0ebe1d84080893120ca0d8203dc64f01d21afc03d80e72b9906d65978ad3074a08ac10e946f11e2104449693b9077e3fdc1a087bb216620747ce876d1f2638f42ee808304a20a941c293eb2a5d0416b22810d16be17142f58b2f043a049c5498a53141a17d42fc818f01a209cc5c5891716ea3fac3488b6b01362c6c198960b08722a645a084eb130223241ab893b07aa06bc0da810484e717ac34d8b6b013651ba10ec10d16be087481d8b511682135c1398b8b1c8232145ba4273843a0efc47583670a9a0434a37803f1f462daa10ec10d160a118459787a7071e2b4c576832f04561b7c5c58b41199608743d6827316351eb6809800f103a2e0c15bc75d21e508765068a5315262c145978aed065e2b4c11586df17162d7c5ba934528de00fc5b585cd209608743af87611c4e0ada3d3d13316a22d0426b87a7171623ac3288b750be22dac01f946e8f4f2c149cd8461821a2d7c1e0902d16a211845a084d70f4e2bb45698f8b072647440648db88f4f2e2c5a88e4116e9118608683c1188619445ba902d26d62d445a084d70f4e3bcc92e868f08c11e9e074936916d516ce1158a94821b11945828aed15a60e4c086425b8c920f0447687151886119422e92ff26aa504c97685b30c72544c992936300824c04426410d8c9204341e08c43171611945828aed065e2d0412d87a7083233543d688ed15a63e2c665871504564cdc1b08b830192504c863815702a63a440dc92d28f5b419c5498a53141a2d4404d84d716d61a6c2e38c090bf6232441c91948f4f419c5498a53141a0d7447b88f906be08942b290ef0d1e063c064894911923adc84d8b508e2b15fc3d195e8821b11945828aed165e0e44197825b0c922b4c38a88cd0eda1dc42bf810d045618dc31c86df0a061e8c5c5867d01d252d4388808903860724180471588ca2cbc324825b28de504c280863901e6087236fc41106b9100620094130a02484a138c68f04e1096e2eb8b510f262d0426b85d716a2177c5b585f104b511961df811308ca233c65d89d688cb0efc32490b51732140c36f81c90e2a233423246df91021b7a38ac6491732140c85a81c908ca2fbc1a1834522011bc665381df052a0e0c96246dfa5da18cc766463b9346269c4ad89551262015c5fd86e90baa26fa318c8251cca328453b8adf2982419c2468db08c5f4e4c732837d27ae32846908b7c8c5b139c73045e79e121eda2f1ccdd1895138e30a8aa315b20e9c57a44e1974a2bd2249c0fd012111b668b936082e317640b8868d08da4bd222ec5df0c9204444f741718bce005c0458170885f023491c40e981d21ae422e4427966e2d645ae950716bd096611c8258843b2c1485f8aec81d3007c074809b043a117448b865111d60f045d042abaa0e2c3212ccb19162a2c6c5858ac1280a2c3210ec493003e03a410e809b1741087610e85e7003e03a4013809b1a56246440e8ee912160fe45f58be50d163a940ac90a911a20964a41823916322c3c6bf8b1a84b3332c1558eb904b2138a155c3bd140e30aa12cc759055630ac12c42ab8eb21e9412c83bd071109664648eed27a1087600f80e9004e026c217857f0bc634ac48c881d1dd2242c7528f9911a21794041821d0f76096411c84e284b323442f28f03199e09643808fbb09c1087600f80e9004e15fc217809b0bc634ac7748ea511a21794041891912162fac2ba8f03084e3e64615928f0556087411b862d0026518411c8f2a8c5b022c14a95fe8bc703a404d801f1742245ca5a457f8ede1dc4041442f8afe007c36a842e8aff007c2b7885105aa242c249c91708bb007c217c0e9013652d217cc5011f1903a635f85d905f210bc8f293f10926243c2b791450c9e007c8af845d01d1124e21791450c9e0be48f28c151232007c35f85d927e2457c0748ed308bb439cafb442f85f21afc98485d9003e2514084868314061afc2ec82f928b601ec4a28683182a245c75b81090e26246446f829523f231ec90142f98d7e282c17c8b2d003e2cbc56e90d715850be635f85d905f22bac217864f0c1201ec0648ad1074a08ac22e8c51160510be01f891705f22dcc00f85e32c2219045ae90911ea50be601f89170d7e))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c328800d161624946158adb154a035c57980fd15b60e545868eb11581003614b8651154a17ac56d83a7001909ee11b827a852f17143098adb0bd601244f48a6f145e19f458f86af0d5a25fc58587dd1fee2bcc7d48eb9052e0e4470086df046e07fc3ac9063087a128c74686fa8fbb19f45858b1f0fba2a924bfd06b13351f7656d9379135d1e8667e8b1e8c4703b4468453182323432177c0b50c46343214bcaf316163ea480e40ff8c3e32ac3d0404995822c5c0248af301fe2c443ad911b1619012607f8b1100922c5c177875b13d229bc14b800b124640b458a8ac119922a9458686ed008613cc2018d63015f186430f8c73015e1f7214bc0ff16222c5c177875b13d229bc14b864b0c9e2c545528b0d0dda1f0427984030c32187c1418c73015e03ec76d8ac0852f2b0407f8b1100922c5c177829712422c542988d1d162514c60248b1705de007c58f85d916161f0c56d937928a20e9484f8e1d06c90a5e00f8b0b163e27a45378a2f2076239c56d9379154a1eec5dc8b0c81ff012400f8b1f05de27a45378a2f0c8203fc589829727a62c2c298892120762c346648adb26f258a2298cb1f162a1a54a444297962e2b043e18b1715e6090c17786410bae0a5c079863909ce31ca14bc049162e0bbc57982430c820a5c49188eb1d720e3c1b64297962e2bcc1218b0b1f520e641b740ff85de1904024801f162e03fc5798ac10f86090c4bf85310e121c2c9308d13163231f4a588297251125fe32085d711da239c1c789231f5231cc283c4e70c7203cc1b740ff85de012400f8b1f162e1d6c56087c301fe2c64412897f22d213243c440ff85de190402480ff0ee61524a5892f7251238cc14b8c1724be046c5ff40ff85de175c8c1864117f604645ff87090a0d01261778b170eb62c6c9bf87bd163e012458986bf01fe2c448b484c91a574de43c640ffa3522c5a024cb1726fe2c7c0248b15162e2c6c42f82ef01fe22ee48b802c81ff2c5c3df8d5480932c5c9bf8b1f1636217c3de82ef009224647b88b19103e348458640498dce2c5c58580ff00922a9207fcb1b162e1b9c42f88bb0d2e2c2c87e84e70f7a436417789e914de28bc5608d5527460c54a3887671c3e20cc44a8b11060a25348d684f501fd22ee5858b1710be1ef486c89e914de28bc391872103b2074c2d38313111e2b044199471060902c637386910b8e1ef405885f485df0bbc4cd8ada85df009c5878b130b8e0bbc695864911762bca6a1c649117534ae58b8027161e2c4c5889155161934764fb8b0c9a2f193c35f8ed122891e56462879506d9344658f8d0f8eda2c64412961e99eb0894661898099bf07c41dd849e8d4f2c7c58687d309ae2b6c74a8b1d19ea1a3c4f48a6f103a1b5458a86a710622c343e984d715b6337c40e8cf59bea2b0266fcadb161a1f4c26b89e9145e243c1fc93790f1a231485191a299ab1f4c41982291bed012658d885f15821f5418a846713d228bca3893a3112a01244b088332c35333e85688f483a31bcc0e84cc39186231c8624cbf8faa0c5468e91c71c0625544188e5499771dbc3b89440994718fc64486ff0d6a518c8ea4c87838e4b4a641c5bd0b1a1c1467f431d8d8e49a43978731063931ee32390b498e319043894c678f4a0944628c16b11a1312e5bc85af171506d601081b483ab0ec40ea4c1d9f6e2ba245dc4651175306e6388fee9357184c4d5433b87220cea607c6ed0c3d17962f2932497f703b4a1149a993ae26a2530c5d914c11f4646987d097df0e9478d42338eb608ca27dc01909f52f6e1a18e76935f0e9c4d74a698bbe29a2234c16f08d12f663de94d897a3275ca164bc7a0ee4f8a3d3c5d90f4d2ebe4388e7e974717849144a818bca2a025d0d40f01d1261e71285ec8bbb0d044c34345a4ba03a20b5c5db068903b61a180ec810705ac041416f82de020a08cc11901050386070808281c7038c041417582ea020a05cc0b9010503160628082817702ec04143458bba020a05bc0b7010503b61a280828183030404140a38146020a00bc01701d903be00b80ee82f3005c0bc4121802e048200ac01502f1047e00a811e95332b2c34d8ac6948b476459345358d2214d251ccb6f16f21b8c5b14a0796e22cec501c9eb16b127fe572804b1625064e0ce8193259127ee06d8ab693df19444bc494795522ac44a3900c93a31a6c68342699716036c5768ab7160a2cbc1348b50939f06ec0d349c9964e171c59149bb96f22ccc0ed8aba9373348476f49b795ca3c7458940bf817e04824d5d683289a186c68080fd1551260e3a788e30ea525ee56686e71595251e55886e7155d24fe5b18b8116de27ac5a24905a62a2d3247dc1a3029904a6094918301051d2e342874a91bb08e457948818a8e45aa3a5cd5d15c10a8642f934916c62d148398e7c8023004415082b88bdb0d1c7e445b3918623d42f687888aff23341c48217234d036e0828b7d168215fc0138b6b01b61924328874b16bd036e06d8b05020a15fc0138b6b16822df445d85b281b7036c0828b7d06ce237448c94d111022bb246ec1052869036e082857f004e2dac5a88b8b0d36171c0938a9314a6283406d48bb82260efc7c5945491673e2c8e840db81b617da441c92521052206197906915a520f634a8cfc8f5b173460d47a781ce1b04305474b93ee2dd22d9c9eb16bd) (ReplayFast.packedGroup 6 0x120424491e70f6d15864788f9d1f7a273407e89af0fca4d042298b150ac23bea58ac8f11f7a3e743f284690ede4c8c9354b138d8e3ada588c09b161f08e40064b0d9b8e498a585c3bd18ed089e113926295833c24009832111710cae280850302360cac08c4aa5904a20ec5df4a918dda28ba53cd26320b62932517c82516e527364128b5c935f28bc93189cd071e4e4c9a083ad1462248c7718a2f135e27349c9926326820eb45188923071e44cc5308a4d210629be01392251dea47da530c825169d29364128b3e945f27344d7838f2726326456b8af127520eb45188923168a44cc3ed95ea88af115422b801293d3365c51849cd939a2b5c59983a515e127369318825165a0e949a049af935e25fc93183ab268126be56b8abb07562bc24bfc825156925be4b781bf002925be05e81bf02f1250631f85030c69157e39087230abe29e2440c949106208b43c847dd9236353a3d0c2250f191e0675184af1b79062e326861080931e048da400d83162c3c0068b0d09ae012446185f4809301240c58b0f161a135c3dd8d2a8d7736b44e0404980921aea12cc81d1e19012656d87dd163e501c3d087dd163e012433e8b150d4e2c6c0c58b0f161a09643b684d70be22c4c22e8a4d17e2139c6c047a183162c3c00687a08cfb194433e47dd8d4e2c6c3ee8ba716151f761e0818b161e003463c87a1961a37ac58846a78d4e1e8402487e503162c3c4918adb11de2b041e083bd154a38fc57947a1961a1aec328864916222c5400f8b1f03164c4458746a7803e1a9a35dcaa5161a062c5878adb01ae003470342958c963042094c76d0251062e9bc8ac103160a54353cb0b15b600343d0418b83162a9414a8b0b003e2c6c6f08b0c852b2b6c14a801f12323dc458d8b1921ae2b0233fc64b18b9158611b8090852b2b6c58f818b00920a5458d87e5124623a472490c115222b041c78af31d724f9c1b682371d464cdc58c4295911215820c5c00d0092193c33f83bf207611945d982951886062a14acadb161a2c6c588800d16160a5448b8cc5162919fe006867f205a248c48c818a8cff2b6c0068b0b0f42007c58d867f162a2c2c3538af3087e2b0400f8b1b062a2b6c1c98eb913d229bc517833b081a34c411f8cbe8cff2c2c579804915822b6c7ab8b1b062a19fc58f891724560cec58c83f9021519fe0068cfc8b5b3ea44b04561801a062e6678b1e823f071408f400d801a062a04fcf4b0719003656d8561001a2c3c45d809e83170034587809f0316002c58f80490c96304456d8b0b174e2c6a2b0c00d161e027c0c5800b161601243258c1116361efc14acba7163d062e04f8af30316245c4928b1f16162b6c6848ac084c315c4641418b801a2c3c04f864b11d60e3c3478adb1d724de40c58bd719b1062e0068b0f013e192c0248adb26f22b04475838f15e6304458d818b163e435c58c807302162c2c7d483f91bf1062e5888049001a2c3c04f864b11ce2b04475838f0f76304458d871713d229bc8568ba721662c2c20b81911efa4f9c0c585611be9062e031812c813f0034587809f1636062c14a864104c10a560c58af3162a027c58d801f163e1a54589800d161e17640248adb0fca1a3c473860b124603249ad8b0a84c3007c58f80490fca193c1308b1912823a8a130cac115b620943ae8a9121e5062e58a809f1636007c58f8695162601243f2800d161e1a3c0c586411d6e45a4232826124be094c751945a8317012404f8b1b0fca00345878e4916160a543478b15003e2c7c34a818b16250a5604f8b1b003e3444024418b8bb2007c3f288d1052a03b433f80650316149425b84bd23ae18248b887b10192039c7718857124616b233fc5d91d4a12dc8eb86090557193c293418b8bb204245308683096a464204fcb15001a2c3c34780490316027c3548693163e2c4c2ec80e90eda0aac423867f15e6460c97e88811bbe1524a58810918e119fe58a818b013e1a4c589800d161e1aa458f8c150556240403d8aa5068a2c2c347895d1b362c42155cb150316027c3548b1f0d262c4c1a28b0b0aca1a3c48783f915b63d54560418b801a2c3c347804902fa1aac34b818b03222c7c58985d9068a03a4585876d1752234461f80ed15e63ea48ed8ada813f1f74585809f163e246458a868f1de60aac58c409f962a0034587868f0d2a2c4c2ec809f0c9e16fe30594a50c11027e552800d161e2c5434a8b13158222243478b0d0b7e010c4b78af3073e027c9f393db163219fc35d91d68cff00345878049162a1a5458985d90eda23c4444868f0cfd027e2d7868f013d25be586800d161e2c5434a8b130bb21a3c4b78eb7294a45a24b7c00d161e2c5434a8b130bb21a3c02493db16321db409491831bbe15247029172852b04a46ef8549052a45ca4a0c2371e551f765868b150b5e1a9c4a089e914de28bc3ee46a791122c5443185bf2bb900362f5800d0e2e1a94a34801f0d4e2c6a4a0c6f312811f763e985af062625bc44b886512aa20c2006cb150bd6012456d800d0fca2c6c560899b0c4e2c2c5d38315163e245c3df8af321ae2c644e083f90675189e328843d924a3fca006cadb162a01240068b110c8a27145d181ed163e1a6c58986ff191227340798c5f161610f45798fa91a3d10f6024811902361dc4128832b0f6616fc42b92d30c4d0a5e0f790a8801b)) (q (ReplayFast.packedGroup 6 0x28bc93189af05de317468642ef811e07d44e68227004e531c8b4868f19fa4d02135c08f11e253dc7de82f903ea273411380270c82177c7329263135e090c283911683eb23c40fa8fbd05f213cc1138e65222e498a0fad341044e498c664826b006a07d44bf808f298e32d4412822b151e2ee20fad26305f223c44d7808f298e1044309822b05de40ec0fa856186ba231c68042ef844e23c45378a6084d7089c66482f909e639943ce41f59f3a2484548408f85f2089c7ce88f114f228c4491826b011e4d0452682ef0c82192c32789cd145e13cca5f800d0ac23ef41de844f03ea20146ed456185f229344788a791462023c1778641139a193c4bf868124c50bbe9a088f114f228c40478f9d12460be41138c2324c626bc7de82430ac2273484182ee8ac323c453c8a311f3a248c6118fbd24c6293417c82271cca446a047d34111e229e45188227004e48945308e650b8e1a6c47c88c906a2023a135c8f114f228c4113856114c2009c91286e70d3628bc526934104d6498ca86897e8ac323c453c8a3105f2089c7328561145e002c3258fbd24c64d0410ec32f1192170c10e456191e229e45188f9d1246089c40e86e70dda48944e690832182190402080b486571a8479e42f9844e2c5a135c4d70782171c7c58def23a1089e4788f9d14f228c43f285a10656531c491822712fe41ac3538b10844f23c41138fbd0656531c9a0832f135e498c17c826b14c10be67ce88f114f228c414a822705f23c243f289230472430400689cd152215822d0c8f1244a0caca6385a112fe23c453c8a311f3a248c3f282271f7a1bc414a90c1145e41644e646f191e24d041138fbd072a0cbc53080d70d36171c70887870bf5168647882271f7a29e45188f9d0fca0caca639341065e248c83586a71ee629848128f670ef90cae47882270655134e32084d288db05d406342f991e229e45188f9d05f2089c49194c706573ef49318d0926810be64788f9d14f228c43f2881d116e168417c800d065611b43538b11204a3e744788a7914624d0477183c119fa531a353c64f191911b64bf88f114f228c41138f9d08da164e1e18ee288db28bc7ce88f114f228c43f2822714ea489404d90c11dc627345488ac0865723c453c8a3105f200347ce829514c2026c9a09225065628844bf432b91e229e45188f571f390be67ce88f114f228c41138fbd088a1bc451782f91eae25fa17cc8f114f228c47ce93410fca089c7de8d8918922732113c8f1149a498c4d7846d044e3e743f28e48844f23c45269263135e089c23642f18b32164c341422791e226bca6382271f3a20743f2934105e21a9c21c8239124222e418191b085e30be47ce87e5044e0bc4195876f1f1a12fc71e432b8fca14146c787b7162a094c006801308b611a217ccf9d26821f94a6388f1044e207417c8d8f1f1a2c54006832b244a20f451789210e310cae9a0809b02ea463487342f99f3a1f9417889cd11e2139c27f85990b2648044908a9104723ccc006922514d21a349aa817485e30be428080ed05e20cac08d838d24c61eac3d78ecd13ae0e1c0448503044e29347ce88f10e9211941de919312fe4d04a638a2f1ff252fc0ed88e3001a39a431b92250dc2323a3a4c0ed02360e1c1c7874886570bc417c850101da29347ce88f11e960e341c2832b071e1f945868a308e9323c423642f197ae0be496b88f10a060bc4009845b044e3e743a48251135e275c46d8a2f1ff221e449548db823623c48c9899a8e930be4478850305e2004c0e0845b0392046c28080ed044e0e243d9838f11961dc46858637274e489406488db145e18fc60a42f185f24b5c28080ed044e3e7440e88f10112094c1788c1317ae1ecc19588b90e92232c1c48dff12552f5e7ce88f114f21f9451847498a061ecc1958bd71172232c3a4863698270be4478845904a614040768f9d0c660e241c788db145e304c4cdc8d91461236e7ce88f111b228c443cc6a70de352fc9a042f9844e3e7447889af05f21edc3dd87e511b50be6378881d1f3a089c6c789d705f231f463c8a2f0c7218f40438879298e23c43d28c910b1e22dc495864126823afc53046f19f3a089c6c789d705f2021c47889af24c629344cd86f098fb363c08c83830ede1ee263cc0870c7a18e43828ecb05e2004a638c7050e0e004a17ccf9d24c6293447882f9145e26bc609846c85f33e741138879298e363c4eb881d11e229e451887e526820be43d887b7297e03b408c90491a1e094c31c942711c622e262ec0f3022635044bf4879844e363c7ce88f110f2046417c87bb0fca26bc46dc8db146121e61138d8f13ae29347ce881d11e218f443c84570b1e498c4d78dc714621f9449188b690f33e741138a4d11e221e446687b124c626bc4cdc7e508d921e652688f1070e498c4d783bd08db371c5184227844e3e744cd93410fca23c443c8f09145e52fc006834108b639242368695244a29a40b993550601089e7ce899b26823c2414a8c5d298e10447c58227021e19441df81e702a931767ce82950fca23c48358825135e4d624cdc8f114f228c2113ca6111e225fc113899b0136279c9124c15811e29825ebcf09248e004a58dc09b0bb2447a58cc70b0e12004a58bc82516f52c5611c82951eae4d04530822712fd2b067ce89230fca20742b08f09158222dc45c808d0b1a) (ReplayFast.packedGroup 6 0x2a84a7d8add157a0c740998aed12c22b9c32288eb2ce2245c5c8431d957a2ba49108ad885a32ba455e8aed0f920ea2099c3c315422b6456e951b29f6007c1c5897315e22b9c32081db15c208e4352800d013604ca075cb6b08fa27ea05cc5d704c2191407580b90e5e1b1c3658bff076a3f7c775860c817345a418e84b519b2098426f806714ba510468685d723264b3407580b9142645a4264891705a22bb455e8af101663ee4006812b15d50b46492838117fe175c8c99169096a3364064891706ea0f0c16887a30e72175c322941286eb249448b8f4b071a10d422c83791e3a003218ec26119b245a40758917124a175c322921d0c7218cc382870700ce0684009926f24060c74476837511a1160e1d3835e863b457c06483810fce458c9b1887d20c20fcc8288583001903ae2eb82610c8a03ac90e86390e0e0c742a7926f16250c762eb80eb243a1c1c38280130c8a43043dd826110f21f9c18e86c70d961b24319860d0992480c8b1887d279518ce2938a5d17a10c76130864522d233649258757261e320a075c64511d60e3c86085d704c20c7406480eb10f2054c3f3924b0a0614043d5927b002603b4319838d086a1164006879d121a45a23cec6c90b060de218ec5d70c8a3bfa075c64511d643042eb8261063a12d40758eeb22de284c033930f0ae21e8c84b848b1222504c39c473d950a2b4218ec0c90c8a23ac1c785d704c202d43048f810a0614043648a5d0786510414f8bff00260c74006934d0b073c74059454f8bae191490e86390e0e09ae937937d0b05098644180db0c8a1c5c0f6897904d6245c3df88eb28ce1c54130854f001a1cf456e8abd15b20c54915946d13820fe452a473d945200322a7c9170c8a3e9c5d08c2f001e504c28086352006131c382854e84c3245c3228ce90d9205243ab826122d109ae441826b0e7300349a6804b016509ae4bc87e708ca1c5c0f686450e2a3e2c3dd80db135e09ac475879d02221ce45108ac315ba20bc115839313d242cca0992d307f23c7c28093f323de1ee437f873d26c64c640ab83f3032a25ba510d51b145e4e4c5104a2f8c8a504c96988d10a021ee419691568e732bd455f8ad9105e434a135c6450e2e07b44bc87e70e2a11944d787bb01b61ce457a882f04d51ce6322871703da25e43f3871508ca26bc06d8739272627a4510cba5139a2af24f4cac31cea2b7239cc38f08ca1914a098f1f11a2140419686350c721bfc38391f5027e4b4c9b1812b0f72207439c8237218e34c467d8b26935f2bc45998b091337504c280932f0c7125e638b81ed0c8a317c4e28ff712f226bca55899b135926be322871703da317c4e28ff701b625e466583ff135e2b745748abd133627369158aea935f26bc5d286cf1586266c4dbc22b1b622cb24d7d393133620bc7d9499b974625fe3b6941292f3036c006934d105e57b246dc1a107e50ea656e8ae915b2546c1d4479d997218da3c8c6a1129914e629c88c8822f2b6456f811715791d2e0a48f408817594c550839f15b110261218ec481672bb455e87d5105e299c51389e107924534af688f71c9a102c3a5897911b63ae45448239124a420c4758aa115be0e3c0598ae10812135c2d9879c81671a3c1e491691d6e168426489450192230c3b0875f0f22328c4db869f206e014c07a80b292f32bbc5768e7315bd1d2e4178abd20a61904322874b15cd24567c58cb691b720bc00695ed1c9a1a3c43c8ae70d2a1d2c7898ae490f319144bc4805a8de00349a6882f009627845138a67157a2b8c3ea82392bda25e4005865115c22a8456f87b78b8a135c204879d8f1217e406691a28efb1db41a08e3d025605ac6e182a51e4254bc009931b1d9918c63a48e4927a61eec3f286411cca18c45678ad1158a35f456446318e9239243f2811b0c622dec6758aea8c631d2472487e527a6190400587bb0c624cdc57446318c621df499b8ae28efb219c8bc463190ce2cec3188b368e932c0c55f8af715b21c663ed93368b431e2447a8507899241e2272cf0d15f909ae0938abf21a633920fac1f5024e046c57b826b07822bd455f8ce505f31f6c869426b83ea2bdc581875d02362ecc58087c104d62bd455f90d315b109ae49190831afa2bea0fac64f02360efc81d93d3176623b44908e650f7607d4135822716562cb44338007194200340928b2484d7193c1df88ed0f763b74574923319420494571422782362e920facac51642434c56f411b823629320a9c7071ff504c62bb9202823723c44f4934111e2046c7de808f298e04c43c38a9c82630be411387c11cca1e341159262823707d44e682270a0e054c19b811b216a326c5cc411b811e531c2839341082207d44e6815305f2089c73288391f3a25fc1d3826b145e248437884df09ca343486085a101e6046c3dd870524c6004c021840305b21c640be86cb154a3adc0e780c902611c6629394851d6d1bc603385b90aee425a2d0c3b5096a2452135d34111e209ac912808f107a531a283c8f104d648940fa89cd011e531c32086490c8a25fc5178f2f240d054e0fa89cd011e3e7419b8507216a0efc0898f8b02aa054c0de819b03ee24844754507a68223c4135922503ea273404794c7044e02d42f48a6084d720747ce81f5139a089c013826b18920bbe0208e3084d709ac0fa89cd044e009c04794c711e2))) (q (q (ReplayFast.packedGroup 6 0x3de79a8b5e80c3011c42d8061170e03dc10691cb08c20f048838ba71fb5083642d804705262d7410688ed10b601845c380f7220e2b441e083bf1fb653b45f7429390b62b442f580f700c22e1c1be804708ca441c58181d71a123f6c83595f518d908362f580f710b6018432881d7025e57d466240f781ee472c42d91ff00c22e1c88380d7041a1a6c5b4809b001a3c741d58ad0841b216c030917d170d03de023885b01ee2dcc33f8fdb220e216c0308677170d03de88391ff10b601845c38ad107564e4c3ea822b2166106420b8b3f0faa216c5478a09149e218c43289890de647ac5df4061808e03a403080f7205204bc10689af0dce216c635420d808e03dc814812f00c23f6c431886510b611841df8ad11336441a07bd1cb01d226bc02380f70cfa04bc34886e71c1a075a07bc0e9135e472c0308fdb10b603dc48b812f2c2239ea07bc85b008e23a41c7935880c303a44d7885b008e24649028c2b0782441c8ff8061239603dc5ae8c5f136604ba07bc5c70dea0832030c047123230ac90283c101d226bc81490c11f9e32bc5ae404780c226d414980471fb6246481680f723fe27ea07bc9b5052601840238fdb01d226bc07b885b082a2d7437a853904e251b229ccb5d123240b4106441580c2011c7ed89b505260df42eb8a2081ef26d41498061008e3f6c5c1875d01ee19049ce8539220d03de03089b5008e3f6c5c1875d01ee441c1389015001909c622788a681ef018407489af136a0a4c0238fdb0dc6002c05c8b0522fe2d7a023c9b50526018438a885b082a1c5442d8ad313f60ec40eb804301b626d4149806101d226bc09786e703b603dc582895d008e04ec138872281ef1c5442d812f0f462d7c38a886b10b6294c54989fb00c203a44d78ad303ae010c03180fb01ee1b9c50689b50f7649cc4c091068f471c5442d837d136a0a4c32085d728de38f49aa876f0f46046431c471595a226d414980610e2a2dcc3a5800d1fa2441a3a5c64b122e23ac364916d190200b4308874b253d1c565c1886310ca0df45688467136a0a4c03080e9135e3e2c38b89790c9e441ca36871516ba266c1df834127f20d5a4cdc3a5062a2a3c5048a4f08ce2c0ca76833b081a32fa38ac64f0bae119438a899b160526d603080e9135e0df43dd85c31186231c2e385cd239626d45688b5d017219040978a211fb625e42329107219a42ea510c64127224e746f3946d0a0227363d19412936b018407489af0b8e472c2e688c71186170c3dd885b13f62b4c5af8641220e08ac1d590b8935f2dac42d8b6885270a4c883497996d21b9c6354293a39601844d789b512f2246414949b590b651b24bcd1cb135e216c5688b3f2a1a2ad403080e905260f0478b842111d63ba43288f7885270df48e589af10b62b4459f950d156a01840748fdb12f209842328293025d26be06d8a4092f325e406d8c4c92f3472c03080e910b6293c5048a8f16d22d7456883a5176e4d6458187bf025e424482749738d224f1a371c9fb16d62dd45af90591609006e5a08b3f158a006c15b8ade839f2b345b98da715cd037e2e68e0080c3037c0309393109a1eec5c18b87039e2dcc17791cb013600343718ab50c4e394459646e38136003459f84d715a22a3c5048a4f00861edc5ae85df0dfe462c90e41cf970601844318865170e2cfc5478a09149e213402093930e2e424447a868f298a45a42ec8b5d0c121bb447288df0c9e47fcac28fdb11ee0fe43938989039a0abc95f4061a726018406f8b87039e2ad45b486e31f5623d2371cb831efa18a48e541cf96d23c345b988f50d362d3c00580b91606354c5ae40df81be534a03cc6e3231201e206fc7bb10b62b4c99b8aec80c325cca698fdb0f7625cc9c9897913f62d045698b6b0762010c869886b10d227ec5498a0d14a623d40308c090d421a7c49e8bbd12ca2e740e780de92f3216c4b9cb83170e2cb45d38aea921b2c9c34a8b329177061c74748838c960bbc47647398682486439c479d9656342458047398bb238f48c18a0f02ea177434590e700263dbc756400f922e003a340c6450bc2487431c870726f918be4388814894b12948ae86870d16165400944a582e62f4a23ec8cf0c110c261d28309088246c220ac0db11750ea6665862e871703246ea4375a2be409a1b7c04b0019041e06e8005020d0d3699a809a84db1a54696424f9aa62b8a099c09d15de0dd455e409d87862b6456e951b157a093c04e8ae329f604cc42b836f15ca0e2c883876d1e0609b4006809b0bda1904280834d19ae2942136cf03065a08e432288eb122e09b4578438b878625cc1c5864116210de604d800c86df2b741e1824f15b22af4a8d809d15c604cca7d8aa10cb60dbc576801f12e60e2c578864115ce3cbc20a8ae086df2b8c56f879313c2289c444886306f202e41b78ae686f3196c5718adf0f2627845138ae10aa20dbc573864511d6245c8fb8af086df1f842d784a4813b2a8404e8ae115422b6456e80fd12ba2b9c031864b052a2b9457690a51399027656c8add01fa17ac0318ae501360274006424f86de009c5728ae1157a2b6457483c315422b7c34084d715c6093c32285f115cd093e01388ed11d61f9c490801f049d0dbe56c8abd15ba546c574824315422b7c3408ae30c8202d468680f329f60dba1bacadd15b226d493e41338786) (ReplayFast.packedGroup 6 0x321c31c41658eda1ee4969838881ef03dc5b540ab8a9217b2011c4c90c21000e0038165030a2b5420388f92bf20a6479b8331095602ac011840711f21a142b2877f11920afc4a889910e2e0d7c2f7812d0412197c00182b3051d08260558685057e101c47c8565004612ac11e879082cb08ac05541078232031a055c331080e0d8c47c818f004235240c281070bde02ac0b280dd075e0eac56a4165880e23e4342856509560cc44af896512e224f415a915307ae112432f8164820f0cc4203836311f2063c3428565004235240c284ab1192041c1d780cb14ae468caca410786621a1408d87ed080e041c1b141b1875a0a62083c40711f2063c3428565004212ac1989067130224f44a8897712ca2644083828f0d36483c20388f90d0a0cc42f780d1119205940d8948126ee1014104423d880e23e43428331047a1dfc46442b3880e351a10fca5714222e7a03ec8b711721ecc3d885b7043e01f412a423d8cbe3c3c10093b2830b012c003823d030a0acc490864b1586338c1d5839307962bd2159c007047a0a54490864b080e0cc4005902d088e0d7c0648ec119c6101c1988447181630942558abf14462b3c5658eed088a1d94a4082b3040240dc34f883911f9111e2058abf072a2a7a202c07502c908f6313823d0d621ccc49186270d621ccc2028027080e23c4223876d23011cce478946a888f0cc42038405004e1d1c35884470c4e101c47883c90d0a460440e88710e651d1e313823d080a009c20388f107921a1440e86b123022d443b6887112461f94399c7811029189e313823d080a009c3588b510fca41ac555873307562b1a313c23d080a009c3588627124a0cc420388e9088f1f944fd844715a5189e1c783c10e6508f62028027030a23c41e4823d16461ac459787e51242189c477838f19c62b0a313c6450ca24152202c18511e210145228e52880b22cc3138405071e1cce203833106be302c671903529dd10163a38905124a1ac4771840716a21ccc5068a530d3610124a7c3c10ca223aa482c90520d61f943588b6a920b2d242038331155e111c56548b391e240947294747880e23c43a38a05169a292c5b389051e8a101647e8825107220ec2558407066240544c0875f0efe40dc147840524891d1e0c2840706620ffc3ad88c913921ccc5a48e8704561f0c7f083628e67171c5a88e531246171c20388f106620f24812865f07aa10d4a778a990e6635241d58aaa830b0cc467e8ba5103a10e4a40827f1166046c4a78fd126ee06142b2915309560f243a3865b13ba04b438b91ae858723b4161860a8e8f33f45d2881d0872520413f88b3023618bc9bb846706620f243a38b171775253e23384070bd6279c3a380270c5f1db431748b38662101c4598ba716a2253c4fd48b3974a33f42b2843926ee061419891530956101ca4088b3004225344b18949014e032434785eb1d6e03741d38c0b04021dfc4178a5317ce2d7a459c35f074e2e9c4fd44ab895629cc04b8095080e10e423944ab895629ec4598a9700962dcc4c78c0a96e7001c491800b14d640b41ca8a5e962f1d6c32f88c89167365c53b44ab9ca61a9454384ab152e2c5c06480d714be298c6718fd1071e22cc5394b17880e0cc41b1898f8456298a255ca630d361a14469806f00da01342038331075a12ac1af948126ee03442f78165119225dc4c78208895312a47554b15923e3dc236ec06900ca1b72589c73b15112c369448c4f21c636945ff4ac182ea0fd2374c5ed07e903be07880ef2a9a03b41c346e5a0ee2f1c773868a8b4f169c37287208a6b1ba429a4aa5abb6241a0b4d077034a06840b48549018d2a3e089838d1d9a094c5478012953b529ca43838695231ad40b9870319e52a3e32389d702a5188e3b68645122e23ac468862306e614048864a8981c6183253cc0190eea1bca537d07702ea1a2cae884a494db2f3c1bc4a699ce229843738d7507fe2d9a530cb6b0dce2dd252ac0eb16e927464fd8b5116d627445af4a4f9e762d1a526c5ed11a10c6e3f28ea285bb0b7441c883b129a25444cc831b082238e48bd8938945f176c305860901ce2ea494e407b8eda193c35f85d90f4e01ec1a69145175253d425b85ec944345a475b8a09827e34324dac1db076204e24d7c6411d6a02d2135c5d70c820ed431c81c704d5266e071860a8cef38f41a08f9302d60a9437993eb0ced25e60f4952490b707a480847cd838200523d1c34106991cce1e081f1093e126c98982cd00d606844594715924a08e2379c8151032165c2a546779dfa144217dc3ef24aa4ef417d87b28a731ccc013451187de116c22c8012882b0d9c57494fb179a2af21beccdb26dd08365ac8aff16ca037c57341d78762010c3f081db0b5e04ec7f387cd01923562098c3bf08c104be2eb86411d6e04c4306406180c227ec1068b8b01d226bc0eb8b050a2201841068b8b008e271409780e906fa03ac8e5437d80c208345c5804703ae036c149d0c118b624641e141d783ae01841068b8b13f603a44d78047185a3f6c1499029240e04ba0ebc06115a6011c1068b8b052640a409780e9135e1a4c34b868f220e27ec6168fdb03b60df45af8eb71a36075a1bec061041a2e2c07489af170621a443589fb1526283452985cd044625544a48ccb1efd0a4e883806101b629b2106d10700c22e0c665933715a5)) (q (ReplayFast.packedGroup 6 0x46fc2d38c1b15bd2a5e5b38d0116712a4e7e78b5916ae2d1c348908a9123224459b493b927625da50dc40f14352a1e57185cd15c92a0e3ad8b5a94ff24941e081f10065087e29593a110be087a53dc931129129de5558b4722222cd2539c0fd242e018c5724a6b92aa2522533cef5140a2d345958a43159d298e5318ae315ca45545704a63865e3bd474b4a5f95c62b944f58ade822f1d8c08b479f803e1e7c52bcb6326b62b8a3cfc01f0f3e4d6c5728ae92c1a5254825479f97022dbc74d8af08f330ffc567479596b62d9c6a98ab2843f090c3cc8f070f3e230c46289ab13f22cdc556839f06d23ddc3ca844b01ea292a023c047043d220602390008abf011c44040318062011c2af47b7808e00c43db42dd8062011c16e40798062011c03c463b8062011c31d40d3808e00c406940af808e02ba0dac031008e06d2117c031008e08ba418c0471061294e0238d3c949700c40238c04913b011c018889c948f00c40238f8e83ab00c402381d4948b011c0188f4e9487011c0188bb6835700c402381aa8df700c402386fa947f011c0188bc49477011c9904a398062358251bc0312055250e0238942862700c40238312933b011c4ce448d808e1232515c031008e55ba513c031008e40da511c0312345287e018804723d9263e0188f0e831300c40c440538062011c02949898062011c5dc4371808e0dc24b1c031008e2622096c0470259257e0188ea6860b00c4182493b806224ea49ac031126924e60188938926300c4498495d8062011c5ce49598062011c4ac4955808e00c44aa493d808e24f24a8c04712a1015e0238056929b011c4a64957808e2ef24a4c047129124160238bdc91fb39c436793ed12ba2f0a459c95d1541228eaa88b289127061400647c7aaaa2dec3e38b3e91232c844ae8aa88fbf38345be959d13f51e461a28d1721b51e1e37a86648f03324c8a8477f979a2e023aacae3164a33f45b1474795d22b3c3ce8b808e67079c490865102aa23bc45181c70ea9197e6d8862796aa3264911878c8bdf046c47a45399b8615b453c451f917a4b74192411f8712047c1c244778c121bc426f4449a88a2c721ebc7e711d10f2e5958ac32cc22cb21d6c81b0b2a4f7a176c2ed26c63852176c81b0b2a1c449ef8089003209520a2cf61227100de4b78638806b0bb46e9403389420b3c95f4031944600c452b80330fc628da019c477006328dc01a8033147e00c401b83ad0dea1bb45218a471c62132428f853902890eb601983cb147d05160198a3f006a11245258a53052a0f5a01ac033147e0eb451d4033944628dc3ed8033143e289c1d58e28806711245258035006611945158a27065e051451145398fc2288a255c70518f511de46a8a56889300d401b8c730f8228da202c0270c96245c29c43d7948e1bb41e5c033006e187a1d6c6131b550de65a3869116b10afea058ae6856b0a9414e816f02ce14fc03542b38112022c28893bc84f709ec41f891d121221c441f876d102624745f28bea84f720fc48e8909003e108458e8889179209bc48e8f7116a6171c8958aee84df2dac00f8b6c847b496474e4221830a0de404ace4d174e2912049cb63147242045aa40718d5a3fa2037c4211eb901b63639016805f232c0174051810601aa023ca63008e024a027c341252901362eb864f216e09bc0de87f6808f01b4037804f00e2013402880471d1e025454d801f1f822a4a04ac095152601b4037804f00e2013402880471f823a3a04ac22114e6248c036806f009e01c40268051008e3a3c04a8a6714ee1f3c818959f0992420c4d78a5f1bda29ea110c2b314cd084610882308133248c77140978a021a02049cd67152d011e53380471fca2a5a023c0471536007c549823d04f5011e11e8a67009e01c4028806f009a01b45df8093012a20941598a73008e088404b87e512463dcc86082b4812f08f404b80990759088653382bf150e08f411087e5079629da110c23d14ce013c038805100de01340368bbf104a0acc53982bf150e29fc1108a7b008e025c04c854d14be0eb404980951a7218c21e5c04f00e20144037804d00da2efc9ed8a92857f013c038805100de0134036823d177e209402382b314e6025c04c82bf075b2a4c0308892808f08f41598a73071e0e4c1d58a6b14be011c4f78a86808f088453d854d17661eec0238a771a422a4a15fc7e5012602548358295056b297c6318a7a856710441d2847684f7013c038805100de01340368bbf1112018404b8099103e224a11ec27b1536025c04c823d152620bc3ea889684ef255c4b7423d94ce08f413b828f846e3a8a13bc22b012e024c13b87db14ed09ee11e828f152e0acc539827b074a299a13dc27b15261f5469a42b3a40a3f4c0398345078229ec5438a8314ce26cc52f428f856609ec3ef8a9284f708f400f8a970fb209ec48e8e8514e509ee3b68871107e205440988b9116e12bc1768569064a2fac7ae423d847a09ec15a8a97051e01cc48b8a73070232148668a66856b08f4159c3ad14cd0a3e5338a8704f608f404c839307560e945358a5f14e611947e9834514fe29ec8278a8284f72a6c13d8d69152d09ee3dd809701321f94549882f112d08f63dd8097012609ec85e8a970fca2a4c3dd907b14ee1db404b8093013240c4290878709ce1ee442b889084131db428087b90c6a) (q (ReplayFast.packedGroup 6 0x38f45268afd072642cc20b8881155e010c2908fe709ce13245db853f179a2d5c7e78d21229221944b1488196de0ffc5b3876d167220bc731862516921c5c327854d07322d5c2808209076a0bb63d482ec873316bc44486ed1a42215c1398da90c1106b63128b4900fe2dbc10885af15ca119c4178e630e2e2b2c4fe8f1f0b86175c1338b571a42389c432861b20ce47ac79f872712c606b4440435790c62572108c8890e2e2ef4565407f8c4a2d24565807f1fa62da440f89a1167101fe7318acb164e01fc57e839904222b941158357155e32c459c489f86821db43be8c51108e09441528d2e86af0d04444862516921c5c565864f02620efc0928b571f161f9c86b835718ce2da4079810f178a05921cccacb074a2b92108c89f001a2b2c593831513962b9203fc36715962c9c1cc8bbf087e48ac5b4876d062a22243128b4900fe33c4423846f07f227fc999829d025649541948211116501fe5658b27073210fc5938acb24562da418a8625169225842378aaf07f2193c48795cd108a039c03f462595ca18945e98afd11a609bc565822b0726398c6618bd315fa2b2c57288d30c4a09bc38b801f13fe2ee459389fd14852ee64698919177118963128b5716de3b0c720462596de17ac38b90250c4a2dbc2f58717204a2f745e48b6a97bb2f4c2f58afd1246420c33a4bd792461f947b98be08c4b1894572425f89ae097a5e9cbd315ca2ce42f58acb2a1a350c5574bd38e2e2b2c46989fd16ae3f3c59c84d70fb62f4c137801f0b5e2b944ff822b04e22c9c1d290071b72034472a883114461e325e9c4d71c822dba5e7c81d1bf90d0e8b483431d6d2f362eb864122d23e0436d4bc998da2ce25e2c4e7181d2efe5b3885f15961f2457e92090486399c93b49b581e626d24e1d02519f90c26184882b138625525decb6916ca2dac03087e128312ee65b6826f16ca3c5c40e8bb916d22ce44d08aca9773282c78b88a7089e2bf4210801f1fa63d24423819f257e0f0433a4bb79f2217b25d9cbeb28192e8637086891f9d2e7e48c902c94b303f472d8a58973b310c1c791e28687417c686411f8686047a5c8c0ed0232469a5b9c5771dd609aa014ceb722d203240148d0c962f46ac388451b8bae146a558c0691e312a663b68a908f2f1e5c57f4a9190f6206a519c8ff28be2ea2459c90f05ae33c210ac08d11a208540ef4851955a2c946bc8b3690172bb456e8aa115be2b943738d788f2f2bd45828aa328ca35e457b45bb8b762b7217dc2fb054a0b2c42846e5805e4bf2338d4212b6d16ee56c88b315c516165588b5915fe03f4864453d95521f4c4fd402f82d6175c128802e892b39747ac91990b750ea659b87cf16b50dee473892123090bae076837b018d0b1607381a682e31d8c42f87970b0a37120b4c1750dc902160308084825b0d041628012822b06440964109875205a400c81730bb2045447886bf01d2042467986e50a7a4ae41758a99253e212c4874115875204540b48019152205cc04485d902e2125440581c9037a071c95c8301065a19c447e86e50c1123f634785ef0736125c30392c68ce305a400c83a902e602244058171092a4ae408a8a910bb2193c1cd867103ca0422338c3a902d2022c2ec86711c8e183c54c80650a4d202e0448173075205c424a8115152205a400c808b0bb233cc346868f1c8e131471e8c51065a17bc24bcaf107362ccc58483910c9e183406493a906c112562ec8b191a160ed20b8c171075305a42ec8c190a921dcc0849289053a507416a91aa82e305a400c8173011205c41a082c588b60c020b8c11502e1079634785ee82e305c45c788d882e32e345189544822b05a400c8a9102e602242ec845310160c044668115068233ccaa18d0b0d1e1afc35e841d269e0b2c162849703ca06e40b8863d092a126432c892311be0ea224ac38f092a28cc4728f59075349ac1d4449788a605cc08a8cf30d7a4d3caa182c510161afc04585d90d1a391c20e868f02d200640e59011092e0e3c0a3817111c628ca0a3c147027e183208ac80b08a605a400c81730bb206f408a81090dca14f4307860915324a8c9a78065058a149c0a58496822b05a400c880b257206f4229817301120c044668a910d1e1afc94486bd083a4d3c16582c5202208540de8497071e1c2c044811511fa28ce46c8f9491fb5494491908c822b022c08a88fd12460ea673883a927d923f649487e91465202e229816902e617642a4810924ce4a2414e934e82d305cc0b48cf30d7e2a442f6954321c6114c5b9892b162e0a7415982cd00b2116c0e285d90d1a3c7c46880c70eda202c30180e30fd222e431b88fd1b312dce0b9816919e61afcaa185ed21c6114c58b829d05660fe4548845b038a1a3c2ec8f1f018e180c07188f9230905a658b85ed0bb207240e38c4f02d2042258bc5d90bda022c70d81c902e60fdca7e8468810b02145c24a9b9a8e2e320b4c17307e2438c2a094cb02d201aa54cc0190112176494482a90212183c8d5853d253e06849518432952f490c1c4482da0ee05d4345482b905a20ac4a444a58cda19a44c7869712990e861d08ad528522c1a1cac5d9094906261ca832f1eee09b447c81890896091c1b449d98c9e2aa455889d90d2a17343778f3f04da42846324619927225622d3cfcf1dea2a4c46480db2892359430c8a970d22) (ReplayFast.packedGroup 6 0xa946e0428f831a0efc098864f27a60a3c2328b63100a0d0463b804f01e61e941a6833b80c60452147c18d0016193c9e993831702193c9e98b8b077e13e4027418d95ae2c240c68b8104860a3c8168923192a2e2a147cfb3031b0a3c5848ad70fca2bc45c5818d1196233c2ec816b0bb633845c3840116660c549a6833b054a0fe492a8f0508db10b49ef4401851e1f940c685c3161217642eb913116c62e2c5a287bb15ae049c2338f7d16f2312c71386ef0ef246244af8726831b2c24578832f15ae0e4c9d4828f0f76193c236902d0e2a2c7c85c835d06c21d6464c818d08022932236cb0915e20cbc56b8393051e1f945c593a90c9e2ccc4d68315269a1db419d8a4d081e10063f28b8b0f76285485c836111860324305860d0d1e13247488df50f52207441882090082288c08a9131014e199a147cb0915ae193c2a6846116661bf41c78af127520cbc1478b630bae142c5c08b450fb642e47e8875908022c7a147cb0908c22bc4197838f0a9a1bf456b877f08c2193c58488e70a9a0e3c3998b8b124208e458f8ad716662bc4197828f16de17643099355092e42fc27d80f30bda038c236428f9bba412c6988b81051e3262399cb0915e20cbc37e8b3315ae28544448315126e24b44d68fb30676103c39981150b9a34c482590bf04761d7c0808c751262215c4188eee8e671db471886b50bb20424a2c8a4d096a2fc2150c2a117151cae5bc90251aea3832283c7e11fce141c706471989ce3e6a31dc54b102d0bd617a8e1489371f9c860425d84ba126a13ccad715e24ea41d58278857f0afc2b094172aba1c64ad145618ac2003400182be8ac33f3c17c86e10136444c2ec829d0c764d1c1ff93451246158231dc76d149a152454882b911610be617c8fce81b3034406c8a7a85f32c3c451809b0c760afc17c955c8c7717643708f1f141e1a3c67e82be85f3568c08d82f88ac304242ec91131e3e305c421829d2b1a261c40b8ac12232569a28fc9b91a422b1227ecb3b18722dc223dcfd308f62c5462384fd084202ac28f8b7717122d0c5bf8b6d10be1b9c706868f255e4caa28fc47b11a902ae2ec86bf2b9a05b487680ab072913f66238fd3279a11ee7e98c471b390c6e14e941d0de649642a28b1719fd0b7627e8ef68047032401142a78da6315214dc6d3151205ee3688cf10d7e4a7c0bd8d3e84df1b4467886bf053629e2108c8cb0c1506fe42c8dc5138e4364447863b0aad04964848ee91ef1045608a800d1596234c092826f16de06fc5938ae504560cc41d286de837f2b9408a800d11a604941378b6f080e0cc4565805f16ca19d457e8dfb075627bc5574125911227fc08ac05f16ca2b2c0928b6f06362b9408a81bf164e08445d38b6b12420b74869881d054e116c22c8c17002616dcad3851e854f06fc593805f16ca04945b78ae515962e9c5b582dd21a6207449082110682045477e831b054e158423d806b053a438c3948a7912de21d4897447b824a2dbc0df8b2706362b2c02f8b6515ca2e9c5b5892105ba434c40e811504220a9c2b08b39045627f40cb94cb0bba095c54583bf13122aba153c341059a509c21981970bb906fe08a83f915962b94115812516de017c5b28925083a06fc5b58e63105e42cc1c783ab07262abc57e804f089e4aec66f41bf822a107c951805f16ca24941fc8ae506362b2c0df82a7091211ec80c8ed70fca19d41908257009e2bf233ac22b065e0e4c1ae447b9f162ce45658c17114a1ccc33f8aaf2a1a2d22153c8410b7224945658ae504564e1c4608c1703d21cac24f83c111ca01b415341bfa5462104229845108f6305c42d411595ca04945b7805f16ca2b2c08a81bf15fa0844440881d19d62d9c3f2829520d619d2440c12516de2b940df8211063622044598451054632b2440c12516de2b940df821100be2d9408a89210636305c438845303d22d9c24e8303110122ce18d8115024a2dbc57281bf0422017c5b2892110b60c0c4408b670fca1db414a8bd700f922065728acb037e2bf41c982dd0456090c13a485ba70e16dc2dc885b002518960348323053a29e49e041bf80be2d9408a82dd12422b2c572831b024a2dbc13b8b27074a1044869881d037e10d422d8459182e004c2db901b117906fe1a089211e0a0fbc1f8829d05463cb42b08257071a06fc60b8c6f002515863f2887111710456572812516de017c5b28b6b174e2c9c492811504ef0ef463b844f04ee4b8a08ac12516de2b94565822b16d620bc7318afd072642cc20b805f13fa2ce46fb91eb022a23d218dcae5024a2da45b78acb266e0b762b08aca824b017c5b28acb11a609bc0078ae521ae2da202fc71700be2c3a057c40300ff358c057405f824a2b943128b4900fe2dac59c8acb124640b455780430fb6234c1378b6f13fa08ac1d58881232e09e413e805f046e0b74675831b16cd22065658b390fb6234c1378b6f266e2da2092c8d300fe09bc5b78acb164e2b941088125244a434c2b0c7db167108465938acb1a122bf2092c8d300fe09bc3128b4906823e4c5658b2715ca0e941158b6f0e2e2ce43ed90d3103a1df433b8b670eea06b45ab8641024a14c405a41ad88221bb42b0407f80fe2dbc0d68b27174e2b920d6c88913fe2b2c572822b00fe2dbc1ff8b67105e398c3128b490e2e27f459c85af04221db40d6816b18a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc21082768067404c40e800f0e96007c0a78033065e09e20a7cb0516062bdc57c87d3090900ce8098139122e007c0a7838f0c2a23ac2108d270e8600ca0a7c917007e1d2c0a7828f1de9053e48b803f022a003c3a5827d029e3dac575414f8e96003c13e8917007e045400f82a1029e2d02150c1391ed62ad4a868ad084fb09f4591428f803e04e448b89c50c8a04743f388eb26aa0f0c453829f086a1144966828e847f00a4132823e851f1914717863884cb0d1408a8073001a04e400f82650172192c0058eb9051e2a845718b9d15b10a3e00f828f0b9a23243ae8b03173a2ad2147cb5d25522d7a132c01f00e60994ad4427d80e61cfa132c0730272007c1328ab5156e0d5429e8a8484cb007c039826516822b7c0a7c14f167d09961a281150b8e007c03984d704ca09e636b8aea847f003400f93808273245c00f865101b623ac1c783c102722b0c56e822b21ae2cb44e0800f07f235240064139803e036c48b94670ca223ac1e0838f0f7e19f43dd8139001e404c3a58061003620748fe8db709ae1cf209cc917003e00347d48a29157a208418a86bb15d503fe0b783f08127136434c8dae80f31a742fb81810ccd00a603c809306822bc409c93a9047e00a4285815a81272bc403c8139077e3e2c9d4823f00520cdc324811321322e6485a83892c064772014c0ff012600a45aa8b4516c644c46f190811702139c9b2423f968a2b5c3ed802916aa024c08a85c7244628545c58bdf0f1a465c66a876101b217e209cc02916aa024c08a85c724462aec1328af081ff2b5c9d48b450fb62e1c014865e812700a456b809b001a2bc47f88093124a00a403c8c85260d024e0148b1080f300a4049809b001a03fc03c86510471024e07f80790ca219249a4802916c62d1456b87db16aa024c6f184e7170204e43f293a920da189a09cc72b171503fe56b80ff161200a45aa8b45142a1f6c578822b027208fc599862704f2290c5c542798fca3a8c11b83931a6d08fe07f8079078208fc49187e511dd08fe014823f013601e45c58b45005210f4395423f95e203fc03c800d1fa22ccc0c6c3c1001a1c5451488ee827308ac1c9802919862d5207fc029269501e65848abb00522d5456b8e3f15e100a65a2818d01fe1904014807902720d0c0e391850d8e153c2738b8116121d6c98241c796e626ba0c6c029161204e45c0875b263a2d8a014c139170200a45bc93a9168a2b5c0c68b6305021324718811522623a0a0c6c02916f22b5c09c93a90c9603fc67b8b8080ff334c14e8175102e17742a38012805301fc5b1864100f24f4c56b8b3301fe2aec5a2804300521b844da8bfe805303fc55d807900fe2d8c32093d316661c5c56b83b1137604e4785802882ef02d47c9853080ff04e45c0875b01fe2aec50a86130dda2d14a9b87c108062b5c021807e82732b5c09c87db168904e603c82950fca03fc55d81391612392459989bb15e24ea47e88b1f02ee19042eb818d168a1e342648d1b0c1905de09c8b0900f22bc43f28e4916663f4458f802f02ee06363ac8e3c82ef03fc55d8079052a2de409c8b090fca39244dd93a915e24d245a2802f0f1a132466680c91e16183a09cc36702ee04e4578417780f20a543f280ff06f619041cd4139845603fc55d80790fca248c8608b4500862aec5b180fd065e0e7c1b3813904fa0d7468193d480f301e45998b8b1c1e2b5c07f8abb168a4ea4658407980f206340bb83bd18b6071c28092d70f5603b41c241c781fe063403c8177077a316c3208c2315762d1405c8b8b1c1e175c67f8639038e08fc5ed81190ede09e4009871104a6179410486b684f31dbc56b804329c208dc13c423f88aa31f422b887b2a2105de56b80ff161201e405c8b451716383c2eb8641269a05dc084871904d618e435e926f1d6d05de578832f27522b5c07f8abb073e2e2c03c8b4501722de41b08d750192427475b407981fe2aec5b1807915ae05dc0058b0915e24ea420580fd065e0d840649125067505de0c6840100f2192c5b180ff15762c244d680fd00c642945b7407995ae4d245c580ff02ee4d245b1818d01fe2aec469807910ae02143b6823f0bb20a3c584839f01fa396458f8109149a1524748881b05462a02147c7a3161d08fe5b18b79022a08fc58483bd235a03cc63b8b0e847f2d8c08a80ff157641645bc407981fe2aec03c8b0901fa0e7c5c587d516f217ac50a861f0c36436430b88c3118e17442e7823f04763ddc49a893112ba268c9d484ef09b61e3203ccb8b0faa03fc55d8b79031a28545a28c4b00f217646258b8b0faa2de455d8fe71f36348426484e7272629440944079822a173444a8e2706220c2c03c418da7ae2b5c0c68b8b01fe2aec49f80b916f2312c5348506831b2e2c5c087bd21a2063473880b92c5d06365c08717054219040c687e71c7506365c08717054203fc5c583430d7a18b413540ff831a0efc81d828f092e142c1a084f901fe24b4411881d110503fe0c683bf092e40ec285834109f2176471e857f02262d8c5c081310c9e2484a9b8737269203fc5c38f9323062a22285d34d12424dea27cc497031a40ec1df81310c9e13e42eb90b51732044c84c85990712072464844f9822a2e045b185cd168a1f9c490925b16f1125e147818d02621f942328401900a41441a0877d0eda274c6458c51069a) (ReplayFast.packedGroup 6 0x29411381ed027223c45678ba71992434c5be881d03e6232c33b4139844e029432588f10272248447388eb03ce07b40c2800d06823e4c0f988cb02d619dc1528cd3113222a41d686cb0326260a0f9c3411f2607b44908c850c9638f423b86c70d9649a49018cd3053a18348af83f707ea116c1668c170e51079e09c80a50c962484475839b03ce33f43478a2083cf029411381390c960e6c0f38115124223ac1c78cc911e2088419781f30d1e3a643aa4221957e279457b8c93147a434c115883919fa1a844a486df13020cd48cb893083e7192c05980210f3d079e325892111ce0bbc9f08cd28273029432588f1017207cc6cc90cd02721ad40f341f3814a089c47880b927da4f5c11f81ed8d6a38c489285d90e7252920f3c8f127da234c08a85cd217e309c4a14145888611c209cc411087e02cc5068df913b902ce9ad89430192170c30540a58096009c5a480a50d3e1a845a68b23082227d456394ef19920e9451e8b35127a25944c48a70814b012c67e8b22813b2fa471b4097814a0daa04ac8cb0c7218dc3828dd08127205491788bc80fb079c08781548097027404b80950096024c490807d022a1a6c7298cfd13ce00341fc827728e5027604b81150d3607ca04bc0950096024c49085eb004e026c60887e5001a19141aa809d023657b204ac07d0096024c38b85eb11e2025404b809b001a201432281ed10f21bfc059937307021404094811b1e3a394406b8aa6812f045404b86291681025e79c8114812b01f42f588f1004e045495292310b8e035c6d0407d8126012c642892104c2036c47883111009012e0498095124a253c03e8093012a17ac38b81390096003404d811506261a6c32281ed18be1f9c04b897f0bdd04e62f581390b8a1544571809b0166003209ccaa115be2bb441789e1199617ac6da869b022a026c00680b30f6e10a203ec09508ce04e40a283c9022a1a6c2e38c0913ce0b0403e822113c22a8441c9293133908862f58e011851053e2b185f480fb024c09c81151812207434d85ef012a24943ac807d0eb644ea03ecc110fca21c4322807c828b045434d85c7001a394c18741398bd6024c04a8925004e026c60887e5001a191404e811b1d721a1488590e915c502763b688711d4641b42578dbd234a16c204ac5eb01260254490809d1ebe191419d81150b26009a04ec093012a027447885eb1eae009c3a381150b8e1a6c0a788f8812b027447885eb04d204e447885eb0129027647885eb013a09a441783c5013657b4006409d81262b6456e8adf028a17ac38b822110ae02743288f57004e2ba4b068abd2a360454531869b081207b400691171e3e139c90e8639247e579447a82a30ee6213a110c09312422b6456e85eb04422a847af864506762b8c536811484433d5c18e414581260e7c0a28ad904423d5c5748edd24422af2110c5eb04f1051647885eb028a0884134414581260e7c08d85eb1eae009c7328cc9022a331c869814518010e7e2f58093073e0cec08a80270136003409983c3009628a49df439f812617ac322839b073e1a6c08a809b001a012c099439f91e217ac7268268873724847af437b81b64e821b9c7e1259d0d564928c2a8677196c19d8add15c62a845398ad886770cec2f48aa686771a6c2f48d0716490c4e08a85eb0c522742188c5eb013618a408a430b974e2c92150c3bd089e09dc1c38385083e25bca6585dd04ad0a3e78282a504fb1f341fa41b587262b0a0a2c32f157d03369fd89fa8127024c0a281b5047217ac006809b022a248c7d282768127033404985eb028a23c4402809b04fa0452049c14511e20a3c049815b125a47ec587428f828a033435283370bde1db471e8c1e812717ac0138115019a024c5a080cd0bd6009c08a86e70d4a383407541d183a225520c0c11501d6251c37389b32675029e053818102c5051606686a5036a051408a828f0542033437385c708ce1a9447a88f90cca199c2ac818305823aec4f88b3d12a21d6c4cf88c91a760cbc20d428f819a051408a81b50d4a0a3c13e42a19d762bda147c9230fca23d42f7881d10e23a8c45b8de522320954109881684fb3e144b941b5819a1a9413e81b5022909f62f588f9013651420dac6a511f23aec590841115bd053e3ad84111c022bd2066c0cd028b17ac58841398136224a066c1150d36171c6da8b3a81271a6c444852b0dce5334373869b0b8e217c7068aa9158a17d42fb8767106a1c7406681b480672b9c6d18ade805b066c0fd40118052245c09c8033029e09f4147802d15be003421c84670272245c4f08aa115c21f4c26b814515c617141118e270022045437a8079150a2bac4e0809307f20e040cec31308dd004609c8aa108ce245c00f86b9080a03a46c186d51da62ea40cb819d0542437c83b876d0e021c0c33d801085433b9434586e10a9236fc0948ad8828b245c32288eb027204744e28467003e027455e87e702a648ac5758bcb0eda188c1b98144851f09f4014801f15d909f60a78029001a007c025423f93d604520a7c0290e96003c019801f047e09f40a7827884fb007c007874b2b5108fe00f806116822cfcaa08ac4829f00a40a781392026207400784d7047e3e7c55a423faa1a33e43ae8ad0829f007c66540338052245c00f823f001e404c3a5881d006600fc5908b2f165a1f4c2428b22807f)) (q (ReplayFast.packedGroup 6 0x3a24683426195ea2afc01185ad1545096e0c68b09008a06b64448aff157e008c57b82610f2d06360228aff013a2afc3ea882f15ee012c57c81a913ca3484786886310ca04544aa810906e22bca022caff013a2c1400f8b0900962be411c800d02122bf4582801f16121a540258af90e9206b4022409d813a2c140c6825b15f2012c5848011068a2bfc74482fc84b7063404e8b05157e008c55189e515ee1f8456c840b04d220bc115825b15fe42cc20b841904ee132426a826f129205ac0fe82e3099a24c2171c33504f3032c1b04277957e1f844178df484df192c941425b813a063457b8269157e008c2058ad9160a338c00687e11546010c38b85af1fce148426484e704de5194706825b0d2a1db408a85d914a22932137c6410bae362c31c426995b22c1455f8b0912323dc474f426192323dc4581930b1341096e5828abf27b62c0a0c6c09d031a07d60088af5160a2e9c56c418d831a2be404e8b05157e2bfc57a802315462bdc3cb85d703ad063604e8aff160a2afc0118aa304be2bda04ec023003e1f947848b0900962be43a4876d1d4641b417a81ad0786316c04e8be3031906b63f28ea305ea41b43b68eb50c8202742d8418d803e2b642708b0881571afc0558901187d01ee0258af880472b6403d8af50482193c13081ad031a07d456c807b15ea248c582802311c209043278c43161209844178af71efa2bfc3dd915904b62bec1cc85d909c9096e7be864f0bae504c12d850104120bb431a426184822b6403d8af503ea248c01188e10c9e310c6cc41ad83ea008c470824115b201ec57a89230c9e310c57b8f7d15fe2c1458487bb28362c0a03dd0cd157e008c3dd81f50482193c03d822b1612434c5d3881d1f7a2c1449087e515fe2c040d68af680470904327802311d901ee55f81f5003e0bec8668467160a0c5413087d5122e2bfc120864f15ee1f9c2d7876d00f6225442b933319e228bc2f68c51054a11b476a41f595ee0904816864f15b22afc475838f15ea07d4584801f160a0c5486b8b03021a0982123c01f0fcd07d6120864f11ce1eec56c902d15ea2afc869881d04d21f9c0fa822b160209bc57f88eb071e06b60d6823915f600342eb8f1f107a04540208247176a2a22134c2410c9e2b648168af504d2239a137c2410c9e2b648168af511ce004409c82698fca2e9c082424195f2012c584801f160a004457f8af70b5e090474491650e41098657a82e315b1090657c804b002209e456c402387822bd456c864f11ce008c584826104d2090434783c1008909a6490826884c32b641e08af500462c241308269974e2c12011c64f11ce19f401186bf05d1008e33e864f11ce007c56c8abf05f609dc58287d504560e3c13483f91206427c011836484d3193c56c83c115ea2afc00f82fb160a1f54115838f121e1a3c678826f046205ac1878311160209a43ad800d21720a74196867127790c46487826f02d61b44678864f0cfa1db4468831b2a72137c544430f8cfa2bf400f8b0515fe2bec8df8af685f73a7c58242779202193c1e08a33108a232c467816b04ee0bec46e42418c9e239c1e082e9048224b2174c64f0bb2182c0748a33187e038c78f879085c72bcc7d489ca84f3026c0038af284ef2c0400f8b0511e2004457f88e712322bd455f885f062a1f246bd8af684d3007c58286eb15b1098600f8b0900962be43278afd090e239c490826115fd090600f8b0900962be4327848711ce248457f824115fa098634a80448483007c584804b15f2193c230838f090e2bd456c841111ce2bdc55f87db045642cc40e874912422bfc2ec8241160206b411c8afb001a117478f8c17048e2ed458942478bb20a8c14e8b191e8d090675182f50c5d06fe29781be847f091c21d8368844f007c8dd41918322030c5bf4191874a42f2061c0c3003e2e04233813916e21a5408a879d287e2d345dd807f02363324061822b074a42cc2088b81003e3f945bf40c3874a14ac11380c316fa14ac1d2868f08ce04e45b8871f032220744178b81121e0fe417141918b5e1c7c2ae83a508ce28141718191081a015c4d3822b074a3bc46fa85f31139089e5be83150a56225c4178b81062a08ac1d2868f112a39542b28833103a119c487888b07f20ba4171836510c6110c45d413982720042110c32f1f0d08769968ce680bf0dd4305805f0c19074619a816282ef004c388863724de3694305860d1a96457202fc5770db606645ea404d912607cc594817700be2c84595804b164601343208b25057e193c55392c32b3a340457a88c300fe2cb44338ca10f9e2b0a0bbc1f300962c8c0268641164a2c8459589f7165101365908b2b03e62ca41108115009a27dc592404d83e623c4003800d16423e2c1108115165224340e8804b1646175c10e8f1f15ea0d04026817683a307cc5948b2b15861f3c0258b2313da2cb48c395910ec6219c57a82410806328447c8b2508323c34026882b03a22a9a110c1f31656001c0068b2115861f3c961804b1646087457a89b700ff0d0408485d91e3e305c39c8f9325ee01fc944421d96562b0c025821d164507ce47881390d9e088409c8b2b014a2b0c590822b044e07cc1e542278b86175c2ec8b2522a204520f9c1f31125088609c8b2b014a192c57a8ac3043b1d6c10e41e7854a3c1477e8a78827323c409c87471126) (ReplayFast.packedGroup 6 0xce43d4911500c50cee7a88f7886734a7c4ed8be510250cde04d8ef511e2004422d845906ee004c7e7887b18424432062cf8b013639bc3b68ef511e20044138801f022a0d0447088df1f9e1c340b28389070e1ea43d5845b19224ccc1dc8fc703f203145d48f4300d5031603384250b82167c29284c30cca031434781a682cb1db41a080c1097e130c19b810f02ca4b4c1c18813153a21149ec433781e6018c214431d94aa2d4218dc773100e020c1fa4311803e0d0419b831d17960c6c3f38310863b23c40088d43003e026c08a922d03021a44ad44181822a1b9c0c0940086370cdc71e88f10022350c04d83411796089c78f877305d2238c08c8909210a10945f280f1018e0f7c1f2838d2392205a188c3371c7a23c4008801f01360d0440e8311063623fc02c81251ef2201c875431b866e0d0418d8aa51796238c113431b803e23c40088061199609c41758b5115a62e0c90f8b40862338f400f809b068223a448083110afe0ba4774896f07ea45749784311803e026c1a08bcb006656a2174cf1f0ee62e42113c3371c7a3c7c3b9811928ee2fea019c5eb009600a400f82710022045411384650066290428c82e90dce452c6ca897a85d3012c014801f022a171c520801100c24e3c68286911ef65612113c04b0052007c1e4801111a617ac08a85c71f9e109c0318c2700f235143488daf1d76199c33284d11f2e2b7a0a2c04b00222dc4373804b00222dc43488227005103de0e98144807f399401f891901d223c4008801f04920d0418782e904fa0fe4386811500c209fc10983dd070a0e3c1df8e9317ee03da13ec01f00c203a41a088f10022243c40e827d04fe1fe43e38b8284fb09f41f7430f8032176c62884bb05771824155860e849303a447880111f9e007c01f89190e1a1b6403083410d1e240c36986d102f631443bb84c1098a09248ae93d90259092608a815902f2199c15985cd04fe2d7c5fb8b5c807f03a41a0803f049233c4369817b08463144484877705960fd41598178849303a44788011003e00fc665870d022a241c40e82ed01ed0646347830f103a243c1fc801f11e20044505865b113e0c447e780f70322159427e8697049227c456f8b37167a20c43ad85cd09ea23244c083351261092627e83670bd638642d7889505760d245928ae313f22a0c84a830d129224f4119840312a625544b282490886001419982251ed20c4e06e8362861f007c47880110d1e282c17e889f062203dc187819190be43d48848191159d0c3e28f84fc81ef007c32d830f01ed0c461a08f930bae45a478f8530861f139c99c83b516bd0bf600f88f10022282c32d82fd14c22cbc5a089fb16ea2e0c0ed8f9f0e4e1324286916901ed0bf600f806111e2004450582ea85f7007c47880110d1e282c55289071216018440e83f919960bac5768b2f13f60e9c859822b15a50bb603082eb8a3e482a174c77718a10b8e0068b1c856b14bc2948a7a853f17b414d427790ba54c20c7d1670e4625240c7826f881e0d7a050c7750141052e1a08e3d17961dc43b7846902324b141c640a9822602a44eb8ecd1db2363a054c113068242d431e85011db242641c68ecd02960bac0b78f4a812f02a404b4269821a23fc656829d19e105ee369817a83873c14a6581c3032e00520c6c18d2bc10986033864d01ce184451784de84bf0eec1a08a9c84b70bfc0e4859d0025092e4938f4d17650906493824117d61b342dc88490ea6123c45e4241924e09041258c55115e3c8a125c5b9124e48f45d988b50e890906493821d122242c462a405185460a7415a80130a76354402841f58aea40f20ebc4512269071e6c78c7d1351063649e897c822b04545b68acb031a2352040c08106720da20d6c081049506363f18b38815f0d1cae540ab8e1a072a04ec819102a50ec2cb900a80f7042461f85ed02ea0fdc87382a30025011608686bf015617b45374023808a2c0455f807b1612007c582801115fe02bca3891650482008c55189e5013a1a3c67882af031a2bd44b08a491f5a110c182840f15b1063603d8b09003e2c141208abf1fa62c0c86b8ad8815f01ec58482410d7e027603d8b09003e2c140088241008a008c1a181ac80f709040228b01004623c496f807b0c960e6c03d8045160223c496f8af70482192c3a48023214a2bf404e878115f502760e3834280f72bdc57f8241008a2c0447892df157e008c55189e500f62bec3208343038e02743708a5b22c902760118aa315ea076c02282411e160d0a03dc0430f861d6c27986ed015d011655f802315462bdc04e8b05008a2be4025801104be2bfa022caf7157e0274582807b15ea01140118aa30bae02e40eb8afe813b01ec0228023003e1f94584804b09a62be203dc09d008a063457f8abf00462a8c57b804300f624644918b09160a012c3f085af15f219042eb85230a421324273860d1f023f7c31c407b808a07d400f87e51612430403d41f5813a01140c68aff15ee2afc0118aa315b2543457c840b160a16bc1348ce3001a042453a8afc831b317c32289250fca0a7a022c09d01162afc01180450022012c57c82950c962c140fa81e9124a19fc93d8ad908161eec0e181c906de20bc11590b307f2437401a83f2808b01140c68b0904b62bec57c93d104c20d1474480232c1d098657c8aff00462a8c130809b15b2))) (q (q (ReplayFast.packedGroup 6 0x2f64568881f1cbe05c413b8d21037e2a12057c775015d0306019834102f6243c06088470eea08d405740c3868210941ef896f071900fe04e803f0eea4b247cc80ae807f00ec0148271003e00441a0922d01820fe4212803f07ee10d441b8f69074a37e44fd403f80660d0410d84cb007d03067328033068205ec00f890f1dd209f204ec03b005209c400f8011022a00cc1a0823704a2085c10988d10b86099c02f80c1013a276c78292c907060ddc0ac86670cda149440d8857152e2cac57480c3159d030602f8029003e0184ac8933d192a552a02fc029003e14aa01dc03b01f600cc1a0836700be18c449182a080bf00ec07d80c111e20454738869500bd050e2eb83411f263c7c08c405f877a31dc2278033068217bc7c988f907f23c1405e92e2807703ec06088f1022a00cc01d8a690d9e39c449686952076384c952403b818203ec019803b00be0b340a18114859b399408d8b71159a1f0c2d0405f8236045478690ff09f900ee07d80c111e200cc1a08f93062219dc3ba82cd1dfa00ec4a285710a621c34284805f07de0fc415180bd225d017e22d845905f100ee166803311e20c4433b877511960d047c980fb018200ec544860900be02d42b9856d08b61164386850905f100ee47880c1059a3bf401983110cee1dd446583411f2603ec320864f0e1a142401d860f22be0dd42ee83f508b6004c408880d05d100ee019864f0c8201a41a08f930ae615b401d832511ca238c72e43258682469a01dcd730076177417ccc1705a7167c00942cd806623c418886770eea232c1a08f93018203ec08a832505f20cdc7c182cd0c9e0ce4307868f0db6066406380f300c60b4c5ac433980660d047c994a2859b00cc7c183411f2623944718f59092a0b34558829d07ea02dc307433780660d047c984de864b00cc1a08f9301f60304478853117990c460608309822a20740dc42e98b6a167a169d1ad23e10a3e67e804c828b139c79a40fb8182045401980fb077a013c04c825102d6051207dc115018203ec0dccf0d11ee2b9c2088b28828b04e491681438d2a17ba09cc3411795047608a917700c62d645928b371af22d7a077ce43167d031614a80b8818300cc06080ef018a0a545768ba501f700cc40e877d0235031606080c50066002c09c8a5f15d103be44480c10066002c47880ef027248c2077c82f0066002c44488f100660d0446980d5010a1df45e589d302d6322c14740d5974a59c2062c0330bae38f405c800b0c960a544908c85016a1bc490140c18066002c0628921165e4b0c7e280330c96002c06088cb02d62b741288ac300664cdc596877d05a602ba062c0330016192c47888eb11ce0e3c56e87bb158607cc1158295165e20bc85983f9018205ac99b8b2d0efa3c1496489d30f99030641783411c7a2f2c4cb8b2c8067026c0198029009603040628ae10052119c0f989c2818b00cc01480c108ce026c062804b158e1db406a8871041e1f9457091f30f620c9481192591026207482390d281ab00a40258b51009603365d38ae08183026c06280330052012c1a08b2301820a8449194328183026c06280d5019a00cc014804b16460ef463b80c12a9a0d043b988d1097e130c705844f0132097c9698f8b10263a744e9857501de167c8e8870c818300cc014804b16460ef463b804f089e026c06280d5019a0d046b992e30bba0fdc1fc825717960264060803524a206e424f892527ed035606280330052012c1a080d516460ef48fd811d1c7a2f2c17440d581f600cc0148341009603142338ae10272119406a8bca81f700cc014804b01364094abe40c5806600a40258ac70136031407d8467028619140a2804b182207cc570414580962cd45a78b5123960dca0a1c029009640949ae804b1696350c5f940fb806600a4062804b169e026c5918879077a013c81282371c862d4472480990f764d7a062c0330052012c570809b006600a477a804b149e03142f78b47169e2b1c07d90d716a103ee04d8115006600a40258921190a2cd455580630136045401486a100962b1c4fa80f301f6050c58591d882870c245d240c5805240942f74033813604544788011062203145a58033140d0316062801f2b520c440a1809b022a00cc058814482cb022c044812c8067031404d80328287026c77a88f10022007c08a8b5113f62bb46c38b74818b026c18880c5019a050a075d0cb10be03ac5a8414391e2004400f809b022a0d040a18fcf048e018c79a80f32672469c42f83bf0c39050e4788011003e332c04d8ef504e204547e782471e6a4ce46b2944901623862066ce6f230503161888341179603144788011013639bc77a8271003e04541a08fcf0e1a091c0668165077e3134a3d8691028505961a08165070d0336a009265022a1c8406685af15be3414031894701e65232123cb5f16b20de484440c581360c441a08bcb1cde1db406288f10022007c08a845b194e3f3c43d81df17d21ec41bb88131036139c25f88ed11d22ea44ed88ff07d602ec32a81a701b6073479a8b5906f22cdc2d78724818b026c18888f10022007c08a8341048e2f2c3b68e6f1f1603145528337077e0d2422d845900261c3443d816506723de40cf88fa86932a943b68341070a0cec3d48338866f0c4412383411796031455288f100221db404d81150caa10a447583370676) (ReplayFast.packedGroup 6 0xda2094cd2315b903ee0198e09046e02ba07acf0d1ce1030603f92c913b620741fc88f70051027615280590a7101fe01d803302d601fc04e8f930ee60f9c060864108be346440d84b7097a15148b48f810c1a0ed431c86330e221cbca4c40c1813a3e4c1f383db065a1dcc03f816b0076045421a803300460f2407d801f0e9604347e786e3085a04a4060868f11fe4e2c40a88190026215c4428525097a06a433286690b9a17545438b5913f22c941c88d31143608dc0b187b512e21eec418851e81831d2c0198f93065a1dcc25180232b9a243c40e82c50b0a03d4060881b10ae3dd444840c18a4a0304332412983761fdc32781f881eb05f40d382c50192138c2c28c3d06d616ec349835f003a0d8415e894d1272040407a8aac81f702747c983e70ee601fc0b5803b022a00cc01481291036206468c881d072e022c0dd81c901f623d4347860909ba16f402281b8825300a404e8f9300fe05ac01d81150a7e12dc07d847d1f061a3c08fc525022a047c5718a870f0d047e0f98cfd052a393459740fb806600a41e4864b0c9e158427185850d2a16ec8f8826d01f5027603f816b007617b4526811f10220fd4094809d07f205ac52687590066008c3a5810d253e240c2b581310c1e138c10680c9242216ea094c5ed02d6293408f881107ea0274086929f120615ac8b4411f823e05ac52685ed00fe00cc216809d293633c40948013038a0dfc0728ba92b9a0f7440b412985ee45744ed8816813b01fc019842d02d629343b687590bda00ec0148123013a04a4320845f02ed04a608a820d0d2a0a3c2dd409d8bda05ac01980e30262031c55881c5013a43da091c02902d6192c0f99231073604c468a8a88823f05ac526876d0eb217b403f803b0066203468c83f508be07141bf943b07f2038c00f8029023e192c1cd411f8246045203fc16b007604540198fd30052047c526807f0eb20fe423f847911d631643258123986a083208fcfd30052075c01d81151f261dcc2a283e710362064548825b10e6164440e8f0d1ce2192c492848280ff00cc011803b1fa6114c0eb816b0bda29341fa87590eda0a744038811101a01fc063811f025204bc09141298c9e3df426f8f82823f05ac08e81230c9e2634098411d8c824c9a03fc11501ca5104035807f0b1e166408e92690c062f44386411d8afa18145e893ad0e1901fe5ff807f01bf48c406f93ec80ff16d4b2640458c961d3a01dc5d91e3e00ec2ec81d72812151c35e92890d1a4a8c14e825b07ea2334b03403b8bb23c7c0228029021200cc21684631a3200ec679868b0a922934098876d00fe192c0f9839b246101fe084803306861c4a01dc5d91e3e0114014868f251256346eb885280670d04019803b0bb204747c987390252460c35f86b50d7a4a2403f81750052559414e892d258639c487183f5207610d41fc8bc31ed248c208ec03b00660d04074811d077a0efc08f83750282438c94495b2828300ec0748029068200cc2ec88d1023a0ef41df811f06ea04bc0b68d73071a085c0ba81e5061d047e08e803b01d200a41df83bd068200cc2ec88d102121164009811f02da457c0f2860b061e475c17888e311ca05d426484df23f2363403485711cba33249e5411f81d20504014411d807603a40148341006617644688109023a1dc43b78175023e1164004814183ca439a08fc341294e0c0208ec03b068200cc2ec88d10afe00ec07480291992046c1a080330bb223443ac88f707f21e242f784c90d1e183c0a0915f072902760d28432807f322c0f3403b822a00cc1a0803b0052007c01f8c51013a227c3b7811d2566047c098806301e605448af8165121e0fd41f882cb22e9059601d80290066027408f803f068231443b78115003e227c138811d256604c403180f302a203241c08011245a0fe47498ccb10160bf46ea8b9282a300cc1a08c5102d6084430780c7172e47e4471890f07be0e1a098c16b0c9e266a08fc03b005200cc369868f002204747e7801f013a227c1a0803f18a21dbc138811525661734333815902ca07dc08f83bf2a9a038c3278150823f00ec014801f04e200cc04e889f023a4acc008922d19e20abc347811507920e0407d411d807600a40198341007e314404e876f113e05ac008864102322ffc31c92b90a3903ee37385cd0cca199c031846b0e461c840bf900f0aaa030e4b88948818317348f8409d80660274320803b0052004401f834101820434471864f1f9e09c400f91a701e60472060c0330682314400f877704920c3c2128c0c813b00ec0148011007e00cc0b58271003e04541a082310a561f9c098838101823e4c04e822719e21c343058609032203248af80e528821774ae6912f07f210d41ee873b10ae13f49a98dd50b0e2b0a060c033068231440b58777097602d41248608813b108c423829d05ae19c4194403f813a00cc1a0803b005205ec00c8271003e004408a803f113e1dc49aa82670bae48b437280c1165e036c4fd811f03b6238417d87228183007c66582ed200a4ac437288e127f20e2201fc09d00660d0401d802902f609c4057803f1656030456740af815e3e646dd8234818300a400f8b7d00c255045bd403f813a00ec0148271003e03047cc80af223a027401d8029022a007c0608f99015e030c02f81fd002200cc2f5803f157a2b4c4ee8acd10be)) (q (ReplayFast.packedGroup 6 0x14fc2a2806b00123e04325864f017e1c340e5819f0336183a016c0af02a20fb41f085ed119a00ec76a811f054605ac01980fb0012051425a802d0e9609a45d4870d0c1e05040cd80bf039500b60a885ed028a12d405782a301f600240b283ed119a00ec76a811f02d600cc0bb860f0c12192c32780bf005a02aa0bbc1510bda051425a80af054603ec00483ed119a00ec76a811f053a05ac01992690af605dc035864f033e06fa0a2c0af054603ec0048809103a05940a883ed07c217b4466803b1daa047c14e816b00663e4426e806b028a00a41398cdd032506fe05f80aa8327064c0f082c48327045405f81930736182c0cd80aa8327192c0dc417f991e16120a2c1510bda02bc404829d1f22137403584c9054603ec004881d07da0f84466803b1daa047c0b58033004623c400f874b021a09a45d0870d028202fc0e5819b0c16237c93693a100be1e246fe88c328ad05063278a2e81f703ec40e81510bda02bc14e803b1daa05ac0a084b50c1e1a3c67888f50051050607d80af101205940a885ed119a00ec76a811f053a05ac0198f9109ba050447882730612192c49092bd1ebd05060148011003e1c349ec40fb815e202401d8ed5023e045401980c901f6007c3a588450e1a4f6401184e71e6a06fa07dc0af101220740b281510bda00ec76a811f006600a40a08e91176e13fc07d41418192233408a80231c66039c0a0814514ae2c920a0cf910c0a3d7c1cd88ad02810596057815107da0f842f688cd00763b5408f811505460a740b5803300463f4c01481650ac21c340b8864f017e05fc06486050a4e066c0e580130a8a2edc27f8193037f2b8c6e68ac882ff00cc0a888cd00763b540b580af053a047c2f683e102ca05c432780bf0e1a0fb4151817f0c1e06fc409853f0a8a01ac4c28008837f00ec76a816b02fe183c0198151119a02bc14e811f0bda0f840b281710c9e02fc3868fd3005215841f6811505462074404857b176e01ac0cf81cb002613fc0c98ae316b633ac564417f80763b540b580af053a047c0a888cd0bda0f840b281710c9e1c347e980290ac200cc1f68115054613743008e91096e12d45cd806b1246069c12a81e30f72004c2cf88af115205fc0c9c5cd135505fe516923716b105c67e9817709ba3a445cd817100d6248c305819f11ce22aca9241778c123e0c2bd856d102505c67e984dd1d222e6c035892313aa22ac47341659fa6192c934867f124a3df4304860b0a4e3a445cd88ab13a9054601d8ed5015e047c151816b00663e4c628876d102205441f88165026205dc304860b240615c4a2083430a12064c77e817102fe1c34492930e832700ec76a8c510eda00cc0b28f93026202bc0bb83430a1205ac305944101ca1824901857102a2204408f82a30e963f4c38681fb02ff167c0e5800882ef00ec76a8f9302ca04c40a880af006631443b688110eb2047c08a80230c82192c0bb801f1fa62e849d082d1065e23242c285cd10a105de32586410052158401d8ed5015e047c08a80331f260594098815107e20fe40b580230326031c813846702fe06d40bb8ae2836b192c07e89d9154105fe325864102fd064e325864100763b54057811f02a20fc41fc80f302fd064647c802882ff00a42b08033022a008c0bf8ae3150e186a0bfce6d02ef19d45644171891612444754165807602bc14e8cf1005205445d883f082a302bc01d8ed518a21db4408816b1f26047c151829d010602dc0b7806b002604740b292690ae605420b2c03b1daa31443b6816b1f2602dc057829d010601ac08e82a302de004c408811f0422183c325857102a314240a0c70d0b3d047e151829d0212444c94480130b2a439c41683ed243102be01d8ed5015e02f4466948b0bd902f67c9817507ed02be01d8ed5015e02f406fcf93016e0fda05ec0bd015e00ec76a816b119a17b440d84b70c12193c293915f11b502f6057803b0d1e1f1406f806b017a0b545d48cd307de0fcc01486db119a25bc8af881b047a3df462b811e817b3b546568815253e4a8c4668773016e409a057c0bd015e037e2bd856d102d02be01d80bd0f8a3b540b580af1fa64a8c36d83ef195a192c2f68cd31d22183205ec03b1daa05ac06f40af80763b540b5806b015e293493a820f1d22183c306864b0db502be01d806b1daa05ac01988cd0ee61db41d180df008b048c36d403b806600ec1f483eb03823e4c022816b02ea02dc04180af1a32037c05e8ba90da210b431d40bd806602bc21680bc81bf1cec30740bd815e00cc01d83eb07d23e4c022816b02ea02dc04181c11a32037c0148c510eda02f440b881d01f74c7c91840df99a6205c21680bd8a9621842b6860e815f00ec1f4804518a21db43ac8f9302ea04540b58083017a02dc1f583df0066008c7e981d7015e04bc06f8cd30e76189440b87d70c1d02be7e9811504b621cc5ff80de808b00ec1f48f9307d63c7c3ba85d90f9a019c37980af1fa601141cb89d2808b3c7c2eb80af0bb200ec3e683e903ae06640c981150b861dd47c983eb02b22fe41d685250b160114060cfcf0cd902be01d83eb1e3e17641f48f930eea0704019807f9a3211b201dc4350066008c01d807f1e3e1dd415292c90bae02740608a791b8602849c593eb0ad2215c96d801303ae06ec77e8045003e1b8c07d80af046e04a41978657036a) (q (ReplayFast.packedGroup 6 0xe4411f87bd17b203ac182888c80f704542e388c90eb62dc434891ba80ab128c08a80231f9e015401f832f15c22b9c57480b115d901568f7804589ce3cd4123403f9f9e3bd401185a709c6104c2358a930242186c2678904802f00b404d8115006623fc48c8ba913b600dc00f93df162e206c29284c3097a234400b83f302b24f7477a80c0802f0cb404d803307d200fc04481bb010e069c00b91ef0b4d00fe1968c910f7200ec2d381f9002e069a01dc6350c7a19246764037805a026c01980190eea0a9401b89db17523c14964819902ce282c03f4037805a026c1528539120e3c7c737801f06b60c72016c03b005a170c2ec811502d63c14a65819702b200fc01b8ba904ce01146e14037807e00ec016816b29961764782815907f204542e18037005232946e18561008b1494336403f807600b40b594cb0bb23c140cb8015036e02740e1864b0e961d4449294cb1e0a065c01f402d805a00ec0198f1f008a01542f68a4d010605d43b6880d07de01ec055874b24d2107409140ab8d1e0fe405586d1032102ae94f86da80f73c7c02a8131008a02dc5268211006e05d4016816f0c963f3c30784c900661db460b80230f2a087c82193a1159a2b2473c8ac480ab011401d8f930ee60fb402a8819096e01ec3e2915a80f701147c983ed0ee6015440c84b70a4a3c7c08f815900f60aec08a80370d1e3f3c334407b808a3e4c1f6877300aa206425b864b0c1a0324057852680ab00ec0228f9307da01543e28ba9103a33740144055808a01543078609032a0aaa02ac81d008a3e4c1f18f1f006e00b401d84dd00aa2ea4669806b059e01ec30580c90a4e02f4055854d1efa54940db80bf02f102ae0168857015624b205ec527005a23ac473902d02921f9c43d887d0b7a00243ab8109017901ee7c9804507c63c7c01b802d0076192c3278f0100f6127405e8109017f4fbc50740bd805206e408a407b91c64d5a02ac02d1002207402283ed006e215c01d803300460194876805502ce192c3278c1710aa3f4c2c288911eea1b8a022c02d007600cc09e804510060fcc16a805913b601ec26e806b269e21540d0889b1132182c3a088e880f7183c30481a10555011601d802d027a3e4c78f807b01e60114306860f017e192c32780bc817f0414086404589ba011403540bd823e045401480370ac200cc3b980bf1f2600b401d868f0c021b6c29f943d176e139c05e81cd1e6a1c8c5ac40f39e3e00ec016813d023e045403d8f93065a128c01b80330192149c32780af022200a42b080f302660a74407806b0aa613745db86090d1e139c01185cd0052234c47a88f911920b0431086670ec2309c080818314f504ce3b983f31032300c25b8608823f047c5da40f38076193c0798111821a28bc082c90319e20a741f940f3822a00dc0198b59005a008c0148a57164a153481688a11f0a036a057cf93005a215c055c033004602aca8d80ab1efa004419680330046485420a8f7d00220a54082882f01a902ae7be832d0066008c56e8ac30726376203dc03b005a04f47c9832d0ee63c7c01b80330046019c05780c90342068c073819b07e601ec48780bf0546203c01480ab0c0a02f40798013022216f43ab892509c604cc9dc830b242a296455341219a620db48e98b248223392c33f839a81e716742c8874e817b215c011870d0396305c004887b0f2a4fb48bc93d6815700ec016813d1f2600dc5db8f810b36192c0558012815f00ec016813d015e12dc40787c50c1d02be01b8033007600b409e8773015e193c05f864b1e3e206408f81151f260f84a1e80230e1a3f3c05e890f034e00a40e680f303c605fa079c0290c9e192c60b800903f221ec23393ed01bf06d403140bd8c02067c5db81cb0b360022057cf1f007600b409e87731032047ca1e8065006e00cc011860b0d1e33c4934819f00521584057870d0396305c004887b27da39c43ef93d6815f045401b803301e604843c283c100c61d5201bc02d007600cc2eb8f1f006e02bc041813c815f175c3208f8100ca019c25a826b0c7218d43d380e7257a04448ce4037815e175c78f802d007600dc035811d017a037c09ec5ed1c42293206fc5d7015e00dc035811d0c8200b442b80331f261dcc26e853f22d22edc16e943d0a4e33c42738501002604445ff81bd1f1633240aa83c1193a1d1a05ec0b71f261dcc29f94fe806f02bc2eb8f1f0c8200ec14e80370c123adc06f8045919a17b425b941c806f00ec2eb8641015e00dc211829d00d200cc02290e3119a17b4a0e8bb5236e12f436d86390c6a1a040a3872f11d5011601d85d70c8202bc01b841d08460a740348f1f00660f8c7c980bd12fe011201bc29d07de0fcc46685ed283a2ed425e8036815f175c78f8641005a00ec3ff81411006200494b8c51149a0fcc02a806b1752334c1678029015e1a3c09e8bb70c1a14048af80b9156248c43398bff051e051ca57413d8c82175c25a80b90c6a19cc55840af8c82175c3048eb7096a457c05c8639027e04f49ab88ea80ab01943e28054805b00ec0198ed502d602bc14e82a3023e04540a888cd0bda0f84016864101f620740a0806b1f0212d431a826b18e2039c28d817119e231c40dc8028828315ec2d540fb90262e6c29f8f8100d500b6057815107da17b4466803b1daa047c151829d02d600cc01688131736) (ReplayFast.packedGroup 6 0x10840924037805a012c014801f0022026c08a803716522cbc02a8038806f00b40258029003e00440198023001e018404d81150b8e0f24469831d006e1a443738045025100de04d802d009600a400f8011063a003c905402d801e005e00b802d0052004400f8b4b16a201841fe402d958e2b8400b8b23006634240114017966a2b1c0078b4f15c21d743ed90d721e62d44047801f0051003e00b8011009600b404d8033006e2d3401d8b51001e24940668b22801f005c008804b005a00dc5a6803f10f621f403d8009002e0044025802d158e00cc04d803b16a21f54417800f00462b84a778393174e42cc59183f903ae07a48d5849d064e01a436e924e80f700b400b8011009600dc5a6803f10fa21ec0048ac70066026c01d8b510faa20bc011803515c253bc1c98ba721662c8c1fc81d7142d00fe019802d0136005c008804b006e2d3401d876d001e0454011803f054a0a7415182f523de1ecc11e81f500f6204ca9d808713ae12fc5a385050b321d34328834a810f00cc016809b002e00ec01a82a30022012c5638b510faa20bc3b6802315c253bc1c98ba721662c8c1fc8a4d11a213fc1f38979001101ee29d853f0012141491d87070c8a0e7201fc0170022012c0168ac70066026c01b8b4d00762d443ea876d0046003c40a881b13a615bc92c8bad0f722cd411b803f07262e9c1158b2314fe3a2c555403f802e0044025802d15c100ee3b6887112421f9480c87b100761eca01bc0170022012c0168793006e02945704037802e0044025800f005a57244908ac70066008c570894f166a2aac02181dc802f00b404d81150066008c00b8029204a012c4fa8b4b158e00dc3ad8ae129de0cbc1c9935d0cea106420b876511920a0469985d51292015c49889a714a6062426d403b85ea496440d4037805a026c00b802900962d345a58115007e00dc12c80a0806f00b400b802900962d34019803b0112095403d809b1dea2b1c0118ae107260cbca77811506ba105c20c803680f71db401680170052012c5a5809b022a275c52692e5007f21c42568f0c80771db4016809b006600fc4eb88d1149a1404055803b011a47d201fc0170052012c0168b351696026c81280330ac200fc72b812a807f1db4025801304aa077c3f293fe806f2d1c5a589f520961d843af8063020634cc37d4017805a026c01f8033004601ec01b89d7002e3c5c00f8087013a02b452680af0256022a057c09b003e0c7401980230792234c168939f022a011432b85c7284a3d12056c1150eb21db4168832f1192171c4e484f71e890276043802d00f6005c78b801f12120fe404d803300460f24469831d013a2b7433a8ac2813b045421f951b08de0c5455e8e870089021e01b803f13ae005c78b802d0136045401980230dce2b9c594808712122b345468b710eda04ac526808b84aa140410488df24d5021e0198023002e3c5c016809b022a1b9c594843f15ce0e441978a010df21bdc00f8a6126ba0fe494f855321c2067203dc03f0c26005c78b802d0136045401980230d1e243c1fc929f0aa6015421f807b16962b9c50090c912661a7419783911d1a0634238407b887e1a5c34889f515c20b6c19783911d1a2ff41af80f712ae25ac329403f802e3c5c00f802d013604540198023007e1a3c48783f900aa10fc371951b08de0c545668691158d01565918691165100fe01f802d002e3c5c00f809b1dea045401980230792234c18e939f278601161978391217e38046988c27040e199c33280ad035e12c449c8975014e09bc0b1403f805a081200bc037003e00b404d89db1752211c04e8017154a1a3c0cf8199008a234419d83f522ba170c4eb8803013600cc3718115004601ec0eb80550a0a47bc168832f14ce1d9401f407b9f9e008c21692bf078206049d240459752005c552819913b6007c01988cf00f6200c1f982ff008a021c045859d0b3600ea043c8010bda00b40588884808b00b404d811500f620042f6801f008901ee2f684a3065a2ea4016803713b6027400f809b006601ec043803f0bda229c1f381d70a8a206a043c07b0bda00cc01b89db005a005c5528ba9033201fc04e801f01361ee425e881b05460f9c453805480f717b4019803713b6005c5528ba9033201fc04e92e500f501fe17a930307e501ee2f68017006e276c5d4809d003e00cc1eb807b097a1f9c40d88e707ce192445383c280f70cb44678ba902fa207400f802d013600cc03d80ab0352021c453807e8157233c388803a80f700b42f688cf006e276c5d4809d015d005e01b89db1752027400f802d013600cc48c80ab119e17b403d8017011a0154057cc2f05b901ee05585ed09460cb4467802d013604540198919175205f44ed881d003e200440180af162e02ec058943b00fe00ec37c84e7063a01ec64b40b18a0202c205dc02d0136007c05585ed10020454022cfcf008a02c66178f90815f0cb4467808b0b3a166c43d803b007d02ae48c89db006602ac4019254815700dc4ed8ba9013a23444eb8919003e00b404d8033002e0234216805501060fc204ec8cd0635005e47f8ba902fa276c40e8037005a005c15180090352059c04e85ed149a0fc405d89ce813b246400f809b006601544eb88d1065a01fc28091ee80ff045403f86e726ba2dc42e38e9680ff008c18e807b13ea2d2c5708b23169a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b74728801100360a540f98ae912422b7c32588eb071e239c40e811b05de005c08a89eb15c5006e004800d2702006c004946e803700240068ebd0021005e05c8009001a004414a8c49124207cc3dd8017004607b40ad811515422ba4b069451157a278456f8add147a10e463484030d3e367c0ea40179242316414a800900220d9c8a7800f8c82175c305916914120d0a004c0330046003c004801700362d6c5648243075237ca00dc02d0036248c00b8039003e00a415f804b0066008c0048037159e2b1c8168ac52b3a2a7a01bc02d0036248c00b8039003e00a415f804b006e00240198023072600ec5028b4d205a2cf4559804301fa04dc7df8283019613bc1c9832f01223ddc110823b0c3100ee01b80330046007c014804b065e003c01d809b022a1eb45a7403b805a006c491800f205a00ec55a8d5f155100ee0198023048600dc1c984928037005c01c80090066003c030803b06fa006c5b89557273100ee00b800900660dea00dc01f005200dc79f803b0d1e1aa434a8115003e00a40078009007200b401b896d003600cc011832f1cca21343cc88c900f60e4c2e885cf1786309407e894d06da08ec49c403b8072007c014800f002e0afc70680ee803f00e40198023006e0cbc0048017001e007c0748061022a1b8c1be85cd2d0d00b60198037005a00240078b2d16560134014801f26ce2cba01cc009002200dc0f980390cfe1eec007803b159e399408d90f280770024008803703e600e433f87bb0066008c00b800f1cca2f0475783cc807300ec008804b001200cc0118017007100ee01b8011009600240f9803300460cbc00b800f1efa026c77a862a8073026c77a8a77169900de0048033002e003c575811715d1006e025800f01362d3c00d8b48805b005c004800f006646cc0078009006630dc01684f30f82003c0048e65002e00cc0118c3b178100b6007800916f600b45be922b159d00b6007800916f6007c01488251d9d005e0048cc9001e00b4004801f0052005c08d8e650b41005e007802d003e00a40258016805b00ec0078061005a00dc004805f0066008c337952b103e0baa01bc00f023600dc0048e65007100ee01b8009001e3994008811b007314ac2d04037805a003c030803716a22b1c5918f151ddd00de04d81150b8e0024016800f1cca00cc0118e0105a100b60078061001200b43208645199200dc0149393009600f45a840378136003c01c402d8012003c01688f101d2108448c801109360492016c0090052012ca1980b9001e4e4c4268029005a045401b8cdd00f500de0848037001200cc1a18a5b161a1c240eb40378bae002401985ed19da18e425a80b4805b003c014811b001203d200dcb511e4a2d2a004c01b00122074007803300460f24469811b0052004400f80e91e2e243c9c681150d1e48b4373802d256600dc2e680db008a0102016c02d001e002408d80290036207448786d10da6242478b80110066175c32093550076183401f88e116e63e2c8a3403f8c82175c306812f09be12d4935403b805a175c9aa86410036002440e890f0da2003c07480330c0e00ec2f6829b007e0a4a01dc5d70ede14049708cfe8037002440e802d001e046c014929f0da2241c00d88df0076175c8b4811d26aa137401fc9cd17a100ee00d8f8b001e002408d8029103a00b494f86d1120e238446f80330046007c0088f17271a0cbc21283f9006e036c8a380410192546c1af401b801e002408d8029103a00b494f86d10066008c00f80111e2e4e341fc801b006e036c2308041071e10fc2378315103e2b4200dc023065e175c32082c2801300cc00d87e5007e00b4007803b022a17640849355001202240438c5b0e26022c0ba8b1a811700b4019801b00760454084803f001e1f942ec9355001202240438c5b0e26007c014846109f6178a043c033005a006c01f8009010e04242ec801f0fca003c47187f701161dbc51a84fb1eca0d34304832d11f9022e0198009078600b404388e30212003c3f285d926aa0224009801f0bda05d44298a89069a3bf49014089811a0854466876f02ea0c7a043c6a70b25002601681091e1217649aa87e50066248c00488bf1d9216342174009805a026408485d90fca00cc1908323090212248f3800925120bc42f3403b8036007c01488f50036007c01487e5007e00b401980230d2a2b9c566832f04560e4c01d854d0dbe2ca201dc65b007e006c00f80290d2a2b9c01980230fca00b45d28b2912463ad48608fcf007501561978a368037003c030803f1996006c02a8d21039d01ee2ec864f2c96153202acaed17060adc569403f807e003c01680110c961c5c0198023018a01543dd807b010e02242058abc80f7003c008802d052a01543dd80611efa036c06a807a8113111c043c115010e093c5504087865e17ac87c88f50d1e4ed452284c915a21da4308407b801e00b400887170bd62b744f68a4516590156019800f005a0a5403080110c9623b433f83c301b603544f440419cea2b0a01fc02d052a1d2c00785d90d6a38c49aa8bc702d22134380876f096a0104532403b81be32ca01bc0330046138c007801f00c203a42c285bb065e048408a80370b9a41646294037865e30945ae8b5f164a2ab45fb8c41087e3a3450d8f7705c2034a016c02d009600a400f80110136003c01b80399232) (ReplayFast.packedGroup 6 0x387c20180bf01d606bc238400d8ee2504a002c08d000a10d42218441017e0d0401e83a7030a0524942800d0082005c71e87710ede05d4180870f0331005e01c800922f2012a006c149011e012c006803900121f043518c9d22f6292a006ce3d02961dc407a876f02c605d40964005807a3da40484001811a0224414882701221b9c0068037000a00b470986e7011a11040468089011e00f40af875d0002286c49e894d12ee263c00b801e80eb021c046808f007a03ac7008001143600c64c7894c805b1b9c044808f0d2e24f44a6803d12ee1a5c3ae801f0cba260400bc0171191007e03a87fd050e263c01681d11191001601b80c5001a024404680891052209c3ae808f103a00c429687fd003e1a3c34b890f127a25441fc803d12ca26441468005066608041ae8363074e037200fc0890dce14b403b808f0cca19a40db85d503b2007a0dbc6e70e4a168c025403181221b9c04680c5011220a4413881f011e20740568030835f07640e98a6a815b0234047868f0d2e243c4a8895707f200f44cc895d0886074c07b8473015a0c6201bc0c501221b9c04680891052209c047881d10d221ac3f780370cd21a3c34b890f12ae0fe40da80f712b900de04487ef10d6002443480c5001a0b8c04886e7011a20a4413881f011e056401b8435088602fc50f895912921a5c3328341011e170c2e6898f1c7a01040fe80f5060100de048881d0dce0234047803d036a286c01b895112ae076c7b4899912ba11d41fc81af0632243cabb868f145506d601e815f815a026201bc6e70002286c4ab894d12ba263c07b89690cc900360468439012202244148827011e0034373886910d61fc43f781b70d2e255c4ae815f0cda231c1ec400d811a10e404886e7011220a4413875d011e00343fe803705161a5c01683d1079e06d4025400d811a10e404886e7011220a43ae808f0fea06e44df800d0cc20f6419f833d0569003604886e7011a10e40dc83c90cce003446441b9918e198c1ec40378ffa199414585d3006d06de434886b0fde19a40af815d14d506d64138829129a255c3ae83d307aa1fd4144828b02be289c4c7895d099a13a4259400d85c60cf400641b38112207c03d4129973604a20d4c64d029203620d2c5d71bcd03ee3b980fa80030ccc0004023918e008a0a0c6ab21c901264628048827b113c0a0406580ca04f2007c0a1001d048638281208347196c38840158cb600520bcc65b02f1067e32d854a833b196c38641158d1604520cdc68302290666343811482eb05d408a41958a8604520c9c6bd022906463608114831b1b1408a41898cf204520b6c16d022905ce0b98114830b1afc08a41838d8604520c0c70b022905fe381811482f71c0408a41778dfe04520b8c6b9022905a635a811482cb151c08a41638e1204520b0c5490229056e2a0811482ab41dc08a41518bbe04520a4c5d90229051e3b780190a0249aa07dc5db01f500060008a52828b112c8ef4141877635da03cc5c700f104fe64185c0827b069410c40d99236327a010c02101b104de2f08208826744fc1594131923e3c9a012c025148d04be22b825e82531dcc16e41258ede4b92091c3410a2104862eb8940823f1db47b0411d8eda0ae2028c2a500a1045e1a3817a822306ec955410985320262082c689022903fe346811481fb1f2c56f40f5919a1dc4129876f02320e32079c3fb07a503be001803c8013002489140eb80122e3a074c0090741037e004933081b7002454d405d8012017206ac0090891011e004804681a700244b340cd80123b82065c0091b2103160048a3081870024ab840c18012513a05fc009272902f60049528817700248e740b98012500a05ac009271102c6004932a815f002490640ad8012262a055c0090f350296004903e813b0024677409b80120f1a04cc00915a902460048b76811f0024508408d80122cc2045c009125d02260048b84810f0024583407b80122e22030c0091251017e004892a809b00245c6404b80122d0a022c0090cb101060048b60807f00245a9403d80122bba01dc009157100e60048b7e806700243f5402980121fa2013c00916ee2e345a986a519fa2bba011c6650cd606cc913401f8186058a00bc335056900462f680fe801f20540288812801b00245088b1d170a05840ae82b480170d0410b952f07190026004801f0022002c02580328017003c004800d00160a5411c400b801251bc00b800b071e4ab400f401b84ba127a005c0390012002c1b78abc8017332c00d80170012002c1a28fd3173e09949ce8115039e008c01390d716ba416455a40278046006c08a8009001a2b8c4438aea80170024006802919c62c3c00d8ae3002e0024006800b1efa008c81c8aa08037005c00786411d6a02e400f400f801e009c004800d0076006c35a82388077003c01380398012003432582388037003c01385d9001216fa007c03b0036007c007803d001200ce00680330021003e3228017124a3164816800b001e2dcc05a401b822a00e401f801b15c62a1c37a8c1c807f045401c8a0316e100f60258011003d00e6004800d00762cec01c801080771c5c00f403980062b7a01bca27005900ce0018ae0802f005c00f402d894a1a4c334401f80122c3a00dc0110012224a00bc009001a00440258017030a2b8200bc01b00220a540f98009001a)) (q (ReplayFast.packedGroup 6 0x19c0648133011a00f401d82e3074e0cc4855406799d2457c364863f0bae18240a983411c7a04fc25d92030e9e019c6388a5d1fbe18cc22c85dd013e1dda0bcc03d0192160c01d4069826601a402a80dd80820524125804a80d304cc046805500d20b8c06e803c80d3010403d804b00d2355c0ae8081972a00e2034cccb008200f403d804b007601a44f585cd0072389c09c82231c7a06cc04487710ede2a14a7180a3099a0c344c0804680d31b241188081121e3ba4034415d806e38f2099cccb26a1048e0d081970c1e251408a4081821a1b2411882592b9901a61a0808100d215e4307915f14ba4f22040c34100d60b2c1fa81230266457c4f98179032901560d2864d024e03a436480550fba246c88181a91d723ea4040808f011a021c025803d01120b8c0ae80410bfe146c0738c5503b2356a0aec3fb0e2e1bd485f81011a6234941e9847105ce05740d5828b050a073415a886909de2fd42c4408180aa069404086c90a3603a40c391e915bd020602a81a522063ae40d487dd0c9a1b2404081870c16184412389de830f440c75c80e90192039c62a91371ab50206885830680ab3f5401e808d034a02fc36480e9010e020402a82e301bb079c03d40558c9a1b2451780550082175c28d8f1f01c50156043808d01d2043432686c9145e00f4197808f024e17ac13095cd17520fe494f80dd209642fc3af810100aa0d7c0c3847081030cbc04481b3010207442648ccb1f3d0206044836b03660104158807b0096332c02d82770102040a12fc9452406206212ec17704b705244a5819a81bb056c06e8dc301c506963648fd5017e096c31f85d70c1200f401d8087011a069448783f917f9069650984b50349096e01e8087007636240204259829207a40b6894525e60662118c1490d924a7c1188be51f12244c08a42559e422a62127c5570ff508f608a8ee7033107ce485823d121d04fe2b8813e832b06540f9424b93d600e4019802e849301ec0d9808d010a3bbc04c42478972284a121c7db00950906709803a847f305c945423d98aa022a11dca2511a901b60f8864d00d908d622781f119be19347ff806d064621fcaa34231829203748af8115033215ac97940dd8292182c30787350ad6066a04bc09701b9089e0358cf10c16068448742218956030c547421f8d6624f44de419f82ca066a00cc0191dae2fe4033819e843b046c6ae809084331d6404e8814842f05b410a8ed702e908560b08773102508464378dce80630134047832b0eb634cc018883b045a1e2a018c32f0eb623243c18951129a00c44c8898f10de0836148814a80633c343ad87c1107223247838030841723343b9817507e9062614e941d03ae06249a7420982ca075a103cf3f12ad0816095876d0142204c0b2816102b6075c00992a300210806432835683ef1db443d81f683f7204c0ad806a83bb1a6c0ee41f9819a1e22081c1030202011a02dc5a500b507ae04880df0e4d033e0478955008e033c4a441a791ea0132070c1eb031a05b496481a702aa03840b0811483ef059440941f582ca07ce0bd819a83db056c0cd41e982da04520d9c0010365079e375809883cb1a742fa41d382e2074a088d4a724a60e1a062c17503310006062881d0222277c000411182220004062803f02e2171c34780cd0be9053e00c876f0a02275c263411180021b2406240d58002035401f881d13c6031206ac111103a000449380d51222031206ac5eb00021a3c06281710b8e03540f8803b007a035c0a740d580020314673832302e2171c06a868f0222249c250803d0776341401d41118002044416480c4822307940008927103a03145f5824b0b7207a40f88111091e09044608f0900510796000892701aa207406281e5124e244467387310e5a0874191859d08ae12720f2cbeb0d9a241a0f1c00305c507260e4804083c3340402541dd8b6e05ec3a940d58366035408d804d220600020a7c5f7007d035606282e3010e07840008445103a06cc49381b901aa077401f8089011e053c0f182c12285053e40e800103c206cc0ee803f124e06e42e38565029d078e2e382e511921dac3f98a2707b107860d9803d05c60784001804c83c3000440e891b03c205c448341e183ba00fc2e382e3007a4054171808d007a0fec043843701aa02243f983d283bf28e446440ef809a03bc17141dd8002207406289e303650766364860b01920fe401641d59c3e51d485b41d382aa066a0e8c5d7214d073e1fc8411121e01320e5ccfd0119070e0c681c2839327ac02541c5889e0fbc02792fb09323c4417941c3830601aa0dec1bd0111070648e955a8003022400081bd837a00f20dfc18102c6004a0dec75d013208ac82e804a836f171c34881b6837726cc01d41b99212241c0c18bea836f36d402541af811a3f4404c40f3810e1114079808c82970894122820a825b0eac01d40f58f82012a000c1b3018a00fc62380c5007e02240d98829104e207400080c101d708e417140c1830a243c1fc814901124a7c21280050076005c020804b003e01dc307860b128a13740cd81152242423c0b981751e12363c98b80c080ef032401b8e3d005900de3b8876f01c500b601e808701d6484200fc039001245e200bc185029202343ae8091011e190c28d86090096251426e819b01c6058c0c0801305b2003401c8ca90f82) (ReplayFast.packedGroup 6 0x1aa04ec5c701390156066805481033f64040408b8eba20a4045409f9b2e2cfa04ec5f7014e3f8a045c2290f15020e0c181ec80ef002c3e88001007e02440db87d1007a1f4400580770116020c0d782e281072a940c68183253e3d2203bc7d100160244042807b011a026484a804a8017002c03b4081800201e60de803e80ef3f641718fd9035e00f2033c34104410156464959b0f1d011e19a80252b361e3201bc81d18aa1e240be8024805f450446a401782e605fc0cc400ba20600043e8803f00f6012c04680171996002c0178435017e110c21c844105c60d041d1809d007a00dc01c885f0eb6327460084f109da0ccc19a8046805f002c3e88001007e032c665807b00960234047801700aa00e401e806702e205440bb819902b256ac1718bcf005d019e3ad885f0b8e23246038233066a0d4c115822f0bf500be0b88151005e02740bb8199033e0584211829d02e6004c0ba85ed07de0bfca1540558fa202d400b800b0fa2000401f80cb011a027c02a80378eda00041a08079006e019c09580a1001e31c44eb83f101524a7c21280f100ee041a03cc459018621ec28181c7023d015601e85c7010e03a4700832f0ebe1d842e385f900aa3a34010405d9192566c60340378eda0d045d489db1e0a0fc41f781670106200c151801309fe02ba005c7d10096010403d80810fa2000400b804b00f600fc66580cb008202d42e2808f007a002c37a8f3500f213ac4c085f900aa449c498855e80171db40b8800b00ba05fc0bd9333006e004c212816d0546457440d81610bd9027e0bb800a813b339c0bb8151005e06640ad816d00d5019e43d8111151e026a02ec87d10f6019c02e40758bba004a033c17f0025002e0b8876d00ba4ccc005405d90fa21ec0098173020a056c40092a080ab171c8674037975207ea005c171006e056c0b0929f00d6002c022c16d259100de5fc81d2805f05dc0b881510335005e3e88248801705540624001806e01147ec808d007a002c01b8fd9012200042eb8041007a012c0b5811703fa099c0a485c3002e03748578f351a02139c01c802f1142363a00bc08d011e02fc04380631e6a0cbc08084eb12723a348508a1b12990006000806680170e9404c4001802e00040058fd900aa017471e81390ee6075202ec001002e002c7ec80550c86049c01b8091007a012c046810d011620fc0748087017e0cbc698823700ba154c94f8227121e0a7410c825f053e04dc03a87c1007101d685d809880bb03a4046803d010e286c1978e8d011e17ac03a89490eb20274511820f014203ec0514055806e0244373803d00960234086808b107e00ec02e81db0682050c391868f039e3da421a809b070d002e00b8001006e17ac7ec804b03660224069809100aa049c321809f1c7a42dc5cc81130b3213040d1800b018611a204fc03d011a03a404380bf065e3a3403a84d50a5216a4349856680ab005c01b8fd901221b9c0698089036600f4025808d00760e9c0ed80551112017471e90a10e461c9c50c868f018204ec064860f099247e43c781cf045a3da422080ac80bb02340ed83a70dce023c04380bf065e42fc07c8bfd081a28640c7847505be2552006c6350c6e140400695e4802f00dc000818500ba06040df80b70dc223c47ec808f011a012c01e81b30112034c0488017013e00ea00bc03d030a146c0e880e7099207cc3c783f9253e08b42a98016813f17ac1d381db0e4e030409d80c90e36183c04f84c9045a1e3a060c5170a2a3e7a05bc185021a0a8c045823f107e056c950409f8e46459c10f405d84b606640cd864322be251402e40018002019e01b80459fb203aa000c06700020114678829d054e061401b8fd9009600f4020809104321734700808706822f2c92d8038808b000408b86d1030a1a3c01b8fd9011a012c01e804101a6024406f85cd003e380404383411c7a1dbc901809f0c1a0114aa68e2b018d027e0ae82408003019c01b8001107e243c1fc929f084a01a47ec804b0082024405b80c90c1e25145d7809e816f010401b8091009600b41a08bcb013f27dc01c40778ee614fc409406982b60454002c21702e6305a000c067006e3f64046804b007a01040698091003e00040ce85cd1c02021c1a08e3d0ede1dc4002860b0c1e01144a2920323f255342b8890f018e0f7c0b78f09013d001671e87710ede0d040ae8cbb01ca02dc01d8c55039e3da421a838d04a60c02000cfd9008200dc025801f01a600f40338001011a01a462a81f3039e4a7c2a98005018200ec11680770c1e13243c7409f868238f43b884692a9a0e3412987af05a501a60b6823d0c1e1824073804480cf00dc034868f1fb2019a034cccb006e022c034810b120e20745d4817d024606840cb860f128a2e847ec808f011a012c03d8041012216bc79a87210d2628fa034c0371fb20156665805480cf012c03d809101be383202ac04b00f602248618090806f015431f85d701b200da02ac0370fba440c02a80670351015601b91030fba01540a480679fb200f402082e301a6413202ac03722061f743648fd9011a00f402082e301a60cc41fd81792096183c4a291030d92045415689e3032e212c215403780aa01a403386c90c7e175c3048b99096a03b40a984ab002633a4071824d28fa32a40198037194d019e02a806919d218fc2eb81532496))) (q (q (ReplayFast.packedGroup 6 0x5408d4021844a1dec00ec34f03bd0036493956b18e1002e1908012800f0004003800d0176001c665800b001a03a4003807b007e00f4000804d105e302400e400b800e332c005401d8002013441786b111ee0b8c1fc801c80170004006804d000e01ec01f803d011e20d441788f5241e16cc022804900150076000804d003a026499b8088803b04e40aa8f05054a0954a97400d8fa2001e00e800701d208ec01f800d019a0092003c007003b000411d808d001a009a003c001001a08ec048803f00960134352803d000e00e43e08ec71b6a1724010801c800f003411d803f019a00f40128087000200fc026804b019a0264003805305c6018c01b85c30b8e1db4438802a804b0004048804b009a00f472080410132001ca8682e323f600ea00ec001009a024435288f9082e483c00e802480c7000410e804c806f0004197804d01221a949d88040802b21c4102400d806e003401c875b007e00f402580cd0f82005407483590b8617142e3804102ee31ec02ec03b0756026200ac00100721f043ad804d011e00542e585c900ba301c112893900c608b401286ad1299018e35785fc80bb000402680150b921f047638021907620e467a8020802b1f0400a40258b9600942fe4047882e08b4859404599ea2324833920f008d00160b68cd3000900de006802e802b1d6c02e400d847600fc01e8015008a033401b80e9010e0cbc00640558002021c02a804c801b0264000804b0c8e00f402680530b86171c6fd8177080e003417140538fb601941158db920ba1d843af806e806f0004323804d02263e2c01b8cb70d36072a022c23b007e010401e801500a6033402280e9010e0cbc04c8001019a012c01f85c5009a1f6c6dc80630ec21d7c032806f80e20082032c83b1be9018e000804b0fb600fc2e2804d1b6a37ec47981f8808b000443880410b8a013404c804504c6018a022c00100961f6c026808d21a633f440e869b0089018e7c585c5124e07c41dd930d029a043c00985f50d1e077202acd090119014e11d80d3036600fc02085c500aa00f2022c1f7042a14140768d8f02aa2f2a01bc17702a218da015c205149a30bc0b0814e802b08ec01e803f0076035c04c83ab1b72012a000c001002a247c01b802b013200f4052804500dd00ae0158036808b311c00040378002005403980370fa200f43e8807b018e026201bc001002a01cc03c80af006e04246944037802a440c04f87d9002a000402281f1123e42f41c780e903624c340988ae115b6171c56f84d703ca3dac26b8001002a07c448f832d067a0cfc70580130b6e1d4c2ca875d0002022c6a6878d006e014c5d984a3205d011600a804515a22b1c3ae85c71192440c630404580ee42f2015c001188e1f4200ac02b00ca00f400a8087065e02640748001010609ec02280b5008202742e681451c021d7c3b080410b9a012c7138062810700ac01e80d30366026412190f280cb00ac01f803d0122026400a80870002019413d804500f6010406f80b521aa00ec04180a7015a02da041c5c5065e1a4450e8e4f018a3cca037d0d700f5019603c802b9faa00560008083123a032c060806f01a2108422789b1068202c48fd80af1e0200ac03b8fa1093a0c8c154821b1e224b9c9cb801500ca07044558cbd11ad03060008083123a01bc0688421089e26c41a080b101820eec6b98f01071a3e8424e821306460aa2068cfdd019501be0658001010601bc7ee40cb8002020c13d803d01a6020c000827b013208ac06a82430f15020e3e8809900f600f40418041008a031a041c7d1007a026403d8083018f435c04440838c261f4405a8341012201ec04180330096031c2d7876d209e00fc7c986e4818f1f4401c804100f62e5402540c58fa2023c34888c91c5a1992031c10300c503060008421038902be000891d0372212c62a81c319a101163e88091008a02bc01f87d1007a000405a91fb0376020a057c0450fa202bc05a40458fa2026403d8087008a02dea548038808b1f4405a80b7007e024403d8045143a012a05bc5d7000200cc23d81470eda2932022c045031a02b2058c001089e4baa041c0010842113c4d883411e0a0e8c97582a300a205cc0b6817502aa004c5d4806b0ee6204c2ce8082815f000422784211e0a05ac09c847a815b2ea4000876d016207dc0c1818900d5029e000842101c102060a881bf010102760c280448103067c0cc817300250116000842101025734022815481030004210890f2b9a07a40b08165101217b40eb92ea80ef0edc084400b8bf2157c0688a228003000400580a700ee023401f803d0122023c07586910dce0f2429a8e4f0b8e17d426889811276027203bca7d11b20ecc05380810fda01dc444800b00022b1c56685c70dce1a4439088d50be2156c2898665094e16042998bab058d02a68b08664814f020403b800b1fb2029c05680ea814f3f64000803f011a01dc040883f0fda02fc043803d01d20cbc05382e307f603cc13f8219152a43847468eed20e25922053c077010220fc057808100ee20fc002929f2592055405480a718fe0a8c105938a814f4a7c1f9829d014e243a054c83f000a4a7c05480ff053a058437440ad907e001405680af8306056c0348dc302a902b62ee8341253e4b241f883f502aa116c14e801300d605940c681e88153020c0cc80a7831a) (ReplayFast.packedGroup 6 0x13401e8001011a222400182e30012001c2eb863f001a026486981b31c7a050c04a400d811a01340478087017e015419782110cae250c36f8245045a00344c78995063246c2006c63f02d202ca005c44f03e201b41dd8134800323640048717007a013404780070bd6003446c800b0082002401e804d011e001c2f5801100f601944178047001e006404c822b2166106400e8087065e051487980010ec21d7c34f894900ae288c4d381011de20d841b5805b089a033a00ec04d00f620bc04c822b21660fe43b6808f089e0d0497183ef053a00d402891c5007600742a9806100d6059c89e401d905e42cc20c8047129200743c582791445007641788c50f1500663b6814902d2005c0fa80850025003e46c804d007a002c008800f00f5004646c8467001200f40268007111200643b688710022007401182e3041e49a404c8f8b0456012c85983f9004a021c618832f009a08ac8598419008e023c4ab89931bea30cc1b084c9008603240c5803a804b012c493844f068208d4971803b1ae6010c660838c804700f4342804c803b21c43b68927009a207404c822b00060b8c095881310b62fb41818871221a08dc13a401991b200e402080110dea236402085cd03c1004646c804d001200f40038169008a078a005c8d900121c5c01e804d011e001c2f5800b001b2914044400b800e002446c803d009a023c00880470016019409080b503ae026411590b307f23c1447a800d0c7e1a7c350894921e6288c05180331745003e35882e2801b18fc012400b8022001c004863f11b200f4493801d00e20b8c006800b02421db4438800e801701c4171804d008e00e4005808711ea1fb4026808f0d3e1a840114011800e002431f88d9007a013440e882f00f6249c00e802902421db4438800305c6003e0958019001e083c638885b002249a424787508053001c00488d9009a20bc03d801d107220ec01e80290056002c04383c900721fb4026808f0656008e108832f0eb6008a015c0b9009900a601c875b009a20bc03d883910761fb404786a100060b8c0058087065e0844011c03711910076493863f0bae05a40bb80290ea2066414b863680132364004801d011a013401e8021974e01ea00ec0210012014c46c804d017a00f4015801c8043002402988d9009a02f40468091007a023c0108041004600e4015c00300d223dc1718089103a00aa011c75b10da008c07b895d10de0b9c3514021801223640108090805721c43b6812b10264464049402191b20134046803d000e012401081b31749008602680bd011a00f404785eb20ce34cc79f8cfd127a1a3c34a8965010200142ee8087017e00b47b48096801300240108cca8047419c69982068043002446c802b0082037c048803d009a023c00385eb003a01cc171801500f20224069806920ce34cc79f83f900ae24f44a489a712ca00843c78023010e0cbc46482b106c2570c26d850f1f7d008e00385eb089e0d0404c83ef0fb609fc127401d81ea00e2004c8d90056024401e804d000e002403d80650092020c02080df0122013403d83ff105e119c04785eb20ce34cc79f88f711ea3c344a4895700ae0fe43478953134e0074043832f004608ac6fa81450f163bc425488c30ec2016c081861a8047264c011888f05be0c5a011c865040206b42268368803b05243b6844f06824b8c78283ef02e601440ba82a3227a066c00980631f61002646c802b0082037c0488007001201cc171803d009a001c020801500f202247bf80d3011e01a46998f3f129236c4112801c802b013440e81b3002a1db443886950b9a02a2004c03d009a023c01c80490792008c03c8089001200c203cc8f51e1a1a3c0224023809a20e441d882503660f243ad808f1e7e25244ad8023010e0cbc10882911192052c51c40239e7e20e441d83c90bd600fc34a89f7004623e201fc149007d00ae46c802b00f6019401e80070132031c026807b105e024403c82e30bae1db4786807f010b0a8c08e81611499020e04480d3010a3dfc417878b1f3e3484246407f91ea3c34347808080f30134358807a80572364015807784860262039c03d00e3000c026402b91b200ac037c08911b200f40268db104560262015c8d9000e00ac01c8091009a01bc0148f0d0122013434a88710eda2074050812b001e375c008c76d25c601fc3dc811f024a4b340eb801080df236402440018002069a034c00101b5019600080ba80c70004748406180023a7202fc00100c1014e000805e809b0004026402b8002024401e804d011e1e4c01581b30112002400180319efe1d6c6998f3f12a2264468982030ff100ae00085d7012200f402685eb009200a47868001009a20e441d881d01221a541e487ed0f26023c79f88f907f2008c0188087089e0d0478283ef0546095c1c692e70232305c0948012804724f44bb894d134a1d6c01187651192136c3d0898e8047008c1a8834f0aae470a014c5d7005600140eb81630051012600080ee8017003431f85d702a6002a022c149000a00ac1048114805700ac00292a3269e0fc414e85ed00d605840c88114807f00ac0029546806f0cbc3ad894d12a2263c4c8820c8057064c42080688053059407f4027907623dc15e878a801b18fc66986cb03de107c006924c804b05a412e400b8052249c60b88b7117216dc0054015903a)) (q (ReplayFast.packedGroup 4 0x3e2c0ab807d01ce3c24009806b0b6e0c8c7e5875700b210c2002c001000a3f5c0da40058476000400180e9021200f41d5803b012201341b3838f000e02ac115807305c647ec097804f256a010443b82512a9a00543b784ff00f21ec404487bb1b61000e000802f007a0174017803d0002057c0018927005e00f4026800101d2001c00581e280070004017803d00ba049c001802f01be01040488039007a023c02680070bd61d6c02587c109e634cc00f8005011a02f40a080271a0231cc49e8949118e174451c81ff12ca0c4a002c091000203a411c82e313ee00fa001c001000a000c01e815f007a0004074891500b9000e0018001000a3f5c0748915075e55245594005800200bc01e805d005e00f400080e902be47ec075400381fa2ba2000c00111b201da000c8d9007a0134000808d0042000446c803d0006015404c4003800a2364026803d0002023405e800305c60024003800d013208ac869881d03661db44388813041e2fb44a292690096443411b838b0c221934745803a801b0d042eb812100ce030c04d8110800b2364000808d007a013404780390eb600340208005010e02fc19789430b9e21b451d400591b200f402680070012000c1718039001a003c0e4814902d20012007c8d900dd001600b800503ea01d2006c8d90072) (q (ReplayFast.packedGroup 2 0x1dbc622400b800203a4004823b0122000c1c7807b00be002c05a844f0682529c00d81cd009616bc0f5400b8476013401e81e3000203a411d91fb000b001404c4009800608ec03240038002000c0da80011fae000e0008109000600161db812d0079000e00080e900060014493838f03e2001c986864d00da) (ReplayFast.packedGroup 1 0x608ec01e815f0001000e11d8001000a001c001800101d20024005838f047607c405a813d025e013c63b92a304a2553426e853702d6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314785 : (runProg 6 (evenMask 217) (s2314785,get4 s2314785 0) p2314785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h44 h50 h58 h59 h61 h63 h64 h84 h90 h100 h114 h122 h123 h125 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2314785 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2729,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z798 1),Z3923,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1485,Z2154⟩,⟨⟨(R u71 Z303 71),(R Z2854 u127 127),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1006,Z3996,Z1006,Z1006⟩,Z1618,Z2320⟩,⟨⟨Z490,Z3199,Z490,Z490⟩,⟨Z1158,Z4071,Z1158,Z1158⟩,Z1786,Z2410⟩,⟨⟨(R u6 Z638 6),Z3495,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1362,Z4156,Z1362,Z1362⟩,(R u7 Z1962 7),(R u50 Z2551 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2755,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z847,Z3944,Z847,Z847⟩,Z1511,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2890,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1043,(R Z4016 u90 90),Z1043,Z1043⟩,Z1639,Z2339⟩,⟨⟨Z524,Z3307,Z524,Z524⟩,⟨Z1198,(R Z4090 u100 100),Z1198,Z1198⟩,(R (R Z1824 u44 44) u164 164),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z676 70),Z3613,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1384,Z2011,(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨Z141,Z2782,Z141,Z141⟩,⟨Z905,Z3960,Z905,Z905⟩,(R u63 Z1543 63),Z2252⟩,⟨⟨(R u65 Z409 65),Z2911,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1077 6),(R Z4034 u84 84),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1682 65),Z2362⟩,⟨⟨Z557,Z3351,Z557,Z557⟩,⟨(R u121 Z1255 121),(R Z4109 u100 100),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1886,Z2473⟩,⟨⟨(R u71 Z726 71),Z3756,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1420,(R Z2063 u100 100),(R u50 Z2650 50)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2813,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z956,Z3980,Z956,Z956⟩,(R Z1584 u127 127),Z2285⟩,⟨⟨Z448,Z3096,Z448,Z448⟩,⟨(R u7 Z1122 7),(R Z4052 u90 90),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1743 u100 100) u114 114),Z2382⟩,⟨⟨Z599,Z3413,Z599,Z599⟩,⟨(R (R Z1293 u58 58) u154 154),Z4129,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R u6 Z1923 6),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z766,(R Z3907 u90 90),Z766,Z766⟩,Z1459,(R u121 Z2104 121),Z2666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2736,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z811 1),Z3929,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,(R Z2164 u122 122)⟩,⟨⟨(R u71 Z311 71),Z2859,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,Z4000,Z1019,Z1019⟩,Z1624,(R Z2326 u125 125)⟩,⟨⟨Z500,(R (R Z3206 u122 122) u125 125),Z500,Z500⟩,⟨Z1168,Z4075,Z1168,Z1168⟩,(R Z1796 u100 100),Z2419⟩,⟨⟨(R u6 Z647 6),Z3517,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1372 u123 123),Z4162,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R Z1979 u167 167),(R (R (R u50 Z2562 50) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u50 Z2760 50),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u50 Z858 50),(R Z3948 u90 90),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1523,Z2203⟩,⟨⟨(R u1 Z376 1),Z2897,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),(R Z4020 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1649 1),Z2343⟩,⟨⟨Z528,(R Z3311 u127 127),Z528,Z528⟩,⟨(R Z1214 u84 84),Z4094,(R Z1214 u84 84),(R Z1214 u84 84)⟩,Z1860,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z686,Z3644,Z686,Z686⟩,Z1388,Z2022,Z2627⟩⟩,⟨⟨⟨Z164,Z2793,Z164,Z164⟩,⟨Z919,Z3964,Z919,Z919⟩,(R u63 Z1550 63),Z2259⟩,⟨⟨Z421,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z421,Z421⟩,⟨(R u70 Z1091 70),(R Z4038 u84 84),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,Z2367⟩,⟨⟨Z565,Z3372,Z565,Z565⟩,⟨(R u121 Z1261 121),Z4114,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1895,Z2478⟩,⟨⟨(R u71 Z732 71),Z3866,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,(R u57 Z2072 57),Z2654⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u63 Z2820 63),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z963,(R Z3984 u90 90),Z963,Z963⟩,Z1599,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R Z468 u90 90),(R (R Z3100 u122 122) u123 123),(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u7 Z1130 7),(R Z4057 u90 90),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1747,Z2386⟩,⟨⟨Z610,Z3422,Z610,Z610⟩,⟨(R (R Z1344 u59 59) u155 155),Z4135,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R u70 Z1935 70),(R u57 Z2505 57)⟩,⟨⟨Z775,Z3911,Z775,Z775⟩,Z1466,Z2112,(R (R (R Z2697 u84 84) u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2745,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z826 65),Z3933,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1494,(R Z2169 u122 122)⟩,⟨⟨Z315,(R Z2882 u184 184),Z315,Z315⟩,⟨(R Z1028 u5 5),Z4006,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1629,Z2330⟩,⟨⟨Z507,(R Z3210 u122 122),Z507,Z507⟩,⟨Z1176,Z4080,Z1176,Z1176⟩,Z1805,(R Z2432 u127 127)⟩,⟨⟨(R u6 Z653 6),Z3524,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1376,(R u71 Z1994 71),(R (R (R u50 Z2567 50) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u50 Z2765 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z895 u84 84) u90 90) u114 114),Z3952,(R (R (R Z895 u84 84) u90 90) u114 114),(R (R (R Z895 u84 84) u90 90) u114 114)⟩,(R Z1532 u90 90),Z2211⟩,⟨⟨(R u1 Z385 1),Z2902,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1060 6),Z4024,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1659 1),Z2351⟩,⟨⟨(R Z548 u140 140),Z3317,(R Z548 u140 140),(R Z548 u140 140)⟩,⟨(R u57 Z1223 57),Z4099,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1874 u5 5),Z2465⟩,⟨⟨(R u7 Z700 7),Z3666,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1392,Z2034,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2802 u114 114),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z939,Z3970,Z939,Z939⟩,Z1562,Z2268⟩,⟨⟨Z431,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z431,Z431⟩,⟨(R u70 Z1100 70),(R Z4043 u84 84),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u50 Z1701 50),Z2372⟩,⟨⟨Z576,Z3378,Z576,Z576⟩,⟨Z1275,Z4119,Z1275,Z1275⟩,(R Z1903 u69 69),Z2484⟩,⟨⟨Z746,Z3898,Z746,Z746⟩,Z1445,(R u57 Z2080 57),(R u50 Z2658 50)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2833,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z967,Z3988,Z967,Z967⟩,(R (R Z1610 u64 64) u160 160),Z2304⟩,⟨⟨(R Z473 u90 90),Z3158,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u71 Z1144 71),(R Z4061 u90 90),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1752,(R u63 Z2390 63)⟩,⟨⟨Z619,Z3441,Z619,Z619⟩,⟨(R (R Z1348 u59 59) u155 155),Z4141,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,(R u70 Z1944 70),(R u121 Z2529 121)⟩,⟨⟨Z784,(R Z3915 u100 100),Z784,Z784⟩,(R Z1477 u125 125),Z2126,Z2704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2751 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z835 65),Z3940,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1500,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2886,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z4010,Z1035,Z1035⟩,Z1635,Z2334⟩,⟨⟨Z516,Z3303,Z516,Z516⟩,⟨Z1186,Z4085,Z1186,Z1186⟩,(R (R Z1820 u44 44) u164 164),Z2437⟩,⟨⟨(R u70 Z668 70),Z3550,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1380,(R u71 Z2002 71),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u50 Z2770 50),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z899,(R Z3956 u100 100),Z899,Z899⟩,(R u63 Z1538 63),(R Z2220 u123 123)⟩,⟨⟨(R u65 Z402 65),Z2907,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1071 6),Z4029,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1675 65),Z2358⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3321,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R u57 Z1231 57),(R Z4104 u100 100),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1880,Z2469⟩,⟨⟨(R u71 Z717 71),Z3696,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1400,Z2051,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2807,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z948 u84 84),Z3974,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1571,(R Z2274 u100 100)⟩,⟨⟨Z440,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),Z440,Z440⟩,⟨Z1110,(R Z4048 u90 90),Z1110,Z1110⟩,(R u50 Z1710 50),Z2378⟩,⟨⟨Z580,Z3385,Z580,Z580⟩,⟨Z1283,Z4124,Z1283,Z1283⟩,(R u6 Z1915 6),Z2488⟩,⟨⟨Z755,Z3903,Z755,Z755⟩,(R (R Z1454 u61 61) u157 157),(R u121 Z2096 121),(R u50 Z2662 50)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2839,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z975 u148 148),(R Z3992 u100 100),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1614,Z2311⟩,⟨⟨Z480,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z480,Z480⟩,⟨(R u71 Z1152 71),Z4066,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1769,(R u63 Z2398 63)⟩,⟨⟨(R Z628 u69 69),Z3469,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1354,Z4145,Z1354,Z1354⟩,(R u70 Z1950 70),(R u50 Z2544 50)⟩,⟨⟨Z790,Z3919,Z790,Z790⟩,Z1481,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2722 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2730,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3924,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1486,Z2156⟩,⟨⟨(R u71 Z308 71),(R Z2856 u127 127),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1009,Z3997,Z1009,Z1009⟩,Z1619,(R Z2323 u125 125)⟩,⟨⟨Z493,Z3200,Z493,Z493⟩,⟨Z1163,Z4072,Z1163,Z1163⟩,Z1789,Z2412⟩,⟨⟨(R u6 Z641 6),Z3498,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1365,Z4158,Z1365,Z1365⟩,(R u7 Z1965 7),(R u50 Z2553 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2756,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u50 Z849 50),(R Z3945 u84 84),(R u50 Z849 50),(R u50 Z849 50)⟩,Z1516,Z2198⟩,⟨⟨Z368,Z2891,Z368,Z368⟩,⟨Z1045,Z4017,Z1045,Z1045⟩,Z1640,Z2340⟩,⟨⟨Z525,Z3308,Z525,Z525⟩,⟨Z1204,Z4091,Z1204,Z1204⟩,(R (R Z1825 u44 44) u164 164),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z677 70),Z3632,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1385,Z2016,Z2623⟩⟩,⟨⟨⟨Z161,Z2783,Z161,Z161⟩,⟨Z907,Z3961,Z907,Z907⟩,(R u63 Z1544 63),Z2253⟩,⟨⟨(R u65 Z411 65),(R u57 Z2926 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1079 u150 150),(R Z4035 u84 84),(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u65 Z1684 65),Z2363⟩,⟨⟨Z559,Z3352,Z559,Z559⟩,⟨(R u121 Z1257 121),(R Z4110 u100 100),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1889,Z2474⟩,⟨⟨(R u71 Z727 71),Z3817,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1422 u84 84) u90 90),Z2064,(R u50 Z2651 50)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u63 Z2814 63),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z957,(R Z3981 u84 84),Z957,Z957⟩,(R Z1585 u127 127),Z2294⟩,⟨⟨Z451,Z3097,Z451,Z451⟩,⟨(R u7 Z1124 7),(R Z4053 u90 90),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1744 u114 114),Z2383⟩,⟨⟨(R Z601 u5 5),Z3415,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1294 u58 58) u154 154),Z4130,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,(R u6 Z1924 6),(R u57 Z2499 57)⟩,⟨⟨Z768,(R Z3908 u90 90),Z768,Z768⟩,Z1460,(R u121 Z2106 121),Z2667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z814 u145 145),Z3930,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1491,(R Z2166 u122 122)⟩,⟨⟨(R u71 Z312 71),Z2863,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1022,Z4003,Z1022,Z1022⟩,Z1625,(R Z2327 u125 125)⟩,⟨⟨Z503,(R (R Z3207 u122 122) u125 125),Z503,Z503⟩,⟨Z1170,Z4077,Z1170,Z1170⟩,(R Z1797 u100 100),Z2421⟩,⟨⟨(R u6 Z648 6),Z3519,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1373 u123 123),Z4163,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1988 71),(R (R (R u50 Z2563 50) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2761,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u50 Z860 50),Z3949,(R u50 Z860 50),(R u50 Z860 50)⟩,(R Z1528 u90 90),Z2205⟩,⟨⟨(R u1 Z377 1),Z2898,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1054 u69 69),Z4021,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1650 1),Z2345⟩,⟨⟨Z529,(R Z3313 u127 127),Z529,Z529⟩,⟨(R Z1215 u84 84),Z4096,(R Z1215 u84 84),(R Z1215 u84 84)⟩,Z1864,Z2462⟩,⟨⟨(R u7 Z688 7),Z3651,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1389,Z2023,Z2630⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z2794,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z921,Z3967,Z921,Z921⟩,(R u63 Z1552 63),Z2261⟩,⟨⟨Z424,(R u121 Z2942 121),Z424,Z424⟩,⟨(R u70 Z1093 70),(R Z4039 u84 84),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1695,Z2368⟩,⟨⟨Z569,Z3373,Z569,Z569⟩,⟨(R Z1263 u90 90),Z4115,(R Z1263 u90 90),(R Z1263 u90 90)⟩,(R Z1900 u69 69),Z2479⟩,⟨⟨Z735,Z3868,Z735,Z735⟩,Z1431,(R u57 Z2074 57),Z2655⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u63 Z2821 63),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z964,Z3985,Z964,Z964⟩,Z1601,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z469,(R (R Z3101 u122 122) u123 123),Z469,Z469⟩,⟨(R Z1132 u151 151),(R Z4058 u90 90),(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1748,Z2387⟩,⟨⟨Z612,Z3424,Z612,Z612⟩,⟨(R (R Z1345 u59 59) u155 155),Z4136,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u70 Z1938 70),(R u57 Z2506 57)⟩,⟨⟨Z777,Z3912,Z777,Z777⟩,Z1468,Z2117,(R (R (R Z2699 u84 84) u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2747 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z830 65),Z3934,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,Z2170⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z2883 u64 64) u184 184),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1031,Z4007,Z1031,Z1031⟩,Z1630,Z2331⟩,⟨⟨Z510,(R u63 Z3231 63),Z510,Z510⟩,⟨Z1178,Z4081,Z1178,Z1178⟩,Z1811,(R Z2433 u127 127)⟩,⟨⟨(R u70 Z661 70),Z3546,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1377,(R u71 Z1997 71),Z2594⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u50 Z2766 50),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z896 u90 90) u114 114),Z3953,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,(R Z1533 u90 90),Z2214⟩,⟨⟨(R Z391 u137 137),Z2903,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1063 6),Z4026,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1661 u161 161),Z2354⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3318,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,⟨(R u57 Z1225 57),Z4100,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1875 u5 5),Z2466⟩,⟨⟨(R u7 Z701 7),Z3670,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1393,Z2039,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2804 u114 114),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z942,Z3971,Z942,Z942⟩,Z1563,(R Z2270 u100 100)⟩,⟨⟨Z433,Z3052,Z433,Z433⟩,⟨(R u70 Z1102 70),(R Z4044 u84 84),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1704,Z2374⟩,⟨⟨Z577,Z3380,Z577,Z577⟩,⟨Z1277,Z4120,Z1277,Z1277⟩,Z1905,Z2485⟩,⟨⟨Z749,Z3900,Z749,Z749⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2081 57),(R u50 Z2659 50)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2835,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z968,Z3989,Z968,Z968⟩,(R (R Z1611 u64 64) u160 160),Z2306⟩,⟨⟨Z474,Z3178,Z474,Z474⟩,⟨(R u71 Z1146 71),Z4063,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1754,(R u63 Z2392 63)⟩,⟨⟨Z622,Z3443,Z622,Z622⟩,⟨Z1350,Z4142,Z1350,Z1350⟩,(R u70 Z1946 70),(R u121 Z2531 121)⟩,⟨⟨Z786,(R Z3916 u100 100),Z786,Z786⟩,(R Z1478 u125 125),Z2135,Z2707⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2752 u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z837 65),Z3941,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1502,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2887,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1037,Z4011,Z1037,Z1037⟩,Z1636,Z2335⟩,⟨⟨Z519,Z3304,Z519,Z519⟩,⟨Z1187,Z4086,Z1187,Z1187⟩,(R (R Z1821 u44 44) u164 164),Z2439⟩,⟨⟨(R u70 Z670 70),Z3583,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1381,(R u71 Z2003 71),(R Z2617 u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u50 Z2771 50),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z900,Z3957,Z900,Z900⟩,Z1539,(R Z2221 u123 123)⟩,⟨⟨(R u65 Z403 65),Z2908,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1073 6),Z4030,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1676 65),Z2359⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3323,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R u57 Z1232 57),(R Z4105 u100 100),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1881,Z2470⟩,⟨⟨(R u71 Z720 71),Z3743,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1407,(R Z2059 u100 100),Z2647⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u63 Z2808 63),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z952,Z3975,Z952,Z952⟩,Z1572,Z2276⟩,⟨⟨Z442,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),Z442,Z442⟩,⟨(R u7 Z1113 7),(R Z4049 u90 90),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1715,Z2379⟩,⟨⟨Z583,Z3386,Z583,Z583⟩,⟨Z1286,Z4126,Z1286,Z1286⟩,(R u6 Z1918 6),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z758,Z3904,Z758,Z758⟩,Z1455,(R u121 Z2098 121),(R u50 Z2663 50)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2844,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z976 u148 148),Z3993,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1615,Z2313⟩,⟨⟨Z481,(R (R (R Z3182 u61 61) u64 64) u190 190),Z481,Z481⟩,⟨(R u71 Z1153 71),Z4067,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1772,(R u63 Z2399 63)⟩,⟨⟨(R Z631 u69 69),Z3470,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1356,Z4153,Z1356,Z1356⟩,(R u70 Z1951 70),(R u50 Z2545 50)⟩,⟨⟨Z791,Z3920,Z791,Z791⟩,Z1482,(R (R Z2142 u58 58) u170 170),(R (R Z2725 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2732,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z806 1),Z3927,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1487,Z2158⟩,⟨⟨(R u71 Z309 71),(R Z2857 u127 127),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z3998,Z1013,Z1013⟩,Z1621,Z2324⟩,⟨⟨Z495,Z3204,Z495,Z495⟩,⟨Z1164,Z4073,Z1164,Z1164⟩,(R Z1794 u100 100),Z2413⟩,⟨⟨(R u6 Z642 6),Z3500,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1370 u123 123),Z4159,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1971 7),(R u50 Z2554 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u50 Z2758 50),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u50 Z854 50),(R Z3946 u84 84),(R u50 Z854 50),(R u50 Z854 50)⟩,Z1517,Z2200⟩,⟨⟨(R u1 Z370 1),Z2892,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z4018,Z1048,Z1048⟩,(R u1 Z1644 1),Z2341⟩,⟨⟨Z526,Z3309,Z526,Z526⟩,⟨(R Z1210 u84 84),Z4092,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1852,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u70 Z679 70),Z3635,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1386,Z2017,Z2624⟩⟩,⟨⟨⟨Z162,Z2787,Z162,Z162⟩,⟨Z913,Z3962,Z913,Z913⟩,(R u63 Z1547 63),Z2255⟩,⟨⟨(R u65 Z412 65),(R u57 Z2927 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1086 70),(R (R Z4036 u84 84) u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1685 65),Z2365⟩,⟨⟨Z560,Z3353,Z560,Z560⟩,⟨(R u121 Z1258 121),(R Z4111 u100 100),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1890,Z2476⟩,⟨⟨(R u71 Z729 71),Z3823,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1423 u84 84) u90 90),(R u57 Z2067 57),Z2652⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u63 Z2815 63),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z959,(R Z3982 u84 84),Z959,Z959⟩,(R Z1586 u127 127),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z454,Z3098,Z454,Z454⟩,⟨(R u7 Z1126 7),(R Z4054 u90 90),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1745 u100 100) u114 114),Z2384⟩,⟨⟨(R Z602 u5 5),Z3417,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1295 u58 58) u154 154),Z4132,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R u6 Z1925 6),(R u57 Z2502 57)⟩,⟨⟨Z771,Z3909,Z771,Z771⟩,Z1462,(R u121 Z2107 121),Z2678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z821 65),Z3931,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1492,(R Z2167 u122 122)⟩,⟨⟨(R u71 Z313 71),(R (R Z2880 u64 64) u184 184),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),Z4004,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1626,(R Z2328 u125 125)⟩,⟨⟨Z504,(R Z3208 u125 125),Z504,Z504⟩,⟨Z1172,(R Z4078 u100 100),Z1172,Z1172⟩,Z1800,(R Z2429 u127 127)⟩,⟨⟨(R u6 Z650 6),Z3521,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1374 u123 123),Z4165,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z1991 71),(R (R (R u50 Z2565 50) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2762,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u50 Z863 50),Z3950,(R u50 Z863 50),(R u50 Z863 50)⟩,(R Z1529 u90 90),Z2207⟩,⟨⟨(R u1 Z379 1),Z2899,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1056 u69 69),Z4022,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1655 1),Z2346⟩,⟨⟨Z535,(R Z3314 u127 127),Z535,Z535⟩,⟨Z1216,Z4097,Z1216,Z1216⟩,Z1866,Z2463⟩,⟨⟨(R u7 Z691 7),Z3661,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1390,Z2025,Z2632⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2800 u114 114),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z935,Z3968,Z935,Z935⟩,(R u63 Z1553 63),Z2262⟩,⟨⟨Z425,(R u121 Z2943 121),Z425,Z425⟩,⟨(R u70 Z1097 70),(R Z4040 u84 84),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u50 Z1696 50),Z2369⟩,⟨⟨Z574,Z3375,Z574,Z574⟩,⟨Z1271,Z4117,Z1271,Z1271⟩,(R Z1901 u69 69),Z2482⟩,⟨⟨Z739,Z3896,Z739,Z739⟩,Z1434,(R u57 Z2076 57),Z2656⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u63 Z2823 63),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z965,Z3986,Z965,Z965⟩,(R Z1608 u160 160),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R Z471 u90 90),(R (R Z3102 u122 122) u123 123),(R Z471 u90 90),(R Z471 u90 90)⟩,⟨(R u71 Z1139 71),(R Z4059 u90 90),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1749,(R u63 Z2388 63)⟩,⟨⟨Z616,Z3425,Z616,Z616⟩,⟨(R (R Z1346 u59 59) u155 155),Z4137,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u70 Z1940 70),(R u121 Z2525 121)⟩,⟨⟨Z778,Z3913,Z778,Z778⟩,Z1471,Z2122,Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2748 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z832 65),Z3935,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1497,Z2181⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z2884 u64 64) u184 184),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z4008,Z1032,Z1032⟩,Z1632,Z2332⟩,⟨⟨Z512,Z3301,Z512,Z512⟩,⟨Z1181,Z4082,Z1181,Z1181⟩,Z1812,(R Z2434 u127 127)⟩,⟨⟨(R u70 Z664 70),Z3547,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1378,(R u71 Z1999 71),Z2610⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2767,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z897 u84 84) u90 90) u114 114),Z3954,(R (R (R Z897 u84 84) u90 90) u114 114),(R (R (R Z897 u84 84) u90 90) u114 114)⟩,Z1534,(R Z2217 u123 123)⟩,⟨⟨(R u65 Z396 65),Z2904,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),Z4027,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1670 65),Z2356⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3319,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u57 Z1226 57),(R Z4102 u100 100),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1876 u5 5),Z2467⟩,⟨⟨(R Z709 u143 143),Z3689,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1394,Z2040,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z2805 u114 114),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z945 u84 84),Z3972,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1565,(R Z2271 u100 100)⟩,⟨⟨Z434,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),Z434,Z434⟩,⟨(R u70 Z1103 70),(R Z4045 u84 84),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u50 Z1705 50),Z2376⟩,⟨⟨Z578,Z3382,Z578,Z578⟩,⟨Z1280,Z4121,Z1280,Z1280⟩,(R u6 Z1909 6),Z2486⟩,⟨⟨Z751,Z3901,Z751,Z751⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2083 57),(R u50 Z2660 50)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2836,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z973 u148 148),Z3990,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1612 u64 64) u160 160),Z2307⟩,⟨⟨Z477,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z477,Z477⟩,⟨(R u71 Z1148 71),Z4064,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1760,(R u63 Z2394 63)⟩,⟨⟨Z625,Z3445,Z625,Z625⟩,⟨Z1351,Z4143,Z1351,Z1351⟩,(R u70 Z1947 70),(R u121 Z2532 121)⟩,⟨⟨Z787,Z3917,Z787,Z787⟩,(R Z1479 u125 125),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2710⟩⟩⟩,⟨⟨⟨⟨Z35,Z2753,Z35,Z35⟩,⟨Z840,Z3942,Z840,Z840⟩,Z1509,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2888,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1039,Z4012,Z1039,Z1039⟩,Z1637,Z2336⟩,⟨⟨Z521,Z3305,Z521,Z521⟩,⟨Z1191,Z4087,Z1191,Z1191⟩,(R Z1822 u164 164),Z2444⟩,⟨⟨(R u70 Z673 70),Z3602,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1382,(R u71 Z2004 71),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2777,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,Z3958,Z902,Z902⟩,Z1540,(R Z2222 u123 123)⟩,⟨⟨(R u65 Z405 65),Z2909,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),(R (R Z4032 u84 84) u90 90),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1679 65),Z2360⟩,⟨⟨Z554,Z3327,Z554,Z554⟩,⟨(R u57 Z1234 57),(R Z4107 u100 100),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1883,Z2471⟩,⟨⟨(R u71 Z721 71),Z3746,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1408,(R Z2060 u100 100),(R u50 Z2648 50)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2810,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z953,Z3976,Z953,Z953⟩,(R Z1582 u127 127),Z2281⟩,⟨⟨Z443,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),Z443,Z443⟩,⟨(R u7 Z1116 7),(R Z4050 u90 90),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1724,Z2380⟩,⟨⟨Z590,Z3390,Z590,Z590⟩,⟨(R (R Z1291 u58 58) u154 154),Z4127,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R u6 Z1920 6),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z760,(R Z3905 u84 84),Z760,Z760⟩,Z1456,(R u121 Z2100 121),Z2664⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2845,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z977 u148 148),Z3994,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1616,Z2315⟩,⟨⟨Z484,(R (R (R Z3183 u58 58) u61 61) u190 190),Z484,Z484⟩,⟨(R u71 Z1155 71),Z4068,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1783,(R u63 Z2401 63)⟩,⟨⟨Z633,Z3472,Z633,Z633⟩,⟨Z1359,Z4154,Z1359,Z1359⟩,Z1952,(R u50 Z2547 50)⟩,⟨⟨Z792,Z3921,Z792,Z792⟩,Z1483,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z2726 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2733,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z808 1),Z3928,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1488,Z2161⟩,⟨⟨(R u71 Z310 71),(R Z2858 u127 127),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1017,Z3999,Z1017,Z1017⟩,Z1623,(R Z2325 u125 125)⟩,⟨⟨Z496,(R (R Z3205 u122 122) u125 125),Z496,Z496⟩,⟨Z1167,Z4074,Z1167,Z1167⟩,(R Z1795 u100 100),Z2415⟩,⟨⟨(R u6 Z644 6),Z3501,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1371 u123 123),Z4160,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1977 7),(R u50 Z2560 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u50 Z2759 50),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z856,(R Z3947 u90 90),Z856,Z856⟩,Z1522,Z2201⟩,⟨⟨(R u1 Z373 1),Z2896,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z4019,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1647 1),Z2342⟩,⟨⟨Z527,Z3310,Z527,Z527⟩,⟨(R Z1212 u84 84),Z4093,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1853,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z682,Z3641,Z682,Z682⟩,Z1387,Z2019,Z2626⟩⟩,⟨⟨⟨Z163,Z2788,Z163,Z163⟩,⟨Z916,Z3963,Z916,Z916⟩,(R u63 Z1549 63),Z2256⟩,⟨⟨Z417,(R u57 Z2928 57),Z417,Z417⟩,⟨(R u70 Z1089 70),(R Z4037 u84 84),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1687,Z2366⟩,⟨⟨Z563,Z3359,Z563,Z563⟩,⟨(R u121 Z1260 121),Z4113,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1892,Z2477⟩,⟨⟨(R u71 Z730 71),Z3854,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1427 u84 84) u90 90),(R u57 Z2070 57),Z2653⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u63 Z2817 63),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z962,(R Z3983 u90 90),Z962,Z962⟩,Z1587,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z460,(R (R Z3099 u122 122) u123 123),Z460,Z460⟩,⟨(R u7 Z1127 7),(R Z4055 u90 90),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1746,(R u63 Z2385 63)⟩,⟨⟨Z609,Z3418,Z609,Z609⟩,⟨Z1322,Z4134,Z1322,Z1322⟩,(R Z1926 u166 166),(R u57 Z2503 57)⟩,⟨⟨Z772,Z3910,Z772,Z772⟩,Z1465,(R u121 Z2109 121),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2742,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z824 65),Z3932,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1493,(R Z2168 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z2881 u64 64) u184 184),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1027 u5 5),Z4005,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1627,Z2329⟩,⟨⟨Z506,(R (R Z3209 u122 122) u125 125),Z506,Z506⟩,⟨Z1174,Z4079,Z1174,Z1174⟩,Z1802,(R Z2431 u127 127)⟩,⟨⟨(R u6 Z651 6),Z3522,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1375,(R u71 Z1993 71),(R (R (R u50 Z2566 50) u58 58) u178 178)⟩⟩,⟨⟨⟨Z88,(R u50 Z2764 50),Z88,Z88⟩,⟨Z866,Z3951,Z866,Z866⟩,(R Z1530 u90 90),Z2209⟩,⟨⟨(R u1 Z383 1),Z2901,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z4023,Z1057,Z1057⟩,(R u1 Z1656 1),Z2348⟩,⟨⟨Z538,(R Z3315 u127 127),Z538,Z538⟩,⟨(R u57 Z1220 57),Z4098,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1869,Z2464⟩,⟨⟨(R u7 Z697 7),Z3665,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1391,Z2028,Z2636⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2801 u114 114),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3969,Z937,Z937⟩,Z1561,Z2265⟩,⟨⟨Z427,(R u121 Z2944 121),Z427,Z427⟩,⟨(R u70 Z1099 70),(R Z4042 u84 84),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1698,Z2371⟩,⟨⟨Z575,Z3376,Z575,Z575⟩,⟨Z1274,Z4118,Z1274,Z1274⟩,(R Z1902 u69 69),Z2483⟩,⟨⟨Z745,Z3897,Z745,Z745⟩,Z1436,(R u57 Z2078 57),Z2657⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u63 Z2824 63),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z966,Z3987,Z966,Z966⟩,(R (R Z1609 u64 64) u160 160),Z2303⟩,⟨⟨(R Z472 u90 90),(R Z3104 u122 122),(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u71 Z1142 71),(R Z4060 u90 90),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1751,Z2389⟩,⟨⟨Z618,Z3427,Z618,Z618⟩,⟨(R (R Z1347 u59 59) u155 155),Z4138,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u70 Z1941 70),(R u121 Z2528 121)⟩,⟨⟨Z781,Z3914,Z781,Z781⟩,(R Z1476 u125 125),Z2124,Z2703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2750 u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z834 65),Z3936,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1499,Z2185⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z2885 u64 64) u184 184),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1034,Z4009,Z1034,Z1034⟩,Z1634,Z2333⟩,⟨⟨Z513,Z3302,Z513,Z513⟩,⟨Z1184,Z4084,Z1184,Z1184⟩,Z1818,Z2435⟩,⟨⟨(R u70 Z667 70),Z3548,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1379,(R u71 Z2000 71),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2768,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,(R Z3955 u100 100),Z898,Z898⟩,Z1535,(R Z2219 u123 123)⟩,⟨⟨(R u65 Z399 65),Z2906,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z4028,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1673 65),Z2357⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3320,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u57 Z1229 57),(R Z4103 u100 100),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1879,Z2468⟩,⟨⟨(R u71 Z714 71),Z3690,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1395,Z2045,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2806,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z947 u84 84),Z3973,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1566,(R Z2273 u100 100)⟩,⟨⟨Z437,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z437,Z437⟩,⟨Z1105,(R Z4046 u84 84),Z1105,Z1105⟩,(R u50 Z1707 50),Z2377⟩,⟨⟨Z579,Z3384,Z579,Z579⟩,⟨Z1281,Z4123,Z1281,Z1281⟩,(R u6 Z1912 6),Z2487⟩,⟨⟨Z752,Z3902,Z752,Z752⟩,(R (R Z1453 u61 61) u157 157),(R u121 Z2093 121),(R u50 Z2661 50)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2838,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z974 u148 148),(R Z3991 u100 100),(R Z974 u148 148),(R Z974 u148 148)⟩,(R (R Z1613 u64 64) u160 160),Z2309⟩,⟨⟨Z478,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z478,Z478⟩,⟨(R u71 Z1150 71),(R Z4065 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1763,(R u63 Z2396 63)⟩,⟨⟨(R Z627 u69 69),Z3446,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1353,Z4144,Z1353,Z1353⟩,(R u70 Z1949 70),(R Z2537 u114 114)⟩,⟨⟨Z789,Z3918,Z789,Z789⟩,(R Z1480 u125 125),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2721 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u50 Z2754 50),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z845,Z3943,Z845,Z845⟩,Z1510,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2889,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,(R Z4015 u84 84),Z1041,Z1041⟩,Z1638,Z2337⟩,⟨⟨Z522,Z3306,Z522,Z522⟩,⟨Z1193,Z4088,Z1193,Z1193⟩,(R (R Z1823 u44 44) u164 164),Z2450⟩,⟨⟨(R u70 Z674 70),Z3603,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1383,Z2005,(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2781,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z903,Z3959,Z903,Z903⟩,(R u63 Z1541 63),Z2250⟩,⟨⟨(R u65 Z408 65),Z2910,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1076 6),(R Z4033 u84 84),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1681 65),Z2361⟩,⟨⟨Z556,Z3328,Z556,Z556⟩,⟨(R u57 Z1235 57),(R Z4108 u100 100),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1884,Z2472⟩,⟨⟨(R u71 Z723 71),Z3749,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1411,(R Z2062 u100 100),(R u50 Z2649 50)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u63 Z2811 63),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z954,Z3979,Z954,Z954⟩,(R Z1583 u127 127),Z2283⟩,⟨⟨Z446,Z3095,Z446,Z446⟩,⟨(R u7 Z1118 7),(R (R Z4051 u90 90) u100 100),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1742 u100 100) u114 114),Z2381⟩,⟨⟨Z596,Z3412,Z596,Z596⟩,⟨(R (R Z1292 u58 58) u154 154),Z4128,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,(R u6 Z1921 6),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z761,(R Z3906 u84 84),Z761,Z761⟩,Z1457,(R u121 Z2102 121),Z2665⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z2853 u127 127),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z3995,Z1004,Z1004⟩,Z1617,Z2317⟩,⟨⟨Z487,Z3198,Z487,Z487⟩,⟨(R u71 Z1156 71),Z4069,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1784,Z2409⟩,⟨⟨(R u6 Z635 6),Z3491,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1360,Z4155,Z1360,Z1360⟩,Z1958,(R u50 Z2548 50)⟩,⟨⟨(R u1 Z795 1),Z3922,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1484,Z2144,Z2727⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314785 ok2314785)
