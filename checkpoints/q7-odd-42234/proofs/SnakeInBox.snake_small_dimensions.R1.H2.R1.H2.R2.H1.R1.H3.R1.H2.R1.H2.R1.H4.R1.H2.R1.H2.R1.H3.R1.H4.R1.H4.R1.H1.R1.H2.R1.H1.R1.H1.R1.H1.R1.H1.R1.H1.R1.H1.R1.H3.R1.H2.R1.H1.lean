import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2438535 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138549740404776) (lf 286739) (lf 286739)) (lf 12684992683) (lf 6375989323) (lf 13503584176538449985582)) (node (lf 954862087519273109) (lf 103916265447573) (lf 52232909905947) (lf 139104060407996)) (node (lf 4228128799) (lf 68723570810909) (lf 140202699612367) (lf 3391779)) (node (lf 125906229502117) (lf 6778560579) (lf 7449665575) (lf 3408231))) (node (node (node (lf 13691617436) (lf 125356808634426) (lf 13691617436) (lf 13691617436)) (lf 4228243495) (lf 6510223437) (lf 15906709681)) (node (lf 119307817394325) (lf 8120639541) (lf 53332555817045) (lf 140204243271870)) (node (lf 12819095703) (lf 16980091037) (lf 123710025113761) (lf 3424565)) (node (lf 11678318759) (lf 581699) (lf 13355938164155175485482) (lf 3482023))) (node (node (node (lf 10134659219) (lf 1917034) (lf 10134659219) (lf 10134659219)) (lf 11879702701) (lf 14698569875) (lf 1859795)) (node (lf 120407060603027) (lf 16711622809) (lf 123709890978005) (lf 3449251)) (node (lf 2617548835) (lf 17114325167) (lf 876643) (lf 3350935)) (node (lf 8560118009301034107016) (lf 120410282221763) (lf 59930565189677) (lf 3391869))) (node (node (node (lf 46732801187861) (lf 136354743648356) (lf 46732801187861) (lf 46732801187861)) (lf 12550840499) (lf 990910679573217476) (lf 136905708339416)) (node (lf 6241361941) (lf 105015911276715) (lf 9298167940976811278492) (lf 3293455)) (node (lf 55528894275619) (lf 104466222612656) (lf 1603336999258325028) (lf 3440987)) (node (lf 129205167022243) (lf 7315628109) (lf 16980484325) (lf 119856968712216)))) (node (node (node (node (lf 1597587) (lf 1474612) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 7449862223) (lf 17114718415)) (node (lf 1252017190694215698) (lf 828761849185206420) (lf 12765570287405265141786) (lf 70927023726655)) (node (lf 6375596059) (lf 12685107373) (lf 1144037465621479582) (lf 3375401)) (node (lf 1026919682631049378) (lf 6778691653) (lf 196819963920422) (lf 3539303))) (node (node (node (lf 1433759) (lf 139650460008506) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 15101206733) (lf 130857723297968)) (node (lf 7969822186296669536392) (lf 31339638497305) (lf 68725718605909) (lf 70927023841401)) (node (lf 53328528793625) (lf 1564735) (lf 123709622460577) (lf 3359031)) (node (lf 10920724715757726105608) (lf 4765294601) (lf 130307900137643) (lf 3473779))) (node (node (node (lf 12013723795) (lf 123159932829786) (lf 12013723795) (lf 12013723795)) (lf 11879686313) (lf 51132995624981) (lf 17114800375)) (node (lf 120409073901723) (lf 34638710399027) (lf 121510733455565) (lf 3383707)) (node (lf 6644129827) (lf 1144019321196232862) (lf 7181459491) (lf 3162443)) (node (lf 58827831894059) (lf 129206509461699) (lf 68726792429613) (lf 3506557))) (node (node (node (lf 117108257235091) (lf 138554169589866) (lf 117108257235091) (lf 117108257235091)) (lf 12550824083) (lf 990910679573102740) (lf 136904768684216)) (node (lf 12684861595) (lf 855787295844221098) (lf 69825498701915) (lf 3277077)) (node (lf 55528894341157) (lf 103366442483872) (lf 125909316706469) (lf 3318163)) (node (lf 1053944579064422562) (lf 15906480331) (lf 16980484269) (lf 136349643374616)))) (node (node (node (node (lf 145138219417609) (lf 128654940913716) (lf 145138219417609) (lf 145138219417609)) (lf 8707709976289488486564) (lf 14966972619) (lf 1144045712696787118)) (node (lf 10604445847) (lf 4228276263) (lf 122610245001371) (lf 1720445434923434046)) (node (lf 86441664369572614550798358) (lf 103916399665309) (lf 53332555735073) (lf 3522857)) (node (lf 2751782947) (lf 125908377182403) (lf 16712016041) (lf 3506539))) (node (node (node (lf 1204243) (lf 125358553464916) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 5704933443) (lf 129757943038128)) (node (lf 50031738724379) (lf 12416622761) (lf 53332555767885) (lf 3162371)) (node (lf 10805829785) (lf 69823216705583) (lf 1013431976714698912) (lf 3522871)) (node (lf 128105521160357) (lf 180325276221448) (lf 1071986469458690250) (lf 3408249))) (node (node (node (lf 7748434236364146507923) (lf 138553095848026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 1531270608053633044) (lf 206716776947768)) (node (lf 1286173) (lf 11584834534455804051482) (lf 139103053766813) (lf 3244301)) (node (lf 15235063971) (lf 12819308721) (lf 15772442819) (lf 3342673)) (node (lf 102816082665643) (lf 1053955576194228418) (lf 16980484331) (lf 3441023))) (node (node (node (lf 99516339658901) (lf 139654889193596) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834773) (lf 136904298930329) (lf 1711438235534458972)) (node (lf 14832378013) (lf 855786745484361882) (lf 69825364451407) (lf 3490073)) (node (lf 99517145063587) (lf 6644359235) (lf 130307497435301) (lf 3490145)) (node (lf 7315234859) (lf 14832738501) (lf 1957999) (lf 102265856147496)))) (node (node (node (node (lf 147339658756124) (lf 116560715481146) (lf 147339658756124) (lf 147339658756124)) (lf 7449485359) (lf 16040845519) (lf 16040927441)) (node (lf 13745439023113) (lf 1396149972701069334) (lf 999920078253801626) (lf 140204310388927)) (node (lf 14966595743) (lf 12685058221) (lf 12987084341976316379168) (lf 3178801)) (node (lf 319523) (lf 125358554259650) (lf 59930565173291) (lf 3309933))) (node (node (node (lf 5570207763) (lf 139652204838996) (lf 5570207763) (lf 5570207763)) (lf 16040583343) (lf 14698586323) (lf 203416228479026)) (node (lf 10404368998033204142098) (lf 136901614280873) (lf 68725987057693) (lf 3227907)) (node (lf 15100813469) (lf 11732696719070832476190) (lf 827491) (lf 3178813)) (node (lf 8560118009301034123428) (lf 12175256455500821782594) (lf 1071985919098699946) (lf 3506553))) (node (node (node (lf 46732801122323) (lf 136354475212896) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 117112149942421) (lf 136905775456473)) (node (lf 6241361947) (lf 105016045559963) (lf 139103322218653) (lf 3162383)) (node (lf 8338730055520019054755) (lf 12685090977) (lf 59930162520101) (lf 3473749)) (node (lf 129205167038635) (lf 5436448837) (lf 130307900350669) (lf 98966247473176))) (node (node (lf 810733705035423890) (lf 11363446580124630417428) (lf 1794139) (lf 139104127525053)) (node (lf 8117414157133615939732) (lf 68723570860085) (lf 140202833862875) (lf 3277083)) (node (lf 125906229436579) (lf 14161633475) (lf 1062975421309026468) (lf 3424613)) (node (lf 7315234853) (lf 1695823) (lf 69826438324303) (lf 123156577386536))))) (node (node (node (node (node (lf 548883) (lf 139649252048936) (lf 548883) (lf 548883)) (lf 15906218155) (lf 7449731147) (lf 17114718443)) (node (lf 1677910035) (lf 103915996881045) (lf 12765570287955625001034) (lf 139104060407996)) (node (lf 6375612447) (lf 11658617006051033448476) (lf 140202699612319) (lf 3178789)) (node (lf 810742502202319010) (lf 55531042021443) (lf 196819964149830) (lf 3424615))) (node (node (node (lf 385055) (lf 128655343566906) (lf 385055) (lf 385055)) (lf 7449468967) (lf 1513262256791076940) (lf 15906513073)) (node (lf 119309428007061) (lf 3825541145) (lf 53332555817037) (lf 140204243140798)) (node (lf 14966579351) (lf 139100905971885) (lf 123709890961617) (lf 3473717)) (node (lf 11678310562) (lf 647239) (lf 131407546245323) (lf 3359091))) (node (node (node (lf 10403094675) (lf 2031736) (lf 10403094675) (lf 10403094675)) (lf 11879702701) (lf 981901281160872082) (lf 1859763)) (node (lf 120409073885339) (lf 136901614182553) (lf 123709890977997) (lf 3482023)) (node (lf 2885984291) (lf 17114325151) (lf 811075) (lf 3547567)) (node (lf 1400875) (lf 129206375243971) (lf 68726792478797) (lf 3416479))) (node (node (node (lf 10182836931263069331474) (lf 138553766936676) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12148170915) (lf 990910679573217428) (lf 136905708339384)) (node (lf 6241624093) (lf 105015911276699) (lf 9298154428528259072156) (lf 3326223)) (node (lf 29140078370853) (lf 104466222612640) (lf 1603340847750348836) (lf 3490139)) (node (lf 837765199746654370) (lf 14027432139) (lf 15906676941) (lf 123155503644696)))) (node (node (node (node (lf 1597603) (lf 119858847760436) (lf 1597603) (lf 1597603)) (lf 12684992677) (lf 14027448523) (lf 17114718383)) (node (lf 87421443301523) (lf 846776247694688404) (lf 122610379350219) (lf 70927023595583)) (node (lf 4228112407) (lf 12685107357) (lf 1144037465621381278) (lf 3408169)) (node (lf 1026919682631073957) (lf 55531042086981) (lf 16712016101) (lf 3391851))) (node (node (node (lf 1695903) (lf 1736788) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 123159329751244) (lf 1071986469257216176)) (node (lf 7969822190145161576584) (lf 66524279119913) (lf 51133398294557) (lf 70927023841377)) (node (lf 1297054836638056472) (lf 4228341807) (lf 1013431976714764496) (lf 3408183)) (node (lf 10920724719606218145800) (lf 180325276237892) (lf 131407411962027) (lf 3506547))) (node (node (node (lf 14161207443) (lf 125358956118106) (lf 14161207443) (lf 14161207443)) (lf 11879686313) (lf 46734814781461) (lf 17047683319)) (node (lf 120409073868947) (lf 34638710399019) (lf 139103053766869) (lf 3178761)) (node (lf 87650737709102135901454371) (lf 12819341497) (lf 15772459235) (lf 3195211)) (node (lf 58827831861283) (lf 129207314800843) (lf 13429720636300764741676) (lf 3359103))) (node (node (node (lf 99516339626131) (lf 139653681234026) (lf 99516339626131) (lf 99516339626131)) (lf 837768498751226002) (lf 136904298930389) (lf 2072701)) (node (lf 14832345243) (lf 855787295844221082) (lf 53332690034719) (lf 3162391)) (node (lf 10773132750418941878306) (lf 5033730115) (lf 130307766132933) (lf 3342687)) (node (lf 1417261) (lf 14027432133) (lf 139104127590605) (lf 138548666662936)))) (node (node (node (node (lf 1245321) (lf 136351522422836) (lf 1245321) (lf 1245321)) (lf 1433647) (lf 16040714443) (lf 16040960233)) (node (lf 10604437650) (lf 1396149973103820838) (lf 120410684874907) (lf 1720445434923302974)) (node (lf 10805829787) (lf 139100906021045) (lf 12987084341976450695248) (lf 3195179)) (node (lf 3154452519) (lf 125908377247941) (lf 136355080077480) (lf 3178861))) (node (node (node (lf 1543675923) (lf 128657088397396) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 5704933395) (lf 811091)) (node (lf 50031738740763) (lf 12416622745) (lf 68725987057749) (lf 3187075)) (node (lf 15100813471) (lf 69823216705567) (lf 1013431976446263456) (lf 3359035)) (node (lf 128105521225897) (lf 1663051) (lf 1071986469458690218) (lf 3424633))) (node (node (node (lf 1220629) (lf 139652607492186) (lf 1220629) (lf 1220629)) (lf 434227) (lf 1531274456545656852) (lf 206716776947768)) (node (lf 2214830107) (lf 11584825526706189451290) (lf 123709890928845) (lf 3260685)) (node (lf 11476983971) (lf 12819308705) (lf 15772442787) (lf 3375445)) (node (lf 129204361732267) (lf 1679437) (lf 15906726093) (lf 3473791))) (node (node (lf 117108525703317) (lf 29140480991253) (lf 123159866671256) (lf 1711438235534458940)) (node (lf 12684861589) (lf 1548349) (lf 69825364451359) (lf 3162395)) (node (lf 125905424130211) (lf 13356277955) (lf 1062977070778040516) (lf 3514795)) (node (lf 3288703013) (lf 15906480325) (lf 8523735147) (lf 116559507521576)))) (node (node (node (node (lf 1417373) (lf 1523770) (lf 1417373) (lf 1417373)) (lf 3154468903) (lf 8781650092566125297862) (lf 16040927409)) (node (lf 10330428900450345598984) (lf 1515577) (lf 990912328639266970) (lf 140204310257855)) (node (lf 10671579287) (lf 12685058205) (lf 123710025212113) (lf 3211569)) (node (lf 385063) (lf 1026937276964839618) (lf 13355938164705535475786) (lf 3342701))) (node (node (node (lf 1812127763) (lf 1785946) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 14295916739) (lf 2023651)) (node (lf 102815008792731) (lf 136901614280857) (lf 68725718556749) (lf 3260675)) (node (lf 15100813465) (lf 12819325103) (lf 7181475939) (lf 3277117)) (node (lf 8560081976655523119240) (lf 12175328513094859710530) (lf 1941613) (lf 3187075))) (node (node (node (lf 29139004497941) (lf 138553498501216) (lf 29139004497941) (lf 29139004497941)) (lf 483379) (lf 121510599237829) (lf 136905775456441)) (node (lf 2214830101) (lf 103916399648939) (lf 139103053717709) (lf 3211535)) (node (lf 1351717) (lf 12685025441) (lf 59930162274341) (lf 3490133)) (node (lf 102816082649251) (lf 7315529805) (lf 130307900350637) (lf 102264782405656))) (node (node (lf 954848893111279762) (lf 11363464594523139899412) (lf 52233044189259) (lf 16980476124)) (node (lf 1302559) (lf 68723570860077) (lf 123710025195679) (lf 3440927)) (node (lf 99517413531813) (lf 8338874188302428700867) (lf 1062977070777794724) (lf 3457381)) (node (lf 7315365933) (lf 6376005711) (lf 69826438324271) (lf 125355600674856))))) (node (node (node (node (node (lf 141841429446674) (lf 102266661453876) (lf 141841429446674) (lf 141841429446674)) (lf 11879686309) (lf 6375989319) (lf 16040943823)) (node (lf 2080579607) (lf 846777897163571364) (lf 12765570287955625000986) (lf 2089087)) (node (lf 2080595991) (lf 11658900734477227884572) (lf 1144037465621479630) (lf 3227941)) (node (lf 1026915284316102818) (lf 5704884293) (lf 196819964149798) (lf 3457383))) (node (node (node (lf 647215) (lf 136351925076026) (lf 647215) (lf 647215)) (lf 7449600047) (lf 14027448525) (lf 15638077617)) (node (lf 6789122479188201341064) (lf 8120639529) (lf 68725987057755) (lf 140203706269886)) (node (lf 14966841503) (lf 139100905971869) (lf 123709890961569) (lf 3506485)) (node (lf 1384489) (lf 1630402) (lf 131407546245291) (lf 3391859))) (node (node (node (lf 14161191059) (lf 2064508) (lf 14161191059) (lf 14161191059)) (lf 11879702697) (lf 1744981) (lf 1728691)) (node (lf 102815008776339) (lf 1116994424494424216) (lf 139103322218715) (lf 3514795)) (node (lf 6644080675) (lf 140200551866543) (lf 811043) (lf 3457353)) (node (lf 58827831877675) (lf 129207314784459) (lf 68726792478765) (lf 3441021))) (node (node (node (lf 10182981046451145187346) (lf 139653278580836) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12148170899) (lf 972894631594852500) (lf 136905708208312)) (node (lf 10805813403) (lf 105015911211163) (lf 9298167940976408625308) (lf 3178773)) (node (lf 55528357437477) (lf 104466222547104) (lf 128108474425541) (lf 3277149)) (node (lf 1053937981860438178) (lf 13758980293) (lf 15906676909) (lf 125354526933016)))) (node (node (node (node (lf 13020446866) (lf 123157382692916) (lf 13020446866) (lf 13020446866)) (lf 15906218149) (lf 14966989007) (lf 140203773485263)) (node (lf 86871620378770) (lf 846777897163456660) (lf 122610379350171) (lf 69826438225983)) (node (lf 6375596055) (lf 16980091067) (lf 1144036915530023070) (lf 3424553)) (node (lf 1368103) (lf 117111747289283) (lf 15638241449) (lf 3441003))) (node (node (node (lf 1695919) (lf 119860995244116) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 1728595) (lf 130857723101360)) (node (lf 7969822190145161560200) (lf 66524279119897) (lf 68725718605901) (lf 70927023808609)) (node (lf 10805829789) (lf 4228341791) (lf 8302034753247350751392) (lf 3424567)) (node (lf 10920724719606218129416) (lf 180324605132808) (lf 131407411765419) (lf 3252619))) (node (node (node (lf 12013756563) (lf 128657491050586) (lf 12013756563) (lf 12013756563)) (lf 1450157) (lf 1531274456545771588) (lf 2039929)) (node (lf 837756402579759250) (lf 33539064487963) (lf 121510733455517) (lf 3178765)) (node (lf 11208532131) (lf 12819341489) (lf 15369789635) (lf 3293515)) (node (lf 10994520702001000833058) (lf 129207314768067) (lf 13429788191944845393964) (lf 3383707))) (node (node (node (lf 117108525670547) (lf 138555109113976) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 123709622493337) (lf 70926889492541)) (node (lf 10805813397) (lf 855787295844155546) (lf 69825498701903) (lf 3227927)) (node (lf 10773348923201055662114) (lf 5570601027) (lf 130307766132901) (lf 3408225)) (node (lf 3020251173) (lf 14832771277) (lf 139104127590573) (lf 139648178307096)))) (node (node (node (node (lf 1376393) (lf 138550545711156) (lf 1376393) (lf 1376393)) (lf 3288719399) (lf 14966972615) (lf 16040960209)) (node (lf 1253401) (lf 1396149973103820822) (lf 999920078253867210) (lf 1720444884026638398)) (node (lf 10805829783) (lf 139100906021037) (lf 12987084341976450695200) (lf 3244331)) (node (lf 3154452519) (lf 116561924366530) (lf 1925227) (lf 3195245))) (node (node (node (lf 1812111379) (lf 136353669906516) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 6107586627) (lf 811059)) (node (lf 50031738707987) (lf 16711622837) (lf 53332555767837) (lf 3195139)) (node (lf 10805813401) (lf 8523341871) (lf 1013430876934635680) (lf 3391803)) (node (lf 128105521160329) (lf 58829979639883) (lf 1071986469458493610) (lf 3449251))) (node (node (node (lf 29138736029715) (lf 125359358771296) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 119311307530437) (lf 25233924152)) (node (lf 1946378261) (lf 11584834533905444192282) (lf 123709890928797) (lf 3293453)) (node (lf 12013854883) (lf 12819243169) (lf 1053967672365564066) (lf 3391829)) (node (lf 102815948431523) (lf 5167996997) (lf 15906726061) (lf 3506559))) (node (node (lf 117110136316053) (lf 11363464596172608782372) (lf 136354006204568) (lf 1711438235534327868)) (node (lf 14832345237) (lf 33539064504365) (lf 12913153249393756454942) (lf 3195163)) (node (lf 99517413499043) (lf 13624713411) (lf 1062977070778040484) (lf 3375461)) (node (lf 4094042157) (lf 15906611405) (lf 7449960527) (lf 1376296)))) (node (node (node (node (lf 1679517) (lf 119859250413626) (lf 1679517) (lf 1679517)) (lf 4228243499) (lf 1712209) (lf 16040730801)) (node (lf 10330428900450345582600) (lf 3825639465) (lf 999919527894007962) (lf 140203773386943)) (node (lf 12819095707) (lf 16980091061) (lf 123710025179345) (lf 3375413)) (node (lf 96218610196643) (lf 125358554316997) (lf 13355938164705535475754) (lf 3162479))) (node (node (node (lf 5570224147) (lf 1835104) (lf 5570224147) (lf 5570224147)) (lf 1450033) (lf 14295916691) (lf 2023635)) (node (lf 120407194837147) (lf 12416524441) (lf 68725718556701) (lf 3350935)) (node (lf 1008894837821505688) (lf 12819325087) (lf 6778806339) (lf 3162431)) (node (lf 8560118005452542083208) (lf 120410416455883) (lf 68726792478821) (lf 3219847))) (node (node (node (lf 46731190542357) (lf 139653010145376) (lf 46731190542357) (lf 46731190542357)) (lf 417827) (lf 119311307415701) (lf 136905775325369)) (node (lf 4093911069) (lf 103916399648923) (lf 139103053717661) (lf 3244303)) (node (lf 29139809902627) (lf 12416589985) (lf 1603340847750594628) (lf 3359067)) (node (lf 129204361715875) (lf 6241755205) (lf 139104127639757) (lf 116558433779736))) (node (node (lf 954862087250813074) (lf 99517816152213) (lf 51133398278219) (lf 16980476092)) (node (lf 2214846491) (lf 68723570860061) (lf 140202833862863) (lf 3178785)) (node (lf 125905692598437) (lf 1613893) (lf 7449894951) (lf 3539301)) (node (lf 11879686315) (lf 7449747535) (lf 8523735119) (lf 128654135607336))))) (node (node (node (node (node (lf 1335443) (lf 116560312827956) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 7449731143) (lf 16040943791)) (node (lf 2080563219) (lf 846777897163571348) (lf 12765561280206010400794) (lf 70927023726687)) (node (lf 4228112411) (lf 12685107381) (lf 1008928926708908190) (lf 3309861)) (node (lf 1026919682362613922) (lf 6778626117) (lf 196819158614054) (lf 3506535))) (node (node (node (lf 148439304618014) (lf 138550948364346) (lf 148439304618014) (lf 148439304618014)) (lf 11879702699) (lf 15101206735) (lf 130857723298000)) (node (lf 7969714099905612644488) (lf 8120639513) (lf 51133398294605) (lf 1148553160883421374)) (node (lf 8191210140627843104918) (lf 9298010295745849426076) (lf 123709890896033) (lf 3522869)) (node (lf 10920724719606218145828) (lf 1687751) (lf 130307900334251) (lf 3424627))) (node (node (node (lf 10403111059) (lf 2080894) (lf 10403111059) (lf 10403111059)) (lf 1450159) (lf 51132995625029) (lf 135255098540210)) (node (lf 120407194820755) (lf 1531963) (lf 123709890977949) (lf 3547567)) (node (lf 2886000675) (lf 140200551866527) (lf 7181459523) (lf 3490121)) (node (lf 58827026554915) (lf 120410416439491) (lf 68726792429645) (lf 3473789))) (node (node (node (lf 99516071190675) (lf 136355146301546) (lf 99516071190675) (lf 99516071190675)) (lf 12550824099) (lf 990909030104334484) (lf 1121531562716496056)) (node (lf 10537361557) (lf 102816351084699) (lf 1826911) (lf 3227925)) (node (lf 55528894308389) (lf 104465954111648) (lf 130307497681093) (lf 3277151)) (node (lf 1053944579064430763) (lf 14832738507) (lf 16980484301) (lf 128653061865496)))) (node (node (node (node (lf 2751668233) (lf 125356405981236) (lf 2751668233) (lf 2751668233)) (lf 15906349229) (lf 16040730831) (lf 140203773485231)) (node (lf 10201784466) (lf 4228325415) (lf 121510733373595) (lf 1720445434923434078)) (node (lf 6375858207) (lf 103916399665325) (lf 1843297) (lf 3457321)) (node (lf 2751782947) (lf 125907840311491) (lf 136904835899561) (lf 3457387))) (node (node (node (lf 13825851550) (lf 123159530176596) (lf 13825851550) (lf 13825851550)) (lf 11745452199) (lf 6107603027) (lf 130857454665904)) (node (lf 1269787) (lf 66524279021593) (lf 68725718605853) (lf 70926889590881)) (node (lf 123705863954589) (lf 8523341883) (lf 1013431976714764448) (lf 3473719)) (node (lf 128105521160359) (lf 180325276237832) (lf 129207851638955) (lf 3375481))) (node (node (node (lf 14161240211) (lf 136354072559706) (lf 14161240211) (lf 14161240211)) (lf 1450153) (lf 1531274456545771540) (lf 25233981561)) (node (lf 981871590655615122) (lf 11584834534455804051498) (lf 139103053766861) (lf 3195149)) (node (lf 11476967587) (lf 12819341473) (lf 15369789603) (lf 3342667)) (node (lf 10994736874783114616866) (lf 981897982156300482) (lf 15906726117) (lf 3408255))) (node (node (node (lf 117110136283283) (lf 139654620758136) (lf 117110136283283) (lf 117110136283283)) (lf 33538661834789) (lf 136903762026649) (lf 68726792364093)) (node (lf 12684894365) (lf 846779546229620890) (lf 69825498701855) (lf 3424537)) (node (lf 95119098552483) (lf 6644342851) (lf 128108474179749) (lf 3440993)) (node (lf 4094009387) (lf 15906513101) (lf 9298226494919463764140) (lf 98967321215016)))) (node (node (node (node (lf 630813) (lf 139650057355316) (lf 630813) (lf 630813)) (lf 4228259887) (lf 16040714439) (lf 16040960177)) (node (lf 18143619768341) (lf 1396146674166186006) (lf 999920078253867162) (lf 140204310388959)) (node (lf 12819112095) (lf 139100906021021) (lf 12987084341976450596896) (lf 3309867)) (node (lf 335911) (lf 125358017388738) (lf 59930565173323) (lf 3244397))) (node (node (node (lf 3422724115) (lf 138552693194836) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 6107586579) (lf 679987)) (node (lf 10404224882845128286226) (lf 101716973658265) (lf 68725987057741) (lf 3219847)) (node (lf 123705863938201) (lf 8523341855) (lf 1859683) (lf 3440955)) (node (lf 6789194545579406164104) (lf 58829979607107) (lf 1062978719843958954) (lf 3473785))) (node (node (node (lf 46730922074131) (lf 128657893703776) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 121510330785989) (lf 206716776947768)) (node (lf 4093878299) (lf 105016045559979) (lf 139103322218701) (lf 3326221)) (node (lf 15235113123) (lf 12685090993) (lf 1876069) (lf 3424597)) (node (lf 129204227498147) (lf 7315497035) (lf 139104127639781) (lf 92369177608216))) (node (node (lf 117110136348821) (lf 11363464596172608782356) (lf 136354476007576) (lf 1711436585126035516)) (node (lf 14832607389) (lf 33539064504349) (lf 123710025195727) (lf 3244315)) (node (lf 125905692565667) (lf 15235326147) (lf 1044961022799544484) (lf 3391845)) (node (lf 4094009381) (lf 8707854109071898132676) (lf 7449960495) (lf 119858042454056)))) (node (node (node (node (lf 1679533) (lf 123157785346106) (lf 1679533) (lf 1679533)) (lf 7449468971) (lf 6510223439) (lf 15906709713)) (node (lf 88520954912905) (lf 3825639449) (lf 1810525) (lf 140204243271902)) (node (lf 14966579355) (lf 16980091053) (lf 123710025179297) (lf 3391797)) (node (lf 11275657378) (lf 1630279) (lf 13355929156955920744490) (lf 3285391))) (node (node (node (lf 5570256915) (lf 1867876) (lf 5570256915) (lf 5570256915)) (lf 167129056133164) (lf 14698569923) (lf 2023603)) (node (lf 102814874558611) (lf 16711622825) (lf 105180088500219139439820828) (lf 3416479)) (node (lf 1335331) (lf 17114325179) (lf 6778806307) (lf 3211583)) (node (lf 8560118009301034123400) (lf 129206509478091) (lf 59930565189709) (lf 3375485))) (node (node (node (lf 46732801155093) (lf 128658162139236) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 121510330671253) (lf 136904835801273)) (node (lf 4093878293) (lf 103916399583387) (lf 8265136760400524181660) (lf 3260687)) (node (lf 55528088969251) (lf 855787295642878112) (lf 1603340847750594596) (lf 3391835)) (node (lf 129205167055019) (lf 7315497029) (lf 139104127639725) (lf 1245208))) (node (node (lf 954862087519248530) (lf 103916265447589) (lf 51133398278171) (lf 16980345020)) (node (lf 2214846487) (lf 68723570810925) (lf 140202833862815) (lf 3277089)) (node (lf 125906229469349) (lf 5704818755) (lf 6644359207) (lf 3359079)) (node (lf 11611234469) (lf 5302214727) (lf 8523735087) (lf 136350717116456))))))
set_option maxRecDepth 524288 in
private def p2438535 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19243304a1f8b7a19c23abc7b50ead1de63da87788ddf1ed437747858f0a1f4a46dc16711b5287636086709437037428a47b38a8217cc4e047438f661ed43e886908e631d0c3984a198b5e0bc250bc04d019928562f885b29217242c3474a1384d6191a508c9db0d1d283e13083fc941b193c4be844c941713a4356891d0d1d28261be844c8887001c00584428dbb1b74013487d90fa193a503c92f0c9d1e163d087850b05281601386df0f3e1bfc0954a03865e096c34989dd05291dc63b98770938f002406589c6940319141e6889105ce12724ffc2f30ce927f617c867493f71a5c2d849f98b62190c17549f78a7226da4fac26105d527ce03a80ac93e325d433a49ef92ea1a3a3b6c92d0ed927b6129827493d70ca435049d5873e27524b8c05312e127a6037828a92e30df423245558aaa191a3bfc16711a91ca64b887288d9319543d786c90efe27024f3c5ab05e127962f9868e93c716ec2ae49e180be09e2492c253032e18e42c289250f49277e14989dd8fa21cb63da872c93b71f443c1c7b50f0527660b38275121e235a4d6c9ad05261e943e1872a8aab001c004855493af17c431549d58be2160a4e9c5f10c5927461508654939f0ae433149cd9302157a4e5c8bb0abd21e631c88790ca9272629d855e938f0f4424e49c58f6219524e1c5f30b0527060cb858490f721ec3bc49bf8be616124dec5f10b0926ee1c3855c937316f433949b7832e161a4dac431086622324d9c53b0b7e0e2c2ae49b180a60a224d7c4cb0cf526b612d86388d6b1ef435a48939126009a4d5c5a10b3a0f5c1dc49a980b609da366c6cd0031269e2738530934b0ab4329487d90fa1eca4d1c05f089d1ace1c4855c8d631acc35849a18f721b1422746c18f8a1b044cfc7b30ca526761c4855d0eb211323a4c7bb0e91266e1ba83e50735266621c8496926f265c48a85e7126d265e33f867d09ba255a3e5c6750f7e1b243e5888292b310a44ac49158642245249cc3ef07d615ca2f5c93909ae17ac33d4939927219ec33e84d9122926561fa802109b217ba4c9c3f1072926461f8839a931f211c41d86ab131726344224987930e17ac2f6898a931b261c2f485e71317227c0108989864219fa4c3c67b0cfa0c7c44f498585520276007809c913f134444f49838826102c317491f8276247a2efc0f107ea177a4c0c8bb0c9d25fe11b81be923b1f444a2864e8e8b1e843a2471f923a1c7a3adc75b0ca525f63aa87b092f7082c01049798576198a4bbc67112eb24243df49738c06230a4b8c7cd0ee925be46c877492db17a4191867c87fb152c32343fb87f60ff24b5c2b1126525a6158891e926b098418382848ed70ac449a46e38ed61af601386bd0dc5259e17c82d092cb190c2d949638c6e1142288c511076125862fe868e92bf094c13c47118bc60082363c6c70e211c363da870c92bb24243ba495b8ef6235a4acc5e30c61255e2f385de92ab14e42c349538eee1c2a4a8c235005d253e27885f90d290ff61fe868e929b1ce4182494b856a19924a4c7c30e3d251e2c886628eef1f0c3bb46f18ee61bc2477c8ef118d251636087b28de71eec37949438d2610243484941804e02e436d86f58f7a1bd249fc609084e18b249ec4fd117924ee2c586608e1f0e4c01046c38d861c3a49cc5ed00411afe38f86bf0e1606a249bc4db0cf524d6127835e9267093c1b349318cea24be3d8892d8f861f02495c69512121c72494c8890e39249e19f8884924b1afc3c049238d5a13a434948e991d206a2490c3130cf9239e4738728923f093c1b449198872246248ec6bf12371ec432949198982125a393c6c70e4d240615f8900922f0afc3314915863e00823adc7b10f861c7c13c46c58d8a1d6a3bdc4510eb31dec3d08758922709e4488c75b0ee61c923aac7c30ea9243e4558722921b0ac40bf81b892171ebc484c7cd0f95241e46c87ae920b22ec32a4903894a19d2480c24f037d23fe1d1858291fb14e42b048fb8f961b2447cc7af0ca523de2c5866291eb0b3c399c6c90e6523ce2f0867c91d323a438747478d8a1d1a478c5d70cf923be3da87d091db0ad433148eb8a8218e2474c6c30f6e1952473c6c90f5e1952472c655117322e438f48e3804e1b643598719047d238618e867c91bf095417c827491bb1aa432848db84a60a740cb82790b0e1c7446cc7cd0efd235e1c4856091ab14e42af48d38516234618d83190041233e2178638917f0f9c45f48cd8aee15d41f985e50041232e2bb857507e60e52464c1e10b71231e3548690918b14ec2de859a9187192434f48c187d2080c01048bf87d219ea45ec6090d3d22ee3bb88b98f861ec245bc2930b0a1cbc45ac7a10f0922ce0cc819b1103220400248b182b615e2457c2eb024a125a456c0cb092d22ae361877a91530e2422648a7832e0a4a452c3f50b61228e175863f0d41228631d85b0913f133c010489d862e177244dc5b30b722266107889787d2008244ac6030b65224e36d86b780321adc36746b18d620012448c551079a16da447c061111b001400c86b10f761b32445c2930f5e22263e687288bbf17a401045dd8bbe177401048878796140424a488584c20c1c1754883865e1a42440c0270d6a1ef436d487f8db6009a43ec67110f71b043e248798f461f343d7487786ee0dd42d8487582e20a22439c07508c9) (q (ReplayFast.packedGroup 6 0x52a593c16712e31ddc4a4856112e209e2592c5f311052c8e2a38b21886a1d7a58fc19503222202485c90b0ca12c762108512963715dc2b9820d03052c6649c842a81b70bd40b1827481a71d243664097812e2c2c422884701b62b6441588430fea20ec404883d085e128415586530f621ebc3dc87550eba24243b8844f090a1a4c02f80b301a52c5e33e88bf162d036e4238ad9105620ec404883d085e0954250858b1632210455887d10f9e1f543ab86e10eba1dc422785470a92036a58cc54b0bae19ec33e857307e22c5e07b84de962b017c250844e962711bc5874b118b1615d2587c2c10cd12c361978294961724dc4224b098ca62bae57587ae812f025c41f481d8a82217a04bc2c7012e2072251c3330662224a04bc44515b2211c42287f51076202441e816704aa2bfc420853b15621f443ea87210e5a1b843b88437086a0cbc14e8293052a288c13c818f05ee0bd435c86b10da21b942518065012e1452583c7d104b61b8205ac0b511192c162378af296071b9c3684aff95da137426d85dd146f245433e481d95fe2084402853904a6206440e842f103e128436f8753146d2bf62178afc95ff20fc57f882a96030a744534aff9076202441e842f04aa2bf62508afb91521d4c57cc5390dbd2bde398829295eb09543af4af385821992578c6490d452bbe2e0816495db19ec33f83210bb9034e19880d295d7242455846ed8dda1b72574c12b0d761bfa573c4b115cb0e2c22646fd907e193c37e87b095c71d7c570c539107d1bf629c875e81b7121428a803501aa017c35880b30dfa04aa069c42f0942144c28a83fb0da61bfc09580d301b6121422787570ec12b7e3e8894515bb194c56dc2a505421fba56cc847107a13a441d4ad784b60a4a56ac1d30b692b4e42c84a5109d2b460f08710959f01dc18d8286959b0a9c15287d69597047c0674ac9823204f2563c55500420e4c2bc4ac5846608dc0ac4ac383c22a342d94ac1951a16c255fc02d082216e43b481e2882b1054208837a957b048c04849bf8a8226fa55dc857094a2132559cab3157321ac2de8864956f047c0664ab390d62acc4324ab58a7216f42ae4ab38a761572558c32f0d2527de43289f710052abe014850a8a13154c13186468a0b14240158504955b10ec2a8864695570a1c1468263030928f642a84a510951f36252883c8f871ef427084608f7b119407a84608f77099421e86468f4f13243d347b583fa16ca3d1c00704ca1e8a3d6c01d01991eae2bc8741829e1d023d4c16711bd1e9e24584cd0ed200823d1c06f0f3f0a24143820b03091e5621c83cd078a122c1cb84608ee70f341bd47698b62080c2dc474183fe060a0b2c16511a900663a08018804f1da4013474d8ed21d32369c79f0da51aee3cf86ba800b1e7c00246b98f5a1ae2382c7ad0e091bb63d686ec8dcf1eb437347638f7a1e523a5c7bd0e951c4e3de87128e7b1eec39e46eb8f761baa370c7b50dc11d7e3e18a3c82971f0c0a5475d8f861d7a39ac7c30e691b7e3e686de8e031f343ae46fb8ee61d8a31cc7ab0c711b863d386388dbf1e8c31c46d78f5218e20a5c7010295044637d8110804f1b8401346d38dbe009a00cc6d700311b4636880188d771b4c00c40058d76001235cc6b9000923262a988c8919f14ec4674a278a72289a027c04d009d271e22089c6922f163c48b4a55856a24d2514c2b114a9267e1f28a2891df23bc4cf4aa987961252553c013037e07040a681a291d714c4295813b08e91e963e187a511d5251e15f8946954b174433e4aa3861a2a862ef8368953f0f2c2d84a9d8832103431747a18c52103c318478f8f421e3a3e0c7c10ca52a6e2d4849a8e431ed4390478b8f861e2a541c0e506c51b6e32486a08d9f2a1c2fc80270db61ef43678a830b8a170c00c4a9983a208ea3e0c7c10f612a5e08f82ea952b10a42984a938c0e2a46302802e8bbf19f42ef867e951f07640104a8d8ba617540104a8b83b20ba236cc6d9004d2a2610181e4950f12e4542c3010ce92a0e339867106020bfc25b801895030894111829294ff0cdc53ec4ef0d25016e02d830104ed29ee19a889294f3038413b46d580321da436a4a778c66157253ac4a5105929ce294863094e318a41f7862e94df19243314a6d82320d9a535c13906c91ad635a800492cb25941744217842e08541494a6985e60ba2533c05304ed2996186867c80ff010c073807e82ab05540a982e894c7190c2a5854f03ca0ba2530c4a50ce11f063e187c10ce5297e0ff82e894bb17c43534a5b833215142c24a5983c20ba252bc26105d129560bf893494a70c1c1b14a518226039409e489b82660324093471185e20ba4074889a8aab1794388404f809e1552527c25b065e0b42526c495041e03a445f802094371f143b784b9143619d2525c23303c9292645c8274948f137426d8020948b135c26c802094870a2414280f300f529061f7842a933b14e44ce4a3f8b22273a51ec7a50c7128ee0b98574916f065c45b4a398c160d143504a379032207451ac42f115128ce2c5857a919f0e24467855d11561ea2518c3ed0cf528be14e8a2b82ce28ac3bf4a2d8c92210a1bcc49709320de41e8495392a606a236cc7bb0db128ae487827494530dd41e84a278b0625bc2ae4a2581e6255a3cec7bb0f39288e12a82748eb311343ac85609443) (ReplayFast.packedGroup 6 0x30be07b80eb05d930b61f9839698570e5c2334c2987ca0f3a613c0e9019930960ff81e298470c74078867e984303b41b24c1f81d6033a524c2a104a62924328488d91aa05944464b51832a2d442c2488d82be223260ec16104ae09e24bec97d08a11dee02f877a983716443344c198c2a14c23bdc3890ef62e3260bc4f30d252e360b38b8d0c6a235a60ac5f30d21304e1c0853d0ac1304624a8c0f883216c2081c10102061a4a606c37f1119302e27e869e981312a433a4c07885e12a42274c05880a160a57bc19715ed2d8e0ef834505e1058e0b18b6298070454049451180be1442600c5f90db1043619b8295021a1a4a4c5c5c713162ffe1ee867097fb00d405b4bfb866e021414a4bf98872119a39dc4e90d26121419480af05d50c1618286bb0e752eae2388baa97ef0a241a5828a97eb1abc15086c097e70dac1dc4bf1848e0d925d9c42f17652fbe31e869e97db1aec39d830297d7140c24a4be989fe1a8a5d9c05f17652f9e357865297cb1b7c3d74be3860e0ba253ec33314f92f8615e8ac897bf13e43514bdd866a2a043484bdb83be16ca472c8e504e9272e0b389cb0ca12f66092811f05d92f5e599870302d52f5629c819715ae1cac39787770d861d1445a855d03560ec42c285bb047a10744e94bd38a7a14fc358451182ce144413c4b8d82ce0e2446b82790c662e325e8c33f0d452f3e1c5838311192726208849a8bb705a44e445d98bb617640104bcd85762f2e03a82869793007400d85ee86470c8c1928020978f19f433d857501ee25ea5e2c3f300412c562178b149787030c24d4bc18f0216125dfc0eb05dd2ef6175820105e1051e10d814703992eee31a82748f2b10e45c784c11682125c3ca849a97132e242ae4bb985fe17243394bb78a7e095c3af4bb58d6e2eba5d9c2f9095209dc488844e97630acc49a4baf880a043c43f4bad80aa096413b4bab827602b25d4c4f112c12e9e0ad88de974b162c2b94ba3885214d25d0c5e10cf52e7e1268364973b10bc2424b9b849a18b245cc05f134a22e413b4b99828607b40e74b97828a05b25cac7bf0e02120a5c9c6c50c712e461b98396971f10e426084628dc71b8c27a4b8d922211425c5c46b0cc908fe57684d9047d2e2645586d6970f059c0d4423f95da2ce410ac31f148906b60d681a9042a08fa2f5c3210bd52e160998364970712e43b6c2fd0ce9088e3b686708433086411181aa970307e43394b7f85f619ca5bec1ab035207cc11f4b7b8b8a19ca5bcc545032216125bbc37516eb0f941cb4b67885e11320a4c14916cd2dce21c8ad88f0b17f41d1878512c12dc655b849a96b72d6c24a4b6f8b9e15ca360c4b30d812db62bc8b6b8e8216da5b4c8670a7621825afc5530c8d2d6e08f849a9683039c02180789677039c2334a7984aa0bdc53c49a984aa0bdc4d44b1d85f619cc0f882ce961b0ccc198887e812f025c4044a758b9205924a0c25b161923d63498331066619d4338851316960bec1ed88928ecb194c3d7888916551c861f1842a812f025c42340fd896629d204bc83d01fa025c197883b020b129427489fd12ea1a4a01dc105007602e2360c6c113f903f607e88468137042c080809a81fb2d6c23c809701fa1fe4197829d04aa0be43b287c50f7e1c84399890904ee0b4434886931286035401a85ff021225023b2c25505f227f433983e111ea12fc06c80e105a209dc3908736897f12fc35d87648e3f1c7c13b40fd96b6025c19780fd0fe91bbe14f87d681fb0a7407e825505f22d0207ec47904aa0be407e87c50f7e1c84399890904ee0b44349803509de02e437b86e71676019207ec47904aa0be44fe8673096e23d458e86930fa21f3c37787210e6a09dc16886bb006a2d7c374810501fa0194007809a96832a1c3e287bf0e421ccc5a04b3b89da13bc12a82f9163a1f143df87210e66242413b82d1059e1a4402a8b3a963b13b4277825505f227f433984b711ea1adc36a887f0f322c7434887d10f9e1c8439a8b5f05a12c7612a82f90bf6087c16785cb0e6e1c843d448f584aa23d2581cb0300c92ba625b8b1c87f71adc1fd887e8a2f11bc3ef43fb89da2d2c1fd84b715d2145a5b3c599039d2d961e2842a81b7288c06d8b6382ba22325b0c39108c12d7e12a80db04ee1aec01a8b5d8df202e25adc847012e0cbc5ad883c91eb036c0f888f50e392d6e25989fd0f7e242434984ed09de1a4417c82550e660b3c10f82d10f8a1c843ab847916b21b4c43f86f90172018413d844f02861c925acc43300b2113a5abc53913b12d2e2768b4a96ab14ec40845ed8cfe19f42f6889e930b17cc42b4725886210cc35a45118e4a1bc436287230e8a22ac02f800f07122d4c288898496a70e24226863311ad2d4610c8223034d2d3e1b7875e969b10cc02c89a08ddb0a5454086ed01112d2e1fd851296930e242294b478aa6075c2d94b4584aa0bdc0308276968704641b24b4184ee03541684b3f8b3a0f5c2d04b3d8a96176c2bc498b82ce158a04bc98b012d2cee10f8940949b19fc33d8a4d092d2ce62ee867c966f10444cf49a19342194a572c4a715c92cd615580db84aa036a225c2790c66112c2b049b582ba058c4da491380be244c4d14b33886210cc3584b3189622c72454c42f094222a2597c4370d712cb61978b2b832e2b5a594c5cd00321e6a0c7c1cb031e))) (q (q (ReplayFast.packedGroup 6 0x191431e864114ba0c5c07b80e901de211417886730cea053c2dd84a50af215d441e84550d42186429a4a5d801a15540108c4102ee0804420815905e20634565854114ba161264dc43d0876003421c86450c82007400f8ac702b6053c0bc8c9b10120bcc5244d418036075464dc2e905de0d1c0674c4183c216cc62a860d079d307e18583090041115e32085790726115c3408a69862e0c54010447b94d2211c21c883b1a8234fc3d789090f6e22d43d8878b125a10f43228641126e211464d82f3183e0bbc174811d0652033c620869112861a4c00e80d10be2139c5b984f31a92210429d85bd143e17ec256847b0db2167c0f786cc9a9310f421d800d087223241e78d47884e14c264dc9b90ce619d442085bb0b92171c25785b30d9a17c4348868f021e13c464d4a6994d235164228c3d132e302e18a8a4694d3350469f87b1125a10f421d800d0872191460586090c1633740178673068e29a2605c83b0c8a18f43208c0b108216cc2e988c9079e10445f74c0b937216f41798a6105de0ba441e811d068a302c0174d419a7e1ec43c5892d087a10ec0068439107618f40e181db03c2210429d8d41108e351442285bd14c2167441e85f10d421a7c1a384fd005d351621e843b001a07546a34d419a7e1ebc48487b10f1635146a04d47948e30f26a2c43d087600340f08d438be621026a0c685087a10ec00681e1108214ec0e1859d0d1e16f45b984d9108934fe3298c438542202414d82a70fbe0c1c6214b0b8d522c2a69ec1d505d134ee303802e95232a442a8855300192a462d885b704662a4269cc1fb17d9307e17782e9023a307a69bc431086622ca445c1971116194269ac4cd09920082699c07501de03c45e5864508c531a629d8c689a63082c0c44d2f8a9a153c0064d2d8a02140c0174ce5841e08341464b5180e20acc5554a978966287a2eec5dd0b65254e3558c8e811b03ac6724041808202324a6c125152d107e4a988fc875f0e8c20f83ae83eb0a740cb853902ce15843ba877d11b222243638727191a161c149829716a2069c13a8279080e042c0fa80df0db22532695c4d309aa0082694c4c90935349e2db85b10466078a690c5b11a4216d2692c63b0d3216c2691c603158216d43508d218aa6347e11881e29a3b133c268832316710c96192867a9a3703d41434d198d5a1aa4406823f1029345e324866498370afc60d4d1580160f240f24d13878a008426380bd092d34461348d0f84ce0032672c11b19c9343606182ee9a1717cc4084d09832e06640b54d07827614ca5fec487090604245fe4d058a7621e2681c3431a030d040174cff922a1a0a67ec12100a1088e3178629083a16ec11185128e43102c3904cfb865e096c14c4cf9826600ba67bc097100933d6290813919e72a343164cf18b762672513c389144d27be4f78a1e99df096c4024ced87ce0f42675c82102ce1fc2674c49d092a03ac0664ce780361392672c0470199338e07e882f09522122670c1db05d1337e30786a099bb16f466dc60310810fee35583fa8a230aa428841058d56041266bc26d19ad176e2e085da99b3039c0104cd78d0a025a5d9c2551765272e15589ca8d831abc3604abf88322afa4e1c541138531562a98c54984b1924423414983e20522025c567009524c60a78c248caf24c432b4cd584b61e92669c32f15ad33463b1887e999f099c3234ccd933e12524bcc97908e51afe00786bf13c1332e2c588ec99931aac3384cc78b162882662c6af09662872661c05f053e09da660c29f13c132fe03a8cbd856e0a2265dc07508ed32e617c8672996f0ac41424cb583ee07d40d34cb38c922c123e3c5390f8d32c629c855c995f053c0c24cad80a60a32655c1e10b6532a6503867294ef1d543bb8a76994f180c652c33f0d4129de53b844c9947094c14b4ca18a7e05042af4c9f84ce0ba264ec47708d1326e64b86d8993313b44b04c978bfe231c1108c8c992b281c33a4c93960a252c03c4c91801201e24f8c9f10d21323e25986708a330f841ed8518991b14e42c24c8b8b7a14ec4dc855f19130bcc0ad8284990f05340c24c858cb21182641c0070199320625e867498ff12ec1c2844c98fb14e43594c7b887e191a456c441115931e60bc828a98ef17fc4634c7580f60a2a639c15b11a931c61e6849492c70e2463648b9855a22e402f896298df04a428a4c6d8c9e22ec2b04c6b81960bba634c5bd0abd241e48386528103028c0404c67895219c21cdc37707353196065849a8f8f12cc1c4855d11561f1c3384c6386ee0e5a025c3771859012602580490c8d318621d8b6098bf02ac05680410125317603a846298b7093c3144b7590ee2dd262cc8290f66208a62bc0f51326002403d4c5583c216da627c289050a03cc6274c5384c20a14188c30f06220082628c2630a9e0a2414285750aee03cc1f98c4f841e0082626c34503be183c3538c4b8c7616ca624c63f05d60bc407b82010041311e2a78578988b0fd407b8020965f10d45974c4384c22f2a620c0e5019d136661e84d9148a255c61fc3150cf930f633f867b062e255a61dc42f10f10c962ee83250cfd26ee2e389ba95d32ba42898515083e03744494c39849e18c261bc0190f36172a61ac5591775272621c89c9133130ce25a8514808b011403e4c3181e601e2595cb2b1035290e14480451485) (ReplayFast.packedGroup 6 0x25744374d8980160e641ca854f0ade00741f28d891b5f049408e84989b13001c0178951019a08c424d864502b12f3607380cc83cf00ac5e6802d03ce0d226c3cd8f10de36244384ab39566367c35588549afb2034355881683cf35f421c8bcd005a00ac0038501110e12544e483bd0826033400d81e71b0d36b612a89669b0f002c1cb856f0a9e16346c5863f0d3d35f60058d871af925f64be864e9b5715042c24da9907a210c5fa88089b4f15044194da3832e1fe26bec02b179a00b46be83489b131abc42e4d7d979a00ac00580071afa033400e83949b0336044184d7d8a0212625e6c02d04ce35f44e482e5179a153c2b7858d1b152f366be89c905b21a0421c826700160ca41be8d890b220e5c00f83e518aa35e424a84e709ee369c0ad818b179a211c6d1886310021fac0cb82a3001e107a6d1cda3103a1de42b0883e9b4f10e424a84f709ce31542c889c905b21a0416383291b4b29540fa88471b42368e3e886930d2a1aac4c24da18ef220fc6cfc81d1b1b158455a881102ce1ff26c4cd7d13920b643408d89082231541be8d8d09ee365c6c784e706521a4c3e88779128a1a041be8c551b2e363c6cec64f10ce218455a886c9b370d443164d8f9b36363c4364d9b8d521ab442d4d9985662f2a6c4cd7d0872002c6c4849492bb219c430886d182a257455a4d9790de21c442e86af0c9e22ec5594d918be6217a6c6c00b1af236261de83969afb002c6be858b073135f61be8d950a9e35f46c684e709ee19ec13383290c96191c2168d89108a364434987d10eae2514327883510b212cc2264d8990de21c441c885d0d5e36226c6cd9500160e541f2858d0ade153c133802d1b1a12626bec5010c1235f26cac00b0731364e0168d8a9af314046bc4d918d52363e355885883eb218c400881504a607d26c6c2e51b1706840ac481d8a7220726c4c4b31419361e1de83949b0b24743494d838c96191a6c0c4b310a935fe129888a9afb002c1ca83e507d635ee1d2841a9af312546bbc439073135d606180f305dd35ce1ed8d389ae300841e28ac09a1b09842d985d3151a046e1888d0c808f046c02380929adf007400f8326920f241c6464d6d84d20bc2638c43f18e10cae195832d10fd35ae0bf82b1051935a62ce878b0f01359e15686549acb06542fb85849ac710e44e4899f093535866a2828a9abf119c029871e9abb10bc41d4d3f8042234469f425f84be1b7a6adc6430511232e0b988ca816b05ec14640b1816202d26acc1fb15d1355e30586a09aab004c0db47bd88ca1ef403c4d53845618b26a8c419024a08e40174d4f8e0a1b426a6c3cd1a4d352e010839308c135262368d2b08c5351e00a80aa9a2713ec6894d4584ca098c00644c587ea35141b2836101e20b04010820305da0ba4528811304d213140674d4587ea082401080eb185e0bac11382670ba20792600c5fb180135061a186a09a7f01c414344878952121a66ec42f09422682620cc41092d310e21c8999188312540618b0b878a0082508c5f3142226fa43ac17105090c8e33f867b0bce0c8a2bec1790af1115643a8c430f5e222448487b11882211c5858455103610b464d825b065e0a4c2be875e9937220c4234c439882211c5858c9a988324dc4228c4318821f144a28c9b90ea1942621c6af159620f243ac29b087a10ec006864505420a9c15288090fbe1fd403a88749883310414d8937108a115440d843d0876003421c883b0c8a2b2c41e84a5120627f4179880917960a140b88acc988324dc42284391076115440d843d0876003431e842d0c822b2c41e84a5120629844fe82f30b7620246208341068600bc12d86510c121ec45f7875d0ebe139c20884830b62165c4204c418b761a8c35084190c163374017883f023205e41b2861b0ae92b2e31e8acb0c1618240178be986862fa25b9c609005d07760ee802e959718f45f786a114bb049427e8d0088ab115458588470c7a351451c86af107a0cfc23dc6a10d46182422bc4ff005d115621c883b0c8234fc3d887af125a1d74484847b107e2974423845705e6115419482d70d22250c34989370be213cc42286730cea16ec1f084af0b6621042e285fb1125115669f87b10eba1ebc484847b107e2974423845705e61edc45a892d087a10ec00686450c821154068831701d2211417886730cea07840a785bb07c221042ba85c50b1a1adc3fa85f3137e270c60a868f032a2eba22acd3f0f6225243ae87af121211ec41f8a5d08ae0bcc21c883b125a310c21e843b001a19145b982f1126e033c5658845022619d424f84a5107a11540ad817913da202222ac5550c8215e422a852e96e719046204457908e10f421d800d08721914320845716e60ba4620c14f03aa2b1a5b9c32918820bbc08e80ce88af211c21e843b001a191400d845706521a4c2738b731a563104177811d01ca351c19d802e9883078439dcc151081115e21c883b087a10ec006864505d20bac0ed81e1029e03ac05d80e5108200bc22b88450e7620f46208d4688af178422b4c4189ce279239dc645085a129439d4a5d88f620fc69f87b10eba10f421d800d087220ec322863d085a326c52e8d4100420cfc17482eb03b602bc07580bb187a00bc42286090d4e139c27e87cd0909297619f82f308f620fc64d8d3f0f6e22d43d8892d087a10ec00684391076)) (q (ReplayFast.packedGroup 6 0x1a742d84e2d83ce01341cd8e2d1c5f13044c94e2d809a079c1cd8e1f1a6a079c56a85650c0616c42d983cb03fa378a1cdc43f073538a6152888a9bc3191c284826500190e6e00483cd0735079e6f081e71c520132715c4f70a36354c0174e29824a377c1a4850b047208ac28d862c9c43131c0104de183ce04946f04ccd9066305441c41e783ce10fc1ba8ccd0099385e07a80f70515377e0158e2083cf385c0268e1f0996117c56a84c1087215bc1f883290b1a162c7148c5917ee079c1318dde9c53361c04b8823104e20943f88829100a17cc15588ee9c2f013456a8e1f08be13042b783290b1a162c70b8ddb081e1a7c31f8bf710862b6c70cc6550f5e22245954e179a6a10e41a08e191c2d387e4c9804c86a70d4c2994ddf9bd2127256ac04d1bbe387c092848b15aa387470788769c4701440064765904e21b43b288009bbf01346f984c11a6a377c71181251c4f142c20684191735389646882869aa708e46a94e239be6377c21c8e231c2a0d22711c04d1be610e4016899f199a3872710c02d0691377e0268df30982387c092869d0a02377a70fcdf30872013470e800906ea0e6a70ec04d1c370fc41cb4e198c122e6a70bc02f1c2b00ac08e899f0939381e32788429be701346dec3f107392e2612d8b88999b00241cdc49d03cf03ac08e80cc809b079c026839b1c0e15942b78db3199a0e446de8e151be6003270acc431332076416c85b31c23186c1084ccd999a04941cd804d1c0e15946d98dfd1c2133361cd804d1bfa3332709c3110515381e1cd8e07009a2ddc6a88e0a9c0f373c1cd804d03ce266c6d78c65199a381c708ce0b1c1f10640174e0b8b6216d432082e50935381e11c88770019333624a84990c820b942db439b873633340f38dbd009a15946d98e071c1538360fe862c9c1736cc4cc8aa9019a006c68f85b30c060d22666c04d073615946d981e7199a38260928e07957e00ba666c04d073615940f38c7116e92aa62208aa9005d2dd66fe8ccd07290e6e5ba81e7009a0e6c6de834903ce01341cd8dbd16ea10e46fac887005d2dd6026823916ea2b526f5c2a70fc90e6e4cd8daf15aa00bc6e48495157e10641cd801f1a41333600f8d2695ab08e456a8d20809b079c666856f009a37d46f58e051be637a4006843f071e126c17282d90186008412682109c0b22b4701843f0019380e4568de9092937d60168231045637244cf8c650936003416c80c3071e37d26f9c02f082231962208c64809b19ec0264d8990de36743284c5991a227a613289e8809b33342c5804c84d721a43d98800809b01346f58349005a267c0f38dc9199a15bc1948c590c7e125424d8dcd17ee09aa62cc04d199a079c1948c591b1209ae273858d1c0209aa6d2cde7108509ae1358adf90862b7c3494d8983ce333462c804d1bd60d24016899f03ce3724666856f065236246d2829b1be638064218dff908a37ee35488469b4b0a346e6849a98b337242b28da48d3331643f8426b9052096c6d8404d999a079c6fd84390726358c02686990d3612544cf840b1bd203046f6404d9bd63734666856f0aca079c6d286470a021a7427c804d1bb609ac4688d9b051937ee1a085651b9237ec34d84951bfb0f941ba839496572cac3fa4dfb9bd636946fcc501005d37de412881304aa0b426fac211004137ce27388430ca21ebc4848df18d26211a4edc9db138537ae015899f1b5d36963238497092a01346f44ccd83ce369421c8dbd199a358c06580c31bd2125419d833f1bd637be285800d083210341c68ded973600826cbcd971bd713dc0174d9789ce0df46cb4de986ea00326eacceb100933366d28dbd1baa33341a44de78d5221124eec9dd0d293676150881692cf095439989669b2f361c6cb86930fa21de44a28d9c999b08e41158ccd005a378c6e28d631b9a2e3a666cda5087200b46664de58be621a26f1cddb0c5937566d28d63023a37546f0c5010d3a13e46efcddb1aa600ba6eec2b7050d376e1f5842a9bab36946e7c43916ee12526d2c67b1b49372e0c382109b4b079c6e58dd51b9e0cfc163899b1b5e0ca41be859107320e7421f802f003e125427b818509ce36926ecc7d11ba21a4a6e7c33f133636bc194837d1bb2373c0174dd99336125421f83989baf22ec55a4dd5847208ac6ca862c9b97079c6e5899b1b5e0d244cd802f1ba714046e484949ba31aac41e4dcf89ce13dc6cb8d8f0d261f443e78945125a193c41a886110ce21b454b8858984f309c3404dcb9336079c6e48dcb093537360218bcc9b9700a43d64dc9887e371e220800c9b7719941a985349573219441c887115721f1c42e47ad87320e7400487ac9b2b0fac1ce4d89845608e46df88d083cf079c6c48dbd005e36546e3854f0ade36ea6e3c1e71b1236f4017822b0472002c1cb8dbf87d618b26cac1e71b1236f40178231047210e46ca854f072616cc6df899f092a00bc11c822b1b86371628e862c9b8710ac3164dbd824a04744cc4d959b2a36f26dfc439000e36fa6e0c46b0a1536fe2318bcd1ac536f60148d890016001c1cb801d019a358a6cac5531b6536260f3800b1b1236542a7856f1b7600bc06481250932267c1e283949b77099c11a8db983b605626dbc7fb10be36d660a89db0f6536260f38d889b6708e411885b29b63200c43788170556200c445886e92bb) (ReplayFast.packedGroup 6 0x2b561308307176231d24cdc6031ae1061e13083e513360c442b782e913ea1a740658cd903aa37a2027cad5030e362c21c8d611c5e2b7c5bb801d003e0fc47418659092a126c5ad8ab70a16001c027802d0c0a3a12557c02d155d3a160f185b49d0710e467784629d0318fc32d8e8104160a1a56ac1871b1611ac5c78d6115aa10e45bb8cee9b6f0cbc6db4e818c7e196c1444e7f93821fba728c43919de358c4cf802b1b9938be02681870c921a8c6ffc6a10a06140472c4d8b873235862c5818697bf394442241e785160a1415d807a83bb19245ef418783ba061c2658992830f07740f381871c5e361a0c3c1e703ba0fc40c3856f0b1a264c22f84c11cd223446b041e783ba0fc40c3856f0aca01340f389930872133422f8d350b1a39e430586030c1237fc72582011a5a1a8c24e863f005e362c71d4e7d907a1abc4224dff849a0d941b08dff1cee39ee09882c49cf32e6c352840d1bb539de3058b729bff234c159863f15921a8a0f3ce2f03bb19ec0f3818703ba16346ff4c9b9936210a6ffc8431bfe211c64dc64f0f6e1ebc45a89091082326c34c4e758c4a0d9a739c46d18b939c67038e6f8f5e2424736cd430d1d39ae3d289c49c6f234465b4c9b8be6326a6f0c63d16b53696413881f096620620eec1e7030e15bc2b2804d03ba10e41c98c111bc234ec2d98e1b1c6e26646d284391822142a6f0c1870aca077421c839303ce16347328d870c963784734c097103536966d28b9b04020934733c52106c936960f18da5048e37142314e379ca638dc5634e6589f62664601811316eb186429841dd830e079c2b2837d1bfa0e545ba85b10b6e0fac30281dd1cca2d6c2168e579b0e211472b88429ccb13ec24c81130a61398e0398d4898230f2c6084e6183a609061208210981f0f2c6074e5f94f212fa72ec3cb09ee125272dc497093614044cf4e5585a60b3c08380b883cf285c0f3421d85a60b4410e81ce97d7206c72889fc942f140c015804d0d4618f45f5849707ca267c3018c0283cf01340f38439142e13e424a84f91c96392630186a4942f079c21c8a17110e376c0c385650c06386c2d9862d049a091c0f14a8381d22a0a50bc18703ce10e46b18565009a39242808ddb142e1a5c31682471a59285e3238a1701d203941b2861b0d41392621c8e4b0929079e0268e490c7a079c72a4e598c1600ba0f3c50103cd395e4158e511419395631e86a2984303cc6104e5381820032728c83d1c9f12cc41549fb93f61252726c36106ca0af45284e4b933e35dc28086a49c9337f41ca849507d614040178d978c16365a723cd4f02d539164be80e11419390e15882889c8316c411985b69c7f209c44188709c7b183c0e985b29c77031c0064e3982f60a126e7c28703620a2a4aecdcf1ac625742314d778826267a0c3cd77030d38de0e9802e9c6b361c04b4e2b85f20b4a70dc55303ba16ca0c3ce1b030d378e2a981d70b6d061e0c385931c26007400f83e5073237cc24d8cef16b62adc0038a930b6a078c231802d048a37146f14c03817a031c60180209b4b0084036c06d001933be24a895d0935300e5a3800c9323094c67741879aee061a4aec11f1b99061e0c389910cf5061e0c38df309ce0df44238da512b92c96354884292bb257432787b10f5e1ddc4848b2518061a4a70ac32f104d300e1978e148f4702b43d18c0301512c964138b2510d1385670a88209c3b096c1978a4f1106043458e894305fa2a044494e15956a208a6f9cb77072e0fc424a495d904a0cbc4ae41879aee061a6f7c1671029264626589909b2f091c3164ad5898226420f3cd57005d061e5bb83970b260fac1f88d7917d600bc30582450c59013656a858b03ce2b546cb804d1be634d422f800b0b220c246f78c3f030e37e615a82869bdf01346f98d3503ce2b546cb843f1c1e36d41ba83731bf21304266800b001237bc70e4df9868a38546fc88c3081e00ba704c4f70835365e56a804d07e22b7a61fc2611c112b7e2c5839695ab079c0268ad5187e227a56acd970ade079c56a843f1c1e36d41b98375009a0fc456f84c7004238ac70ec43f093a0b9416c82110c4a387256fcd97009a0fc40f38ad506ea0dcc21f8e0f1b6a0e4471a858d0ade0ca42728d87018603d424e869d09ce2b7c6d84e35887e0d1470a802f081a109c24e80eb09c9383e1bb8375087e16dc6d9887705ca12740928e0e9bf30d146fc4d9795aa0ddc1ba81e7009a37cc69a8e1f15aa37cc02684cb06ee0dd421f81e7065236d419f833b1b2e192c24e82e30c8d38ce150880e9c3f07642db4e1d8422354c30d841b005d38561a28347005e1404304841a95ab01341f88ad51c2716341cb4db5824a385256ac04d1c3e132c2608ad51b0e34d422f81e707e20ca470e856f0d3a0c24126821103b235fe6d88d7f10ce36d43ff4d7f95b62b743d789090d22342c60a8d7f0ff936c640b82531b613826133818695ab0cfc0f3469d84c2384a2f6c121005d0e6e44f8315862a17b20f3c04d15aa15940f38db30736162c34e439b801638241cd4e31824a00ba34ec04d0d3a10e44c9469d809a387c260869c9c5b116c4c9469d8d3a079c56a85651b6615bc02683291326117c22d84cb0692048408b8e2d0b1a361c00a8097014e20943f88805159a35fa716cde10c7e2fda34ec1e715aa15940268e2d0916)))) (q (q (q (ReplayFast.packedGroup 6 0x2a446c38d929427192c5094dbf981e13e46cace011ce13636409886d104a0be47424a918a022a446964c0f9b1a0ddc005807909160fc443b8891181e39042f88c65005e36546df8d270036080433e84e49b7f140c27381d9113e361c423868f0fa225147034d959b1a01e424583771c82303c01788911a6a07f41008119009a0d926c6c079009a013c1f88395091a34d4670cce11d0e2ef2670c26703aa0bc20c5cd0f158901e603c818b06ea10fc24a4c9396e2205263ac46b0a5d319627b84fb005d2dc641b880110c6216c28887ea957331d442b47ad84c20c1c15a87ac956f157441f47ad85d2089c1b04241983e090401042298c9237fa0c5c07906ea062c114843f001201342c587ad073a00745b847ad9d06197c24d8a83156d062e33d818a85bb29441b1418b845201e41ba843f16b6338442382290b22162c03c800b05ba0e7400f818514aa1eb40c5837d058e37440fa47ad831608a42c5807906ea0ddc0aa82dd087e2d6c670859100160e7400f818506fa295455c82c709ce384c0fa42dd80f208a421f837516b6338424d80c303160e347138020831719ec03c822903160dd421f84fb0b160b743d6849a85bb11ac741418b80f20dd41bb84fb09ee00bc720804d045207742c8858b087e002c1be849b01860b7428f818b073a007c0c282c714aa211c0fa881d107e36343ba8c3f91b2309e42087b30fe9062e0c58009071a118c60f8c930c4b18fc17442dd86ea10fc24d80c309f613dc017858b06ee18946ca85350cb2191c16e8c648c4b1644005846b071a14d4010819f0c4a186454c422980f20dd421f849500f20dd421f8009187e08a424d8b5b184d319627b8c649b43091c0174c6597e200ba61fcc3d04512ace40381670fe508a603c8375087e2d6c1148e010a0213e4559422980f210fc1ba822909f22d6c2808ab3805e2a466ed8d96942f0c44174465b987e0ba2120c1d10481062e113818a8733103420c862c845301e41ba837702aa39c20c5c1d1046636fc01041878c962b120aac43f16b63044720802e80f3196c0aa8a91009e055432d8a17166e2d6c670804f0cb605541be8187045219ec50b8b3718ca0034133849b01862d6c163858b0b222b7c1cc801f07d6062c03c84f703ea2acc3ba88d9108e35e63558d3d90ae368c4df422982aa196c548867b009e196c7088b3716b605541148ce18a021a040174ac58aca191a340c649147108a6708804f030e055434082f309ce0b1c1be858b0b222b140fa8da10f8a1f44339868f1af2364203cc2290c762c1403c8dc108c51a0670881550cb6013c0c3804d0d0233847018e5704ce34f2670cb3718ca2d6c72d8501001a099c670802e9cb7139c163837d0b1616440fa88471c2736843e88e6c9c23055432d8a17152312541f28ade942f01340278a9102aa162c0278b771b150676456800c82ab0134027819d142e0554548cc55092206ca50cc643092228620aac1551c260f946c54a5984ce29620aac5930ade159450b819d0cb6013c0268e111522099c0f0815502b12a4654884911d0e0baa548cc6516b62a42708c565142e067432d804f009a38441f284910366396c743c2690019396e708849105e2076418580209c23126c16f85b68367099c0d94a178cb612541f28e13142e0674027865b18820764026830905d2259461f8e10942f013c0ce865b188207642b285b30ade38440ce804f0cb60c24620419d8cf6285c0ce8e00942f285c72d89370731396e50b837d108a210c32787b10eee20fc55a88409bdf20fc6bcc5bd10812b16432886b158a21c20cecdef142e196c027804d1cb603247438b771af200bc30581db033a091411d4e87942e164a742c86710da2b144304a178aca15bc6f7858d142e013c32d82671b0539c62738d939ce2211a50bc04f0cb6099c50b8d930a0213e46ed82289b27099c24a8e57133e07546c94e57892a125c1f280c3004137be32d804f1c062cdc6c5cc6500192b2606482f094bf07540ac465b88720e642c584390cb60e62529cdef1001196e2b784410cb6003402784391bfa362c1ca83eb0c8a190474288ea8cb7110400684390cf610b41be8e5708720e541f5856f0c8a18f4320804f009a285c3518501045106ce0f082f0830f013c0268261030e06cc1f8845f1a6a0c4452f869c8367061c21c804f04c206cc743865b08ba197c32c83970512191c00f81510b22061232dc1870872118c037800d0366013c0c384391d0e3a2462e804d08c637cc03b8ac90cb6054452a465b84c2191c32d8a529d13061c0d9804d0872013c7438b77072e37cc5ad801f09ee3a242c8818514a93a26130802f03b62f8a743c2610aca15bc1c986470cb6314a140c261060e36620d9c187009e06cc22e828104c22ddc6328593001a05c472142818ade0e4c34e41b3830e10e4231806f001a013c0c38439009a3174231807700de3a1c74483e5092a004c2c98b5b07d609840b8828108320c1c14281b30c593a261308e889d0f09842b2856f07262b1c1888e86850309840b8802f03b6067412282e9050206da744c31100423a1e174899383aa00320c3c993030d3a1627b82289c5f18f424a4187830e0e6263ac4b310652b1655a887b137108a60178c75158a08a43164db9992e224a6c5c0c909f6126263acdb9005d061e2b7804f009a061c6328395003a) (ReplayFast.packedGroup 6 0xf041d3837a9b8301342bc858d0316374c0c18741067e053413382f10192376c01785011b81376e30582470475374e2c6818b040a082c0bb833f1bb50f1e1e38dd29bb71d0403c82e91bb6047c31f83991c1328e40174e078a0222f2701c6090c5938060268579031638040c08179060e09844e3848d067e0ba4352860b03c938062c6818b0e8238040c182671c0603dc010833f07da0bc46cb848d16e703245b986a49c07099c19f82e89c0316340c5820b02ee0cfc3a08079091a376e174863f0d45062e0c5839b873619ea6ebc89f0cf51cee484873a98d709a4635497792ee1a426decd3508cd363621f8497092a030c1e080209aff127c1d984949ac3032c4568bbd05d6127469a8ce701ee34be1f384e480f31d0403c81828317062c2a5858d009a34bc2a58ccd17b600bc2bc80c90e8222446b08183067a06ca6b0c20b02ee3a1c1774d2f8af205e41308dc90c960ff23a1c3290be21d0a5edc60717b5339e2618e20999b0f2c30285b08317062c4234c0f893e34d433a851503d6303a5f8c33b17e1062e0c588431bce139c737864e96f70bfc5bd4a139a7219d2292c2ff0ce9062e4238525031610e40268ccd1426339c65dc4611976119a673cd35030234bc2bc4ccd9086361c422843919ce12541d988410c9e1ec43c585410be6166c2e28ccc99cf193c3d8892d093e34d433881eb199a2102668c5ff0db1333632787af12121edc45a87b1125a17cc4e189bf182a170c41e868f044220245438bb49427098421c8007019622b40378a130992060434e4c63977a34d256ac20b1a6914960c58439009a130448c88ad092a1184233846d168234bc2bc818102f2333466c418b8b1a01340c58b1f0c96211c1308ad50882149258fc8471b0e210c420864f0f5e24243db88b50f621d542f989c3137e20f4347840517be1fd4415880909de2d641d08b1e95ab0c1c130826d1b0e0b1c23c8ad5106a1ffc436886710b212cc2a085f3032e1ecc5088781116a13b42778755125a1e2c3e98c8f0cea30542e18329066a34e4174887f01be070c3a5845317e6168256acc63115a125424b80c315aa06040bc8021199b0f040064c638c9e1edc45a8d3d04d61ee43b887af111224243d8892d0eaa155c24f86750ce22d2c0fd8c6306521a446668693182a17fc27787fd10fe0a940cb82930ec618dc63f85ca98c72a643d789090f6e22d418382610aae221417480cb0186123c56a8d2f09ca05e41e981e5042600341bd839f1386172c53f8cd094f720d43ff886d10ce204c42c829d04a6065c3d98a110f021e2427684ef125a1cc454389530526170c2e28a7a878f0f1c0064b9f878e00ba54cc01f19cd284e24e83e70622271e4fa82ef046207920c5ce010315090e354826a8317090c456858d11d610a42138379018600840c5818115a9149669786470af210fc0bc800c8487380426184c7004216340c582610302314c5d88ad508ea032c4e38bbd084e0d4a0c5c18b065235fa03cc20b05d9013e21f802f01921272026c04f009a36f403c404d809a01e41f8804f19c108a6100867c830f131c2928b9f004101360c38d6106ea08a4121843f093a002403c80eb019a044c026858d1c061a942f8861b06ce0a6c42185658caa1edc45a83158fea21040cb8daa8487061c6b08375087e08a424e800900f203ac066811307e20084005856f0aca013412188771122186c10083648487127407580cd00520fc401081e9049a08444688a128483149c1b24187809e08a403c83f1009a162c2c68187072a1a8c0058c491b82067c07580c9005e008430582431531061e027822900f20fc46fe8395087e12740758021030e0c54120418784c2061a56fc1970fe509060278dfd00f20fc41148395087e1274075804d0481285e2138e0884830fc427280210b1a062e1268c1f06ca0d8409d82c4809f08a4026804f15e2013c114807907e2162c56f800916ee130469a84cd0872013424e818b0482033401580291bb618445cd49938d3a09840ff8a168483093460f836506c20b04528418b809e162c5bb84390452127403c83f118c62b7c69a804d10ee224472086050c360804017811306c9013e0c58079009e132c2608d3508be133421c8229093e0134351863f048200241ba849d0b26264c06681131c0636340bd8e429b1b164c125837d06ce0d9414d82f31b1a211442186af0caa21546eb88569b1b363432787b1125a19d44224e038c0621da4c9c04d045201e41f8804f04820dd469a85930872127426089929b831824352424180f20fc41cb804f80f20e44260804d0316013c2b78d35099a08a41f886a31892032473c824116e5264e1258c1f1c99062e03c84cb031613046c38d35087208a424f804d13260dd424e85931b822114421864f0f6224b46ffcdef0ce137061268891040239324c9c0791a6a0fc4026804f183e344417582e90196264a0c5c0791a6a0fc4026856f0722013c0c581d5849a307c108418b872234d421c83f103aa062c6248a91819600320c5c18b04d22b12114c07907e22a441148ce18b160e72114ca91009a08a403c84c11a6a122c1f8804d19c22abc1268c630732376c2858b9b023218441b282010b6d36fe60f82ec99c301e4246804d072234d4670804e97c30d945f08360952326345484d93846618b2607c10115d12a466df8c0f09ce)) (q (ReplayFast.packedGroup 6 0x1ec439a892d153231c453b8aa9001a110424b80af103636a40198bff1c392aa61258b4702de17c417986751106369253bca9918e2310c125801f140e110424b8495018e0f2c5498dc2940f007c468816f0019074e24984e7188629dc5548a0703a52aa60f58595034a20dc413853912c6193c3d887af0eee371c5548797102a0f8412a81610b9a1b7c223cb330f25074e53b84931886193c72d84e708f21ec43d7877712921cd47368e8d0882125c72e80af018e00bc54981d30b6614dc4c886df1036111c1798a4e888f143c0f58e6102b615842af83df088e201c0198e5e9d1b139c638800d0aa62d1c66686190c0e33e42984e6d98e2092c33a82f302de003422084971cba031c0178a9303a639842d9815b0a6e206c4fe8963100d05be0b781d70421396e2738aa982f6092c00d801f056223447048e871cc20a34554807a94ef07ac24985951886069424f8e5b0f2e281c7464797906e205429c838912c6193c50681610f621edc21984310d722ccc3aa8a770e8a1e5c36584530b9a017c7364e8d88f2193c3db87af116a24241258e8b0496127c33a82f30a1e0d941b483290362250c730834901f6325c3714e8b8266149c744ca930c593a1e15e8e8582760da273cc551079a1da272dcc4302f6092c00f88d11cf208442a881d3199a396a204c837104e14e41c489630c9e28343d887b70c6e1cd445a8bd70282050c646868d081217fc16a81090dc539e60bd824b003e139c468821103ae074c0068441093212741e58e5b805e3826099896889330994704449389ce001424985bb0baa2a3460180c30c9e1ec43bb892d0932371c43144998b7619c4339849f05e612626e3cc7d106d35860618ce7093203bc2984493800a124c41f4d0f878a3152249cc430926139c60181d9003e343c0b781d49a1f139c60181d91ce200341848c6a8e872a1c6dc44939886139c3a1864f1cb61ebc4848e711a1e3104422849303c2371a249c6450c8216cc2db85f10926231c19482f09a1f139c7388d0f03c2077c6e38d6109ca0f1473c4d6181ea030c24e83cb001a33f61348d6119fa00ba687c4e71ce2343c27283c518aa16dc3208e7995221272687c0c301ee0bbc6358d0e9ce315441e68ccd17b6013a68dcd1b004139be061849c8237098408d80209cb7092c0ec801f0a72396a3a1c04d1a76139c6218e6f19ce008463888ad1882030c320864f001a07840d987430b6539be29c8d3b03b2092c72dcc1f1cb620aa736c01107b60ec272dc21102b6258a69dc4291a750c3e187824b03b205ec1084e57977a374a568c55304ce2b42721c2691ac121ee53a85c910f5389e19d8c8f867a00ba43dc87b191d310e0028592980734d46214bcd8ece0082458c99918e222c45fc8c0317993886188826106522a3a709cb830945384640f82fd09453826021828a9b7b2a346f64db186220984547c2eb05d2030c5474d958ba6013469d47738aa21dca6c1c1950bfe32326bfc3e10ab934ee2e983c51a33130c1fb4bff925a1ddc2e38bff1961320629c87af12121edc45a8c970d1a043c2c184050dc52fce1808c8093c70df44f1804c942707fc65749ef92a612cc50d88f514250e2e1c585c70ab90ffe2008bf281a71a3c3e7878b125a1f443bc89ef18d22ad44dc88c507ba07dc07183ff01a62fca645cc8b0c8a2cfa64dc7b10f6e1ebc3bb892d116a24246348ab5143e26e44e18c97182a07dc1ee80e31769322e3bb892d191516860a385a096f327043fd4b3f8f1624b450f8d7f11892c96214802091cb17cc4114005931a0012458c06f17f10de601584fb06f11e3e3c787d290e710e4439473781d61272121c949125a32e446f85bb1161062e3d8892d128a0be465c85bb0e6d00ce1508806800b062c53d82430a96173c002803310e2163443785cf14f6200c40b882905f209542a585790556056c47240338af20604019400594f6001412185cf0a9615e40c0818b006705e469383cd00651d9e21c80771b7913d606084968067003422082651b0500160c582430b9e152c2c68033104a38d4287881304aa21b417c87ff199a11e40cb832f053a2b5c395872f0e5a252439a88b50fa2237c13b8df7059e057401a81c30b6617c469d85890d2a03ec1d183a109ea00143b347378e6e1f44167869103862852019c18b0486173c2c68a7b0066346435488271002095415586550f5e222470a88a695bb0be412a82ce91170cbc595403395ba1ebc48480330a962c94441403393222b6c56e87b112921ebc44487b7116a152c3f88805032e222c14b833500662c962f887ab0b6500ce485858516f216245d785430d6a00cc45882788487062c59f88470b1a2c944368801104e090c70a8789054a065c3988ad6967f211c0c5858d19352c7e17d82fd05962cfc2514a7b8ad6013247cc5c301b51a7617c87ca8933310424c86450b520bba2b6c30904060ba20c5c18b0ada16ec2e7858d0bca178c2aa86210c3e365460f80c314f6098434e8c531c2e2214076829b065214c46c3884710861cec47c4a7b8186374c53d88eb163d29ee7008329093e03c467383691b0e0a6c6d88e090ca229ea704c7b10f6e24b445a867104d538061b08365026a0b126e9cd351331370619f863b0d4614042818e08878f01342bc8dc102f20604700818b060e09844e380cb01860f1c0108dc9001a) (ReplayFast.packedGroup 6 0x258c35981f90d1a27bc40646d3861e193c3d887af12121a3c34985f110560ca43bb85390d6616ec1278c1f0c5a25941b2842703be33e2346cbf302c21b3459986df09eb09cc228428f8b2a00cc0028c43051e13d4431883702d6209c29c878512c6193c0fc87af0f7224243b8869306522c342d0876310b62cc42e644f58066001462184f504da20c432787b10f5e1ee44a2892d12121dc434983290b42215459889ee8b430c3c1dc44f5851e09b401985390f0a13d432787b10f5e1ee44a2892d17fe24243b886930b4220bc40c85c18812384a2d0c69317fe24b43bb85390d6617244f78493103d13d60198c43061e247434983290771124e2518433897a1db21dcc24f056223441b0430f88523652147c005051e20dc32787b90ee21ebc484886302d614e44b181f90b2a00cc3c2868f061e17fc42d8b310b9a1e4c3cc86d90daa040c619428f80660014147826d1062193c3d887af0f72251449689090ee21a4c1948db107a6174c0268d3b13de2152147cc43051e20aa187c64f0f621ebc3bb890913c61a4c69d8e20851f14e4130896302b60c1c65b40c18c3e17540608a8c806700cc42142218baa0c3a0a0c4ed09de2e0c70986cd19a21a42019c00508f200cc40e81411b22217c431864f0f621edc3d7878b116a24244df89c3182a08842028baf07421c4c3a589ab065e0a3c0a385c503de1f020a0c033000a207423c814110d2379432787b10f6e1ebc3bb878b116a24244df89c3182a08842028baf07421c4c3a589ab065e051c2e081ed0abd05060a080330772193a210c3f30bdd10262e48b7e87731ec4420843909ce17cc59f41d3803e05ec1308e36828300cc002881d08f205046c8885f10c620c432787b10f6e1ebc496878b116a24244df89c3182a088420283a1021e2ebc37187130e9612cc4a986750b8a170c58f83b90b4105ae4c08dc6828300cc002881d0c9e1ec43db87af02d61ddc45a890910d220dc6e389bf138630544b18389136617040a0416b82d61ec43bb88410b7a1aca0d8c8d11d0d05ae64d8832828308840a08bb5175e1c94722403389ce001401985bb0c3e1754546816b0362218c41880c10c9e21543d8892d12a505ae01985d3151a175430f85bb0926139c0028c43034a05ac0d8c4391a6a374c24a80e702df2ddc5fc416b81a2139c1ce80c10c9e1ec43bb892d02d6371c3388cb91b4905ae32787b10eee1ebc48487b7116a24b40b784f50ce619c417d816b18fa20ba0b5c4ed09de12dc6dc40c199ce074a019c033000a20fa019c033009a124c2ca84e7188606940b580c1106e209c29c89630c9e1ec43d787771b8e07e40b7826d04aa05843cb86df16660f843c985cc82df20dc29c89630c9e1ec43bb8dc703f21edc45a87350eaa0e24413859508f205bc42d84ed09de06c45738e45165106c631b843317ae05040a18c8d0d1a17fc16a82cf0da6035c5ae416f906e14e44b181f90b2a11e42878d3b081200841f080d1165105ae21c8d351ba612541e28cd917f103063278493006622cc2738c43034a1ec43db87af125a22d4484816f0362108424f8da501821ebc48487b7116a1ec4496800d0aa6033407d816b09da2e0c25984b7100e325c36c818b97721b320b5c7b108f205ac12a8c810315108633a867103f61d0a0d8c8b3009a139c69d8ce700421084068850f0f5e139c0d8800d019a02f424b842d1012095457c41b18f5e24243db88b50f6224b423c8805001a2ee45ff8c97019a1b3464080fb12861b620b7c0330926139c621816f03621bb4060c441092e12540608b0a8ddb09b427a87b1116606940b584ed09de2f7c3d8892d034a22cc136816b170619d433881fb0b8e1bb2066c553199a0334017416b8eee20bc006853917fe0e2409f86b311ae17240b58bd70e0e160672286d489eb1ec44968819103e36943e384f50ce906c6621849300661ec449688b309ce127c2c0867504ca0bcc53b83c5004203d40d88e1694ef0994220849d0086373a0d8c1b1050d27a60ad8cac9167002c2a88d4c8b03124c3d8892d093e19d4621826d006605bc33884f505fa171c0fd858109da13bc376c7af12121edc45a8db88b0320bc00683890d9a04fc5998a0c89eb171c3d8875510320e2422980df1a7105be02684e71a76339c010816f0843110427a416f89ce339c638804d1a760084006816f0c32074e2958531026e11d20b7c553199a098c0b88e1b025e14bc23a8071197903363038e1a8067001441f801b03d6013424984e7000a310c019843903a6033442d853909da13bc32787b10f6e1ebc4a48745116a242444489d502de20544f4800d0062209c12a8e1511060a8414986ed0bfe26a42c088b310fe0e0435b8421075527a65a385f11c2a1a420b7c01f02f605bc62c800c93ab15441e6837b13aa2b020b7cb470be238fa066c00509ce124c01981d3009a310c4f4899914ee03340218bf8819b2664638824b00360134066800d023a044c0b78367057a30c45fc4a77887232ea4f4c00509ce124c01981d303d6310c24f89e90c9e1ec43db87af125a22d448487438cea19c42e38a0709da13bc3a182fd1b71281e40f89fd10191d0e3a1880493d3007c0bd88d113d210e4125804d140e15441e6837b199a0e9a0e9c439003e130448c8c711cca373461540338926139c0e988451886193c3d788891212))) (q (q (ReplayFast.packedGroup 6 0x1efc39987570712235c3e3844d08a6172431b843105a20b3c06a814304bd030641f898d000a297c4f180c1108213e432787b1125a27ec24f88eb0c3210a42138bef0ee61a9424a83411385297e4c68a5e94ef0d046ab4a5f93c6193c3d8892d0182286442049e3907e297c002843913c613e42608919092a2ddc53b8a97867e032473b86a494ef00142c0864f0f6229dc42249e38b26297c00285810872030440e824f0c9e1ec43bb892d13c62a5c19f8845143e26e424f82f306c2118415e8476952f160442280050182207432787b10eee278c496824f14be287c4dc849f05e629dc2808503005e0d044f78be094ef24b450f849f08722cfc2f887730bb9297e0608840944b0aac3d44a19905620f454b8844891b12346314a07957221a24fdca1f1089270e5cf83d0891710e42608919092a2ddc2338dcd023a044c5ba86a48183001430180c1091618842e889c31519275609c8530938700143b985bb138614044ea802f06821a8431e864f0f6224b44fd82f30ce621124fdc36106ca380407281af093616a411d49ef8872308423184770b2604d44edc2bd06cd275607880f71a060d924e1c77317de1a941a08df501d612741e5802e8ecf2d8c31f8a388bbb10e424b8dcd08cd122e00286030b26122c127862d0b4217743b2c7650a0210aa2d0c01d003e16823b2c6030d3e1a9431d8d25199a2d922eec60309f224fc24ccd030d49046e08d8dd682ab15441e681548917164c0028603049e0cfc653862d0d4a18ec28084f916ca16c216fc513140d08a62d9864305e1046e00d86030c7608a42ee40cd8c76286435140c1800a180c060843905be2a342ea85d3099a01dc0da811b08c6012c5bb83970b2616e424d84950016347c07484f90d42033423b42df800a0304301804d0b2606d43b982df1a6a122c2d042df856206d400f822102f60c6416f8969051a01d409e41b580361d9a060c0050c0603042dd8621151a17542e9864f0f6224b43b9831b036a0ac44b4836101da0d041928e07005d0c9631f8286836b06d43018773064a12643b28c87030a054465785b9079600bc4cdc3411bb51d963b987650d42381c68047658c7a18fc46980e718421a6c24b44998636127c078836906ca0a6c19486710ec906d619f8db0819b18fc0388ddc818303040028603036a1dcc0668593049e18b424c801d0856372444344998c061dcc4cd85a10632126409e89688ee70d0c28186a4887f10fc3b9499b867e329c6d8863b0c7a0f144fd45a19336168401044998c062d1c0bd89c3199a16cc2d88e3d04020f3424c800c93870adc2a88d5b135f019c0064499888212640178503092d122e301899b004218ec1e28e0b0d4106d60608005064a180c54c89af138603dc0788969036a16cc2d8848b0d4a347c1a180cc93872a644cd85a109c926be19f86a5091a22122d0c63b078a348a0dac6430aa6061470b40c1800a180c27c830f0d4a1a7c31d863f018233346d985b3067e23444988593050a06d42d0499799de2fe244ec89d0cfd08be5a08d6282a708bc0a981a2930318dc227411b81862a6c08d43259a3a0c924becce51a69258e0f08158916703b4077828691630a9c3f6425f8d9a2ccc12f86b0800b001442347c18ba6343a3ccc26714bd1e5e13382ee8edb04945a147439c4e0baa392c2530a72059c14e87b30e0f09cc3c0423184620baa376c309183e339c54a45cd877a17341fb46d3848e181c67a468d841a313a2e6c6130835001600288428b43093c18785a112d238244a88139036e00822c0c4cb132e2bb433d8957144a03a46b18bf889472d045fc444b8bd219ea223cc1f06760d92002c98d1bce0012147c7b113a109ce3bb894908961d7a0dbc2b102f606da0b5c27312f900164c6800481a717444d74033822600ba002c479000a00cc0b58845107e21042f9868f01a6276a0b5c843000a20fc48e828f02d6165401984470c9e1ec43dc87710b021ec43bb8693087214e44f18cbb1c2a25843d8892d0d262ffc25185c11035128e40f84a3101916063478693044a258470a8d3503d6127c4968bff181e384433a4447851e00cc349816b1886193c70a87b10eee0c3c34785f10b2a14e44b089e305be111c251881a888f2ac440242df898210e42308bf900ee2a3401088b104963712147c91d088e05ac0198c430a72193c3d887b70eee22d44f182df0d1e1a4c2f8832915a200340658269177a34d414742df88720f344ea80c3099a126a147c439049e0b7c1478477057a307c1af80a117f10b7e2e983c51a5216d416f8e4c888f05ac01980051886247421c84c10b020c3c34786930be20ca4223828e8b0301345bb8bc31519124e60f8a8e888f093c60f83650a5204e46de428f887211820b5c8430066001462181a5051e16040b5882115d6193a0b5c5950a72124c41b816b104e20544b181f904aa193c0b087970f620f843af84470b99124e29c85950f0a124c40c88070c9e128e12a82f90f621ebc49689490e6a2ffc48489fd08121a4c58684a30e26038406c827b02c20872249c5390f0a0e244b1864f0f621ebc3bb8755125a2ffc48486b30d26172434684931009160641f8595034a14e4369883702d620541c4896302d205843cb83e10b9a1e4c3cc8b330b011b4e369864f0f621ebc3dc89450ee220ac4848bff125a1d543bb85390712) (ReplayFast.packedGroup 6 0x6c441488210d561d620d8c0970d5606c46be886516ae200a0d8c2f91af9023641b8819036220e203fc1e70282005403f82c108e6206c3308097011a35f440a408d9036025c4c88b711ba2309203fca990cd2198c239863b0c7a17b427289e31ae20f9c303849d011a00cc03f80a48bdb04d407b80f506c60da40528ddf048e17b20f3c141056a079c334425f863603d419241e7828223b431f863b056a2a6424f847908e634fc00e85d307ce0e6c69385b70be2001c65781e705e61f2c41e825f131f206c197884684bf206c422883f131e097a3e5c837103220bc41c86ab0f952f5e5c9844c8eb314e404b8cf710321fc46ea881f0fb60e2428886370eb105064c68140971325b444f8322966308d40d14a4d887213043d1c46b08c11bfe46888b306c506c63558096828306c45268973108e0504422438780ea0aec23787a2828306c42c5883f036205045988dd1103606c45268141166225cc2c8809717ae20f43fa87df065e2e24151838716561cac397872d0eee24b445a87d114ea2e0c37f4bd788722c1403a846f18ba3a0469a4bc38a722f0a0a0c1b116fe050440d81b10b2227a45eac591002a0b0409d8471015614cc62f81211ce92f0e3fa882b0fbe202412a82f9055227625dac25502ce1b7c3ba88d693d31fd441587df07122e224adc13b08e202ac62f812106c5222e1c487d304a21b7c3ba875311ae27a422847d387120a1c142805302b6256a0a0cdd103622ed440d812b8b2220f409587d302821f1439687f50546222a0a0c591107a2f542c88539107a2e0c204877713761fd45ef81408fa714e441e87810f0e22d43bb892d0ee21f4c4dd8bdf178504ae29c859102561f143df87c90ef21e0c4848771137629f43fa882b1b0629d419783fb05fa097a095c59102561e045eac7cf17be2e0c20486710b8e1bfa095c5390b221ddc4dd87f517be2e0c204812b02831bfc3ea87710fa21cb40a084ef0a2a03fc0cb8cfa8dff29f43fa81418a72360c4db83a3112504ae5c18787116a1dc43e98a7d0d761bfc09581410a292f0e5c18409028223d25dac1b116ff162c41f4a4d908a29345bf8846975f322c3c04b7f908206c42c58591149a2dfc5d7881b1ba217cc04b82b519161e0418a4baf90ca208442a86ab1b6d2e26007832f05462f525c2c3891b3d2dfe52681b10b22162c5988ab5908a2104415883f16c60e245b28ab4966310e4260891908d631d4598846296eb0cbc40c4b658eea236418a4b639a86211a5aecd9110c92d0e7038d02949b06c44e1c6491c0e340c5784737840a082c1b245658c761a7a0d8c0050362180c5f784998d3e18ec39b84988917180c3b9802e83d310e42658a4c836326340f480050182210c0d8859314f639f44e88619168507a642180c1108a1abc41e8005108606c42c98a7b04262d7424585f10c36186430988eb19ce07a456d856483d323440c081e88917084c5f78773138506c60d880050182210c422858d09162aa6357883c93a32aa435241b19082211442180c10d5e20f4421858d103a2d74127858d105620fc2de86b311561edc32a89d1054e20240d887de96bb10a426188ea968f10a44684b3d853a204a586c3891711023624a808d09392c2e1ee8d7e92cf259c3df4aa989822aa254fcce7092d22963068a9e84230f2c3b441e9967a15e40f48210878f0ac4712439b878a229216fc343005d084e30583410d49030642180c1000a084c1cd8b0b0a02140c58682df078e178c2aa8613018600bc1a28c1f11452c36066802e873717841cd4b0b8182084c0028b0b05be0f1c3098b0c963f1824586c33f0d492c2e2a586030b9e313473885b304fe07840178347001a1d962208e4285bf3704002427f8a963332109c0c1000a09fc280850309f2084c2f0867b0cfa227c26782071615084e002827f09f20304281850109ce163453d82df108a193c3d7881b0f721dc444487b1125a00bc109883d17be2be433a8671065a35622d0c54b0c06173c2d087650b66386c5cd8d9703c50b7e422843909f2140c28084e70c9e1ec43dc892d0ee20b7c65d81b51a6a13242aa824d161710ac73b862c85bf10e468082df093e2fe4230847701460284039876786ce0d8c126832685bf19c416f802f0b7610746cb427f8182261c060858d14f6001458586a30c7618f435286130c32182c30d86090af21d9c42286a50c12182c31e827f13fe339c586820b170927fe24b80330a6109fe0ad863d0c9e1ec449689ff163e0bcc13f867506ce127c0198496963f0d941b082b314a2125c24e80f11a5d27fe32787b1129224b44c88adb107a27fc33a82750966201a4ffc2f3168d1d9e5a188450af22c7c32787b1125a27fc4cc8bf908c237345a081130ecd27fe24f89ff168f00bc1b28e7b06c12d0e260891917f214c4598c1131b992c7e0c08d351975270e58688eb092a10a421389c2961b339c2f2824d127e00ba585c3290182163432787af11122be256fc81915be2b5a57ccb2b15d70a943fa4a9b8c06173c54d4aa993322fe408e8dcc83d3153c0f44a9b8a9636cc2d98a5f926215e2517c0a10ecf028c1b340cd819a2a340618766819b077c305834517b603342da47378796278c39b88868237180c2e8811b0d3d0306060884293f7096c17c8a2e93c72a3466642d1823a177212fc539096619d43e287790716)) (q (ReplayFast.packedGroup 6 0x175444847ad907a211c4c688450d56019c41f882b0f5a1f0642085bd0f8d1eb641e8847131a21143558067107e14e4415864d0256094c1c787f502ce21ec14e819704e61c2c3c087cf034e32346c18a7f0bfa238a1c7c98d049e164415f8a6d0f9622b4638800d0aa631ac13fc63d0cc5019e326812b130e26d452a8307056a05e40c0858b19961eb431d80670cf2314406585e3001a0e3c2b94067830205e413f8bc30b9e00bc3e08067001926d641e8987108a20ac4048c53153226d24efc9df0d21268e5c989a2936b1fd40cb829d108215045b18253108e1aac18a8a110f021e2427784ed125a1d7c363873112a62a1c14985c30b8a26d419a88e3034d1f4e29c87d298d726341278591057e29b43e586ff1882007c2ea842b0c61318e19f84c5187931661e58dc909352a662c58987049e0afc48b8a6d0c7618f454c4c538b16152c13f85cf161e162c1278bd5963218c24a6c6490d02381c5c4802e8f830e3c7078db08507192451f408b84c2154c0f08c591a1a181401780c905de1f04188406781961104130802b00ce022c1418c6b129a314a045c0cb0882014455e8bd480cf019c045805098b3181c0ef8d0c98af284c0c2820b18d5314e065844104c231043b2849d05ae0f1468d49638a9609840bc896298a30c4401080c30cf130ce130831118a60a1c0c0807100412fae2bc804d0ae92f7e5de81e49787162c4954b898a062ad61a386a2809f0f3402749e38d261a3c19485f115a1259e2a88c7a8dff0f2c73789e28a3f01fc27d84f7056a13e42c5866912ce147c28e86ff048e0d9c11c862e8dff18441a486fe837f01fc27b8b8909f20ad427d802f17862ad42c881be9787091c30386d306d223441878a7096df11c462f412b8256210a495c54b16dd04ae4958bc3103601fc5f58bdf0a161064206882b155e2e2427383490dfe211c41e8845107e1aac558812b0f9e189c49685bb12a51bfe2c582b511da189c31f85e30dfe15525efcbeb17120ad403f84e7024a04641b182f3108e20f44228bdf0d56310c33a4beb986601fa5e1c07f100a263440a8c331afa025c2c88a6c960f2c1c558492b908612d640d898d096924a66128660896b12d45f5884509f613e4273882b18a224a42c58591107e09b45e1492985f209541368c57108e1f7c41f892916c60cbc4958cc298af004c136855703122f0a628c1e702760b042388591002a317a0c4c2bf0312306a536c2bf049e2a74285812514d931364208c45005d29063178a410c512fae5f584b4988b0d0466f4beb903626342738c33108e20f442286ab17d6310e4ba8ab0986714042818c31805e29de3248a769857081c3164bff8026070225ac07f1085018603084b5089d23d6030844e8d9f1aac47a45fb8bf61b3a4aec43912b921ee355887a96a31aa45ff44c5898a2992522c31b16a1121e217848692db25b452283228bd717ac47945c18d561702367c6ab0d9d088e355822292bb257423045a184fe16825eac0cb19f91afe00d8d6085530aa435f49c797aa079a33cc261138d061e2618186898b19e42624b5180362d423d6c33b0f59075600f81d49327007c4c94c2988be3942124c5411ac906de12481b6981f17a45cd4bef84aa38aa561c4391a510ffe2a98ac287ab0f541ff4be1805a34525edc45f18ad2dc61ba8c2896af083c6224a9f97ca193a4f4c5f7033636aa13fc5cf04fd270e01a821c8d3b20743af407f931a01fa192c6310f4210aa046c4730cc101fe03f8141011a0ad419281e711da18ec31e863f0d3a234426184951bfa0fa42b9469d850a0a1c0c0807b153d13960bc8c50864b050403f808d056a29bc47683250c76097c2aa84e507e215ca046c07f0d3a21140a081e713220234415881b1012211c3ef832f05f2017c14f82770e3a22243998b2b1b5a245c05789e88d3b211403f81411252206c4e18bdf107a20244238b630d561a7254cc7cb092a125c6fe89830ae62c642aa862f150608e4308492992522c3a122c471153106f60e081bd048a068a5a1c471057619a2587c54b0b9e15cc2ba8dfd16d52a66161866893d318f431d8497093a339c6fe89d98bca15ca4b3c54b0b9e15cc2ba8dfd030205e469349298a96173c2b985751bfa05f40b98d268ef7390449885b68eb303c4093407f80fe21120f3c471161d01fe03f829b10560ad415f883f1322206c29c880903ce1fd203fc07f10350776154877a837f19a423880130362077441f4189849e06fc0e0814d1a6206241b4820d14e501fe41f814100fe19a42388013036202340eec9e9108d06c612781bf038205340d18237046a18bc2948366811b19245a181dc80ff270c03f83250eb20a6c15f82c1011a216c42a881f10ba20343fc8da30f520cbc4948ad6811b26440468c93096606c23acc83d00fe0c943ac863d092e259c727884492cf02bc42288470d56202440d832f12ce27f23acc1410cc50c960a088ed056a18f43348497092a11cc19288d1078a0fa41f183bd0c4e18c4116861080f7010c073807a864b0c940508dcd023a0d8a392c38917ad01fe24f807f0eb20a6c15a82bf058226440d88855105e217440687f90e4a215a3acc1410eb2093c3e5c5ed0f9613922f6c3f50bd91d6655a807f828201fc12782bf0eb21f2e07b80f106d11d6654684e50bdb0fb431841e785f227620d8cc93011a) (ReplayFast.packedGroup 6 0x7fc0f2451f82fe0adc1424503905e0e2442a450186b2084a25ac81f19aa215a251c8cd02fa0082193c36106ce307c468820f01de0c9a24cc92f1431124e126862887bb2154357886287b300ac1e58ce8871f05e4623430f87ba0f6428942d18aea18ac1138930819b0d0430786a48067033401984390c061262133c1bf180509162a589d883d310e42518496819b34b401982450c0613e42818501019a0d042d0830f048e311431d87a704ce27bc54641af83863952060cb77072e16d41f582270c5500ce0d780c10872130424a8919042607a40a0803283d3084c48c833f16e503061228843035e03040f48e7c81830b4421c81af0982125448c82450182084c54b8033892618246bb803313fe1774214861d017a0d0c010836506320e3a249c439098212544e886a500a2267a168c24505a2210a20ec24b02f607021bcc41d13ad0b4616884cb06f206bc0a084c91a6a127c1268845064a16ec43e4379848a0b442648d35035e0cfc060824d0d4a1a8c304863f085615b4318435d802606ea168c24501820d7421c81af092e12541bc804705a230a44cf8e4b1306118c1a8824f06aa11dc1f1c01501490b4621c81af092e091465d82d1071f160421c84970d4a182401985dd17f2118405e8b4101461d9a1bcc439035e2a5c24b43778a9e05dc2ba435d842606be122850109f20d742668d35099210ac696824d061e0d046cb8b570aaa080c1b08593035e266a146c07505190d7669684f9048a0d74280860b061e091c1a0826706ee29ec2aa8c2117f10dde21c859313de257423b82bd06ce0d84050820f178a119a1aecd2d0b0213e419f8501061e28e41ae863f009a15b41f98a7b0bdd0d7619f82450872091c5fc8461145e11da1acc5030a020914060802f061f182c1238a40818f031c045427f80d21192134c46f0872317403a82bb12fa11bc15d8873009a199a025cb770b6a2ddc02585b884cf290421c862d009a10ac23383e319dd091612286491c0e30c2122c50306862bc20eac029001a09a40e8cbdf05e106fe0ec85d50b6506c6129880e80ff20e440b88030fda0774432404180ce010427c807f0c922f420c3c5910489032e08b853280fb15042ce404180ce193402084b51012147c0df881a8083019c020826114aa0c1c15a828700fa032c009807b05de284c2c881b08197079c4a68591002901f615a807d067a0c1c52a8ccb136a05e40c0863d00f6339c33c849b1bfa2f0a03ec307110a0d8c09d807a8083019c26c82c700820cf419d807d008a1f1c0178c651056109c06586050d7e0ddc02840cb908e350c0c3407d80ce162c017842709ee0144209807d0f4217942aa8ce702723062028c42709ee18bc126835519ce14c2020c06709b201440208045108a20ac06585f10c0e061e41f8b651709032e028804100ce011401684d9105621141d38247030e032c42388410be6074413f818d038608ea0e8c841107e0e3c5c24187848e29c43178c1f088e14a429085270cc207443124041848e019c2c5804112b208cc60f844705d204e431f855514e61982028c06709b20b1c02885f104ce01143e38c65140e00bc21384130c0a061c309861b009a346460f83650272008442081d5038620ac13fc81d15321e3413f859c83ab196c0ea427f8b7a20fa0c3c06709b20144133804518ca281c0178605103a104c21382c70f8e17c403e87a10b7609fc420830f0f1a16740e182e90c8a18fc24a81870cc10c3e54c882a84ff1bb41ac8b571c5e198a133c0670b16079c00981b1161e184421384f7082601f44ac87a1183e0626535855480fb09346738531092a0d7413f405180ce13640208045002a01440c4881d061e31943b2808f113600bc1bb85bb1792230403e8c1f05d2099c0068b9f142e20241cf882b0e0e20fc42085f3144d01f600f84c300f90dde2138b9b009a339c6c68531074a04e42e68020861f271c27d898683130c3c24986430c8a319437f804f809e00ba028c067008213640f38c650eca0144047889b005e109c3178627049a339c2f7807d9b1a0ef4536405198ca013c01784270d7e189a022c59103120914009404180ce162c0f3801303622c3c0208429183e01443148045049a1d0464f818280a310a460f85e50aaa188c67381390186308407c40458b1628cc1bb8574808318bc313824d0bc615546738c1f0272030c07c85310a6a0d8c1bc807d0082011427b805083630afc0d88c1a873b1a4c4ba8672845318fc31d81df0e21032e0ef830f073a338411480cb15110e762e98a8d073a030c6b68a8895331de45c2883e95132b4421f800c91832a24460800b005e29b61d28a168d7f1afc5464a078056013c30848ad8c7a312424b41d1915a076c0e88d8d00190dde1bb8394936b079c160813b08e2317c2c78014930f0b0409d8b6e92b703b41b4494d8582256a2ecc54b03b217642db489793b2225c2b9487b84a6330a040cce71881013e02780c90eca06cc006404f805200ac027405184d2032c0178051046203cc0404707900621944fb829d02ce094c38347cb8a9e333a118c23105dd144612985108f8f20dc431838903e91f0633a8673140e16f46c047ad84ce2d7a1c7c96f137d022e24e8ced092d019e326812b129a20f4415864d0256211c033883f131a211435587ad10121f0452a808b071e315c0068a13030a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14d630c8535023214aa2d1cd1316b50d762e785d10b7617c430385a50c0a184c30b85a30c0600bc08e811713fe1ccc4318805102a218c08b832906d20a6c394880106ba0afc436435d8652218c40a829b0e52200415e825311ce0a4c0c6890511aa056c1ae472984a61dfc39488a6900b14e443887ed104e25a440089c1116a0da415a872f0ece21b23f6c26105dd1cce30185d1151a17542e785a30c0e181401789ff022e049430a86170be216ec194873310ca14e41b4829b100a20a412d87ed12d222dc40147ed90520a6c4328329102e27ec40182bd057e1fb44778d8713aa34ac67388391766214a477c9e1197120163038605191d1cce30185d1151a17542e785a30c0e181401789ff022e049408e86170be216ec194833d06d20a6c4bb8991100a23bc3e287bf0e5a24243998695118e281c29c86e1085a127450c82bf1026285c4274a19914e1fbc3fb8a17890236b2503c29b10c2229c15f87fa91df16ec477880f05f232e433b86ab093e306442a48ef853618542f885bb11de281c15f881305f232e433b8d8f093e2752503c5f10b76281c2dd87ef05f232e433b86ab093e30643fc4a078a72281c73f82f91455281e57b8788900b0a6c410880511de209415f82c119d61fc43ed877f032e0262477c6a911dd25de30b811706d20a6c19e81250c2a17c42dd832912d20ad450389770d52363c3ff89d5032e34ac6738835109e218429c842f104a26b612d89ac940f045c092811d093e03e46d78c1900ee17324ffc117024a17c42dd8b571b5e30641798329108a2b644ff86a70ced27fe3df89090d2a211a4f7c8490d56214a4f0c7c50f7e251448486911b11276e32085b3082616da4ebc5b30b720fa41e749d180e603dc23140a988de0aec03a80a8936b096c57d4997933a20fa2b6c2eb0ada03ac010498d88d625d42318b6100d9260e1298cc091672354418413d916604f202bc42f180e113463f805d00ae30323cbc1e10f2d0cc62ff83310d2125f62528b9514c1150e2a18b2092eb34ac6a5470f8aea15cc0c0870e92d701dc4aec4d508c525361df802e926708340c249198c8a290a487c86510aa13a4425490d8c7e0a12480c33d05d118361588acf11a2183220ec013083923063388870917702f424d48ad8ba610a431348a5983e0cf41b2489b80be059c14e825313c2243c5c648878b2211bc55341dd8fbe1fd441581dd107d21f612d881a90e705840008c1d04ea037c5814597894a18cc496875d1992165c24148519a6a265a112c68f044a1a4a3e3c2bd12651ed631e8b431ce601d47408d2a8f3719ec2b983f1178d1e361f984608efb118423183f319b11dce5098284860b09e413a80df03f60c12187c30f08991d9e1528b2c880b25842fe84050b11175e2eb854b16d91d960b08b2f0ebd04de2c88900814f01cc09b80a68e4f079c5a082b50cd11c1e29d85a089c703dc271459b87d60fc4298450b907212cc4384487863a23ca1dac3b50bea166a031c655117631a201bc92d0eaa10bc6048671089a07ec06f83df0d9a1aec00c86e90f361d54217844d07be1d741c4837f0b96142c0318037006a1d7c2cb84868a171d5422683df16b2142c35846ff94f62932376c12301551b262358b8e8d7f072416746a7907a2114252883a833b20f424f8845094a20ec6c6819c8cf3119c13e86468ccf20fc40e8b0c8cb7211c326c0330c4b3574415461d95ae206a306ce39004109fe237843d04fd17761d083a31101026612987750efa22243638727194606a404c82788b9b338c428885b094220da2d0c2a104a630ea285cbb704ae172c283c5490ebd13e6091848a86f7190c322837a8917141c019850a836f06dc0104005806600121ecc23714e10a563bb8c6902c2176c496853b143e26e4585826f06021d7c3688b2f097d08b620784190a65040615a8ace815b01dc15d846f1a6602b207fc0ff005a08b458c862681ff1e845ea40cd885e214a040c3e70041014608080ff0529013e41c838910c900ce019804100a2013c27c80cd005a183404083d8819b013c27c8051019a122a280c5d50f6a18a21acc209041e0d92040c3cb0c1a013c27c88c91b92020424e8e79152101464218501009e13e41ac814100a10d664208359009e00bc2a0834302661dcc2f885a10b9a1b243fa45cd805e013c0998343006620ac127896b02560d9440487df05e621ec4a485bd8f62359a2d0c2f5054a25ac3fa45298b86171436840518c120144352450186b2013c27c8501163e00ba280c04f09f20d1c0648b89115a18f42618496893324f40174359809e13e4109404f80660104027898d023504ae09889da823739f4421408b8192022a027c11b02560d64280804f0c1a0f6634f83cb0c7618f410885b907b2001c0f1439b8172050c16942df8686392208dc50105be04ac1ac8e48809f0cfc09584990c7618f431f804f0c1a22944438b5707362a3a027c11b06b204ac280804e89330d6409586030d4d046e1ac811b025700cc24c852902551266019898d0a020d642948141105620f442288411036096c5fa8809093216843fa82a51c52194c19487b70d4a22d42f88314893320fc24c864e8b43093c158890d09ca068a294c50106b20cfc35186a50c7a182401780c9115a022c1e0849c85eb0a8440441c58d621ae436686f7038a0bd405c82d28a4f) (ReplayFast.packedGroup 6 0x2146327892f17e5202e150825302191f9e09d87c68f7b11ac33047bb8aea1c3c0c0817905111e6e284800c8f1f11bc648474d914e18d44e0473388d624ea392c54d00191bb604c877e8d8b11ac35fcc1b002a02b233fc15b136115fe31a857f052d09ce0b08273176d017625e805d134118e65a88db8820713bc08185148c2713bc63740378eaa00dc60342738c6618dc13941098212043c6fb460f826614c22f3c25b0d721ad436e832b0d7d168e236846318c201a221ec06f0c8d026615180988183181c060443b88722142144c06f051110060058400876b15041da41d5818a0752067ca011a2101be21d80ce801b01bc00640bf817e0032062c0c5001901a6034800c819f10f4006404380860032018c0310019002600480ce811f00240474007800e033a049c00701250aee68883fc81df03bc072879680930124047428989aa263213fc64915e21a84307845684cb1eec556800c822b339c2d140ad858204ec4c386ed138d02a603a82bb08de005405689f30152045413f8093070e09941c98bcb12f60a2213fc0a9057611bc4f9811504fe024a2c0c4b70ce110161298539053a2c9a0d3c1970e161cac3c087cf034e04346c1840511c5137e0cb829d170d137633f84dd16710b0e19f8362845f1644020846b0cd2010416182b9045d13164c2885c845f08bc36444418b220afc60d824f110e00b45204269857210e4134846f00ea317431f8ddd15aa0a22117ca4d098208ba063c439018e12746f487bc818f1104004802b018d08d611a81a08803163c2004105865e0412046c857011a20ca225c6091a0510062a788ca811b1f9c4268b1510210186030893710550186399808d0b22100426280610895135e5ae8b788897111423d406180c202342c8807f802a0b044c38471138e048c4824061898a0234399872500c20b042258a650cf6264424f8afa80c31c94262873300c2264461e8a65093e33c2030c401011a164439984c50e4a14e4030844500fe1604362875f09ae1e0424f84a115da34f226bc73317ae0e2439244c5811a164420084de8897179c31089151541018604685910802112c16084c50e660184404444b811a164463185810c9229dc309802f0c121a84222893d089622f4208878f0e9a103439984730cca252c14d834b1b362644392867f0b76127c26b4613811a16446318649088a1ccc2c084011a820d0c5f486130c36180c351874d11c219ec08c8991093e1c941b38bd705821b1431c88ee8e9b16042008537103a2bb42e88603162e16c2399c581126e189226fc2b5098b0c74399867c8897007c00d84df08950f4e5c8841a86df28444204061926e023412983d306de263c03085910989136e5ba8838898b094c58087f486df160404685910802136461e8a65098a127c2dd85d10c420ca4551829b0582136a030c725011a1644395877700c229942dd80db8efe1fd2030c725011a1cac4a4875504a61644200869d047e2bb4552882b107a127c179881b0fea2d640308ae7089a2bd414e836f01b50f4e12985810802192449b8c630c4a0f4c395869d047e17443018973154a1a846a0848b08220c7c69043d38b0224dc312808d0b22318c53b864904a61c941e98329068600bc30488bd127a10342088c0f0f1e2cac14e882b0e9a1fda3c7c5d11a410f4e2c089370c4a02342c8864908021a8c35083d30832122c30d811906ce0b040ee4725880220fa2c0c581008118e63a6889b101a18e4392474d8ffa1fe429d872589421c92362c84b0fee202c3f0889b105911ee0ee880887c700ac014861086af1fc412a87ee811b0d5c4ab808d13110f4e6ab847a811b0234127840106ae17442f48995113e291c046895701ea03c40758b570b760f8c1e9863f1bf10f8e24f83e3103a189441f86d711561c9455988b287c709444c8823105d60bbc1a8833d03ca19a4003809307c518e65aa880e8bdb00bc245860b11850e0e1a18364811b0d5c2e884010706198c2f48a47132a0b0404644db80fe20743af87cf09ae2d74487869489af1b5c455855f1566135c40888cf1015135e26b87fd0fae14ec4d144d782ce244c3f088cf0fcd0f4e33083570bd2291c20085d1132a25e2066c0cd10710e0e1e9862f06ae17a444f84010ba226544ab80f101d62d5c2dd86490706184411c836487a70d5c2f4889f080217444ca895701e203ac5ab85e70b7610ac1c1c64915b21924612863f10820d941948ddf05de070c2f986950f1e01f21abc3570cf619f451b83d30bda135c26784db07da238431385f10c4a192456c82f3093e1004532824f108e0e0c40787fb10420a740cb832f13ba2b5a1c1c9910a7218e436f875f0d8a1c743e7869516ea2f5c1c188090fea206c14e8b4516b2036a1f1c3e308e50d5e33d867d01ee19841ab8021040e18c4291832486af198c1ab85ec8803162c2f084010e9a18ec33183570cf91d362f0858b0f3510062f0858b0c6210042f0858b0c6218ec330867b0a4617b4192440192722f1a1eac6491949073620081cd0e2e1d3401384f307a917be1fa820d151a15542f749cf848e0d041b34977872215e22b6c3f516ae15b24adc5f113e1241609d8d4691df0e243ee48b7824a122a402c58f139d1cce18e89570bd218844ad8aaa80d701ac006445789fa115a394c4190915175e2a585cf16210fc645f83f10bad)) (q (ReplayFast.packedGroup 6 0x1e2c12a86d10eca2aec29d875f08fa2cbc0e5859e8ecb24b417c87150cee12b425786d10dce1b5438b86cd0952030442c8735129209542ca82a111be09dc0b08987165e2eb43ec47158182252442c8a250ff2093c2ab873505f209542dd8def0b92171c301862d0e420a842da88df0a86070c0b0848181620b4a066c033018224b417c8255197219d45dc83e115a612bc36889490542292461a876481830304496848101aa0be433b8def0b760332060c0d50e2a12040658a3d0c9203044a48cb3128e1bbc46f87a90ab212943fb40cd8e6a0332416c48101aa1cd44968cb90b7603346f747d997a61d7a3ebc1f91a9e29b23e6c7cd0d3d033632480cb0fad030617c80c101aa1d5438a80cd0cd6032c2e6892d0cee16ec6f786490e6a1f5e4b986030f9b1a84194812515ba122c0e184110b6903364298839019a12a4027844c8e2b00cc240470388c22ddc74144818182211a06ac0c1144e035210dc3930649035641d80c1108e032c3e6894905f20304423892d0cee16ec06a858b14de15d414d8ba681ab086c49682f90cee030406a894904aa14dc2a6854f0a9600c424086ef0a861d7c32d85170fea21044d488f8890311bc10fc65b0ebd086e060884703db192448b40d592520306060882d08d61cd44a482f904aa306c36286ef11be09dc0ad8053171e07b43d481631096150c527832f01aa2b720b1c46b0b1624ec31d863d12ba233206ac94908d6306c36286ef04ee00d406a815d02b624b40b186b9095a1c5433b85bb0b862e6410d821f05261cb43e8869509021d7c29b8b11107d07b64a482f904aa1bbc13b88df0e6a24b43eb87f7149e0cbc02a854315ba07b40a180b10d6212b438186770b8e05b2377c26d0fb21bba2acc15b02ce29cc3fc40c1907a20b435580c102b629cc66b40c1818224b417c86ab0cea127c65c85bb120620b44a4825504f6014c41d8bf90726162c192824f19ad030649682f90d5619d465c83e1150e1cd412a8def0b2a030461b8397865e2c72060c92d0d5632e46f7859505f219d41f08a87120620b45dc80c10daa1aec38b86e9072e056c0b38a730fed0e5e222873512920be412a8a2304f60a7c4c340c1925a1aac65c8def05f219d424f85bb105a252412a82c7087205542ac827b00a6119c026839716ee03046f9801d003e22745618b5b0832320c0f1804a8ab324b43558cb905f219d424f882d08722ee42ca83e1150e240c39a825502c2156436a86bb0e2e1be410e80af092e139c1978b0715ba00fc4c649ef853e280a4c6cb9910f7008c05c482d80821a144a4892d13fa21ec416884b13de28244c687e09413162c0f349ef8cd617344f7487b93fa252412a887b1062162c082882f03ce1f74312829f0f4a237c419815b0bad21ee49682f9085e30243558af50a6e0be421784a904aa282442a894910f61f941608187002a1fec5d5829d14cd282649682f90cee16ec3aa858b141215ca4fec2550a7218943af49ef93de27f2539cc1b0b220afc127846f17fd29c61508a2294db15645cb4a6b86da2d3a20ec4af0cad09a62c882690839291e556800c94872a441774a41888e00ba517c4450081289e019884694430a9440149819b92381459b849a84e309c44c04a07925a2fca45dc54b140e2faa44ecb5b0916125226ec89d1816137244ec89d0cf503de6e480f701e622ec1e68e229433130406484fb1331285e00585531361284610580f30041281e0b9817d0042394c6e94a01909a12a441949ff926200b45b849fb9a22191a4f0c205064927761c882ba938f10143c049298b1624a24e1c1331149047608e8006936316cc2db8413079d265e0068286932b11ac4a5498d85f221ea457c8af0462125c24d8411005d22be06488ae85ff0bfc5c08bba91d30abc00788e8930f019400089c28e4b153c3924525894a1492331c457156a00ba295c0f305d9126610182ec86a712bc36840cb8c92126449d80ca84ff0084695852b07d61182065c27f093228841a98af10472182430c80cb005d0d4e13f860b08ad09fe331864909321994467881b107e0afc030835304fe2024402c7f5108a37bc4fd435386820d0c01784570932109c1a98d168cc719244a584998932206c2358471006620ec41587df0cc6202414f8bb3131d198e24c84710fbe11ac41580331076198c19486850cb619244c7887d103612a457d883f100a1fd400782a3032e2cac4d6872b0e5e15143aa86c300ae06a40f981aa8933198c3248345068e12623ecc29d05461f6202bc4a900ad1a063f0805f1059198e13f868508d6196c2388649006620ec41587df131e12a44c3858b0cc60a6c340881b1766332c40446818d0226324c7c0611089263622b8af0930f37bc4cb498588d619a24bdc4a9006d24f60268a4c92272c4c2c880a8921f094c0b381a70ebe10b4202429185221d7a482c4af150923be30585930c511a26129816704ea1c8c38e88b51112270434488a68d7f11c435f48cf9472115c34f48cb81922212461c041045e1102459c6290f421842455c2c114dd141e12e8506913f0fb421541c7838e26aa056c4710159226e12680208f47115c35246cb84b60a9468246b389d22c222fec63d0f450e0e09983828763341c6cb8456871325842fe8c0480230e243198c6d0d66059c0b4816116661b2c36683e107b6114c1d8805f0021) (ReplayFast.packedGroup 6 0x2e401d810913dd07c613681a51c69062e10f850f129224b417c86a90cea04bc1508a790293095402a892d05f219d465c83e10fae1d7c0fc850f129209dc2248065097d04be02a892d0d5232e40fc82f90cea0f8439a894904aa289419782ab1b5a09dc53c8c3703e211240a4406580aa24b465c81f905f219d41f0812f06a5015605880c100aa0be44a48a2300ca210a0a4c47f097d019613686a91b3901564a4825505f209ec5118735125a32e433a83e101c201542ab806502921aec61b86f90dd2062c156875f0b320b3c1698107006a0c9c05c418b925a0be433a8cb907c2252412a827b00aa155c0708149186e019405880c10e6a062c43741f1925a32e439a825503171d7c197859915b905264a482f914460a8449680c104aa1cd458e80b1065e21ba032c94904aa0be413d892d0cea038465c8a230e6a112401c814903e22c74169810708fe02e437b86e700c9052601c844901c20f8435d86e900c901564a4825505f209ec496867501c2288c02a844900720524032c29f00c9052649682f90cea32e41f080b10e6a095437286e90de61aec5dc81f1163a2194169833308fe02e202ac94904aa0be413d892d0cea038465c83e1144603043af8149055a01544308bd30315052612a892d197237bc2ca894905f209ec51180c104da05247198860864f30240324149925a0be433a80e119720f8439a825517722edc35d86d50df21ba438b8987043a12a40a441cb8a962faa0a4c92d17e60be433a8cb90e6a095422480590ebe02e40838add1b5a21ec0a4412f925a0be433a84af19720f8439a8255039604ba0b4cb9915b904be3eb875e81630fbc097892d05f205a42dd8677093e02c4335825504da0b1c1d684570c160d0412383d30c5e0c9c14d83f2864f0d846b7832687e718cc21685bb12921ddc13b805308ce0df42b58ab6875b0fbc097842d125a0be40b485bb0cee127c058803301821cd44a4825504260d643528329068636b423f83ad109d0d66109835887df193409743598c1233e460c412f84aa05a43af892d05f216ec33b8033025e150429c8a010b9e20c4254884a825f09540b4821f0ebe0b1c058892d05f216ec33b812f093e2524565835904261a941a183ac86b32b2c335826d08ae0d041e982470c5e0fbc1b283591ade008461084670ad62b821f7c6d30272155440e43d388ae0d041f786230a3a14841ac802118422b2c23143ad805e109c15089d504ee1554029846716ee0fcc1e9421f8182210a097c49f0c061824305861508ae00bc298812f0aaa1a720b4c0c110860eb4304860b005e0d0c234821f02d10bfe305845705fd11a61d6816901621824305802f0266115c12180fb0d0a252449682f904aa0a845d3865b085a17c42ca82a104ee014c01c84690cb618cc23687df1ace1edc45a858314b627a42ee44698a66118c30c849f0aea37bc33b43ad82d202c434280c112920be412a826d035e18f442182f50f4a09dc32d805306e2115c6cb851b0a3a118a1b8c6a51a0624fc213824d06aa34ac298421f84aa1e920d7c6a114ba1a7a0b4c03301821cd44a4892d05f209540d7821f1bde213442f83710cee237c25684af02d21b440e5869c843f02c4019868501821d7439a894905f20954301871507660eb43508e490f46087c31e84e709fa365c123829b16e2146c28e88ef04ee118415e865b0d021d7c2418539095220c21d6c32906822b7422b81c318961a7a10fc6031c921e8c36989ce835f03044a482f904da087c0ad8a23035e0dc21c1c54b11290dc61508866843f02c410f8343068200bc22b893f084e182412683550a6214cc69583710aca15e21b8ce2d1bfa0dcc20d421f816219ac10f82130d4a0bfe304802f05fe0dc4121857486e304cc2cd80330c3618641c185310a66116c27142ff8af2090e31d86a2843f02c4342894905f2095427e84570c16365c123851b0a3a14841b3829b04ee014c121857908d214dc10f424380661cd417c825516e21c5442040b1818202c408dc66b023506be2a586030b661d040a2c58d18b503f62088b710af103362c6824f043615ea058c0330182252449682f90cd6095465c8675093e173456980b110922a1c06685290dce0a8413b87a500a61114216803908c6019404a8476819b24b401980b110922a1c06082f90cea2b4c0668a3d0cd6173442680fd0542152c49682f90cea32e41f085bb0e6a252412a88df04ee090c0fc803907260e4436689b10de606ba07ec0cd006624b417c86750162212454380c115a632e41f0894904aa1d7c15082ff186d02c601980c1125a0be433a8ad3019a28f433585cd05420be44968675095e111465c83e10e6a252412a88df04ee07e436a86d10e2e1b9c0e5875f0a6e1f5c0a2824306fa19443db874506e2261c10e800f01fa02c21b8c7351646166424041cb88fe2cbc0a18bee81fb0dc41d640cd8066155c49680c1019a213c42486af197237bc30182f90cea03f424f85bb0e6a095438a81cb06522b740e185b30c761f320e5c0330d421a9431e841116e20a846af40cd8aae24b417c80cd03961abc25286770b7637bc3018765145a1a823b2c25505f21cd4301871500660ca46818add07920efc0e187cd0c7626c238ac5b50b62070c31d89eb059d072e060894905f221640e5816914e1072e49682f90e2a19dc25684af0066))) (q (q (ReplayFast.packedGroup 6 0x1fc6b1846b0d9224f439340c181ce18f4630897506ee010a03fc0b100ab01042358a4d07a618ec03f85cf0dfe31841c985d700aa1eec3a0810880ff0104235807f030e16444c282b90f2901fe03f8041149a0f4c31e846b0c761e545bb896b1bc22a4c56040b1816203042f280b10c762e9406080b10c762fac102801f14f60c92060c0c101620104324863d0c7634d40b9815914f6358c1c9802119b2030c05e84630cba03fc1a48a8282e702c406080411a6a18f40b98d6307261df4010865d018605d44cf889c82eb19246ef8a8282e702c4060816f008234d4324863d0c762fe423086590cba11bc2bb81e916822abc24d89c9005e0fa4092811914220d8a0b7c0411a6a18f40b781730936358c1f48bcc82e7010469a863d0c761df432c865d09ca05cc0da8bf9112e010c44e8415092905ce31f83930ae2313a0b7c0410c762fac0bc815914f6358c1c88e530e1d056631e863b190a15ca060c0b1008218fc31e863b0b9e072c0608d3502aa304444e83c50042056403b817905f2394c27c8dd282b30104058863d0b9e18ec0608d35182222741e28155039605cc0108649030639a460180c3116e06ca060c0b10b9e072c324863f02fa06040ff8177041622445218e6881630104324863f0c7a18ec18a82670c0a0e9c060801f0baa10ac058889d1c3e16dc6f1881b0ef608040fe8159002a025c1c3828b17b610fc00641598b2218c2058c31504ce2a4c31f85ad01620c5413385ad16ee0f3430280c1003e10ac2ea86070082192431e881b02de119423f80410c7e18ec006817502b2068415c826882df192431f86590cba18c41258205040e0a1404b40c1862a099c54985f100c2010432488470c7e34d46f083c516ee16b40b78021036a35d4060880884cf0c54020863d0c76099c2348d350902227424a85b107de10ea240c63b062a11a46b880410c92099c40d8b77036a11fe220809688d318ec2ea87690b661c847064267808218fc31e863b04ce06fc3d38d710186126c45780f302dd0c5603080410c9218f4420883f108a2d8c23484e7167e1e04224831488d31924020884706de065c3fa84498b22306c46182bf049e2c4c443801312fd11062208c1b057e093c303888687df2afc0058c2c82e718fc31e88bb02fa05cc27c8491004201b471141158c7615cc1c98391021215d423586490c7e18f41f181151a5625d42318d7501da0fba08ac6490c7e082c10282e9067622ca084c63d0c7626c42d983d3152604241bb811487e7162c2aa870e87df08b4286852e87a7130402043ad860e24021cdcc5507ce285a1acc96f0abd0d4e08f872885ab16e420889d6859f05444d7854d03090b0e01982b3060e0984493833f05862a0c0988009000e26bc14342c3860e0b0a113c00b1a4d00ee16782d501ae00ea0dcc33b14ae089c1af417f8d5a2474491409f82fe0ac4127858d09ca07040dc83531ad62cc4009809f0ed50d4e158858d02fe093c0e084e5063623342a68d5b135e004a199c54b0b9e2f0c313842716e216c2193c6ab094a298433a8483090a07ec1eb80d7186d0be66e48e531c450b4e0f081d9018a02ec1e180208183206c44187cf01822112156c58d06490a862c685e1187228c451b428989a62e8a13dc8cf14721824331421f8002246a10ec6970ada0d620fcc30d0c7e30f42b6867c82d302fc010414982d205220f8c31d0bbe25a20c5c49f07ea274c4f8417b8852273c1a18457005e14c41fa8e0282db16344ac4169997e05c4037414980ea32fc0bd8d48825f13c441d41099c7613ec24b40cd80020aac48d40b985663a12058c33d15910196158893480ab15cc2ba839302e605f41448020807f15542f28e62800302c442380c11086252449682f90d5219d400082a114f1000649686a919720be433a83e100aa07e439a82550d761be40668cd7034a1f5c3af8065007e00040a182cf05a60ccc05c403f80aa24b465c81f905f219d41f086d50e2e1b4438286bb0df21cd412a816d1372087401f80b90046041c0b440cd80aa24b43548cb905f219d41f081f90d9a033439a825504da143c09d812f0fae05243af8adb0f8e0ca456e8dad028611fc59984be819b0304335818b1b1e042466b81a5019a019449682f9018219ac6c786750b9a111466b81a519720f8402a81f90e6a252412a87e110920ab402d8bad134a1aec36881f10f5e1be438289b906a503360c580c10cd6363c0848cd7125a0be433a8cb90b7601540ad875508f2001410f85570af60df419380cd018219ac6c78cd7034a24b465c82f90cea0f8402a81f90e6a252412a882f0fba09ec54382ad175a269429486bb0f5e1c1437c8353921205b453e839a843f11e4084892d05f20304335818b1b1e19d465c80550eaa37bc2ca821f1b02156c13d8327896622e43f1427b92920be43ee82ad175a07c210fc92d018219ac0c58d8f197237bc2ca84790212335c0d282f90cea0f8402a81f90e6a252412a8445054209dc53c86bb0daa1f5c37487170ebe261c01c81f1925a32e417c867507c201540fc873512920954156805b0d761b5425f8c370df21c5c4d28161043a1ebc05c890914f9042649680c10cd6062c6c78cb905f219d41f08055016209543f48ad310b211e454381f10fae1d7c02a892d19720be433a83e103f21aec37c80c10e6a09b41638a4f007e) (ReplayFast.packedGroup 6 0x4944cc8dd30872117c056c005013300ac4ec82450a9a022a041c5c50b861b3203fcadb167a1ffa02bc1791761015619f81f8806f01fc02a809500c22114324884700ae20f4355804d0d4e20ec01b89130106202201bc0371055020e03f8055012a18f428b8b131836162c3fa8405107d01fe02a82c100c22114324884700ae20f4355804d0d4e20ec56c863d0c761f3c558869313ca1a3c40d8329108217c403f82f3183e0c2c33a85d315821efc1d9872107ca0f9c380862709061964230862480ff18fc31d871103b208a41758363150604c4560894d0041015603088450c92211c02b883d0d56013456c807f10120ad402a87cf15621a4c40d8329060e0b744fa4055925a020c03f8809056a01844228649108e015c41e86ab009a1a9c56c863f0c7611cc08083f3199219d42dd8def05e6110414287f51426285402a408380fe202415a8061108a19244238057107a1aac02686a715b218fc31d8c1b0cd21fd42c5819700aa0dbc2f88cc90cea16ec17987730b6501fe3248847009a20ec02b883d00c22114082881b0fbe0a7c129826d0d561a9c56c863d0c7601fc4f2868f108217c44f181bf0106306c0c187f50bae003c570883f0a22059c26f882b12e21c2a041c649108e013441d8057107a0184422810510361aac56c86a70fbe01fc34785f10d260ca431f863b13ca210438881c3037e278c53f822512c21b7414f825304da196423984410446060c3fa823d0bae065c00781ab15c220fc385875f02ce052c597407f853e094c35587d10f9e1f54396892d0ee22fec292867515d20cd4540819b13bd015e030804d00ae020c422880904a601fc254883a80ff02640d28015015a01fc04187df032e069402686250c92211c02f81dd0552113c0ad87530bae30fa04cc07f1056013441d80571012015c03f88450fea0afc02284010b1e079c00987df037a017c0ad8c071222260a02bc0bd0c9201fc04c8015015a020c026862510761f7c42287f509520a8c007819700ae2d8c069815b03521c2c3bb8755089a2d4c1be80c080af12a4026807f0c4a192442380570ec21f442428695015e0ca41978885103502f604c8083108a1924423804d025e005405682b50c7e20ec3ef87f509e60a8c0078197017a1a2c34381090ea61c24603867f0351042646c88890e99034e026807f0c4a175c52a883f10fa2bea05ec1970fbe003c151804d10760ad403f8649108e02f42f885ff16c6034c3e2870d01ff06a40d580d583e6238a069c04d107612a4312863f0c7619c433a85bb05e616c43e98dfd01832f0c41f40bd895201fc32488470c7e015c3e287d10cea1a4444182f30652206c6fc807b1109015e0cb800f05461d5c3868783035206ac52d81f300ad026660d865908e2004c15a824f026e07040a68b3103460f641dc4083905601fe04188090c9201fc2358c1b00c2211405e87f50b16261414d884704a6229c395872f01aa22d440d8099184d02f6324884708d6306c197881b013202f43c48c26817b1b1c2358c1b06521b1403f858b130a0a6c31d87df0fea003c0cb81a90356056c11e81631842233204cc08300fe162c02683330b9e175c3a08114810701fc235863d0c7625ac1f9407f8106026431f82b500fe0a14509815b017a065c23587b50c7a25ac030863b107e21143ef8539001e0a8c0d4841f0e161c241be877711b217f463485850bde2854420407f88d618f44b5804d0c92234418c828904fe01fc099835b0732143205ec0830fea02662c882b91309020e36280831a5607ac235883f10121f7c14f853900c22114324884718361fd40cb8167121e0264344866d0efd020e235863d08c20df441f88090d8a306c3ef87f5032e059c04c88fc80ff18f4695878d004101560cb868f0fa21cb43c1858514b6162431a87df0546277c5fd857f066a020c2ee404d809a015403f8649108e3744020804d01a62112026c061108a01fc324804d07a602c66e88846809b010431e80bd08c2118c6b180b1009a19a415a82c1168102c6020863d017a11842318c29058e358c1be80b100c201fc32488470b761df460d820d14aa2d040fa86c50d5635f407f855910a902f605880610082192431e846b0cb219740608bf9017a27244cc849b155e122c08c81250e4218441b1862701e6226205ec04100c202c423586590c9203045fc846f0cba294405e8b41021205640648307037200bc1b4824d00420ef421283f682b3010403080b108d6196432480c117f218f46778dcd0e420f8c3134109808211bc03080b108d619640608bf91682197431f8109003e1a32084c5bb008211bc03f8061016211ac32c864901822fe45a0865d14a202f4224884700420fa421d893502b6211407fc81d107e0d646bc40c18c7a2ddc44e8de1092a10343948a9d0c4e082421040b18082192431e863b0162162c58980c10cba03fc2338d630726294405e8555119a278401040bd81d2030c05e8a8306d208ac1a440ff81821974058858b00822c4c31d845d0ae627642bb85e30aaa05bc5088cd901da07a44e488b706c503062c58041162618f423084630cd2358c15a8b40816301043648a4d08d61bfc6b180c101ce155203fc0410c7e18f431d80b107a61b24526846b00fe358c61480ff0efa083c106820305d2293411782350f32381419d8c6481ff01040588a4d07a6)) (q (ReplayFast.packedGroup 6 0x1f143e88a1b0a2619c433a86cf1ae5061e1a38345005e18242e88189117a10440c385b48313174431d85b3030f0b5c33e4179884e10a41dc88d112d2045c09c8951036d05463f48825106a213c409829f176504961a08343005e0d345ab8e028233093445241038f721dc43d789090205041e3aa86331b4e11342278a6b070a151402c40d7849e3a1a05bc58d049e062462d4045896e170c6644031808a02dc01880cb088a00dc48b80411aba332c40487f510822d8c2a08924816f00dc0228ccb008a162c02285cf088a152c2b985751bfa02dc5b54045808a20fc2228041107612a46ae82b50a722bec445830710f9011601886bf0089034e01b8af2808b01142228041107610bc23d40458232011401840b7806e245a046c19f034208d411b8ad0806300c40468445006e02dc663858b12f102de0188033107602dc06b80d31035035e6f7842f0ccd034e0188137011902de018808d050600cc222803712e6180c35081250bda02dc54680d701a604dc55f40d78c86154c2a8893300d62fda05bc973082200dc30186a10b6216d41cc855303fa04dc68f408d811a00c4019883b085e20f4259883f10122b8412986df0ea628d2046c08d0062162c455408d90121f7c0188033107610bc41e84b3011a1bbc5d9881b07aa094c4d1854119b5023601881ed107e00c4019883b0fbe20f4259842f0a72094c4d14031888a05e404687d50ee21f443ab87cf085e069c41e84b3089a162c2598847125a3324274842f0eba120c1eb86ab0cea07ec24280d70b76155c1be86cd064e28cc2b986f30b2e05442a686e100620b3405b8c6f12f5023641e884709d210bc23c81a70d5611142598037020e11341be8bc31996061c16089e50119041e42384e9085e1aac25987530eae1c043e28cc90cea07ec24280d709060f5c349868f044a041c2018892834f28bc41d883d108e13a421786ab0966069c3e887cf0eae24b43ae8cc91bfe19d4241848507ae165406b81fb146a30da0d3c83d108e13a421786ab09661a4c3478ab1065217c440d81a70ea61d5c38087c5090612146648dff0cea0ecc05785bb05e627e20d3c83d0966211c35584e90d1e069c2ca8a7f044a10bc51a8c7f1932113443f837f0e961d8c1dd848312fa1bec2e587c903f619d20d3ca351b21068e02f897a830f00dc47b4179808220ea0bbc0c505d505d629c89c71381058e01b8b04828300a41a381d08237098c63c4067823605043428066828305bc423411b819e210401b84e702820ad451f8ccb0fea046c0b188468237046c2738685107e17cc3d98baf15b105060ba8141107e202401b84e715b22f4440d80cf0cd6251c40241759012046c01b84e702822b645e8881b105a1e0439582551966033c42081ed0fea1bbc2a08197114e0ca44de86a4828300dc4a38033108e139c08d80cf108210e43fa8177103617cc0cb8141107e2024129829d13be0ca401b87cb02ea10f468883910b162c6a0bac64302e905062a08b3f1781033e2738973019e211a033c06715b1033e067881b0d0a2b6401b811b09ce05044768947012d033e3428ad9006e139c067804080b3016444741778236025a0bac54d1522395a0b9c6d90105033e002843918061eb454985d503b239e406785b514861c84615411b8162046c0b7c03709ce058e351844b0d3d04ae1a1812a82b30acc14641578556059c3ad41538c82118a0a6c1a302a6181c2d9414b84521e8a09bc0cb006e249c5e8835307a904c629c816704a60a7413a8a2b0d1225242e481a6825f18b42138429138600ba091c01f049a076450b8dca823300dc51f4115806e251a084c54d0a9e19042aa856700da02fc2338b5705d504061bd8d1081ef09845f140d5805a00a424540d388861422063cdab1081030615188a6817b02f41dd40b5856e02d205ec74b10fd02b601b87328147085c06a40998c8215f4037404d80e603e2015c17100c90016015800b000a28640648033067a232c02680a31332374c24f84cb09920c246df820303fa026409880c706c20a6c056865f064902b66c388451bfe1f144a286531085026619e80c9014626642648dbf0132374a051c04d067a232c015800b019210e408c80ad16b626041e0846708c202f460f8dbf003607f464880a306bd02b608c833d019234d42648dbf013307f4452408b8b7e0c12026c33d0056032421c83cd16b62b0c69a81d91b7d00ae064802b1ba6344419e8bbc805700ac6888439024a048c24680d316b500ae68880c9005610e4045812505e207540ab8099009a191a04cc4391a2200ac045812501920bc40ea81570c8e00cc3254005819200ac21c8099015a001468880c1177a0bc431d8d351ba62d6c09180d307a207541f4814f17d5034e06482eb177a0f140d980f70041001600285cf112205540ec8d34800b0e442a680990192001405e8dd2800b00144ec40bd801600a421c8d3503ca2d6c5ec83c1183d02660648029087201343e580991a6a374c5ad8125017a119c06083c1079a00840f280f317b103063e582bb03a902f621c83910576358a04cc04d019210e404c83911a220aec6da8bbc813310e402687cb019202645de864304c227642c780790af2083c24c4099887204942c58098815b03240928dd3087202f405680c9024a374c090843914f636d41c885cf1a220ddc71140bd8192) (ReplayFast.packedGroup 6 0x6ac05181a881231aac1b7408f907a01ce01b898f006201cc41582bf171501ce01b804b00921ef423580cb000a01cc21687f516c605d45bf40738096032c4238253000a01cc40e86d7010322d46134073806e1ccc024404b809620244c78031006e2654415404b809601844228809026e02c2025c809006e251c0308845000a098409b8a55060e0ad44a58ccb108e056c6fc881d1bde284c41f855f0eea1cec194836305da044c025406d829e149a025c0a1027901264c78031105500160308845006220ac26e804900da001403781b30872296407480af023e20ec216804b108a25cc5468c55108e033c2f883b309121d743e78dd10d1d0126036800500de06cc21c8a5901d2001c0898091023e31d2002c04b006e1eb402481d1009201b401b8aad0aa20b9c04085b706ea00146178b3a800b012401b8aad05ce154404085b706ea0f0c3d6800504c201cc10384dd09c101ce0248037155a0b9c2a880810b6e0dd4130846b00e61192040ca8d0096012405d8a92809300dc025806d017e2ab413080490b4a0bb45ab8081071a36fa040c46708c203cc3c74049806e01b402580bf155a1eb4024808f0102119423384dd08d60312040c38d01020082062c037000a2ab4025845b09c20f0c069408f806e01b402580bf00922ab4130807382c63242002c0051121012601b806d009602fc2a887ad011e03cc07a807301da0bb40aa804903be16b4078845d018a03e401780370a6a1ef207cc419081e14b2078c03700da012c05f8aad01a7040420b83a6811f00dc036804b017e023c1ba85ad185e119a047c04b0c0600dc036804b017e1544047846f009211ac3d685b7000a2ab416d8e410a0a034c07c812d1525034e22d80f10202049c20b802e811f00dc3d6806d009602fc2a885b7000a006c2318d2b01e2023c062c6030a0a049c549408f81a6023a05fcd1113ce27ea040c6431a220dd470f404b8096020417382db1a220984321803700da2b4400281df03b201bc1ea80bf0a0a031423780490246014c22e8c9101da049c01783c90b6204041cf85cf128e202441f87f515c2236a091c0370102190c0368ad100de012c0ec80051a220b6c13080bf018a11bc02483d50a0a0b9c0ef812308ce04c42d883c3079200843ac802e826301b4568806f006e0204321804b03b2001468882db04c202fc062846f0b76173c4a38809107e1f7c3fa819702ce1bb2091c06d15a201bc02581d9006e001404086431a220b6c13080bf018a0f542828aff108a033c42382e703be0e3422d837506e621dc01080f9025a00bc20d86230c3e0674111883c818b2bfc01b8123071a21dc062802108c603c4330862106c9048e23087c307ea0f9c2d840c5806e0e3443b80211842188433040bf806e11ac69587bd160a11842318c9110ee1884610408180c200dc0368ad101020bac179806f07fa0f54423884500da00dc4428947101220fc09887f48103012c01b806d15a210f42d78aad000a077c0ec80bf018a008401781231a560fb40404123806e01b4568843d00de2ab4021804b03b202fc01081df018a00bc2d7800502a6119c23583eb01030e9420d86db0a0900160ef81d9000a300c69a802f082227246c582e712cd012e0368ad1006e012c0408aad00860bc2040c081009601b4568806f0c86098468885b906ea11842378c91168214aa040c06d185e048c040411d983e2592025c04b023a048e1fa83e70b690476036804b185e020660f8a8d12c9012e0368ad100de00dc23389dd009501b601b806d05c604745568a9100de0ff405f804305ca0b647138df90c0a251c546804b024616d40408466823b00dc03682e3155a0b943d685530872047400e89b106ba00dc3d6833f08722bfc423884500da04741718e2701d603bc41d842d0aa62ab417280af11920b541d9840b041a2b64244875d0f9e37444f1406d806e01b43d681e10416276c713420b80da1e5c1858a8c812307845ab839a80db082c41d8329006e2bfc713833f108a211c048806d05e6307c1a583bf0cca11ac282883d041e1aac252895a8123389c01b8aad0aa20f2417086050b7101b619f820b067a389c03780371a2227ec17781d90b4e16bc2d5806d1c46058c048406d80da0084107840d042234ac2824211806e0fdc22e8dbb0a09083e2128d7a841b11ac296420b806e10e43d684391c4e31641e584c91a6a127460f81d91aa20bbc3218210841300c44c7420788c21e3c23342058aa632aa0e7c5190b0100ee0e7803a840715344bb41ff8d4222fc45041878c06174433e81870d4229a418b863b117e2b020fec2590d710156186833f00aa1a8c35087290eda185c53241f98b621c8431541f58b6225940b488a283db0cd463b401783f61ce43c98303002e037c5a485ca83d70c1c130828b050e0ac40c241e9896e170c50e41e78d6a0caa0eec31d154907562048638823f29640d9811f01d2001a0a0c11f028107460628a9283972a5467f416d849e05b20b4c1df03b20b4c01783bf17c205a20a4c427085200bc46882130682091c73340b5849e0ac41b0407580ea05243228d49063202d20e0c13b08da0a244f988d112d200520bdc17b11a106f629c83890c7106e6650825d052506de06f8bec836b151435c41a7909600cc4324155800a05546888a9105e227240ef802e83430e042ae41898ede)))) (q (q (q (ReplayFast.packedGroup 6 0x1b620c4c58d049e04cc4ac88a4830f09341238d2b0042115c09c852e828b035c2c6824f028a004c4598237037506162c6824f043615ca0bbc58d02dd05d62c68631116618a411c823305da0ba406186431272033a0b7c54f1475049e2a683910ae5048e093812282d313a40c44123824600820b1c7ed046201b20aac67d0cf6048c48a4153965e1b420a8c5410bea23fa0a7c25710e5052e35781e8806f081401b401b80361762003c479000d002623c8008827b126c41d4137892e20ea098ca91107504b6264883a8253133441d412789a220ea092c48f1075030e061883a8193032441d4123899e20ea08fc4fb1075045627b883a8223131c41d4109898620ea082c4c1107504061e5883a81fb0f3441d40fb878a20ea07ccdc9107503d621c883a81e70fb40c540f184aa0712076c5eb05fd03a633587c080d7351403540e78c860422069caf900cd033e2c684a2813b0abc04e405589b20152065c2b30381031613083ac814f11b405340bf85ea019a05dc3dd006502ce73e806681632b6c05040af892a20ea056c49d107501ae010806b11a60f1c0c24005800a3272055c00516d102a600288ea814700146c340a1800a1ffa049c005058902460028476811f001441a4089800a204a030c0050c9500ce0028860806300142c94023800a00c401188428063180c0c385d115da19f418f891503fe0f9c6904023804600c4301833f194e018431d8ad1006639f442286a705ea195c50e82f30b7607d203fc25317c901863018ca70c7606fc19f8ad100c2249c0f5803701ce2a32011c031107a206c0188e7d00c200cc41d86850b2a01fc31b8437086a211441f864f0f621edc3d7892d116a22245308b831206171c0fd802280ff018412d86fc80471b3435b86eb0f3a1ac40cc8a5b12aa101c300832b00462a0414c82a7011101e641087e50ff6096c0604031800a01e40188d03084e180c0d7869b067e018431d86850b26189c3178501151a0d444ea825f1a56264403f865b011e019a03cc0050062340c2138603035e1a6c127893f151a175409c89d50a66049469580d708e900c6030823f0c0606bc31e863b1c9200c43d186d3048e273c1b2829b00f216c456085bb16ae0c6c610899101220df403386550f621ddc6588863104200044074091800a0a6c34284670cb6023c42140798c061e8c72486d3139e0a6c123836509fa00c4030823f035e18f4019868516e2024454685d30b522d5c18d8c21079e266c4c88467001601e40cf4091800a0a6c12384ff00661a146cb86291b8a052428d85931322118403cc2bd0cb601e4047c65515c61ec203cc00502a221b2030c6030066152c2e780610b62023c0a280791c921e8c20884ff1b2e2dc40a487aa80f3180c04781af00f2152c2e785b115361a6c1b88dfc811f023c03cc0610c06173c102854b0b6205a4019833f028a249c724807901f9023e048808f00ce152c30185cf0b62018401980930b1a39241948acd1c31024e2e7854b0aea27fc49540918a96180c2e785b100c21c84168854b0c06173c2d88721011e01842c680151c92365c16f8b9b1b3618b449881e306aa15e404980ab1bfa1174052408f8a96180c2e785b100c200cc20880d516e2297a033c005108501862e783828093207432887b10f1616743fe885f13962042020cd1102ed00de2d981690b6100c60a5827a800b00dc0208a3f006200143fa40318092010448987de800b065c03080310066010401b8ccb000a211c40d832f05462b844d64061806e010451f87f50092010448987df0c6e00c40198049108e001440d832f008200dc4ca8061108a019c060872d1bb100c601b8041129601244ca8061108a019c51f8ccb04da001440d8031108e0244319883f107a1a9c28b87f50d56023a048c049008200c44238037132a018442280671996001440d883d15c21aac583403180620122047c78503121de43c189bb14ea360c621800510362e0c2e086b70d2621fc3ea87710c250106002881b006e023c01980610082211c4228947012202b40504091811e01840198041006e251c4228847000a206c051809109820282051c08f008200dc4a38061006621144238005103611ac050cdd1012d0246047804108720014381408f841220ac0478031108d023e047883b000a206c0308845020a2022047c83d10120824002881b131e000439580cb108e00dc4158b0508d61f7c332832f053e0afc5954085806620ea039c27d148d012e2768784806300c401b89470fe900c60b780310b2a065c0d28005103600cc41d80cb006e2bfc65988450fbe20f4151800f010a180c6a086a1189a0ca41fc8b2b0e561cbc00086c3116a20240d581a9199607cc57088e304321612018c98f019620f4019883b032e0694002881b006e21042a08031101202a43ef82a3001e332c6f78073010a012c0e485f71ad20922042c25b0252021419680b3052e1cb4088404b8db21b7438c804a80e70ed41d787470f21012e0cb80051036096c01b8b7d19961c2c41f87770f4a31a40af8b2e806315040cb80051036096c000829d0e161cac3c08ca3114e26dc4f4810b19660e8c36c87df0e32003c5be4005806e0014025825300e6045403088450062019c047882b10821fd45828197053a1f7c0078091108e2f441ea85f10e5236ac07d87870f121d1c3638731075e) (ReplayFast.packedGroup 6 0x207432889cb0f620a543fe40499bde205c40887ef1a161aa446e8907121601243d887af032a06443bb892d0f16242465881650ce6231434882cb039903ae019881514a6041c4e28033022e20043bb89490efe23f41ef80ea822f00cc2ca8801138a1ddc4a4877f11fa2cd451183df05ee2ca2083c03310e2294c40a81070f0209aa083c033020e21a4400877712921dfc2df80ea820f00cc4348801138a095429c877712922bd43bf88fd15de288c13c836d0b7e0bdc01c86d1031e1ae2075c253060903863dc87710f5e24243d8892d14c212942dd81ca8083010401740cd8ca21ec43bb892d13162ee448286bb0df21b443ae8949019a059c609800f03fa053c0ab8275165e19bc5fe40b182720152055c4e9143502862178162811f04ac0e2401180ce0044415401980321b343a886b108460e041d083aa8117202c31c40638602195c070871e802300440118809103a16840424011802220fa027c0c3151a04c2008c809011214e400886a90cb6013c114828e8023193c42887b10f6e1ddc3aa874500c600445db408980662112031c64f0f6224b45dc877710a20e2c3668b33153e09645e7816b18d90166327897b0f6101561858124806b00cc43888651006018c4354033806a17ac01a896d126e00d411f8032807b3a2c1b2403380aa00cc0558123011e0224217803d014200d45da81ba80ab048c01e8059101202c4075808b10061fcc02a842f06ae01fa075c03d00b22024058883110ca10bc08b408b807a20240588253011620cc217807e811700f405882331055016601e80590ff61ff43f787070fe5016605f80350116203c42f81b11062016426c8820810f389c017813306c5016661d85490a8e0cbc32a87b10f5e1d544a48059121222241188b35070a253c66989410da21b340c980870d71022e01a84d9017e264404588331022208c0b3842f0caa1ec43aa894904e62bd410d8b35045609e2045c991017e06d46824035926e019c01e808b03ba03ac01a831d11e61a1432d88e112ae2914566881b04b601fa01ac08b090e022c07581dd024600f401a87fb0ff2200c3fe87f30fe21ab4274853b085e2c1a01ac03510ca20e4435822d105100d61528155020e13a40bf8249006a136a083c82f10ae08b440f40eb83ba03aa045c067126e202404581c10bc229944c88123017e00f45d081b5093e07c432a87b112921d7c3fa8b35020d07c6735882280b310bc3aa89490a0e2c8c228844d166a0162045c937011505560aa88648117022c09140f18d5a13b42fc890a817b207426b408b817e06d40458055004603c2045c847107a02fc01e86ad012e194c3d88755011617445328240811702fc3568653011602f4419408b817e1ab432987b1129200f43358035100e20c43f9822f04a62acc04589ca806b1ab427486530f5e242434785f9044a1ec43ae84a1085e33745ce84830206141c01a83b71101070601e88f115da0fc448a403d854200f40f88067108e20240428937004620ac40e85a0822f0154078c99100ff207443c403d80fe136403f8685038225b405f824500ce264441f88411036207440487df0caa1ec43d789490ebe22244d4894117f600f449b81b4807b00f439a8777126e20ac4d98273086203c203fc24500ce1a1408b80bf024624dc0da81f30d5a194c40e807f101107ce49b8123036a09140f9424990ae092441141f390aa215c29d8685022e203412980bf10f2019a08bc24f063a0ac44b480b518462a8c08b895703e5091611f893703ba16540338123048a20aa124c6ad1611070609d81c101ad091605f8655017a091442a40bd8d5a02f2122c80d0a7216820aac85510421ab4359412382aa17a44ab81231311049671383648037152c09281010035090640f88211152206211ecabd1c4508de4e087fc836b10bc415405189d6014428a41638a8606d43af40eb86460c4c130892112ae385c0758162817b1284274842f0f621ebc3dc81030eaa1d744848771046e1134241822517520dac05e423789620c3a11acd370521021e04386d88467059c217853b0caa34143d8825704b21ddc3aa85db0ac22f3c118c42f095623d202cc4a700b108be419853b10610326064811f026d08b621786ca845714f402c42298eee1d543af84f511ad088e08f802e843710bc572421983c201020fec25703f9085e07d813d026304c40648a92842b23ec34784e91079084e09e8b37026d06e60dc8b2e8423248c41e420f955a1e6c14540ef827611b4144406382ce018a005c427001634441ff88c903c203bc1858411177e14c2106c13906aa33ca105c109035e234412685d51d160da2104cd4510ea0032103c6430aa615444cb41ff81f616da098c0c303ea0ffc09841f581fa15442d841c183821f9a0f9c34f1bbe0d24341889f1aa507a6116812e824b076470f8e27024a36fa0f1c1011c4d066e52d85850b06066c2ee40af8202006c62a80ae83a316c40df80fb0041072e34783790a2507262ae85630a7e07dc72341358aaa04d41858362838b093c62d87a11cb102be0d780f90202045405741c1922a0c841868957042a10a46ef8d531c62072a058c26d055602c20ddc4d9103506be0848111004106ae213841313aa37b20d4c2471b25010e0048042833f0424088889b0f4218c47138240833b109c08a85308127024c1b1418b866a)) (q (ReplayFast.packedGroup 6 0x19543dc87710f5e22243db88b50f6224b425286af0296149448286b70fea1cfc12989e900a20ce44534025804a1952000c0010b79006e2aa80488033220c40d40038006019a002c0d7009a00540134003908e2024019801b0006022435480050ca61ec400c804b1055006604486a90022062432987af12121edc45a8015004e309c19e81890266173c00c803d008a269a013c13301de046402340058036022401c80890066000c008800500221aa432987b70f5e22d44848c270a96173c5498019008206fc2d884e71a560efc0d5400582da00141278c1f00aa135409c8447004d01560b68555004205f40a24027849e16340b6802f004e109c54e89d4809b11b406b813b01de005460f804717e2179412681e9005d012e3aa81a3180d011619e81330852307c04940398d5200e2020ca93005e389c12380b10aaa047201cc82b095210bc32989a103461ec2013c5550b1a033c2a588b28037019c4238011000600cc00d802701121aa401c401b8a96173c02780af1c4e01040d98a9301f20324084801b035d009e0b6858d004e307c0888555033d00ce42380670112202435480250ca5009e127816d183e05d42aa8139033a0152012c7b10002206a001c0670006028c0088557004e20e4082885d02aa205c3608be7169a20a43d887af0f721d54496878b140e22243b880330cea07ec1798271008a21ac2a080830a521e9439e87491666028421881990526328c0858339004a17dc0e340458b2a30dc1ed83df0a261134273842d085e00da013c83d0146000c329882b0022155c04480271011010602781b30b6616c40e881f503be04041858040804f1ec44968953096619d40fd87af12121ee43b88b4b02061d545038027096630dc1ef851903da114c02f8a04806f013c05680fd020234443a140038006019a00cc5cf0a961a3c00c8692800b018400240278f621ebc4968909150e00da001c8470146000c04b883d0022194c40d87af1212009c01cc653006b02043db40278b9e009c07a803500b6006c0948020806f2dec02281570d99009e27485cf0a96248c347801993c60ca42f881bf006e060c1018ac71a220c2c17540058b1a173c03481271a21000e4048005022e041412780110b1a028c1298019065e0cdc19a804d0c9e04f40a987b10f6e15040788a0b12921e2c45a8585153e066c01386bd000600e438b874f135609dc0f781468033193c3d78909182a1a4409e85f10a96173c0fc4005849e00442c6804b00c200141c983911a2201a442380a70032155407a806280d316342e783fd02de01ba002c0a30ca61ebc008804b049e1634495884700321cec03480f50652024400280e708c204b40534069857a163449580a30ca61ebc030804b049e006439d80f506521f2c09a8127014e01a4096846681872984252805102e5018e0618062814f093c15640638252084a002c6530f62252449680110ae615dc2dd815b0ce2127c002805312bd006605186530032131410a404b80c6013402540638146087a025c2530146207c414882311ca1504327890b0096018c0a587b10f5e13bc496890902c22dec366404d8a96173c0c240479a5604ec0778c1f0042029c023804c825f00b4302812e807b34ac126830900790046008806682c3300436c83350d21055e53f85fb0d1e1a44276818a806700cc46041558066142a05dc033017502ce01980b282a700cc6f240a38066028a0a7c0331b4904f60198868826f00cc3f54131806620da08bc03310b50416019887081c300cc43140db80662002066c033104d00d607a804f006a078c09e4011802220fa01ac05b009e307c6df82eb03b2344401080fd025204f200cc4e901c100460088019006639f2008c0330022111400c8035010a202401186510f6221144968def14c20a5442b4035806600640518089101200d4423408b8b8e12dc50e405b825a174c10b40358ca21edc45a87af12121ec429c8777125a04ac444825300c6045a00cc0350022202404489c500b6008c6f78539010a143c00088411036006406b87de80b7008c6f789c50eee036a01ac847019a00d41278089002223743d8808b01ea0414404800100b6206a045c5390d5223743d88777125a04ac3d789090f6e22d41c4888910122414045411d8c5a04bc21481df023904ae2e4867303ee157a092c8dd0f5e24243db88b50f621aa409182fd0839048e49686a9081214e41c4863901d70cbc60b405b8192013c5498137027a33d408a80fb148100663bb88d502c21e2c1da85db125a26ec6b3805b0f6e09641378745003212bc33b405b92921e9402d8152819b02246fd80cc81af035c0778c1e819b02242878011088a19443d88809052a210201ac0eb101200d44e286a91006059c3bb89490efe19b44f64035901200d40758011019a19443d887771006059c3bf85bb11fa24b44c5800110522ee43db88b50d86048c48286b70e3606b41d489f6824703d408280c90062041a066c0eb101200d40668010822f202c0de41079526189c31484271b4103363fa86510f621edc36187af12121ddc5a88539116a0e24000892d0b2a11140b3877f0b76115440d8031182603340828106819b059c5dc89050d9a1adc3a4871b077603340d64107819204c454981370c5204546d040498926008201ac0eb0a1e00442228049020e1aa401a41079bde) (ReplayFast.packedGroup 6 0x254411c8d55041a056c40e855f107d0106000824f002605e4026811f008d00fe000809f049e00ec002829b01961f9c48f832905e6234408484290152139c08f8047108e1aa41ce403d854e1f7201dc03b000a288401e8acc8077000404f803b108e00f6051864f007a20f201dc00500760a9c3ed403d81461ebc4848c990f721dc43d88735125a025440d8b83066229f450281cf07f6096c1cb403b8146193c45887b10f6e1ebc45a890900760a9c3f1403b854e29f44968b830fca32640ea4025865237c2010c001056602e409d8247049a06741b1802f0242047c05280a900e22c92001c4a90005007600080f902e2246200cc92f0049003e21789b4800b02240008019013e0014011801d108219543db87af10361b0c45a888902a21f7c4f480d30fea0cb40cb800f01fd007600080050046008406588410caa150400e4021800a008c04288410caa1ec43db87af0f72206c49688b511121dc412d80b3107a2e0c01040198caa00140118019103a00763d78005010a06d443e86de8037000412782b102761f9c0bd891e8033195400c8005004637bc3d887af1112206c06987770f16008c40e8085107e210446a825b076a01fc0d0832b086e1fd40af86b4803319540008005049e0ac400c80231bde1ec43d787771112206c00d80b301962b5c0c68d5518e620fa00dc001000a008c6f7881d10361ec43bb878b0e6a24b40428329016a0bcc33b825b065a1d7c2a1843708fa20fc420859f11aa0ed40a185e6803300040198005004620746f78085003a194450e87b10f5e129425684af0eee24b4444867300320bec36887050076006c065807911aa342430e403b8f161ddc16482cb0ebe150c21b847d0b3e217c44687fc803b0004019824f05620014011881d1bde02143288a1d0f621ebc25684af0eee24b4444867305e60d84194801905f61b44382861d1a12235441f401b8eee21540dc84b4803300cc410812b17d900160008019020a0334002809f00890066423800110361aa40028557013e00ec0208019036a194c3d887af0eaa24b4484888901d600f4254843318ce302422683df007d006600080050ca61ebc4848061003217c400d801d063601dc26a811b00de119c1c88d4511a615a4323401b800201241c98391003635142b788d308b22b12024c0010aaa0264024872508ce11946958523173501260008555013215e40c08d2b0cf1010635486530f5e242419782108077000403088dd0f5e2424002881b0d52220c2f885f31082152c2e781f50b6216cc6a280fb0c8e03e407a838f03ae00ea01fc2fb0d9a30dc1978c01118d00f626d8ade807737f41138394802f00cc01e4005811237ec41f8847008200ec32887af000a143c01f40058ca21ebc48487b7116a1ec43bb8539125a04ac00b8005107900ee01d8041824a206a01dc03b0a1e19443d7803f8092206a01dc00101ea0104158803f0ca61ebc48488830f6224b420487b7116a03d403085f30076001442b4049865e096c484888915622f744a18048809b00046f782b1049e05e4105860f008d012e0198c09036e301a024c10d0dc5011e2dd8e891bdd005e01980a30ca21ebc48487b7116a1ec449687551032207c0a78821192e254c64c8657143e005c08186d8808b036c47387668083028c32887b10eee1ebc44487b7116a24b4020804510ba069c40189f70a72096c0458b8314ea270445386b7080e0caa022c0a30ca21ec43d7888912121edc45a80450ece1fea022c0a3125a102400287670ff1010600080a30ca21ec43bb87b90de21ebc48487b7116a20a43f8881f10421a640cb8a7514fe326448386390be2034425c8a8d0cae07d417980dd01be35146cc809d0fb500ee2ca80a30ca21ec43d7888912121cd4496804110aa0cc464c8a7d04b6334c4a0832f10fe066458e86f50e2600ea020c0010146111402082f305fa081c32382510ca21ec449684090f5e222448487b7116a04340de4041814619443d8892d08121ebc48487b7116a1cd432b867307c2001425f80d9149d00fe0518829103e208429c86510f621edc3d789450eee24b445a890902560e2453f863901a212e432b8dff05e62a3405580010562081c01f863f121a183407d877a807f00041588207049e191c2848d45029a03f43bd81591aa900f62528168806709b4000402786122a2a012ca610ce212a4417402193d205440614001817e0002008c12305fa12bc33a4005925a2e0c53e81bc80071294417400180ce02240018809000202140da802700462102000c0031012008c04280011082001432a87b90de21ebc44487b7116a1ec43ef87f502a2094c4f481971cd603040078b2311d210dc04d815d1101001600080250022000c4048005132211b4565803f076203bc0c3893f027600140118841010a1504681836505e627440108737040203b435287a30a3608ec23185a3031a014c09f82770e461c7445a88890dbe161c0638437086a101c40d81e701a50006012801100062024019800102da163419f827b0312307c31f81c5043a02da000c81b00021f7a019c24f0b1a2b2c01f808e804b000c04280231012210401281b5004f094c7354025811200440018085004620244208685004a009c01985bb0166194c01cc7b1125a298441e40338b1a0cfc0118185038a05dc32181410485009e01282c7107a))) (q (q (ReplayFast.packedGroup 5 0xac02d804900a601d40398045010a015419f800900c600a403640459bf60064001801f00a201cc40e8045107d01ce001801f00360064015805300ea2ab4011806080a337bc011805080a7014c03440519bde000c028802b00b601a403080728003083c000407584120002035c06b000101ce039800080e31e6c000406983d60002032c149000100ae015800080c703dc000405f8236000202dc0650001015e062800080ab249c000400d801a0002029c1d3000100ce0198bec80a30884000404d93260002025c0331a7101265678000808f1e7c00040419452000201fc969000100f603b800080772214000403985160002010c2870001007e130800080370c1c00040198562000200ac0610029005e00082610a9602344b18264802b000400880f9141d0046000804f03c21e5c2a983110ba607fa002c00100060b0c044800100060a0404a804100020014001830704c2147c1598c33050e015c00f8285059e03e40308646801f1d54496804a800b003c008803f0002000c00882c3001e0a041838095002a001405c8a21008e1aa402c8020802302240008003060e0acc48f801105020254002c0a30c9e1ec44a28004801f02240008003001e0b0c1408307012a005432a87b1128a001405c804100410016496877700060b1c00c80050146016400b8838803300cc0518dff01d236040718ab90a7604ac4dd8bec801f0004001828105660c1c04a891f0022003c04440118002093c1838927067e3932007c82b034a028c00780590009003e01980a30ca61ec4496877701d237bc6ff8cc51b0212f425d850303910016000800301460c1c02788850f2e211c19480f91b0a139c01b4003800a2bac000809f002200140018deb010a00ec01c803d095210bc0118def1339000e000803900220214011801b013e000c06680e10262045c12d8afc80070044042881b000637bc00c86af0176003c41740198032193a01cc001013e00e400282a70fbd01160008ca91912273201cc089008a02cc00880231bde011404280390c9d011e15287f2808b01d4000403f854a036a00bc97b002e20ba01dc2a7026d00460448001000a00ec0088045159a288404a80cb007d011600080110076001414d8acd144204ec354801500423a141b382f311a20ca40798429134e3612010c0010196091c1268013035e00845a380a88027045411140118002001404f8013008a22c46f586a91036193c3d887b70f5e24b445a8909002101160008013007602540658041908e00fe35480591055004e000803b013e00fc020800511621aa4127829b0026193c0bc87b10eee24b433982f312d202d40998ddf0692) (ReplayFast.packedGroup 4 0xcfc03181c300aa00140118acd010a1954554800f0be21a943d184ff03b6010a007c7b7116a1ec43c5859d046d002e00080231bde0064002800300022b3432887b1125a19cc3db86c3010a287425784ad058e002c01987fb032e32d2000c0010032001456686550f6e22d405e8dfb001719543d88777125a20746f78003058e2874654812b1616038c01940018002002c42386a9001e20aa005c003002203e4027801b005600dc01d84e700260ca40518d85108d00066fd80050032000c566802b0036007c0308aad00422a4c017800b143a16ec102806f001a000402380691426009c2da840b1b35002e001802b003e01845568021005e2a4c00e84a5107a00c4083800b115a175403540218036015c19e8218803b000c00f8aad0036001407a804f002200dc038823c803300a400e8003000a007c00d801900aa01ec010401d805220ac00e8dfb103a37bc00182c70c9e32a43d88777125a1e2c6ff84bd0976011200ec0190006006c015803f005220ac32787af12120074007c64f0f6224b4254800f0ce1007600180050032006c00e804f006e00ec2738024808b00cc09581ef10ca217c6c8807c807f028c01f824f010e04e4546812e80570cec0ef8062801f10bc2548003058e193c64a8a0d0f6207ec1ef800e8053000c00f801b0032)) (q (ReplayFast.packedGroup 3 0x15546cb40078016008c001833f00c601540428001000a003c072811314a21554003800900ca06a40f2800d0099003e00d801f06ca2fc41268a6300da00e401e8ac6801702246fd800b0002001400180411599002e42386510016003c3d789090f6e22d43d8884113ca15044df8c150712043c11a400f8016000c00080150ca21ec4496875500060b1c254842f1812016450e8b6700ba0f7c025400b8002000c0208651001600d4423400b90560004001804100c2005a000c089001600640008003000a007c00d8055067e01ec0318a130071002e00c80010016008c40e8def0006007c00d833f00c6284c01c803d0006) (ReplayFast.packedGroup 1 0xce000c005833f00c6015400d8001000a007c011800700f6017c01c804d149601b4352802d048e2fc406a85210162))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438535 : (runProg 6 (evenMask 217) (s2438535,get4 s2438535 0) p2438535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h43 h44 h51 h52 h58 h59 h61 h91 h100 h107 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u96 := (R (R (R Z4092 u32 32) u43 43) u107 107)
  have u36 := (R (R (R Z4103 u43 43) u100 100) u107 107)
  have good : Claims4 f s2438535 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4046,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1091 70),(R u7 Z1973 7),(R Z2830 u56 56)⟩,⟨(R Z473 u66 66),Z1307,Z2289,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z694 7),Z1500,Z2422,Z3479⟩,⟨Z889,(R u36 Z1696 36),(R u51 Z2613 51),Z3786⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4083,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1127 7),(R u36 Z2022 36),(R u120 Z2898 120)⟩,⟨Z566,(R u27 Z1379 27),Z2330,(R (R Z3259 u125 125) u128 128)⟩,⟨(R u71 Z729 71),(R u96 Z1523 96),Z2470,Z3566⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),(R u51 (R u36 Z1749 36) 51),(R Z2726 u61 61),Z3830⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4127 u43 43) u107 107),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u96 Z1191 96),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨Z613,(R u96 Z1420 96),Z2356,Z3333⟩,⟨(R u1 Z795 1),(R u96 Z1569 96),(R u57 (R u51 Z2499 51) 57),Z3613⟩,⟨Z1003,Z1883,Z2760,Z3874⟩⟩,⟨⟨⟨Z440,Z4150,Z440,Z440⟩,(R u121 Z1249 121),(R Z2164 u122 122),(R (R Z3099 u122 122) u128 128)⟩,⟨(R u6 Z651 6),Z1465,Z2379,Z3388⟩,⟨Z854,(R (R u96 Z1635 96) u128 128),(R (R Z2565 u52 52) u58 58),Z3737⟩,⟨Z1048,(R u6 Z1925 6),(R u120 Z2790 120),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4053 u43 43) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1099 70),(R u7 Z1978 7),(R u120 Z2840 120)⟩,⟨(R (R Z496 u3 3) u43 43),(R Z1319 u122 122),(R Z2302 u61 61),Z3220⟩,⟨(R u7 Z701 7),(R u96 Z1509 96),(R Z2431 u107 107),Z3508⟩,⟨(R Z896 u66 66),(R u36 Z1707 36),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3792⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4089,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),(R u120 Z2051 120),(R (R u120 Z2907 120) u128 128)⟩,⟨Z577,Z1389,Z2335,Z3265⟩,⟨Z746,Z1534,Z2479,Z3572⟩,⟨(R Z975 u52 52),(R u36 Z1803 36),Z2736,Z3839⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4132,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u96 Z1200 96),Z2124,(R u121 Z3026 121)⟩,⟨Z622,Z1429,Z2360,Z3341⟩,⟨(R u1 Z811 1),(R Z1586 u91 91),(R u57 Z2506 57),Z3661⟩,⟨Z1019,Z1890,Z2771,Z3878⟩⟩,⟨⟨⟨Z451,Z4160,Z451,Z451⟩,(R u121 Z1261 121),(R Z2169 u122 122),(R (R Z3104 u122 122) u128 128)⟩,⟨(R u70 Z667 70),(R Z1476 u125 125),Z2385,Z3417⟩,⟨Z863,(R (R u96 Z1639 96) u128 128),Z2577,Z3756⟩,⟨(R Z1056 u69 69),(R u70 Z1941 70),(R u120 Z2794 120),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4058,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1105,(R u71 Z1999 71),(R Z2858 u115 115)⟩,⟨(R (R (R Z525 u67 67) u91 91) u107 107),(R u27 Z1333 27),Z2317,(R (R Z3233 u59 59) u61 61)⟩,⟨Z709,Z1513,Z2450,Z3515⟩,⟨(R u51 Z902 51),Z1727,(R u120 Z2691 120),Z3808⟩⟩,⟨⟨⟨Z368,Z4116,Z368,Z368⟩,(R u71 Z1150 71),(R u57 Z2072 57),(R (R u120 Z2911 120) u128 128)⟩,⟨Z590,(R u96 Z1412 96),Z2340,Z3317⟩,⟨(R u96 Z771 96),Z1549,(R Z2485 u128 128),Z3579⟩,⟨Z992,(R (R (R u36 Z1825 36) u44 44) u52 52),(R Z2747 u125 125),Z3859⟩⟩,⟨⟨⟨Z417,Z4138,Z417,Z417⟩,Z1216,(R (R Z2141 u44 44) u58 58),(R (R (R Z3074 u52 52) u58 58) u59 59)⟩,⟨Z633,(R Z1451 u61 61),Z2365,Z3375⟩,⟨(R u65 Z828 65),(R u96 Z1618 96),(R u121 Z2531 121),Z3696⟩,⟨Z1032,(R Z1901 u69 69),(R u120 Z2781 120),Z3883⟩⟩,⟨⟨⟨Z459,Z4167,Z459,Z459⟩,Z1275,Z2268,(R (R Z3179 u58 58) u61 61)⟩,⟨(R u70 Z674 70),(R Z1480 u125 125),Z2396,Z3437⟩,⟨Z873,(R u1 Z1656 1),Z2586,Z3762⟩,⟨(R u6 Z1067 6),(R u70 Z1949 70),Z2806,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4079,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1120 7),(R u71 Z2004 71),(R u120 Z2891 120)⟩,⟨Z529,(R (R u27 Z1348 27) u59 59),(R Z2326 u125 125),Z3255⟩,⟨(R u71 Z721 71),(R u96 Z1518 96),(R Z2461 u44 44),Z3545⟩,⟨(R u51 (R u27 Z913 27) 51),(R (R Z1743 u66 66) u100 100),Z2707,Z3816⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4122,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1156 71),(R u121 Z2096 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R Z602 u5 5),Z1416,Z2345,Z3321⟩,⟨(R u96 Z781 96),(R Z1558 u32 32),(R u57 (R u51 Z2490 51) 57),Z3598⟩,⟨Z999,(R Z1874 u5 5),(R Z2752 u125 125),Z3863⟩⟩,⟨⟨⟨Z431,Z4144,Z431,Z431⟩,(R u57 Z1226 57),Z2152,Z3086⟩,⟨(R u6 Z642 6),Z1457,Z2371,Z3382⟩,⟨Z840,(R u96 Z1625 96),Z2548,Z3712⟩,⟨Z1039,(R u6 Z1918 6),Z2785,Z4016⟩⟩,⟨⟨(R Z468 u66 66),(R Z1293 u58 58),Z2276,Z3204⟩,⟨Z682,Z1488,Z2411,Z3446⟩,⟨Z880,(R u65 Z1684 65),(R Z2592 u122 122),Z3778⟩,⟨(R u6 Z1076 6),Z1958,Z2820,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4047,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1093 70),(R u7 Z1974 7),(R u120 Z2834 120)⟩,⟨(R u27 Z477 27),Z1312,(R Z2297 u61 61),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u7 Z695 7),(R Z1502 u32 32),Z2424,Z3488⟩,⟨(R Z892 u66 66),Z1701,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3787⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4085,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1129 7),(R (R Z2035 u8 8) u56 56),(R u120 Z2901 120)⟩,⟨Z569,(R u27 Z1383 27),Z2331,(R (R Z3260 u125 125) u128 128)⟩,⟨(R u71 Z730 71),Z1525,Z2472,Z3568⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),(R u51 (R u36 Z1752 36) 51),Z2729,Z3833⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4129 u43 43) u107 107),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u120 Z1193 120),(R Z2112 u107 107),(R u121 Z2943 121)⟩,⟨Z616,Z1421,Z2357,Z3335⟩,⟨(R u1 Z798 1),(R u96 Z1570 96),(R u57 (R u51 Z2502 51) 57),Z3620⟩,⟨Z1004,Z1884,Z2761,Z3875⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4151,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u121 Z1251 121),(R Z2166 u122 122),(R (R Z3100 u122 122) u128 128)⟩,⟨(R u6 Z653 6),Z1466,Z2380,Z3390⟩,⟨Z856,(R (R u96 Z1636 96) u128 128),(R (R Z2567 u52 52) u58 58),Z3739⟩,⟨(R Z1051 u69 69),(R u70 Z1935 70),(R u120 Z2791 120),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4054,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1100 70),(R u71 Z1988 71),(R u120 Z2841 120)⟩,⟨Z501,(R Z1320 u122 122),Z2304,Z3221⟩,⟨(R u7 Z703 7),(R u96 Z1510 96),(R Z2433 u107 107),Z3509⟩,⟨(R Z897 u66 66),Z1710,(R u120 Z2684 120),Z3803⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4113 u43 43) u107 107),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1144 71),(R (R Z2059 u72 72) u100 100),(R u120 Z2908 120)⟩,⟨Z578,Z1390,Z2336,Z3267⟩,⟨(R (R Z760 u8 8) u32 32),(R u27 Z1545 27),(R Z2482 u128 128),Z3574⟩,⟨(R Z976 u52 52),(R (R (R u36 Z1820 36) u44 44) u52 52),Z2739,Z3840⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4133,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u120 Z1202 120),Z2126,(R (R (R Z3050 u91 91) u107 107) u115 115)⟩,⟨Z625,Z1430,Z2361,Z3351⟩,⟨Z814,(R u96 Z1614 96),(R u121 Z2519 121),Z3663⟩,⟨Z1022,Z1892,(R Z2776 u56 56),Z3880⟩⟩,⟨⟨⟨Z453,Z4161,Z453,Z453⟩,(R Z1263 u91 91),Z2261,Z3158⟩,⟨(R u70 Z668 70),(R Z1477 u125 125),Z2386,Z3422⟩,⟨(R Z866 u2 2),(R u1 Z1647 1),Z2579,Z3757⟩,⟨Z1057,(R u70 Z1944 70),Z2796,Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4060,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,Z1110,(R u71 Z2000 71),(R u120 Z2886 120)⟩,⟨(R (R (R Z526 u67 67) u91 91) u107 107),(R (R u27 Z1344 27) u59 59),Z2320,(R (R Z3234 u59 59) u61 61)⟩,⟨(R u71 Z714 71),Z1514,(R Z2456 u44 44),Z3519⟩,⟨(R u27 Z903 27),Z1736,(R (R Z2697 u100 100) u115 115),Z3810⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4118,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨Z596,(R u96 Z1413 96),Z2341,Z3318⟩,⟨(R u96 Z775 96),Z1550,(R Z2486 u128 128),Z3589⟩,⟨Z995,Z1852,(R Z2748 u125 125),Z3860⟩⟩,⟨⟨⟨Z421,Z4139,Z421,Z421⟩,(R u57 (R u27 Z1220 27) 57),(R (R Z2143 u44 44) u58 58),(R (R (R Z3075 u44 44) u58 58) u59 59)⟩,⟨(R u6 Z635 6),(R Z1453 u61 61),Z2366,Z3376⟩,⟨(R u65 Z830 65),(R u96 Z1619 96),(R u121 Z2532 121),Z3707⟩,⟨Z1034,Z1905,(R u120 Z2782 120),Z3884⟩⟩,⟨⟨Z460,Z1277,(R (R Z2271 u100 100) u107 107),(R (R Z3180 u58 58) u61 61)⟩,⟨(R u70 Z676 70),Z1481,Z2398,Z3441⟩,⟨Z875,(R u65 Z1670 65),(R Z2588 u122 122),Z3763⟩,⟨(R u6 Z1069 6),(R u70 Z1950 70),(R u51 Z2817 51),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4080 u43 43) u107 107),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1122 7),Z2005,(R u120 Z2892 120)⟩,⟨(R Z552 u44 44),Z1375,(R Z2327 u125 125),Z3256⟩,⟨(R u71 Z723 71),(R u96 Z1519 96),Z2463,Z3546⟩,⟨(R u51 (R u27 Z916 27) 51),(R Z1744 u66 66),(R Z2721 u61 61),Z3817⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z4123 u43 43) u107 107),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1158,(R u121 Z2098 121),(R u121 Z2936 121)⟩,⟨Z609,Z1417,Z2346,Z3323⟩,⟨(R u96 Z784 96),(R u96 Z1562 96),(R u57 Z2493 57),Z3602⟩,⟨Z1000,(R Z1875 u5 5),Z2753,Z3866⟩⟩,⟨⟨⟨Z433,Z4145,Z433,Z433⟩,(R u57 (R u27 Z1229 27) 57),Z2154,Z3087⟩,⟨(R u6 Z644 6),Z1459,Z2372,Z3384⟩,⟨Z845,(R u96 Z1627 96),Z2560,Z3713⟩,⟨Z1041,(R u6 Z1921 6),Z2786,Z4018⟩⟩,⟨⟨(R Z469 u66 66),(R Z1294 u58 58),Z2278,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z686,Z1490,Z2412,Z3463⟩,⟨Z882,Z1687,(R Z2593 u122 122),Z3780⟩,⟨(R u6 Z1077 6),(R u7 Z1967 7),Z2821,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4049,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1095 70),(R u7 Z1976 7),(R u120 Z2835 120)⟩,⟨(R u27 Z480 27),(R Z1317 u122 122),(R Z2299 u61 61),Z3211⟩,⟨(R u7 Z697 7),(R Z1505 u32 32),(R Z2429 u107 107),Z3491⟩,⟨(R Z894 u66 66),(R u36 Z1704 36),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3789⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4087,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1130 7),(R u120 Z2040 120),(R u120 Z2904 120)⟩,⟨Z574,(R u27 Z1384 27),Z2332,(R (R Z3261 u125 125) u128 128)⟩,⟨(R u71 Z732 71),Z1526,Z2474,Z3569⟩,⟨Z951,(R (R (R (R Z1796 u67 67) u100 100) u107 107) u115 115),Z2730,Z3835⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R Z4130 u43 43) u107 107),(R u65 Z403 65),(R u65 Z403 65)⟩,(R u120 Z1196 120),Z2117,(R u121 Z2944 121)⟩,⟨Z618,(R Z1425 u91 91),Z2358,Z3337⟩,⟨(R u1 Z802 1),Z1575,(R u57 (R u51 Z2503 51) 57),Z3656⟩,⟨Z1013,Z1886,Z2762,Z3876⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4152,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 Z1252 121),(R Z2167 u122 122),(R (R Z3101 u122 122) u128 128)⟩,⟨(R u70 Z661 70),Z1468,Z2381,Z3412⟩,⟨Z858,(R (R u96 Z1637 96) u128 128),Z2570,Z3746⟩,⟨(R Z1053 u69 69),(R u70 Z1938 70),(R u120 Z2792 120),Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4055,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1102 70),(R u71 Z1993 71),Z2846⟩,⟨(R (R Z521 u67 67) u91 91),(R Z1321 u122 122),Z2306,Z3231⟩,⟨(R u7 Z704 7),(R u96 Z1511 96),(R Z2434 u107 107),Z3510⟩,⟨Z898,Z1724,(R u120 Z2686 120),Z3805⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4114,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1146 71),Z2064,(R (R u120 Z2909 120) u128 128)⟩,⟨Z579,Z1391,Z2337,Z3270⟩,⟨(R u96 Z768 96),(R u27 Z1546 27),Z2483,Z3575⟩,⟨(R Z977 u52 52),(R (R (R u36 Z1823 36) u44 44) u52 52),Z2742,Z3854⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4135,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u120 (R u96 Z1204 96) 120),(R (R Z2138 u44 44) u58 58),Z3052⟩,⟨(R Z627 u69 69),Z1434,Z2362,Z3372⟩,⟨(R u65 Z821 65),(R u96 Z1615 96),(R u121 Z2522 121),Z3668⟩,⟨(R Z1025 u5 5),Z1895,(R Z2777 u56 56),Z3881⟩⟩,⟨⟨⟨Z454,Z4165,Z454,Z454⟩,Z1269,Z2262,Z3173⟩,⟨(R u70 Z670 70),(R Z1478 u125 125),Z2390,Z3425⟩,⟨(R Z868 u2 2),(R u1 Z1649 1),Z2580,Z3759⟩,⟨(R u6 Z1063 6),(R u70 Z1946 70),Z2797,Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4061,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1116 7),(R u71 Z2002 71),(R u120 Z2888 120)⟩,⟨Z527,(R (R u27 Z1345 27) u59 59),(R Z2323 u125 125),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u71 Z717 71),Z1516,(R Z2458 u44 44),Z3521⟩,⟨(R u51 Z905 51),(R (R Z1741 u66 66) u100 100),Z2700,Z3811⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4120,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),(R u57 Z2081 57),(R u57 Z2927 57)⟩,⟨Z599,(R u96 Z1414 96),Z2342,Z3319⟩,⟨(R u96 Z777 96),(R u27 Z1552 27),(R Z2487 u128 128),Z3591⟩,⟨Z997,Z1866,(R Z2750 u125 125),Z3861⟩⟩,⟨⟨⟨Z424,Z4140,Z424,Z424⟩,(R u57 Z1223 57),Z2145,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u6 Z638 6),(R Z1454 u61 61),Z2368,Z3378⟩,⟨(R u65 Z832 65),(R u96 Z1621 96),(R Z2537 u115 115),Z3708⟩,⟨Z1035,(R u6 Z1912 6),(R u120 Z2783 120),Z3885⟩⟩,⟨⟨Z463,(R Z1291 u58 58),(R (R Z2273 u100 100) u107 107),(R (R Z3181 u58 58) u61 61)⟩,⟨(R u70 Z677 70),Z1486,(R Z2404 u43 43),Z3443⟩,⟨Z876,(R u65 Z1673 65),(R Z2589 u122 122),Z3775⟩,⟨(R u6 Z1071 6),(R u70 Z1951 70),(R u51 Z2818 51),(R (R Z4038 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4081,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1124 7),Z2011,(R u120 Z2895 120)⟩,⟨(R Z553 u44 44),(R u27 Z1377 27),(R Z2328 u125 125),Z3257⟩,⟨(R u71 Z726 71),(R u96 Z1520 96),Z2466,Z3563⟩,⟨Z925,(R (R Z1745 u66 66) u100 100),(R Z2722 u61 61),Z3818⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z4124 u43 43) u107 107),(R u1 Z383 1),(R u1 Z383 1)⟩,Z1163,(R u121 Z2100 121),(R u121 Z2937 121)⟩,⟨Z610,(R u96 Z1418 96),Z2348,Z3328⟩,⟨(R Z787 u72 72),(R u96 Z1563 96),(R u57 Z2496 57),Z3606⟩,⟨Z1001,Z1880,Z2758,Z3868⟩⟩,⟨⟨⟨Z434,Z4146,Z434,Z434⟩,(R u57 (R u27 Z1231 27) 57),Z2158,Z3088⟩,⟨(R u6 Z647 6),Z1460,Z2374,Z3385⟩,⟨Z847,(R u96 Z1630 96),(R (R Z2562 u52 52) u58 58),Z3733⟩,⟨Z1043,(R u6 Z1923 6),Z2787,Z4021⟩⟩,⟨⟨(R Z471 u66 66),Z1303,Z2281,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z688 7),Z1491,Z2416,Z3469⟩,⟨Z884,Z1693,(R u51 Z2607 51),Z3783⟩,⟨(R u70 Z1086 70),(R u7 Z1968 7),(R u51 Z2823 51),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4052,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1097 70),(R u7 Z1977 7),(R u120 Z2836 120)⟩,⟨(R u27 Z486 27),(R Z1318 u122 122),(R Z2301 u61 61),Z3219⟩,⟨(R u7 Z700 7),(R u96 Z1508 96),(R Z2430 u107 107),Z3495⟩,⟨(R Z895 u66 66),(R u36 Z1705 36),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3791⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4088,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1139 71),(R u120 Z2045 120),(R (R u120 Z2906 120) u128 128)⟩,⟨Z575,(R u27 Z1385 27),Z2334,(R Z3263 u125 125)⟩,⟨Z735,Z1532,Z2476,Z3570⟩,⟨(R Z973 u52 52),(R (R (R (R Z1797 u67 67) u100 100) u107 107) u115 115),Z2733,Z3837⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4131 u43 43) u107 107),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u120 (R u96 Z1198 96) 120),Z2122,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z619,Z1428,Z2359,Z3339⟩,⟨(R u1 Z804 1),Z1576,(R u57 Z2505 57),Z3658⟩,⟨Z1017,Z1889,Z2770,Z3877⟩⟩,⟨⟨⟨Z450,Z4159,Z450,Z450⟩,(R u121 Z1260 121),(R Z2168 u122 122),(R Z3102 u122 122)⟩,⟨(R u70 Z664 70),Z1471,Z2382,Z3415⟩,⟨Z860,(R (R u96 Z1638 96) u128 128),Z2573,Z3754⟩,⟨(R Z1054 u69 69),(R u70 Z1940 70),(R u120 Z2793 120),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z4056,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u70 Z1103 70),(R u71 Z1994 71),Z2847⟩,⟨(R (R (R Z524 u67 67) u91 91) u107 107),(R u27 Z1327 27),Z2311,(R (R Z3232 u59 59) u61 61)⟩,⟨(R u7 Z706 7),Z1512,Z2435,Z3512⟩,⟨(R u27 Z900 27),Z1725,Z2688,Z3806⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4115,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1148 71),(R u57 Z2070 57),(R (R u120 Z2910 120) u128 128)⟩,⟨Z580,Z1395,Z2339,Z3276⟩,⟨Z769,(R u27 Z1547 27),(R Z2484 u128 128),Z3577⟩,⟨Z986,(R (R (R u36 Z1824 36) u44 44) u52 52),Z2745,Z3858⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4137,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u120 (R u96 Z1207 96) 120),(R (R Z2140 u44 44) u58 58),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R Z628 u69 69),(R Z1450 u61 61),Z2363,Z3373⟩,⟨(R u65 Z824 65),(R u96 Z1616 96),(R u121 Z2523 121),Z3670⟩,⟨(R Z1027 u5 5),(R Z1900 u69 69),(R u120 Z2780 120),Z3882⟩⟩,⟨⟨⟨Z457,Z4166,Z457,Z457⟩,Z1274,Z2265,Z3178⟩,⟨(R u70 Z673 70),(R Z1479 u125 125),Z2392,Z3434⟩,⟨Z872,(R u1 Z1650 1),Z2583,Z3760⟩,⟨(R u6 Z1065 6),(R u70 Z1947 70),Z2804,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4062,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1118 7),(R u71 Z2003 71),(R u120 Z2889 120)⟩,⟨Z528,(R (R u27 Z1346 27) u59 59),(R Z2325 u125 125),Z3254⟩,⟨(R u71 Z720 71),Z1517,(R Z2460 u44 44),Z3524⟩,⟨(R u51 (R u27 Z907 27) 51),(R (R Z1742 u66 66) u100 100),Z2706,Z3813⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4121,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1155 71),(R u57 Z2083 57),(R u57 Z2928 57)⟩,⟨(R Z601 u5 5),Z1415,Z2343,Z3320⟩,⟨Z778,(R u27 Z1553 27),Z2488,Z3593⟩,⟨Z998,Z1869,(R Z2751 u125 125),Z3862⟩⟩,⟨⟨⟨Z425,Z4142,Z425,Z425⟩,(R u57 Z1225 57),Z2148,(R (R (R Z3078 u44 44) u52 52) u58 58)⟩,⟨(R u6 Z641 6),Z1456,Z2369,Z3380⟩,⟨(R u65 Z837 65),(R u96 Z1624 96),Z2541,Z3710⟩,⟨Z1037,(R u6 Z1915 6),Z2784,Z4015⟩⟩,⟨⟨Z466,(R Z1292 u58 58),(R (R Z2274 u100 100) u107 107),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u70 Z679 70),Z1487,Z2410,Z3445⟩,⟨Z878,(R u65 Z1676 65),(R Z2591 u122 122),Z3776⟩,⟨(R u6 Z1074 6),Z1952,(R u51 Z2819 51),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4082,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1126 7),(R u36 Z2016 36),(R u120 Z2897 120)⟩,⟨Z564,(R u27 Z1378 27),Z2329,(R (R Z3258 u125 125) u128 128)⟩,⟨(R u71 Z727 71),(R u96 Z1522 96),Z2468,Z3564⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1746,(R Z2725 u61 61),Z3823⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R Z4125 u43 43) u107 107),(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R u121 Z2107 121),(R u121 Z2938 121)⟩,⟨Z612,(R u96 Z1419 96),Z2351,Z3331⟩,⟨Z792,(R u96 Z1564 96),(R u57 Z2497 57),Z3608⟩,⟨Z1002,Z1881,Z2759,Z3873⟩⟩,⟨⟨⟨Z437,Z4148,Z437,Z437⟩,(R u57 Z1235 57),Z2161,Z3098⟩,⟨(R u6 Z650 6),Z1462,Z2377,Z3386⟩,⟨Z849,(R u96 Z1634 96),(R (R Z2563 u52 52) u58 58),Z3735⟩,⟨Z1045,(R u6 Z1924 6),Z2788,(R (R Z4022 u43 43) u107 107)⟩⟩,⟨⟨(R Z472 u66 66),Z1306,Z2283,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z691 7),Z1499,Z2418,Z3472⟩,⟨Z886,(R u36 Z1695 36),(R u51 Z2610 51),Z3784⟩,⟨(R u70 Z1089 70),(R u7 Z1971 7),(R u51 Z2824 51),Z4045⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438535 ok2438535)
