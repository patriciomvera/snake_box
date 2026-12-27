import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195179) (lf 286739) (lf 286739)) (node (lf 129205167038635) (lf 139654889193596) (lf 129205167038635) (lf 129205167038635)) (lf 13356277955) (lf 1117024664621465768)) (node (node (lf 954862087519248530) (lf 3162463) (lf 954862087519248530) (lf 954862087519248530)) (lf 11216124835161333661736) (lf 15906513101) (lf 69826572574799)) (node (node (lf 4228112407) (lf 3506557) (lf 4228112407) (lf 4228112407)) (lf 66524279021593) (lf 14430027926) (lf 203416228479026)) (node (node (lf 99517413499043) (lf 116560715481146) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971869) (lf 15772459235) (lf 9482770506747171700928))) (node (node (node (lf 1417373) (lf 3440955) (lf 1417373) (lf 1417373)) (lf 4094042157) (lf 11953940565911115702338) (lf 1941613)) (node (node (lf 10330428900450345598996) (lf 3424613) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3557187619) (lf 6510223439) (lf 132507192058063)) (node (node (lf 53330676293657) (lf 123155503644696) (lf 53330676293657) (lf 53330676293657)) (lf 1116998273120665752) (lf 53332555767885) (lf 136904768684216)) (node (node (lf 1324114368627269666) (lf 131954281152576) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 11732696719070832476190) (lf 13134568224772871192612) (lf 3547567))) (node (node (node (lf 3422740499) (lf 3547567) (lf 3422740499) (lf 3422740499)) (lf 1433647) (lf 12027736550504854511682) (lf 68726792429613)) (node (node (lf 7969714099905612644488) (lf 3309933) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538930286629) (lf 5839151171) (lf 9372022478413690945710)) (node (node (lf 2885984291) (lf 126455112319016) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 12913153249393488019486) (lf 69826438225983)) (node (node (lf 10920688686960707141640) (lf 128657222615126) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 35738356260897) (lf 1892455) (lf 3326223))) (node (node (node (lf 46732801155093) (lf 3342673) (lf 46732801155093) (lf 46732801155093)) (lf 16040452267) (lf 1925325) (lf 139104396091565)) (node (node (lf 2214830101) (lf 3539315) (lf 2214830101) (lf 2214830101)) (lf 103915996881045) (lf 118761551593620) (lf 141303419347177)) (node (node (lf 12013887651) (lf 136351522422836) (lf 12013887651) (lf 12013887651)) (lf 95507501207548606221221916) (lf 140752589619360) (lf 141304358969569)) (node (node (lf 8560118009301034123428) (lf 138553766936676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744817) (lf 1071984270166769830) (lf 3277089)))) (node (node (node (node (lf 1597587) (lf 3211569) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 15235342531) (lf 61030211084331)) (node (node (lf 1252017190694215698) (lf 3342687) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 106114751783081) (lf 6376005711) (lf 61030076833839)) (node (node (lf 10805829783) (lf 3408255) (lf 10805829783) (lf 10805829783)) (lf 136902151184565) (lf 136904298930391) (lf 3080313)) (node (node (lf 125905692598437) (lf 126456320278586) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401632412) (lf 15504007363) (lf 9482761497348356702400))) (node (node (node (lf 385055) (lf 3277117) (lf 385055) (lf 385055)) (lf 7315365933) (lf 125908377247941) (lf 62129722712109)) (node (node (lf 88520954929301) (lf 3359079) (lf 88520954929301) (lf 88520954929301)) (lf 11289668610479358230546) (lf 7583965261) (lf 140203773485287)) (node (node (lf 106113677910173) (lf 131951596797976) (lf 106113677910173) (lf 106113677910173)) (lf 11584834534455804051498) (lf 68725987057693) (lf 208915598770268)) (node (node (lf 127005338427555) (lf 117661971955796) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117039) (lf 128108474425509) (lf 3227913))) (node (node (node (lf 1220755) (lf 3227973) (lf 1220755) (lf 1220755)) (lf 3154468903) (lf 117661570228418) (lf 139104396091627)) (node (node (lf 7969822190145161560200) (lf 3309935) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464596172608782372) (lf 51132995625029) (lf 62129856716849)) (node (node (lf 3422871587) (lf 138549740404776) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 53332690051153) (lf 1720444884026638398)) (node (node (lf 97318121824421) (lf 139652339056726) (lf 97318121824421) (lf 97318121824421)) (lf 35738221944865) (lf 1612345298024710182) (lf 3227925))) (node (node (node (lf 10182981059645553156114) (lf 3391829) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 8781505959783715651750) (lf 128656686547138) (lf 9298240007368016167084)) (node (node (lf 6241361941) (lf 3424633) (lf 6241361941) (lf 6241361941)) (lf 846776247694688404) (lf 52232641470535) (lf 141303419314385)) (node (node (lf 55528088969251) (lf 1572928) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472891) (lf 1859683) (lf 141304358772929)) (node (node (lf 8560118009301034107016) (lf 136354877866086) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728417) (lf 128108608659625) (lf 3178789)))) (node (node (node (node (lf 2751668233) (lf 3391797) (lf 2751668233) (lf 2751668233)) (lf 1053944578930204834) (lf 6778560579) (lf 13355938164705535475754)) (node (node (lf 118208171532435) (lf 3473761) (lf 118208171532435) (lf 118208171532435)) (lf 132503030833321) (lf 7449862223) (lf 69826438291503)) (node (node (lf 12819095703) (lf 3539327) (lf 12819095703) (lf 12819095703)) (lf 106115288604825) (lf 123709622493337) (lf 25233924152)) (node (node (lf 1026915284316102818) (lf 138550948364346) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738356244527) (lf 8634112179769926238370) (lf 3219847))) (node (node (node (lf 1433759) (lf 3309887) (lf 1433759) (lf 1433759)) (lf 15906218155) (lf 5302181955) (lf 68726792478797)) (node (node (lf 119307280507017) (lf 3506535) (lf 119307280507017) (lf 119307280507017)) (lf 12550824099) (lf 132505178595533) (lf 140203773485231)) (node (node (lf 123705863938201) (lf 98967321215016) (lf 123705863938201) (lf 123705863938201)) (lf 1414163272303001642) (lf 12839492374438441746460) (lf 1711436585126035516)) (node (node (lf 126455515504802) (lf 128657088397396) (lf 126455515504802) (lf 126455515504802)) (lf 864796144299262110) (lf 130307766132901) (lf 3260685))) (node (node (node (lf 1466515) (lf 3375433) (lf 1466515) (lf 1466515)) (lf 7449468967) (lf 180325276237892) (lf 130307900350669)) (node (node (lf 1286291) (lf 3457393) (lf 1286291) (lf 1286291)) (lf 11363464596172608667668) (lf 1531274456545771540) (lf 1657386792661942320)) (node (node (lf 87650737709102135901454371) (lf 105565196386356) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860061) (lf 1585320401457348688) (lf 17181958334)) (node (node (lf 97318121824393) (lf 131956428636256) (lf 97318121824393) (lf 97318121824393)) (lf 11806208975238511067168) (lf 131407277777095) (lf 3375385))) (node (node (node (lf 117108525670547) (lf 3359063) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446959) (lf 7315529805) (lf 9298240007367613317292)) (node (node (lf 1548445) (lf 3539321) (lf 1548445) (lf 1548445)) (lf 35737953542169) (lf 1540282755446358038) (lf 9445818464107210014896)) (node (node (lf 55528894308389) (lf 1867876) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021037) (lf 6778806307) (lf 141304224686305)) (node (node (lf 58827831861283) (lf 136355146301546) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545760) (lf 136905372803301) (lf 3227943)))) (node (node (node (node (lf 368669) (lf 3522869) (lf 368669) (lf 368669)) (lf 3020251173) (lf 5704884293) (lf 16040960235)) (node (node (lf 18143619768341) (lf 3195235) (lf 18143619768341) (lf 18143619768341)) (lf 1080961229026328744) (lf 1695943) (lf 140203907735787)) (node (node (lf 53330676293663) (lf 102264782405656) (lf 53330676293663) (lf 53330676293663)) (lf 864792845361676440) (lf 1008925627905638552) (lf 136904835801273)) (node (node (lf 56627600613411) (lf 123158187999296) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956063) (lf 59930162274341) (lf 3416479))) (node (node (node (lf 1204243) (lf 3440961) (lf 1204243) (lf 1204243)) (lf 12684992677) (lf 6912860231) (lf 62129722662957)) (node (node (lf 119307817394325) (lf 3457387) (lf 119307817394325) (lf 119307817394325)) (lf 33538930286643) (lf 131955422773452) (lf 9372026984762366017710)) (node (node (lf 1008894837821505688) (lf 116559507521576) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 12685107371) (lf 69825498701903) (lf 140754468831420)) (node (node (lf 31339370061861) (lf 139652204838996) (lf 31339370061861) (lf 31339370061861)) (lf 1144019321196232862) (lf 1062977070778040484) (lf 3211535))) (node (node (node (lf 29139004465171) (lf 3490121) (lf 29139004465171) (lf 29139004465171)) (lf 12819243183) (lf 180325276221448) (lf 139104396091621)) (node (node (lf 1532063) (lf 3391859) (lf 1532063) (lf 1532063)) (lf 103915996995749) (lf 119311307415701) (lf 132507192107217)) (node (node (lf 15235063971) (lf 125356405981236) (lf 15235063971) (lf 15235063971)) (lf 68723839311917) (lf 123709622460577) (lf 141304359002353)) (node (node (lf 101716705222821) (lf 126459138850916) (lf 101716705222821) (lf 101716705222821)) (lf 106115691389105) (lf 131407143297191) (lf 3490073))) (node (node (node (lf 117110136316053) (lf 3490135) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446953) (lf 1712333) (lf 62129856929839)) (node (node (lf 1302559) (lf 3391869) (lf 1302559) (lf 1302559)) (lf 66524279119897) (lf 14497276102) (lf 9445818463007429755056)) (node (node (lf 10773348927599370608674) (lf 2031736) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 139101174472885) (lf 7181459523) (lf 141303956250817)) (node (node (lf 96218878664867) (lf 138554572243056) (lf 96218878664867) (lf 96218878664867)) (lf 4765294659) (lf 1117024664621465828) (lf 3457321))))) (node (node (node (node (node (lf 548899) (lf 3244331) (lf 548899) (lf 548899)) (lf 102816082649251) (lf 1614019) (lf 1117024664621449384)) (node (node (lf 1237015) (lf 3211615) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 15906480325) (lf 69826572574767)) (node (node (lf 6375596055) (lf 3539325) (lf 6375596055) (lf 6375596055)) (lf 11511308769138242289688) (lf 123709622509781) (lf 1859763)) (node (node (lf 125905692565667) (lf 117660227125306) (lf 125905692565667) (lf 125905692565667)) (lf 7084401006900703232156) (lf 15369789635) (lf 9482770506747171569856))) (node (node (node (lf 1679517) (lf 3506491) (lf 1679517) (lf 1679517)) (lf 7315267629) (lf 117111747289283) (lf 62129722712165)) (node (node (lf 10330428896601853558792) (lf 3457381) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3557187603) (lf 7583965263) (lf 132507192058031)) (node (node (lf 10625612834976808796184) (lf 125354526933016) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1531963) (lf 68725987057749) (lf 1153058409375531192)) (node (node (lf 96218610196643) (lf 136352327729216) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405487) (lf 1603340847750348836) (lf 3383707))) (node (node (node (lf 5570224147) (lf 3391811) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 127007486173379) (lf 110016382146554406048989228)) (node (node (lf 7969822190145161576596) (lf 3342701) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538930286613) (lf 5839151123) (lf 1974385)) (node (node (lf 3422855203) (lf 128654135607336) (lf 3422855203) (lf 3422855203)) (lf 35738222026805) (lf 12913288357932668928030) (lf 210015244632158)) (node (node (lf 10920724715757726105608) (lf 131955757547606) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 35738356228129) (lf 61029808365639) (lf 3490067))) (node (node (node (lf 46732801187861) (lf 3195219) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 1695939) (lf 139104127590605)) (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (lf 846777897163571364) (lf 14295793812) (lf 132507057856721)) (node (node (lf 8338730055520019054755) (lf 138550545711156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557187765) (lf 140752589553824) (lf 141304358969537)) (node (node (lf 8560081976655523119240) (lf 139653278580836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728441) (lf 1071983720075411622) (lf 3293473)))) (node (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 1859779) (lf 59930565173291)) (node (node (lf 1252047977422446610) (lf 3375457) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 132503030849705) (lf 7449747535) (lf 69826438324303)) (node (node (lf 12819112095) (lf 3441023) (lf 12819112095) (lf 12819112095)) (lf 101716973658265) (lf 123709622509721) (lf 25233924152)) (node (node (lf 125906229469349) (lf 128655343566906) (lf 125906229469349) (lf 125906229469349)) (lf 9298010295745849426076) (lf 15504007331) (lf 3162371))) (node (node (node (lf 647199) (lf 3162431) (lf 647199) (lf 647199)) (lf 11879686315) (lf 116561924366530) (lf 68726792478821)) (node (node (lf 119307280507029) (lf 3408231) (lf 119307280507029) (lf 119307280507029)) (lf 12550840499) (lf 62128917192781) (lf 131407411994831)) (node (node (lf 106113677910169) (lf 136349643374616) (lf 106113677910169) (lf 106113677910169)) (lf 11584834534455804051498) (lf 68725718556749) (lf 208915598770236)) (node (node (lf 95668787273890) (lf 123159530176596) (lf 95668787273890) (lf 95668787273890)) (lf 140200686117023) (lf 130307497681093) (lf 3178765))) (node (node (node (lf 12013707411) (lf 3162439) (lf 12013707411) (lf 12013707411)) (lf 4228243499) (lf 126457663250626) (lf 132507057873101)) (node (node (lf 10671595667) (lf 3375473) (lf 10671595667) (lf 10671595667)) (lf 11363464596172608782356) (lf 51132995624981) (lf 1657386792662171728)) (node (node (lf 6644097059) (lf 139649252048936) (lf 6644097059) (lf 6644097059)) (lf 33539064504349) (lf 53332690051105) (lf 1720444884026638398)) (node (node (lf 101716168335525) (lf 125359358771296) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238779568176) (lf 1612349146650951718) (lf 3277077))) (node (node (node (lf 99516071190675) (lf 3424597) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 1679437) (lf 8855504637150434525356)) (node (node (lf 6241624093) (lf 3449251) (lf 6241624093) (lf 6241624093)) (lf 846777897163456660) (lf 52232641470487) (lf 141303419314353)) (node (node (lf 55528894275619) (lf 1736788) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665325) (lf 6913040483) (lf 141304224751857)) (node (node (lf 1400875) (lf 138553901154406) (lf 1400875) (lf 1400875)) (lf 141300197695649) (lf 136905372803303) (lf 3195173)))) (node (node (node (node (lf 145138219417609) (lf 3424565) (lf 145138219417609) (lf 145138219417609)) (lf 1053944579064422562) (lf 46734412128323) (lf 1630363545496281130)) (node (node (lf 86871620378770) (lf 3490145) (lf 86871620378770) (lf 86871620378770)) (lf 132504104607917) (lf 1712335) (lf 110620845065368920025317422)) (node (node (lf 1318945) (lf 92369177608216) (lf 1318945) (lf 1318945)) (lf 136902151184553) (lf 136903762026649) (lf 141303956185305)) (node (node (lf 1026919682362613922) (lf 139650460008506) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 35738356244511) (lf 1876069) (lf 3227907))) (node (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (lf 11879686309) (lf 5839052867) (lf 68726792478765)) (node (node (lf 119309428007063) (lf 3359083) (lf 119309428007063) (lf 119309428007063)) (lf 12550824083) (lf 132506252353743) (lf 140203773452495)) (node (node (lf 123708011454621) (lf 1376296) (lf 123708011454621) (lf 123708011454621)) (lf 1414164371814629418) (lf 53332690001999) (lf 141304224653501)) (node (node (lf 1384489) (lf 131955623329876) (lf 1384489) (lf 1384489)) (lf 1144019871287689390) (lf 128108474179749) (lf 3293453))) (node (node (node (lf 1220629) (lf 3408201) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 1477224662940811272) (lf 130307900350637)) (node (node (lf 1532061) (lf 3482023) (lf 1532061) (lf 1532061)) (lf 103916265447603) (lf 1531270608053633044) (lf 1657386792527724592)) (node (node (lf 11208532131) (lf 116560312827956) (lf 11208532131) (lf 11208532131)) (lf 35738221977645) (lf 1585320401457348640) (lf 140754603065534)) (node (node (lf 128104984289447) (lf 136354475212896) (lf 128104984289447) (lf 128104984289447)) (lf 11806208974138999439392) (lf 128108608413863) (lf 3408153))) (node (node (node (lf 117110136283283) (lf 3408215) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605737) (lf 6241755205) (lf 1957999)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (lf 66524816023605) (lf 1540278906820018198) (lf 8892402629997261095088)) (node (node (lf 55528894341157) (lf 1884262) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 7181492323) (lf 141304224686273)) (node (node (lf 10994520702001000833058) (lf 138554169589866) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595480224) (lf 132506789388457) (lf 3309863)))) (node (node (node (node (lf 630813) (lf 3277113) (lf 630813) (lf 630813)) (lf 4094009387) (lf 6778626117) (lf 15906726059)) (node (node (lf 13745439023113) (lf 3309923) (lf 13745439023113) (lf 13745439023113)) (lf 1080969475564880044) (lf 1958095) (lf 132507192090831)) (node (node (lf 35736342732825) (lf 105563317338136) (lf 35736342732825) (lf 35736342732825)) (lf 1116998273120764072) (lf 1117012018962530456) (lf 140754200363224)) (node (node (lf 56628003282983) (lf 125357211287616) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705583) (lf 1603340847750594628) (lf 3449251))) (node (node (node (lf 1543675923) (lf 3473729) (lf 1543675923) (lf 1543675923)) (lf 15906218149) (lf 6912925767) (lf 68727060930637)) (node (node (lf 119307280490633) (lf 3178861) (lf 119307280490633) (lf 119307280490633)) (lf 33538661834789) (lf 5839167571) (lf 8855513644349823500462)) (node (node (lf 1008911880453079196) (lf 117659019165736) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 12819325107) (lf 69825498701855) (lf 16980476092)) (node (node (lf 26940786647049) (lf 123159664394326) (lf 26940786647049) (lf 26940786647049)) (lf 1581121) (lf 1044961022799544484) (lf 3244303))) (node (node (node (lf 46732801122323) (lf 3539273) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 1695949) (lf 132507057823949)) (node (node (lf 1532051) (lf 3424627) (lf 1532051) (lf 1532051)) (lf 103915996995733) (lf 14497259716) (lf 141303419363561)) (node (node (lf 11476983971) (lf 126455917625396) (lf 11476983971) (lf 11476983971)) (lf 68723839311901) (lf 141302345441441) (lf 141304359002337)) (node (node (lf 128104984289445) (lf 128658162139236) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389089) (lf 1071984270166999238) (lf 3178785))) (node (node (node (lf 117110136348821) (lf 3195229) (lf 117110136348821) (lf 117110136348821)) (lf 11215908654132681343016) (lf 1679557) (lf 69826572574823)) (node (node (lf 2214846487) (lf 3416479) (lf 2214846487) (lf 2214846487)) (lf 35737953443865) (lf 118761685827734) (lf 811091)) (node (node (lf 95119098552483) (lf 2064508) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472877) (lf 7181459491) (lf 141303956119745)) (node (node (lf 102816082665643) (lf 139654083887216) (lf 102816082665643) (lf 102816082665643)) (lf 5570601027) (lf 9150666052579048063144) (lf 3506473))))) (node (node (node (node (node (lf 141841429446674) (lf 3309867) (lf 141841429446674) (lf 141841429446674)) (lf 129204361715875) (lf 15235326147) (lf 1925227)) (node (node (lf 47830433718291) (lf 3277151) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783085) (lf 1695823) (lf 69826438324327)) (node (node (lf 6375858207) (lf 3359103) (lf 6375858207) (lf 6375858207)) (lf 106115288703145) (lf 136903762043093) (lf 1851570)) (node (node (lf 125906229436579) (lf 123157785346106) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697964) (lf 15369789603) (lf 9482770506746634698944))) (node (node (node (lf 1679533) (lf 3522875) (lf 1679533) (lf 1679533)) (lf 4094009381) (lf 125907840311491) (lf 68727060930667)) (node (node (lf 10330428900450345598984) (lf 3506533) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3959840803) (lf 62128917192783) (lf 140203907735759)) (node (node (lf 10625756950164884652056) (lf 126454038577176) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 34638710399019) (lf 53332555767837) (lf 2072701)) (node (node (lf 127004935774371) (lf 138551351017536) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405471) (lf 130307766132963) (lf 3178761))) (node (node (node (lf 10109185075051545919507) (lf 3457347) (lf 10109185075051545919507) (lf 10109185075051545919507)) (lf 4228259887) (lf 127008023044291) (lf 110016824881924623630434348)) (node (node (lf 7969822186296669536392) (lf 3162479) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638464533) (lf 12470386349580669698066) (lf 62129856946257)) (node (node (lf 6644080675) (lf 131952670539816) (lf 6644080675) (lf 6644080675)) (lf 35738222026797) (lf 12913288357382309134366) (lf 210015244632126)) (node (node (lf 10920724719606218145800) (lf 136353804124246) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 35738356162593) (lf 1612349146651181126) (lf 3178773))) (node (node (node (lf 10182836931263069331474) (lf 3277139) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 16040452263) (lf 1925327) (lf 139104127590573)) (node (node (lf 6241394717) (lf 3375481) (lf 6241394717) (lf 6241394717)) (lf 846777897163571348) (lf 118761551593620) (lf 141303419347153)) (node (node (lf 1351717) (lf 139650057355316) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 1153045214162190496) (lf 141304358904033)) (node (node (lf 8560118005452542083208) (lf 128658296356966) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557105825) (lf 132506789404901) (lf 3359011)))) (node (node (node (node (lf 13020446866) (lf 3227955) (lf 13020446866) (lf 13020446866)) (lf 1053937981860438178) (lf 1613893) (lf 61030076801067)) (node (node (lf 118207768879251) (lf 3408225) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607919) (lf 6375989319) (lf 69826438324271)) (node (node (lf 1302679) (lf 3473791) (lf 1302679) (lf 1302679)) (lf 136901614280873) (lf 136903762043033) (lf 25233924152)) (node (node (lf 125906229502117) (lf 131953878499386) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808193998979228) (lf 15772442819) (lf 3187075))) (node (node (node (lf 647215) (lf 3211583) (lf 647215) (lf 647215)) (lf 11611234469) (lf 125358017388738) (lf 59930565189709)) (node (node (lf 101715631349911) (lf 3424615) (lf 101715631349911) (lf 101715631349911)) (lf 12148170915) (lf 7584096337) (lf 131407411994799)) (node (node (lf 123708011454623) (lf 138548666662936) (lf 123708011454623) (lf 123708011454623)) (lf 1414164371881812018) (lf 68725718556701) (lf 208915598639164)) (node (node (lf 126455112851618) (lf 125358553464916) (lf 126455112851618) (lf 126455112851618)) (lf 140200551866543) (lf 125909316706469) (lf 3195149))) (node (node (node (lf 1237139) (lf 3211591) (lf 1237139) (lf 1237139)) (lf 7449468971) (lf 5436399685) (lf 132507057873069)) (node (node (lf 1302685) (lf 3408241) (lf 1302685) (lf 1302685)) (lf 11363446580124630417428) (lf 46734814781461) (lf 1657386792662171696)) (node (node (lf 3422904355) (lf 1474612) (lf 3422904355) (lf 3422904355)) (lf 68723570860085) (lf 53332689952801) (lf 17181958382)) (node (node (lf 128104447402149) (lf 126458870415456) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238779568160) (lf 13208364209366475784230) (lf 3211543))) (node (node (node (lf 117108257235091) (lf 3473749) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622121) (lf 5436448837) (lf 9298240007368015970476)) (node (node (lf 1319069) (lf 3473785) (lf 1319069) (lf 1319069)) (lf 1515577) (lf 52232641372183) (lf 132506789224625)) (node (node (lf 29140078370853) (lf 1753174) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 7181475939) (lf 141304224751841)) (node (node (lf 32438613270563) (lf 139653412798566) (lf 32438613270563) (lf 32438613270563)) (lf 7121298999747529801888) (lf 132506789404841) (lf 3227941)))) (node (node (node (node (lf 1245321) (lf 3473717) (lf 1245321) (lf 1245321)) (lf 1417261) (lf 55530505150531) (lf 1630362445917470762)) (node (node (lf 117658348609682) (lf 3514795) (lf 117658348609682) (lf 117658348609682)) (lf 132504104607913) (lf 14027448519) (lf 110621361578709332567638062)) (node (node (lf 35736342749209) (lf 98966247473176) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184537) (lf 136904298930329) (lf 141303956185273)) (node (node (lf 1026919682631049378) (lf 116561118134336) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823350956091) (lf 59930162520101) (lf 3285391))) (node (node (node (lf 1695919) (lf 3375425) (lf 1695919) (lf 1695919)) (lf 12685025453) (lf 6912794691) (lf 68727060930661)) (node (node (lf 88520954912905) (lf 3391851) (lf 88520954912905) (lf 88520954912905)) (lf 837768498751226002) (lf 132506252353741) (lf 140203773452463)) (node (node (lf 123708011454617) (lf 102265856147496) (lf 123708011454617) (lf 123708011454617)) (lf 12819341499) (lf 69825498701911) (lf 17181941996)) (node (node (lf 26940786663461) (lf 136353669906516) (lf 26940786663461) (lf 26940786663461)) (lf 1144019871287689374) (lf 130307497435301) (lf 3326221))) (node (node (node (lf 29138736029715) (lf 3424585) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 180324605132808) (lf 139104127639757)) (node (node (lf 12550660243) (lf 3506545) (lf 12550660243) (lf 12550660243)) (lf 101716973740197) (lf 12544200348022960848916) (lf 132507192107241)) (node (node (lf 11476967587) (lf 117659824472116) (lf 11476967587) (lf 11476967587)) (lf 35738221977629) (lf 1585320401457250336) (lf 17114710206)) (node (node (lf 128105521160359) (lf 138553498501216) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421857) (lf 131407143526599) (lf 3424537))) (node (node (node (lf 99516339658901) (lf 3424599) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 7315497029) (lf 62129856929895)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (lf 31339638497305) (lf 1540282755446259734) (lf 9445818464107209818288)) (node (node (lf 10773132750418941878306) (lf 1917034) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115557138605) (lf 6913024067) (lf 141304224555201)) (node (node (lf 10994736874783114616866) (lf 139653681234026) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933327044768) (lf 136904835899561) (lf 3408169)))) (node (node (node (node (lf 630829) (lf 3359035) (lf 630829) (lf 630829)) (lf 7315234859) (lf 6778691653) (lf 16040943787)) (node (node (lf 18143619751945) (lf 3375461) (lf 18143619751945) (lf 18143619751945)) (lf 1466419) (lf 16040714439) (lf 132507192090799)) (node (node (lf 53328528777241) (lf 116558433779736) (lf 53328528777241) (lf 53328528777241)) (lf 1116998273120764056) (lf 1117015867454570648) (lf 140754200363192)) (node (node (lf 56628003266595) (lf 126456722931776) (lf 56628003266595) (lf 56628003266595)) (lf 69823216705567) (lf 1603340847750594596) (lf 3482023))) (node (node (node (lf 3422724115) (lf 3506497) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 56630687883331) (lf 68727060930605)) (node (node (lf 119309428007061) (lf 3195245) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834773) (lf 5704933443) (lf 9372026984762365821102)) (node (node (lf 1335331) (lf 123156577386536) (lf 1335331) (lf 1335331)) (lf 12550824107) (lf 69825364418639) (lf 140754468831420)) (node (node (lf 31338833158153) (lf 125358687682646) (lf 31338833158153) (lf 31338833158153)) (lf 35738356260921) (lf 1062975421309026468) (lf 3260687))) (node (node (node (lf 29139004497941) (lf 3178833) (lf 29139004497941) (lf 29139004497941)) (lf 11745452199) (lf 1679555) (lf 132507057823917)) (node (node (lf 102265185861778) (lf 3473779) (lf 102265185861778) (lf 102265185861778)) (lf 99517816152213) (lf 118761551593620) (lf 132507192074449)) (node (node (lf 12013854883) (lf 128654940913716) (lf 12013854883) (lf 12013854883)) (lf 68723570810925) (lf 140752589619408) (lf 141304359002305)) (node (node (lf 128105521225897) (lf 131956697071716) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744825) (lf 1071984270166999206) (lf 3211553))) (node (node (node (lf 810733705035423890) (lf 3277149) (lf 810733705035423890) (lf 810733705035423890)) (lf 11216124826914795126824) (lf 1941709) (lf 62129856897103)) (node (node (lf 4228128799) (lf 3441021) (lf 4228128799) (lf 4228128799)) (lf 66524816023593) (lf 14497276054) (lf 811059)) (node (node (lf 99517145063587) (lf 2080894) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472861) (lf 106993846205060452603936802) (lf 141303419248833)) (node (node (lf 129204361732267) (lf 138555109113976) (lf 129204361732267) (lf 129204361732267)) (lf 6644342851) (lf 1080992019110461608) (lf 3522857))))) (node (node (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 1630403) (lf 61030211084387)) (node (node (lf 47830836387863) (lf 3318163) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849709) (lf 5436465223) (lf 61030076833871)) (node (node (lf 1319071) (lf 3383707) (lf 1319071) (lf 1319071)) (lf 106115288703129) (lf 119311441764505) (lf 2039929)) (node (node (lf 99517413531813) (lf 125356808634426) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401697948) (lf 15772475619) (lf 9482770504547611443392))) (node (node (node (lf 13691617436) (lf 3178813) (lf 13691617436) (lf 13691617436)) (lf 7315234853) (lf 125908377182403) (lf 62129722712141)) (node (node (lf 10330428900450345582600) (lf 3539301) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3959840787) (lf 6510223437) (lf 140203907735727)) (node (node (lf 10625756967207516225564) (lf 128653061865496) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 34638576115755) (lf 68725987057741) (lf 68726792364093)) (node (node (lf 127005338443943) (lf 139650862661696) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117051) (lf 128108474425541) (lf 3211529))) (node (node (node (lf 10134659219) (lf 3195205) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 127008023109831) (lf 132507057873125)) (node (node (lf 7969822190145161576584) (lf 3285391) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661720085) (lf 1744981) (lf 62129856946225)) (node (node (lf 2886000675) (lf 136350717116456) (lf 2886000675) (lf 2886000675)) (lf 68723839311931) (lf 1843297) (lf 210015244501054)) (node (node (lf 10920724719606218129416) (lf 138552827412566) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 35738222010401) (lf 1612349146651181094) (lf 3195157))) (node (node (node (lf 10182981046451145187346) (lf 3375445) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040583343) (lf 1925315) (lf 9298240007368016167116)) (node (node (lf 4093878293) (lf 3408249) (lf 4093878293) (lf 4093878293)) (lf 828761849185206420) (lf 1761367) (lf 141303419347121)) (node (node (lf 29139809902627) (lf 1523770) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187741) (lf 1153045214162190496) (lf 141304358904001)) (node (node (lf 8560118009301034123400) (lf 131956831289446) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728433) (lf 136904835916005) (lf 3424547)))) (node (node (node (node (lf 1122313) (lf 3375413) (lf 1122313) (lf 1122313)) (lf 1053944579064430763) (lf 5704818755) (lf 1630363545496281186)) (node (node (lf 118208171548823) (lf 3440993) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766697) (lf 7449731143) (lf 69826438291535)) (node (node (lf 1564831) (lf 3506559) (lf 1564831) (lf 1564831)) (lf 136901614280857) (lf 136904298930389) (lf 25233924152)) (node (node (lf 810742502202319010) (lf 136351925076026) (lf 810742502202319010) (lf 810742502202319010)) (lf 1564735) (lf 15772442787) (lf 3195139))) (node (node (node (lf 148439304618014) (lf 3277119) (lf 148439304618014) (lf 148439304618014)) (lf 12684992683) (lf 1630279) (lf 59930565189677)) (node (node (lf 119307817394327) (lf 3457383) (lf 119307817394327) (lf 119307817394327)) (lf 12148170899) (lf 12396716473473078771788) (lf 140203773485263)) (node (node (lf 106113677893785) (lf 139648178307096) (lf 106113677893785) (lf 106113677893785)) (lf 1414164371881812010) (lf 12839366271999003951132) (lf 1711436585126035516)) (node (node (lf 126455515512999) (lf 126458065109076) (lf 126455515512999) (lf 126455515512999)) (lf 140200551866527) (lf 130307766132933) (lf 3244301))) (node (node (node (lf 12013723795) (lf 3227975) (lf 12013723795) (lf 12013723795)) (lf 4228243495) (lf 5436383241) (lf 139104127639781)) (node (node (lf 12550643859) (lf 3441009) (lf 12550643859) (lf 12550643859)) (lf 11363464594523139899412) (lf 1531274456545771588) (lf 13577312605488510795824)) (node (node (lf 6644129827) (lf 102266661453876) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 53332555735073) (lf 140754603065534)) (node (node (lf 101716705222823) (lf 128657893703776) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238779502624) (lf 131407277777123) (lf 3277079))) (node (node (node (lf 99516339626131) (lf 3490133) (lf 99516339626131) (lf 99516339626131)) (lf 62125695688745) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 1286293) (lf 3506553) (lf 1286293) (lf 1286293)) (lf 35737953542185) (lf 1540282755446358086) (lf 9445818464107210014928)) (node (node (lf 55528357437477) (lf 1835104) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021045) (lf 6778806339) (lf 141304224751809)) (node (node (lf 58827831894059) (lf 131957099724906) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595545776) (lf 136904835915945) (lf 3309861)))) (node (node (node (node (lf 1376393) (lf 3506485) (lf 1376393) (lf 1376393)) (lf 3288703019) (lf 55531042021443) (lf 1630363545429098538)) (node (node (lf 1253401) (lf 3539297) (lf 1253401) (lf 1253401)) (lf 864788446912544936) (lf 16040730831) (lf 132507192090855)) (node (node (lf 53328528793625) (lf 1245208) (lf 53328528793625) (lf 53328528793625)) (lf 136901614182553) (lf 1117015867454570708) (lf 141303956054201)) (node (node (lf 1368103) (lf 117660629778496) (lf 1368103) (lf 1368103)) (lf 69823350956079) (lf 55531981545509) (lf 3350935))) (node (node (node (lf 13825851550) (lf 3408193) (lf 13825851550) (lf 13825851550)) (lf 15906250925) (lf 5839118407) (lf 62129722662989)) (node (node (lf 101715631349909) (lf 3441003) (lf 101715631349909) (lf 101715631349909)) (lf 1482805) (lf 123159329751244) (lf 9372026984762366017742)) (node (node (lf 864779649745649816) (lf 105564391079976) (lf 864779649745649816) (lf 864779649745649816)) (lf 12685107379) (lf 53332690001951) (lf 17181941948)) (node (node (lf 31338833174565) (lf 138552693194836) (lf 31338833174565) (lf 31338833174565)) (lf 1144019871287591070) (lf 1062977070778040516) (lf 3162383))) (node (node (node (lf 46730922074131) (lf 3457353) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 180325276237832) (lf 139104127639725)) (node (node (lf 1302675) (lf 3359091) (lf 1302675) (lf 1302675)) (lf 101716973740181) (lf 1531274456545656852) (lf 141303419363565)) (node (node (lf 12013838499) (lf 123157382692916) (lf 12013838499) (lf 12013838499)) (lf 68723839311925) (lf 1585320401323032608) (lf 141304359002361)) (node (node (lf 128104447402121) (lf 139653010145376) (lf 128104447402121) (lf 128104447402121)) (lf 141300197744829) (lf 127008828350631) (lf 3473689))) (node (node (node (lf 117108525703317) (lf 3473751) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 7315628109) (lf 69826572574827)) (node (node (lf 12684861589) (lf 3375485) (lf 12684861589) (lf 12684861589)) (lf 66524279119913) (lf 12617996332616565440534) (lf 9445818464106941382832)) (node (node (lf 10773348923201055662114) (lf 1966192) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557138589) (lf 6913024035) (lf 141303956250849)) (node (node (lf 10994736881380318609451) (lf 136355548954736) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602263833815416992) (lf 136905372803241) (lf 3424553)))) (node (node (node (node (lf 147339658756124) (lf 3391803) (lf 147339658756124) (lf 147339658756124)) (lf 3288703013) (lf 55531042086981) (lf 1071986469458690218)) (node (node (lf 10330320810210796666888) (lf 3391845) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3959857203) (lf 1712209) (lf 140203907735783)) (node (node (lf 53330676293661) (lf 117657945423896) (lf 53330676293661) (lf 53330676293661)) (lf 1116994424494424216) (lf 1117015867454554264) (lf 140754200232120)) (node (node (lf 1324083581899038754) (lf 128655746220096) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 11732417495893935505438) (lf 1603336999258325028) (lf 3514795))) (node (node (node (lf 5570207763) (lf 3522881) (lf 5570207763) (lf 5570207763)) (lf 8707709976289488486564) (lf 56630687948871) (lf 68726792429645)) (node (node (lf 6789122479188201341064) (lf 3244397) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 29140480991253) (lf 5704933395) (lf 9372026984762097385646)) (node (node (lf 2617548835) (lf 125355600674856) (lf 2617548835) (lf 2617548835)) (lf 855787295844221098) (lf 69825364418591) (lf 2089087)) (node (node (lf 10920724719606218145828) (lf 126458199326806) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 35738356260913) (lf 1062977070777794724) (lf 3293455))) (node (node (node (lf 46731190542357) (lf 3211601) (lf 46731190542357) (lf 46731190542357)) (lf 12819226795) (lf 15772262595) (lf 139104396091597)) (node (node (lf 1286173) (lf 3506547) (lf 1286173) (lf 1286173)) (lf 103916265447573) (lf 14497259668) (lf 132507191877809)) (node (node (lf 15235080355) (lf 131953475846196) (lf 15235080355) (lf 15235080355)) (lf 68723570810909) (lf 123709555343520) (lf 141304358969585)) (node (node (lf 6789194545579406164104) (lf 136354743648356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691323553) (lf 1044962122311188646) (lf 3244321))) (node (node (node (lf 954848893111279762) (lf 3342685) (lf 954848893111279762) (lf 954848893111279762)) (lf 11216124835161333678124) (lf 14027432133) (lf 62129856897071)) (node (node (lf 6375612447) (lf 3473789) (lf 6375612447) (lf 6375612447)) (lf 66524816023577) (lf 118761685827734) (lf 679987)) (node (node (lf 125905424130211) (lf 105565599039546) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971885) (lf 15504023779) (lf 9482770506747171700960)) (node (node (lf 129204227498147) (lf 139654620758136) (lf 129204227498147) (lf 129204227498147)) (lf 11880144581317108465731) (lf 1117020816129425576) (lf 3162411))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8441f4c13920a1e8c44e859c98231a142e24c0f8a6a1d0a606c12100220bec0534c0b8b3628445f54c09836a1b32508ca111141301e25686ca980b12b43694c0388761722600c6850b8d2ffe20d859a97fb1044219845497f713043c54bf98ee21cd25fbc40d09c52fd6310873a97e714945f8c4bd097e28a25f7c56d0c5a107c2cd4bed8bd61dac38e4beb8c561caa5f4c56d0c46166a3c7c8f50f1d2f9e08f8a35946a00ba5f2cb6108a1287e21d84ad0d96232c4838a1e97c718ac50c4be180ba0b2a57dc06115f5288e51188a897bf0bcc14f834305911eae3d5801e97bb0d5c1798bdb97961cb2509ca1311d12f6625d8bd780c213425eac41d0b352f4e20e8b9d0b351e3617c870c8f171e343c54bd1887613ba5e7c70900c22f36477879f09a12f2e58788fc97930d5c3964bc780c20b2a5e2c59b142622825e1c62517831ca45cacb9511f12efe20e859b1146133a1c3c02f0d261efc44388c8870b0e1c01083848cc31dcc3304b49896a2d22027c04f01252b4e1be8ad2977b120423f85b697771a8c0d485dc976f2edc5dcc6630e692ede57987349713111c5c44bb5801611145d9c5db1763177c35181aa975f272c28489bc975b1a8c37b4ba98e6a198c3328ba8975715fc2dd46618e6a198432f8ba9804e2e9e1be8736974b0bd45d1c011014d2e8624d84930ded20461bc82e48feb1fd44084a798d4629e25cfc2f30e192e7652a870897370a3c0f44b99834607925cbc4d310d22e563cc8b9391ce1c225c8c747171f242c5c6cb130e112e2e4698856957b2af4384479d88aa215c3ce88ed0e112e2635085da970f18842db4b85958e239a5c1c30f0e3d2e0655c88f696ff1a6453747f591f61fd25bec53516722dee54f84ee96f323ac43a4b77920e21c25bac279038d2dce549889c96e300bc1cf882f8f7a231c4174b6f8ae62db621d85c496d716043824b69831617cc2c086470b712c862448b2095bf0c1456f488191e622025b3c2ab06c60b8a3e0c305052a0fb23cbc02f0f2e1f023cac7bd0f2a22142a04b65869a0cb25b1c4ad0aa92d86454890710a12d7e381861e96bb1bfc269479b90260cb43cd882096b7153c22c4b598802112a5abc36f0e752d5632d802696a70de439b47fd8f421ff25a8c68f0e851fde47587f6969f2b3c5484b4d8a721d225a5c37905c52d2632d86f8962f197c58b4b479422204a5a2ca1110d52d0e33d8b418ad6171259fc43b167b15ac2e44b3b8ad619ec2e34b398a6a1d1a59bc89f0fe92cd6359874c96671d0c598cab911152cbe58e87d2965b098c01b4b2b8f36223a594c5eb0e352c9e58e8836964b14e4591c5551643122c3a14b1f86121c7a58ec8fb10212c6e55287429633214c44fc8fb113d2c5e3308026962b23bc3ecc8950fb1173634285cc96271e6c4744b1191d223ac41c4b0f8f3623a43854b0d8e8e12443a24b0b8c6a2a3a584cb03101d2c1e277848f0e852c16340874296071e8c482874696030a541fa4aff85c216f23fcc7f907961e7441d4afd8852009a57dc4bb09a52be61a3872c95ef1e743fc4af58846136a579c665004d2bc62f78aef86261c72576c8e715d723ec47c4ae98a122b9e3bd871a95cb14143904ae386121c72570c79911552b7e14a83f695bb2a641644adb86860caa40cc7a110312b662848a9695af21a43cc8ad591ce1c32569c37b004d21be38788e711f62044166479f8f3e21ba568c76f0e3d2b3e26988a39146234c4364acd859a2b2e4378895102d2b264298ac791f621a2562cab910a12b0e18687209583292c40a4abf8cf61c4455ec7451577239455cc90712092ade3888ab58b8a2ace54988e4956329543874aaf91d223ac4674aad88721712555c56b0b3d2aa642b88d311d92a9655289048fe3238c3f84aa7865620763d1881c954b1e8c472870e8ff721643fd4aa38bce1c6a42cc79f10b12a8621f84ef0922171254fc87511d6242a54ec30915371de438e484f91c6213a54cc70f14a7294c4084a978eee1c6a54ac29f069a0b22549c90711512a4620e859e951f15ac2ce4a8d88521364545c2e915130ddc543c375004d2a1628284fc950716ec2dc84830cba009a540c5bb0b72120c2154a7f893a29c253ec56d0c46184253dc1a50bde177a53cc6a1006d29de2b6862b0c1d29d62b6862b1432183c539c8f71167241c4594a7184ce00da537c75f0e9929b62b6861694d711f4118802694d329743aa4a678b062982532c6751399298e23e873494c316140064a5f81b200da52ec3af075a00da52dc58b0e0929662c2870494af1a943ac874c94ab227c529c8fb11cd294638589d2915f234c4574a17942e0012527c05309a129361d7875494971e744514a49883a133a522ca4510e1291e2c38704948b1e8c4334a438b7a16dc2fa818e944f00140b98a2694830ac4159800c947f187c11e8a3d88fa009a51dc461004d28e606d800c946f1abc01b4a358f7228ce00f87918f221eb2518c265006d28be33a85c68f171e2c0024a2d80b628ae0318a29800a289e00f878b11e61eaa512c7570e99288e3d18a2191ca1c2250fc8a90b89287632b8655004d286e31a8a1986ae1caa50bc02f0f1e23d43dc4a158f7200ba509c72914231e6c47e4a0f91ae241c4724a0d834a177a505c2f312d128264b48a0785fa24ca502c96905e62532501c0ef004d) (q (ReplayFast.packedGroup 6 0x21e63ba8bb6906709546b6401f9066007a017c887005d1f8e44387e28f63231c3d84793918e1e4a154c8e30551001647180048fdb238c3f647c991c61f223d4c8e30f5115f647a857c8f7f23d43df486591ea22f2431c8f510f5200647a88008fd723d43f547c791ea1f1a415c8f310551ffe47987fe901b23ac406415191d60542420c8fb11b11ef647d87bc903f23ec40f47e7920e1f9a3dac9070f6920964208824808b22540224845912a21e21ffc8d307fd1c0647087009087237c380480d91b61c023f3c8d70e011f9646e87008afb22642be47c3913615f2262c86509891efe43184c487ff21141ff47bd90860ffa154c80d055105463f381508f6b1f940a840458f860112017c7bf005d1ec63de802e803f1ed400f47af8f5e007a3c9c7b1003d00163c98004999715ac6654ced8ad633b26acc5811ab135ce33a8b6e8b9b15cc2e64aef8bea2bba5ddc58b177529ee2c58a7a9a5f08b46974d7186122d9a666c47b199935be2fa87209adb08ac14d4d6b82420bc41e64d69804a0e326b3c01503ce07a40a981b09acb158c2ae81350a35358e48287449ac304bc1fb4d5f8de2125c37c4d5d86d21cda6adc44d0d952cc66078b310aa922e646988b891f323e43864d4d832e10bc2ef48b5954a303a409c8eb10251ee647d88b48f5b353c345802f0f7223d43d68d4d0c6618c400f4d598ca211ec2db48f991f2239a6abc64b0c9a009a6aac0e90e591ede3db802e9aa710ec6884d5188ae11641fc84209a9f14a41af872c9a9b1cac394835f06ba149c00f4d4b8a761d1a6a4c05d06be0b2a6a3c0e905951e563ca802e9a8b055419f47b3803e221c3d94d438df6166a5c6cb8d119d3506312872a9a7f156437c4d3d8de2120437b4c5b895a316c6074d3b8a1a1c7a686cd0d0d9534e62b589ac905f20bc017478f8f1e001269bc27b0f23007c3c8880896bf2d7c19f484991c6212269ac0530595211e47a884690eb23ac43a84f09a67188c4d84d31809203bc0404d2f82aa0652696c15d02b60cfa695c9050d9934a60b2819703c123e647d88f90e55349e35487549a4b1a143a14d2384120cfa690c2ab067d347e1358d1d832e077a68dc10701da04e2688cd110b8934662fb871c9a2f17d438e4d158c6a1caa689c6351a1d316636588a998b222a2688c6fb09e5343e3668d0d8e56342e57588cc9a130cfc0788a3e96ab00bc3db87a48cd319745aa46678cce00943344d07805e1edc403484b91e6212a682cc131855340e3a28d01872a25a267fc023004219aa67ec737047a03c45318026876b044454243b3876a00c41d94c3188761c2461884f4994f23f44478529194e1cb267dc53f0e8d33e637e8ca30e8933de2248495093a1bca67ac5330aaa33ce24384ee99e3008c012838299df12b433a86250d9533b63858ab30b9133ae4c58347133d33a624084b6977f15ac5df4ce78bee309246cc8d90e013396226855099c705fc2dc4ce18d4e0eb43a74cdf8be216fa66ec2350705336e14f896699b30bbc4b44cd78a0a137a560c1711582310a66ac1110a01334e0058c9099a315ac2b689e4966f2cdc0e14ccf853e2b8621d870115c217123dbc8f30f6d2b0656082c8999b100c2344ccb8b8a2dcc2cd48698e0221a42774cc98eaa1d341d38788918b23cc4624cc7805e02243de88c70f9d331614f82c89987133c451859e998310742288ac9099d32fe04c8c22997b1d7c38d4cbb8c561ca265cc2790da532de3b183b0996b18d420e872919672d14267486b91d621aa658c6a90e9913b62768456914323ac45047d591d61f52651cca3121932be3b1871e995b1de45944cab8ef22c7a654c63516863174394485591d62152653c0e30aa5329603982e4994722bc2e24ca180a2037264fc6750b89327600484450126140264dc56b0c6a2f5264cc41d09ad325e18883ec990b23ec6424c95895a04842ab4c938eb21a7c3a6487789de1714457887699230ad43824c8f91a220ea646cc390e85322e0d285dc90af234c42b845499130aac5b54c878bce1772642c8f90e51234646988d0990710ec640c4ad08a12e163848b85099d31fe157870498fb15fc0c585e90b7531ee1ca874498f310ec5a04c778c46307263ac67b087631ce5bd874298e317a42db47bb8f7600ba637c43b09e52ad655a870898db17942db4c6b9662154a449c895112531a6312872898cf2bb43984c658c6a166a631c1650b3931861a6872c98bf1c2c31a8a1298bb2a4c47b4c5b8d9624164828c59920e232a62bc079019131565c0874298a7284c3854c518cf6313e5c78742989b154c3968aeb1119312e33a85730b89312603982e8988f0f042a94c45863601e41904c4382e22a3a620c6210b3530fe61d88e90e1130f603082cc987712b42a84ae195c2236261cc90b115b23ac4564bcd82e20b245608a9090e32f3438747a3887612b427788710f46222c2a84c37800e00242c8486990e623ec46c479990d21e644468552965712ec21d8a45883a13bc52284ce91d32cac4744c3586821cb2619c279038930c65bb88e4985f09e43664c2d8976133a615c6770e8530a6339874c984f2e745484c25861a1c72611c4bb09a130865ce859c983f1c4452a859c941f12ec3808a0f0e1d30762b6859c9837011c2804c198eb21cd260bca9905a1305617f870e907f2f5420e8ace8f43) (ReplayFast.packedGroup 6 0x38746d58ea512dd3ab602d82ce9d530a7c1a68ea91c2a2c32755c81f06593aa614f834d0f6e3a9c630872b0a5614b43d58aa79bca0874553880e9d4f0a7c728ce5111ed3a1649e829f069a274c17b8e211396294447388e515d6207c55c872b06561d14310860903d619cc742861f139d3a962918c6111ee3a8e1a6829f1ca13a8603182ce9d3f018c74ec2cf09a2059c73e4e95897e016c2684dab9c3a3a546d5896e9d2722bc3f24b078a7a2c1a5bdc53d16f62d426d5c9331a023a4c17a852318c2245c480889311fa2de44358e990a6a12ec6d54e9b922e340474ccd3b12d93a5674a893d128e148c5ca8c609d2b0e6c74a89d305ee1c2c74bc2f7053e0d3447388e515d62c7440f8c610e56382c6628e35059611dc0b3805b09961eac3d780050fce1ffc2bc8e2c9d2b39cc749c52318c2240444988f7157223f4409886b07360e7414f834d198a38d46f282cb02ce016c2098e578a72395a209c7b708262852748c4a50aa13a3e4af867b12b53a364ae867712bd3a2e3db8a151c1a3a2c73e88709d17017c02b84138f56104c3c74e898ae215bc3c74e878a6a38e2742c57f0b022734741c685139d3a064e88677139d39fe7068bd71cfb12f425f878e96b7205c3ec879f102a2e2c5258061002210747358b5b174939ee2c085b89cf315fc6e084451501056e0ad820a9b470e746d14e779cbe2f7a731c70d11ce2c746f28e3511de224c4728ab902ce397c731839d07361d045924e3d868638f273ac4bb139139ce17b89789cb310742694b259cb2048c5924e71853e1c344738b1d059a01846f28e3511de224c4728ab911da2bdc3a287470a7614e473487b7142a1f6c3d58e0d024639be25385569cdb1f9c2b685710ad606843498275037d39ae20e84cf0df62a42734c24704a206fa732c24d14691f0e42084d307fa1f0a730c70d11ce2b1c7304e5f8e1a239455c87470a7214ec3a288e7163a38d440f8ac702ce0a7c72f881f158e05b40b38171053e14847068e090f662854420868d0d2209343e183fd06560b1c2694e5f9cbe399425e84cf1ccf0ff44204e65800a1eec12683329c87390c39c4e638e1a239c58e8e3511ca2ae456387430e8a14ec29c839b1cc31edc3dd8a150f56383420980051cbf12fc02d8870882712f420984ce9cbb20644788e5b8e1a25e272cc7db0fba1edc7068e579642154272ac44d0aa9394e3108ba70b3a15b450e89749ca320741964e4f883a168a726c67b1339392e4cf8c2b134139264cd8dff0be219ec4d04e4793ba19dc4ed4e45933e19dc4d04d3b862a34ea721c3410659390636686cb04de129271fc4bd0af2203271ec0611ad62c9c1654e3b8b1e07fc30f4e39897613c271bc34302320f3271ac29f069638ce03182ca8f7f1efc4204e31802207126f5c5bb0b6e054c6f54e2f900238b60fa83309c4b15fc3238e249c57160432985bc9c53004422c4e278afe38962f285b89c37386c4734e238c6e12ac3654db78ada1a346db4e2182e22a646624e1f82e2168a70eccfd12f5386e40f8e19853e0e5470bc343065933f667e87349c2b38441964e138d2e176a708c8251221383e4e6867b13a1383629285211465382e17b8de5853e3792266c2cd0df613342cf4e0982ce05b45f84acd85ea01845668bd69c0f12f425f878a9c0b14846f74e038e3e25a4700c315122d37fe4cd85e7133937f603089129bf7191400f88c29bf312b433b86ca9bef141438d4df58246155a6f9c19b0332285a6f8c50709b537be25385509bdb16ec2db8deb8476063a6f4c9471b9227da6f3c279079537961a48de382da0b226f0c1c7038a04fc0d0489984f222626efc2790da1377625689ee9bb7224c2a84dd9936230ac4d94b338cf62ccc61d4dd7881a05945d54dd58016054c5404dd3897631d26e8cb391ad6373e3d089109b9b15cc6e5c43b10ed372613c82ef0795371e18a87229b8b15cc342884112121d0a6e1c49d089137062bf85e70bb536fe13c8c049b7b15fc2db4dbb892a12da6dcc26f0da136de2ce8a150c5a28ca6dac39d073628d26d9c2f70e1536c62f5871c9b5f001440181f49b5b1e3c3e680889b53144c6d44dab89de154422684ce9b530c5438f4da78e6a1cdc6d2c37d1439368e1cd8cc69b43048c6cfc7930fc136762908d9b883e133a6ccc7db02452c261ca8b0911792c962a98b250a4228d26cbcd9705fa0bcc4984d97926e0bdc4a84d958e16364e49982f7129922f61a188bc9a130824684411d93a627dc49585530aa2047408b84a58956129451a4d9195da2faa6c7c07b06ee0b926c6c9330602245a6c5c9750c5625c26c4c3010022071a6c3c669004e10a42de4d8584c209940b14d838352178a600c573180136064b38d7f9a021d1a6bacd751afb27d431589e29af725dc61589749af327d44fd89ed1aef19d43074d7593ea2ed44f14d6d99a22ede315859a976b15b42cd48df91be27bc31589dc94cb163c483c2ad0e0923ee2c6870491eb16242ed48f394ca273a475c2ad0e0a056417148e385ca0bac156819091c324cc17d891691bf189431a89da91bb25c446b894c91a7001c15788d291b70d3431a88d7168e1caa46cc61f0b7a22560aa889491af05c454a48d380e6231e17382e50472064245ec29f05de226e0b882c89133048417d83d2912b08b40c7488782de2a3a43dc5891769))) (q (ReplayFast.packedGroup 6 0xbdc3b989b30d021c2c3d888e711de1f8458e88931c16397c6a3c34b1a8d397e09184a50aa92c9629289790e8e0e541cd839d1d5e2c923cdc79b12651f6e7068a148f37152429c853b053e1f6c17a879b136e26d47578db311ce23b470d889f163a207c468899517c21dcc4d98e5b0e8a0ccc55f86730cee1a0c0f589af136228542c388011466187c0fa84730c9e059c0a7859f1359396e3a08eed0d9637d623b8a328f370bd429c853b053e37d44fe8e5b0e8a38f44d1877313ee1a0c50a8e0d06921e6c6f24e5b9bea148429282f50a9214e43a08eed1dde38343b983491bca27dc40a880f04ea234440e8e5b0d9d1f6e3ed896a959b285440081f48fb725e429c8eaf1c1a3bb4566411d88621f6c4bc893312d6047477847db92661f6c4b589791beb14e429d8e8b0736397a3edc96b12f23bd43ed8acd85ee36cc4738b1d1cee398a3edc2f71b6623bc4498b130a7214ec1cd83951a0225ec3b987b71d4a25dc3ed84ab1be904763a3839507360e7417a811d136e26d44ca878d1d5e1dcc47388ef13662c744498be11d21047617a8747072a0e6c1ce8743053e3bec4fe89a30ee627dc3408eed023a0d240b68de5159a203c73e881d03da0cc208ec2f500c2025c08e888f10d6204c73f816705993bee3c68e8b11de224c72b4ef98c9e16f25f0c29f06962f8271ec29f1c79397e03082f5053e1e344738b1d1cbe0b32745c06105ea0a7c3c68eaf11ce2b1c58e82cd02ce3a2a77bc1eb0c3d3bc63a3839507360e747578ef5164b36cc4778893164939c63db8ef09cc70bdc7318e709deb0bdc3868a531c693abe17b8eae9de712946fa4ef18fb637d2777c7411a0536e63418db89ddb0e741cd8a149dd72c8424784569dd319044434ee7872a3b82218c43112993b963a3839b073a1cb439485511cae0d3c2388a349dc711e425b4ee1868e04841e64d999cae154c3db80e11b3110c6218897c9dbf09140e24edd820203f40524edb820a14cc50a4431886225ba553c29f069a31843958477154e3b64074832d05962cbe40988208feb0a7c1a68c610e5611dc3fa8ed901ca03a46a48b2f014d3b66297879310f91fd60b68de504461fd40e34ed597960d3414f8c610e5621fc6d5c0e915332a64165487f88ee14bc43f8eaf003d10c66d58e1d08623b544994ed7902a2e2c2284e65853e239c4728b1d103e2ae4662832b0e8a089c7324ed5853e0d344b58ed505da0bdc17a8ed10a6a25e4762871e9dab3b3c76a4ed39d9e3b4a765cecb1d9f0a7c1a68ece9dab0a7c1a68e511da70a7c1a68ecb1da338543a34ecf9ca2353a766cd4f168e3522765c5390a760a7c1a68c610e56149c5538a330f6628544608ecb1c2a1d12765c29f069a1a3412686830656190c410881311ad2a9e14f8aa6886310c44994ec99202224c2a94def8a4e37ba67ac7cd0fba28540918cf4811313d42778043011139be1cd839d053e0d3438688e711ca2bac58e881f157231846a7872b198a149c1138e5b14661eac3d98743142a1ffc46087ad0d02190c198816b03e910c66d58e1d086239bc4b582f51a0236a448b4ec7859e3aec0334ebf94221caa75dc03b098613c2739ca331d86285267ac55519ea121c261808909e939763d88e5d0f9600040334e6f9c3a36ac7398430964705b4167445389421552218c4311d7e2c8c1a6829f10260b2c02a8d49198a059c6f287f707360e7473788ff11ee240445c881d1572224c74d874308a61eac19887ff1d761eda229c743072a0e6c1ce829f069a149c72b85530aa200bc50a809d094a1fcc40584531c5d3a6e1cd839d053e0d3429c87410f7628540028a331c5e18c42bc860e9cdf0d3414f8813059601546a4805311ae3794662839b073a318439585270f561ecc75c87b7118214e47378331104a24443a187ad0d02190a737c8131a92149c3d587ff02ce3b0440684c112d6335c4b64b2390260d3414f82cb164624044498e6f0a5203842a985351d353b162828513123d39be5918901112623dc55c88131bca0e541cd839d1cde3b0e29c8e571642149c6d0cda10aa939be4098de50f6228543f08a330246149c7374b23869a204c6628167053e0b2c6f2839507360e746308d4f0e56149c3d58a330f261ffc3ee87cb0246019c01f87b7101a14e4760833110462094449891116453b0630581f49d7f208447e890b18c2149c1a6872b1a9e396c3a18673069a1cac310839b073a1eb475f848516a21a044ba897712e617ac3778461096d3afe1cd839d1d7e285272dc39b073a0a7c72d4ebf98c2149c1a6872b1a9e0a7c75f4e5b8a723afc50a4431886223f45898e5a9d771a2c0fa4e5d8f6228543e58e2f00ce00fc406860d0661114e342827f03420712218cc611a9e149c72e881310aa2de4589829f1bca1e4c3e5834d0596014c519839b073a1c344da8a150a72137c271840d09423aec02a80111d7210c42294ebb936a019c495803f0076141c27889c49cbb397475d4ebf94663af610e83309d77242c4108c610a4e353c1cd839d053e0d346628de502ce28cc3d98331142a201429c81f50f5a1d0a752c39507360e747524eb9998a379475bc16714513a9638688e7163a37945198a150a723a9275ac42709b53ace58e8eb19a6a137a262c00100061312752c90b111e1f747528a149d5f2a647054ea59642048c2aa4dab92fa) (q (ReplayFast.packedGroup 6 0xa7c0448d0119b239447694ca38d1e10e46518b508d9f1304277408980063bec21880890ef233d4367897707760d3414f8e9b1d8b39446304e9b8a6a3b1429c853b069a0a7c29385290a92137c0298e9b0e8a242c486881311a20b2c1678ecb83721b4274dc34d0d06285474d872b11fa23dc48088131572224c5918e729d3718f451946cf8a6a3b1429c853b06461d044bb86cf18c223fc4688eb91d36037c4b68a85122e023c04680dc9d7309d431e86cc9d370e6c2528db50c761b2a367c5490a52149c3a085391dda36d43678eb899eb1de41a6829f05ea25dc67a8e511d9533d617a829f1d9a0d3467a87cf98c223f447f88f7102622e440e82cb152a37943e74cf58e820a7c17a8ecd0a72149c2a488239dda36d476a86cf84ea18f440a88d10d9d1f3e02a81671d35022600184310ef20eec77d88230112242c484890d121e204c5bc8aeb103e23444498977069a0a7c196834d0e5618f463085271a9e0a7c1ce839b19ea3b1426f84a500a60b2c16781b90da21a043e74cf587360e745198cf49d8f2ddc42840898e8e0e6c1ce87430ef20eec4bb8c2b0d02022476287cf11fa23dc4808813103a224c1cd839d069a3bb44008ec70a52154c00c829f01c20b3c781c33102ce07d2763ce6d0aa63ae629384df00a62c8c51947cf869a31846a78f0281130eec700877912ee1d1c61587430d0219ec75c8b79102619cc1cd839d1d8e144c3898927124a1ec42c387cf0bb610bc0444ec79d8e14a46a78901112630ea763c34d053e3bb43e384c71e1205c47634f098e4225c42f389729d731d0c340874707360e741a6888f11fa353c39586c51cda1552411c00308621de477d834d053e0bd47668823121624244098aeb103e2a541658de518c23b4c395816700a60154293839b19ae1eac19887ff1d8207d442086251386130475c482380063bec218877910453c1e2828f058bce1c82411c7430e8e25dc61586811046204c782482385ea2a540b38de5069a0a7c1cd839d1d9a3bb42528ed51c5e149c6ed88229e0b0e6c1ce829f05ea3b341a688fd18c23c0e39587b70a4e18f43d54e3d85e238f277dc933000610c477d897a9e0314343904eff897613ba77ec4ad0cf61b2a77dc76f0ed60a7c4bb89691deb0e541a182ef04f204741e54ef1895a1b4276ac2f517c237945194ecf872a37261a18dc89d0b0e543a34117822e28d2591c29f06922c8a737cdb719ad399624c84688007000c4bc4a518c8e16da001c0031cca24f417b8e6f13562944742839b1d2d39be26382f71da9399673282f71265399655280031cde1d1c586853b0e163b3c1a688e715d6318439585271cc93bbe44a85b89d4b14940318c229d2317942bf86590b71367e2a9855101f6048c2558d9e9d170e541a18d6a9cff12b461d80e50aa9000e0018b8f12f1000e001896e9cef19dc4e84dd98952189c36548c98b1e1c12001c979000625ea0b6c01108a9000e499800308620bdc6ec816d0862000c4644e6d8246398e3d887e09bb3232417b878d11ce23bc44988ed17163abc3a187470d022c745f0839b073a3bb42528a330aa211cc7144db781de012403e416d8e16239c4778b1d1126382c3a186810e8e0e541cd839d02d923266ec874684371d1c1ca839b073a0a7c1a58d471b320b2a0b6c16d0f62351c3f08e5e8007000c4bc411d865a207c41b400392f6232417c870d11ce2c745f088ed11a2207c29c853b053e10c4001811d0e8a0ccc196821b049a0d041a18a15005e1cec49b8a33101618843b984a704f61b4c4a2411d8a7214ec1cd83950e8200bc49b880b0ee6251425686cb0da2088c13d400391920be438688e7023a10c47578e630e8a0be458e8be1103e0a7c199832d06820d0c001873a8f7f03440064003849a227c29a85390a76131c6db8677142a20040fa80010006053c3df4db78a7214ec6db4e639d5e0be438688e7163a23b45c588d108620be45f08741073614e429d8dd91dda12947208a331cb711d47144e1b92d21dcc4bb4b25943a1cea464c11d12f62324218893305ee36cc4738b1d1a8e23b4468881f113e3abc2a485390a76131c14f8e1b1cb61d1419683330682093439d8a150f8e200459289770cee07d4000816700ce0b3272dce5b1bb325dc3b98d009a8f0a7c6a348c9886225ec49982f71b66239c58e88ef11261ee440f889f1d5e14e429d829f1c3623243a2832d06660d041a5824d0e761ec43f08ef31b6f25dc592c7730cb219244cd899f02e236da464c5390a760e6c3a08eed0f621f844b48801053e1dcc4bb8ef306963314165833102ce014c02c81f509c61e3c23d85790c1e2b4c5fa411d823a25ba3cdc29f065905b63a3839b073a1d0c34087b10fc20e5414f8e5f1b320d2c165411d886204743cd89330e8e0e541cd839d0e862c9417a816d136e26d44ca878d1d5e1dcc47389b31bb2227c58e868117c22854519846b08ee11cc56987c31c3e26b23e1c64f0e7505b617a8747072a0e6c1ce8743053e149429087c313fa268c3b989f718561a0433d89f1142a1eec01789e91c1a1fc44648587069205b46f28815101e2bdc40e83310ce607ac0f6861f1cfa193c73689de8f87018417a874707360e743a1829f0f1a3abc4738ac7163a0b340b881671d161ecc5a8868b1c121f0a592c747072a0e6c1ce8743053e2c944db89b5132a) (ReplayFast.packedGroup 6 0x6e617a82ed1bfe380a0dbc1b9036e0bb472d86810e86242c48688ad11a21b4424385cb1e7e37fe390877b1bfd07b61cd839d069a0a7c0f688fd11ee204c40e8ab9152a37943a18c2b02ce1a047178a1483db0d3439586250c763184786839b1dea36d4340874312162424409881f03d902261a68c610e563c343128ef50c760e6c7a280890d0207b470887429deb0e6c1ce829f1a8e20544078af7103a2ae419887430d021b1c77a8acc9e8f00bc4024ef582ce051c0df48c1823a230467a4ea79d4e0d3414f8c611e1a14b42958a331d5f3abc50a4ecb80c636d2754c34d053e3aa4757ce151e610d2e6da8ecb06953a7e776829f1d3e36d2710c29f1c5e053c1984da38c6a1b2a460c8c112f20d3417b870b11ce23945758b1d103e2ae4630872b1e1a3cc431d86251a8e07b2460c34d053e151c4fb82f71c4236cc75788e711ca2bac58e881f157231843958d4708ee1ecc46086431b46182619586090e89368e4738aeb18c20d343958b1d05ee351c1cd8e9710fd21d625d83fd121624245bc8aeb09de10dc2be43fd811212ec3a18c2b0cf61a041fe857d00b623f46d18874964718ec77a457d98c23c347a243fd9dda0d3414f8b23059e059c0b88f4518c223f4435880d09aa0ff42be4f458a5a14ac6da4ef58c4a07b25d3c8251205047608e893290f312ec49c411d823a0a7c67a8ba710f23d144fc8ef513493d16191876d0e6a1cdc11e8f4381e20e0a7a0c49309713c8e1ca8f229e7f0bb438f4f3b847a0e0a43cc87912f53b563bd8e53826a15825d7c401085921e63bd829f0a8e25dc79d85150a1e142443c8e53175e247c4d4817105ea01846d382cd138220545258c769ca721e479d850f0a2a1dec14f853f0a7a3b5417a8923123a05c46d384bb0e6a249c729856d1e693b562a38f3f0cee3b5440a880f102e292c4688ab90f3e1f6463b8f31124626b450a806117b237644318ba501ca14c276aced51216228463b89231d6e26b276ac6771e621d1476a817118ee331444e8325116629f276ac923135a285476a8eb7119e376279fcf3f1e82205c3cf8f431b4e249a7a1cda71362396625d80611cb13cee3bd8f3a9e833cfc39b81710682331279fcda713b53cee39a87370aba12045694ba7974e3cea75bc0110976018417a829f10d61f54409880d09a6028c1668be11bca10641fe80851d6d3cf6203849908913cee4bb89691cb70bbc72d4f39915a2de478e4ba7823a33d44bb897b10f22e9c6bd890b11422e9c4ba897118ef05c463b4ba78ef6369a565cacb09a521e63bd8ba710f10476499811d1c393cde19287449e6b292c3f24f33883a25c2798c39b1e5f1a0c3a24af38cc62bca796c41d17d11ce631087389e57216440b4f298e16239455c8d7a9e4f23343654f25838e070c121827e9d4315cc420434b853e0d2c7504f1f881a2fa26f4c2f715a9047614f8cf51e3e3c947938de913460e5408e4de98e1623c43d08d011bd13c9e792829f13ee26841ca83430e163aac4734e5b872a3c8c6e7874689db2f840088de50a7e14f472d87450d061ec450a87e11daa049c25484ed0149396e3a08db50952396c3654f2585ee0bbc4d14de99e4625a208ecde906860472791c3431bcd37a64d183431bd13c866cb870a9e3f1dd44bd4f1d88763c6e2e286fb09dd3c662f587209e2f0bec7734f159e1a3c443d58f138a4e18ec3944f118a5230ee1a8872c822f12b461d8def0aaa14a408b4f0f911e329c6f787aa9e1b0d3c785c63d0e5532fe5bc886b197e38e2604cb3b0c6a30245474de18f6e1eec40387f11bc209fc1118f09869e1caa77dc1c50386087c13f4ef38c661caa777c2fb02420f42775c5770332171a766ceef0c3d3b1e26d8ec5880611ec2164cf599ea2532760c43b08a13ab63d487ae8d9f3b1c228443388661b3a74dcdb709c5398e02984e29cbf15ac4f64d9980a6137a67ac00312f933667318124978f053c7604b4790260b2a001c00312dd1f3e295852d1d7236d2218c1711d5a3a220f6c7b3100a0d3414f8cd881130d3440788191572240c3a18c610e561a04295852d0c7a36d2001c9331df60d34001829f086202240f6896b0a463b120f6c1ed1a01086e17a8bc683db1de410d87cf1d8625ac4bb829f069a318447e881311ee2074435853907360e7477687bb1d3a016c1988b4703da39f4002880d07fa133a5a3cc61073a018c29c839b0f621f844808893072a3bca411cb4705951f3e14f82f51d9a0d343e7829f05ea3b343a085390a4e148c2a488231365086e67a821b1cbe240444988f7157223f4409839507360e7474d8b231b323b0e291896a9d37397c480889311ee2ae43a1829f069a23f4409885510d63a6c4b58ec300c60b3c0de81671dd6134473e8eec9d870e541cd839d1d863c0e73685529d3714a474d421b9cbe240444988f7157223f44098de504353b4e7768e2f1c7e1e3a10dc34d053e204c165821b0e860e541cd839d1b323a6e29385231b6a1a044d94e5f872a0e6c1ce834d18c2353c39585270a4626cc31e8db50f261a043f08743121e224c72f4cf587360d3414f82f519ea23f447b8813103a2ae454a82cb1bca1d0c0b38061136630ac3408e2f1dd933d614f82f51d9a0e6c1a68c610e56149c29189b30c4a18f46da87b30d0220143a1890b1212204c40f8cd99e062a52044cefb069a)))) (q (q (ReplayFast.packedGroup 6 0x2d6e0b88b5b05993d2e0f281e904ae0a6a565c17115953d2646886cc9597107454882cd0df62b2a7a2c3170e3d3cd633d8d0e974b1bec2694815887600440308815102e2e2c3ec8457174a127c0898f2b8ac61c4c2af47a389761e8a3ccc1210f322f62791c3a70ec61d4277ac5c91dab021c6f94ed3883e105c5144ed18fce23da765c10702753ade08783b09d5f14d46c04ea98a06137a60ec17318393a9e3298651004d3a8e03c82e49d3f008c010866e9d3b0d041744b6196c2115a74cc43d087e285a74bc37f0702009a72ec8fd0e55396e33986f09c7f1b2c557870a849309240a381f29c5f062c2dc4e2d86ae0bbc0b88db29c4315f42cd4e1385620032701cc2f1bff227c4664de58e5237862378ed89b6722844098d5b8b3a32a637e82c898e736dc26f4c099e6a166a5fcc18b0ca6194417182e701ee009a591c57105422032513c16b144d2c862c38e12958b0d74320872a950f15c41508840889b18d42b5867b158a1d143a18105150e11342e28ccb195222ac4568473113e2bac4678a8f0e561b2c07582250f562c843db4acd88e603ac1128aa6958b19ec2b586351216242448688a1115a2bac4688a8f0b362cec60487290e561b34112813f08e6090c0758a330f6620243f7827b143205d2226c67b0ad618d422687431216243445088d11ab6166a226c44d0cf615ac31a88cf119a232c4508aeb15722a3c2cd87290e561d14112841b01d62a1c553ca3310fd113633d856b0c6a1b2c36684a9089a166c44e8a4b157223fc3a287290e562a1c43f80eb044228ca543c67b0c6a093c1228b3b11521b32529c30716cd28be086809291831624444c58b001921fe2468875820a285241ac05505460b2a412c35705e2204c45082d10592017402a86fd054216742cf863f0c821044514480f9b1e2a1a3fac573145d159e2b38cf512f20e6c6d98e971b66239c5758c61069a1cac58e82f71a8e151c43f47cf88ee3b62304c28d006d159e0e0856712f515f620684da8acf198468044ed885231b2275c4b50acd135632c8bf8889f19844cd4431808e01f2209c05315310d2e14986f4843309fc0df41ed8ee21cda0e0c059126506e60a2832a829f01843c68a53059505160a0821903e90476340843718e502260a2817680b3047467a8547118201644bb8089038214542878509053e0d340a782f5123a247c0dc853f1d4d053e0a7834d053e3a8c407821b123e14fc754414f829e0ff41a541c1869a0a7c72881c105de0bb417a81ed069a0a7c6308f0d0a5614b451984130a7e14f47574413886225a20f6c34d053e0ff4484874503da18d4728872a83db245c0f6896a87fb0d3414f8eaa83db07b4724872083830d3414f8e511d4620d44078f230382318446d834d0e56188414f821b152a0b2c0b284cb1d5214fc1968821104a203448885690e8a10c44cd8e490b710d2e41b8f2283830d3414f85471ca22a9a044c97700b20d3414f85470e82022428a850f0a12070417a891d037215f477688fd11fe23dc435881311a2207455c87cf1d720ff474e863b1d95070614f834d072a053c0dc81c11032240c2be41c187360e741a6829f1c6a2a541658de502ce016c7a2857d168a104a0dcc53d091a122448f801104363cac22b414f923a26a400887f511fa23fc47b87d5102621544688ab909d9022602c89770112151c0dc814f11fa23fc46888f7103a2ae41fe863d0c76204c17a8741089e14f40e0834a889f3404218c9170ef63a621fec7410d962c840e0c39d07361e5c44487bb053e0d3440987410f9e3bb44358541097620341fe846d0382135471f857b00b600121fec34d0f9e3ae474f41c1803a38820a7c34d0e5618d40a741b98e820e6c1a6829f11b6053c47e88ff11ee204c468881d157238d454a82cb1bca059c02d81b916461b2a0dcc39b16423b4a0a7c34d0e5615f4312853d1a021dec729877b0ac204b44b6897112ea13f42c0804f0e09022604482f50372245a044c05912ee0d3414f88db12d602241ca896b07360d3414f854718c21cac786863b0c4a3b6406f8d4701d203944078817103a1f6419881c10a7a3bb440081f5027a053c3f384eb09be136c050891700da07b44cd8427001907b63bd8da8838325b466b8a85008e01f40dcced51a0106de410890b0c11022647e88131d6101661a6829f00b214542878509036e3b4404482f5123a21d448f4089853e0d3404488fd11ee204c55c896b04360ff448f4089869a1cac312863b1e1a318446d8ef5011224743d78db50022212434084a30e862b146a841b7869a0a7c49489b313860bd410d84bb1d6e004440a880f0fce23f44858af716ee1d1c3a184ef073a0e6c1ca85c3091e378202cc34d053e016476841a18a8e3b6202cc977036e016447b8ab90e861a0414f834d11fa204c450839b073a28540d081710c6a10c42ce41a1836e23dc55c87430cf607b472d81b880b323dc55c87430d0219ec0f682f507360e7472d834d037218d447e88f7103a23fc46888a102e216742b88e1f10260a7c16787f7142a1eec74487f100b2068472e82750da6113c0e041b7869a1cac31a86250c763c3463081ed07360e740db852d1e8a1ecc40286810e86242440f890b115a396c14f81b91dd638b20dbce5b053e151c76c80e9037219ec3a1890b1212204c456881f059e3bac19881b71599) (q (ReplayFast.packedGroup 6 0x18cc3188a34a1f32e3436550f782a6177a62cc4ad0cea31646b950f589c643ce16e8704a1e3233c65c40c18e320302877c535185543b6003807c8fb719fc3ed50eb8a46314a874ca3310e9439e1a68822a1cb109c27150e38a722d42870c30b05cd28362248a0ca1bf0d3439550dd83160c1417150db82ba06aa86cc15d0e09435e0a981aaa1ab1d8c6d4505f8ad6417a869c1550321434625286d2a19f135c866c05305d5432e104861ea19301e417450c786ae38b472e4d43958e227c6a150c5879a0f4c122827ca1870e9c3a74bc5883a148c5e250c18ae204fc2ce4b5d8ada2d7285fc6910e8a093c85650bd972a1cb285dc56d0c46059461050b991ce15ac44f859a9a87350c26750b78a461ca23fbc01105f6048413c84ad0aaa223c44887f710aa23440e38e290b32301285ac5131e3142ce111822907a542c623b84710aad42be110827c88a714e422950ad8ad6171a5ebc2f117ad42ae315856d17d61674854c34102ca0b8a853c1530321429631c87aa9ac719dc6b18c2ea14707a40f3815303294286203844aa13f192439a509d8d061b4284dc0e5079942662888c56a12f0aac382509584a22852849c74721230404278508f86b64236296872c883314ac20c84ce9fe309c47f8508b89762e12844c5e70e39421e21d8ef510a142161ac863d11f1420e03082d0960f2ddc55c8b06a10306141744b7580220bec5ba507f8c6a2f0283ec90b121221ac5759053099d41ee2068b86a0f30d1c395507780fe0ba283ac3590795122624484910d952d763118c20829f0be40a7806116b91026204844aa0e71b1c1e7507184460f2a52ac70914aa167a837c62b0b39355658e8aeb06be3554168506d8362077a509c52314252f1631a8bc4a0d722bc4868c0ea0d312ec6e55067824231aa832c52318d1418e6778523119a2bac6345061895a10743658dff0b35417e291841d17894176202842ca0b7101464f50599a5a06aa82bcab91609415620685b6a0a710345c38728a0a31884379504f818e03240238094a09b01e426f504b805e1fce3f9819ea0930aac4b49047868e259a822c2950de134861b78d20a087188c307504192221e841e5503f801201fa81bc2e705c603dc81b503d85560b8c81dc36b06da009a81cc2ad0b0a0b9c17185b90b7603dc2419037847a009a797c2451e5d40d62f78ac2a0671ca4396863b06a21eaa77aca9316ee3c6c27784f50d1e1bec26084c31de93c6e5498b771e3540c61848e0117b22532817c267077200cc35e502d8b0a16f2815c5810b0e25c42268972a053141426d502785563a8a812c7370e6a0dcc58b5023943a0e0439b50219142204c654859ea03f10bc21d896d203b140c27c501b8bda40660d385dc97ff18fc5ff5017869a0d741cf882b0f5540566f785510aa612840718a34a0271d7459a900f006e40461d58750a01f1d74806c6b520170ea43a750098ec62bc2803c773052a1be2802cbcb0e5a400e2a58b10a0030ab4157800c9fff1d145868fbb048e28527fec2af0b0e0ab4006847d0806101c2ed85e3035631f42f686709ff72bac5e4401f803e230c3214ff98e1629545f44ff7823e14942a94ff581ee01f27f9c67512b93fc613b8a349fdf288c6b94c9f890610b25f2c57308762f9464f4c1585fe30527f6c0f101b93fae116820a90eb122443a4fe98b0e178a7f3c75b0e693f961ab8730944f107c20b8a26945304dc2b14887951e221c5144fe3833639a42e34fe18eea369a514c16914513f7e0b582a105993f7625d8acb80c22b2a7edc5f70e453f662c386ad1eb13f5e354874e959f00447148fab08a91b6636c8562959710745678aca905f0d4c0b982d0874320bc1d04fd5887610740b64fc980223f2202ec35f00ba0b427e9c53d16a13f461f883ed0dd61dfa565c17115961bf45484fcf8d0a1d127e6c4110ade167a7e5c4b30ddd3f2621a845497af148c7c386ff17ad3f1e28787610e3d3f161cc8a349f871d643a84fc18ec61c727dfc52318593ef635787549f7703f407f87469f731d5436d87509f6f09e41ab8d0e9f6b2bac41b4fb3820a2dc27d6c24f1f593ec612486169f5f052409f82c89f5b090c1e54ef98b023be27d5c487095d2e9620e8ba517a93ea61b782e896531dac5944fa78eee2ca2778c2791de1378e1a98de29f4b0d4c1648fa3843e0f2a7d0c52318c13e7e28384e09f3b148c5e44f9b8bda1772756cead00253e663f681769f2f12342e24f9584ce0eda7c9c357079538ce1aa8e3296231c3458883cc9f2314f421b84ee9f1f19dc3a24f8d8f2621f42984f8b821202527c4c5ef0e413d5e7ab87469f0f0d5c03085230596204c47e8bc89f0b14cc2294f838bee0c625adc06116b5208e411872a9f0319dc53e4f7f8356178a7bec68b0f6d3dee24c85e29ef318fc70f8f7788e61ca2785c35d1e153dd629587289ee71e4c414836094431f9c5104f7186c60cfa71bc50701250e4e1c98e369edf0e746a54f6d85f2053a5a6c68116993dae236846f18593da67b383cd01ca03846114f6781d6039c6114f658d0214e43a14f6382d639f208ec53d02393d860d3828904d13d7e1a688f89ebb2e543954f5b80b60b2a7acc2070c3d3d5e58687949eab04d41fa4f5382e2307a60ac121079a20e45898c149ea3142458fc77b163d3d3e70387e902e93d362b785710f15) (ReplayFast.packedGroup 6 0x271429a89d2a49319dc62d52478e761cd41b48786a48b148c4b752438a6a272a920c523139548fe17182e9061601fa91ec56d14a948be4de89c317d2270252cc2b114b248ba91dc95b12aa25844af8fef12b948e647688d1246f25dc4ba897319de25ba91ac95712c625844af895d12a62f0e2918bc2a467286439489952463148c4cc522f8016116c216522d88fe10aa915c2211db148a630f922781a6355a912c263076d488e086804d012948862b68c08a43f10ec25d845110b2210a8afc77d22bd482690490aca43b062c18282eaa4370ab41588965069a264a90cc19b242f1a242e3421983320862275c77d09d5485631a8c20a4270a542f681e6a423107444f8ac717de28ae5488e9509ae28ac2674fa985563ea2907d00105d1104e20984e2a41b1cdc39a80f115e508ae37a86ef04aa08ac2f982968787009c54483c2a28305f48a0520b85e62f2c50d520995661c3a903c5f3206d481615387e6a407400438252018e060b9a8f1c57f034a478a8ffc57f0bb6178c2f481aaa3fb15fc2f491fb82fe2a028fcc8d117161b2c83dd07b08a147de2238445006e035c4608907001947d6283904ca3e7061c17551f1811e00da756c11f02423ab28f7c7a700253e7e03c8f9ea3db023428051eb8afe17a42ee4de785fa379a659c41d1965380e63b86231c0539461a68e5121bd47a61a68d409f371a7c7cd51e7888a00328f2c3570799478e2f485dea3c3096437a51df8e6a46e40f651dd9182178a8edc6f70dde08dc14b51d98fda1eba8ebc69f0ece1d4a687c2791a1d47562238036811700ec0454fab88aa3eac22c51d383ce0794119829aa3a3009c21484daa39f008c0798b158972157a051c30100221c4458a80a2a39b08cc14c51cb892a11228e4c51109bd156e0c282e68277031405f80ed0276156c3a64f7d82ba055c0f14dcd855a0032635c4bb10d1311e3468f7c8e9f0eac3a743c78d0a37321e1c07505c90ef629a852307861cb41de870d11ca23bc55c8893188e2ce21dec535077a0f1c6358b388787148c29a88fd11ee24045898ab911261c3459c83c30aa53e4e0698a3a9beb0d5c41c88fd12163e4c1e68a191792088c7ff80e51be9471e1e58b270591471628284f8a387245c17f8968a383249c17f899e841f08bc10751bf86123f1a777c2791ddd46f60be82e2a3771cdc39a91b98cbe3a5a6e1c5dd1b86177a8dbc6a5006d08161028036a36b11242f151b395e61cea374c6e90ac11f861b38365004d04963f08124a3631cec8d7c37306e2009a8d6c7370e6a0dcc57951ab8eb24092622c2e3188a0ba28d4c77120490e1e3a28b0d070d41c611490709f4708947d151a78d36469634e8036a34708a47b951a182e62a3c11482c8a33f23dc55c83bb1aff35fc4be519d82fa0032837c56d20dd466e11c8194906b0bc441a519984760ba28cbc48309c540de0c58e2f0b76120c81b5195847a08ec17551939dce3ed483c4bcf8e1223bc44988e51572239c57585350976148c6078d4f0aa62f3c72b87471f76094c73651918a4632ea8c7ca1d0c3d1b6636b86d8a31b1c244bc518b89fa46260238092a30f0eb419f82610ea92cde59b8aaa894310e42508456a30b1c0c2ef88f5230709940d55181885a138a811d0230e6945fe3b78da6a2fb08ec013517b915e243433d8c0ea2f314d463a4fdb86261de47ed517788c2033401351758bde17726c2c17f1b0945ce35a8754a2e312e42b15123821a448a372c5610dca157a8b7c0f3026d45b6312895ca2d717942ee5169883a114243ec56d17d618ac65d868d0b3a2ffc07582250f2628cc43e8a150a7614ba8b3c68512b945963be9044a2c715cc307516186b209dc1e5515f826a15928aec6a50e99456e1d5911681230244006515991fa21ac61651578c42127c37751558a46454e29a8b2aa2a3124c771514f897632d28a6c12d006d452e0968560a29333d44a75147889a257a65fccbf0aa545164a7914398f62e0483c5141834a079289fc50909f144f62918cbb11fe22e453b513b84720cfa89cc14d03e944de3d587ff03e513de29f8747020213da89ac685199544ce83c913197023a125dbc56d176d44be2328467089144b620e912b8876332a5dfc4bb177d3b4625d8ed10e5144a64c381711269237646e8932a24f0bbc4995125931a18d44c35123809a0372889c75122261d32640c41d190144862b5859a9fe7257c7f9895aa23f21542284a2b897a05ac515511d8a6e37ca88dc6af0e991b3e25d843b083a12b43678bd0a233099c35d5117875200da88ac25903cd444e0888a7ea2231d843a650a18c5618d44e086991385405e71689409d5f0d5c80b4567856e159a02cc1b300b12d6e17a8b5a9cf30eec75741c18e7e0702001c2b7000535b62f38e78983b18146b646b98c5e307235bc6b7006a1ae280bc35f202d159e0d9856680b31cfc02c41c1856e0702001c73f00053d4e17b8f52a08715b48214f8785e23e1a6f1c2ef1bc513b632d84ec982315cc608501b8d46406a6c1c58b1b053fa63548fe8978f08745e3415b84ba056a82dc499214116ae2d5905a9fd705547f54a2f809a28ba887ce63059944361588704a2172a9c228510982322f9a883c8d11bf144163b78734a2071cb42a982291f764052880cac7185943fe16482d10546019a87ec05505994276797909ca1f7))) (q (ReplayFast.packedGroup 6 0x26b49c889b6a7670be448b53b192e64ebe33d89769cbf4dcc3854c6593c6397c63253a7a74e00da9d6c1a302c54eae0bd81628d7f00c435f9380a7532634630895ea74f1ac40fe861ea74b035c0064161851e05840bd815d047e0f8c0ef53a38c6a437a9d0c6b5034e178a9cfd38f0ea94e760c382e2a7371e042b18107026d4e664b89397889a25da9cac44d13414e4e86f8956a72326cc22689aea71f126c666538d9d2e4cc29c5c07b00e62a24013818100194e261a6894ca70f0d341984047808e00329c2c58f040a187a9c0c0cd01ae4e029c1c9a7132e303c4cc5381804e38ec006537f89be012c006537da592137a9bdd2b305d14de6038800ca6ef336c4a653759382273c9b48b38a6e7282c4a64f8b8192234c7c580c4a6e325c44ba8d8b17694dbe4c3839513354db64c8839513494dae3428c7aa6d3262c1ca899ea4eb22845898c1d24e94d9e993872d197633aa9add35b0cf619dc4f2536593ce270c5b789eea6b7279c34289eea6330aac9ad531784be096411f4be9a62e4c644d689b317d226c298cd317245e4c6484589f117d227da632c9e313f6319450053638cee189462d5361938214d44e7535f94821c129aeca2f09f54d6e1588192a62b0aac98a53598e8a4d5e4ba93558d0a25ca9a9c72926a325d43128976a69f31a44d04fb78c4a19d47db52e9a5d227229a6cc0f13054d2e3b78ba8a693252c4b2821b125d4d1e616896ca68b4cfc9718728a68731fc6e65341936e12ec4e3533d93624cf44dc533f98c2257c634895ca67b3f3c4d7531d80664c728f4c9f113fa274c4f489f723d2342c677528ba516257a99dc9f3138e27ac6b989f8a6732a2490e5337930226e40e08952a66b1d745d44ad795ae30b2999d32d266333d44b3532f98fe0032996cc7f265729940065329869a0d1c4a85327930e2be44cd532595120b928f0c26723c14c8e3bc834aa6432e745da531f8e12239c575872d13aa269460a892ca63b00d41dc531b8ede34ea98cc9ad2116277a98bc8a514961e7c4768709136a30b44e25315a0760ba2989c0db261d4c46087930ca61f119c006530d88ca00da985c427147130e661c8fcea613036c96751e9931e27c44fe89f723d22582983c9f513f627b47f789c8a60b264c500894b12ca4b8417b8f5ea6072a24624c2af18914b1696d92c4a5cf250c4f289c125ce249a0dbcfcf13120a7c1a681b721bd4c0697e897ca5ff1cb429189b11a8226ca97ec94d25f707044b34e51853e394297cc50109f2143451752f79b2a4bd21e3c4bb078d3a367468964a5eb263c4ff81c112c1296676285a714b24b4a979c47b25e3100c21552ef931e1e6c4b052ed847e009a975c991140207044b152e9930607044aa52e7887605b2972c9ff13e227144f48fcf087630e460852e3931618944c652e193ea18944fd52dfa47225ea96ec997133a35cc4d052db8066333270bc29f1c2d4b6667a8992a5af267c7e7899ca5ab00d41d852d38e0a014496752d18f061bd42fc52cf88060032966d129129d2c6658c8e28a5972284456859b24e1459e8b3895aa58b4b141dc52c980e60032963d2b309bd4a7694e8e84a58b00d466652c388021122960c9f30d0a27aa95fc30b05c94af623f84b69eff17bc7bf4a0b941625e2952c9f513f64a944e489ed113a2a4c6b952bba1d6261295cc9e3137227d450089fb13ae15b45e252b78ee61bd295ac0f122454ace0248be4a56323fc83c52af809a28bc5f280c8a55b237c39552ab942241e2954c9e3137228044f68d7d20be275a953cb8f251d4a966ba8a00a537008c012838894b3296408780372536296466652a393360d5c4ac4181830208fa950c35711f14a7e4f989eb138e3fbc4fc529d9b9e3c5a94ac8df252a278294dc58f25194a661018162a52f0ebc01b529593e6188c4fc529392f24a468e1870aa51f1d1c3a292590cf6496a946c26704be187a943c77d0de94a1683c89a697cb03bc06e4a598066296401a8be5077149364ad895512ae25944af917b2515300e4e48c0313d92f969268a59006a00cc003846508b6126424d80dd01de03c439d8be496cb0a7c5b24be58016103421685850b66137c942928725122f94389874c97cb0e3c3008705053a0ab40ae874d07620f843b483dd03be003c3ce928d138e27cc4ea89eb095a2f92946d28d0e1227a44f889c513a622a66b988a919dd4a3647388ed103e22bc9458b65130626246b9898aa517256c4aa8d7312b91e764fb89e7138610ec3ce5289a1b2178a943c74d0ece0ec2942c5010e0a141c027524d80164932941c5730b8d4a064c689a112be274471e8928a4ff25ac25d896ca4fb26cc25d89c2a4f726c42b989aea4f32b4c39d5277930612ec4c052758e1227c2920d241135949ce4858746a4db3344936527193b626f44ec926f88763042936c59f183a25740b88942a4d7162c8865269860e3a8a933c9db0d0a2762932c7650ab9498e38489e8979f27ac4e689e9135e256c4df83bd179d498618691bca4ab49544fc525f861a0b8a89ac8df13f6279c4f789dd1386494c89a525d9402271c29a89d4a487490c4de525b939a14d44df525993f6270c29a89d0a4af373c77752559402271c4f989d513d645ec6b952538876279a668ccd113b615cc4ec524fa49e2722928c5852219493e4eb8fbf1371493622d842aa497) (q (ReplayFast.packedGroup 6 0xf4c3648d10a03f1cd439d86010ee211ec9c64a8b9be6172218dc1c118f625420eec1611d8a16cc2d381dd27f60c6c2f285f325e625e480f918b266225cc80f897d12ea1a1421491f50e1223b447288af15724b4c4b38c111a062a34545842f231213ea80fc97d203e25e438488e5260b2ae44b989750d0a4d3280fc97912fa25cc4ba870911da22bc80f8c10a60725d43428c4ea5ef27344c2936b13314b7e4c589f3139e267c4a18f17124d2ade17b843b156d48ae37683f495671a145598b6c910b12146088c010d0a15cc7e781970c2e041412781eb028e1ec40b18885001a150401c8e98a3d31444826510781ca0f4a622c74726d21a149ff431ba7f607740b08ec506364bcc8c58c45220e17a48f492df0e11441e97b92eb19ea23b44c589851326441c4c64c45988a16cc2d38429260647d404992d3151a13f2554c709155238a28c5d2b31d51311621485b30b4e1e048c585e92456311496f8e5f23d131162818c44a45748ac96f897923ea4a42915cea900f250428c5c4c712fa462c91585472661462e8fa832125a60b9c26c918aa20f1894883519f9a8225da1f5c6250d990c6e979939b063616cc2d383eb233e27c44fe93d313fd467e21484c7081a467c98292eb28165034974936324554c16969842925662a2a8cfd3052002467a1f5c31b0b66169c4be8547098e0fac915d2f725d6502ca0688e711da2bac468922a87d710a498183eb25a62a321f5ca89188a11a424992cf0abe0ab41f582e2863716cc2d3831b273717a49eb4c459e82157218dc01725e610a49cd8c452566488c9fb84df0a3a02fc18d92d3855a4b4a9cdcf41273550564bf8a19129d504e38488e515724d364b7934d0e855046754850322df45bc2b0540f92521894493540d931a07044af522b8c4a350463486770d9a1b2c075846f2455502e4c581c112b95026026800ca2db45b44af540790b22352a02d3570e85500e3428974a80326444c2852313014ffe4c4839513394fee0ee92daa7a7274c4fb936313894d3629a896ca33f264c4fd89ff13ae252c67a8709095a2a2493488ed125e2e2c7144c45988a4964925919f0e11492e92589fea33f239c4728aeb15724d346bfc9931402269c9709078988b35fc6228341233e3604485890916262bac384898f13e227f44fb89a30c4a41e28cfc99313f627d450089a7233e35029c1c10d0a014c1e98389fe9ceb39d44dc534da6ea19dc90d5333a7621d0a8d2cc0f12dd07769998ec50b4e4bcc0ee85b323494cce76285a725e610a40b081dd0be6442c99951a588ca469423293850c3e00dc00681fd01a2361a90dd38318f64d344c2510ba702041c36d86dd0ac507760b08ec50b664f4c0ee92f30852486c2f484650972442c9fe938527f54ff63568036a7f71efc01393ef006d4fe6981800ca4373b142d3816103ba17a49799333098e151c06b800d0e0a4cb497b92eb25ea239c6c98aeb163a4bf490d53e78382253290dc99312ca486c6a38c60a217442c9cd9330a217400462241dd82c24f4c76285a714b2103430092f3085211948858fe727ce1dfc0ee870527ef03b465041dd9fa207741f953e788ca442c7f38547098e4acc99c87051942037c4bc870911ce2bac4bd93e72712259a90dca0124364f9a9f9c07709bd442e2258fe727e64acc26f910b27eb141c9eeca2f0a01442e382900112f2442c9ee53f388ca12e49cd53f180ee47229cdc781273614442ae53dda6e64f729f7c1fd254f0a1411f4d7f9afe4bda885d25d0e12239455c910b24b64964953867b27060e549f6c98527d314d44c1510b8e1223b45c588e7103e2bac4c989fb13ae25944d393e320f22be48428f110a922d941c8847722154f8e4b282f3134d393672689a0a7371e042b180ed27354f4e0b08ec527a64f8c2f493e925e610a45449330a7d34bcc263842915124bdc97592f511ce364c57593e8a7d708d41c553e986821cb49bb854727ce03a454c894ca7c7058476285a725e610a435f53bb95724f8c9d8897c8d7f119435f93baa7cf1cac39684771db218f44bb53e595724f8e3a1897ca7c3351c76c52b58a064ad29efc0f119414f763888d7f9afe23929e9c3851d8a169c90152b5a56a13ea7f3c4650d7d058676285a702c21cec7f392db277703c49dd4fe788ca3b140b0873b1fce306499a8a59081a349c078847b22463a5c225850112f24dcc4bb93d30e214f6e5b689cca78f1c244768b8b1d8225da111c6d104461b2a564c331065a092c0fa479d895a10ec7df8ac908a105869e380d7001a033423d8027042a296476293db25b604340838d270066169c20687050ea24cb497984c70c02112c25c850102c2151c3b4855f0a2225ec4bc870911ce2bac58e896723864ca447c872d12ee18ec76c8d47129905863c4879d02c14f6e019847b199a1a649c053d986ae25fa9ebc97927ab25dc4b989751fde25b29e7c6990ea54f1e9e78a59278d1e76007879d12f21c249e9c8ed17163b064b7896d095a3b029e3c465278d4f46384843b1e3623929e7ca59273d4f3618d80bea7972f444b94ec19d8225ca9d3d3850f7e4e9c01353c980c22e5a9e3d3c30ea94f164dd852313514f0e3588036a783169c38253bf87de0fcc1888d1aa77b4e3c3a953bb99421c129dcd1d902e94ede5cb80e9170935fe55c8d7f12cd4ed629189cca723) (ReplayFast.packedGroup 6 0x43ec10e80af0f6a25f45e783c70e1223945bb94a51382273c29a9468a94b1c244728ab911da22bc4738ac70d0a30446008ab727ba1d0c2469423127626a44aa853b1d2a41de21a8df28f6b036c06994b320ed059e0b382a103321ed2057c21d21f6036c82d94b506760cdc27c85010a3e02bc0598fd0a92b118c0065463801a50f62318036a49723b44578c1112e90f1e4da89f1138a492c1e353dd981e2ada10ec5f302c2036c069821d2966299c2de421d864625f44bc8d971e424f7447388ed12e61ee445794630e8204144ba85731822300430b860f0872093c0a3821d1e8f3d1c0f953dd9b2e3c844728b13157252e287dc0db0be643ec9ee8d65096a034c0139495031a41da9eed0fb287a416c9ee543d8a1604d4374434b8696009a87dc0db0be652b4a5b90faa5cb25d45c78fcea1f725f4a1e89e9136a27f44f889a312c24b944e284bb07320e5ca52843b11fa2dec84790fb143150f679088e51572365c58994b911da22bca3189730e8250f2a5cd2d70e8a459ca5c8fcf1bea27aaa5ccdf513e552de15594b594ce1c12a59c18d030a52c601394af88ba0032a56c0d920b6036ca55c50109f2142c04954a984720e32a4ac77d292a0e3c1d183a525ca25f46c9870b11ca2ae43a286730696529e2598036a94b2c4ca528f21087627a2a52c8ad16263c844ff89e9182227c2a51ca89047d528627c850b1939527e4d1835712c15276680897ca79b005c9e6549b895a26aaa4cd03b0556506aa4bc95d1792267aa4ac77d05261f841f983ef026a0c7aa49c2930fc208fa6fccdf91395524649c89b1135a26547018952a91f26144c087a3131150aea1592d8a91b2e549e9548b942241ba0b0c40302c1520ea418962a913144c82654878a1e1ba2a42cc2f12914b2e66892caa90726dc4a489e113aa2d6c49652dda5ba267aa40c2ab06c60c2412a547ba8f62ed44ae547f92e24e5c4bd547d84b6095c2f1547b976a387c4a14255867e09541f74fdd928627044ae89b11fba249aa3cc28d07e551de65d8974a1d33cbc11090e89fdb3fb49bd4c0b8ada302a374c6e90abd51d614483ed03aa09a2622cc450e8551ce311856d0cee4182a38c95302e224e29d0d3a10c0551be98c833ea77f1dfc9df52a786ca07ec953546d806e06b4134546ba4ce313aa34c9b113ca2704a33c4bb17a1519639384d6a8c74d5c58d5461921615cca2fc8ad16d951764de89dd13c649c48bd89caa8b727944fa89c1139e27bc9ad9459a2f62db2a2bc75f19c15156a0187429a470ac46915453834609a2a28c9410d0a250aa27d35b0e8505860b08ec4a89b11eca25c0d3004d5126006944785661c12a22c0db253349ac0064d2b985619dc69545a78562162c94c81a9006d05860b085a726bd510e1b8873a9c27384c382544198ee24ca8bcc9ef22f2273a6b2c77d1ac950fe47688af12e650f64ba8b6f12d950eea0e89b2a5cf0d5c6a04dcb8d0a372a843c9e5124e250c84392e6a873296c006543785560d8c9344ab393fa28044f589c713e61c242b98ab2a86b25bc29189b0a8671194a18cfd9006d50be85f8a34a85b19dc4bb5299a53200da83bc2ab06c6294c83b542b99ea502ca068987126a253c4bf86771c054f0652d88c69bf337e44ed5301889a261a0b0c1611d894b4e3d08dc992ee29664998dc912d1058696981610bea17c452c9300a737333401992b2a687259c0e0897ca5a7169c96993c094b305849a18a590bce3b129a1c1610eae1cd252cca591d89237647e881311b93b5e53292c894b3058476b876314b21d4276bc16125e6169c2f885f50e0a2964a0c9343081a50a414e939b09be014c76b8935132226144c4898d129e260c4bf843b095a0d5ca154ed792f625dc76b8972a8531c4c3a84ed7a652014c4b7829d129a25b476b8937087612b489394289daf25a417782cb087612b476b542b85de50a676b82caa84f2334366479d932226144c48981131a1e744c15425a76a26baa11d3c5138d50864bd941fa48a25aaa0ec9f90a4627429dad3b513d5506e17482e3061e01faa0cc7610ea1505e3d08dc8a26344c457c541195f22e0463d53fb8cf631ea9f1d3e712c9422e4ca908b132d2ade4dd89cd139e24f44ab8573156d4f7e4f589c716de27ca8dbc6a7236d4f4e3969329129e2f244bf539b89f21d5424e844aa71b27ac4e389f91906275295ad32927b2253a35fd33b03bb1cb43948ceb0c4a263457c89a082c33b140b081dd0e6a1afc2f2939b1d8a1afc2f485e502c2077439a873b06821dd497984291d2e25f49b58978961f1c2433b918a8d7f25e40b08ec503ba1cd439d86bf25e610a474b8ad30f0e22162f993308d7f058435f8ec503ba1cd439d83410b66169c20685470ee21dd497984291d2e333424c8033256a4f7c587935b0e12239c47688e50f7222bc55c87450e864da444293fe8d7f25e435f8ec50bd217940b081dd0e6a4e349cdc78708f649e29c6c73b06821cd43ba92f308523a5c4be936b9b2e503438588f10f42259c0e0895112620e546f352ef8e12462e4728ab9203f340c4b346bf9d8a05840ee85a7203e17cc97984290d7d3446484881f25dd1fce5b685cb005e15dc3f946bf8d7e1cea587c99313f627b44e4896527c6269c21d829f0e162c3c54c88ed11ca20e40298b8b115e2ddc26f845508a21444497809d0136))))) (q (q (q (ReplayFast.packedGroup 6 0x3f3c082824f154e00bc71a8831073d539e0b8906ea9cb1ee453b4be392b626745f189d8a82f140c26d528ba1be4a2a9b5c4b5004d447617e82ff122523664c486851315135603984e28147028c4be40af881e4472051c0a31a22135405788d90b02193c2de936b13d227dc33d94e7131e251ca0b8fe129ca33d2a0bc98f13ee193c4d1873b18f60e549728911282e25829b5cd110146236432785810b7a4daca73c1890f861184a71c0f1004d4dae05188d909aa02bc9b594e329cb0de43e154e39fc24cc29b5c64f0e760d04972936aa9bf260463d8994a9b7239c47687b911a25364307857313ce301c4e654d993de273c6ee86ca96972c4c456928b173e4b7246cc97909aa02bc0518d1111b253640c58b4b15e6198c1c094db01de4ce25a5c18b0b7a1c0ca6f83051695537e9ad92eea9b3236426a80af0146536431094dea9c30bb43a58d8ca9bf4d6c4b989750ae6463447394dd8f72183aa6dd35b203e242c589870b25220bb43a554d9a6b61cec1a0837912ce407c68089110f42379e4bb89331bce25a246cc4d526b602bc0518d1111b2536c3108af30cc653645698ba90eea4d6ca6c8b8f29820e3c4bb94dd01de138aa6ed35b27aa1c2447688d101da416c366826b07da0c4428f935ca9b7028c26a80af26b61ceca6c837d224643ec9ea54d9a6e6535e552901e91b34d6c6ca896711ca2ae446c40af814602bca6ac0d315e5221645c890c89ab028c26a888529a31f0c972c4611d2d22164bc80a30cb202bc330896712e6340497244d58146135432c80af1109028e051897ca8f314b429587aa9a1f0d1c68740a3814625e25fcc18b0b022fe42de474b80ea0baa2d2c5750b89028e3a585a501463444300947929a2259aa69c67b157953460c58e2b0b0216f4384865111ca2ae49d88d0314064ce2a3cd47926a225eaa3cc97b12ce1c249ad88e711ca2bac3dc8ab90e565304192897528f225da8cfc221154d1d2e05186010e9634448cf85810e12239c575897b129a437c31084670b7a05fc0c494cf88c24e2600680d1004d467e2d289668e97169405189670e12239c575897b2712467c4ba40a392fa34443a580a30c8e53362c085bd030a532e233932e90c301ec271474b8e9625e2257c79710c212ba3a5c5a50146191c2f98d110e9553261a6829f06553b7e0cd8ede8e9736544728ab912ce16043a588d98e8a24cc2b3894c8e9719cc46c44af88aa115c23684ae836f14fc3a540a3814625f208dc11b1469028e0db85a50be6344405154c7864a185a051c9790e12239c47688e5115e2ae44b3893312e625d43428c1118023f3c5b78439086a0e744b68df3054e3a8425f803f008625ac0518f9f122d34462d78160836f16942f981b713da27fc4c992d9140227d44a58965053e0d342a382f715321c2c4738aeb163a3a8463090df1c16132c6a387ce836f25ec0db89e913e2251c4b0898f0ace0d346888fce836f365447388e516262bac55c8967129a25d40db85671265169605785a5298b034c75354c3841200326bcc70b157653022d2cd79055602bc2d28704a9834d6c3a253bf86ca08c419f4d79a98202bc6bc8e5f88fa19b26bcc97912f602bc11882371cbe53046bc860106ca4f5c9ad905b01b24efca5ac38f15794efe19f93bf0a02527e27c91638a16013a72fc0af2982188472f897b0e56527c9b9870b11ce1ee4a5a935b12ea458c4b94e5f91fa2c4c72f8978a98302bca5fc0d30cd152f65e894bb897625aa886d09702c216f42f994bb221a063aa5dc0af0306036ca4a94b994ba3ee2a5bc43b138d5126396897aa6c303648dbd1b70ea502be0b080af26c216042de94490f860dcc51d544984721f0a9b0d4a502c216f49b0817f031244eca245361a6c21802a36c3a5074600da9b0d4a512fa25e4928946c96072ae4581925b1f9e4d82a36c0af16ae036c0b080af0b7a19842f9818f04721cdc36d800d08c651b479088e515720e3c9ac546d831e08cc44a80d928d935e64fa89ed0ae64b846bc8b92a96b27b44fa857325c235e63dc8d78a9670634a5740af815e529606d8a66a277034c22e8026815f02bca52913b02fe52c606d94af81a652c2a56c9f3189627e2a52c0af02c206242de54798c4a184a057c0af0c0144ee0b085bc87870c1c1e140af815e16040b0913b0b7a06347c954699eb24c32a30c4bb18dd44ee89d80aea7bb19cc71d4f598d3a3d628afc50b22bd44ee2f981610b0216f423288950c3e1a7452f5103a276063a87dd05b0a013bce1d1947895170d7477943c786ba1cb210ec7470e86094c4f989b1139e148c88190b6815f25f41e380af0be6058410e8a8b1fa3136c27180790a392a2e54589e913e227144e98ab78d0a51846074a8b95661c2447388e515d62ae45bb8a8b128227944ad925b137e273417b8b030e860e3c34687ad02020e64278899d0dfe136c27184130a3a02f41a080b91fa12a2e38488e516ee2ae447688af156e27044a189cf167214d421d8fd318622f4421981010df6130c5454ab78e12239c3dc85730d0a183c3198ab6979f1a443db4ab78e12239455c88ed115e239c5758685182230047e78631156e4f743a1824f12aa353c553421d815e05845e780db043a138a5e7c0af02c21ed66f88e9a878f02bc0b080db09b6138c2888db7043b299c2de818d030a52bc50140af8be6) (q (ReplayFast.packedGroup 6 0x3eae10a8cd10366284c38488e711da227c5638aeb1bf62e2c8c0885f0e5616742cd80eb057611cc42084c91db1217e315863f0e4e26c420e852d029e28cc3d3885f00263eaa8c0c8e51572256c4ae8953219b53cc7e74dfb913e2b1c5758cbb0e5a26c44ae8a91083a0b1c26b4a1380420aac1b5818701b648fa07fc2b7158e2bac65d87290e5a27944d8863f083a135c02980e705d6468c17680fe81bb028c06e86210dc21b8c6ab8dfb211627844d68f4f0e12284c4e54dfb81ba355c32686e30dc21884aa380a32a4606cc6fd908b81de41b676284e29bf7037c7a7870911ce227c5758dfb2a863fd639490df280137ee38488e7113e239455c88ed115e2bac6fd83b30e561ca41a78f9f139a55044d54f9f8a7214ec2918527285e26ba7a7c0ed0ac5037606e846708c2009c06680d1039a00326fdc70911ce227caa189b713d615ac61382270c0a1b0c2308f4f004e11dc06f8dfa917f118450184e2839b11940e643b391ce2bac4c089852802262482f83b30e5918760b290cc876718fc4738ac7130226144c4841d2a42135c0fec0e72345075657c908b083a26520e6c0370d3a4e120bdc77d15bd03760b095470c0a028ca9186c3042a0a4406e89e1130e07344e592430a721c2447388e515d62ae478881d502f6256463090df0a4e007a0bdc987004a08547cf801502f6149c5f295192a7905ee0c38c35264e05ec9f7830520d90756051898713c249041d98c6112b107364c382150c0a1b0c0fe89ad0e12239c4728aeb157207344ac8c6121be4234295801e839b261c233953903aa266a06ec0a32a8e07340fe81612a46187406e804909c503762338291004200940b080dd001a4e04087810702f61b6c1c283f506223fd4271461d88ce0a440128be5030e3f44339861d09c63e7c384823f05be005447688e52716077c4578ab9117d442e4c28c6112ad07f6012846722164acc8c041cdaa8e07344bd95230e12239455c88e715d6119c01083b325a2003489180d720b6469c98681fd0c3e15a49bb87e70a0249fa968c29102f60d04a0f872c8767119ca918291004a028c0c383b301ae11948d3930d096e07f4a5192d087670ecca00800d1c7605ec33983751a050ece61a9550839b551ca9183b3172a07321d9c2150c0a06cc36189eb136e26442b58c270e12239c472889f1572550c1d984bd12c611dc14f816b0c8a1f9c36ece0711750ece4c884672a7226940eac1d518f64f7400641cdaa8e548c38493ab0a8e0a44010821511ce239444f881f2a921b74232912301ae00dc82d91a703fa187c2b48501039a4ddc3f3927707660d04196897329e625aa1d9d3ef02ca167c264896a839b0e1411f81cd07651b7623382912aa61df40068e3b08ca1b7434e914d0ac5554e1c2955182f60032aa4c467052200849e9872d068205ec00684652246035c82d8037234e07f49f7861f26ee05942b487e70a0249dc6308c2712a505ee0bd81ff047d4eaea9c93ab0e1154e60c38025151255249f7930ca757239455c88ed115e119c0ea800d0b1e07fc1568e3b275619cc45fc1970e8a42b49ff41d5830e0a44232804901ae00dc8d381fd0c3e48040ea83b3876609a225ec9eb136e258c2b5841d184e1c245c2816b11ce23b425f84bd000a381c5638d43171622fc3d284d70c8a0184a9c554f80261162aa6c311026a0fda7a7c9eb136e26442b5841d184e1c245c288e711da1bfc40f88af1e9e04fc0a090ad0e820ccaaa5c98915f22672aa4c77d025a2b7aa8ac2af2a29551e913953aaa8b2784aa1c9eb136e550620e9120aa7f03d42b1553b88ce036c00680d908ca54eaa9ec6730e8954ee2c78f59006d54e6009847108b154de1b58291040254d60c3823eaa6727a44f894ef8d0a53ba684c58f05623422a98cd232a5f11843f0552d91fa37d4a7ac39729e954ae4098df4aa531a3c21f85c4aa4f3ba4508950aaa4b227c40f8ee90f66201489cc32f22720cb20c0c1ff0301548e05185feaa43239c47688e515d63ddc4578ab92a1642fca834be588ce1354271938117c953fe06d94ff1f25137626e951f80da0032a8eccf5130d546e74b873aaa333c446da551786a236d2a8ac04905d1544e4c295119b6a30ee2968c3aaa1f40ec1559501867e034ca80550d95d63ddca7a4e698cc226720dfce690e8a091412781be81ff1c2c4728ab911da22bc85f88f10f42239c7bb8aeb211e542ca7987b314662c344058a1504fa03fc1e8550b8c8254261ac872aaa0f14e429d8a15146614a41ad872caa0b066c34890acaa0711dc2cd55018402009aa7fce3b261d426e47887a111ce2bac1ad909b0e593dde575889f0c7e3ddc89054f38ad6239c44f841f11ca2ae447688af217e2bac5638741020a171424694f30f2953f63248f9306e2119c06d800d0b1e348c2328f5929f7043c01b50758ee2427a139c27320e942361af908ca9f33eec2aa4c41881a31040b050d3845a434aa7bd0b70a46329c77291a30e5953d68478fc4a9e714fc50a8a3329e314b47b3872c883f107c31f859a90531e4c41487ab0e861d1c3458c471b6a0e641b051df8ee2477aa77c74329ca2422566c8e711da239444f8aeb115e2ae48378c1d19762fac60890bf159a3f3a855c89f15d642aaa76c48302c153ae08380ed026d53a6608848d18021c2c47388e5113e2c7455c86b917de) (ReplayFast.packedGroup 6 0xaee668924b13ca26fc31587091842239c472889f15d62ae45bb8bff24ea32ec5f5843301d620a43d5816b05761e2c26187e6a4974fbc21d924b0e11519607290c4a7df53bc4e0421d83fa0374a9180a3043a51ac05190cd23020c8c668930313ca27343158c210e12239c4728b13113e2bac3dc8ab9194e2ffc93a8beb0e8620a4787868d02d61ffc9eec1f30c2949d63208c21044a1caa10ed46b2302334410e89e5135e18ac5e95181a582313a10ecb8f19a21d0c3a38b510ce61a14348838f13621074384927511ce223c47e889f091608745ea895d0c421904a86899f052a3ec423c92869e13227c5758bff219d07f64bc80a312e22e3c78480dd03fa1c244b9897b11ce227c23087430ce618142b58b51188246044a693dd12cd4606271807b1aae2f92866cec5282d3c265c780dd21991b7647d800c897b10ec22b448f8fc254020fec1fd12f1122e20e856b113e2bac548841f158a42340b587ab0f5e381c42082a3000a10d43de41fd81ba028ca9181b30d863c248c089710c0a122c2b5848f136e07f44c88963184e089c14f870902d612f4473847710821b74322448f8ad61814651848f1302254c38493dd853e0d3447388e515d62c7440f8f771572318442f87471dda36d440080e9059e3eae0b58ac8891f15ac651841d184e1c2447388e5113e2b1c5758f7715722f543a386411f5654444a7448b93b226bc4f5895b0e12239c47688e5113e2b1c5758b8b15722b1484687430e8e094c9d587ab118a1a4c247848b22d14eae5ff86fb0831460638488e5157243363a187470ce60e3c80acd0926253eae846816b0f56381c3f382bf09a53c2630280dd0146548c3618f091f5627ac4f089b703fa26442b58ca3184e1c2411388e511de2ae44498747071e4db477690cd10ca275470286449f573c2406e80a32a4646047d589af13121c2447388e511de2bac55c889310be1d0c3a3838f04a64ffc1ce90cd276a273480a872ca3030adc4d689870e12239c47288ef16262bac55c88930e8e3a141c7936f219a272c70294f6a19b11847d84fab9e120adc06e856b19463eac38488e711da23944778b1315d63ddc4578ab9112642fc3a390cd13562604867c85f2a3143363a38f7715d6227c2b58bd50c825434a7b95129f573c2406e952308c23eac01380df171e15ac65187430e8e1a441c78fb1219a26047428994a19b15ac38488e7113e3ddc5ea86411b6a43327d5cb8f042a15ac65187430e8e1a441c78fab219a3a144ca870911ce2bac7bb9510a19b26044bf87092a1a239a7d5c2911f553ec614a83050efa2a241f74fab860a0dd43be83ee9f3f163451c4f0981ba1c244728ab90e8e0e3c230950e9bf71ae45088ac497e3149c31f872881bb03744bc4a2b883a227c5638a2a979f135c267806317e12e763269536959b14e429d8f112a321eac5e7874481ff036caa840dd8146548c0d980dd19a203fc4ec9267159a276a07fc0dd01463344a9181b301fe27ac4f992c1159b1c2443ec8e711da23943dc88af157230046088fcf049e123408287bb0fe20ece30b8147033d03fe07f80dd07661c221b5c36b030e0aac171485f8c823c221d9c8e712ea2bac44f84c729ca1a2c43e40ff81ba028c66880ff13b2499c4ed89e1135a1c2447388ed11ca2bac3dc88af157230046088b6f1f9e093c246810510fe1e544008523216e1cb431994c71f6107f65ce954281ff028c06e8cd12a463e7c07f870911ce23b447281fd113e22bc55c89eb13e626dc4c89543180230447e78c27083a2fbc31790cc83fb33440d986c311ce23b4a79889f158e2bac5c581fd19a2239c44f94f3083e239455c88ed115e2bac15b885f07662b3429c853b1e22464485b89e50c8250ba42fc54711ce227ca798cd1184e2f540b28227294503fe06e80a319a2548c0d986c30e12239c47688e501fe227c4578ab913d627cc4db9543180230447e78c27083a2fbc31793ee81ff239c476889f158e2bac5c594f301fe07f66fd90cf0a4625745ea8ac510bd03fe473889f29e6107c5758ac706460adc07f8acd2322148c85b89e50e5a548420e81fd28c92b364e68acd139d03fe2a382b711ce0c8c07f852d1f55433e3158bd49f57239c44f841f01b6309c5ea82270f5e1fb40ba813d295d03fe575872d0682309c0b280fe9f3f334436182151f563e7c4f589f3136e2644613841d0e12239c47688e5113e22bc55c8bef180230447e790cd849e04fc2468aa727ba3bb27cfc21519a2460438488e711da23944578ab91f3e4eac4e689cf219a26aa7cfc70911ca2ae447688af11ce2bac10a82b7030e0ecca5190cf1e223e7a8c0c21519a206cc36185472a721c2447388ed2302227c5638aeb1bf62e2c457885f1432167486f872b0582262c4c094e9131154e62a38215030e1c24a51c2b719a206cc47390cf294653ce4d78acd1361528e473889f17aa14b4473889f083e239455c88ed115e207c315872713ca262c3d587af29e642fc54887ff0fda05140ba82a50655433e5758ac7197630d49b389b1060a10748674fab842a33447d5870911ce23b4472889f115e2ae450993ab13d627cc4db8c0118223f3c5f78a91083a4fbe127813f154e21fc9eece7d276d4eae6fd85291f3d3eae7d589eb13e61c2455988ed11ca139c4578ab9271730046088fcf049e1234968c1050f29))) (q (ReplayFast.packedGroup 6 0x239c5758cbb12f55576aae89e0aabf239c575897512f632ecaaec99b17922562aadc9d9135a519c4de55599312260c93b8bd0aaaf27645b689bcaaab26bc63c89a8aaa70ec43a940ff813a03fcaa75551933641e44c3554f8e9a45747dc95498d4e53ea07fc139013a1d643b280ff2a871c24aa0c8e715d62acc4bd553f86160baa559d36728024904a1a862b20f226548c8899881ff03fc04e86e102c21d9443084e309b6448c03c90fb0a3903fe04e87590dc205843b2813919a21c24473889f15d62acca9f89e11322258c4ea89f3136e2fbc07f553fa6ce500492094b90c5625744e78fa113612ace5599415934a26444b1834305e60a7c2094ab39b160736a5c94148273027434c81cd0dc22acc09c55378266158a559cab30139548e395897aa6232e5486f4ab38e9e1d4c1d4930c827307346ab80d302710e161d68ab282730734370952326220734324862102721c244738aeb070a54dca005311839a4c446ab553792f652e6994872aa62303345cecec503a90e1638488e7113e4c44aa2407180e2138a0e6cb9d039a058404e869908ce11841c2531195d64f4a1c2d38103ab4acc27141cd813a07343b386990e99073604e86990e9a02747dc809d0d32118423381cd013a04e45ce87590eca1bac23384610e12239c5758b1d113e0e14988800d006a4a3412f844b0ad24dcc0689123004e140411f816503aa5004a5c89e1152226daa5cca95129907564b8897b03aa259a5cecb9d01394c469888fb8973b1194a5c413982722e746ab8be59d8a21825cec13902c217fc4308161013a118434c8027173a2f92922c2d711f5445e8ae91168273027434c81390dc21d3271dc5532a7904e6a9b809d0d3249143b385ff052a1bd409c802308ca12da09cc6990ece1d3c51d83751c7604e456f5245813a1a64922802308ce07343df5515a482278298fd31f138d07369c081cca63f508c4cb8af91305491651d809d2a7e54dca8a85ff08ca061c7dc838f021e00dc98b8341248a26ac4ca8c151239491698f924512f5545604e85ff147638ee34c8e3b030e550430f822f2a295506185858d2a724802a8ac4672a2a0032a9fc759204554f64cc8af9130954e6035800caa6f0274a99c6990eca1d32a91c6e31e9e355a856c8af11a219fc85682430d99548631b87ab1fbe0b34703859909a5367e6cf8e38944f016c51355198c6e2f3aa89c7370e6a11f474b55118692087c662550f8dfe38ca051c56b151e289c2cd409d814602742fc550d8f0e1cd2a7bc94f05f22462a79c08d001953be37f84d0a3171c2433d918aa9d315ac61053e9933a0bcc4ad406f86f20b8c17582ad06f21cec50e806f261d4bde9f492f6a98f1cec95f80751439528e1b78736a8d7148c83f5447857e167a9fdcd2300194fbe22689d0a607127c36852b78412058a93ac5270e51492e4fc89a527f62642902c91912362be44965181936611344db5075938611344e340ff913e2a440b980fe897f00fc0334065897e01927e2c7730e7a0fdc0978b169ec7416c43e4e698f56390e70392050f1538163449136991b0a8c002409d813a25f25f9c6e32a7e2c5a515c7370e6a03c458b487da2461402414c7e107460fca266c89f163a133442047a7800e01fa253c305030e077a227cc37288d027604e8978866b1ffc124409d813a25ca07fc29f02d628ac5f98840813b0274051952319a206cc07f87090d0a239455c887d1a4903fe04e897481bb1e9caa7409d92f2027406e9523014603fc38488e5157253f44c38e85089d03fe07f870911ca2ae419a89891d0a39a207fc0ff20ea129a19ac6490e6a1cec36d833520291dc615f8b96894f1c244728ab90e8619cc3a3838f202a119c324860508c21194a8d938112d612dc38488e515721d1c3a186910ce62d4447788930ad6239c44f87250d8620a477687c710ca129c4ab82bb083a1dc2414c03717aa309c1458227256e20a2559cd09001920a64c2898112fe38147fb8fc4813b02744bc4771913e21047b1859e813b028c06e9523013a25c21b8c34305e60f2a04ec09d01ff19240b0873b08ce1cd427184610db6280c9c0837125650276324816101fe027483a925a813b41d404e42bb930a0a7c4ab409d8e1215ac4728ab911da22bc32486050e4a1b0c04e84610e8a17148568c792a3625ac12789551376309c43f81730f8e219415d421d820e00da07fc64901fe136c27184610a0e546c6db40ff92e615ac38488ed115e239c44f88e51572139c0fe809d0e8a17148568105049e25ac2468795083a309c5ea813f044e285473e8e0d170902762308465096e1924a8d84670e1215ac07f88e7113e207c30287250d8619cc3a084910d224e0410e853b0ee2309c5ea82270f621e5c50a8e0d0f96230c04e47719302254c14f8e171c861dcc4ca44a78e12239c44f856b184e2f5411382bb9c1a027210ec98512ae00dc70b828b256e266204ec56b0e1223b4473889f11de224c5c58ac7083a309c5ea8b8509ae191425f8e7d0036129c858816b08b2027403240ff8c92119c7c98371052203fa0fec77119f9037605180dd03fa08744ef953313f908760fe80dd014651ac06e81fd2302028c06e81fd057608746688ab313ca2624315870911ce239444f8aeb15722ffc93a8beb21be0d444144ab381ba07f498142bb95660aec9338c8d24e1) (q (ReplayFast.packedGroup 6 0x369a734c4732a0532865ef894c8b5303fc2d48600917f126c88c482192ce1c24473897715d625d4312907912d116a6abc8d1101fe22fc410904903aa19cc2d489f913d626444f989b71fde15cc38489c711ce23b447287b911a222bc6ec8c4b085e10d42808d770c2e448c31481f101be39a22d4c0ff117e4f5c07f88bf10424124650870526c216a2824c03300621aea650c0ff117e55e404e882114ce32848b185830e0616a44ba923b093644642348751004600943b48389209148ee38488e711da2bac4bb88af0c4a4a2a650c49b009a10242804821917e16a407f882113f227ac4f986750ae63fbc38489c711da22bc2e2842f0a0213e42858a2e904302743a68755021e55e42d4809d0ed248ec96a8d11071e22fc07f870526c2458c410818b055a0abc2de800d08ba19b40108ca0a6c3416ca4f90faa5ab55e445f8a670812013428080ff27ad48ee04e85a90ed22d2e01992d490432d2c91d882116c9458e4c4898d13063fbc4c551618ed2404245fc0ff117e18027a7c467265922fe4bd809d0b5255e42c08d1126a6119c07f88bf08ca112c8b1846122ee4acc25c802701be3d3c07680f10ed2157c28d93c30eaa4d848b085b12a7d458638488ed11e21e844728b7711a2239c5758ac7071e4d8431094b9131226344c0898324ee00dcaac894f12fe1064a3082410206122417991611469458e28084f922ee458c38248bf9a2222fc3005345a67656149a245a9a8ea03fc2d4900b92f61c244738aeb201516a62d480ff28ea55ec35d80312aa555ee24d85a8aaa755e468881d4a8eb55e42d48d11013a1abc35880ff0c02119c2c080370c3216f40bf93a4917f22fc9a9c1891c5516a62d4897aa42315dc3c5500ba83e4d4a2d4c0ff2af6484480580ff0c020274abc94752aa61c244738aeb11da22bcac2872d06823444ac085a90e9a0f743aa5585a876508ca128d731c6d16a638488e715d61c0c2d489752b0a0b8c63493a8aaa7027407f9475006a4844805874d0eaa0f841ee80ff0e1256144738aeb0c0255e468895532b015616a1d94251c6e189433a94daab031ca431085bd03164d12aa9c0ff0c0255e42c285a914ce06c40ef8015011a43eaa3ac03500661e24aa95211aaf2344404e80ff08ca402cac0915b013a55e468880ff20165604a3a80312422560e0668ea6a4231604908547581fe180404e846508ce160401b8461274e3a9c30d80ed01e251d25fcc30517f1560638488e715d61e243a993610c424432abfd0b712dd55ee04e874d2af61e22805c09d01fe55e4688900b0f1255f689b87529aef15cc6bb500b813a402cabdd15b0ea9402eabc8d11201555e607f85f8aaef4a545e05575893600daab9cb9520f155c60858111018d55be993956d8e521cb48928635068e2682ab5c63512ed55a6182817d05d54c961829324aacf279c4ec94250c6a1ca2ab2c0311739558e14783ecaac30eac01b555d95d61ee43958ceb0c1e19d4aa2c98d20f22682886d41f0e51402e01981d4983726dc4e38bd912c528ae3ac8a2a8dab1a9c80540ff92f203fc60d809d2aba5514a52910d0daa29743a9555d813a03fc60d915d2a8b1b84aa24a4d949a00daaa2d4a5221954f6209894c983703fc04e8c1b0cb2306260dc09d18363ee2a8ac21d0ac5523608392b29837027460d954ea22f0eac88b537b88b6009a60dc97b013a03fc68886e10eca1d9c36d951526c20e3ca46937b006a0904a0f870911ce2bac4728b7711da22bc563953d2a961cb4394822919d618c42b98c1aa6f702743b38eb6a09316a49bd4c1b98364c7c5b694bd0d0e14dcaa2896a98370d0460d90490e09306e38185830b0a16a4204800d18360ba2aa2cf671469523604e87650e12239ca46940107fa254c2918956aa2b03fc6889136a91b02743b3948ca6c3160494692118c3e3fac2de46eb95d61ee43755137821e075277bc5230e5a23f447b881d10d6284e20e84cf0dfe0cb2195c34715d6207c83c832b0c423bda07fc979013a284c07f4ffb874e4d82509c7672a9d1a5617b88d6849b03ac09cc2251db103fe34a8a2b0e1204e44ba897b01fe04e4668897111ce2bac44f8cbb183a11cc12646eb97d618ac1a0833f03d61852126caeb19762fac44f906f044a03ac31587b90646539430a8141049a44da34ac09d01fe1b6c37081610dd61d942ff86951ff6284c5268755075a00dc22d944a9ff70274aa28fd08d2b17fc04e80ff0db61d643758765064604e466893730e16239c34a8ffb1c6e55149089514aa8b036c5268755075a0cec82d90fb006e1c1427c8093292a02cc058815902be077a71bd43513e51a5604e875901fe4dcc06d8765064604e466880d920b638dc34a897124231c2c47688af11ce1ee4575889f2ac248444ad896312a2255c4aa8bff17d618ac294843b06b218543d583350b914846385956111ce1ee4575889f12f61ae45f18c1d17d618ac53b906f08e60d7c30a868902d644da34ac5ff03661d943ac8cd10d861cfc4ed89e513e625744cf89cf06ae0bcc38488e711da23c444f8aeb171622bc3d08bff158a55744e0852918f210ec3d58a330b9223144048251218a1a5475684a09c6f43ec71b84f89ff73344aa2921113e625747fd899eaa8b27844cd8ffb12b14846575889f197626dcaa289630c5e4842aaec8e715d61d644ba955d2ac3) (ReplayFast.packedGroup 6 0x20c04d8113017e248a784c30d117a38044988b2b12d218d45a74edb91fa228464d4e01938626ec4d48d1f8c6a417a5a7d2ab19352caea1d841d22b255b2498c9ab136626542568635087641e447e88ff1142215445688d11616115c59e8c0502ca003c68f427192ce25c424588790b5215ac4be88bd12d625dc31a8969068e41e413888fd1202240c45088930f42244e20f896d0ad622842cd84170976203415382a5126625bc443878f04f23fdc08f8edb079d22f63b187512b1a1d3243cc48b2731203e980898c8e5f1cbc4ee89ad1396490492187a313791cbe39f907523021134a0e92591655122e4b985a90e5e2dfc4be897b0e5e16a45bf848b2806284440785f70be2259c00b8cf510f225b4499891712d225bc29a929c90f301e418785131f15203e4b385a90ef21cbc245940316fe17dc2f88cf5061252244698467173a003468d810f08c20ab440783f0891716a478485a90e5e21e4ace85f10bee15ac2458931117a260c49a898124ee25fc4a792cd08761074a9382ef06ae330c5bd90210a5654b245ec5f7117a4ca42b587770c0a10745a793771226487c28a849f0ab92d3e49d899712aa0bbc14f8bcc917b24e44a98995117a0bbc1ca952a9263259c2d485f70e5e21e4ace848b12da1ddc4b594bb126213de499843b1a0215ac48b8fd510a6214442d8969113e2b1c55c8a9316ee1e84470952717fe3da427b9068926314545c1448b8ad616a4ace84610bee005c4988983126a260493b843b169e253c245885310e63f5427989190106380409a8515018d2d3e1848a890c3924c62d4959d08c218145a793770aca25b4489c56b0bee25ac20e84bb12261f9c965886715f624c22b2c7770bee005c18a81350a2a031c2b2904f022248aa965c4bb083a15ac7ea885310a2227c5638a9316ee2ffc2cd8c2d18f254145e8852d0e4e1d04a924913922a244c14f81710fce22745484b4f86122a245a7896c9e6704d428a80c7209e04441f84b4fa97615ac4b5861d883a2d3c14e87e7113a219c548861d09a52d3e20e82e505c6014c0b28b4e96fb054c0064acd9336490c8984a4988762df243cc5a91e664aa443c898313022614a00915290f325bc56694870bee25bc43c8873259521e62fb856b12de3c4442f889f14922ffc99e8878959b15ac4b788ab116222bc44f8aeb112624345ff941f1599521e47e8b79290e25b2965c9092596508ca43c53529794b2e788885f0e5218fc965487990f224ea99ed2cb12162de4834853b297a25b2965cf6f126641a62b5950520d210e451a4a49958e25aca0f8a48a55316a4843d05b25f141a62e2868f14692b36788885f159a3b92799c5a91e1317c44b84ef78242029a665d3750d0a486a397c97312f6553c397897c983b2db4a7288aa9423416c8e2472f8b5217c42fb954f1e661cbc4b88cd1142230744c589c1139e14d46518cf52912270429a843b1286249c8438ef50836227447b8ee9219e3c4459c87ab12162de445684f52a0a021c3db4c1d8b5217c4397897114221a14a7288ab18f225b2508d1c5085e25d431586851996238e20690288e5f3ccc2d485f10e5e27644e689e5135e27ac31588a3883a46445088bb48e5f3ccc397897b0b5217c4aa792a9290e2acc47b8ab91146238c4c58ceb139e4da477b48a393b64dbc7e7472f92f616a42f889710b5217c4aa78f33114625ac20e872f12ea238e20e8685183a22744598a768e5f16a42f8954f0bee264c6be8d7513ae229452585230f3e23fc26b872f00a60d041a689650612238c0108f6291473c2466888a313c626f4aca924320d1228e20e88a3259627044e78e3722a54b2e3158685259644ac47e94230e51228e92788a31ae93c2666889ab135226044d689b92b2614d46078ca312123c2499e548d958e56246165487936e26544c089b1135a26e4ac9862b228549b620e926c9e67553c2d485f12b3a500c4b68f3312e5500e2879487291a137a799ccd112fa500c4bd8b6d1156227c9b88f3312d55626ac484d2ab3b1424acdd05b09f156664e4868513814cf66688b6d115622bc44f890d0e8a4cf420e8d74ab2f459c4b25595a4ce278aac9c9b10d0a26e2539ca7320f1553e2d4875f2a9d56464b689732b1f25ac4bd89711b1644b2ac6c6af22b5562e3a688bf0ea156260748f8cab0f062411f4dad8aee36b2ac2c4672749289e2688063144d54fe5a587549da322cc4654d138a463b422d4c5a912f109c6138867f1a25527e0c685bca1f726244c6898b0cea17ea2d4c0ff0b5218022fdc98d126a30bc4bf45a9813a16a407f85fb2516527c688953f2092075424d86bb1462096c9eb905b21f613e4891851f016602c407881df0b621ceaac0c49b08d155ee271886115e62bfe57f873aaaf32bcc39d85bd04720e0aa9fc5a901fe17eca4f953f27ad554e4e78121124d54fe04e93350eaa4d8495990fb224601345a58a2f004603c453384690e761c1482d800b0b6213e415a80b305d5540e3ae8cfca9c744643a8549f81fe17ec38488e70f7225d44bb935392e64d4c4b85475984625b29b0c10f0ea94d4e33a9042a5ab0b244a64f218f86328611c94e28bf716a407f92d50bf6027499a85810c9e34442de816529a23c844b3896911ce2c7465052d58b520274abc8d110c9e16049a993350b7a062c7a187c2a5171d6c67e523b8eba)))) (q (q (ReplayFast.packedGroup 6 0x26f2604c97d0cf631044c18c091309310633d8d03121622b4aaa8855083a3b02614c8bd12ed307629a86ce981345ec63c4b2b88d2008c8914a718ede2d4a245c23b232a122c17148bd8ed646ea40ad1b90e6d122e025807e863726bc4f59425229d02be6da8744810725cc2d480af06363444660808284e34b4c48140c9a26e1d42041c48b0b520c6c04194190ec21d3413380c909361aea064c5a928321d843a686af04ce244c1d8810b08c245c204dc2f5122d020e4bd848b0b5202bc18d827101364ddc2fa808312ee25344b3834d04e216a445e896f12d6148c63088fd1202240c435881311261e842568557022624cc10d8917002e205438a87130192014ca3a48158ea20e3c6e4431b863616a4ace809b0b5202bc2fa9330863716a405785f51a22026c18d88a926610c6e2d480af0bea026c24592eb013616a405785f5091629c440a8b2b12fa44d497492fb063520569bb8bbf12ce4cdc40a92e8977f4f8c4a74b2b8ef61454729431b929e2594747895126520c6c1ca843b121233e47554815869a07049a4894b102a24ba538d2d919ea44d49748879930a500429a948e815f16a40578a1112f625c453885a9015e21e424585fd013625b44b393770c6a15ac3978bbf297223f447f88ad101a42b426084c318f223f44508b0b11ee207433986750e9a1d5438a838f165653240b581731b5d2efe3b1875107562e72595c8fd11422c2c0b288ff11a222b442a86350ad6255c2568c050876115c13585c9001e3472538c48b12ed21e62d480af091621e44fc89e11402271c2b5843b168622ac8bd889f13aa3104454479d8fb625c2397cec5115102be245872f015e09c653885a8815f1cbc2d4848b015e27e44f089b7138e09c42a3876118522efa057c9710e5e16a404d848b015e2cac31a8c091306260420e879d1db644aa604cc0912d52cae4e189b3183a2cac76dc673222102be245809b0e5e16a43b1874d0ea20ea49bb80af1a3f126c48940af8ec61d343398c1d0ad622f40578e010976203442088fd11564d1260ec56b131a270c93e895f18f20a7c7494c098c6a3b6ca5c472f8136122c2d490870e5e151c810937712ee25c42b5844d0c6a26e473a841d18111cbe60e8d7328761cbc92089b91a3e275a18dc67b063544d6a0689faa237098c0d850fb93f219ec50048f391e6203a834c9dd0cf6278a82fc991136e28044ea892d134a258c9b68e3ca04327e44f089b71402271c33d8bbe983b30746b9c9e104e226da60ec72f13f626e44f1914f13911c661428268813716a404d8c1d1a22330438c4d1ba8be25b238cc5a9013630746888d1b0e32136a68dc48b183a026c68888610b5228446b988a912ee22fc78484d509b6138c89b87130a26346c00685830e0a0b6c16e83f10b7a25f490d89750c4224247eac7b91aed3c262c289069ae7344475394cc983b026c2d48c1d1d8a330626d9137285130762d4809b09163304333816111522844668945d28b649546b9935b183a41d26b9c9fb139222fc60e4cc19d8a119c26a932a95431d443a68b4b223122fe9ad867513e922a628784da813725ec6b985a90136122c66088a9117e020a454c5a92b361c4cac540838b5217d424588a90ec61c5404148a98916562a057c8a91361020e00b80af0106189445490631e122612454c9ab115226a2041c9b11382267c6758e37139e12ec21d92ff1bba23f4480886b16f2224c61184f30aae014c0418113017e554a057c98d138627bc4d9927d128a50ec92989d10ae6077447e886b16f222b44068fbf17a22a842e482a7015d35ce4bd8d73198216a404d85f5091625f49ad8fd51ea244fc217897712ea189462588af115a24344678d0321f53f564bb897512d6418c4b74b6196c217126b9c97b1982122c4be896726b625dc9a8896d1ae625d279bc39d0f2935ce2b98d73115622bc57587b9121a350479b86109f17516c4e086fb22f1330604d8c9b8b023d3a04dc97b0136326c43cc87912e1326e2d4848b14e3566c38987512b161d34087911b14e13176119823505d1026e04d897a977f12ec20e8c79225622ac31c86372919026e04d848b177e326c62e8970993716a445fd4190ec222fc3a64c5d977e122c62e844d2302107489a4c5d937210749524bbf92e2026c2d4848b10f21d843a686730d621abc48989770c6a24c45a7912d13052d3e31a8c9b083a292c89588ff20f2265a498c63513022654aaa8c5d20f1244e8b0803691e725dc31a844d13722d3c4d3487989161f6a407c80f13251f6e9cb897c84e327544e384bb0ad627e420e843b095a1b3c9c68cc10a6614dc4298851113e2a4c548859b18f2089c3ed409b92f6122c04d8271131a262c4c08987130a19d489e42718136122c13889dd135a276c83189ca84e316a4138830d091621e44be809b252a33444898f8b1c0224c482f88f3177d3e2e3b1874d0ce62efe5df8e0120be30744e74bbf936230744d44913938626cca1d8bbe84e325c424585a910f225f404d929519a209c455988fd11fe240448188a111261e844b4896b12ee42b41a389129e1324f44cc88f31a1d09c63b1874d0ce625ac4b7913d12e9026e43c848b0b5209c404d8981130e10743ce409b861a25f478489dd135a272c92089bd087612ec25688bd264e23f4480886b10aa2de444984d108ae13cc2ab8053001e) (q (ReplayFast.packedGroup 6 0x12b425e4aa1a6ee2b345508988959b25b44b98acd135626e44a989b31362564c607834d17023502566c4bb159a4d6c8d2890915d63a8471b933e959b275c97089f50ae6344a3edc4f701061d8c38d871d062a14623d1c1ed01063e1c4b984f726ee1e8c3ed8aa1930a260c93b8993131614d46e247db83da13dc3d18cf50ef22bba3d1c779222e1d4227bc4f712f516a628a88de89ef259c4b481ed0f4616a427b87db12fa25ac4b98d0115420a9415389770cf6450ca088cf90c7618f429687ab0f1610f44b64aa19a024ebc1a38acc8fb713dc04187771f0e1f6c4b38969002a32d44be896d12d612ec5508972996b062c186903903d2079414581b0954323845508dcf12ea1bf43428d1a95430e541a3883911fa242c1e590790e8a09ac3108e5a8fb71454187872289ef50643b0874d04ce1f6c27b83b08b5316a4550896712d225cc994937712fa0e544bb867b159b385463d4aa18b521e8c0f687db81061d843a68aa10b02186476d45a98f46020c2d487da91bf0c5c39147db8eee1c6c28a896926ee259c994896b12fa253456689168b5316a4a0c47a392f625cc3ed88df196a26044c294011306264c4c685350f4532d64b781ed0fb6237c65a8dc71d59237e3ed81ed01063e1c46f89851306264c29a8ccb153e556246fc08303da1f6c65a896f11be371e2c08dc69f0f16043238edba5e616da3edc96712d607b43ed896f1d5a160476d4ead810625b44b484bb0a462be447e88ff120221ac42a88d111263efc20685b70c4225dc21d84ad0832115c65c86d30aae09dc7564edb92ee25bc83189749b9f20342b989749987061454048df92d2148c57c88fd198621ac32388df0b6d371e2918cc31a3f2be44b44cc391ee2ae4665897c996b26aca0f8cc296ff3a2c6e78b3891bf10349a3480f82ae16e23edc75f0ea216a653786a71d6d13de3af810f0ea107b64bd81ed010616a457481ed0b522d3c27b913f0a1213f440787db13b227744d6899b068e278c834936f2822450c63d852d0a56188446f86250c7a2424233846508c21ecc40f8fe7006e20141209138969f142427e8b4f227d203e4c4880f169f1d8488947db92e607b427b87db0b5207b42848b7e8b5325c42d4897291e71dec28a8dc68b5307b42d484f70ef625dc226897d28321d341d48d1e8b5325c42d484f703da23cc4c49125101e260c3b0874d0ce644b2479c97309ee07b45a7876111e52d3e2d484f712ee11344be874d0ce62d3a5bfc0830e351f6e3b087da926355aca5c45a989ee07b44d789ad136646044dc87610e9a19cc49844f783da020c3bb8cb505da25ac27b830906260c54574897126ee1f942d49277129e24d456589188b5315ac6e989550b5224ea3f2c9bf12b62504755892489ef07b43bb808309ee142438d44f792ce25cc4b881ed196a2dfc4b6856b12d61ddc04184bb09ee0c3c9bb87e489ef12ec3bb8083197a13da5bfc1ed196a25ac041896d0eee145425d8b7f09ef25f46e99377061a13da5bfcb7f14de19ccac74eab89762b2e17a8aca9d270a540f381e902a6466c0ca83f7047634fa2acc29503ce07a40a981b104ca098c37b855907e9374e2b584bb0fc92b361ca8acc8fcb3a4c3f24cb583da020c5e2c7770e3907b64bd897112de25cc2b5896b03da2f144bb41ed83da1d7c3a8915d2a9229ba650c9d5139627349f789d683db07b44b9479d978a1bec65a41ed92f607b43ce4b47a30226b2566c2f100c221de5a38df483db25bc0f6887713d627b4a1293ff2a9623dc55c8b39210e26fa43bd08710ed2a6e6d782e505ce4a6c650487792f6507c56681ed9b922a6c189831518d625bc9bb81ed2906148c43b47e5897615ac3f28a4b083a31e490f859b0ce6455a54dc083153537260418a9c9b5f0124077807e949f0a7437f8a4f05c9347674c84ee959b2b344b34ccf853e3e1a566c97d198625ec566915512d9330e4db89b91352265429a9130979b25f44b6915312e116a61a68bcc83db33d44c040838b52020c0f68cfd0e26137c26d80ef02c228749cd41ed810616a40f68cc18eae33f2614c983135226ec4cb8e3d123d302694089b297731c7c05f851883db16a404181ed17721db49064bb9810616a40f685f51812566c3898bb9266130269a585f10bea302489a8c6b25b219ec67a8983126a26144bf843b0a6a12b413c8f1b11961b42604d34b0be23444604897d12e64d6c7c585731a36242c6bd8d0325ed302632794cc97731cdc5dc8e9683db16a40418c2903da1db439b8735047a3d0c5f9c73714c62b4a0f6c5a9210e07b2584c96512962d6c49741ed9852020c2d481ed0bee25cc9bb8b0912e233046044b0993ce26cc4ee856b17e507b661480830bfa07b4330898913da27644a0895b24b62c244ce4cc18ad61b0c882876f1b4e188492688bf1982264c4e48e75199d3306660856b083a418489589ba998326a44d5917b2aa931ae67a8988988325640e089e297e7270c92c925318d521dea8e856b19ea45244c08935259a261448c841d16b61bfc66141ed810616a42fe876b10ee07b45f9873490ef16a404185fd0ed630a4a8e856b25b233d44c19277130a427c21d853511b221da614c0830b52347461492a912e622f46208a71198130a62d48c29010534763b6951299833024a2e4c419852408c8bf876d1812278c92189ad1ba6) (ReplayFast.packedGroup 6 0xa843f347998e0e371c18d8d0b117e19cc4b5879912f62f5c537897697af253429184bb17b221ac5eb8e9517b22de433e867f18de0d5c66381191b9e0404446889715d61e848398fe497b319f433f888f11fa373c7f286c50c7a18ec5f385568f3325ac6858bd912fa1a3c348894d0a6a148c5e4879911fa24044358b7911263a547438dcf198d2f663838dc70636342c4bd88bf8ce62f6460188bf13f64d6c2c0864f1b5922fe60186730b2619d433d88bf237216046d6c61f25e608041048a429a1725ac18d87071b8e36b447e890b1a1626647f989a50a46303c4d38c55133e45749a74fbd870a3ef452f4ff39332300c60789a69a1725bc4a6831b12d636b448588fd0e0e371c7f98d0aa04b12b47f886d09fe7300c7ce897a9b5b25a46d6896e8b4b10f42d24dad92d636b45bc94671c0314d44be4dad929a1c1c6e3831b180625ec4b5896f10d6148c74a8fbf17ae12ec5bc88ad279614dc5b68d53081e36b26b9c5f114a1342e607897c991f14a42938ff0983b1b3464783d298071d5c8d644ab8c7612ac29386cb1a163f9218dc94d063625c21e2c90b119e223c1e28554863725b418d89728a9b04642aa43c58e920f14368431b92de15344b5831b183a15ac25d86cf18ca14cc29b885310a2227c5638a9322a6300c84a8c7898cb10ec640454d8a9a25da18dc97106361d5c39a862112da25ac4b9912d0ce62892398c8a117a90c6e2a687071b8e0c6c4ad895312ae25644b1895f089a259462a895d1fe644f218dc54d0e620c6c513c9eb28fe2802398c54d0e6235cc4f547318a9a1c1c6e387311336272c5138c5588ca2c8a513c9dd13b64b9c47f88d1144d2c8e06c8037070b036c1c24a27a04a2762398c54d12d625cc4bb86350e6223f4919473192de3804291886b114212ec8ab8e9516450e1623383848637328439893910a460c6c4ec899b248641a462a8bc88637289c4df831b13cd289e8aa90748e6332844f689b91cea269c4f189fb0a460d5c31a873111fa22844358c65144e2c2a812c9dd19de276a591c635014515363838dc70a9a1dac812454d929a25ec4b6896b245625f42a6899b248649045e488fd16f2556a2a6c54d139a2674a128bc911fa21ac20e8fbe8a9b25bc4b485350a4612ec5e488fd11ee24044358b7916462ae44498e951b3e15442a68552a4571c1c6e3915d8ebe4574915523188ce530a915c75f28ae487e94b8750a43741d44de4b47968e26e290ccd57250d48362fa8e2ea3fb4e544cd50538a462b1c57590531f7d30d60c58701183307a40f282570361205633a88b920851d663ac8815183129462c08a50979b148c5e64a4f958e2bac4208c35149d3b260908ec8a37741e49188728a373278c32789f491bf17dc46f504f91e604d418a85150bee005c8274e9386263a4c7ed5159851645628d2c6fb140231d44fc4feb9fd6187a8c2c6f719d333a437851818cea2fea8bcc2f1122d345e18b8d169ba7374c4b851718012002c15a51598bee1bc28abc0630a4a13428a9cd9d227228cc706806309a144e631c8173151d1eb634687aca0673c3481951258e7e4a3a6b1c6231ac544662a38002917f1b0c45f51178c72548209dd2b302753a4e3be8e92a2231cfc90d50578a7a415a2b3c73f0acd2dee21f8b7a8acb159447950e7888a528212ac3a304a941f608692aea073162c9444059856e0162810c3a329013f9ea708d929f6b0094a494f8b801647f27a1c57324313b9e00591849d5b0a7c8734e79864639e273dc7692a6d0e163588384894f0a3c25348bf8b8222fa0b3c57702cd396e14f93869c2b0ab49304d858b0a36125d4c77517511b563b386d48ab70ab42ad44ed8afe13b2708c10727ed372651987ab142a37243c54d1d8c9e39ea2a6c1190a9a34726e7c5370232154a6e4c67f033a171a6e3c1ed12f1367e1cb86910e9133e629a8d24996b055c15a48798b02193c76d44bd872a31ec7088e1683db421c4b3896d097a21e40f68cb50eda1dbca4e897d251e242c5bc896b09761db44b785352795333e6658f430e75332e23e866a997f26645fd899e996b33f40f64c6191c225a2614c9dd12be24a45ad894496132c244f14bfb8c4641825ecc76b092d2a8637c8d5f096d21e60f687db8ed633f227bcc2912a912f666081ec892f196439a43db95f23ed4773427192ce09c4a5c421b9372269c4b28a011326275c667892e83db421c04184f703da086c3bd8ae2843725ec4b683db043625dc43c897309ee086c4b583db12ee125c04b83bb0cf646944858909121e2de45758893097a25ba3d1c4c317f51c060c29038897b3c3429185351e22367a24bc97312ee19ec8d2890b121e224c48b896f283e14d465f43db810613dc0f683091f8225f210dc4f71b9207b627b81ed097a25ec4b383db043625f43bd8aef27cd0f6e10d80830ef650643a6871d07b6563488c84970ac5086e0418f8712da259c4b9896b26ee253425d808311e61dec1a6891712ea15cc380881904362bbc49944bd92f607b404187a30fb62a842c084bd130226144c18bd9132512f64b681ed0f461f6c5508581010612f44d789cd17b227b225ec1ed0f461f6c550858126ee020c25e896b12de2f6625d852320fa2b369d88c0e897b33d40d989d71cea26e44b289fb0a46318447e886b10aa20345ec8e950aea15dc3c587a50026))) (q (q (ReplayFast.packedGroup 6 0xa748e68995136229d64db89ad14ea254a8e6c7771ba725b46e98972a37300c401a826114620cfc0f180d3295146b601e80950eee17dc2d480d9006e12cc7f9518185da25f488fc96d12f625ac4b4897312e225346fa843b083a447a8aec00b1bd90db604a803d0eee0db425991811fe753ac2b1436d807a025406c915d230246b43bb80db06da3fcc0c294b29453036c10181fb295d0db681d836d096a28a28d6d1810be21ddc18c871ca30317c43bb85150e35457601e85f10eee16a400a803705162d24069828b0be219a40139159031228c40f14405880a10aa04ac09503d945564c38989132626342268990a2a718946954f338ef60c547994a43914225d47968976947b14547a285fd0e35025601e809514c641d238cc01503d11ade84a8a3d0b6d025604a86b7074a0e8c06d925128c51ade06d803d012a1dec57791530d6e299c06d92510e0a4c240d682ab01b2034c19e8a43004e003438c943c9487009423e8a42a2a700f4531814d20e9451e90d89be9e572494494844d1245025601e8a63012a41d209bd1fd13390256928930901a6036c06c803d012a00342c1846308ba44ec38284b9212a0aac2fa8f2b1a62005c09b8515018a1c542ae513d9f760f327f2c0db1fc942562dd823b0b6d41d64be947f12e541ce18b8d6e94c71db439b8a63235d41a64fd863513c5418e4ad896512c6451c4ac5031ab2626ba68cc3130ef2346271dc523240a048471d50218bee35c27f9c2ab01a6506a7f2ca671c253d6637c86ef04b60a5a791c9b7125a520c4b189e112922b2e37f8aca9e0318ac4ae4e958e5a1cac71b862b2481373e15588fb14ca28e26e2c28b03cd232615888c896e72dcc6004dad92f62f244a64d7d861e3c026b8c3171e01344eab389ea9a1717d41868c34997f272c4e88f2d139d318e4cc89d113aa273c9738956987329c44b54c13945e13f2607d49113652f364828ef0959b30e46084a7199a225d44b8897312de46044bb4a4f934232fc4cd4a4992e225d43118976944f003404684fc90db11748d7403da10e00f231fc5b70e7610948d7462d84b6079a1c6c23d071916360208704829b2dac020c2b305624c3a01ec96d029a1c1c6e3915d12e625ac4b7814d008200f43308bcd12f5053601e87071b8e05346b88363061216343b183a71f8240841f781db239916360a6803d06121c1c6e382ab06c60b94029804114e216345a38ca113b2279c4f594250c6a308c5a290b68b1b010401e814d14e22d1c65083090e0e371c155836305ca014c6b88165056e0eec191858d0a46308c433886d10d62ae452588fd0c5a2c2c394863f24b223f4291872d0e52329c8d1462d93c641a4607458d807a0534538897a829b00f43838dc71e46053218dc3a70ea10536020862d19a2289c94a8ca1168e1634689831b0a461ca447e88f711422ae40a6896513c60afc2ce4a27807a1c1c6e388158ede3572316c7071b8e3154020803d22fe16342c8c97d273225ca2c6c041144d0c6e2918c2310ce21ac55c88fd0e524b840a6c535289d01063838dc70082457401e8041269605344b5896f12e625ec29187790be225d44be8685181e242c43590310e3905362f88f86808325ac4b9896f007a4d2c020897b12ea418c4bb40418e0e371c62a896b12e625f44b7803d0e0e371c020838f2a6200f4020838f0e0e371c23087e12a020acc98740418976292201ec96d12d616443838dc722ba05346d6831b0b2222f42c687071b8e0aac191897312f612ec668896f00820c3c4b885230c5a344c39488fd11ee22844358ab91f7e36746118417007a20544a5892f00be221a40accf912e918b63158974829b36b418d85910b1a0aa40a689af135626b44dc9593181e242c4568c7885531d7c673414d92e60c6c2c888bd0b1a0c346d687071b8e0aac191896f0083334440a804112f6148c39488fd114221ac611805318c60b9a020c8150082273c31589d48083205466882b7008245546be404189762694500925d13e64b043a18dc50c5e18b44858909121e2de43dc88931d0e3fdc02087af0552053430b4815897633444e589e313c256542918a4f181d16464b589770b1a36b43838dc706361644566897312e225bc4bd8c3712ea31a440a88fe959b0dbc3ab87368b2316346d6859115991d264d2948513f116464be8dad0b220c6c3838dc706de25bc2c68971000e33441558b570c4233fca0d816502aa34841c78c130e9116462c68dad0b222b3694a8ca1168e25ec291872911ee2ae4566897c986f148c4bd45918b1a36b43838dc706360aac1b78d0b186e16446e747498a6a1d22724c9cb13a2273c6b1893c8b2316346d68d0b0b221c1c6e3831b06de0aac92f81872275373e069941b032208ec5ab4749a6b61d22104c58f0412081c914869b14bd081e34e8207245116363838dc71a1616342c78a38968f2d1c4d74dad9a16299c38380db1b8d342e3838dc7212e0c6a5f3c023004219b25ecc5810556061495b4bd7804206345414a4f949e242245fc2ab207640f4172818d00ea009a3ccd4d516ad170e2de81610b710c6e4b6897312de1c1c6e3831b1a1622fc4b58799134a25442e1915d18aa268433a899e8b8719cc25d8593134e14d434886851c9a39244cf85810c8e11946b98f590c3e414c01b840d10e603e49188fbf09de00e443385c31d32) (ReplayFast.packedGroup 6 0x17826e9c09524d6036c04a80c128c636b61d691729a2f1acc22185da8fcb24843f2892697772eec01b4cdf981e26c25bec25b04ae17725b9cf2d13c5030604a8829018122de45b89b28c9b111c89f40c196fa030219ec8a10b420afc40640c1812a03042f58cdf012a03042f58dac83270804326861e81832dcc0608a63012a345c06d800d1ba617bc2f390970326199c709870501b20cf401b913b047e101ca3e4e13866e1c126e9c0951b5b036c3084d698e8235ea69fce4713c534c6ab589709a5b18d44b84d1796e64c4a614c0231ad122162b68677110929fe4b4897b283e36b2527c69b165a29fc2ee40c1949e30a406048858c1e22143a24c2986761c12060c0c101b602542f588c118521a842ed84431c2530a604a85eb1852337e5dd8a5e9853036c04a85eb0c230364308869a981f273c4f78c8113b52dce1588a5b012920563b78af08183030404a8a4f102a00d424d863f08b612642f787e120b2178a40ac0c101b6025406c8c0f006e4a6451488152276101c1b281ed16e60cfc2f393190cce4a9a607c0c117f7036c2338f9306ca4fea060c0950182036c46087050562479c97c40c1812a20a40604bb99482296a060c0c116fb4d7c584c035006650f2060c09501b623040604a7b81b250c20f6c5df0bb6099435e40c1818203162038448818303140f68b09252a1e1404a935f22761c14010829d05563b2c06c92231a6200dc5b980171dce29ec0608bb896e717bc0d385de9613036c04a80d908ce00349fe8d08818b0314527c829012922de33b89b08dc73a044eb469d8dc625da062c8b7149e07b400b80db012a1c1467e869d053a0aac19b871301a6488c38a80810e7603143108a7b94f6101458489b30cee26e2202c99f11c21012584cb091cee275a584cb090cee30a253dcc0f12de1b8c6144a4f812a20a404a85ef0d3b1c1434e8a40916f1c147c983370cae1cea414c0db11811f9633b8bfa8f3f266c4cf856d149d1bb64bb8a490dc725ac4b7897512e215b4830469d880e036434dc5df1462176a2d4c44914f600320f6c0950afe179c0f692510e0a0acc00691e70bbe176c77381a70936119c35e41ed812a179c2bf863f0b521e1406d81ec8c23101c00641ed812a179c38e8aa30afe14641878d1703da002c6f68705084a18420f6c57f089207b454045a9812a179c2bf85a90c7f126c24c85da893b177424e85de8b5302542f385a88c2310ac9618ee68b5315fc06d80d315e616e42db863f258607b65be85de812b00f404a81ed28321d843a6849b14b915963bb85f70b51025601e959d01290db6795892c840f15cc30841a386b23b6204ac1ed007a02540d1820705560d8c18482e51b5e23cc79985f7002d081e0d18095007a46a410383a507461a74104897b0aca00dc4b586e30d36489c1b646e392fa1b8c45b89748d3b00f43bb85f1006e126c2acc4b30dee0f7c2b14207812a00f48d481a3040e00c482786ed0412374c4b585590ce61a74371ccd112e21f94936889d15262db44b64559812a068c10386ed007a0824018904f235225ac6e9828d0eee40542ac862112fa20a41f782ed080a22dc3cf86e3032e07ac13448b7a4ce1a143f248298c420d04414479f8f3e25c43f28b7324d920a64be91b91cb91e7e4f289c1225a276a2acc28d250e12d43f088290266009c51485588ddb0a3401e87770be22d2441481330cd234fc38d46e399a246e445b8d8b0c211566a378fb4840f081c06c9574880b3f744ed4207812a00f48d481a3040e0a1c06d80d9006e0db474f8a6b08b61f8419f82b128c50db625987772646158c099937a850f119452f42098eee17dc74985a90029081e01e87770be223cc00a8207041212d43f094bf0de20a1c1498895031e0ac419f42878be2337c20285b8841352fc37742078eee0c4c2ac8fda8347025401e877722b20a1c15581a304c2099c19f903b096a3aaa0d1c03d012a1ddc1b681a3050e456412091a90dda0e3c12c8d2d040e082425a86e32076512c10a931702ca25ec4be8cd112e225ac548889d114a292c55c879f11fe1d1c4b692d7161a12ec29f908f083228d2104cff30129081e10382091f3d34b669e86f12896036c01091808ddb00f4376903b096a3e52376c2ab067e034c06d90d328350a1e8ac8095007a46a41b682870ce61a74ac8438d8e8e2e043954287a2b2068c04a803d23520db43bb8287071e25ec4be838d093e447a1c6c97d071e4784310922712d646e41c68968850f0a1c8ac81a3012a00f48d4836d01b63e5437691ad12f625f44b591b911fa28a413481ad1a5a0d046c5872aa3732284456926d24e10a1e8ac81a3012a00f48d4836d12fa3e5424f8287071e447e4b4894d224e447a1c6c90b11fa2864acb8744850f00f47ca84b523521ddc51480d3004e0a1c3788269071a34b40d651ad9a124c3a8c0c23b2931456604a80d9007a529c7f9c03d1f2b1ddc755cff30a2a15726e9c9c7136e27844b189491d5624b253ac23b0329068e01e80950eee17dc2d48015235a0a2c53a830d03ce07a40d18187296129d604a91ad051600c401e87770bee16a400a836d235229d41c78f95244a1bdc0f3849f230129d604a91ad007a1ddc2fb836d2352034c8ac8d57071a28a419f829d1ba626bc4ca89b12b2629d28acc28b007a1ddc2fb85a9002a4564339869d2372)) (q (ReplayFast.packedGroup 6 0x4a2c4a34a0d8d3e28343a647498e9217ec2e789478afe18fc66685b717ce1ada3a4c5fb0afe173c5a780c9266a3e6c31f8ccc8bf7173c5a780c90bf64a2c76291370ea245cc3aa87650ed219cc35992951efe075410e88cd11ce035c3a4870913ee251c61789a28e931d2422e84b90abe14449494a0d8ece4d841d8c7551a160ec42c48a4e87631d541d88d0b04c6384a2fdc0c9169e3b147e885fb226e1d54339869f1a191d264608a0d001917ee7628c9319fa1d7427181d5199e0124019802508d2002c2c48c908b9f173c688857f0e0a17a42f28b4f0192131c028913703aa138c26d8755019a19cc7dc800d08ba009c10a8eb30a8e4a2c8b0851100fa06342de862112f21c2447388ed15d623442fd87491f7a1cac83c8ceb01d626846ec8ed89f7b07744bd4fb98016055cac0847d0b793e6e7e881d5019a55e27c2c035006233340ea45cf969e173c34f8fb90e9a1b840b0913699a71ad48b98a738e9a0ea43c445cf81922d3c76285cf25164a54ab28cd30ed23dec3398f7f11ce1c244f889f713be27f44c789a314e6410a7bfd29515d61ee47bf92ad19d629dcaa84f7f93f227cc82189e08b9f3b140648b4f1fa2173c68686731ef744dc3aa4d0da52a3dec38489d313ee27f44c78961095a0d346864f7b91ce23b43dc88d129b2183c2b689dd180e272a669cb3529f61d422e7c0c91d8a3f445a78cfd09c61d745ce91370092333c0198755004a173c66984689e671ad40d385dd191f323c2f04f27a7262612766caeb103e3b0450c8e5112fd3b064c88e1713493ace00484271fa20ad264bd55f0e113076a3b92a2980750f40068d83034a1acc7bd4b4fa88a36b42318a5e850b0d9414283ec90db0d7c76c480f95e621b439d462d9b5a036c06c80370c2318fc2c594948b5304ac64b4271834e47aa064c2711e5603245a78a85238a111c22291130eae1d7c2d48b2b0b0e1aa45238d2720020ed45968a4f22ea179c4bd862d12ed16a613891c5088a5112064c2711e5603242d486a90b0e349c685846708923fa42ed903904c63dfa2d4c27105ab010452340c984e23cac30880c90afe179c382880f05aa109c68592c3085601442ef80310b52436a16ac5bb05aa055c271804b0569203e138857f0e0a179c9358c03212e0acc00684270b7616dc6f681cb101e138c7cd8be700f9032676284db183a184438b80c8983b307426d4e5f823e0f32716c0731181287e5758a1e983b09c46d686110e2e3072308c2710c2238b42bf85e7084e1c14028800d02ba127496185de9c5b3b14308462d8c5a25a2308c271182618442bf85e7212a16dc38e87571cbd34c620388f48c2309c460986111f8e3cac89b87510eaa1d5c339929512ee25ec69889991336267c25694e51e4d34c64b88975208622e495889669a2f11242ed4d0b8d6654fa647c5890891304e3af8db08c2309c4308857f1e0a425c2898e9a94231a7c537461194220054308827118263a6a60ecb35243d18461388dad1e5617bc38e875f23a6069406d800d0b12345c3084c13a12e28c646988c09423144c26d42719f7a1d5c4bd8a1104e1203e289907284e33ef413887610ebe31544078972943f12b444688cd1f0a15542ab8c050a6e323a407c96f203225b2316c96f129a25c449984ad0c6a38b4878427194223cac4b482710106144c3908fbd0ec21d7c3ab9489129a25ec176897709b610341ab93771d823acc429427184e2141460942719f7a1d5c4bd8f2b12d23ef43b0896f002a020c7de875f1e56287c60e82711a161d5431690490b02203c382462d9e563ef40418015143e09c46858755002a126c0418a310c59342e087904f14631c5c9634271983a3ef43b0875f01063cac4a68a310b021c1413886b10d5e00dc407c581019a035c753880f056909c62c0875f1e561d541c78ecd0c4209c260ecfbd0ec21d7c00a8f2b1a163c245188581299528c64bb897311c225d42b9867512ce0d1c60e4a1f9f7a1d843af8977002a020c7958d311fe63ccc3aa8673146240440188ec520b2260c4c48a1f130d41669bb8347297223f4409894d22f2208c54a805302ca138438b91d31832057c86c50118eaa126c3aa80370d624e7c0ea4a318eaa020c1868a31006241248e98a65036128c63aa8083093618b601b8a310c593cce698808320b2043c5a583b1165a413c12c82ed03c605947999010a0b3020c186810f209f2d2c1d88b2d222940664bb935118b225d27f9c97712e218d44b3907912de23fc46884ad197224ca7ded04f1fe63ef480c8ff2a09f3fcc79587510e9a1ac475b4f33a6ee23f44098f331299287e2b58a1ea0331d343578a5ca02b13540065011a0f2259a7f9cf951fe53d162898f449fe7346c90f8d1b006e1d4496d91369a37346c3a64fdd89be4e6c26d4fb59a22136a799c3570591346e133875099df01443824c1d92ea18946778925128227344ce827902423072677c97512de346c4678cee9e573cac3b18f331f3f00dc7cac49b0e993cce3b183a90ea137fe2568c771bfe1b2a795c76320213b2e35690188857112434d418f950237b40c7802508553aae3b6871a9d2718fc203869a9d03260493b8987131610749104e778c4216dc94a4dd381b2374a6c1c00b006e112435a8d8298c739dc9518f2d149623fc8c88c629cef350447e88a11c8f3cb44b84e138892) (ReplayFast.packedGroup 6 0x3346ab93808ab302e42ac8b9c8c23191c7f585b88ab301b434c846514d115160c68e2a8757315403640b980da0acc36f80b9057600cc25542bba61a01b205cc2bb019202e215dc6df00da0acc15d83ab0d5e00dc255c46708964e0a205c40916b216da15dc4ab0776203c30882b301061b7c036873f0ab20eac339803708161c2447688490e1223b45c588af01f219cc04184c705762182210c9bb18f2272a15dc70911da2e2c4728b77115e239c58e8aeb057610844e1895f2752494c5b68c791e3a437c2b489dd0a9241ea210c70911ce2bac78888ef112623b44578b8b11a22c742568f0d0d963c5431a863b110228cc3ee84210b02234425686cb0c4247e42dc843b087205944aa8545152a155417c8122884326f44ac843b0b4a108422842bb93763c9c4e882bb12ae442c9ed8c790c421c9c31d863d0ad2272c2dc8ed902ca03a416748618ce626144c1898d08762db463c84ad08a215a44c3840d0c3216da424c8af13aa271c4fc843b16da31e4256856923f227821d5c55909561b7c01b83ab0ea91566232806c8957203c308806d056603243c488490d5e2184255875108ce0444225850089570acc407806d109225cc38488ed115e239c575886101f219cc0418a37095652e4310846708c2033406b8027001a28a44b88c79214112ae38488ed11a2239c5758985130626344a7897f0ab212ac2998d4f204928de407861112f5218636f806d146e2126407861101921e2436f8eb70ea51846159808300da540c3088461019a56140138a1d0b1e1cec51483411d8a1c1414e8a052a79203e36f806d101e1abc52f480f80da3e4c40780c91991203e32b94428dbf0acc036838501061ac401880c90e9a1d541d486110f111afe3db8f148c23075476284291e423472210cf0d21be1ebc31a88490841156638488ef112623945bb88ed115e239c5758985130626344a78def087630c478d8bd1086639fc256867d0df6130c2aa8f0b01f63722205c2b312e502e67e882b301710dd639a873701e2287205cc40d278d01b6159806d20b6407403680b90ed20acc064861101fe1b5420585590d4a4e3c10e951503aa12d436f80cd0756009c1f9837514b915663b4957d0ea6156466645cf8a22394a205c7691ff502e6064897900da4a2c15980c914c2020c2e791e927ae1d9440784b50966333423488612afa102c013867317ae334494888e711da1ee445793df2aae29dc05c89e48b9f298403685cf0eca203c2598ccd2afa1a9c10e85610a223a6a2e7c06d251629842a382b3098e3f7428885cf22c64a7c4f7895d133e47045cf90851ebe239c35f863b163a4f822e7d163253e173c2b9870911ce23b435f8b1d2aba22bc8b686310c664b7417993e08b9f4fa42e74a6180da184406c8765101e12d4259846919c250f2407c76524ca158c28894ea8b9f26744f3895b0c4a4a821ecc7530d4a297a036c06d019225e2142ca29001902e64e08c7913b501b6159905b101e0acc064828501fe02e42e7806d0ece488c530939b199a4ef45d084df07b20a541ef851d002e02fa530c0c91fa244dc52ec76714561d4c352821d03aa138c26d80cd1b6e02f4316406d8b9e01b46668b4b273d2936760896280db03241428a2b1fa20acc07f85cf00da138c0299415140a4ddc38688e715d62c749b381cd0e4e29722e7c2b301920a1407f80d301b229342e78767074e46da526cec5261251343348a298b0a060c2dc45cf81720364a1e80d301b60acc064828501fe173c53086b68b9f03241428a2b1fa202e406c80d301b60c8c159803708b65254013813d042a281438688e70f722bac44f8cd112e225ec64b8e69149a25d45f5862b14ee18540758e04850b0acc82d880f0c21080e57980270e7608e42dc40b98566416c4078035199a00c40ea8035199a03247e885cf07521b5415980db01a628a41018a6709c6136c35b8db70c0202f405c8289050a0fb489d8337001a3614a2942038b9e1b5401a8ccd01923f4415995030e1223b4457933b11ce2bac06d83a90062138c26d8db7017a02e4142913b001a080c1a092ac901f4fd4acd45cf8b9e00d4666803103aa1a9c1d687548b9f00d415980c90b9e1e24a71874c8c23032430845cf806a333401882b30192138c26d81d501de01241d68a291a4201f428385cf101e2bcc533800d0b7a16dc0bf860097c701e4175406d89c6136c28e807700da299c35b4b4fa1721c2252eca0512e20b2c7804a4d97c62792101c2b1006e080c52e833e8d7f239c4768aeb115e1afa506c30b206d27c64ad834d13d518b61f893eb07e9184615993d68ba333fc79d45cfa7aa27c44fb89df0c4627144f889d313ee31644f442b38566173c2e88d270b0e119489b810f1a22293a2e7c6a91b5a119452642b38ba2173c30886b30d6a0acc31647499da21b2a316c57f0e0a4e3c7dc805103aa479c9c142b38afe1c1492882b30556479c0068501084e00dc0478e9a8c2317445a787550afe1c147c29137021e014401b8d110c2117462e885cf1d8a075406b810d1182140427e8445001a141c38282ad1d35174631685cf1d8a2d3c7bd85d127062e722e7c7490b9e2d3c69384670d52161c2329137089234442ed47498b9e2d3c76291371a4d1a6e354858708ce11247f48b2d04ba3f5c370861e8bf74e8434d45cf969e173c2fd8a0d0e92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ee3ae8750814725e438488e715d60e1405180fb0d62097c36a875516961d34194808304b200d44b3897b2376188477186f28653161c52e86e12519097e07d86b10146218207dc709070a028c03680fb0daa239c575896712f60e2c4b441f58afe45aa07dc97700da0e140518cd3027a10dc07d88610ce625cc38488e711da2bac457896f03ea00e40268501085e52b42e28f150aea48420fac1f5014600d41c28cd310c219cc3848a67199a020c73b94da83eb028c43086731e3625ba09ec981130a26444c58bc3131903ee07d86d51921028e1948035070a28ac5c3813d1cf62d2c051930f03ea01b4204959b23da147a051c6b10eaa097c0418d59247600c401a858f270a463c31080df0e0a299414e8973140a25a438588e7163a227c4a6897106863d6c0514329870a259a0fac6b10eaa097c686413d94562e1c358923b0c0a0e14120806d22e6161c1c7826304be119c2f1918f0c3e3614006842f01be1884327813d0e0a299414e870911ce207c0fa898d1342385c4af41f5940a1c2447388f10f4223bc44988ed1716234440f8cdf12d607d44cc8c81133507d67098e111e760d0c1c983291cc212940fa8489100a154429087b29e7732044ac4e119c2e255a66fc981130a32044c34b8792ee25d438483851cf6337c47688af11ce1ee401a80831c2225cc625842f0a0233340268a67170e35da708c8e70f724d4a66fce7b070a00c401a806d22e61ad480782631b922cac28084fd256610bc28f8e1112ee25ac38488ed17163b0466f4e118afe47ac38292031c224f32760c70911ce227c7234a719e5a266a1c2c3ad1d8225dc4b78a71070a25d4036896b0bf71c244738aeb0bf53c6e38488ed11a24a546034a71969628ac06d8a7124a2003489d80250cca46c2780cef112d129c61c28dad14e139ee21b896c8d3736b44b9443792f201b421b8e7b12d61a6c36a8f1a9a3f2bac68f469b80da10dc34d8e7b12d63c040418f3b12f63dee2c08f5f8e12239c829896e9e7701b421b900a9e433c844bb8f338e12239c4ba8aeb20ca25ba790c9f3199e27e2780ce7b00da10dc78086d519c13c6e4bd896f12d21c24473852315d62be44b34f01969610dc4bd896f1def25c4768d46b12ed39ee1d68e7b1d831a9c3aa4eb381a6333435b4e7b886e1a6c1c28b4b1d6639ec1c289749cf71c244738aeb1cf62b1c25d8323199e27e4a0e8ea10e5a308c3948f67057a18c48d14eb3886e0eb41dd87890ea139ee4e689e713d641944f24e53950606240134e05936226bc4d98c658e1218947ea88e68d3701b421b84e7006a45cc6698dad0d6a0ea41318dc919ca1a6caa0918c8d3700c401a869b14b910de5158436827f1c2447688d111ce2b1c44f8b5d0c462fbc09f86cd036a087c13d8d3710123a940bac7eb02e910de21b8e05010631946ac8e5312ed356601880350d6216043278d5908ce4e9a729c06d086e38146e389731c573fbc4ba4c6592ee01b421b8b4b1c0a371c4b789730e1223b45c58c6512e138162738437070a4f5a6e6c4a51bbd10de80789690d6a45cc1318dad1b922d2c649896f086e25e42998537006a139c35a826319ca12ec1c7900f048237344bb896712e2285438488e711e22b1c3d08d9d1c0a0bb450291c3055e01ac52382e7217625d2702cf691c09384e1a283cb042e0ca2702cff114660d141e54dcd806a139c0188d83001937262c484070bc510de5a584e722e6098c64986b5006a37240048ce512f200c401a843712ed372625d917304c61ad446085e3085e13bc42288ef231936162c38d0d81a2463a672c57f2369121e2c385ef1d95026629188e711ca23bc5898ac716ee224c6538c231dfe38e42a88553090e0262670c96912ce1c244738aeb12f60e2ea0f8af881eb0fbc1fa87e1151208f407a838a999f1c244738aeb0bf625ba5d0c75d1ab903ee4e089c3172a2e8204cc0fb013239b2664c52327a532fe1ac8a34992f10f43c54c91972a4c7a63bcce51f7d31a60298c59883a2e5a62ac9b5136226544d68953136e0bcc31592a097cf17bc7994ba1a84631a44e345fba0ca25ea21bc70911ca2ddc71c8eff11de224c4b7842f048212b421b85fb0aaa230408c81210072331a5cecf2d130d2d2e036896a967f273c4e5895718ee24f2539cbd513b929a6a4d89b28ba31cdc2e8873494c332fc4d54a5d806200d46938587149d28de50292b511f127c64f08b4113d526ee0b2931490c329cc3aa484993d6256c7af8988901f4ecc4a646df93e627e46bb89ea8ab341249b0446d830a40b21d5c6b3006d0aee4fc895f069a2632159c9f113110a16a8d8e9723310756239846d0aa107364f9856d13c1041e678873a819325744af8d4112c502e64b789171dee25a2036c0c912f201b405c953300da119c1598107039a0eac0418285075601b4230846708ca075415d86b10b024e9c75385b501a237347f643ab991201b20e6c10700da119c15983ab01060734142d17701ae194c14241cd80da11949e180b90756041c945806d08ca1184233897b0e12239c575858109724e9c3108ea71cf60732083c06d08ce156406b800d14ca041a357c9c7167e2782083c0b900da119423084b90ab2041c2af85110d333b1474d455987562e7205cc06d0566032405c869901fe1abc2ac85810c8e11945288d5908064e9a357c46708c2) (q (ReplayFast.packedGroup 6 0x1bca049caeb103e2acc526408181021194036813b01fe0204049849b0e9a0e2c3b38329027a020c1d7846309f2140409f875507c20f741c7821d01620234055800d0ab648d4158817f03d10ca61d78093027604fc040849b0e9a0e2c3b38755071e01b405191ff1e12478c09e92350563365447383fd12f504fe04084650102024c24d874d07161d9c036813b252a04fc38488e715d61ee468986df2aee38dc6bb943a827f020407f809309361d341c58767075e118c27c850100da147c04688c123ba00342ed81a50c05024e049808124a2118c51c40b38afe17942ed40938102119409d808100da024c1d3875512d619cc352813e812703fc1d784f90a0202040198329089e024c05580b3027601b4a4a82b10e0a05641738c55140a1c344738aeb12de25ec2918c1d28910ebe24c8080865303fc04080330146111c359943d207228e209dc13b266a0204194838b893654fa194c0ff010204ec24c850101464944194821d011a5252194c4470d6647fa09dc08108ca020452b813b00da30e209dc0ff0102111c2808b350eba00cc685813b01b6024a09dc4470a0202341c58328810303fc04080a3006e04ec255421d80da147cacd413b8146020401b810f1a4d020607f80a3006e4e0c0518037021e1d443aa80810d7604ec36b80830ce610bc205897319a22ad2040c0a3006e043c04083af1696475c790413fa52a04fc4fc89d113de228c4ee413fa52a1c2447388ed113e23446038a608103028c07f87551f861aec3a8875d0ce604ec01b806d027e2cac28084fd043a035c06685d523ce147c4838081279a1b84376413f814603fc3aa8fc30d7600dc222938281ff25e407f8465027d07be0a08330827f25b403680ff027e07bc1ec843712f6028c29b80831ef625aa2fdcf0d28f240ca29bd5611a4d10de07f83d90b0201b40f7813f192225ac21b80831ebe25ea21bc0ff027e07bc1ec858101461aa43a687890bca18421ecc06d03de04fc670915b00da07bc07f813f19c20f645a5896f1dee10da21fd07f12ed10de0f7897a87b31d9c9e741ef92da03fc09f81ef0d52020c1ec933529a234749bb8a0502ca1c344738b1d0f860d0496a43d981fe07bc354870911da22bc339897318f225c20f7c75501fe48ec0518eb7027f03fc051828681ff25e44b6843f07b204fc07f8b4b12f625d438484bb0776239c4728ac715d61ee44b78b770a46308c394872d0c6218cc0738a3312e615cc75084370a6e336c50a91a303de1a2430b43d981fe0e9c1ec89770ece1d421ecc06d027e03fc4b58f33074e028c4ea89f30bf627e43b383d8887f03fc21f897716963ccc09f897a887f1a7c3b3874c81ff03fc4bc43af8eaa1d4434f878884bf162c46340ff80da04fc12f83af12ee03fc21f8975192225acaa1897312f625a42b984bb283e259c57c8d1f17ba23f4473894d10d62034386929118460a741768a07141a014c0c59200887f25b41d7806d027e097c4bb80ff169610fc4bd896912de507c5ee894d0556529482988e70e1a4a445068a06887f25ec4b7897512e22e548c843af84be028c21f89770d3e0eba21fc13f12ea01b438488e715d62d2c21f8a7f0afe425a21fc70911ce2bac4b7897b232225c212fc06d027e097c361843f199e25d221fce05136d097e09f86c300da097c4b586c30e12239c5758ccf1c6e07744f9425f827e1e2459a80a3243d04fe21f813f0cc225da09fc96d00da097c21f93351742371c38488e707761d644ba870911da22bc36186750fea25bc4b58a4912e242b409f47598eb226ba29bc8e516ee14dca334759913e279479689d8887f10fc4bc467983160c2c171443f92ea25b421f825f169619e44b989770ae61d645029377141d19e621f91ab12ed10fe33c8974886f10fc21b46798cf225b2314c2770c521b3233cc25f0a673fbc4b944098d9a1b2c7b58ff08723227c796425f8146097c3ae8751166a558212fcc9312ee25e4051825f1a16102401b8391140a14cc5044391872225a2303c62904ea1b321c8c4090afe0e4414e8704872321845a5806d0e1a23c43d088ed11a2239c56388e50146324c12f8d0b081200dc07c839112da25bc4ba927f1ed21f9c51285331266379c13c83451de219e430390d0944b1b8452c894c87231c3447688d111ce2c74563838f12de0e443aa896d0ce628942998ef11265289607c86e1129a24cc7528e0b1b99218612f89668a6715fc2f485331c5d1b862bf85e9019a2bcc08382028a6703345794409881225e221bc5331dfd10260368c9312d625d45248971080b15b45e943b1973a262a1d7ceb70ea90ea6538899e87170ac4a4a43858b16069424e433b9c8e25d212fc0a304be0ebc06d833b006e0ca6584943884bf1d54359813b94be028e03680a3012a374c8b986b514de28943a6813b04be161c52e928d0bce1c4c23e867109fa0084891425f814604ec036809500621ad46e9917304c637243a68a2514de0ea41c780351656140427e92b3085e1c4c2868717149e0054381857f0b16413c4638f2318122acc47e88f710aa207466f8b65129904ee03680a3012a1ad48b982631b9200d409d84491fd104ee01a806d0146025435a917304c6374c6e48b2b00624acc01a86b522e6098c672874d144a29bc1d48d8317ce0ec400680170e2a014409d88c712ee25ac7918c630809) (ReplayFast.packedGroup 6 0x1d6a003c5eb0eee1c6c2878dd323be17ac3bb8c25000e2ecc381856916421c6c2878ad901662a743c4834105d2014c3de8969068e25ea3dec987130226444c592770c5620fa3c4c0b30bd61ddc38d850f16420dfa3b2c909203d0dfe4b5897112ea25ec3b0841d1815001e2f58b210eee1c7438d850f184a02cc54e82ad0b16176c339869f000e0dfc06087648ed752744b347658ec225a44be897b2286259a3b0cd8b12f50e2620e89e086ff0e24174837f1d2e12d47ac438985be1cf2003c69f0bd61ddc38d850f01662a748ef82ad000e3a7ca0d823d01820e22059c5eb016615fc00581851c4e191c32d826c8eb71a848ed46d780f6137a059c75b016610043b240b38afe17ac05986d70ec11d962f5875b18fa101c3b0476396fa2eb23b0c57f176202ca3adc57f265d1d6601a82968eab25bc4b4897d12f6245c1ed89668ea3142427e46d799ce1b5c717474d8e361ddc4b747498bee2b0a376c30d1c2a4b2417246d59d5a4f6441146bb8e92240a1c2c3851d8a40a2359c74d1af50e1635d8d710daa1d5c37686b32052109c66b8a85008e46240bf8385034a00c468e86bd23d51d3648887498f421baa376c6bb1ae21ad2375c96f129a245c4b48e8b12cd1ad628286b48d7717d435d86eb2052335c03b94ed004d1bae28284f9004a14145d784da8dc3188c36546bb8a0a1aea36fd39d004d1b562828df71e8a1aee2f786b589b62a1428286b500662d648e246b5a312137a359c5f70ed637da358c63721491aa60b886351b6510e66e98992843f10d421c8a16836b2a3c36690c1043e06d49dc46a786ae21da352c5ef0e3909b631f846882370f2c1e6826d02351a760f381e5051e065234dc4a7004d0276036809c8d1305f41568379247d19d60d3828903cd197654491f3004d18468a389c88bab04441dc455b85f20a8c87e4559913e1ae4575856d19762fac734886c8a6f47c427e444f9f12025221ec2ab05ca40f403d917c886f259c86f894c8817057438186190bb90f662bf870487231dd467e408380da25f2040c9b9083a278a036c06d1e56020a036c08100da020c6e9809528321d842278eb6865741e468788fd128624fc06bc8a11e59020e4bc80d708ca020c195438b831a16e2195c7511a3653ea041c0d708ca020a086cf6b071638fa041c0810eca035c195897701021d943b4875b1646020c036839107b2119c4bd896912ce0d1c08680370d621d541c78b2d04b2102c57590790c424e14a04440b906e239c6f3870b05da28148e181e1011a46721ecc50108ce112a1c8c60512f625b44b4896712e625ac93f83470e12239c57590791e1a17ec310863512e216041c886fd054e0a943c5843d0b6e10343de43918ffe207c420857715910e2e23a847715ad0cae040876512ee035c04087650ed21d6c5918d27071e161c354897b12d2259c1a3870911ce23c4575832b0f4241e49bb8de70c4218d44b8813d8bd238ba06bc97901ae3e541c58081027a244c4b4438b8716035c09e875107763ada1c5c0d7027a03647cf40db8c6218cc3d740d792ea0e4404087690eca10dc09e80db0716268406b8c651339035e312806d132a25fc68580370e12043406b88e70a02227c57591e714e23c24a5c438b81021da43b283d90ab20e2c01b43d981021da43b287251a1600dc087810d01ae1d5427e85010ce6142c8f389772522470c31288e711f23dfc1ab8f090815036e1c8813d01b6036401b849907b114ce49b830112350ebe13787b687230e4421b80810e4a1da43b283ae8957122467986ca87230e444ba43ad8c763dd21c8c437072202043b283ad137e31944e143ad81021d944bb8533072325d404083ad0ed20e44504813d0066036ca4a858b18050e461d680810eca25dc21b80db292a02043b4896916961c344738aeb25ce0e444a68f0912e10eb652f813d92f204f421b83ad089e020c25585370daa25da29bc725075e1a9c3a982590de2188405144ab92ea04f4227843718ca25ca1d6c13d075a1d4221bc43712f5113e35a874c886f4a2c040413d827a25e209fc17705a104f609e80810eb61da43b2813f12f610dc4bb89750c4a25cc2b9955d172510de4bd8031006a0204036917321ce0e3c59584fd0a1625ac94888e712ee25d4575889f0c4a3504766840b07fa2e741a383a888174ca44a743fd8afe480a09fc97501021d944bb80810ed21d6c018813d01b60f64217897b0d36312c45588af15d623b409f870b055628121ecd4ab010104f64bc80810eb61da43b2813d075f20844bd413d92da02043ad80db027a01b43b4876512d60ebc5339097140a1c344738aeb129a25ec4ba896925ce25da1d7c4bb075a334438488e711ca25ec4ba89710dd60a743f3413f9a820d048c3413d81021d6c3b48765006a36b435a917304c637246728979252a25ec051c9692ae6259a040c06d0102374c0518095027a349c354874d0ec63ada09ec08100da0254508806d0102025409e813f0563179c4a3413f80da020404a813f0e9a1a7c09e82b0875717bc6124329986e25aa158c673252a1a7209fc06d01021d7c09e9295027e19cc34e413fa6c204fc040806d012a028c10ecb35006d04fe09f808100da374c0518cb6827f0204036809501460eac3aa413d9982020209dc9b1136626b45348749208503fe42284f2810302044bc40b18cba))) (q (ReplayFast.packedGroup 6 0x284e76e8eae88ab2bdc5c58c331a9a1152508c97d12d2095c3b59041203d28362848eaa940b131c04a46659ba6528c3328b5706de281423e843c940b1c5c26d84df0906280a332cb5729460aac1b780250cca10f438b84db20ba1c124a4caf30b621d2a4a3c06d13d9244e69989ac920f14ac47dc6310e51234e042878e918f004425748bd846e0a6a451c2f31be9223672b8f0290ef0084100918e90cf219c38f4873861a01ca436c43b22f62d0a433c7210bee1e12430c5111d6921164dc852314010236047808d177600323b1c5db23da2302268c76316fa1a8c674405f80be134241fc41d095a2c647964823895a1fdc714885b10aa1e844678eef0e823bc2410c57f1b821fd68c185de8fab319c384436b860a0daa3aac53501051d366ed890e8ddb19ec2d085350df631d236ecd11115116868358b6c887336cc72e41539b8211142bf85e71ada054c0e5818e8713143c26f4297852e28444be432980da269a154c8fb265d0a5e039830d0e4a1cfc19480b3104201cc18782ed000e17ac54e896f052e0aa44b34297852e02cc2f58a9d26ce2c8420387548553240c3d089170e7e1dac770896880e7304c4be8bed12f61b7415484390bd62a7414b8073016625ac9b388fd11420e244cd899f083a2eda1c4c6dd0712259a21cc5eb10450e262f580b3052e01cc1548d7d12d62be41ca834711fa23dc435881d0712284c4914389816601cc2f5829715f2240c3d08901112623dc55c88fd10d622841a383951826001c4b78d7d002a25ac0908557079e127c135837f12e207a420e8165099e31ec37d867320a21682154c96d000e304c1548e0112dd0aa60598bed00e617ac14b8007153a0aa41c489ab132a26dc4d48d7d123a04842a9888d15d62be43a687d513010e261548bed00e617ac6098297000e2a741c484391332275c36e9131130910e62f58a9d000e0a5c6098bed00e60aa41c486ed134e27246be892f0242154c4468aeb15f210e2376c5eb153a001c14b8c1317da01cc1548389056e1bb44338ac710d62ae444688fd194e1544394872d08e208a436e931f1afa38ec7728f728fab161c84b46ed8bd62a74003829718262fb403982a907121bb46e989972262260a376c5eb153a02cc003829718262fb403982a9071235f43ea84d70dda014c4848aeb0e5a0d0417282ab055a0abc9b391e716411f566e9841d1336248c76493268ddb374c6c0438993aa269450089c71afa24b409085530dda222a154c0b317da01cc2f58c13052e2a7415489a5136e28041c48c2d10ce1bb655c8e851ba62642154c4e7016601cc2f58c13052e001c54e82a91ba61fd2154c5eb153a001c14b8c1300e60aa437688fd120221ac5bc889312d631dc77f46ed8bd62a74059829700e61b749b38b21085e1bb49939131132a3bfc20e910110e51bb62738987130249dc52246dd80e6374a154c99913ae44c46e9898480e7001c4b78f190a0a304c0398e0112d901ce5f68c1312f625f42f58a9d000e0a5c85a80150552450405986ed0aa61f544848aeb0e5a0d044b48af90242246449182ab19760b94aa980730db91f564108d808ddb0a5c05985eb153a22344458aeb157236044b882ab19761cb44ba834111f61bb2154c0b311a63c6428285eb055234c4444863f1a2d0aa60598ec51e3242d42f58bed1826001c54e86730d2e2084731897d0a0a4444485890912221f543dc87a125be0aa453b89cb1336248c49f8f17130d0aa6496894913aa30344d24297800e17ac14b830d15862fb415485052841208e59084450ea90aa614b82a9061a2fb400380b30bd62a744b7896912da25f44bd8535283e20844b3913307b61d82410c2ab0e0a230476284d487b7119c3aa429780da0f6c14b85eb09be136c16f8073001a162441142df855a296a169c07328710a5e2f58a9d000e0f6c45e829705a625ec4b7897d12d23124282851312da24cc48b88c10a6a4a7484b896685a70f6c28285eb01660b4c00585891766100487a42d385a6162c0c88025085a4052169cdc3214e054c119823b19ee2eca14bc3db0a0a02cc2f582970e2e0b4c17082d90472231c12f90a70016370a169c3db01660a5c38b88d3118217ac1ed82970e2e02cc46982d305b61c12169c2e724020ab42718bb30802003214bc007016617ac54e871d05be0b4c4108297193e16ac005882388022eca14bc297004a3174550482189c60f6a14bcf5908fe2a8482e8b7d052d0f6e036837f917a0ca62f58a9d000e0dfc6be8dd306520f6a3aac58726590f6e4b488e10ea90ca619483da86ff374c1bf474d935a32ec4d8437fa4fe0dfa1edc00712dd0dfe00380b30bd62a741ed830f17da0dfc4eb8a011372148c3fa437f8e9a25bc3b585351672242c5bc837f09dd1d364e389bd278a26a4659931e87b7001c05985eb153a1464594874d1e320bb441089c7278a247c4e4899707b6260a410c82106ff10bc590837e904325ac3b5897b0a461fd429a8b39153e3bfa3fac081134e264c9278b4515f1001e2f58777184a001c0058589080e2eca3dec06d1ce90dfe12b837e8eb715b44ba425792d2411c4bd40078bd61ddc6128ad9153a1d6c00382570b1643da12bc5eb01661ddc6128a9d15b21d6c00382571642064401295808f130e3c19f876a84af176c2f0858b0356429c12b823b0de11d6e22491cb006a) (q (ReplayFast.packedGroup 6 0x23d20aec49b0d7a560401888c11d25012e0ae84db09c6144c0af873b00962bcc03d8e9a8097057427184db0a2636dc3ed815d09b630b467e871302be1cec38b86212052012c3b6876f00da135447581d70ed625c44be896f12ee22141e2415f82ba136c2898015185a138c67e87170e2640a4025876d0ede1f6c0368733097a16fc6db84d52a360b6c22e8705001a057c52d81e512fa25cc5c0897112ee1b86436896c897b03dc11c82e1070505760258c2d19fa1db43ed806d2736137c66b87130e2e3b14214815d0dc23a5c25e46e180da05749cd873b0b6a0bac25ed24d12fa259c9ad84bc809730b467e876d0ede1f6c03689a1133e269c4cc8e4500964e6c26f8cd70e26265c87784ad1216243445688d125ba0574370899a82bb109c214857f1b86080c382815d0f7d012e6168cfd0ede1f6c03689a71c8a1db44cc899f1342136c81484e30e26265c877890b121222b43dc92dd2086266c5d5857f2af61c140258cb4983b136c26f8077183930b63328c370a2630b474d4c3789b630b60698c1d1d890f164f789f5138227946ee935b0a6a3ce41e24c1d88522bcc8d841d7801a162403681d6981b0c5c352426384c606ba354c75719610bbe1778a1b06ae1aa447e4c0b8bea2eda604c7771739300e09b89a497db20dc767436d86da24ba5f3c63d06b23cd248ac915125e070448c4b9d8e363e0c38f495992be2e744ac4bd39a3a2f4c43c850516d6055c9bf4bd38b02193c5e1c4030b6d2ede2c291fa97670abc8f387f4976326944ca8cc9133113868c484e0975f250c937893a8dd71bac4be4bad93260a7c4b24ba1861a0b9244dc94d12e2226c4994b9d9e5a254a5cdc1350efa0fda5c9c4270b7923a638488e916c52e1e2bb8841029217225c0c985072a39223fac7f50bb52d661c087c285330ab414c474b86161d2a5a5c06d13c51d363a68e84968b255429a806d12c908de2bf830d031604f40f4823703163d2a59ac44507f92ca6005858519852c8e2bf818b027a2bcc399874a963315fc6364b09977a3d62221c57f1bda20840c7844325852c0618785151e092bf620088208ff30bec13c8347072a1fe45ba4299855e4b3a12cc3f107ee096414c49059de2241463d4ac38bce21e2421c5ef1ae103fe07f88429583002c2c58dc280d30294053803b00d12a7e24e85df1b864b0c8ae482f905e0b347ef82d105460d547694a698f1a239c58e8ac700c20be431c8a9f172e053c37f8a68953f018417c8fdf0b32156c16880eb1da52a163b68734882b1e3c20a8a3294df0d34560487d8e8a2e04a5c475d86ae420a0dad1390c7206d21dbc33f021e0eda35fc50f23a2137c75a93788d1314ec35f46578d220e6c3a242698efa54da102d163131d06a601b81a9040a1ab4134461b888a13e22f1c5b90b6e063457e41ed925e19dc49341d38bd22a7a0b1c8ed11a229ba037c1a502c501ae1bc806f03a601ac32a8a1d0cae01d41e19569055e4c3a0e9c379060a0a547e2406b860a0de40359195243a332a035cb530eba0c140378a8503b601d4035868903a600340ebc4070bb6126c0f641d380de0c14542870500de076c03a806b0d12003458482dd03b60de443e806f060a2a145a9875d0eea01d4035868903ae074c2f1803705120fb405a81de8bc70de403781db10fa0c145428b530eba1dd403a8af300d61a240eb812b2ac6186a0e9c1a703a616a401b41d780d6003418290f316ce40bc98e8ac30a2e101c2f181d72ae22cb2561d1e70bc633545964a858e0616242c59539102129c62ee849d0d7901be5a9806f0ee60de40ed830514e236bc1754a718bd208ec0be861b9996119c30d86191b0a0032037c7730eba0de41828a7100de23ac5428703055e40048f381ed00663272542c30503b636bc40841298a3e13f2037c5870e0a04a4182806e94df1b344bb41298b0e28741bc830505d60b94ab482af001a479c56185df025207245374a7186f20c145388a1d150a0b94ab482af001a03345614a8594e20c14542806f85ba01ba57cc38f17212b0e2c38e92950b291c538c47d0ee61d741bc81db060a29c45428a9f8afe40da542cc7d0e062a1496181ec950b1c0c31f4a7199fe122c335487d8bde1b7e3b78ae28ccf04b42b145d38bda0a540f041db83b611f41c8c3051b1e2a2436f41db860a0ab41578391001a076c2e98667084e120c74f865d00f20b7454246678ba60e440ed830518fa199c14a84e300f20b7438c45d38722076c15782ad001a0c1433085d318fa33fc23e866b0cba08ec03c8a710cd5174e1828427090633fc335865d047601e45424391872217a424184a7880610b21c8c47d0bd217bc2f682ab060a29fc3338cff0cd6197403c8015094e174c1c8887d1fa129fe15782ad261d076e0ed82dd00f601e4182847d14fd2a162418a7f804e29c600a8b9a83b7161c0ed8ecb14e2465c182919526724c9433886971ff929c6327906c94df043c1f641db860a29bc53f8a712476369432a82eb087a076c1f6810f077129be2f485ed060a465435681a714de161c32a85e3175e138a53fca7101da2872538c5e90bda0c148ca8a6fa32e19c2325c6970c9611e43794a6981d6445a533c5f70a26359a52ec5151f4d296628d8560836f3bb40db8a1494af11bc65c4a4d8ed24032522c74304a61d1a515c5eb0bde0702512c3111601) (ReplayFast.packedGroup 6 0x121c01b407d870a01f20e6c0951f6a1c820e4c1c91399024e03f85f7009a143c3bb8723009a0c5c186809283933a0c4eb41518bee0c4c7ed8779052a299c01a918481af021c51a407180e23042060c06d20e901fe024806d001241d203ec5051bee1c84189878480e310bc8e24009809a012403685ef00a20304282850f002a00244398c25061a450494a87850cea01c40f4816500fa0d0417084e3081a01fc4bd80d713ba272c69f81cc81af3afc2d1407f93ea278c500948b17d501f60eb82af194901c603683e700e229c40e482e3189201fc80040718e06329446040098bde0134060850500a20054004831300e2069468c83bb036601b403e81e902ca065410a897d0a0a01b402492950a1e035c4bb85050a1e25d433b81511396073662d89bc82a319dc837889d1496227c55c88b311fe23343a28f81255a1ca41f58dd9049603ac69b40d7a52a27cc4f081cd13f24974682407d809a0304282806d0012012468c92950a1e09ac4be807d13e627e492e8d2a80fb01b4024929512fa143c282807d12be3a344aa8c5b12ad01f60368049252a143c263807d0dc627444e789cb0ab2509a03ec50500924a544ba896d249225da038cac10d39002602680510182005428785050bde012403680d71582054438b800900fa002400a81e305162b04148820d00e1057653c85e080e300540f1829102ba009c0388dc3080e177a038c8c120ba01c20aec01503c60a2c23e8c2904d601b40ae87030b120edc0ec86730bc2472c37741d9867628420aec45d1b8501f60ec8a75032a00945504009958200540ae81e3032a009401082351b86177c004840100fa138a11ad05d1d3505760ae829b006a096c6478b7c82bb20cc94a806d12f60cec0128283046a29c4381905d076e4ddc0ae8e630da905462f786a5056a1e1206bc0c1009a01440cb850f0a0a012403680d7067625ec4be876112ea245c4b7894d12e225b44b4821b0ada1a34345812114320d5c47e890112060e344098b7911261e841cc8835086637bc2a983d3188e1eec29487ab000a05cc10b82a102a10cee48b894d05e225a215ac1e703ca2b04148819481af0124036850f0a0a25ec3b0894d12d2086c06b8a18843725bc0e7c75512d9035e9f288f681833b1c02640939b6e0e22028c513062e3e22026c06d0182025402680d7039e014443980491086024a0e7c317039d024e4be876b12de024c4848b3912d907b6286808f09f9073e28a8f8880a301b4024805081af01240268d19012a17bc479806d00a1013606b8d1900da030404a804d039e035c2f7804915b2086c82f86bb1565073e026806d018201244a6876b12fa25ec4b5937712d245e40e780611b161b520e7c9271246247c6fa86a70ada18ac20e84bb067904ee2ee81cf0ded035e026806d0182012409d897d252a07b44bd82b526ee057406b80611c8a0bc436a41ed925207b449642b5932a26e44c088b7072a21f20f6c92f03da24648a1891a82bb2544746914512c904ee0368049020e1dec028c0512571041e578809481af1dac43e8966809b013418680950bde21cc00a914103ad01fe036845d02b9013618680950bde309403680c100920abc026877b15350136036897d012a21cc028404b8e060ab45d940498fb6012c04a806d01820124026876d0a2a2a8c38f8b83062a1742026c0490096025403680c1009a210c03f85e70afe0f646be91711502055c0c7407f80da012c0608049009a4c6c3ed8095108625d44bb80d700fe25aa06bc76b113a227c55c88cd12e2188c7c789a713ae36fc4a5407f87622dcc1d48a610cee3cb4475404d8fb6012c026806d12fa01464ba897112d625dca39896e809b01240258095009a303418b806d01822c8c2bf848b0e0a014415a404d80da012c060804d269644143b7862116a61352026c06d0fb6012c04a80c10ed6020c02685e70afe01fc67a8b290fea101c1fe407f931626144c6897f126a19dc5e68f8e809b1dac026898b131a261c4bf8d6312690136026890513b901364b5876b12ee013403f890b01ae250a03fc79f12e901367c7937480931f6c0258095020e13dc81a830d0bde0134399806d018201fc67e876d111200248008c7f0ad2005428c89690a02012421785d71742079c1a0826b12ee1dac3ed897d0676244c45b813a86770cec4b887e50e2620e41e7812112dd1c4e42a8f8f181d0cee48588a1067513de03f873319fa1db4444810718fe01b402580c10ad21f6c4bb871309ee1dac4b58885120b266c4e58d3f11d7241449f48858fca22144a194731279221620e879f133e208c4e7479f8cee358c3cf404d809a01fa359c33b12ed13de4dc89f5110a27ea083c73319fa1db4036804b018201fc004810708d2126402685010fb6012c03680c10ed613dc4be896f0a6a1aca083c47d020d222603f804b012a15fc677488593ae24bc4f1883f12951cce3b78bf28e27262c4c08919130a26344c3883f126913569bb8cf51d01122e2f3800b176d0f160118cff2a3501fe3ed806d0096025403f815d08ba0034245873b01824414678900114b501fe24587350e2a012c04a85e70bde1cec5429105078a546c1c0845d00fe40049e0448b8fb6012c04a806d08fa05742f785e70cd633fc11e87370eda1c54245876f078b1f6c025806d018250aa0aec15d1a622224136415f888a)))) (q (q (ReplayFast.packedGroup 6 0x542c29a890b1e1e13dc3db46938a6a23f44858d4f1fa613dc5228a348d13141481087491cdd194628987208c57144c9f98049041a136c26f8a1d097a058468e8ec48c3312e4019916e882b05ac20a8a868baf49e4a8644918922175a2efc4ad180e1b4c24485d7848e1eda2e8c63902de393a2d2c70d11ce2bac2958ad708ea1ca22a4d08f120e1eaca7a8543988e1d12266c691099914667bb942e86a718e41a981731ab513de1cc8cfa89ab1a0c266c3970e8913267dd8122892b14ec7dd85528917039c26b44438546016c16644158df61bfc266440b9d1216742cd816b08290ede75385e286ff0dfc01343b1a1be2e9ca64438d83b638ba1bfca292a3d0cf628884df1d6a547a15dc4b9092a13e208dc2fb023506d600e81b481a31c9406842b58016302a159c2f10eb9033e439837e801b033c00640cb8196003206ac0d5001900e601c800c83af0c140eb41b78abe1c5c2b140af993602ba068d40120f246ec4ca40af8c9e02bc4bd94c50c420cf44bc40af80da5314057933101a211947538487021b033401b40ed9e6239b2068c06d0c9e191c05794c51d4e194431080d101da04344fc82bb28761f52086c0df0c4204340db82b312ca258c4ab8163129d0ace38488e5157223b446888e715d63fd450089d5132226dc87d8f311ede1b2c496829f1eda0d2425241b7924a256c17c8848821b188408689af13d64ed415987d4821b188408681b71326275c4228965069a1f520dbc10d0e0e1dfc3108a3729a60e3c0db82ed062233d495d9336836f188409780f507e209ac1a08f34821b1c1c3bf8621140243ec975870911da23944688ab90d9a492c3a2826b06220e3c07a40ed821a25ec03681b7132626244a789850cf603b448c94f70f1a38fc58d88e70a923212076c06d27e6141c07641b780da4c444b2895712b6058e3848c5111ce23940a5c53915d62ae47988688821b27e4086898c81a301b43278647015e531431080d113f227ec4fb898d12be00f486f800311ee17d403e8ab924b24cca068c0af1d4e03440a5806d27e6144c28389ff13d2274c37689c481a303440a5c09512f103463278647015e531431089790d6a25cc036897d00da034433d89d524ba271c8d2945881db264c4c286ed1305034633d80d11212243457588d1180e3c9a068c7431cde086a057c64f00da53143298ea70c8e188415a838d01da02bc9f8846708ca034464d9177006e09040b1896113fa27fc4c789e9138a24ac86f867b087623f447b8b79115a2ae482b85a50b962db46a981b70296234a0b1cea708ce1efc32980af08ca45dc01b8c9b0c8e193c75394c5056a0e349f8809d00da18845b58157002a0ec45cc816306390ec619e92ea82c70a247be40d18c4227e44fb898d0e12239c57590df12be0344784800c815f191c0578976821b4c444af40af856a25e405780ed056a01b41c6864f0c8e531475380df021a26244d789eb13da26fc93188e711ca2bac55c82af0815043604182ed0a8e037c310867b172a058c4c889b7138e4d043848b7b18a2239c47688e5021a14fc56388d115722ddc43186cb0d9a1d149258f311ed609ac1c781330a62075c6118c1b12c6016c6638c6e82c719ec06f86210e56058c4c08709075a23b44728c5111a22ae436586cd21d21d120b1c6210e5219ec786816308de43e20b1c67b01be18845198709021b23b447288d115721b2c798874310ea1d12057c0ed056a01b41c6864f0c8e151ca628ea701be18841db8163021a271c4e489c5137e260c385867b11ce23b44728b1b15d6234455c8489075a3c340574163936a26044db89b9076226ba086c6210c8e193c75380df00da531415a838d01da058c1db854712f21c3447388ed11ca2bac4688b77021a264c50089ed0bf62204a3384890a86040ca30410d8e1a239c4728ab915d612ec583810d131227ac205cf31075a3c3451a8db519f5043638688e509762c1c4738ac711da22bc468867b157e314408686cd020a093c3db87bb0f561fc413a843b170e067a0b1c0ed056a01b41c6864f0c8e531475380df0c42058c1dbc9f913f626cc4fb89e7131a2f2c3958729069e14ac3d5870b11ca2ae432b89c3055e36d467d87b681db3a9c07683a882c7058c1c6897282c7193c03682b50a8e531475380df0c42058c4da8981136e26e41d8c70b0cf6239c71f8aeb0e523c346f041638c42191c3278ea701be01b4a6282b5076225ec4be89790cf61c2c47388ed11ca058c58d8aeb115e2ae479783ad1e1a172c55387448763263c4c889930e1619ec47388ed11ca2c6c0b18aeb115e2ae4797872b075a172c8cf874481db0ad41c6809d0ca653140368ea70ca2191c2c08465140603b475483b707610f3e0bf93ac876f142c58a43b180162a045948bb702ca245497a933726ee364c6ca88e7163a30f45df438d8c9e191c03682b5298a18841c684650c32560c01b8f0904e24bac97a833d8e120cf447343a988ce1efa1c6d30f01a23a9a19ecaeb086d0ad675380d1261e194c328858114060e2404a85e708161c12157c4bb160d0a6e37d87290992166a141c06d24b1096e8f191fe8133239404c8ab9148908d62bf85e900d638ba015c1db027900a6014802b0d250836289804909be01dc59241ed8886375454f41d98016111441041d786ee0fb203fc50d20e602540f6807f08ca) (q (ReplayFast.packedGroup 6 0xe545b247199fb617dc18982950a261c622e1c5ed2089165602982cf02ca170c2df8581273515962f7856511e624c2044c59501112ace1fd8e6695473b1426e4a9b868e2f6a54bc2bd29dd2a162f6809c891f0e8c230848e9203160448085c294eb1c2455786d294df15c4152c2a50fcd299e56395191a85038e07180e7014d2226318888894c716042e1846712ce1184036890112fa07044a6818d030a4e22480c17f03124e2240bc97d1ba64bf202ac09515860122002c63502e20bd4452890111aa205c7e6859d1c3e24546a786fd0ae2106c3d782cd00aa00120c1c183004d100e2c385130e0a136c2018a4094c30254057887a94b72b2c5ad40a582420bec0524a3d9e0a02cc656831890f74bcc43d4a37aa3e137a509c77b15dd28462bf8094810f0c346b74085810e021450b4a0d91aa27f617d8011024212b43ec8859014e38a43fdc05317ed17762ed85dd085e065c22b87fb186524b63ab871a92570c247e04115873204548f2491584ea18f460248e38686471a470c083118350b44ba419b883a453c25d852b0a5a230447e88a1033617443d548c1897617ec78687b7033636d429f9272917323fc48088d11126301413a81169167143c58f48b1a1f627aa0ecc5e703b1229e20e8bb490f7179c6de481987b633d23e9c6970c3d1d9e33b904285cf12e417343298a6a0ca2362c06700022b2225cd0e520011146228838195e601ec1c084e30b6a109c90744518972114457f84ef8b0a13ba25cc4e308a310a4a8d440b8e062e4c80042d39e0224ca15dc3d90bca21ec52040ad9ba6259a023c243015a14248148ea9227e1004216802321da011c27e424384860aea122c4452405090e3b6806d20ea142430d900105a63aa2056c509015a4134056824316020252121cdd3015a14245c1845112d201b43b5876d12ce25dc4b8825712f625ac1218635083a23f447b88a1103a166c37e832c815b02b4122840b0eda28f40418a63129a28ac4b3440b848a02b4228806d081617bc83a44518ef634ea205c0ad12ee25ec4b88969063724cc177894c848b28344bd806d0a1202b45748a0d0e4235c4122831b125625c218dd29520ea186c2c3935e848b0bb44bb896725d62374a5c8635188102b628482450e4256742bf84f9088e081c28484fd015a06da122c6dd0bce0252121c63520f1081e5de84b8838f107421d8c7908a21b142cd409b813625320cdc8a110d6166c26980571e9905460e0895080e7237c6c5897112ea01cc0a881c7033625f20e3c50f1fb624cc3898973237e0c6c1228fc68337245c0a8850f1fb624cc008871312e61de41dd86c30d0a090c4b688c10e3e253426d82ed02e2539c206889d114e2cdc45987fd1032066c10381c711ae085c124827f10022022121c71312e61a1489581c3881a22a20a8c779122e25bc0a885eb15e236c45718df712660bb44a6896d043600440b894e7113a22944538ab90fb2224c3fe88190386071c46b824312ce1d9c4be8439167237bc509415192e625bc3bc856d0fa624cc2fb831302a237dc7e0867312da16844be424592ce4ddc4a682ed14dd01ce4b8897511be362c0398245063224cc20582970fa71f4c4b94887913e38823e9c96f0fa6020c48488ab00e233e44b647d392de15b444f8aeb0fa6166c5ff872912da086c2088529110e01b42618dcb12f9102e499871312e615b448b840b0fa622ac03880828fa7227c471859a881725cc2a389690d8625b4041843b159a0e5c458424580e60bb44b488df122e25d44b886c31b1606cc186894d048a024c4b7424586ae15b40908dfb143223f447f89031142204c6d988b90f4220d40b58d6b218a0f4c4038809048a1ffc2058be127b901ce4b889750ada237c6c580730bee1f4c470896f0e42141448a896c91c31ddc28787228fa7362c46f8971001201ce4b4891711c224cc86387d300e625323e9c97312ea00444b490c7129a24b44b685050e3e1d7c3bb897d12de464c0908967055642ac3e988531156242405280a7094230046088905007641da496c9750ada24544b787770a1e1c7a48ac97312ea245404148df92e2362c46f831512570c5c187892d12d1237e4b889750ada362c85a8973125625a446f875f0eee25f44b786850b4225b481089fc91bf25c449589690a26362c46f89fda91224b649990c7129924ae3bc8da8922b1a142d049058732352a128c5c904a21712475c3992279234e25a855c919b058445448b18876304456688b1115e0e6442c890d1fa6231a460c50519550c6e3bc831a911318cc6928fcf154e3042360c6f11abe1b02442c77d14f23f2c53c8037051a1bc2440c17d0ba502362228447011921f629f909290930a4c01347678ece1a7c86148438a0620ce22384f88fcb2d443478f9681bb007423b846f0816387c06e47d5883a1bec52a8bd502e205cc0b58e070f4a1eac23b847109ae11640308012824f3eec093479f8e122bb4846478d8d1e2ab23aec5ed052a4114379877d22a11d2609a877d14491c5e28a8eaa82a7054c64347138a1e3e9a383c50f15cd1b8e2dc818d030a1afa15dc50f2052157423f82ba8d972f4c54f454d8a76153235dc4ad1fe2409436986830f6e1ac222ac2fb002215fc57b84551bae2dd2353c53d16091a962f88a9689df160c964404396f222b427784f5167a010c76a469d91fa) (ReplayFast.packedGroup 6 0x138c21484271d2e483a2cac4ef09c5159e28891c900ee47422b2c03f15a9132e2f98b4889573644384448f9b16314a1d7c6470fa50e6ea68864f1a3a161c44a861f0d5a435c2c386ca84f73cbc13d438b94024b044f8434d8d9a12ac1d743038b020e2a12ec03f1bd107be800839083630c1c5cd41a1860a2d9a020c041091e0a1a0c4d0890129053e2dc817f03121afa06dd3f10cd100fe036897d007e053c575834d01b61cb458e82b72232365c001869511ad00fe575834d02a2036c3968b1d036600fc5058d46807f0d3401f881f053e07ba0a7c15101b6207c49889a281b70e6c0a780db007e207c575834d21be1cb4113847704ba0c0ca648141036206cc0b8801f0c1600fc57590df069a1cb423b82270f5601b414f82b7108233d470381a0860700fc57590df069a1cb423b822701b6053c12e879310361f2c0a8809707762c7414f85670b2a0c0c1658841099612fa12ec151073627dc40f8b1d069a1c9414f82b70646037c2948d4713a60cb4176877d026a0e3c316414f8776207c58e8aeb069a0a7c3968803029e14a46a3832d071e23ca0a7c34d007e207c14f814f000606cc0f7c1ef036300fc57590df044e0d3439684770f6620143d787ed103e0a7c0bb8beb1591053e01f8aeb21be0d343968477044e1eac40180db103e0a7c15b85470efa04d434a85950fde21046c98a25071e53240a08e071db1036e01f839b02a2207c58e8aeb069a0a7c06d89f71252016486f872d05f2352411384770f5e28dc3f68beb0e31036e480815110f6000c14a8aeb069a1cb486f8621007e05945638a850d8a164c2df840d029e036c2b28427085216e471380150b0a078c0f483e303621efc12e92ec81b7000c0d98aeb21be0d3401f8227103e0a7c4d58a951a9e036c3f687188d8b21ec575834d12021cb486f803f158e362c30286c52482166454a814f8a46053c4904a95946e2472362caeb21be362c302887b069a1cb423b803f044e207c58e829f098e4ecc1658d470f261ecc3e588050d8a28de57590df069a1cb423b803f044e0e6c40f8b1d053e0be46a487b3003e20147d5492388762d82480c15112f2151c58e8aeb069a1cb434a93b311af351c3f7c29f007e2bac1a6872d21be11dc2ca8841044e151c58e87ef05951a5601f8aeb21be089c1a6872d08ee0e6c58e829f0d2a0bdc1658d47003e1fbc49142cf8966357c36c86f6807f2c7414f834d059e0e6c40f8aeb21be1cb423b80e911ae164c01f8901003e2104305833092472bac86f8151103e0a7c42085670c165322480c29f069a2bac86f881f1d7923ce15b8d9312de25a43a493b2807f2c7414f834d059e2bac39690df198a054440f8ebd007e132c07484770f261f2c48048d7963a0a7c1a682cf15d61cb40748cc502a2235c265803f11e6240603382f912f123ce575834d0e5a437c23b881f053e1f2c75e879291af0a7c57590df1b16181458e834d059e25c4575834d0e5a03a486f8477103e0a7c5628a870f662014564480392ee0e6e1cd84c715d60d34036872d21be11dc7858b1d056e21ec40181b305ee33d46a381a0900721ec46b8aeb21be18d41a68f0b1a82207c401487b82a225e21cdcaeb02a221ec03689b50bf61ffc84689ff069a1cb486f881f163a0a7c48082cf099621041cd832c90f72bac03686c321be18d4785834d1a82207c46b88f313720164401ce5b10f605047cc880292032bac86f834d0e5a11dc7858d41103e1ecc402887a91e7235c575834d1a82207c2fd87ff10f5235e575834d00da1cb486f84771e16350440f8b1d053e331416782f901d21e4c3d987cb100a1b14265884116ca25f41cdc39b178e0cc243dc34d053e0cb472d824b02891fbe2658ed88e4717cc82245658be60a542b285be8b2b089c8ec80888acb10a4550415182a2020a17ac3131add05462b282f50a1e2c741a6829f1d6215940a8877b05ea143c79f41518b2a0bd42b2850f15862c74575834d056e268486f8d410c6a18844cf899b1d6a16040a881c10bea16e419d817f146d054615b8a9502ca16e42fa81508b2b2b0c4b4856505ea1ddc2878b1d069a0a7c7ed8da91d620adc04d89328acb25bc40f8aeb069a0a7c6a790df0e5a11dc2ca85930aca089c3d987ef000606cc38cc1ef02ed15962b2859515d60d3486f862105ea2c7414f8cc5059e014c15b84e309be10a4289833b0be21de45508295000516564b8834d0aca0bd458e829f0b2a0b3c029906c8b2b0bd4561816502e225a438c89328acb2bac2b293a312ed1596575834d21be188417a8b1d053e0c8c4b880030bea16542718429084e2404575935121bd0bd657582f512d63e844b742f58aca025415b877b0e460bd44d68af10bce15fc57481ec85eb1c8c2b28095163a2bac15b8593274626cc2f588f30412247456682f512711c8e2b2809515d621ec9d18b1d0e461dec38e85eb12ed21ee2b28095163a1c8c3bd908912e11c8e1a6829f05da0c4c18a8a9505962b340b280611246179c2bf8ae71755159604a8ac3163a2bac563834d0e4a0a7c15b83231762265443d93a3134217ac3bb8aef0e460bb416588d700c224dc2b2891a95df142428a89971cb2246a43dc09515d6266c86f862110f52b9e540800b15f92b361a6829f05962a5415b88d71bfa51c2565c72109be0bb469a47d38b0e1f4a561c81f1263))) (q (ReplayFast.packedGroup 6 0x14240838a05098e374c4b385870312024c036897d000e362c2b481cb0275066e01e8107140a131c6e989670b0e0624049806d12fa001c4608d8b0ad2013458f819b041204ee39888fd121641e44d08997123624dc79884bb027508262c485870c9a2cac27e41ed84ee2f9a0c4c107098e2842083c04d007a131c08383090ef606244b88107009a3d3c0e5c0071486131c026803d1ea20c2400388fd255a0d044ba927f0ada1872083c007009a1c942638107012a374c1ed81cb11fa095c95641cb800e2284359419b9b16266c19589dc820f001c4bb803d00da01345028b010bce131c3928007046e2ca4410862d02ca25f46e98967122e24cc3fc8968800f0134263803d000e0252064c0370966457a026c03d009a1dec26381070192131c0368816827704740cd40c98192131c01e804d04121dec04a8dd31f4e17ac6d889670a120bb405688dd1b1610da056d12f16410136263803d009a02b43bb81cb173a142404a85870bd636c434b8b21063204ec23391ca839700f40e580ad898e374c01e80c9129a02b428a84c700da4d0c18b844e815b131c4bb833b1ba64ddc4b889170c6a018436a404d929a131c036897d009a2304056404d807a01340e5c4c714ba0252026c0c9098e00f4036897d012a374c0268967129a0c640e08a2b178906be4ac895c819300f426380950192374c4b385e700da25f40d78ad927cd06be2bf85e703d906b62bf85e715d224a2064c03d1426131c6e98967012a01b44be80c90eee36c40d78673035a340a0d7c57f0bce47ac6e081cb0c5903262638dd3007a284c95a896714c201b44be88e10eca1c945758151019106b648481511299054e0d681af04c60994684403d80da00f2067c57f02a500f6263896f1ba6259c04a897d0a4600f40678cf51a324f4c95a8d0111ee20743cd894c807b131c1968a610e4a00f2196c96f098e148c04a8971065a033c3ce432d865a131c4b8896f0a4619543cec79d12ed19566e9865512cd0cb64b8896f0a46206447b881d11fa21ac2638dd30ed6259c20e84cf0dfe25a41a3832c9033131c39680951ba64ad4067956e80ff01fc40c46198aba11fc30c476d92f61db41ba49299426179c38381ec924b3aec7a642df85be4b22490c70501b250f452048cb8dba1c1a436ca090e150ac62c18bc2855b0ab4840403d856200f232acd1919e9175e7f883d2894f02bc531445f895a301ca03845880b3016422f864f143a195403d84a709c5117e02c83790e7510861838be280b3016404ec36901a62c9202cc45f084200548bf8fe10cc20eec04e87c3164a1cec06f862100b2274c4fb896113d2277c4c7867b0ad6301c46788cb114222b455c913922421e343a2841b1b69016638488ed11a221b402c85d712bd21b64c689851dfa262202cc70911ce227c4728ab911da234458e829f00b2274449489e713ba3dbc87182f90cae2d3c8d087b708361eaa02cc05905f2248477e892480b33cc402c886d1c1e272c4e68e3f0d9a44e42548d3690db3cc47b78f650f6e201c602951104f502766d3923b22fe3f84330809d159a4cc41bd83e707c6428a2ebc9571d1e301a22fd23b12f9108691d8fe122fe19845738977084227fc4eb89ed13921c244768b8b190610342718077143a11842eb44218cc22b9c7f0917f084225844ab895b1d1e25545a293d088432b9c04b842108be288c8bf866118a221b44ef4a239fc245fc330924310db0274566445fa2fe27a422f89d8884345fc7f083bb084227344f4925b137e1c2461f88e911ca039455c9057189e1a0c7dd8e6c884319ec2c98fe122fe21b42108a2313a521b633d917f1fc221b4a0989c488bf45fc3308acd0f8618041a08ad308523be40b2817f08be138c029951f101e305a573c50727e62c9456ec46115a501ae1bc806b0e752b3691d8fe122fe160432785b70852175a564c9e313ea3fe44fd486f85ee05c44374ac386ae0b4465480530b3e10342724ac186b242cc47c48238d022852212c41d10450ad618b8650846f17d415a830d0316021c11b80150176438490082eb200248342dd823d084a02bc3364abb912a440a11bc18b0bea0c3411b8c18952b188c6ff42fb85563dc2053cbf908520e42052c4910f55022e09082fb014a022c0534a858c46266a1dbc581076d0dd61ba80488fef1fdc4b7449d806a1c1486d849c8fef25c44b48977122e24cc10d87f6946f0c645724a0b80f20c2c0c582e68eb33d645508759096d1a9628786a4886313f48e784308467069456040b1804202c41198a8293e3062c81a830d18fa1364173493180f613bca4f8026920312f42de48d7a0022a32454c23b047a02bc454842720024e6c17448a989c622a4277809d212906862c185852a7105f60be81a091a703ac76c488d95762e7a43dcd8b0e51206e9d98adc900718cc31887aa8fdf364c4bc4719911e1c623e9c3551cbd1bae69c89ae8653266419489968c571ccc31586ea81a30344394442d812a22a428788d308591f2e0ac95390b06064238cca45194e223205ac18b060a0a542f9870103d2078438c921d2236005405a87c08e330c142f9818b052a07a438083771506160c900953900291b2e5a289568d8b259c9a6890902a225ea34ac3e703cf079c0f481a5233502b634a890902a202b234acdd3203d18b62dd84011501182e2958d9a8b7f) (q (ReplayFast.packedGroup 6 0x15544458ab90eae25f48778e7912ea0b544b340c18d8601f44b6808712de01c42f780c112e218d4028900912fa316c33988e12056031601e85da8183001c4b5807113e2253402a808712de01f44b6821b0bde0054036897d01820c4c33a857f0e4a031449086c4818b15fc339803d1b810306256894d122e25a419d812106ae15546268dd11116225c29385290732415c3d085d680fb020c03e89770fb625ec003868912d501f639f808700e217bc361807d12d6001c4bd80c1102a25a2060c73f010e01c42f786c300fa25ac003897b01822534024848723ee4be2060c08712de015448b83bb00e217bc361807d12d6374c4b3876b1c79021e03885ef00aa245c3b6806d000e25f44b5850f0e261c1c7c4903512ee25a4176894d010e25c450d89030f4204543b6835700aa245c4bb8971143623f4409883511ee2ae44508635000e25ac036897d008e25b441284d502d6415c50a878f1d1210442cd408780e21db4003896b0a1e40d43898055010e19342188ea8810f01c42f7876d000e25ac383850f206a2534036897d00aa245c4b48f8905da15fc0a786211432240c3d0811511ee2ae447e881306ae1c4c4bb81b312da08cc26a9057142a1fac2c9850f15961afc26f82a1042a014c09f4071812a01c44b7876d00da143c083872520ea0bd40438093129901c64b980c11a3201c44bb80c512d9035e399897a818b1bb404140c180aa245c8438547043625a409080c10fb625dc256855500da4eec44540c1a10e25b44b9843b00aa005448b8547043625a4060809512f6149c294806d12fa1bb44bb85f7018a0c3461a897100e615ac5328ca30b42306434881650d3a22845bc859d09ea190406b40c592e625ec036897d00aa245c4b48121129a0cec1ab8dd10ed603144b8811d107223f434990b314310476928881316f24f2c37f82cb00a64c2c27140c586ae37441cc83970ad6328c50a869d146605cc41240c18a8e25cc0608d1912ee01c410d8b33010501c618980950a0a01c457240c18182151c04a8055018a086c282806d0336219c186894c818b015448b8969024203044bd8973189a154c0368257111625f455c94552a8e4cca060c547012a015448b87db070a086c036873312fa25a4833933280ff001c4b540718bee17d41898caf15a241d202ac0c100aa144c03885e71d8d01c603f80c10e2a0154062894d00e225a486a87790a262b440e69074818b522402a4071877601fc060871500aa144c06285f50bee3e244b8897712e601c44b7805112f61d5c1c286e112f9031606080550a263ed449982b7018201fc02a851312e203144bd90c705de18843b089770ebe1ddc08e40c180aa144c0608720818b24cc03f87db12e2031415b9127077625dc13c875702e2083402a84030bf903164bb897511c2380a03fce1d00aa144c5c1894d1e8a24cc6d489690e3601fc4b980c50be225dc7db89750b02020c0c4858d12cd0316041897100aa144c38d8b83129a36a44b48f451266431c310807f0bfa237c062873f023b33d44b388c902c2119c26e407f80aa144c5c1894d1e8a24cc6d4896900fe1c6a062c0550a262e0c4a68f45126636a44b4871b0eda01c403fc5eb12ee179c177897080ab25ac003897b0eda1f6c4b78977018a01544b8807f0e3e143410d896d0d9e25cc606896b000e25ec3b68049056a408c4a6407f812a25ac003897b0ede25a43ab805512e21f6c4bb876d1ba601244b3807f12fa25bc4b584ad043625b493f8e79023a1d34486890f0a42149446888930a9a1aea02ac96b000e01544bd420d92d225344b3876b26ee238a062c96b000e0c5c3b6830f056a2532060c31712660c544b4830f129a144c38d820d12f60304036897d0eee25dc177897103120312106c71704190306289871b062a01b49f984df09b608343c280c11d6a19a4214837e818303044b8420d8a26137c0368317061e0bb43ed8049041a0d04233951f11924ddc31584a7164e226a15ac06d1ba625f4001896681831f6c4bd800712d6144c65e8651061e1c6c060859300e61ddc67a89671192119c55140c18bee0ad2028c5930e4a1b0c06086350d86151c4b4800712d61c94036878500a2245c090831b12660eac2f7894d00fa286450f896c863712b44fe88d519710146003896b00a2522418d4471911e23f44858ca70aa21ca43968ee508e2468a24ad11d0a65042e25984b50efa3ec45448adf021604cc596869a889f0d6c883432d8c76295a195c3011c6109de0c59037053216ea0d0c1a1240101c6038876c84cb01d40d08a8284c70c446b0425f91de224c4728ab9092908de1f686e707e108268388fa329d1072e4a08d251285066e04a82b718e502be29388fa812725a4038c093012a143c03882b71812143c3bb871b119a4fc46ab409380da02bc2c84071815e024c03841078eee17dc38d4071820e01b44be80af1b16286447e88ad114202540cd8c43128601c45d7419b93b601c49384107815e362c50c88fd13b2405c04980af812a041c0cd85f5015e16040a7419b812a1a944bb806d12fa02543528975118218948a180c4831305445f64107812a1a94036897d038203164b3804d8a1e3ad47f2403d8c7e0312003c4c7020e062400385870129001e01e804d000e0c3c0838703098e0254049813b8b161624a9c825e800f06244b8803d0336) (ReplayFast.packedGroup 6 0x264b78033000e00144b98971001224cc02a8917007a1ad44b6403d802215ac21d87550b423bd46518691113a1f444288ee917fa05b4021840d12163c3c59c87b71f760404731809e806700144b980091266015448b806d12fa00f44b6843b006625bc10d86ed12ee3bd4428816d081a35cc55b89748067011c4a68005000e00cc4bd88cb0125011e02a8009000a001c0368917007a25b44b9843b126600444be804712ee17c43528a9d0436318477a87d110a202e43fd816c808f0014003806d007a25b44be89730dda25bc28783890dba013436b84ef0dc622a48e8403d800a421a019c06d0fb625dc002897312fa19ec00489330e4a1db44b7800700aa245c00884ad00661ad437d892312d900ce392876d00aa1f6c4bb897d000e00144b986b512da086c63a4007812a0016004893300aa245c024896900e225dc01985e712e200144b5800712f61db4043896e800b00cc2f38009126601c44bb804912d200f40028055122e14141da804712de27f418d883d149213e477785871a4e11149af876a806701c401e8005006601fc04d808b12d601444b782430ea215fc1038109036d014601e808b12d6141403f8009126601c44bb804912d2015448b854713fa0c6c028807d107a29244bd8eef1b9e24b43b5408b80fe01c44bb80091266015448b8011009225a401e84e7000a03e4003897b0eda19944b7896701821f5c41d88910116226464a87cd068a3832060c07112ee001c3b6896f095a015448b804912d2002449982790022234457b8b8b08aa30145ba84590b3225c204dc07f00e225dc0248969007a00244998055122e2b9438e872112d61424003896f12f61d5c332897d0ed61094777897108aa20ea03fc07112ee00244998055122e00440248c6112d200f44a6831915ca1c844b5850900c225bc05c8a5b0fae11544b84071809200f400480550fb617ac4bd8007052e28dc4b54049800a00f4024896f001224cc02a8917002201c43b7877912f625dc00384ad12d61414083894d00fe15f422c407f90a6054406b4071807a01c43ed85eb12f637dc03f4071807a00140188033001201c44b885e70afe07648448df715c62a04067896b031e001c0ab897b16d6404c35e4071807a026c08380708137001401e804912de00244998055122e253452d896b013625dc0a788db01ad01262848048807b001401e876d000e25ac28780c1009304b43bd8560807b01b402486c3007a25ec09f81610bce01f436f814e827f086c399896f1ba625a44be80091266015409f891682c300f44bd897d023a012209fc76b24ae360208ec6c312de25b400480550fee1dbc6d389751492492201ec97d0092086c4b7896d000a00f44b8863501f200244998055122e316c340868311721edc06c8f1512cd00f602486c300a200242f3857f023a0c24380803d10410476004896d009225bc4be86c3000e25ac9b189750afe179c0288005006233d454f89671bd606ac1d284290fc2348a024c005001225dc3ed897b052e012467a80d781b2259a024c005001201543af8c130d3e1d3c18c400580920014038c96b000e035a002c4c7009201c44bb80091266015409f894d0136053c0b08971000a25bc0e18009126605c431a843906be0d7402a89171c3e2294525885911fe3794714400580e2012409f814f001224cc02a809b129a25dc0b0897111b6259c48b8011095a001442c8e2908ae1034217818912da0b5408e41898a0a138427f416180e2012409f814f129a25dc004893300aa245c008857f035a25bc25681610a0a076427c842f08ae214c01f935f12cd05860388977027e01240d6896f095a015448b857f0bce053c004893301362534008821b153e065c6f5840d084e1164215885310b62e2c2428aeb0ffa224478581c504de045a0a7c94d12ee00244998055122e00444bd876d0ede369c4b7897511c22a544b885e70afe37dc54f8deb081a10a422f8ad30e7104fe02480d700e225dc024810712da22cc10d896f095a015448b8309001224cc008813f0bce15fc380892b0fea25f4217845710a22e2c42a8ab920ae22444678a45122a045a09fc0710092041c4b688b312de0c240048a311e9e04764bb897526c6020a083c3090012141478384f914620912024c04901831db4003896b0182179c39740c180aa00243b6800712d6143c3908319071238b416b8704816738b43824049816625ac0388977001224cc024896f12d2015448b87f70a0a0c6c27e8a49009e291a059c04912e201c4028897b12de25a44bb80091266015448b8087907e10944ba86a912f90126038805112f600242f3839b009101f62f3800900a225ec1cd88e112ee25a402a891712de002403e893280a325bc004805518c225a44bb8933122e001c4b580510bce15fc00884ad0bba19cc03eca0d05a501464b7897700a225c2038c00900aa1f6c2f58a7912f6001c4b5807100e6161c590829700fa0c64572803c80fb17ac5908587195a141401e40718fb625ec003896b0bd6002402a80b3147a15fc6e081f50a0a37ac24e92c28013015448b8071010e25bc03e896d018225dc4398d19129a01b408380d914f204740048dc104e21264a1e8448823b121c2c3943d26bd041e4be896912ce1dac5bf40c1818225ec1ba807100fa021c10d8055122e25bc4b684ad018225ec40a89690242))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c1e48289006200d41a083090eea0f5c4bd81a9095625d204dc341061225c41e9809b0eea1df44bd84f512ed026e0f2800f061225c44a6880f07920f4c04d8285052a0b3ca3689670ac6173c24f84b512d62b4c20e897b08b200fc429409b861225dc1a089710e12239c575809b032b34544bd409b86120f4c4bb870911ca2ae40f283c915a60dec04d81e7032a141414081d106121c2447688d107c514164be838f1f1e11844ba43e387a6026c4be897707920bb40f0826b1fc225d4524820b8cee1b320f3c3d3079206942c5809b1fc229c20f2c34112e20f241e982ed0cea0f8c0f3826b052a0a3c1f289770a0a0df410581a50b1607940b28d2f0a1a25bc287c30907a62d747f089748a1b0c244bb8709095a2d74476897511a2143a105c3d312e20d0418489770a0a0da41be820b0a1a25bc38484ad14ea23b452488d10b0e143e3688673231d14361e98971068225dc2828ad308f2158a284c50b0ac1141618484ff92f613d631a8f5c89c300fc4b342638ee60a54803865f162e2b4c13144dd86a61cda268c4a71471126e1cb8794893323f44858498854b0a94721434b8efa12cc24d82690695033e3be80ce89974bcc35b43f98966158a19fc579067d0f86779803687672a2425a915e8747101c732433f8af628b2158cbbb1471078e14a81e30ba50a2e2f4857f0d46069c14585e10de60fe42db42618be61be436086f104ce098419f80d30e062ef4208415d8e7e1cd41a985f3094e0ac451c400d89da179425087e11c4e00341d283a314f2435c0ae91cb19ee0f84377400d8bca12845208e271a8a1284520857f157600342f1419d8ae630040ce83b2894f161467142fb83d60bea252c24b1e8d12862c184270b6d1266a7a8fce80bf149402f42df8a0e14046db844505bd121e4d08a85133d12164e189c10c4a271a22fc913136511562b98fad242d11262b9868715590a16407874907910a061768f55101d09465038308827715fc09d400182061724128904b0002331a13dc27b050106d600c81b4813314d404c40338bd200ca138c0250509096e138825a887b162400584450fe90f8e1f18694887300d4268442d8e4a3a52215cbf1219d0bc61a79516822b0bc408a44259bce0c22208c5f31ca50c061808ba285e70bcc4794093860e024a015c57f00550f3e2c283ce881f0c1432e44038b0e3b2a044c22701110c0e3298302827b15fc09e43f9880248b20eac709187e23a447388e511de14a42938aeb1572224c7858a451f7639ca004c4ad02461f743ef87a90026128422c8e6d03aa19fc00440518b0e176a002c00500a10f4e0029372879300143f74129800a04a21dac00514b108160028204875700147e8439b800a35921c6c00517d10e260029306870b0014923437f800a145a190c00506410dd6002878086c300144e94355800a268a1a9c0050f0d0c76002831c863f001418f4345800a1dfa19dc0050f050cd6002851c865f00144e2431b800a146a18cc0050a3d0c5e00289b4862b00143004313800a17e2187c0050c050c3600285fe83c7078c1888014861300144bc42f5993e138a177c005238625e216bd4f30a010b4e17f892e856b00144d38e4d157a268a14bc0050f02186209dc703027509de19a85cc84932014124426fa07610f208cc11907320f32122c4ef0487138c2df84290b6a546a0cdc35705e62f7438688f90a52149c4728b130c662ae46fa8a33120a0e5c0cd422b8c8e160430f9151045508ce2c790ca81af3a6415180d6843b15ac17991a1041205cc151874114aa1e3c1fc8b40842f0ecc600420da16249d2103c3951ffe0f245198217065d07662b78440839b0e5455290031d090716214859483871bec2cb8b96836f01e495f41ad8e760d0420941ab8b062e4a0cdc1970a722852014c53b00521d0a0cbc8e711ca2bac55c87ad0e8506462528da0831f10742b58709095a309c5a788e711da05c40b9816b1716299c22c8a691c1a47ba0c4c7ab0c4e39020bbc24f16e1039e2938e70803708a441388bb06c2006c0738c990c8505b61b182ab05d20b941828190807700ec3c741618a4e18c462941578c660d3c47c40b984a602e206ec70d11ce2c745758ac502e21eac2ad8f4d2429018e179870b11e21e844738b1d00320d547198063182e1bfc15082a3172e21c420e840f01ca1e2c1e987e904f205da02dc2f30e1623b45c588e7163a2b1c44f8353083a1f549e48b97170a016c06e8f8c823b239455c88ed115e04720a8d3b700c61664417414f9b1641e209fd03b085216f417084e2823b19ec353843b0fe5041e008806881af130c42040cf852a132a060cf430ae61f947e78fb31a4902e61258612813f0a5418283ee81371da452691610439025657a937c812704d428884eb18ae2a240bd801681173cc43db85fa810f15ac3f2851880ff0a545cd407d9cd2234a039c837103e385a038c80704f9015638688e5160e169451a4051936e26d45ee8994809b0c1413b40498d2e1bca023c39f16e220c422987e30991010e589825f0e3100f6310866901a610da019c57f071a282c8e14009844628ca003c56b167a09448254005810600244bd87db12ee1db40198007000a015435a811c801300cc003800512e60154392947f00e6002428787770e3e00f46048389248a10b201ec009000e143c02a88b318e5) (q (ReplayFast.packedGroup 6 0xbe4004804512de01b44be80e712f61c244728ab91f1e25d407dcadd0f85039e184870911ca2ae45a688ef1126239c57584ad01ea353c78587450a761a0c0738e72808b0c2440783d3026a00044a682ed01f625f45d4897b0e121da447388ed007e23444b383a707e20fd43a9826b008a19cc98140fb80120c24000880f0792003c7c7874512ea19cc33d858112e617a406285e90a16057c8f581a5144d003e5c78308801300041e9800f175200040078309129a0be41e481b307a60eec4b78709095a23b447288ef11a22e2c55c889301f630fc5b180e501fa048c00493350fbe25cc4be87a90bd215fc615801312ea1164327905481f725bc1c783bb013603ec4be400f8612253417c83c903660f4c1dd897b001e25bc38484ad11da23944688ab901ea026c04140f586120754041400f861225ec1c7894d101e0f4c1dd83c905da04d4007870911ce2394575803f1572259c07a83f107da1da4135828912fa454c3a18a4512ea1a045b880f9261903d64bd86c307a60d043f0872b08c24d42007c309001e1c22076d1d100ee3aa2007c08312f625344738aeb1e16239455c803f020a0f240d983d30776003c797827b073e20ac403400f8e8225ec4a688e7007e23b4468810507a61b0c1dd86cd0da24d442518b710482093c24f897b129a239c01f896711da22bc184880f07a604d400083c9001e25cc2e5843b12da142c2af400f8b0217a4007404587ce158a007c0d90c7e00da000c309129a203c1e982ed12e20004007897700da25f4076813501ea0e3c1f883ed0eea09ac4bd863501fe1c2402288ed0e823d22022c97b0c6a0c243848a7511ce239447784a9113e2bac55c8195148a0b0c16082b906be3abc2ce87ab02021bec0228f4c81eb0c2440783d301da04d4007897700020f2407a87752a9a09ac39e862114ea127c2b140f5861201b44be8b9106122e3c184800f12ee25c44bd863500da41d4076897d0002203c4a683d31f1e25d407a80f90a7e25b4728850b21ce259c27c84fd29e6111ca368d2281eb0c24007897700da25f44a6897112f603fc1e481b307a60eec5c680f481ff0c245ca8ac481eb1d143418b0d0f6e201c50a863504f61b4c2548a3306be3d72076c309001e25dc036897d000225c44a682f9079206cc1e982ed12de1c2447388ed11ca2bac4688ab9017203b44bd87470c6a2fc45628d4f0a76177c3d540b9871e02e2076c309001e25dc4a6896f0e12239455c88ed171612b4036897d12e20be440783c903660f4c7c78b4d12ea03b410d853b15ce25ac20e84590e8a004c3418b5481db2e4418440b98e1223bc44988e5157223b446884ad0776026c61f8b630226039407e83ed04d629d436886390c6e1a0c0c8409b8a7614e43a086d104463cbc683827a801f020c184880f05da00041e983c9052a253438488e71f8a25ec01f896701360fb41d280b901a6003a04dc3d30612203c095812f0172003e4b88309101e0bb400083d307920a545cd896f0e12239c4a68fc512f6227c57580ed11de224c4728ab905f2353c1dd8bf1158a28cc3ee84c908a623b4457809b001e2be2076c94d0c42355c3958975058241ba05cc309101e0bb400083d307920a545cd896f1f8a25ec4b8870911ce2bac5f8894d158a353c3d5882b007e239455c87b9077619cc8d387450e8625d43b0810501720e7a04dc9710612203c176800107a60f2414a8b9b12de1c24473894d1f8a25ec01f896711de224c4728ab905f22bac6a783bb17e22b1451987dd0992114c47688af001e155424f86f30bda25cc692897516be080451d400f8a7614643ae8972800325c4000897701ea19841e9400180020d041848971129a0be41e481b307a61b0c18985c1001e25bc38484ad11ce23b44728aeb17162ae40ca836926ee259c04d84e7202625f47b28f6f1e621edc3dd87a5109e004c22c84571566110204dc967061225344b7870911de224c4728ab905f20f4c1dd821b16c639fc0418f651ede03b2007c30912e2203c1e9800f0eea03fc2e78309129a25ac93f8c59058a143a007c309068213fc4b8400186820c244b8809b001e25dc27f83d306d24ddc4b9856b0612203c4a683d3000225b438488e7113e03fc4b7818f12d601646f88f1f12e903fe1e98775035100064b98309129a0be41e481b3087607444208ae110d203fc455867d00010746273897306120f4c93f80591c5506a6184880f07a6056609a8508801f25c404d89730ad60c2440783d307760f2417686c3052a03d470d826315a60dec24f847f1a7a428c339800f16c210ec4b68df112d6107422c885310a2227c5498a911a52171a07ac97b06820c244a683d30e1212ac4738975007e54bc4b3409b92e20c2440783c907a60bb40f2809b026a04ac09783e907aa0f944b781a914f2170c69e8b1701e9026e0f289710612203c1e483d3013625bc0ac81a9144a0e3c1e483d3052a0d04184870911ce23945758ab903a22a8456986212a4507461e483d3052a34f4339869f0e8a25f20d4c309001e203c4bb8709095a23b45c581a882b30c24007880f0e12239c4768b8b02b225dc25681a988b2103420e896b09c602ec26d415987a60f9c1a08309129a1dcc4bd803f0956259c4ba864b0fc1026e4b8830907920f4c176809b0512069c0f0919b02b207440d4828083a300c401a8a4e8353) (ReplayFast.packedGroup 6 0x2ae45bb87a10486046474289891306367c618843b17a23c7421986fb09861a3c2e48cc71f5e0212142c2a119190a0e07b80bb038a196400783d30e760d048d7842909c6014ca52828284df02ec0e282038bca1964276857f0e7603c410140bb80da02ea122c05310dd090e36583291c324fb211cca8701ad08be059896e83ff13e427e8445177253ca05dc0bb001e06b676385070d3102ee05d81ad12f902ee0ff81c50166003c84f86490e7603c41c18cdd045e08e476284e309b60cd423380bb017a547c2c78a3f0db607a499841ad861202cc0ff8fdd066a071400783d30e1a239455c906d001e02cc1e98fdd09b201dc58b8d810d964fb414f81ac83ff0714a7e81fe846308c439d420f81b2469a0ffc30912fa41b405980d305e60d040078db7012e014c1e9821b0e1a23945bb8ab911ce2c744ba8b9116362914345894d05961bfc151896912da0e6466384f0838b0a04059c06d016503de007894c81670c240598511001e000410781c50f860d0460e937701ee25946cc8a9881ef02cc288820f038a307400787c319e2193c2c088610a2200048e480f72a3e07fc30f867329ad08c623091ae841f02cc28881c5183a3f720e2c0b30a223b1a059c1fd0612003c000870d11ca2ae4059820f0f86160432781c512fa407c339861f01e208bc1c1420f801e1a62059c00f00021c3447280b3038a1dac55c820e816702cc0078015063a000439d828f15e636dc06984e30ed6109c2d785b508d200d445e81e90e22239455c897d12ee3e3ca0540b3801e4a444728ab9016607143b5820f848a25f20e2c28f235d02ce007873b016625a2089c4a514f902ce4ba828f0cd608c43108001022602cc4a68789053a047e7628412816702cc4ba4113a522239455c88ed11a202cc4bb83bf0d9a35a44be40b3a522239455c897d1f1e25da007c243001e01e40e2906c80df27ec1ca898c801f01b400792e50485003e007830904860dbc74b81c500de11ac1a08113016641b2089c70d11e21e844728ab911ce207c3b5896f0226269c60a892e82271d1496b88d907960f3408f820680df477c121836f0ed63a5c0e283410612003c0378cd1041e140c26d840d08fe25f4a60890b1222157c45087a102260f34137420f8e22239455c94c1071102ce16d80b280df090c74b836f0ed60d04184800f0e2223c43d08285084a3a5c1b784bd08ba4b24959806f0062083a189cab10b450bd61c78d210ed50bce26e8b170e7501be00590011c5a01ba121c2430f860b865f28b24848701b412142df9d0a392a121c2430612003c39d91df07020f144be871111ca2ae453582df0ed6091216fc2ab0f1209164bb8f8f12e9090e122824305873b141d54245848a0b0c28184db0e76327c20084f885873aa403d91b2848b090c39b873b1d8a0912121c73704860d4a122c4e309b601ec28182c2838b3a5c1b786630852071448084e284871964a8d8243048a1cec011802505c2361a161cb1706a5003e036897d05de47d48f482ed05860b3c17682ef058647a48fa835506c20cbc4b3800f1cf10b3e39f82c58ed6086c5c842c386de409a160c25114120d5215cc10521210a3e6db828588f6138a0cac195085249e2141c5bd02ca305a137c99b090e166a07bc02709be03dc39d40ef850a03bc569836906fa1d1c3a28b3908f6118489184db09c64d6c16f828281df1d1c39d853508fa0a3c1d1828304de2bcc07784e3298216ac666938f0b5e096c24e426f850a33fc7628a6b09b6138c283826f1b6e348489182df29810a0e1418f8f13810a3e59287c321150a1639f828186a633f2137c73f04de043c95984e308f63b1456987c3258909be1c2946d1aba0f7422d846301a609bc51c8af321da0bd2131c317135a1bac610423782660f7c90c41df802a077a111d001237a4b22053c18b0816029a100c4b905c9079e171870303cb4bcc2de41e188ca29ea0e8c58b191506a62238762832b15fc638417f82fe06940f04191851e0d941009586805b00b42a040d59fb208cc232846701aa00da0bac683104504ae25084d08247166c2d18571044a4ee207fc4f9011a13f207ec2211a6e09ec5ff841b101215c40ba85a2808f12b4004870914ea1a0c83f88e70a52149c5758d37008b0884395403d8cd204bc1b3823680131c245578c068003020c01e83c9000200244bb85f307a60a5402286730de603f42a39150808b0c2407e804507920004004897707a6203c1768047296a03fa023c309157a0c2440783d30256044c07e804512f6253417c83bb024600dc120870911ce23944778aeb007e2ae44498d4f008e14ec3a14123807a03f42a383c9000200244bb85f307a60a5409189730d42063c379896d0436127c5984123861203f4022897b129a0be41e983bb0e12239c47688e511de2bac01f88af1572224c6a78743020a011c1278c0108ca25d207fc29507da03fc091418f8afe2e22091cc4f061103fe1a08547061225ec4a6821b0e12239c575803f0e5a259ca0f87e1085237c201ec00912ee00041848045172a00f44bd40fd861201144bd83c9000200244bb83d3052a253440782ed12de0bcc09a877d1736033c1c787e126ee259c01f89090e8a19cc2b085cf0e46142c310864724fe10dc1d8897511fa18344064045800200244bb83d30776386c24b400980020f4c1dd894d0612))) (q (ReplayFast.packedGroup 6 0x239455c88ed1716239c563889f03b215b46c0822f129a1f540a04177800607f429c853b045a33440bb8995133e266c4ce86850e122ad447388ed11ca1ee44578ab925064b5c127887f16e229b419381f11cfa21020bbc22d03fa14ec29c800304620f4c0bb89710e1a23c43d088e5157223b445788e7040625cc104894c84071c3447887a111ce565c9aa820313c905de1e989b1135a26bc818817712a64824191870b11ce2af444f87b9072e1ae4017824914d908c61169357157a25d417a89710e1207ac47387b914d908b64b4897103fa14ec29c822d046202f44ba83d30e1a239455c8745072e1edc1e9870d11ce2c74563889f129a08740e2cbef038908c60ec822f25dd08b611681fd0a7614e43a08975000607644b58673188e1e9411882ff05fa0b0417780130bda1d8c384842f11da107442b42318d1a2854623800312d61c3447887a111ce2b1c44f856d17de08c470687ab22120f3420e848a846318bc7d1859c845f2d5c0698b16845b003c10d421daa1e455a104c56b156a2c74563889f082a1d14266887f1cfa08748ab8d9d154d080e348868f0a761d0420a87d3041239820fec00f12dd07660078280838f22dca6f405b91ca2ae447688d111ce1ee402d41b9853e0d0c0dc8bde82ef40c41e98176838b1ae43d541af936215b44d6400f83fa003a0bbcaa529bd0556082817682930f4485783cc828b12ec3a2887d02ed04660a4819e81ef13a411c40859c862172031c417142d016e20a80f6801f003c18440578ad6071a007c97d001e25a201dcb77097610cc71c8c5914de00ea007c00f00b6015c042876a80b7015c4bb800f02321dac031870911da23944578ab909ce0e5c1cc854712e2016c3a189730f2a15ac3c6411980ae1dac00789770ce619ec0a2897280c70e5c1cc80030e12018c05e88e511da23444738ac7000625c44b6927f083a415c9db87b70d62102205ec00312d5018e38488e516ee239c44f86810e8205d43db896b12e225b493f841d18b24edc75d86b10231015e007800300ae018c5c78c7b010a259a031c64f0b0219cc30f92f31df208b40aa8467299d015e02b8abc80b7161c05e86ad0d56297a02bc977001e000c4b5805b12e21c244728ab900c6119c230805705de09440008e972002531a02bc8e515723eec47887a111da2e2c473889f09ce1a0433d83d1035e21344258056835f1b24363916903b22f5202bc7a511ca2ae447887a111da2e2c4738ac7113e015c0a8cfbb07a1015e20e86c90d8e09e422c8bd5174a004c02b8e8880c71a0c27385471ead016e001800f12ee25ac001860500b625c438488e51572239c40f889f12da018c4b3405b92e21c244728ab90cf619cc02d84f7137e05162c380bc80b71c2447887a111ca2ae44738ac7113e1a0c340854702ea016c176800124fe0dbc1558c6905c9016e20e88630f6e1c947ab84bb1ed22b5c62c805b0d6214c44a680531c9e11ac4dd41199d122f5205ec8771f2502ce230951a810b193c118400f801e25d2031c41d161a135425d84f7276e00bc3db86b1100a393c5ea81450dfa0cca007c97d0612003c5878976801f0c240018085001e02f44ed400f800602144d880b3133e151c392800f00c62572042c003017a0212089c0d3236502f6a6a873b235e0dcc19b833925e6036422d845d07b200dc51c8585079e0c5435b408592fa000c19180b3001e3b0448989ad12a615b41e9870b183e239c47688e502e605ac3dc88d1157203da007c2ab06de003c0018b5708fa1e643358271047636bc171850b010902ce00789fb000626cc4f789a109ce151c39280d301b202cc4af83d30e1a23b447288af157202f4579873b235e0cdc22d83d9006e279ca60944f048215cc3c692d0817b26cc38688e7163a2b1c44f89ef13ba10742b686b9082a2fbc5e781412a1e3e32059cb570f32188420289dc801f0c244be897512da000c38488e5157225dc00794d50e7646bc23580b312d623b446886a7129a25a46158f8f020a19dc08940b38f32003e191854700061c94184800f06120f4c05980bd023105065108c27057e316205ec70911ce227c0d783d3017a15b44cf89ef1362018e031805a82330c2438488e7113e06bc1e980b311ca2ae447688d11336276c4de89dd135a34fc6ec84f7055e044e26a80630c5228d205ec70911ca2ae447688d111ce1ee458e889f017a121c22f8c27083a089c917838d097611dc0a88f8c817b16740b9816b017a03dc5ea89b081ef30ac7c786770912041408940bd94e626ca05dc97712ea3cb44b540b381022b22007c9710eb6000c384897106de1cec31088e7113e0aac2ce816505c63ea40078085878a0dbc39d8003010a02dc2af84811e81021681f87a71471003e05e831a80070c240368085050625fc0598999134e003c4a883d30e1a239455c8f6f11da22bc47387b9163a000c0d9829f0176071432c85f304061cec4ce83410cae438c16487bb02ca1fc468e85b9133e15a43428216810b0a0c07b80bb038a1964137800f01660f4c2c9873b068233c4117870b11ce23b44788085163a207c45787a113264b645d689ed17be0e4c0d985f302ca347407889f5004e1154224821506621eec0a08f98810b003c059826f01ee0a0c05d81c50cb21cec1a0822f010a03c47b1408587a61c3447388ed11ca23c458e881f115e) (q (ReplayFast.packedGroup 6 0x25dc05980e102ba06cc02d800100b2003c00183bb0e1a23b447288d11572027405c8d7b00d6530205cc57f0bd23e2c97986b70f7e45c41ec409d816605040074059801e016405980230282000455280ee80bf109c74d402392ee003c05980231b1a02e438688e711da239456388d1115e2ae404e811312de05046bd896b1eca14ec0f880fb26b6259ca608f3112663bb43db891712e625d477586071cfa017c0c4414181a62bcc1c240fb966a03ea089c003013a0de43e1800e81c333d400780e112cd03ee18c84f88173003c228809d8046003c059896f01c2259c88c894c80b7003c02cc0fb0005008e00780b30006016c1bc81b903d6062c90e900100b24d6c04e903f0046546c4b78621001102761c081aa80b307ac800800306f2487402c8b59207d016e04e805b00021c344728ab903f90276059805b0002003c38688e51572087402c85e910f101663278003032a016202dc05b02ba02e404e80010e1a239455c88ed11a206cc00183bb00d635e2070c00306d2044a05dc319040502e60008f28813b02740598a2f0251027600785e900b6027400181950b6a3a6a04ec57f0b722eac331842704d9016e00780b9129a02ec0b2800100b602749bb405b8e1a239c58e800f00b60b2205dc00f01764bcc77c40bb80b2000a05cc5e91a3a05941ec829d129a206c02dc3410f85003e4bb89710172003c38488e7113e02ea007c0b9001e016c5c780ee8173003c05c805b012e057407081410e12239c47688e5113e2b1c5c58ab91eca259c4b58f311ede10742568a150f6e11643d280130ba206f47068e6a8283000c1bc926900b20504800830f1dce012c79e40e182ba003c05c805b012e1c2c47388ed11ca23bc44f8ac717162ae4449822d1eca259c4b58f311ede10742568a150f6e11643d280130ba238346a184d70aae0384358415d816625ba0a0c1f5000502e602d800f00021c2c47388e5163a2ae405c80ef12d625344ba89671c6a0712077c1fd0a0e3f7205cc0b300b6000438588e711ca2ae458e896f0172259c4a6896b1c6a3cc47b78f65082a39841a48173198902e6059805b001e25bc99880030166025c000870b11ca2ae407781b30622118456980b880b725dc02d897080d712b404d405b80d6003c001805b02ba0c1c1558a53286e20440b2805316ba05044d8415d9b2a239c44f815c80b7003c001831100b60aac5299437102205944b580530283309c37d8c5880b701ac191800f0166000438588e5157225bc0a0896b12ea016c4a6414180060c440d98369012e02cc05c80ee80d702cc0698a1d0709003e4b88977001e01ac6c6803b831e1c2a007c97712e202cc03581ad2662363438588e51572259c4b78f311ede3d9450a822f12d6003c10d803b12d9003e6c6870b11ca2ae47b28f6f1e62285448b893311da22bc46888e7158e227c00789730cf615ac55f8b3b0282388c0da8e7d00be36d2117c0b300d606b4998822d80060de4170400f861e003a0d6c977035a02740358d8d000625c44ba870b11ce2e3c3dc8f8f0cee0e3c17d8a7c841324f44a186770c4600220d6c97700d63654473889f013a25c40aec9752882253202dc8e7113e188c35c805a80d706b438488e7113e0574059870911ca2ae4104822d12ee4d3433d806b24b64cca116c209016606b418c806b0405087e4c38bd5130101ae0358002843b4d349998741224908260d6870911ce2b1c44f82090c42000c56e873a841325ac4b8894d122e01845d24203a0b64d720fec0b303e3086c6bd409d813a000a0d6c1f1035a02cc19a8ec683e3000c0f881f580d601620f8c9770e1206cc05980030776239c47688e50f72234455c8d7b12e225bc077809b0ece37720f5c00306f243720ecc24f065506e611a8002831f239c3dc876712e9057605d8970817b210c28184308167000c3ba8fe10e6a2ea439b823d1995000e0368002801f161c02587048007000c0ec80bd01660574a68800f12ce33d42f9887882ef1a5c0fa40b3861225f405e8605001e02cc0c781770ed625a41e9896f0e1a239455c88e7103e2c7480f8905161a25cc3488a1512ce20040dc894c82ef25a405e81d9031e000c00780b307a61c344728ab911ce2c74563896f120a25ac0f58973072e253487187bb142a25c410e856b082a39f4730884102e605dc14241eb8c921d1433994fe831f003c05983d30e1a23c43d088e51572239c40f81d9017a192430286c30b821a5c2c3861f03d605743b5896926ee407c0c78905070e091c4b383711299063e4c28adb12ad057605e954703b102ce0ec80bd0c9202ca0a0c169184d02f6184897512fa25a4007818f12de07c41e9870d11ca2ae4a02853b0a7223b445788e7163a2b1c0a080bd03b219644a68973043a1a14266901f02ba24cc6088eeb1cc2378c151821e83e31c244728ab9031e05040ec865912e61a145ab901e831f02f40ec81410cb2003c74885e51632059420681fd03e20f4c38688e711ca2ae45bb8203031e3332101c969163a2b1c1e9890504361d0c522896d129a1a2c7438afb0886331a0f8c1d90cb2179409e81f1001e0b0438688e51572086c5ab8d8083e3012c1ec414182820c220e2c89f038a1ae4563856d082a381c42082a31da6134c15f923c828305044be4177882e29520a0c96912e205dc0fe80bd0e1225d447788931fee) (ReplayFast.packedGroup 6 0x469c37786f109661822024d0cd0e16239c4768af711ca2ae4024803f0166551c4c140b38d86019e2a380518ad6004a024c3bb0d862bac562803f113e131c4a08989137e05c47bc81bf01b2469c7e68d55032a28cc3d7862110121f24142823308ce09fc43780391b12019a01dc6ff054e21f474c8a1507fe1e3a014c09d0012151c06f84c70052362c668870b1ea6239c2ac8942805300244b2895d22ce1c2ca7288e6801301b44be8029129a027402481b300a2002401d89cb0e16239c47688e515d600fc4688ab91e16353c4c38f65095a42740ae8c53143230142938d3680772534014809d009201440d9920b0c6a011c4b7400980061b0c94a803b139634fc004405192e201442a3804903660274014894d01be131c905863518be1c2c47388ed11ca227c57588d115723c2c39580ef06be234c6f084731b461b4c2d186830d0209ec0b2880708ce11943db8f4d01f200e42d3843680a3151c04e80290d86253406f84c700a234fc00186c3252a1c2c6298e3f11ce11bc5758f0b11a64ab2028c70b11ce15644ba4049813a00a4361894d03821c2c47388ed11ca23bc57588d11572224c78580490166037449f89cb130e353c7b284ad1b720574394852700a10576310863b146a03e4a1940dd80922534014809d0e16239c5758f0b113e037c263920b0c6a317c0d5872b11a60d7c5198047001203740ba853b03a902ce0018049129a00a404e870b11ce2bac47688d1113e1b0c94a8b3f10f6149c6fc870b11ca2ae47b288e715d6353c78588ef112623b457b820902e206fc028ca35095a14eca7c4049813a037c014894d098e151c02884670006151c38588e715d63c2c36181c10092261c06c8a412866188450c8c530e56266c469846b0165012600185470e16239c5758f0b113e1b0c0e0863518be012439588d308d63de449a81e1148202ce338846528da4efa028c0030e16239c5758f0b113e1b0c06f84c7252a4ab443d835f11a637842398e3f28f634fa014c08312e225dc001815d005225342f6809d00a20cec0b980b30b0e10e414340b39b1602ca0b9c94d00b71dac38688e7162600fc02d411fa7da3602028c5ed01be253408f80d914f205cc2c38051018905ce2a380df098e362c38688f911ce0d5c0c4411f81be253495a9377023d0146281805080e7000c4d2899126da0a7c1a1888d18f63a14039837111d60f341238491100e09f400c801d1f4a2cbc103415d800600a44a6815d13c227744cd92a1000627846c58621127e05cc12e898682bb000c014894d036a27e489a89451342431c31081e11b1502a605486e880931c2c62988e7113e2bac50c8ac50e5624dc7bc88d2805325c4014894d013a25dc0ae85ed052a01240c7870d11ce2bac6a78bf1158a00fc3dc889f086e1eac0de87ff12ea15b4837860f02d6185434681f2831f037c263870b11ce2bac2ac8f27037a273a0aec977013a037c0ae85ed0a8e131c3858c5311ce2bac562872b0ab2234c239831302ca078c0d38437050e25d2014c97100060eec4a685c1031e06d44fc894513a21c2c0b888e711da2394477889f15d62bdc55c889329ce2b140d58d4f037e1eac3d988c5101600a40d68f24836b063c67a894d013a037c38688e715d606d43dc8b1d113e23e41af835d03561ecc40281b90626308420686fd221d06e60b8816b225206e40ded22702e506e6a3d89430b2e18540f9868d14ed06d63108d8b02e6259a0d6c0111ce506ae5f88f791279065638688e715d61cac39480eb158a23945bb8ab9163a227c46987ab0f5e14d42198285032a167449282cc832b22d459c825302d61e8c43e8eae831f25340c7800301be151c4a684c713f244d44a2870b02e2239c44f8aeb163a15645628f7913de07843108729027304e476c418f81be131c38588e715d6027401f818f0e521c2c4738aeb158a00fc44f854711f203bc469856908d6106c7bc947b126a1a5c0c9944a831f037c3108d8b0d2e0354762893509c64ddc12241898ab2267a028c5ed0c361a5c590840303a2475404884fc809318846c580490d2e192c6dd805082bb17b43108d8b0d2e459209cc0e901d60b42077c0eb0b3a39a409c40df861225ac0008971129a1c344738ac715d62c7404e8ac501be057407740df8e1a239c37e86ff01bd057637d857102b905ce34b80d482bb15bc3058a2d03860b320a0cc1118023f3c1278e9881bf227c5638aeb082a2104562908d05463b4ca2384d280bb037c6ab953a80271c2447688af11ca2ae485f87e511ce2bac5628b8b0876017426084c3167a1bfc08985190f6e12bc6f980fb0f4a0be400941138a7e2e440808c3081f70d7c6d58bda80bb1c2447688af11ca2ae485f87e511ce2bac5628b77163a2884543887d05463a6428c84f3000e331c0b882f700b903be38788e7082a1c244738aeb158a227c3cf841f0f56381c51082a31da61dc452a40e18e1a23945bb8ab910fa015205cc96d0b4a0abca968968816723e41ab896880b30d9c02c409d800625ea02dc8a312fd003e29c868b1635000e0018661001d0166a3683f2801f0c24036800e8047109c3df400f92fa003c01180590166016c04e870911da23944688ab912ee35ec001837912de14d44b680b926b62fd460340b980060c1c1bc83d90096252439d409d8046000c02c8379001e062c3a591b280b3)))) (q (q (ReplayFast.packedGroup 6 0x353c00f84752162133c26b86fb00c20b1c7f18e6c80530c244be896f0d86004c01e8029015e164c002809d00cb1c34477889311ca2ae44738aeb158e004c2c986c30a4643ac12f872d1cae08a40aa895b12a2423c26685490f6e007c3e284752162133c26b812100c905564738aeb0a46239455c88ef1126395c12f87b906463e744ce9547292e4b5c2b9868502a9001638688f10f42239455c88e7163a2bac4a980df135e265400292331a9e438c1ab819b099a241429387b7003e1f145608227024243fa057c0af03661c344738aeb00b607c4664807283e3037c01f8980805300a401e896b12de1c3404e832303d70eecaa388e70a46239455c88ef1126395c12f87b912e625d42b986851f9e05565b8824b0c2d00a601480ae81af02644aa40af92ae035c2b2898480530eec01e80af0052254c07b895b129e2574386852321d6239c4728b1308e2055c3188aeb157214e47888db51f9d00a61dd81b302aa159406e81490ae61c3447388ed11ca1ee44578ab91ede195c0144155831e01444c4898b0e1a097c47688e5032e22bc55c853902a902be01e80130be63e1a01ec30912fa25bc01e8cf503d6259c009870b022a07c404e88e5157250144ba897311ce2bac05788e5157223b445785730d0a3f3c2e2894d2506353c545824f154d07c6107822a83d725f401e8cf50e160eec4b3954711da23944578ab912e604ae4ba80c1126500f601e894c80b725444ab80f7129e4ad40e693d2807b02744be8013007a016c2f994bf025500f601e894c83c7055c0b08a32807b027400981d5007a109ca5f81e2807b07ac009897d1d360c442f98a510e1a23940ea8b03071e494401e84a12a3e138a0f5c01303aa17cc3da80d30cd2129c98541e38be613420eac70d0397138447341559f9e34940aa8c008027004c1844003800612120e2c00322a9070e0018296800b000c00241bf800652da0dec00306d906e60018c02836b000c12b41ad800621120d5c0030c21067e0019420833b000c5a34195800632820c7c003280106260018d7e82e7000c9b6417180064a6a0b5c0031d3d059e001866c82bb000c1ba4149800627ca09cc00306890456001833a81f3000c4d240f78006258a06fc003136d037600189ea81af000c4ea407d80062802033c003138d0176001866e80a3000c4c8401995d62f2450c847711ca2ae47e984f7099a285443188650c86006429740498efa0142009c97100da00240098041800641d2009c09d00ba25344be870b11ce00fc2b5889f15d601c4477889311ca2ae447688af163a004c06f84c71eee42fc4b78d4f010e1ebc3d987930f5614ec7dd87c90fe220143a38d2503ee040402484e700ce01044b384c52a8e067c6c58ced1caa4482020c6ff10de010425f406780261c2c00488e7113e15ac57580711eee239455c88ed115e42fc4b78d4f010e14ec3d787f110820a1403381b3023210d46764067a6ee551c6c58f5303950126618896c808305c40b38aab0ab60fec3c54029800627ac3f287bb0fe227cc9608216802701b400185470012037c263802903660124009906300ce01f44fd802f008204da03ec56b0e16239c5758ac5113e18d462f807d0e5501060018067098e151c38588e70ab200fc8aa844d008227ba033c003098e151c38588e7113e156401f915515d62b144728ab911da23440d989e713da2794905863518be04dc39580eb01de37846d186d30ce609ec403846708ca3d34a368d090071004e024802901be004c02e897d0e16239c36181b30a8e131c0178951007e15644bf9547133d00be38588e5157223b445790bf11ce3ddc2b5889f15d601c447887a1005e3eec1cc909b0f220522017c56b0fca42fc043802f06b6202ca328bda80bb00244b940138092017400989650e1e239c01f95471325004e033805d0efa1b0c02485470012037c38588e700a2253401f95470ad6004c4c140718c821cac112859c80cf0174024800912b61c2c473803f2a8e262202ec0491b160024668854701be131c02e8c530e16239c44f8aeb151e39a4126872a80bb012400480df098e256c4f2870b11ce151c2ac40518a06173c1014049800600244b1802901be43340018547036627ac2b5870b11ca2ae450088ed115e42fc02488e7138e01444fc88b116862afc58d810501ed014600189c70c0a27ac2b5870b11ca2ae447688af0fca42fc4738b1d113e06cc36186af02261e5c3dd88c30fe2412c08c816b2182167c23a91a10c89012600189eb14021c2c4728ab911da22bc3f288e7258227cc1c58b1b0e8a04143ca87e50f761fc43dc819d01ad00a64a68029013a00242a380df098e1c2c473889f15d62c745628049129605c47bc8051134e04e45e440518e16239c44f89ed129605c458589fb1886188401f899301b20c3405940498006037c26380090a8e0274014894d0e16239c44f8aeb163a0124028844d128a05c4555840d00ba505c308405d889a019a028cac513ce250462f81711ef204e2024c0090e16239c5758ac511e21e844728ab911da22bc01f80df009225cc0288071126a24dc02e835711d6021a038c503163a227c0b88ac312d101462b587e5217e1b0c5758ac50a8e01c40b880dd0a2235540438051132e045448f407195d62b1449d893709ee2f2428c87b700e2113a06ec89f02e215f455540b38efa) (q (ReplayFast.packedGroup 6 0x2e44050810102e901ce00280bd1d51014e04e806d00022534386807300a625f447388ed11ca23bc57588d11572224c00c896f1eca3c2c48b8933095a36e403b853b022d01ce029897d0e16025c1dd88e711da239457588d1157200644b78933095a03d40738db9020a01da029c001129a25f4039870d00ca0024029801880ef3c2c6a7806b9eca28547898a3280a7239c5758f0b11de224c4728ab911da234401f896f12ce245c6a78f65095a06cc1dd909d022e14ec0358a151f1e28cc029897480e725f438583bb11da23944688ab90032025c0d9896f095a03d404d80e680cb019404e40678e1223940898ab90cae0472032c00100c9011631e80450d9901964b9803d00da00644be8c65157e0e3c5fd8974805b00b402dcf0b075a4234519402d820a20b4441802d073d016629f839d0e8d014e23585270e5218840c8944a806325ac04c896c803325dc002c0010009004e5758f111ede021a002c06d000900365758ab90f42016483c40058612004c006800500320364018801514f2014c2f2857f00b600dc18e805f01823aca02fc1a71b89016e2f2857f0966016c27680d30162009a018c0310bca016e2bf80d30995014e06c877d0bca29e4029813300b5014e3be85e514f2014c02dc6690dde1bc425a884880a71df41b383f907c100c6276851101b6137c713833d00ee060a006c30912fa253402d8323001a0014009803100a6017c03280dd13ca26744d789bf06ae169438688f911ce2394589863315d60abca7a88a280cb019407c80df00ce0524386857311da239450788af15720a8415184f7028101962a385930d8601cc03e870b06ae239c47688e511e22bac58e88af15721e848468a191792133447584771112270400f8065055e2b0404b8cd880fb265c4cf84bb0b4a1c342b9868516f6239c47688e5141e2bac4578ab916ee0a84151908d151605143d58c970b9901ce2a38995135226c4386835711ce23b44728aeb163a22bc55c8a1917922a2c27b84771db203a416582a10546050202fc973013a0014029803100b60c8c006896b0e1a139c2a3805e80cb249c00f82270565017e4738aeb211a23c43d088e5157223b445787b9280a25a41ab8a19099a23ac7ab879512ea1d0424685731516200c13b861680a7004c029805a806325cc009800500b6551c018832307761c344728ab911da22bc095405b80320c2202cd0711f9e007a028cb1b0e8a195c79b4019929a075404e400d861200340028013098e151c00c89ed00fa25944d3835717b61c2c47388ed11ca23c4575803f115e2ddc3d08a19132611dc0288053139227d422a84490c663b6407d909b0dfe0ae41d04019800a004c00c9251067a017c51c405381b21604323946880a3140c754802900b2016c076905b145202a427d40298a06080a00cc00d000a004c26385470b261b0c029870b11ce23944788aeb103e2ae43d0801901ee25444a792b527a61cac1ca8b1108ee426c10383ca803323c43d088e5157223b45c588e7163a014401486050031014606e80f900ce01440b98073037e195c27b83711fa62f7c0dd84ae8033239c01f897f131200644c14053801a00147548053129a027495a93771531016e33480f30dc90166281833d04050036184809d000a0124009800d00b6253438588e7007e264c02c802880b71df406c805b006e0a34a369251067a0c7c1f787e108ba28e202dc4b304d219a422d834a80b31df42a386c32a8e173c38688e711da239401f8af717162ae44c48983126a24647e9843b0226004446386911dbe1d12006c0050092004c006870d11ce00c402c8993007e259202cc029129900c614a80cf0efa1f84130866902660fe402c402991ce23b401f88af1312260c46c8b6f131500362f980cf0b0200340668410801b191c0594005861225bc04e897d0026001401480c1001a25344ba819b12d100a6006803100b600a403e405b800a0034018809d0e1a239c00985e50afe016c032808312a625441de895481071c344738aeb162623944b58523078e02e2032cb892036297a02dcaeb27a6016c29181f08063020c04e8013000a13b42bf8411001a00c4069870d11ca2ae44738aeb00b600fc08f4031802613b42bf84110bca00c2006c96f001a0272018cb8920360432006c013000a019409080d5001a17942bf870d11ce2bac01880af137206b44b289f50f7a21c439687290c620af4114833f108102be38683bb015e035c4a940af87761c340aa941f04be02ba0aac9b101322702057c1cf032d00c65c4843d056200c405740d58d2e191c06a400d80ca004c0028121057652fc006412180ca1c340e5914881830ebc44a8e2480cb0014032897d00261c341dd85e50afe00f44b590eb01321884145896d015f2e2452f4065802600142bf84ed0822034c01ec70d03962532002c309007a02bc002807d13ae00a60d6896517ba269a002c96f0d86004c2c9803d005202bc0028cf5013a01944b34005800a26aa057c029007a1b0c1dd80af13da26e403e89d7035a25944a592d90e1a1e7c47388ed18a62f6c5638af7115e08a454b954713ea05847508f43100628cc7038e0910120862057c96f013a00f40148cf512d61c341dd80130b261b0c0f5870d11ce2bac291872d21d608a44728ab911de224c72b825f158e23b44578af719ea24d4635894f0182) (ReplayFast.packedGroup 6 0x27341a381cd200a44c200dc09d003625f200fc001026a0c1c28580c68037006c00f800700724d6ca1f870a803f001c00d89670e16239c4728aeb1572007c4b6808512d630ec15780390976169402c89750042055c3468054810b00043be80630cd20214005846d030a161480084291b0e2a345448293047e07e404484b3229600da044c77d0ab9021603180510cd201f603e8083800210a421385b327f101f600084e312621174964406380020ddc011c07b09c60ab40114051800219a42f184a10e061614277937d09c616b4546403999360002010c7451b6a055c4ba401f8002006c38588e51572001c9a689730d0a326c4ba401d869e1eac00f82f10a85006e000801d0e16239455c88ed115e23444738aeb12ce001c00d933312e625dc4b586570cf6319455f8f0d075a17ec61d8975146636d443a87e509121b442ba85770c4209ac3c5846708c200e454482ad0302280a00dc0010e1623944b384e70042151c00e8ab911da22bc0038973003601444ba846100c62a2403e83a880a31a14224805080c70004230802725e21512010c01d0e16001c031896b004202ea03ec0011b5e0ab2010c0010272239c5758307247201f4010837700ea04bc90e825880fb118403986212afd018e4b9801d0176000400e800712ce0c1c031864708c201cc0108a7f0785018e38588e51572195c4738aeb12de3c44031407380022a24013818d03ce0002031cf6f21c628540f18974803b00640148973000e0064263870b12ce0eec2c9806300d2245c00e816312dd007600e89d080d323b4468923700cb0004182818b05ce01ec75380a680c7000400c84c70776164c36180b5122e25bc00ec0050e16239455c865711de1f644768b8b15ee239c5758f111ede438c50a87b70f8e1fac42388071266004477d80690332018c00e834f1aa2153c5ed4063800a05e479240538cf6011201dcabf0e162a6c47388e511e2004c5758ab90f4241e47e7907108ee007a009c3952135001e003809c801b210455c8b7714de15ac4579529054e21f432b80630075001e4b8897d12e6001c006856b0e16239c47688e5113e2bac4578ab900e21f944b3896d00b2146461d896a800f25cc000805323d200342b5870b11ce23b447288ef113e2bac40f88af15721f6403890bf0fca259c4b680590a321eec1a887f10e5a03a4072891708760c042e480070232051c198400d80ca0274009876b00e627644f1899b001a261a039c97d013a004c4b3876b00ca25ac03e8968802725c44be897300260194226896712d625dc2a3870b11ce3ddc03988e511da2e2c226801b002a245c03b856b083a309c49981691f920214567407780021df414a810b0cce01da00dc77d02b1004e1dd897112fa25cc38688e5157223b445788e715d6227c032856b00e2004c00d400d935a2afc3858a9b11ce2394478909b0a56003203ec3470e162a6c47388e511e2426c2958aeb15721e8442f8e8518f623ac05283ca80ef18846c591a70de901ce38588e7113e15ac575807111ca314c395912106a2234c20b87ab05360a9200dc0050e16239455c88ed115e239c5758ac7038a26244c08985031e261c36190bf216e438c5ed8cbb0036097c3db4065a19a014c04e406191ce239455c88ed115e25c44b9805b95d6217c009405392ce25f402989708027004c4b740538e16239c575885f11ca2ae447688af12de004c4b94019a3ea0002002c2b700030c244a6809d00da25f4029801900b600041e980050e16239c5758a1925ce18840f0897480a7000439f876b00b60f4c3858b131be90016036830912fa00044b48019013a2534002854712e60d5c00083d30cf62e7c0f68abf00a62c6c5ed88e711da0e5c295852d15d62c7446888af0f5e28cc5538a190fda21d42e28ddf011232a202dc00112d1014e1ab800107a62e7c0f68bdb11ce23b447288f115d622bc55c87a100a618ec50c405386ae23ac26a867b00a63b6413c844e80a73b6407d86fd0542171c3f2904a800b0c2404e800512fa00041e9894d12ee1c2c47388e515d62ae4785933312de353c29d806b007b13544b44009939e18944e84001861201b404e8001001100b638888ef0fb223b457b88e715d600b4008803d01c61cb407280e9060100f64728ab90d4e004401f803d1466239455c88ed15ee05d450a87451e5e076201ec70d11de1f6429f807c801325344be803d00120064002870b11ce2bac78588e516ee2ae447688d1158e0704032805312da259c499807724fe25ac20c887d00b61e7c07081750f563cbc1a680610c42078201ec94d12fa00241dd806503660064029803d0e1a239c5758f0b11ca2ae447688d1000a25b403b896b24fe016c84680e100e6090414340778a8e131c16a935112ea314c47c86771bb2234a039c80904f601869a8820b12e900260008009129900b631e82750e5608946c4400980ca014c00480730032139c016897c807f18ec2548c5308e62aa2016c0530a8e1c344738aeb077625ac02d870d11ca2ae44738aeb211a1f740938883007e23bc3ec891700c2028403b802d02062c342a04009929a014c032870b11ce002401f808313250026002805300ca002428584f9088a13f4a7984470a6e02640e0925112cd026618885e9051205fa041c50b03fd01f676e8b9080ef1f7438588ef0fb2239455c81271636))) (q (q (ReplayFast.packedGroup 6 0xd3c7b780098f5636d42a14003813a01b4001400780120002001c007001e000c01f870b11ca2ae447688d111ce2bac010806f2a8a0134394872b0132151c075806319d6071c33b8f8f18560fac022810509123cbc053879480df000400780070c4204f401f870b11e21e84010876b015100fe010803f013501360108bcb01a100fe007800301c6001a016c11516121d62004c079055a0cf2001cbcb0006013401f8021031255143958ceb0cee535a001c04d007e008497092e30e16239c4728aeb157207743938003001207347228d0280070004003800f007e01340108621027a1c2c4738aeb03ba1c9c97192e111ca2ae416f88f10f4247a4060940f0006016429e806f0c4a00b44a1406f80fa27bc4d089450c6601bc08d404d8002003c02686211d4e01ec27184270b6a4004052404d8002001c007846101b6109c1fe403f8002001c00785e5014213b4013807b09c6109c38688e715d61efc0c282ad1c4e0d04310872a804301b4010402b800215fc2f4804c804325f406580210e16239c57580af0e521cac0758083077623b4468802b12ee00fc4ba40af8196020c9a840a789760382041c00f000e018e0008a7f07b100fe4728ab911ce1ee4053402b800a264c4c689811316241c33b80451ee5008600080210a8e032c00780070056131c03191e90e16239c57580830c42314c395803f0906039201fc001019601b400780070056020c3108c530e16239c575872b004247a42a384c709b6140c057834f007d02be4c9898d126a246401689828107000401091e9001e001c065802b0e16239c57580630a8e131c2bf85e3019e020c057846d18a61cac21480e5804e085401fc8d31266245c01f8976819f000427184df0b66109c46b40af819602bc9a8408380024b2404180e6815f00042338ed680fb18ec31889ee80430004065800f000e00ac38588e5157223b446888e715d6131c1dd806d12fa03a4629872b068203ac03e80af0b5e16c4271842100f63a9c4b78d7b0a76149c2a5853900420d3c1108c051319008600288ef0fb2239455c8020815f0004002807d0196003c003802b0e1623940748c5311ce2bac39580eb068201b44be88ef0fb22ae426383bb019e06141568bab084201ec24183b702ce25bc0578d7a819f00040678483084e16d49fc40cf800200ac27183ab087a4b2203ec001000a032c007800700561c2c47280e918a6239c575872b01d60d04036897d11de1f6455c84c70776033c072807d030a11b41568421085201ec4b78d7b004e02be29d85270a9614e410a80218f5e1eac7b987c90f6e008434680ae81d31884067935081cf117449840e5800215fc2dc84a10bc606143df40cf8002118406780db1e12020a06dc0011262138a067c0010afe16dc14c83d88197003c00380cb01b6039400080df0cd204cc3be8377019e037400b80bf0769039606d870d11ce2bac88680db000e003c071c62101bd033e06e85e50afe033a06fc5e50afe3b6a06ec0010bca15fc02640db800e003c011c00109da2a242f280a10046009a065c5e501420ebc0ad8176801f01b400740af800a249c0838942808f362c4ed89ef008e273a007c0af0196003c56a80d59b16227c575872b19d603541a3899b114e265206ac9870ada087a007c4c7019602bc6c5870b18a6239c472889f15d62ae43958ceb001e261c06a856d01af151c077400f819602bc6c5870b11ce2bac3958c5320f2003c4d340d5932625fc4c38985203e3604a8585270d1a541a05fc0010efa0c1c0d88135051a0a4c1fc83f1006e044405f839b00ea4daa065c0af01960eec38588e715d6227c00880d701aa123a06bc0811ae903560578d8b0e16239c575872b113e003c4b8841d26e1033e3be843d04da12d423e8563025a2212066c00100f241b2065cbcb098e0eec0578d8b10f61cac38588e7113e00444be800f815e362c4ba8971069e1c2c4728ab911ce227c075856d01de39a47b7800f0f56311c01040119b1621ec39580eb1316261c2b68e6900210306000850323ea3aa40e184da817b355c34b85870bda406c5c481d102be032c01b40bb883a048a00fc001060e142c09a907d003d02e6000846108ce07ba059c467019a4e143df40b18d2e1d72057c00707b60002054c1b50849029e33b8f8f064a184a052ce9d11f10286000857f17ad026e0da88f881334a144c9408982de3dca018c97d006225ba042c70d0077239c575941f10f5001e036800680531c2c57692ac8037481c0004011800a261c0388f72800f02744be89730022006c3b582b5000e164c55f803b131900464be8973002200e400340138f62049456040118e16239455c88ed115e239c3dc8aeb158e02142a380110036001c2c9802900261a142b98c011f9e537c12794f11112183a014c01b000e164c38588ed11ca22bc55c8c452716004e9b48089131500464be8001003602148f4800700521c344728ab9098e1b0c0088b690ed64d62008c01b0e1a23c43d088e715d6151c0038593002226244ce93ff1282552c83c801304e61f3a008c70d11ca2ae44768b8b0a8e004432b8099132e24dc48d8fd300b210ec4634099872a00ea008c54712fe24d448c898309ee1334008843b1fa612ba042c97d003602143b58115000e164c38588e515723f3c3a2867304562364044c03b133d02164c4899d27fe) (ReplayFast.packedGroup 6 0x25c44b389770c6a1c2447388ed11ca41fc7ae889f11a22ae41a8834f1e62378407e86d2801b06cc1dd800b001a02744be897312d61c2447388ed11ca2bac4688ab92666259c61d865712ee19ec02983ad0e8a28cc69b88750da1003600481b30016000c176897d12e60104032935b001a1c2410288ed115e4d94033896c801b00040c582e700f6140c8e880251d6a07ba004c00d0056002c0d983bb013a25bc4b8870911ce239444f8aeb1572002405c8ed112d50026005897d17e200446bd8f1110be3dbc29c8009008d0036000800b12de0274020870911ce2bac0c5800d12d648e485b8581001f18840f2400d8016027402080690e11002e000800305da002c0068a0905de003c00e81d3027a31f48008669080204c436c825a803b000c006800b001e007450482ef013a17b4031870911ce02b406a401d8006282417780158bda142c07f400f801a25f43b5800b022a0b3c0008003141217b417782ed001e074c63e8701200210040398500801f003c3398abc801f00042f6815f03a24004a9c800f02e24afa007c5ed001e1bdc3778291017a0172007c1a9096d00360068003001e363402d800f00063634005800d0776005438480310139005601180cc801f0004006800b00060bb42f68295001e1df400e801502161bdc37c8a7900a2076c096831b09d500760248000801f002c06e800305da01bc14a85ed001a0274007896f002a0cd40f4801d12d6148c5ca887b0e521884058401d80020254000839105ba137a007c00d0016037404e829500060bb4007837f003a362c02580350ce629e455e838f0b520d045ca842c806b00d423e8038809701dc4f140398eba002a01ac00100160374006800305da003c1bf801d00de17b401a816b081e54e42c480c4806b000454482950de612dc01a931d04261f040979535004d007600082950bda02c46ab8075025e075c06184030ba9003e000800d0016000c176806f052a17b40ed800f0de629e400e8001274a108c1d5401d80022a2408785a8801f000403c800f081e12dc097931d03ad003e000847f07550036000800305da00346c68017001e1df409a850b0071003e0008003001a3634005800f0bca028400c804b0786196c06f400f8002000c006896f013a363400582ed0276025c4be89670776007438488e711ca00fc5758ab90a723d3c007401d8002000c8fa8d8c801b000400585ed052a003400e877d002a042c37b866714f10076001800d00160bb403782950bda0054909805f03d2007418c8833006e04a430d8090803b0004030801d05b2013c08881090f81007600081db052a17b41c8801d006e117404840618002018400081db052a17b41c8807d0bb2140203ec001003a057c37992c9257a138a00ec6a109621bca006c00b00060bb400e800c80ef27d40409320801b00042f6800305da01bc039800d00c301848004073811e0234a798a7911e9003600182ed001a01be00081a51101003600082950bda003400182ed00de29e401b815f230a100c0d395390ba60b940c383d704223d82037d3a500c31114280400d8bda1a840d4400b8002000c176800b14120bbc4be806100de01cc00685f303160684541826501e20baa006c70912ce25cc4b6897124fe25ac47388ed11ca15ac0064073800247a4177406f858a25f2030c00100060bbc50482ed00c2142c03785f3031606847178a8302621b92037c00300c20bbc04e850b12d21c244b388e711ca2bac55c9079029e31ec310867308ca02cc89184fc80c747a40004061813a01340da819f21790136001801905dd008616989a68017027402680210016000c6c6805b802e01160008093008a02fa028c00115123ec40bd931d04ce4532026c001001602d40268051000625f414a80210efa0bb400a87090216239c476889f15d622bc395834102f6027c096931d07722cb413381df046e0594668859d24e1014600a8076809b0004010800b00060bb4024c09300fe011654484b507350086000800b0efa000c17680211b1a142c09a80170073031c04780c9051a00e41fb40438dd603ba01cc4eb1511008600080b50016000c176801d0092005403b897d0002002c00a810b016a0a543be800305da1c2447388e515d62ae439583410ac6027c096838f263a0ee43a28b2d04ce077c11b816519a240c46139594803b00041d9807e80171b0c00580610042164c0018d8d0e12239c575896f11de224c4be80970776259c4728ab91ede3c444b9865721c639b410682ed008600e400e4043800201e400080cf04020ddc0284021809a259a00ec8e711ca2ae45758f111ede008429a8539278a0072010c8e51572010c3a185232061002e4be896f00c2000c6c6870911ce2bac00c89671e22002c2c988e51572025c1dd86c31ede00fc29c80211d861ca400e863112e90076394801d0e59008600080031b1a0bb4323846100e62a247f381850089002e38488e5157223b445788e712ce002c4e689cb00b6275a005c0610006363438488e705da2bac00c88e51572025c4b383bb12fa00fc29c800f004219cc005402192e200843a2400b80021194022800b089613e42808461011e02ac544938505d618840b290b704c501860008967016a0136384806112f90116233905b05ad00fe4728ab9033e010a010c5390855003e6c58f1110f61cac0d694350a4e)) (q (ReplayFast.packedGroup 6 0x644368a0900da006c31e897d004b00544738ac711ca2ae4575801700264ccc4b5896d29e214fc25d803d00a9008e00c8075001e004c18a801b0c4a25d402885668037004c4bb401980ea188400f805b0046019c0f240158006004c00780150036005c01c8a090e16239c575872b0682142c016806d003205742b0847d01a6014c01380b7004a00c201cc01b000600540168009801201a200dc003002e004c00780150c420066036815d0a1600b406c85610aba034c23c8493006a014c0138037016e00940fd8047047d0056007850b000607fc03a400f801e005c001802d003600e400a872911fa2c4c436801f00bd0056007801b002e01b44be80150c42013c00c401b80362f0401cc015283d006e0098003001e18840f08a48802b00cc0078003019a15fc2718015085216d401c40158066138c032842700b228e2007c015002e01b44be801900da003c001801f0046019c022400f8026005c4be8015001e06740ca81ab077a04da00ac00f002e004c001801b14121c34472806d12fa4c1400a897712e6065437681aa803700cc0098003005a016c00d803b1492118401a4019941201aa007c00f002e2824036897d003201ae38588e51572239c5758017002625a44b7897712d6067c12f908509aa423c035400f803201d4001802d003e01a4011834100ce003c7ae4075802601ce03680408003088c000406fa1920002034c6790001019e0d0800080cb04fc000406182da000202fc1d3000101760be800080b7282c0004059855a0002029c8bf000101461818000809f04f4000404d87220002025c36b000101262078000800b00149dc404798ba0002022d0970001010e0028f72807f05ec000403ba57e000201cd315000100d681d8000806701e4000403185d20002016c2ab000100ae1b18000804b0634000402383160002010c3050001007e1858000802701b4009401b8002000c1558009036d004e04e801312f9005600082ab0b02054c5ec82a88027000400182ab002a006c00b80130afe17945eb94bf163200b403192f28027000400182ab002a006c00b8097003e00842a380630e12239455c8969029a25d40098fcf12e5004e38488e711da22bc57588e50732008c5d782fd0025008e55c89bf135e279425d8b070a9218cca84401387320e5c38488e711e21e8447688af15d62394011908f002656644e08b1b08921e52011c9a92b2649ec5b640218002007c00a80030e1223946449304803f000400182ab002a006c00b8a090e16239455c801f00421d1433993590b02064c7c940218a8e282438588e5157223b445784e7000625ccaa38975280a25a422481050935007e000801700060aac00a801b14121c2c47887a111ca2ae44738aeb022a006400f8b0d0e8a19cc115903125ae0724a28890504e615244ba401f94121c2c477889311ca2ae44738aeb12d625a41cb8399211e25bc0cf90eb1cae2f6c3db8229078208343d5401b80020c2c0c581a10035004e1578013014d007600b8968802b02744be802b002a007400b8a090e16239c5758003004625c400b8a090e16239c44f80032a8e362c2a38aeb0e56008400f8e4f02ca009428584f901b213f420384470b4e5022015c0630039009600b8a090e1a239c4728aeb113e151c00195471b1623e46c5802112e2005c4b4950b157225d44b682af09ee152200fca090e1a239c5758003003e008eaa3887a803f0014504870d11ce227c4728ab911da22bc5758b1300060c8caa389711b1633444b58e691eba01c42968f7312e625d43f28498803b005400b801d14120044042401d800247d41614015813a00744be80010006551c6c591e90a8e06cc00b801f1eba1c2447388e5113e2bac55c8b7710f6005401080231336276c4de84f706b212ec7c88548804700142958f5d01d602ea010c9ad035e03ba00fc0010006551c8f48547003e142cacd401f9b163d7438488e715d621ec47688af113e33449388bd50085007600e801100761c2200ec0010616000c1558ea3068240ec2308d8b1eb9005e000801700060d8c1558679060e22fc172802505c61f2c3824017813a25c40008017000650dc4b5870911ce10fc2968005158e227c9d5841d0776000c19189770c6a3d7472780890245005e04e800100060084183943706c6005c00f801c80430274000800306c650dc183807f003b1c2400e88e6803f04d43be8ef307e20e940648044803b2bac44f83bb00060c8c008800510f610b492080eb286a15b40388bff1ee50046aa3800380da000a005c0011eba42a4610400986823d72001c00300122824004800300160bba006c02103720bfc0de400b80020034008800b25e631f2005c009013a002c4bb89710c6a028a008c001001225f400891e9059d0046004804c801b00244be800b12ee462c4b94009800600246c6800d0012002c04b896712fa02744bb801d12d61c2447388e515d62ae400f896d055e004200fc017003d007604e897d077625bc38488e711ca052c01f401180b2022a006c0090006363400182ed0012005c0068001026a4262006c09d00161c244728ab911ce2bac4be896712de3c447b789771e623c340354009801606cc0068009005600144bb896b013a25c4384863520fe239c7ae852d0a56227c05d40098002001400680090a8e06cc1dd800b0006131c019897d013a) (ReplayFast.packedGroup 5 0xc240008003294a0112000c09d0002000c4148044800301b4001801119a2362c0008007005a001424a870f11ce00246688d8b13c6276c93394dc80130c8400540058022000400383bb1b1a25c438788e7113e2bac6688d8b00060c8c6298f5d00e239a40758042800301b400081b3000e00240088d8b19a2003c3618019001a005c009870b0052314c60f835b06b2239c472852b000a227c575814305361f9a007c01119a2362c00480010366001c177929118a6239c44f8ac715d61cac4b8800f01d60a6c3058071184200c451040138372269a007c007123a26544dc89ad001e26ba004c0110082362c0008bc1000625ac010802b000e00b4291896f0efa00fc06c8255026600dc6d7845b009100060368001002600240088cd1098e001c177929118a6239c44f8aeb0e5625c406b800705de33444b88007066a0052008c0110081004e0368012802f27744ec8c6513b5004e020801100250056385888711cd004e668800109ce002426381b3000e4a4417788e718a625c4575872b01d6227c2ce80711cd200143c984c502862102000c0030056008402e80130002000c016845d0099002600486c300e5002603680088027012c030400f85fe00ba004cd8b0366001c001801113ce27748348009001a00bc4d04009805a11840264007813a01b44be8003001e005c00980091412001c629806310da239c575872b01a6006c2a388ed11a200541d680eb11e21e844728ab9003e0d645198933185e09e4340801d02e9007e19189370086085475c802708c2391200ac0eb132a24e419681a2800f004c001806d000e188400a81e125c1005600b800f00c60024504886d003625ac31e88e7158e239455c8aeb002a53c401e80a6803b53d40a8400980da002400d801f12fa005438484bb1eba239c4728ac715d62ae45bb82af1ece0eb443e80390039005600a896c803f003c031896a8013001c001802d003e017c696801a800f01b44be8013000e005c004886d003624cc50488ed11a200948428e4d1d7100664d78c651361001e00780030066144400c800709ca10a401a4019801e144401980090032005c001802d14121c2c27288e7081a2bac395834100de059418989708013008c001802d00320022011c06d0046003c0318015002606ac0ce870911ce23b444f8b8b115e00ec5a58057128d00ee00b80130e12239c57583ad00323d745638f6711ca2ddc55c84bb026e0abc43e803989aa32fa018c1430009008e001802d0032005400b801313f626844f389c30e123d7447388ed11ca0d041ac835b115e2ae403484f7010e277200cc023002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h64 h91 h100 h105 h110 h111 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u36 := (R (R (R Z4065 u27 27) u91 91) u100 100)
  have u109 := (R (R (R Z4068 u27 27) u45 45) u91 91)
  have u101 := (R (R (R (R u109 (R Z2323 u105 105) 109) u110 110) u111 111) u125 125)
  have u77 := (R (R (R (R u109 (R Z2325 u105 105) 109) u110 110) u111 111) u125 125)
  have u13 := (R u77 Z580 77)
  have u37 := (R u101 Z1852 101)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1039,Z4167,Z1039,Z1039⟩,(R u65 Z1670 65),(R Z2698 u100 100)⟩,⟨⟨(R Z472 u66 66),Z3750,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1189 u8 8),(R u70 Z1947 70),Z2814⟩,⟨⟨(R u7 Z703 7),Z3878,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1395,(R (R (R Z2222 u105 105) u111 111) u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z876,Z4079,Z876,Z876⟩,Z1526,(R u121 Z2519 121),Z3312⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3593,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1071 6),(R Z1718 u2 2),Z2753⟩,⟨⟨(R Z550 u44 44),Z3778,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 Z1225 57),(R u36 Z2016 36),Z2838⟩,⟨⟨Z758,Z4024,Z758,Z758⟩,(R Z1426 u91 91),Z2340,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4098,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R Z1560 u27 27),(R Z2566 u58 58),Z3339⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3620,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1110,(R Z1772 u3 3),Z2771⟩,⟨⟨Z575,Z3816,Z575,Z575⟩,Z1280,(R u57 Z2078 57),Z2858⟩,⟨⟨(R u1 Z798 1),Z4042,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,(R Z2404 u45 45),Z3231⟩,⟨⟨(R Z974 u52 52),Z4127,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1590,Z2594,Z3390⟩⟩,⟨⟨⟨Z437,Z3696,Z437,Z437⟩,(R u71 Z1152 71),(R u109 (R u101 Z1886 101) 109),Z2794⟩,⟨⟨(R u6 Z644 6),Z3841,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1312,(R (R Z2167 u105 105) u122 122),Z2896⟩,⟨⟨(R u65 Z835 65),Z4060,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1502,(R (R Z2484 u110 110) u111 111),Z3296⟩,⟨⟨Z999,Z4151,Z999,Z999⟩,Z1622,(R Z2645 u123 123),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3546,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,(R u65 Z1682 65),Z2704⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3757,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1194,(R u7 Z1967 7),Z2819⟩,⟨⟨(R u71 Z717 71),Z3882,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1414,Z2255,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z884,Z4084,Z884,Z884⟩,Z1531,(R u121 Z2528 121),Z3316⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3602,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1077 6),Z1736,Z2757⟩,⟨⟨Z554,Z3784,Z554,Z554⟩,(R Z1237 u27 27),(R u36 Z2023 36),Z2843⟩,⟨⟨Z768,Z4028,Z768,Z768⟩,(R Z1449 u13 13),Z2345,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z937,Z4113,Z937,Z937⟩,Z1569,Z2571,Z3353⟩⟩,⟨⟨⟨(R u77 (R u65 Z399 65) 77),Z3635,(R u77 (R u65 Z399 65) 77),(R u77 (R u65 Z399 65) 77)⟩,(R u7 Z1122 7),(R (R Z1794 u67 67) u100 100),Z2781⟩,⟨⟨Z579,Z3824,Z579,Z579⟩,(R Z1291 u58 58),Z2122,Z2869⟩,⟨⟨(R u1 Z806 1),Z4046,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,Z2437,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z978,Z4131,Z978,Z978⟩,Z1601,(R (R Z2618 u52 52) u59 59),Z3415⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3708,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1158,(R u101 (R Z1901 u69 69) 101),Z2801⟩,⟨⟨(R u6 Z651 6),Z3860,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1320 u122 122),Z2181,Z2902⟩,⟨⟨Z849,(R (R Z4064 u27 27) u91 91),Z849,Z849⟩,Z1511,Z2488,Z3300⟩,⟨⟨Z1003,Z4155,Z1003,Z1003⟩,Z1629,Z2677,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3564,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1055 u69 69),(R u36 Z1696 36),(R Z2722 u61 61)⟩,⟨⟨Z513,Z3761,Z513,Z513⟩,Z1202,(R u7 Z1978 7),Z2824⟩,⟨⟨(R u71 Z729 71),Z3886,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1418,Z2262,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z894 u66 66),Z4088,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1536,Z2537,Z3320⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3611,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1093 70),(R u36 Z1747 36),Z2761⟩,⟨⟨Z562,Z3791,Z562,Z562⟩,(R u121 Z1260 121),Z2040,Z2847⟩,⟨⟨Z778,Z4032,Z778,Z778⟩,(R (R Z1453 u13 13) u61 61),(R Z2353 u45 45),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4118,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1581 u91 91),Z2580,Z3376⟩⟩,⟨⟨⟨(R u77 (R u65 Z411 65) 77),Z3652,(R u77 (R u65 Z411 65) 77),(R u77 (R u65 Z411 65) 77)⟩,(R u7 Z1129 7),(R (R (R u36 Z1820 36) u44 44) u52 52),Z2785⟩,⟨⟨(R u109 (R u77 Z613 77) 109),Z3829,(R u109 (R u77 Z613 77) 109),(R u109 (R u77 Z613 77) 109)⟩,(R Z1295 u58 58),(R (R Z2140 u44 44) u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z814,Z4050,Z814,Z814⟩,Z1491,(R (R Z2456 u44 44) u64 64),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z983,Z4143,Z983,Z983⟩,(R Z1612 u64 64),Z2626,Z3432⟩⟩,⟨⟨⟨Z454,Z3716,Z454,Z454⟩,Z1172,(R u6 Z1921 6),Z2805⟩,⟨⟨(R u77 (R u70 Z667 70) 77),Z3864,(R u77 (R u70 Z667 70) 77),(R u77 (R u70 Z667 70) 77)⟩,Z1387,(R (R Z2193 u44 44) u59 59),Z2907⟩,⟨⟨Z860,(R (R Z4070 u27 27) u91 91),Z860,Z860⟩,Z1516,(R u57 Z2497 57),Z3304⟩,⟨⟨Z1022,Z4159,Z1022,Z1022⟩,Z1636,Z2684,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3570,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1063 6),(R u36 Z1704 36),(R u101 Z2729 101)⟩,⟨⟨Z528,Z3767,Z528,Z528⟩,(R Z1212 u72 72),(R u101 (R u71 Z1997 71) 101),Z2834⟩,⟨⟨Z749,Z4018,Z749,Z749⟩,(R Z1422 u91 91),(R Z2271 u100 100),Z3098⟩,⟨⟨Z902,Z4094,Z902,Z902⟩,Z1544,Z2560,Z3331⟩⟩,⟨⟨⟨Z368,Z3616,Z368,Z368⟩,(R u70 Z1100 70),(R u36 Z1752 36),Z2766⟩,⟨⟨Z566,Z3806,Z566,Z566⟩,Z1270,(R (R Z2060 u72 72) u100 100),Z2854⟩,⟨⟨(R Z787 u72 72),Z4037,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u77 Z1462 77),Z2390,(R (R Z3208 u110 110) u125 125)⟩,⟨⟨Z962,Z4122,Z962,Z962⟩,(R Z1586 u91 91),(R Z2589 u122 122),Z3384⟩⟩,⟨⟨⟨Z427,Z3658,Z427,Z427⟩,(R u71 Z1144 71),(R (R (R u36 Z1825 36) u44 44) u52 52),Z2790⟩,⟨⟨(R u109 (R u77 Z622 77) 109),Z3835,(R u109 (R u77 Z622 77) 109),(R u109 (R u77 Z622 77) 109)⟩,Z1300,Z2158,Z2888⟩,⟨⟨(R u65 Z828 65),Z4056,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1496,Z2479,Z3292⟩,⟨⟨Z988,Z4147,Z988,Z988⟩,Z1618,Z2639,Z3437⟩⟩,⟨⟨⟨Z463,Z3722,Z463,Z463⟩,Z1181,(R u101 (R u70 Z1935 70) 101),Z2810⟩,⟨⟨Z686,Z3874,Z686,Z686⟩,Z1391,(R (R (R Z2217 u105 105) u111 111) u123 123),Z2911⟩,⟨⟨(R Z870 u2 2),(R (R Z4074 u27 27) u91 91),(R Z870 u2 2),(R Z870 u2 2)⟩,Z1520,(R u57 Z2505 57),Z3308⟩,⟨⟨Z1031,Z4163,Z1031,Z1031⟩,(R u1 Z1644 1),(R Z2694 u100 100),Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3521,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1041,(R u101 (R u65 Z1673 65) 101),(R Z2699 u100 100)⟩,⟨⟨Z474,Z3752,Z474,Z474⟩,Z1190,(R u70 Z1950 70),Z2815⟩,⟨⟨(R u7 Z704 7),Z3879,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1400 u27 27),Z2250,(R u121 Z2943 121)⟩,⟨⟨Z878,Z4080,Z878,Z878⟩,Z1528,(R u121 Z2522 121),Z3313⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3595,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1073 6),Z1724,Z2754⟩,⟨⟨(R Z551 u44 44),Z3780,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 Z1226 57),(R u36 Z2017 36),Z2839⟩,⟨⟨(R Z760 u8 8),Z4025,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1428,Z2341,(R Z3104 u122 122)⟩,⟨⟨Z925,Z4099,Z925,Z925⟩,Z1562,(R (R Z2567 u52 52) u58 58),Z3341⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3623,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1116 7),Z1784,Z2776⟩,⟨⟨Z576,Z3817,Z576,Z576⟩,Z1281,(R u57 Z2080 57),Z2859⟩,⟨⟨(R u1 Z800 1),Z4043,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1482,(R Z2406 u45 45),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z975 u52 52),Z4128,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1593,Z2606,Z3408⟩⟩,⟨⟨⟨Z440,Z3699,Z440,Z440⟩,(R u71 Z1153 71),(R u109 (R u101 Z1889 101) 109),Z2796⟩,⟨⟨(R u6 Z647 6),Z3854,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1317 u122 122),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2897⟩,⟨⟨Z840,Z4061,Z840,Z840⟩,Z1508,(R (R Z2485 u110 110) u111 111),Z3297⟩,⟨⟨Z1000,Z4152,Z1000,Z1000⟩,Z1626,(R Z2646 u123 123),Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),(R u101 (R u65 Z1685 65) 101),Z2707⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3758,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,Z1196,(R u7 Z1968 7),Z2820⟩,⟨⟨(R u71 Z720 71),Z3883,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1415,Z2256,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z886,Z4085,Z886,Z886⟩,Z1532,(R u121 Z2529 121),Z3317⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3606,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1086 70),(R (R Z1741 u66 66) u100 100),Z2758⟩,⟨⟨Z557,Z3786,Z557,Z557⟩,(R u121 Z1249 121),Z2025,Z2844⟩,⟨⟨Z771,Z4029,Z771,Z771⟩,(R Z1450 u61 61),Z2346,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4115,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1570,Z2573,Z3372⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3642,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1124 7),(R (R Z1795 u67 67) u100 100),Z2782⟩,⟨⟨(R u77 Z607 77),Z3826,(R u77 Z607 77),(R u77 Z607 77)⟩,(R Z1292 u58 58),Z2124,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z808 1),Z4047,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1487,Z2439,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z979,Z4140,Z979,Z979⟩,(R Z1609 u64 64),(R (R Z2619 u52 52) u59 59),Z3417⟩⟩,⟨⟨⟨Z450,Z3710,Z450,Z450⟩,Z1163,Z1905,Z2802⟩,⟨⟨(R u6 Z653 6),Z3861,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1321 u122 122),Z2183,Z2903⟩,⟨⟨Z854,(R (R Z4066 u27 27) u91 91),Z854,Z854⟩,Z1512,(R u57 Z2490 57),Z3301⟩,⟨⟨Z1004,Z4156,Z1004,Z1004⟩,Z1632,Z2678,Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3566,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1056 u69 69),Z1698,(R (R Z2724 u37 37) u61 61)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3762,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1204,(R u101 (R u71 Z1988 71) 101),Z2829⟩,⟨⟨Z739,Z4015,Z739,Z739⟩,Z1419,Z2265,Z3095⟩,⟨⟨(R Z895 u66 66),Z4089,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1537,Z2541,Z3321⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3613,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1095 70),(R u36 Z1748 36),Z2762⟩,⟨⟨Z563,Z3801,Z563,Z563⟩,(R u121 Z1261 121),Z2045,Z2849⟩,⟨⟨Z781,(R (R Z4033 u27 27) u91 91),Z781,Z781⟩,(R (R Z1454 u13 13) u61 61),Z2387,Z3199⟩,⟨⟨Z951,Z4119,Z951,Z951⟩,(R Z1582 u91 91),Z2583,Z3378⟩⟩,⟨⟨⟨Z421,Z3653,Z421,Z421⟩,(R u7 Z1130 7),(R (R u36 Z1821 36) u44 44),Z2786⟩,⟨⟨(R u109 (R u77 Z616 77) 109),Z3830,(R u109 (R u77 Z616 77) 109),(R u109 (R u77 Z616 77) 109)⟩,Z1296,(R (R Z2141 u44 44) u58 58),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4052,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1492,(R (R Z2458 u44 44) u64 64),(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z984,Z4144,Z984,Z984⟩,(R Z1613 u64 64),Z2630,Z3433⟩⟩,⟨⟨⟨Z457,Z3718,Z457,Z457⟩,Z1174,(R u6 Z1923 6),Z2806⟩,⟨⟨(R u70 Z670 70),Z3866,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1388,(R (R Z2194 u44 44) u59 59),Z2908⟩,⟨⟨Z863,(R (R Z4071 u27 27) u91 91),Z863,Z863⟩,Z1517,(R u57 Z2499 57),Z3305⟩,⟨⟨(R Z1025 u5 5),Z4160,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1637,Z2686,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3585,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1065 6),(R u36 Z1705 36),(R u101 Z2736 101)⟩,⟨⟨Z529,Z3773,Z529,Z529⟩,(R Z1213 u72 72),(R u101 (R u71 Z2000 71) 101),Z2835⟩,⟨⟨Z751,Z4019,Z751,Z751⟩,(R Z1423 u91 91),(R Z2273 u100 100),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z905,Z4095,Z905,Z905⟩,Z1549,(R (R Z2562 u52 52) u58 58),Z3333⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3617,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1102 70),(R u36 Z1754 36),Z2767⟩,⟨⟨Z568,Z3810,Z568,Z568⟩,Z1274,(R u57 Z2067 57),Z2855⟩,⟨⟨(R Z789 u72 72),Z4038,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u77 Z1466 77),Z2392,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z963,Z4124,Z963,Z963⟩,Z1587,(R Z2591 u122 122),Z3385⟩⟩,⟨⟨⟨Z431,Z3660,Z431,Z431⟩,(R u71 Z1146 71),(R u109 (R u101 Z1880 101) 109),Z2791⟩,⟨⟨(R u109 (R u77 Z625 77) 109),Z3837,(R u109 (R u77 Z625 77) 109),(R u109 (R u77 Z625 77) 109)⟩,Z1301,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2890⟩,⟨⟨(R u65 Z830 65),Z4057,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1497,Z2480,Z3293⟩,⟨⟨Z990,Z4148,Z990,Z990⟩,Z1619,(R Z2641 u123 123),Z3469⟩⟩,⟨⟨⟨Z466,Z3743,Z466,Z466⟩,(R Z1184 u8 8),(R u101 (R u70 Z1938 70) 101),Z2811⟩,⟨⟨(R u7 Z691 7),Z3875,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1392,(R (R Z2218 u105 105) u111 111),(R u57 Z2926 57)⟩,⟨⟨Z872,(R (R Z4075 u27 27) u91 91),Z872,Z872⟩,Z1522,(R u57 Z2506 57),Z3309⟩,⟨⟨Z1032,Z4164,Z1032,Z1032⟩,(R u1 Z1649 1),Z2695,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3524,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1043,(R u65 Z1676 65),Z2700⟩,⟨⟨Z478,Z3754,Z478,Z478⟩,Z1191,Z1958,Z2817⟩,⟨⟨(R u7 Z706 7),Z3880,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1412,Z2252,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z880,Z4082,Z880,Z880⟩,Z1529,(R u121 Z2523 121),Z3314⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3596,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1074 6),Z1725,Z2755⟩,⟨⟨(R Z552 u44 44),Z3782,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 Z1234 57),Z2019,Z2840⟩,⟨⟨(R Z761 u8 8),Z4026,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1430,Z2342,Z3158⟩,⟨⟨Z928,Z4100,Z928,Z928⟩,Z1563,Z2568,Z3351⟩⟩,⟨⟨⟨(R Z391 u13 13),Z3627,(R Z391 u13 13),(R Z391 u13 13)⟩,(R u7 Z1118 7),Z1786,Z2777⟩,⟨⟨Z577,Z3818,Z577,Z577⟩,Z1283,(R Z2086 u45 45),Z2862⟩,⟨⟨(R u1 Z802 1),Z4044,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1483,(R Z2408 u45 45),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z976 u52 52),Z4129,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1595,(R (R Z2615 u52 52) u59 59),Z3412⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3703,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1155 71),(R u109 (R u101 Z1892 101) 109),Z2797⟩,⟨⟨(R u6 Z648 6),Z3858,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1318 u122 122),(R (R Z2169 u110 110) u122 122),Z2899⟩,⟨⟨Z845,Z4062,Z845,Z845⟩,Z1509,(R Z2486 u111 111),Z3298⟩,⟨⟨Z1001,Z4153,Z1001,Z1001⟩,Z1627,Z2674,Z3477⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3557,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1053 u69 69),Z1693,Z2713⟩,⟨⟨Z504,Z3759,Z504,Z504⟩,Z1198,(R u7 Z1976 7),Z2821⟩,⟨⟨(R u77 (R u71 Z723 71) 77),Z3884,(R u77 (R u71 Z723 71) 77),(R u77 (R u71 Z723 71) 77)⟩,Z1416,Z2259,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z889,Z4086,Z889,Z889⟩,Z1533,(R u121 Z2531 121),Z3318⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3608,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1089 70),(R (R Z1742 u66 66) u100 100),Z2759⟩,⟨⟨Z559,Z3787,Z559,Z559⟩,(R u121 Z1251 121),(R u36 Z2028 36),Z2845⟩,⟨⟨Z775,Z4030,Z775,Z775⟩,(R (R Z1451 u13 13) u61 61),Z2348,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4116,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1575,Z2577,Z3373⟩⟩,⟨⟨⟨(R u77 (R u65 Z405 65) 77),Z3644,(R u77 (R u65 Z405 65) 77),(R u77 (R u65 Z405 65) 77)⟩,(R u7 Z1126 7),(R u36 Z1800 36),Z2783⟩,⟨⟨(R u109 (R u77 Z610 77) 109),Z3827,(R u109 (R u77 Z610 77) 109),(R u109 (R u77 Z610 77) 109)⟩,(R Z1293 u58 58),Z2126,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z809 1),(R (R Z4048 u27 27) u91 91),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1488,Z2444,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z981,Z4141,Z981,Z981⟩,(R Z1610 u64 64),(R Z2620 u59 59),Z3424⟩⟩,⟨⟨⟨Z451,Z3712,Z451,Z451⟩,Z1168,(R u6 Z1918 6),Z2803⟩,⟨⟨(R u77 (R u70 Z661 70) 77),Z3862,(R u77 (R u70 Z661 70) 77),(R u77 (R u70 Z661 70) 77)⟩,Z1375,Z2188,Z2904⟩,⟨⟨Z856,(R (R Z4067 u27 27) u91 91),Z856,Z856⟩,Z1513,(R u57 Z2493 57),Z3302⟩,⟨⟨Z1009,Z4157,Z1009,Z1009⟩,Z1634,Z2680,Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3568,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,Z1057,Z1699,(R (R Z2725 u37 37) u61 61)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3763,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1207,(R u71 Z1991 71),Z2830⟩,⟨⟨Z745,Z4016,Z745,Z745⟩,Z1420,Z2268,Z3096⟩,⟨⟨(R Z896 u66 66),Z4091,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1538,Z2548,Z3324⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3614,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1097 70),(R u36 Z1749 36),Z2764⟩,⟨⟨Z564,Z3803,Z564,Z564⟩,(R Z1263 u91 91),Z2051,Z2850⟩,⟨⟨Z784,Z4034,Z784,Z784⟩,(R u77 Z1457 77),Z2388,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z952,Z4120,Z952,Z952⟩,(R Z1583 u91 91),Z2586,Z3380⟩⟩,⟨⟨⟨Z424,Z3654,Z424,Z424⟩,(R u71 Z1139 71),(R (R (R u36 Z1823 36) u44 44) u52 52),Z2787⟩,⟨⟨(R u77 Z618 77),Z3831,(R u77 Z618 77),(R u77 Z618 77)⟩,Z1297,(R Z2142 u58 58),Z2886⟩,⟨⟨(R u65 Z824 65),Z4053,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1493,(R (R Z2460 u44 44) u64 64),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z986,Z4145,Z986,Z986⟩,Z1616,Z2632,Z3434⟩⟩,⟨⟨⟨Z459,Z3719,Z459,Z459⟩,Z1176,(R u6 Z1924 6),Z2807⟩,⟨⟨(R u70 Z673 70),Z3868,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1389,(R (R Z2195 u44 44) u59 59),Z2909⟩,⟨⟨(R Z866 u2 2),(R (R Z4072 u27 27) u91 91),(R Z866 u2 2),(R Z866 u2 2)⟩,Z1518,(R u57 Z2502 57),Z3306⟩,⟨⟨(R Z1027 u5 5),Z4161,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1638,Z2688,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3589,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1067 6),(R u36 Z1707 36),(R u101 Z2742 101)⟩,⟨⟨Z538,Z3775,Z538,Z538⟩,Z1216,(R u71 Z2003 71),Z2836⟩,⟨⟨Z752,Z4021,Z752,Z752⟩,(R Z1424 u91 91),(R Z2274 u100 100),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z911,Z4096,Z911,Z911⟩,Z1550,(R (R Z2563 u52 52) u58 58),Z3335⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3618,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1103 70),Z1760,Z2768⟩,⟨⟨Z569,Z3811,Z569,Z569⟩,Z1275,(R u57 Z2072 57),Z2856⟩,⟨⟨Z792,Z4040,Z792,Z792⟩,(R u77 Z1471 77),Z2399,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z965,Z4125,Z965,Z965⟩,Z1588,(R Z2592 u122 122),Z3386⟩⟩,⟨⟨⟨Z433,Z3689,Z433,Z433⟩,(R u71 Z1148 71),(R u109 (R u101 Z1883 101) 109),Z2792⟩,⟨⟨(R u77 (R Z627 u69 69) 77),Z3839,(R u77 (R Z627 u69 69) 77),(R u77 (R Z627 u69 69) 77)⟩,Z1303,(R (R Z2165 u105 105) u110 110),Z2891⟩,⟨⟨(R u65 Z832 65),Z4058,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1499,(R (R Z2482 u110 110) u111 111),Z3294⟩,⟨⟨Z995,Z4149,Z995,Z995⟩,Z1620,(R Z2642 u123 123),Z3470⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3746,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1186 u8 8),(R u101 (R u70 Z1941 70) 101),Z2812⟩,⟨⟨(R u7 Z694 7),Z3876,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1393,(R (R (R Z2219 u105 105) u111 111) u123 123),(R u57 Z2927 57)⟩,⟨⟨Z873,(R (R Z4076 u27 27) u91 91),Z873,Z873⟩,Z1523,Z2511,Z3310⟩,⟨⟨Z1034,Z4165,Z1034,Z1034⟩,(R u1 Z1650 1),(R Z2696 u100 100),Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,(R u101 (R u65 Z1679 65) 101),Z2701⟩,⟨⟨Z481,Z3756,Z481,Z481⟩,Z1193,(R u7 Z1965 7),Z2818⟩,⟨⟨(R u77 (R u71 Z714 71) 77),Z3881,(R u77 (R u71 Z714 71) 77),(R u77 (R u71 Z714 71) 77)⟩,Z1413,Z2253,Z3052⟩,⟨⟨Z882,Z4083,Z882,Z882⟩,Z1530,(R u121 Z2525 121),Z3315⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3598,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1076 6),Z1727,Z2756⟩,⟨⟨(R Z553 u44 44),Z3783,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 Z1235 57),(R u36 Z2022 36),Z2841⟩,⟨⟨(R Z763 u8 8),Z4027,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1439,Z2343,Z3178⟩,⟨⟨Z931,Z4101,Z931,Z931⟩,Z1564,Z2570,Z3352⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3633,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1120 7),Z1789,Z2780⟩,⟨⟨Z578,Z3823,Z578,Z578⟩,Z1286,Z2117,Z2863⟩,⟨⟨(R u1 Z804 1),Z4045,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1485,Z2435,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z977 u52 52),Z4130,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1599,(R (R Z2616 u52 52) u59 59),Z3413⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3707,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1156 71),(R u109 (R u101 Z1895 101) 109),Z2800⟩,⟨⟨(R u6 Z650 6),Z3859,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1319 u122 122),Z2170,Z2900⟩,⟨⟨Z847,(R (R Z4063 u27 27) u91 91),Z847,Z847⟩,Z1510,(R Z2487 u110 110),Z3299⟩,⟨⟨Z1002,Z4154,Z1002,Z1002⟩,Z1628,Z2675,Z3481⟩⟩⟩,⟨⟨⟨⟨Z141,Z3563,Z141,Z141⟩,(R Z1054 u69 69),(R u36 Z1695 36),(R (R Z2721 u37 37) u61 61)⟩,⟨⟨Z507,Z3760,Z507,Z507⟩,Z1200,(R u7 Z1977 7),Z2823⟩,⟨⟨(R u77 (R u71 Z726 71) 77),Z3885,(R u77 (R u71 Z726 71) 77),(R u77 (R u71 Z726 71) 77)⟩,Z1417,Z2261,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z892 u66 66),Z4087,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1534,(R u121 Z2532 121),Z3319⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3610,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1091 70),Z1746,Z2760⟩,⟨⟨Z560,Z3789,Z560,Z560⟩,(R u121 Z1252 121),(R Z2035 u8 8),Z2846⟩,⟨⟨Z777,Z4031,Z777,Z777⟩,(R (R Z1452 u13 13) u61 61),(R Z2351 u45 45),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4117,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1576,Z2579,Z3375⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3645,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1127 7),(R u36 Z1812 36),Z2784⟩,⟨⟨(R u77 Z612 77),Z3828,(R u77 Z612 77),(R u77 Z612 77)⟩,(R Z1294 u58 58),(R (R Z2138 u44 44) u58 58),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z811 1),Z4049,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,Z2450,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z982,Z4142,Z982,Z982⟩,(R Z1611 u64 64),Z2621,Z3427⟩⟩,⟨⟨⟨Z453,Z3713,Z453,Z453⟩,Z1170,(R u6 Z1920 6),Z2804⟩,⟨⟨(R u77 (R u70 Z664 70) 77),Z3863,(R u77 (R u70 Z664 70) 77),(R u77 (R u70 Z664 70) 77)⟩,Z1386,(R (R Z2191 u44 44) u59 59),Z2906⟩,⟨⟨Z858,(R (R Z4069 u27 27) u91 91),Z858,Z858⟩,Z1514,(R u57 Z2496 57),Z3303⟩,⟨⟨Z1019,Z4158,Z1019,Z1019⟩,Z1635,Z2682,Z3495⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3569,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1060 6),Z1701,(R (R Z2726 u37 37) u61 61)⟩,⟨⟨Z527,Z3764,Z527,Z527⟩,(R Z1210 u72 72),(R u71 Z1994 71),Z2833⟩,⟨⟨Z746,(R (R Z4017 u27 27) u91 91),Z746,Z746⟩,Z1421,(R Z2270 u100 100),Z3097⟩,⟨⟨Z898,Z4092,Z898,Z898⟩,Z1543,Z2551,Z3328⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3615,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1099 70),(R u36 Z1751 36),Z2765⟩,⟨⟨Z565,Z3805,Z565,Z565⟩,Z1269,(R (R Z2059 u72 72) u100 100),Z2853⟩,⟨⟨(R Z786 u72 72),Z4035,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u77 Z1460 77),Z2389,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z953,Z4121,Z953,Z953⟩,(R Z1585 u91 91),(R Z2588 u122 122),Z3382⟩⟩,⟨⟨⟨Z425,Z3656,Z425,Z425⟩,(R u71 Z1142 71),(R (R (R u36 Z1824 36) u44 44) u52 52),Z2788⟩,⟨⟨(R u109 (R u77 Z619 77) 109),Z3833,(R u109 (R u77 Z619 77) 109),(R u109 (R u77 Z619 77) 109)⟩,Z1298,(R (R Z2143 u44 44) u58 58),Z2887⟩,⟨⟨(R u65 Z826 65),Z4055,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1494,(R (R Z2461 u44 44) u64 64),Z3291⟩,⟨⟨Z987,Z4146,Z987,Z987⟩,Z1617,Z2636,Z3436⟩⟩,⟨⟨⟨Z460,Z3721,Z460,Z460⟩,Z1178,(R u6 Z1925 6),Z2808⟩,⟨⟨(R u70 Z676 70),Z3873,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1390,(R Z2196 u59 59),Z2910⟩,⟨⟨(R Z868 u2 2),(R (R Z4073 u27 27) u91 91),(R Z868 u2 2),(R Z868 u2 2)⟩,Z1519,(R u57 Z2503 57),Z3307⟩,⟨⟨(R Z1028 u5 5),Z4162,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1639,Z2691,Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3591,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1069 6),Z1710,(R Z2748 u125 125)⟩,⟨⟨(R Z549 u44 44),Z3776,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u57 Z1223 57),Z2011,Z2837⟩,⟨⟨Z755,Z4022,Z755,Z755⟩,(R Z1425 u91 91),(R Z2275 u100 100),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4097,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1555 u27 27),(R (R Z2565 u52 52) u58 58),Z3337⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3619,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1105,Z1763,Z2770⟩,⟨⟨Z574,Z3813,Z574,Z574⟩,Z1277,(R u57 Z2074 57),Z2857⟩,⟨⟨(R u1 Z795 1),Z4041,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1476 u125 125),Z2401,Z3211⟩,⟨⟨(R Z973 u52 52),Z4126,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1589,(R Z2593 u122 122),Z3388⟩⟩,⟨⟨⟨Z434,Z3690,Z434,Z434⟩,(R u71 Z1150 71),(R u101 Z1884 101),Z2793⟩,⟨⟨Z633,Z3840,Z633,Z633⟩,Z1307,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2895⟩,⟨⟨(R u65 Z834 65),Z4059,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1500,(R (R Z2483 u110 110) u111 111),Z3295⟩,⟨⟨Z998,Z4150,Z998,Z998⟩,Z1621,(R Z2644 u123 123),Z3471⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3749,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1187 u8 8),(R u70 Z1944 70),Z2813⟩,⟨⟨(R u7 Z695 7),Z3877,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1394,(R (R Z2220 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨⟨Z875,Z4077,Z875,Z875⟩,Z1525,(R u121 Z2516 121),Z3311⟩,⟨⟨Z1037,Z4166,Z1037,Z1037⟩,(R Z1661 u37 37),(R Z2697 u100 100),Z3517⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
