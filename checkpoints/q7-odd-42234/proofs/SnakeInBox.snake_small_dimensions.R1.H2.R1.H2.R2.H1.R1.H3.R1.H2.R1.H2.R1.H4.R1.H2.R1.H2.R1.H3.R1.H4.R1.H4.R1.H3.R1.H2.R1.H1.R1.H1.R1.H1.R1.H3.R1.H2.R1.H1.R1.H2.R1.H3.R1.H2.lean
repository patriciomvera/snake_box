import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2448728 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (lf 127005875364007) (lf 127007083520195) (lf 68726792429613)) (node (node (lf 1433745) (lf 10201653272) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 1062963875027697860) (lf 136904835801273)) (node (node (lf 118209782161559) (lf 126454038577176) (lf 118209782161559) (lf 118209782161559)) (lf 33539064422427) (lf 1794139) (lf 3375385)) (node (node (lf 6375596055) (lf 128657088397396) (lf 6375596055) (lf 6375596055)) (lf 140200551866551) (lf 59930162274341) (lf 3424579))) (node (node (node (lf 172037) (lf 3359103) (lf 172037) (lf 172037)) (lf 58827831861283) (lf 1477224663142154248) (lf 16980484301)) (node (node (lf 1450129) (lf 15301640199) (lf 1450129) (lf 1450129)) (lf 3959873587) (lf 16040714439) (lf 17114587327)) (node (node (lf 101715094446217) (lf 16912449576) (lf 101715094446217) (lf 101715094446217)) (lf 104466155389082) (lf 696349) (lf 3309863)) (node (node (lf 270367) (lf 139652607492186) (lf 270367) (lf 270367)) (lf 1597507) (lf 61029808136231) (lf 3244363))) (node (node (node (lf 40134926082057) (lf 327685) (lf 40134926082057) (lf 40134926082057)) (lf 4094009387) (lf 58829979623499) (lf 16040943791)) (node (node (lf 29138736029715) (lf 12080021521) (lf 29138736029715) (lf 29138736029715)) (lf 103915996881045) (lf 1794243) (lf 3416479)) (node (node (lf 102814874558611) (lf 116560447045686) (lf 102814874558611) (lf 102814874558611)) (lf 68723570810925) (lf 69825364451407) (lf 3244337)) (node (lf 11476983971) (lf 55530505150531) (lf 128108608659657) (lf 3391835))) (node (node (node (lf 1286277) (lf 15301640197) (lf 1286277) (lf 1286277)) (lf 15906218149) (lf 1053955576194228418) (lf 1941737)) (node (node (lf 7822122132367603810436) (lf 15435874321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015642742935) (lf 122609976533143) (lf 3162383)) (node (node (lf 499741) (lf 136351925076026) (lf 499741) (lf 499741)) (lf 4228341807) (lf 778321) (lf 3522871)) (node (lf 810742502000967812) (lf 8412670170696942895236) (lf 13355938164705535475754) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (lf 26940786663461) (lf 127007486173379) (lf 15906726117)) (node (node (lf 1695879) (lf 12080701492) (lf 1695879) (lf 1695879)) (lf 16040452263) (lf 7449747535) (lf 208915598770236)) (node (node (lf 7896026202252887867526) (lf 139648178307096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11584834534455804051498) (lf 14967070923) (lf 3490073)) (node (node (lf 12819112095) (lf 119861129461846) (lf 12819112095) (lf 12819112095)) (lf 140200551833759) (lf 13134568224772871192612) (lf 3227973))) (node (node (node (lf 1220741) (lf 3473791) (lf 1220741) (lf 1220741)) (lf 102815948431523) (lf 119311039013063) (lf 1957999)) (node (node (lf 1812111379) (lf 15704342535) (lf 1812111379) (lf 1812111379)) (lf 3959840787) (lf 5436465225) (lf 2089213)) (node (node (lf 7969822190145161576596) (lf 109963242962996) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4094124061) (lf 6376087639) (lf 3457321)) (node (node (lf 88521290481808) (lf 138553766936676) (lf 88521290481808) (lf 88521290481808)) (lf 5033746499) (lf 1612349146650951718) (lf 3342673))) (node (node (node (lf 684626317392527492) (lf 12214255621) (lf 684626317392527492) (lf 684626317392527492)) (lf 7315267629) (lf 12175256455500821782594) (lf 17114718415)) (node (node (lf 46731190542357) (lf 12482723857) (lf 46731190542357) (lf 46731190542357)) (lf 101167217803412) (lf 5704818709) (lf 3547567)) (node (node (lf 120409073901723) (lf 126456051843126) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021045) (lf 122610245099727) (lf 3277107)) (node (lf 55528088969251) (lf 55531042054213) (lf 16712016101) (lf 3440993))) (node (node (node (lf 1679517) (lf 15704342533) (lf 1679517) (lf 1679517)) (lf 3288719403) (lf 5167996997) (lf 1071986469257216176)) (node (node (lf 30238247673875) (lf 16643981329) (lf 30238247673875) (lf 30238247673875)) (lf 855785096552431766) (lf 119311441764505) (lf 3293455)) (node (node (lf 12684894365) (lf 117661166649416) (lf 12684894365) (lf 12684894365)) (lf 4228309023) (lf 6913040483) (lf 3178813)) (node (lf 30239321546787) (lf 43435608825923) (lf 131407546245323) (lf 3391851)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (lf 1333091880732508196) (lf 8486466154191170060422) (lf 139104127639781)) (node (node (lf 927837191354318982) (lf 12483354682) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719401) (lf 6375989319) (lf 69826438225983)) (node (node (lf 10330320810210796666888) (lf 13422362664) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11584834533905444192282) (lf 745557) (lf 3244315)) (node (node (lf 14966579355) (lf 136353804124246) (lf 14966579355) (lf 14966579355)) (lf 4228358193) (lf 129757943210180) (lf 3342663))) (node (node (node (lf 73735) (lf 1105925) (lf 73735) (lf 73735)) (lf 129204361715875) (lf 128106595131529) (lf 69826438324303)) (node (node (lf 10109040946669330530323) (lf 16912449543) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 29140480991253) (lf 941365585509941392) (lf 3162371)) (node (node (lf 1269787) (lf 125356405981236) (lf 1269787) (lf 1269787)) (lf 68723570860085) (lf 6376054863) (lf 3195179)) (node (node (lf 2885984291) (lf 138553901154406) (lf 2885984291) (lf 2885984291)) (lf 13624713411) (lf 130857454854342) (lf 3473749))) (node (node (node (lf 630801) (lf 13422362629) (lf 630801) (lf 630801)) (lf 90673421238059478307651620) (lf 129206509478091) (lf 131407411994799)) (node (node (lf 83418980732527781374738436) (lf 14227767313) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 34638307680279) (lf 118761551593620) (lf 3227913)) (node (node (lf 981886983952621714) (lf 139650191573046) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100905971869) (lf 140202699612319) (lf 3473717)) (node (lf 55528894308389) (lf 125907571876035) (lf 1117020816129425608) (lf 3375461))) (node (node (node (lf 385041) (lf 16912449541) (lf 385041) (lf 385041)) (lf 3154468903) (lf 630853) (lf 3080313)) (node (node (lf 47832446984211) (lf 17046683665) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297241) (lf 136903762026697) (lf 3178773)) (node (node (lf 2214846491) (lf 128656283091016) (lf 2214846491) (lf 2214846491)) (lf 69823216705591) (lf 7181492323) (lf 3350935)) (node (lf 56628540153895) (lf 56630151028807) (lf 130857655943338) (lf 3211631)))) (node (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 40136939708425) (lf 139104127639725)) (node (node (lf 401425) (lf 14362001415) (lf 401425) (lf 401425)) (lf 3691421747) (lf 13893198023) (lf 1720444884026638398)) (node (node (lf 1261025489527668744) (lf 15301640232) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 105015911211163) (lf 8389353557) (lf 3227941)) (node (node (lf 8191210140627843104918) (lf 126458467762266) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 175926021685280) (lf 1062977070777794724) (lf 3457353))) (node (node (node (lf 1122439) (lf 1089553) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 8560262138234951729288) (lf 13503516619794991923246)) (node (node (lf 10403111059) (lf 10200743953) (lf 10403111059) (lf 10403111059)) (lf 1387137825643986964) (lf 1745043) (lf 3227907)) (node (node (lf 10404224882845128286226) (lf 138550545711156) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094074909) (lf 8523603999) (lf 3457325)) (node (node (lf 3422904355) (lf 139653681234026) (lf 3422904355) (lf 3422904355)) (lf 1663171) (lf 1071984270166769830) (lf 3424599))) (node (node (node (lf 9887797121271134814212) (lf 14362001413) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218155) (lf 129206509461699) (lf 140203773452463)) (node (node (lf 117110136283283) (lf 14630469649) (lf 117110136283283) (lf 117110136283283)) (lf 1396149973036711958) (lf 188022797295638) (lf 3244301)) (node (node (lf 237595) (lf 119859250413626) (lf 237595) (lf 237595)) (lf 1135011022429847708) (lf 1004422578034032798) (lf 3408183)) (node (lf 99517413499043) (lf 125908377215173) (lf 61030211084331) (lf 3506533))) (node (node (node (lf 385055) (lf 1187847) (lf 385055) (lf 385055)) (lf 7449468967) (lf 15906480331) (lf 3080313)) (node (node (lf 84023517546408279848181766) (lf 109961363914776) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 136351858458776) (lf 1117012018962530504) (lf 3162391)) (node (node (lf 2080595991) (lf 117661971955796) (lf 2080595991) (lf 2080595991)) (lf 69823216672799) (lf 7181459491) (lf 3473729)) (node (lf 88859811084653856798556166) (lf 56630687883331) (lf 59930565189677) (lf 3482023))))) (node (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (lf 819750800901554310) (lf 118211393167559) (lf 13429720636300764741676)) (node (node (lf 1695889) (lf 327687) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 1695823) (lf 136904768684216)) (node (node (lf 118209782145171) (lf 128653061865496) (lf 118209782145171) (lf 118209782145171)) (lf 34638576115739) (lf 6376087579) (lf 3408153)) (node (node (lf 6375858207) (lf 136353669906516) (lf 6375858207) (lf 6375858207)) (lf 140200551866543) (lf 1603340847750594628) (lf 3490115))) (node (node (node (lf 303109) (lf 3383707) (lf 303109) (lf 303109)) (lf 10994520702001000833058) (lf 1477224663142137864) (lf 16980484269)) (node (node (lf 1712273) (lf 15301927012) (lf 1712273) (lf 1712273)) (lf 3691405347) (lf 16040845519) (lf 140203773386943)) (node (node (lf 119309428007061) (lf 17046683688) (lf 119309428007061) (lf 119309428007061)) (lf 1548349) (lf 1024077) (lf 3375401)) (node (node (lf 270365) (lf 126459138850916) (lf 270365) (lf 270365)) (lf 4765294659) (lf 1612349146651181126) (lf 3342667))) (node (node (node (lf 79790579942186610048679940) (lf 1089576) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315234859) (lf 58829174300739) (lf 17114718439)) (node (node (lf 46730922074131) (lf 12080783412) (lf 46730922074131) (lf 46730922074131)) (lf 846777897163456660) (lf 1794195) (lf 3449251)) (node (node (lf 120409073885339) (lf 117659958689846) (lf 120409073885339) (lf 120409073885339)) (lf 95509714816837451367415836) (lf 69825364451359) (lf 3309873)) (node (lf 93469629776035) (lf 55531042021443) (lf 16712016103) (lf 3318163))) (node (node (node (lf 1417349) (lf 15301910628) (lf 1417349) (lf 1417349)) (lf 15906349229) (lf 1053962173263995074) (lf 1941713)) (node (node (lf 7822230218758660702340) (lf 15436226662) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 104465954168998) (lf 999917878962077846) (lf 3211535)) (node (node (lf 10805813403) (lf 138550948364346) (lf 10805813403) (lf 10805813403)) (lf 4228341791) (lf 778273) (lf 3391803)) (node (lf 1026915284114751620) (lf 8412670172895966150788) (lf 13355938164705535279146) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (lf 26940786663433) (lf 127008023044291) (lf 16980484331)) (node (node (lf 1433759) (lf 12214255623) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 5302214727) (lf 16980484285)) (node (node (lf 7896026205551422750854) (lf 12080021544) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11584834534455804051482) (lf 14967070875) (lf 3522841)) (node (node (lf 14966595743) (lf 125358687682646) (lf 14966595743) (lf 14966595743)) (lf 860289795624386718) (lf 1603340847750348836) (lf 3342661))) (node (node (node (lf 1351813) (lf 3506559) (lf 1351813) (lf 1351813)) (lf 129204227498147) (lf 128107668906183) (lf 69826438324327)) (node (node (lf 3422724115) (lf 15704580202) (lf 3422724115) (lf 3422724115)) (lf 92484965266054652776169490) (lf 12396576851988690042896) (lf 2089209)) (node (node (lf 7969822186296669536392) (lf 116560312827956) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8389107771) (lf 6376087631) (lf 3506473)) (node (node (lf 88521156264080) (lf 139653278580836) (lf 88521156264080) (lf 88521156264080)) (lf 6644359235) (lf 13208364209366475784230) (lf 3375445))) (node (node (node (lf 900799099506311300) (lf 12214902838) (lf 900799099506311300) (lf 900799099506311300)) (lf 4094009381) (lf 12175328513094859710530) (lf 17114718383)) (node (node (lf 46732801155093) (lf 12483436602) (lf 46732801155093) (lf 46732801155093)) (lf 103366241058964) (lf 186922681532436) (lf 3383707)) (node (node (lf 120409073868947) (lf 128655075131446) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021037) (lf 140202699612375) (lf 3375413)) (node (lf 55528894275619) (lf 55531042086981) (lf 15638241481) (lf 3490145))) (node (node (node (lf 1679533) (lf 15704563818) (lf 1679533) (lf 1679533)) (lf 3288719399) (lf 630859) (lf 811059)) (node (node (lf 47830433718291) (lf 16644186232) (lf 47830433718291) (lf 47830433718291)) (lf 104465886920854) (lf 136903762043081) (lf 3326223)) (node (node (lf 12684861589) (lf 119860189937736) (lf 12684861589) (lf 12684861589)) (lf 8523341879) (lf 7181475939) (lf 3277117)) (node (lf 56627600613411) (lf 47833655337027) (lf 130857723322570) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (lf 1333088032240467976) (lf 8486466157489704943750) (lf 130307900350669)) (node (node (lf 1187857) (lf 13422878792) (lf 1187857) (lf 1187857)) (lf 3288703017) (lf 7449731143) (lf 210015244632158)) (node (node (lf 1261025489527685140) (lf 14227767336) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 105016045559979) (lf 745549) (lf 3277083)) (node (node (lf 12819095703) (lf 138552827412566) (lf 12819095703) (lf 12819095703)) (lf 4228259873) (lf 129757943210148) (lf 3375433))) (node (node (node (lf 188423) (lf 1089543) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 8560262142083443769540) (lf 69826438324271)) (node (node (lf 10134659219) (lf 16912539772) (lf 10134659219) (lf 10134659219)) (lf 33538661720085) (lf 1761493) (lf 3187075)) (node (node (lf 50031738724379) (lf 126455917625396) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860077) (lf 8523604055) (lf 3260715)) (node (node (lf 3422855203) (lf 139653412798566) (lf 3422855203) (lf 3422855203)) (lf 1614019) (lf 130857454854310) (lf 3490133))) (node (node (node (lf 368669) (lf 13422862408) (lf 368669) (lf 368669)) (lf 11879686315) (lf 120410282221763) (lf 140203773485263)) (node (node (lf 83418980840616371454885892) (lf 14228267092) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 30239992635415) (lf 1761367) (lf 3260681)) (node (node (lf 1286173) (lf 109963645616186) (lf 1286173) (lf 1286173)) (lf 851282596235411612) (lf 140202699579599) (lf 3506485)) (node (lf 55528894341157) (lf 125907840311491) (lf 1925227) (lf 3391845))) (node (node (node (lf 647185) (lf 16912523388) (lf 647185) (lf 647185)) (lf 4228243499) (lf 7315497029) (lf 3080313)) (node (node (lf 47832447049751) (lf 17046839422) (lf 47832447049751) (lf 47832447049751)) (lf 136901614280857) (lf 119311307448473) (lf 3195157)) (node (node (lf 2214846487) (lf 136352864600136) (lf 2214846487) (lf 2214846487)) (lf 69823216705583) (lf 6913024067) (lf 3375425)) (node (lf 56628540137507) (lf 56630687899719) (lf 1941613) (lf 3285391)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (lf 32438747504683) (lf 44535120437257) (lf 16980484325)) (node (node (lf 663569) (lf 14362402902) (lf 663569) (lf 663569)) (lf 3959857203) (lf 14966972619) (lf 1720444884026638398)) (node (node (lf 119307280507029) (lf 15435874344) (lf 119307280507029) (lf 119307280507029)) (lf 104466222637226) (lf 8389353501) (lf 3309861)) (node (node (lf 1318945) (lf 128657491050586) (lf 1318945) (lf 1318945)) (lf 1441185969645944864) (lf 1892455) (lf 3490121))) (node (node (node (lf 1237127) (lf 1187973) (lf 1237127) (lf 1237127)) (lf 1053944579064430763) (lf 8560262142083443769480) (lf 16040943847)) (node (node (lf 1237139) (lf 10201735192) (lf 1237139) (lf 1237139)) (lf 1387141674136010772) (lf 1794263) (lf 3260675)) (node (node (lf 10404368998033204142098) (lf 139650057355316) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8389107765) (lf 52232909938767) (lf 3522861)) (node (node (lf 87650737709102135901454371) (lf 138555109113976) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1613893) (lf 130857387475110) (lf 3473751))) (node (node (node (lf 1286289) (lf 14362386518) (lf 1286289) (lf 1286289)) (lf 11879686309) (lf 129207314800843) (lf 1958125)) (node (node (lf 99516339658901) (lf 14630920282) (lf 99516339658901) (lf 99516339658901)) (lf 1396146124410372118) (lf 188022327394326) (lf 3260685)) (node (node (lf 270365) (lf 125356808634426) (lf 270365) (lf 270365)) (lf 1135011022027194524) (lf 1144036915530088606) (lf 3424567)) (node (lf 125905692565667) (lf 125908377247941) (lf 59930564976683) (lf 3539301))) (node (node (node (lf 647215) (lf 1105937) (lf 647215) (lf 647215)) (lf 7449600047) (lf 14027432133) (lf 16712016089)) (node (node (lf 84023517546408279781031942) (lf 116558433779736) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1531963) (lf 977398781112287384) (lf 3211543)) (node (node (lf 4228112411) (lf 119860995244116) (lf 4228112411) (lf 4228112411)) (lf 96114251522628260181950494) (lf 106993846205060452603936802) (lf 3522881)) (node (lf 100617059360931) (lf 56630687948871) (lf 68726792478797) (lf 3359091))))) (node (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (lf 1035923583015338118) (lf 127007486189767) (lf 13429788191944845393964)) (node (node (lf 1302663) (lf 1105960) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 5436465223) (lf 2072701)) (node (node (lf 118209782210711) (lf 136349643374616) (lf 118209782210711) (lf 118209782210711)) (lf 32439015923739) (lf 6107521051) (lf 3424537)) (node (node (lf 10805829787) (lf 138552693194836) (lf 10805829787) (lf 10805829787)) (lf 140200551866527) (lf 1603340847750594596) (lf 3178821))) (node (node (node (lf 565253) (lf 3408255) (lf 565253) (lf 565253)) (lf 10994736874783114616866) (lf 114912455614661) (lf 139104127590605)) (node (node (lf 1204243) (lf 15435874311) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 8781650092566125297862) (lf 140203706269886)) (node (node (lf 6789122479188201341064) (lf 100067638165556) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094124085) (lf 1024029) (lf 3408169)) (node (node (lf 270361) (lf 128658162139236) (lf 270361) (lf 270361)) (lf 5033730115) (lf 1612349146651181094) (lf 3178833))) (node (node (node (lf 79791760533807327459983364) (lf 12080021509) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288703013) (lf 58829979639883) (lf 16040911055)) (node (node (lf 46732801122323) (lf 12214255633) (lf 46732801122323) (lf 46732801122323)) (lf 103366442524836) (lf 981902380739608722) (lf 3482023)) (node (node (lf 102815008776339) (lf 119858981978166) (lf 102815008776339) (lf 102815008776339)) (lf 103916399665325) (lf 69825364418639) (lf 3195187)) (node (lf 1351717) (lf 46734412161093) (lf 15638257865) (lf 3375457))) (node (node (node (lf 1679493) (lf 15435874309) (lf 1679493) (lf 1679493)) (lf 8707709976289488486564) (lf 1053962173398212802) (lf 1908945)) (node (node (lf 7822230220957683957892) (lf 15704342545) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465954168982) (lf 119311441764553) (lf 3244303)) (node (node (lf 10537361557) (lf 139650460008506) (lf 10537361557) (lf 10537361557)) (lf 8523341883) (lf 663585) (lf 3440955)) (node (lf 1026919682631049348) (lf 8412670172896167501956) (lf 13355929156955920744490) (lf 3506535)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 127008023109831) (lf 15906726093)) (node (node (lf 1695903) (lf 12214919222) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 6375989323) (lf 16980476092)) (node (node (lf 1253401) (lf 12214255656) (lf 1253401) (lf 1253401)) (lf 11584834534455803985946) (lf 14698504347) (lf 3162395)) (node (node (lf 10671579287) (lf 126458199326806) (lf 10671579287) (lf 10671579287)) (lf 1144019321196232862) (lf 130307766132933) (lf 3162439))) (node (node (node (lf 1613957) (lf 3539327) (lf 1613957) (lf 1613957)) (lf 129205167038635) (lf 128107132035269) (lf 61030076833871)) (node (node (lf 1812127763) (lf 16643981319) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 14027448521) (lf 2072825)) (node (node (lf 7969822190145161576584) (lf 117659824472116) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064504365) (lf 8523604059) (lf 3522857)) (node (node (lf 1335331) (lf 128658296356966) (lf 1335331) (lf 1335331)) (lf 11880144576919061954627) (lf 128108608413863) (lf 3391829))) (node (node (node (lf 237585) (lf 12482723845) (lf 237585) (lf 237585)) (lf 7315234853) (lf 12175328519692063703115) (lf 140203773485287)) (node (node (lf 46732801187861) (lf 13422362641) (lf 46732801187861) (lf 46732801187861)) (lf 1499191) (lf 14564368533) (lf 3178761)) (node (node (lf 837756402579759250) (lf 136351656640566) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021021) (lf 122610245099679) (lf 3391797)) (node (lf 29140078370853) (lf 97926090784102505085681668) (lf 136904835899593) (lf 3514795))) (node (node (node (lf 918828892453732484) (lf 16643981317) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228259887) (lf 7315497035) (lf 24831082546)) (node (node (lf 47830836387863) (lf 16912449553) (lf 47830836387863) (lf 47830836387863)) (lf 101717107974297) (lf 119311441666201) (lf 3424531)) (node (node (lf 846764701413228692) (lf 125357748158536) (lf 846764701413228692) (lf 846764701413228692)) (lf 8523341871) (lf 6778806339) (lf 3309885)) (node (lf 30239724216359) (lf 56629748359235) (lf 130857723322538) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 1333091880732508168) (lf 1646665) (lf 130307900350637)) (node (node (lf 139273) (lf 14227767303) (lf 139273) (lf 139273)) (lf 11215841098488869093392) (lf 7449862223) (lf 210015244632126)) (node (node (lf 1261021641035644936) (lf 14362001448) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 105016045559963) (lf 1024091) (lf 3359011)) (node (node (lf 14966579351) (lf 139652339056726) (lf 14966579351) (lf 14966579351)) (lf 1441185969645944864) (lf 127558718357668) (lf 3408201))) (node (node (node (lf 319495) (lf 1106053) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 7969930299079227113608) (lf 69826438291535)) (node (node (lf 10403094675) (lf 17046683655) (lf 10403094675) (lf 10403094675)) (lf 1387141674136125476) (lf 1794261) (lf 3195139)) (node (node (lf 50031738740763) (lf 128654940913716) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860061) (lf 6376054815) (lf 3309867)) (node (node (lf 2886000675) (lf 136355146301546) (lf 2886000675) (lf 2886000675)) (lf 13624729795) (lf 1071984270166769830) (lf 3359063))) (node (node (node (lf 630813) (lf 14227767301) (lf 630813) (lf 630813)) (lf 11611234469) (lf 129206375243971) (lf 140203773485231)) (node (node (lf 83418980840616371656237060) (lf 14362001425) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 34638307581975) (lf 52232641372183) (lf 3178765)) (node (node (lf 2214830107) (lf 116560715481146) (lf 2214830107) (lf 2214830107)) (lf 1135011022429913260) (lf 140202699579551) (lf 3522869)) (node (lf 88253503491431971867082756) (lf 117111747322053) (lf 61030211084387) (lf 3424613))) (node (node (node (lf 385031) (lf 17046683653) (lf 385031) (lf 385031)) (lf 7449468971) (lf 893005) (lf 3080313)) (node (node (lf 84022336846697872777953286) (lf 10200875032) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136351858475188) (lf 136903762026649) (lf 3227925)) (node (node (lf 4228128799) (lf 138551887888456) (lf 4228128799) (lf 4228128799)) (lf 69823216705567) (lf 6913024035) (lf 3408193)) (node (lf 56628540203047) (lf 47834057990211) (lf 68726792478821) (lf 3309935)))) (node (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (lf 58827831877675) (lf 1477224663142154308) (lf 15906676941)) (node (node (lf 1187977) (lf 14630469639) (lf 1187977) (lf 1187977)) (lf 3557187619) (lf 16040714443) (lf 17114718431)) (node (node (lf 119307817394327) (lf 15704342568) (lf 119307817394327) (lf 119307817394327)) (lf 104466222637210) (lf 696397) (lf 3162407)) (node (node (lf 2214846489) (lf 136354072559706) (lf 2214846489) (lf 2214846489)) (lf 175926021586976) (lf 61029808365639) (lf 3162443))) (node (node (node (lf 1368199) (lf 10200743941) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 8560262142083443753096) (lf 17114718443)) (node (node (lf 1269907) (lf 327697) (lf 1269907) (lf 1269907)) (lf 103916265447589) (lf 1761475) (lf 3326211)) (node (node (lf 10404369013426501156891) (lf 102266795671606) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8389107757) (lf 69825364451415) (lf 3178801)) (node (node (lf 11208532131) (lf 139654620758136) (lf 11208532131) (lf 11208532131)) (lf 46734143692867) (lf 15638257893) (lf 3490135))) (node (node (node (lf 1417361) (lf 14630469637) (lf 1417361) (lf 1417361)) (lf 12685025453) (lf 129207314768067) (lf 1958121)) (node (node (lf 117110136316053) (lf 15301640209) (lf 117110136316053) (lf 117110136316053)) (lf 1396149973036613654) (lf 1540282755446259734) (lf 3293453)) (node (node (lf 4093878293) (lf 126456320278586) (lf 4093878293) (lf 4093878293)) (lf 1564735) (lf 1144036915530023070) (lf 3473719)) (node (lf 125906229436579) (lf 7822338331541218279556) (lf 61030076801067) (lf 3359079))) (node (node (node (lf 9961593105864873607174) (lf 1187975) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702695) (lf 15906513101) (lf 16712016057)) (node (node (lf 100615582834835) (lf 117657945423896) (lf 100615582834835) (lf 100615582834835)) (lf 34638710399027) (lf 1117012018962530456) (lf 3227927)) (node (node (lf 6375596059) (lf 125358553464916) (lf 6375596059) (lf 6375596059)) (lf 105015911309487) (lf 1876069) (lf 3547567)) (node (lf 127005338427555) (lf 98531217785703672605851654) (lf 68726792478765) (lf 3391859))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408249) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1035927981531652230) (lf 127008023060679) (lf 13429788191944442740780)) (node (node (lf 1433735) (lf 12080021511) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 6376005711) (lf 8389500989)) (node (node (lf 7895918115861830975622) (lf 138548666662936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 94902964506261946789871642) (lf 1558297154224209946) (lf 3473689)) (node (node (lf 10805829783) (lf 139652204838996) (lf 10805829783) (lf 10805829783)) (lf 140200551833775) (lf 1603336999258325028) (lf 3195205))) (node (node (node (lf 1122437) (lf 3441023) (lf 1122437) (lf 1122437)) (lf 10994736881380318609451) (lf 128106595147973) (lf 139104127590573)) (node (node (lf 1543675923) (lf 15436144742) (lf 1543675923) (lf 1543675923)) (lf 3959840803) (lf 1712209) (lf 17114833145)) (node (node (lf 7969714099905612644488) (lf 102266661453876) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094124077) (lf 1826911) (lf 3424553)) (node (node (lf 88521290514576) (lf 136354743648356) (lf 88521290514576) (lf 88521290514576)) (lf 6644342851) (lf 1612345298024710182) (lf 3211601))) (node (node (node (lf 79791760605864921497911300) (lf 12080685108) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094042157) (lf 58829979607107) (lf 16040911023)) (node (node (lf 29139004497941) (lf 12215001142) (lf 29139004497941) (lf 29139004497941)) (lf 103366442524820) (lf 1744981) (lf 3514795)) (node (node (lf 120407194820755) (lf 125356540198966) (lf 120407194820755) (lf 120407194820755)) (lf 103916399665309) (lf 69825364418591) (lf 3227955)) (node (lf 29139809902627) (lf 55530505183301) (lf 136904835915977) (lf 3408225))) (node (node (node (lf 1417373) (lf 15436128358) (lf 1417373) (lf 1417373)) (lf 1433647) (lf 1679437) (lf 1908913)) (node (node (lf 1237015) (lf 15704662122) (lf 1237015) (lf 1237015)) (lf 101167352037526) (lf 136903762043093) (lf 3260687)) (node (node (lf 12684861595) (lf 116561655005256) (lf 12684861595) (lf 12684861595)) (lf 4228309039) (lf 193520355377184) (lf 3522875)) (node (lf 1368103) (lf 1630279) (lf 13355938164155175485482) (lf 3359083)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (lf 10920688686960707141640) (lf 7896134315035445444742) (lf 15906726061)) (node (node (lf 1695919) (lf 12482723847) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 7449731147) (lf 2089087)) (node (node (lf 13745439023113) (lf 12482723880) (lf 13745439023113) (lf 13745439023113)) (lf 11584825526706189451290) (lf 122060489179290) (lf 3195163)) (node (node (lf 12819095707) (lf 128657222615126) (lf 12819095707) (lf 12819095707)) (lf 1144019320927797406) (lf 128108474179749) (lf 3227975))) (node (node (node (lf 1105927) (lf 57349) (lf 1105927) (lf 1105927)) (lf 102816082649251) (lf 128107668906181) (lf 61030076833839)) (node (node (lf 3422740499) (lf 16644104312) (lf 3422740499) (lf 3422740499)) (lf 33538661834773) (lf 14027432137) (lf 17047716088)) (node (node (lf 7969822190145161560200) (lf 119858847760436) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064504349) (lf 6376087583) (lf 3162411)) (node (node (lf 2617548835) (lf 136354877866086) (lf 2617548835) (lf 2617548835)) (lf 13356277955) (lf 131407143297191) (lf 3424597))) (node (node (node (lf 368657) (lf 12483338298) (lf 368657) (lf 368657)) (lf 7315365933) (lf 120410416455883) (lf 131407411994831)) (node (node (lf 83417800140907063963435012) (lf 13422960712) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 34638307680295) (lf 14295802005) (lf 3211529)) (node (node (lf 981871590655615122) (lf 138550679928886) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905971885) (lf 140202699612367) (lf 3424565)) (node (lf 55528357437477) (lf 117111478853827) (lf 16712016073) (lf 3309923))) (node (node (node (lf 253969) (lf 16644087928) (lf 253969) (lf 253969)) (lf 7449485359) (lf 663629) (lf 2039929)) (node (node (lf 47832447000599) (lf 16912621692) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297269) (lf 136903762043033) (lf 3522835)) (node (node (lf 1302559) (lf 126457259802696) (lf 1302559) (lf 1302559)) (lf 8523341855) (lf 6778806307) (lf 3309887)) (node (lf 56628003282983) (lf 47834058006599) (lf 129758144315562) (lf 3342701)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (lf 1333091880732491784) (lf 44535120453701) (lf 139104127639757)) (node (node (lf 270353) (lf 14228185172) (lf 270353) (lf 270353)) (lf 97318457409680) (lf 14027448519) (lf 210015244501054)) (node (node (lf 1261025489527685128) (lf 14630469672) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103916399583387) (lf 745501) (lf 3178789)) (node (node (lf 14966841503) (lf 125358956118106) (lf 14966841503) (lf 14966841503)) (lf 175926021685296) (lf 129757741613220) (lf 3424585))) (node (node (node (lf 581639) (lf 1187845) (lf 581639) (lf 581639)) (lf 837765199746654370) (lf 8560226109437932765320) (lf 69826438291503)) (node (node (lf 1220755) (lf 17046757502) (lf 1220755) (lf 1220755)) (lf 1387141674136125460) (lf 1745091) (lf 3219847)) (node (node (lf 50031738707987) (lf 136351522422836) (lf 50031738707987) (lf 50031738707987)) (lf 4094074925) (lf 8523604047) (lf 3326251)) (node (node (lf 3422871587) (lf 138554169589866) (lf 3422871587) (lf 3422871587)) (lf 1630403) (lf 127558852591782) (lf 3408215))) (node (node (node (lf 630829) (lf 14228168788) (lf 630829) (lf 630829)) (lf 12684992683) (lf 129207314784459) (lf 140203773452495)) (node (node (lf 99516071190675) (lf 14362484822) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973036711974) (lf 188022797295686) (lf 3195149)) (node (node (lf 1946378261) (lf 117660227125306) (lf 1946378261) (lf 1946378261)) (lf 1135011022429913244) (lf 1144036915530088654) (lf 3359031)) (node (lf 88255274378863047984037892) (lf 125907840344261) (lf 61030211084363) (lf 3457381))) (node (node (node (lf 647175) (lf 17046741118) (lf 647175) (lf 647175)) (lf 4228243495) (lf 13758980293) (lf 3080313)) (node (node (lf 84023517438318590189256710) (lf 102264782405656) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136351858475160) (lf 136903761928345) (lf 3277077)) (node (node (lf 6375612447) (lf 139651399532616) (lf 6375612447) (lf 6375612447)) (lf 69823216672815) (lf 7181459523) (lf 3440961)) (node (lf 88858040197222780681601030) (lf 56630151012419) (lf 59930565189709) (lf 3342703)))) (node (node (node (node (lf 73733) (lf 3473789) (lf 73733) (lf 73733)) (lf 58827831894059) (lf 1477220814650114056) (lf 15906676909)) (node (node (lf 1319057) (lf 14630838362) (lf 1319057) (lf 1319057)) (lf 3557187603) (lf 14966972615) (lf 17114718399)) (node (node (lf 119309428007063) (lf 16643981352) (lf 119309428007063) (lf 119309428007063)) (lf 103366643761306) (lf 1024085) (lf 3227943)) (node (node (lf 2214846489) (lf 138553095848026) (lf 2214846489) (lf 2214846489)) (lf 175925887369248) (lf 61029808365607) (lf 3195211))) (node (node (node (lf 1630343) (lf 10201636888) (lf 1630343) (lf 1630343)) (lf 3288703019) (lf 1663051) (lf 16040943823)) (node (node (lf 1220629) (lf 1187880) (lf 1220629) (lf 1220629)) (lf 101716973625493) (lf 1761427) (lf 3350935)) (node (node (lf 102815008792731) (lf 109963377180726) (lf 102815008792731) (lf 102815008792731)) (lf 8389107741) (lf 52232909938719) (lf 3211569)) (node (node (lf 11476967587) (lf 139654889193596) (lf 11476967587) (lf 11476967587)) (lf 55530236715075) (lf 136904835916005) (lf 3539287))) (node (node (node (lf 1679505) (lf 14630821978) (lf 1679505) (lf 1679505)) (lf 12684992677) (lf 981897982156300482) (lf 1958097)) (node (node (lf 117110136348821) (lf 15302008932) (lf 117110136348821) (lf 117110136348821)) (lf 105015777091751) (lf 14967038103) (lf 3326221)) (node (node (lf 237589) (lf 128655343566906) (lf 237589) (lf 237589)) (lf 4228341815) (lf 1144036915261587614) (lf 3506487)) (node (lf 125906229502117) (lf 8412634141899923931268) (lf 13355938164705535475786) (lf 3408231))) (node (node (node (lf 1302673) (lf 10200743943) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 15906480325) (lf 16711884985)) (node (node (lf 100615985504407) (lf 119856968712216) (lf 100615985504407) (lf 100615985504407)) (lf 33539064487963) (lf 1117012018962432152) (lf 3277079)) (node (node (lf 4228112407) (lf 126458065109076) (lf 4228112407) (lf 4228112407)) (lf 105015911309471) (lf 59930162520101) (lf 3391811)) (node (lf 127005875298467) (lf 98531217821735768159698950) (lf 68726792429645) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p2448728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c36086c510421d3439482b9145e084c14c884d03ce2124175835d070229323cdca550cf6122441e8025003e1e6c33c8807101a1b0436287ad0f32292452b885509e62144511841f10ca0f9c32e884114a2079c2dd4a4994921e6e33d8ab514aa122441e80e7106e20c400e80dd152e19ec339880d0d8a1e64244883d004a007c176884910821e6c528886503ce19742e28851083e0f9c2dd4a5594aa2a9c33d8489107a20c400e8a490cea2014403880d0d961b0436288210f5a1e6452b885501ba13cc4288a2310ca2b1c42484b9096e0b2400d8abf037a21d432185b2958f19ec07382e703ce29444204ac586be079c16b4ac386e22a6a511c025003e288a524c489107a21642748a4910a92b06137839c9493292433d4a7b900e28a63608a2894ab2a9c33d8489107a039c52a884905ca0d7433a880710121b0436187ad0eee295c42a80dd02520b1c0cd8a7a956b2154524ca4914ad295633d8675100a1b2c41088410f3629544324aa78cf6122441e884105da21243cd867510ca2014365882114ab2954314864310ea2a361b5869494ab29440f385b293d7079c173472b8d961ed426b467d947a205a33dc86d154e122441e867b09ea215428f8ab48cf719f433d884913d6215428f88710d4e1cac34149eb8cf6212433e868313d61a9c395c87501ce008c00f82e505ce0d740f38a8d10822144395821293d721c428a84b510b919ee33d88450046008414c82b90e961b2c4108abf13d519f633d8845091220f4011802105e219f4424884105320ae43a586cb10421aac43a836b14aa1a540f381f10c5216cc4324abf8a662af61b5869695770fcc55cc53315362abe51284d68f73202c3dc4a7790461ed233dc67b13d71aac43a467b94ee27ac0738aaf0cf6122441e82f301ce20dc418801d1536208436587ab14ae215406e8a9782561344218804a93d7122441e82f313d621d435388710d0613d454b49eb891220f417980e7155e1a0c27a885514ae27ac54d4aaf86ba0dac5338848952f147c42a4a7790b2122441e82f309de1a0c0738a77109228740f38aae951b17342e38a9715192abe011801f155e210254aca9510c929de53b8840956f066c0964a778046007c53b8aaf8b8617241098a9790ca2abc4304a95954a2182535c5710f670fcc2d147078046008414c87b289131c1c54b886c890f121c244479b83e22942375c07d0d7e1baa383caa701de039c383472b804a007c391872b0d961b1c410879b0d2e135420f4707834a007c01081190e0e1b14394884914d6211454a833b156b1ab44384a6b8046007c50e81e714d52ac631a8692954f21645588aa710a92ace1778682954f14445534ab189662162557ca9915492ab630e806c8e5b1b24396472790161c9a555ca3d0fa12aa654882ba954f12ec42e4aa5804a008c51a4aa387b21642543c621150d2a862b485a2953f15a42d34a9d87020c7254dc5330d2d2a665448724952f069454b4407880e16c254bc021003e2a1254ac0230042007c08c82bb15161c0a549c287012127ae4f5882095232a2c3ba4a8f8a6e159c244c4890d252a36011801f14d52a2e40d874c9513206c3e94a878c4601b2542c67502322a0e4078a818f9a1c222d5c62b0b5529fe3ab88230ee529f636188088e1b204c3864a7b86460e6253cc80910161dda53bc5c310ca07c44204a758d2e125434a46e380fa04ec371870f902a1c3a539c675147f28fc34b4a7189ae124c3494a6f8d96208434b4a6d86920c72535c213108129a62b8880d0fc61692533c2ef05c91d463a8821314cb1b143944a638c4e01b2530c6cb10421a4a52fc80714bb206c40c4a5b947a1d2a52cc4e70d05295e012802109952956011802105320ae416b89d70e95294e296869694a3008c00f8a4f9456084a518ca310e51293634b88749497287c15a47558d921d52524c7ad148f1b04522c8070ce91f5e51f86748f6719dc403881b0e9a0ae23d8c4cb0fae1fe43d847538f661f343a94a4390361eb2520c695147f201451ec823104128ee3ee8804947327fc33b4a3787e2168a51ac5690b0d28ce3cc8a318ff2203238fc8030e3d28be14d8a2d8046008415c4a2b8e521b14406867894531eb42654a2787f6135c24a85a2944b1ee440588268f1f200c3c74a2387e6107a29dc53b07f6135a510c3e70b45287e33b89fd93fa1d3250ec2ef05cd286e20385c70b6d286638987338fe61cca50bc29b06620ad23eec8230fb928561e48586942715a42c24a1184d2088a507c5950b2611fc30f806c941b16542c9847f07b928162508a04941708d42f84a098c7617c2503c56b0bea177a3f3c81710461f9a502c28b0121280e2b585e6940308bc19049ff8fa627f640d880693f703cc07889c893f31d743f1c7f90fc527de0e2859693eb0e142aa86a493e70f9c25249f18d8a1f5a4f7c0ef05b127b60f882d693d71b2c3d549e983c2165a4eec00703a627724f3c5ed0be2098c23c806c93cb07140e146d78dc61ade02c86b70dad278e35980c513c31ac400349df800e277602c86b110261b524edc67705ae276640289d790461d5a4e8c9d10dc127563da86cb13a7201433849d190261e924e7c3e709ad186630c861700d927361b8869493970cec34449c983e607d44e3c00700fa1ad440a86e2938b1b8c03e49c38d8620724e0c3b10bd5) (ReplayFast.packedGroup 6 0x2dee0c482e496f319cc51d85a696ef0b24162816b01c12836506802d0b292dd61508b7386be0b5a3fec7fd0cd92a4e01e8a928b3317242cc4b7185360a6449e4b6f915e02421dcc50f077211825b6c5690ad626b2370c8130dc12dae1d8846096d32674278896a962f19b458b84d696cf01f407a86e70fe61bfa5b2c29b05692d8e1c082ea879f173c1e74b3b814602741f383f316751ebe40587ae96c312d446947d590161f525afc4bb11ad1c16405870496b32d64414479790161e5a5aec5710c562c8a3b0c77d0ec12d6e40588270d292d663f185a296af18a42f64b5587e62d4e26b85a316a31f8c3dd43cf8146027443e8083087610f41e78412969f028c05085f30bea19a431d88e68f33203402087f90f32107a5a6c35d05c52d2e2df85b29693275426b4b478b822a8a5a2c52d16512d0e1b28694968303bc587836b16320b62262c0150032131216ac2d50b5127ee16c89fb05ad1b96372807c967f0fcc26d4b3d8b7a16423e5c7cd0f952cee21a88ce8fcf1f9c2f04b39813e027417984f516652cde07384d8966b29dc3e24b3381ba04ba598c29905692cbe17b82c8965b0bd406e82f6965707445094b298fae1a4a593c6290d251b0e3f086c31043209c34946cb8ce22014365882115792c9606582b8964707c42d24b21904e1d6e405875a963f209c58ec80b0fc12c6e192830a96331ef43e6875e962f1edc40d87fc962b074415d4b1383a228d2588ca771009016e03f805b017a053a587c0ef09b12c3603f887d0176041a3dac6cb0f6a136257bc51f15ed2c2651c8a14960b0c8c346419f833e159a581c56b15ff19e44ff858495f707fc2dd4af383fe16da578c56b0b092bbe1b28a5290130d943fdc1a507311dee41683990d931b243bd46c18c56168a358c5330d25046e47381c50d621b043818775101223ac57d88bf03a2230c08d82c9058a02fc1918349160623bc46b87fb11761b5407380ef118e0b941ae81a516091fee27a87ab8a3e234a08dc56b038a22fc0e888c300ba016c4658aff017e2bc445d84f509ee046c46988cf0792132c3d586cb0ff62bcc46382c505ca2bbc1ac4af1917e2bfc05f8b0311ae0714040807f00ba016c36a80e701de0b14463835915e20b92582c119041a0e52581c4eb09de233c45d81a514a12bfe0e282c895f7202433f88ea95c70a8416c49c393861f52523c2ef0589202652386b08e130fcc2d346b38c561692358c8e70ffa206445f8ae311d61acc35887091176074446183230cee20243618777161623bc1a488cb034a0e641b28af98d5223ca384c32303a2230c2b58b0d038a1c2257ac0dd05951ac645f81d11186071435882ca8fa70f1c2c147ad877e0fac20f46b1899a1ac236ac1a502251ace45f81d11186071435982c48d8f03bc1af82d88d67071445f81d111861ac435988bb15c62be447546b381ba0b22358cae30d8e22fc0e888c30392073c3fe87d30f5a239c4698b0111a6134c0e284fd0ad621e441b80930a3e148447780590daa1acc358870915f60b141e18349000e232c154866c8e13048c17682cb15ea231a363c8bf15c623ac0e888c30fa6239c2b588d716061b1c1768b05118e17cc2fa867511de2014365868d0692232c1508aa68d8f235c5818ae3117e07440e28b0911a61b1c28f88ee8d8f071445f81d115c6235c5818b0900b620ec36380b701c11b1e47387d315c623ac45f81c503a2073c46b8b031612234c58088bb118621e441b80930cea202440786c30d8e1ddc38482cb06462bfc1a482f70186032446581a5059a01641cc839f0daa0d8c10686b3022e1be407d4b099176235c45f88eb098e139446786751012203c36186c70eee1c2458482f6961b23bc585c5f50d112c2602088c310f220dc16681a50232045c05f80a705960c8c1cc817f01f61be435986f102be034a583c1f10b4d2c1627684e9119e2b244694b03917e074446187ad038a2c0c45d84ed09d2233c46983c915f52c0e45f8ae3160623aa57fc32315fd2c0e0e888c3038a0b1457cc32315f22bfa580c56b0bee0f2c2c14aff834a19e4404880f0d861b1c3bb8709073e2bf6106811895c71f4c473856b15c62bf23abc75710461c0257ec5830bea2bda57dc4cb15f302fc1644ae38b0222fc0e888c31032071433f8ae295ef1ab44774ae3858a0c8c3568ae295eb0d244658af3854219b2577c08100fe2bba578c6a707192bbe353834907192bb61b582dc95d70d7417546b5902a1ad2574c1a5073d1b5e36b807c95cf092c572c245072d2b8e34488ee8e6f03bc26d46bf8e6e112435f87a295c3092c122839e95bf0a6416c4add8bce1784236844895b717d44e54ad98c562a3256bc0c7056d2b5606584ca95a70c941cc4ad1834a045a567c29b064a0ad2566c6d500b12b2e52f867495930f242c14ac7853e278635989e0956b0fcc26b47f580fa18e437487c30fe92a9e3fd866c8f3b204c3ce4357876211dc1f1435586ae019c1aa4a978ad215ac4d7863b136911f623e847b0b21295632381fd0b651ca6206872894a3010408c4a4d932a139c4c34a49880a16c2511c5c50b651e6e53e86708e9b1fe43cc46c5948219c233dc67b0d8a2ad2394c6450b611b1633d879b108a008c01088410966216433a88070d821d3415d833b10e21aa443a85330cf6039c0118021003e19cc4028807101a)) (q (ReplayFast.packedGroup 6 0x30961018019037a2832611ca250d253086364882c96ab15c45aa4c1f8b92164a60ec2b706161fec1cc8155015205c409d80d10dea1c4260dc37105b130662b8862b0ece305e4128692982b12842074c138b7e16c2608c72f13c215dc1124c0f892e12c2606c585138a17dc35b4c0b86ea0dcc36b4c0981a21aec37b46e7839e0c9c149821d0dcd301e09b89de980b11d45664c038136025c2b348db91b6004c00780110f05300614d876697e32fc409c4bff8d721c42373c5f90dcd2ff637e86e497f7228c5fcc7671049122e01b848b07fa2fde003879097eb0a6c545876705722d942b6856f019a031419689e10a3a2b325f9c92f0a5224b252dc365106a296c34b4bf18e1e27125f7ca8f0a3a1b5a41ac32510692fae5f58bed8a5a14cc4c44beb932a14a44d04be985420b5a5f3c51513392f962a985550025279e11a89e697c7252c2fa894697c306440a74bdf8a2a26825eecaad00da2f6e1ed859697b307f42dd4bd7846a2f0c2f64bd58b8a16c25e9c49f08251ace2b886b2915722ac553c3650d2d22de4dc85f5135522ce5b685f50b0522be1958b0a91572af449e48a78ad6160a451c3710d2d156e01580290591155e2ad808d0aad227e04480850abd226e32e86610bd5225e0ca81068097027402548938a2a265a448c0dd0251223628a878290e70054439488980d20532442c03f007a16ea440c5690ecd21f62cb8815837e205243dc1d1142d21ce06c885f85920b1c12f81e29077171c3414835853620c60e882b4904713c440dc5cd0d0509662f582590be1205612a81e09027073c509401b90b6006a405c8571015200e4258802900321cc40047ff90de1ffa3fec8770ff91fe643587f88fe7214c3f947cf908e1f3a3e6c83f0f991f0e43387c28f83218c3e047bd90861ef23cfc84f0f3d1e0e42f8782812320ec048478190761e023bfc8390efd00e60138038805f20cc0174771803a1dc2025c027009501260138048808b02540224043812a010a023c095008d01160188044808700c402140478062011a048c8350121004e009809080230044048400f801e024200dc89b0035202e44b801a9007223400d48019166006a3ffc8af00351ff645b801a8ff322ac00d47f39126006a3e7c88900351f36440801a8f87229c00d47c19146006a3dec88500351e7e448801a8f07227c00d478190fa006a3bfc87b0035021e043801a810b021400d403f807e006a01ec03d003500e601c801a805f00bc00d47719062006a044c089003500ee01d801a80b31dc402c40078ee2001a03ec7c300f91b6e3f986da8d7b1fcc35e46bb8fe61aea369c7f30da51ba640186e88d73200c35c471990061c6237ec8030df91bd640186f48da3200c36846ed902a1bb23bec8150f3d1cc640a87308de72054379472f90261cba38ec8130e391be640986f88e73202c39c471590161c52058c80b01611d9e40d87fc875b206c1d6476390361f023a4c81b0ec51d1e4118aa68377208c0dd42518efa094236fc77d0dbd1d163be87668e171df438546ef8f9a1bba39dc7cd0f791b9e3fc86e68cdb200433647398ffe19b22bdc7cf0af50eb63bf83ac8e2b1e041d646ef8f060eb2155c74905551bb63a282aa8dd31d1c15542518e760942373c73904a106ee38a81ba81631bb405846df8dde02c203ec6e900f91b6e373807c80b31b7c02c46d98db2016235ec6db00b1001e35e80068d771aec00346b98d72001a4e4c03513912e0e01f8b8296f315a45bc43cf89e20f3a2d5c5710b552e0601f8b8081ef00cc07b429581320a52068c02101a1034e01080d283ab008c0ea41d78046075a07dc03301f503d601980f481f300cc07c41f9806a07e20fbc03503ed0ffe01b83fe87fb00dc1fe43cd804a0f32022c01f0089010e00f804281ab008406a44ab813612aa023c01f008d033e01080ce882700fc209440f807e103a208c03f08210f8601683e0809700e402544b1814612c2071c02901c5038601480e081cb00a4072429781420a5a0d4c09f0351012601c80488357027c0d54a11847e2842502c03f1409041e01d8106821300ec0844207807a081a101c03d0405042e01d810a87bb00b41ee41e5805607920d3c09f034d081601e820487c700b41f143df805a0f7a1f2c02d07c9078e01581e283c300ac0f04b6b88ee2daa1abc02d06ad2f46035835a979f10342dd4bcd88b617aa5e5c45b0c9e17aa5e4cacb16152f1e15a874f90161d3a3f4c81b0fd1206633a8819100d2f160c8831c97871834307806c978308b418d46e18dc201f25dfc25904712ef62538566977709ec13c82d6977314e434b4bb782be0ada36ec0590f861b725dac53d09ad2ece28a897a976315a44be46b58d6a001a3c4c8030f112ebe136826b05ad2eb6119831a8f0f20543c34bab83820c6a5d4c629174f0f9c2d84ba5944a2c3a5d1c67d0d11206640d88190d112e8612a831a973f14cc5944b9d8a5a2e6e315869293a3274403e4b99846a0c6a5cbc54b0d492e563808116972728ec3384b9187ae16424f3c3210636059c4f34b8f8c2217b2556c61f15591e36409878c971b16142c5856d07991f8640587e10b492e2e150837106152e260ff82ea970f0fcc5c2c671162213725adcb5b0fc12e0e2078497094219a25c0c37f14092dfe142823896fb14c42b3848509ad0d4e034806b06a5) (ReplayFast.packedGroup 6 0x322e63481d111b90f161e2841c990f00dc01984da98e31b340224c098ae21d9a4f1c9e315990cbe1978c090a3e145449584b5125d31662e1868298130cbc49c86ad181130ce2df8592985f06941ce4c09865e24dc49d8675100a28f41b28697153614b449684bb125d0eae2ba81eb0b4901ee03d85ec865f00041d5832e97eb147c4c349fd8b9a0f642ca43ab8a3e261c25a8bde865f00044df86ad0002248c47888b510ea26f419789870cea201c1d58bf513550eae00089bf065e000449189bd0cea201c5458805130e21d414d8325056e03144fe88f1190e22d456781c7038a186c17d868d06a630241d589b89813165c2c9865d0b9627041ee43ab8a3a1b643a385770d710cbe41d8001124626f426388b510ea0cbc25a84b313422654192829b0cea201c4028747151629dc56782b70a2e135c0e38c930756302260ec3eb09ad0cbe19288f1116a21d414d8675034a201c402880f10222a2c53b8a810f961b2456782b70ace0e6457480c108de0d7c1b08363041a0cbc08b86fb138a2df407d481b84da085209bc4f710350006000813706ca147c28a8c1d15362d62608c5930b2e17341ee4b59991625ea09bc001026e20ee25984b517d50cb631a83f116b22ac209bc4c706ca145460e8696800304dc00086ad124104de00081370d5a2614196852d0a6631c44cf432d86ca0c9443888ed11620a6c34b8827104a20b43a787490d920cb462a8b65056e0c2c1848397038e02a41488c108e6713dc41d41378536131c25a8c2f116221c44cf852d06ca0c9434b8827104a20b43a787490d922d9415b832d06120c2c6618397038e04cc09b82910e650cbe197832d0d6d30be35680008e670344378872f13c230bc112400180021a1435741558c12164203dc8150b25000603d80010fae260c0aa851113390556000807b0fae247c4c185010e6501ee00084c700f614b460e407b800232fc660891f137626746628ccb135e23a445684c7105a1b244128749104e2c743a7829b065a0d941928c5902aa0c2c184839716ca0adc03d8133026e071c10480d10d6630ca665c91f104e1d3c1928a5b16ca269c0e28cc98b7a186c2c94cc7936a15ac4d34cc5905a1b24661c365064a1fea660c7d7000132fe28084c7183a000265ec15b0acd00060008aa69977010420f4cb38c6232ca65cc46f0acd311e0fd82e2800300042968c47096a267265bc1f1135d0ffe020842107fe108a4ecc1f10ce627645f44c47988e000265ac4b31325311e29b85390a5a131c25a889d11b2311c48b4cb383a23032203c5c1080d1b8e2b7856d08ea277a1d3c29b056e0c2c18480c502fa1b8a000c001154e14b444e88d9122e25ec4ce8365074d00060008aa6995b184434640018a660004517c4bb122928b623a86b6800314dc29c8cad0a6628b400084bb11a9000628e85210a72140414d8c870cea201c5458749145e2b343868365074e000409d8b1a874f19d44038a8b074d32c60e382b8985719d40658807151630aa56bc6110b2d0cbe14d832f15ad317614d8c5c995f08642f64cad91a22254623898293fb19d44fe8c5484870ccc3448243061132ae300881298370a8460d4ca986ca329e19587fa994b230c007801300221f3a651c51f176532860bc80ad027512a625483ef0841327e0c185311389327650f82b6993700443de4c998152034264bc0110ffd21263a4830a8e0f1c1c4244c958a66322a649c0a709b1324631589ae991f12a42b34c8d8a6612cc4c8402189ce13d447e401f8042007c2448114991712ec4bc4c89815a1362643ca1f065932163868acc990717741124a718a8a29c2640c49309ad31fe2a28aaf156131f61e586d698f715bc2b686b498f314cc26c4c778aca108a609cc130816283263ac1c1046d31ce35c81790e2204ea638c4bb13250e9e1d38ace98df03340628acd0db2278436881eb008a084a62ec32518b931b61af895098d70f242654c69812a026410b457b84de09e410843a78cea201451e86970a6e14e434a8807151631543a48a43039a071c0e880230536147461e86dd138a1d9c319863704ea15ec1d383090566132a633cc3d13892fd60e88bf497fb0b645dd8bfd01ed28b625d89908e67209c3a7832d18aa0a6c516882d0d9220943a48a7d06ca0c9462c839706160c245b282b7052206c40628671027622b438887130d721ccc62f822498cb105c2b34c638792162a50cc13b14320892630c56b131d304628e8acd18221ce262fc5770e71317606587fb15220ada62dc22b0bd931661928c5783420e6262ac29b065e314e06682b698a3004c007803c989f178423685e6989b18246244c4b8082108a624c5bd0b25311e339880710222a2c3a486c902a931162b585f70bc130de0e88569165618dc61b4c0d8ad618cc606415585360d9419281549887074450f8b64988307442c54c1d905a1b244128749104e1d3c14d8365064a3072371c2750dc5055615b830b072e1fec1cc80a902aa0a4406886f50dc930fe31d85b08e8b1d144164c3d8a42147435b432d85360cb261dc08b040930e61b28a72986f161c4e284730d6d30d630280590fdd0ffe1d183fe9867089439986f69863238445286d6985f15dc3b34c2d83de07ac4e34c2b864a0ada258c5950b2209840f0447d88fa12c2614c10105c90cb61968c27839a0ad23c6c78d0f09))) (q (q (ReplayFast.packedGroup 6 0x69c0858bb7824e04940f6c67f1096010c43b836b1af5010e6ac8b41107e0ab40148027001a002c00480430f3e07b45db8c8f070a34ba647c2ad0012003400580430f3e07b45db8b41107e00a40138d1b1ac6323c3b088110012003400580430f3e0ab40c68d609ac70ab4004800d0016010c3cf81ed176e35645a0883f0052009c697c10b1a35323e1568009001a002c021879f03da2edc5a0883f0052009c68d81ed1ab2216c156806300c235dc6b14bb780c601840d38189030a35e20f6c009001a002c0f68d7d0012003400587ff0cea20144eb88110d9207b43698bb71afe356442d8009001a002c021879f0ffe212c33a880513ae204436481ed0da60d745db8d69101e1f2c53b880715162d0441f8299107220cc0308029004e007407381270336069c0c28b7d063a27141918c8f18791b4e4258b41107e0a640308029004e0b6407386d3024d2ede4258b41107e0a64014802706ce2ebc673839d01ce35920f6c84b1ab2216c006800b00121ffc33a880f0f96201453b89d7168220fc14c82ad176e215c42182f51a5e361c1b381ed05ad361e42582991ab2216c33a88071516309c40289d71ad220e4419801d18cd34be01480270a622df469784d8984f0cdc6134ae5866e2b9415a4d7f90960a646ac885b0cea201c545880510221b2453b88391066136464f8839003a158c61e8337191f2b8415a46df818a1b7a5dbcb41107e13cc429884b001200340058d7b06ce356442d87ff0cea20144eb8d69101e1f2c53b8b41107e0ab441c88330052009c17a8bb7193e27141f78c8f1a5e13725dbc2ad05ea0024006800b1af60d74263884b0ffe19d44038a8b05321bcc6c38d7f06722eda6c3c009001a002c6ac885b0ffe361633a880514ee360e26c85291b0312d43c14d7f9096356442d8675100e2a2c004800d0016010c3cf8b41107e0a640308029004e039c078812501a2069c0c282b706460c726bdc84b001a002c00487ff0cea2044364880513ae2d0441f8299055a0184014802705b2039c17a81250da7066c0d38189030a2b4a021c84b1ab2216c5a0883f053220e4419800d001600241af83251af6202c6bf84f509e61ffc42986750f36201c40688051022068c0d08a8b0e9a275c3648b65056e2fa416c8397014e08245d780d10de21bdc37086d3008612a26bfc009001a002c6bd8d7d99ba202a6bdcd7b0cea21bc006800b00121a9c28f88009af7212c192880715162d941af880513ae2fa440886c9072e08244214d6180c60184006800b00120c741ad86a71a652b4e425800d001600241cc8ad3064635826bcc31d1aef1a9c1ad4d7584660c826b9c4910b4535c628f88569adf08cc1c183209adb0cec1b58299104e20b43a7875b0d920ad416b82091ad70cec1cb4d6985320da407982d898a70ce46294d678a8a0fbc26b4d658336049a569c35f15a5358e42584d305320034005800901ce042c0c682d903260d7c6b0c31d0f3d1b8e41c8833003a162c37185869abf061c0854d5d8d5221da676c4b300352d06004800b001a212c5a087ff0cea201453b8d5d10ae33b42888d1f00353576006800b001212d43c184b310b6356e2948b0e96830024005800d16823546400888d801a002c0048d511119323e2988c8e96830024006800b1682006c6acc4b310ae003400580090a22347e25d87829683212c14c800d00160024676880b096a1e0c2948b411a3d33b642580ef034a0a6441c801d0196044c38187011516275c53b82b705b2339c26c84db0a3a148419b8cec9aaf18c437046cd8f0a1b3402280cb07990de61bc82d903021a5a6aac6751622136a20dc119083612aa6a9c6bd0ed53546006800b0012147c6a7c4b51015123e24783a5874a11226a6c0f309b1352e3398d498e8e2012696c0e7020234b25dcc3751771351e0b08d4582b60e626a1c125107d350619586889a7f074c69ec337056934ee1bb8bbb0d2934e611985ec9a6f0dac16b4d3589920ae2699c6750ffd34c60e88afe9a5f039c0cd81249a5b136442d4d2b834a1e6e1cc879b0eed34a62d885b70c8e080a693c56d0ade27823a9c1d107921d4c15c4d25903a1a22691c12f0256061c0d34d218c1617aa68fc6a710ed34761e583c313bd346e092867f024d34660c581a69a2f14cc4554af183a62bc230ac6150c2601b268ac1f10ae60b6c07886b89a2703741634395852209ec2bd8395038a344619182ca96a3136c3ddcb510b4d1c2e0f880ef07e6010439b87bb0f7e29943858761042a045c1c982dc9a1f173c21e4d0d876e125c2094d0b87f20fec4e34d09869e0d440364d0784be059c1ad4d0581de2422681c31d04ae0c82138c271036a088a5dfc31d063e0a0c5df4d018676074467fc7d50e9e33f62c28cfb8cd60ad267cc2ef143a0b8c059837f020d33de1c0831a99eb15bc14e873893bb072c4ee4b4d83ce2d321a0c34119e718043444cf18ade0a743b34cef85de0b8a676c0370d6e33a2675c5530cae1a92674c49103062712673c2d904ee0b6a672c0c1053e0ada671c011002600ea670c5411561337e31d85b299bb00a401684d099b70f6c59e4cd98136025421188cc99af15043494cd581963272669c9d509b1334613a89c4999f045c666c70b0f7d332e41387b909b131ee63d87468ea71d4c2654cc1806200d44508cbf83a2084a531c62514c5) (ReplayFast.packedGroup 6 0x2234006800b00122b043ff8675100a29dc6028043023a0f9c26d89eb01ce219c17282e7040210141bf8090823b134c021802d0052009c21b8439095a13f408e812501ce03fc6968c790122149c43b864b06fa1a924f5c58110c6010c26d8b7901ce27aa031c32300c635740058009001a2b4c63187ce9a8714f426c4c63911a215c006800b00122b043ff867510221b244078a81100a29dc6a180e718de318a6a1c04300c200a401382e506ba0dfc3fd81a71a8531be021800d00160024073810110de1f32031c0290056018c03082c906b53016014802b180a0034005800915821ffc33c880d14ca201c5458a431512223442b88430b02218c41c8833001a002c00e800903a235843f985c50f862cac51a83cb0786358c14f829d13c21ae436682bb066e0ce436c46cd8b02218c1e183cb03a220e4419801d01961b346378249042d358e2c0886303a220e4419801d0572309c0658c6e9ac3160443181d1107220cc00e83c9142a3104335856f0ada11d42658c53184e278a676c04306ba0e0462e884e95830024005800d0da635c4446c00d00160024560888c98ef14f434b488d801a002400587ff18ee1f34021802d004e069467684b310b619d4402880f14ee1f2c4468801096a1e0c29484d70ace0f9c2538cdd09fe0b9421b835d0f360c8c699c6610d1933b6004800d001633b4073800b001200346c24c77801600240068029004e31dc274885b0cea201453b811d024a039c6c14b7b8a52136208ec04300c204745bd81a698ef018401480271a45318e63c885a980b0b244234bb78ca6153c352417782ea05dc34b4b418cba1a92565cacb13952cbe143820490df069406581128b031604437802d005617242ca484b8d1229743ba474180c200242858be08b6b079c1754581801a002c004802d005200ac2cb85f30c362004339880714ba1a244e583230596211a242c29f0ecd10a610282ea883f272c40043c785c60bac08082f8830b09dc0c24189836e06bc15a418584d60e5a021c843001a002400581850f86010c423802900560b2c1918b4110962edc3ff88391066007433c880d100a20443f189d70d920e5c1cc8293052207c416b866b05ba169c2d28173090a124c0ad8188830b0614431802d005616f42ca4185968200340058009176e1ffc33a88110d9234cc1cc83970852092441c801d0346061423a86d8830b00340058009176e1ffc4258675100e290c40289d714ee2d0440886c91a660e64214839704920f1c3f985b5030a216c3de8291083e215c0d18741101a29940218833003a1b4437a8045019e132c2c083c3042607a435c4741909620e4419801d01de067458784db092206263708c04830b0624006800b001213b40c245b59682212c006800b0012062415282d901d203c441f84ed003512a6152876688530034004800b078e1fcc5a0884b176e1ffc0c4867510221b246998397051e201c544848503ce1ef410481f10b0a219c2b585c50ff218ec40c85b5100210a43058668883f2edc0c48043108e00a401584f3165d0f1e5a0800d001600245db87ff0cea20443648d33072e201c544841f090a09ac63184a9078e162c2c181af041215a40fc82950e3e1d02631c00d001600245db87ff1a662d0433a88110d920e5c149884289532d04006800b00122edc3ff867510221b246998397083e12141358399101a1d344038a89107200740ad86b70e7e12a414a88570412318a242c84b001a002c0048bb70ffe19d440289d71682010c4238be90f3e20646b0441f801a002c0048bb70ffe2d04425867510221b246998399072e20144eb880d0e9a201c5448043107220cc00e824902b611d436c8acd0e3231dc16e82d702e619ac15282a30d720efc2c381d5041a0a44211841f090a1b8263bc83908ea00745a0800d001600245db87ff0cea20443648d33072e09241cc815b0d6e1cfc406874d04d612a414a885704160f2463b4d6195a62002254c1a304d6068441c8833003a2b3435b86e10e7e0a5410584b30952216a699c0431a5f211c014802b1a21346e1f984aa96830024006800b10960d7c3cf80431682211a5dbc1890086211c014802b0cfe0b225a0cad31aa10626004800b001a010c423884b03120a843cf8ad3100233746b84ad3805200ac0f6c349059506260218847109600a4006800b001200ac0c4835f0f3e0b2c1a48d508313010c4238029001a002c004802b03121d6c3b08777102219d40f64189801a002c00481890eee29f4699800d00160024560c88d0da71ab440041ed90de0b2416582f306461fec3e6418990960b640738043108e00a4013800d0016002401582cb06460e640cd8127030b06943e640439096010c43b836b030a0624697882d0d921b4a0c4cd5910b6010c43b8d1b109506166ac885b008621dc299884b06d62d0441f8299107220cc0148027003a07b45db867510de13d427b885710a606143ac875f0eb62a2c39d8777104e351c26c8d670a3a2b9434c80e701e61adc09289c503362b020c2c84b05322d0441f81ed008621dc0c4836b00c200a401382d901ce04940cd81a7030a34bc41686c915a534be4258d5910b6010c55f8876976f212c02188771ab22edc42d4d1b8eb6323e4138abe976f201451e8abe8313323c0c48b41107e009c0148193176d323e6ac8b41107e018401480270012)) (q (ReplayFast.packedGroup 6 0xfa419c00911091f1e0048aac8f6300245e1479580122dda3c1c009150d1d060048a0e8e0700244f4406d801201b230cc0090c311b3e14c8746808f024c41b80cb034a032408c8c3d0d9e011a1efc47f07bd1bbe27981268dc711dc22f458182ce0532226c255046d107e14c8a4a839319342dd411d87960f0c4ee4091944e0fe422686ee80c715a4021802b00c2018a032c4db09221362015ca13102600aa031cc2d138a084412486b680c307bc2bd85a48087073c015c1c913bd009e26581d1001a0f0c15c82bb0cd60a7c0b085850d72093c36c401d801200f401d82990536200c5b1879e801b072c14e82b8801703bc08940098b02218c021883910660034005801d0012018c015883f05e20bb43ff87cf0f7a074433c8807100a2a243b18a3d14ee1c0c43b802710d615ac69885f900c2202c25a84b30f062fac42d8b4516f61a5c2eb817f0a0e05646594061951216044318587023a03346028766804f0024006800b0b02218c0218063005620fc17687cf0f7a074417887ff0cf2201c5458acf0f3e2974013886700c20b7c4f5864f0b76126420f406180120034005858110c6010c031802b107e0bb43e787bd03a20bc43ff8679100e2a2c567879f1512009c43386e300c201942f98bcb0ea602443a08d4e8ea7194469c4741808600ac41f800d0012002c03182f10ffe160443187bd0cf2201c54582ed0f9e1c0c43b81d1159e1e7c40787cb100a28f44068a65107220cc00e816f01fe0524175831d0332079c191819b18fa084415d8291019a2fba032c58110c6074441c8833003a16142c5866b0ade15b425a8c27056a0ae442b83390796278a030c009001a002c2c088630086018c015883f05da1f3c3de81d105e21ffc33c880715162b3c3cf802710ce297403080650e820c740a7808d08be18ec20fc5eb0be6182c20f47418012003400587830e0621dc191852d0b02218c006800b0012010c031802b107e0bc43ff82ed0f9e1c0c43b87bd03a219e44038a8b056a19ac69885f3057602ac3c18acf100a28f43b188391066019434b869306de0db431485eb087e117c283848302be2fc2371c009001a002c2c088630086018c015883f05da1f3c3de81d105e21ffc33c880715162b3c3cf870310ee201451e806100ca149c3718be1063a1a4c1918629056a19ac69885f30bd6126c22f46e38a4e003400580090086018c015883f05e21ffc2c0886305da1f3c3de81d10cf2201c5458acf0f3e201453b880d14ca2a24371832305760ad425a866b10ae34c42c38d2d019a301417581e718f91b8e3a0831c8057069403180430056211c3718ad3109e31bc006800b00120bbc3ff867910221b241cc836510ee1c0e35486e3801a002c0048d508d9b180419e8688872b0634083402b8012003400583951016018c015810d055a0be4031468185262ba2236c3c90f621d4a1cac063055a043417c800d0012002c28f86d2823b16044318839003a290c54582b905760ce426583cb1581032619b81d3057500b61f980298a52135a013c009001a002c014880b00c6009c015c67f19b900a600680090016010c031802705e21f3417787cf1ab2216c2c088630f7a15a40658d2f0e061e543db87c70fbe1b340d287f302261a0426a85270a66168c43b862919da1a92013c58110c6003400580090f7a15a46ac885b0ffe19c440687e3100a29dc51388110d92203c5408a65100e2a2403180290056009c29485350f0612d442b811d0f9a0be40d2846d059613541918113022e2ba406480c30dc5009e2c08863001a002c00485691ab2216c3ff8671101a1f8c4028a77144e20443648a6500c6135c55a84d907f21fcc013880b096a1e0c016883f09e63372016c58110c6003400580090f7a15a441c88330052007408681a501da03ac17c85170a2630b42d28c7d072a1b5a013c00d0012002c3ff8671100a29dc6ac885b156a1fcc26b83e7101e1f2c4068a65100e2a240168027098e04743e684fd034a2ef421a468180c600b401384d70ace0f9c25384350d0210da29fc0ed0a7e136208ec58110c6003400580090f7a15a4031804305e20bb43ff87cf0ce234c40e88807146a2854545811c98fb0a4c0e782108dc716044318839106600741498291041a31f4371446d9ab2216c2c08863001a002c00487bd0ad219c440687e3100a29dc51388071512203c41c8833003a136c5bc85a301da03ac0f78c2d138a0f0c377877d0b0611b42eb844c8d9b0fcc1e48cba823b34bc23983c30d9a04746b14d2f8b02218c0e88a8915162cac51a82bb0572093c19c8c0498df0c946974c638ce2201451e8a52980b16044318839003a11cc560c3c3023a2b32446c2810641214e08282ea908703ac68545458a8a2ac23a9c1d10ea619ac50a455b8c561a52256c4a7051e19a2161c3bf0ada161a08ec833003a0a7c14e89e080c7018c427800b001200342ad87cf064a2b043ff858110c6310c4214063980a00b40148027001a002c004802b00c60b0c3e7811d0036214c3f9888d13d612b42018436911b0034005800915821ffc4468857008619c4172880f150231ba4f5c04306fe0df40484853801a002c0048ac10ffe223442b8679100e2a245218a8b13d50476031800b00120034015802905861f3c56087ff111a215c33a88071512290c545811d10a627ae6b08842823b) (ReplayFast.packedGroup 6 0x35ec4e881a50ace057c20d4d7b91d619c44028a3d18c9353e475811b11c619c416188bb034a20443648805147a011c31b86350c561a3c43c809308ea1abc34284e90c0a1fac377cc650dc113a6124824f073d0b0e023811b11c618ac47588c702021bbc463810111d6046c4718671100e2a2402386370c6a15a4049883709da13a446788d316122b24161824d187a353a377c671100e2a2c5448569013e0274049808100fe20dc04181270dde02fc65280c9117e07446988a35057611cc19c833b186935a612382948237046c5a742c38ce2201c5218c6b079219c44028a3d100e2a244638879013e0274049808100fe20dc04180bf024a0bb465288bf03a2031465882c30ade1a5c53a86b90a721b9267cc2ed0589319629c8b9f86de1a5a08dc8eb021e134c02386290d1e2e7c2e288cf09f214cc02386290ce2201451e8aa71536232c6b1836f021e14cc338880f0f96201453b88071512011c43c8093106e239c08d856b0c6232c42c285f9181a135c0d18c64973f23ac05180a10cd235a42f988e702362c0a02dc0a7056d011e02388eb0ce2201451e805a8f0315a42d2405b810201fc0418b9f0f01011e02383651196231c1ae88790126020403f88370106016c4698cf9104e1f543d7874f0f722d3c63c80e714ce0b9465282f1117622fc065851d004d33e6040807f01062f86358878191ae12ec3c04b4f9186235a02dc4b300b51e0646d86c58a5a1a4a02dc8c700fe12d425c84b700b61e0419081c105c60bac178810680bb12d446d404780ba238c2b486c511d6230c46b85330d32209c3ea87050e4e1d3c3dc8b1d156a168c2d283fb07f2079c46788d711c6011c1e788d2808f233c29988c70afa21e4049808100fe20dc04184c718f2039c2908be1143a13dc65288bb1aa203ac28e8063008d230e040807f010612ec25988db0a22234a02ec8c70afa017434a8827104a29f452e867111d635ec4778b4f13961a2428f88c306460cac46982ef18b20b1416388cb1672139c0f181bd19f12d3e2e18b4e9b0717d42b58b0b0b0a0c8c0e282c49aff06f40f14d7b9af61a526bec36b0ad207c45ad85a4918f35dc4638d7b904e29f43398d798d5a23aa463c8c700fe02040418d71157e2d7c46d4d7780fe020404188ef16c3145446d851f16c135c62968abc9ad3028c05086690c161aba647c7b9191d359629e8ab49ac7020c02f84b5097212dc22f8a0b0f01358634b8d5d82fe13626acc1c106413546076854709b1320624a8c8094e329dc51e8a709a9f21e4049836d06de2712697c1dd059534b61b686370d29343619e83969a130dac4f74ced8d2e1a4c566836d06de355a059c2c901661e52671c51111b533761248396996319c44ff858698f7052c18f4c058bea16125d3c7a709552cee29986c295972fe463b48438be62b2a377c09f013a0bb40964423853a32c2087c6ef11c62e9c2de810e83d30a8c0f48d36821f237c3388805147a14cc59d8807119e301453b86970d2609ec0bf8a8b10f2024c040807f106e020c6b384d7138a1b941f58423118e043c6528cf1117e1ae40e880a7053e0ae2211c879106e03c41688c7a821f237c3388805147a14cc59d8807119e3014521880d14ca1d3453b810f11a61a5c1ae880f1502039c17582e503ce0bb445f88bb1086010410a80bf07260462087c0e7013e02741e48d67099602fc0af8127117603bc076810f118e108c2378879012620dc34b869306ba09ec17589c503ce1adc637cc7d117d0aae35d82aa98a316c425b840e974f1bbc4718675100a28f453b85330d2618a42998ba709ad30162998cd28f6b1ed44024b3b8dde2cec2e288e2967714cc051809d08762c361f38b488ddf028c04e85330ce2201453b86ef10d6233c26b83e70b9610ea435ca7715691bbe2998671100a29dc58688bb17c2027c04e886b156a136459d88cf01ce133c3774bf182fe1b92586c671100a29dc5868be097df12ac2b34be180be135c59d83b307c52c36338880514ee28f443c8093010201fc41b8083097212d425b886b09b21e0446d80ed01d606b463b8b4504f6342a421c4d317c222ec58688790126020403f8837010612e425a84b711b61e0429e8c771a8606b426b836f06da210a586c4d3010201fc04188e3097212d425b8b0d11b61e0429e8c77157a0d745c488c697c3027c04e807f025e049c17684b902152f76195893c97af0d2418d4b2f85ce2cbc1724bcb846a17ba5e1c2c508ff0d141a3806c84c70b2416285930b2a05ac23f826300d92ef61c186550d492dde26184c1100505ee283817b02b22fc2569c7d50e9e33ec2c347d38bfe1f4a560c8c70022003c0098802955b158c3cd4a878d2a29d40bb826f1389298e4b18b73129d285601280230b15283e41e88b90db927ae2d985b1080207fc01f49e989520a8c35c49e780b21fbc301457f8afe33ea06cc0d901be053a44bc0bb112d278e45d80110026003c3e649dd85320b5a44fc2e305ce064c083443d887a343421c40e3816e038a442c2c9016e1e5243bc3a309ad21ae040807f010612d426b852911b5219e3468323073d00260048d0890c70024671485b8012298a30ac0090c29215e0048c50909f00245ee484780122f5a41fc00913cd021e00480869073002444f40858012021201dc009007502260048088807b002401e403f8012)))) (q (q (q (ReplayFast.packedGroup 6 0x12d44c487d31aef14544c947d389661f4c3548994965b0b1459682ca8fa712cc25c84b7003608d44c7856b096a26240e08675100a28f4403876314ba2a2417d88d511321a3c3a38d770c5218c43158633131a16cc48a87d3132619845f588d314a624b4698829f0bae05ea3e9c629096612e425b801b038208d44c7862b131a16ec2d985c5081e02344b489150c6212d40df88d5113221646028b0b0fa607441918697125a0d7418e80d9059535de347883b0d251f9e2b58b0b0bea1f9a66ec6570d4a127c2dd47f58d2a29d43fa4bc3849e3372023c0471785098e02382628013011c0044863808e218a42dc04710b518560238614909f011c4274847808e211a41fc047107d00460238010801f011c0074013808e004a3e3c0470f8d2e060238b808f63011c3d84783808e1e0a3a0c0470e8101260238048940b011c502406d808e01b230cc0470c31276e0f889da9ac7074c509824f05693576023807f001e004c008803f0b71326e321812d0b621014041416982d2344a602c56b1809325e1908167029d2f160238013192d2dbe023854f0aa22dba23fc04708fd2be6023834d06960c5403684570a1d1f6e023801319351d5602382e70b6e2be42d9472d832e2f121c8c1f10ad207442c387d10fb6275c396875505ae08441c882b49aa727a436c4d4f8d32349658f87809a370dac34c42378bde17ac14282369a170d7c4fd4d01850608da67ec499076a117a22cc01908b208e2679c10305d533a632c86a497cb06345f24cdb8ad22b2263ac5bd0b651f4e2b58b0b0bea18cc2c287d302c2092c35b8539138931be2e085b298a3050c18f471d8c5624d238bc71d0e2d30c610c85e0985b08042d9469b8ece209434d4c178c5635f2609caa7124d302e49382a112492fc64ad81d1121d2f9605c814c97c3011c007886296cb147c4bf4b5f8ad2160a588c53511d519b658b866d07f60fe43b089fa8877011c0088013001e200221cc439087611ec1f14af983262812578c28900ff011c03f4a93808e15545f28011001e2b0401e803b05d5101e2df84069167174c4594a498bf22bc2514c04702ca01b24f4c66b13d1010e0118042823b008c08e48f3806e342a477c2ad065d0006347800091d700d46164407880e304a46fc8651861233e30e8cda89170ea424546c18ae21b0242bc03719d120ce1408c74889b06fc2264395808e004400780130f850b0e52480a0814702e41ca40a1808e003c00980111065020e0238a9280ff004442b405f937e31e44c9404780be233c02388df0b9601fa040ca29182d01fe16188ef1af219d44028a3d058623bc05180a1010201fc0418b110cd21aa43148be111e5238e29a8d5c91af0bc409b48cb95162d92461c53109ad21ae00a81dd0f29024e19d8b3080bf35dc57c86ad11d62c44461841500be19c44028a3d01261a341a488cb06ca2a6c46b4093808e237c35688eb11861054040807f0106017c65280930b7a238c43588d791ae0ecc25983dc8127011c46f86ad11d62c4405180a1010201fc04185930cd207143148b4511b62d7c35688eb0ce2201453b880715162c442998c1d01262c1415a4b618a4a302a461c8c3008e237c5888590969f0bcc34148c3808e237c46185c911d5230e02388df0b7a230a463c38105c5230e46188d711c6231c435c5330cf221ac4024b3982020bb41734b11808e237c30d8d768ea301043a88b2481671e540598015165d2bde29b8ab0883b10742b08ab495c70cc43444a23865620624f5c36b13b927460738b7a91cf06fc0f148d386921a32463c8f30d5235da45fcd53068522ee11a85ec90f30cec6808d24906f12e4259810a8f572c445bd43cf86be2b8a02eca89151633f2023c3cf008e017220dc51511b50a561cc839f04da0a52023c04715f10f3e02388f30d521eac47742c3810201fc0418b6080bb23bc040807f0106145402e415d8ade06bc2c2412d8c86288a08dc6e1021f18dc34a82770f01024e2998a77147a21e40498837053e0a7454d869314e2136435c827b17e102761998cf2808f2d3c087811b021e0574467809d117614cc26980470c520b0c471862b0d5a0fcc47388ef0e561dcc654812c8587020c2e18c5082bb134c08780470c52231c0ae83cf0b8e12e44f5415d821e046e57b88d2813b231c08782f1013a046c471412d9ac6232a08dc6ad11de147c469809f89ea316204ec8c7021e0bc429986ad11de1eac2cd84d3013e0274040807f010613d459c83cf025e04b465288cf017e039c19d83f3117e13740e887b715160aea087c15d11ae14cc475811b11c619c440787cb008e18d431b880d14ca201453b810f0586106c2b38a3d13a22bf61b78a9a93a321e404986eb0f521bbe68d84d6883721e40498837034606843708acd09ae168463742c38ce2203c3e5880514ee32e40d288bb09ae0fcc46784f30a3a234a0aec8eb0236238c3388807151215a46a7858308e223ac08d88e30ce2204436482c3117606944038a891a9e284c570880f1502011c31b863510f2024c41b841b0a721a4403e86e1073a0e643a18acd052a057457e441b91d6046c471867110221b2416188bb034a201c5448d4f14262b844028a3d008e18dc31a8879012620dc20d86ef1599106e08d88e30ad223ac33888071512353c2c182c31176203c3e58a81008e18dc31a88790126) (ReplayFast.packedGroup 6 0x38244448dfa9c13130426180889113004c007888907c5381e28f89be9c0b0c4c7004deb816a37aa701cdcb1375380626084c3010d10b64b18939106a24821f2c42d08f60f926f6ccb11bed0d66034806b06b136fe21383af07c10c4e25a831293cb3084654481f903e3502189c313003236fc4f2858f1c0200440a481970a1e2dac22b8dec9c030a1c6ffc22f03852aae1c18385002127966df831300320eec1ab83e1084e2aac2e285cf032e00441c1822f01060d745e589e51bfd2aae5e5835d1b86143c0a483190022020c145838303862f640e285cf155537de48c89a3134a251c2ad8b1f16b936fe1898df70b9636fa6fec28b050617b26dfc31300320f8c1ab8df900d200540a6850f1bfa12ec2af4aab96da2aac6588dbe95572aac4de4dff96da149c6df85870fa227c451e880d0d2e19c44de4dbf9b7e26aa6fec015029a37ee350850e9bef00641f083dd0b1e11dc6fb8df9832e063c2874df78022020c14181c29beb0e241c380109bd705940a64709932a26cc3848976862712d400c8deb0626113c6f64a7b94f619c26f9c5710b4937be4c0857112fd0c4e189808f011a37bc1c64df18ce226d26f7cdeb0626023400c80151bca05340348ded8b960f726f5c313011e023400c801507c60d5c034814d1bca0e326f4c51f12f937962a7850e862712d41894de38b0e22cc49a8dd583a22472555c9b5134e26bc4dd855b155622ca6dfcb6d1bc616b46588c91992226d22d6c9a50c56268a189c0190626173c2e483e08627023c0468019002a0d746df85cb0b1e16f41ee806908ee2f2c6ea85ad0a4e152435788d30d1a03941c783230626070c0f382e105be1c5c6f289bd1a5624226f3cbf5137d16b66df85cb097619742d64ddf8ce226ba6eac5cb0a9e192425d85ac9b7f00641dd83e306ae0f840358bcb0b8a377c6df8dd503ca234c3574dd59baa149c5b6835d0626070c0f386af11a637646f2ca3f0ce226d46c689ae9bb3376449d4dbf80320d5c32e8dbe9bc71a5441387d514fa161c33889a69bc32d944d84ddf8a9e19246df4ddd996226a26edccb11355375e4d7891b1bae268a6ecc9bd124626ac6ebc1d11961375634686ae87230a641c84dd3937e14cc4c94dd18a66262a6e7c53313192db65b689a50ae2268a6e6c9bf136e36344d84dcb8a3e260a6e4c5331321371e2b58cb09b8b147c4bc4dc38a1e0c543464dc18532276a2d6c58f00320f7423b847b0a1e129418c84110b5a070a6dfc4b507c60f8423d8427094936f61a6806c9b7711ec1ee4db9828605ac18f4db78e6e033a4e4c9c905ad36d62f6860d0f62314623f8c509b67064c0c683209b630a1c1c74dab97261e02551c5cb154533ce0f78c078c5e16925e7c0111b552a4e1a4896490a70aa43a3476f8c9a1a921bdc76f06f504ce0998c068d3b15542a9807e84af0644190872d04ae08e2270c8530aa61a8434e8a9308170804175840b09c22f62429c4bf179e1a944298b89097a00f41754bcf870e0e2434f8bcf014212f40444295834a0cec14a4a87870e0e240094853820a2a1a205c85305d633cc543840b0075214e1c488529b5f0cec1cc4dad881a2e041be837f0141102e20585ba9b57003c00987fc9b532b9c14982168e331c6436c4da7820a0e245c484bd097e02126d2c45d046d30c6618831a979f07fc0088657179d368e009800f0022006a6d0c0a701f52a0e35489b0822b010433c8a83022935ae0208a4e9aaf0a5c5c14b5583ba0b22543c6570cb22f8238bc04b09f204aa237c3810d490f163198d5684cb11bc1e242098c562d520fcc6670cc209920ebc33b030a0e5c15a8ae5041207e438b81d6945b0cec3bb881d104e35ac1cc89cb04922a1c0ad8a2c9b3f17c412c88329b3b0bc40244bc186962f026cdc323064a2a744ae4d8d8c561b0c3594c158b6630542db4d8583ba165a08dc4b3023636144c94d8b8462004208dc4b3096a262408d89570d5226546c3c36518c535de339880715162b3a5edc5711a95146e339880513ae2dd21a8c5bb0b661704207434f8a360d3c1a88bda8a37365c42d868c823712cc25a898911aa226442c8675100e201452e8a3d0236262c6c389951b1a0c8c6bb835d06261a5453a86971b1618a42a189930d1217cc23a851b0bda263c2fe86330dad35de33a8807100a28f4259811b1316361c4ca8d8d064620343f18a5d097212dc00d88d510b235dc0a9834d02ce264c1908689046a06fc2f98475131e31242fe898d0d6e245431586b30d82156c34981ef10ad35de33a8805147a12cc08d898b1b0e12d44c484b9096e006c6cd8d8b1aed366e0df8229109d363625989951b1a12cc25a8989097212dc00d831b037e35dc30d8d929b33149c24f86930b7618ac4c64d9781be0b2a6bccd79132536562e082c29b27165c1ed8d918d1a363e1a6834b00d92f6e036885b17b51f4e0ff838e823712cc6c38995096a26243e98675100a28f440687e3100e29746c5899302360c8c18d8d8d86ba150641d86968237235444c885916161a244c785f30c0217fc28d85ed159a18a431d86950d2626340c185410235362e2598995096a262425c84b700362fac55e8a530d26250c1ae862906360c8441f834d131e053c315818d171226326c3c4b31b0e362635489929b0f12cc6c2c4b51af135ee1dd84d09af314544c447d38966)) (q (ReplayFast.packedGroup 6 0x30c2e5889b096a389271dc3f31c7539563158b289c7738ec33b4e5382fe271251dc62b14761eca728c36512a5393e7278ddf0ce226d44b982091321393e4028a3d0d26392c3158de09c9737b44db481f8d2e392c40f4e4d80fe2f841744e4b8c563772519ca331895392605f82ca817302e401d4c6d98da2592723c96106ca20f2722c9bd137226cc3388571101a1f8c3844e4392c6147c4aa4e3f832a38fa720cdc9137938fe0c6850e91132d0c4444147828e0bac0ca850e9c7b0d94351c53312ad0c3e35486a2844b0c3c185827304491a8e3518b718aa22dc2351c4b50d4538ee40687e3160d38e61f98b06976f24fc55a89488d47030c0b184c30d462edc71b865517ca380271bc01103ad1a8e25d84c30d462d025c3c1fb05d51a8e2e585bd0a9e149c3518b87063238dc4b089b512e626bc4c8894d07e615c41508b169c6f19c44028a770a3e38d64bf8979156a259a5c3c01103f60bac0738e35137626c44c98b8712e938d66e58675100a29dc26c8dc48d47153c35188008e331c640ea4e3386be2502718c15f14f538b6150894c9bd717ac14285ee996f261449c8ad5120d030e60580c298c30dac49e4c0b896a0d5c44d47458e8a0c225f2cd8b0bd9051e0c6814705d607040424b7182c62d02424cdeb05950d4e1af89da8517264c4d88ab512e905365b88c0a8187058c1dd828b096a12ec26183e307c20d5c034806b08ce17145b686af0d1a0c8c1a980c30a1e149c0a68e3103ce081c455882714fa377c338891f03e22532103c2eb05c60bb444b414d91e222d44d58965137a26cc4918987132a19c46ed8807100a1d9c2908a77055238b402140c3826205345f2808b02de021411d81ad018621241038e3103860714630891f196e2532630cb6d18c232c471440c385d60b940f382ed018638c671889b5135e26442998d8c9c6319c440688050fc628f471786b312ba373c61c4e2f931e207c54d40c391e221d44d589bd1366261c4ca89091b562de453d8d2b018609ec4794e2d87f2135a424c965137a254433882a106be21226afc12f10e6357c0954e2986ca256a6eec36512b9311e1b28962903f0d944af428b82c60eec25a84bb16820f8435485c505163804623881f0631311e5b68c4703f60bac40f8897135226ec49082ed1bb938460e889388517153c2a8828a8633258c4a7835f0631377649c81d11bb9207e6f6881f1bd137b628f8980903f17d445989f1101a207c338896099ab07446e34c6196da37b46ed4c118a66263a5f8cc6113152dbe4d6891d1b82252a581c83d0ce22034402874d147a29bc70f8a398ab6373a4ecc63d0bd9222635889568d47021c4444509853633521e8c2ed05910c664b1894f136226ec4ec892086270cbc4af895b12c625845f885f516050a2e21d8b6f0026004400787f90f8217d451c88a683130a846a54163896a0a2c189835d0a12062426181630b9a0f4470841638312065c0b1828b1bfa1424189835d1c4a17ac25180130b9238b20c4c1630516062418c85cb1c4914260b18c110d4614242f54c1183120e141c08163051637f42c7831306ba0eec26084c30632202c044803d007e200c22b81c918220e545e287bd13b629ec00e80bf194a270623f82ca851712d40c4816306260d741ab8df909860c6414585eb0d46128c009852707c2173c714428b8516270404343198a1e0c642f74e2d801e38420c4c4b5031138560bc86d69113003c0098e168313058c0c483130982172c4444dc389860212444ce2511120f720c4c31302c612d41ab8df9031238241ab801307c62226035823683130a2c2f54163862622240b181890d1a0d2c1a6806d08ee0f5c1e98dc30a4e1a8470a4189896a0622708c7fd0a4e38420c4c8890b920622715cb1f0ab5062618988890312058a714c7ff14e61ff2708c6970fae1ffa0c4c58f0afa062470885270982172c70ac4bb098616f43fe801b0ff21fcc10487c29c2338541ae83bb0986384428784c11c02382418a88010ffa1ffc40587710efe00bc3388a7b14fa02fc51682cb1949062670a83830312153c009800f03af385c21d418987020e0c70a835d0776130c7088e090a1e2b04009843b178a0c5440587f90ce2201c402881114f62a2c4eb86c9017e0b2c652829906762774604818903ad1e664de8977124626cc4ca890907e61e6433a4e1f92e224744d6898f1c3e240a713c9b7129e26c45ae89209c4b11dc1d883dc9c4725844de8001126d058e70a831302c638041c64e2192c224dc14d830a9c3f0fcc65d483d937a26d44b98991135e156c1f98b1f0d81007e00f883c82c712d435081629c3b130470dc4c31c33200470bc51f101538560468b6b1bf12126424880696370a6c58d4e138a3e24aa615c32f12c90e2e14d8c2a82c70c4c0b184c109863804042838a82c722242c7831307121304261803d007200ec70882e70a1e37ac0a6806902ce058c1ee8c11059610bc09382f8911312d44444e1196d60ec40444bf197e2249a38ec71d1265109e2138e0c93cb27945534e0d875e103a6fdc9b70c5626c2444c88906ae37ec6e186a1062613047064e0f935626e42b58dd89c1b12ec26188389c17209434b4e0580762cba6fdc3131bf6173c26083e09bf70eec26184c107c220043ff87f90f82171433889ff116522261ab8df9062638141c683571bf2) (ReplayFast.packedGroup 6 0xdd425d8c7b0d1211d42fe8db914d60fe442888cd182136e646a885916c131ee17e8c08982323ac1548c088b1b16340614bc5903e172c6158e230ce20cbc5b2c80d0fc6254c4ae895f0c5629ac589c4bb12ad207e330828c8ea339ac4de450d821625d217ac38507020e0c0078dbe8217147c4b3401b8b960a3406185970216077417a838307020e142618e0900350bd60618597021607740ef82f508fe1994240850d18220c8200dc01315820e545e287db0ff21fcc2b884bb00350bd6608831a8217030c2cb81c50b960a3440a8c7b03c200546e08b13028636e4190835d07020e145b884b505ea12ec08587170ea2207c3388e5d100e20343f18b650ae2302441e8299125238e44854dc181860c7c332814300da14342404c7b902a0a3412f81db18f633dc7048d391b7f0d741c1838515820e545e287db1b8232926ccc97507e6264a40fc81f135930467008238851b030c357828d0b2e234c5b7c65d0ccf20542f6444f86fe0df4008443188622dba146c6af0186165c0e288d3102a304449d89bd1b7e076c0de868d0cca19743338323069a107c03689510902113c6cc828c9b7f1abc061859711a620540f0825f18f613043fe4d9986fe0df45e74c118b963044361c9af136a25cc31584bb1b921b0c4c84c1181861abc2cb88d3102a36640ed81bd0d1a199432e8667069a01b4240844f051a0d7425d8675100a28f45378dcf0ab63042146c321051a05240084d998d5e234c06186af0b2e078412f868c9a73078412f8815063534661918c309a0f341c1904cd5801e2f1260bc6411a71302e22d863f0bd51b0e3618a6a976f19c44028a3d14ee1a4c3158411882225c25b7c94b126a0dac5b74b538c562d4a0e3c1c7053a07ac0dd471d8cea201453e8a3d0e392dde18e831f050608e23a8c9af1306247c4b98937129a241414c81f10ea1207e48e894b03e2207a38ec6950e3a2ddc2ad88e1114a219451689b096ef23944548869145a26da5b8c9b1124226ec4a78dc112712c4e12f835a960726bc36089b4872326bc48f8391134d28fe4d7891f134e2c4c49b4a0186ca31b24efc91303e22502424c5690f650e461c8894c803738ec00d40c38982030a41ec51f128116062c08848904315ac72f8b0a903f25c448e8d6b12051f3e51e8a770f3225dc4ca8ab513651e6640f8692894b24ac0e88912886319cc4028a3d16521a5c315847a885f2af44a34411956a263a1f2cabd12950f8e18b85ee87c3246c315891c86af0dac4a541e582920c820b1cdc7114e17d44314147936a269449a891d1296074420f4127893e128c2dd40c3824e12d473080c2824f1724061c4c3097612d40618e3702c60eec20883e307c20f941ab8dbf00d201ac233842f086203943cc8a010d1a0c8c3548c0b0cba2db40f28dd90f9e06b44108671100e20144078a8914ee2a043e584a5029238fc28783210a4e34640e08c03024e051c00f8a3f1bee39b423d8c171962160c7188a7b190e135c26c824d014e0fe44ef44a5896a12ec41084c301ca069c252482196da376448f89a7126e26bc4da8e4103a218ac5698820894b2db425d8dd90ce2201451e84a5125a1c7435844a5896a12ec338880d0fc6201c521880516da375c5b884a50a160c840e0883d01ce0bac0938df71cda2c0c56a81d111e92dc65b68dff1ce2079c6fb8b030d6637523e7c7ff0f9e1f043de8cd50ff12c0e658841f128d280625a8b7690c7384449047cd9376269c49b89b5067639d23ccc4b5082217141f04411897612d4208842f09f111ee1b589488823399c20884c3096a386425d84b50822172c71280c3179611ec6f38de11c9e39043388805147a392c31586b11cb911ee20884b51401104625a8e370986172c1ee806901ca0eec20887ff0072202c3e7803b010a29ec06581a7024e1f32208c4bb096a030c3468e370986172c1ee806901ca11ec712858f02c60eec5e586a90cba012c20885270a163464190822f03821e6409380e71c7e218c41e88050cea377c4b98991137a08244da483d8a4e28f453b84d9131e36644ca479985f20b8c3cc883d160619d44028a7706d62edc4a14411809612ec25a832309860394208850f094a052418b8dff1ce2069c0f3810b024e12ec2618799107a19d45b8880d0e9a1f8c70f86b3034a2402734c23506412e8623f8ba1138137de4a3836b1bed38de25a8e36947726ec4df89b1132626dc4ba86710ae228ea71bce6907c2173c71b4e759166270c5854e73937639544d84e71802207ec6ff4e6f9bd226a260bc98d122a263c60b89429cdb25fc4898981182e2502735c36b129939a62e48e369ccf163c6244dff9bfe004271bc0c311a62dde50086ae96e338dc3388b71100a079c51e81c30f862b645bb483d929a0dac41e4b718ce220343f186b316e2252271bc9b512962dc61b5879a94032dc406184c302c638745a0854f0a16280471b4e6598f22632731c20105c5397e4e18582818712d40618e5f1cc3173c1f04e5f8b92030a72ecdc51325396628f89b09caf0b2c16282f301c12dd64898941061f07c45ba40c3818616f41878e570186172c72c89bd1c8f12ec7234e59861e395c06185cb0776396472dc4bb0ce2201451e8a771c5e396c4a9895d12ae14cc55a4e5b86ca28e45534e59936625dc25d841d8ce2201453b880d0e9a26541f9841c9caf))) (q (q (ReplayFast.packedGroup 6 0x14e429b87210d2a18dc6338bc310251c8629c853706da1bb43728813039e092412786d1042e2ba402242fd821e056417e891b13461514522872113621afc539472190ca22944708a8914ba30144598b0b039e11c40b087d719d91bb629c8c668d7f0d746ee8a6d028610c63c188d285fb043c0ac8b6d0ba218ac21882fd165222f4441862b0ce636ac403880d100a1f8c51e86c10ab62b64248836d030601f439081f7036e1d9a17ecb6d082a0bf2302ca8914ba360a17ec62b055a14043398dab1652201c4068805101e20440f88a650fc628f454086c90d820bf43428605009e013404b8051012a02644628c69073e2d0c0e28323068623240f682c50eda02fc1768119141d18162ad84910fd207ac0f881ef0c56215c3988b430d7e1d9a17ec673100a28f440687e30d82201c40886c90c5636ac0f78b2905fa12d430246bf8d7e015c1118c4485fb156c0c18491151207ac0f881ef0c562c041ae87e9006a0ab428082fd138a025c04c88ed073e2d0c2fa83231862232217ec7e914ba1d9c35f82fb05fa2c2c62346bf8efa1cc437646058ce6201c544862b130a234445984710d7d10c60ac862b165206be25d8dd0821f05645b6810f0d0a06bc47288a910d226944d68935123a12d4029898080c32b1c15c405383a219cc4038a890b0e0f0c6988473101a1f8c532806110221b244028a3d151610c431a805306de1d92029c6e10fd618140298d63053e018a3b2cbc30c0a1fac3f686e10dba05dc38ec339073110c60e88673100e2a242c383c30ce620343f185a30b4a201451e880716521a542488183090a23aa0d7c15916da06bc48d8933134634c42fc84b512fe24cc48d89a303a219cc4028a3d100e2a2c5448865114a238438e863108621a5c1b78c0d019a0ce415d44318c6218cc29c84308e3b19cc4028a3d16521a540c1836d0a6e10c643288a511c2319a0d7c159096a19d440687e30d66201451e855b04ee18ac59486c10922299440387e915162a245b6850108622a940d788c1121624ac42b8b5d07560d9458087310efa1d9c376c6ed000a11242ef85e70bf209c20d7c2770306124401a8a49035e22f448986e100fa0dac5808acd0e42033400681f6835f292413b849119160d9469881d1035d10c65b684bb08611c263c583cc8d7f19cc4028a3d101a1f8c59485a30d2a215c1d187870799114e31a8c36886318ac43088dd123224c44c586711a962ca44068805053e29c42a387e30d661b041fc88ea86270744602410f82b22db4280871d0cea201c4068a890fd21f8c08788ed136226a44db8c47124239cc6fd89390d661b0443182fb06da29246988491035f215c2c385f70e621df41d182710892280a087c4b502b219d44038a8914ba2a2c218880d0fc606bc35981e70c562ca4280810f0fd21c741ae8b6d05c60bac17c81010626374458585f51a3110c65b689a5126a24744c08de3067607441dec4c9057506be4998adb1345043e33a8805147a20343f188070fd22974544871d16da37dc218836506ae11ec7138de3021e301434885f50d661b0458583a308e2092c0d78a070bc2124435f822286eb039c08b428d92ba18ac4af415986ea26f40ac858d0c360a346158765077910763cf8cac877b26cc49185cb12ee19e4402880d0fc630ac30d887511e216344dc85710d1a1994004848108a612ec2cb89950e12077453587fd096a18b40528987083a1f3c1de8b108f3f097c30881dd0012115c11b46c3968625521bac1590b1a186c14683750d861d962cb81df03ba08dc656845700111b0e36181590c360a342e58e468d87056430d828d0b96396a2a2c4bb1b9d0dd60ac861b051a16341ba832f12c225744af862b165214cc58943758c362dbc2cb42e981ce0b9a07ec0fd00750b565458a5d15c6285c2f989f682b70fcc16a8b3e82b3207c2c681590c12056c174859703be077411b845d09861ff2174c9bf12ca18242c6893b05360cc42cb89bd12760714525415b82b2182440f858d02b6165c0ef81dd046e117417484c30ffd0ba62c6815b02b218242cb81df103e077411b845d05d218240ee867306ca290431485ed1c021132174c4c30f3d056e40f81590c1216340ad89bb126e258414d833106ca0ba43a789f7142d0ba63b2882706121a5410c8b5682b7207c0ac86090b9616341ba815b0ce2201451e82e882b72134464896312a62574487892712ae056c3398805147a151453b880d0fc60fcc3d98b3f165216a43358573030223ac053833b19390dd619784b31c850d4e0f7881a85d32d0c0adc62910fa17b20accbc5103e172c1ba88f110ea22d44d989bd12ca26fc4dc892312ee0d4c25d8e45132a07bc3388807101a20144078a5d0e921f8c53b8a8114d618b40ad832b0d1211d42fe85d9061a056470a8b3e82b729744ca81ef03ce259445a887511e20d74195868908ea17f459f80e702fe0ba44e282ed0d6e24240af815b14a10d4e4d98923137a2544150835286eb172c1ba84bb14750dd640f85cb0d8619c42e5880d0fc60dd448d891d122218ac5358a2e86eb172c5b28805147a201c3a48a5d06ea26b425d898d168618c4319832b0d1211d42fe85d910a21a5c186854702b2237a428c63110ca22944708b6086eb2d944028a3d101a1f8c40383750976263c2998bb686eb297431586c10d66156c34980370922) (ReplayFast.packedGroup 6 0x19c4403880d100a203c4088a8914ba1f8c53b87cb0d921f6c43888b111da26c44d48963136e261458084bb1cba289c5a0835d072210544908cf30dce351c63386b70a6a06843d38bee872326c44c28a2713522c0447688b110e225d41c8828b07e61ecc1e485f90a6a169c13c8e310dad1f6e7218de9115e37b2216c42d13510076330801c8def0e0c41f8086803b12d400e42f5956a26c200ec0530d52014c43e801d0cea201c47386f70e9218f42618e190dda15442f68b4104320d741c48319029a390c1958308803b014c354887d0cea201c54588e71082050c02989c305ea130c2a8854f0c7a242c19185ed0466004c65287db0f82007441849c38dda0e14734490b80a60bd42a7855109861a8418d82330026075a17ac0531682382417a48e780a61aa4029863d18b6387243ec4b50cc2014c31e85ed1816270c43e80670dee030c47389f11216005437685510f2a2d046fa82f6921701242e880671a02242a4f8c87d00ce014c31e85ed11ce270c35480db07a219cc40289d713e2147c18c49f192fe2dd44aa490b80a62d045cb8bd30cca242a43ec0530c7a030c2e8887d00da316c35489f10bd5270e02986a90c7a270c034806703d617ac11a89f18986117470c48418186210403649c38186174443e806d00a618f41168db492370e145558013001e202a485c4fd0869024604889e090a7031408e458b8ef6156a1fbc5331a350eb62b48afe84532d0c546893c83f30eec2c541ef90a627820acc60d03dd014e0298159135608a40fc8965064626f41d6893b1886248a1d6c4b50452246c004805302b226cc0fc862101861994240843f08ce242c4dc82ad12ca0c8c4de89870ce22044364880d0fc6201c52189ab0ad222d443a88f112461b9c6798521187a2b3436c86f51386376c26587670552010c06783ad034a0fdc1cc83631389270e1e1876705520a9c4f041f98452246c0298159096a363c31084c109861ff40f7834903f108a6699891a83f324ec4d589b9137a19cc4038a8914922a2c43a88f1130e2c0429086d9127626ac45a88751246383c0e883c30992108c15c829f0d71076611481d903f1246e25a80531bcd0a0e141831c92230a6c3a347618ec20b72485c60b0186210440d48e1864a0e5a420c4571081026e04d809511aa0fcc21048518562132a04ec09d16c1210633284808ddb302c37680108def00646d246ed8c822f921c8c9a9136225d466d898483df115c5e541eb98a201b2030cc170021014e330805302b217441c880610dda12d44da89af0c561a4c4138b1d16061f5448f8d8d03d607bc4b089a7082a260c58089830c561a4c41587cb104e1ebc41488e9115a21b452d86e70a421af436c86f718320aa435c83c307ee132c0cf80ce8ddb1bb42598e408ddb258448f89a7130626bc4da862b0ad223a4456886d1afa2d0c4a68827105220b43ea874f163a1b9c3648b01106a2c0c3598cf3126e12440f38e410a722ce44e289050d6e0ca44044061896a014c4d78391136a18ac357891f02b21bb46c6869303d6209c3ea874f1306269c580891f11d222b443688d3126e28fc0e88a490786148456684c900c11bb602986ec872312d402981590ba21abc37680c310a2247c4d3839112c2296c40d89368723014c35781590ba2030c428881b126e0e4440f837d06fe302c66a4391923e269c0e88983135e25343a8839103e20a644ee8759151634d2376c4bb1c81067e02c86b70f52067a366c63507f6168a0cfc9c50956067a35fc1e705c50ef665589c30d99014e25a8052847b2ba406841af88fe1bb2087c09701320e72029c10f02b217440d780531236268c11e860b018621443388805147a1a5c1ae86bf065e207c4ae423d847a183422b84af0186120211ec9b112fe19c461c8807100a25745448a5d151628f434b835d0dda0c8c23f8689126615fc0e883bd0b0d014e0d78159021e1744357860b018621440298671100a28f411e478b8c161a3211ec69706ba207c71440538c16030c428841500a6244c3388805101e28f43e5823c8ecb003c3ed423d917a220c4208693156218dc28e852110361e2c197823d121e01b41a6868c80a7182c061885100a619c461c880512aa28f434b835d103d014e2b48671100e2034402880f15121f8c51e87cb154a1d94601805290a3182c43e40538d2e0d742b4860b0d0a174c61c805310a221f622b8867895e1202428c81b124e207e3768bc11b79206e004868c8f4b1e9425546ed863a0c6c0a1879e835f056408785d1035e1abc2a286ed0a6628ba376c673192a2044364860b0dda025c390c09910cd1bb620a86ed100e2a244098569101a1f8c3b28aa510221b24532872117851bb640687e30f9e15a43b2880715122a9429b86ec8fff14dc29c89c50a4a1ada3e7c1ef0c6e1e021e5c9850796160e23a85828f3f08b4036433f90221b2419f8d448bff2a242ff847116bd1d9601b80350b4d06be0ac81ae85fb0a4c686410f82b2174408782fd134a24743b28df1100a28f43cf8661154e234c4af479f900a28f44db89ad0d2618dc55888691152239420a8807101e2a243e58cab0a4a148c3c5c0590d6e1ea44e284ab02ee159a3c3c6b7117e315c4e2476d84aa239a3b2c2fd123a26b40ac89a510d222a447285d1082a19c440688051022299451e89f10d9214cc4c784b31302)) (q (ReplayFast.packedGroup 6 0x225e269811a88d30bec5004459811e11621d2c46907491b8e26f889687630ec4371479b86c606843cd4a3b812e02641cf48538c22164a048c0c50a3a358c0e5885300b22b343d18090945f0db431b8698944f21b445689af1306264449b89bd1c820a6c1928365154e209c41287b90e721d2463c85730aea38842908ca119122ffa50cc62f03ea37ca507c533173527ee3048c0a844b02a411249f98a3e24e24e1c51f120d1076308841d0b2508de356823692e31c3409d48e793f216a2247c94f061e248211bc4bb046d099623c859084c707741314237846e258c4d889930d5626fc6e98c47154e209c3ad87b909ae0fe41fd826512e2253a132c2370d5626c44c989bf188e2aec4ba848f11ce09924b8c8ed116221c415089fa891f08dc4c289b1116221c44b1850112720a6c35589bf1ba6311c5538827104a1ee439c87490a42017c2b98575163602b463942379bc225c435589c304ca042c11b8a0f12ae2594299848f144a20c2507c9c30d56147c4bc898712ce0d9455d42378c1216442c98e2503be077411b49f786d62aea4f8c1dd1419277e6f5844d0bdd270e08589710a3e270c27b8b4e938725543b082ef113d25c672186ab065d04de179813691cf0bbc09b889e8ec338cc4bc894111f6329c53f86c785421b1a132c6ab04c90e3627b868284cb12ec1c68de104ca258c4d489bf1ba615a45538827104a1ce460082a112720bbc4a7426584ca147c4b8426585de0bcc721851f04c90e3625d8de1071a1d844b189a9137e374c49c856911ce2a9a4b8cbf512aa25f44bc892b05360d942b48bf915350e366f084bb0a021d844b18871116223b44c289a9137e264c6e98c470ad22a9c41388250f721ce43a4851d00be135c15082a70552148407383f907f6253c5338a1d0d761ae414387130db20e34650832702de0c3410d86e48ec3042c721851f0d06261c72e8533154e209c3dc8e3509ee1d8244fc4c30982227c2e8879481c302d40b280e084cb26144c38e3311f6099453f8ca88ec326144c389790ec223ea485cdd3051516362c682ef0986130470281dd10d62d542cb80db10b5239e60088248217006c356810a916731e44c748af85ca03fc7264889839605c2409c963130a26fc48389390f83311c62e47bf879225da061c00f0185042e25a8de1096a006c3558de70216006c2e78975188e12ec55d8992821712d408547618a66279239bc0dd05e613d46af46658e6e03bc3b087be8ba306f401e410b803612ec2e78e4302160d9455d8dc48b0712d44bf448f9c5e18ac444448196761eca21ac9710c5625da1e5c9810c56261a1c8c3870d4909a66428ca082e30e5c1cc826902e2286217ac4710b050b562b48d4a84b3194c5e64251966e0b9a0ecc45b04b101861508d0a804f258c4a782a10e8d006e02986a9096a006c701401d83b226ba00dc01d00a6094435480270a4e153c2a8854b0ce2201453b801b0b9618241c880610026368c0078395156a1fca00dc0530d52006a013c053003a172c128802705aa006e330801a85ab18f43048bbd098217b460582350976370c6d1800f072a2b04338877f005e1fcc3de877107e607c440688051aaa1f8c4eb8a77156a060458385a90cd615d468a8bbb092a1b92128c0530d52014c128801d0b96152c29384b50ce2201453b850d1cba2ad46f041fb85d601fc0fd8e0084a3014c354805304a22d02132c95513be2fa44a0425186ba00742e5858d00a6198432e84b50ce2203440288110e9a1f8c53b86c90a1a0f2c16a8871116223b44d88963136e261449083190ae233cc1c483870876120c25d8e5d05ea0fcc6a3853504ca271435b8293043a2f0c573832704a10b5625a801d0cc20b542c685970982130c0ee8e1885ab007433888070b1a390c16a8e12879737f42f6844d0b2d0e463308c1682472a2452e87e90245007602986a9003a12d470141d9861e25320a3c32b14ba1d246a083090be632ba04dc09b1199030e00880130f81009e1c08b40803b0e4417d801d16da014c28086a90186149c2a586a1004e0ab425a8671100e2034402880f10222a2452e87e90fc629dc3e586c91806392c0a38871116226c44d4898513260f2c490852109b233cc51381630d6e394c3c341638bf2204a0a3ce6f024722cc58585f5180a0094238832302c2092c18d8acd04321e742f0848f0bc9009e02980c30a4e1aa400e8b6d096a19c4403880f1512290c54587cb1806392c0918871116226a44c28939079624840b184c9004d048e3388807151222bc6f440c380a61aa41c8801d16da17440a384b50ce212ec7258e6f00a620343f18a65100e2a2432e846f0d52030c43888b111da26c44c289930796253c49081f10b4e31f41fc8d4b13d2148436c40c394ba2a24029865d08de198406186651616301419181c5098613046c182cb1682385c17b81210246076455580db086a01b424c8480828f014c35484b51cde014c00e83910d52197425a846f028e19d44038a8916820d745b888af980a147c252487d853222020a3c9b7126a0cec0a348418b4e0b4c3a3483192ba255c55a8952872300745b680530d520e44293854b096a19c4403880d100a203c5448a5d14ee1f2c3ed8e5d180621c445889b11352258c4db8985079614843a384d7054e0aa41fc89210d721b9c36c4391803a014c3548b6d096a) (ReplayFast.packedGroup 6 0x7946ae43f792f2261c4a0853307ed0f8e40f861708ae1a341f1850e87ef2abc1fb49f78b6e2bc42d849e9893a12642d844a18b6612842db42658a1e0ee423b8264886b10d44b749c98ae217824b3c29917f10c5623f831508f2143a12ecba30d2d094e14b825304ba0c6a46bc8d70641242e00c84b091af130c11784c1010d0f2e1e5897e8daf21a445488e50dad1fb643088a111ba1b5a247c48f12c50a0e141831e8dd328f430146278d12392c2fa8de88c07180c23d86968c072e6c1f244619c561b0203dc4bb00f500ee01d803d05cd0aae1ae8d4e835f332c5cd407b8c0601ec0d784610d5a0aac4bf897d1302261435589871cda283c177860510490aae35581af00f61ab4230866f00a60bec28082ab0dd23782155c07b0d5a11840d7866f00a60bec6f082cd0a022db415686270a3e0aaa374cb6d0dd2147c43889bf1ba622c44db894f157e37ec5258c19104e20943dc87e90a3a135c2ef83f9089227a43d046e996de189c28f8871137e374c47688b1136e2afc60c85f90bee209c41287b909ae14841fc8d52855721c44df8dd3116226dc6fd8c19141e209c41287b90fd231e426b85e1015e0fe40dc82aa8c4f2dbc5b682ad0a3e21c44df8dd311da26dc6fd8a4b0d2630642fc85f7104e20943dc87e918f2135c29080af07f21b6456686e90f3a06e456e458d854a1ae2230c66f00a601ec2308159846a16346da863f0022052418f815908fd1186261866f00a61ab4230458d8c8208cc6da4461898227e40438085083906be35581ae87a718745c841eb8a3e253a0d7c66f00a601ec2c681af0b92189c3f983d3003207743a08069068e050c0f5831d045e0e3c04684611bf10f4e3f983d30fd91fce03381df0e811fb623f806d02862dda1e9c61d0b220f4c70d47c3895e10da0d7c66f00a601ec31385c90fda182460b859303ba1f0c0d784c11b860e3a3e1c3d707a6130c40187fd0fe627dc3e1466d88fe011c16381df01b601b2313c2ef098613042e482631c091636353866d0b1a0d24469885b0c4a189c0a181eb14da2efc117838f032e02341dc458d8cda0d24177858d04c6234c42d8143177d19b630888d280f701ec301c6ad1cb901ee5b086ab00f508de03f8be116c62b0203dc2370a3e19b430186ad0c5226fc2e48dfb0c1201ea388cd030471180e35582370c061ab441386b11c0d180e11b8b65046e1aac3d7866d14ae1c4428f86ad0f721d6c30147ed8b920552388c2370f5e295c355866d0a3e1ab43dc87af11da017c6e98907196e24842e480ed01d6135c43b83bb07f623ac0aa8dcc8c0723b44df8dd31216135c46b83fb07f21c444a742378cda19bc029897f12561ab44c286ab130e14cc11b88270d620f2c26087570986385a11bc6ab0c0618a41e5860913f6305c2f585ed154a130c11b46038d56261c356898506760bec28086b1104a20b452e87e90d92272c2928523122635b44a08b1d0f7214cc46888550afa2ad430189670526235c57488fa8c071b7402c87350fda1e8c30185711b1a1b04366827107f22b7248dc1a10acd200664588bc8e230a641b589c88def1bdc0a58d6e8def195411986f708ba17c2376c45b0ca6200233ec383123519b635686ed0cda1aac33e89a9130a264c6e98521136215a447688b110e226fc241866f00a6140428e84c313f237ec4db86931832209c412829d053e1ee43f487108cfb397428f867c93f3116c31f84c11416022233ec6ab17ea19b4337805312fe25f433e845b0c7e20065058e088cdb19b4376c9f9125519b635586ed135226144c98dd30a4226c42b489bf0cde014c33684c3144e209c50789b70eae13044004a278986261428e8569132623b445888710f5e1d3c3dc8cf50e72017c26b829f01ce0fe44f08acd0982200422782e505e203242648cb68ddb147c37647578d2e1a4c1ae8629107d1bb63558bf50cde014c4bc897f12fa15a433e87570982289c4128a5d139617cc2618e170dda08d41bf81e4944f2a6c358835d0c52130c41f880a8eaf25e44a0829917f22afa388c4d707f21ae43d086d9089217e42ef467d8796260419d86b10cfa2c2a336c9931362253c43888b111da374c1b582990cd9107621d851f154908de22e8235010903ce07980f1138d086e1508bfa80a708dc513893712c226bc4c1875700a6086c2b485710a3e269c4da841d1375086e4c889bd1c8226bc4c18365154e209441387b909ae31e4290882d0d9214041fc8749130622b4474886d0a3a1d9c15482a713c21ae45668711064e3284186823f04360e6c0d088f28eaf08dc5b88b1280170694363875700152dc611b8dca96df147c4d44b658d5a27e25b0c6ad1bc12d766118c7896af2c3c58c86c6969f1bc40674b3f837a08121c6c5cf07192cee0f38cee962f147c589c6a913752c463568e429607147c4db4adb8a3e10ea552c00f00262a92563c00f002600443f94aa58022202a546c6091bf929fe5fc8aa694b70fe458b4a27846e260c28f8237055a26ec280823712c21aa4513489f8976227a205c3870815095e0cb82568dbf0a7c36f49c985b203cc07889c88f0f043c3c343a7892a0e9a0cfcc03033d28563188c0c805728540154a51942a2e32525c3fb18fd102e32c840a84af022c12b4a4580d62e82520c57119e528fe2e28c9a94030bec68b46f78caa1bda0e3c575038d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201454487e913ae29dc3278643096a16f46ca8c750332079c4ee892b141a07741ad464f890612d44c08985112a234442a850112fa235c2fa856b114e0cf429186b700b21e8c1d28307140e33442f2464b8ce2201c5448b0110221b2440687e30dce351c02c87a90bf6290463345fb900a29dc29a86ef0aa1095612a82388b8f15c40c445bf87f6230a2a8c80f0f96201453b853509b205cc2b3454f81fe27fa2a5c0370066136c44c40658dc227840788064872300dc0198d5511310e0e3c388bf05220e5a1a8c3c9161229ec0e280bf03d90d161e48a7a84d30a646a540838976018425a808300f633a414384b500f61964045808f1c0216cc2e3834484cf2154468898512aa26044a0832b0cea0a844038805067e20643a489d70bf617f4185826905b1020e25a80830d5212ec72e4083896a1aa47018083096a1aa4030850106a20e0c32583911bc2147c269826711da21c44588963129e0a841af8675100e2014408874913ae29dc3648b7305b20c1c6a381f301e223cc581853103f71b8436d851d0e262b3465081fa8707134c42a88d1112a25fc4c289550c960e44719867506562ab4121857116c90d46030838306a1142e5248c3c849719c44038a4314ae0584566824f04962bfa1a8c64b0d490b4e4a08675100a29dc40687e3100e234442a876705460a9418388f31aaa0b4c2d343078a6a3532041c4b50d52134c047806119d206ac32c8387050e13041a88083004e19d4701408399d20a1c0478083025a1cca013c807100a29743ed8a27004d07ee1938397047e0c1a0ebc5bf13ed01862a8854f00c20044327800f096a1aa40eb41e580662d9a030c6ab096a152c3548e5d096a152c0f2850b0dee014c33884b50a4e152c28586f703ca014c354854f0aa214040308387100a29dc26c80e703f501862e982431cba390c6f08b03006e0fec1fc8671100e20144078a4313ae1f2c52b8c0300c1090e4bc898512aa25041958e330cea0a8419f8807100a204452e874913ae29dc364824306120c2c5f481b5191205c2030c061107b20f44a74b03962619c2285c6ab0a9612d428586a91cb9142e0f2854b096a142c02985270d522dbc5b88671100e20144078b1314ee1f2c6f084d918062c0c5218a570ae21d9c28f80af01ce099c4b18027054e0e1c47982e501da0bb44834b7190aa234444a89811bde25fc4aa89850cea2d96403880514ba29dc2928d410bfa17ec566876709ae0aa41538b6496df12d435481e50a96142c029852716de19d452dc8051bc22c0c2b8851f14b5048e46889811bde26144be86710246201a5b7c85511a222544c08def12fe24ac4c2833b0cea206440285fd0bf629dc2928acd0e8e135c14f829d16cb0fe44f0476192aa1d844c24b13900a29dc26b8e5c94bf19c452f87da94ab260c4c0895512fa26141958bc891af260c4c0897d179226120f2c8d7162629540f24b638d5226a2048c0911939079626181e491af153c2a58551068a3802285c3830a16235a5b0c6b706c2327a041c08b011e020c3b74b3596be35044d44297852e19a258cc23919ed2c4e2e2801a94d70e1c5c348019002230252dc963122224e2513c9b70ad626a2502c57314b527fe17682e493f318a45918920907326c44c9897514d626da40fc04b0249076e0ed85928fa719c44ff8b5e8f2b26a449c8d3112411cce326889b08ba103c0e482810cc217b2396c9b5134e17d44dd471183a224da328c0a305d5193e2a785510025189e59a85668b5f103c4fb44af8ca217c2251c14908030e140cb43f78d56017a1a2c0190022103c32c8bd8862b0bcc39941e58cb2021c20085b083570e0c67441998cae10242d841978116056202fc05f0a4e01ec2e186ad04fa066452a80110a9a05240cb81950e5a0c8473481e517120c8c0df81c10c5216dc1f38de70d26209452e81ab0c4e1a242f98c4884ff0dac4a7427d893e128c2d841998986017c26084bb107105663888320821309fc13e85b280bf01ec2e18109103e295402f808d0fa6128202fc15900f6170c40f8a5500321ab4084835d05f6020c227814909760fdc327840f04ca066423f8345062a119c257829700be16bc334405f86460ab40d685b30c52017a0ccc015063e06fc0cc8e568c9f0ab40d685c305f616c42db8629037a070418f832308fe0d1c233874100bf379c34a8827104a20b43dc8a5d0d92189c6e9899310e223b44588985129e248402f852109ae0e5c078829105261e1c56683f513c10fde40f8109089e1ab403d85c3010612ec0a4815907720c7c0e085b70b660f9c3148de70356147c1fb43b9877209760348bd082b3207c356807b0b8604241ae81590c7630fc11a88470c9e16cc1f385ed0286113c0f385f3063e0c8c25d8de71cba1e54299825c8f2b374c4a7893909ae2c644ee464f88b6193c505435b8982130c0fe408393ee020c50285b2821312ec35684c300f6170c084808d011e191425082c30b621024044883f03fe07045d5832102860c8c1f385c304a62e0c3e38de70356189c40b8a3d0a3e25e455f89408357374c4c9894f191e135a084c6ad098601ec2e1881f003229540f280110c760524681831d064206fc0e085b7081e04240ccc069077104261ad8cef0f2a0bcc08481ab03311e561c68794903f130c03d85c3098207f601e803f0b6d07962d981fd0382) (ReplayFast.packedGroup 6 0x75a1f1cabd12490ee60ef806c874b06f460a43838c362a8a1a3c3d909e2134405f8595038a0aea19fc4c709ea341452642df87da0fc44e342d9897a174416242d3994608ea159c51113090a3e2bc876684cf140426242658eda0b1212cc1950489092e375879109b2135c5b3800507f908ee11d8984848b156400d855e848719c44dd423b8a22267a0fdc29106c230ba0f5c5c10b2105a60f5816913f907ae06f81eb059605a60ee84b702d107ae0f5890903f608ec4a88069064611fc4b28c6d096612d41508995134227bc3ac8b570e92140c185423b81be0bbc55982c90b1e134211bc9a10a2a26fa0fdc4b501be01a45ef89bf001219fc16341eb809604ba0b4c4b90ff904be06f82f309ea05a409741d9896a01ea089c0bf03b2044c6668b7a83b3268425a805e83ab196c34641c386d634240bac75b145905ce0ba817305b106664c387bf135502863b783870141051e009800f00221fe2085c74f1661006e355801a81230ed4207401b8976006a041c61f0cd101862de85b080a70b34270401b896a006c085809100a619340ec801b0216018425a809100a61dbc260835d0c9a258404180a1129a0a8435489bb028e070c3ac8ac50b650246085801b0ba612d404185010d52075432989fb03b209640cc85f30cea201c52e8e5d012235047214091930a23b443888b11362258c4d489390ce2201453b880d0fc6201c5458a89101e15a414d83250121076622d8a0903b2226c41985b283ab0184041801b03aa12d43548123071210720eac501096a006c2e9810b0d52075472e8de103d6390c33a8807100a2044521874913ae29dc3648a57107a152c2df830705420d7c5b9810f1a8e0b640fa81fa83d7261412189551c660cac55641d5896a1aa4085801b010601843b7864d06ba13040e185b303ce390c33a880513ae2fa441e41c38c9a1714330840f0bda07240e08202812314840488ace8333116c329808d0be2130c22685811bc902863b7864d07120282085c01b0dda06641c284b50216020c20e419980c2006c091c63d0d49042e030801b02161a7c1f1410b80c2006c352806115f21e2a032cdf3136d00ee36c8acd0d7201940788ce6803712d4354801b1c05009e007803a8037066428f86750036018428080830d5212d40cc81231326009c4b181d50c921a941ae8483136e26c40858a5b0a3a14840f587f31c1208ec0ee826305be070a0f5c571100e1d9c15382a9100a244452e8a89116221c447689a90c9607ac59a8cb10bf21c620f5c8070fd20f0c0f580070f5217ea0f5c3c3000e1ad43d189c5074a087c3178a0283ab19d403080830d5212d400d81990246009c21d83890d4a197c31489b1136e042c4068a5b0fc6153c27e81d516d638fc17581e71be507564db89b10ae220e45108432824712d43548e5d0d52009c00d84b503aa07ac041864300c21a941c48d5d024612d452f41eb8ce2201c52e85bd0fb507560cc86a9004e006c04180610c861a941c4843b024612d40ea808300c2190c3528389087619d440886c9100e290c5448805101a120c1ae89b712c622c443888ed144e26a46a5829b05520a9c28e852112421b9c61e8acd0db207bc37a83c3114e132c2f980cf185e0a3c1488669138a129c2a841d5936e258c458887111da19c4403880d100a290c3a685c50b7a143451389a912422c243b389110a3a0f2437382a91c62132c36c80430dea1eb402080ce83331aa4013801b096a2154468889512f226144c08955033225fc6f785230a4a0cac33a881916ca17f45b08aac833312d404180610c861a941c48aa514aa048e63a81ff1c11009e00d82cd096a1aa404180610a0211bc1c086290cba190c3248237094605240cc801906420ee41a38413037e153c3a084fd024619d4024880d08721f8c28f8838803712d43548501004e006c0f58de10a3e07520f5c9551c66099a0eac963136e171c4a7401b896a1aa400d8e5c833305241c2831c8037009c354819903d61aa4013801b0332091428f89b71362092c2b88675100a29dc18385bf11da152c4038a4314ae2044364880d0fc61fa417d80610a0228644e287310efa07541ae826514f630f41d28e09178606b42f28a1104820e5a132c67510221b246a3880514ee16fc183880d0fc628644e286f30ae219d44038a4314ae201453b8d4b09520a8c14c88f31b6d092e041806108760524132424583d6147c33a880514ee152c4038a4314ae2044364880d0fc62a2472c8b6d05f6018447689b7135216fc1838b0114322714370850b04960acc32486a506ba351c1cb8787048a17e457f42b396da020c030843b070a27e435241d58c921a920ccc4b512fe37bc25a8981128219d440687e314320b4a013c4b50d52018428081990c861a941ae82670a3e258c4a782a10cea201401389d7158a31d20ccc4b50d52397425a86a90722392c25a8671100a275c19f80610c861a941c2835d010607542de8d9518ea35740cc851f03ce253c4ee893913e2080a0eac0610c861a941c282fb0106147c33888071486295c40886c9100a29dc4eb8a8906ba23b4513894f135210ec1838b010906351c3278cb1114e29ec1268c3d0d7a27143b581d5175e0e5c159834283ab1b7438d82a305320e0c0ea464f879228fc4ba433f80c2190c352838506ba12d40418985128219f433a833f100e)) (q (ReplayFast.packedGroup 6 0xa6c49d43d38b960f4a275c53d154d139e4968bf30a66006c49d44e181b60bb416344d5884a36ea266c3b90589130e3048c1e8983127c0ca8010892308d42c8843907622f2a23cc5cf0d05034e08b8119014e034a225c4a10b6e3054706890a887718fc320801087831ad41e086b6887317b424e85ee884312f425d841d8bda17c423c845e883708d41ff440592ce2af21ffc4bf097a02121f6c37d1ae904ae27a82f301ba04aa1c7c31f0636063c1c743958aaa00421b9c29916490d6e4d9895112460c3c4b24353846a0c7a19fc63706e61a52044c47919fa0cfa043c4c3098202160428089010e004219fc5e90b610c5626884b309fd0bf6323864500210b7629e899e85b710145ea42c18fae228a130c9570542250a0ebc2ed185106a63eb88aa830306f4101415b98ee28946a141478a7a2abc63b40f78d6a0e8c265407f8d2609ec34b403f8a7a2d4a01cc389002100be0a881a902d9009e2888986802730541db85b6802300e40a38bce801f004c008800f17c201fc017880315d6009c66a8147179e19e44028a3d04c100be0138cd50eca051c5e7867910221b2440289d7147a20343f180110026003c01f877f0ee200bc5f081f106d607a416e8d370cd60a9455e815b0d2a169c29384d5030218dc6d189c50db6138c35a86ff07da03dc56384e5101630bc1498c3c82b72ac431a84910b51051e354843b0036106a079c80513ae07c440687e30b4a19ac16d82d702fe15cc2d483ab14ee29940ad80ef01e223cc4f08c7106a5030e016811a816314f40bd84d70752112a01cc02719aa19d44028a3d0072004c008800f17c201fc55e869715d6200a01cc0130022003c299852d0161009e01384b301e5009e0088013001e009c6c080130022003c28a86d2804f009c5608da30022004c00780c3158e202c01c84f713c603545e7801b19c500e60088013001e202c01f803901862b1c2e78315087103ce0618ac70022004c007803f17c201fc50d84eb00f60b0427140c38026004400787bd05fa003c00880130966368c01f833f0186075c1ca83f30b92009c56086ab179e03cc58387e50e7635946c040f383e20fcc0098011001e1dfc3b8802f0cd615d42b885731a6e051c3ae875f0c1229943f1873b0b2616a426d8d67038a15ec079433f85fa12cc6d1833f13c61aac5e7802701aa2b020e1c29903850cfe2be86ab179e0bf40138ac10966368c356843b157e003c008801305fa12cc3558bcf004e2b0401c87650e6e35b4652431583ae01ec46d86ad0a3210ea013c6ab179e009c4f181a505fa2f8403f8a1d194a1ab421d84b31b460bac1ae8a9b184236ba17ec0130022003c40586ad15b5009e17880130022009a160c6ab0ab909860098011001e2a6c52980b19a3e368a02fc0b105a6017c409841d00f5008601089928417298c4b182a1129d044e1ae8b3a81d3236400d88f0813f14cc29489510036251201ec1ff0eaa0b8a010c9070042253a00fc0e9096a007c177816901d221cc2e18ab309ce027c35686ab17d635e411b81130eaa07fc25b803c82270bbc6778a6703fe039c42f80bf02261c0451e8a770d262ea426e41138226145436a890682271b5447f40e9803e1ab42e18ab305a603a4277831509820d6c0ff8c1481d3007c17786ad113e0b4a010c9bf1ba6008206ac53300432e9455f401f8d561384356801f18b20bcc01080b1920e24844a784b3137e06941b58dd3132629bc0778a9b0ee61c04413839d022e1d6c10582dc8043007c62c82f30a2a00840588beb134225144c488ff03fa2e9434b40b1896a1382010c4b309c1007e27086ad09ea139c27882c104c2133427884f5098e007c4a88923149a24244bb833f034a010408b870113ae1b1c4b281130595007e28a859b003e12d44a2401f8a46149427884e709ea131c156836b003e235444c8859122a00844b480410162158429b80d50eee0bf461782910ffd035602081a50e0a1d6c3cb811703d2108462583ff01d20e8c5fb40b1834a1a5c41387051c92046200fc36b157e14cc413882b105a1c143ad87b90f961b2400f8c03161e23d443f88f903d20bf460e86d90dea1ae406a82a501e2322405844cd920e24844a789bf1ba6264c4ba836b034a01040778a6f1729098627084e709e2170c0b484b7182a35fc0de825b04c22e0c69442c189c213c427381690b8619fc26682c104be217c6bf850380323052266c4e10cfe133416444fd875e34a2270c6ab0d5a107616984bb083a0fdc251c6ad05a511a655e8942883b1ab420e83150ec2270c3b084331cba381c2998a9b104e1ee4587883c883b05a42e186ad1bce397421985331536209c41287b914ba135c1f38c3f083a1f6c513821b12c5107620e8bdd129d116e1ae831b086510764a08947129624fc4a7841d07922082219cc6d08d2318220ecbe3129d101e45b89be87e3265c4cf85f5133507f61b5894482d307f40ee8c4902d2196c030416987ce07f40ee8c490c3a186c2f985c304c60bcc17787410d56196c63a81e702d212cc2034169883a037c0b482cb138220ec19188ab104a20b452e86c90d120fc220ecde7083a017c169441d8866253c20e89928867147c3b041fd83fa10cc35684c105a510ce25b81fc883b241c6238664882711a45f441fd8d5a170c0fe84b909860b4a1f8c9071012258a0ebc0610c8a) (ReplayFast.packedGroup 6 0xc4c54c8c68859f0b3c47480e911821c0c476884318911c0e07488c1059e23a4027807300a201c4026806f19921fb40e88736859f0b3c377c6ad11d90b3e04980e91182013c039805100e2013403786d7059e1b1e19d884b14750b3e039807100de014402685f31866138a074c0e9003e23a2074c04f00a201bc0388073009a1b1c3f68093059e23b437786d70ce22f24407881106462a0436482c5017e025404b81191172043c06e82ed11a2231428c80e88d8f1bbc05f8095012e16f433a880f15021d0408c80db11710b3e37780bf009e01cc0288071009a01bc04986d70132025404b86c70fda15ac338880d101e20445328a810d92085408c88b90e060b1417688c5021e0b3c6a54703864628ea363c0bf012a025c33a880d101e1d3454081191172036c42d85970b260eec2e08cd881d30dac07445b787763362250c1c50e6d024e04c809311d2025436387028127007c049420f8a2a23242e388d88127024c1078c4d11b9083e460871b11da1b1c66f81e7041e0cec53287791475083e0e88099012a083a049c815038a1c6c47688c10d8e026404a809706761cdc1cf88e90eee1c9c3a7869d041e024c46481e7118a16cc25085b70cbe2e0468347378ce628c4634473390a618442c889df08ee206a38dc6ad11d21b1c04c80950e0719cc4068a65042a1bde0f38cde8d8f1b1c2e188e88d8f013c028806f00e201cc02685bd0fda19cc4068a65100231a40e286ed0d8e0b2a377c2cb0ddb0c8c3398a7914751b1e05f8095012e19dc403880f14862a0408c88b901ba234463585c511990cc65198676852b23bc112c5150036089452e852510ba2b8c23a86c71516285c126829b038a224c2f98c4913ce30244cc422580361a74363874915162974198829b0a2a267442e887b0a4a2b8c1a08b0b08ea147c35b86dd0db21cfc39a86f5056e08943398a7905291a76355869d00022f7a34ec0010d391b5603d82d28da727b40f888e68d8f145400080e88d3b006c11b468387fa1e341e6467f8ade0a9c3a3467d9cc622ba332c7cf0c6e0db45ad45ef889a023c1d845a3917612e224ec5a3136508de24e86ad046d12763568de684bb12dc25c823508be10e412e445f8bda17bc24e845e84bb097432fc31b06fe0df40084237896a08da32cc0ed01d6271a2cac59518dd06ae047808b048a06aa2cac3d9097206f42ca464f80360b4a31ac2f1071518166628aee8beb2bf45128d508ba3333c6a1412f85e604ba089c2ef0225168e31d85ec8aff0f0c2c3455383261b841e28cd6844b03440018224896312c42ca8591037a196c5a5454b80d618943814547984a112a089c6050fbe209435981130ab509e62d382790b45150e1768d12872b154c1ca453d81ce14263d5867689fb2e241ff44f595f60ffa25ec685097a145425a83f0897b147c25e44ed96422b0a147c2a3051d138e2fe85f50fd912fe2a38d60897b26042fa897c825f037427a812f1a4502e605c818d002902e605c818d002d104e55886351ae5064e2a18b9e81cb064c07243a788260e9c4aa4423837a0782209c4c71621100e29c891a874f1ab44b18515074d0f7655d8b4d032d0e9e25a8958871713d43414359892a09bc370434f869e077425c435588460ae415d8d1d0cd6093c69842d99882161c6e38c35049e15fa0d3c29f018a0ae20cbc5690a79054662a83a6807f15c401f414f81aa2f7a0a5c2cd0825051600c84fc828304940cb41298c9a17aa042c141010904960a280848207040c04240d781ae0212083c14b010902f605e8084816f02dc04240b5816a021205dc0bb010902960528084802f005c0a74015802a053a072c015020d038e4908d6b12e900be25984bf07fe12f41c582e705ca29ac2e883811bea1a74017888505b2038c1ee86a906b1038e20184ed09c500be1ff838b05ce07041728df5005e038c1c484bf00360e040a8835d03fe12cc25180e5034e0d54092812909da012a1aac01b06aa14244ce85111305142600d85090cea15c4402854b122224bc354855f8a2a24e21aac9811206157c4af40e38c2a10e2017c38b05ca0e2425f801b07020b9c1ff8a6b0d3a37d425e85d1096601a41aa82c507ba100c27184ed01c600ba1eeca0d07ba19842cb435587160b9c1728381097e12f42e8816b05921aa41aa458f8c1210e21c5c3ff097e006c082838b0702231c0e08c9717550e2e2aa83ff09660404435838b0966255400d851112b10e2e080838a8a9f29a4338438b89660e2c00d854e8717006c2c7838b0a2224ba2c7c01b0d52163a2aac4b309462c5c4c14509926626bc4bf89011b3614244ae44218aaa154c210464b933e14a44c9427f84fe26fa2b9c5731249191e0d289068c7f0e0441f461f956a25aa2fdc4b905a517a625982d28b1f2ecc4c244b98972163a2e3c4b507ed061e65c8bee8257012c09582f309ea2ccc0c388368b1f12dc04243d181ba0f420bac17513b915ee14c857a8b0315a43b38e0a8af70744516833b178d15d627884788ae70dac49d409f813e250a2afcc5d1269128e25984bb094510861ff8d8b0841157632986550021156625d82d28aa337d42068afa8a9f23ec28888fe8a97256428889548a7b0fcc3dd8ab48a1b1d743f18a650eb22a242b481f1160e074465f84191469142e41a8a91198513fe1b2895889ef31dc49644ef92ca))) (q (q (ReplayFast.packedGroup 6 0xf661ec843c871b0bcc372410f871a043a376c79d01c904861ec88230b9a10f409084d08db307c436d4297811e192414b40d39b521b6406946518702194454e46e581ba1b92375c0dd05da1b965aa84b88b5f023c04585ae8dc318841ea88668dbb12e425981ff0025048609080488db735c45908d3684b71aac02f408380ce020c12d87408db31bd408846d78a02264c325828b0052190c369c3e700c11b1e48386470082145c0694039870e00e235ecd8509711aee4918aef121d1ae61ce824709b91ade27984d08d6b24bc5eb89588d6326f44d58dab13651a9e4dd8b0b134d0aae17382e503ce0aaa34ec9911c8214a400d899c8cb3068c0d0897101c9187e4028a77101a1f8c2f8c84109b5170630f89988b6f0ce46a245ab976225fa2d4c31101c9166612080e4812737ec04b40318062024a026c031009a19622a9c031009a154a16cc04d05b10d56026803106a90d66026803106b115ee02680310af505d6018804d02e903de01880f68783013401883c085bf00c402682de81e700c402680f28163013401880b0849700c4026824a8b2b00c40268d1c8387013401881c28b1b013438c403b8062013401d41e5809a079228cc04d186907be01881ee813b0134018809c833f00c40cf44f5809a00c43fa41338062013409944e38062349a1e2c031009a0f1226ec04d117d05ee018804d02f5010e018804d00850476018804d0239018e026803100c500ae026803100551286026885688c301344794455809a30f2229c04d006228520a8c04d00620542206c04d0062114a1c8c031009a319a1c7c031009a2ff21bcc04d006232ca1bac031009a327a003c031000d0d1e01886ba868300c435a431380621ae2188c03113c10b8e018804d13890b76018804d0dc9090602680310dc10856018804d0dd5083e018804d0db501f6018804d00f904be02686bc824b013436e4059809a0162088c04d0db103a602686b681cb0134566409b809a23aa04ccb1f1091025e490894f136236643694095934e30144da407785ce039417140759c5a258201bc5f10936107201ac9611692255a019c04d00621d2415089cd11460dc460d8d3b06f212545fe807d015a1cd43b38b8b062209046414031806e22b40188077023500c64418037115a0e4401b88ad0ce6225404a88a5006a00c44068a650426071401988871982332428f88b08067026445a8033111e201451e8365012e1a5a019c09b111600c44078a81006603a40eb807481d30254452837d06fe004420682fd09e9026e01a880513ae026445a803315d9026644a801b0a22227203bc4d3006e0e44456407595a221fa01bc099009a03a444c8095114a1ab4458807700ea00cc41780370a6613743db87b914ba209c29186b10136228400f8525110e0d0435b833b0fe22c2c31c409b8d5a22c404a88a502d2221c34e83a70b8e026a074c6ad01d222c204ac12511621aa409788ad041e221c09288b1042a228401a8037116a025444783490ce620343f185ab195a22a204ac8b5042a22841078887012a226409288b1006e0bec1b2846111521ccc1ff865d03ba044210ac12f115a00d401b8b78841f083c45a801b113a025444c84b3112a146435488b0841f1a3c0978037006a22b45bc88a10d5e0ab404a88990cea20343f185ab11520cbc44785a90c5204fe1ff8235171d025e2968096813322d400d86a701322272097c1250d5a22c2092c095113203a628a80968137145444e40978976227204ac097113a025404cc5151161025604a86ad1159025e0198037003622d404b88ad0a662e1204bc59b03b102564ea8c8681270a8c2c6408589ae2622036c235045a049409f845500d901ce045808d0cbe0e3a038c6ad133901be16e899280a30ffc0de8592809f0214036404d917a01bc038804f00e60134028809311be026c4748099012a025c339880d101e20445328a810d9208540f381f1118a03a445c839d06ba0dd417540e98132026c474867310221b2404b839d00de01c40278073009a014404988df0132025404d88e9025e23b4339880d14ca08540f888c503ce2044364835d01d2230417682e2825f026c4748a2b013623a409788c10dda01bc038804f00e60134028809311be026404a809b11d208540f888c518d2071404b82c505960bb405f8a85117104be04b82ad025e20344088a650d92200430d8720825f026c33988e88223182456b8cad0bd611dc004409b81361bba087c04b025d03a619d8a3a813703a44608093013628ec087832306560d744648111118a0dac35588f08223291c67781bd040a023c140865e813703a43bb87970e4e1c14460806f00e2013c039804d00a2024c46f8099012a025c6348215038a079c0f888c505de287416480e7017e044445c838d1672026a074c2ad067628ec3bb8727100203a4472833b14761ddc39384c3038a31a2074c33b14761ddc3cb874f0e4e1a14037807100e6013402880930d8e17cc27180e918d207142db859881d317241a386d48127024c18988e88127024c027805100de01c4039804d041e1fb407481c5009e01cc0288071009a01bc36b8c690e4a2a2460286ee841f0c4c47486ab02d2230447886ad11da00041074313894203a2167c5c10b2a196c5a340e9809e01cc0288071009a01bc04986d701d2230438188ed06260b3c46e431383a2) (ReplayFast.packedGroup 6 0xc4c06883bf074625bc272898d0ff62ba426b829106e9067635689b10a2a044c72c858282d3268c0e8816919fe20740e38a8b100e1a2433a819c838f074467d8d3110f206764d786ad136105a64d18323067626c435689af1a621e2c5b6413b8a2a26c206dc0db0e8104ae5e18ae70759030614f8138814b06741b7858a81370c4c3d0409193d2024203dc3c9114d01c6205839480af15441ff402182761c3c171401f9ae224fa000c6ab137e008402b801f127200040ec406f832601fc171405f8a020b4a02bc6ab004201ec1598070804301bc355805f196a015c4d880211352029427889750d5626fc2998569065a134c6cc806f120e21c449081a50a66010439587c50e461c043c98cb90af604643d680eb01da057c04d80430425029635589bf0a66134c01089a900ae26c42b4806f10e2191c4908665018204ac3e487c50e4e2c7451e872b0d9a283c54d8afd0d2636642d089b705c6173c63e8731156624e46238a3d05f61d5c25b80a5044e071c230412b80de241c355892100ae26c432389bf0a66134c2b384a7025625d46cc80410e561c043c9811907da32ea095c06f0092015c4d880211352173c6878ab30776218c51a40c18a661f443ec8a3d0e561f2c57e83f30181015e02b8920812f0f14072405789661aac4df806f0c8e374c04b841500ae1f443ec8a3d0f9601fc63280c18ace32e40a2405790e200844d4806f120e012435589bf0c8e007c49c88631ba6264c04b84f1098e04ac0608a3d082a142c4b1869318ca05a402b805508a626dc11dc757097105a6632869300fe05142b387c90e9e309c15a83390222114c3c4851914a105162438120826f08543d440c18f8a1d2c2b38cb9184e0ad415c84a70672030468780e50776138c2c3412b882a19ac2fa812b0b0e16141dd84731a1e0ef4253862710ed04ae3e887d9147a29c43e5807f0ace32e4090c2410f49025e04b894f0b861b7204bc2cd00de096a049c4ed183501be25a809701260bc431a84b30d5626c401089a9137e264c03785cf07ba25d204bc0930b8618d2049c097012604842e7812a824324844a789b103e21aac4df8021135224e44f585cf0a1a25d204bc5c3012732d44a7838b05e624e414c80210d5609fc49089bf012612d44cf40938db22b2c36d89b10dee289a010c097096a1aac03880930c8e0f640108907132604844ba85c9137e04dc1778263003e2484597804101ce174209bc6ab012e024c1ec802109021aac03889bf07b2264c0498907127218144b18097004204846e989b105161ee44138a0f0e3226da04bc6ab07b2024c01089070b92048427d8ab3127204dc16940938d561724049894f0c6a1b5400f823a81271aac4df836b01261aac1ec8993024225d44df8169157626c2049c2cd0b920f6409086ab137e24e414c80931362112c25881e7028a1b6c2d7899f096a151a049c93905321aac4df836b059a0f64090859b012e024c31486090cce130a09bc6ab137e04dc4c243d98d5612ec03885110b8d0486090855909660486090816907b20b3c09043d98d5608ee19781d985a60fdc4b1413787ee1f041d34121824213c403d823a824304dc2e684791b3a0f6403d8120826f26c435589bf129e19bc09b8921127207c414c86db03b2267a337c6ab0041048616984f1024117a600d85e88b8f12cc4c2457b80822b4221ec43d0a2a044a2bac1670171150614f8746887b171c1d3801b065e007c0ec42c5808207ec162843c8947286423043ed817e35ea1dec66b053a0a7c2c380070e1103f607e82e6858b1bf416e41c38a5a053c5f64117867a13a440c41138d5601c2087c16707d9035e16382c50eda0c7c03980e102ca005400b80d680e3044c1d3832f038625ec03888ff05e6043a038c237022e265c3378071133e007c4cc8113074e245c42e89e5077a199412ec5370a72148c2928598822708dc3378071133e045c4cb8917022624bc251825d07e221e2251c117132e245c42e894503fa15ea12ec66f00e2044c0e1897b122e24bc08b8997133e21e42f9825c822708dc3378071133e070c4bd801f1332044c4cd854105de15d42514541846e070c4bd89450a8215d417984b311fe03544c44541846e19bc038899f003e266408985411335044e48b8117132e18ac0898d7d1289150611b801f038625ec251c4b3107612e44c48757144a17021c6ca3d0a81070e26384a282eb349434a4117822e1aac11b414f896625ea08bc85d0dde267c48b81170b921c0c0a78169125e05d40e1894482eb35b40ba869503ce18a463a414f9332128c2e48117122e1bbc4cf838d0c6a053c497470383fa070e31a851f12f5045e377899f0b92128c08b8169059e24bc36e81c28903172416786dc822f128c47f86ef022e1a3c4cc832f074e267c48b892f029e1c644cd84810be6272c40b8a3d141e1c0a240c9990dde267c08b892f122e1a3c19783a7029e1c644cd85710c562a8c4b584810e051c66304825c829f21744a281fd03e205d208bc6ef0d1e17240d2899f022e25140a787038966262208bc999122e1a3c33782ef156629641318b2f16d226245f580e700820fcc08b872b0e01128e37782d2838723fc4a2885d0386128c4c446ef8cde01c2122c08f01160912372c2dd0e3e07da2f8c7dd14ee17c21d2c3a50b2500fe1f9803e887b06945688da10231)) (q (ReplayFast.packedGroup 6 0x265c3388805147a201c52e8a8905da049c4ac809d133e0b4c26380dd0386360c42f8757133500ce176800909c21332001ca75054200cc001838e824f044c4ce809d06ca29cc089899d024e0c9c1b2868f10ba2fac29c85370ac619d44028811147a1b245a1839d04de053e1718455029d049e1b287d7155a2a9a056c2a106be201c40288110e92275c36483cf06120c2c1cc8397047e02b432c412380160b4a067c1110b2a1bd406740bf8342238c1cc409d8016328c04e400b801612e2050c4710799026e04d8448813b267c35489a080db0a7c1894021933615c44d08537133618ac34a8c4f0bce1b046f98277075211243be84a0801f33dc23782330729002e005899b035a044c4ce885d0236003c4cf8675100e201452e8a770a4a148c01084d909ae01b4344833d01ca028404e899681432a2442e856b0ece02bc18883a3114d0276089899d001e267c33a880714ba01b44e5892f0d120c8c69781dd099e037c3e3859680db2174089899d035a002c4cd811b0966003c4cf80210cea201453b80190be60fc455185c10b7a0e92010c675100e29742988535004219d440886c9100e1fa429285230ac6045c072872f04820274343806d073a0d64508817680db09ec036409d84262ab2010c5250656350455685230bfa0d840748374801f044c4ce811b0016266c35489a11076274c51e8a77141e1a5c26c899906ba07f40738b8880170284089899d0cea2044364880514ee267c089899d001e0d740058999023600844cb8569013a352c4ac829b054224bc4a2832b194e0e6455688ff033613642e084f305da039c448402190221b24403899f0042003c1ae812312b2089405f892f03ba0f4465388fe824708d42c78aaa817f2514089899d001e0d7400589990542276c48b409d822626740058999100e2974010800f046a2aac1c086530bda17cc34483ad13960c8c0e28b2d125d00864d0800f06ba0e2c177400f801e048c089899d0042265c00589990142267c3398805147a201c52e885d134217fc57b811b10762a6c3ab809d12b10286354883b05de201451e80a10d5226843058b270bd90286354823501422562010c00f02262674093816b12b2008449781dd017e267c13f822b9682164a05fc611017d05ae093800b0032044c4ce883f046a2e6473486550aba0c8c0b38db30c2a08b41ed82730b2e24bc0e28b3f083e0bac4a24127803202844ac883f173239a40b38615045a0f6c32e8154814302844d040bf83ba206c1ed8ad68143044c4ce82fb0ce6201451e84b3131213fc54d403782ce0052007c00f0c7a0282007c019006e06fc41f8959001e126c2f580bf0c321a2c6cb832c817f17cc4ac8113133a288c4cf400f801e02862598556801f20fc4ac8019006e0704118800b1332003c0ca82eb128a0a840c8818b02de06fc2938395131202842f583b100162664089899d0cea201c2cb8881132d02864ac82a1001626640d68113133a21742f980a1133e19d440c8a05100a0cd419989d714ee148c01d40a18456185c30c868b02d605b2005c019017e1934050876f006e070411881c90b66049c1ca840f084e002a050c35d017e193425980a106aa282c6cf889b0b650d5605f864d0032126420e840f076207042d9800b801610ac26840a1817e02844a28113133a07240f38679100a275c5f4835512b10e2e1c68804817f02fc1ae8113133a26841bdc675100a28f454d811a817f268405f894502260dec4ac899d0cea2014089899d147a2b0c08d437b8c7620fa05fcb8901ce044c4ce811b1076334a005c35512b202844a280bf02262674010892f01ba23fc005811a86ab193441f8a0b046a2aac2f6866113d109660c884008143028435086a9014201c42fd8b8903fe049c12c40fd86aa03f2050c6a9014207fc2fd40a18672256432186a918ea267c4cb832b05de201c52e8b0b1a82266c2f980a1039212640944355950e10242dd43398c8611ba196c021125d0bce06484cb08e20f0c0728313053e314a178c2991a9109ce23f83db0d7905ae514816b01be0d4c13942b785da29b407081ec852b197c13ac575064109ce497802112b108b63cf845e82fb0a6469d406d84e605da027c233045a01b4008845108b2013a0bbc5e10bc615dc235848d0dda112208ac0bf022905761b482e282af057415182d6815315d418d4021864a0a6c17d8113133a0a544d084ff0fae2d0c5538a7500420e641cb817706b21bc4177880715161d2415b81511636068c0d28c9880430c9414d87770eea1d3c3a482b706122c6c13a817d0152055c01042958226267433a8807052a1aa44cf42ef822619d44ce42d9899625ea067c4cb1c62033a15ccbe713750a4603e837a84ff17cc30a881901be3442136c569153e09e4372425b83ea0d9c16b417390221b2440289d706d205cc1cc421384da0e7a0ecc9990a8a2a9a0e3c66d0c4a234a0cec36b0fae2ab455e40d181a205a60ce89ae81a3287c0b484750be6268c0e888650ce60344403880513622a2451e8a77038e25fc0d381d10a420b642648354838f2194354868d13660c8c15a841f19f60a7414f858718ca12d44cc811b10762d1426c8c8100fe21dc02681e481a311d433988110d92201453b880715162a240e888650676180415a8cfb05760a7414f8587017e057c2ca83bb078204444bf84d10dea) (ReplayFast.packedGroup 6 0x6c5c48159017a019c11c831b02ce0192033c3811712006c0338065802e096419c405180ca0e041758051175633dc140838102820baa028c38100ca0bac02881c105020c5c0ac405187020c840b3806505d61f1c0bb8215072a2d04028421580ca29ac1ff417787020bac0bb81410512084e122846e82ef0e0419082eb003606f401b819104550506102864300c216f4237849f04ae3572032c3810036019413a831a80cb01941c0801b02060a1423784df0489040e0ac823900ce02e2032c381003602341178064811b36cc01b406580ca02342378103020a0502081c0650036040c33a880514ee35e4073801b16f6002a081c00100362f9a046c0010036039c293839517ce006c33a880514ee13646bc406580020e0400d800b13760234032846f020600dc11781c1072a0bac29e899282070e0408182eb02ee22340ac41778702040c175808d003605dc140831b032b059c00b80bc82ef0e04081806508de0234008849f00c210a2081c381003605dc032846f0036091408184b705a501960468381032a01941098159050a0c82109c01b0172019c0b38b7f19ed0196000862913760e0417581e715e2195c4d88b9300c9065604683810036065401bc31b006e0c820cac08d050a05063248010818b0a7c062408d8702006c046808b0282065414a846f0376196c32e859282830e04175814108de095c0c88d58828300041c082eb03ce26ec4db8629042605045c4854f1361084e3218019070230ec17541fd8002090a027c5ed009e17aa0fbc00113761e5423f8a9d19ee003c0b28233058e0814176865083db08543fb41878c8e061a0e5c0011659071e09985068387006c00540018d5a000209fc4bb027d06ee0df8254833b12d4005414f8036053a0bec2330ea602242574001887a00020bbc1590172019c0b38b1882d7070413a8baa82c31c34072414f8a2a002a09fc511001501be670806e824f06841b7839882470e9c4b04113846e26f2062c447088216a2051c56b101a1b9c40886c9100e1d8c5448805034a07ec1cc832901461d1c17f82a90626111c283852f0a560bd42cc40a38a26044204ec675100a28f40e886ba810b32f417a80e4804303a45d3400b8246028c4978127013a0bbc403880515122a2c51e8c650016266457b8d2d05c61cc406285690042174c0428113053a072c0dd8d63044d044e04e8113133a028c49782ef100a021442e8807147a319400589991a5a03142b48b79022e262457b82e314862a243a3829f06820e8c2c384b305620b6208bc48508c102160058999013a0bbc4028a3d14ee04fc34b86930b42045c042413f818a028c49782ef100e33c404e868f17d6044c4ce800b133203142b480a3125e0bbc4028a3d18ca34b457b82dd0e3e0b8c40886c913ae20343f1880715162a2442e80fb022e16dc34a85a1081a07dc4208ade822f079c0518113013a0d741e381fc81f715a46b1812b03a60a7c3488cb106820e8c550402180162664062809d014624bc1778805147a31946968af705c61cc440687e3100e1fa454481270d1e266c5cd8a490d6609c401040c58226027405182ef100a28f40058999101a1f8c09389590d1e265c0628beb01f61a541ae81fd022e266c09f82f90d7e1aca09fc10105d6079c35941178c220ffc41f865d092103ee04e8997018a1a3c5f5800b1332049c4ac86290c5604fc4cd40d7883617b2062c00b1332028c1778805147a049c4ac809d0d2e1a4c5cd835d0c52266c3ab860b0bda3484027831d1b1e11dc2a5400b8146049c4ac80d706ba045c06289970016131469c8cc8818b0274347811717d6262406b836b06da044c4ce80a3125e0bbc4028a3d18ca201c5458a4310ba03ec6698a7119e2090416e82f30dfa031406580f4801b30741a08a49001a072c0af8452822f027406b81fd06ba045c47f810109f9045e269809d01ae0dac1b680a3125e0bbc4028a3d18ca203c3e58a81100e2a2c42e81a5151e0b8c16e86fd01b203ee005897a81b321bc22a80fb066e339206bc09d014624bc1778805147a319440886c9024e256454d869514ea262431480d7128a045c47f800b10ba03644bd411782020ffc5c48dad15f503660d287fb073a0cdc137839081af0274051892f05de20144eb88110d92201c545829915ca28f40be8a9b131229d4632885d029d028e089899d13a6035c47f81a50226267404e885d147a31940b0836d0146267c33a880f10221f2c3648a8f022e090412e852519720392051c09d147a05841ae80d7024e256453680d90d2618a40b580a306ba049c4ac8a6d055a1ad41a4809d03fa035c1758bab050205dc5368a450472013c690416b82c20d74093895914da0ab435a80d702ee05ac0f641778016038206cca3d02c20d74093895914da0ab435a8349013a07f406b868f01b205dc00582b682ef2fac0b5c1bf07fd036616382e501c2063406c4161813a319406b88ff024e1a5c34a816b02c2267a0b5c1a50226267404e885d0cea2ab4408833d0d920e74137825c82c30694089899d055a1a1433a88110d920e741cc8359048e1da40b0834281af0ab404e80d7128a07f409186850016044c4ce8127013a21744bd8675100a204451e86c9157a14842b1851d0d72067206bc00b05a60bb40938959038e0bb40938959013a1a3c0b583490a86035a0b5c113133a)))) (q (q (q (ReplayFast.packedGroup 6 0x15ac05e829b01fa1d2418485d90d3503f608981230177209457740b78afa1aa40bf402b897a362425e8b63097a070c05b8a830d5226dc15981c307a203740e2802b1b8e13cc6bd40b7897a19c44038a89152a02dc3548906816f19c440787cb100a29dc40687e3100e070c5bd802901d602dc2fb85f9150614a428b80e5005a0fec1fc8c09033e18bc18881b70f0102de35489b681472744172408f8cae02ea038c511038500e6354803880af144406b4039801e00dc13f81c300e200e434f8057014602dc0bf84bd135208b44db896310e2289c4c989750bf217dc0478d4b07d60aa4153831101c7145c07240b785da0e2434f83870072070c3758d9504ce03f41708167016e102403040a38d3e00e41ae85f3014602ee03084970b7a1fcc14b407780ee02ec17340a3897a241c438803712c626dc0bf89a90386248433b80a30cfe2012038c0e300e233ac6748da70021038e13f800f006e17cc0e1828903ce080432186a501c631240bf84bd135226dc4b1892110e2289c2fc85f70ce6201c4028a4302da352c28b867f021a0f4415480cf130905b6339880f1502264c438851702da04442888bd50dea1b1c4ba416d8a4e2c32071c527038a0a2c07185b104fa0f9c260801105ca06440c582bf057a0edc143840f02da12f41e983b881c716f42e284bd01c50a2e176867d045a09f42de817f097a26a44db892112ea023c6e38419149d038e071890685130bac07382891326047c66985270c861a92144c22b09790a1e4c98b49023d0a162b88185180d0a062b8862d146d09fe354855f038509d659c828703ad09ce33585f0809f22ec02740158a02005200bc501002d09c6280846284bb140423241078a02155a005c1070015050e0a1800a8293052400542598a9a002a12bc5490015095622e800a848f115c0054087810e002a122c4bb001500ee335803a805700ac08f408f811e047a121c0190749038e071811e846f19d406b423387461a0a026c4890099009601285948047008c2c642318ce2040a117c671022508b632282da8457190c63a42278e0e04ea112c3af09a90856287800a842706942b384ad073d081619287448003000464841f780021ac20e4c0010d390706000831480eb000403a4035800200d20cac001198d05fe000872c803b000400e417d80021d420bbc0011c4105ae000831882cf000438b4165800232320b0c001152d056600084f882af000417b415580020be20a0c001123d04ee000886c827300044da412d80022532094c0010d5d047e00089ba821f00044b941038002264206bc001130502f600089368173000448240a98002269a028cc6500fe090200dc07f03c9003e02886a9001e019400d402b9b32023a00dc00100360ae400d800b0276174c338880715122a546bc85150ce2201453b853b10221b2440687e314ca201c54489a91242145c289802916f615a41fc8d4b015e018c015817f17861462044c1610271003e007863d0bda1aa400d8089038217ea046ca8b029e10b2044c00f02521aa409681c9076a12642f4840e801f006c307800f011a19840448cdf1066282204ac87700850236000801b0016014435485f3001e01943d8808d0571024607a83f9068e1bfa046c51502a6258c4d489930c9626c433887d30ad220141d68d4b14ee0aa443b847100862482032c6a90bd1003e00d800b0a2a0244330863d0f62003c4fa806902a618342f986a900a2006c4d4894f00ca02344d8406590e215a43398807100a204454489d70d9216145af8095127211fc03286a506ba055c5738767054a16542e340958ce621f4403409180d21ec40a985f30d52014400d800b0122025428a88711352264c4a789b10fa615a4338861f075a352c402881107f206cc1528a770d920c445bd847105a204ac07240958122006c00585150d5217cc31e863f0c1a1ec402889a9136215a40fb40918d5218f400d86610112282c2fd408f93262754014408d82fa1ca40084065872a1a845d6400f88de003c0878394807715b42b7803a80a318f43048051117612e4354864e80a318f430485eb00a2006c03285cb0b2617bc0aa40658c7a18242f5808d00ca01a4354808f0ce2201453b801b00161454145408f8036002c28a864a811b182431e80d70c7a02343528a8d0c1217ac028844d0b26165c2e584b31c49023631e842080d31aa4033c00100360ae2032c0610b7a0242028c60913b100de1c0801b006e022c02882eb14d60a0418d81950641014601b808f0702006c14a822f07fe00dc00d808f07020a541428212806f00041c08069063a0c8c01b801b00ca023410c816b00a202a44dd89a70e5a247c03386890c52207423787d5072a025410387108153006c1c0803700ca05ac46380e7001602a417686e308de19240088105098a142408d40a98002006c1c0803700ca05ac463808d037e039c17c80ff020237fc262811b0ce61924402846f14ee149c26c406980360e0401b806502d6231c04681bf01ce01440c680b91bfe01a40b28cdd138219242378527072a1b8c262811f09a20eec05486730f6a046a054c0010f99019e00089bb136a1f9c4d3406582b2040c054403780020e0417581e700a2006c0058065040a2db40e08bab006e0c84191819108de18a403389b5135e1a9c3f0881c80cf2db4339880d0fc6169409d40658702) (ReplayFast.packedGroup 6 0x774043401580f204e400a801b0282031c093814100b2035a063c0d70392016623a80c70e96148409d851f184e0162063ca3d0e8e175434940a583923062019c139002a05a42b88739104e2e740628b9a803701e409c803302d2000400d8827163a15c405485f31546043c25987b3020500ce019811f00f202a42f980a50177233c6c840a582460d3c05e832506ca0b3c66485bd038a12cc08186dd153603f40964097821e04ec0818c1d0a2604ca025c4670096313a040c4b3020500ce3478032803705945cd401580f202a400a808100360d3c09440158102050400d8113002a02e40d2866b027204ec2f980bd065e0a7414f8475012e05a4059883b014902ce191833b0d1a047a04bc0bd053204b403c80a9012e0202052c62b1736162c0528827104a20b41b687050e9e1fa436484e9073e02cc063811101ca0c4c39782410446110c2f340b38232083415d4097859e025a040c0150172069403c80d7010202f406580bb08ea02ca05dc24d049e2aa427440b38a3e04ec059408180f202a406b808103ba144404340b38a420162040c0790152005400d81390be631240b480d70172044c0d285f30a3e047c0408b050b150206089835d06ca05f405981228037155400d407782aa0b92033c0570385006e0e1801500f202a42f9805700ce02ec1a780bd053204b425c8d93003206f40aa8076802b01e405485f30036035c04080cd0386005428a811e802b02ec0e183810972364c0de81bf0d1a0bac190834d01fe0052066c01b01ae04fc25980cc827f006c06b8079015217cc55140cd8206020400d80d70226059403c80a90272043c104809702d102ee091829b069e02f204bc5bd0db9020600d80d700f202a40968299017a0d3c0338128803704fc00d404b8432363c18d40338d0a04a2017c2ed005d006e00d80710225006e086851f003602f403c811f039217cc0198827154e234c0914033823e072408185f30f72136446980e708ea047c0e484c70152048c03a8365154e0bb4019882d0a421b24054813b00b20f4c124824f02b2012c55b839a803701e408f81c9015217cc156829b024602043f586a9022611d4303801b012e20b4364856509d1025e0818c6515361a4c03f835d000205142de8c49082a090c69c401b85320a7c14d81230d52044c00d81c902061444201868d1b1e025c3dc88270d2600042de808707a6090a04bc29f053a0a6409d84d709b203d437d8341183a0fe4087816907ae07aa00dc1030f921f143dc8a3d14e212fc00d4081853207240818521053e047c03c813901020cdc1248097016f1aa4089409780a21dcc04b836f03420e6a04bc6f901ea0f145ae4051947a29c40284081827611d402cc0590fde181a00dc1030392006c26c4079812e02ec03c8139016e044c2be817f0bf217dc0408191053a0a7c0b688270f5e067c15782b1019a0094569419f8a420094265416d827611540b641918be615f40bf80bb0246234c05e418b848a040a0b6c6950c6604920b3c31f050606ea092cc6514ea0b8a040c123022615f409c835d02fa020409280bd06920bb41328bd6824b04ec14e829f06de0db41c886310a6e1a4c41287e90a42049407287350622088c2218a0281030dbc1b6835d098e048c2be813b0172038405e80cb053a0a7c22a852105c600943188537010103861a48bd714da03843b682ca81670adc059409780f2144403c8139016e044c2fc85f70ad604ec122810303921ce44138afd0a42025c3494135817a04ec34a8a7502ce18cc09a871d01c9059e63283c50d2902ee05b811301760724093c52d048902ee2f981390afa05fc05b8079017615ac093412f84b2095c008412794fe044a085c12d06e20bec10288aa81fb042c41340bb81fa044c000829b017a0bec03a8b430a22209c41687b90d920314089800102d2049c08982ed01760aaa080c13b02062ae429083f90b5102ee0738101017503f614d80bd05f601d4089851101fa209c41687b90d92031409782ed048a021c08181ff04a104be089812781721a34191880881fb2a9c062c245039102ee63c810280f3035c03c819c813304e40b480010132283a03cc57d02fe035c09c80b70bf217dc2f980bb01fa01e409340c18692150a03cc1130a5a0db434c88250ec6209c09181390276145c469812f017a1c4c28b856b00f233d4062873880f301e428380c10e71049e07e857d02fe035c05d8123016e044c29681390bf217dc2b5813b0be6049c2228693104e20943a787e90bce145c34688d3024a0c8c05e873504460a740d882b4824f03f40934135834606842cc41278afa05fc05b8113027217e42fb85f30a5a04ec28b868d01d20c8c171836f03421dec34c40fd827202dc08986330c6215f40bf80d70176048c2fc85f7027603f41b783c501c503f6089852d0be61a5c41686c911a604ec05e85b701d20b8c5828126817702dc08980bb016e044c1b2857d02fe04e42f9874901fa176c282868d06460c3207ec0b702260d94296813b027217dc2fc816d0d32209c3f487630e920bec2be817f0ad617cc2f3821f0442145c0e385070d1a03a41d08135060a0c0417180fd02ce120c004810f04ba1b820b6c7630a5a18c431985d70a2e03a417181350a0d059e2fb85f901d215ac184830b0bb6087c110813502660b8c1df83e90e2903f6089812306ca)) (q (ReplayFast.packedGroup 6 0x46c33a8807100a1d8c51e8a7714e201fc34b8693097e2ed426c82e305ba001433d83410f1e02bc1fe859d0ecd008608984d900521d8c54489ab10ea15ac6788767053e00844d9853b07f229241a083110f4e1e1404280a1095617dc0494021935621d42cd848b0a0e2924289851702f2022200fcb2b0281004e305840502c2168a002c005075205ea006c009033a003401f80b1033a12e408d86750146201451e8a770d8a294c5da86291ca20f9c1f98afb1bb90036259883b09720024006893b022625dc4ca8675100a008453b82350c162ad424e400d801a02a42598103001202f408784b9035a20ec0ce8013003e209c3dc8bb5156a0f9c0b486dd0cba2bea00fc4b30206067425c86c518ee1d5c1ae801500021b745c4866101ce05040598d4303a201743db4013827605f40968a9b02b6051c14c80f1104e20b41f5874f0d920c4c57285130b6e0442006c4b3097220ec0ce80090cea201451e875714a60d7408d8a771a86039c33d8bb507ce1b14314800d05d62bec0f3803b010210d41f0819701a1003633a880514e228f453b84bf00fe0b8c52986c5100e2a2c544801306ae007c217800d0ad61502058c32f0245020e0418a4901c5028e29681a8813b09dc0fb409990ea0e742db80e506b2090413581f6807f24ec0898965135619d41928807013a232a005c00b029210ea01dc935125224b401f8932804305644dc40138ae613da004c6a90042002400980b1112e026406e8349064600ec1768675100a204451e8a770d9206740518a53073226540cd8b7b01ce207a051c35d0172028c4ca8aa712ad00ee01080090026225c1a7846706920c8c219819d0cea201c40288110e9228f44eb8a770d92294c1cb8875135625444b28995054205cc18485171a9608fc01d40b18d5206740108009016e12cc20a834f08ce0d2419180130cea201c402880f102204cc3b18a3d14ee1f2c36480eb01aa174c0588965132a0d843cd80b9034a2df4090856681ab28f425980d5135625944dc856b0dc202e43a3843f0606141a06ac6c501aa18a434885c50c42084a0aec3650d461e620a9ca390f3102de25980b70042002423383490646004c25c81ad033a19d40a985d3100a29dc51e88070ec604cc075815d01631b141b280b109262ed44ab4153900a29dc51e81ad026603ac0a9815d92ca25dc4ca83610a5200a45bd8c1d07de01320a9c35d0d8a03541b2869117122cdc4ab4133900a204451e86c90ff603ae47e88f709d62422058c36f06da0d9417189570efa350c07580b0816f1aa40098021069212cc33a8805147a29dc05b819c80431e2c3548020820f0d745eb84328043041c0108af5038a03741a7876d09e6150c00984d1033a0eec099845b18c5041e0098897020d04ce4dc8dc71355041e010815d033a0d3c009868d03aa34cc2f986630c460b2c0e28d7f020e0eec2d98b6d0ce6024c57f8805017216b45304107809210dc08d883b161903563cc8e3d14a503061c28016817314a42968994816f10cc529817512a2356c4ca408192da262c01689a280431e2c354868d069e00842a1808080430d3c009868d0be602dc4d589b90ad62bfc0e28020816f12cc1a7868d0f0619842f980130972365c0e281bd0a062db457f8df6812726ac3e989b28043365c3c140138026008419183490125026606e816481271aa4091811306ca12cc08181c91536209c41687b90d92202405c83d105da12e426c81bd05d100863c5801300420f4406082ed0a860d3c259825f0206048c00986a9022606740b680e702bd008605c86a902260264049834f0152105435481130172069409c801302761a3431187830c42054c06f82cb0282078c3b680190966040c0e480210246075433180b680432a9c413882910561ee437387cb1972159c5be8020816f197c18f8bd702860d74138810713e6051a049c6a9022602e4049809986460d2409188090ee628f4577819c81270d3c34680818f06037c0e083b307bd004e00985d30d52182c089817d0102037409688d310361a342598075024605941918103039228040498827104a20b4078875b0f721d2436482d717160c241cc8397036a068c11f809702e102063548113017204b406a8080802702dc09684b302062afc41387d501aa02e406e8015069e02a409987830cc21a2c00984f315ea13440e281f88027040c054810f013212e400981bd1b2d04ce09c812d0966040c55f88250e92209c3dc875b01aa02e406e81c906d604ec469881b0d1a01d4091846702ca0c8c69b810f17160c2460e81b5043a04cc0ce417598c624220b6c36502b505961ea86b682bf35fc173415d8d1a037c3c14159935615ac0898673100e1d9c14f8a891492201453b8a8b14ba174c25c81ad023621d40ac89231a6207442f985f70b0e1a34191883b057621dc0af85a882b3101c4e589be82ab2c54491413f86ce057208cc1610bd9002e0a18119108e002a093c18f0429046612a85ea82130ddc31b81f502e903fe4a7803712c503f66c7831c819b063417540c78b7a018412982250cd1023e2de82fd00c230b41618e0d0812355a041c07f0aa5005600a8069022501e60ab82c680cf005403381128067020c211401b8b7a312411586430b2207741018061011e0424334842508f9005603c801b01ae00cc00a80bd015217cc2888c4900b3) (ReplayFast.packedGroup 6 0xf62988535100e2a244c389ab1602248c521856b10ea0ab404289770b8a015448482ed0079015640886c9101a261c4d5887500aa259437381fb0721015615688110d921a1417d801f06ba351c02a408587922c241a28e310366073c2b080ab0662033a041c245001200344c389ab137215ac40389510952201453b8a4310ea1a144ca8767051e09a4298806d054224ec1a4805105a204fc08384db01ee1db47244055834a1ae46954051900e290c40886c91a8e1474544856b0146137469580ce801b19c4006800900a214444be4051801a02cc00480510a222602028c511100a28f455e8aa70d2e0d744038a89001221544aa8941003e24ac2898082801b0034338403b86222d3c265400d80a202cc4028a3d001a26945cd89a2801b02142698805147a02cc028800916da015405b8799001a26b451788690a422a9c40687e31022201c166869718ca104c01d820f05ba0b8c49a87130dfe02e4678813d01f20e4436f81d30626030e1e18cb0810b201451e80b300a200245b68055016e1e6400689ad145e203c3e58a77100e0b344c788b30b7e2ad428e80848113137405f408598ca1d9c0a280af0ace06940f2400d901e1f2c2908805147a201c54482cd17361a5c3498c6510ca0d741e28085001a02244994085947a1a4c3188b9b10ca319403f852114ee2a244c680851cc902de33886e9100901564c08e5512fd01460288670807b00f404340518166015402889a5016e00244028a3d154e1a5c349807f18ca256c1ae8631003e0914498820f0dfe0b8c4028a77100e2a2c16688611316030c63c810d03ca069c48c81cd072102de3eb842e80a319c40598055016e091405988050b3601444c78a3d0d2601fc6328a71003101464038a4314ae14844028a3d154e29dc54480090d2e1a4c03f8c6506ba18c41e2820f05c61bfc02880c30ad60b3408680d1011224b2068cc791a9602bc07a40c3900e290c52b880514ee0b3403b892d017223f203bcc7901ce01da028c56b14ae007c48789570a3a014407280bb839e161205bc245016d02e64078a81100e2a2c06c40b78ce2201451e83e5101e1f2c29088071486295c4028a77147a2a242b5869300fe2af463284690c6231e4042c7670a3a02bc02881e5159206940a2856680ab02cc0048981048a19c4004897912fa1b2c4a08807100a203c5448a3d14ee1f2c553869315fa2a6c4aa835d003e24ac1e286310ad621542cd8a49010a135c48984a506f2371c02a84170465007e1a4801e816714b412280b281132c0404440b38a66263c5f8853310b200244bc898b0a7214dc05b84e70cea201c4028a8b0fd228f429080b316861a54351835d06da0b74120804b01ca34fc2fc80330786025a059c67510221b244038a890a66216429c85370c661a4405982e2816f00242998979131602e435180b71686209c53e8230816f14e429b863305c60d942998859016d02e6299898b0cea02e44028a3d0d2a0d745368143086102e629b85390c660b8c348853310b200244bc80b78cea201c4088a890d9202ce22a80a38bf22b9c2c240a18c2217b42f588151c4a2b5a04ec2271089014629985f900a2039204bca8914861d9c42885888127238c148827b0139001616e82e30ec62a2c5448cf11a7e03ec13680050065022652480e4810334ec27a406d8312259202ec39d1ad20e6201fc151168500ee004835d001a0d5a00fcbd701c21db467c401983da18e2006c1d701c10026354800d0706002400c80b109660064089803b033a14b4006801f02d21844087800902060fcc01681470f720d74413868d0eae2f041a681e1109d00ee2598019022600ec0918365001202f4192829b0272040c0e48a9b104e20943dc874902ee0c2410e8221012e067201dc0190226043c00f801902d2000425981390ae2040c5078827163a1eca010cdb305d50066354800d0c362a8c01080190012067461589d3147a29dc577895d0186254a010c00d0c362a8c0ce80210032002400684b30c3602e433a8805147a29dc01d805d007e186c34b868d0eae0d741a5834d1a72213a02ec03b0cea201451e80b9047626ca01dc675100a29dc51e80b9007610445ce803f92ee00b44ca403b8cea201453b8a3d100e2a2c05c89b310ca26b44b7898d18ca1b1431885130a2e307403f88df05ba0cdc01982b5038a364a019c29d00d9008600680090c3600640ce8021154624a2010c9330cf2201453b80c28033002400682cf119e33240e28019003e06746bb85bd12ca14b433a8805147a1a4c31485b30b62303c019401f801a186c05d4019801a186c467800912763644493836506f50036354800c802b2db46a540138622144c072400d802600340048c2a801b004c0068415001202c441d832f0075004e00684150012131c17d819d096612e441d81ad002624ec08988751356265433a8807100a203c4088a8b14ee1f2c3648029004226e4305868d11760c8c314863b087605540fb89b302de324c0c28460802720ec25c819d05f6003420a8009007602f405480150eae08d4412860b00261d8c5e58439025a10fc2278507026239a200ac009001a105417d883b007602a405e8015027200640b48b9b104e1f5400f40198012003420a82fb107600ec05e819d032a101409684b9003207fc11685c504ba16cc3708d8f03a900ee0ce84b9035a))) (q (q (ReplayFast.packedGroup 6 0x1160d2873d00b9009600f89b906ae19d44028a3d153609144c7401f848a007c0128571001a011403d89b2808b186c6648059038a19d44038805151628f4346832319f624ec2738c12803f091402280250ae2003401089b3004a15c40068045004221944c682cd0aee15e4335801f1b9e01cc499867519a6201c4028a8b147a29c457e807f009a0e440f2833700b5008630d80211991011612280250ae2007c006861b008a21d44a889b30cea332440381c515161474346832319f602b4549893a808b00940068051008a19d4219866b0c36201c4028749147a08a445585dd0d461a341918308808b186c4698675100e20145458a3d008a012e30d8cc9038a2c1467d404589ce0f8a012c245008a0094166801f001a265402589b300c6259443a861b124619d46a58807101a201440882a9054e1fa43f18a770d922904036807708c22d22036c5350a6202ac26d81e507220c9c3404063808a007c012804b1366265443a82cd001a186c036893b0cea201c406880510222a2c3f18a770d9216fc0318b4907f2248c520807705c60b740198c2708a901de58280be80c719d44028a770b7e201c40687e305f621d429a892314820a446a5829d053e045c1c88d55066e34ac0f2404b801a186c664802100b213bc6a54045848a0094166801f001a018c0418675100a28f403b8675100e290c52b880514ee28f4022807f17361a4c632898d1cca24cc3188d4b169202bc0f282e3053a032c07b40458cea201c5218a5710221b244028a3d101a1f8c53287e91516139c6e7862b0ab634b41ae8183009614cc48a85370a420b8c16e80e90d820eac368804481070094006806300e601ee3eb807782ba054a031c61b199201640e28675100e20145458a3d0042018c3498aa7006a18a4369406389ce2b3c3514021967a16f404381ff03b606fc57985b3011e2e040104025803e00940318077127626cc4a88675100a275c14c825b101a1f8c4038a8b10ea248c4ed8c2716460da4316839080ef018c33a880513ae0d6c039c00d00db186c469406392a219d44038a8b001a186c66481c500c624ec5828b3080c7234c0364025804a018c33a8805147a180c29c853710221b2440687e314ca201c545809d003e01cc49289490c5634b416e86d1121a1b041d58391008b0cdc61381cd05260a7c10b8ae905be0112039c67510221b244028a3d100e2a2c1b58ad90d2a24cc319829915ca0e42031c675100a28f433a8025001a186c03189490c56234c114406386d61a5440387670542234c1464051816e027c6e787d715b1009600f800d0c36332459e81c50776009433a8807100a28f44eb8a77048a2a2c5218c6500a22af4349807f08d224943188c7915aa069c0f2405198ca2a2c2998537013e139c1b584a905320dcc1c78694804b186c1228675100a28f4403802511a622aa012c5330ece234c130401f803e00244c3800d004a0f2c594803d8a662d62012c009130e16f433a880514ee0914043897915e614cc4e7401f8012261c4a08675100a28f455f8b58801b003400480d70a220034089801f000205a40ca81390012019c06b82450276040c0e480a5035e283c52580af104e20943dc87e90a3a135c4e485df07f206e404d401f807a00340ca81390012019c122859b022602a400480d70206007c05e8025080a01443db8825097e31e4349869700fe18c41ae820f00ee1bfc0a0810d01ea092c053846c80a314845448767012e0a7c08e8584803f040c08980a90012035c00f8827104a1f543dc87390fd2135c1f3805100f6043c2e28af3010d01461f381130012035c63c80af0b3604ec096807505460d2403d810f091617142f285df043218a45eb80731b6216e201ec00d0189009605e811302fa04b414c87670e8e1dd4412874b15ca147409a401f957a04b4553869702460d7400f400d801a08bc004800d130e14444038009001a261c4d589b90a4200f449d8a891492290c2b58cf1004900f6006803d137201441228807151200244c389ab13662c041568521148620142b58875132a1d9c66980af00c62594059867f034203b404980ce80c726cc004898716920fe466980af100a29dc2df8807151226ac58082ad0a422044364880d0fc6299443a868505f6248c0b1808900c5014601e8009001a09144038a89130e26e44d58b01055a148440886c9148620142b58875132a1d9c6698b49015e01444b282a71246015407280cf03de03b40fd83f5048101464d5856b100e1d9c05782ad130e21d434282fb0106254414782d100a100963b3829f004a132c1588dc6807b00344dc803d048a0212049c8110d92201c54485f915c2284a042c807151200244c389ab13662c0440886c9100a29dc2b58875132a14d42df80850166028c27380931492158c04c40a38012261c4028a77136616fc34282ad014502ce2b58085100a29dc2df88070ece20343f187e915120aa415380ab04f209b4171816308a902ae1fc84610626087c31787a115b9028e4038a89135626cc58088110d92201453b880d0fc621d4049812b1a8e13740728285048102164038767101a1f8c402827309520a3c2514083930e26ac00f835106fe0df44bb82fd0b8a0b0a02ac56b0bf202ea01ec00d1372002404182451246201c5448987135615ac4ca8767007a139c2908cf1053e29240e880251b8d) (ReplayFast.packedGroup 6 0x3c5138673100a001c01b86cf129d001e0008673011a201a002c0010251000e13a8b3f1671000635480090006015c0018009004e00240058675100a28f400380030002182c002852d14a61a4c1ae8629001a014402780fc801b0f4c05040058a26145c33a8805147a2bbc288895512fa24ac42a81930a5a1a4c03f8a5310221b2440687e3100e2a2c166800d12fe16ac670806f1a961bcc074829f01920cdc0028293047900361ae8675101e1f2c4028a3d101a29942e9859b0ea6006448984a5090629c4547801112f20e4c08285b50421002e001800900ae000c00480270006000430580090cea14444028a3d15de234c4aa40078006002402b80270cea201451e802480070004001804b000e0cbc09180090002000c005804b000e091433a88110d92201453b8a3d100e2a2c3058965124e1a8c4ab806300ee257451789550a4225744268957006a20c428e85bf07f2172c17182dd0066214c07481c51a79002e00080030016001c05880010006002c003832f029a10cc0008965127a19d44028a3d13ae34dc0f3800d12ba276c12d8abd0cea2044364805c801b18ec63a40078c161ccc006889a8007000400180a9000e02f400e804b02460a6c0898365003e16040b4401f80960164091400780060004010804b02460b340548113003e05a42b480c50046119c12283650d2e20ac3e5882702d204ec081873915722aec52582a9054e0fe400387a90956100c2b381a50d2e209c3dc81690276040c39c8ab909b20aa4153809080470004305881a8043000c054800901ae044c000860b0ba605f40968021017a0a6400e800b02460c9434b810b104e209441682190e9e1d2436481191662314c5728b8b09522222005c0010c160114000860b0016008a010c0030226000401d8123015200840b48569025a086c00ec0c500070004025803d185600f400480010006012c4b28059009a0d7401f801d0c5219040fb812f03ce081a00ec60b003900fe305803e809b26ac33888110d92201c54489b300962594026812b135621d430585d30d0a206c23382470a322d7c1dd8867033100fe03681f703ce182c40d8067003a091c093843a807b0004001804b001200f41b28e2906da0dbc4268955007e249c031895d0ad219d44028a3d101a1f8c4038a8908260b5416e83910066074c2bf403f86ca012c02d803e80cf182c40d801d048e10ec0668214807f182c0368b28807b0004025803d007e019c197867110221b244028a3d12b621340958a7518ca34b41c840678002012c3058675100a28f40338b4300db18a400e4067900a28f434b805b848a1a8a01fc03d0002000c025805b0cea201c4028a8b0e9228f4031893312ba0c9401f8aa680c7012c31d8059048a021c351803507ce2bea02dc0010096007c4ae8675100a28f40ec403d801200f453940598c1618ec2f5800d065d012e305800b004601161238bcb010d008e6c78353010d000e00085d300121a140018875130e26ac4a88675100a20444eb86c9008a26cc2b4804b08662594095814b061e07cc02682f10a3a008a026c1a306520e62011c0230a320eb2025c569007609a449d40458042018c61540038002174c004804d00ce016c2198003029a19d44028a3d100e08a4022804b00b21d9a02ec5370a7201f43a1856300b9016e00080670012013433a8805147a201c04e8c6500da016c23d836d06d615cc57b82dd128e15a41c8876703a6030c019405b8c161a54314805a80db25042d582691255019e026867510221b2440289d7147a00042e9859b00c610cc0a6822918ca13d45dd826f127a238449240638002182c31d805b9176021a026c001007619c44038805147a22ac0048021000200ec00184330ba60114025822900b214cc026876680b315a42cf851b128d01361228260809724f44ad884d0cea20144088109147a1b24092812b08a901164a4895d0ce20a8416088050a7228f44eb8080800725044bf823706d6201c4028811147a275c36489550d86228c1878ac3067e2ee424a80030482011201dc60b11a50086000801f8c1618ec00ecd21001b091c40d4001803e002406b8511003e0024033800d003a048c197811302460d9409c802102d200042b8855b104e20943f485e104420874010816906ca035c39c82a90a3a0914080402180b2332200ec01d003e04e4089800900ce035c09d800d00e602f40108169000209142b88103039202945078827104a292c3dc87e909ae177c1fc80330f4214742244021848a008200ec01f0096048c197801f0272044c00480d7009a209c025807518be048c006812d105a1b243dc875b0f5e05f409d861b055a050400e81e9079e2cf412283bb020607246a38b0f01e200ea025c00d003e04b4089804d104e1d6c3a7882500e602f44f58299028207c40b4804b0ecd013600f812d02262afc0c5401f803e0024013804d003e0024028c5111b0e2552026c01f0012009c00f8511003e002402683cb1689013600f852d009a003430d80090b7a2cf433a8805147a294c349835d0c5230b4063404d803e0024013801f0cea201451e8009004b14446b88940803f007c4dc80250fae09147174025848a009400f8009130226e4434800d0c36263c0108533135a234c49a86751692201c402881107f60fe45458a3d14ee1b24517807705ba24740198c270721)) (q (ReplayFast.packedGroup 5 0x340188613005e1852003c00b000e008c0388004800f002c00384b30039001e0048003001e001c01483db001600840028001006600440f8801b009200d42b8802501de1c2c5a8801f07ce172c3e140078006002400280010036055c00981c3000e00b400a800d002e059c06080b4802f070c18d831d047202d40458016802701ac0098018805f0054017400f801e0012018c64d0b45006e005800300120014007800100b600c4010822b0b7a06ac00d81810c3a00e40174031800a002c02d801d000600440078001006600d401d857103e219e4406880501e61f8c53b862d0c5e169c18382dd17b60fe4018400780f2001a00dc01b000d00e606d8006806f0b24003402f9382001a016c1cb000d00ae4358006805311fc0034019808e001a00ac0df000d004e0ef8006801b077400340098006001400780010386002c01d80350066013402d801d0cea201c40688050ece0a3c54487e314ee0a9401483070a2e0f9c25180210c8614a400c803b002216c402a85c5003e307400940038016003400180050012070c33b880514ee0142001c0050386002c0048003059e00da006c003001600140048053045619d40f3880513ae00f2004c00b001a000c002800900660a84007804d1a9500263398807100a29dc0298009038600745448011007200640078035009a229c3b38585055214a428b84710129000e004800b000a003c01a800d004200ec0e18011000600940278045101a2014407881114ca1f8c4eb8a7715021f2c3648a41061e005400f8041050200b4162851106c6144c28b80d2802b013c0128415006e12cc00e85290a7e2df409b80588007002c01080050386000c00a801f0cee20144eb8a77009600b4017801c802b000c00585cb007e001c001800b000a070c176802f04c6007429e8b2e8007002c00281c3007e00540018056802b001c339880514ee00640088021001e070c00e802b0a522dec28b87d3075a005443b8471015e010a017c02f000d000e003800307a100261568007800a01a400281c3000e0024321806107ce016c33a880514ee053c014801c80b7019400240378a22008a004c00504fe003c0058035004215c40048674800f001c00580268003000401b40598002061a02bc00100bd014600086d6809f0004323404d8002289a025c001091d011600081fc807f00040b5403d8002082a01dc00110e100d600089b6806700044a740278002047a012c001120d008e0008984804300044d8401f800225d200ec0011325006600089a880230004490400d8002258a004c0010011001e003800b829e0012004c807100a1d9c488829901fd001e002800104fe) (ReplayFast.packedGroup 2 0x580270036000c00281c30016009433b880514ee003c0008033000e356c00e4007800600140078001002a006c0058025000a00240018007059e046c25c8013003e00340008011006603bc0ab8115006d0056004801b07fe055c01540138972))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448728 : (runProg 6 (evenMask 217) (s2448728,get4 s2448728 0) p2448728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h46 h48 h52 h58 h59 h61 h84 h105 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2448728 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,Z942,Z1775,Z2771⟩,⟨⟨(R u71 Z302 71),Z3944,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1148 71),(R Z1952 u110 110),Z3098⟩,⟨⟨Z510,Z4026,Z510,Z510⟩,Z1436,Z2276,Z3432⟩,⟨⟨(R u7 Z704 7),Z4118,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1573,Z2560,Z3625⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3880,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1022,(R (R Z1824 u44 44) u52 52),(R u120 Z2793 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3965,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1229 57),(R u71 Z2003 71),(R u128 Z3247 128)⟩,⟨⟨Z567,(R Z4046 u84 84),Z567,Z567⟩,(R (R Z1480 u89 89) u125 125),(R u48 (R u46 Z2342 46) 48),Z3505⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4139,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1640,Z2613,Z3665⟩⟩,⟨⟨⟨Z161,(R Z3905 u84 84),Z161,Z161⟩,(R u6 Z1065 6),Z1860,(R u120 Z2836 120)⟩,⟨⟨Z424,Z3983,Z424,Z424⟩,Z1312,(R u121 (R u105 Z2107 105) 121),Z3331⟩,⟨⟨Z612,Z4066,Z612,Z612⟩,Z1499,Z2396,Z3547⟩,⟨(R u65 Z830 65),Z1699,Z2676,Z3735⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3925,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1102 70),(R Z1901 u69 69),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z469,Z4003,Z469,Z469⟩,Z1365,Z2214,Z3382⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4087,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u32 Z1536 32),(R u48 (R u46 Z2437 46) 48),Z3579⟩,⟨(R Z892 u84 84),Z1743,(R Z2722 u61 61),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,Z952,Z1784,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z310 71),Z3948,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1155 71),(R u7 Z1968 7),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z524,Z4031,Z524,Z524⟩,(R Z1450 u61 61),(R u105 Z2313 105),Z3437⟩,⟨⟨(R u71 Z720 71),Z4123,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1579,(R Z2566 u58 58),Z3635⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3884,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1035,Z1830,Z2806⟩,⟨⟨(R u1 Z373 1),Z3969,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1235 57),(R u48 Z2016 48),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z576,Z4051,Z576,Z576⟩,(R u32 Z1484 32),(R u48 Z2383 48),Z3512⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4151,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u1 Z1653 1),(R (R Z2619 u52 52) u59 59),Z3696⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3909,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u6 Z1073 6),(R Z1874 u5 5),(R u120 Z2840 120)⟩,⟨⟨Z434,Z3987,Z434,Z434⟩,(R (R Z1319 u89 89) u122 122),(R u46 Z2135 46),Z3339⟩,⟨⟨Z622,Z4071,Z622,Z622⟩,Z1514,Z2419,Z3559⟩,⟨Z849,Z1707,(R u120 Z2684 120),Z3760⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3929,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1113 7),(R u6 Z1912 6),(R u120 Z2908 120)⟩,⟨⟨Z477,Z4009,Z477,Z477⟩,(R Z1373 u123 123),Z2253,Z3388⟩,⟨⟨(R u70 Z673 70),Z4103,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1540 32),(R u57 Z2490 57),Z3598⟩,⟨Z900,Z1747,Z2729,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z973 u28 28) u52 52),Z1796,Z2784⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3952,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u32 Z1168 32),(R u7 Z1976 7),Z3231⟩,⟨⟨(R Z548 u28 28),(R Z4036 u84 84),(R Z548 u28 28),(R Z548 u28 28)⟩,(R Z1454 u61 61),(R u48 (R u46 Z2330 46) 48),Z3445⟩,⟨⟨(R u71 Z727 71),Z4129,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1589 32),(R (R Z2588 u113 113) u122 122),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3896,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1043,Z1841,Z2820⟩,⟨⟨(R Z391 u41 41),Z3975,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1277,(R Z2059 u112 112),Z3317⟩,⟨⟨Z580,Z4056,Z580,Z580⟩,Z1488,(R u48 Z2387 48),Z3519⟩,⟨⟨(R u1 Z798 1),Z4156,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1673 65),(R (R Z2641 u113 113) u123 123),Z3712⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3915,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1079,Z1881,Z2845⟩,⟨⟨Z443,Z3993,Z443,Z443⟩,Z1334,(R (R Z2169 u110 110) u122 122),Z3353⟩,⟨⟨(R Z632 u69 69),Z4076,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1526,Z2424,Z3568⟩,⟨Z860,Z1722,(R Z2697 u84 84),Z3775⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3935,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1122 7),(R u46 (R u6 Z1923 6) 46),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z490,Z4013,Z490,Z490⟩,Z1411,Z2263,Z3412⟩,⟨⟨(R u7 Z688 7),Z4108,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1547,(R u57 Z2499 57),Z3613⟩,⟨Z907,Z1752,(R (R Z2752 u113 113) u125 125),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1004,Z1803,Z2788⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3959,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1220 57),(R u71 Z1997 71),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z553 u28 28) u44 44),(R Z4041 u84 84),(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1468,(R u46 Z2335 46),Z3491⟩,⟨⟨Z735,Z4134,Z735,Z735⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2593 u122 122),Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3901,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1053 u69 69),Z1849,(R Z2829 u56 56)⟩,⟨⟨(R u65 Z405 65),Z3979,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1293 u28 28) u58 58),(R u121 (R u105 Z2100 105) 121),Z3321⟩,⟨⟨(R Z601 u5 5),Z4061,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1493 32),(R u48 Z2392 48),Z3531⟩,⟨⟨(R u1 Z809 1),Z4161,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u105 (R u65 Z1684 65) 105),(R Z2645 u123 123),Z3719⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3919,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1093 70),Z1890,Z2850⟩,⟨⟨Z457,Z3997,Z457,Z457⟩,(R (R Z1345 u28 28) u59 59),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3375⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4081,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R Z1531 u96 96),(R Z2430 u112 112),Z3574⟩,⟨Z876,Z1733,Z2704,Z3782⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3940,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1129 7),(R u70 Z1941 70),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z499,Z4020,Z499,Z499⟩,(R (R Z1427 u84 84) u96 96),(R Z2270 u112 112),Z3422⟩,⟨⟨(R u7 Z697 7),Z4113,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1553,(R u57 Z2506 57),Z3617⟩,⟨Z921,Z1760,Z2760,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z945 u84 84),Z1777,(R Z2776 u56 56)⟩,⟨⟨(R u71 Z303 71),(R Z3945 u84 84),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1150 71),Z1958,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z516,Z4027,Z516,Z516⟩,Z1440,(R u46 Z2280 46),Z3433⟩,⟨⟨(R u7 Z706 7),Z4120,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1575,(R (R Z2562 u52 52) u58 58),Z3629⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3881,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1025 u5 5),(R (R Z1825 u44 44) u52 52),(R u120 Z2794 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3966,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1231 57),(R u71 Z2004 71),Z3257⟩,⟨⟨Z569,(R Z4047 u84 84),Z569,Z569⟩,Z1481,(R u48 (R u46 Z2343 46) 48),Z3508⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4147,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u1 Z1644 1),(R (R Z2615 u52 52) u59 59),Z3670⟩⟩,⟨⟨⟨Z162,(R Z3906 u84 84),Z162,Z162⟩,(R u6 Z1067 6),Z1864,(R u120 Z2837 120)⟩,⟨⟨Z425,Z3984,Z425,Z425⟩,(R Z1316 u89 89),(R u121 (R u105 Z2109 105) 121),Z3333⟩,⟨⟨Z616,Z4067,Z616,Z616⟩,Z1506,Z2398,Z3550⟩,⟨(R (R Z840 u89 89) u113 113),Z1701,(R u120 Z2678 120),Z3756⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3926,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1103 70),(R Z1903 u69 69),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z471,Z4004,Z471,Z471⟩,(R (R Z1370 u89 89) u123 123),(R Z2221 u123 123),Z3384⟩,⟨⟨(R u70 Z661 70),Z4088,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1537 32),(R u48 (R u46 Z2439 46) 48),Z3591⟩,⟨(R Z894 u84 84),Z1744,(R Z2724 u61 61),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,Z957,Z1786,(R u120 Z2781 120)⟩,⟨⟨(R u71 Z311 71),Z3949,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R u7 Z1971 7),(R u128 Z3199 128)⟩,⟨⟨Z526,(R Z4032 u84 84),Z526,Z526⟩,(R Z1451 u61 61),(R u105 Z2315 105),Z3439⟩,⟨⟨(R u71 Z721 71),Z4125,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1581 u96 96),(R (R Z2567 u52 52) u58 58),Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3885,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1037,Z1833,Z2817⟩,⟨⟨(R u1 Z376 1),Z3970,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1237,(R Z2034 u56 56),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z577,Z4052,Z577,Z577⟩,(R u32 Z1485 32),(R u48 Z2384 48),Z3514⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4152,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u1 Z1656 1),(R Z2620 u59 59),Z3707⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3910,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u6 Z1074 6),(R Z1875 u5 5),(R u120 Z2841 120)⟩,⟨⟨Z437,Z3988,Z437,Z437⟩,(R (R Z1320 u89 89) u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3341⟩,⟨⟨Z625,Z4072,Z625,Z625⟩,Z1516,Z2420,Z3563⟩,⟨Z854,Z1710,(R u120 Z2685 120),Z3762⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3930,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1116 7),(R u46 (R u6 Z1914 6) 46),(R u57 Z2927 57)⟩,⟨⟨Z478,Z4010,Z478,Z478⟩,(R (R Z1374 u89 89) u123 123),Z2257,Z3390⟩,⟨⟨(R u70 Z676 70),Z4104,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1541 32),(R u57 Z2493 57),Z3602⟩,⟨Z902,Z1748,(R (R Z2747 u113 113) u125 125),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z975 u28 28) u52 52),Z1798,Z2785⟩,⟨⟨Z315,Z3956,Z315,Z315⟩,(R u32 Z1174 32),(R u7 Z1977 7),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R Z4037 u84 84),(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1456,(R u48 (R u46 Z2331 46) 48),Z3446⟩,⟨⟨(R u71 Z729 71),Z4130,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1595 32),(R (R Z2589 u113 113) u122 122),Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3897,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1045,Z1846,Z2821⟩,⟨⟨(R u65 Z396 65),Z3976,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1286,(R u121 (R u105 Z2093 105) 121),Z3318⟩,⟨⟨Z590,Z4057,Z590,Z590⟩,Z1490,(R u48 Z2388 48),Z3522⟩,⟨⟨(R u1 Z800 1),Z4157,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u105 (R u65 Z1675 65) 105),(R (R Z2642 u113 113) u123 123),Z3713⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3916,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1086 70),Z1883,Z2846⟩,⟨⟨Z446,Z3994,Z446,Z446⟩,Z1336,Z2170,Z3355⟩,⟨⟨Z633,Z4078,Z633,Z633⟩,(R Z1528 u96 96),Z2425,Z3569⟩,⟨Z863,Z1725,Z2700,Z3776⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3936,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1124 7),(R u6 Z1924 6),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z493,Z4014,Z493,Z493⟩,Z1417,Z2264,Z3413⟩,⟨⟨(R u7 Z691 7),Z4110,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1549,(R u57 Z2502 57),Z3614⟩,⟨Z913,Z1754,Z2753,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1006,Z1812,(R u120 Z2790 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3960,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1223 57),(R u71 Z1999 71),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z557,(R Z4042 u84 84),Z557,Z557⟩,(R (R Z1476 u89 89) u125 125),(R u46 Z2339 46),Z3495⟩,⟨⟨Z739,Z4135,Z739,Z739⟩,(R (R u32 Z1611 32) u64 64),Z2594,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3902,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1054 u69 69),Z1850,(R u120 Z2833 120)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3980,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R (R Z1295 u28 28) u58 58),(R u121 (R u105 Z2102 105) 121),Z3323⟩,⟨⟨(R Z602 u5 5),Z4062,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1494 32),Z2393,Z3534⟩,⟨⟨Z814,Z4165,Z814,Z814⟩,Z1693,(R (R Z2646 u113 113) u123 123),Z3721⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3920,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1095 70),Z1892,(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z459,Z3998,Z459,Z459⟩,(R (R Z1346 u28 28) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3376⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4083,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1533 u96 96),(R Z2431 u112 112),Z3575⟩,⟨Z878,Z1736,Z2710,Z3783⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3941,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1130 7),(R u70 Z1944 70),(R u128 Z3095 128)⟩,⟨⟨Z500,Z4021,Z500,Z500⟩,Z1428,(R Z2271 u112 112),Z3424⟩,⟨⟨(R u7 Z700 7),Z4114,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1560,Z2511,Z3619⟩,⟨Z935,Z1763,Z2761,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z947 u84 84),Z1778,(R Z2777 u56 56)⟩,⟨⟨(R u71 Z308 71),(R Z3946 u84 84),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1152 71),(R u7 Z1965 7),Z3158⟩,⟨⟨Z519,Z4029,Z519,Z519⟩,Z1445,(R u46 Z2285 46),Z3434⟩,⟨⟨(R u71 Z714 71),Z4121,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1576,(R (R Z2563 u52 52) u58 58),Z3632⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3882,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1027 u5 5),Z1826,Z2796⟩,⟨⟨Z368,Z3967,Z368,Z368⟩,(R u57 Z1232 57),Z2005,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z574,Z4048,Z574,Z574⟩,(R u32 Z1482 32),(R u48 (R u46 Z2345 46) 48),Z3509⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4148,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u1 Z1647 1),(R (R Z2616 u52 52) u59 59),Z3689⟩⟩,⟨⟨⟨Z163,Z3907,Z163,Z163⟩,(R u6 Z1069 6),Z1866,(R u120 Z2838 120)⟩,⟨⟨Z431,Z3985,Z431,Z431⟩,(R (R Z1317 u89 89) u122 122),(R u105 Z2112 105),Z3335⟩,⟨⟨Z618,Z4068,Z618,Z618⟩,Z1512,Z2399,Z3555⟩,⟨Z845,Z1704,(R u120 Z2679 120),Z3758⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3927,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1105,(R Z1904 u69 69),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z472,Z4005,Z472,Z472⟩,(R (R Z1371 u89 89) u123 123),Z2251,Z3385⟩,⟨⟨(R u70 Z664 70),Z4089,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1538 32),(R u48 (R u46 Z2450 46) 48),Z3593⟩,⟨(R Z897 u84 84),Z1745,(R Z2725 u61 61),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,Z963,Z1789,(R u120 Z2782 120)⟩,⟨⟨(R u71 Z312 71),Z3950,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,(R u7 Z1973 7),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z527,(R Z4033 u84 84),Z527,Z527⟩,(R Z1452 u61 61),(R u105 Z2320 105),Z3441⟩,⟨⟨(R u71 Z723 71),Z4126,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1584 u96 96),Z2579,Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3886,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1039,Z1837,Z2818⟩,⟨⟨(R u1 Z379 1),Z3973,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1269,(R u120 Z2043 120),(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z578,Z4053,Z578,Z578⟩,Z1486,(R u48 Z2385 48),Z3515⟩,⟨⟨Z792,Z4153,Z792,Z792⟩,(R Z1661 u41 41),Z2630,Z3708⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3911,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1076 6),(R Z1876 u5 5),Z2843⟩,⟨⟨Z440,Z3991,Z440,Z440⟩,Z1322,(R u105 Z2147 105),Z3351⟩,⟨⟨(R Z627 u69 69),Z4074,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1517,Z2421,Z3564⟩,⟨Z856,Z1715,Z2687,Z3763⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3933,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1118 7),(R u6 Z1915 6),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z481,Z4011,Z481,Z481⟩,Z1404,Z2258,Z3405⟩,⟨⟨(R Z682 u110 110),Z4106,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u32 Z1543 32),(R u57 Z2496 57),Z3603⟩,⟨Z903,Z1749,(R (R Z2748 u113 113) u125 125),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z976 u28 28) u52 52),Z1799,Z2786⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3957,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1186 u56 56),(R u7 Z1978 7),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z551 u28 28) u44 44),(R Z4038 u84 84),(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1457,(R u48 (R u46 Z2332 46) 48),Z3477⟩,⟨⟨(R u71 Z730 71),Z4131,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 (R Z1608 u28 28) 32),(R (R Z2591 u113 113) u122 122),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3898,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1048,Z1847,Z2823⟩,⟨⟨(R u65 Z399 65),Z3977,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1291 u28 28) u58 58),(R u121 (R u105 Z2096 105) 121),Z3319⟩,⟨⟨Z596,Z4058,Z596,Z596⟩,Z1491,(R u48 Z2389 48),Z3524⟩,⟨⟨(R u1 Z804 1),Z4159,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1679 65),(R Z2643 u113 113),Z3716⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3917,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1089 70),Z1884,Z2847⟩,⟨⟨Z447,Z3995,Z447,Z447⟩,Z1339,Z2188,Z3372⟩,⟨⟨(R u6 Z635 6),Z4079,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1529 u96 96),Z2427,Z3570⟩,⟨Z866,Z1730,Z2701,Z3778⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3937,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u7 Z1126 7),(R u46 (R u6 Z1925 6) 46),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z495,(R Z4015 u84 84),Z495,Z495⟩,(R (R Z1423 u84 84) u96 96),Z2265,Z3415⟩,⟨⟨(R u7 Z694 7),Z4111,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1550,(R u57 Z2503 57),Z3615⟩,⟨Z916,Z1757,Z2758,Z3824⟩⟩⟩,⟨⟨⟨⟨Z35,Z3876,Z35,Z35⟩,Z1013,(R (R Z1820 u44 44) u52 52),(R u120 Z2791 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3961,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1225 57),(R u71 Z2000 71),(R u128 Z3245 128)⟩,⟨⟨Z560,(R Z4043 u84 84),Z560,Z560⟩,(R (R Z1477 u89 89) u125 125),(R u48 (R u46 Z2340 46) 48),Z3498⟩,⟨⟨(R u32 Z745 32),Z4137,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2606,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3903,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1057,Z1851,(R u120 Z2834 120)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),(R Z3981 u84 84),(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1306,(R u121 (R u105 Z2104 105) 121),Z3327⟩,⟨⟨(R Z604 u5 5),Z4063,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 Z1496 32),Z2394,Z3545⟩,⟨⟨(R u65 Z821 65),Z4166,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1695,(R u120 Z2674 120),Z3722⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3921,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1097 70),Z1895,(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z463,Z4001,Z463,Z463⟩,(R (R Z1347 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3378⟩,⟨⟨(R u6 Z650 6),Z4084,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1534,(R Z2432 u112 112),Z3577⟩,⟨Z880,Z1741,Z2713,Z3784⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3942,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1142 71),(R u70 Z1947 70),(R u128 Z3096 128)⟩,⟨⟨Z503,Z4022,Z503,Z503⟩,Z1429,(R Z2272 u112 112),Z3425⟩,⟨⟨(R u7 Z701 7),Z4116,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1571,Z2541,Z3620⟩,⟨Z937,Z1769,Z2762,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3859,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z949 u84 84),Z1780,(R Z2779 u56 56)⟩,⟨⟨(R u71 Z309 71),Z3947,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1153 71),(R u7 Z1967 7),(R u46 Z3178 46)⟩,⟨⟨Z522,Z4030,Z522,Z522⟩,Z1449,(R (R Z2302 u41 41) u61 61),Z3436⟩,⟨⟨(R u71 Z717 71),Z4122,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1578,(R (R Z2565 u52 52) u58 58),Z3633⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3883,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1028 u5 5),Z1828,Z2797⟩,⟨⟨(R u1 Z370 1),Z3968,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1234 57),Z2011,(R u128 Z3291 128)⟩,⟨⟨Z575,Z4049,Z575,Z575⟩,(R u32 Z1483 32),Z2382,Z3510⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4150,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u1 Z1650 1),(R (R Z2618 u52 52) u59 59),Z3690⟩⟩,⟨⟨⟨Z164,Z3908,Z164,Z164⟩,(R u6 Z1071 6),Z1869,(R u120 Z2839 120)⟩,⟨⟨Z433,Z3986,Z433,Z433⟩,(R (R Z1318 u89 89) u122 122),Z2117,Z3337⟩,⟨⟨Z619,Z4070,Z619,Z619⟩,Z1513,Z2401,Z3557⟩,⟨Z847,Z1705,Z2681,Z3759⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3928,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1110,Z1905,(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z474,Z4006,Z474,Z474⟩,(R (R Z1372 u89 89) u123 123),Z2252,Z3386⟩,⟨⟨(R u70 Z667 70),Z4102,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1539 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3596⟩,⟨Z898,Z1746,(R Z2726 u61 61),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z972 u28 28),Z1794,(R u120 Z2783 120)⟩,⟨⟨(R u71 Z313 71),Z3951,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,(R u7 Z1974 7),Z3211⟩,⟨⟨Z529,(R Z4034 u84 84),Z529,Z529⟩,(R Z1453 u61 61),(R (R Z2326 u110 110) u125 125),Z3443⟩,⟨⟨(R u71 Z726 71),Z4127,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1585 u96 96),Z2583,Z3645⟩⟩,⟨⟨⟨Z88,Z3895,Z88,Z88⟩,Z1041,Z1839,Z2819⟩,⟨⟨(R u1 Z382 1),Z3974,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1275,(R u120 Z2049 120),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨Z579,Z4054,Z579,Z579⟩,Z1487,(R u48 Z2386 48),Z3517⟩,⟨⟨(R u1 Z795 1),Z4155,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1670 65),Z2639,Z3710⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3912,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1077 6),Z1880,Z2844⟩,⟨⟨Z442,Z3992,Z442,Z442⟩,Z1333,(R u105 Z2152 105),Z3352⟩,⟨⟨(R Z628 u69 69),Z4075,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1525,Z2422,Z3566⟩,⟨Z858,Z1721,(R u120 Z2690 120),Z3773⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3934,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1120 7),(R u46 (R u6 Z1920 6) 46),Z3052⟩,⟨⟨Z484,Z4012,Z484,Z484⟩,Z1405,Z2259,Z3410⟩,⟨⟨Z686,Z4107,Z686,Z686⟩,(R u32 Z1544 32),(R u57 Z2497 57),Z3611⟩,⟨Z905,Z1751,(R (R Z2751 u113 113) u125 125),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z977 u28 28) u52 52),Z1800,Z2787⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3958,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1210 u84 84) u96 96),(R u71 Z1991 71),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R Z4039 u84 84),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1462,(R u48 (R u46 Z2333 46) 48),Z3488⟩,⟨⟨(R u71 Z732 71),Z4133,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R Z2592 u113 113) u122 122),Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3900,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1051 u69 69),Z1848,Z2824⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3978,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R (R Z1292 u28 28) u58 58),(R u121 (R u105 Z2098 105) 121),Z3320⟩,⟨⟨Z599,Z4060,Z599,Z599⟩,(R u32 Z1492 32),(R u48 Z2390 48),Z3525⟩,⟨⟨(R u1 Z806 1),Z4160,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u105 (R u65 Z1681 65) 105),(R (R Z2644 u113 113) u123 123),Z3718⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3918,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1091 70),Z1886,Z2849⟩,⟨⟨Z450,Z3996,Z450,Z450⟩,(R (R Z1344 u28 28) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3373⟩,⟨⟨(R u6 Z638 6),Z4080,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1530 u96 96),(R Z2429 u112 112),Z3572⟩,⟨Z868,Z1731,Z2703,Z3780⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3938,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1127 7),(R u70 Z1938 70),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z496,Z4018,Z496,Z496⟩,(R (R Z1426 u84 84) u96 96),Z2269,Z3417⟩,⟨⟨(R u7 Z695 7),Z4112,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1552,(R u57 Z2505 57),Z3616⟩,⟨Z919,Z1758,Z2759,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3877,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1019,(R (R Z1823 u44 44) u52 52),(R u120 Z2792 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3962,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1226 57),(R u71 Z2002 71),(R u128 Z3246 128)⟩,⟨⟨Z563,(R Z4045 u84 84),Z563,Z563⟩,(R (R Z1479 u89 89) u125 125),(R u48 (R u46 Z2341 46) 48),Z3501⟩,⟨⟨(R u48 Z746 48),Z4138,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2607,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3904,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1060 6),Z1852,(R u120 Z2835 120)⟩,⟨⟨Z421,(R Z3982 u84 84),Z421,Z421⟩,Z1309,(R u121 (R u105 Z2106 105) 121),Z3328⟩,⟨⟨Z609,Z4065,Z609,Z609⟩,(R u32 Z1497 32),Z2395,Z3546⟩,⟨⟨(R u65 Z824 65),Z4167,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1696,Z2675,Z3724⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3922,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1100 70),(R Z1900 u69 69),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z466,Z4002,Z466,Z466⟩,Z1353,(R u105 Z2209 105),Z3380⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4085,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R u32 Z1535 32),(R Z2433 u112 112),Z3578⟩,⟨Z889,Z1742,(R Z2721 u61 61),Z3786⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3943,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1146 71),(R u70 Z1950 70),(R u128 Z3097 128)⟩,⟨⟨Z506,Z4023,Z506,Z506⟩,Z1434,(R Z2274 u112 112),Z3427⟩,⟨⟨(R u7 Z703 7),Z4117,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1572,Z2548,Z3623⟩,⟨Z939,Z1772,Z2770,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448728 ok2448728)
