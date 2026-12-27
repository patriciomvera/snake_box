import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2458312 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138550545711156) (lf 286739) (lf 286739)) (lf 16040452263) (lf 121510330785941) (lf 16040943823)) (node (lf 204823) (lf 136901614280873) (lf 139103322218715) (lf 1153060608667254972)) (node (lf 4228128799) (lf 1144019321196232862) (lf 6778806339) (lf 3211553)) (node (lf 1026919682362613922) (lf 14027432139) (lf 15638241449) (lf 3342701))) (node (node (node (lf 1679533) (lf 2031736) (lf 1679533) (lf 1679533)) (lf 3959840803) (lf 188022797156374) (lf 17248886993)) (node (lf 119309428007061) (lf 105016045559979) (lf 9298167940976811278492) (lf 141304359002361)) (node (lf 14966841503) (lf 6778560579) (lf 59930162520133) (lf 3506487)) (node (lf 8560118009301034107016) (lf 5302214727) (lf 130307900137643) (lf 3473785))) (node (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (lf 103916265447603) (lf 12765561280206010400794) (lf 1859763)) (node (lf 120409073885339) (lf 33539064504349) (lf 140202833862875) (lf 3326211)) (node (lf 3422855203) (lf 1630279) (lf 130307497435301) (lf 3473749)) (node (lf 1053944578930204834) (lf 1712209) (lf 13429720636300764741676) (lf 3506559))) (node (node (lf 10182836931263069331474) (lf 1396149973103820822) (lf 68725987057755) (lf 1153058410315055288)) (node (lf 6241361941) (lf 1135011022429847708) (lf 1585320401323032608) (lf 3244303)) (node (lf 55528357437477) (lf 129206509461699) (lf 1071984269831225510) (lf 3408225)) (node (lf 15906218149) (lf 14698586323) (lf 139104127590573) (lf 116559507521576)))) (node (node (node (node (lf 1597587) (lf 119859250413626) (lf 1597587) (lf 1597587)) (lf 11879702701) (lf 121510330671253) (lf 17114718415)) (node (lf 10201784466) (lf 136351858458792) (lf 121510733455517) (lf 210015244632126)) (node (lf 6375596059) (lf 5033746499) (lf 13060772240729089523746) (lf 3162411)) (node (lf 2751782947) (lf 14027432133) (lf 61030211084363) (lf 3482023))) (node (node (node (lf 1433759) (lf 123159530176596) (lf 1433759) (lf 1433759)) (lf 12148170899) (lf 136903762026649) (lf 1071986469257216176)) (node (lf 7969822190145161576584) (lf 103916399583387) (lf 69825498701915) (lf 141304358969569)) (node (lf 53328528777241) (lf 6778626117) (lf 59930430971941) (lf 3440955)) (node (lf 10994736874783114616866) (lf 7449862223) (lf 1071986469458690250) (lf 3375485))) (node (node (node (lf 12013723795) (lf 139653010145376) (lf 12013723795) (lf 12013723795)) (lf 99517816152213) (lf 121510733373595) (lf 2040055)) (node (lf 120409073868947) (lf 68723570810925) (lf 140202699612367) (lf 3514795)) (node (lf 11476967587) (lf 13826056386) (lf 1062975421309026468) (lf 3408215)) (node (lf 4094009381) (lf 15101206733) (lf 15906726061) (lf 1245208))) (node (node (lf 99516339626131) (lf 1515577) (lf 68725718605901) (lf 68726792364093)) (node (lf 12684861595) (lf 4228341791) (lf 141302345490641) (lf 3178773)) (node (lf 10773348923201055662114) (lf 1053955576194228418) (lf 1908841) (lf 3260771)) (node (lf 7449468971) (lf 14698569875) (lf 69826438324271) (lf 128654135607336)))) (node (node (node (node (lf 145138219417609) (lf 136351925076026) (lf 145138219417609) (lf 145138219417609)) (lf 1466419) (lf 972894631594852500) (lf 16040960177)) (node (lf 18143619768341) (lf 33539064487963) (lf 139103322218709) (lf 141304358756543)) (node (lf 10805829787) (lf 15235326147) (lf 15369789603) (lf 3391797)) (node (lf 95668787273890) (lf 15906480325) (lf 61030076801099) (lf 3473779))) (node (node (node (lf 1204243) (lf 138552693194836) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 136354006204568) (lf 811091)) (node (lf 50031738740763) (lf 102816351084699) (lf 69825498701855) (lf 17249050849)) (node (lf 123705863954585) (lf 125907840311491) (lf 13134550210374361710628) (lf 3547567)) (node (lf 129204227498147) (lf 16040730831) (lf 1071985919098699946) (lf 3473789))) (node (node (node (lf 7748434236364146507923) (lf 139653278580836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996881045) (lf 999920078253867210) (lf 25233924152)) (node (lf 1286173) (lf 103916399665325) (lf 1144037465621479582) (lf 3178765)) (node (lf 12013887651) (lf 1663051) (lf 16577847529) (lf 3391835)) (node (lf 11879686315) (lf 6107603027) (lf 139104127639757) (lf 125354526933016))) (node (node (lf 117108525703317) (lf 3825541145) (lf 53332555767837) (lf 1711436585126035516)) (node (lf 14832378013) (lf 8523341871) (lf 141302345474257) (lf 3424537)) (node (lf 125905692565667) (lf 5167996997) (lf 8121032745) (lf 3424613)) (node (lf 11879702699) (lf 51132995624981) (lf 16040943823) (lf 102266661453876)))) (node (node (node (node (lf 630829) (lf 1785946) (lf 630829) (lf 630829)) (lf 3557187603) (lf 5570617367) (lf 16040730801)) (node (lf 10330428900450345582600) (lf 11584834534455803985946) (lf 139103053717709) (lf 1153061708850118846)) (node (lf 12819095707) (lf 15235375299) (lf 15772442819) (lf 3522869)) (node (lf 101716705222821) (lf 5436465227) (lf 13355929156955920744490) (lf 3375481))) (node (node (node (lf 5570207763) (lf 128657491050586) (lf 5570207763) (lf 5570207763)) (lf 11363464596172608782356) (lf 51133398278171) (lf 2023651)) (node (lf 102815008792731) (lf 846779546229620890) (lf 69825364451359) (lf 3187075)) (node (lf 123156108132504) (lf 125358017388738) (lf 130307497681093) (lf 3244363)) (node (lf 129205167055019) (lf 14966972615) (lf 68726792478797) (lf 3383707))) (node (node (node (lf 29139004497941) (lf 138555109113976) (lf 29139004497941) (lf 29139004497941)) (lf 846776247694688404) (lf 999919527894007962) (lf 141303956185305)) (node (lf 6241361947) (lf 139100906021021) (lf 53332555735073) (lf 3293453)) (node (lf 29139809902627) (lf 120410282221763) (lf 16577847463) (lf 3277149)) (node (lf 11879686309) (lf 680003) (lf 15906676909) (lf 139648178307096))) (node (node (lf 954848893111279762) (lf 66524279119913) (lf 68725718556701) (lf 140754468831452)) (node (lf 8117414157133615939732) (lf 105015844126878) (lf 9445746397716005126304) (lf 3195163)) (node (lf 125906229469349) (lf 7315529805) (lf 2040041) (lf 3359083)) (node (lf 11745452199) (lf 1531274456545771540) (lf 1958063) (lf 123157382692916))))) (node (node (node (node (node (lf 548883) (lf 139650057355316) (lf 548883) (lf 548883)) (lf 16040583343) (lf 121510599237829) (lf 16040943791)) (node (lf 188435) (lf 136901614280857) (lf 123709890977949) (lf 2089087)) (node (lf 6375612447) (lf 1597507) (lf 6778806307) (lf 3277089)) (node (lf 1026919682631049378) (lf 13758980293) (lf 136904835899561) (lf 3162479))) (node (node (node (lf 13691617436) (lf 2064508) (lf 13691617436) (lf 13691617436)) (lf 3959840787) (lf 1540282755110715414) (lf 17248886961)) (node (lf 6789122479188201341064) (lf 105016045559963) (lf 9298167940976408625308) (lf 17249067261)) (node (lf 8191210140627843104918) (lf 55530505150531) (lf 59930162520101) (lf 3522871)) (node (lf 1400875) (lf 7449731147) (lf 131407411962027) (lf 3506553))) (node (node (node (lf 10403094675) (lf 128657893703776) (lf 10403094675) (lf 10403094675)) (lf 101716973740197) (lf 12765570287405265141786) (lf 1728691)) (node (lf 102815008776339) (lf 68723570860085) (lf 123710025195679) (lf 3416479)) (node (lf 6644080675) (lf 581699) (lf 1062977070778040516) (lf 3490133)) (node (lf 1417261) (lf 6510223439) (lf 15906726117) (lf 92369177608216))) (node (node (lf 10182981046451145187346) (lf 1396146674166186006) (lf 53332555816989) (lf 1121531562716496056)) (node (lf 6241624093) (lf 1135011022027194524) (lf 123710025212113) (lf 3260687)) (node (lf 55528894308389) (lf 129207314800843) (lf 1108013066850189478) (lf 3440993)) (node (lf 15906349229) (lf 14295916739) (lf 9298226494919463764140) (lf 119858042454056)))) (node (node (node (node (lf 1597603) (lf 123157785346106) (lf 1597603) (lf 1597603)) (lf 11879702697) (lf 990910679573217476) (lf 17114718383)) (node (lf 10604445847) (lf 136351858458776) (lf 139103053766861) (lf 210015244501054)) (node (lf 4228112407) (lf 13356277955) (lf 1876195) (lf 3309867)) (node (lf 11342766243) (lf 14832771277) (lf 61030211084331) (lf 3359091))) (node (node (node (lf 1695903) (lf 125358553464916) (lf 1695903) (lf 1695903)) (lf 12550824099) (lf 136904298930329) (lf 1153052362329948336)) (node (lf 7969822190145161560200) (lf 105015911276715) (lf 8523620447) (lf 17249067233)) (node (lf 1297054836638056472) (lf 6778691653) (lf 57731139018789) (lf 3522875)) (node (lf 102816082665643) (lf 14027448523) (lf 1071986469458690218) (lf 3391869))) (node (node (node (lf 14161207443) (lf 128658162139236) (lf 14161207443) (lf 14161207443)) (lf 103916265447589) (lf 122610245066907) (lf 2089207)) (node (lf 837756402579759250) (lf 68723570810909) (lf 140202699612319) (lf 3547567)) (node (lf 15235063971) (lf 5436399685) (lf 1062977070777794724) (lf 3424599)) (node (lf 7315234853) (lf 123159329751244) (lf 139104127639781) (lf 116558433779736))) (node (node (lf 117108525670547) (lf 3825639465) (lf 68725718605853) (lf 208915598770268)) (node (lf 14832345243) (lf 8523341883) (lf 141302345490593) (lf 3195157)) (node (lf 99517145063587) (lf 1053962173398221003) (lf 8121032805) (lf 3342691)) (node (lf 4228243495) (lf 981901281160872082) (lf 1648378493627121710) (lf 136350717116456)))) (node (node (node (node (lf 1245321) (lf 138550948364346) (lf 1245321) (lf 1245321)) (lf 434227) (lf 990909030104334484) (lf 17248936169)) (node (lf 10330428900450345598996) (lf 32439015923739) (lf 123709890928797) (lf 140204310388927)) (node (lf 12819112095) (lf 13624729795) (lf 1925347) (lf 3424565)) (node (lf 1384489) (lf 15906611405) (lf 61030076801067) (lf 3506547))) (node (node (node (lf 1543675923) (lf 139652204838996) (lf 1543675923) (lf 1543675923)) (lf 33538661834789) (lf 136354476007576) (lf 811059)) (node (lf 50031738707987) (lf 855787295844221098) (lf 8523604059) (lf 17249018081)) (node (lf 123705863938201) (lf 125908377182403) (lf 13134568224772871192612) (lf 3375433)) (node (lf 129205167038635) (lf 13893198023) (lf 1941613) (lf 3506557))) (node (node (node (lf 1220629) (lf 136355146301546) (lf 1220629) (lf 1220629)) (lf 846777897163571364) (lf 999920078253867162) (lf 206716307046456)) (node (lf 2214830107) (lf 103916399665309) (lf 1144037465621381278) (lf 3195149)) (node (lf 15235113123) (lf 12175256455500821782594) (lf 16040927431) (lf 3440987)) (node (lf 11611234469) (lf 5704933443) (lf 139104127639725) (lf 128653061865496))) (node (node (lf 117110136316053) (lf 8120639529) (lf 68725987057741) (lf 141304224653533)) (node (lf 12684861589) (lf 8523341855) (lf 9445746397716005191888) (lf 3490073)) (node (lf 125906229436579) (lf 7315497035) (lf 1908965) (lf 3457381)) (node (lf 11879702695) (lf 46734814781461) (lf 16040943791) (lf 1474612)))) (node (node (node (node (lf 147339658756124) (lf 1835104) (lf 147339658756124) (lf 147339658756124)) (lf 483379) (lf 188022797254726) (lf 17248919785)) (node (lf 101715094462613) (lf 11584825526706189451290) (lf 139103053717661) (lf 1153061708849987774)) (node (lf 14966579355) (lf 8338874188302428700867) (lf 15772442787) (lf 3359031)) (node (lf 8560081976655523119240) (lf 5436465223) (lf 13355938164155175485482) (lf 3408249))) (node (node (node (lf 1812127763) (lf 136354072559706) (lf 1812127763) (lf 1812127763)) (lf 11363446580124630417428) (lf 12765570287955625001034) (lf 2023635)) (node (lf 120407194837147) (lf 855786745484361882) (lf 8523604047) (lf 3195139)) (node (lf 123156108116120) (lf 125358554259650) (lf 125909316706469) (lf 3375445)) (node (lf 129205167022243) (lf 16040714439) (lf 68726792478765) (lf 3408255))) (node (node (node (lf 46731190542357) (lf 139654620758136) (lf 46731190542357) (lf 46731190542357)) (lf 846777897163456660) (lf 1810525) (lf 141303956054201)) (node (lf 2214830101) (lf 139100905971885) (lf 1585320401457348688) (lf 3326221)) (node (lf 55528088969251) (lf 129206375243971) (lf 16577519783) (lf 3342685)) (node (lf 12685025453) (lf 679955) (lf 16980484301) (lf 98967321215016))) (node (node (lf 954862087519248530) (lf 66524279119897) (lf 105180088500219139439820828) (lf 140754468831420)) (node (lf 1302559) (lf 139650796044462) (lf 9445746396616225063072) (lf 3244315)) (node (lf 125906229502117) (lf 6241755205) (lf 1908905) (lf 3391851)) (node (lf 12819226795) (lf 1531270608053633044) (lf 17114718415) (lf 125356405981236))))) (node (node (node (node (node (lf 141841429446674) (lf 1523770) (lf 141841429446674) (lf 141841429446674)) (lf 8781505959783715651750) (lf 121510599237781) (lf 140203773485263)) (node (lf 253975) (lf 136901614182553) (lf 121510733455565) (lf 69826438225983)) (node (lf 2080595991) (lf 5033730115) (lf 7181459523) (lf 3227941)) (node (lf 1026919682631073957) (lf 14832738507) (lf 16712016041) (lf 3285391))) (node (node (node (lf 385055) (lf 2080894) (lf 385055) (lf 385055)) (lf 12550840499) (lf 136904298930389) (lf 1153052362330144976)) (node (lf 7969714099905612644488) (lf 103916399648939) (lf 1826911) (lf 141304359002337)) (node (lf 1318945) (lf 55531042021443) (lf 55531981545509) (lf 3359035)) (node (lf 58827831894059) (lf 6375989319) (lf 131407411765419) (lf 3187075))) (node (node (node (lf 14161191059) (lf 136354475212896) (lf 14161191059) (lf 14161191059)) (lf 103915996995749) (lf 122610379350219) (lf 135255098540210)) (node (lf 120407194820755) (lf 68723570860077) (lf 140202833862863) (lf 3449251)) (node (lf 6644129827) (lf 647239) (lf 1062977070778040484) (lf 3539285)) (node (lf 3020251173) (lf 6510223437) (lf 16980484331) (lf 98966247473176))) (node (node (lf 99516071190675) (lf 1396149973103722518) (lf 68725718605909) (lf 1153058409375531192)) (node (lf 10805813403) (lf 1564735) (lf 123710025179345) (lf 3293455)) (node (lf 55528894341157) (lf 129207314768067) (lf 1108016365787725990) (lf 3490145)) (node (lf 8707709976289488486564) (lf 14295916691) (lf 1957999) (lf 123156577386536)))) (node (node (node (node (lf 13020446866) (lf 125356808634426) (lf 13020446866) (lf 13020446866)) (lf 11879686313) (lf 8117540287063797563540) (lf 17248936173)) (node (lf 10604437650) (lf 136351858360472) (lf 139103053766813) (lf 1720444884026638398)) (node (lf 6375596055) (lf 13624713411) (lf 15772459235) (lf 3457325)) (node (lf 11745435815) (lf 15906513101) (lf 59930565173323) (lf 3391859))) (node (node (node (lf 1695919) (lf 128657088397396) (lf 1695919) (lf 1695919)) (lf 12550824083) (lf 136354476007636) (lf 1153052362061512880)) (node (lf 1269787) (lf 105015911276699) (lf 6510338079) (lf 17249050873)) (node (lf 1297089471455674396) (lf 55531042086981) (lf 13134568226422340206660) (lf 3277117)) (node (lf 129204361732267) (lf 14027448519) (lf 1071986469458493610) (lf 3416479))) (node (node (node (lf 12013756563) (lf 136354743648356) (lf 12013756563) (lf 12013756563)) (lf 103916265447573) (lf 122610245001371) (lf 25233924200)) (node (lf 981871590655615122) (lf 11658617006051033448476) (lf 1144037465621479630) (lf 3383707)) (node (lf 11476983971) (lf 1477237857080344584) (lf 15638225095) (lf 3490135)) (node (lf 7315365933) (lf 1728595) (lf 130307900350669) (lf 119856968712216))) (node (node (lf 117110136283283) (lf 3825639449) (lf 53332555767885) (lf 208915598770236)) (node (lf 10805813397) (lf 69823216705583) (lf 123709890961617) (lf 3227925)) (node (lf 125905424130211) (lf 1679437) (lf 66527500738601) (lf 3375461)) (node (lf 7449468967) (lf 1744981) (lf 1958123) (lf 138549740404776)))) (node (node (node (node (lf 1376393) (lf 139650460008506) (lf 1376393) (lf 1376393)) (lf 3959857203) (lf 990910679573102740) (lf 16040927409)) (node (lf 10330428896601853558792) (lf 11584834534455804051498) (lf 139103322218701) (lf 140203773386943)) (node (lf 14966595743) (lf 14161600707) (lf 1859779) (lf 3473717)) (node (lf 101716168335525) (lf 8707854109071898132676) (lf 13355938164705535475786) (lf 3539315))) (node (node (node (lf 1812111379) (lf 123159932829786) (lf 1812111379) (lf 1812111379)) (lf 29140480991253) (lf 1794139) (lf 679987)) (node (lf 10404224882845128286226) (lf 855787295844221082) (lf 6376087583) (lf 1157564759124410592)) (node (lf 88521290514584) (lf 125908377247941) (lf 13134568226422339960868) (lf 3457353)) (node (lf 102816082649251) (lf 14966972619) (lf 68726792478821) (lf 3539325))) (node (node (node (lf 29138736029715) (lf 138554169589866) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163571348) (lf 999920078253801626) (lf 206716307046456)) (node (lf 1946378261) (lf 139100906021045) (lf 1144036915530023070) (lf 3244301)) (node (lf 8338730055520019054755) (lf 12175328513094859710530) (lf 16577798311) (lf 3490139)) (node (lf 12684992683) (lf 5704933395) (lf 16980484325) (lf 136349643374616))) (node (node (lf 117110136348821) (lf 8120639513) (lf 68725987057693) (lf 141304224653501)) (node (lf 14832345237) (lf 140200551866543) (lf 8302034753247350751392) (lf 3522841)) (node (lf 99517413531813) (lf 5436448837) (lf 16712016101) (lf 3506533)) (node (lf 12819243183) (lf 51132995510293) (lf 2089199) (lf 116560312827956)))) (node (node (node (node (lf 1417373) (lf 1867876) (lf 1417373) (lf 1417373)) (lf 417827) (lf 188022797254678) (lf 15906709681)) (node (lf 119309428007063) (lf 11584834533905444192282) (lf 9298167940976811344076) (lf 1153061708313116862)) (node (lf 12819095703) (lf 1613893) (lf 1876069) (lf 3408183)) (node (lf 8560118005452542083208) (lf 6376005711) (lf 131407546245323) (lf 3424633))) (node (node (node (lf 5570256915) (lf 138553095848026) (lf 5570256915) (lf 5570256915)) (lf 11363464594523139899412) (lf 12765570287955625000986) (lf 2023603)) (node (lf 102814874558611) (lf 1548349) (lf 8523603999) (lf 3219847)) (node (lf 1335331) (lf 1026937276964839618) (lf 130307766132933) (lf 3391829)) (node (lf 837765199746654370) (lf 16040845519) (lf 68726792429645) (lf 3441023))) (node (node (node (lf 46732801155093) (lf 139654889193596) (lf 46732801155093) (lf 46732801155093)) (lf 4228276247) (lf 53332555817045) (lf 1153058410315186392)) (node (lf 4093911069) (lf 139100905971869) (lf 1585320401457348640) (lf 3162383)) (node (lf 55528894275619) (lf 129207314784459) (lf 1108016365787955398) (lf 3318163)) (node (lf 15906250925) (lf 6107586627) (lf 16980484269) (lf 102265856147496))) (node (node (lf 1237015) (lf 66524279021593) (lf 123709890978005) (lf 140754468700348)) (node (lf 2214846491) (lf 139650796044446) (lf 1859683) (lf 3277083)) (node (lf 810742502202319010) (lf 7315497029) (lf 16712016041) (lf 3457387)) (node (lf 16040452267) (lf 1531274456545656852) (lf 17114718383) (lf 128654940913716))))) (node (node (node (node (node (lf 1335443) (lf 116560715481146) (lf 1335443) (lf 1335443)) (lf 26941189365801) (lf 119311307415701) (lf 140203773485231)) (node (lf 87421443301523) (lf 101716906541208) (lf 139103053766869) (lf 210015244632158)) (node (lf 4228112411) (lf 6644342851) (lf 7181459491) (lf 3309861)) (node (lf 1368103) (lf 15906480331) (lf 1925227) (lf 3309935))) (node (node (node (lf 148439304618014) (lf 119860995244116) (lf 148439304618014) (lf 148439304618014)) (lf 12148170915) (lf 123709622493337) (lf 1153052362330144944)) (node (lf 7969822186296669536392) (lf 103916399648923) (lf 6510338139) (lf 17249067257)) (node (lf 53328528793625) (lf 5704884293) (lf 59930430971973) (lf 3391803)) (node (lf 10994520702001000833058) (lf 7449731143) (lf 129207851638955) (lf 3219847))) (node (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 103915996995733) (lf 122610379350171) (lf 17114800375)) (node (lf 120409073901723) (lf 68723570860061) (lf 140202833862815) (lf 3482023)) (node (lf 11208532131) (lf 13893165251) (lf 1044961022799544484) (lf 3359063)) (node (lf 7315234859) (lf 15101206735) (lf 15906726093) (lf 102264782405656))) (node (node (lf 117108257235091) (lf 1396149972701069334) (lf 51133398294557) (lf 2072701)) (node (lf 10537361557) (lf 4228341807) (lf 141302345490649) (lf 3490067)) (node (lf 10773132750418941878306) (lf 981897982156300482) (lf 1108016365385072806) (lf 3514795)) (node (lf 4228243499) (lf 14698569923) (lf 69826438324303) (lf 125355600674856)))) (node (node (node (node (lf 2751668233) (lf 128655343566906) (lf 2751668233) (lf 2751668233)) (lf 97318457409704) (lf 990910679573217428) (lf 16040960209)) (node (lf 1253401) (lf 1531963) (lf 123709890928845) (lf 141304358953183)) (node (lf 6375858207) (lf 14161584323) (lf 15369789635) (lf 3375413)) (node (lf 11745419427) (lf 14832738501) (lf 59930565173291) (lf 3424627))) (node (node (node (lf 13825851550) (lf 136353669906516) (lf 13825851550) (lf 13825851550)) (lf 837768498751226002) (lf 123159866671256) (lf 1153051262549885104)) (node (lf 50031738724379) (lf 105015911211163) (lf 69825498701903) (lf 141304224751841)) (node (lf 88521357631641) (lf 117111747289283) (lf 13134568226422340206628) (lf 3350935)) (node (lf 102815948431523) (lf 14966989007) (lf 1062978719843958954) (lf 3441021))) (node (node (node (lf 14161240211) (lf 138553766936676) (lf 14161240211) (lf 14161240211)) (lf 101716973625493) (lf 120410684874907) (lf 206716307046456)) (node (lf 981886983818403986) (lf 95509714816837451367415836) (lf 1008928926708908190) (lf 3211529)) (node (lf 12013854883) (lf 1477237857751433224) (lf 15638225063) (lf 3359067)) (node (lf 90673421238059478307651620) (lf 696403) (lf 130307900350637) (lf 123155503644696))) (node (node (lf 99516339658901) (lf 8120639541) (lf 68725987057749) (lf 208915598639164)) (node (lf 12684894365) (lf 69823216705567) (lf 123709890961569) (lf 3277077)) (node (lf 99517413499043) (lf 5436448843) (lf 7047258153) (lf 3391845)) (node (lf 7449600047) (lf 51132995625029) (lf 17114718443) (lf 139649252048936)))) (node (node (node (node (lf 368669) (lf 1736788) (lf 368669) (lf 368669)) (lf 3557187619) (lf 6376022039) (lf 17248936113)) (node (lf 10330428900450345598984) (lf 11584834534455804051482) (lf 139103322218653) (lf 1153061708850118878)) (node (lf 10671579287) (lf 14161633475) (lf 1859747) (lf 3506485)) (node (lf 101716705222823) (lf 1695823) (lf 13355938164705535279146) (lf 3252619))) (node (node (node (lf 3422724115) (lf 125358956118106) (lf 3422724115) (lf 3422724115)) (lf 11363464596172608782372) (lf 52233044189211) (lf 203416228479026)) (node (lf 10404368998033204142098) (lf 855787295844155546) (lf 69825364451407) (lf 3162371)) (node (lf 123156108132508) (lf 116561924366530) (lf 128108474425541) (lf 3162443)) (node (lf 129204361715875) (lf 16040714443) (lf 59930565189677) (lf 3359103))) (node (node (node (lf 46732801122323) (lf 139653681234026) (lf 46732801122323) (lf 46732801122323)) (lf 828761849185206420) (lf 990912328639266970) (lf 141303956300009)) (node (lf 4093878299) (lf 139100906021037) (lf 1843297) (lf 3260685)) (node (lf 1351717) (lf 120410416455883) (lf 15637995687) (lf 3178845)) (node (lf 15906218155) (lf 745555) (lf 15906676941) (lf 138548666662936))) (node (node (lf 810733705035423890) (lf 31339638497305) (lf 68725718556749) (lf 141304224522429)) (node (lf 14832607389) (lf 140200551866527) (lf 9445746397716005191840) (lf 3162395)) (node (lf 125905692598437) (lf 6241787981) (lf 15638241449) (lf 3539301)) (node (lf 16040468655) (lf 1531274456545771588) (lf 1958095) (lf 119858847760436)))) (node (node (node (node (lf 1679517) (lf 1917034) (lf 1679517) (lf 1679517)) (lf 417811) (lf 188021991850006) (lf 17248919761)) (node (lf 119307280490633) (lf 105016045559987) (lf 9298167940976811344028) (lf 1148553160883421374)) (node (lf 14966579351) (lf 5704818755) (lf 57731139264549) (lf 3424567)) (node (lf 8560118009301034123400) (lf 7449747535) (lf 131407546245291) (lf 3449251))) (node (node (node (lf 82814444134824463330082835) (lf 139652607492186) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363464596172608667668) (lf 12765570287955624935450) (lf 1859795)) (node (lf 120407060603027) (lf 33539064504365) (lf 123710025195727) (lf 3227907)) (node (lf 2885984291) (lf 125358554316997) (lf 128108474179749) (lf 3424597)) (node (lf 1053937981860438178) (lf 8781650092566125297862) (lf 68726792429613) (lf 3473791))) (node (node (lf 46732801187861) (lf 1396149973103820838) (lf 53332555817037) (lf 1153058410315186360)) (node (lf 4093878293) (lf 851282596235411612) (lf 1585320401457250336) (lf 3211535)) (node (lf 29140078370853) (lf 120410416439491) (lf 1108016365787955366) (lf 3375457)) (node (lf 12684992677) (lf 6107586579) (lf 139104127590605) (lf 1376296))) (node (node (lf 2080579607) (lf 101716973658265) (lf 123709890977997) (lf 139104060407996)) (node (lf 2214846487) (lf 139650795946142) (lf 7181475939) (lf 3178785)) (node (lf 1026915284316102818) (lf 7315628109) (lf 16712016101) (lf 3309933)) (node (lf 12819226791) (lf 119311307530389) (lf 17114718443) (lf 136351522422836))))))
set_option maxRecDepth 524288 in
private def p2458312 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28b617984bd0d1528ae1a483ad077618a2514c49b0932008a513c495092e008a512c01f00420b7a511c38d079528862c289a68f1b1e3431b4a1f82da151250ec5fd14370bd434c4a19841617f43164a17900e202450ac3d1111d284e0b1832b0ee528462bf854a941f076c16f49f18012002c4f8431788a6115418b8368937303a422b4983930626e44d646dd8f4a1b72506c30d06d1282e079890a8f071e943c14a09842a08da3b9c3f70ee614c2503c6a10c8e1a5a502c6470d4e1972501c5b50cd528062f6855c8e7f1e7c39f49ff8bfe1a5a3b8c79f0ee127f63a687670f821a1a378c79f0de127ee06e84dc8e471cc439149f9809a032a4fbc163047527d635189f38bea2302469c8d30d0d1ede3db868a93e308bc32249ef929e1a1a486c64912191d2e33587af0f3e1d2c20d49ed91de193a4f5c5750abd27a632689e78e860fda4f2c50b02f2278e2bb854693c30c741fb48d585aa23524efc00700160faa4eec4ff0a5d1b86370802693b715cc2a148c18c961a5a3dbc8c10f6d27661eb84a71359275e01386e30f0a1c0c09549d58b0a197a3b2c7670ec9267e00480c9133d154e19985430aa60c6a4e9c5b30a892746161866e8d871b0c3d5866a939f1e7433549cd928219ba4e5c66b1393250434349c785ca1a624e2c06d04b1270e14480730519168e2d182ba93831ef438fc79f0e3d235e0b1823711ae22e24dfc7c111be0fda4dec5130b5126ee2ea85448f17028404e80508d9b1b343c5863693731d243d6878c936b0f3c02e89b4936f24d43cc49b58e8e266a4d9c3cf135926c610982388e8f1d1c39d49af879e0fda3a3c6cd0e8e26b6040841c935715ac4aa88b893530af433f49a78502197a4d2c9550a5d268e44d852e90d718dc43586529343120433e499f86d211624cec6a30cf5266e1e783f893331a8c33c423f91c608fa4cbc4ab0d0d26561e7846f07f2246433849938d9a1e2c4c1497d842625f2436c86d0ee12646194852c931f0f6435b498d8d6219e24c5c46f0cd526263588680930f16d433649858af21ab432f4983843618da462c25f118a1c7a35dc7a70d7521f643e802693030d0420f497f8102107a4bec08104c51b46368801a92f709bc328497984f619424bbc3cf12eb01741fc49738ad60cac29646b991ba14b235bc6b90d6d25c63d188df07f11e763d786c58d8a1e74328496f80ba08e23c3c0270bd61b943ae87868e6f1e9439b496d861a0e0c19e496b87c2114a4b4c67d0cf6259e24d890a92cb0e341c4854292c717e40c7855e92c3227c1b3495f8726008c24b85e292bb0e3c19e495b8bf218b24acc56f10a1255e2858546813309dc0078098910b12344424955913619324a9c20b0c5925463cd864c929f1ef4483864c8e6b1e2439a494d8b66150a4a5c2eb122d1d0e39e879a8d931d0c32786c90f4525260ef8022928f0a0c32f49458d9a1d1c20d49438cd6250646887a8927f17bc450493d8f5e19aa49dc6cd0f6e245a49cc8c7083524de3cf874a926b1ee43a3493382f216042a249318bba0b6c33d492f8a1a1912496c06d019201421cfc1790b0214342e18544873b0e741cf492b85860a5a494c3d7094e10f2493c6410b55249631a83fa92470b5433f492181920aea48fc5d700452476468876c9217176c485491b90da1c4a48cc86d0e7d245e255868a922b0eec31649138c121a5a488c1ff005d243e23084dc921b15e432e44df895e137c1cfc39f0d0d1c463d687108edf1eb43b7490b8bba008a484c7a30de71d9c37948c5918a1a22483c6c50f391bde3d286f6920b048417f43a98d160ea43444903844a0ad2480c027016e1b7c37cc7a70df123fe469868a91fb106c1d3868691f71b343db868a91f30b5415a48f784a2152247ac5e1004523ce2fa869891e319bc477c79b11db1eb43d548eb89521a2a474c2d50cf5239e2f2855e8e330f8438c48e586ca116238cc47d08a51b2e365871891c71c4436188e18f36194246fc6c90e8523761fd87738ee61e243a048db8e861d9c38b473d8f5a1cf246cc2810cc5235e363871491ab175433d48d38f3223463dc87b6919f118433748cd8f6e1b343cc865091970a54392c6cd0e49232620d868d118f1d2c462c79f0f79230e3d0865291831b3445fc7990ca522f6329889991321c4245dc215058608da45cc32b0a6122de07b84a1070a0e4c2d7489f870a227a45ac5470a8a0e442ec80229167151c2a28391066d228e1dd88a29163182c457c3bb005d22b60dd85b09157062c2be8562915317b42d848a786260ecc1a448a58c9219122cac4ff0b6a16523bcc7b90ef1228e101802e9143191c3538696913f0e1c33c489d8bf61a8c34b489b8ede22663d6879a912f01243224895856a048422948938192114a363c6c70ee522460408260911f0cac1fb488d872616a2445c2b50c7a1a62444c6390b51221e2a485430b0605f2442c48b0045220e16c85d0910316ac2d881e310ff0e1c011487d8dbe1af600d86bd0da51ade35b800490f714641b285ae90f3001400d86b70f4a1b4243bc25f0f321c6e3dc871a8ba3174c2e8802290eb0d8c264845090e70bac344487186be0c6a437c6df004d21b636287ae90d71e2c3dc879890d30c4418685a890cf062c2b1486582d6095a431c1790a8d218642f886104e605e43ef486184d2094c42fc26f0fe5) (q (ReplayFast.packedGroup 6 0x11743de873f111d2ae655c868b10921d143f74ab9879e1ef43dd873f07422ade22e888e8743211c3f2816315710e661cc83a1156b191c34d43a195460e84554c80b100e2054406880908ba2aa439e8a168dd71bac05a4aa9900e202c40483d108ba1d243b087bb0836107426d84dd0d161a1c1cd80ff03de1b5c37e803b087a1d4c39f8a16807703fc01d80d30169073e2db81ce87432a8c1d088030fea1fe43fd87f708ba0f4455d43a19552205a194c3a106aa15bc19483730a692aa65518ab71082214441b845d07ae2ad439e874f07ee266c21e805d01622b0c38689350f821d7c34582ed15512b0e20d834b09b61d7c55ec8d111552ade5518ab707a22af43f287ef08ba2aee55d8ab4958322ac55fc7510f752af60b183d115461d144248847156a2ae610a876f0e7a1c443a885010a06192455782690cbe15a41958ab8955f085411d8a0900be015c15e82bf0d7e19f436a845b15611d161e8845d157a1d243b0841d09b6137407f826b02c60f4455f85010a06223c39d87450e621b2c21e843b141202bc059836f155d2afe0b183d1042a1b9437386370ea6237c365843d0876266c50480af06de017415f870382561b043814abd88ba0f4455dc73d111d2ade551883f106a1f8c1358ab6957314d41fb85b308b619e255bc3cf02c62acc55ac7bb11552ace10a873d0e221d4411d8a090a02140c02f8057057e1adc368846d15630cb41fb4a578d7e1ce21ccca5707312ab617e87f8951720a4253882693df17fc421439995460e644178845109a20ec40887ff08ba0f4410a8a8b0f7a1eec3e0873f0dca1d3c3b28aad13350e665498aa31562202c40387dd101a1fc4404856d08ba0f4432689ef0f361e643d1873d0e9e24d44688765133610f421d841d0d16136c02f805707312ac65498aa3154d2a4e551885b10a221243f78815152620cc41f880302c60f5c326845d04f208543cd89e90e7a1c443a78751065a0c941fc8237087a140c01a80d5155f0afc43c4aad8a02140c21e84dd006a035402e86b701622aae37f812a95530f4422e84db09ba0e7436b87030256034c06d843d07f21cfc3a94399820a02d41cc81ef0dd71be443743a784f21fd43fc87fb0fee15b422e83d10c9a27bc3cd87990f461cf43a7893511a21d9421e868b01620bb43fa87f90fee11741e8841b07f2137421e841d074e036c01a809110de1bac03044df89ba137c236887c954f22ac3de89070ca22a96139826f0fb52a8e55184ab096620d2551c849094e20fa550c21b04bd2a7e0d685ac953b06ec51a4a9b883a02043e94a998102108254bc27504e61f0a54ac84908c220fa549c8510ada1fba548c3350a912a3e0fe820102a92a360c7856695172044455885a951306ec52e85aa950f29742d44a85805a0ed42d887670379022e08f808a950722ac4024a7d94fa2a0642b85b510a129fe08d80ca94fb215c53c885094f716d42964a7989fe14b2455c2eb0d151ee601484d289a3146c1138644899b134401584cc8f5b184c30d85a88f4f0f8c28c86448f4b047c046479f8a2a15723cbc25504b6089c0bf478f81021f323aac7550f1e19aa3cac7930942102a3c9c41101ea102a3c8c22907ca19123c2c4850f091e3e33682c30ff211843fb478d83a216aa3b5c00704521daa20cc41904c51d760a4875c8f13058c45d4785888a12243b380228ed701b43b4c25704aa077c0bf47558eaa19aa3b3c5a903ae16c23aec1d302f91d56405846110111cbe32488aa80371cbc00d40058e5e0012013c75d004d1b6e3c286da8daf1e1436b46c18f0a1b0235fc7970d7d1c163cb87048ddb1e5c37646eb8f4e1baa384c7a50e111b963cf86e48ea31eb43c6474f8f5a1d42393c7ad0e4d1cc63dc874e8e571cc439546f58e621bd201fc767007d1d363b387548e1b1d9c3a641cf8f12073a31bc7950c6d1b9e3c986368dcb1e3c31b46e38f2218da284c76b0a111b6e3b48508839f1c340e7403f8dce00fa013c6e5004d1b5e371802680371b6c00d46d58daa006a360c6d70035001636080048d7f1afc00248ad8a3622b246bc56f11ad154e28a855294ef1944422499f87d2267a479c64b11e523e611288f892c7145c4b14a758a2622a2455c517115528361c18a0c94e7160c331498184ca09840c3863513021592538c0f7094629be01082e294db0d8c2284a6b86c616a2534c3bd075e18b2533c627076218ba532c6010b51298e13688908efb1e243be4a618f561942529c2f10d1124e639b83528e271e7c389477b87ae24e236fc7ad0ef51b4e52a85e7004e1b7c3d386d314a616ec2dc801a8f571eac3cd4a5f82360ad252ec5c70b92008a52dc1b305651b7636e802694b3075c0df4a578c961a6a52ac475059619ba529c66d0cd60b2c1648473003507b60f781ed04bd294617984b10d15016602c82cb0471293e07082388db3006c3ae86d8949b12cc525c3d7083529262308826948f189c1c6862c948b23b43a446bb8d760012493c9270565290e0a7814d05652906230866a8f9702043e547ab8f5a1eac3364a3f83a60aca4f7c4a913dd28f60dd82b2947708941594a39857a19b251bc3d7104d28d615d82b301d2220248fc5d9123d28ce10d82eb052d28c61f084870cfa25ac22881e3145f03a444f802285fb129c3fb42fb85fa00a417d49fb8f5e1d8c23a89fb0cdd) (ReplayFast.packedGroup 6 0x12ec47e439d895e0e72094c1290fe5118e324856687a713fc3fe43758a06140435d4129903604a4411412b87a60f5435d40998e2e1bcc46f87150e6a1b1c02e800f065604ac04c84d9069d0bb62868544831305340de412993720624412837502520bb455287ea85db04a41ba8a9282570cac2b783f70c6222e2094c3750fbe12ac23682150d160bbc17688210ca21e6c3d187110eca2acc11084df08e204ac02e812908c608e2238c6ff0e021b74238839d873a136a094c05d04760564094446d8f7a241c328882086eb1f7c135846d09561f7c39c837512ea1ef44554abb865614d24bac7131412118e15e8abb0cf90dd62f2828f0cf619e415e845b091a282416f871703b61d9423184da825319ec33c82bd08b6017411c871711be1d944ba83fd09ba136c469812906ea1b4239cc163103a17540b1881d02ae1ce43a0446d89561f7c34387bd0e2608842368ac314120af455e4ac385de1a1c0b1881d0baa1eec39387bd0e3e085433d82bd052e0414130446d85d610d434387bd0f761c9c3898ab3042a2af415e8239052e015c02e80b70dfa1bdc37f812b0f821d94360846d09b92af633e867b157712344854ab9836216aa55bc3cf08392ace10a82c100be08e2557c23901aa0a5a553c50b0b862a9a556c50d0b9e1522554c50b154f15cc2a24a9384f22082545c1630ada22f45044a5782c614d24dcc189104626e440b4a3183d224024bdc03512f5285e2e8867a93730a3c243867d0cf2078c1f08a311372172c2ef802301d203cc22b8413140f0ed450649b9890e19f433c81e307c228c44dc80f30046227c22b804314fd26e60f183e1090e104c1c8833900460c344dc497192e21942238c47108da1af2110c21504410fce11d863107e614c2469c3d307aa1ada39cc57510390f7e1ef86be8a0b14141ee875088c70f04315445f91a6193a1e2c45f074f0f1426d434b8a8e150c0f0817c857f25941e54221857e057c11b418983121ce45518a070442216c42487ef106620fc1a588028443281c55182210fb61ffc45587bd120e09cc32842219546281c23182210fca211413c83a714ed118e23187e2844322ac1eb87bd0f821cfc49b89070eca106c50b865104f208843f04a17844220ba4a2c9450f31088622e8220940f20942bf8aa310320f5c28586490cbe22ac3de871f126e106c1a08563030e09a41758aa0911f0644005814711651ce60c4888f0e7127be2bf854492f702dc03186ed0df523061758260911f15d441dc6490cba197c21482868fef0eec1a447458a1615d4324855c8e83142c2a247398fe620945518739154e1faa39ccaa311561ef448383a11041118e41d82790ca20e9e55e87988527142c2a14189903a1334147829303110e8613c865085272a8c1498818873315e432f42938526206a194c9ad0fb10a4e14987f2816702cc43c42938fbe0d54149821507ae0ca43a887bb07310ca60b1832907331a2c412432989fe140c28083d70f7a1eec3b889370e9e106c21e843b0166295c1944293842a0f5c1f682930d9a1b9c387870d07321072149c45b104613fc1498163122e1ef4389867d057a09ac504439982c608541eb846308be09ac4d68083141208ec03182bf0dda1b521aac2eb10490a4e42b81cf8b8a19e20c4c39905ca0e9c0c4880b100e1f7440687f11012204c22e83d1039e20442b6832b13d1081e1098750839f281c0e78213100e20241e8880b08ba1b3439d8a16839f13fc2ff880e8313073c545820703122ab41498835079e0d52149c3d1094e0a4a103c841094e20da0c4caad042a0b941e78207094e1f8c41e81630311081e10a82e5108e1f941d08a0702c61c744f786cd0eda1cec3878a9307ee0c9455441cf839e081c415884d0fce21043fd8837069709e41e7845d0ca21e6c3cc87a30e7a24d455d42218442136a103c34b0fc2209c3fa882f07ae085413c86510f361d4410388c086970f3c149834b0fb61ffc3fb856d0c9a1e6c39e8ab686970f3c1a583558fc620ec0b182790ca22acc3cd434b842a0f3c3a287eb06961b343cc897a86971d1456288c085271f9442287f904f20854328879b0ea227bc46041cf839e27d4427422186960fda0e7c1cf13ea20c2103c4ff0bfe20b20e7c2e5079e073c3f187f7107a058c10a8189940e081c36686370eda1cec3878a9307ee0c941358aaf03121c8c12f420789fe17fc41c41cf879e2ae456187db1002281c56381cf04361d420e7c45d079e1d243b0841b083a136c26e839b01fe223c39d874111be1cc421e843b015e02cc184836f0dce088414882930d761afc43787390daa0d541038161039d2b1e27f85ff0ff92b0e22e83cf042a1d143f68a07158a1b9c46f8ac2958b13fc2ff87e895870f3c4474ab9879e0b9442387e50ff2281c0b1821507421c743a4841b13de1b9c371863711be1d3436386cb152610ec1848aa984d6097c0c48aae9527116c33c867d0b660af429983f5047927be27f89ee874f2a8c5548ab915261a2c3de873f120e2b0c5628ac707ae2adc3f083a7105d2b1e42683a70fcd2b163f1883b074f0e9c3284ac38fca21141d38a7695532a8c5544ab9902e2a8c1e78ab9107e20d441b87e30fee1a2c0b187bb04d62aca55cc3cf15722104428845d0d161ef43e0873f126e2aee3b283f708360d2c26d4ab9879e2ae440187f90d16))) (q (ReplayFast.packedGroup 6 0x1ada04cc163013208ea371c32b117208ec31886e2959717142d44ac9805a0be2563c6cd0f5127761da8456822b045409b45cf82ca27722e6c5cf0b9a008a562c07304a9178e00f801d0bc52b0e16d82dd0045252633d86790a8a03dc4a44abd8182115a55cc7510e392ace15a81d50575296648182b903f62962557c1790a892aae31982369527045409a45df8bbe14b2500c51314012a2e16485bf0cd929de28182170ea10f6635e83d891b70b0c232823911b60fe2527c5151493145c00643d9874a043c43741eb84c207ac131434387b20d0c20f4a3180aa086411c49d384f22a2a4ddc3d90d7526e619a89da9353175433c497b8baa26324bcc05d12f2226644c8238838b04fc0e281a892eb050c0b4493b879e10744db865092371ea4398843a91eb23d4437490187c211f420748f586ea1b32465c48f06711b8e46d83fa8bbf1b1c37145098bbe23d2002c0050a11041608287f28e6719242bc86628e4b1d8c4fd83a70da11c5e0e5866c8daf0b1433644df8b7619b2183c45b135107a6186815987060ce20a2c639157104ae3aa841282530f441fb4109815a0a6a082c017104901661a18732802f005c40d4027828a1c5a00bc7df02520b0c10a805905d60c1c40b846f13a21ea439288d1052e1a2c1d48689021208543d48725052a07a414b87af0e26009c36b886f0e161bf400b83d5025602dc0ac84de812f246c11c405982520b0c10a83ed119612a425882eb00b209ac08280970f5e1ea43898725047225ec14b48e387c22a8a02cc21504ee0164254893a91970fb417583070d161eec476826b012d1cce1ec841a874324d43994129874204a4356882291830f3c20d47578eae114243bc5c30a851ed62b9850b13751cae42984ff10990e8639588210fbe1ef448383a08eff146c322475b8e9e110a3acc11b00a11d5e08d84568eab039c02180768e73039c20942c1842a0b02395c94b10350b061608a4e825304a43f94701858a19b40e382948d8b086c460443790ee193a0afc381079504a6412815f02521b1413584368de311bc524443782be04a421b86c58fca1f8c1758306886f057c10a812905861b1441a82eb0de21c3c365872511a21ed414b868b086e2742378c2eb0de20b0c504878902ae21043808835042a0a3c3aa85b315461a2c1eb87bd0dca13f44f746f1906a211437887018f522344551868a8de30b0c10a89d10ca21e6c3cc872711a20a5c21b868a8d8b057c09482eb0d8a1c0418383ed012d1b6e36e80db15551b1610a82c305d60c1c413846f13a21ea439288d1052a1a2434583a903d212c439c430788c212a44e889410d15057e0af8824844317b42d5415f82be10d409483070fca0bac13582150586088442286c50f5e1ea4389872511a208e414b86890d160ea406a80350e56042448046c5842a0b0c4e8866d06fe232c23d80d901c20a5c11c87130e51088610a82c304421b143d4872511a20a5c084868a8d8b085416189d10cda0dfc46586c508f61ca406c829688f711ec360875884431e741618a8b042a274433686c50e520884070852991c608e2110c37f042a0b0c23d87570eb61d6437b801b0442071c2dd870f053602dc0008003007a1b6c366430782be10d410a812905860bac18387e10de209a4255868b0f7a1eec389890711da1c9c4e88a550cda0a5c14a8473038e1b5437687050a521fac3bf826d0f851dfe21486490cc114a613d864d038e1dfc031823d027e14a23bfc001006a08f4294c52902d11bc610a82c3020a12ac34587bd0f761c4c4768727141208e44e88297052a071409f803508e61b5436c86c10e0a1c2c37e8169016e261c01281a8860f09ac21a8701012f025c082c215058625d204bc21505862744336847311961dfc34587bd0f761bc4389872704720a5c3608035060e1bbc08280fd00c6003c04b497594aa1ebc3d487130e4a2aba02cca551236016249dc4af09620854161877f0f5e1ea4389872511a208e414b82950d120154518477f895e12c410a82c313a219b423988cb0d7a1b64437877f12761a243de87bb0e261c9c18382969277085416185e903d20a542e087290e261e22465c21511950e9e23983a6806700cc1ed841c8e2f163c0d447158666102a183c215044208e436080350dfa02da0afc12902be21243f7826b060d136608084dc860f11bc4e887af0e261cfc10a82c314122acc110823902b2015c1e789af0dca0c1c35b83270da1057e10a812905860bac38a815f004a0f3c25e893b0d15057e38b87e5086a057c135821505861cac26c86888e57085416185e903d2210c14a85130af21ca439587130f6a28243c4866d02ae274c420415f8fca10d40af493b8f7a1eec37288ed0e4e2744336829508ee11e42c78145038e1b6438581a882bf09ac49d4017842a1ebc3d487130dca1c9414b8295028a164c0d4801702be02dc02b823c927708541618739075213663de87bb0e2623b43938ab30442274414b847709b223f637b86d08e73085416186d70dba1bf439c89d10cda11dc23c86d1119708840e388cb0e1d1ce610a87af0f521c4c39284d9052d1c5e3f282150586211413c8a8b108229dc3cd879911da1c9c468866d052a1a242d9858b0346179428585ab10851c5623789d10e0324ec3d444df80be08f226cc215156608e402b80b688e30f5402b83f888db) (q (ReplayFast.packedGroup 6 0x6dc0174c0b8c8605bc16d825898130d242b34c078c161a62548cc0705b60b745484c078c86096460184010a1219fa602c2b902320332601c64300ea0962600c2d917ff0b5c0114a918c7e008c2848a9097fb1a8c5fdcbf912d20b5c5144bf98d462cd25fbc2531386096224bc6b1092d2fd634483a90f0d2fce066802302320b5c0d782b297e317c42f9802e97df07341664b1f85720acc08c8b1e97db0f3c5f5cae50ca12fa62e285ac97cf1224242802296b713fc5ad4be58a2a00325f1cac30cf62f860f0825897bf1324265802e97bb18fc1c8839308252d060bc8aaf0a8e0e445a04bdb919a2c325ecc0f705c12f5e2378a0297ab17442d5460f8c1a183a52fc12114bd2b3e31e86410ac62b3c3cf4bd38672104a5e8c48f0926008a5e7c48508ad2f362d785a903fa06f25e5c5a90b5a146c5e4c1fb03792cc6598867895ef192457b47598c8218fc08f8758978f19242be855e978b08b45e1c22b00192f06305869e89ef13dc30f84f4977f13fc4354bbd823a01420afc3ab02bd2eee175821b04cd021e043800c977307441074bb7831606724e4c9c914052ed60ef82b297672344398868b0d0e10ec0f783a30f0d29ee27f8a7a97630d941a44baf84362b1a5d6c21b0fe12eae1c28368958f2b1c3354ba9901a058c3ee4ba788b2114407580ca969f007425146f18de220a4232883491b703cc17145cf840200ba04cc277013115961e888da802f08c400b45618b6e173a24fc5650ac1127624e801f093d02662b7809891b7085446d40178d06005a573c21515cd2b5e13c8ad69373175c4dc4a85877a2a122a9c3e30aa52cbe2fc8b2e951b145c5464b498a362d2258ec5ff1639009e0e38026831307e40c445398a722d3a590c14916412e96478865497470d240c88562974308ac3224b9f8952118426d4b9d8e7a26ba5cdca0d08a1251e4a3842e9733051c2b14b97800e01da49ec73f1279025e1618096972b01cc5c9c27f04ad2e46039843290cf0d244334b8f858619b25c6c64b0c892e2e2b9855e829f053c0c84b89829e191220cc41913592e1e0a38190970b0a144ea4353829205fa167c353059d2e0e0dd85aa970301cc12c47ab8f5619325bfc21304c52df6219841494c7084c5314b7b801201da5bcc9cd0d112dde21487328e9712ac1e7846f0e9513861bf837909c12dd627f89a496e716d427f89870a5e0af40ab825296e3051c0bf4b6f800e032a51cc5b314712db6345810b82161072361c6c30e912dae1e789e896d311e43374b6788ee0c9c1fb4b6587ce1912236c93511a211b2449c3e911252d8e0b9825896c31ef43dd873f11da25341fb497986ca1142492c27b12f201744924127824e1372352c6a50cf92d7e326889b0a612d7606482b896b716d42974b598b7a19aa2c4c43b0b121a1a5abc067086527b64f6866a96ab1194335433d86220cf25a9c0c908ad2d461888338969f0c445944abf87ae2afc58648978096225a38ac3e30e29253618e894d0cd5159631c8564815702a4055804101192d36039840e96970c4c2d44a3b85aa28ea589c64b1625106631a841882b321a40ac4b49837616ba5a0c25704a603cc5a04b47844a094c5a2c2d105a6008a5a1c2270a22095c12985450a8e03cc1c88b4183c6008a59fc1b90566080c2d54b3d8afa236259dc63d056a0aec07b81d500452ce63a687c087bf0e4c07b802287bb0f741ef4b37844a2b1224bcb35092e289c48586eb85ae19ea06cc4430876041c06c86ea966b19f433c82d912152cce1e8886a9663174416e867c965f15ec0c6855e932316f44c843c3874e136c26e83c301ba21f2596c01b0f0217024eec3e113ba25aa595c0f701d60ada594c39106712c9e2598686964b0e0c1b34b2381d2032a590c1d303792c7e07580cc846f09bc1098236963b144c32585669637095412c828102fd2c663528678883f144c2f68560874b107c1d2841c962f05840ad88788127020404947438e860fea58ac3cf0dc701743714add8a26180c56e4b138bfe1a6246ec6a30d31183e30784f88dc715bc19588dd0dc52c46235866e897312e43454b0f88ca27a245cc3d7161d1b8e0b186e30c6622e2587c4b308392c36259868a96170f5c253841c961311441de85a882071814264869e82030404081868a960f1a7c309869a87ab087c1ea875093031c7c49b8980960b0b5412c4b0388ca19ba580c6ad12192bfe1e8846507f12bf6359890c95f715ec2af4af984060bfa25dc1b905ea0aea1a2c4bb068a106a57bc57d0cc52bd62c282868e8f0f444bb84b30e8d026602e809895e711bc4d746e382c615bc3714097812e19b2578c1910acd2bbe22d866e95db179c36e410d85e60984086868a8dcf16f452b837b0cd51b2e32889b7083d14ae37386370ea2237c365879b07f608ec295865295d70f84209472d89521a2c21e82e5015a0ad21a9c6c10e590c16182835295cf0f4457344d9895a1362574c08508390b36360872d05992b9e02e88da95cb1b343cc4ae381c6037c4cd4ae18586298256fc2f103da1a2256ec1b90b552b6e2528a828a4323b4290866a934715b44d145218e7a1d4429083f6917b0f5c3664237917a08da4d1c27902c613fc4d140a7885a029a56cc5f70abd2b5e2b681631347268c3274ad58242046c15b4ad38aba2b462b18acf8bf20642566c5010a06) (ReplayFast.packedGroup 6 0x16ac2f78300866f1edc0ac8537190223fc19b8121150a00ba19bc7b702b214dc47f82e9066d0cf61f48a6d005d0cde6518bcd066d05660ac88ff0f6e0cf4646830111fe1edc19e8c8d02b20f8443a802e82b31edc101815915910cf64b68c7d159200bc63d8451150a0ef419e802117952f360108bcc9593080c54f8bca9203032400647b791fe1edc29f8901193e2b22649c89319121142564cc9315920bfa64fc02d03f607d463d8a0d16a6115c00682a301820cc464f4ca5805e0ed45a9c3e916a5324e17a8bdf05ea2b244498c891925271611489c499470e0c18683369203240417d4c9f83ca008a480c9010d2a2b2426484c119161a4461482f8993b31e44d687c6959300ac5068c7c920323fc63d845308a204645648a0c91f7129464f47b791f60f8448088ff188203246448451054619fc06082af191a0b9465182ff15f2045c01681f5001a0c2c1978311004607942698463094a15a464e857b02ae1edc0c04ca385ea324a64fc31d18e93226186800c97532ea43f84b9b87c2327c22a490191f63234644830104062e6c65181f51201328e64488fb191a0c0401684d3173531d6637868b0f7a1dc44838c74994313fc4074c9f98e2103a480cc9d188231c44804c9d89ca139c3154b9b91f60f840168b9a99370c2c1a44c998f4219344104c8991f6310408c8c8909921a5434884c1192f322c614802e992b09fc12a4c8b87120f2a644c8fb18ff0f84629c1e908a123ee644896d18fe314c33c869111f631f417f4c6590a2215c27f8c6498ff23fc47d8579192e25b463e82e5063a15a463f8c8b005d31fe4b6845107ce0cea47dcc8912da31f447f82e504060bd40fa8c7b08ae114406482a3055a003433f88fa98d3217c41048fb862231a418e84a50ad218ac32b86b509ce13ac639857b04d2005405588fb104131ce63f8a7d0d161ef4483864f18e5195e32b8644991323fc6448c94992f25b463e8c92992b25b463e830112da324e0178c91899231ec2284c8b894a12fc637868b0f7a1eec48388ed0c9a20bc426885310b22f5c4224b23964619fa644c96d11fe31ec644845098e3010c6384c8983ea080c634862b0d220bea63dc3e707d2003253eca7d10b931a61c4833e98cf0e243154c61803e008417048ff98d2319c646802f18f6318464588fe98c3144429f8c8891ff31ec63383e104563174630416f82de079247dc8fb11fe217247dca93190631fc3cc88fb14f9318663d8c6918ce3234017851719120bd462082a30cfe0f84506845103ea080c005833900420e243158c6109ce055c25283e105ca15a42bd81850f6f103c0398c9110b21edc42e4c91991e209447fc8ff1905323e426885b10a61a2c48e8b5a98f731a46338c8d005e07ec10183e118f6144419a85ab141a114401782fb03ea080c34884c1079618aa646c121023225aa630c1f50406318263dcc7b1917146c6404c7b8052319c00580071882032c00f833898cf31a40058c7b18ce144429f8c89005e031c0908455141a0d7419b4c89845607fc0aac1b502a9321e17a8c8585ee00ba641ca930c9d31ee6348c7a9903080c0fd85aa98ff1db436388d10f421a2c327885a98f7002c19d83370a2214fc00f838318f631f6090811908a931ee003802f1222032c0fd84570c860552638c0e7019531a60158c69005a0c0463883e1099211441ab8c7a925708544954c7b801615cc19c4b898c962e242b34c71801631c41ab83368e871d0c3264c7198d200b40158c71060131e61e7880698e331a4015800b000e31c4065801f066d316662c882a98e3132422a4c698ae615e46344c6d805a31ae01582fe98d315ec63489dd054631ac63684bf075e0ef46384c77954a193a63ac64d18e7214c4268a7b10b131c633f802d0016318c01083388f6f2a5c3db4c6b98d20f840058c6b08a131be42d885d0c9a226c53e4c6d80163124635c357067131a62b98c6780160cea632cc65100531262648c4898cb216c3f7885102c62d7a631c20f18c31ad43154c138502304a62fc85d0956211a62ec5171149316e4a7868a8aab15540aa4c5988de210262bc4ff16bd31562aa864498a71154151867e98a3084c12f4c4f8cd6205c626c46f1035312e325891298931144623c3e1067531161c483369887008c1ae8a86822f07fc17f4047822e011c046497989fe177a174c3e712f10b9e17382e910dd2c161128b0488331d2438e841898830f844ee8a0d08ad14a620980530a5130fe315862503e207442c0820e976f05ac5db4c3d8b022d0261dc5ff0d3d30e63208256985f142c0c58c2e986f142c2ae85670aee064261ac50b0aee05b60b688b2986705d412d4c318a1615dc2af40b3815e02ca60bc6a3182d23762fe88dc80ef10443c9807695f717d457d456580ba20142b28822985f15dc2b14c2d8a2e159c615c5f70bf200ba614c1f50c55309e316862503ba083a612c7050da9308e0118335081524264768a4084fb09f4007865512120252610c3ad0691307e2138bd1081d029e00a80a695db17a45764c1d85aa248c12a806f1215110623284409837188c30d81e498330f844b5845101820d740114a5b85ae296a352c4910d492a4e13a87c889f713ec54984f2982f25a46078c158cf619e424c8ac2982705ac1294c118cfa19e4607c5db15851fde2af87f70ac530360b98548836f)))) (q (q (ReplayFast.packedGroup 6 0x55425f8397027a12941b6831d18de31d44dd87fd10aa08dc17982f105960b2443e49bb98a61ffc42c884d04260bcc17885b509fe177c43783db1375314e3268aa50f36117c3b788ed0cae0bcc624465798ae29e42da8656989317a43fd88410da6213a11bc85310961ff411b87e8972707a45a9864b189217d464d8c5317bd2a3e28b8ba0947f0ee41de856682ab145c0aa818f005d1bd61f085730675195e32b87ec846f058c11b427d83760aea0dac04d02b2089466581b5071e10245f38b45147e25b20dac579009a332c1f0827d080e1bd40f4833912ba2d4c0108389036a00341f087571246089428b8645171a10cc2a884d3005a318c0b58b92836b332c1f0827d009a101c37a895d06720e240f48757124608940ac831d0ad232ec2bd854f188e12fc28b802f151e06d40ab82b3057a208454b8a7b109e315c42a4a7b94c21dde669881c8deb14fc225c33512d909f6026892319960f84207806d089615cc0f4833912ba1d5c0108389149e15ec1128645171a1544269802d18c5025613e87eb10b2213442987d5001e13fc2da80810a5a025437a877684fb19343cd876f14f61fb413e87d694f7335453d87d104fa1f9a66ac7d304fa1fa2669c5b5103d112e66583e1081e01b403a8b4d009a05642b981e9067225743ab83890896003213ec08104f9112e25f844b0c4613ea668c2590142094a547c4bf09ce2a3a665cccb0675333e237882c99731e6c39e8cb88897089428b802f031e06d410282bb0aa2112c3224a8f805e055454781f30c552d7e19e853116be1854417885908de211219ec33d109d333606384c308a9332e29f8aa882ab0554017404d8af201323dcc02d0f7133261f088c3081d331e3de871f0d8933161f088c318822834661c02b18e1330612c8253050601e265fc66f197b1edc402404d8ae6013265dc427169932de22a8cb7019532e642a884315e620b265bc3e908a132d6439880499670f3c4194cad8986115408884f8994f01c460f4b0986c62c22405c4ab1015079e60f828c83530a6c14b81e70351320614480a298ff0f3c40b4167984a059a639c74301c227a2572cae50c99314e546800c91332264327404180820032623c28d0ed12f262d481fd0b5d2eb6062800c96eb192c61d4af198fe31040e0840e94ff075412c4a7d820a2012519c2c3053527e628d81b70b5501362a7804c923b265c40d48c388a2070422b454f83d217b44de43b184262eb2026cc470099070608d8c70809b01342a78c53094a07042b481e906720cec22b801f0cfe02b453f82bd144a15ec3b58269104a2a0c3de87bb120e1c9c32a8a33102101360e0895d009a0ec418e833b0af612942b488c3123a27e453e8427152d2476408884d10a621642da88ab123a29e253ec9f9152e2d3455249f998e6193c578879b0ede27e2461c85b14fa1fbc3638273118501364ae81c103d20ce419d801f179e29fc021804d0af6001c010856902fe2dd4630825895e30bac40949f985d627e2542c85110ae217453e886d140527e64068a7b101d25760f48339071e11420e0cc470381195e0b188008a9f121c4ae43b188fa257219ec84d105631645b541c182b2192c2fa81e906720cec34c869f003e00845e786230996132406589f9000e00bc0e082050a9e1912180c98710390a7e40e8a03103d0566640857f0602320457883e70622056419e8be708fa2a1446f830b061a0ec417f858503ea2f2432b8ca5053d0ec617a8ca7196222841d8802e994b08946524c818ae632b2542c311061a0f9c2d78c8110d20abc22c8121150932c617a84c9005d32b65788311061a0c040ac833d17ce32ac6564caf84de1fea656c159067a121c1808af1061a0c2c23e83e711be32b435a8bc905fd32b617a8ca7005e18841d78c4a995706cc2d74ca9877e00ba653c2f505ee00bc26485fb077d237e09088de979300b45e44ca584560602578c57315e125b6112896c993f0abc22c429f85560a7c0f24c97824200ba478c8f10c990cde1f38336991b08a4006433780120d9419b4c7d8906008a5e4cc8b179130a61e78830979b03d407b8258971302043e343018ae60c02564c9f908b11b2636489ae860305641808b89024211145648af1150a21a23dbc2c30fe51a5655288208603056419e847d0d2a0c0409087b69793080c6144301867a1a541f08bc911be0c025bac105101e20344098811175216d45ba4bc982b20cf41f0802d141a2bc400483368d2b056419e847d1712048434886950992325a4aac95514f12e2619e83e102b22bc4004830d066d2bc60ac8a6d871e0ce247fcb8915e10cde19b845891bf00ac08c8a0d08b11ede269802d060118563ba86c711be1e8432689af105d0cf60ac838f067d0cde07581190195056647f87b702b20cf429b853f19020cdc1998c8d0c2a32940064615983225ac0d982a30b5618540f24337866e04840ac87b7067a14dc6408ca314d90cde3db815919460cda4b6cb4504b10cf619e81590f6e0f840f48457055e144c2d7433d82b21edc47f896d18fa2d4c19b833d14db29b4542c3bd005d29b62d485ad0c7e0abc22b433d840621a4006433788a2115431f82af0b5d05660ac8337191a1edc29b8c8106020cdc64687b702b214dc64088ff067a2a143488695098216ac64581bd03a218aa19ecc8112d60cf4065801d1792) (q (ReplayFast.packedGroup 6 0xfa46244ce982f62f9c3c14ce7870a1162638c96b15d6046463846eb910a17743754ce5845a1dd258ac36310962c5443a4c8186c6320265cc6a30bde171465c8696909729744254ce385ca1a723c4c2790f11338610985288eeb111c3ba4cdf80120da266ec07b10a9336e015802d0bf60be434e4cd984360a5a66bc8ed19aa208a4c9c81310620f3c4c94cd5853e316403d881717ae206a1d3c45b074d333e17a8a9d0019332e40287b78f6e19b265cccb91995155628c83650aa9332e4428998997300742f7863917aa07544ce497d803a25f2652c63d04a9326631e806f192932462458c010cf5323e1ae8c009917174433f4c818ece306263ec0ed01de095263aca0b0cf131be6208b5c98cf08ac15c4c6583e218aa631c1fb0569315e10a86cc98ab121c4b481cf0cf2242c50580e918822baa54fc75515d51b3e52e85f3153d0fce3b7871107e61d42008c6cf002107962e481e48daf16fc36b434f95161b42008c011069d1fd61e787f4977b14641b28766924b08b44928bbd005d314e060845883cb0b4410681b302ea079254ec51b04562a72624c22d124930665f38c1882df06c40b74105820a20325ffcac30cfd2e4e15a82b301822e4a5dac37f0a592e4e0d9802297230df43354b6985962da25acc47316b10d4e0e9835295c711e4571866e865b0cb42de852c96e71dbc4768b7296d70444072813496bf058c5ad4b5d80da2baa5a7c02b09860c5a3dfc77d0f7d2c8e037825a962b03ac22c412b947a2f9c095497d87c201d44be4a658586085414a4a3d97ce25aa1afc35f192126ee2648912936708b45ae494392861a224becbe7082524e61f3845308a203041ac8022924b03244498ab3056a11645f388fb01ee0e14251454f8eba153c0be48fb88fe31f246bcbb502f9212e1b18a6489bf0b2426f47c3859219ba3c1c40b1722104a3bcc48512d91dd65598be686bf0d7c006476d86be00ba37ac021169d1b1e48182b903f606fa2dbc1df05c5153e0ef82b6809b15e4026411587ce00bc0638458809b013408a84870b6d04562b9854f02291a3e00a8c808caf214c5b5882c8bd725b411281d3055116de1c78573067d14fe41085378c9a13ae3cd84e791da0e9e14f8822867b08b400642cf844a191203dcccf108501362bc804d061a0f9c03d845082b313fc42a407b809a0c341f3800900f6056422b875716450a9e3258c0682b3013418683110aaa15cc08ac31d0ad2045442c8853109a16d464c86c714f1045618e85690c9a1e6c3b78823012b20746698a79103d01ee026830d07ce115c060809502b2060449183110aaa0c742b4857b0cfe125c0608115057a0054004807b085a011c11b80a50d2a0a9c426882f0fd61ffc58a87d4854f19343cd873d103a315c15387f302c624943e142a78fea058c3f041818cfe0cbc5ff415986622ffc33f4095809a0f9c186845701820c442aa809509821d5c264802f19160b3c185800902b20c742b485fd022a15ec3258567030e07e40238181171a10b400a822500f6029434a88210c9a0cf465c41818af623cc18683e708ae0304188832f004606041538b8c867b19343cd87990ede1c6c32b87d112fa1fea0c0c18118350b3e1988023035614fc2fe82090c56079434782a70a6d0aa65a282b2830332941594095809a0c34188855507ce1d5c22b8159067a02543118613061a0f9c22b82a9054e1d5c18886b5097e26ec01740958af615cc31180c1051e002c0ac831d0ad20604118822505660254010836d065e05fc12982691042193c51e879b0ede1cf440e881f14f216dc2da883115c60b3a04ac225063a008c19f81d304a625b4134805300e602520c0c4a506220c740c0802106da0cbc6328b93005a0e9c3ff885910a6213441787eb02c6084c27f826b16b6323c46b876d05e60b2416588d10da22bb434343a7802a129463b8799126a134c27384eb051202ac1cbc81713661f220c0c00b03021294181831d086a008c0e181e5034606ac0178397097e23ec63785eb0ffe2164429884d0fd621142da84ff14ae1db43ba87710ef21d943928599074e24e22f5c64d0f361e64483876f11a21a1c0f786f50cae215442185eb0f061c9237ac64d0f322344343879b11da212c5168c48867b013418683110aaa0f9c22b80c10eae05642b9857b067a089437a82bd104228f651e8b0984e61f7a51eca7b10451bd618882b3147a07c437a4a3d801628f40df433d8af6013418683e708ae1d5c18885550ae603040ac8b0914de01341f3830d0eae15a422b80c1062215542b9857b02b22c2419e802f0bf20aa4153802303b626ee62a8204867b0af4252831d072e12fc3fe8c6f03b631d4011832f067a08dc62989bb09fe1ffc0ae8b5e9613002c0c0831106162c240118389172617e431581f103e60acc31e85669727002c01781bf03220acc31e8a3e96130c4451e82090dea079251ec02f0ffa0744159863d029e28fa3fec3af077a18aa37ac1ab03fa319c011455587ce1d5c5848bc9005d14de29b864484fb191c3538a1c809b15e402641b596a600320c2c22b14790556115827c809b01342b9854e827b031c15d404d8dea01340da85730af60cec0f4833918822d4c0108185001a08ac28b813d0cfe19141548554827b1bd42b9804d12ba07a43ab8569036a15ec5a98b93001a0ce401081850456) (ReplayFast.packedGroup 6 0x3449c8d45132a045418988c4932b1acc2bc8649041226544ad48c58c9215e463d815911ca0c5c6a286b30aba350c2b185e50bf2031c0c386450422053c32f865d0b0a09a4277808902460b944628824932b13b432e48e58af219242f68a01094624e41a444a3836617242d541598dd6056431f85170a26293c0648893062e116437a802d06ae128a18bc0c9133e224a0acc57911ca19240ac896318d62654324857902b2002c37588e505ca228c0638317069208ac2bc86490aba158c2f28147029a0ae415e82d3116a209434487bb11da34dc411431782b22394375822b0c9215e445180c7132a002c18b8d4d05710c5e53883171367007c537499582b208ac37588e505ca17b40dd8a890b5603042d982b9057a212e41288231a7e12ac40d41598af2192463d81590bee343c2ae8459068e24020acc6eb11ca19242bc88a3018e212c1728d49132a237c22c8453042208b422d800d0626157456785630bca205c49281590a43200c42b885109fe34520acc689103a1ef43dd83cf0dca14840ac49258af219244ab8543032a183432f484b8dd615e44928c7b1095249632489251145128e25181bf01ee26ca0d7c1af0571267e673899e932b35246894925818e29cc00683e91249228e6a189111146157a492cd4908a61164538838506ca128c00680f5045a318c49248e58dd631242bc8649149e239401685f715b215741a3800d19ee08ac54e818b029a290c15d80c1057a0d042bc8d3d145616cc48f8391114a0f344ca883310921fbc42e885108de0cac4ac8a84932b208c69b87af0e7e24dc40b899500a6095c141874b12fe1f3a4cac99506560fea472c5790c922394005822b12c600bc0638d4f857635360a683490ac523963758c490af21924472800d07ce35146a58313022a11642fc80c10abe128c0f98393071618a26a2c45108a6031c6a18313001923966248d4514ba00340608c7b11c9352e37586f50af219242b1855d001a17e42e783e7037e031c6a48a71056d21c61a388709a9308944524d47845631726a2cc9115ba00ba509c4ff142504f62af818f029a04f40174d438ac6173c2ae472f86921cbc0064d0f876e0ecc2ae45858d6616146874d1b95f2346c17f4d4183ae26ca1cac35907292f0e63189b31785248611689209a7f1a2c4a0866c946b18f431c81b9146909de418884f10021fb413b87d69a7b083c0e881db056534ee0f08182927323ec49c426384c602043e44b4f879213b45a74d1b83ea18b2666c00b069521fe686887f0a85324653980c7189205540064a73805200ac68d49a1850a29ca09ac6af0902268464882d918020e3444f84f909e633342158134974314445d04c6398c60ae269cc62f0c4a07dc10740998f921f7c40e87f30426026269bc66f0cda33742da8c589a6b082c0cf4d33903e2f5c40e477f84561dfa30bc617033d2eae22c8bab08a534c60bb85448723078c171433f87220cfa697c6470d4e2882669ccd3104526564208995109d34b610f86be9a570d4c0bf81df136534a600e817b1169349e1418d229a4b160c1408b409a4708945a28b4704aa05ec03780229a43152402685449a3f2acc0df4d1d8996333e17b869a9923324433c44bb999e08b406484ba9a370d9408a4ccf8c0e06e466785191a330d942d846eb8d5a1bac59a45f186c617c45b288ad0019345e1168a5f1566236c0284c538d161a1c17285e515392d9628c8b6490970d8c629884a9a2b20cc4248cb310ba2a042378213158d344e01480c708a611641c28a710dea128c15c80f5124a344c1b4800b037d344e1b281bb00192b0610d8ac0929b11bc39e88ed129a2bca626c6a312622214607cc0f133121de2868876980f31343354a238c5a288c313497792ee1f625c2c6a7180d1b4e3568b84845f0024005822e8bd317a43694af187c22bc25f9c00717e5344626b801688830f442204a278d6224c45138c1095e32bc42054ce987c233a2492c0c912492fce5f980ce8d8f08943634c1d844a30725f1c02117c529661128a588b9b14342e64b1589922c5266dc6a319b517ae01085ea998b10246624c35801630d2567c00b159d025e10a80968d9f00743674ccf8c0e333a519c21514650cde19b82e8996304846584c13844e304a57dc64b15f52f3e1f08bce9783192c5e04a898a362a22678c51119e132de1188c6886e30ee41a4430586e20c124dcc50b13712c961868b2487bf078c1ef42ed8b960bb2656c0350351299e2408cad134219e40f18a25196e0b7a4c7c62f14ce0f2a1edc3db131d2d0e0b98b429a1f10ac687466588560a0c3324d0f850a1992686c5d90a85342e65185429a1305cc4594d0797922c842d74d0589561ea44688a829a07313465f46e381f2044c09c4277879e09dc3714d0184da1f2267fc82b0b2a20b267ec46f102d039e02180e700f133ee1c9838b0c5d32de07480ef062e11541d584f89427200c3f78cb3142532b63578481134219e45618387071a32b465b4c0f981e19f22efc32b0bbd33e60ec81db04b133de0a3800c99eb2f5c436c86d14f133ce175880699e317840b88548976b0edc1b448f791ee19fa556c37b176929ae3028a6a8b9b12245f385cd155a074c2d54cef9102075417040a982260474054488d86ba2232676cceb0d3d32de00f8393196d33ae016802b05f131563518c549893))) (q (ReplayFast.packedGroup 6 0x4f4065847d09821c6443a82e916ea04641a489111639032e09e85ff0a26045432583e101962dd434b8337162a0d2458e855d122207fc2bd861b023216ac51e81b10321032e09e85ff0a26045432589bb0992132c5ef8785165e0eac0658a70875717fc28983ab06ca0d2458e891103f22c4c30d85aa8757144c52187ad03f62c4a0beca930ca104f62fa817d027a04541f083ab081b192c34f8c6b081a1454451440d8c961a7c17c8c6b03fe0d2424f43ab8c9600ac67f4301949e219c006417d8ae605f211bc53d009905f609e81150c9626ec2fa8c55160e1a5c30d804d18e2116c2b4853e827b04f42b9817c827b31544dd84cb099204f40178357046e116c29f84eb060221342b787ea860315ac32882730fcd08de26584c90bea04f401789bb098231541ab864b134204540658349093e07cc4d1833916520e2431440cb802a0f84004851514c61e7c46184570616103406580470f060a2421980e5014504f662a89bb0ad204f422d853e827b08dc09e8b29009904f632584c90996268411b800d1376130408a813d15e108de4dd8c55099604540048301046e2082180c04d1882178c06542378ad226ec260864d0f3623b408a83e10f0615ec2b489bb18aa208c14f8ccb0cd20c0411b43578c96182c0c6855f0357310c24f417d8c96132426589a10a1605f41998a70827b2d5c5754115822a144c2ff84bb17be32046428b74822b192c4dd83e1022a15a42fa85730af604f44ca8b0713ea1a5c17b861b009a06ac22d8be7090a0a8c1ab851707561124006854d0a6e1a422a6c06d1a250eae2a6862119510d5e2fa864b027a045458382f7132a15ec1f0802f06ae0ecc47f43578c9604f408a8b0707c211641568b8c85471454438802e83570f8422884531126030415182af0eda00bc00683b306ae30b40118cf7183504f608a864b07c2132426589a1027a2f9c22281ab17be0bd4672800c835717d428a8cb117be23cc0d582090c3608140268557063504f632584cb099226842608115027a2f7c5fc89bb07c22874006861b045a03245a9804d18c60da43c189b2827b2fe426081150af615cc2fa864b137632c45ef88f30c46186c02683e10f0614542b48645042204f422683130ace07e445882b712720af4552864d046e14a43cd88010ff623b44c3413d8a2a0c6c22b85570562081208ac64b07c204f41af81e9022a132426586f5193617d46a1879f16a200340648bce86bf142c1998ba1067a191208ac99512ba07a42238114827b192c1f0813d132a17d434f82f7005e111c1d5845111260d7a1d5c02f07c22f9c54783aa8d23214c42688590fd624e427f8a030ade31dc3d743ab801a032422c83ab0766127c0c8820d0c52078c6a044478c9614544bb435f8c96343c28b835e827b192c4dd84c90996130409e817d0bea286c01786a30d22111c4d1c3e10f062bac205843300ce003428a8b2f1162334c40e493990a621342da88589163208440e881f0fe6268c3ef444797ce121422381ab04120f2c49c82b682fb130426584c90c9626ec2858d0d0a8e350c674817d17be22c468bc18d1861345642287f915ae1f9263bc771120e14bc63b81630ffd2b3e620840a94e313242658a669377191c4dd86a70af217d453886970d32132c17c81ff159e228a4ddc6470d4e26ec2fa8d1d1437286c0174d13844a25b416881d3057133fe34f811917561164676c3130f3d339e1a4855c98d718246764c438a2a0d225a7c6470d4e0e62567c49f0a2a0dc2546c5f5114104ae1f0812a88331ebc476893708322a62542c1e90b5a07a429c85b094e313246254a6f84522292533c3491a851abe3578a6694c7343c1898d429487180c2d849cd8c921efc4e686a71a3927363df86490d4e09f44dd802e9343002c01783490c162a3209ec517045600bc643860b0279267e63e8136932b0bd45e049778c120d1c2ae47bf826a07f428a85170a261efc06381210e9524e61ef86288f7f24e40fe85130a2e190409a8a4f01921efa49cc649026a15e40ee86b3097e346c49c802f124207c44ad4939949e07f23dfc7b91249166e3df859a924b0bfc279474b8052003411684f28deb258c01746eb939a1a1a27cc353057107f609a86490af21cbc0fe800b0456258c01780c70242353a0fec649026a15e439786eb18f6352437a85ed1402128c1a08c43018207f426184f9001a0d942d485b3104a205c411874b103507f645181fd005d1bd663d8d490dd604d449c80290986031c27c800d124a0c4c3ab86f514e206fc56a4925826a24e401480c702421bac324857918f6352427c84c30e5e12942ae85631a9617940c8845706a2281c49285210d0e1eec47686df104633fc699881a927319242bc872f005e134c2fc81f70d660774316472f87720ef42ae44f9823e048468b44f39a3e0aea18bc42b134107f630181b90b6224841b2800c83ef07dc0f9855e83bb1394274865c82b307e40fe855e826b05640ee85130a2e145431f8135062e003209ac135005600b400682ff189107760ac86490e5e15e435985f7078e343c316862503ba23ec27c84f308aa10ac5b548e59006298c3ec48c592ee20ca397c1590c9215e435988e5118a001c005822b12c600bc063865f0cba10ac5a7872f0692158c0a682b90576044c14384f908fe2d12462c1590c9215e44728c7b062e) (q (ReplayFast.packedGroup 6 0x17dc2fc8ba2808b15e42858649001a08a4692804500972b4408140458d661ab42bc850b0c9200343c882290c8a0fa424e86a7009e012c02283cd1a4a24e429e813901f20b4c49e453d8506267c29e493d8de22a8c2858817104a208c5b08a82927300ac1a44921805a083a48cca210c1a2aba47fc6490cba2376359881a9187157c31481f7032122c61408c1304aa22b6036800c812f025c40248919566236c15a413781de044409b47538f5e1d4c455846107ae10f421d866b0cde0dcc06b8bee835f08ac0d7488d828e1fda378c6f1107a211c22e883090eb09bc109856b166521c653b82170b82219e283875090bf0f7c60a48558c9227522b0cd0f06d1134e32086430635133e267803f09a50926124864484671dbc5ad815d0ac223b427f8a03130e2ab411982cb0ea21b541ee847a908b214465988330f1a1ae23f5c64913091ec61128255168e01d40f080228f4b2a0c4a08cbe8f1b20cc19588508e4b20743e4821b09911a4e2e4878d0c4d1a460bd85448983192c4ff403f8d2200fc26089f28c17192c30586968d231aac01f465789fe2072053c817127a0fda01fc0a7007e2a322f8cbcd1981132e18983488993207c44884ff157111360638baa885b176431441038a1615cc2ae40ff83162bea053c0ff014e10b467581030c7218ec58a4337816e04fc14d40ff885a029c07f803f0c962dd42ff8697066e11341a48a00889b144c2ff857b0c360d242d58b1d088f05340c8442d814e00fc216844d0c7218ec349844706c6327c2d8444d814e00fc223860506c622b463d8b1508b2190406485f0888f321c216c0a7088e18e431d863d085a1814535887507be22345c9442d885a00fc05380ff192200ba223c03f1876029a216c0a7007e32e21abc4ff059f09bc22641eb8daa1b4435f842d010607aa053c0a71041087e28b8768819705e42a540a781960d5c07f803f0c96029c63585f50d3e0be440b8823059e1e6c10f85730a16253440d42cf8c961944326856919fe18fc63d855f03162c22053c64b007e17d434f82f706ae03fc05384cb0ad200bc22386150a160eac167818710be19443cd87990e36208c1728c51099118562b5881c89970d5c40f80a70c9a1e6c39e87990e3623b4325803f0bea1a7c172828f1036208c2378bd70cde266c335881d01be16e41d58bef030e32dc62844c9929a1fe2167c50b0c96032c16788b302e631ea256c1d3037d11361098bec885b1b7435b8083074910360298b0481ff03fc305803f11410eae2858b8a8737283443f4177916a05dc011433b895a2ba207fc0cb06ae00a4016803f0c962f044ca860b03fe0cec07f83ab043e0e6c422882f1022214c426885912720f3c27f846f175d0eae014802d07561ec21cdc64d0ad210321abc03f13e90cee00485150ace0c461f38313174d03fe2858c08813315d42858d42807f2f7c01f80990c8e2e142898607099207fc0fd8b1d176216c2048c46f0f361e643d189070e7a24d43b289fb1336230455b84db09ba0e6c0484099904200fc07f83410c96144c59784a5014e0264584865081ff192c26584c90756280201fc4c90bfa00fc3238b850d4e15e40fa8a22812303fc04889d6814f032c40b403f807e15cc325850b019613242658d430682258c63d8b2f094a326c188864512ae090c053881701321eb2188c4c9099600fc2b9864b0a16350c64d8963165e0d2a04cc799126a2302024c56d0fbd00fe0248c4d0196132419d803f013221343f3884f0ae209de32688ef19a9026640b82770fd615bc04c42778ad6193410fc79b0f3223b466a871913250266422885912720cac67a8852807f207406584a50092132419d82f50c96237401f809910a633742b5832b0cad026606584a50092132419d82f50c96237401f84cb134217f410f82770132211442c832b17ae246457940998ad6026213bcc9b0622350a10fc0cb094a0124264833b05ea192c46e803f143a132c4d085fd0ad2186c0268099108a216449c832b08de185453c4099879e089463d84a50c9a1e6449a8ab7118201f41a0809901920144029813d86561d0a04ccc7b149e00342b3831b03f2113415d403f905e20a4416882b0fc220c4584865109fe15ac2da879b0f321e8c4838a61134a1dbc49a89fb057a07240ad899100b2240c3928b17015a0f6c0198083043e00fa024c0cb0c96132c26489a118f60cec02480cb102e026425283b10512029c40f881d0d2a13fc1e78bed13061f52053c015019610b426584c9015604dc07280ed003e03c4053845719be1e9204cc811101e20345d484ff1355012632582f511ba205c1448049103e09dc09e8099108104f627f85b51a2a11bc09e86908093005421680ab026e039407680ef014e012415a433b8af60d5a024c0490f490c46188833a8f6300a4016864b16ea144c451406b80d6104a1d9c3b308b113ae410826909d51eb60be88208f0b10644c3477d87be2f821d9c3b306262eaa2ccc4ff12422d4c11680c903460d4415a8599057a1df43d889868edb08943ba413d954a19443cd88ed0cd604f438cc85509fe213a311cb2114fd18862868d0c8aaf0f8454f84528a9b07a419c85ad071207c4314453f841a05d40d044eb89d6194229ec015014514de28881710a8912ee28480230cfe077c2a2413d909e200456b87ec822b03145d540cb87c2) (ReplayFast.packedGroup 6 0x192432f824d048204e40ff8b290a72002c17cc30b15a507fe0ff802119f2263a09cc5790c92197c13481350852003c22d8159008a104c575863f07c6238c09c8a010ac6061c170884110861f3c3c2884685c3208c154c461103107fe69c8389131e2d440fb820e826b003c09a804a82b31ab4608413588b600fc3538c0f0de1013e324851309a229bc006404b801e206c022804b139a003c551804f0462208c40e8825102e20641958af30e761cfc468875280f324dc3de8752809f08943568b3505aa19ec4858bcd01d613e2025cc7f001e01142bc864900960a0c3f5882510361b0c25589170f7a1eec49b88ed08360d045008cd50e322b04409404b801e01142bc8649085e2c0447f873304d21b0c40e804b0682280403c84ab122e1ef449b8c9d153613fc09a404b902e1b0c41284ab122e231c460400f944e19242bc86b3134e012c005851515a60c4c00785ed0abe06440ac85b0801f19242bc86b3134e012c0058515009e2b4c18a865d084a01140078d4900f1013e35985790c9217d42af819103fe013c0ee869c849f32cc01f87b0801f15e432486b30cba109400789cd0cca205c02286830d86197c134824b85c22012121c5b30cd9003e02281fd008a1acc2bc86650c92269c32e84250096002c28a8ad306820c0c3d8800f102e2074121874912fe230425987cc84870cac3b7873d07aa2d9c4d7847908ca1f8c2f18b170a65003e3eb87ed1062213c210800f12fe15bc1d0834c83fb195c40f404b8af2192435989a70272012c0fe8517173107f63248579008a1acc4d3865d0272012c0fe85f50bca197c127824304960d4c0ab8a0104d21094332817f15a6008467c81e109fa18fc5da862f144e077427684510f62099415483eb08aa20343ee88130ade0cac3b9846510110aa615c82b302322be2132c2e505661b0a0fec55d093e145c0c88b7103e607843134139869230840168310809715e432486b30cba10944d38665008a28040258ad309fa18fc3208a27027227343d88265055217942fb85f905f213cc49282e5023a0034028805307d607f429e873b11a21a243f788510d0215bc42241fd8bc607f21f5c8330f96209c45c88c70d110be60738b6b04b20fac1ef860f02361352154c49f032207cc0ff81f9148e0aa2132c5790bea09f40c8849e827319242bc86b3144e04e42fa88a10d32127c26381ff05f104e632485790d66269c0258ad30c8213f4500865f04d219742128665008a099415e825900a604e440b84558d860b861e787248273203440387dd1026203c63c85b50271099602285790c921acc32e84251402269c132880d100e1f74409880f09de16d42b7832b10d9099602286490af21acc4d3865d084a280403c86650cbe09a456984fd18fe04d6361821b0c6e1b9439187bd04ca061c24f80a78bca32d203cc78d0fde32cc42b881510a21a042b7821b12f1012e2bc864914021acc32f82690cba10944d38665008a001c1138517011215742b185f50bee173c0c380a705c2012c261813505f601e412c82bd18c2158422a80ad0d721b0e1aa88048d73099438e88ed0e4e3364277c80d1026261c407445589861154277812284cb2a845c4826480f3039c03c80ed0245012e2bc86490d6619742128007044e012a340ca8110b9178e41b883d0b6a20e229ecaff07f61086195884e83fb1ec441b88270fc607f441c43eb84b225b416883ea85c30b8412c82db15860fae1e48d3885c3093403c80f50d01029e2fa85790c921acc32e8425008a289c05341fd89fe04e6195856f0d71029e28b8227000e178c66081e305c207f4025c3eb18b901162bc86490a16011400581731552029c081860d0cba012c21288b28097192405381030bea15e40228b430a1605cc554860d0cba17542f285d70b660a0c1138547103604e402584ab01461a1a09cc407104a09644b68cb5057a04e2053c4210d66029a210c50b0af201141138d250c92258c0058c2106920c462fb8c26814f01140b98aa90bae17542d985791686142c45a822700161a9c32d8bcd014e01d4412840f04b225b447182bd150604e63dd88ed0cda208a053c50b1165028e3de8937072d012e18e885d109220cc659846f014d0116022804b06162794324878f0a1615e42a1860d075606440148187123e16cc4ab86ad0d4e0d0421086b301461ccc13482830496093c3dc8139062204d4361853d10451b0e46e878e8a7b205c4c5853d0f5d0c4624e86c301f202b4461404b8a1615e432481031232012a051c78f0d6619242bc8045084210bc32d86a70d5a002428589e50a86012c00a85b3123e175c306806f1a4e0eac0c880290f720234051812506221bc4551881b09ba1d843af88ed11a22a0c42e8c0710651ec61e78a3688431e3c35986a7008a142c2bc8d2913720ccc1f180230a861e4c03a897d104a183432d842908262a8c3a283df06821ec42108a828f1f011428585790c92269c32f804b06160c544ab8243114910863de8937083610841eb878e9187206425983d708361d243a7843d0f23208c23288168d87217441f883319661f6423286c312fd14f638f893704521f1c63c897e84530d5455040458a1615e4324800d04523494022804b18420d24027819115b1013e0fb895a8097142c02540458a1615e4324800d045234946948045123e008c2a183891186))))) (q (q (q (ReplayFast.packedGroup 6 0x131c01741519786318c0a8833c8e470d246108914850b0a145bb46db8016145c3fb46cd86be0d2a362cad90ac61fdc64d8ccc89b3020426c43998c920e62191c6bb06461af235cc22505711ade34489410f6d1a762d585b1070e0d9a332c6970d32287464b449d8e9e234439641ff939a127435681fe8caf0ae4159811905fd07fe40b81ff0c6e116c4e6849d072e1fcc4da87c88c6f0a1442a41ff894a273424e81ff0c8e1a5c34d820305ee22740174617833618442af46038952272a2f8ca831049178e0dd8c66840b118448d8a40836f00bc0c781b70c0608122e7cbd1184507860f0817e8b3315dc2cc42538c7a094a2e0c79911a224d434582eb193916662858b408b2b007c5618c988b1b057c2d445898176115a2b0c42b15f9105e3f883b1082e1b32051c6831546028c541453f8a262a1a29ec075004514ce3cc88d10f361d3c2c4441791a21c6c45584170d8913e64668a8289df002403b44c987ae1322273c073084e092226ccb0d118e22e226ac82508f300fc40c44718ad6193222ac4610c6223b43a7866b0b1a10ea220c4b30ef5107e34381ef0d15106e33c854308030e3c4a443eb99d61a641de869a874328a42008c0a872f1ab416a867d07420e5c01f84870f7d0e8616a867b0cfa0e4c46a8225000e0e8450b802314b2010c5f143a1803a03d458d439785aa19ec33e839311aa089458f81d71452008c2f880f502922c6a1c4c22505aa301451d43798fee0c542b1434d8b7219aa18fc5770a16158a188cc570ad622fa17cc39d13ae1372154c57b083d0a0e45c84b313f909c624881ce84cf01c409980a48493124420742418baa266210fc08b00950326419846f10b901e65118079184d022e14080c8809f0f8c199841307be152201bc56d0ca6226c5ad401b91da1cf41e88b030cd60fdc0e680df06fa1b44360801b0dde1e0439e83d107ee0df43a7832b063e17040278061006e00d43a8858d0881013e39e83f706fa11c443886b6808b003c40d804f008a1294546882480f30f2c010820e808b011406482830f910116027808b008a15e43248825007e1a9c2fa808100f2206458584db0e920f0447686250b66290203cc76111da1d8c49b8667153227641a0866b14021a0401f85e2809f003c40d80450116032414086830096013c10f82830462206433384a900f1087e11283e11a92317410f87bb11da19bc15e8a4f1a56271210fc3e11a92144c1128c5d0cce09041728777103e207410f8c490eda1662120c51507c21a2c252895d149201b4695877916b9013e06482810d06012c007824107c2206c682808b008a15e4324866b053e16cc50085130bda2d2c0274241819215e4324828304d2022c00780450d061b0c5518a830f7a1eec476829f0f9217b404089808273069414a40c9969e003c0648139103507fe4e68aa281931fac4118b4f104a003c04580c903fe206c04782410f5e1ea43d9873f11a21d941ce8997122e07bc40b84d909ba1b6c4cd42418af21924022808b01920a7c5008341103a205c460832b173a1d220ffc7eb01922d3c0078231103620941cb8079103224dc4e687bd15050326007881b169e032409cc4ab104903263f58b4f104620942bc864901162d3c3f5865f16ee004c0ff853f0462090426e84db01921eec476866f0cd603741bc8139051e2fba064c231150601e440c83e117ce352410f8513019231ba120c08b008a19243b0875f11da2344541881d044a280c337881f057a1e9c45841ff96ee1fac5a7800f046207fc412881b10322a8c03cc3d710461f2403c89ac83ff15e43f58b4f0116003c02281ff049217942f682410a2a091411286c3104a1a2427387ba84830f843b5824084930f843b5824904830904006424987c2192400585150f3e157c185834712fa09242678245044a2b22124c029032107fe022876b0af219240ff8ced1492343c67341ff808a0d443f58b4f001e17942f681ff104909161f088a483ff24743dd86df103e208c2ca881c826b2a5442e408b826a0a043f5808b1045056631f83e707d200340c587f68117003c40d81350c9215e446c808b085233f2045c00f026a0a043f5881b011605640ff89cd0de107fe22d882308c220641f08893043d05660078135103619242bc8a21050234bc00981398f92209440284ab0102252c3de871f126e05645dd408b8af2192400781351a5e0a043f58a211036129404588230f9220942378081102e004c5db81390d862a0c40287bd04361c7c49b826702b32a640c383410c2e127a09cc4cd07c208944528515125a003209ac45b001e056409a8823103600fc154413588b60564411845b026a04e40ff84610af2192440c83e1081e102c122806d001a091e28a82f8848b0f84120c22718b907fe2bc88fe8273003c22d813502b204e40ff88231036209423089c508521f243ef881904e2020425583e1043e2a0c6638804843f08944528c5d17c907fe09a85790c92116c02281ff001614541f18ad30616092420941ff88b607fc31f851702fe008419c88ad082507fe3fb8b71028e07640f08a2b15a504e602285790c9204e432d81ff04a209140ef8769043e2dc400587f683ff04d402281390cb61dac52785790c92116c09a81390cb601143b581ff048e0ffc32241ff84ae30e4321822708262b4c185800c82730af400780450af2) (q (ReplayFast.packedGroup 6 0x32033c06700190196032800c819f0f94006404380860032018c0310019002600480ce819b0024066408980120222003c00701990236003808c89df1e4440c4495978a24ba20cc4650e8d105e44b808887df01c421480a48193032442440bf817e00321cac3cf128a19421c4c3cf08d90c061e789e70ca101b607a8a29090e01b40e9838884cb18c433583ef0a5906ae2b68bbe833330bc61b40918f320244468841e8307118430141598052195a095c11705ae220c5148678822f19f424d8a16822b0484451406b8116092c1428097002610942be8649009600fc08a86db022e196c0ac88250026066c10586db041a06fc5f3803f10460f4c1f081990b6601ac4d981830c82195c1d881ab03d204ac20984a500a62a0c3d287bd0cd212520d5c51508a21d5c1b8819f9856127a035cbe707c201aa0ccc013033608345f383e1033201ae011806b0abe1fdc2b18c2b06261d5a035ca4f16a201aa0ccc013033608345f3820b0332185c1c38bdd0eaa2f3a0ccc9b3007e060c32085150cae09940cc85e5093e308431241998d6e20120c1c55f0fee1864197839482b3066469d81830042263a08bc57d0c92045a08ac09704960a140c387f3007e012c212882307a60454412881f0f92206c255808108322dfc2f4871f0f7a28b208bc19f033a1b6c1068182822b00fc21287f3104a1f2440d8081132e27045bf40c584261fca04bc24b012e04542fc85f70189045604b85e5049615f43248af704d2182c14283e10096208c2fb8c2b022a158c18087f6822b00fc1f08187022a129408d8159022e116c56741598f52234434384190fb1045e335881f0d02272440e41158316045c03bc3e1022a11646448076822f031c0ac40c5818a00ba04bc57d0356092c2be864915ee09a4025860b050a0f8401f8823022e190428a8a4f018a0bfc04b81e9067212145a98cc8812f104402987551122207440f87f30b6a025a062ca4f0a2e1904025803f1046182c1f080c5022a1294090862f09e63314205845b0f4a209208bc26907c2157c2ae818b032e045c01583490603326c2774117807e0f8401781170e5e343c1a3800d145631242d98b291736104422d8053197e025c3d48803045a105a0d5c02d031a06ac5e3424b807e1efc12585850116012c01f85210d86206c66b87bb122d05660ac802b022a293c4f883008497022c01f87bf0fe61b0c40b8d0104950fa62af81970c5904561f4800900560452305c64916790a0614088648c0f2ad4625860b190917f635985df8cba2bd43304565902e1f243f98565103113b63028607005d05b6288816c87a734043f9438b9046340c40b424982420fac267420189662062025c579009507fe6798832820b0f5c40c40a392d2124463a824880971ab4324865d0cbe028c0258c11166a0414143842b04022092082c4ed0d5a1924025867d1822028c1c585c50f0a0f4c341865d121603a459a85db0b6617f421581050762177c0ff83cd0c221ec22efc22d09fe005c40741ff8ea21eec0ff88170ade177a2fec6ad0c92197c0258c1101460a1a276c6830d5a012c59a86c287a7028c356804b182220ea0ffc9170fc9028e32486ad0716012c33e8a0b18222cd42ed878503fe0f3427685fd03fe0f341c5890b0d5a012c33e8b3507a617143698c1101d2176c30880a280a30144006462f8eb2293a308c45708a60ed41b4851513e117f60ff86ad0cba012c59a838b0b8a10943d886af098612fc0ee8c2b12a600ba0ffc38b0d5a012c59a83d30b8a197c13486d30f0a1b0c0ff43d38d5a012c59a838b121619f407783d3040113b62098b2916a227c21e9c3d30c1e22821e9c33d03ba2862100c6ad07d613b20ffc7251009012e1c585dd0b8a1e14356895f14520804308804b0c8e1a6434b831503ea133c10781ff07d5012e1c585dd145222143c285c512be012c0ff86490da6028a025c785071617142ee895f14520804485804b041e07d40f88b2b14f908b61e987fa84030e2c2ee8a29110a1e142e2895f0c92080436981ff045a028e0518824845b0e2c2e285dd0f0a257c32486ad045a13b611785f5062b1a640908696845f00bc26785fd114108b6534889c8403192427686ad0cba0e2c48580f101d6177451488850f0a17144af845b085e197432f809d0f6208bc32086430402351c1168ad3001a0d041a38a230bca17d46158aa3099a048c17288c90fde2144419885712b2284a117c22f00161454322831515a508be391822f0c7e145c3c5800c845f19144ef8ad28403190411787230fee1574100814e89db1ab432e838b0bba28a43c285c512be251a1c5c6490715125638982390fe50e2e35686790cf603dc32e838b0046076c31784ed131d0e2e35680f70042125424c838b1a7207fc51082de8f0b1ab42bf85d50f0a1e3431c865f0cf219ec07b81db00460e3c1c58a11033234e23c6c5d50afe1ab420d4401880219e23c2c5d50afe1ab431787850baa15fc356862f0c72197433c84ed19f6263a3c2c965129107ce10081f30c4d1e0619985488ef717945bc4779892226223b9c27f16450bf617e84ab007e200a3b6c00b0a223422198c33100451dae28581791266142433a8b228ed3142c4ed4763841e18a2348c227191901a6034800c8bc31784348475f92ca34e219ec4c506791d4e1de84ce8e5b14342e189ee867b) (ReplayFast.packedGroup 6 0xa6c0838035021202da031c8ed058619bc5c7837f0e22085411e80270a3a038402a8b2d00720134002872700c6216a09ac8ed171e1c9c10a80638ea20bac2c78a6480ab1c441618a0904de23b400282150e4e1c0402682eb10b500e63888215058608f4476866f01c22e3c504872707e200e402a81c70e020a6c0838439016e1bec376806280ab00e41f880e106fe1b043778062804f1c4410a82c3047a23b433780e11412009c1f8803900aa018e136806280ab23b4161866f171e0dfc0268727042a1ba437786f70d822a2c0e3870110a20a6c1778439016d009e3888215058608f4476866f01c22e3c1bf8a09000a1d44013827b00aa2134566834e804f08544768b8f0eee161c38882c3047a28240028231004e32bc42641099606018a013c8ed058619bc0708b8f06fe1c9c10a8a8b14ee1b0436c86fd0dde1c2c28481a908ca23b45b482c30cde2e3c393821507e2015c3a880b7020e299449587b7004d02ce47682c30cde11ac5c7837f0e4e085409c80b2820b071453240b3822a1d42026c10511da0b0c3378b8f06fe16cc02686ab007e1c9c10a88190ea213f42fa80b3103e16ac0d1810919c60a52084c21505861c9c02686ab11da2e3c2d98105000a20842fa866f06fe00fc40c87510166207c084866709de116c26284c713f22c9405e81348167141c2dd80b2825b139409640b38e4e14142c780b2827310e41ee813f1465013601f88ed0586199c026883505c219ba09accb70a5104262d685a9034618e44e38294816702cc14d404d91da0b0c467881a800b013400288ed171e1ddc39385b3021104560e58c250f61042632385650d4e24fc2f7869905ca048453281a30b5a0ed41174005800a00fc026c04d10490016002881880ff1cbc08a40058586013408481350c8e159433381bd0de2118421487cf07ae08543a8871104da22ec0a1815709fa0b0c51880810a3a1c9c2ba895706661fdc0c38b7f0e421c341d2807f068604e400241bd91da274209ac8ed0e7a199c41f8135084a10ac41984651189042638888ed021215fc3318269171e22ec2d981570e81042602686471049013602686170715013640d838b0e4e23b41618667042a29545c7866f0b660dfc22d804d0a3a06f40ab81cb14221cb436c8707002e064c0b482e1027e042462041bd91da0b0c337845b119e0e2c3888215141208f4029881904620f84207842907a5013647682c30cde2e3c1bf8a550e4e08543bb8587009a2cb41758700809b23b416188cf103223b45c78777058619bc22d85b307161c4410a828f07c21554291823d00a6104c026833903d214fc4ae801f00421e345e78757077a2dbc0de8a848a4723b45c782c30cde116c1c583e11516161c1bf8a55119e1c9c10a815d0a461b64360870b0dfa06a40568453094a0bac5608a65007a07143dbc025016d0e2e476866704620a3c1c588170e220b0c10a86b307321584134896f0f91088628982208f63148c4ba43e798f60f9c50384568f1f23b45b4478d8eae133c2284135826a19bc42e458998f603dc079858906ca01423c5c47d018e130c4b5478580ce10421dbc00b0a360eda3c0cc7b1202115c6478712840308043434759978a19120b8c17100451d2e19984948e8f0f8c207840b00e217440c0472580ce103a1dbc5ab0b5e0edc1b34723805a326a38bc02d0052133c4ca47158a2a145c45642938aea0a4a034c06900a11c4e3898c6308a6115c1da802e8e27031c44a46e185921c5c55545f786661a42027c257009e096a26ac4a7095613522a0c3d715c9142603180011959091612289cc86970d2c2a38543028e18344f5404f8c82013c34842dd85ba12c651482db0dc10b7625887130a1201d416e84130a820ccc2fb47138e2a1c4c47b860b8a22182a38ac4b108261c4e19a8bfe8dc3126c514850902f61b8412c86410f021a42370ca2902f6126c28484090a9233c430546d388c21f0a35bc33d199e00ba357c0f3056d075e0eb82b68b2311ac36a4105807e04122b2cafd001e2d3c134804b0b221094215803f0ac91aa628585750bea2bec3a281951936255a2c8c59105ee0bd401786a90c8e0cf448940998d8a1ab40168029031e299c04c830b06951ab644786c48b231aa4153833d156912d63d787bd14a217a220ec46107ae08142c88ac680ff0f5c25a807f08391a061eb886a8cc310a44864635850e0e62303c6a70c92181c1d786648c5f1aac50e833d0d2d18661e8832b161d138e6158911093d0dde4e683e11755006e232801a85cf08744334273897a2db2138c21b04e606aa0f9c3ab03e62e1a096c4e31936102a00cc6b104e1004600c837f06ee0b9c52b80108203040409644d189a222b230bc42515f918462148b7a8c17143c4564117822e217c59846038852198a191c15d064629da2fbc69104b116d62b5895489632a440b980bc80b7016c4b843f38ca21e6c476847717220c021bac4b10202137200dc73d00362bfa191c6310c6a0fca18ac64b13ea15ec2fa88f307d60c5419e81151222286428a8c21093d0b9e1ba852f0a5a0574191413984361afc35d86e105ce04e22c2c427081e1c54033454d817a191229fc5f30a99091e005824682db002c0b6452181861d2a1f3cc7b19250a06113828087cb17b429f42a387ce0a8a067c5ff137902f61f180ce801b02f400640c38186))) (q (ReplayFast.packedGroup 6 0x1e62b285f5151a029403c434b8d4e23ca113c22716c50d0e6a386490a1615d4366426d80ae017c43c401787c2121c64580c1157a005c13641af893228a42438c0117e606ba19bc4991452121c0d883b68603116c18042fd8eba235a17cc4c100fe2c4a179c4d3178902960168029099d021e098808701490bbe285888d0a8901e635388a100f20ebc61342ed817a104a161c3a101790b0601685fb0ec50ae613f8c32853722b4207423f805a00a4533414f805a19140a78ad880ab190c02a404f80e609fc0bc804e846f34e44c789210795075e31d81630179025e19a8096833b142c3248b4f0d4e17d43548103075a0fa20b1c18b0db5054e00e842d03b222d2089c50b0c920d2a07dc63f181a02f204ec07101f1026e287851100c9025e2eb854a80ef2d14631405181c611ea00fc3e10052031c028801f0016027403b822509e604844b58a3d08b2116c24382d106321ae432281d30c9213ac1294077813a007c00580c707c201dc243875712d60f9c1ac81131802177433f4077813a007c0058051018e00a41f0809b00ee129409084f30c82025c07d87bb11da0e9c1f3840a81f700fc412864901f5025e00f800b013a031c0148077024213cc320803f01361294412864900a20f842148823012e1d5c22d829f0f52234407dc06b0d0e06442bc88e6812f027400f802b07c211145068413022600745bd4077818e027404d803f104a19243c58051003e002c01583e112d611641d9845b0912283418c807710461ddc04b84290276048c17289430bca15e43cf40978c92025c2bc8ad280ef022421480770e65026e04d809d803e0f8453983650a321d5c5f381b31956078c56a409b807e1e2c028882118d2031c07d809b094a317c4b5845b0439026e411882118d223344128c690d0e207c3f986510f3623b42f4881a80ef027404d8410803f031c03b896b090e28f401f8bc51566007c0d98159057a1e2c172845b104a208c0a6c66f0f522344054c23d0d1501de00f8bc507c2048408f8775046e1d5a00fcbc5018e00ac1f0844d02420aec2908153114a0f845e2802b089a04843ba875706d2007c06382bb0a4205240a681a31882297c20980770bca058c1a480a9093d058e15e8051018e23e403988230eee19b43d789070f5901de01f83e1018e3104209875706a20af409084a500a2058c03b88f900e6208c5498a7a80ef00fc1f080c71882102c20980530eae0d4415e84a500a22e5c050809f00ee02a40ce40778d2a058c117845f00ee200a0b1c85b10a61cac2cd8686815315ec0638c41057a1a543f983e119c2208203bc85b10a21fbc0b1823e80a3031c01583e100ee01440548bc503ae2acc15d863917ce28f43ab811f046e0da429083870292348211bc0c7056a2acc1ae81550b12008a054c0a90b8621ec2aa81b317cd02a6199850f001601dc02880c7005213cc11280a9022628f2054cd0d0aee02a2089c00b00520f845f381bf0eae104c56a83591802236a03bc0c700520f843248ba100ee2f9c51e87570242044c20981d706b20d9401181bf01e62b520ebcba1092a1482089c3e10666125462040778c92031c1f0807706662f1424a88df156501de1f086491742031c03b8ab30c82089468685830153153c2a481e303ad01de1f081210afe0ae2028c3e10242031c51e807700a20ae42bb841112d60a6c08e81130f161a3c2194051818e048451e811d07c208dc46f83330b862f1429b805080ef031c090896b147a0a6c1f0840508120ae403b8577002a0a24054407787c2031c51e896b08120ae42028489172e2dec03b84950aa2173215cc02b1a1a1884287844c85371214689817b168e270c204860b13c509e62dd85b90da109b61f0871283530f5c55f87510dca0bcc3a487610f7627640d4425d967e195a11ec4d5103508be2b585710fcd08763bb89ce83972d241c283b6838f2f4429e8bd2838b16c41da869c837b20441ca88068353107c4fd82f882d7253c475416988c22904337843b087a07341b980d71659050e10e8d2c827f24d455b808311a20e24345841f04ba23d209cc2fd0ff104d62a3830b1165033e476874f08760d4452085b3019d045623b8ab08213192c05b41058c7e0de205bc6ab0c5e28742fd86b6816718ec2138c1f00e2173a031c56b0ca501360268055972a05ac05e404d80e62e540ba8c1e807b170c110403985da17842e585431a0e0e0c6518a2917fd009e0d982b8804b14641b28555195623ea00bc3651789001648f85d9194d00060268825000200f447682c30cde1c441188d11154a005c01c8062800323b416180050cde1c440c98001196e0b02000c8ed171e0b0c337837f004e072c39382150d82045437e875101660bbc02a802500020cda059c8ed058619bc013872714ca24ac09f8439004900f60028820804b009c4768b8f03960b0c337837f0db21c2c36a87050d821bf4393821502d2261c0d4803d016e0094083810480c70b0410a802711da0b0c3378b8f06fe04543a881cb09ae1c4411c83f100aa11ea01cc02711da2e3c0e582c30cde0dfc3938711042a1e241758279125608e41608b2d026a0fc401c4055804e23b45c781cb058619bc1bf80b30b2100e621c847a804f1c4410a82c3047a282439388ed171e19bc1bf80e1004e147401c80550d822cb437e86ef00c609ec3a8858f052a) (q (ReplayFast.packedGroup 6 0x118a04ec243025e0272121c8190c92105c12185df0152103c35380ed01a5090e2128407047a03e409283990f6607163b2890f103506d608c8bc5068e06d400b85a102320ac415282250c92003454e803b036602f40fc8243038a0a86353888a8487192421286b3183e177a0e2c825103216cc26683bf07320f043d98765173e206a0dac04b002e168408c8bc5044a19240068a9d0076208c2d9864110322a1c07a807101da06d432484d3080e177c05486a70c3e13341df41b58c920d041dc83ad0d3e090c4128a4d148a0e620a6c40b0f2a0e4c1c285a8823319240068a9d0a261532069c4cd024500ee0dc81b3003e30645f3802f076a27740da82b116c9005e0068a9d0c92005c01d86411a322f1201dc7a712020aea00bc00d153a192400b803b0f4e010c15d403b8076005c0068a9d017a19041128bc50b620c34205842916f61d54357403b802e003459580d30076174430b84a080772a7449385ab168a300432085190086224200bc03b002e034e1c983850b59005e006803b1656005a01dc00d153a02f432484130e962a1200bc0230946003401185eb153a02f432085190a1a296c00b80d30941005e5428412801b005c1578649055a1e9c01d80bd1202010c0068119029a29742d681c506ce2c941c28412838b31b41da88a08077005c15786490efe0f8415687a70a3604640a6869d038a24fc6364017802e0dbc01d81bb0bc60a841db804b13650a8601d85e3110616cc15e81bb0a36002c00b82e50542212c6438605038a24fa150c03b002e06ec28d800b0aca31b42f6869c839706ec1ef81ca8077012c32483910f4e0aac28c88a90c920e443d382ab0a3202f41b7801710320b941ad830d06c2321c01d86170f2900ee4128823051e1094214823d05420e642d9881b0b5611843f985e50da600ea1cbc6a102550e4632480bd0a261d62069c0bd084a02a406988cb0f090dbe1cb8045808a208a121c42509e905461218822829b13b457c4017807e007c17f801703f61ae45a2835d179d005e32483e10efe007c01f82e518da0bfc57c801712d6115c1b280d3029a1094054414d803e133a00bc03f104a19241f0877f002e208c22d847d17ce2ef40a882bd029901e61c8807881a702f42148724807712a41eb8b270f821d3421d843d0eca0a0c26e84db01a600ec1b788fc8733290440d4395801e07e2182c40b0c22104a0d3c7090e6e069c18285968717170c28685ab0b52057c61f43878a362e0a1c1c60b0a76112a1bcc6310a4a1d0a1bac073192903fe28b80fe86e719fc15e85288297142c32589f502960bb21b5c12b0ce6249c0d98a2886d31a6444f8888824f17bc35185c5133a049c34c8c0105b218e444f8a868433086435f4359830e15a421b434d82be18a219dc33b13da298423a81c903d506be24d81ae823706140aa811b01d2001a18bcadf17e90bb635188f284a32d1419a854902e6094417641e784b209541138179017a079a17cc20b0b660bd631384e90c510ba61098ade81bf037c1664261810a0984087893a80c30fec6398060854f084c32887990e36234456f879b0e2223b43a886e116d209841f986cb07b224ea150c7af0f521c7c468829b8d162392148cd0f06d50a1e2f68628849702f414d408780ce021a10fc01f0aaa2f1448082bb13ba06e401740178256121c00b8bc50f01081627f868083e70a9c19e41dd982e1a8c5fd83b0832b192c1d541698a26192c17c4017890e005c33a8554829715cc03f41358ffa336a093c2f705ea00bc2fd85c5026a22741da81270b5904d62e286390b56049e150867a820f15cc55485f50c9607ca04dc09b187103f6037809b116903563d187650f3223441ba40b588e60d3203cc1bb030a26cc1db40319a1e132a007c031001e01e204cc5ab177218aa03cc0310aca209432480990d6602d403c88190a2615e41cc85ed14020a1c34983e911f607741748c20816b158401840998062158404c83ed00621594412864900f2206412582870af21acc32f40a98c9217f204cc0a910320fb404c80310aca2094324831700f102a61f680a90133142c2ba8649013102a601883ed139a20142b288250d660e6405a85e5015221ca05ac50b0aea19246188745032a04d2054c7bb07161fca03cc7f308321f2201ac351169100c62bc803500620fb42178a04806b00c43538637006215e403c403187da206c0188819139a2094237821f047a1e92018c0350f821d943de873f0f760f44054881b08de0fdc2bf846f104a23b433584a907a21d3c21d83730cde073421e80d70b66147418e86d102d228442a186f708aa052c28786e500620a4405a8127003500d640d80a901fa0f4423780350b6627841494035904a12a420f86870d160f442378a41040a1ea41d18731087a041c43786f911560fe401a80d5016903f641284a907a211bc39d873f0e621ebc335866f039a10f406b843b06e61a2c343841f020e0e8c43e40a9903620941f680fd103227343618359015103f61ac882508de0f44254881d142a1cec39e873f0e621d843d7843d09ba19ac33780fd039a107c1e1435988de1eec476836906b220621b4c3ed0cde273410f8cbc86b311bc41287bb11da0a7c2c3866f0cd607343a787bd0e7e0f44254843b087a0dcc06b8a1516590d3e076813a83f3012c411403380662b32052c1f9088d) (ReplayFast.packedGroup 6 0xd43d7403b904a012c41180450116001c402823d0fe600ec45540458096011201dc0010f7500ae045881a804b02c414c401f80021c7200ec1490959005e0a186d4800f00ec1b7801d0b66001c01285750c920a4c199850b05de1b1411f8190800f00740038016803b007c00e836f007600941f08342803b009400f857500760dbc05c8113066620640258823003a0054285808b0c921b1411f8187014a06445c382ef116a18343a28349005631b4046807d07de039407782b6803f00742bc808b007600940038649015220641f0801f1a8e030c267807912020dda03cc025003a02a440c801f01161924003803b0af20f846a380c3018a133c02588230c0630ac1b78515048e157c2ab818708b601e433540c5804a00ec1b7808b01720f8402588230af2001c324865b018a091c20583a7103a1ebc3ef881f0fe615bc3b88b5e818b00ec012801f0c92001c2bc801d07c2351c061802f12021ee41bb40c3805a053c32085151202249205cc6610c6902a6003836f0096208c054866b0f5e1dc400e8825011600ec05c804b1046210c3fc87e5108215bc5af40b986de012c41181830952001c3f9881f04261072054c08b0096208c04ec4611035022e30b802480d727643e4403b8116001c054806b004a15f4324803b0cba109404e87f281530094142804b104615f4324803b0cba10941e987f3003a209411e8025050a001c324821301521ef440f8687096a206a054c71f126e098c0c38c31063e30ac1a0801f149a206201dc0250c2e0094003864900760f8400f806b06be142c597824505462f1201dc025050a012c4118007103200ec3bb83990f5e24dc04e87f913b21f1204ec025050a012c411800710321ddc1cc809d030e1ea446887af047a15f4324821307ae1b9427e855f0bca1a1c00e8824813b001c41188190eee01f603c8398806b24dc01a40798f5e1c7c1e980c504c500ee40c8025050a012c411823d0afa001c324850b13721a9c14888250076061c40d83d30fe6084c40f846104c61c7422a81a88077142c1d587f70c1a154a01ac3d713b21b9427f87d2804b0e5440b401d8c9215e42fa8a8d0d4e09f43328607184e2d3c31683b9032e127a00bc77703f1001e0258823001e001c40b400d902e117440d4007801a005c2f2801d079a0f8440c80bd030a055407480ad0076001c1cb85d1104a238c5a4820106a21d6c3dd4007801a007405e83e1004a00ec11e801d07c2206400680bd02aa061405682bd02360f3400b85e50c92001c34d88250d0e1eec476874f02a200d42214007801a007405e818502aa03a452e800d003a02f40c282d107c2055407480070056072c1f186430c7e1924128807907fe196c32c83490502095c5b8856280f3003400e80bd02aa0f845a4818501d2001c0158b250396005c3248415049a053201dc00d003a02f40aa83e1030a03a400381110396046c212804b09ea00945a2838d07022d22012c155030a03a403c401d802e19243bf801d004a030c5f84025803a003432487a70a320ac403e85af061a00945958738804b007432487a70562146403e85af061a0d6c1a8877f007608940568025060a206400b85e508b612841cb8825154610fc59c8686804b007432487a70562146403e85af061a0894212841100a600945bd407d94ba005c00e80b917e1007600b801d0b3e167453a401d8c92003400b81190f4e1dfc00e80a9013a1044209807d084a034a03ec07d02550276197809d0045034e324803b103208f43d380170bca100c250835b05e60d042ff882508821a1a054c6490efe003400b81190076206400e87a7044a084428c830300a62dec2148025015208f406981b30b4a008c1b6832f05e6102c443845b0bde0d042f2882507ae208c34387bd0f76272c37589370dca1d3c0e6881d084610f4281808301ae21e2069c519056e16bc45b830d081500ee01d887a815304ac3a3807d8cee28a40d982b6804b19243d380170bca009440c8565104a12cc03e870f11a21a1a03ec22504221fcc14283430fbe207413589f6803b1924006801702321e9c11285190efe007407980f500e203b415b821f082e06e42d2807d080e02a4097407d8c92003400b81190f4e0bcc3c983bb084a00bc2ff80d2803b192400680170232007418685a51656104a00ec0170bde192400680170232146400e8429082e10943bf85af007620643d382a51792179441284cd154601f433f80f91046049434381c50f8101f620180f105e6048c457401d8c921dfc0068017023214642d7803b003a103c5e880f100fa04be2f784cd02462fc203ec819002e01f42f785e5025d05363098662825f0a0c4124119978a168c3ac409d8c822f141868caa802f005c08c82b1054a2f143208649001a2a7401d81b9036602f404e85a910d20d6c1b08023005e1e4c2128429082e0a84266812301e203b4209409d809604645e2809d0616005c0dc81b5005e0ac43208649001a2a7401d80bd029a104c20584250852105c1a7812e829b04645e2809d0616005c0dc81b5005e0ac43208649001a2a7401d81b3017a2f441c9814d004610a40788417025f048c1a584cc813b005c0dc81b5005e16842d9811905620a945e282250c8219240068a9d007606cc05e84d3065e008c0258823013a2f4420180f1025e105c2ef81230d4e1332097c2850322)))) (q (q (ReplayFast.packedGroup 6 0x104c20580710115028e07980e9082607a411f4019818a028c00c8497100a0024248824116321a9450585db03ba0af43f980f70ca21e6c40e89d3014e0f343a884ff029e1fa2053c41317a614e4325820a8147031424b86c302d6028c00c8491014e25ec08b40a78d6212444d48009092e0ec40518019084e12440bf80a7081e1054160898c814f125c00483b10d6203dc029807112161de415e8a0f113208e42b4870f0c4e2344053417f845a2afa0bac1e916a216ba0b5c4910d62125c06286c3001203dc328879911a21c6c472868b094a2c340b481e2828f05a407980e901ea104a09dc23d1505045e428881510ae086c2b583d709fe2b92004cc17001101ae40d8651136e01aa004c00905aa1b0c06282af144e19443cc88d11036245c412406d82d201b420740f5847e281c1154089921619fa036c1690382092c2054009982e03d4514806d0962126424d81c5018a0abc0048073056e08bc04486c30caa1e644688b0d104902261128a5b036604d40ac8c6d019a091415f400981ea01b451485d3066e12c4248808b007612440e282431452126c0a3813b0962045c04482fb0012048a0a3c51917e22a1c5ea8361035a00ba036cc1700d903c617b80cc80db03d42588a29038a124422d80c5055e01b403982b7045e19543cd87990e9e234407886c3161a215c42888150fde0f5c13840f1826a17ac05682e5161a24a4424406d81ea124424d813b0962126451481c5018a0abc121806d08120ce400580890616051c36182fb0012048c61580f1042218f43cf856902d6132440e40f181e209620a3c22512da03c60ba80f080db0abc06280f509220714258808b00260b0c208806d103a19443cc88d1126a15ac0a3406d844a01b20a3c6c3161a05ac4ec884880db1c54161864512ce28a42488127034a01b445680d30af6066c2ad8559069a0c6a07aca270cfe19f4485861b01ea18ec05e8c03028e1b6a07ac2dd0cfe19f4485807501ea183430d85dd02fd03d604580f5081e0b061878b28822f171419b81170cee28a411281e501a601b4078417f80e62d342098b2900160c2c3cf863d0b2a05fc668416b8f9e05ac3ec42bf97e22fa215bc2db05710abe1578c1710490abe01a810f00aa139c13482af05ba0314158c6830d8608f440e856b18b50abe16a8b36855b0314238881c821f2c24062410b821e042a155c57312910a9607b865083c719e433e81e3022628bc11542a3832a044a065c58101950a860c185ae8533030414b8a8904010a5e0c285190b51099e285826702da342c089428b8a2618041454291852216a2149c5a909460a460c1802284cf05a4131826704050a3629685350a0607240b3416d82da05da145c1950b51058e01881630ece05dc0ce8112851306540da8112850b030411f4203840208aa0fac1f504060bd2141c4f10c4d06760ce81af00450a06651887e84fb03040e8c331040106960e882090cad02c617886dc815f1ca43de8297052a02c4057858b034a1b4434684b70db9091e12a825902f2033a105c30f13e10646090850b0c9615cc554812b0bea05cc0c8824703ee0afc314411b8aee142c2fc818d0416127c314811b0a8509be2c0826684d7083421642678a22287a131c50f0666150a12bc50b0aee34c2126c58102f224cc1c1854a803b1ae4631801c8383044c0e0823e8497281c5068cc3045500962c5802515d9091e3048103075a04842b98d29058107ce32581f30d35020e04186ba827b15ac09e40a3884e05a405140458c620112048c4ab0121066668b8198801310d400440cd886a0332122c43506cd090e21a84cc847f115c40c422b88a6206210fcbad103108064808818817f02fc40c41fb888a20620fcc485103107ae244881883cf123440c41db8892206205dc0bb103103060608818818f031c40c41cb889e20620e2c487103106f624588188373130c40c41b5897e20620d7c483103106a62408818833b11fc40c419788fa20620cac363103106161b2881883070d7440c417798f620620b4c3e110310116319804480230dec00841558a161b120a8c26f05d1053e3558314829b199c69b412d875e04b2051c6b1014505262c08176828709fc3b541358042344a01cc50d0071041631d8104825f109c133412b8bea0652093c22b035d049601588248243142c499411b86163112089c4511031044622c8818800f001c0f340f7800e31a207ac00716f903c60038c4681df001c0de40ed800e1a3a06bc0070f05034e0038bf6819f001c14640c5800e2082061c007051502e600382888153001c35a408d800e2162045c007086501f6003843080f3001c417404b800e1ffa01fc0070fa900ee05e88ad049629b4208403180621572015c007007600ac410403b8b8a267435181cf0076171409385ef007e03dc16f81db03aa04d45ea851912c22fa201dc5c50d46049c2f789310cf62cc45618369070a2f2a015c03b047a00fc40c83d7007e012c17088230056207440c8471019e1e6a025c81b00771aac47981090d5617bc675803a808b140428181ea807700fc28984c102420cf448881fb163a290c189869c806b001c5498820805714342f785c30b52192c08185730061003e3bb8398800f012c411800f102e012c411857900761a9c3308169005600fc40c8461008a001c65e80b90762067440e87770ce2) (q (ReplayFast.packedGroup 6 0x204047884f1852084c210856b00c61b243cd87a10ede1cf43888a770ea21cd41fd850100be015c008826d02ca2aac0e6853480c31fec04082a50f361e6400489350e3623440478801100623b439e876f0fea2b8c139811501e6064c07b856b065601842df828d0cd903ce3ed80f7001215b4400873d022a200c468893504e623b4571871b011e1dbc19580610b7e058429a40618e7a1b5402286ed07aa0182074c6510143006c3cd4081818a020440b847907a2042401587f301d203dc1d880a10fa21f4c27f887481430f44573880d101e13fc05040e98012213c38c87d7102609ec02e82150a550206062881700121fcc07b80e9109e020442840e981d204943f980f701e6043e328879b0f3223b438d893516d22a2c1f98085008a0b3a079c009185200243eb805d027902063e883cf01020a9a075c81501bb1f1c065c0811171028602e852a813f12bc2f3845e81171e6c031406b830a0442023c2a30456031c017400d914e044a004c00902960032004c00901890106136823b0073147c1bc40098082003404f800d007203dc325800909fa18cc17689f505ca321c03f8359147d0026004800d0d06093c01c80f702d61fca020c0c5001a00ac0794039801a00ac00686a30072289c04f800c8073304416a822511d2242c5e680eb003900360628825007203dc02080470b0e04e40048817103600341e884a90ca21e6406a8bb28073031441280dd008204e40048039102e206c006880507a2032c16a82250f3612743cc40398082011c06e8139051e0d5401c856900d6316a020c0c5104a002402080f70ca2011c2c380a10d86022a050c0470b8a17b428985a903060a5c0448add070e0a4c5e28c01056a24140f380188083011c2e281390bda144c1458acb052e16ac0c1869115862ffc0f381fb03b6028414981b103a606b417d8259005e0194020834f0245011e062804701ba175409c8009021e209436188170ed20c7440d83d111d611744df410f808e0374065879b0e7a002440b83d101ba175409c80090ed20c7400683f681971754328817d04d203dc0878c1d1a460e3c0654047903e209409f84fd02b203742ea85730ed20c74200804702ea19440be80f70286043a0bac6c30c6618c42ea81390f361e6439e872711a20fdc65a8a8308b6164c405867f057a0a52023c6310baa011c07b86510f361cf438887f30c6217543da876902ae0c74555830707ed011e11282d51246218422d81e7037a25c40238022827f20940ac80dd027e0b3c3f9413f827e17543b4831d0242043c328879911a212ac541830112450566004881681bb209440e8159055a04e440d8009102e1e644688a5101b905ae1098bea82b312ac09fc81b0273031409c8a2701ee194424b88250d861e644688b0d0d6206a40e7408b876203dc3cc88d10e3632d41d4808b102d04ee2bd8098827303cc2ea86b10ae6142c20d4137905a13fc4154127818e06e411540f38012289c074c817103e20741ab87f281bb0f3c09f40d9837200ba042c4bd010a24ea050c5d10521022e13081ed0f0d016e233805a808f05ec206401982ee080a004c0c5008e142c00480190d4626e415540198baa011a004c01900122094050881b01ee19443cc88d1011612a4541408b8142022c02340a3842e0862050c0470ae6175413187b5137200246008bc50cfe28a4093825703b2074c17e8159145631b4271408b8ae6175413187b51372142c0e281690cfe12ec0ef814701d208842f6822b06e2062424f4047808e0064045809f8c961a8c479824913e9022e5fe804680db1e64468813a8007000c18480d8808f002400c804701162094062806d02d1022e41280c5008e05a400c88e3017a002407b86510f32234462987f3103a15ac10981fd0d0101b607b84f900d712a440d4047808e2092033c6510f3223443618b0c808f011c0048067018a03dc328879911a212cc541406780ce01ac4124067838a011c00c8009039e171433f8a2501460b7c50781d503be05d4209840b0382022c0c2809f0142019c28d88810c26068453e406b818a006402381c500da022c00480f70ca21e64468806b082607a406dcadb022501ae004801901ee0714036840700e2242c54181c50272202c10a8372808f011c0358825018a071451482d7001203dc4668b27161a1794172836a80d720940628047038a28a40e1845b00320024035808f01ee23345868b270d0a07bc32887a30eca207c40d80dd0bce03541e284dd10de036c35e40dd81ee23345868b270d0a19443d1876501e6206c06a83c509ba037438140478032002402385c50cfe300416c80c501da03dc3288799126a04dc42484a707ae17b41f2838702fe0ca40f48067082504de07b86510f3223440768b0d164e0b942f2817f02d604dc209416b953a019c0b5417f8a320d6c2d4416b8116102c09bc1e907c903b60c1823f01130a640638bf0808f0314023808908260c7400480f70ca21e6c3b787f3103e207427f856b0a6229e42d9867f057a03cc11a85408113002407b805301da01c404482bd01e503b600c8009008e01ae07b806a808f002400c80a7121602240b5840f0826022c0f480f50302044c09b80c704020dc43a9804701da053e2bd814e82d700640538089057a002402980f701e5053e0c5849e81e719443cd871113621fca053c0c101ea) (ReplayFast.packedGroup 6 0x401680150172007c002c05f0262001202fc9b90ae6142c615805e803f1b0c00f405f884e02ac099891f116a008c29b81d902a602f41418584805b1b0c00789b90ae6142c009800103ae05242498051003f007c259805e800b109c0148573002a00b45c3810502aa001405982630a6e021a016c4270ae6142c45a802d023e04ba02fc05f0f32194441284d9007d017e468871b0535007e07f880311ca007c40a402d8ae6142c554802d09ed00c604484df016900b624988b4801b15cc006849e8027031400785730a16000403180130372031c01881270222065c08c401380be15cc61580310026065c0d7819d00d6247c01680f3005d00c62b9863b02ee05a44b180a28027004c61585730a1601c401780d501860384058811b014e03041428147006218f4631411b8456044c060839a81c3063469a40718ae6142c1e381b500e208ac4dc80c102a6008a02fc5730a16017c07080290372031c0518127022204660d78280814705b405140e180be15cc615806b005a00bc07080d5035e067448f80f38412189c278862881c318ec37a817681ab30ac2858573005e01ac03880a701820a1401888a70c7a127c27180a50575029e2b9850b123e0bd40fa81f7041207c431e80f3056500b62b9850b005a0f1c0da80a300e2054c0ce40a38a1618ec35640718a1608ac08980c1050101ae615857302da01ac017818d0236067c48f88a7035e0a12035c573078e06d4035826b033901ae2b982670456030448f40638fe6028c02b405f937205a40cb8427000a103c554858500e205c2028c00504de1612000c0c51036209402b800108c2194406a879b01c22422023c5ed00a1000602b8825001e000405886510f361e6447688d10fe601ac40f4001904a000402b87f30ca21e6c4768a550f32205c23787c300bd00064128057001e26e4285814903d605a4328879911a2000402380a6800319443cc88d10f361fcc0008062816b09e436884690cd5020e1738082816300f43ae8aa680d7295405840478152011c05e88e318a5011e1c585e50be61a1c34484a509520b94023804900c22cec03581188163137c05a80b0801f003c062409f8bda144c56e85a9013e057c09d40b181621b42064caed14a61b72058ca510bd21a1c34484af0161002600480c8822b00243c8410f80122f62086c00919dd042e00485b681530024054408d8012023207fc00910b903ce00482e281b300244278a41108102660b48197022501260fc85c701d900ce2df866d039214ba00cc2eb0971004632585f5021203fc2bd80bd11e61a5c1f5833d098e286409684e2801f00640158009003211e4007884f00222104230821c802300640158009001e213c00c87f30eee0024427810915c22032007c0330022003c00c401180220064019856b09ae01243f9400f8f3a11e4015800e80930fb4327879b000208cc0158109101d00ce00480190fe611e4015871907ae05aa00cc825103a002402480f30fe600441f6857b00ae006405480d90132144c2f6809f0b6600ca04fc58d0c490266147801107da1ddc3288a6101321e6c3cc890705920b2c3b788ed0dbe234438d881f0ad62d6c5ac85b5013e084c56f84b502ba069c36840d98fe6028e328879b00022012031c80b150500662bd801102d21fcc0cb8063024e30ac05185130032297414281950062229c01784e31469028e26b801107da0266328810b0f35018e2bd80110fe632f453d85ed0d860ec403184a5037206d469f82f9005d018e0cb8169022607a42944049903a002400880f30fe60fb402480a900ae0164019c6510f3623b4335881b08e600ca02cc5b30eee144c2f685ab0b52057c632809880a316ac349862703e2083a024c4d70fe600441f6805700b2012432789ed0f361dbc4768a8b0cda1f7c373805080b300440cb84d707da16cc3bb85bf0b7a006465e83b1045e2e94031847a803317b4145829715ba0e1c06c8018806715ac328879b11da19b433580e315161e6449a871b0e221dbc02886d10daa12ac02c80a3021a14bc019823a821b05741ed833a81e7207407988248217207c2b5823281e719442b587f304261e64102804081c31e641eb84b30a662eca044c93511a20f5c044810b16190286020879881170bac086831681132344020808195da2c9a02ec0e30a5e2ab40e4847a808324d446883d7161a2c9c139834503de1e1a008c0c5102e03dc00480110082213c62c88410ff619443cd87990f461cf4476878f11a21c6c3b2829f0cde19ac2c3802b05922cb4428832709c203541ce83fd00ba05444eb40418fe6015c2b5804080af002441140418ca21e6c39e871111da2a2c02b86330c62140c28081150081018e1658ba501c22262030c0c114ba022202bc64f0f361dbc4768323065a2a2c5b486d111a6081a022c0a10c990046062801108f21fcc015810901ee01144158137100e15ac10a8680808b00443f980f7021200ac23c83d1008a002442787190622204a022c81d0fe611e41e880f7021200ac1d8808b000232843a84011902e018407b8011008a21441f982cf010a19443cd87990e7a23b438888d10e360e2457186e100ad0116008806101ee19443cd87990e7a23b438d893515162da4087824f022a084c16782610089017e49a871b11a20f3c1f9838904e6015e35e815110dd0046004806101ee))) (q (ReplayFast.packedGroup 6 0x5342e3845b01d9002e39e88ed006100160028035000a2c24000800b009e001413481790136003c23c85811266015c45a88630b661dcc18e82bd102e119433887af0e7e04a2005c0051612185402b800f0056002c00080570eee003440f861500e601542138c1f081e104415c845b063a0af433887af0ee229e440e400d80ae003c23c8399001a1eba00cc01f0c99003e000800504d22c2401a86c3104a015c2bd8019001e02342cc812113ca05e431e86910b66247c18580fd04b604cc0cc82bd021e34fc252860e801f000400286c3104a0064584803500ae15ec020827504d21854007864d18b61e6c25288ed00be02c428985b314ba19b403782bd0bda32940b1404180020134213807300aa32ec31e8691183e104422d82b906160af43bd879e803300040028057104a2c2411e801905622a0c09087bb0b6623b4627402580d20002007c0410c9a1e6c3cc88ed001e006c415803f01121b5c05a40198002001401a8b09009e0ac2006c9070559002e02f8950800b015c005800d002217d42b9850b00321aac0024019801a01e423c4011800216cc09081910d56041a006c025001a19443cd88ed0132002c0128011001a194448385b30ed20c7400c83d7010d0036000800b004a15cc3b6808d02ee019c035819d0ca21e64468871b104a32d454185e5094a00340c38229100901ae3ce8c4e80cf000400580250ae61db4046850b0b6604843b48ca3005e0674328879911a220940bb80da805f02a43af8236804b0004033800b0ae602344dc802300ea00943ce8001073219b45e882bd044e02f420985f7000d0096000800b137215cc046802300ea034403385b302422aa413181730d2202f436186510f361e6439388d1126a01ac60f8007104a00bc07582bd164e16ec01288ed016901ae054823680cf00040b4800b0ae6023400889b9004601d40f58413066619443cd88ed010605cc1138a39155101962b887e0807b15c43f7401986fe1194334882d1066201c0ff85bb043602ba008c573011a17b401e8aa710ee06245908723093d002e008822f003211e400587770c9e27b43cd846b08d21dbc476866d103e2014162881d0fbe1b545ad8a7902b60c841ee80a30d7d004630a80110016193c02f879a8023185400c8479001601ac35580108033002c00c88e100bf1ddc3b7881f103a205c27f89728033185400c800b0eee1944530879b103e1dbc476829f0c2a2074025c00108b605a41f684ff14f2017418e84d701ad006600587770c9e27b43cd879908d611a43b788ed11a21c6c025866d058a1b4408b80190102022a025c777053e19b4071880f101a13fc556805e8017002c0158067024901064038619101900fe0208832805f24d438d88d101160372001c4650005002e0008479015608bc327879b11da00fc03680650b66297433681af057a002c321802f104a033c03e80a718fa129427b402f8002190c0d7813300de03e412c81cb06a629d2005c00108f202ac117864f0f3600fc476806d00ca16cc52e866d05f61b0c15e81af0b921c9c0058825019e029c3cb84a50095002e0008a5d035e0a2419f8513026601bc07c80ad005e002c0c281e114ea0c6c089825903460d042528211053a03ba017ca5d017600bc2f68349017e063c0db861d093d019600080ab045e193c3cd88ed007e01b42f68513051616a42d58297114e0d4c34880a50ace18ec05c80b304562f340ce810d0362094c12c8065019d02ce23c80ab045e193c3cc88d1016502e600082970d2216a40c185ab0172008c08681b10086096205cc297017627e405f406d88f202a402c8c4e807f02ac117864f0f3223442f6847900da00fc059c4a50be102ae00085ed08f2144c2bd8125015601b4328879911a22a0c25281630c7602c42d98a5d14c206bc15e822b1932039403e84f6816317b42bd851302c618ec14585a90b560a5c453814f055206340c4802f041a1a4c10f828709e208aa055c0010bda05a40558a5d0b9201d40f5841316522a141858189055102ae00085ed0a2616a42d58297114e1a440a782a9115a06343118188814f1704329408b8436022a051c2230355026608a866a811b00042858d28810f19443cd873d07ee205a041c0bf01e901fe328801f91de007a03cc79d073101b6412806d0ca101c661e800080d71ddc031c09d13d9017e016880d00a300cc166404b81ce08aa01fc00102d2065c04c81850306071c5e985c909a205144564031805a2c0c06f8afe805b08c4000401f94822d54414401583660672009c127051200ba000c0f70001003e1638b108003000406240058c9607cc03f8696800300043f9800f0bea192c0958103030e0d043288799126a1c6c23c821304be0b9434f84a51495000e2308828800320940628005051e000400980570006023c07488168007000c046804b007e106403c400387ae1944259879b0f321d3c468893508da01041398b0d083e22e45268003010621ba002c0130d8620945ed80c48003003c2b9850b002600044dc801f006202e4002802d01a2247c45a80230216005413181d300522f1432b4015985626e42b9850b123e22d401182630a6e07640a98bc514560f1c27182fc800b00540024031801e26e42b9850b002600040eb814901a2124c028802d904a03140be879b0f3223b43f980570062010200fc00f0026) (q (ReplayFast.packedGroup 6 0x1c0028a97000211e4084801080030004006803d000e2a5c009800b0012000c26b86510f461bcc3cc879b11da1cf4007801e8013001c0068a97001619443cd88ed000215a4046800f0a1600bc2d980090cd5004e007800d00ca0002007c02100150036005850b000215a400a88b5000a01b42eb805f0026001c073803700ea023461a8062801718540004009800e05f40128008800719443cd88ed0e7a00040028587001a119400d812916062d54007837d0a4e0734596400180ae001c002801d006a000423c800b0076194c3cd873d000601e40298aff102d000e003801d0002001401a86530f3623b415e8055006e000c35583c900fa2bbc27d4003803a11e400188f08003008c002801d0016004c00080550bae005c24780b70c7201ca00bc007006a009a000c0050016007400380cf002e11e401d807900ba013c00c8029000203c4021402988f200ec15982b5037e010c01480cc804f002c00282bd00aa2e9419a85d708b601ec03340238056007602b801d000e00d200ec82500160074010800b0c9e1e8c37987990f3623b439e802309ae007e00388d1000a00ec40b881f0f920e245718085019209e437f866d02020af400f8092804700943274021800e001401d8573002626e404680cf00aa008c027804c803b002c327801d00420012012c031102d0086285857300ea170c00680a9008d007e0298078802f00840128050802700542c08081012e247c027805e801f0f4402d400b8016015a006c017007200ec0308027002d002e0058479000e001401d802b02121ddc64180350f361e644f6876f11da118406c884300d613fc0678193003d002e00587770f56001c641879b11da1dbc005877700962072005c587002619343cc800b005a004c326879b11da001428985ed0946003c00b80a900b219ac0068008805b004c0168125000a010402240138026161c00381250142320a009c005002600ca005c00b007d00ce01d81690092018402a806f06a60172016c817001719343cd88ed08ca19ac1e88465000a0a3c32688f113d21e6c0e6837d0015007e23584690a5e00cc0168141117900763cc8935000e209406587c8802705a4002800700760104034804900c2015401182b5009e07ac3714007800a001c08480050076004c00f8007025615cc38b8077170e175c038805e8023004403f4001803a0002040c24d000101ee07d800080f3091c00040778322000203ac39f000101ce128800080e303f4000406f8d720002036c121000100b6016816680d72dcc000406983ca0002033c0d70001018e363800080bf25b4000405d81a6000202acb45000101465a38000809f01d4000404d84aa000201dc225000100e61688000806f0b4c000402582f6000200cc173000100560bc80008027001c002810900ae001c01584790eee004c000800700561ddc0028479044a00545848a610ca20af43cd8b8111da055c52080d90fca00dc4214015800200141128375057a0092009c6150031001e02b8001000a089400a801f011e00e42b4808d009a001c584876d0ca21e6c02a803b033a05dc3b4801304fa03d2026c001002a0014112801f0072142c2b4808d005e16cc2eb803b1a4609a403c4039800a0054047804d009e00e4003c0010a1615cc694822500e626e45a28006809f000400a850b0ae634a40268005044a007c01785b30bae348c1348062809b00040028225002a007c28585731a5200ec5548769005e05cc026819d02ee328c00980f5050a074201dc0010b86247c16980c100de089c52c401f800209fc0bc809b00e1005e0ce8012802b015c01d8017045e007c0278001045e2c24327879b11da001402880151749014640e822f1612193c3cd876f000a116c009877711da012c336403b8002005c1178b090c9e1e6c476876f003e0014039842700a20004112845b17a20a7c168877d19f206cc0b7865704ba00ec18c86ce80a300042138073000a32ec20a80bd063a07a41878b2916920252026c001032e05a465d404b809a207a00ac29f057a018400a801380020894030800f0025005600a86b8803f007c00b822f01520014326879b11da0274335829f0b66027a00fc017045e02a4025864d0f361dbc47688251612007c02c821d029a01ec0268c58809700040028017045e02a403981690c9a1e6c3b788ed1612014406b81e900b208fc33689ed00c22074025881e80a3000422d81eb03f20a7c01180610269013601684ff0cd6038c002828f155a0142022c005001e0032018c0911035005e02b801700621854047804500020014112804d102d015600d88168063185400b8031009f023c01cc045102d00c6000827f000a089456282bd0c2a0274478401780ae00c430a8001000a01043bb8225009a135c0c987ab0c9a1e6c3b788ed053e013c40e802d08ee1eac071828d04ca2aec19283f50072072400b8ae4809f20ac09b805c8083000411281e500c2003c0ce801382ee08fc009818300ed00c60188825003e185413b401f800a003c30a800c801f0004030800e801b0004326879911a20014030822502ee003435c8c6312060b9448282ff0d12044408e85e5003d00c6000827f000a089402a8ac5057a2d140248777004b18543d5401f8b4e06142d080250525003e0dd85e30a362d142e382a0801b0004326879b11da001415e8b4511e2) (ReplayFast.packedGroup 0 0x18a015c007800b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458312 : (runProg 6 (evenMask 217) (s2458312,get4 s2458312 0) p2458312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h32 h43 h44 h51 h56 h58 h59 h61 h64 h91 h96 h100 h107 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have u115 := (R (R (R Z4096 u32 32) u51 51) u96 96)
  have good : Claims4 f s2458312 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4061,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1155 71),Z2150,(R u115 Z2844 115)⟩,⟨(R u43 (R u27 Z484 27) 43),Z1416,Z2358,(R Z3210 u122 122)⟩,⟨(R u7 Z694 7),(R Z1586 u91 91),(R u57 Z2496 57),Z3470⟩,⟨(R Z895 u66 66),(R u70 Z1935 70),(R u120 Z2686 120),Z3817⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4099 u32 32) u96 96),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1234 57),(R (R (R u43 Z2195 43) u44 44) u59 59),(R u120 Z2902 120)⟩,⟨Z569,Z1456,Z2379,Z3291⟩,⟨(R u71 Z732 71),(R u36 Z1696 36),Z2547,Z3578⟩,⟨Z1003,(R u7 Z1971 7),Z2736,Z3862⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4140,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1296,(R Z2301 u61 61),(R u121 Z2943 121)⟩,⟨Z616,Z1487,Z2411,Z3327⟩,⟨(R u1 Z800 1),Z1746,Z2586,Z3712⟩,⟨(R Z1055 u69 69),Z2011,(R Z2776 u56 56),Z3885⟩⟩,⟨⟨(R Z442 u2 2),(R (R u27 Z1345 27) u59 59),Z2332,(R Z3101 u122 122)⟩,⟨(R u6 Z651 6),(R Z1531 u96 96),(R (R Z2461 u44 44) u64 64),Z3385⟩,⟨Z858,Z1890,(R u115 Z2643 115),Z3759⟩,⟨(R u70 Z1102 70),(R u121 Z2096 121),Z2797,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4081,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1193 120),Z2161,(R u115 Z2849 115)⟩,⟨(R (R (R Z524 u67 67) u91 91) u107 107),(R (R Z1423 u91 91) u96 96),Z2362,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z701 7),(R u1 Z1653 1),(R Z2511 u51 51),Z3517⟩,⟨(R u27 Z900 27),(R u70 Z1944 70),Z2703,Z3830⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4115,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1252 121),Z2265,(R u120 Z2908 120)⟩,⟨Z578,Z1462,Z2385,Z3296⟩,⟨Z752,(R u36 Z1705 36),Z2554,Z3593⟩,⟨(R Z1027 u5 5),(R u7 Z1978 7),(R Z2747 u125 125),Z3873⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4146,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1303,Z2311,(R u121 (R u115 Z3027 115) 121)⟩,⟨Z625,Z1499,Z2422,Z3337⟩,⟨(R u65 Z824 65),(R (R (R Z1794 u67 67) u100 100) u107 107),(R Z2592 u122 122),Z3718⟩,⟨(R u6 Z1074 6),(R u120 Z2051 120),(R u120 Z2783 120),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨Z453,Z1375,Z2337,Z3178⟩,⟨(R u70 Z667 70),(R u27 Z1546 27),Z2469,Z3412⟩,⟨(R Z868 u2 2),(R Z1901 u69 69),Z2647,Z3771⟩,⟨(R u7 Z1126 7),(R u121 Z2109 121),Z2821,Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4087,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1216,(R Z2167 u122 122),(R u120 Z2889 120)⟩,⟨Z528,Z1434,Z2367,Z3247⟩,⟨(R u71 Z714 71),(R u65 Z1676 65),(R u121 Z2523 121),Z3564⟩,⟨(R (R Z945 u67 67) u91 91),(R u70 Z1950 70),Z2712,Z3839⟩⟩,⟨⟨⟨Z368,Z4121,Z368,Z368⟩,Z1269,(R (R Z2273 u100 100) u107 107),(R u57 Z2926 57)⟩,⟨Z596,Z1471,Z2392,(R u120 Z3304 120)⟩,⟨Z772,Z1725,(R Z2565 u58 58),Z3620⟩,⟨Z1037,(R u71 Z1994 71),(R Z2752 u125 125),Z3877⟩⟩,⟨⟨⟨Z417,Z4152,Z417,Z417⟩,Z1312,(R Z2323 u125 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z633,Z1512,(R Z2431 u107 107),Z3372⟩,⟨(R u65 Z835 65),Z1852,(R u115 Z2625 115),Z3735⟩,⟨(R u70 Z1086 70),(R u57 Z2070 57),Z2787,Z4025⟩⟩,⟨⟨Z460,(R u27 Z1383 27),Z2342,(R (R Z3183 u58 58) u61 61)⟩,⟨(R u70 Z674 70),(R u27 Z1552 27),Z2475,Z3434⟩,⟨Z878,(R u6 Z1912 6),(R u36 Z2667 36),Z3778⟩,⟨(R u71 Z1139 71),Z2124,(R u120 Z2835 120),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R (R Z4093 u32 32) u96 96),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1226 57),(R u43 Z2185 43),(R u120 Z2895 120)⟩,⟨(R Z553 u44 44),(R Z1452 u61 61),Z2372,(R Z3259 u125 125)⟩,⟨(R u71 Z726 71),(R u65 Z1685 65),(R u121 Z2531 121),Z3570⟩,⟨Z988,(R u7 Z1962 7),(R Z2725 u61 61),Z3858⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4135,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1292 u58 58),Z2283,(R u121 Z2936 121)⟩,⟨Z609,(R Z1479 u125 125),Z2398,Z3318⟩,⟨(R (R Z790 u72 72) u96 96),(R (R Z1742 u66 66) u100 100),Z2573,Z3665⟩,⟨Z1045,(R u71 Z2002 71),Z2761,Z3881⟩⟩,⟨⟨⟨Z433,Z4165,Z433,Z433⟩,(R Z1320 u122 122),(R Z2328 u125 125),Z3095⟩,⟨(R u6 Z642 6),Z1517,Z2450,Z3378⟩,⟨Z847,Z1883,(R u115 Z2638 115),Z3746⟩,⟨(R u70 Z1095 70),(R u57 (R u43 Z2078 43) 57),(R u120 Z2792 120),Z4031⟩⟩,⟨⟨(R Z469 u66 66),Z1390,Z2348,(R (R Z3205 u122 122) u125 125)⟩,⟨Z682,(R (R Z1581 u91 91) u96 96),Z2485,Z3443⟩,⟨Z886,(R u6 Z1921 6),(R u120 (R u115 Z2678 115) 120),Z3801⟩,⟨(R u71 Z1148 71),(R (R Z2140 u44 44) u58 58),(R u120 (R u115 Z2839 115) 120),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4062,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1156 71),Z2154,(R u115 Z2845 115)⟩,⟨(R u43 (R u27 Z490 27) 43),Z1417,Z2359,Z3211⟩,⟨(R u7 Z695 7),Z1640,(R u57 Z2497 57),Z3472⟩,⟨(R Z896 u66 66),(R u70 Z1938 70),Z2688,Z3818⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4100 u32 32) u96 96),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1235 57),(R (R u43 Z2196 43) u59 59),(R u120 Z2903 120)⟩,⟨Z574,Z1457,Z2381,(R u120 Z3292 120)⟩,⟨Z735,Z1699,Z2548,Z3579⟩,⟨Z1004,(R u7 Z1974 7),Z2739,Z3863⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4142,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1297,(R Z2302 u61 61),(R u121 Z2944 121)⟩,⟨Z618,Z1488,Z2412,Z3331⟩,⟨(R u1 Z802 1),(R u43 (R u36 Z1748 36) 43),(R Z2588 u122 122),Z3713⟩,⟨Z1057,(R u36 Z2016 36),(R u120 Z2780 120),Z4015⟩⟩,⟨⟨(R Z443 u2 2),(R (R u27 Z1346 27) u59 59),Z2333,(R Z3102 u122 122)⟩,⟨(R u6 Z653 6),(R Z1533 u96 96),Z2463,Z3386⟩,⟨Z860,Z1892,(R u115 Z2644 115),Z3760⟩,⟨(R u70 Z1103 70),(R u121 Z2098 121),Z2804,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4082,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u120 Z1196 120),(R Z2164 u122 122),(R u115 Z2850 115)⟩,⟨(R (R (R Z525 u67 67) u91 91) u107 107),(R (R Z1424 u91 91) u96 96),Z2363,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z703 7),(R u65 Z1670 65),(R u121 (R u115 Z2516 115) 121),Z3524⟩,⟨(R u115 Z928 115),(R u70 Z1946 70),Z2704,Z3833⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4116,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1260 121),Z2268,(R u120 Z2909 120)⟩,⟨Z579,Z1465,(R u43 Z2388 43),(R u120 Z3298 120)⟩,⟨(R (R Z760 u8 8) u32 32),(R u36 Z1707 36),Z2557,Z3596⟩,⟨Z1032,(R u71 Z1988 71),(R Z2748 u125 125),Z3874⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4148,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1306,Z2315,(R u121 (R u115 Z3036 115) 121)⟩,⟨(R Z627 u69 69),Z1500,Z2424,Z3339⟩,⟨(R u65 Z828 65),(R u36 Z1800 36),(R Z2593 u122 122),Z3719⟩,⟨(R u6 Z1076 6),(R (R Z2059 u72 72) u100 100),Z2784,Z4021⟩⟩,⟨⟨Z454,(R u27 Z1377 27),Z2339,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z668 70),(R u27 Z1547 27),Z2471,Z3413⟩,⟨Z873,(R Z1902 u69 69),(R u36 Z2661 36),Z3774⟩,⟨(R u7 Z1127 7),(R Z2112 u107 107),(R (R Z2829 u51 51) u56 56),Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4088,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u57 (R u27 Z1220 27) 57),(R Z2168 u122 122),(R u120 Z2890 120)⟩,⟨(R Z550 u44 44),Z1445,Z2368,Z3255⟩,⟨(R u71 Z720 71),(R u65 Z1679 65),(R u121 (R u115 Z2525 115) 121),Z3566⟩,⟨Z951,(R u70 Z1951 70),Z2713,Z3840⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4122,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1274,(R (R Z2274 u100 100) u107 107),(R u57 Z2927 57)⟩,⟨Z599,(R Z1476 u125 125),(R u43 Z2394 43),(R u120 Z3307 120)⟩,⟨Z778,Z1727,(R Z2566 u58 58),Z3652⟩,⟨Z1039,(R u71 Z1997 71),Z2753,Z3878⟩⟩,⟨⟨⟨Z421,Z4159,Z421,Z421⟩,(R Z1317 u122 122),(R Z2325 u125 125),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨(R u6 Z635 6),Z1513,(R Z2433 u107 107),Z3373⟩,⟨(R u65 Z837 65),(R Z1874 u5 5),(R u115 Z2626 115),Z3737⟩,⟨(R u70 Z1089 70),(R u57 Z2072 57),Z2788,Z4027⟩⟩,⟨⟨Z463,(R u27 Z1384 27),Z2343,Z3198⟩,⟨(R u70 Z676 70),(R u27 Z1553 27),Z2482,Z3437⟩,⟨Z880,(R u6 Z1915 6),(R u120 (R u115 Z2674 115) 120),Z3780⟩,⟨(R u71 Z1142 71),Z2126,(R u120 Z2836 120),(R (R Z4050 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4094 u32 32) u96 96),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 (R u27 Z1229 27) 57),(R (R (R u43 Z2191 43) u44 44) u59 59),(R u120 Z2896 120)⟩,⟨Z556,(R Z1453 u61 61),Z2374,(R Z3260 u125 125)⟩,⟨(R u71 Z727 71),Z1687,(R u121 Z2532 121),Z3572⟩,⟨Z1000,(R u7 Z1965 7),(R Z2726 u61 61),Z3859⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4137,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1293 u58 58),(R Z2297 u61 61),(R u121 Z2937 121)⟩,⟨Z610,(R Z1480 u125 125),(R u43 Z2399 43),Z3319⟩,⟨(R (R Z791 u72 72) u96 96),(R (R Z1743 u66 66) u100 100),Z2577,Z3707⟩,⟨Z1048,(R u71 Z2003 71),Z2762,Z3882⟩⟩,⟨⟨⟨Z434,Z4166,Z434,Z434⟩,(R Z1321 u122 122),Z2329,Z3097⟩,⟨(R u6 Z644 6),Z1525,(R (R Z2456 u44 44) u64 64),Z3380⟩,⟨Z849,Z1884,(R u115 Z2640 115),Z3749⟩,⟨(R u70 Z1097 70),(R u57 (R u43 Z2080 43) 57),(R u120 Z2793 120),Z4032⟩⟩,⟨⟨(R Z472 u66 66),Z1391,Z2351,(R (R Z3206 u122 122) u125 125)⟩,⟨Z686,(R (R Z1582 u91 91) u96 96),Z2487,Z3445⟩,⟨Z889,(R u6 Z1923 6),(R u120 (R u115 Z2680 115) 120),Z3803⟩,⟨(R u71 Z1150 71),(R (R Z2141 u44 44) u58 58),(R u120 Z2840 120),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4077 u32 32) u96 96),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1158,Z2156,Z2846⟩,⟨(R u43 (R u27 Z493 27) 43),Z1421,Z2360,Z3231⟩,⟨(R u7 Z697 7),(R u1 Z1647 1),(R u57 Z2505 57),Z3491⟩,⟨(R Z897 u66 66),(R u70 Z1940 70),(R u120 Z2691 120),Z3823⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4101 u32 32) u96 96),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u121 Z1249 121),Z2261,(R u120 Z2906 120)⟩,⟨Z575,Z1459,Z2382,Z3293⟩,⟨Z739,Z1701,Z2551,Z3589⟩,⟨Z1019,(R u7 Z1976 7),Z2742,Z3866⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4144,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1300,Z2304,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z619,Z1490,Z2416,Z3333⟩,⟨(R u1 Z811 1),(R u43 (R u36 Z1751 36) 43),(R Z2589 u122 122),Z3715⟩,⟨(R u6 Z1063 6),(R u36 Z2022 36),(R u120 Z2781 120),Z4016⟩⟩,⟨⟨Z450,(R (R u27 Z1347 27) u59 59),Z2335,(R Z3104 u122 122)⟩,⟨(R u70 Z661 70),Z1534,Z2466,Z3388⟩,⟨Z863,Z1895,(R u115 Z2645 115),Z3762⟩,⟨Z1105,(R u121 Z2100 121),Z2806,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4083,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u120 Z1202 120),Z2165,(R u120 Z2887 120)⟩,⟨(R (R (R Z526 u67 67) u91 91) u107 107),(R (R Z1426 u91 91) u96 96),Z2365,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u7 Z704 7),(R u65 Z1673 65),(R u121 Z2519 121),Z3531⟩,⟨(R u115 Z931 115),(R u70 Z1947 70),Z2706,Z3835⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4118,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1261 121),(R (R Z2270 u100 100) u107 107),(R u120 Z2910 120)⟩,⟨Z580,Z1466,(R u43 Z2389 43),(R u120 Z3301 120)⟩,⟨(R (R Z763 u8 8) u32 32),Z1710,(R Z2562 u58 58),Z3602⟩,⟨Z1034,(R u71 Z1991 71),(R Z2750 u125 125),Z3875⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4150,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1307,Z2317,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R Z628 u69 69),(R Z1502 u32 32),(R Z2429 u107 107),Z3341⟩,⟨(R u65 Z830 65),(R (R u36 Z1823 36) u44 44),(R u115 Z2623 115),Z3722⟩,⟨(R u6 Z1077 6),Z2064,Z2785,Z4023⟩⟩,⟨⟨Z457,(R u27 Z1378 27),Z2340,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z670 70),Z1549,Z2472,Z3415⟩,⟨Z875,Z1905,Z2662,Z3775⟩,⟨(R u7 Z1129 7),Z2117,(R u120 (R u115 Z2833 115) 120),Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4089,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u57 Z1223 57),(R Z2169 u122 122),(R u120 Z2892 120)⟩,⟨(R Z551 u44 44),(R Z1450 u61 61),Z2369,Z3257⟩,⟨(R u71 Z721 71),(R u65 Z1681 65),(R u121 (R u115 Z2528 115) 121),Z3568⟩,⟨Z979,Z1952,(R Z2721 u61 61),Z3841⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4132,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1277,Z2276,(R u57 Z2928 57)⟩,⟨(R Z601 u5 5),(R Z1477 u125 125),(R u43 Z2395 43),(R Z3313 u96 96)⟩,⟨(R (R Z786 u72 72) u96 96),Z1736,(R Z2567 u58 58),Z3656⟩,⟨Z1041,(R u71 Z1999 71),Z2758,Z3879⟩⟩,⟨⟨⟨Z424,Z4160,Z424,Z424⟩,(R Z1318 u122 122),(R Z2326 u125 125),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨(R u6 Z638 6),Z1514,(R Z2434 u107 107),Z3375⟩,⟨Z840,(R Z1875 u5 5),(R u115 Z2629 115),Z3739⟩,⟨(R u70 Z1091 70),(R u57 Z2074 57),(R u120 Z2790 120),Z4029⟩⟩,⟨⟨Z466,(R u27 Z1385 27),Z2345,Z3199⟩,⟨(R u70 Z677 70),Z1575,Z2483,Z3439⟩,⟨Z882,(R u6 Z1918 6),(R u115 Z2675 115),Z3782⟩,⟨(R u71 Z1144 71),Z2135,(R u120 (R u115 Z2837 115) 120),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4095 u32 32) u96 96),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 (R u27 Z1231 27) 57),(R (R (R u43 Z2193 43) u44 44) u59 59),(R u120 Z2898 120)⟩,⟨Z563,(R Z1454 u61 61),Z2376,(R Z3261 u125 125)⟩,⟨(R u71 Z729 71),Z1693,Z2541,Z3574⟩,⟨Z1001,(R u7 Z1967 7),Z2729,Z3860⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4138,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1294 u58 58),(R Z2299 u61 61),(R u121 Z2938 121)⟩,⟨Z612,Z1481,(R u43 Z2401 43),Z3320⟩,⟨Z792,(R Z1744 u66 66),Z2579,Z3708⟩,⟨(R Z1051 u69 69),(R u71 Z2004 71),Z2770,Z3883⟩⟩,⟨⟨⟨Z437,Z4167,Z437,Z437⟩,(R u27 Z1334 27),Z2330,(R Z3099 u122 122)⟩,⟨(R u6 Z647 6),Z1526,(R (R Z2458 u44 44) u64 64),Z3382⟩,⟨Z854,Z1886,(R u115 Z2641 115),Z3756⟩,⟨(R u70 Z1099 70),(R u57 Z2081 57),(R u120 Z2794 120),Z4034⟩⟩,⟨⟨Z474,Z1395,Z2356,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u7 Z688 7),(R (R Z1583 u91 91) u96 96),Z2488,Z3446⟩,⟨(R Z892 u66 66),(R u6 Z1924 6),(R u115 Z2682 115),Z3806⟩,⟨(R u71 Z1152 71),(R (R Z2143 u44 44) u58 58),(R u120 Z2841 120),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4079,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1164,Z2158,Z2847⟩,⟨Z501,(R (R Z1422 u91 91) u96 96),Z2361,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z700 7),(R u1 Z1650 1),(R u57 Z2506 57),Z3495⟩,⟨Z898,(R u70 Z1941 70),Z2700,Z3824⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4114,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u121 Z1251 121),Z2262,(R u120 Z2907 120)⟩,⟨Z577,Z1460,(R u43 Z2383 43),(R u120 Z3295 120)⟩,⟨Z746,(R u36 Z1704 36),Z2553,Z3591⟩,⟨(R Z1025 u5 5),(R u7 Z1977 7),Z2745,Z3868⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4145,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1301,Z2306,(R u121 Z3026 121)⟩,⟨Z622,Z1491,Z2418,Z3335⟩,⟨(R u65 Z821 65),(R u115 Z1784 115),(R Z2591 u122 122),Z3716⟩,⟨(R u6 Z1067 6),(R u120 Z2045 120),(R u120 Z2782 120),Z4018⟩⟩,⟨⟨Z451,(R (R u27 Z1348 27) u59 59),Z2336,Z3158⟩,⟨(R u70 Z664 70),(R u27 Z1545 27),Z2467,Z3408⟩,⟨(R Z866 u2 2),(R Z1900 u69 69),(R u115 Z2646 115),Z3763⟩,⟨(R u7 Z1124 7),(R u121 Z2107 121),Z2820,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z4085,(R u36 Z161 36),(R u36 Z161 36)⟩,(R (R Z1210 u72 72) u96 96),(R Z2166 u122 122),(R u120 Z2888 120)⟩,⟨Z527,Z1428,Z2366,Z3243⟩,⟨(R u7 Z706 7),(R u65 Z1675 65),(R u121 Z2522 121),Z3563⟩,⟨(R u115 Z937 115),(R u70 Z1949 70),Z2707,Z3837⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4120,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1263 u91 91),(R (R Z2271 u100 100) u107 107),(R u120 Z2911 120)⟩,⟨Z590,Z1468,Z2390,Z3302⟩,⟨Z766,Z1724,(R Z2563 u58 58),Z3613⟩,⟨Z1035,(R u71 Z1993 71),(R Z2751 u125 125),Z3876⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4151,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1309,Z2320,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R Z631 u69 69),Z1506,(R Z2430 u107 107),Z3352⟩,⟨(R u65 Z832 65),(R (R u36 Z1825 36) u44 44),(R u115 Z2624 115),Z3733⟩,⟨Z1079,(R u57 (R u43 Z2067 43) 57),Z2786,Z4024⟩⟩,⟨⟨Z459,(R u27 Z1379 27),Z2341,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z673 70),Z1550,Z2474,Z3417⟩,⟨Z876,(R u6 Z1909 6),(R u36 Z2663 36),Z3776⟩,⟨(R u7 Z1130 7),Z2122,(R u120 Z2834 120),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R Z4091 u32 32) u96 96),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1225 57),(R u43 Z2183 43),(R u120 Z2894 120)⟩,⟨(R Z552 u44 44),(R Z1451 u61 61),Z2371,(R Z3258 u125 125)⟩,⟨(R u71 Z723 71),(R u65 Z1684 65),(R u121 (R u115 Z2529 115) 121),Z3569⟩,⟨Z982,Z1958,(R Z2724 u61 61),Z3854⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4133,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1291 u58 58),Z2280,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R Z602 u5 5),(R Z1478 u125 125),Z2396,Z3317⟩,⟨(R (R Z789 u72 72) u96 96),(R (R Z1741 u66 66) u100 100),Z2570,Z3661⟩,⟨Z1043,(R u71 Z2000 71),Z2760,Z3880⟩⟩,⟨⟨⟨Z431,Z4161,Z431,Z431⟩,(R Z1319 u122 122),(R Z2327 u125 125),Z3083⟩,⟨(R u6 Z641 6),Z1516,Z2435,Z3376⟩,⟨Z845,Z1880,(R u115 Z2630 115),Z3742⟩,⟨(R u70 Z1093 70),(R u57 (R u43 Z2076 43) 57),(R u120 Z2791 120),Z4030⟩⟩,⟨⟨(R Z468 u66 66),Z1389,Z2346,Z3200⟩,⟨(R u70 Z679 70),Z1576,Z2484,Z3441⟩,⟨Z884,(R u6 Z1920 6),(R u115 Z2677 115),Z3783⟩,⟨(R u71 Z1146 71),(R (R Z2138 u44 44) u58 58),(R u120 (R u115 Z2838 115) 120),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),(R (R Z4097 u32 32) u96 96),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 (R u27 Z1232 27) 57),(R (R (R u43 Z2194 43) u44 44) u59 59),(R u120 Z2899 120)⟩,⟨Z568,Z1455,Z2378,(R Z3263 u125 125)⟩,⟨(R u71 Z730 71),(R u36 Z1695 36),Z2545,Z3575⟩,⟨Z1002,(R u7 Z1968 7),Z2730,Z3861⟩⟩,⟨⟨⟨Z391,Z4139,Z391,Z391⟩,(R Z1295 u58 58),(R Z2300 u61 61),(R u121 Z2942 121)⟩,⟨Z613,Z1486,Z2410,Z3321⟩,⟨(R u1 Z798 1),(R (R Z1745 u66 66) u100 100),Z2583,Z3710⟩,⟨(R Z1053 u69 69),Z2005,Z2771,Z3884⟩⟩,⟨⟨Z440,(R (R u27 Z1344 27) u59 59),Z2331,(R Z3100 u122 122)⟩,⟨(R u6 Z650 6),(R Z1528 u96 96),(R (R Z2460 u44 44) u64 64),Z3384⟩,⟨Z856,Z1889,(R u115 Z2642 115),Z3758⟩,⟨(R u70 Z1100 70),(R u57 Z2083 57),Z2796,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u43 Z481 43),Z1415,Z2357,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z691 7),(R (R Z1585 u91 91) u96 96),(R u57 Z2493 57),Z3469⟩,⟨(R Z894 u66 66),(R u6 Z1925 6),(R u120 Z2684 120),Z3816⟩,⟨(R u71 Z1153 71),Z2147,(R u115 Z2843 115),Z4060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458312 ok2458312)
