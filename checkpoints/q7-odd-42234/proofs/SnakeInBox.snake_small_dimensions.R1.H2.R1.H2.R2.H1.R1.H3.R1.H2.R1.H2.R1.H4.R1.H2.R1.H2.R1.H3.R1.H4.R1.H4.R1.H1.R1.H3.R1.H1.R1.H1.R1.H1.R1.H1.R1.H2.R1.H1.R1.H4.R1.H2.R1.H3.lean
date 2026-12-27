import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2458062 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 69826438291535) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 12483354682) (lf 15235113123) (lf 15235113123)) (lf 69823216705583) (lf 999920078253801626)) (node (node (lf 1302673) (lf 1153058410315186392) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 128654135607336) (lf 58827831894059) (lf 58827831894059)) (lf 13758931139) (lf 140202833862815)) (node (node (lf 7822230220957683957892) (lf 3326211) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702697) (lf 6241787981) (lf 59930162274341)) (node (node (lf 6241361941) (lf 3342673) (lf 6241361941) (lf 6241361941)) (lf 16711622837) (lf 981901281160872082) (lf 15638241449))) (node (node (node (lf 873787397950718084) (lf 140203773485263) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 16912539772) (lf 99517413499043) (lf 99517413499043)) (lf 17248542909) (lf 68725987057741)) (node (node (lf 1319057) (lf 140754468700348) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 123157785346106) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13893165251) (lf 123710025212121)) (node (node (lf 18143619768329) (lf 3326223) (lf 18143619768329) (lf 18143619768329)) (lf 12550840499) (lf 1695823) (lf 1062975421309026468)) (node (node (lf 4228128799) (lf 3252619) (lf 4228128799) (lf 4228128799)) (lf 270248416591036442) (lf 119311307415701) (lf 495454789460115498))) (node (node (node (lf 1237127) (lf 15906709681) (lf 1237127) (lf 1237127)) (node (lf 6912548903) (lf 15033573472) (lf 6912548903) (lf 6912548903)) (lf 855787295642878112) (lf 139103322218709)) (node (node (lf 14161191059) (lf 140203773386943) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 125358956118106) (lf 11879686309) (lf 11879686309)) (lf 15637979273) (lf 9445746397715736690848)) (node (node (lf 7969822190145161576596) (lf 3211559) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 99517816152213) (lf 14966972619) (lf 131407143526567)) (node (node (lf 14966579351) (lf 12080685108) (lf 14966579351) (lf 14966579351)) (lf 855786745484361882) (lf 51682550005782) (lf 68726792478821))) (node (node (node (lf 1679505) (lf 6577340466) (lf 1679505) (lf 1679505)) (node (lf 3837174991453258285064) (lf 116558433779736) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 3615931174303144902723) (lf 8523620447)) (node (node (lf 83417800140907063963435012) (lf 17249050873) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 139653278580836) (lf 11879702699) (lf 11879702699)) (lf 129206509478091) (lf 15369789603)) (node (node (lf 120409073885339) (lf 3350935) (lf 120409073885339) (lf 120409073885339)) (lf 30789681332246) (lf 1843409) (lf 1621353597059760168)) (node (node (lf 1335331) (lf 16644087928) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 51133398278219) (lf 139104127639757)))) (node (node (node (node (lf 286739) (lf 16040943847) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 14630838362) (lf 55528088969251) (lf 55528088969251)) (lf 11732696719070832476190) (lf 53332555817045)) (node (node (lf 1433735) (lf 1153058409375531192) (lf 1433735) (lf 1433735)) (node (lf 10994736881380318609451) (lf 102266661453876) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125907840311491) (lf 1008928926708908190)) (node (node (lf 1677910035) (lf 3227913) (lf 1677910035) (lf 1677910035)) (lf 1450157) (lf 7315628109) (lf 486444291670442020)) (node (node (lf 12684861595) (lf 3342687) (lf 12684861595) (lf 12684861595)) (lf 12416524441) (lf 46734814781461) (lf 16712016041))) (node (node (node (lf 303109) (lf 9372022478413690945710) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 10201735192) (lf 125906229469349) (lf 125906229469349)) (lf 12819243169) (lf 105180088500219139439820828)) (node (node (lf 1543675923) (lf 69826438225983) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 136351925076026) (lf 1417261) (lf 1417261)) (lf 1035941177349128326) (lf 123710025179345)) (node (node (lf 252219172996694024) (lf 3277077) (lf 252219172996694024) (lf 252219172996694024)) (lf 12550824083) (lf 7449747535) (lf 61029942616103)) (node (node (lf 6375596059) (lf 1105925) (lf 6375596059) (lf 6375596059)) (lf 105016045559963) (lf 990910679573217428) (lf 130307900334251))) (node (node (node (lf 9739988966106397196292) (lf 17248886993) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96218610196643) (lf 15436226662) (lf 96218610196643) (lf 96218610196643)) (lf 1153025970560958624) (lf 139103053717709)) (node (node (lf 12013756563) (lf 1153061708313116862) (lf 12013756563) (lf 12013756563)) (node (lf 15906349229) (lf 138553095848026) (lf 15906349229) (lf 15906349229)) (lf 1044949476048404616) (lf 7181475939)) (node (node (lf 1269787) (lf 3195179) (lf 1269787) (lf 1269787)) (lf 846777897163571364) (lf 16040845519) (lf 135805189808295)) (node (node (lf 53328528793625) (lf 14228168788) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860085) (lf 16711885013) (lf 68726792478765))) (node (node (node (lf 1417373) (lf 1859795) (lf 1417373) (lf 1417373)) (node (lf 101716168335525) (lf 126454038577176) (lf 101716168335525) (lf 101716168335525)) (lf 15235326147) (lf 6376087631)) (node (node (lf 99516071190675) (lf 2105597) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 139653412798566) (lf 11745452199) (lf 11745452199)) (lf 120410416439491) (lf 15772442819)) (node (node (lf 120409073868947) (lf 3342661) (lf 120409073868947) (lf 120409073868947)) (lf 3825639465) (lf 5704933443) (lf 128108608659625)) (node (node (lf 6644080675) (lf 17046741118) (lf 6644080675) (lf 6644080675)) (lf 12685058221) (lf 423388948615217178) (lf 15906676909)))) (node (node (node (node (lf 1335429) (lf 17114718439) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 15301927012) (lf 55528894308389) (lf 55528894308389)) (lf 17114325167) (lf 51133398294605)) (node (node (lf 1695919) (lf 8389492796) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 125356405981236) (lf 102815948431523) (lf 102815948431523)) (lf 15369674949) (lf 1144036915530023070)) (node (node (lf 188435) (lf 3260685) (lf 188435) (lf 188435)) (lf 3959857203) (lf 15906480331) (lf 130307497681093)) (node (node (lf 14832378013) (lf 3309933) (lf 14832378013) (lf 14832378013)) (lf 1116994424494424216) (lf 46734747664404) (lf 61030211084331))) (node (node (node (lf 1351813) (lf 16040960177) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 12080783412) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12685090977) (lf 139103322218715)) (node (node (lf 1812127763) (lf 69826371108926) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 123159530176596) (lf 4094042157) (lf 4094042157)) (lf 14564335815) (lf 141302345490593)) (node (node (lf 119307817394327) (lf 3277083) (lf 119307817394327) (lf 119307817394327)) (lf 33538661834773) (lf 6375989319) (lf 495453140528414790)) (node (node (lf 10805829787) (lf 1187845) (lf 10805829787) (lf 10805829787)) (lf 105015911276715) (lf 6376022087) (lf 131407411765419))) (node (node (node (lf 237585) (lf 1153052362330144944) (lf 237585) (lf 237585)) (node (lf 783718705347707014) (lf 16644186232) (lf 783718705347707014) (lf 783718705347707014)) (lf 5033730115) (lf 9298167940976811344028)) (node (node (lf 29138736029715) (lf 141304359002337) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 128657893703776) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 6913024067)) (node (node (lf 10404224882845128286226) (lf 3178801) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163456660) (lf 14027448525) (lf 9076843046387410583718)) (node (node (lf 10805829789) (lf 15033475168) (lf 10805829789) (lf 10805829789)) (lf 68723570810909) (lf 15101272217) (lf 13429788191944845393964))) (node (node (node (lf 253969) (lf 17114800375) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 139648178307096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161633475) (lf 69825364451359)) (node (node (lf 117110136283283) (lf 17249018081) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 138555109113976) (lf 16040452263) (lf 16040452263)) (lf 981897982156300482) (lf 59930430972003)) (node (node (lf 1286173) (lf 3342663) (lf 1286173) (lf 1286173)) (lf 8120639529) (lf 679955) (lf 16712016103)) (node (node (lf 3615787041520735256611) (lf 1187975) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 16980091037) (lf 122610379350219) (lf 139104127590573)))) (node (node (node (node (lf 1597575) (lf 17114718383) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044227608580) (lf 15704580202) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1144019321196232862) (lf 68725718605853)) (node (node (lf 270353) (lf 141304224653533) (lf 270353) (lf 270353)) (node (lf 129204361715875) (lf 138550545711156) (lf 129204361715875) (lf 129204361715875)) (lf 5302181955) (lf 53332622934048)) (node (node (lf 86871620378758) (lf 3211535) (lf 86871620378758) (lf 86871620378758)) (lf 417827) (lf 14832738501) (lf 130307497435301)) (node (node (lf 8117414157133615939732) (lf 3244399) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399003) (lf 119311307530389) (lf 58830516477995))) (node (node (node (lf 188423) (lf 17248936145) (lf 188423) (lf 188423)) (node (lf 2751782947) (lf 14228267092) (lf 2751782947) (lf 2751782947)) (lf 17248526497) (lf 121510733455517)) (node (node (lf 3025491222364862709779) (lf 141304358756543) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11879686315) (lf 136353669906516) (lf 11879686315) (lf 11879686315)) (lf 14564335813) (lf 9445746397716005191888)) (node (node (lf 119309428007061) (lf 3277089) (lf 119309428007061) (lf 119309428007061)) (lf 252230719546621972) (lf 14027448519) (lf 495452590436827174)) (node (node (lf 10671579287) (lf 10201636888) (lf 10671579287) (lf 10671579287)) (lf 855787295844221098) (lf 6308905030) (lf 1071986469458493610))) (node (node (node (lf 630829) (lf 1153051262549885104) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 17046839422) (lf 1384489) (lf 1384489)) (lf 5570617411) (lf 1826911)) (node (node (lf 29139004497941) (lf 17249067257) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 126459138850916) (lf 7449468971) (lf 7449468971)) (lf 12175256455500821782594) (lf 106993846205060452603936802)) (node (node (lf 102815008792731) (lf 3277117) (lf 102815008792731) (lf 102815008792731)) (lf 3422871575) (lf 15101206735) (lf 66527500755045)) (node (node (lf 10805813401) (lf 15436128358) (lf 10805813401) (lf 10805813401)) (lf 12685107373) (lf 1794139) (lf 15906726061))) (node (node (node (lf 385055) (lf 2039929) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 119858042454056) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042021443) (lf 123710025195727)) (node (node (lf 117110136348821) (lf 3195139) (lf 117110136348821) (lf 117110136348821)) (lf 1369121227842879504) (lf 5167996997) (lf 55531981545509)) (node (node (lf 2214830101) (lf 3293515) (lf 2214830101) (lf 2214830101)) (lf 66524279119897) (lf 14295916739) (lf 1908965)) (node (node (lf 15235063971) (lf 11275395112) (lf 15235063971) (lf 15235063971)) (lf 1564735) (lf 122610245001371) (lf 61030076833871))))) (node (node (node (node (node (lf 286725) (lf 69826438291503) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 14227767303) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705567) (lf 990912328639266970)) (node (node (lf 1433745) (lf 1153058410315186360) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 136350717116456) (lf 58827831861283) (lf 58827831861283)) (lf 14295802051) (lf 140202699612367)) (node (node (lf 7822230220957885309060) (lf 3350935) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1450159) (lf 7315529805) (lf 486445941139456068)) (node (node (lf 6241624093) (lf 3277149) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 1744981) (lf 2040041))) (node (node (node (lf 1089541) (lf 140203773485231) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 17046683655) (lf 125906229436579) (lf 125906229436579)) (lf 12819308721) (lf 68725987057693)) (node (node (lf 1450129) (lf 139104060407996) (lf 1450129) (lf 1450129)) (node (lf 1053944579064430763) (lf 125356808634426) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15503777987) (lf 123710025212113)) (node (node (lf 18143619751945) (lf 3178773) (lf 18143619751945) (lf 18143619751945)) (lf 12148170915) (lf 5436465227) (lf 1062977070777794724)) (node (node (lf 6375612447) (lf 3187075) (lf 6375612447) (lf 6375612447)) (lf 279255615845777434) (lf 121510330671253) (lf 131407546245323))) (node (node (node (lf 1368199) (lf 17248919761) (lf 1368199) (lf 1368199)) (node (lf 6912532515) (lf 15301640209) (lf 6912532515) (lf 6912532515)) (lf 1153025970829459632) (lf 123709890928797)) (node (node (lf 10403111059) (lf 1153061708850118878) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 126458467762266) (lf 15906250925) (lf 15906250925)) (lf 15638143185) (lf 9445746396616225063072)) (node (node (lf 7969822186296669536392) (lf 3227943) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447573) (lf 16040714443) (lf 135805726941383)) (node (node (lf 14966841503) (lf 12482723845) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 15101272277) (lf 59930565189709))) (node (node (node (lf 1286277) (lf 2023651) (lf 1286277) (lf 1286277)) (node (lf 3837174995301750325256) (lf 119856968712216) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 13356277955) (lf 6510338079)) (node (node (lf 83418980732527781374738436) (lf 141304224751841) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 128658296356966) (lf 11879702695) (lf 11879702695)) (lf 120410282221763) (lf 15772475619)) (node (node (lf 102815008776339) (lf 3178821) (lf 102815008776339) (lf 102815008776339)) (lf 34088618868758) (lf 1728595) (lf 15638257893)) (node (node (lf 2617548835) (lf 16912449541) (lf 2617548835) (lf 2617548835)) (lf 139100906021045) (lf 51133398278171) (lf 139104127639725)))) (node (node (node (node (lf 548883) (lf 17114718443) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 15033171975) (lf 55528894275619) (lf 55528894275619)) (lf 12819325103) (lf 53332555817037)) (node (node (lf 1695879) (lf 2072701) (lf 1695879) (lf 1695879)) (node (lf 96218878664867) (lf 116560312827956) (lf 96218878664867) (lf 96218878664867)) (lf 125908377182403) (lf 1144037465621479582)) (node (node (lf 2080579607) (lf 3178765) (lf 2080579607) (lf 2080579607)) (lf 1450153) (lf 14027432139) (lf 486445941139210276)) (node (node (lf 14832345243) (lf 3228003) (lf 14832345243) (lf 14832345243)) (lf 16711622825) (lf 51132995510293) (lf 1925227))) (node (node (node (lf 565253) (lf 16040960233) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 11274616849) (lf 125906229502117) (lf 125906229502117)) (lf 17248542897) (lf 105181121531399715726917660)) (node (node (lf 1812111379) (lf 8523726942) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 138550948364346) (lf 3020251173) (lf 3020251173)) (lf 14027382981) (lf 141302345490649)) (node (node (lf 252219172996677640) (lf 3162395) (lf 252219172996677640) (lf 252219172996677640)) (lf 837768498751226002) (lf 5302214727) (lf 61029808365639)) (node (node (lf 4228112407) (lf 1089543) (lf 4228112407) (lf 4228112407)) (lf 103916399648939) (lf 972894631594852500) (lf 130307900137643))) (node (node (node (lf 9740061023700435124228) (lf 17248886961) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127004935774371) (lf 15704342545) (lf 127004935774371) (lf 127004935774371)) (lf 1153024871049330848) (lf 139103053717661)) (node (node (lf 14161240211) (lf 1148553160883421374) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488486564) (lf 139652607492186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1044953874094915720) (lf 6778806339)) (node (node (lf 50031738724379) (lf 3244331) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571348) (lf 8781650092566125297862) (lf 9076870068535266394310)) (node (node (lf 53328528777241) (lf 14630469637) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860077) (lf 14564368537) (lf 68726792429645))) (node (node (node (lf 1679517) (lf 1859763) (lf 1679517) (lf 1679517)) (node (lf 92919941079177) (lf 128653061865496) (lf 92919941079177) (lf 92919941079177)) (lf 13624729795) (lf 8523604059)) (node (node (lf 117108257235091) (lf 17249050849) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 136355146301546) (lf 12819226795) (lf 12819226795)) (lf 129206509461699) (lf 15772442787)) (node (node (lf 837756402579759250) (lf 3162439) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639449) (lf 5704933395) (lf 16712016103)) (node (node (lf 2886000675) (lf 139271) (lf 2886000675) (lf 2886000675)) (lf 12685058205) (lf 414381199000682522) (lf 16980484301)))) (node (node (node (node (lf 1597573) (lf 16040911055) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 15435874311) (lf 55528894341157) (lf 55528894341157)) (lf 17114325151) (lf 68725718605909)) (node (node (lf 927837191354318982) (lf 8389361724) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 126455917625396) (lf 129204227498147) (lf 129204227498147)) (lf 125908377247941) (lf 1843297)) (node (node (lf 253975) (lf 3293453) (lf 253975) (lf 253975)) (lf 3557187619) (lf 14027432133) (lf 130307497681061)) (node (node (lf 12684861589) (lf 3342701) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 414377900465750036) (lf 59930565173323))) (node (node (node (lf 1613957) (lf 17248936169) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 12482723857) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17248526521) (lf 123709890977949)) (node (node (lf 3422740499) (lf 141304358953183) (lf 3422740499) (lf 3422740499)) (node (lf 4094009381) (lf 125358553464916) (lf 4094009381) (lf 4094009381)) (lf 15638077639) (lf 141302345474265)) (node (node (lf 119309428007063) (lf 3178785) (lf 119309428007063) (lf 119309428007063)) (lf 29140480991253) (lf 7449731143) (lf 495453140528414758)) (node (node (lf 10805829783) (lf 1089553) (lf 10805829783) (lf 10805829783)) (lf 105015911276699) (lf 6376022039) (lf 129207851638955))) (node (node (node (lf 368657) (lf 1071986469257216176) (lf 368657) (lf 368657)) (node (lf 1035920284480454790) (lf 16912449553) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 5570601027) (lf 9298167940976811278492)) (node (node (lf 46730922074131) (lf 17249067261) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 136354475212896) (lf 7449485359) (lf 7449485359)) (lf 58829979623499) (lf 6913024035)) (node (node (lf 10404368998033204142098) (lf 3211569) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228325415) (lf 14027448525) (lf 9076870068535266164902)) (node (node (lf 10805829785) (lf 15301640197) (lf 10805829785) (lf 10805829785)) (lf 11658617006051033448476) (lf 136904298930329) (lf 15906726117))) (node (node (node (lf 385041) (lf 16712130791) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 98967321215016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8338874188302428700867) (lf 8523604047)) (node (node (lf 99516339658901) (lf 2105569) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 139654620758136) (lf 16040583343) (lf 16040583343)) (lf 1053955576194228418) (lf 57731139264549)) (node (node (lf 1946378261) (lf 3162443) (lf 1946378261) (lf 1946378261)) (lf 8120639513) (lf 6107586627) (lf 136904835915945)) (node (node (lf 11208532131) (lf 10200743943) (lf 11208532131) (lf 11208532131)) (lf 139100905971885) (lf 122610379350171) (lf 9298226494919463764140)))) (node (node (node (node (lf 1335443) (lf 140203773485287) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 16643981319) (lf 95119098552483) (lf 95119098552483)) (lf 12819341497) (lf 53332555767885)) (node (node (lf 401425) (lf 139104127525053) (lf 401425) (lf 401425)) (node (lf 129205167055019) (lf 139650057355316) (lf 129205167055019) (lf 129205167055019)) (lf 6912794691) (lf 436900847076114464)) (node (node (lf 86871553228934) (lf 3244303) (lf 86871553228934) (lf 86871553228934)) (lf 417811) (lf 15906480325) (lf 1062977070778040516)) (node (node (lf 1302559) (lf 3285391) (lf 1302559) (lf 1302559)) (lf 33539064487963) (lf 117112149942421) (lf 495455339820105802))) (node (node (node (lf 319495) (lf 16040730801) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 14630469649) (lf 56627600613411) (lf 56627600613411)) (lf 12416589985) (lf 139103053766861)) (node (node (lf 10134659219) (lf 140204310388959) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 138552693194836) (lf 11611234469) (lf 11611234469)) (lf 15638077637) (lf 8302034753247350751392)) (node (node (lf 119309428072601) (lf 3178789) (lf 119309428072601) (lf 119309428072601)) (lf 270245118056103956) (lf 14966989007) (lf 128108608643271)) (node (node (lf 12819095707) (lf 11274616837) (lf 12819095707) (lf 12819095707)) (lf 855787295844221082) (lf 6308904982) (lf 1062978719843958954))) (node (node (node (lf 9887797121271134814212) (lf 811091) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 92369177608216) (lf 22542605918217) (lf 22542605918217)) (lf 6644359235) (lf 6510338139)) (node (node (lf 46731190542357) (lf 17249067233) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 128658162139236) (lf 4228243495) (lf 4228243495)) (lf 12175328513094859710530) (lf 15504023779)) (node (node (lf 120407194837147) (lf 3309885) (lf 120407194837147) (lf 120407194837147)) (lf 4228177943) (lf 15101206733) (lf 57731273498665)) (node (node (lf 15100813469) (lf 15704342533) (lf 15100813469) (lf 15100813469)) (lf 12685107357) (lf 52233044189267) (lf 139104127639781))) (node (node (node (lf 647199) (lf 136905775325369) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 123156577386536) (lf 1400875) (lf 1400875)) (lf 55531042086981) (lf 140202833862875)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702701) (lf 6241755211) (lf 59930430971973)) (node (node (lf 4093911069) (lf 3342667) (lf 4093911069) (lf 4093911069)) (lf 66524279021593) (lf 14295916691) (lf 15638241449)) (node (node (lf 11476983971) (lf 12080021511) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 120410684874907) (lf 61030076833839))))) (node (node (node (node (node (lf 155655) (lf 13503516619794991923246) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 14228185172) (lf 1351717) (lf 1351717)) (lf 8523341871) (lf 999919527894007962)) (node (node (lf 1695889) (lf 1153058410315055288) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 138549740404776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15369543875) (lf 140202699612319)) (node (node (lf 1237015) (lf 3178761) (lf 1237015) (lf 1237015)) (lf 11879686313) (lf 6241755205) (lf 486445941139456036)) (node (node (lf 10805813403) (lf 3342685) (lf 10805813403) (lf 10805813403)) (lf 136901614280873) (lf 51132995625029) (lf 16712016041))) (node (node (node (lf 73733) (lf 140203773452495) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 17046757502) (lf 99517413531813) (lf 99517413531813)) (lf 12819308705) (lf 68725718556749)) (node (node (lf 1712273) (lf 1153060608667254972) (lf 1712273) (lf 1712273)) (node (lf 1053944578930204834) (lf 126456320278586) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15503843527) (lf 141302345490653)) (node (node (lf 252219172996694036) (lf 3195157) (lf 252219172996694036) (lf 252219172996694036)) (lf 12148170899) (lf 5436465223) (lf 1892455)) (node (node (lf 2080595991) (lf 3219847) (lf 2080595991) (lf 2080595991)) (lf 105016045559987) (lf 990910679573217476) (lf 131407546245291))) (node (node (node (lf 1630343) (lf 17248919729) (lf 1630343) (lf 1630343)) (node (lf 6912598055) (lf 15302008932) (lf 6912598055) (lf 6912598055)) (lf 1153025970829459616) (lf 139103322218701)) (node (node (lf 12013723795) (lf 1153061708850118846) (lf 12013723795) (lf 12013723795)) (node (lf 12684992677) (lf 128657491050586) (lf 12684992677) (lf 12684992677)) (lf 1044953874766020804) (lf 1859683)) (node (node (lf 7969822190145161576584) (lf 3309863) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973625493) (lf 14966972615) (lf 135805726941351)) (node (node (lf 8191210140627843104918) (lf 12483338298) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 136904298930389) (lf 59930565189677))) (node (node (node (lf 1417349) (lf 2023635) (lf 1417349) (lf 1417349)) (node (lf 3837174995301750308872) (lf 123155503644696) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 13624713411) (lf 69825498701903)) (node (node (lf 83418980840616371454885892) (lf 17249050873) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819243183) (lf 136354877866086) (lf 12819243183) (lf 12819243183)) (lf 129206375243971) (lf 15504007363)) (node (node (lf 120407194820755) (lf 3195205) (lf 120407194820755) (lf 120407194820755)) (lf 34088216215574) (lf 696403) (lf 136904835916005)) (node (node (lf 2885984291) (lf 16912523388) (lf 2885984291) (lf 2885984291)) (lf 139100906021037) (lf 423388948615282762) (lf 16980484325)))) (node (node (node (node (lf 9518817198302440767492) (lf 16040943823) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 15033491552) (lf 29140078370853) (lf 29140078370853)) (lf 12819325087) (lf 68725987057755)) (node (node (lf 1433759) (lf 68726792364093) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 119858847760436) (lf 102816082665643) (lf 102816082665643)) (lf 14295867589) (lf 9371954918371161129118)) (node (node (lf 2080579607) (lf 3195149) (lf 2080579607) (lf 2080579607)) (lf 1466419) (lf 13758980293) (lf 128108474425541)) (node (node (lf 10805813397) (lf 3178857) (lf 10805813397) (lf 10805813397)) (lf 16711622809) (lf 50583239802948) (lf 61030211084387))) (node (node (node (lf 1122437) (lf 17248936173) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 11275477032) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17248542881) (lf 123709890978005)) (node (node (lf 3422724115) (lf 8523726910) (lf 3422724115) (lf 3422724115)) (node (lf 4094009387) (lf 139650460008506) (lf 4094009387) (lf 4094009387)) (lf 14564253893) (lf 123710025179297)) (node (node (lf 119307280507029) (lf 3195163) (lf 119307280507029) (lf 119307280507029)) (lf 1482805) (lf 6375989323) (lf 61029808365607)) (node (node (lf 6375596055) (lf 1106053) (lf 6375596055) (lf 6375596055)) (lf 103916399648923) (lf 990909030104334484) (lf 131407411962059))) (node (node (node (lf 11342651529) (lf 15638077617) (lf 11342651529) (lf 11342651529)) (node (lf 127005338443943) (lf 15704662122) (lf 127005338443943) (lf 127005338443943)) (lf 1597507) (lf 9298167940976811344076)) (node (node (lf 7748434236364146507923) (lf 141304359002361) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (lf 1044953874766020744) (lf 6778806307)) (node (node (lf 50031738740763) (lf 3260715) (lf 50031738740763) (lf 50031738740763)) (lf 828761849185206420) (lf 1712209) (lf 9076870068535266394278)) (node (node (lf 10625473221738958618640) (lf 14630821978) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860061) (lf 136903762026649) (lf 68726792429613))) (node (node (node (lf 1679533) (lf 1728691) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 136349643374616) (lf 128105521160359) (lf 128105521160359)) (lf 14161600707) (lf 6376087583)) (node (node (lf 99516339626131) (lf 17249018081) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 138554169589866) (lf 16040452267) (lf 16040452267)) (lf 129207314800843) (lf 8634112179769926238370)) (node (node (lf 981871590655615122) (lf 3211591) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639541) (lf 745555) (lf 1908967)) (node (node (lf 3422871587) (lf 1187847) (lf 3422871587) (lf 3422871587)) (lf 16980091061) (lf 423388398255423514) (lf 16980484269)))) (node (node (node (node (lf 1204359) (lf 16040911023) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 15436144742) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866543) (lf 51133398294557)) (node (node (lf 1187857) (lf 68726725247036) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 128654940913716) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172895966150788) (lf 53332622934096)) (node (node (lf 87421443301523) (lf 3326221) (lf 87421443301523) (lf 87421443301523)) (lf 3557187603) (lf 14832771277) (lf 125909316706469)) (node (node (lf 14832345237) (lf 3162479) (lf 14832345237) (lf 14832345237)) (lf 34638710399027) (lf 50583239688212) (lf 59930565173291))) (node (node (node (lf 1105927) (lf 16040927441) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 12483436602) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12685025441) (lf 121510733455565)) (node (node (lf 3422773267) (lf 141304358953151) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 126458065109076) (lf 7315234853) (lf 7315234853)) (lf 14027382921) (lf 123709890961569)) (node (node (lf 101715631349909) (lf 3211553) (lf 101715631349909) (lf 101715631349909)) (lf 270246767524986916) (lf 7449862223) (lf 468430992672604198)) (node (node (lf 12819112095) (lf 1187973) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 5570617367) (lf 1071986469458690250))) (node (node (node (lf 630801) (lf 1153052362329948336) (lf 630801) (lf 630801)) (node (lf 1035923583082487942) (lf 16912621692) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 6644342851) (lf 9298154428528259072156)) (node (node (lf 46731190509587) (lf 17249067257) (lf 46731190509587) (lf 46731190509587)) (node (lf 3154468903) (lf 138553498501216) (lf 3154468903) (lf 3154468903)) (lf 58829979639883) (lf 7181459523)) (node (node (lf 10404369013426501156891) (lf 3309873) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228276263) (lf 15101206735) (lf 9076870067985174806694)) (node (node (lf 123705863954585) (lf 15301910628) (lf 123705863954585) (lf 123705863954585)) (lf 11658900734477227884572) (lf 16711884953) (lf 16980484331))) (node (node (node (lf 647185) (lf 17114783975) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 102265856147496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 8523603999)) (node (node (lf 117108525703317) (lf 3162371) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 139654889193596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1053962173398221003) (lf 59930162520133)) (node (node (lf 4093878299) (lf 3195211) (lf 4093878299) (lf 4093878299)) (lf 31339638497305) (lf 6107586579) (lf 15638257833)) (node (node (lf 11476967587) (lf 10201653272) (lf 11476967587) (lf 11476967587)) (lf 139100905971869) (lf 121510733373595) (lf 1957999)))) (node (node (node (node (lf 1597587) (lf 131407411994831) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 16644104312) (lf 99517145063587) (lf 99517145063587)) (lf 12819341489) (lf 68725987057749)) (node (node (lf 663569) (lf 140754468831452) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 116560715481146) (lf 129205167022243) (lf 129205167022243)) (lf 6912860231) (lf 53332622835744)) (node (node (lf 1253401) (lf 3260687) (lf 1253401) (lf 1253401)) (lf 3959840803) (lf 15906611405) (lf 1062977070778040484)) (node (node (lf 2214846491) (lf 3309935) (lf 2214846491) (lf 2214846491)) (lf 279256166205636650) (lf 121510599237829) (lf 495455339820105770))) (node (node (node (lf 581639) (lf 17248919785) (lf 581639) (lf 581639)) (node (lf 3154452519) (lf 14630920282) (lf 3154452519) (lf 3154452519)) (lf 17248493745) (lf 139103053766813)) (node (node (lf 10403094675) (lf 140204310388927) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 139652204838996) (lf 12684992683) (lf 12684992683)) (lf 14027366537) (lf 9445746397716005191840)) (node (node (lf 6789122479188201341064) (lf 3227941) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270246767524872212) (lf 16040730831) (lf 135805726957799)) (node (node (lf 14966579355) (lf 11275378728) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 5503500310) (lf 1071985919098699946))) (node (node (node (lf 1286289) (lf 811059) (lf 1286289) (lf 1286289)) (node (lf 2066251531580122365960) (lf 98966247473176) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 5570650179) (lf 69825498701915)) (node (node (lf 46732801155093) (lf 2105599) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 136354743648356) (lf 7449468967) (lf 7449468967)) (lf 12175328519692063703115) (lf 15772459235)) (node (node (lf 102814874558611) (lf 3162431) (lf 102814874558611) (lf 102814874558611)) (lf 34088618967078) (lf 1712333) (lf 66527500754985)) (node (node (lf 15100813465) (lf 15704563818) (lf 15100813465) (lf 15100813465)) (lf 16980091067) (lf 52233044189259) (lf 130307900350669))) (node (node (node (lf 647215) (lf 141303956054201) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 125355600674856) (lf 58827831877675) (lf 58827831877675)) (lf 11953868503918561476612) (lf 123710025195679)) (node (node (lf 7822122132367603810436) (lf 3227907) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879702701) (lf 7315497035) (lf 59930430971941)) (node (node (lf 6241394717) (lf 3178833) (lf 6241394717) (lf 6241394717)) (lf 12416622761) (lf 14698569923) (lf 16712016101)) (node (node (lf 12013854883) (lf 12080701492) (lf 12013854883) (lf 12013854883)) (lf 4228341791) (lf 999920078253867210) (lf 69826438324303))))) (node (node (node (node (node (lf 286727) (lf 13503584176538449985582) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 14630469639) (lf 29139809902627) (lf 29139809902627)) (lf 8523341855) (lf 1810525)) (node (node (lf 1302663) (lf 1121531562716496056) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 139649252048936) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747289283) (lf 1144037465621479630)) (node (node (lf 1677910035) (lf 3211529) (lf 1677910035) (lf 1677910035)) (lf 11879686313) (lf 7315497029) (lf 468429893160960036)) (node (node (lf 10537361557) (lf 3318163) (lf 10537361557) (lf 10537361557)) (lf 136901614280857) (lf 51132995624981) (lf 1908905))) (node (node (node (lf 172037) (lf 140203773452463) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 10200743953) (lf 125905692598437) (lf 125905692598437)) (lf 17248542905) (lf 68725718556701)) (node (node (lf 1204243) (lf 2089087) (lf 1204243) (lf 1204243)) (node (lf 1053944579064422562) (lf 128655343566906) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486173379) (lf 123710025212065)) (node (node (lf 252215324504653832) (lf 3227925) (lf 252215324504653832) (lf 252215324504653832)) (lf 12550824099) (lf 6376005711) (lf 57731273482279)) (node (node (lf 4228112411) (lf 57349) (lf 4228112411) (lf 4228112411)) (lf 105016045559979) (lf 8117540287063797563540) (lf 130307900334283))) (node (node (node (lf 1122313) (lf 15906513073) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 15435874321) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1153025970829394080) (lf 139103322218653)) (node (node (lf 14161207443) (lf 1153061708849987774) (lf 14161207443) (lf 14161207443)) (node (lf 15906218149) (lf 136354072559706) (lf 15906218149) (lf 15906218149)) (lf 972891882010476680) (lf 6913040483)) (node (node (lf 7969822190145161560200) (lf 3162411) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996881045) (lf 16040714439) (lf 131407143297191)) (node (node (lf 1318945) (lf 14227767301) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 123709622493337) (lf 68726792478797))) (node (node (node (lf 1679493) (lf 2023603) (lf 1679493) (lf 1679493)) (node (lf 97318121824421) (lf 125354526933016) (lf 97318121824421) (lf 97318121824421)) (lf 14161584323) (lf 69825498701855)) (node (node (lf 86321931657363) (lf 17249050849) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 138553901154406) (lf 16040468655) (lf 16040468655)) (lf 129207314784459) (lf 15504007331)) (node (node (lf 120409073901723) (lf 3227973) (lf 120409073901723) (lf 120409073901723)) (lf 1515577) (lf 6107603027) (lf 15638257893)) (node (node (lf 3422855203) (lf 17046683653) (lf 3422855203) (lf 3422855203)) (lf 139100906021021) (lf 423388948615282714) (lf 15906676941)))) (node (node (node (node (lf 1204357) (lf 16040943791) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 15301640199) (lf 55528357437477) (lf 55528357437477)) (lf 17114325179) (lf 53332555816989)) (node (node (lf 1695903) (lf 8389492828) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 123157382692916) (lf 129204361732267) (lf 129204361732267)) (lf 15369609413) (lf 1144037465621381278)) (node (node (lf 204823) (lf 3244301) (lf 204823) (lf 204823)) (lf 434227) (lf 14832738507) (lf 128108474425509)) (node (node (lf 12684894365) (lf 3178861) (lf 12684894365) (lf 12684894365)) (lf 136901614182553) (lf 50583239802900) (lf 61030211084363))) (node (node (node (lf 1220741) (lf 16040960209) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 12080021521) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12685090993) (lf 123709890977997)) (node (node (lf 5570207763) (lf 8523595838) (lf 5570207763) (lf 5570207763)) (node (lf 7315234859) (lf 119860995244116) (lf 7315234859) (lf 7315234859)) (lf 15637995717) (lf 123710025113761)) (node (node (lf 101715631349911) (lf 3244315) (lf 101715631349911) (lf 101715631349911)) (lf 33538661834789) (lf 7449731147) (lf 61029808136231)) (node (node (lf 6375858207) (lf 139269) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 990910679573102740) (lf 131407411962027))) (node (node (node (lf 6198790635083801870468) (lf 1153052362330144976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427555) (lf 16643981329) (lf 127005338427555) (lf 127005338427555)) (lf 4765294659) (lf 8265136760400524181660)) (node (node (lf 1220629) (lf 17249067261) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 126458870415456) (lf 3288719399) (lf 3288719399)) (lf 1044953874766004360) (lf 7181492323)) (node (node (lf 50031738707987) (lf 3309867) (lf 50031738707987) (lf 50031738707987)) (lf 846776247694688404) (lf 1513254010252525584) (lf 8781695141208057757862)) (node (node (lf 10625756950164884652048) (lf 15033171973) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723570810925) (lf 16711950553) (lf 13429720636300764741676))) (node (node (node (lf 918828892453732484) (lf 135255098540210) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 138548666662936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15235342531) (lf 69825364451407)) (node (node (lf 117108525670547) (lf 2105593) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 139653681234026) (lf 12819226791) (lf 12819226791)) (lf 129207314768067) (lf 1876069)) (node (node (lf 981886983818403986) (lf 3227975) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825541145) (lf 680003) (lf 15638257833)) (node (node (lf 6644129827) (lf 1105937) (lf 6644129827) (lf 6644129827)) (lf 16980091053) (lf 122610379350227) (lf 139104127590605)))) (node (node (node (node (lf 1335431) (lf 17114718415) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 15704342535) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866527) (lf 68725718605901)) (node (node (lf 139273) (lf 68726725247036) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 136351522422836) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 436900847076114464)) (node (node (lf 83573018345606) (lf 3162383) (lf 83573018345606) (lf 83573018345606)) (lf 483379) (lf 15906513101) (lf 128108474179749)) (node (node (lf 14832607389) (lf 3211631) (lf 14832607389) (lf 14832607389)) (lf 34638710399019) (lf 121510599237843) (lf 61030076801099))) (node (node (node (lf 73735) (lf 16040927409) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 14227767313) (lf 1368103) (lf 1368103)) (lf 17248526513) (lf 139103053766869)) (node (node (lf 5570256915) (lf 141304358887647) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 128657088397396) (lf 7315365933) (lf 7315365933)) (lf 15638143175) (lf 123709890896033)) (node (node (lf 119307817394325) (lf 3244321) (lf 119307817394325) (lf 119307817394325)) (lf 270246767524986900) (lf 14027448523) (lf 495453140528185382)) (node (node (lf 14966595743) (lf 10200743941) (lf 14966595743) (lf 14966595743)) (lf 7010609527555859234970) (lf 6375923735) (lf 1071986469458690218))) (node (node (node (lf 630813) (lf 1153052362061512880) (lf 630813) (lf 630813)) (node (lf 1035923583015338118) (lf 17046683665) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5033746499) (lf 9298167940976408625308)) (node (node (lf 46732801122323) (lf 141304358969569) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243499) (lf 139653010145376) (lf 4228243499) (lf 4228243499)) (lf 58829979607107) (lf 7181459491)) (node (node (lf 87421711769747) (lf 3178813) (lf 87421711769747) (lf 87421711769747)) (lf 4228276247) (lf 1712335) (lf 1908841)) (node (node (lf 15100813471) (lf 15435874309) (lf 15100813471) (lf 15100813471)) (lf 12685107381) (lf 1117015867454554264) (lf 15906726093))) (node (node (node (lf 253959) (lf 139654621749478) (lf 253959) (lf 253959)) (node (lf 8560118009301034123400) (lf 116559507521576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734412128323) (lf 105785658228184424664121374)) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 1679437) (lf 59930162520101)) (node (node (lf 6241361947) (lf 3244363) (lf 6241361947) (lf 6241361947)) (lf 66524279119913) (lf 14698586323) (lf 16712016101)) (node (node (lf 12013838499) (lf 11274616839) (lf 12013838499) (lf 12013838499)) (lf 9298010295745849426076) (lf 122610245066907) (lf 69826438324327)))) (node (node (node (node (lf 1597603) (lf 131407411994799) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 16912449543) (lf 125905424130211) (lf 125905424130211)) (lf 12819341473) (lf 53332555767837)) (node (node (lf 1187977) (lf 140754468831420) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 119859250413626) (lf 837765199746654370) (lf 837765199746654370)) (lf 12027736546106338197510) (lf 53332488618016)) (node (node (lf 18143619768341) (lf 3293455) (lf 18143619768341) (lf 18143619768341)) (lf 3959840787) (lf 8707854109071898132676) (lf 1044961022799544484)) (node (node (lf 2214846487) (lf 3342703) (lf 2214846487) (lf 2214846487)) (lf 279256166205636634) (lf 121510599237781) (lf 486447590205374506))) (node (node (node (lf 1122439) (lf 15906709713) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 15033171985) (lf 56628003282983) (lf 56628003282983)) (lf 17248493729) (lf 123709890928845)) (node (node (lf 12013707411) (lf 140204310257855) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 123159932829786) (lf 15906218155) (lf 15906218155)) (lf 15638143173) (lf 9445746397716005126304)) (node (node (lf 7969714099905612644488) (lf 3309861) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996995733) (lf 13893198023) (lf 131407143526599)) (node (node (lf 12819095703) (lf 12080021509) (lf 12819095703) (lf 12819095703)) (lf 846779546229620890) (lf 6308806678) (lf 1941613))) (node (node (node (lf 1417361) (lf 679987) (lf 1417361) (lf 1417361)) (node (lf 3837174995301750325284) (lf 102264782405656) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 6644392003) (lf 6510338127)) (node (node (lf 46732801187861) (lf 17249067233) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 138553766936676) (lf 7449600047) (lf 7449600047)) (lf 120410416455883) (lf 15369789635)) (node (node (lf 120407060603027) (lf 3277119) (lf 120407060603027) (lf 120407060603027)) (lf 34088618967062) (lf 15101206733) (lf 66527500738601)) (node (node (lf 8264866511433774596240) (lf 16643981317) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399665325) (lf 52233044189211) (lf 130307900350637))) (node (node (node (lf 9961593105864873607174) (lf 136904835801273) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827026554915) (lf 126455112319016) (lf 58827026554915) (lf 58827026554915)) (lf 11953940561512599404548) (lf 140202833862863)) (node (node (lf 7822230218758660702340) (lf 3260675) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879702697) (lf 5436448837) (lf 57731139018789)) (node (node (lf 4093878293) (lf 3211601) (lf 4093878293) (lf 4093878293)) (lf 12416622745) (lf 14698569875) (lf 136904835899561)) (node (node (lf 12013887651) (lf 12482723847) (lf 12013887651) (lf 12013887651)) (lf 8523341883) (lf 999920078253867162) (lf 69826438324271))))))
set_option maxRecDepth 524288 in
private def p2458062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15a42b58b0c99530c8c1928020994f1b243e1847b0e05327636487030b2a16343e18ca890fb1bfc51682111462081464e887d194d32a62b48c98994f293443f8ca58b9228e264fc76b11c2220a43fc6c90aca32442c880cf069921f643e887f0b9228e42b28c9e994702940518c56994332345244c9f949a1b2437780a30b223244067834f192628d41f18c36993b1bfc5168209041e293436489ed136202542e485cf0baa28e45208a2908f611e42b28c990b1e187c02d890b11ee23d464dc00d0636218264cc9ed1362025406980db1619325e1f18c95946a324e18b886099230c3443046ff8dfe292410280a3013e1dbc139823704f231ec1c4810f145131ee1b38361061e31ea47cc9a511f12c4e589807e991f125c2de4c8d814a028c030805f10222dd4645c7f310a5039649180e49913043c1b04c77861e0d7a37fc205149a1b2437f8c7711ba29643fb80a3013e1ccc11b878704e5321e3d0879d09fa1362642c0a3013e320e3c3827898ef029405186ff18ee1efc640c78710b131fe1f68a3098fb036419b46ff840a028c04f87570eb21bfc13c8a51070a17242ea8a31147228a45d9c0dd176531de1028a4d0d921c0c23a8c7698f70df45184c7993da26c404a810702162ce263bc725014a028c04f8085010627c43c382730992095c00f84a898eb09cc3fa82370e6531ce3df8b6296eb029405188cf16e931c61dc8a3498df1dd43a54c6d9216016a635c0a501461d5c42c4c698cb21afa633c8e9088d316e32c865d18b5319605180a111ba111a631c40f088d31862ea8a2918bf159462ec0dd0b1d316e2fe8a3c962323dc5884c5987f20f0c2234c578f7e216262ac0dd066d314e03f8805123e261c4ce427d84fa0a0c2f385e50296053c26b84d3161925ce4d1897298a311942868494989f15dc2ff4bab91d231345cd87eb17553136450889f0c962f6a5eec55f17b92e6e1f88b9a9897145c289871a98932054127874c988b3114623c6450fde2272622cbb1113a227c3238b9a98872d142784c418a3a01bc32387f2987f146424a4c3d902a215a61bc05f00c202943f988588fe330cc3f787f1186d30ee36d871e987330cc3f687eb186f2c6c0378c3587e22282619c89d113e0fbc58d4c31836606fc2234b1b8c7a2c6a617c5430a6e215a616c8170aae215a615c5d10d8130a61f6834a984f12943a54b59902a2d62612c76d0e992f1e0c8851d178d308e18584429843121438f4c1f8f7e1c6a60ec65b0d31306e24885ae983308dc1ae4c1787fe2f4a60ac9db0f82274a609c2c500dd30461c38884981f202c5a74c0d8baa2222605c9d7172a274a4afc91d1336257a604c2290ef61c72603c7ed07e6227a602c6dd10dd300e014802717dd14a6293852898030df45db4bff86fa2e8a5fec32107ae0d225fdc37d06161102481c07f120624825fcc3c9073d2fde43587b697eb05a43024bf390be16425f8c80111552fbe187833897db19644574beb87c6228a5f4c16907812f9e3f3806e97cb0fb44504be38fa6214a5f0c4910e352f7e3f5885897bb1f9c42c4bdb8fd62f1a5ecc6c70e612f5e363873497ab2ed44e34bd38cc222ba5e8c82511852f3e1778092979b1dac4404bcb8cca1a74294c52911552f261c08884978f1fb40374bc58f06220239cc7f70e712f0e31f8bc1891a1692495c9a312552efe457853511592ef619083ba977701fc0a98919125b26944964bb98b7214cc4554bb7861611225dac02b004e2ece2b28590890f121c2d24bb18fe201ba5d7c38b11052eb640888c49757192444e4b778056009c5bb4ba9881e2c0a5d3c65d115d2e961f1889e97470c2c2254ba189de18125cfc38b173b0c2c13b4b9b87de01ba5ccc7e5113d2e5e1be822904e12e56363802b00521c1a5c9c60d1125250e4d089429723234c44e4b8f86222e36014802706712e2e24884ce97131d944404b878fb6227a5c2c5c911012e0e24e85b90a6a1cc25c0c38116ff23bc4414b7d934225ba5bdc6cf10c12de62b68669093a16e25bbc5670b212dd6408885696e70fb42254b7191da22025b7c8d316db0fb444f494d933625325b5c31107920cd25b4c6d116cf15bc4304b658a3201ba5b1c6c70e092d8643888d70ba622125afc56710c12d162878b4496bb1c7c38e851b0fd201ba5a8c54716a12d6e14e87bc96b3204c0494b5790121ef25aac5910e0e033c102834e96a71b243e0879a96a30bcc0494b4f90e223544614b4d8dce00825a5c511057e01ba5a4c29707812d1e2dd810f14c92d16288889c968721b41d685fe9683163424b847508e52cfe40b88cf11852cf6089811116712cee53280dd151d2ce6121824515ff2bfc0064b37819e163a59ac2050e412cce062886e9663033c19c4b2f8776070c2ff4b2d82d217fa595c40d07752ca6087835e964f09041ae4b258a3a1ed2591c3bb10ce2312590c6850d06024a58fc8750dc621ba58ec8630f692c2e006821316152c6e31d806e96330f9c5834b17864e0ca40104b158f6e1ef4164851100dd2c4e48c88fb80b623ec4864b1191ea0032587c6e909de1eea586c00d1617016c47a89a312152c264818980960f1f8c3f0806e960b13b434185fc96070c841eb83ba96030ffc4564aff80fe23e44d2891895fb246403f4afb88d211943da4af981ee16aa57bc02f017a061c0b5808100dd) (q (ReplayFast.packedGroup 6 0x1a8434485f3147233cc2b28659014602844f889b511a62d3468686df0dc2008408185d7192a04e409980cc820728e42b2808113e201744da8d11071a0e0408c81030199344646980a301423256224840f192934366868d110f062942688ca390d42234c679856510f2175c6778a450d8a028404f890b1a1e344409e837f1462344e18788609a2302044f8811a9a1f006c00e86ec969b21bc51c8565163e1b6c5a68a451216033408285ba9997332c39a4d0d814a027c685846f08d21322685c0a5013e02144f88061136a12a424a84c8991b23343ab875b110628b4677838f070a323451480dd14612d364f889b50dca2d32350c6a119e533f642b885910221f945248759148933ce51c8cfd0aca19643038cf31a1332945144d079136111a679c0a1013e33cc09f4d058786224a681cc5f146134061c08a3099fb28e432c8cfc99ff1d5c2674cfd820a33ee2b285ba99e317bc030805d0c9e1a8451c86590c0e33c467cca2919ef15946524cf5861e0cda678ca390142027c04089f119e233ce0678cce99e304fc063811a99df0294051880b0faa2152650ca4d0f0603943648ca10e0933b63fa885299d3181c35f4cdf8aca1632651c1f910dd32363c18c8d149a33a465188cd14aa1f0466f4ca3991a039452686c919461c12675c7f50e6132363ab8ce910e2039437788d5191a220c52483670eb628b41c28bef146133a62e48a3914b2173c5208661014a028c667861d14aa238442b8ce78fea22aa672c497099133461ab85ba994b043c2dd4ca18f82329452a490b994228a42ea890a994b2384651490b994228a46528a51149a03946508a290b9628e42b280cf19a2295409c86ef014a028c04f89f100be26d448587570ebe1d646648a2d149209dc0f9823301d2008425184c919c711d42c8490b9472159436489ed1362025466785910e0a329c303861f08f21efc3e2805b12162e4447b8a5912d6198445585b90ffa1fdc24f4cd18f8233442e58a3899a332ec652c5d11481328607286ef014a028c030805f19a232943f98ca114a2337c3ab88ef10b133861c2888299bf29343648cdd81ca1c1266ac1c90d39328652a806100be1bbc3f98a4d0d92328452c87050d9226c405280a3012a1d5c42987f516a61e744558709195e223c22884f9055a1774296818300b613644b9890a9943293436486ef0e0a1d5c3ac8ca0994b3354467811d194a2934364808300be01744da88a10b3e28e408180fd00360c9405e82a1077e28d466dc31719b315944304cd591d2329466c8cdb19aa228266bc0a5013e335a66ac06100ba335266dc11d194a23a466c80850102018402e89b51142167c07e801d018202f4279868f0c09336666c8a3d0c62228266cc0a50142021404085d919b2167c34886be99b3176406780a5014202140408a390ace1a4435f86070b1d335e3ab84c899ab167c3274cd1994a047452687bf0f82295466888e111ce228c2cf85d699a713cc3024cd1994a1efc52687c1113e2952666c8cf113d32965268ccd0f8229541f68ca4999f15942c74ca5994a29441e180cf01ca333a666cca514a20f0c06780e5199a333e51883790679333652686c9068e0d0c3828cc98146027c3ab875f04f228b2652cca5023a23843c18cc8999709045164cc98dde029404f808513e2018402e89b50b92040c07e8343003a220c24a887309521322663c7f70e6132960678a550b9e29046608ca4998b2964661c661115533062b2861d0b1d32ce1878c8899630c5c1af4c9d8fea2d56120873290ff0fe41ff844710fb0f7451a46ff8fee1cca072ca4d0d921bfc5168211146221f4528875f10fe2d5407283c306860fb41eb8a55146a1f046498703112e158c6594c658c0e16b2072c6ff145a2d541088a3101ca0dfc51440e58dfe28b45aa836710fe160c1088a310412081452686c913da26c464e834f061a32442b78571021e0d840068c6504b623d409488f702f2039264ec6ff145a2d5443f80cf021e319264bc56f162131961b3812704b6170c520836106c6217c1fc85bb0cc2319452c4b5590fe21f452886ff145a08445188205192e28a41bd8b5506920d4418680cf021e0d8412d81269937043c0934b5587861bfc516821114620fb45aa4c978142027c04089f101ee0d3409e832502352d566588a4c90ff21f452886ff145a1d7c1088a310412083c1028a4d0d9228e42b28ca7192221fc5aa8cc106912d5652686ff145a083c1048211146221f4528875f1472329c43f86c90aca324410289ed13620254042806100ba26d464d8a55192e28a464e860719860d3c5aa80fd08f2007405380c1017a003427988f511ee242c02d86150c0628f264ecca7193a163c23c8c989987293410286ff145a083c1048211146221f4528875f0d9228e42b28c91194e21fc660cc9b07da295265fc7bf197b239c44e4c9b948228e465385650d9227b44d8809500ba26d43e0870308f217445148c990b1e189c02d890b11ee23d400680a701fa0d3c1e18cae90ff1b2451c85651922081434985d710fe16342c78701019e0d341a78c970786225452a487f8d92159464889ed1362025430e861f14aa016c48588f711ea325c43f84791935325e09c8c97069d32ee30e888e9973239c4524cb78f7e32d647488a49967181c23a85ac99632954657c7c1112132b612087349957) (ReplayFast.packedGroup 6 0x181c2c6887f08ea175c4b7c76d099d24de6b38a5890ff29243348637147215943188a410c0e163423c858f126e198443f8a58926f04744f680950b7216ec34a86990a4a067c0bc849f12de268449b81cc90ff040c6b346978cd218dc099860714a22cf4392887f148a1b1c52887590d2e234c67780e50e0a1efc66683c307da0f745188a351abb0c4419a469791a61a5a59eca4514721b1c3ac856513da02544d8858d08ea11e46bc8b830e6a2cf42de46a1919a21c446141338cd2357431b8a39026629246a388e1148a1a844388cef1ada323465046a19aba238409987830d4135b66ae88710f0635b26aecd5d0b9236026c1c87111aa22026c0c1331aba35fe3c18d2a9afb29346bdc7c1111d35e6052809f092e131a6aec103014a028402e80611aba195a654c9b513e232a26bbc8090e952f8e05280a310122f8a6bac8dd1185355e2e48d569abb173c6ae4d739036230a099c76b026621cc47788809adb2384440413391de04cc52a86071ada223a099c8730cd2181c31b878311c204cc4414d7191de2f326b7c6c70eb634426b6c0a501461efc42a885910121d8c52687c1148935ae0bd86989ad31b3c3fb8b549a0303c41a5487f94b223a443f8d0096e7028c050836706da28c44748b729a03292452c8d01115935563d983c09a97020402e80c902d5341e3fa87b69a0726d44f88ca910dd19a608180a50142017403086691a06193c6a586549a0735543208a410206340c6b38a59147a196c6834d67919e358e4088d449a57029404f89f1010a133426784830951340e5248d03148a1b1c6aa8641148228f43038d671ac634ac52c4d638cb6358a6b3c8e91aa93596195886e9a5715b432d8d2a9ac722ac680c0a501461fd43fb88550faa2932350c0a50146020c0428d010d4221625e6c8731799358652487f7149921fe05180a110fd35563348103014a028402e80611aa9357e05280a30f7e1f0442988091499357647686c09ab71fd44564d59864230126abc77d1715340e08180a50cd2028402e80611a0635563298d3b91e61b02681c8e91a0634ea5c5c0a5013e2e2a69dc0a5014634ea6a9c4970b71340e3fa8669147a040c05280a11a06202c52c8d4b1a8229026a8c77917c1352e47386c09a8f1f9405280a311c21ddc42c4d418cba22aa681c7e5014a028c68187631a19340e3f280a50146020c0428829119e353a359c6db04521da438f46699a8219a452885d31452018402e85c50caa28e435986071a06028c050838116e52e661f18b9899bb006c00f85808cd328f46a086b30206017403086071a8e19ac334866d14b2352c66e86549a9f1de442c4d298d921c1266ecd29118621d45248cfd19b935365b4835f167a0d7266ec0a5014633bc42a8a4d0f7e1f943678cdd148934a62e88d289237246c03f4d298fea28e42b689ed014a027c04a89b1145233f44088d291492333c2c68b5f0e621ccc0698475089e125c0f6800d099223f43c389a1145a246c11f807e9a97170c6a04d498ec61c6a34bc36d0d2e28c26a3cd41147a15b4684c5d11a11350651e805d00c2193c2e58d409a8b21d44614d438fca333267ec0a501461d5c67e4d419452290469fc56d0cb63292683c0a50146028445588af0fea0fe44748d069a7b01fc48e899b12720732683cd0710a934ee3f288549a730ffc4574d378f0a220a69ac01d02d2334a698c56d1949349e1e48892996322ec3da41039a4e23743038d270206295405280a3014234c46588449089623041e18855112b1efc44a4cb1814602841b3837f1452043c44983c3088e0fe42078cb1146934c652a80a5014628c469888c1081e215451a87bf1a670f2444b4d3194aa028c0508d05088d34be12083609a5b293440588549a57179c4308149061e0c5c5188ba9146934a6408880b14921b3c52641038206021404086370c821a22693c103010a0204347862d0d2134963638cac9a471efc4474cff814a027c67f4d218be60eea68fc30f066934761fc88c499d7125c6754d19819e346268dc0f1069d346623a85aa9a2f343c4374d1584222d8a688c2110e0d343647488589a03029405188571132214a679c0a501462384678c76b10ad32563df87029683037419c48f78d8e2d52350c7d510511a5e05180a106ce2dca081c0850102040c350868e8207018402e81030cae19ec32a410399e228e42b286590c0e021404089f1136a1a84520868919e617c42f9810310c6219c43885d70d2e2d042dd8ccf020a033c47b80cd03c2008247bc32d023a15944f689b10b7616e42c68ccf0152113c00688f511ee248c07081790d311a5e08e85650cb2181c4f889b5168216ec6678105019e033401081e10d2d040e04080850d421a242f88a39148233cc67886590c0e27c44da810310d632542eb8d011a1a0c945a080209a1b047443586590c0e27c44da8b41162e34325a0c565168216e2686c5650cb2181c052809f0106017c51a829f0d2e16e42c6849708ea13243ab8d0d149a1eec3ed8a450f7a1fd440d8a490d8e090c3994d0d8dae324a680c6a119e6175c08e8a391482196430381e106461a5e518856513da26c404a85bb0b72163466780a90226113c06f800d11ea23dc499897d039a1a5c27f85250a9d32563038133119a31863c18882969b1f9438e413394723184680410399e221bc3628081010a))) (q (q (ReplayFast.packedGroup 6 0x245c6fd824d1c4e0ee443588671c09245e13b804d1bc221ac433874c887f0c2c2ab843e8ec3096451b89c714060df45458e1900fe246448b89a5134624344c68e1d0f821d8221fc441087e21ac1dd8de103620134049824d04ed10fe21f824d0e9e12d413b443f9c0a024c4338e3281ff23a455d88f315620c2c3fa88f50eae281451c89c91baa2ad471c87bf1c5e38ec1c4837d087e223c303860d155e05841dd8199065203fa71dc6e3088207640c28de1077a219c14d8e049c731b8c4298bf70aba155c14a829b00de024c702815910ce0eea6eac8dd157a23bc55c830b11ea1d5c3ac8dd5156538163a6874b1bf612942518e049c6f123c3914e358fba1ed4286871a9c6706c41dd4e31837a0eea5e3c89f178e2282717c7d70fb201ba716c295077138ae0c088929b13362403f4e2989c21ed2713c2bf054138960e3869e9c470ad419a4e218c46387e1e888929c3b224444783d1079e188402d4e1b85be0b741ae4e19880e385e33388ae9c2b03641e883369c27060419b4e1190be0d82702c093162e38141dd491380b6261c4894e0f8cd638362b685b89c0b058c0104df38c1a2aba6f5c8510a2e215a6f3c871110524860db844891eb096451b89c7140624841b3838906fa2984545830f1b7223d455e810f06be10142038ddf115624841c48a6106fa2a2c1878db904b20d9c47a8abd021e0d8411b8787061628e43fa895f1b922ad462b8e0510d62c826efc6610ce601fc48e89171336268c49c89050096049c09480d9039d315e51c89c918ad37661ad88ac9b9f076c2234dcb8d8e2aca4afc7f5146e271c3fb8ab706161e1c6e4885115621efc3e987d515662aec3638dcf10c123d61878393146e271c50188a71bb2043c1b0835f05b623d443a8ab51bd2372c24e849b1bbe06844af4ddf8252049402580d1120e23e647c800c9643379c22348f5821e281451b89c7140628e446288c70cb232942df856f0ae215b45578b21104e2ad46f4849d001a2ce447a81a1134604a4482804a9bb31fd446288c910ea196455a810f06c21cbc2df4dd58fea281451c89c90fee2adc36e87d30f6e0a54429829b0aba155c037809302b2377c1dd4db992420d9c1c5837d15160c3c1c48a611b72043c1b0835f1baa08dc43188dd157a21dc3ba8e009b7324841b3837d15160c3c1c48a610f0e043c1b0835f1b72375646e8abd11e637aa6dcc237021e1fd446e8abd115216fc24b872f1b712fde5fb83b89b9f2244447870307a20f3c31084531907016c23e890f12cf26844b34921861637546ed8a8b190629841b58781124228e44e4844308920f0c1ed83d9038e01bc2478dd91be62ae46e7888910c6219c2e7871b0e3e374c0ef87dd043e0f0404682a09bdf0f0c6ebc0cf066d37564908c8314c2043c6eb8ab906e60c2c6ea4965934a25926eac44308920f0c1eb81c7151637cc18783351baa0d826ebcc831bde219c4908a051472272443987891112173c185844308920f5c1ed83d91ba6077c1e0808d1bfe375c1384c838616320a705c3dd113d320e4908e091572013422183c307ae2a2c1878c829c131e246064def861637bc530810f1242110c22483c307ae071c545830f06d634dc55c833506c237cc6eac2051ba937be185804d1242110c1e183d715160c3c6f78ab919070db419a8205190537be3c48dee9c031fd44548e009c0f02f40c381009c0b2ac46f58e038cc21fd4700c5bf092e1d3a6ffc1f5046537f6026813c92430c2c4904dfb83fa07ec1dc4df990d61b743708df785420ee26fac60d111d37661878279040a0cd26dcc753156924863c3892107860f5c21c8a8b061e23bc55c8db9066a3764102823704f20d840268b09821e2982490ca37140611040e388dd157a23a44798abb1562330c3308bcb1b562f4c16f869d0d3201fc31089211612153a6f9c047009a29840878373025137c658b84a30e9537be2ea88869bdb0aec1dc4deb99862ac26f4c2430da61cca4afc07f12be102262bc3c307ba0f6c1ec8abb00de157462b88909bcf374c1dd4de58fee22aa6f1c29d077137861dd8dd30881377e58b8ddd890a1c6a6ecc3c3086e37626edc22917f9376619a820504e1375e0fd82569bab08dc1374dc18ac2076c6e04dd3836206140ef4dd1838e1a726e5cdcb0e61373e3bf88829b9b15b45574dcb90b616f26e4c8f31b8f158442b4dc594722724224844111d20f0c1ed83d91576224403787bf0aba214a6e1c7d70f6937065f388589b7f05741dd4dbd891e1c6a6ddc3c10772062458a4db986ce0db45458d1787ae11025f3c7e917cd032e0658d1692d7268c4b54db78e0a1c2c365847c9b6b0c5c1ff839e9b6717f41648189168a01ba6d8c65b151936be36d8dad894a1d426b5c6231ad6224a6d5c4071b5319d44574da785da0a826d2c64b0c9201ba6d1c6450c8e01ba6d0c7590e69367e1a68349032603f26cec0330e3d33863c28ce09b37087c38e4bcf80862f3a6ccc819082a23126cbc3011032215a6cac6e71b27010c17782509b2300bc01985aa9b1f1ddc3914d8d943a024a238c5ff0c0211c42794d8b8d8e1b245714d899346245a6c3c46509e53616017819317b5360601780330b5935b64088d74967b292434b8a55148a181c44789958eda357a43fc9a313291a5e5228697026619a43188a490c6e28e42b280a5013e) (ReplayFast.packedGroup 6 0x22c043868e9cbb20cc41e87b49cb715e4374886e9cb312342634e578906131a72ac1c10235394e372874a9ca30c8c43781f90691393e1a58351064608ba726c00f00220caa725cacd0c1a2b02724c10f14c5390e00f81ff09e21ef2500ca011c86223a723c5ab032a1692722c3250af621ba512c1030c6a2892721c89107922a3c3068a8c9c830ae43db4e3d92f218344f74a2180360c945104e3580d605aa719c031005e0d42704c04500861d526edc6c70482323643087350b6b16d41b04a0983ea2822622c21116d528962f88639141a01ba510c0f1143b0d341a582c5045d2806500888e94331dc44434a1589de11ca508c5c90efa221a506c7b5057e1ef2504c2bb0459281657d86dd092613c43da4a019542183454f49fd841e2d8a4fcc871191927d64758c4493e31d645ca4021939200824f2c9e513f127be4e889f4939b27844f849b593d227ba4d4c9dd135126964e089a4934726e44d149a193b226824cdc9d51335262e4de898a930f27144c34979939a25e2049c9b5012525d64da897492c326cc4b0403f805a00fa01ac9ab00692576011895c935b00c46ed404f805a013a024c0970091012e04b804a809300dc024404b806e012a049c9ad0125006600c8092802f005c0494015802a024a010ca05004127e6510802093eb283401049f1943a00824f7ca25004126a650c8020934b27f401049a393ea00824d0ca150041266e5088020931727e40104987940200824bcca09004125d64f8802092c327bc010408981120082043c0870041011602280208087010c010403f807e008201ac035004125764d480208117022c01040418082008202dc96100b500364b0800c80ff261c03f4949930e25e2488c99b122124064cd890091ff266c47f46d993421b6247ec9a111f924f64d0893c924f26844934909934224224a3c9a512e924964d28948923f2694492491d9346257248ac9a3128d1b664c586d880ff247c03f4911923a01fa02dc91500b5243e487805a9203244402d400d9202003247fc8ff001923f647e800c96b71bac5ad4b3980762ce25e3c0a1178d032e06480ca9a6b15fc69a4c3991d230e26d0c6c71b41381e36e8e349aff17246bf4c37814630da39cc6cf0e7137fe1c78e08975b21d45d64daf8ece36ba5d7c77f175d34563ad8d1499fb233c67e4c498dce3122601c36d18050be604d82f896af1b8c5ab41cd813207320e7c099039d038e01380e2842b00a410a42198052086210bc029042d091e01d8246893f00f424f447f805611fa23ec02b08f9012601280488a9f02742a7404b804a012a070c02701c1376e15d8dfe9ba723947054d8787022ff2677c37d1bb52f8e3b18be298a3233c6774c3f806630fa254c045095103ee01780fa81fb00bc07e4101805e0402027c03f009d077e05081de96a301145a841198082046208bc041022d0956021825484a3010c128411b8082046a11ac0310469094e021825284af010c12b449580661252119c031046508be018822e846300c4118422d806208b25acc0a11ba5257e0178e06922f14346c3490d8066314247ac21d044a0a8207fc91701fe109c185840f157a281451c840b081a024c1fc890d16b21dbc47a490d81fe103c55e895f1572245c1be8a8b084e0fe44864e0591d2381248bc30b01fe103c55e8a051472102c206809307f238cc55a8b590ede245c47ac8570ab223d2719c0ff081e2af448b8e331c7938fe02681449c7b37045584e3b89da17f271cc4ed0f75257e07f840f157a0fe41c588ef0f0a22245e985cf15612436456830f06162ad4486895e9c67281451c80ff0816103404985590616103c55e83f91c6622b451c89c90fea1fdc42a8e2f156d38ce1ed81db089538763ea889e9c0b0f745e3844a9be313b43da4de183b2112a6e0c3f917a536e62a4853b10ad315e428853d10b1245e07f840f157a0fe447988f597a62ac23d2c36b165103fe18580ff1b7223d43ab8c5681ff1e946f0837d15160e245308367122e03fc4088dc1157937866dc8c229bbf09ac2644dc184b228dc4e38a03021e22ac33a8ddf164310144564b17809a051a3d2c8f5147227246dc87a507860f741ed83d9157601bc3ab830b0aba21643f387d7156632bc55b47a59b722ad448b88f50eae281451c89c91bc22ae43ac830b1566111c6e0844307122c8443584430712111c6e98b21077a0c9c1768b170f4a389a6f0c38b18452c5e38d871d162e123c113806e922f0c2c48b83d9147227241ed806f1b7223d43ab8dea9b7f0e2c48cc8731a6d245e1858db901fe23d43ab8a0514722724221838b07122ae46df8917123136fe2238757156a1d644288ab30fa62adc3678de0962f1c6c38e8485043e2c5c6df80209bc328e44e487bf17ce06146eac3bd04f61e7207fc30b01fd1d860c2844481ff03fc3fa88f50eae28e44e4876107b60f646f5806e9b8b21d4462498d90e223123b0c9c9140a23d43ab87f501fe110c1c58ab907121d8455e890d122e28e448ccdc91641245e43588671be124363fa8757156a1fdc3ac8851156e1f4c5594761888e1d5c51c8b231b92374a07fc8f50eae0c2c07f843308721fd46e2443f9c421ff403f8919134a243470e87c90f8e016a07fc8f3156223a455d88dd157a0c2c3fa88f50eae281451c89c901fe2adc3fb87ff0ffa2ad43b0843f10a6)) (q (ReplayFast.packedGroup 6 0x1e5e47e87971d95148e34383931272148a776c70515fa1f0c47d4eeb880610045894ee78ada2182771c6c910c124e675689391a722b2a49cc93912ed3b866528a709dbb1d5c38249399272305c54d4edb829e2c3249cc9391db60c442b688610d9222bc7624edb97a62bd2768c5cd1dc124e6188856d1db62182488c927121d182e0d58ebf007a100445585331222362449489390c16179c34c814b1da1182e188860f0c1631b41e2833b1aba02a41ba80e29db73b6c1ff8af49db71b241ff8ec49daf14cc6294ed1873207341ba8d5c9d9702c42f64ec593d229643258aee9d8726744024ebf813a026434e4b778faa22724bbcd3915ad192e76c864b0c922c1c5cd889e8a47148c1fc8b7712ee2a8454e89c313fe2a8c5448a9f0c12159c32d8edc9d7b179c76d85e49d6f159c689497792ee3aec7628ec31d7a3adc55f85651d7d3ade2b3865b1d6d3b16566865b15813b0e75e83110aca3b1432d8ee3159128f651e8019002a005c4bc49779d8625dc55989d3141e2b345488ac11a8b0c4476b497792ee2abc545856d062221843638ee71a8a2ad24bbc5651d6e3b2c54685b912ee16ea765c5651d963afe4e58a07147629e4563821106ee3afa75bca8f062221843638eb71a8a2b3a761ced115662b7c5668a9115821824188856510c2179476185b89dd311fc00689689d8718242c684f90b1e035c22f8a0f13a614ac77486d30d9e3b0a774cd6715b13b5622d85250b1e163406b84ff1da93b467688aaf15162aec2b683110d422184773c6c70d922ad440d8ab69da315947688a8d15920c44771c6a110c21b1c3648ac310362b12768c5651da23b2c54c86a119261b1c3648a9310362a52768c5651d8a2a3a75bc6c70d923ada5bbced11dc525de5bb86090b1e17942c686950d3205e4054845709f2027401e89771d9229cc772c31110c13b8e75688af15593b467568ed1115e2af2768cead1da13b861c688849da33b444578aca9da33b444578ae09da33b444578a9a9da322bc7658ad69d8b2b5453d82111da1148e2918ec51dbf21c44634ec59d5a3b145508a9d138627fc5518a89153e18242b38edd8b1a333c2f385e508f2037c06b8eda9d633ac40a84edb8b7216ec76481a510c2054418988fd125d3b167568ec5151629cc5478a91137e27ec5178a8d0c12159c2c685e70bca11ec23c814b029e16e44bbc52b1d92218418e88fd1d8e25dc487875b09b61f144fe4ec98d8e1b347634ec586223ab47628ab315762abc2b689c7139228e443086c70d961b343648ab71db2181c2f385e5029e3b2276cc89d11420fc45834ec586223ab476289d3141e2b345608ed78c1215b4430858d199e179422a80d709f216e42958ed588fe258c4b58b110da6127a762c3111d8a159c76b8a7b145626ec4fb860910c2163436386f914fe3afc4398ed49daf08442b38ead1d962b54768ca3f139e282c18888610d8e1b2c3668acf10e63b4476ac3671da71dc44414ed186220ce46ae80df01ae0f0c1e288fd1142243c3038eb29d9f0734766c90112713b2e3048567062221845bb8ccf0bca1b1c36586cd01ae3b262dc8ec7807a14ac24f800d12e13b1655f8a7906d215941088a3b140e272c75fc31110c20ce46ae86cb0d9a037c06b83c5162231b475cc61b1d6711ec2c645238a463acc55c8add158e2aa454b85670622231c43a8ec115c93ace29188c90fea3ae47598a7515461d7c463887511ee2a92759ceb315662abc545856d0622231c43a88610d8e2ad2759ceb314e62a443af88c710ea3abc54983171bb53ace1888eb30ace3afc56688c710ea3b045674ebf8ace0c443048ebf13a6283c463887515b2218436986cf0da2333c2c685e516f21a5406b84ff1d87136c47e89769d7f0c4475f88c710ea29fc760c6c710c13afe188837704222ed42c6847b08f2218466783350d9a16e434a80df01ae0f1401e809d16193ae62918ebb1d722a8432d8a9e9d733ae475ecdb1151d3ae61888eb89d772ac432d8aae9d732324759856710c23ae432d8acc9d731b1c364865b1d6f2b3c40d8ad09d672b042b288c710c221d43638ac28a473acc7568eb715422a744ff8a3315122a7c30485671a82333c2f385e50b7622bc34a80df01ae148a75bceb31d6b3ab469c4eb39d5a2bcc5708ad713ce288c52b8a87155a2af45658a9b042215b4304837706221634430847b08f2163c19a85e70d9a02ac0b983c51619148e0d281510a460b7c758c92d15f93abe1b8836d14e53ab675686610cd62afa756cad70cb62b2a755c31706b93aa614787b89d4f2b4c3068ac69d4b14ec2a284cc9d470a746dd4ea18b763a7e0878a6a9d3b12e425f88529d3703e474cc3eb06953a5e08785be9d2b0dcc1b88a5a9d272b5c3068aca8d1b0214040868c9d232b843af8a869d1f06dc0ef4e8d97ce01bc24987209d170bb417882029d13093c3aa4e87853a38bc3db4e859c5e1ed2741c0910a823a063de8a0d053d39fe3b6874a9cfb019c03186531b0139ee0e081189cf3151425446ff8d9e1bfa73bcad10c1a2b12738ce711ceb2bbc3e08ae09ce706f40b54e7195de39945704e6f810a02043474e6d92162912735cd8b1cd31f043814e679352266c732c6c90e0536760188d9c9a4b2b845438d2515d1398e046868e9cc300c4017834c8d171bac191886e8d0f1a2c04786869cbf) (ReplayFast.packedGroup 6 0x3e326a9c5651aa53ed61ba8c549f4f15dc7564fa18ade16e27cac85b0e0d3e262b285b89f07175450c4f519ea223bc0d24ef986ea31f477c88fa9ef339cc3014f659faa17f27a8cfcb1ea22a0c1b48f649edb1f4c38d4f6595a63d947ba8ab89ecb2b4c5418f891b522b1a7a8cfcb1ea2282c4e78a3f14f60ddc7c185d91ef22ac47b2840308023db27c1cfa71f693de62c183770bb23e827a8ceaf1f963de44fb89bb14560ffc4578bbf0cce38841e48d27112218847a84f799f963dd47bc83ff1b523e545574f799f9634e432e8f891f06272c51d8f789f13160c1ff8f889fbb1c8450487ba969b1d8c36d8b4c9faf183c7eb4fdb95d61b2456e4fd991d206927ebc14b0bcd3f560de86029fa71a7428086989fa3061c05e80fa9f9f0ffc7e6c2411d553f261888fc89f97069460b88e915a92eee1888337073e0e7406b81a917753f261e38e129f8f081c19c4c7d86220f1c63e4fc587962244157839c9f87100c2008afc9d9b1a6434a81cd0a063b327e0c7cd13f9182e18b860a834b06947dfcfbb15353ef645784010806224c44786951e920f2c2818b129f77305c5474f039462005400c80171349116e7a48d890a5224cc2818f02834b116c0d28fb91d26349a6f9c61d1be53ee60d2845b182e0ffc7dacfb5157d3ede75688ae9f6b0f241888d270bbf0e7c2ef88ae9f671b6c5f04fa7879235741038311066e3be47968abf147e273c50583931402349c28486191226253c4c88fa71efe3c1c3e74fa58c26349a7c1ca3b140e272c7c14da98c1a349a0d2cfa5150e0da46d440b1834a02c40a94da99b523e9422d8abd150e3ea62bb8fa89f63090439b4faf835606840944fad835e197c57e4fab8d8e1d6c3834fa99a4e181c1e48abd1e5a2b841888f869f4f02ac05783a110c20b5c7c64fa59b52176422d8c1714f60ffc1b48a3f139e0c441e48d271122142477c8fa302ee0e7a7d1c6291202260a7d0c3c9147e273c1888d271122384c2848629130a3be402d4f9f86d6296a7cec01713153d461888d5d073a22b415a8f509f37005c4e64f898bb2349c3038f891ef2300c4ef4f998a9e1a727cbc91101c53e5651b89c70bb22ae41bb8f7986220f246938e21073e22bc31086671ef13e4e05485710b7514a647d852915f93e4618488589f1f1fdc57245298cca3d2429486211d9e1a727c6c795050d326e013802519353e2e24887229f130c441e48a371e5a15dc5218f87866e033c7c2c4910b593e0e69386211c42100420183110792357477c8f79040e23ec48983a115fa253c3328287087e22aa7c0c4910b493dfe6ae8ef91efb081c5864f7b891616927bcc3111df20cdc48080ab1262054a6d4c45b1b523dd456b4f7783421a626d4c45b07fe3dd46d48f77115a0c441e482d907393dde53d8a0b139e28fc1b48bbf1b12349c31286271df231b27b2ca7b06220f2456983771e5a2b34448839d115a1efc3c8827b0fea3d943db8ad09eeb18746934f7381be0cea5dcc67317713dc629985b89edf19cc5f84f6d86ee0c441e48d2711223c646ae8f39066e142410380d70b0e31b448788fd10c224ac48a86d502a60a1c1d04f498cca3d227b5cd891ed62bf278dc6c9152903566c48afd1e363d7c2c7858d08f611e463680d511f13dae636847711f13da64a38afc9ecf1b3436588f89e4f198467d445b88b63c9c7ac8ad49ecb1b6c36e8acf1ec71fdc5684f618ef221427acca4113a230e2793cf591e4d3d7e2b4856b11f13d7636e871c9eb707ec14f4f599eb2116a7a1c0df01ae31b44878b11121208ec024826098673d0c5838c329eb3305c7ab4f458baa3d127abca5913d230e27aac097013609927a9ca5113c230e2169c2d305ba097a7a8c2d916253d3e22a88609e9b163c2ca8f1108f631b27a5c56b01ae163a23bc56908ee16327a4c5290d293d1e1e18d5c9e8b1df44404f438c7a30d2606c38d18193d062ea8bcc9e7f1f944ea4f3d8eee220a79dc6eb05261eda79cc311078e3cde06f83369e5326f47944f35836e111a799c019002a010a77dc71f0e3607cc77d4f2f8db61f4c7974f318db63cbe3b1871c9e1b08443638d1510063c32776c6c90ffe3bb2796c2111ab93cae108870a9e5328b461c4f27982e2bd25ddc2d9177536ce450889d1b6617fa792cb07113d3c8e2a089169e43197469c4f1f92fa153a78ec4010ffe22b278dc61f0c3623ea78cc3771df30c4477c4f1786723c5642d85890e0d3c4e103820d19553c462b4856b16213c3e2ba88fc9e1b1c1c57e850711f51f463e8805b13253c2e5238a131625346610887071a320ce2784c7f716013c1e36a8f058ae62182781c1cd0d3d3c0611f823b15fd3bfe0e384469dfb1c7c38d8efb858e08b277cc3c5041a0cd26a2c96b12c5148e26d897318d9116e291845b0dde3ab475a8ad713ce288c55e8acb1a8a2a6a77bc54d0d293bd662f8a7084fb09f41ce4ef387fe3aaa778c0dd1d8b18242c7445b8a463ab422d8ec51d9734e457a4ec59d6a2b2c3bb856d1d8a3b2c5748eef8d9e324a765c87317091e5e3bb871c8db30e34444460b87fe0d7a22dc5830a461bbc756860b15922b5454c8af1150a2bd42b6831108b62182305ceb514b227a45d5445b86ee2e3c4578401080622ac42d85b90b763afc01e845b0e5614cc305891b040e1e5c36c45239d5a148c49ccd3915c1)))) (q (q (ReplayFast.packedGroup 6 0x181c84589e9213a06944f2888f1126349c3df82b707860f444c3872113aa1f043e5836d135223ec84983f90762341c45650938c0e26cc4d580130022003c221844505ee0c2c35a898b13a208447a48e1904be08f457e41a58022004c007908f03aa008484589e9006600bc43685ad0c0e424c32089d1115e1a641fc81c70892111418583dd034a2712845d08f1c9a003c009801110ce0c3446288c71022206440b880b1342024c4ee86cf1f731a146cecee712f10756847886703aa27a46ce8e4d118a231c40c8817106224840494e4d881e39326cecd9d10d600cc018872113aa00440078013211e269444289cd06da0c3419a8211137a1e1c84d4d9d83aa27a4008800f0026423c4d288670786227c4f283c9130e103c6cc88c5118e111440b81b7012534a61088d2883ab004c008800f110a273484789a506da07543c38011001e004c84789a5061a21ac0198031131636741e183350422275439087bf0fca22444f24d9d8022003c009908f134a42740ea898b1b3a110c1fc830d06ba09043b689d89b3b0c3443589ab0066008c01882f710821c844ea82110672099406e80d71e2a21847b3890700910756008800f0026423c4d2909d061a21ac017802d1b3a275484d898b04220cd419c83c301ba26e485282f70606097c7dc81dd088a04f40ea811a9f7308dc0098011001e262c4538583134a219c436886b00ca018c03389d11f72261c12089d921161d343fa88090a8e20c46a082a1012613cc44f89792142195c2fe50a580260044007909b1316229c84789a510ce0c34435844308960fe40ee81d31f72261c205809304a20d741208dad13b1426e0168031213542760098011001e22144e6886b005a00c43ab8d9d13aa1d7c84e50a38ebe084438250a1838606f41de509f8cfe2cfa0eac02f005a07540df813ca1330fe41af41b3828606cc08d509390da00cc01780130022003c2d686370c8225e432e89d0a11f423c4f49093002600440078e3307860c844e283ed2132279284ec9bd21370c2c13c509980260044007886d112636d430381491b0217fc4e4861312f1424e19089c50cb234e2847c867211e231c4618819102e104c049508fa11e38cc433802f005a003c72a9093212e26e409e841f118a420640c9080a12f004c008800f110a27341869095821e0dcc1af50938cb2004c008800f005e00b434281b712f204f42b69091994a268a847c321138a004c008800f10ce0fe41ff89e9118a231c4088819102e202c4d0809313ba1a143678979211b15b46494bc991e22f22845c86710d642263a58751102a0942843c6cb0d9a2c42837d06f113d22164338885210b23b483e507f8b9e220283ec5cf178931861fc8b28910b22140078011002641fc4f2886711c23182442c88510da41f44e4860700260044007838d134642141c0832aa10b004c008800f0642317c4d250838baa04fa840c817012541fe442806300ce222c436865720fb17246c8507b9e96084c10580df20f311ec83ac479161922164778867110a27041c08c60910b27444368d811392003c008801320ea22144f2507798be268a442c61d18be26e4433838d0baa221283ac8e520e741bc45050718a82180a837c011001e0fb41ee832aa0db084c69447dd8fbe1f74037506b84821b441b0811111f941a607b834aa0cf01ac03487f2a0cb1e0c2674aff8936127457f43f387e60fd40374b65913e22741f983f516c9304e44f889d0e3a065c6094ef18ace3bc2831c30f10e62ba41b3838d071629c45439061821e34ba82fc7d3109d417606e8590a0b71584266505988c612a282bc65f1d2d41560c583bea0a70eec15e83c0a0a32ef41df82eb1c4d413e114871ca09b1c14825c85d0669412627c847ca08f290400b801513dd148e43085e70bd6117c3c9866f09fa148a585c20b161535de3718d76a08b0f3c3e68890a0871b341898860a08300f447d9038a07f0f2419b503d86fe2ff281dc6e50dce26a281cc531035e2bf281bc35f05b60d8281ac0d1062a0cda819c781009a132a740c86b1d0140c600b8019008140be0ee8146a05b19bc5f84f2d86ee3cb2815c8090e9940a601780330b5d409e23a85a4a04b124c6a450238abe1b0a810c309088d407e2b385e6a03b0c2442a501b85f2097a80cc8e71141405e0f282ab050d405624f85bca02707a410b5011873a1e44456500f83ba1af2806c56514ed402e8018afca01315dc31685a8971321cc5c450018c8e228276cced90c8e40025d8c0370076283c10882608fdf1fbc5d850079eaa08445214ff59fea2b144ee87f09feb3fd436e87db006200cc39050039ece21827ffd0031ffd40160178033139219042d750038142029408186c2a0033b6479283ef1b453ffe05080a50d813ff601e80390b793fee4828048859f099413082cf05f13fe602d89809fef17b42f2814f029618445864f7386220f1c7b94ff5970e0fc44fa4ff383ae111a7f8c5c30c5a15dc7c04fef8e62216c2dc4a1990e628627f6c623079a224a7dfcfa91f7d3fae15a88909fd30f2c4484fe78f9222427f2c6d304761cca7eacfd10b593ece3b38fb29f5306947a88fd5150e3ea44778af29f53349c56b83771eea2af47d48e929fc724244874fe18ef21c727efc5670b193f6636a88fc9fab3d447ec8af49f970b441314f8d8aee18dc2d441ef83de) (q (ReplayFast.packedGroup 6 0x4242861c1a5005e004c008800f006221d4730834d069e26841be837f07ae262c4d189c52183090408790bb862e0d82766c90112b20f4a6c8c1a5005e00c41a68433069d05be0098011001e420485c81b7139a02340168031218205bc3ab88111342095c3ae89bd061609ca45dcc3b13b105be0088013001e06dc4e6836d061e104c0cd87f5136626ac031802300ce36444e490bb11ba05bc303864f18ba3d2c34289b9118e074c43a89a11bd222ec86181c4917737a40e9819b136626ac017802d00260044011800f0372059c09e89c50712262c12087371d561e8e1fd8afe82df0044009800f13a2104c04781a500c63b344f2889d11420f0c1ee833701ba26e40e987a3217a25e40b7865b0b76218408286c5038a22ec43750bd8d0a17f23d1c01300ce1e8c2794ecd93a2066c0098011001e18747ba8c5d130e3b3434281670bfd3b360088013001e27444bc865b1d9942ee2098013001e21942c08685217536460098011001e06dc4e8819b0fea00bc0168d910aee25e432d8ca50b7626e408281d3027e431485e4d91861e1fd40d28d91218a276443a886f218f1b1443050c59bd243142e589b8a18b0044009800f139a27441b6830f136626ac011810f194a40dc1b085bd0cbe090457f8d8901a224140258126a183420485c80130022003c0db89cd08261fd446f8681118e218c43288751342430486280210b863642862c36d1bd2075c187819b136626ac00980110046003c86285d11346045c08780dd038a40dc2de814901722bfa862c36d061e26cc4d5802f005a008c35e860718ba3d2c4dc813f2187041481b8aff0b79430601980310eae1d6438f89d4a17f1a044634ecd801e004c00889d11366008c71e8d6b1126223c15b8ecc836f104c0098011001e21c446c88c70cb207040db9083212142f640889d8a10700bc0169082a07f037481f50ad834a00bc01890aca1731fd4840819b217242a420990bb91ba231a85cc85b0ac626cc019802f00260044011800f0062218c4388875139a26842b885650ada15bc01089790b5a18dc30389e5111e1efc39089d50eb21cc4399849d167142a60098011001e1a1485450b7834a00bc01890b387da0d3a730c1a506ce0db473050af834a0d9c1b48e619cc22702856c381069942a62b68978a0df0f5c1dc4e178806385a7a6c02f005a07742e8813e8a0313fc2808cde9e7f060c0bf8cce9c67101c57e49dd90ce103c46f867b118d22165bd89dc8deb0f2444841a58026004400781a50dea23a44f246f5834a1bd447989d08deb3d3437a89e9061a26cc4d580231126223c79f83c3056e27543e58f4920de199c44289c507923fb44e088fb1dd62bf471988ad06ce386a442c6f513d23d344478893056e3cfc4ea87cb20de199c7a480130022003c44289cd061a26cc4d58023064226941b68e2111f6425e57e908f880a386c456506f9e9222ac45789b31356008c45482df1ad6423c34c4fb985361eda7a6c86d1c9b004c008800f0c0e18746c080208deb23740d245898ada15940eac979004218dc2d641a5834a004c008800f10ce0c340ea89e90b12204440c88171016268404989dd0d9e104c7dc88c68b13219c0098011001e23141fc8e4d06fe425c4d141d5834a0d9c0098011001e0c34436886b136626ac0198023006207546c089c920de2794857872113aa16244de837d071226944d1904501ba385419c90ad041618947a6458993aa004c008800f110a27341b3830d0ebe42cc3c5858910c242d437a90a911211bd631386250d9a1b2c1b3830d136626ac011888d0f9a1bdc37a8c6d066a164458889c101a60dfc4dc50b5a142223a2c4c0130022003c44289cd0ebe0c344d989ab004642dc44788930f9a1f2c85a87010b120ce44e08321138a0f341ff8f4d04723aaa85ac85b136626ac01185950e0e05fc85a50b790b626cc4d580230c4a189c2c287030e0e1f3485ac209195542ce4ea80130022003c4ee87c10d92223c73390b18b0a2182857c0130022003c186886b136626ac0198023006242bc4ea871f0fa61d5c3bd876313ba262c4d086ff0d9e1fdc398823f0476218445688ab1ebe40e2857c0130022003c44289cd13ca0d9c3df8891111e060c312830d00ca019c37787f30f1642b44c5875f215142b61b389b31356004c0088023001e0df41c489a51346411406e8c6d0672082c788886121571be42c850a98306189418689b30046429c4e08321138a0f2c69c83ff160223ec29a8eab1c36265c1208804a14f3cac10890738b160ce2837c1d520e534a63af8d2883ab181c0098011001e0c340ea89c91e7e275483789e5214b223c2b290a190c21bd42c6509d86721c042ca506f83aa272483786071e7e275418687d513ba424e3648cd8a117153c0e5869e9e7f21ac01980130022003c01887210f7e1f9444789e483ab004c008800f061a07544f2863712f241bc79f87d513ba341e3648ee683ab181c0098011001e21ac0198031111e224c3df82b70e4227543e087cb1352341c84581d51155422e303886b136626ac01187f511520b7c3da84d12116274434c8f491ad6423e0d08b12a117181c0098011001e18b44bc856d0bc9341e0098011001e22bc0eac1d50c5a19ac4bc41d58cc227420d2c0130022003c44289cd10da21ac4d98033005e008c018908f134a07540108d910b5a) (ReplayFast.packedGroup 6 0x1d7c1b6830f06720cd40bf83d500b20ac415b826521463cac3658963120a012406e847c8047003c008801313ca08441b6830f136626ac01183390b4e36044dc8e612146216c36686cb162202ac06b80a900422d8481b8c2313a236244bc865d1cfb22ac29785ec9cc3003c008801313ca39563df8e3d91d2227a6c0c36d061e08443af8339066a05fc2d3892b136626ac00980110046003c06e80d1004205446118e3d12f2158c42d85731b02428c3838b110c0e190415b8507047207c44e88f4911f60d7416b8afc805b08443af836d061e0e4c4d98023208a0ce419a83d10a4631b4487892b12ce169c01680dd01a2054471e885b0e0e3936229847c8b4f101c1af81ad115d148e3e58f2b01271414447402d86da0844187875f066a0f4419c8393125600b4049845b81560542049c36d208a008c187833507a226cc44787cb121e249c19c89ab0126274429180e3015240dc22d40938126148e78a90a0812726e44d98033005e004c0088023001e008407185c7015e148c4bc862d0aee169a016c9b906da0844187875f066a0f441e18339208a06944d989ab005e00b400980110046003c44690a3214e3cac36486cd0d96008428289a9162223ec054835f206e0fe42948afd07720eec4e88521053607742e38093037204fa71ec30f1356008c43090430d962c4408380d101713676203810b06bd36461b082371c0135361b6830f005a004c008800f00620c2c3c3909b04e60e2411b8c89134534860bd854f0d3d308e019802f0c6e2eee2bb85ac9393197445785e707f205241dd49c587aa24044ac46a191d2308a0b7c065138a05bc35089c9137227a40098011001e27344f28c1713a200440078013216e26941b683ff062e0d7c0828f4c96c3003c00980110042171c80249c98026004400789cd13d226361ff831721291a860078011002605bc4f2806513d242dc4d2888506d61a82442c9b90f4717542ef46a1938a16061ff85808bbf00bc016800f071a06cc0a345978baa26e20eac38d03a906de0098011001e00842e2900482df2714032816f036e27042cb90ad13c1165e03281b7138227a473083ff062e26cc4d588ad1a722efc1af835d1c3606b403f894f062e0ffc7e281a5005e004c008800f00620d341a7837d0786262c448839d0472404414341b78d2627a40db83c907fe0c5c4d989ab004622446938fc5115a34e45df85df1f9214245dd8fa28b030c5c594427d8f0622220eac02f005a40ba0dbc02f005a0d9c1b5836d137227842e9902e82df27140098011001e274485c806513d227141ff8317034a26cc4d5802f004600c41a6834f06ce0f0c4498fed1f8a0e7470c8bbf06ba188463682d51b1101960d28065005e004c008800f006205bc0db81d513ca16041fc840f0822104c14f809304fa270420dc34d08360d3a13ec00f0026004434189790ada19fc71e8541138a19641e4827d135222543dc427d862e26cc4d5802304f9162629784d988a213622c0c8dd001e004400981d513ca05bc0db8581139a19640d28033005e23144328e550b12274472690c30d2a26941878d91130e165c342868301260b343508565112600841e18d210b591a86008800f002621d44d090c3134a19645b04597801e004400989e513a239344d5802312f239f42b689c910c242d476a85b88b1319640098011001e19ec4bc856d194a3d344dc458190e2236446241d582de234c0ea8e6113c226340db800f1caa075473089e10022004c85b89a506d626e484188d3215e26f46df8367005a00c42088257085209ba0eac16f036e003c72a88d30cb2004c00881d50ac6219446284110826024c3418581212200bc01685891142165c0a18425027d1626017802d083e106c09e41d58022003c00981b70cb216244d1810f006600bc0098011001e329467d81d48b1300440078013216e269418788d3036e19640b78033005e1a841fc88c510c621d44d08e791caa22143d18093059a16245b041d58ada07525b0c30f136626ac01185bb0b72044c0888aff0da621823d1c011001e004c85b89a5061e234c32c89b31356018c017802d0046019c0cd81d30d021a14854813f027a16ec2dc83890222262c2e5864f11420f0c1ee8335138a081c3d1488591a6018c019802d00260044033800f0a761a0c33f89790ada131c2e5864f11420f7474188848d4300440078013216e269418788d3034a1a8443788c50d8a104420980930d063672350c659136626ac01680130022008c007803110ea26841ae835f046e091412082430226044457f89bd0b720e2413790a90ade0bfc0498521167106de0b7802f005a004c008800f006206dc4d2830f11ba23241fc841108262d844f286a11186273443a811b1cc2268412b835d06be090408789bd13720e24137842902792d86008800f002606dc4d290c513a235341b6836b13c22d844dc4d4d91ba2324008800f002606dc4d284110826024c29083f9061e26cc4d580231aea21d46a689a096c30e345b050c990ca230a862c8dd1192103c4e28011001e004c0db90b9934a1a4c6c84f778cc63dda840c1130b7536464e880130022003c7ba8d270042181c71e85771b0106de0d2802f00620d341a78d91083623220b7d081217205bc4e080130022003c0db89cd0826237486188c70cb2069401780130022003c018834d06fe))) (q (q (ReplayFast.packedGroup 6 0x79c57f5141810602040428061147215942dc8d7908ea1254486858d08ce182489fc5fd147944f62d4913b93da02540418081136202142b1857b0aee15e45b285bb12ea28f4086810903c2308c6a0913985be2bfa7bbc66113da02544d88d6b111e330c7b78bd30f9a1f2c4018f77162544de518913581ee16a2899c70710ba0ce2898c4cd20b2133a68bc0a30142345a897c30b10a141de43a90768b6b217c2da512d955a35a4553512b853a1eea891c34d0692064c891512986420d24893c3df07c201ba892c3230dc20d341a4871d0e3e064c28d9123859201ba76bc2df0cc23c9c2b281ab1dae16e2890c661115616e4299849ea23f183432e85e8a23b218c3db511b90ce0eec1e08197057a01ba88cc2b50666016c636886113261bdc0f487cf0daa2c4288bc04f09913c3e28e819700dd15ce2b98f0ea22b06140b65113a226191c6d18bdb1d630f9444f45ed8bda17940d381771d61444e450889d07ce2f6a1facb0707ea2282888c5ad0e320d3a887c5610b861ae2886c76f049a1d32885c8ef221611140e8806ea21723bc1848442a213104c463510791a6209c20888c49b7f23646df510591d2440e1858858a2030c943718867064638241908e8108d61d2c3aa876f04a143fe2b088f30d8543f601580290e1543ee3b9831911f943e602d89930f9d43de37b904aa1eb03c407c816ca0e315dc8388c4ea1e728a400b8019002a268a878c30f1d8143be1ae835f0482043c5344d9f869a03046cf50ed819e426a7d0c44f1f412d960418081010a158c2bb85b90cb628f2007c00f16c90fce00783f2a063003c81847ef801e1fba3eec00f0fb93c960078f248c97003c3254c13801e304a6d9c00f1b6530ce0078c329e67003c7994e8d801e3a32743c00f1d0d3a8e0078ea28113003c0444e5f801e397a742c00f1d0928960078a24810f003c0434041801e0102045c00f0115010e0078042808b003c0224e09801e38225e3c00f178d38160078e049b4b003c6d24be7801e2f9a6d1c00f1b4536ee0078dba9c5f003c7174d9f801e367a626c00f189931060078c4097b7003c5ed4bab801e2eaa3f8c00f0fe127d600789f49737003c5cd4c39801e30e258dc00f16352d2e0078b4a96bb003c5ae406f801e01ba58ac00f16292c1e0078b069633003c58c50eb832e062c1de507ba0f6333a874c861111e388422986210c3a320a873c66b115543962e580faa1c7172c09f50e18a1a13c286fc18902d543763208cbca1b70aec14f50d987da06444504c9187da23a464887ed113d324647483ed19222282869c18d088d324600790d306fa25d461c897911d20fb46d280210ace227c3ea8bdb0fca26a40ca899b045e1b24648834ea1af06440ef50d5831605b2869c97511d20fb4869830b0612227c0078bdb0fca393c0ca88a0a1a7003c47483ed178e112a868c36d1a3d433e37188750ea943361a5834f070a08ba865c32108313b660078ed8a18b0e8c0f58246a187198434a48d191a22272585c47b08f22c2a6f7c6370aee228c6f785ac89bb1b8c404874e88c32e0c24d84dd08c142e62b0876d099142de2de85310b7542a65b189fd215142be11f82d30e65068e08685bb034604922efc5bb0bbe049276cc8eb1db142b610790a984122c32853c20b06260ce284dc10f024942562e78bcca123173c13e50838f0a222240fc6e3103e3ee283bc81b118940be46788c4a05320bc35f50058ada196c2dc4e258a9a38927bec10d0cda33ea7a6c671115d3c561e880d906793b560eb84489a9b15b46a64e618fee22b26c0c54d0991353633585ba98d315644274c238cd622ba5b0c8cf118d27a62b6865b0b7527862b285bc93ab17f44e8c5490f6924460d081a3115d22164658833118d1e8e303888e83db07b40f183348ee70c6c2b588608a4f1a7c293854e8ca706f41e045df838e31a22cbc3f91759075630386b8836f184c449416f92220382033c5670c26163a032c8ed1799018e39785b88067035c05c4031927a085a017c29b082a0f02011c20d1ef9004e36588fc80231dcc443400f80260044007803102de008c4f08d87134a00bc4f283dd11ca22843038033036e075483b403382de003c0088013005e27941ee802313c2239445086070062361c4d2806513d2274403185df0066268a031c9d107ba239445086070022003c00980311b0e26942cb80338cc2004c008800f021e317c0108c2312f215b42dd402f8022003c009802313c21e8c010888b110a17240318033005e019c2d590290aee194a442c033005e171447885ab10ca2f123d1c02313c222144ea87a313a223c401980310efa173c38f886311011e8e008800f002600c40b7802313c2361c4d287a31346276630e8c5e8f47008c3d189e09373187466f4885804627844dc888483ab174c0ea49c1871a175413ec8ef04f926e6008800f002600c40b7802313c2361c4dc89a4937b03740d249b9936626f41c58785213526ce06e836b061e06961088338804705bc0d2802f0062008c4e083d7069d00b6128874c804705bc03289e9002600440078d4d1316008c01689d493570f0c45dc607112502a63fe8d88805b00cc018802d13b21d8c61d402d805a00cc0098011001e00c412086ff13521b743e98720805b00cc01887570eba22ea011c39300260044007802d13ca0f7401189570422) (ReplayFast.packedGroup 6 0x26c438191190e0d41d62b289ed012a26c48538ccf0b22189c3129074a2a702140418081198a3c0c02f8c6b0dd608cc63a86e912ea1a3443485ad017a313c51e86c5229715b4689513b8d8a27b404a89b10e621ccc2b68b790936068c3c38f01145931d65228c6b0dc6292444587410d8a0294051809f08ea1c0c38384bf0f7e08445168c7510a533165228c6b0dd21bac4ba888b0e8221a436280a5014644ec21985ad08ea1c0c25f85c30f7e290442987f510163312219c6e90dd625d489d8cad0d1a21ac43480a50146020c040805f010a28e41be822f069e0f0c0db8a3d0bfa1e9c3d6843310a933ce36280a50146027c38287bf229532b652286e314921ba4375897510d61b1405280a3013e32b4679913b069a081438287070f7e11d48a5c787099233ac429513b8d1a21a40418081010a033c05e80f10bfe28e46b0c067147933ce346886b10d2020c04080851442287451c80cf017a019c89d4cad948a322c52886e314921ba43758975014e1e2c36280830102017c0428f03046633cc3e587cd1ac228b41bb8c4504221c1c8578e2b226e113c65651379362025448789ed226e08ec47e4e2b87a238ac19e513793da02544d8890f18da23f448a8313051207c26b0c0a3013e020c12b826e99e71b8c52486e90dd625d4053868d10d21b144f680a3013e025404180811362021444787050e063454109820b08ea1414516826f046e1cd42278b1118da189c30c8a39147a16b405e85fe98d7222c3a08a450d8a293407287a98f821c123a0ca451916294405280a3013e017c3ab87590ebe292451686e71942214c3a0827704e61c461be82328d1b222c3628081010a1c446798d61148a1a343718ca1149a03943e0870518d61aac347468d991629443888a5919e63584522865910d621a405280a314921d6445588af17e21fd43fb83f9149a1bac37489750f522154355868d1a72452c51a47a987f221ac36289ed012a26c43df87a9111e224438187050786060c159850507723bac51a4d6194b2196445586db0dba3582685cc8b14a20294051809f0eae1d6442984cd0e7e2922679c71114b2322c45bc59b14a11c46445805f00c222dc65087110fe61bac37487a712ea33cc89b8869014a027c040808500c212a434484c70c06453405e85a899e722dc445806100be328452487110fe61ba437589751916294452287590f7e19643628703111e11d46858a391f42170c6798a408e23029404f86df0ef21c4473c84c89943017c03086e30db61fca45bcca1116e21a405280a30ef2454c6859156a2a7328445b876d14921e1c5168779148a1d5c43480a501464554520915322af28e42d285ad1cda202c46e8854a2ab236c696888ea2a71964362809513623f0434a86990aca333c2808b8322a305e47fccff90a9d451e4bf854e9a17020c04080850c3a184c520867b147933ce2828869012a020c04089b1010a18743118a3908fa16b407889691e06411402d4ca188d211d443486c500c23284522914d116e1d5c3c384bf145a16a438187070f8208445268a310dd603c44ba4ca18e1a22de05280a310a622dc42c4c8b814a027c0428c8b148a1b6c36e86df0efa12a426487111941335e309888e994302940518083010a214c42c88d51051322e8a385c919161bbc052809f00c245343c18d0a9917322c8a386e31941322e8a385c90eae1bbc052809f00c2453468587570dde1b8c645873f19ad322e05280a300be01846798c8a9a17342c23784c8a29f1eb42fe514791de451a8a6c4690929452e0b48d550c05316e4348c5aa29305a4301514790c62f12696c0a501461efc3e08d2c9a8f028c0508c6293f3451c5248d47148a27e46505147902233ca8a2c61318b94506224840f07ed2cce6fd8250818f031c599413f8142027c0418081010a159430e858f019e04fc082811b0b7627a406380c30cb244ee2ff8a3ca26f236c7ff4fc786263f1a7bdc5791ef535e667688aa983f11d438d4b8b88ea307c4474af7846e16d23a9c8630ea5166e2cd8a490eda166c57b8b3d1af22914052809f00c21334267849708c612545c585b90b7e217c08291371d2e28a289bc0a1013e020c0408085027e051406780f71e060ce41088389145935e605280a10cb2198435d8a409717028404f808106ce0dcc5148145028e02ec08d4af78b362924052809f0ece2e2c26684cf1472125c23a8565014a02842dc86590cc2290435d86070b19166e052809f15ee166c6bc8a390aca16e424b87790999166e522859b2276181c34b8a411eee29526bcc7250ef234aa57bcaf70e4a029404f80850eae44c257bc6611482020404180850cd628f40508659014a1aec3168a390aca18c452a86070ce619d44f680951362163423a8d790b1e223c449817f0a0e0adc47d8afd10061cdc16d88ac8b3744ec5208661148a44ec52088a7010a0204347875915ee28a48a091370142027c2b18b650b7635e4082859b21c544de36390270e0e44dc392913d842228b43c38d2aa27723cc7ff4af7948a229c040808514821a3c8a0913b227a409c08e87590d8e27b404a8083010226c404287030e0e1efc15a81e7147a2bdc52a8cc31ad61f2c7b788032287016c47d898115fa24447cc4af780be01844518c4f15ee0f8c7e841e78d8e27b404a89b10ada308c6a68d4110c216e416f810d0212)) (q (ReplayFast.packedGroup 6 0x33e61178348993313bc64c4cf58d8e1cca679c577147933c63e086c9195e339638283c3040a0d22662c1f3045d32fe73785fc995b028c04f827903e609da650c27904ee07cc1194c998102017464c801b053a05aa64cc08300be25d40b4829e991719644554b3d82d2313a09fc8f3027e28e42e18ffe827f04fc2e88b3c98ff22bc0d585ba98d70f0c4484bf38c4e224a59ecb3d14b222dc5f9813e98b7028404f805d028e051405d810097e7174c4768ffe967b236c59e4b738bca223c26887bf0f692cf609f85d11ffd2cb605280a3102233c24c4c765110504fe09f8a5511e633e432c80a501421afc30385651452163408785bd089e163c06d80951362224c4478507056e016c64c8969063225be85a847e92bf0fe46ad46779206262433b4937821a19d42dd490b8a6a3dc239dc57f16591bb6111834e8cd303246a5832712e904fe473813e88cf13bc2fe413f9ffe04fc2e18a38827f159405280a1027e1afc32c8d091ffd079e233886e827f18c4334410382061bb45248061027e079c8a680a5013e133c39d84c68207018404286ed14921b8c37284f30206295409f869712be2904485865918b624da4afc6ed14921b8c09f8a4501ca01840f3914d0206295436280a50146027c4af87050eae132439f88e710ad257e0818a55027e1a5c65f490b827e1bb4524806103ce453451c80a5013e15943b68ce50b7121f61bc8c5501ba2fca376c0850e4a11bc09f81e700c24534052809f0dda131a237c46f09511bb63768c8b14a2040c5b98a548ddb04fc0818a550d2e1bb43df88a318fe040c52a813f0d2e1efc45183c319162944868813f148a322c528875903ce28e42b286c513da02544d880e50e020ad4105878b19be164428480dd01be035c514890f18da174447e89731482182423046ed827e29146458a510eb2079c51c86c513da02540418081136202143818b6301ca1bac3748975014e21f43768f0290fb040c52a813f0f4f1a5c4748be48ddb41ec585858b030633d20f3c1e70dda11d46458a51027e29140818a550d2e1b142cd8a5919fa32545c841e7827e1bb423a8c8b14a229140818a550d8a12fc2e18a4103ce039438387090f7e1e9c67e8a588f4f029405186611af1079e6458a51027e1bb42e58a290b86290425f8475148a040c52a869710d21b1405280a30106020404286e314921d6438187070f7e1e9c52c868f0cc2079c51e914f10a51e9e0818c5114a91bb60818a55027e1a5c5228869014a027c04285ad0b4a242c37186e90dda1d0625484c88ddb04fc522810314aa1a5c43485ad0b4a242c376870f8faa32f2376c081010602143768a3d0206295409f869710d216b452285a512161bac374897501e23c0c0758a29191629441bc80cf0dc6292485380a70eb227b404a89b1148215b40d1865b0b722bfc628913b10062962376c10314aa04fc34b88690b5a29142d2890b0dd61ba44ba80eb1452322c5288085010602040788f0306f202f430187a71bde228c188887c8d1b029404f8491099104fe36d86dd020629543bc80a50146020c04287e510a62164467882882071d0437086df12ea04fc081866910d2018404286dd09e6181405e8d35146a017444586ed0d1a195c303886b014a028c449888f1a4e0f0c3df8a31069e23cc38788588e83322c528813f0dda1a3451c86070aca2924522875900c2017444586570b1a4534052809f010a35ec52686e90952131c2e88a2918ba28c42c780cf0e8221ac02f8893111e0f0c380834f19e608ba376c7250db62cf2346c13f010a19a43168a4114921a3452286df0952029404f84910ef21322346c13f0c0e3ddc52c816f111d10ce0b483be82df2374696413f82de322c528888b086628e43468a45027e1d645248ca11a1504fe434816f086628e42d2868d148a11a423a813f0d8a020c04080850e0e1c0c3e08a4d0dc61bac4ba80f1227a3c0a346c8691f0110ce09f80cf0d1a21a40418081010a018421986dd0dbe13cc2fe8d6088671a3405080a502de1aec520861d027e033c2c7813f0d1a0284052816f0d76290430e80610b0645345228cff10d2020c04080850ace223c51e87c10bfe2934219895e827f04fc514868d014202940b786bb148221a42d48a390c3a020c040808500c215942c780dd146216343a08cad0dda1b7463584f3227d1bb60b78cad08ea029404f8cff086625bc3764cad88ea029404f846f098d04fe0b788690b5204fc51c47418dc21bac6be8a44827f1a3405080a502de1aec09f8a4082df1a3443480830102021403087410dba1b7c37084f312ea17f451e8cad145205bc51c80eb1f0905be2b686df0dc225d405386dd149a1b6c52480951362184c2c78b7b19be06dc44785071e7e0cc43e4816e995b0204041808510d21a3403087410dba1b7c27985fd147a15b436d8a490dc225d45268c6b14722dec24885ad01e231d61878f0298d7159c3098c8b14a21b6c524886b0d8a0294051858f019e0374518858d036e223c28383c3056e1efc1a7870f0452214c51687f50eba3f94398844f19311d0644580830102017c0428a450e8231ac37186eb0dd229244ba80a7195a0d9c6628f03046631d48a98a3922aa411483a80dd1e85455631291198f96223a7a1d04520ea037c2b289ed012a26c488c8479161633cc7a18a2ca233037c36289ed012a) (ReplayFast.packedGroup 6 0x332624e9056997f040c2bb84ef1a0532de40588dd196b103c46249958dea224451a83c3196922de4fc8a55149a03944ca88b6996b23746a349958f821e8a45bc9f914aa29343e0816f0b36292436386ef014a027c04288b7195a30dc3ab89950e0532b600988dd14b127e60b7859b0026296446786ef0d2e22743df8c51149227e407285c914a231ee3ac8b6293f334ac37786970026296462888b7119e22743df8a490d8e029404f80850eae2d8c38180e5132b11d425484c682df1bbc0b786971472004c52c816f0b36292436389f914a21d6462880a5013e31ec5b1870301ca11d42678787145a34544ca8a3098f7004c52c87bf172127e60098a5918a227e463ac7831b0505be0b78a54986f004c52c86ef014a028c42b880b186d05be51c801314b205bc638c13f19762902630ca350786351a596cc6b089526564698be48b371db44ca859b0026296443a811d0dde204409f8103014a027c030874b0946175c24a84ce916f15e42418b2c8b3704fc52088b70026296443a810301060204042859b021e0d84186886f0aee27a451e4c25861e0d824cac013132a2962596c5a51cda16b24cac8d5165923de36681e30e0922de081801314b208dc06c459b86de0dcc5168dbf14a1036643a88111849004e37780a3013e020c040805f010a342c528859b1e06004c3ab875f11ee28b45148373061e036419a83c3021e0d7c1b083f907fe08dc51a8273046626b419383b881b3004c47b8a291a1629443af8a2d0eae028c04f8205199209cc11b810f18f5004e04280830102166c7818d0b14a202544d888b714520de46308a2d0422004c42d885f21461c1c19a833916820adc283845301b2320a009cc711492021404180810b363c0c6308a2d1a16294463a8a55002621744ca90a2802726c404a8d0b14a2021404180810b363c0c09f8a41116e28a41bc8c7514aa41147108c61145a148c4879043042227b419c886101a2004a63acc711a16294404280830102166c781813f1482229c6308fa9146a28b410888b714520de44f689b107ba31d419c80d1196e428c4b6c6cb1ece25b48904c75810a020c040859b18e931c604280830102166c781813f114e31847d48a35145a1bbc68a87bf18e2295434b8c7987ba32d2638cc71010a020c040859b1e0631845168d1504223eac28386c7116e28a409f8a4113da02544d88e21208a410c4308c6d00b60c545888981089e1cc44008f0d0a9e0724333869c98e3021404180810b363c0c6308a2d1a2a08446858a511f56141c45b8a2906f21b1c857813f114e3ea442f8453066a0ce41e182b701b2034489b8cb70f822952630cd0b14a2318404280830102166c7818311195a1b1c430813f148231c445b8a2906f231f470b89ed012a0ffc69c8b0106be3aac32e8e1b0fee31e457e8453125a249438380b1202e0e8a656c13f1482342c5288c6118e222dc5148085010602042cd8f0306f231f470b831104b227b404a83ff1a722c041af8eab0cba386c57e891b125a250c05890c498e304fc52086651a71318645b8a29027e290451a8c6118cf199445585331d2d31866858a51010a020c040859b1e0604fc52088b71452318452a90451c4202544d88c710f9623ec6334c99900622b416d8cf498cf0de44f6809518cd31c609f8a411c420de44f680951362223c31088fb18cf0c3c6ce909698c3021404180810b363c0c6858a51116e28a41bc80a301420f746308c670dde1a5c21388a098c3021404180811e060f7418780a30142318422048b7916e28e409f8a410cc233ec5e983570aca04fc520866113da02545e988ab10c21b1c3648ed6916f172c68588b691ef166c6858a510dde017c3ab875f145a0e246568cc88f4f172c0a3459b9bde28e40408083010a1e9c52a813f148235fc3068a3d0aee342c52888a70dde040c05280a30142027c02f80610b3629343f98caf078623dc3ab875f0eb228b4524837d04ee2fec42987451afa21ba47bc7a714aa29343e086c91bde28e40408083010a04fc5208d7f0c1a28f42bb86070e0a1c0c07290268b3737bc51c8081010602143d38a55027e29046bf860d147a15dc6858a5102060294051809f11ee1d5c3af8759145a29241be82771abe202444883c3220221bc1a5859b0e92168426448f798e21fd447b88ad160228b41fc8a3506fa345a638c13f148237bc51c8081010602143d38a551afe183451e85770c0e229c64c8cbf027e29043d38a550f7e22441e18081010602146bf860d147a13bc3d58ca91a120fe41ff8c709a1304fc5e98a409933040c3da87b7193234244578d3907f22c0c51a4d7f9a1629443d38d7f14a937be6858a51027e29043d38a550c3a35fe08180a11afe0f5c1908def17f628b43af888f1af61efc52683b9160632643da88f78fea202447b8a489933052409f8a410106020404284d1223e326451e4def827e37045204d7f827e290460b8a349afb020c04090ca8f4f1bbc3d34cb78dde1a5c65b4d79861e1e926b8c01d01f5342e6858a391afe342c51c8d618b9235c26adc30f1681342e6858083010202144778d5b06ce0e041c5838d1e0628b451489bd861e26f26adc0a3014211246a5c3f91159342e05280a30fea23bc3c188569433173450c4d09827e29040418081010a196432e8a3d193217fa67fc5090a061a7a656ccad0465))))) (q (q (q (ReplayFast.packedGroup 6 0x16a2831c0130c7e190c03750498f761ed4176829ea07f045c0e2503b8026005c00a8019130d40c63da90310f7122f643188bd0f6940e6009880b1d0a1ee446290318dd6409e175829ea04b004c31d863d07e63c921fac01307ea22727ffc19506953fde00988e518653f0600987e51b7a304a7d4c01309223e0438d871f1c8e1474163806e802321cc0084f83871623bc8414f778a7e11ac2784f71803e13ac1504f5b8026139c037863302b617fa7a8c329064e2692695c1b91a553d0e0bf88fa9e6705841df4f138fee2a5265fc787197d3c2e1858dc89e0323cc89742158482090c10a4edd83ba1b0276bc91518d9116e2f585e50352116a764c81711853b1e20984111e053af6184844a9d13004c428884f0612157c6d18b9b11493a0e0df80cc9cdf3bdc42b4e6d871e2c5a735cfbf151139a600986af03b638bc42a40b5816a0542721c24b04e9380e2a280fa9bdf0b141dc45c18cea22bc0d585c09bb722bc45585e505be14bc6294d7f8d9239a26bec0130f0615842e7827d0d720e341c5804f20ca13342318c3e9abf0c5c5444d578a1e13ca6a3caa3042229d269ec6050bfa062c0b54d2d80d2195a695c0c302d5345e0098015206134366f98ab10c262afa685c90d0c0a17f40c58d098a32195a681c823118933f60098017003200544f24cf38952332e26584cd0a261252663c04d04f132fe0268276995b0bc405fc013017d32a63ad8dda98ab0de462a4c27865a309a642c78b1cd51d4e3e2906c8e9f004c0c3806e8ca31d4c3a7464d8c9a01ac3284c718ada3af2630c5671fed316e42e90fa98a300a48564b0b80522c2a57fc03d15fd30de0148f12984f229c7a84c1180763c025f1c311207d2f3e04c8d3c96cb21ac7214a5993ae3c2a52ac7e7204927f63ad89fc94a3115c763445f88be3b22526c5491d0529263678cc6948b1d6c7e04a41902a443251cc03d207128d64398f82945b1b9c7444a298dd644aa4f6c81b219d26c6228904892eb21c483141ef855e07ba466c2e91eb51e9e0fa90da8d1b1b8c81d416f8026005c00a8019134104fe61381038026005400c80171c1103ee0098bce817f005c79940a595763c9c57a40a387ba228202ec61d18b9004e07d801301f60172042c6d51efd017605280a3010a3432009ca5500ba1efc0098a4502061c6c05f8491147103ee0098779148902fe0098a45027e2904081805d0c3a1efc60f8cde81430c9c437409f8cba183434a4085802629143df87e500ba2952041c7771701017602e8c711471020606e836b066d01861b58b4080bb04fc520808301020174042816f1e0601843d18df5147a027c07d8fd1017e224437a83c3146a2cf41dd865907f2103c4578a58813f04fc0098a45010a020c04087a3148237d451e85771f0902563328bf080c301841c48013148a0254030868d043e25d407580a1013e1e9a346c06107123214030466981ee0e0c1a6416f802629140308229012a32a444883c306fa0d2204ac013148a122c0308103012a08a43c0871e812b004c522848b0af21e8c2d685a5003a017487240618026291409f8a410206020c040808500c228b404a875702de29243468be3092e128c279888f16ca181c3068a3d0bfa180c737866903fb21d4437416f802629143ae8d5714a10256516813f148227b404a89b1119a29440b78a4904820dc40fe87351122223c42e86d3116e1884311906b121d07f61b8824103f922de15982b104bd07f624b8013148a04fc52089ed014a027c04a89b10b6a124426385cb14523294087866306c20d8c42e8319063644e4399416f911e22dc52c8811010605bc45b8a5910ea040c0098a4510de07f4518c7630e9907f60fe8250916f23344478891027e29041e186230c42294451683711c32004c522810313da02544d8876317c6293460887ff0ffa22dc57e8a2911f60acc158825f021e08dc70148b7827e29040098a4513da0294051809513621fd43ff843f10a628c407b88b706fe1c641a84c11827e330c5204b7583fa21ba596c1f304a123360098d57148904ce3b28873110d0396087812880bf23bc36c401380be004c52c80e510e204cc51488cd11aa3042466c13314521754072405f802629640728871026628a402f88cd1da20e342ea8c5a80bf03940098a5911aa03940998a29002629641c6805e93f307d411749958b9616a245bc13f1482181c30e816f147203dc2d6459b853a1eda072ccad14a2004c52c80e50eae33f461b40e594a204cc51480a30142039452a859b116e0dfc59648b780262964042808301023c0c1b68a55026628a402f8389116e28b202fc0a30142017c02e9141089522de2cd801314b2311463088908d2f0e0c2e580f7162d03960728a49002629643b68b7481cb004c52c8c51149a1b243778697014a027c44e87bf0e061c1423a80e5098e133c24b87871995166e0098d2d14b105be09f8a4101060204042861d0c1a33cc51c41338b362924363801314b227e409988dd14aa004c52c8d2d1dba30da099c9f914aa004c52c80830102021446e8d2d0266265478141338026296446e88b702de340c0998a5106e63422099c80b027e040c040805d010a04cc4388b4f1c8a1a247398577197e180a684c9f914aa004c52c88dd1a0628d42cd8a491a5a028c05088910786111c5ff83f91f9a28b2681c3d71a8d) (q (ReplayFast.packedGroup 6 0x7c00d8495121a01ac0b591cf0831475e8eb8ab2a39f1a0c3004ca381220c9c8e79071076a328c37087170ef61d8c8f04ca38f06328a902cd8b24071c1c6428a9504222a02651d1cf20e20ea44518ca30a8228a43ab8475081e39c4900c65923ff0fe445751fd884e108c42a506986fe41a2651d1cf20e20ea42078161076a15dc2fe84df0eda01bc193830910ee328c16551fb95d639845724e719ce22bd28fbcd8b115a1c1c8f84f8f9f1e2baa8f8cadb0fee2b628e7c7830ef2473a8f7caf5157a477c56b51cf864e007c23a8495121a01ac0368a290eda1e1c8f8886923ee473c2fb91ef046a07d41eb83bea3df1964193809100360fe48fd88a323d647ba8fdc327074e47828f9d1f31535473e00f890d23ee1d5c23a849500d61db43c391f110d228a46c583f90c02473c1da87f523f6081445691f4a3f70c9c8fcc09123c147b68f68af4a3ef1a0c40b91cea3e328a430185fd0752196434191f0a3eb1c1c57051f3950e344457051f1864e006c1fc88a323de21dc65191eaa3df362c8f488af23db2bcc5438ae11cea428c54d51eb869e40f407e51e995be2b9c5428d6f1531479e57a91e58cc22b528f1c661159d478612a82029b17362c56d86cf15b1477e30e858ca3bb198456951db8cc22b328ecc87710dd475e30e8acca3ab1b2438351d3861e0d728e8c30f164d2f4643a8bd0a39f17f42bb84950a2612bc2a551cd87ce01ba8e4c62d11e6443a830c195032e181c00a801910ce47348e48987062e349c4d2834b06fe0df4879898b16520ffc8ce887520c205ba8e6c18b00d6446c8e6840f233947360348867032e062c1df82a100d6446c1fc8607002a0064431888f115a22bc3df87f50cb21ed427891cd0c6627ba8e6c06b10ca05842ff8dc12235472e59c835ca393219c1b3836d069626928e3c2b716253cce03784e71d0906e619087b70fae38bc8658f32818706e4061811aa38b2b9c3098ac29dbb23cc76e51c38eb233d2233c57d08cd47061fd83fd15f94006114837d06a127d6475900113e946fe11f87fb0e65406e11d901aa33b005c8ce502391e6408a8dec5130a321b0a8ddc30b0ede09da8dcc57720e2245c3014dd79bae16b28dbc4810992142c23951b580de45f48c051b3843a390a615c561185546c62e191a6a35f0c7c43051ad9036232a8d5c86b069946a636d874b0eaa1da41284edb844a0d420a5c14b1db545b6467916ca2bb1b6c8ae51a78db61d9c7d451a5925605423f7cb9111420fc43f751a385fe09ba8d0ccad0ea1467e1728854a03322748b19018a33b005400c89b4a337204c40a8d16a33324f4487519790222374464519589de41228c9c9050095464602784cca31f1b9c3728040a31b171c83185a8a317088c1a64f5b8cfa3d6a8c4c325064626d28c3c51d11ca461c223844303220e3403782bf077a0ee45ac81b1065218c40b651878a3a0b0c037818b21d60eec17083270faa0a828c2c7b90f6a080414f40a98ffe02a28c1c41311894606079834aa2ff184c2f5484b909620f4165517d87d60fa4037517b8ace3b128bbd1770bfd45e62bb8c4f22ef17f40b084e700dd45d643487bd22e72834466517187ca38b28b6cc4d22c645b28b7c5c918e945b644f889d0c920fca151c2bd054545ae10f871ea2d3190c7175167843a0d228b1c7eb07e542fe46e886522c6206440b8017082642fa8b2c299002d458e43290c9118a070c33f8411002d40be432902ea2c3209c462515f87b60f64037515d8ece04fa8adc3e722b30f940375157919e028a87ad0f5069d444e473911298a722b45df8c52a2ab455437486eb131545563da87bb05da20347ce5153a29e29f43ae8ad8a29f1d643af8a7ea2172b7c3af8a848027004c8854f0f80263c3a88dc0132235448e0099122a253004c89451178026445a889c0132225449600991249db3004c76c400f8026003a1f9c01307e51fbe00987ee9feb004c7fa47dd80261f72792c0131e49192e009864a9827004c6094db3802636ca619c01318653a360098e8c9d0f004c7434ea380263a8a742c0131d09005e0098016802b004c00a401980260062702c0131c0936960098da497cf004c5f34da38026368a6ddc0131b7538be0098e2e9b0b004c6c24c4d80263132620c01318812f6e0098bda9757004c5d547f180261fc24fac01313e92e6e0098b9a9873004c61c4b1b80262c6a5a5c01316952d760098b5c809f004c0274b5180262d42037c01300dd2c560098b14960f004c5834b1980262c628a0c2b71d9943561df83b90376435289fc5690ad62ce289ec33506721c1c0bf8507121d44ee3ac821316c60adc19a51398eda204c2528650a26f2b246118af4a257004c05f80150032005c0228650a24f1b1c3ac8702a23f004c31c863500dd1ea636487a8a21b0b14119510180260fcc44f82c7069d3e6e00980191f35363600986830d0a363287dc0130452413c38f851b2245436e1208acea19f218c4328fa8a197004c89350c581e60dfc727491f8aca163c34c8f9302f2047c0e680e1123e24d2856cf270cc2159430e8cc3111e16342c786991ad622bc4498507023e0b7c15b8528a12f18746bd507b80262c1c3db5029905a40a27cec01300323e72718c1c31c6141d6433886b0ea2394c1788250a0db007400d849500da08ca4b6c70710b61b1c4b650658b86) (ReplayFast.packedGroup 6 0x25b60878a5e918345f480040a78ef2029a45ccfbf153a48242c64427884a109c360441991a61fc2065c5490031029e06583a9014e17c492e81c312da447c25d81c3083222e4460901c92db146461f914d003e293400c40a781960ea423a84bf098212ec92d85a3090649a405347ad8526005c3758e38814f18b42bb83f90eae1e0c3b6878710ee029c4078419037618143d6927b1f7e49445e98aa0814f18b488f857707f23cec80e91fd085a051c93e8087014e28847df9251138627fc5518aa11a8e25b293ec41924424974044811910d617d4066527b9c8a1a2c0435279819a021a934c3a9019612ec28c880b15f6125488f8d6591ba4072210caab15ce3f3454240cb8752359431680cb0842070c9345277a2fa0d2a8cfc2f3233d10866b280cb0aee10849148418a4df3efc5538aa31556351c3d444218752359425d80cb223e18dc23a82eb05e610843b68d8a88431d5c73883f90eda407490a842124dd032e1d48d650c6e11d43ab80cb09761a0c46088b90386467c93accfd1ccf006400b80151ccd49ce36287551b15032e6b285770752447c25d80cb24e6237440b901ca4e748a448b801524e348643025229811e06ec48b860481970ea46b284bb0c7215dc048808d05e60b9448b860502d648a43b680caa45322d442a4d65875214644868c3f229a00742be9219245218c430281c31aca49a6347926781221062918c309246135962be801f003a22e445f889f07e63592932ccdf156548a61d48c3f097624341fc84750eae48a491a83a924b7243461f801d243215f43025229803a48642be8605038622e44608683233e006290cc18b037605aa8e7c83705950ea63bc83a89947432c1a743a9a39e49a491492190752499492a8ca307f2120c92d51cfa4d248a490c83a924ca49542bb91cf194611d445c88c10d062bec93684af01f612ec27389ed097e05bc4cd86c724ce266a932c40b24310ea693492290aee48648e78ca308ea119c39d9179189e02244cd808b00da0a541d484bf097649cc93a87b70d8a16a49389264a4eb257c4da5273881e4862938c75724df1c1c102884aa4d7202c3db5269a432473c65183f9121a485c8a4926924d649b446085490032496a936c7b50f7221a41da8602a4d70bcc57d8088a4d317f43008869076a1eea90cc779243138ee2bf8e3b0029497e0dd80870afe17fa90cd2191946473c92f92290832328c8e7925f245248642bb8b05003200544cd80fb008a27b40b786c708ea498c46088b9097612fc24692678b52499600c80150eae1c1c3c3898b04223c0c07c924ea4c715dc2ff922d241d486665191cf24be48a42bb8091097e12ec2d4922d189e486434782e505e6487a930c37314cd24e638389391545497e486921724ba38d491b85fd149a15248a6806d206138d64868e350032180c24a886900da412292ec2f31d5240c292dcbed1369496645789b4a4af1cec92085fca4ab00542a091498afe452268dd17d064a346a808ce61154a0c441e490110de9494e5768ae71ad22a12896caa5225a29d2928caad062e486a8e7c779239d493e80e806ea49b45f41a7524b95522a5c188839ea493326c4db5247a412490e6528a5ea45f3efc5564b8f971e270a8e7cca307f21d5c8e78577245e46e40b483a9114649042fe840f0cb2490a922c7f71161490e23a9232a483245c232808a9a8f351c5444f139e262a4a91fca991af229ba91ec36d15351aae3648aa68d531aa43558854a4772bb43fb8ae6a45f473c8dc81bb245a15dc90751cfa39e23a444e522b84620b2a8e7cca3239e48ac91783f908ea1d5c91a890d08ea1d5c39d85fd0afa27944d4899b0eda3212917c90d242e11d43ab92390032005467e8e679352266c3e08e66a457102c8e7c90d242e328c91591cf0832243490b92391c6a48bc30051cf921a485c25787570832243491c84751c6a473a91cc6830bfa48de2be857f0115473e8e786030c02006400a80fb19fa21a443288c11352266c3aa8c849c6b006400a8e35092948d632c9233915e39c2918c8e910a9437e86f88a2a45f22e444e522b921a328c908922b0bf948b605e9212a457023417282f3012212ec42a88b92447487c34752118afa15fc0444f7984420b2a651d2111ef2328c9149222a423328c7bc92292422005a914c1c30376313a913c1db00dd484690886eb244148460468f790aee006c90891b89ef31de47bc5225852e080a8fbc415082e005a7bccf79194611d448684af23ee070c911c40b002d47de514832707f218042fe8167076a21a4432801701f60bcc20a8203145a08148fb521595b2398456d4f79803e006c90a88690e1a1254486806b1ef217f290ac7792429488617982eb0f6d486e5438af315360ddc5438b2715d1485665184bb095e007c23a8495121a485c03592150036005c0b582f30f6a486c3018865145a08141fc91f78eae362c38391f6a43f23cc42a521da3f62bca8fbd1f715c1486e00d816b0c02005c90cc2e505e622e442a5215a42a485e0e181bb0c01485600d801701f605ac175860310da080a909c18702d5481e7df8aaaa0e32bd457686ff15cd328e90385771946023c00d9071242305ac0c3920f897e16a25fcc31117f12dd643a8b750ea9481e3bc9206a41b1b3c399520b956e1b3c55a50dba1b629ea904c5651539481e6518091011e))) (q (q (ReplayFast.packedGroup 6 0x485457352c1869e0d241c380fca57f304439a52bd9e124af2808c3ff20214af6553921d15014aee33c86b8a573171c89a52b38c024acc0b552b791564ad43fb8ae7156a26e456752b595da2b444dc8ab6a56715fc2fe52b1869a10bc1a752af819e0d3a956caab1542187454e51efa55647ba8eed1dd15e54aae2b28abca5531abc223518d81ea46324eac4ed13a94a9e17d82caa43b0c5c1b8921c93a313b44e852a58cc22a82947d28f15414a8e27686790bf94a861d0839d253f069c0a9529d994a29a294dc3a1073e0b5c14350bd8d0a023c053888510ca42f42ff850d122e202c6af52999016232294acb8d137d1d860c48760a3bf005c8238cfd23be0082869c19321a534be55a8d2f14ed4a36076924ca50301a40af8089053d49e675f8a3e996332c42fe52718886111c1c48b58a4df245c0a386831191030e3bc80c2945b040c5168e08a453044457f5223957a33dc53840bb8176010290ac61d159d46b63da82ed0f753de669c8aa49d03208c7544e3586da0cda618cabb15322ecc537428f90460a3c3db4a2190ea46b249cc8cb028e17f23d8c2250691130637a8a8e828f150c48b40c39872030c23a814710d2158c2bb8c3f092a2434036876d0f0e1ed43dd8e5d2092202c4069165098219f494b44c1a3de1fd42608aa9154629d46878aa489831fd458041478186029c23a87570982051c28c8c3f0b46447c940878706121db4911917d0f6224e44198447186206c493c92709273488c79d80871442346c1b3820505761edc362893923ea478c3838aa30e0e3f3c53e47b18a3245f43b68c3f223e0c243c392810186029c3d88833088e110c1bf90d68f6314648be8c3f223e168c23a87571e761ec427685f51c6a1edc16586c510d608148348119019a485271ad17d051e0aec00a919d02de40ec926835113160c341b3921c8f633aa43dc8e810f4e49320a3c4c1018611d471a8f6509ce24343c384bf0eda051c41b87b1244e488c7bc85a8a44f075c87f4f7981f203c48be806f1ef2021a0a3c0c31c6a3d943b684bf09ce1e1c48684c108ea357c62785a90cfa488c07c80f1028d488e7df8aa314ea351c7d58aa49f1b0f241d04e358982030c7c687f5101e203400b919d1c6a322c9314f8d818612ec25f84c11f1a123493185a90d7613b434788f321fe4074913521d87fe2c9a8ecc6eb22ca1eda7c6c495121a01b42fe87b50f721bac14f80910606488a6b2c6eb05261eea6afc15b02ca051e0a3806e9a1f09048e146bb8bfa4a5430144c18186202c2608c3f223e12ec6b244c18186202c0538b050976237446488c5203a2154342886306061edc00b829e828f3cec04340c9861e357a061c4750eae030c06485770afe30fc24a84bb121a12fc260876d0f0e30e403581470cb248a20a3c60102d634ac0d886bb1ce249bc90e837f028903260a39285251a12fc7c68495121a180c0358e730eda343c06480c323b13e368dc8f8d252b06f49164147818611d43ab81470cb21db4914d2291ce14a462da8734a46734e455441b3a46606cc6bf5229a52206cc4574d7f87fe2aaa0d9c3ff1afd051e061876d0f0e051c4799281252d051e26084bf08ea1d5c68592290b4639c4937921d06fe051c51081b2a43b48746c59294a52f12fc25d86b8a52b3a548969293862e34e430585b310c14a465558ae71e122bb26bfcd7f15454a3e18b83ff1b6a2c0430585a71f8a2efc1e68e1b00722c4a6bfcd7f154d4a362fe92291219487655483ff2439030e05384750eae030c4328577110a30fc5c890e310322374462528b84222a62061c0c317224a1631b8c3e818712fc25d9283014e11d43ab88dd0186438c40c927586062152871c6830d0a49d2061c8dd0f0e13046858885119212344338819102e20dc91489170c72168c30280c3250a4a1c0d8844921c60e42943c01502d54a168be906916b2111a941c67b11b61ae4940c62d187d48a62fe9263011e245a910cab323ae337a90dc21123a90ed61c0834a874b0ea41d240a78f06029a1d4c3212509029e05384850751032e23484650afa1eec9108afb076a18140e180ca88c70db454843b3852a1eea053cc390eda029c1d4846508c612ec90d84690afa48a41d98604a46b152c00c43b387664762914c0a70752119423184bb243611a423a81c32452488457d880d003148a61fc87572469486e20a841700321a0c40b854a87531e1c1d451fb8cc22b423d6c1c324510ea61d492810c6e18b4941911f0552168c05385190c0e0fe43ab87ad0e2e1d8c65183d906120b2c14a921b23f63abc92988ad115e2efc44788931e260f449448e61250e199c567528995c6474454052879cc21f1c3ff8a58a4372a6c187921a8f5b0ea494086372506447c2d18577014e14641fc84750eae1db4205840d07b20c243d683211946081415d822110ee0efc43781690d8a4856383899a8f5b47a490a82950f5a48aa90acd8b23da481490a5285864e08c293cc86b0dd649e2941c40f014d328e1908ca2a5030ea41d8c779187d0e961d883a5059549c643b9270a4d315f4934527f99be008293eccfd1eea008293dc371164d49c6437868b064a021a934c01d09de49c23f8c8e50fe1499e319806ea4bb159455d525b99be2aea928c37f069140064498aab15762bc454c8a6f0622315271cc195032e0d3a526c08f24cd) (ReplayFast.packedGroup 6 0xc9c19483ad011647a40438e668d4b457c14a8de304621a8e184915f059517be8af83bc88d330e438686a308d217bc32c86a50d061a1425d90bc8d4b11d48f7876d256d1a8e0d985190c6601bc35186a50bde458423484750eae0bf442a87f513a219ec32c88ab1ce1274624285ee88d317bc234801f036617c428c847515f62c3c4e891ad0fea458400c870d21c6412403482bd0cae489672e889ea1c71a1432c8295163622ac8f7470d890617be0d985f30bde146430380a708ea030c88d922521c64a1458d86370e1a495c194927ea1c7146487187790929438e2f9911f0c5a495c829832908ea1d5c24890e2a4af0c9c14883c0a1c702248718e5ea44b06cc05380c30be2181c23a8d55244a21ac19487bb052a447c93f52258a3217cc88d85ef07821c3414a911f187d458633c867d003145569678ad0a1bf0c841eb838105c30ee41708442875b457c8aa806e84030c0c22341b38f060804232857d0bfa0804232857d003a0eb40d986031eca437a8acc87522c132266448a60836706cc34184bb040215f42328f65217b37bc00c41b384020eb4232846913aa121423a86590eae06cc73843ad840212041d64dfb9516084453b43ad840211942be860302c20eb48ac88a2875b08042be84650c06058423489d51bf619ec7b28683003212ec3b683ac8e2f42f442543ad8e2e11a423a87571b16120c966820509022064037828d05fa215416588b3075a21ba38bc48900de0a3438b881905fa215416588b3075a1c328fcd0cb077142f61d483b89bf70804232846913aa15f47b286031bf61db40b090bd0902457a85ec0a708ea1d5c24290bd1ce20c841dc84810cb211d4037828d003219e424192b6a17b1e1c2428d8b0cb2007c23a823123da1204241806f10960a3400c8679256d37ee10084650afa180c7b28161014e42f4190848100de432c1dc828d057237ec00c50bd840211942be86031eca12140b084bb09021e1c037915f003e08c485e801922ab0a3495350bd8a9240726fdc53b0a9221524eac57d1eca27548d680189a230bfc6fd4b4996aa29f2386c70d10dd0eae43888d51b3108063c187871a22029c0618201217a35543bc8b4907620eaa6aaca290bf237b21d5c3c3075614348a489cd134a4b544c5450d90d617e46aa43aba3f214341d5880b22aa1eda1d5d1f90bf219641d583c122ab0a541ed806e9a23080406180a71bc61e1c6884de3864e378a688c779217a080406183b1014e11d43ab92250d8a21ac1dc83bb1c621ecc0b49155134a34444cd5225897e42f410080c3014e489440587b50bf2237459152258cb2489428685f907760ef419482951cbe01bc0ed90fea44b45243da8ce713690eae19483ab136a339c3db51f98c06473e1d787ba9bdb0c9c6f650bd8f0e42f410080c3169245dc14a80a707b20ee45fb83a9239d42f60618201169245dc14a870d0f6e1c5c8e7820101862d241ec91769bf7092417a4201840231e4061493994fe1fdc54042018f0e24e43bc83b101862d248fc8f230c0605847b286590eda42f41938d8b014e11d48f684bf0976495c1dc8dfb14120a44100922500de19e424692b6a4af3c8c3018d8b23da058423a83d900de123432c92b70cb2408c21a8ce7243d47e606190bd064e2d2405392bb05220f641dc4e8b8aca2dea49cc787217a1de43b68757097624e45c8847521c637be40c88dd24e924e606183271692029c49c92bb10c60a446f78e8aa17b1db45a480c324ae19647919149134226a494180c316921de492b8f232292022423a87571722438a745c0c316920c9c43790bd23f21a0c45984bb1d1547e619385fd2576245c14891f8a57717f42ff850d02c201ba941cde5136947560b383c09ccb475473287c1251549065758adb152a490454052218a8a15243aa521b864e1b9c912824f002d481614882029693030c63c8b48a3bf26944cd898b243626a25a4c76d0aee1de425f849509ee243425d857f10d2030c05384750eae1e1c5a4920514521ed472e91df136a1fd464586b8a40b030c3bc876d0aee125403683b10f0e08d425f890d097611d43ab8d8b2506481496592baa40b362c91092cd240a4a2e9458a84a57721b443488f325763a2a941c7870afe11d43ab89a5133634444c54b498aee1e1c25f849509ee01b403584bb0afe21b4432886908ea1d5c94188851e66477c2fb8b4921c54b564cd9241842243426f6c29d07810ec606180a706420ec492085190b46447c8658ded1945490625f9240a5a70c841eb9068a5a3124c651524181862fac1d88577014e1d5c2d480f901e249043b1832108ea1234865806f07722ef41488295051a059c4f2808b1ccd49061d885770b5203c407c80c317d6029c23a87570922123419090cb00de0ee414882951336279464289a887630ec492052cf8c3a2ada745c017244a3a2c1718854a59b1c1c910d22115bd477e010898b134202244cd803512c22794045808713de1b1c30e91df0e0e15a42b58c510b2a05fc44952418ef21254036806b0186029c92091490f0e47ac190822f03ea41ba965c1670cfa1802912d225002d47ae19083d723d53cce4058f32a4830c84286890d21961c5c1dc8bbd194605a43a7829505224902731c0911cc54b262bb86bb0b514b1e2bb86bb2372245c047922ca58b174c5e440c38f06030a961cab5242b)) (q (ReplayFast.packedGroup 6 0x5bc1fc81d7088e26ae4d586be92cb1f5c0538f428b6f01644ac87570b6e26ec4fb8a2b14ee2a144b28a7b0cca199c30e8093197632643e68afd1b12479447d897d2115259653b856114561b1c32c8757001e3d0c479911920221fd41548965115916de971805906e216da8f2c6650cce18746c48529112634864be8d208b6f47949748a4501261d5c93286c714922e542db8ab10cca199c57e8d8911f625f4311854f112605ec34f45b7948a1d5c36385b6942b1ba450a52e9813a026451b8a3f0c3a1a7a2dbc9650b6d4b8e2b080590d8e19644ac800f1e864a5e3ab8c9d2231499611f880319e947ee2848702a233158447990110fb24072808c06f03b647a27d8c29500dd3d0e3eb84e70c5e147a049c7cb0126449a524c03d00761cd24b2c6c7217a32645ca88a919ea1cc401d853125c51c3e5178377200d01663bc895915b229f402c80d323b50d9658d917681a718c4387405995be2acc5078a4313a61d5c4b2885b0e5a016456691d70cca199c65d88930b1a163c57e82b70a0e3d0a02cc72d0da61b4442d80d306ca0162396c80316410d9629a8a4881a721740d781ad115a1cb41b240598ac22acc5078a4313a6196448d8fb112ce23f402c847f0b22034c808496592ca476a808ca670ba23b724b2c75713a6290c5078ab312ca22b44018bbf0ac219647d882a923a223cc8f4929703b638bc03784e70a3d3ec65598a0f1486274c971862524ca28e6283888e92cb22a40d78fe50e661cc411f8a3912ca3d7c57f849b10c202b466790110b212fce1e88bf2949314c47d849598ef2362c4ac8adb150229248fd8bab15da2b8c455880317e2276c50b8a4b148a003c64a8ad11ad6450c696c621223132562bb85c31a59003e3ab8475192a003a8fdcd8b23f54b9e15d89f8a3f72adc80cc8af1a9733ec1ab8cd894932564571877915b6352c6c58a49203247ea524caed15021d5c5248659239247ea972c8a916a9292655b90bd193229144ed8a17149629245df92e38cea2bf497088fa8b6f09042db4a49956e291452492e18c4e3cfc44950bd88f61f2c38145b78e6a16dc1b14a49956e276c52588a90e62410423d8625217925666a587790eae292453f8ad925c24b8c4eb8a13148e0cb43d48c851af632bc1078505030624044ac88ab115e1ff477583d2a5c32b643ab85d925c24b8e61c8ae6a03318c44739018a5c3275c5098a470f5232146bd8caf056614140c1805b18da25ec7948b530cea02a2794c52d09b129263ab87f725c24b8c4558f29145626ec54287a9190a35ec6578a4919323984159850503064102971c7f71a1d4b863bc8a7d0eae35a296fc8f325bb077461550118c4a11fa6a5cc390ef2352c5738adf150a48ec6874d4b8ef21d5c6a59010a51325a423e52418c5a443a7ccc9811f3120ce30e8e211e96244c487894f11fa0a24419501195022a541bb8adb1b16428c3e68ae313b6285c525924125120f445aa84071e1b20047864d4ba022352c53f8a9315b247be10887a89a97362c3fb88ab1a9619645a48caf0f8248941e1879d10da47ba912cd7b244a2d4a96dcaa50fee2a9a96cc0f117754b5e1b392d71d2911c6047867d08e132f63f2863119792be62e58af8a5af03cc1a852d58da21cc257cc57715f12cd637a8b6b0f7e2cd2967c6071a454b361b68a8aa4b715dc07c925aa57b0f24188839ca25b246c835c6d320d53f2e11f8fcaa02344b48088a95152635a45395011a57a40445715259877e1eac92c52cba2be4aec32c92590f5613bc2f783bf08660fe419383f2a4b34524301886d0afa0efc1dd829d07f2496295dd1770c0221b43d583bea56f0f6415f83b8a54f110c22381d907214a1688f8c4ea507206418182f49d931a0c764527f902e2152933c55310a910ce1948432a4b7447c2d65257a44a1e6a91ac57d0bfe17f40b084e300dd489630384d10bf947e60b4873b20a60eec302911f23a2065c2878656a3df09ec1dc51e9a3a21af635f84c30d790eb650483ad045946d61bf91b4a3bf0ca44e64f9b802a3e6a7dcc80f1f71474631792669fcf13b440687b49a77102c1004d2d8c5a16924d2c3cf1fcd26861e7889292a3414c88f48b99b12254417c484b840e20ce189823b03e11c5e27480188e1b01b469644bf8cc227ba25dcbbd077e0bac1504469977229621f9c9a5134227344c5837123a10eb616283bc83670e0450e40c38afa00640b38604814f1db4007c0c30ef206cc28c84bf0c0e029c24a84750eae1c344678787001e1c5a053c0c30ef224340d98519092a15f423484bf0c0a007431e80a702d602343188b1b229a181c1d68b0f057a48921d6c787092a007c23a87571b160a9c45c800f07e6212c102870724c9029e0618779121a06cc28c84950afa11a425f860502ce2c6c1f284bb095e029c3c383ad113d1c5e6c5926519be37ec38343ad90660eb438b44bf836614640618779092a15f42348d0b0c662434302801d097e12ec8ef816b036234ea8efc1b30a32030c3bc914d121a12542be84691a1618cc03783b30c0e11d43ab925b24ca321485e5021a04201ba35bc6b7088d438e1208a76a17b337c55b49d199460c8415d91f88e1b202c57d43b18d9e1cd21d6c28d2469030e2418491036618dc88f86390a32029c23a875701860ec43c3915f0d4a0eb41dd83b902d20a448ef43ad8752) (ReplayFast.packedGroup 6 0x1fb41f788a4a4cb00648234ea99c5e203c7545259a2be102c2234f179e2e2182919c01b01f9484e5508311151d47fe04e80990d3d47e61598890a3d315dc2778ceb02c218e430151dfa2be034a199c3330b2125962af896480b31e1c02c40638fb2018a8ecc3df044a0c841a451958f9a3fa28bcd04518d940663758fe72032005a8a1c01f0dd2465280cc80f23b140464798bfe99d71ba4277847319d63a12800caa11a4e2a3a7ffc21b05260b2a7a1c56515153bae1c481dd08953a8e37484ef141938ce1928e329d07063c35f4d2189ce28a25cac0210c3a27ba4c0c32923f23a0c00a470f8dd213bc7f38fb901850e967ff806e85a70584302406387be0c1c14a82250595016661c805905a601641d2806310561f5c91991dd0cb244621d2c05905a60164031883d0fb238bc3eb83a5223e2cc45ca43a595e21efc55c870f15e20e940b091d1172a0c848659258874b05843df8659250a2ae41d2870f99762b4a1d2c16123a247a40c792ba80c730e402c806305a72a0c3ab8ae51ad22baa031c05900c60b4c4c083a515521c3c7df43a58ef2016403182d3130234841d24c2b9f36059c8299284930319648e491dc85a701640318a9715e21de456e8ae50d8e2a0c5278a1b13be1d5c55c82d318562b4c30e90bd148a26026aac6eb064e3a8a4c0ce2117e222ac02d88fb1006260457e854f12221a6a615c0630ef20164169870f915e1c3c1ff8aa88e1f15844b2915f115622bc3fa83f9243e44646aa80d3060645848ef42d385a64772352ca291bc6139c8af44bf865247e2169c659152e2bc42b0896511e64464808880d101e0b4c7cd8aa903ae0f2435e8c2b0c0e4002169c70f0d49018e02c80a705a6018c55484bf1a71256602d88fb1302256266ac801093a1cc24accafd0a9e3352031cb3d0642432c2db870f09da2034031926c897f32548ee42d380b22bc43bc8add15ca1b1c5418757157212fc1698aa912b22fc452286c715a642f45278a1b13be3bac457495980b22b943bc8add15061b1c25f91dc85a70c841eb91dd23fe16dc58183b909ce0b4c0b3829b0dd23f9c00c470f881610347cd44bf8ac223cc25f867d0cf23e6c4079274897f15844b2929685a728a40b489cc80b31de44ac8059167a0b4c25f87bf0faa1f647178adf223e2cc454886f5172a2a8a25fc77905a601644ac8d210e1e3efc55183a50ef20b4c387895900b234847df8aa3167a196425f87f5115a0fe43528e5fa23e45e2387c2d30ef2256402c8d21167a476c45783f90b6e34e455142d380b22eac4ac8059167a0b4c3ec883d107e38bc88f870f16623efc72f8b951549397e5988fbf223e1efc3638b951512428c53a4b9582c24b2a598d11f0aee496c07c920e8e1f170c361818d20110b4e169877912b2016459e8d210e1e2cc47df83a515492cc645783f90b6e3de2387c7570ef2256402c8b3d05a6029c690870f150a29ec5988fbf14ea0e9645588af0fea0fe41d24b31945627dc4dd8d6b012632645f891430552496c037470f8eae1de44ac8059167a0b4c0538d211e863efc59e870f115622bc3fa83f916620e9490392650d8e29245ca9018874b2cf48af80d3074a1a946f1886b065245e43da84ef1cbd2cc65478aa104220ddc8af80d3074a0c345988bba9e871b1c3ab8b951492499445783f90b6e35fc4578f4324f24066522809317e235ac8a14f4387f216dc786cd39154134860538c9485a7256402c8b3d0cb2472416991e2967b1f5c273855d091a18d428f42d392b2016432c82d30fb2447c942874f0d8e003c5dd42d380b219648e482d3014e1b1c3bc895900b219648e487571e864b943638a49172a22b459e8fbf240e1c3c5448aa1148a38843338f0c967b22b43fa92650d8e29245ca865915f22cf4303911f0552479c690809d01321a7c51f4d21977e024c4498d2114ca0dec80c4d218cce2bf46c48d2111f5406655083cd11f62bf40d4928e9e87327425fd15f0cb212fc1d2917906120a5479d922a874b457c88f80630d4a0c241d24b3d989e119c96c8bbb1abe484a25fc65921960c840318467167a45e479d84be80c7447c14a90190f7101664ac877900b2018c56c8c3915ce2ad44eb8a13148e3d0c567921525c735ac65d88ab115e3d243e587cd05be450a7a1c8f31e864b8c3df8841105622bc4488e6918b14b8e47985611e8619f433c88ab02de1fd493a40639872018a8e6c0151f3940662fa83be9eb3139c2ae851e9a97034c8b891cc80c701643bc8063156622ac45785651a961cac2dc406380b2018c7ac8a7680c70164031927900c601643ab901914062aec4e38ab1012635ac522926517e2450a775cfed1dd53c7e78f869ca0331b1c02c90189c6702f41a7406386e225642b089650d8e01643ab8b951492499403188ab17e222bc7ac87f51576024c52288f323ca05c447d8e32a3cb38bc927508b901e0c0c2058e69088d018e04b809b146e098c2b2806311553d6636390188b6f432c19080d387760ee40b08fb080b32564069805885a7198453d40d381a619847ac405980b225643ab85b7148e284c4eb8a7f156a2b9c8458acf242a32ec332866711261f2c3e691e519560dc4168c2d3115a0b4416d825e9957082438085950b1a05fc65551e59426291c6c48d2114b1422e32c8f438ac2259447991190fea20dc406880f115a)))) (q (q (q (ReplayFast.packedGroup 6 0x19ec46d8561118621544318e40966301644058f3b052a2c3c3db87b909da14341fc8415082e27e600a83f28a1b218c286888487eb0fd44fc8e2f0fb22cc24fcc78713f13256034925a93f3029c1fa857700b2202c59e8c9515f212cc03488dd109245f47ac8309203a077c2ab84c30896111c2d5836707f210440788f9d20760c5c87744b3966201ba1fac05909661efc41e88411c5e1f643eb878707e91086433834a87eb3d64405884907ea10847e68cc5045e07e44fc87bd09da005c81cc41125053f361f588492072231476492d707f2104400a8f9d20763f340b7503990ca219c926818721a622fc2ff442187d6181c0c8844b088e0d9c1fc888f08413d6620785b68967016440588dd109240643c384b29c673ccc81c806e9093104c34288c8896701641fa9119014e468c7ac917d096638cc02791f300d2450c405822f23ea1edc813829f10920224433928ca3eb2374431886b0692231476491fd0a9a4b2a719c06906fe03cc0ec928e8967029c8d18f5922fa01648f988dd22320fd440591e500de1534426855709663cec8fa8e33259628562be8a149c6701bc8be880b10c6219c3db828f057638cc07e924ca59723748c188c511863a541fc84110cb2108400a9047172a1a528fac37f0896110c0e381d3082233f400c8015172a1a7c82351f3881e32dc2db886310ca139c65851c990be32a2424c059110a231473c8849239138ce2bf8e33002a1a142ff44618aca3ff48eb92150c3a4ab451f8460a347446402c83f510161c3446e91ed23e6065c0c88bff23461edc3da85f1119247d4813528f91ba2ffc1a88445045e47d62099018a3e71c3479990390cad47b620788c90be62c0a1fac8cf07e947a620b91f700320054010503990c6139c81c51c98bae131a8d1c86b0dd608bc71c511980b2202c33d89652231265607a8994a1d3035c58546bb8d762eea854c6c721512c66583863d16322282854cb6316161c0a812cfd1237139c631d915b113d33ae17481fb04ad32ae0b4808a9907172c2d24c7790be163a4cac57713292fd658388a2930b137c27184a887eb40941fa491f91220cbc87448338492468a315c05b130a18aa356c36d18ed17de14e8202863f06340c7834a843718bc2ad86b880b330e43c3805915ea086c3bc8af3150e17dc556831f23922b5c5568abd0c3a32ac449431f95c22ba436387570cf219f42b0919d17ea0c7c0078c94863f2ba451189e714ae176455e92ab0d8e218452290bd224e0c7c2308479112e0f3485445f78ef201645438af5043619645708ae90d8e2bcc4f38a570eae1ab456b85f70b0620cc54d821106ee428c3e587cd0e0e3e847158c8290672b5c1c9865915c22ba436389e714ae1d5c196832107ae38c4976800f148a4b6434785410a9220cc73a8d6b1122223c3108ecc906747a45ad89b48bef0e4c10d86590ef201645708ae90d8e2bcc3ab8abd0c3a003c6bd869915de17dc54d8377106517de19083d71c62247c2fb816102d238bc67590191369247e1eb832d0cb22ef41fc837104820d8c0cf891e8d5b01643bc8af5043619e433e88f30ac246741818bf5150e2b8457486ad1a2a2a6a5fac3030f7e39d4407921e8d5b19e433e919d08162b8457486c70eae0f5c5fa86ac843730e410d43a991d2229422581d917b5086e3c380591ce20ea410d91c9155944d62e59134a3931de402c8fbf150e2b8457486c715e6003c57c8a7106f62a1c57091af862e32a2738d1c9075135961b98a709a43348463644618d8e218418e831f217a189c636897325d62c44642846099572b5c55e87571fda2b8457486c7217a279c52b83cb18da223c5118a87195647d423c8d21063a4292690cf11235e2c421d4c05904362ab43bc8ae115d21b1c1d44bf5892e34921d4d2ab1925086e02c877915c22ba43638bf504360ea439d92e508ce457c4da870f8fae34821d4c78723d9086e02c8af50ef2181c7388abd223e18d496583d90fb20a5438784330d4635944da821b07520efa738c60700b22bd4682860700b22fd41c98af50ef22ba4579928f15ae48f4419cae10eae35ec36390bd1536288c4f38a57208a1e1c54391f3042211e4857883297eb0e4c02c8af50ef22b8457486c713ce295c3ab832d06420f5c5fa92ed25ca39d457791c915ae224438282b31ce235ec28286231d994bb657486c70eae181c31c911f001e35ec57791e91c5e0a546b283be97eb0f5c196839300b22bd43bc8ae115d21b1c4f38a570eae2af45fa92e51cea2bbc85e87051af632bc15986271d992fd602c8abd07ae2bd43bc928f0e1a1e1c3bc80590eae2ba45708a87148a181c6bd8aef0d8e42f419688930726279c52b8ecd02e238bc387860702e205fc037858f0a1e34842b18bf4a51f181c57a928f25954bae23c858510c20c7c18e8b10a5d3228441e88a2a40b0c9c9024d658bea05a46b289b497eb2fd44da52e58e76119c4da829d064e378c1df81bb02c238bc80c52cb9cea223a95dd019233a26d414d8432a51f18cc8e88e2f251e0a54387880d101e10cc8ce89b502ce4a5e19383bea51f0a543878f3b086626d2741c83f1d062f6a79ac1c31e694a1617583ba9cd30c0c4078e689b0b20dc18183091f3601bc26f854a989b18dc6268b77113a2f6c6c2818923722eea93acfd117751ab622386ad03ba013c00784c6a4db) (ReplayFast.packedGroup 6 0x2896224844506120fda4fcc5ff0d7e265e0d88185250d254626f806e9083143c30246bd953a438c755450d956a438c64444c39e060f2481d40d5989e2eec0dd922c801f016400783e501a909b658d87ed1d61035600780d515ca2b743638a4f00b21d5c2ec8af104da363420a84c315d623746cc88670b11130e261883d1c5e058465844c38536206420a8fb90a1a1ee2136c0d5001e2b74572805911ba103c136400f9872003a259c8cf10161f5466288c2801f03545548ae515ba1b1c007831708c3336455c428f99262aa2007c0d500b2237456e8ae508c209b433d80d500b22b9456e8af111ba11841368d8d051e2bac06a8add0f8201646c68ae50d8e003c657888f0786181c420428f80b2237440c88c510c60c0c51290471c5e0a3c719426d8d8e09b2230c78701aa2bc456e8059082610447cd88dd1b1a27e47648863084a2bac3e08ae50d8e1d5c54182411a2a2a5c23084970e6911867cd855700b223747648863084a219c40b8d8d0a96361438b84df10aa1fcc5a582c723c2346c04544259c5e3f9a18ec1bb1a5d09b63ab88c90fea1ccc12087871505035602c826d1b16035456c895115b5035602c826d1b16035433d8c39063a103c21287870985109646e875715c639943c38a80863b016406a84b304da362c18e85610f0e237433d8757098610945738aab0bf22a12212c4131e7619ec3ab87a91af632bc102860707861af4959842509a22d4c3fa88c310ce0d240648cd91bf50c7655b8cdb154d035661c8059063a103c259875704da362c2ec84610f0e130c32c9279132e278c50f8ae715762b54542856519f6334c8df8b8306e2044c654831901a9265e2c487a9190a35ec1868321216237ea261c8dd0eae2214432899715ce399454244618eae23746c58ae31496276c55b8aed15a2275485e85650b1e1e1c5c18a81148a399432c869922a21a5218ecc3909661d5c1368d8b0bb20c741fa87570f821ea46bd8caf21fa4ab41598461156a1e1c2fc8a76863b292c50b89db156e2bb456889d5256a2a9c85e8565111e11e47f690b50f9a0c7469044b380b209b46c584b309862b644a8ca4313a623743ab89511546103c3c38a7d191a19648df8371048241ea646c8c90fea2d224a8c7570f0e29f42fcc37104820c5c64644c380b2237486480590bf2103c3c384b311ba31342bb826d1b161d5c0078e4d15ce2a1473286830d0a33f46cc886712a2130c42087bf07ae428c54c4e65993a2322726c059081e0e4c2bb88dd0eae1f043d48c851af632bc87e86070a0a060c1e182b3132e1a0c342884124aa006400b8f9d12c208447664997a44a1fd446445f984da016446e8c4d0f0e12cc2c18d8b0eae003c2fc8ae715562a14669899715f244645374997950a294c4f18e6515324a2c1bb90a3062244f43e1886112ce39322fcc05911ba31341368d8b001e1e1c25987c11af632bc2fc860707861a0c3428841207605bc00a8fcd0032005c7ce8af913463a54860484180b223742088303208e110c2238e8f026a2eea2fccd7b0c0e15dc91287f5109234ba259c05911ba4324136805911ba31345768ae315b6160c6c588a70eae003c3c39157081e265c1eb92d316062d642238841106e213418488c923da12cc2fc851e932f2b8c5408a4513b6292c54a920306ee08448518e2b215e1f2c47d805b132e25a423e8453089e2e0c4038730a2af2a0446e8c4d15da2b6c5538e81152a2be4535911986f646ba864c67b248141ee39a85b516f616ec830c3190636044c57f4f59802e00644cd43e5a2ae2c6c3f683e51999334e3e289fc8b1335ec6428caf0f821ea401585050786060c15983b918da09ec4b9879d0b121e7a4a8c5f312a10d6639a835910c127568aa8aec907f4a1c00c8cd287eb2aac66d8aba84db016440583f513aa20f4420883f0faa38bc3eb8f3b04da103c65b915f10ce034a79dc67b0c660bd60ed86be84db016442481710f7e1d5c79d86590d063d647e68411118a411c432927904da0f0c4488a1f15ce2b7c55d8a9919f60444854426d8886111c953818504da180c3d582f49f9b3f3467e50478aee434c9078bbaa0330e242244fcda0761bd47814f598322065c22384111eb13cee42490c9118623242088f3b160a3d6681d8ec70dea33f279dc18b0c0a13b467e8f33802e41824fcc63913f132c601788671b312cc620a8d55011127e62bb85ff02b6498c69749d587ea27543c38b3093ab016440588dd109240646588bab0aee029c1fa89f913aa2c143c384c31e6633f2261cdef09861692799c01520763c0c7ce899b1d030f247964d2f8aee17fc91685ac93f3016446e8d2f1016212480c8bab0c0e18e488f91e50f0e155c4fc85f11d0240ec67e8d271e0527e642488c907f2104493489f899631e1c6584d2f80d601b47194cc59e763d624eac6e909de2752658c3f500b22cc461c880b11ba212480c8cb12286331476488c507f210444fc4cc591ba38cc8a1880b10924064431886510ce1edc813829f2502232418180890cb2434c066810501923abc67d8d2e9963202c46e8849203240746628557196223141fc8411003227e2658c06d00d2195c431886519620a3c277903b1e06411c00a927c96630164405840f196e2cc443188670f6a3ccc27383db01a53d6658d8b909e7701a4405886320f60af46664cc59016)) (q (ReplayFast.packedGroup 6 0x3d144cd5257a4ae12f2681c4111a05495e61c9257153a4ab462f89c114bd495e4e092f3241e495a979c6590d061a1497790f319ee4b1a978cc3919f94bbe438841125d94b1e00a8019258d4bb646a92e590322312963c017004142a63c185d51b053fd67a590a8897b06cc8d78ae5258e4b9436386cf15d62b743e988f3155217647fa8af107920c4455c92dd14da03747da833706762a0c1b3820506161c8c13c84bd10b14bae1828227198d4b960d98aa90622118296cc7d311b6202c96bc561109d4b1e0d98f5395723d4c5544bdf8aba2f7a941c0df0c3e163a92fc0df0b1d3d4e5698f751ea62bc248fc029123d3cee42d8f3a887f1ffc21f4e83907a3a0a8e5c693184d226e44d8dd29f831de47e050c587d643128bfc56722fd00ce18a8032988f239c6038da317c927d647589f5188e2e6a8c3c35f022604448e54fbd9d7e3ef24accebf12b13bb63fe8eec8bf31d742fc498182d226026dbd0fd1b6d3a0e7878e829173026c45c42e188160b8225dc32109752dd63738b749137226c8c3510180da4402862c069218941463ac8c989cd30c8482846b18d6239a286fc40b21bd1a8e03686a293a301b44e852318b464b1a8dfc1c324bd41d636791be9d13007c83a456b91e63a22019c56b0065265631c89949d5301a47544b3190462cc27d6c6811f59212e369884aa1b31fb49184f8d86223e32518c6db14613f1e1bb8fc6885b10b486c4ff591d63fd2743c6eb1d0d49b6474926c991323746444f2989f23ca28c5c32323153dc60488f7089b313e426c510790ea441a52ac6db14a93d461908f50a22b06c488a50e188ca4382787c2c91e1d331e1c48cc69ebb1f6c7ae525b91561cac66c52558d9e1d6475c913b170631b46c4922d8ff6091490651fb8cc23792627c7d3189d47d689d87d121514646055929a9e4f362c4304d81892e36026f3ca8f14ba043c79341b3987206ca0ead125045209d20d9d1af03aa0e040d988f11bcd325e2b88c96a24b088c8925189845243ec38f8485231106ce8d781b303aa0e045bf8b81245a218c8fd8be70cae146438d47a5a586349a0eac1b324aa46bc0ea86d90dba1f4c627871b0b9e158482c928f2321075606481d525062a920eac8f1235e1b648fa81d50192496c5498a6907fe1e9292dd1af0db247d447881d524b6159406492d716f62a5296bc565235e1b641ff87a525972dec535525b9516455c6bc8a6083ab2af454d8a710b9e15840ea8c5ea4ab49548d792cb15ea35fc92d923ea59723bc4388edf1d9232c2736c5d51cd9495e9468abca4ab06cc8d79255256a495c5528acf182e2ba295ac6dd0fa61c6c92d928f1f7e297c54e92b3a55a4824953cc5d15114a3e4778f83061612e442c528d982e2ac292bc0c924ae4a0e9048b7b154d495e8d781b324aa495c92dc5d500bd495e7df88ef175e0c2c1c5886310ca49a42fe85ff185e2d6448b844b0e3606245f3525591de21c476f8c8911063b24209838d00323b1c00b801521e62e5462f802084eb09e413a830104ad480e3f4871aa3eb173c6c151ada35a1e9c3dd46d991e2174c36c41b3836635f64768d7c9c9b216442b87d91051379e2e7888896ff23646f341b3836621c446a8b4f1dbe3b2472641b3836648b45bf836707160e348fa920315aa2b345508a8f188a29ea901d20324aa187492b4b7f836648b45bf8acd15622a845678a8f0d8e483e2b28ee496ff06cc9168b7f154a2b9c55a8ad925862a4c18890a496ff46bc4778889036648b45bf88650bfe17f4064925b0baa2d64941920f1575496e477888924b617541858b59185e112c224818903760fdc07d82c504e12dfe8d78b7ea507187455e920306163704224522d91de46bc5c0838110ca22242ff85fd251a4a0c916528d81fa1084941d17d09ce14442ae84df109e2164173882881fb02f40c380fca45b108409b922d037611120d9c8ef03654a063ad87a8a4fb182c5435263861a217c59b834a8367181c0d983810716498a93bc75b1ad106ce8d781b3061649a6685927d0cad342e28e9268836746bc303925b235e220c43388651a1647ec32b851d0a1e1454302884f10b20b9c414808f245a05ac00d81b29a1746bc685830b071649dc93ec1970322112a93bce2f0cae49a628a88589a1746bc685860724b6498e1c69256a4b722242ea9257a4063efc9048a8918ba297a92ac0c9241f348456f52039f7e2a72685d1af0e1a2e041c0886310ca222468585d5009e47ec7178657084a450c2ae8740a3f70fac0ca8420a3eb3efc5525163a2c622828f9c2ef04ad47b62bb862d0b8a16928f2d17d063e11128f0c0bb14393d6600a8f58a35f1e0c00751a383e6010a8abc3ff1539454618b8aa2a27b3c4c54d5119a3e22b82884cab70fee2af2874c2c1058a111a864c369152d43061b78360a0f7037c87450478822104c7cd4c3391a630ca7f3c50523f53f3654886c715253eb646f91089be320846f84f9d85762c3a79dc6d10da623e457f8fad0b7128362768a0c9d63495c4474e4d85e638ce2098d85a07605bc00c8017002a00844cd83171a4315947604145836a06fc0a24d1b86fa08741a84cd382261ab2662c37d24ed2c962738b24996310442098cfc991b0c14220400f8ef2003a626c8cf1899322640c84111191321620b8087097f15fc25f4c4f8dba3f9a5a5cdef053d) (ReplayFast.packedGroup 6 0x1d44656874aa4af150c29f874a836706cc8ef421b8a7e13120d9c06d0c5e45da065c0cb0366032c2e7827d13821e0c2b0838124ae19e46be842704354c4607e83be934723c42e790830db2268a10dc5cf11e21df4440886710c6420c10d915f22360ee40b08a0900de4adc3cb53018e3a1c6c111822b091e4c02985c6cf0f392fa61948be8a5df373c5f352bb90ce218c14d8dbaa56b0b1c119511b90ca446c2ff52358e760a5c146923501110bee17d9258a51f1b7414a87dd0f754a16901871b0a2201ba040c30f010149a68e89176a3d33fdc0b384bf1bda021a7fbc08d011e3fda8f2c0fd069d44268848ab4a2c7276c50b8a4b1625437e4e98a0f14862c4a69bc38b11de34da76fc25704ed39c6047808d02ce021c06182a10a1e17ba44dc8e51136028a6f3c6e10141355e94283be99c31f0454a4c4f912622444ea87c123ad2c66180827693b308cc13a48f581ba04aa3f8c05b12d211fa352c6051aae17fa1d2cb191ce10b4e95a83b2819721e423080cb074a0c846c383d705a6103c67092e707710b4e1d2838110f2118419083d7069623bc86f8d8701960b4c28683bf138203f2286c8f525cd0b4e1c0832107ae0d2c6c389c10f0603f45c083bf10c6219416992e6874b30e4477887908c20e944388edf25de3b248b1907b19fa499430e8c5f138247a21d2c0cb18720e9428642d3987223bc18587850716340c93482d322ee17fc03487d907b2059c7dc844b017e32fc0ef450d956a2a4c56c8ae72586159418790b4874b21e423083a501fe2a2c53b8369061e270428643a5819615941d28a8f21e22b321d2c0cb18724a3c1d286c70aca27046898de715350e9630e8a9118be270453340cb90f211843f886a51b0e0f5c1c0822304561ddc04188ef16fe218c86f80cb09764c040b487e718961c6c4278489011620a2065c777111208ac1118c4f23ca1f4c06584b9109e1fd44ec8cc313de0e9493249d9936a0e9495d46a58fe221e4230877711de1a944388edf25de458c5bf8ec920f60e3467e926513b243ca352c7f110f21184352930b156a2ac455b91fb15794c2e2b2930b159e2a3c568930f861e2dea985d28f2616275c5098a4715262ba45718cc3261b36ac21f530ba51e1ddc9858a9b23f62a52985c565061e431c5c5528f8aca479c65292fc8d4b1ddc3f886dd189e47943e984751f721c749478a091b7a12148af843326164c344dc92c70d4a0082986d2650d4a27ba985ccfd13ca1a9620686a4a51f1ddc94740cb8912032c2db4ce190e223546705309863623f2387c3210dd60a7498481b9101a005c0b383bf0e1e432a4c0c11319f50e960b4857f0642023c9858981068e10cc71883a4930305a42bf80cd1cf62602985c0e9022a0332984c80f053606e21d2c1690afe0c848bb84bf0c0a0e9c27383a49b7b1f9c6de53078dba0c8411185f6a60701a41158b5ca603432c037816109754b962ae84c8a2530c848659129069608ac079806ea5ab1c84053871ca56b17d41de5243a0a60a82914c49b25a947a643883ab11aa3b2483d90f2a2c721c48b151e58eee25da8b1c3ab11aa3b24781907b8d0a3db620b88c69dbf21c41d588d51d923db496386851dbd072e0e586989ce339c444e4b31882e41ea017cb31065205a4017507b82ce37b40468685190a3fde27780c29663208c14d8b310dd213bc3de4f6d882a47a2136c8e104da028a7b0c8af11560fe43fa8d549ea741ec19a42d389da0b4c2124c07957a2b5c57a8e75197512f6089922883674ad40d94461897a11845798aa923ba34e2230c4bd155211845728c070d9e3d4c5754b8b8c3a2e2c4dc4f5391ba202c62788491ec23e6a603cab919b62aa2230cae5062e2b743638460972323745c88ec91b1a411c9724b9191ba231c7649046966f233c6038b1b22c62e424bbc6dd1ed912f625e92430d8a216c42e8ff712ee2b3c55a921515ce42d44dc8cbb15b211d43df87770e3525de25e8f5324863fdc36281b30d8e1b3c907897715be2bb41c0930092ef12f49218f53241e1b1c0d9865912ee2a8455691e5154525de25e92431ea64c0c90786c710b64c1c0d986590702020c4bb861d25f60f0c59b8420a60f2b84982cc1715994c0e90786c707021b140d9920b15664c063e98c4f0eee1c6c347848f038645f400952f99ef22ba2921cf5303664be492151e591de0e043bb80831112218c8fd8cc3115e2a9c3fa83f90fa6479497fc4b90e35490e90486591382490a8f2c77711de0e045c0884f10ce1f9c8f28be6a5f3336c97c52fd938229ba97dc61d11254be69078abd03664bce32c9157115d483e1c0878316fd3d4e0d98a8925e61a0c34292ef1e051e964308d0524c512f625e87a515722b945548f530cfa19e433d8f9b00b2483c36386cf15ba2bac97bc8f306061f4c40788509ec3208c46e83030fa63d827a9c7a51ea5420e1c59082a5eb173c3be897592ea22023d2c4bd0f4a4ad633c89c10f06495e2e785611f06268e027913092eb25d444447a5897a495c7fb89a3154a1e9457349a3865a1b1c36789a31fee4bd45518aa70eee4ad297ac9a3065a4bce3c18fbf1a0723bc1c5830b1b721a3c0e1892093471b1c43886830d0a23644d18d029fef1fc47fb8d8a93471a14341865925de005400c801725e633dc4d14d03a416340c96352f391aa21c400a8019002e))) (q (q (ReplayFast.packedGroup 6 0x104442888c51e1e219c2238443019a04bc747498b8956214a09fc4c31e4612343418685026a005440c916f0d7646e409f815f00de0bf446e885709724b2235dc76d001d130e3418685026a005440c916f0aee130c31c911f05fa4c9446e8411001e2144787844722b23a3a261c6830d0a04d400a8819003a45bc2bb813f264a2374181800f1bd613cc35d413f803a4524279855d0a2237ba09ac6850d0631348b7813f08ea124424181351b1a02fc67e80171cce3d64022875906870a2c0b74135827e123424181350d0a1a0c0448323268248c41a1911f044249321a1c6830d0a1234241808926823c8c2488c4d237239cc9649067097237ba09fc1350d0a1a0c8b78c95027e4c7c93280bf002e011498e89a912ba2584145800f0992157403793350d061a140b78af921e6313467e916f1b1a19647ac83731af6181c0e4428b9022093e3b68650827f04d464a868515f2077c09f911f05fa237420883e9088d04fe09a8c950d0a2be40ef8bbb11ba0c0c20884490686111a09ac6850d0631348b7813508ea12441278d8d19fa399c7ac87570eb204fc0b7424f826a120c248916f189a2064044824f0c0e447c17e828b264a23742088d11001e362c42887bf09862a5c56e8a831a2a2b92261c88f2655093e40c81351e4612342488c4d22de4c9446e83030822003c42b88c510a212e443387f3256e4b2209ac6850d061964626916f0aee04d46c6931f24ca33f400b89a9008a4c741278f590ef213242a6855d09e61a54303860321ca061c5dd424f802e4c740228f030d921f04851898b0f0e13242a688910786130c34e81c711ba0c2c6314135903245bc2bb934d0c72447c2f882fd049e003c46e841110a23c3c22184471d1e04ec09a85aa849f4cf41275007945e401c515424f88e603641278088a69b43945dd88dd0606104486944af81f62d44257875497b32b7c5ec8ae6a2b3172c8ac4cb394de2a641bc8cb2a697023c2768d3ca2d71e048b5534995ce2a4c37a8aa488b30db41b98a5c839315dc2d28bbb0b96033c8798ca51d2e426c2b884590b6a12740e48b38a68f1d9c36d9202a4eb14fc23586a49c7f0e2471f416b80d6138c043816a990715dc6419274a68b218c46341198b96006c08c5343882e059c829532da65a2a929a0d0cb052d13fe28284ff0d294cfe57686c915bd11ce251847283fb1b140fe8d8aa67b1b943738088a1cb15dc2d290e517754cee208882311912cc65988f9aa67309b472f4d5f88ce17f42ff84e702b638bc6af52758aee49d42ff533791a6192a950c27b25414a7e94f83a0a01f171c807533584561fa43914c2ba2de2e4443388dd1912103c4648817185533b6183822504f1267e2a68cec863b267c4034139863a237462685770bfe232440b89971a5e2eec2d2815b1fa204e4512533381ee0d42998c30704f20b1c4294297864e005c14b91f707714cbe1c190faa65b2a4c1e48ae6a6572b7c54c90a3150905960b286a4a653104c0815327860a110413482caa64b237468144c189822a82991caeb15ba1f0457853218642328c1ef82bb077d321643888d51da5167e4088b4e823315dc00e832902d2321408c873b0b3e033298fc6830d0a006298ec015003200fa98cc6dd1f51456607585aaa1830c5c0878241218140fe3418bd09a0710448ac4b858efa2e125d0c76b027d1f8e92b846b26250eae0658873005a0eac46a907a875700b406588730ed623541d58ec9027f2044895402d819604fc01686e50dce1b8c3f1816703864c6a3f1c0cb005a1b9c09f8873014234dc3478e6304a244e2050c433019500b609f8659019621cc3b588ef248640fc0e1802d10da2e8444187e3071a1fd44559222805b04fc81f867d01961dac68181c302ce023443980a1101237b401640a1819640fc046813f0cfa059c0e1876b1a064c6443980a126370234043832907814c663b58873003e09442518750a07f032c439813f0ed6490c477903f0d1d31266248016a07f490c98c8017207d4c6640a8303187a37ac3579258a62f094491052438a8a15243a5521189c6180a1e0d243078140fe33e9161002a3a2277ac2e705c61d32738c2e905da1d3269aca9113df35e45334841953635e453844df9dea2af209fc0cb027e10ce476909484db0a543ec87b6827f032c136813f10d21b9c37189ef02d21cec21886050e1a024426f8432886305a4420873a827f032c3b588731a6a3124218808f027d38263a388529a6b032c3b58873174210c440992570e9618142538caa886310c406588730ed610345a844338cae0a840cb84329083210469a4ba18afa15fc7444b51a62603ec5a8874c886309b425f80cb0ed621cc4f78431011e024409fc813027d27be37286e70db61a344f7802113ca425c4cd443184da12fc065876b10e623bc5d083271892005c0b383bb11060e34218903e974309b425f80cb0ed621cc5d08e890afa38243868e7109464c4a744c043008a1d42704c5fd0bfe059c989846b00892e8625f91e91d12202471781031c1205849088ba0a3ab020453251cf91ca028a8d0c30f15213a2625f91e9103e006400b80451a9746845164b4389463a223f1c74d049e07ec8ea912a85a718ec8ad8b1b0c7a2c1c14a82d28fc31f8c4368d4b0fc2139c45191cf0c011f8e437836516861f8c451531595662b848ed8f88a627) (ReplayFast.packedGroup 6 0xc5c55344c38986218484b915087eb2bb457386cf07e912fe01791af05fa035455d8ab7156a482c54e84bf1566051c28685f914ed1436185837d172e449412b414781aa0c5c46e8a8b259a0f2437a85f90f7e218453b912f11262dac2b18607040a17f40a38722897f035454e831711ba0bf401787c10bf2218453b888f11221bd42b1830b0c0e0f0c54585fd0bfe2ffc617899687e703540178c391046266420784bf05fa2cf45d0800f11ba231c464886310ca205c60f850d07e61c6a286c40f11ba23243fa88c710ce219406a8bbb07ae2c0c1dc81610a1a47aa60fc0d5122e18142fe81611a112eee30e85651b16333c4308bbb11260cc454a4bbb90c248948d04ba1881e0bf401788dd118e2324432881715f2499259ec40f05fa00bc46e88c71192219440b8cfd15f3059c88d86a509c618124ccc40f156a482c07f8a7711ba1d747324985862e336436a86d71126223c7f6828b07961f1c2d1483f8d921c5a2d1c90f18da23f42d18111206d208e01787f390ea35b2341c16112a1153e2a786828f5b0aec1504589893a16223a0cacf0d9e130a38bc30f19b11a160b384171196219488d863b0bfd1a0e3318cfb033e1a722f9c03d007227822d1cd891622044485b45898cbe3e22261ccdb1541046600a8019002e40ec7ac8f030aca04644d444bd86e229fa218c7d30dba307a20cc56517162a847778ad087ef0c5c85a43f397ce1f9c0b0911a85fb00bc644429796ba089c037428b8cc6420209cc1f9046500be06a86830d0a00bc09c8ba1019507263b286db262504e63428683005e005c98f801524ca035432c8139039233f45ca80d5258e005c00a8045007e003c2b2858d08ea3bdc26441c9805e1a0c342813902de3634932888b01aa1a0c34292c7002e4c7c00a896112ba00d42b28659166e3c0c1b6830f250633ec088811308323d643ac8eb924aa47d209cc02f027104fe05f828a82731a14341931f017e005c00a8045051500be09f802f10e24bb406a80cb0dc621c434286830ee22d42017c139027e4c946198823059a19642b2802f11ba0c0c00788570a9a3e2467d8ffd0d2a18740e441358c3a15946b58ccf1f1233ec7fe86950d32149409a402f827204fc0179325059a196456789cf147e2a8418b821b8aca21843698f89097a33ea09cc0d5027e30cc55d932515621044411865911ba0c0c007885110ae1efc2a6813883fb23f44cc413f81aa04fc06588d91a0504fe99280d508220b3432c8c3910322374181800f10a2215c3df854d027e07f456889d50d29063e221844922be45f4164818f07ed07f62b28bb519f63ff47c49279039204e4567906116f507262b28ae715aa127434a869d194a044c30f8bce827f2ac455d813991221a741e18efe826b067c08f8bce825f1d642c441198d923b9206ac0d50cf6236c92040d581aa202c8b786bb023218e488f8e2f11ba04d208cc12f023245bc35d80d5167a202c2bb8b050bfe357c8958f9b02de04e489a8b5911ba45f45ff88c9239a0fe4207927b062e40ea09cc57701aa2c148b7812f0232202c6af8c4d19fa005c35d912b1c76119c78188dd11920fe420783f3207644bc3df86f4825f322408cd16f0d76035440586590d061a1446e81191b1a4c7c00a9265002e25744b0812f0c72447c717813586122142097d16f0d760464405912b02de2cf42bb812f1e0644d48798373194a3a5c42f856f0ae212742da8b2916720fe41fe85b7207504be8b786bb225605bc46e812f08ea12447ac86c70eb2449c38387bf042244bc8e6412f86da44ac0e4816e8233237459e880b0aee0c0c208811910ae18e48698bbb097216a208cce2f00de0bf442840d5989a45bc2bb86bb025e046464488dd01aa1244241848d026a45f409c85fd0c0a18e488f8309185a04ec4cb9219088d035609788dd191204648b786bb0aee325457c80d50c0e447c31a830907d230b410d813f107e204420988c7088e110c4318867038e06c41be92030c0a013c0fe92750992153414b869f15a50a5e34f8acf14f617e4550421b87d20c84207934321ae111a06ac12f11ba046457c8c95191245bc35d85770bfa17fc5ac821b027e0354408829722fa408214bc55d0a22261442c84c90616013a10dcaf911ba322420783d702ce2fec8cb88c9088e1c5c027881710761d020b2c2c110a50466097916f0d7631342bb81190922123464488dd026a04e42fe86050c0e18e488f8309185a4a1c0cd87ad1092465c3fa8164827323740a389170aae30b442783090fe504d646e8c89091a124423a8c4d0aee457c615840f232e232493788170bfa181488f816706123d6467e8e6724e2453a08cc12f22de1aec6268577026a046446e813f0fea204440b81390c0e18e488f8635061220fc20988c710c6480c0cd86bb0aee05966c5816515d62b749128af082cb03240b2888f112640043df83c310b23894223416593c6294c56f8ae70eb2470c122824310c215c457f8bd8827315dc09c85fe827f23742bb88491a5e18e488f8635061230b441f413b82ca20fa08cc135025e45bc35d88dd081e046446488c7102e219c6418639223e0c241ec9343088e0a5c2218019263a077c022813b099504666268577023210c40b486050aae086a09acc89025f130c3418685026a005440c916f0d7615dc09f8639223e17cc2d182fd11ba)) (q (ReplayFast.packedGroup 6 0x1343c3855d12820874264851b0616214c13b82f104ad26a676f89998122023417f827701f611024c2c389009a2c5c26684cb03b2144c4a2d17d1db601ba4a0c389009a0c2c13b8cc703e61d1612b8091011a261220fc389009a2e741c48867069a08742108cc510c621940268267083e2c5c4a2824d0e8a1d248db8941122e02fc2a884c90a363a724a2c38910ce0d3410e8945011a095a20fc38910ce0d3410e842103ba074c20f84391bfe266412b809105e221dc0178689119126661c48867198a0d34133842108721d146f5499785e237aa4c2c4a912a3007408d4945871239b458b85d110ee095c01780910d1232224a0c389009a01048d18dfd086a09da48bc11503a637f245ac379062a034419c48998f52082c3a986c91af632bc7f3832f07a2218448785731f45212636d8d48904f337c802869508ea360229ec53d0a921b02411c0ad02fe2c32410c77d0b92433a3f0c56715951ebe1f688e5113d1d063c4838523111c360658873193d12661238941128a23e403f856f0cbe12642dc46a583fe21ac5b287b70a221ef233dcf9d228512ce11b8650853f4aac14541a18342067c1af415b850a1e7a06ac40719a5021636d8769070643ec4339312805f035404280cb005e19ec2cf4085810a00bc33d84b30d4a0244410815b053e230a352c085096600bc33d83e501aa4cec405800f0986212420792d91b0916263ec8e4110a11436136926888e308ac38e43e590ea35ca0adc4ed104200bc33d8b5b246e49a43028ea3195504be0a9929a82331da48274085805e19ec04284b30231021604285891f3612cc2388aa9062e03545758ab90aca0f945bd8ae4810b00bc33d84b3010a046681f91af0d49021609784b30b1200bc04283f50826075c08c836706e211241858a8082330fd40178aa71f5a21d457183170cf60464540824106c24b7474f411987ea00bc7d6886503ae104c06a8ab70cf60c2c60082fd152a29ac62f86070ac227e2042c12f07ca162425980850231051e1138b5c810b0354017870d10ca1ebc431814710921fd43f08741005e1ebc0eb8413010a0d9c1b88449061629fa042c88b0f5e104c01788490fea1f8418b85650cf646bc66c8d8b0a1a29fc042930323a217f42ff891702b64a12042ca13148e275c445934915264cb43e38bf301091436185850d05fa2a4c996808114d11f868d78aa50d9e00bc33d8cd9019248942b08aa313f24c0c8e847af805e19ec00c801702d5051e8d780d5153a4b1c42487f501aa2ad4905802f0cf617e49128a77156614340a3470d8e1a3eb481d816f0e830c5c745470d9f5a4b1a1f2c4b307c904be09784b30b1211c41fa903f0e19153e1eb91eb0f5a0ee2097c4b307ca1c34259802f0cf61624238840f11921fd4463886510c6046406a83e50032005400b800f13ba2584963856502de1b3c2ec8b7b025e153c1878f590f7e4c04781470d805e19ec00786a58ab23b2440b884f10ae219416191d10d7e17f42ff818512a11a0e3e387c9121d153e017867b1d610fd600c8015002e26a2042c3111dca0cdc06b8084823312cc08c80d507ca0fd42c484b302320f94017867b001e11c467e85591d92205c42b884f10ca0b0c8e885fd0d0617fa238c02f0cf6105c0b3907b2236219431785fe87cb00bc33d8d62823311c42a78589005e03541f2909f197a2cdc08c92c688e300bc33d854f118e18c40dd9217168a11c22c4c02f0cf612cc2c491af103223241728dc68b1321d441388c28a9f2194017867b0c6236ca259c8db005d0bf60e99018805f035417e80cb005e167a230ce39258105ae00a86a51a7a00540b584f287e71fa442943a58db61d8c3a542fd805e03541f983a50966118443a881b1186153c1f983a5005e035425984610dc60bf42c446859ea616322a7c4ed0dc62d5c5068e5d119a1d32259c4b307e600bc17e83a5104235d414fc4ed10c6219450687bd2696006c14f44bd82a607941d044b381aa00bc17e83f3074a12cc25e86dd0b121a148d7870d0e82153c1fc84132076005c932931d062e3dd493d8ec7239a0df40ea4741805e32c4261470d8dba2b3c5c58ae68d0b4b1c20984c28b1321d4510881b265112f606a83a505fa12f4719854f805e0fcc261c8dd253112fe18b8ec0897b0fcc17e802f10ea288440d86e3265110660fd8250874b0fcc17e802f01aa12fc1d28b31104213b45ad923724721814386816102d201bc26189cc874b0e9420c8f9b1fee105c25e868489871ba459244bf881e0fcc25f886310ca219c26188211be22c147878b2501a5130e25f84b3005e0fcc06a82fd101647a467e886710ca218c6dd829522ee3ccc5928656897f00bc1f9880b119510661d288210832230a25ec1671bda0b4c04387af17d10b4e16987e0874b219443383a506ca22d48b844b389660fca20cc4ed16b648dc20c44b3805e12ca20cd23906ca226414a87b887e7035401783f308321fcc230441987e60bf4017840f1722237443288c9102e2be47cd43f390460fcc8d78c3901aa0bf42ec84bf0aca0fd426184bd15c62a9c18b8cd90d8a106226cccbf198e07cc12b44bd8aca1d045da89b90c3a47fc2f98ccf111e224c3e387c902fe23ec02d897f12f612f43678b7b0b12153c18784d915fa450414087fb0f4112f630e8565154a4cb44c2850d0979130e6c588610986) (ReplayFast.packedGroup 6 0xda41878c06983b467400c8015002e261c1ff91cd06d20c3c60e8c0790e6301a60ec017003200540108987239a0da418788ef008a30740e4876b1336220c108838d168243ca60ed19d07fe47341b4830f180f2c9c0b74be98b9e2fa2508c82114212fa63c1905a978b156c72c44c78ac2131a5ddc6d911e23f441c0888897431d9c3284b9d82220d5c8014b9790f2229c00a8019002e011405f824f10ed07ae4748e1c806700cc33988aa806703541fa830f17220db400a8017003225844ae803500660d841ae8111080a2bf447c86d710c216cc455403381aa0fd41878b9106da219c00a8017003225844ae803503d6216c36b8b2115fa23e408886ad0c160fe44c383c1029202e401980cf01a2008487988ab0cd619844bc92650b8e40220f5cb9110c215b40f58afd080a40dc2d988b0972315bc36a886083d7251c4308c870ae207ac47c4b6596060f5c0b6911500d6061c5fd84f119464b9c3e987b4967b330c3308e19114e005400b801912c2257401a887910ee1c94856802120d243cc6528e970ade14cc4818971093d2cde3498015002e00644b0895d006a00845ca92e29663065c32a45138a26146435f4b25957a187457a4b19862e2aaa586c04f099d2c1642f8379066d2be6433886306fa43ea4fcc86710ca03e488849dd87da1f9471e49cd8a8e13324dcc8f10b9e420a4d4c579091616b47878720932f1d7c3d4496f86fa476208aca3b005e295a056c567036e223c2c682b702fe141c636890100b624a44b48993015a03841988997022a2182056c00b015a25ba4cbc58d0a0e3d2c0808b10930b002c055917f203e14b426d49418b8a402248bc7bf1be90a06140839c919717942f38fbd0465209e7498af48f6315945584745a55600bc26c46979d5625b41b1460f9cea2bd22aacac115921f0456244d98aca3732236cef5187910e63b588731701072643983a5102607221dbc3e1076d0ea633c85550d7108ce447889309fa05d48a041cb8f6201ba0dfc237184905164778bc48277183c0e541319a1a2b2456a86091575045684386d50f9d040682183130f9e039e36b8860818311ac92b84f2810b128c24284c8808701341c48a0d00820c2c8dd8cc7049602fc0e98043010a01a416382bb058a089c993844b028a06fc206841311d223cc2e5813d0202030483680e70e8e12c499840e7803a195c0e183f9099220e40738d77180e04ec7db40e787f2218c3db91bf1f6e301a042c04d00820c2c1c491bb198e092c02181d300de08cc04291a30946121426480e705fa112c0df81930279039e4218848810b0e240738916808701ac036855d0466123c5f38e09099101061c4804d00821d140218775141a46cc098806f061646ec6638085017e074c09e80e9022a128c8d140858aba154440989b880870214021414391a6104c222408587da1d1404285cb0ba20e24185878718722f6c1d491050a2a193a021c3890286033c02183250f0e0c2c65f84390695010e3c38042883f2aec56486091839010e1c48143019e013426c821d173a010c04285d100820e240a180cf1bfa074c20f84d904ce1a5c3a28945009a172c13a82f11cc604542ae885308da11ac3df851d0bfa209c686888e8d2f02142e8827501220bc41778689119510e60a180cf09b2099c02083891bfa1d144a28439132e09d226cc041071237f41a88435198d050e04285cb0ba217541c4804d0286125c25b84b113520c2c65f823709b223746cb827489b3136455c8af119822b4a26cc4d91566368455a44d98aca13642c793150eb24b0a26cc58f262a2f5c96141438e8a1a5c0a1809109b11d16020838901e607646fe4697811a13663c382ff861609d61c484d882870e24026814301d200544a282ff0f0e09dc656855d1399050e3c3804d07121a5c08ac389009a33b40378389009a0c2c2ae8cbf0992120402140858712013408a874504ea250413a8745008238fc0e9804d0712050c07b8775010a283400c8cca92831e1c89884cb0a2633b403742758f0e010471f804d0712050c07481150e8a074c34b8045094644c413a8225106715740374745808201341c4814301d21e1c1c4804d0616155c13b8cc7099a07cc25080428d2f087441980168d1f1284344c689005e1a3a098c225060a1e1c663412d8a3a193a08ac38901e6076458b40418f0e04540208389009a04b404781d303aa1a5c098801f19e504c60208389025a074c58b8115009a06fc13a834717f504b608a8389009a04b4098811b0036095c5ce41318082261408a8389009a0bfc6638277043a1d1208ac041071201343ba8a0d022a345c2528985025b03a408d41158eea0e2402691b3008204540df81d3010e2c5c25180f3099a132c289917d191a01ba020c389009a25043ba91b3025a023c098917d008227e2096c04d071225043ba8a0d025a172c68b8af90eea283468b84a513ba046c00e84950aae132257cc9410eea01340208550941b093458c49f9822a021c25192e4826304b44a08775083e0e2402691b302620d444cc8d17022a06fc043918f0882128c13387508aa312942a884c8808304b44a08775071201348d984810a36010448b830b23363a724eec8c1091e1aca4e6c4c91373146c429482795762b5456486090cb6209a4d4c78103a925060988389009a0c2c3c38cbf198e07cc4d4917d0712)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dbc2b8856f007e19d42d892be807f1c940fe8b9f002a005c00c856d12f201648ce8045007e0f849328e190032005c00a872503fa2e7c2b6897900b23e6c8ce895d12c204f48e6875d10b63dbc2b8856f1156200c1cc83f50ac600d448d8c1111fa1a842e590f306f64a42350c045007e132c98c8475133608247d543e18b86416a1ccc1fd233a04f48e68b9f1f360cae3ae8d6883fb00bc51e856d0032005c00a8b9f1f360cac4cd86c7073233f443088a7027a47344ae803507c24a047d586c70eba0dc41208b5506360c648578bd70a66113c0fe880687c3006400b8015173e3e6c195899b0d8e00bc51e839919fa218409e91cd148a1d744b0895d006a081410483e10042006400a8017062e261c1878f03061a00bc60f83d721e90f863098067217a163423c87011046225a1ccc019002e0054195899b173e3e6c09e91cd07323c0c1bb830f0422345419a87bf078633321ccc019002e0054648432b8032005c00a839913ca0f8419583e31a850cae00b8019002a0cac010802f147a159c09e86a124ca18242c6847507322794781830f16f60fd43ed86dd13221c84278806d045926463ed86dd1fb91a861f08017003200541cc911313c90f860178a3d0032005400b89870732279419580210ace0c5c43088d30d8a1b3c62183f50fb62e1c1f7904887332e7c7cd813d239a005c00c8015065600840178a3d0ace25844ae80350c26019c0db888f0b1a05fc15b850711f60f844c3837104823aac1cc91c122fe14b42f343e1802e006400a832b004200bc51e81b700ce05fc309888f056e25744b085670b1a141c489899118da24ac48786ef006a0e4c22d845118b62dec3e7432b8656006400a8017130e2e7c7cd802f147a04f48e6896112ba00d41d7c37104823aac1fd83fd062e2de489685f886570ebc19543c184820dc43ae873310ba0d841ae81ab0da21cdc7f2810f02222bfc5888ffb1f950ebe36e802f027a006400b80150fa6202c50287b704da1c84116840f16c90cae0178a3d07ea1b3c207914b04dd0bfe3b486db0ea109de105857310c109be00c8017002a3c0c7a883c102da01a41f08df6827b09dc93282ff233a198400c8017002a04f4195898719de266c1968f5107ae09bc13b926505fe46746488cfd06fa22bc59b83f91d36077c5fd432b84ee499417f8c17233909be020813d973e3e6c781836d1e0609dc93282ff233a006400b801512c2257401a86a112f20c3c09e8d9d182e261c13783d907ba457c1e18cfd09ee0cd404088911c4200843df82b518da0cac1fa843f115a22ac20286651b110cae88f857709ce397c3018659075e22ac3fa87b885771984932426f9e0604f4137827724ca0bfc661919c84df0bfc8ce80170032005402280bf0fea09bc1fa87f7185605ba137c27724ca2e7c7cd82ff233a0c3c70d8019002a005c3508c17130e25e46ce804512c200fc4ae8035017e2ca41fc830b09ba30e40b7805919fa20041398c071c4236241028021066a0f3c63684f70126034c7ac886b0fa62f8209ecf03061e005400b8019007e345c05f90f305760e241e18335066e0814067826f086a04f215dc0170032005415d89e51e06005400b80190d4230e44bc42bb84ee499417f919d1b820bfc8ce827724ca006400b80150576305c4c342bb865643cc1c48019002e005401f80bf077227641508305057609ba4ecc78b002e006400a832b21e60e2478186a112f20bfc8ce8277173e00fc1dc80d3052a13dc2738b950dba1a3402c89d8972b0a549328019002e00545ca86891cbd2e5618785a71c4225844ae803500422e5465d88930f7e0f3c3da85290fea2c82195c015002e006478186a112f209dc93282ff233a25844ae803510d60c3419592f117a6169c20286890cc2330c09a87f5087e008499c83f48d4309dc93282ff233a006400b8015006a19745d388ab07f20b7c18785a71a72261c69f90f3071230cc4f283dd0d4130ce32e860d1c420d0e7a48bcf0d310bfe05f80170032005402282ff0685307e00c8017002a0c3c18b8f031752261a17fc277183e43cc3c382fe983f00bc51e8d3f24c90bfe39282fe8e2315843c384cc84ef1e1c1858711233a02fc46f801700320054022803f04ee09cc1be85610992216438c92b4973b0c2c3c38dc88e23229c00b8019002a011401f80bf183e1c445ce87750ca225e43fa88ab0cb20c2c47985612172490442c851b09291c4601f830b11e615843c3827704e639343884c1f8f02307c51e866b11561fd47854c1f8f02006400b80151fe2307c01044dd8ede1372615c76f0ca12e76335856d002e006400a804512c2257401a80bf1772308c4558d4d03561fd416f865115fa1da45ce899a983f0c2c603c019002e005401f80bf04ee09cc1b3837d071208147818d5b21e52e7e5cf88710f062e04781802f147a005c00c8015008a00fc5f4916f138249946158020973f1e0c05f8019002e005401f8b9f180e3c0c1c088ef1112467421c804517d227042e4926521e6032c26c866119492e7e3c28b9e980f301c60f802d147a005c00c80150042011401f8be913824994615cef121e5307e8e6801700320054022803f183a21cc0b787830b92132c41084751ade266a60ec5c90289301e8e6919d11de005c00c8015130e0ffc60e8c071da235e48794c078032005400b898707fe) (q (ReplayFast.packedGroup 6 0x44da139c51108e506e637188090e6e2b5c22782730f7e1f547178af503722ab46fa86f51122223c5658a9b07862c941858bff06fa110c74d8c9503a2293443384ae837309cc22787370ede202418587d722be1f5457a8e2f0f7e2b5c3718df51596058429c8c2f0f56010c0dc83bd07f2210229ccaf51bea2b2c26e8607164a15dc30144dd911e2bd2227c8e90e6e2b5c57982730f7e38bc3ec844f10ca219c57a8df515961374592888e89bb1dbc185895d223e26545388373021e14e42418961198a16a454d84ad184a08dc26e496181f203bc0c98a9b108226d437a83f91bc62ab229ccc951536210437a83f912c1113e3b788090dc61d2c24b854f046e2bcc2db896484e71dbc18588090dc62bcc4298273046e113c3a584970a7225960218a7106e6043c70885bc889f1cdc1398237061620243b7885312ba1b8c57988670f6a14dc0218a7106e6043c1b18361089e0fe418b8acb12c3477c5564273861620243b788530dc613743db84b5095646ec139897706fa26b24aec8090dc61f5c42988238a161ed239bc8f306161cda39ec7d70abe213a39bc76f1012371a399d15f081a111a388cab90c262b1a354c81510260052350c5610d7d1a3653982411b4118de371881311ba21d41f28cb70a8248848b98b568b6f129473f454f8dc640aa286c6e31d09118646f8d02889f27a456b43e181f201ba1b2c5c31f010b7e18c831b11fa135c2f642d38ba2013438842b9a23e44d2137c20b0012429c19a817f1f2d093e47c8f5f03fb113c2c841d5870601343c08229265e44940ea8c3b10ce0c942428e8882df1e4c2f2414f807200ec612413f91560b7c457410387122eda05fc14f253502f61c088f11111011644e871b007f1464609401791c2005a01ac32107c60efc25d806900da0afc3278bea80670d2c9739310805b16942d4851b0e9d005e1f188a10066005c0178637005900ce1f1889f114214745cc832100360064792806f1cd202f4880401980d20654866401787c6227c450851d17320c8486a82bf1b4a01bc230819503ea433200ac033233a005c00c8015008a008409f816e80672e7c7cd803f19fa04f48e6803502060fd405f81b31eb200cc010816f0db6005c00c8015008a1d8c6a541b38ebe47ba019cb9f00663e6a05fc10307ea00d401f8cfd004205bc09e91cd002e006400a8045017e1fd432887570ec647bc4cd41ad8c4a05ae3e3888e820700840b786e302d62024081416b835a22ac32c88ad07f205ac00c8017002a21944338cc321ce49940d98978806b05ac010816f002e006400a81fd115a22bc3fa86590cc2308c9328979006a0fd4127868d0205093e43188650a1900d601f8cfd03fa22bc010816f115a1fd433a80170032005402280bf0ca21d5c0b58393027a47344b080350152255c3b1899b195e35ec3d48183041e0f4a0fec16b1e060f5c00c8f51173e3e6c01f8cfd004205bc00b801507f210140fe87f511561964137886310ca2cf439e83b924ca439c4bc82b907ea0a84981824e85730a54934426f807e33f40fe87f5115619641fc816b004205bc40487f5002a005c00c802102de04f4022826f0eda4222137c3f5004205bc00c8017002a21a436d826f049f48944cd41fd802a3c0c00b801907f205ac1eb8f51072600fc67e802102de01144b0895d017e19443ab81fd020646a4362868d0dc6266c1dc82a1195e35ec15481831fce3b320fec02102de005c00c8015008a02fc3288f0307f210140b583d71ea22e7c7cd803f19fa219459e8b03077249940fe826f0542389c0b0806d0572029c2a784f30c5a169435485fc83fb00840b780170032005402280bf0ca23d44781829503fa28f40b68d4d00d6043c8da90f283fb25942db416b8032005c00a898707fe006400a8017130e2e7c7cd802102de04f48e6804512c200d445688af0fea1964335867512f207f4516886502d61e2c1b883171c36314a0fec02102de006400b88690dc605aa01fc019002e00540fe803f1602261a01fc015004205bc127868d07ea07f445388ad11560fe432c83651db20b4c01f926486cb196443288671db245c41b28eac85770ce419a817f056e2712127c1fd002a006400b88ad11560ffc4c383dd049e3d644fa82ba849f04f48e68b9f1f36005400c801719223c0c3648e55214507f600a8019002e00840b78045017e1fd412741ad8fea2e7c7cd80150032005c010816f008a1b8c5cb8a2c821713fc2c6405987ba07aa01fcd411479008600b8019002a2e7c7cd813d239a1d740fe919d12c2257401088ad115e200c1b8824124f60d8c02c885d06360c641ac81ad15fd00860fe919d021622ac40180170032005401f802112c2257467d83570435042e00b8019002a2e7c7cd813d239a07f48ce896112ba00d445483c0807f2e7c7cd813d239a1d740fe919d0032005c00a896112ba00d41b882410b6200fc42e830f062e0c6c18c8b551e06261c40192d321e60f8447e891b080e042c1b143e1807e2e7c7cd813d239a09043ae885d09361cd201fcb9f1f3604f48e681fd233a0dc401f8019002e00544b0895d006a218493d840507c116c65f888010a621cda1f0c5a720d63dbc48d439990ba0c4c18a88fd1822246c401873280b3217c42d875d16aa22a493d403f90b62e7c7cd813d239a1d740fe919d0032005c00a896112ba) (ReplayFast.packedGroup 6 0x4494076834a9a2306442234d0b8aca2ee2194c3270651342642d888f0b0a1c0a292cf8919be1a6434a8fa1039a1494499896b093d04d609f81349a0705ec0c186989a03022408c4cfd861e1b1c1b4875b1a3133ce03c807b1009334e2078444931321cc4c44b5183862d4262dc577223e16942d491b9091a1d3a1c7ccd3159d0e163c28c3f0b8a23b44448c3f071e0e1462d4cd39ec62b5a665c5c91f052d264358d01169133063548650996b155c2664c5b928247b4316902480230e3c2e98010987f032c5cbc8731a6d2d3e9598a5e8897112c22181b521ad2d2637286e7010d2c6e1df8d5705410bbe1778254857b0c2415e8f3492f329bc62e8aba8e1b1c3455e4919a2322d2235ac6b518b523864bc8aae91372b0c2b38ab491072b042b38ab2910329e42b38a768c9b01b4034864f24d9005e3c180168997455c55e4197811e023441440cd94ea0c445394017832e2f6c4708017186901160668086802f065c47080171062011443888c50846220a022c045032e1f543f68c411636369400b8bdb032a062c78788e1099619345c088670769193675686070c9a362c43dc4d910c1193618680c907760fe42118883111219342ea8b97248a29ac67b8ab6899701140cb87d50fda310458d8da5002e238448c84391d5a1364211838d1136032465284ca8e773c6c54844cb94ce3b8c53541e7892e12ca00bc0171a6e005c4708045032e1f543f68c4103ce132c39d87e1802a1a2440c8b4e8e772f6c0c88f0f0c93104c22344cb9b722cfa1c3c18b21d60eec0ff82a083cf065c1c3801717021f540228d8b11c222043f68da517b6064458d8c410c0e1fac2ea84d91d5a013c32492590e6600542ab88570a8e2184264830d229a079c61f44b1955a0c4454d4387802e2e044708881032e2f6c0c887ed1b4a2c6c02287d518823c3c3038f41088e0e1c42b84b11cfe3654328438787f21fd44088ead11622e5a175c7e11579005e0cb8bdb032a3c3c43383b511c2005c42b81970fda369458d84d9008a1f5462088711d5a21cc4338bdb0322062c78786070fd632d432480910a8e0efc150844b003e21ec24a84c4802f065c3f68da5163601143ea8bdb11c20bac00b40198e7629a200bc1970fda369458d84d9008a1f5462088711d5a21cc4338bdb032a062c787860711c2155c00b8cb500320e1c1a5801f009e21ec25484ca996b13644388ead10e6219c32487af8776355c2bf464d90e60c3c54946499382491c94e8ea1172e12e61ff9244802f19346ff8017248e4a741ff92451d410bae26c887310ce06440c58f0f0c0e11d461f8557003e111c17583bf19be12e20cbc19711c2227444f8cb51a16191431d86490f5e13644388ead0786181c0228dd3061633044e09222998303244398cc115262ad456c8a47142629fc1b48685199d33066608a9114fa2a8c1b48fce998303247604cb591c2304e5cd889e832f238444e889f17362384441842f1a15011647087770fca065c0228863110610bc44f40458fca1ddc4708044807f00fc44e44b9953a482c64941978fca1ddc470885918261f943bb88e110b2218c440889d113e342c0cb806f09720b146c74c139896304a171c2f105c621424a4c87111b232d2296c52d050a253c4a4807f0ce23ca265ec1dd11e6112a655c7791b79327e1818411089132564ee90c517b510de4298437109d324654087c114f9318e245872096cb14747878b6498b7368c1f78ebc989b07742e886c28c83190465c4c1186463042450c3ed197104b6450812d113d310e6d88661005e2a6a619c6e104590c961918325010d23466d188d081db03b40434c078cfe301a60fc5490d11235e43888d7110130461908325209211940434387870e46023cbc6dd0fa61e5a4c8cb450a322642603c68100290ca6194808697af15140e08014976f17144768974974720344078014973f3d6c7b2491990e63b4a472c321077d238e3db85430f7514463db87bd0a2213c23a0c53f0f7917362dc85bd0cb6392202fc5cd00bd1c363048aca802f005c54d870d157a1e242e488e112e91c361c585830e1a160c3c480171536238c56b8acb0c1223946ff84de802f1e241c28017155a238448c888911062ba42e488630e8a1d0425f8ae091c7238c2e7897497332a3c62f8a648c9b0eac326838b07ba374c472851d0c9e06445d14b9789be2a6a5cac63901952d961dd92b7031601ba077c0ef010d1cee0658ab518be181c8e791c480c30c3c030446788ce1cec0434b3d8db630ec38e851b22452cde18f81de945b0a7494b44019006100445642f591e60bd2502c6d11e0927962098411004127662bd8579010e21a44e2c49122d526d607c89ad8c8616a24cdd31700292656163822e81171da4045498790da367a4bcc65d1561259687e89d292c3219c1a44737881a0ee2175d02705d615fe20680148afb15fc2be808681171b6c87d40898116072c28d851d0e6e0df404487e3849608743b7830b04e11cde078857b0b59022639b8087810e022239bc08b0af2072c28d85110a731b9423942739266073a0e5c37d1d3645f40e5408b90d6219c19183250ede3a24241876f10ce0c94191886b1d1221b41398bab0ede0c2c4338325064621ac744886d06fa45f425184730e961f8c41685388113022c04480148a73112c0da818e895f19ac69c444f911e))) (q (q (ReplayFast.packedGroup 6 0x22b4712c5550fea003c4274a49813e362c72f8a49182a3a747228e2520ea2b6a744ce751c4615946c64e75a0c6443a736c8f30f7e39961858c818ac2320270fc6191c3d397e04f8e6c907723cc96e87bf107639363c78c0690771efc47981dd0cb220ec71185c71116183c45587f50ac21b0c80e906290774b7c32c87bf111620ec2aa85610ba236ec307845d8ace184c74e88ab115e04fc80f85e5034e14bc22e8e44907719644798879013e1efc445802f001e19f433c860f002a0c0c67388508f1f15846f74681802a17a62ac8e72887b3654670409f9116027c99188ef087a17a4445809f1e824c8a2f4c88b013e4c8c2f48dfd1116027c9918bcd1c4639940988c5e8bd310e4670443d9116027c2199322829f236c6cc8c071185027e3408e3b111610f4408860f0fea027c0cd8e9d1116053c2aa8b01115622b4751866507f210142f48e451c423382340c88b087a2044307809f0eda075c47987f503363a743df888b160222ac4568ea30cb2101429d86bf10b2181c184889320c64744711855500ce19bc0bf8e448a77075c479883b0abe1cca21ec76d0f7e10f471d88f325ad14563408e62887b027c3b687bf111610f4307802f11ba398c2aa884f0cb2183477b443d9116053c2aa88a70d26027c21e8e89081a17a43c7443d813e023c3b6888b1bfe0dcc0218dfc829f19743068d6b1e923a4a04fc76d1d3a1efc44586a918d214542aa853b0c1e3934751809f002a14840a78ce10aae371c89c88531cea10f45968bfc813f1aa43df876d18d238ec445853b0c1e14542aa830310a6153404f453b91ba14ec72f4e4d91161efc3b68c691c76145479085548a2b1efc3b68c69005e14547268ea29d133a8c18b83ff1c761c948478e9e9c9b222c3078e1d1a7114563df876d0d52145420580150aae3a246e34515805e1efc3b68c690a2a1e3e670814f91160db43078e3b1d3a38746618c031c3235ac09f814f1d7e391421f853315b63a5c3e685288a2b1efc3b68c690d520c841eb8b030772058428a80912272155c7268b328a2b00543448303051a48d4429851500dd17a60b38b0288bb014430c889302ea17a42f3845d0a5e1e3c26d8a171ed13a4e74e8e191d253a8633585549d3f2efc4578e9d0cce39140288fed1d423a7a751caa71d431f045514e9f942e314a74ec7cb0f8e2b6a749c13f1c893a3e35480fb0ca13a2621588529ceb0c2c3df921f1c76183432e8d6b027e1a644888e449ce7237493f482990a2315c4144e6d95b21f045714e099382317c6fe48838866362c70480cb110636548d088609c1338242e28f83009e23bc3df87830ac22fa44d18547109d399e3ab910322a5382643c888b1c1139960178c3f819610e41d58c3f1f7e232a634c8f30d5231a472f4e638826465a72fc6a9002a0c0c42840e78632039a72ac6130159321e354885284ff09fc6434e4d8616214a71dce3b159939167208adb0f9a458a720c7c90f82437a70ec6611c8137fe70e8dff1921390671d91da9c7b45f420e92669c771f045684e338ba243fa712c7c10f9a292c5898ae298ff19d463f4e23956e1f045594e1d950a37fe6ff83711c1327049914ce199c22a426ffcdff150a0dbc5374dff99220dbc6feca6b0f82299a6fbc8f322fa111422181db1be30c240374dd3980e23226e6c3171dc514ee46e8811109e14ec3f94dc78eda155c4274dc591ba20442078dc49b7b21d440887631e62237451882e3165919260eb86489b773b746d9cdef180d36c61e78e231121369648881ce9b3f1da40074d8f8a9e16244664b8583ba23cc08146f98df241ca465cb8511961dac6c78a9d10e62e044778f83151222245c48d47071a018452f4b859b1e48245c285d514be2a74465876b10e62e049534d9d8d16021a032c5c500c92e165c28a9d1b1f35844654bcd8b922f326c1c1f304592e162c18b850d26005c9564b85954210cc465c9c11196032c54f8d83248d2dc63bb8b709197232c4778b4f90422e124ffc6df010d232e4658ccb14ea17245528aa3183a09f4432838119fa2a22465c0cb153e2d3c55689c1153a297c4658d951b1e27fa6cac381212127fe62f8a8891972a84304865d0ace270c51989ff002e2aac6b58c5f11952d3e00b8c750baa2d3c2e78aa0969f21c454e86930f062e045a74d8f8c26005c555419d833a2aaa4c2c20b1ade410a0cec9c30ace18242c7889302fe1634447850714660adc636892b0bce02ac0a8819d0d3101ee2b385e70bca26140a8807b09b5360e3c1865b1542173c6c1866b155904f618585610f0e2e7442c87d50fca1fb45ed8c4105ea076c2a48f35088e0bcc09e4d8d8c4e361606d858e9b03189451cca3919bd2c4e0499051162535d633389110d3102b605680669ae70c5406b83389adf216c42f8f169adb06a40d7924a8af721748354579864a4782286c16326350ede404850c857315dc15c416d86420eda078c57902d9021e078808682bb0574043415782ae021a0b1c163010d03ae075808681d303a4043416982d2021a062c0c5010d05b62bd8086803b00740b64117803a045a00dc01b02d9046e00d811a9ac729e43098a76983703d43218c1a9abf19b44c04d5b9592196c56a4d4b8c26317a6a4c85b16a9031e06381169a7b391472d80869a5f471455a4d19964a2b5a5cfd1d1173d057e0af80869a2f) (ReplayFast.packedGroup 6 0x2ad43bb8da915621b6453084d906d62dec5b58ab7040a1e5a37bc3c9111624d44eb8ab514262b0c697889b112e1f043e587cd00220f241888ee520861b2c37b814b25363dcc76b493586221b1c43d40bf8dc6388a008c011146e02fc527893516d6332c515821114861ddc02f8a270b0245bc52b493593820dac51340bf87920c4405f80cf1c6902fe1b6893514760154028807300ea014c03880bf21be0c445b58ee70dee1bd24c7c76f225d24d60088a37079217642bb81151126181c2d481338266170c51f41338cc23afa05fc879002228dc1e48311072602fc51d81150aee1bd444987bf0c0e04cc6138d9f1f0a033c19d820525aa1c8c36e92308267004451b80bf1fe228ea05fc56d0dea1efc18888610dde27ac03a807300e201544d7805100a60f241b68b6b040a07a47988a59140a2dec3e7898f122a02fc58840119a4e160c30e8613147e28ec49a8a4f019621cc09980dd144e174c0088b71148500460088a2b06d23112099c583019601d4039807100aa014402983c906220cdc19d83671c4a289c2e9813321be08440088a2a926b0f2418889350b0e38d249ac93514560c441e486130dea1efc43c8a3b10c231f406b833b040a1bdc5218d9f19c61c8a63ec31110c21bd4039807100a231f4497894b02a607bc7c64c7d8622218402983c9127a25341b68d5c929b1bdc80949358c26045437a807300e201441e4831106ee0ffc19b92bd17f2035c2c3815310c224c44a681ee912b12442e185ab0b5e21a430388950e41073e1ba83c9206a31f412c832d1df23dfc49a8eff00ee00e41ba81cf02513bfe3498fbf17263bde0178a0688a7114c7a74ef18c32224a76fc30311e6077465e84491e1e467a6a2cabd15ea184c52b89e7144602b2295c06d00d2195222fc4550bca3e2427c845f0a5611fc6a2849e9db7332c02e4ed39cb6021a5cbcb9700b9051e88f8639028d3af602e8a8706ee2bca63bc33118ed2cae0b38b2a9adf0ddc7a5875f042241144478d6f1d7a4282768c76f001d3b267b286890bf93b1e3b3800e9d7b217c18990790b193ae6480890f126223f4228845a904f209c758c89315e93a960bd817f02553a8e07585aa9d43007c3758e88858b0b140c9806e9d3b173c05e4e5f8efa2e663e986dd0e3a2e6438d4bb78f4e02448704b999412123c2428e8894232e6455842eb8dba3d743ed91ad0e364384247848501221e9c744405d80ba0bac54d8bb708722b5c1c089c1142229c4386c0cb021e27a456542eb802e2edc17589c10b9229c455e8d1918bd01763868a9b00ba1724175c78311de25d202ece9d176e1c3454d8e5f157a2b5c06582eb138201745384e9f865221ba74ec9c110e61c3454d8bb715ae29c400b8c1d15ea2af43a2805c8e1b10e43864b4396860c92386c38115c22ba43638bb70d862b5c1c08abd0e8a032c38688611926498c1eb88ca9d27075c3994bb78f062eda0ddc1bb00352ede2e780bd0db22a6c5388a870f0623b45db92f5157a26cc5704e898f6e1eec2a184f09ccf173c7528e658b9e42548984e5990e639645184e5f802e2bd272cc5c9234e124407881f318753916043834a9c77159c5bd4b7f87022dfa373c6e50dce021a5e4c5c5179138961e480809c4720243db4e1d8dde21e4748875903722ba2597cb2f1aae17fc301854100292cbe0b38b2e9c130f3c7f5904a93530d344d483509bfb038c0049190935321ac4d4832493ff1b844ff49a18c1a26826d9c6e710dd340e6038f6d00292c6e38f87230dc21b7c5f387e907b6057458d4ce18c32243a648c819180d23461f788d091af173c3c188d6982b2a4c55a8be314d122261b4836f14b9220e5398a7717c6296a39aca6301ba2aba336c8ed0b8a2222086c56d0cda04342dd42dd8e6a0b7439840a7814e47b222ec88319c2222c0cf932308ba397c4e085c91bfa3e0c6488dff1357043c1208c2491071174445819f26461e961c086c38b9209f222ec88b033e4c8c22e83811c46027c06585550ace184c6c587a488bb222c0cf932319c2388c04f80cb0aaa184c704443d9116067c991809f08ba183c21e80cb1d4110f6445819f2646397c04f8d8b0d8638ec44185c51f06324421e883b861e21842b18cfc8d87222c22e86610c1d117622e888b033e45bc991445d9116067c991865908ba35f471d445d911600bc32d855486ab0d54430419f833e222c307845d1c76397c04f8d8b182a3a7470e86c31ad6335409f8cc31d7e39148f889110f9a3fe434e46c388ba222c0cf860f1c3a397c3ac86719bca2b6a0cfc45d1c76027c6c58c151d3a222c01785550167196c3068893056e15b42dd8d030d3247fc43085e7033e02cc636839b234911763df86710ac236cc3df809f11e615844458a491076013c338865910f2183c45587f5243e213c80e8303001e155422e8e2320c6170c361922703b6005403785451cb119c64458671005e155441d8dfd11e6397c04f8d8b182a3a743df85611cce29246488dff13560bdc1848e751c4606dc30985671d1231744308241062e098c04b91409357322447985e9002a075c4d58648949323cc732467191e6397c04f8d8b0f7e39b464891530ac219c464e901c8ce339b42b0809f22a6222c6c5860f1cbe3354648883b1bfa23cc43c87bf1cea388c7448a490ce222ac22e8e248ce321e43df81af0ce2)) (q (ReplayFast.packedGroup 6 0x34437781ef055e240487c89311252249c1bc88610f2a0e741d081a701561dfc0a9492780220f2444986f50a120c4419d802701a21bbc0c082af21f207bc08082d5124e2bca4c4c6f50622249e43083ff0f2a4af2157c3c91aba0db416a83111f8a04041ff8af283df0c441e4833b1126060437a8d5d0022161c05781ef055e3f141d081a70bc6054c4978927131107be057858703021424013890112522622068c31107920cec4498181004e35740688587015e07bc4c4c36b01c507be1e488930dea142408080110622248c494892b120241141578fc515c20e8420185e302a5034618883c90676224c0c086f50a12009c6ae82d5002221840f7837901a2286c56e908722f107be18886f508ba1e2c1e4833b1aba0b5419681ef08c62b723bfc1b701c507be1e4889303021bd4284802700220c4482290431202244c4988929129e37f494d861303dd0e363498fa283df2fcc1e488930dea0c442c380d710c2054c0d392bd17f20e340f747118792224c30c86f50a120044188877f0e211f8680b92bc8e2324d443043f591be21d440d888484ef00441e486f5112618643f08682820309dc017801107920c4437a88930f7e14241fa878b0f9211743888989171a2dac19b8fc90d06016c4c98b710202313c50381b71405313e18887e1155e161c06b8c0f9fb22182080c7c90a12001c08087e10b0e2aba5b8c2770dea1efc1fa878b08ba1c444c489af039d262646d832d06ce3abc185877b0bd2214440c801508263b520e7c6f50b061f241e48caf1126181c284869300220c445c68b6b066e3f247d180cf0d063c1c2d4893d0b8e1f84003803713e6073c10b47e18a1200441e483110fc21dfc43047118dea1efc1fa878b08ba0f24449860704ee00bc16a83110e22262446d836706d629b40ee900f142f327c603498996d6081479889888fc31b5c3e487e0935f42fc078459d91b620646039345102e005438e859d0e4126264c48ac6910b23144618411180d0fd613b802f05aa00441e4831107ea26bc575845d158a285c4ed8adb110a3a0444b8b6b1502185c30c8213121e1dfc793876f166b145463449af84ee236c40589af0f1e374a4d7c3f908224af4603827b223a230a1fac27711b60b541e4832d07ea08146ae89af11092cc636e926a910b0db457543f584ee236c1fa8413082200542ac8817106b1de442743f584ee236c4458b351912130c464881707ea22142ce93450e39167646d81d70a2600bc41b88350c921afc360859d16612216390872310c6221259ace4d04ed27ae24889d90b5926be36e880b0f6e28244d6c77b225d26262e98ae492eb15048708720929b1dec7c5427784ee00bc16a83c911160c4437a88930f7e181c0988e4b1d4e25344ba836d16d608147988ac316f6158c7c34975805e253455f8e2105aa0f244498ea704ee392c4458131158a25d41b686dd13960f2444986f50a121efc008831116d60cdc59a82b5015e124c2458c6d1d1224ac950497584ee00bc1e48893129a2afc71089cb05aa3a9c37a850900220c44430836d1c1243e24a6c02f05aa0f244498ea704ee392c445813106da0f245c989cf1416224c30c86f50a1200441888b6b056a243c3bf88610d8a124459a47e19e0e1e543f0477f8bc615cc0f28f8c84ef237401786ef05aa09dc5638abf0dea117440583c9112637cc30387bf062225344ba83f9257a09ec3db88630efd25d601788c5119221942a090e106da375a4a6c7b90f6a09ec4318d1d07391f860a583a084ef00bc16a801107920c4437a8893208a2e4c2848ea70c32273c48789cf14160db486890f704ed174e2b68b7a85ab0b542e986f508ba1efc3f04935856a46644a6477f8efe230a3f0c87111ae2354607880b118a0fe40e192bd04f61ee42a087e085ab0b54050477f918a0fe40e192bd0d1209ec2a087b885ab0b5476d45d385aa174c017805d0efe221e66580ca8eff174c01782d5172d1bde9218b508ba70f2416a86f70ba6235c4458d270b9204c22e9c88b1596209c2e285d3157a184c26f46f785aa0f2444583110dee1ddc4ba888706ce1bd44498b6b066e1efc3038205019e1c7443486db0b52032c47681308def0b541e4888b0622218c432887100ba1dfc4ba86f511261efc303871d040a0cec06785a911e2346216ac6f7014201942e2801107920c447c189c111122dac19b8205019e402449a8c45135a2b044c48a0f1b6a0ffc16a92bc935b17143bb8b7110c621944d68b5c931328147838ad90f2e2b8a16ac5c51f0627044448337015605cc1038b8d004623f430b894b112e1f1c80b82d506b924d61e4831111120cdc5b58b8d0022296c4fb8a7f14f236d41ff80d1140a4af415581e502962c4430b893b112e1f2c10b4889865a22247cf46f78142332c613438d80f2054a050c3c90dee032c0508935135e3dd44778acd13120e348ea49af91de028437786f701960f2444589af0dc6313a4d7c6f701961dac37780a110e60f2444583930dea313c3df8809135d24d605086f7019621cc1e4888b07261bd43df89350dde313c371880911de1dac4d7cd8f0f6d24d61e486f50f7e032c55987650db61c741028d5d06ce23bc4c440a181421bde49a84330ded226e3b586d88def1bdc44d8aaf158224d44d78e2514c526be3bb86d8926b222c0988d2691371bdc1888fa51566) (ReplayFast.packedGroup 6 0x25c04c836706fe142a25ec4bd0742033c04b80990256289c1f69250897b0d9c1f6834887430e848598a52874309dc1a783c311221efc798845c871b0dfc1a642af88ba223a13bc09b012e1db41c683a10872293c25e886510ce21d452b83711eaa08144048263046e194424b86e31c1e28ec25284a30b0e0abc2938a3704ee3e243308a3e8b0f4934958895c8a4f025c04c80cf01d2142e0958a2684ef080c1498276897b1db41c683a10872293c371809b012e20243a6823706e2098a1d0c4bd0742293a25ec76d071a1b8c12c809701321d7c52187d3168632ac10b91b5144e0dec07243a188720e361d0838d1e5e290a1c6c38d145e096437784bd10e6293c3af8377200d12f63b686e304b2153c7388418871b28bc3b6807500e601c402a805100a611c486f82110a160e341e184bd046e153c43990d1149d142e029805500e201cc03a80510eda11c486f88670a16153a1c6c05300aa01c4039807500a211c486f8a2f071a142e11b84bd8422026c04b825d06ee0dd452789c1144d0e363b6880907420e345298a2f0dc6153c328820310ca1edc5ab87bf0fae38bc7bb846b111e057c0028607165e28ca1d0c6e304b228241d08235058e388a238c7d3017d0e8612c8a090eda25dc38c80be871b1db4474833b8dc620243ea87b5109e142c5cd81ea85ab120c2d542b581ee28da157c099019e03dc84d8a2685572bd491d8bd884ef2e7c8b242178dba11c2103c325039507be293869883cb0dfc65e415389da054c7dc8014839f0a541df41a786fa2ff20a9c6e90dd605a443587b309ce03468af83be815f447c76440778b8621945e1405d80de418c5e040098012173c7c1805c801301747c185c90baa29c456b8b970e19001e5f387e9231900161e48311065a0b5408080d1040a00145798007150e3af47df8e81066e2b8406780091e72225455e400985aa0cb4080800515e6001c7df869307920c4475e833701a22a1c1038f191d02288c01480110dea224c284890121f2260c13b862901ae0aba003c153015e0964080800501a200a400883c906222b5c5c986f511260ad42848901126a24c44308077000e00240f2929e82a7040400282d515e60cb491e8101000a0b5457980d1040a0f241888337019e0c2c5248787173a1efc663889714e2181c06e8abd112a170c57085af244e11d4354812fa24e2ba2081ca491e1e02de2e190fe815f040400282d515e60f241968893247a3f2203bc3c91126034495e8bf903ca178c003400585aa001450d80af01a200a400883c90dea224c15a850900ee0ffc95e81e5016e096410890f90f2a034401486f50792224c28482b5002231b40808311065a09dc4308fbf1e220e3205bc6f50792224c28480d1056a00a4008890f05aa286c18889350e22001c430407785aa0f244458311065a0e4c0b8862302ee3f24569839f06ce23cc0ee83f9144900161e48893000a0db47e440058dea0f24449850901a20ad40148011062224044878913126224f44a78103184e096449a8861000a0cec003800903ca0e741d0840302a5001e06886f5056a0f244498509002200a4489894f121e24f448089310622085c657929b016e054c03c81a70fc100160028077000e282c10b8b93195e04ba081c0d100521bd41e488930a120ad40088901126231b40578311065a1a4c47981dd03de24d40e788611d5e040c1fc92bd17f2079405b85e31f46054c03b8f10815f0f241558587184e096405784bd1726282c19d44bd8792222c44981310b06309c12c86f50a12034415a802900220c445318abf06f2385481a8901121e1dfc498893d195e12f2057c2ab05aa161c61383c911261bd43df80d1040a176476880af0dde1c8c23a887d129a309c12c86f50792224c28480d1056a00a40088311156229844938e2106f240d43418901127a24c425ec2171c2e12f2057c5d90b0e0f2415588930dea034422e878b015e475c380892710fb187443e8a64924f0f245308379206a1dfa057c2ab0dea11743c585d90b0e309c12c83c91126142406882b500520044188858306da0cdc7e48901122624d4494894f10c237f4057877f8dea0f24449850901a20ad4014801106220de470a890112263e8c87c8931129e082c94d8e1702a5161e16a82ab0dea0f24449850901a200a4080801106223a9c56985d91c42161c49a886101a200a437a83c91126142415a8011120224c416a832d072636d405b81531ada34e22c3c32d04b23efa155c2d50b0e29b415582d507920344102821115ba0c447da8ab906ea0cdc067889485570b542c38a6d06d6161c16a8a6d07920c4419b80dd206a385450d869301a200a40088db507fe4af40f282ab0efe225c493890f1f4624f447e85e3042e1b2c430492787920c4416a858714da0cdc06e8ab90efe225c30380cf0c2e2b1c2bb90648eff39b454145878d260f2444981ef06da3f240e7c3110022034401483c911261bd4284893510c2158c15a8913129e1a4c19b85871f460cec2f180071406073c94d41ef81a21bd415a83c911261424014801106223a041ff837717f20cdc7e490f91312161c0f7433b81a21bd415a83c91126142401480110e223382157c0270c4a161c607890e830307740c08cbc83df178c7d141818ab2315c42b8db91e1e40a2068c31107920cec0138d5d00221bd444985090302)))) (q (q (ReplayFast.packedGroup 6 0x14404b90df195e0f0c0088a2b0ede142c126830b056a23cc223885703ae18a2072c153022a295c20780e4822b014c02a807100e601d4028809721be458c364850b046e04cc51983171de621842b6811482a704cc029805500e201cc03a8051012e437c2858237046229648e187f502a628cc7798eab14ae04541fc88dd074223120a9c05300aa01c4039807500a2025c86f81330a1608dc1188a5923861fd467580111456054c1fc91f306ba3a1c18783db145e23940c38d1a82a70164529805300aa01c4039807500a2025c86f81330a1608dc1188a5923861fd46aa8257011a024467582e30786457c1ed83d7162a224c3eb8a2f10d2181c3dc8153061e438451d8dd7036e28da171c05300aa01c4039807500a2025c86f850b046e08c452c91c30fea1b1c67583bd07722fdc435886d061a0ca43df87d71c5e1f643de886108ca1d3c8758d090b5a28da118c50b046e04cc1188a331de63aac52b83f911ba2eb2118c01114561dbc185895d10121b8c285824d04da01bc15a88f303b6215c3998628812f025c51b82b5002228ac3bd850b061623cc5ee86410c92295c11885e9225e0b8c65688110826095c0f9859c84630ad43248a57012e28dc4d780070461192615a8097146e0044515877b11e60c2c5ee864114a6142c11b81330c921efc5f381db11220f0c8088447145e0fe48e9469d91223164456464991e60044515830b0a1608dc099912f18ae2164656853b1de628ca320c7e51736190204bc2b5002228ac3bd850b046e04cc04b8099061623cc5ee86491de628cc677915f145e3bac47a8a268c930ad40088a2b0ef623cc1858bdd022a27d45298067036e033c1e188c11dd628bc06e8a268c53156400a45e38c7e408a2eac7870ac2365c6038b9d14920c2c40b801503ae192478786be829f236c0a78d99102e340a2c2c9d91f01142e0088a2b04620dd61858374887b1e04114834910d6308419243a1946615b40178317002228ac5bd886114961b1c521878115f20bac517810114a504f6524813d0fd62e6a118c231144d0dd61c48cbe856b059451f427787ba219c0518b65113d05960b28ebe84bb0574037423182660972072c099013a03940d9ca3f02ca1a72072c133002228ac04b8099170a039451341658cb6198408a413382660db4517413382660dcc51341338022010451540f391e60c2c45688ab07f230046fb844303ae0f0c5d18891087a026e3bd8bdc802303cc527807100e6014c03a805100aa004452c875d0136025c1b8824104c503ce0798a2f00e201cc029807500a201540088a591382289c095c369135503ce04c809d0f063a745bf8a3f14ae198434e401181e628bc095805300ea0154039805100e209dc8b182590266293c00890df0366294c28581f7046100460798a2f0266293c095886710d609643b1801103ee3bf41168719090a0b041948a331b7a422452b84ab184e23cc42c401181e628bc095850b1876294c2428329002228ca099c0f3002e0dd452940f387420dfc12c80f30baa294a079c165074209dc0958133061a014c03a805500e6014403891631eaa08140798f3121be390415786c90e0632bc43083c30b0a0ad41a840f380ea01cc038805500a2014c3df889107860d4407b80f3146e2f9c86f86c91a1221822eac3ed11d2161e64a889e89e7120c2d243a1944e04cc12ec097013203920b2c12b04b21d5c5a1413386e20594527412b82660974527812b040a014c02a807100e601d402890df0ebe0dc47aa425d8866005c51f83a114a505961b38a3506de289a099c12b0db6081412c809b012e04cc6558165149e13cc43a8a5706e2097411b8ba10fea1aa445588ad1602439c32c83f9146628ec0b3911a89e7096409581330ece1b6c73f8751102a2cb20e4d0e9045905963b386db10e607243a8808d165904ce25184a5092e1d9c09586db04ee32ac279813310ca21d43a18a5702ca3e2451b91b124f1059632c866b0cc228ec51f85fd0ac2474416083f282671d9c09586db04b204cc5278433087228fc2c3874d1df607cc38c84ab02ca08b22c3c7f51022330c52b44bd8ece2f3472c882d1f6504ce25e8fb317ce1b6c24884a3092e1d9c09582590266295c08a80d90ada07cc77e80ed01e216b40c585bd020a0112099c133234e15dc0788a3b03e628c4293c7f521cd12f651b85650db604ac65584a3092e081404d8097097a28bc115822300de03b42c3825d0b7a08dc08285268b0f0d9c74c452789461b6c51880d90fea1aa452b815721ce01142be8a3a897b159424b86db0256081404d809706ee09742de8237146203643fa8dd914ad04ae029807500aa01cc028807104ee458c0958a2f097a293c2938a530366290c0958a2f0a4e294c36d876316ba3cc461d87bf092228dc0088a331122223c1e186070c26187451d8a3f02c2158417a83bb165e19e44328b508a4f04ac51784bd149e142e1bb805300ea0154039805100e22d3486f82110ebe3d5225ec4bd002e294a25ec12b06eb28bc1ba8a3f074312f46b08a3686eb0e841b38375144e142c44d8a3e8a1712f450c8a36897b18748ff43a18ed6025c04c86d900ca289c47a8a368257014c02a807100e601d4028812b21be09dc25e8a530742458c65783c30692033c285412b8742033c04b80990db61d8c59e836716ba04ac0798a268a17) (q (ReplayFast.packedGroup 6 0x3d246c4896319b2430c2b28bb519be198422a8501013a11fa171cab1157638643308220854730e40e04203823a3d5c0088abd15ae279c68c8af519be224c26e92e1053e0adc28388fb1d9e25fc0f741c180ca047475681c104060a8c5658d4500820b8a151c041023a0a8c171c8e913ba431409642a3801e13647568131115e04fc20382a315922aec56a901f177245ec20f8173179d0a8e008800f04422ac455f89cf1ca90886007813f1ad60d0a0ceca9f153a0674550420387860f5c1f681311126209c6bf913683830dfc2e580f725a600f4081834d18520f0c8be848d0b5616bc43486070a3a143c65591ad1d6234e4555845d1121067e2e5810282f33f5c14583af0a4901964798064828300445da81788237333c55d406586fe088462382e30ab60e34032819f189a143c28e85d103ba46f4360806d023610dc262853d17ae1a440a081c1101211bc73c801f2091070619f83470546065c251873f0e8e080c074411b871a0dfc0cf8c4705c6156c626863f03ba174436086590a1e1474303806d00821db43bc83a90742033c0a081c112a2046c2bc43a9a30a2e8c41b81c308910e361bf819f188e0b8c2ad81dd0ba21b04626851d0c7e01b4110804110f20f5c222840d002a15246e3884f10ee1de41c643a1999e2af455a8de5156d0e361eb837f207a08bc66e8e5085c717448be8103044207741bf856121fe0194295832123690b563058d4d153d088611092de856b0e741d18175016108861bf86790cfa00540cfc5d103ba158476f90fe82f33cfc8a04103807a41a201bc371006d00ee46f81dd142e4b7201bc041006e0c8453a803b14f6040c2e58a77201a05e45428129182e2a1a0bcc325089a0c8453a830d1376004430e858d216a3fb444788930a0e0adc3f84103801e00440208037007629ec4dd811d007a29dc0818a87005e29e40948e55150904a61f688d30b0d040e0208321182e29d201dc325064221b4020837f03ba174401e8a7700760f0c8be83eb07da0cfc54281411a5606dc53c862f242100ee2b0832106fe00ec032c5d103ba23cc87f8edd1dbe11146038a4d03861a4201ec32510da03dc16a403b82f20c9201bc041007a0194094803b150a0dfc1a48221008243140378c29019e00dc3f58c39020500ee0948065006e010453e8a77023a067c01d888f08ba1c3c80683f714e900ee01d8a76833f00440078a771376395453c4129807a0dfc094834a82f317440f285611dba0c0c8b0412981d2033c0208065007a00dc53b837f06924b9c11789950582040c58781e5187229ec5428dff1975040e4408a7914ee040c033858f14f62a1430388a0820729dc53c88811d89019601e837f06920d2c111822b01d246d436f8caa807b00dc02083ed150a0f0c53b88930077181c30e8a7b00730774719403780820dfc2e580f720d230a41e1917d150a123445d85ae801f019450d800f006e0dc41b989f7008227ca01bc00f00ca0e8450d400f856a0b8c0078a13007200f42e18037234e158c2de4037820627dc1718065143600ec01b8a0f08621d7c4fd826104c6081417b819f02f204a443689f301ee0e320cfc3a9143e019450d800f1426067c3b688091b9105e608189f7086227ec1d48a1f05c604a44f987a3226904a608189f7141e00dc01d806514361d7c130820f0d2600441d48a1f05c6160c01b8039134e3ff4094812710b615b40bc888f1fce3e8a081c2e30b86003c509830b11e615845ce86a903ae040c285cf350d8113960ec844088cb0c9468b4431941e019450d875f17610ea65d582e287430db44fd433b8db62d0c65593032369019603282b5856a282a032c00f14260194171c5f314050ad601c803d0b7e27a43308ef7144508c62b0877920bd053e1be843d0ef608a48be87e71c6d003e007814e836700443068df5112617942f382b709fa05d487c41538862337a007c039007a00bc511800f141619842df400f807200f400789e11405003e0078a1b007600f47f88da1141d003e007872502a61b64065866d06ce250406780370072049c4f9416591da032c31685c50ac20ea44d14153805e288c5058661007200f42df400f801e1e0c50d400f8e4a21e4007814f940e15b47fe41338dc21b7c75140e586324c22061c76d187a0b945d6409d802233ec0888d0b115e04fc1ab900a81332a7455581b7153d025e6218a8e80eb0a7414a816302b2139403740718faa005c4748b6d152e227c474801700ea01c456e40758dba3f02038c071002e23a43258ab9187201542b383dd1dca2aa2039c787225d01c647480170d8e1b245728aeb0eda0cea02ac017158d014e3128eb280a3043c1b0836310be06bc6524025802200947f1804a8023026404e81b300a2293c2e78051149e00447c18a2a80a30ad4029805500e201cc03a8051012e437c0618759148e004451580e514a60c2c47985d5173a292452b87f50d521efc0eb869c822b21d40a740e591ce004409e8a2a8187142c0088a2b046e04cc0a9830b022a030c1fc835d06c60c3c51783d702ca043c51f81e5144d030e0088a2b02a60c2c08a80c314a623a41ee8bc7088d030e2858011145608dc029805500e201cc03a8051012e437c0a9916301ca1bfc523824b049a04546bd82310fea204c35488ab16a6143432c84d10bba030c51d423180a60154038807300ea) (ReplayFast.packedGroup 6 0x21cc02785cf11e21e0c2b0909117d21d1c4d1854508761b0205ec0bd0e9e26e453b474f9b2a02f401689b914e62a146b18c5f1382296a119c5e70bca34e41194743869a05922e2c2bf02c902f641087430b8a1e0c05e474393821d0c83185c51f060c24027874791da1e0c2b08be91b92151c7324743938221942e285a91fa221cc4388009019e1d0c2b68f830e8e2a4c4df8a5d14e60d8e087836f04820d841b183190636101c20284810b791d1e2b6887311121d3c534810f0e8d1d3e444830f0e8e043c7608a668e8f0c3c438800910ce0cdc1af860b07860fe41dd88ca8e871714016887310ca2b045618a8d1f0633f453c473f8cb2443a04ec10f06de0d8a007c00f0139004600890f88e33003c0088d6e8e230044767470f801e004475c470d801e004472a4701801e004498646d98022003c589452d801e004429642df8022003c16f46bb801e00447fa426f802209ba011c011001e008a1e0c00f00220f021ccc011001e0e62347c00f002241e224cc00f00221262119c01104651a16008800f11310aee00882ba8437004410d45a3801e00442d14677801e004433b46838022003c342467b80221a0a336c011230d192e0078c968c93003c774464180221f42315c0110c5518fe0088ecc8c53004448f46018022003c79d45f3801e22e22f6c00f12b11776008800f18a516ae008800f2381052e00780110295167600790868153003c00880a88b0f00448a0457b802244fa2bcc00f0022376a2b9c00f002217b229ec00f0ae514a6007801118a11496007801116151436007857a8a03003c0088c608903004457f447980224102237c00f1ebd119e0078f1088ab00440078eec887f003c7b34437801e00447e14431801e004461b442580223e8a20fc00f002214a21d7c00f179d0ea600780111ed50e860078fbc801b003c006439f801e23fa1c6c00f11f10e1600788fc869b003c5884343801e004457e42e3801e004448d42bf8022003c6c442b9801e0044481407f801e004403f42a380222402127c0111225016e008805a8407004448741df802223ea0b2c01118d9034e0078c70814f0044007843e80bf004459c402d90e6032c433886510c6017c101894123da171406991b92462029c01682c9058e0afc1dc91ed070a0bbc902848302d1029e43980cb00be47b410180d3237217144a080a71775034e02f887301a61e140b240d3938221cc06591ed040621949519059009e2fa202fc87301961724151887110ce219412782b91f7e232c8af80d30b522cbc7e8878300bd034e0ef887301961724151824f10e20ae47df88cb22be219c59580d3081600544318b9508490ae643988868547219431a8bc0849f21cc3d280ca83bf21cc06585c9049e27043c188730196172462d806900da21c4433830911de3e0c0278fbf1196457c59581df05f600542ab89cd10ad093e1c0827c848b152434842038c5a032a0fcc3d70e6d027e04f888e83df28a42878ea0833b174488b417987c641540964149862e2aa2094c7870989040e3de85410a2102b646e8c9e81330c941a44065864a052201ed18100dd00ee0fc80e90dbe08ba01bc04100ca04a401b8065007a00bc020837f023a0cb401d813101ca026405683f90822104c00a8103153e2a8432d819c8207003c008852109b20c5c755835f046e44e486d828b0222040c6c4897d02f2015e02b81c182f607ba0bcc011001e36244918bcf01c21a642c78eba820708f41228a7e815b0044007811d005e02641e188dd0262111422181c703a60c0c00a8817119219640ce81030d322ac455f89cf0159039646e802f06fe0f5c1908ba9081e03943b081d3003a006c0a4c0e90695026609880991126356c081c011001e04c426c8ac9150a278c55d817915a900ee1bf803a81cb0f5c669403d81ee0dfc2e5803d1852040c8be848d0b5603c48c585af1e1e21a41a692d30a1e46b430385630786039418b838c81cb2184449933e80cb070403285cb05720fa408140658022003c0e08065006e01041bf811d04060a8c0a482e313aa36ac072908f1722093c5588abb0cc2330c31186210ffa02a41d7424f8022003c8478dab19b2342c2b28bb50dae1b3c481891b12e20e8447e40e593aa217c5dc824f1562039456a424f90be19846688bd281cb0044007831b0632217c6d5811d065a2ed430e862701ca10141ab8d8915fa16f449180e1049d0cfe008800f06360c6442e83c114a21e82072c011001e0c6c42f88790082047419688ad0ffe02a41c786bb12460cec07080e50b210b8e171833f062e0d0c1c6c3c307ae224c5554149871a0f0c8be83d709ce0524171889316320cfa0a4c607255a0c5c1ff8d39073e19640a48600871b0e341d48ab105c6198460b88af255a0fe41908b2b1ec2034c1dd846702d21a3c2408a14875f2f3c78f43a9871a0d0c1d480cf06960d441908323064a19ec3e98994875321e46858dab176a15942c884750a0a0ea41868317255a2cac1d780e51d8e25da1d7c2cd080a04fc00a88ad0cb213b43fa8b5b08cd0396008800f06360c6448d8afd01ca093c23c9314875300440078d0b1b562ed42b2908f19b2114c6c4890315fa258c4b8847f1ece1b1c1d0c11120290e3630382e30687498c19fc00f0022169c847833f15aa273c6858d811126223c97091c6867f0044007908f0b4e))) (q (q (ReplayFast.packedGroup 6 0x4c12ac019210905ce3c188ed0ac227044dc8d7d009e399a070c25304aa0bbc1788d54818b03841cf8928802703149078012818b03148548012828b21c423f40c58b3e33dc0628013003229a40a2878911aa0c2c1c58c2d10f227944908688828b29740628a69002600bc019856721e2299c0a286cf11fa29aa0a2c02f0066159c6898a5c818b1dac21c8173028a03142c18013005e00cc20c8c851b8a0d9c4658883085e299c6228a5c885f159c5f1873b192505ce21c86db0eca0514009801911b22e2440884ac828b36fc00940c5802623547a040a1815605cc0a84013828a160c47f80cb0d0e028444c8783001200cc32e861d00322e0447789c11f7e232c45588af0fea0fe473783090606223c0db87bf0786213c062855d0aae10ec0098014818b223c15787bf1bc6213c2ae855700de00540ac81c50776045c0624145814223fc3c180090b06032c0198019028a2e04477889511f6232c32e861d115622bc3fa83f91cde0c24181842f1bf2245c97f884e91ff23fc3b888990142160c30e801908723efc46583ab120235dc1574901894a128c65d87bf08ba207c2a7880904a21b8c0fd851091ff1dc444c800900321b6c0a284390b3e22ac3fa84ad8e961d342568efa887b10f4359848f22f923f60178e5e883300646df8418814327040508583019634343c1801917022842050c0a100661e0c00c89c117022cec03340a18b060eac21c88cb01422a3a47dc01911de3cf247cc0171183230445088f915762704537843323ce33da47cc019210a1e0c00c88f917022a6247cc8a11576032c09880330ace27044bc48f182c60eea23dc47b0c22337a473c0a902c9231e2ce8706828b00640a248c3803223c483f48c191ae00bc8548a6f18ea172409888c11575106601786e310361d343a584a509461444174c2e9083123063c18c5f16fe2a62376c3230dd9167e450859f114e230244ac8ef00322ebc7df459f8012006432c88ef0b3e21e444a48c1987e3ab245ec925068522ee06b80df0e85225656786610cb60024017803290f3231c461881713c921a6916848085fb104c17e480f940a19b23bbc80b098622f446146c386fe4cca1e4c85d06260c54383800d251104ce2488d5110d204ca0d2c3770349095e12b8ceb101e1eda02ac4a5196900ce3618abf11ce00cc465887900aa2b241e4889914f21ddc1b48ac0806700cc8af86c3157e225445d842f21210da6108830f06d20cd245dc7d70abe23c43c18858806700cc54686c3157e226453c8777158223043df8d151175230644a88c111f2102c14d8bf691831b0c55f88ed112a2e8c404840d03ae2b0c22382f7118123e63618abf11da23d417b88c115861dac96b48c180662a3444c8a7906d21b0c55f88c10eee2b04108824104bd23d690f85590abe3a4c00a438180da0c2414a8ea1245500ce3bb88990d862afc190801907020f5c6c392c5179200ca44ac6c3157e2254473cd9515192256562877715822254564889914f21b0c55f91ef1183226453c877715821d6c45dc433158522e631185c48d871b0c55788a180323072361c87900aa1a4c2c1813111361b0c546489b80321e0c5c04899803234da3bbc8ef0eed225643c80548eef006443c80550eee2e04546907d00322d3c7a28aaf0262317c531431d85720c72444c32120dd221e048808d0d1100b642f802c91030dbc593487d973632e2439cb7d05c521c602d896889b7070c70143f387e6136a41dc0f10b59209e1918db2903b021c2d447bd8dc620743de43f3928e0d0a160c06907e60b045ae48218dba46b439047f18ef23e2a3f0c6df0dc203a2106c20d079e43423e8c21d034d1ece8658d568f4b060c21247a192322b623bfc86710d6128c73f474f95d60db454a450d8f860aea1accaf1195e2b7218fc7c90f8e0592149cad323ba196c0178ac684fb3abc8648a8284ef088c81e415391a6103c13b40bd90ba0dc41e0850d1c360b8a016c3590b79006600b8019063e4bf405e80171a7e2b5200cc0190b9209f44388153061e002418f856d16f600b443382931b52232c44983c313910a4e13e8153061e0c7c2b680191d8202f44108acc805b1d3c0a9801904fa0c7c2b6830f005a02f443288630c0e39dc30685a90b4a299407a8ec1159a1f4c7bd84931d1203ac149806e8e9f0c7c438802d017a3ab46984153863e15b4438802d017a3ab46528873138229a200cc0bd005a005c098827d063e15b4187832d10e61e0c4e08a111b52232c00c8b7b1dce1b1c0a98c5f15662adc07f8b9882a702f4016801702622984535815314cd0c7e13e802d002e02f418f8131155e1b0e62f89c114c50c7e13e802d10e62b0c2e4882115821b1c7c1883b14f109f6016827d151a0e0436180bd005a09f455788711d5a270467b8a6284fb1d3c438802d017a3ab4004831f04fa22aa18fc0bd002e270456a8d3f14dd09f605e802d002e0e0413e85c90262341418f87f5070209f42e488ef10e221cc433886306921e843bf8cd70f7e01cc97387b68eff0e0413e85c90ada02f43bf8ab08f43117466b9108863f0e043c188ef10e20024433886319564c0c8be806f063e11141fc8c228f2b04443c2c38505c51dfe3068871005a02f475688630bca134448b87b48e9f02f454789c11a7e29723a3c39f1261173e6e58ab4817b005c4e080bd04b2) (ReplayFast.packedGroup 6 0x2254185830314f21d743af8ac3158200dc2b08b430db60304027884f19562abc72484d9010a2f9c3e9917d05aa246468b815d1c4e108c0b6443d83b638ba1d4c87511be11847d683a91109105e43a88df113211847d683a9904a00521adc37d08790c9e6238ac885ff053c53c42c58066235456342a59116272c55f813107410a2607884871039067e0ee85c70bc645f40cf40f38fea03ca134c033158e09a41b88a7884d300cc563826900820dcc53142738d8e335436c4269951a00cc1b68ac684b70c2c65e41d584521f840ea41e991ee0c641ae414782fe18fa092c6d3070900c6561830f1b6200cc5638acb061e423c06a8bf30b06272c134824300620d0c0f48f4b075100c61348125139600cc5638acb04b629e4187908f01aa2fcc66a8095177e216c0a38abf07f200c45c28a62824b090c11b89cb00662b1c565825b14f203541878bf30b061ca439388ad10c20dd41ad857b08ce1cd45318125012a09ca134c9cb00662b1c565825b14f20c3c84780d517e6049c5f88801012a14c48e18abf0e722b044798ac506161f4c640425b861e423c06a8bf3000a160c3ae820d048235a42d88343124a07a41448f4b10960ea20fecac1005e2b820fbc11306be064e0d78cfa831b2ee4093414786b62efc093c2bf1b020592030c30f211e21847048bf306be36042de847919f500c618780dd00c2163c093825b006103660608abd0e8a29c40878a9b01ba002457984590e4a21044388ee1216e16f40d782e316fa07f424f40d1864e17da060c7670db62f843e980af81b2244c24886b30ece1b6c0688fa90b9617248d88c3b040a4d1c5f087bf0fca2f9c0c980af10ce21d406081471d5a07dc1dd8789031a3b2a0fbc18b030e27aa0c6c2a51235051e06087670db62f8406c8be7032612444898c3b028e27ac077818d094610bc185844704d220b432840c18ece1b6c5f087e5015e21d44338be714aa036448984910d6603447d485cb268e30ec3df83f9018227ac07784a308e607dc74784f50386320a0fbca4d1ee20b12060c6070c72113a057c7670db62f8406c8be7032603447d484910fca295448985cb23624d1c61d87bf148207dc0f984a50946030406380ef02ae02bc4f5860703220bfc4088687038a0fe422742ff8db628c4133826908820fe437b8e63089d07de06c8767092230ec36d8be1074a0bfc4178dde83e71aa48ae419383263c3c4f540d98ece1b6c0688fa90b9617248d88491187608145f087bf0fca29545f387d3082e088c0fa81f303ee036425e82c5858a16b47879054858b3f4416283be8b331964756911f190512f67df922f254a1e2220bc7670db62f843e98be70fca03447d485cb23621efc2488efd168603e42d686071e1e062c1a58367082e39a44478a6f021e2bd43058aaa81eb39c415040d181ea21944ec8491268e1d9c61d89171b0628c46d78a0901e221b410286db17c21efc3f2880914aa2f9c25e80d9189216642d785c30b963e9c7df878902b203423c4caa9155a2a245558aa714be2a844e187888b3321b43df860720c63c3c0c58fbf077e223c55540f590ca276424893470ece30ec48b8d8314621b6c5f0859909222f9c41780f51619246e44883c30772280248cc6db044630ec38e84750f7e164444880cf07861bb248bc49101e2088c61d49138dc2271210fc21f0ed2390a487c80910a5240e07885a50b521234077806e903b03c440e49019aea088247fc30b101225740e5877f040d06d6185844317fe44bc0da86a891fb18346fa816f016523ee43a8a30874335ac34a888f11260e842818586902f216c3628b72882f21d44088a311b26094444391968267172c099441597ce40720bcc417082a005440b87d511f62cfc2a081790f7123ee3ea88630f6e05e61d3889e806b0f8c190812d02f238e40c581f50069051671d8ab88003002c000814491df141c00841e983d2185c30989c703bd07a64e58aaf0c4a077a018c6270c4a164419c83370df207a41e78031040523b61bc80dd168222d419e8313069a0f3c0b2454b9c5e2e8c427901d096e01bc270854a91ab298c4c68a9e8fc31f848d548958eae3722441c8db060620c46e9451d881e1044209851d154a00540ed84290ab20c5c7398be71c5e362c0178ee7158514762078aa5062e104420980150ab2205c0178ac3180e236c35f88830a3a418c321901d17ce38bc6c58ee6910710442098015083a3c3c739451d8822104c00a88170ab2236c60386bf095a2b9c2078aa511ae2b9428e8a7f17fe0c2c7758a9306da305228ec02f0822104c00a855911b6301c35f8817095a1b0444c840f11ae2b9444a851d11052266433888491070dc4552831707f22b9c32a8883032a2a4c1a5837f21dd225646b8ae506e22ad42088413002a156446d8c070d821afc40b840f154a00bc561885523fa107435a8ae711062a4c03380cf08422212441c32d0ba2305243cc3090e6521c618790368d0315842e18def180e39d4360830903ae1a02229c30f08a521163bc84910b8615842c284cf044e013a2c2c7790922170c2b090630b0a2c323c4c3791122330c71583cf0ffe1ff40b585ec8c23134c30885e48ecb0e246f0472f8ac243fc256d0d91b4510e61858eea885f11044228444883323cc3bd830b25de44ba0b5c62102d50e2e3978e9685df2a5406e8a6a8027)) (q (ReplayFast.packedGroup 6 0x1edc5e8883d24ad0e064678bac832706ac0c943478f4e3cc219ed0cb09261c84111834710750c9e07884f31205091607884f31039041e2b0877910ad027e2b8886080633ec47444023806200cc563809f151a1a4c4e588f300461efc41782f71592091430383270d7e0bd40eb81071c5e2f9c3548ac51582362c44887051586024c3a991270f4a0cbc8584327806219641938c9115950c9e673803085ef20bc41888f30fd62f6c5cd864703b6111c35f825d85e6070c2a48014848b348c0114107804600c40198ac703b6075c5f386a9020d008e011860704ba2b24524856111e6027c5468005153e0bdc122906306120f6444788590ef20e0422e42f78ac200c43fa92df0ba236ec32c88ab159509165578a6309b23172011c2f715860c9c2b088f3189a09745648a4914f200c40118681016e443c0eb82448047298c04f8a8d0e6a00cc5638aaf013e2a341bb80310fea272c26c9229199e177c31286270212008c47642f78ac223cc01887f505ed0c9e2b088f3149229e401887f500662b1c3ae8ac305ef20443548acb03ae322c35f425d813e2a345248a790ac223cc12e88a5189a0f0c1ee8a6317562a7c55783111f6909765248a790ac223cc6d1830910b21d5c3bc876d15822b0c3638c9d0061026e185809a815f0c3c8474031813e2a34018825d15920c9c17b8419015e2b143e986dd000a2a7c6f18bf70f6a282403a83bb06522bec39041558ac220d2057c0af02aa2b0c018832705ee106453c825d159223cc04f8a8d00662b1c0028a9f06562b2c4648dd31bde1abc69d415585ee23cc3b192d6815f0974564803111e60c9c17b8be703b6111c4418acb108e1efc3c5809f151a223c30386bf134a196409f8de5158602bc626815514c50bde560833d064e0974564826911e600c404f8a8d0d26272c2b08b9d14f2084400291ef153e2b141fa8acb05a2148c82284170852111c17b825f086a1efc82687051e56223c42e86f90f4910d6427876d08570904561442980662b1c12e8ac904d2027c54689cb03ba075c53180151e2a14840ef80d50685105e47983031a7610f490f43f591e623248458dd2867b00cc563875f07e90c9e2b083c304ba2b2404f8a8d064e1efc19e8ac117ce0f6c37a8a9e867b0cf41facb9d14f10cf61348033158e027c546875f04224132193c3c304ba2b2413488f3013e2a3434989cb109e21543ab830b14f2224c0028a9f22be224427b87791582084482290f7067a38ac383858b0849097612e89f515810976018825d11e60fd420b83270d5e211c223441787ea23cc0188033158e027c54684ad114a1efc3ea8bdb158a076c36484470616428c53c43f591e600cc563809f151a0f0c1ee8b9b153e157c3f5885506163cb453c425d91e609745cd86450abe1fac35f843510a90976479825d064e2f6c4238dce864f157c479856b10fa213435b425d91e612b445282f517b501d614d829500ea00542708f7104b90b9601980d5158d079628b8822806300cc563809f151a0db404f8a8d05ca2b240188559058a03da018c8f300662b1c0f28acb05ca2b2401883f9013e2a3490f87bf111e181c45786590d7e1ab40ee8e4885cb0794565803107f2158490f84ad17b62fb417a42c5881615fa0f2c031081e104c2088c07153e00540f288df0ab217a442b84ad1d064ba20f2c09f151a040456440318ac200c41728c0724022b2a018c30b14f20c242148423085600cc563809f151a272c36086bf0d6a181c8318ac9155e07944478bf30f7e1c644278ac10ec600c20f2c40f01ef001454f40b981ee392204fc8f3064e09a40198ac701722b2c1628a79013e2b0c3ae824107ea105c32c8c0710320c0c22781e5083b298c7248e111949105e46484c30fea483456243f587f2103c7558a9e813f0b1447980b915960c9c1fa881110ea145420b82d508c20c0c6038dd30846107421483490d7e2cb43038a31013d118605c8acb0a2a0b5440888f30eda215a16ac8f30ab2157c00a917d1912104418192a8858b23cc05c85d51595055655789cb09b224dc970818c820f2b043ac8ac281e7030456040b991e600cc56380b90fea22ac4568b010cb20fe454f83d702da29e4079875d02aa2b0c4188ff30d5103ce479832701721fd445683f916022a7c1eb816d14f222ac32c80f3020e223c0eb853b19d105b6185837d088505563ab83d7064223cc193888b00662b1c53c875d0ebe2b0c56080370ac21aa436d8be1009e075c655871d010a1afc32a822302ba0eea079c0b9064e03cc0aa8a7881e70df40794155864e02e43fa88ab0cb22c04479832d0ac2041c0eb86bf0d82181c2e18893155e36040a0410797461aa408340b99b560b542b0832702da113c0f282c506420e4c53188f310ae487c3df888f112202e45608cef0ec61f4c53c8107958635a456240b983060cb44e58461040a0acc31f83d31fce255c42d885d0d9a1b2c495834d02aa041c95780b888c32d8c3b68ac2889f0f0c8be88910abe1efc90f43638f96077a16ac033158e09a40b68037058a0e4c5318561061629e447989cb05aa213c3b6877915862b048e4836285ab00cc563803714c60c2c53c8309064e0cb44e587bf111e2244303818305aa01bc7178be709ee2b14560863f041e1ea216ac56103b60bd405b865909b232920b6c8f3064e09a40198ac70eae) (ReplayFast.packedGroup 6 0x6264058cb710c609b405c8aaf00420622080c035151a0c3c20780b9155e04043038b7b158a00842618cb71016196443185bb04da39240c4c5cb064d040620788dd01722abc01a8a8d111e224c3df83c3061e2dec4308ac50d8a008440587b517ee01d459140b98312008c55f8035151a187405c85831396224c1e784d9020106260118abf0c3a28e2080c8610b1e1b4c36888ba817331dc4494035817200d456281e31016103c08084c309b2039432c8ca514c5040601a8ac5004202e40e1886303fe09b40808e2f0fa603e410c410187ae218c3da87b70a6e13ac03a8087160647f42104057856e255c4be805707a502e60c48ac300462afc54f81011596386404a80b882032a7c18b81011592008c55f8fed006a272c0f28aaf0262136497d8cdf111e42d41e588ee83cb237454f83170386219c4318189158609a401a8ac5004207948348a631c922ca41b083f9048205b453c41e590160fac8be83e9162a38bc0f28b4a8453008407841c38386078a10cc3d706420d3c1a5837d045d07fe1eb8035158a0b146f1888916060a6c03a8a3d02c605643748e84817306245618101159200cc5638023157e272c7f6921d020602e20f1cacb03122b0c0808ac904d20cb40118abf1d5a330c60b82a5153e4b4c531838b0839070e0c48ac304d200d456289cb196e202c46e8a9f118a0c5c1fc89e516d214843364189806a2b14404818910ea4c9446e8637230628f20c4c035158a2024371872502022b241968023157e272c5658419153e0c841eb8ead03120a941d08f6107f24b4c3038889160634f403a8b591d0a1ed45fd806b13f203e44ca8ca2820300d40188ac4806b078c0808033158e008c3c581ff11d200d454f81c3062e298c72483730c162b2c84c8bac83ff008c56481e302021d5c55f81ff0db603045c58aae83ff078c08081c31c9200cc5638023159209a43c58757157e2b04157875f195e04c453c83c306fa02245a481b511ba2b2c7568bd31986380411b841c83c7008c3c5832d157e272c10c8ac104522b2413482af195e1ea40ff816b0262188c1e182050d8618fc724831717220d840f1824a8453086456080230d921e2c55f8035153e305c18b8acb10c245b426c42198432277456442198dde008c1968abf139609a40b5827b04b20df46778229153e0c5c7f681fb1722093c49f821904961b5c073828309b207c44d4824313fe3404561424b9fda07ec0b283170c96092a13dc033158e008c55f826902d6272c53c80371c920a64073827b153e0c5c5c8824a8533217c26c8361018210aa13dc033158e00dc7248a6314f2008c1348abf0516173465290b71d5a103c444827b05d20a645c88b7b206e21cc24f4299892e00cc56389cb06360cfc3fa8ba110d22b0a125c28b1fda07ec2d141ff8f9247e20fdc7c91fd107be0548b00838700cc01b8ac6806b23a40518bab006904060198ac715861d643ae80b985fe2b02018c3ed03d500860189337159200c401081c3158202e42078a9e817309a40198ac7006200841fc80b91586040418b8a8d24f60d7c191822314f219a472441c384d200cc563803100420fe405c8ac30d8e070c54f8101151a0c8c18b85f906be29e4724821d0cd1070e018840f004106260118bd3157d00c6565802107f2008c0188fa7115d00c601980b9003e00c437588771d3d00c605c8ac300420fe45658a9f03862b040f08033158e008c55f89cb115e199c3328fed0205008605c8ac300462afc0198ac7139600c45608bab15920084565809503122a340f78a9f232a385c7f686d883df0a74444418980662b1c0118abf012a272c82280051c422a7c36c86671ec1008601084c28063008426186eb003e00cc56381c3153e0a746f18ded078606243ee803103de01b419e8e8d151a081486841c39596070c0f0cbab1591070e0198ac701722b0c3758005151a1f4c604921d14f1040e8ca86d880430084011880b0d0d008605c8ac30dd6007c0118d55020607d40ff802103861a1c4598269153e07843da854109e20c5c87081e50e42213c5608787195229e20e1c023266e1a1a010c6eb003e040c0ff81f51aaa02e456180210a821ed40e1933703c31efc54f8ac911221bd41e18a8d06920dfc1be8a63218229e20e1c0230d0d008601186871aaa2a7c375801f020607fc14c80b91586008418b819b03ea070c3da90e103c240bc43741e1953e02e456186eb15920014546868b0e42158c7608ac083872a7c18b80b9158607840118abf13961efc99b8ac904d2224437a8b69079a0f2c546868b111e158c31085a281731bac00f842910ea206c0e18a2120ee040c0fd89ed0e9a02e472e41c38852206c43a86eb003e070c1fc8429103621d437583e5086a092c05c8b5b22ea39743a640b98852206c43a86eb003e14fc7bb851121c2143c0fd80c10e9a02e425b85ae849710a40198ac713da08dc1258a7906e23aac1fa8a9e886b206c3758b1f16ea07fc3a086a48853008c565842907f23eda214cacb0e4a1e2c20c8a9f1012355220cc31707fe09a40118abf1a72199c20bd08f0bb902e606786eb00662b1c560801f10ea206c1fa8a9f062e105c5108659020607ec3aa874d092e1dd453c81a5151a02e42df4417903621d4375801f0fe6070e08181c303f648848b243f5903621d4375801f1aaa2d6c14e91f70206))))) (q (q (q (ReplayFast.packedGroup 6 0x25da125c009005e00842b6829315e23a9c2f242478fa62cc2114cd8b0f3a2a0456d90a3152907fe2ad84c883eb033c0cc41ed865223c20b9c7b700ea1ed2074d1e70b71032e40c8014803316342c780db0d1d005e1b785808027112c4524009801222843c188d9181a235c453874511f2004c2cf80e88013002400b801911961df4461859f1a71005e45080cb002e230421988a10026002400c928d1195032e06580090032232c0b98eb483cb00bc01041e386823b4a098c2390f09020e3808cc28033006400b88c100260c3c098808311420eac26c920b10c1006600b88c10026006444d8c1d1515074e0fa87ac826f04dc59b41bb917a0a12098cd6103a60eac26c843313823aec074cca514c1020e12a88a10756008400b88c10026271c55880ff14ee04c40418ab301d22a2c6fd830f06d20f441e78a051f5634b402d92888107005c4608013114203fc00c86dd0fa6078c00481bb0fea1edc0968295010608b43cb41e3803232da0ddc0171182004c45083ab11c222aa098c8a10756005c4608013156a06ec00488e11ec2228400b88c100262ad409881bb90362522098c8a1002e23040098ab501fe04c4046825107561b8c010801900121dc4293874c8263005c4608013114203fc1d581310376348c40f41bb8dc6006400a82510ed636b2074c0171182004c45080ff07560c841eb8d87076a4b9c47283b903f203f40c3801d037603a2068c6eb01a10786714806e83a7004c47c41bf91962aa20d0c00915e5062626b84d30e8505e618382ca82b3077c8a341438fa61b746a8412d8dd6166a04fc481062a027a082c9ff0e2a4b42079c85b215502e614382b4814713fc23e40598dbe318a01ac8c5168a2c72019c80b119e1f546668179118a456c1f38863168a3a12011c3150709008602c8ac3014600843f98aca804300d45468269015e008c55f8033159200d454680211c42272c562816b134a077c70c81130cca0d0a010c035151a00cc564802300b22b0c0518005153e2afc4e5878b025a2b2c710814301e622441e183cf049e077c4ce80211c5e058c0828b57053606841a1841f0bba14845e5811d07f202e400a81c702b2045c0e2410580462afc02c803315922b0c051878b006a2a340028a9f025a2b2c0a189cb1c4203cc44883cf049e26740b181890209058e3338cf31155041601087ab00b22b0c0518035151a00cc5648023000a2a7c09687d71396050c55f8e21159603cc44883cf03be058c09882290c0e1e2c1a1841f0bba148408e83f921c23f542f740219396050c0118abf00662b2413480591586028c01a8a8d000a2a7c0968e21159603cc44883cf03be0f0c0b1813100422024371878b103e1ed43db807505ca0c3c84783430bba14845e583f9147a02e40e383bb038a11ac4338105037e1d52079c0230066058c0988035151a2b2402c8ac303a6411407941d3806a2a340198ac9004609a402c8ac30146001454f812d15961b8c40487bf0f6a058c09880210f6e0b9403a881f111a2afc0a18e210f16272c10181df0022250c0d083430bba14845e583f9147a071c68f81c50422082c08282471849068601a8a8d00662b2401180591586028c0028a9f025a2b2c0c4cead027d058e0a180591586028c01a8a8d00662b240118269000a2a7c0968abf1c422b2c4e58d75111e224c7a482b703be02bc1a1414380b22b0c0518035151a00cc5648023000a2a7c0968abf0c42223c2818ead0d2904b62078a20814700cc5648059158600d4546812d01462b2a096c023114e1a1a089c0a71155040670c8342814700146e28a9e8067028c02c8ac300461a1c469859700662b1c01a8a8d0046016456180a30d0e0db4187887513961ab41ae8113022208dc080823d047204b420986890a4248841a186c516ce0e32096c02300b22b0c05183810d0d040602c8ac30046028c3438035151a00cc5638abf06da1ab4724811102260c3c1ae887511a6272c53c83890202231483b8c1f158a074c0a183c307ba07b454f82810931040602c8ac300461a1c0198ac7006a2a341b6830f06ba08dc209825d0d12151461540a380b22b0c6b38acb0202008c69c8a9f115e0fe45d580a28203016456186590046359c75640b99bc60ca41dd83b902c60a6c51e405981722b240c4810107f2103c5658e6100b22b12080c0b9159204040c480230147193447483dd025a028c0f58bc71a760e1a0a9c8e907ba103c0a98b61118a307c79a88311c15062601a8a8d153e0c440c48ac10d8e040443d41898312040454f80b9159207840d08ac483c3234c3ed8b8717362d142478820834300d454683110d9e21ea0c4c10101722b2401a8a9f0e4a008c7df878105d623a43f2830b0c9a01cc4148bdf05e62e6c0378d111149040605c81e081ef234c3f740b9806a2a3407b803300462b1c01a8a8d157e272c0808acb1c42025405c8ac1208a386436c40b981722abc0808acb00461de42488977158a3ab46f24101804609a401a8a8d157e272c18781011c4207940f18189023a181c44788930d321a541e781a10a061c420f2c5710ade197c33185b300be30920c4c10110b6158c13480b9155e00d454681e303122b140198023158e222c55f85cb1f022b042aa87590f52449c822862883c715c42b78023157e272c531841d1af2332412082430387017c32591931f5d) (q (ReplayFast.packedGroup 6 0x1efc13b80652252122438d82e5056a03942bb81a0889b0c3c14242918f7e152c0d48149061e0a142aa844d0b2e13b4275806f04561a8c1488ca300b2021a226c5550a9606a40a4830f050a0f5c18d8319061a0b7415a82cb0f7e2fac147859703ca11cc0d082930b36188c18f834d089a167c1dd802109e61504162459f82c205a437082231d1a0a44351459b861e0b7416583a08b2f0a0c69f82dc8aef1d5c3b185768b1719741d04585a4661bb22aac28b05060a4c67b454b8f7e1bbc17f854b0aaa06fa2bfc4d300dd15f64728d5703a515de6b482468ad702340e987368aab23a4705454b856a152c2aa90928ab7227c44e84d3173515561c981488a971bbc17f8bab051514c62b690f08833236c6e942a785da0a9a099c53108322f9c0994531908a16143f487f0816b039c5bd831b031202d21c6c111071903162988a8f03ca27a40888d3f0ada025c4df802f152a152c0738a991756054c5458a89019218246678fd71e0e03122a5ca8f137e025c295453b88b22e1413e453191be0a144df81e504a629cc298830d019204542078a9307821fd42b08dd3119237bc32c8b651a6200e452e453183ca00bc54a856d16f60ea4549452b8ada23f43e38df48503216c140426f862e09ba001c313000502d642f80b4836b1dbc0da402d90ba00b209ac6610269145e42e86f883ab1d9c0ea4173825a05ca288c069251d143e2ec869089ff176432a44f78bb2193a00dc5d9003500762ec801c89eb176466e44f18bb213c2010c603004113ce2ff802082d305a4010415f82be0082277c5f1004113a6274802089db18d401044eb8c720082273c63d0041138e2fa802082c30584010416782ce0082270c5fb00411366271802089a718ec01044d18cfa0082261c679004112fe3198020897b18c401044b78c5e0082256c62d0041127e2768020893313bc010448789ce008223cc57d004111ce2bb80208503217414042df804e1c3a03dc61300f509be42f82de8007000c13743378d060cda057c36d015d06d61be81b488d725dc58d422f864a08ba19dc78711fd0606479818083ab075419d44638d1a0a12230ccb3051d113e995828e88970e2c692405d8b86017214bc77b052d10d62b386108867009c45d419d833a1312021c775008510ae015868e885301b4990441d805619220a9d11302a501563b6805483f30c840fc441b9026371a20cc5cb183504f6475813c87eb21ac60843eb902616da1f3c78125d50f961be8944810b1d9c04243838b862f1217dc06d05f507561c181d487a7204447d42178fbe085a1dace1d034106e601781b882331b6c08c43ad88c606a21d5d2cd05150e6e91e81a08723442c147438b9d2206821c3cc0305950dc64f882ca86d33abc172435f890a40ca1acc5fd00410d263028020868304cc24885cb13b2391c5f3433f86e629a2117c06f01da4934662822e867b0014142400980123e3a0a2c00902890c9e004874e84fb002413e429380120a4a191c00906b105260048148860f00247ed41b9801206e217fc00926450bae004904685cb002454142dd80122b4a165c00913bd0af600485d6856b0024575429980120e42147c00915e10a2e0048ab8850b002454b4283801229b2125c00910ed091e0048ae48353002456e40b58bca17ac0d480b480eb2a643068a8e806b02cc6fa403389360a0c914402f801200cc123802f00ea2bc401a87bf00123a9c4474035806601d4123880b11ba0a1401a901d049613442ab8ea90eee1ee415e8014850b00240198075005e00842b682470526202c5788ea7196e218c0c3c7b509a2179201ac03300ea202c46e8247049613443bb8887230900ce4058033119e1f545bb8ccd07de2e6c01a850f206101d615a828f072601d4123802f00420a142078187098619641458a99137e2a443068df51ad60a64449428b805e00842b68c0305962b9c56c836d061e21848218df51ad6268436587cb0516168a165cc0321e22b7c7258df51ad626842f284fd16f2056434a42b5851e01d4123802f00422b341428acf0ada1b1c0c382a59a262a3a0c3c80b196e218c136840f1aaa01d45d4821902e6061c717428f80ea091c0178021050a0a3c5678acd15421b1c846428f850a01d40178021051e270c5558aa5154615b432d86c710c237d46b5830f17260a663e58586851f00bc010856d050a01d401780210532196c147429995ce12fc56f428f901600bc010860d0bce205c5c9839b10c10a1646e8247101621d43f9863723061a22141c2dd100d0a0636586cd0b4509a618b880e84ab0024147424791b6202c1d48885048e147420988bf13ca0a0c12a91690d01095646d82470826202c44288bf075214744f282830c0e4b7c1298559081e0fe403a8ed9113200bc453874504f60954140852b04d10a0e2ac86b905ea152a140ce3d07d638ba13dc00902923b0456e426987f2454c74a86bd0b1e033c12a825d0836393c1028c7323f909765518a6714fa0c5c440425581923b0469a424791b6202c44288630986374c3588303015a111c12387b51d0a3c3c1f5800904a600e41c8425391b61752123c8db1016374c261867f075200bc3c787d70f5613c481c801f0baa094a03ac255048e202c3e9812d0dba1ed403a802f081e23744d68ba909860eb44ba42558dba202c3e987b5048e00bc3bc871d176e) (ReplayFast.packedGroup 6 0xd4e1a988ac8883223c63d86230566107a110ca8f023a223404b8220880b1ed4136848700dd03ae1b689bf018a2a6c202853b01d60eb426d8a8f08822a4c401880117562a640498891112638643e688b8888309f417f85bb080903ae13e877b05fe10140c7827704fa0a4407580f10a761fd41b680c515360d9c185885110a623cc474854d151e2a6444986070b5a124c04b8dd1088116ee02685cb00aa010a29dc5bb06da031454d88ad07f214ea2ddc36d018a2a6c6618a8e80e70bc403944599a1636ac1a14405875609f41b6818f05fe0d9c1858405197a2a3c21792fb153110be1858cbd151e031454d88e91c0a156c7908a88880b0db40628a9b09b6101454c83dd1f762a22202c3ab06da136c97d8a8e87e322ac4cf8694831f0bfc13e8367031e0c2c10f435f880a101c20f42eb8c260f4a13cc30b17b623a41f8421f809a1e1c65082c704f1063e3e9818e8177013458b8e3f043e02ec251835e831f09f42dd818f08b20db406282eb1536010c789436b86820eaa175c2eb031e0db40628a9b06ce11641fc83ff15122f9c0ec83db085d0bae0c7836d018a22b454d418f8b7609f41b3828506d60a0c0c7839b06161f945f387e7051e07642e6828305d60b142e4c005037d0bae5c28300831f1f942dd82eb04fa0d9c18587e711ba063a1f8c3f10ec916ee13e836706161dec5f387e70b7617242ea828505ba0dac0c082828bab09f4185836708b20db40c08a8e8b930e6c13e830b0b9211641b681d907360d9c220cbd3182e0fe4544915f088117261b3828506d60a0c0ec85c90b9b0fe41ff844122be06fa2e4c693060116ee46e8c2c81972374185912f18ae032a2dcc2e708f216de24f85b389860d622cfc65d0b37183448042f186ea1e1c18582f104ea204c02145438f0e0c2c0488557190e09d226dc45904fa14ec96f82d309b60dd2245c16100410dde2b690e7027e31fc890890b10e50d96256847306c90da6196837706d10bfe22c828506d60a0a036c16909e501a6036806909fd0bb646d88c885cf12dc25f806e829b13342a39130816b075c354409b91e6026a040c30305da215201dc03b0f7e053405a817501020f5c3bc82e7058312dc25f8df105810b9e3bc88f30aee15840aa885905ce005426183d30a8610ec1ac912508f1020601d814d016a05d447987bf050a0c3c2558081096e12fc8af806f06120b043b1877b048e0b94120848b06b90b064798c5710b20b1435b4081850a00ec160828b05fe00e404082828aef23cc26881d70d410f4e2ac84c30d7d0bfe05a81e503420bfc203840507f20a1401d814d02ea27d414788f3056a0b2c3df83c307a20c7c15f852107a6077469d8015097b059c26883bb10da13ca1e9c8f307a600541ce81d7053211121e9c1e50606110c14c824d05e50bfe01d8175016a27d414781e503420f4c17f44ab850a23cc13e836b0ef60c2c1418c57058a2e1217fc1e5115a06820ffc6d5095505d605a814d00761efc17f84bd18f105463b18cc0816b053405a828f222600ea08ccd3b002902d615a82c1029a0e4c145856708ba1f2430981750342046417281ff05960c7c495857700761efc05a8c69033619ac2f385e502a21e4c3b94489880a0afa05ac2b50726159c30982cb016a091a0ffc1750076046422e87bf02e212242cd806f03fe1de42af88f310b2213c1818197002a15242a38513033907fe2af88f303ae07740278779091e055442c81ff0606151c00a459b91e60c242a5c5611a9d12260b8803b11e611740a687bf0ec631a40eb848910f201ba244c03b08ba1efc0a6876318d210340eb808d11e63cc442481d30912144c194865287a700ec479845d056a0b2c3df87f500121d8c6348851109e066c184855f015201bc0b8831e873b1dec479830b03ae2f74399411988ba05d4160828b056a053408c82470d9e3adc677828482330684335828b0c26159c3df8119050a0c3c2f2879310c107be3fa815482eb053401d82c108ba0ad43df8175061e0a1446d840f16060f5c072888901fa1bb44e88da702a905d608a8250829b0b0401d82b50f7e05240a682ff02ea07941e9825082eb06840a6828f05fe05240df803b056a1efc2cd876318d2066c165854b07fe0e8c1ce817503de0c7a2cdc1bf03420ffc15a8e61048d053601d88f3029206fc15a87bf0b3606a42ad87bf029a0ffc0d088d1199905363e287c305961efc2cf83a3073a05d40a683c302ca33340f781a08b3f1efc2a581a1188e0a146bc82830ac217446dd459b93ea00ea2a5c791160112ae36b843289170fe4223844303ba0a621e9c76316690b0601d87bf0582437417f42c1826600ea128c145048d00ee24581a103ca15b415a803b04a22dec123426796be0a2a128c54b03521b6c24581a110ea1efc12887631e620f4c408871b074a12ac160885304ce360a128c54b0352122c0d087bf02321b6c43a87631e620f4c408871b044609441d28ef5131515fe23a8cde89170ad401d848b05160a4c2b2855590c21e344554301852622ba126c7690db6205412683010ca2214c255871a85e71dec42c882910a20bcc17683bd077205844358c4b052d122e2a581a901820b7415a91fb048d0a463708d9a83770b5c0dd42778dbe122c38d406589ce15fa01dc149061e0a142a581a9052240f4115837f07ae0c341a58cef0076))) (q (q (ReplayFast.packedGroup 6 0x2ac43af82110bce0c3c78b8ad1130a1b2c825802f0faa357c1e18ad70142229433583930c0e17d2216c42d07e62ada216c0570bd2004c44582a515162acc53b85cd061e37ec28690a2854b197445587fd027e18242b3917b203e17946ba80e70156135c3c2427995c22bbc54d8a870bce2af20c8c75f0bcd037e0628e6a807f2dec01f8ace81af04f447487e51c16019400980d701bd04f64748013170e2ddc4c88b9a81bf037c57784b1157a38ec57440dfa3964b6c6a040d78fca23a401f40a18ada004c0508ae113ce2b5c54d8ebd157a2a1c1c58aad0962196c10886090bc6333c06f80d71e2e428435d845e8143004c0398fbf154101ce0098fbf01422a72009c0130fca1dec474830b17be304a009c13d0026064403282a500e6054c064856d061623a43c38bdf185a2e6c79391071ace3cd400a4073832201942b688e915ae196c770827900e50a964748bab006200bc3ea8abd15362b5c304807309bd064609e8065085a0e4c5d580ff014201942b681910549028633586091aea04fc050892d08b110b600980650a2203240c8856d0cd63b8c182cd39154d0a965668ad10d920a94009c8e907da0df45ff816d085a2f6c009419183223b642788bab156a1e2c56791e31a722a941f9830483233b645d587d500620c2c47480650ada17f463c878717be315c27b81910a0117f60648ec10a21004e18588e90f0e2f7c0398b9b002517ee67b82828bef0a142adc30f19b20a2a288cacd1e422a8a032c8e90ab61fb45ed8065186914061ee84f5858a111a278c8e910121f544c744e790ea079400a8c1f1336151427a8b7489ab170c26740018002107215cc6dd0572127c28844d394c20de4545447786524ada098c5b50ade15c409843b38ace18244e443539a622992166c2cd09e6059c00a4305860a0f741d98bf509e211e2182c3dd09ce134c583806f052a0c147ff835288b739ec02244379a7225b46c8442f88e610ba21ac8670652128c637408f8712023a0a5c3110cd63b945c885d71e3210d436b850103be052c26a8799086e0e8a007ca8b0cd6003a16fc5670b1e16347a5845b08ee0b7a22dc5671e96163c1c28189125e116a2fac0a11e961d1a092ca05024a2182079c43301e60ce22f8c5cf10c114d65688acf1dde2a82016c6cf00590f8e5f283e306422e945ed8e39031615f21f9c609021719742b38d750af2042c2c685e5027e40b422883f2849b11c412687a6863b14d418e446f8d8e1d6404a898510c211bc1a1410b8c36042a050c567014100b6430802d0ee6039c434457b8d921f142bd40a18b1e028480f45eb9c32150a2bdc20f0e090d562bd8354805300ac0138029226626fa2f4c387137d0cce18a842b06661c1a2f3c2110ace1b247718313062a1d4c38385d70855178e66f86071e8e22922ecd11921cd175e2b3861524bd175689e90e6807f1d8c36d803f1091173655b86c91565172e0b384d109e5171e2b38dcc8b77121c28f45b38d9610ca2cdc6591aa5150e2b2800e8a7f134400a453b8cea2602278c1611459138e14e81ec89b718546c244aba46603f4734406d88f201b2011c3130045124e29f84f08883082c383442f89320bc2005c00b08ae15ca1f3c53300ff01fc76143b38faa228c8ad83af890e0084065c0cb02ce2e8a1d6cd3f14bd0eae4d8879e874f1d64570439b80423c8c27941e983d214f21bac4e90b6504be0978ae086d7396c6ce834e867b136404342ff83ba171c2f142fd87f219ac45842f1890614e2166c49f06b109f60878d4c803f007c7438b5b00d613c213ac6dd0dd633e2138c78704e1099e1929167010d092643586eb0dd239120c7c86d22ce03c20c0c4870f7504e60b98b02819705841b68e8702d1015e02b818105260b7406581e5073609f4185818f05fe0d9c021878705e20dd413a8cc710a609248f9854d1156002412b86dd027244346e88c8c8303063c524827c819709f402b818f05fe032c14788e900e5032e13e8057031e0bfc08e80cb07360bf40df8181059a1b1402b818f05fe09f41b3825b170a12ac1d382c511c60c1a0c0c05705fa06fc13e82ff031e032c1cd830b023a0d9c13382470ede0b345c2818105890b36335859b05b9099e02b827d05fe0a1418782cd0682099a166c72500ae0a1413e82ff031e032c1cd830b05960d9c1d6804d0f0e292413a8ca105ba0b341548e211a5a02541b542fd80ae0cf2065c30b11ba0bf43c380ca86db126437487b486d7077c0804353864e238c15c432790d61ba40b483be85730a541d982c509c617ba110c49f0589076624f8511145216e2075c81f0dc604b43da849f0932121c16280150177457c0f6405784fa015c0c7804305fd023e0ee85d10175010e021808f0a85015e1b68a9301d60f0c0c782ff04fa0d9c18580570eae1d641d6804d05e20f9c13a899910a60764419405786da031454d8a9300ae0c9c89e83532419015e13e836d018a2a6c07583c306ce0bfc1858cbd151e063c08e878b04420eb42178a99012a3864396836b0572264c15f861d19760adc02b87cf1fda0ebc67f422184fa0db40628a9b01d60f0c1b382ff061632f454789bf031e08841d5842f1532024c30e8cbb20a2025470c87cd057e05941e68056844309f41b680c5153603ac1e1836705fe0c2c65e8a8f137e04745d58a990126414470c82210881) (ReplayFast.packedGroup 6 0x12a0a6c56f0ae2032a066ca8b019a134a09ec3d11c26224a065c05b02ca25a41a6847d088101ee22e8cd680030004017800d1b1607942b38d13018900c60b08e2f01950006006807b0062004c56f8ad913a615945f987170da21b4c0008a67019a3604704805b086625a423f859080032fcc2b2837920ba36047048000809b261409e404b81aa1b62018c07b006203342e88561001a012c0a68757009a454a0a6c9851816054c0a686c7027905362e8856114fe1e1c026c04d029a2e72066c36706d2096c01c8f0f1491012e009800d15ce1b1c92e8d1300f500c603d800d00ae012c01891530eb229a457489d701ba0c3c62a83cf07a2030c6c580cd15c500c6018804b8026278c5378ae701ba1d64363830f10c23c5c4c287730ad22c14233821104260e14482804b1d4a080c2928fe70b2900c6605904517e6261409e885b10ba1b1c02990b5006229a209ed04517e642f40b284670666218203dc00d15222a6c03d8a92818723cc524830b173a1efc71787f51746074434e407b80262a644df8f431ede4b8463f86d90f9a47e463d400f8c0e0baa006c13d01860a140d4800f00260a2c14782cb00260c3c3b688090f1623cc01c92df01ee1cf430386591e9613fc0b88cd90d9a1b2c006839f12f624c42b2800500a601ec667413d81860c1c2fb40c3801e030c09e41eb800a1aac43040c391b62044017876d0ba215840618857109e301c1618c410d7104f609e8a8b001e0184009880915761db42b088f300724b3c42741538ebe08444c2904517e6148c6b981650856231a09ec1eb00ae054c09e8ae11b021c5c29d8d0b25c2382405790de827b054c0f580570bd241145f9813d0e8a014c187871703ee0a0211ec0af03eb31fc0c6415380264974009815303d6015c57a88090dc6003c08e876d0ba215840fa804d05a6133c251890d1b8612520fac013061e2b7c4f18391150a4a2c4308d730b3a10fc482804904c208f422c41eb82a6003c0098a99137e047438680f6832317a438641538322054c00741918026064499f87168323003c0098a9902a70abc3038038801f004c00781e5018a00bc08a8153051e0a2c01d81bf0c2634ca0a9c00f005e031403081e51022045401780c5173a159c06f845d1a96299c5358d2914b5037e009933f1dca2aaa066c30f0ee621840d690a70ad21d0a030c01301bd00c60188164801f015c00781a9050a0a2c1418061101226f45ce82e480e30f6c27a4061860e156a007c0130e4a01c43718809001e01845598abd14c22aec087830f11e6001454e8d791a9a03fc13680eb07f20a6453b82e70fae38bc3b081a522be076c0fa40618026003c02b80cd13a62b7c0308ae0819b003c3928071019a29c40dc89b3150d0336007872500e2202402b80cd0bd204f65f990451b0214ec140871681ef23cc40486e30eda15846e4873d0b120c0c03782e703b60bd41e9853e819b004c53780dd061e004c0d28b9d1509003e392807100ae26fc5488a9b151629747a1810f0a7633ec00786590b022a24371880904da0b9c47980eb087a1a82038c01300e2033406fcab3156e173455d87c1214629dc37a80ff1539033606680df15c22bbc3a286c91a25037e22e8057112217a41e783d1055e18940b280df00c3299c2b2810f00c1037e018883f14d500c606e90a708ce164428b8030819b004c99f925d1a2501c60098a99137e1cec54a8a8b14ba3d0c22e810f1b0236344488cd90b7a0c5c18d83190c7e0ab4528879e80cb059c2bb905305cd00c64308d8d06260c542154013806227d40188c47002500fe13e8a5e80272eac0188ed901be01940188013007e03dc0388a8714ee054c1d48567019a3c9a07bc03f00622acc570856702a60ea40648f2680e300fc0388031061e03dc55b8aef0ace0ea479340f7861e00c40c88abd07521d142f84071818a2a6a01fc013007e29f45408a7314ee1b2475b403f806201c45488adb007e444c55140d7858a00540eb8444807f00c41ff832b15b227bc2e8803e80e300c48898057019201c455b8a95154e08442b3875f130a3b9423d8f190b660ce2038c0c91a0d00fe0ee88eb007215843b6872f1b460bdc7c840319756004c01f8065006201c407b83ed1a86229c3a28b6f17b6431406b83ad062e3c9c8838d670702104c86384e681af035c56640f7807e277401f80710062019407b8ae1157a2bbc2e38aac81ef07ac06b865d174e34e418284cb13860a9206bcab115a2171c5504071806223a41f1403f975600fc03880f700261f9406b403f807e004c09e8fbf037d094612882b4827b01c447487e51c1501c601f807102790cde2b38c9284f33d2c215413d807e037e183806505163adc142403f975600fa039ca7b15a22b5c1958ace807f23a403987e51c16004c06f80730fca004c01f80f701af350c5cd83ef0a321de438d8c330e4500fe01f80d700e500fe039813d11d21f9470580c900ca2ac45688567007d01ce5d5807283d71444570407380e60192069c6650ffa22aa050cd8b0f4101ce02b856d00e6054c01780c91e4e21d46b3838110220fe420986890a8a218460c927280e7117c2b688e900ae004c32d807315c2279c54d838b157a09e418786090faa337c19b8ccf01423e8479f8f930726034a039c45f00e60e4c1ee81eb0859117e474805700262b344e78a7b151e)) (q (ReplayFast.packedGroup 6 0x22441e783d1111e04fc310812302ca0a8c325857112523f1c07185ed179614cc08f85be824731fc5dc90de81471efc10f845c805308d47df804700ea1c94000858304ca048c448888f03064114014875f137629ec0518d2d02ca25ac13c870910b61b2c890427984161bcc0b1c32f0c962182014c0291122223c0c1904501461c2c795870304160cbc53d885b0d9634b463f85a28147060c28287a5040619844b38fa10145048e82287250f7e11743e087cb101203ac5508d47254a29d45c78d6b198604fc3af824f12aa26741678163100a107c5e5812317dd099600982351f7e011c03a87252516479c455813f04ca113c42d86c918fe2ee403f426580261fd455589e30f7e03ac57687c304c30c3c15d4235808e00040f5c4ad0195012632e8260808f004c023804915ea06e422e81eb00262bd46fa8ad683d7004c57a81b908ba07ac00040498092011c11a830b0ede439c61188a904c2010c1a942619bea18343df83f0846b00040bf81eb911e181c12d41a58ada19ac8738bb918fe04fc03f417f8ede1efc22e88091e0102ce2938b9c8093004c0238075015e1c94000804915aa197469c80b281bf07b400a40b3974e19742b690051772002c1bb404980260c3c524825b20c61f6499f8ee6808f00040238ae1009202ca068cdf5159902ce0098adf111e181c30680cb159901260098adf0e4a00043df845d0f160494009866b0ada2b7c566860d1aea15e2023c01300ea00042c1804715ea279c543838b0422387c82285230406259c6db801315ea2a1c3df8523208a279c70f81df120e093c4aa816504220b3c0248125116a2b5c2ce80b2808f01d400081eb008e03443af80df1bea29ea06fc7a30195034644786070c1a02ac0658a7a8157223c30c90fd0c2e41140b281df0422428c168885b0b3a03545f78343015619bc73e4047802607ac03a8391150a4a2c227870b10b6217499f86c90d9a1b2c23a81a5209a0344067804702fd034628284f90cd61792023c01307222a14392800105520f1445b82b1046a2aac11b826501a2011c07880df15aa197406a8c650af105fe009817f13c6093c0b2894f12b60d341ea80ab07fe0e8c45682d9050d07ae3df80750e4a00040f5802904c21f343e58e1f015e077c12f80d50686049453d860d1e91097e3e68e1f0f96093c4aa82f90406077c3e0821104be434406a8239111a0d0c29e866f0af1098600980290e4a4a2c18780d504c23efc56a82bb0cba1f0c28385091f2a15e2130c7bf024907ae00987bf07221d7c37887cb137604940598a7a824b23cc3b680cb0ac23e4483140df8eda158426a407581be2a6c03a8013153207ac44780130086297454c87250002181c12d8a8f0c42188c4488e19024a1e2c04b8e97198604fc1f34125952226fc0008583152a1cec09280a912c6059415982ad07561c22092cb010f3a0ab431f40758026037c54c8001024a223c009860700ea096e05b80b51739084e2ac817b83b601c2092c01301be0c2c3b78a9b152226fc54c87bf08ba1f2c48788090a9a3c0454780750cba224c69c869b02f6161a06fc013000204942398a9114e61d7c54d89bf15321c940f5888f1122181c1e1818301be3efc5478a890c42386431f82b30af60b4454a85dd10120fe40758e2f02c2122c3d583bc81bf004c54c8a9111220f0c3af888f0c0e26fc39280010b061a4c47980df0d8a217439d86c90b4e423c40485dd07f20ffc54480eb04da378c25e8e2f0b7200540ed8d3a83d7004c5488a990e4a1efc22e87c1101203ac54480c9027b0ffc2d38416824b004c54c8001027a0494447413d80262a4454d89bf1532000422e87cb027a224c0f58fbf151e161c0fbc65d1ad507ae40487bf02b323cc030413d8026049630380cb00e903ce05490e681bf060c3828fe705661092065c76d0b8600e4913804f0d5201546e4807b86060052030c5610eda213a026c56702490006026828b0002018414240438426010a030c1a900260c3c14782dd0c3a4292029c01315aa2bd470c89e323ce150a026c057009a00045588ab300262aec5458e211a5a271c82281df12a6080c4848165000a2a7407f8a771bf61d7c1678049116a16743838453019501360098001027a01344e98adf23ae2fcc44982af111e0f3c3c58d8100210136000813d01be01340f2802f00f6004c2b38ae715aa2bb43ac860920861d4c2eb82790b19013600980f3208a2fcc030929500a601343ac8acf242a2ba465d8d2d1aea3d2484e815901ba1c4434f406180262fcc822885d10be0c4c18a806108561d6490a858c81e7004c4f18af515ce2b543ac86c7130a3264187846f10c244ec33389111aea119c7e9861f02c9037e000813d01e607940178dc50ace07dc0f580de83ef004c1889213155645ec22e8331112103ce000813d03ee03cc8228cd900a7216c3668052843f202407540f383ee000494a801315aa2bd48f385ea80a71b2c02980f283ef0004187813d951e004c54c80c5026a2a6a006c2131491000609e8001001a07dc0d4421386160e2410f41f785163484123413d80021132066c3d11e6d01864c28861208a2fcc199400180022acc0068ab50b9e2a2c066813d157a00bc0304153a08641448228093000a19ac70f8c2302ca1b642b9834d08ae170209ec01315761d644e3804ba08a3354689885f027a) (ReplayFast.packedGroup 6 0x22ac4568665091101a60028162804b197404a813f0049004e0098068852b004c191411b8026046a147c0131a310a0600984dc84f3004c92e426580262c92130c013267d097e009907084b7004c658423f8026275211dc01323cd08d600992068453004c91d42218026494a108c0131afd082e009921483e3004c91f41eb802630c20f3c0130721029600980a48377004c83341b38026278a0c4c01315d9058e009828e82b7004c54c4153802629ba0a6c0131575047e0098ae68203004c56a40e980262bd2068c0130cad030e0098ade817b004c54240b380262aaa012c025020100ce00982850b920a3a012c7cd06c5000e0018033005e00946c591a11dce079204bc01301a22b7a019c00315c2009404b85d90026000c56f80970ada2b843358033004a2b644e988ab1002030c53e91a11b5602f4430402388ba387c15789a50f36185c10184d70bc2008c43040978066000c0128a910002004c25688f315be2b840028aa300b6446439f88aa80b711cc018802904420082019c01300062b3456f8ae1004a2b6454889d30002476c66191f10fee001455188af1ec20fe407880290ada06ca014c0930062457c2f783bb052a0ca4037849909d60082001c013004a00a400181e500662b9c567860d009700bc15740338006079429880c48007004c0148025000202cc00187590d8e302c094805b00962b5c7108d2d02ca00cc30787051122082c0b14033849e267410187590d8e160c3c5814d10c22e0c019802280971d640128c0b0095024e27687d7075d012e3ac86c70095016e05980030eb200a40128c0b15361d643638cd501262a3c09480971ad609cc02d89111f31000e059802515d200042c1802500522a4c4eb8acf23c635ac6969045027e080c0b2896701d2216c42f856f0c96082c00183350bda11f47a4888d0e1103a663f84688167004c014802515322b9c0098af50eb232643638cd513c602cc2b785711b56017c065c5b51b4102ce363886120860c540098af513c603a463f8480805300a401280c5005e362c04fd14b03c900a601480010166032c04f8a9b0a62047a04fc0b30052030c04f41298f9a22441598704824b04941e68ef0824b46543ac86c719aa1b641ff8f4c823f027c0128ae90166030c01440ef91e610e417f915e801b004c00085c30ac22e74524800d025216bc2a390671ae212a2059c09f08ba00946c586930002160c0598759111e302c5b18fe711220acc3d280ef15361a1457740ef8eb233540a985d4816700a4185809f004a00042c189d715262ba457180ef0cd604fc05940ef88ba1a4c3429045055e22443ab87a51b9213ec3fa8b528167362c2b6845d000a410c4309045055e387c18a86170249027e0098025153200a4000801315ce1d643638af51932027c05980cb895a02ae2e18b9d244e2e8a04fc01315ce2bd44f1923b055622ac45681af1bd2027a014c11f01de00a4012800101562ba45439153000a2ab4605878b0b06056c10886c7215e148c822856d1c3e21840b280cb10fe2de440340ab805203bc08f80250156000203dc8f31746213c428855900f502ae8a98c0b000a02ac3638cd5031229d40a9815a8313454c60580ab0d8e33541088fab08ea454c6058153095a11cc2e185a482a71b1c2b68861062a054a055c00514fe2a9410882d102b6097c055411f81de00940008fcd1526047c54d9051151226fc0ad856d10c2118c6d5831b063212020adc8f308e612b42e5910f016e130c3588014823f2a6c0128a93243a29ca077c029004a1a4c0008583023e03ba092c165031224540ad411f88ba362c8a990a313761a1454040ef88ba009454d8a93152a29cc78991c3115608a411f823b224e27f44488b53115a0e5c29640cba4520f22014c013004a2b9c3638a8522a6113c065801315322a14573928b1f56141c3c5802913c60982014c01313c600a478c86408197004c57386c715ea48ec5aa4075802615b499f8c92808f170c3b685610196049483182c90586215c35481d70a150096023802500ea0794017845d1bea3714260407587520092023c013004a03140f2802f267e452a021c81111ba263a014c3c71e590096009802901de2b5c4f38ae115ea01d40008583008e09640dc845d15de1bd444886c9061e0f3c1e88b9110c235ec2b88621008600940b2814d14e2210448e834d04f23ebc20482db05ae07c2023c013005203bc56b89e715c22bd402380750002160c543838b245e08448228e210a46080c4b380a31b6d03be0008047095a096c11a4029808e01d401480ef0026038c5668adf13a61c948ed93051986079c4488e19010635ac1e7888f17a602bc03f8621023e0d7a077c029008e01d40dd80e30bd2001482281e711220f440778d2d02ca3864057841f18ce0afa08fc53320ad03be071800503ce22441e1888f0c0e41142f480010b061e9406a84fb0a0a0c3c550876f000211cc0218a651652043c1fc811f06c22b4411b86e31012087c7178de3085e1d34328843502c203bc03692bb17ae01120f3c76f08ba028c3718aa1254a03246618bd3008610da0ddc0470052038c009876f23ce22ac3fa80430247004c537846103ce3a5a08fc6c916a61c243cf87fd041606ea071c001095a096a014c0130002011c03a858300522b7c53e81eb1f7e2a8c0518013159a2b7c4e991db1986)))) (q (q (q (ReplayFast.packedGroup 6 0x29432e8001001a1d8c36d8a55174e22ac1fc87f5015e3efc059915f200a125c3a5865110ce0ba41dc40af87f229543b186db06160a5c108915f02460e2427240a58006056c07481b30002003406a814d015e00940c4823b04f20294685813f18fe0b8c18780e702222e441c240af829a03a40d980e3031202bc1878279014a2e4422c808381ce0e3203fc0c10001000e000800d0006009406a807f157a099454d8aef0e8a163c449888f0f8e0cc415b81ff10c101fe03f8135151501fe03f85e9010501fe09a8ab68093183432e859f115604fc6ba8f49193601fc08983a0804b11c45048f2e8007003406a8003157a099454d81b91126223c5f983cf18ee2bbc3e389e70e8a0a7c0738b910b45000e000830b0ec601240718003026a03fa001c00315123fb40124003971e000a071c8090fa603ac1268f2e81ab0004060800c804b17a40018a89152a385c58081fb02d6239a001c00500050036000800d004a3efc06a81a105160b740b180e3024300ec65d40e3837e1f4c36e82dd02c6187407183010356330a071c5670cba22ac3fa818681ab009400680010dde03545748abd01d22b5c4f3826515362a1c917875d17e6223c44982b7078631dc0e18aef02d62dec83a831f03be119c218895320350356012800d0242038c5678a8f0202273c53d875d17e6436c39680d5041a16c409340e3801a00940908001044e08d40ad811f017a1d7407181b30f161b743e983f3061e49ec1fc80a704b31fd41e04227801a009409a81208437037417781cd8656296a090ca8b029a271c5588ab514ee1d74710809521c61cb406a820d184a0afc0b285f312661884131888f19fe04840e641ab87f21fd4053404d8cba18741f84025801a0004377802515d22af40748ad713ce099454d8f751e962ab45f9828111260adc1e18c7703862bbc367831f0cf62dec48e897308ce01342b4824306ba30940d5840900fa1fec13f41c38f16004428185070d2a163432c85630ace016206fc14d000a2a72012c00d004a03fc5da80df159e2a3c08087b102e731fc5f9872d0e2e38240c6412b8c26317c38640df801a009407f830b00021dec06f81350155037e5da878b0fa60fcc06f811f047602945e9813f06ae086a06fc0310c3a224c1f883c30cb228b423c8058814f00c46f687b70f6a10141b6829b093e0f6c06f405980620d2424c849f06521eba012c00d004a00d402c8a8b026a056a02cc311000a047c11d814d24b63e2201aca9d026a02ca012ca8f02020014550400d801a000414280251f7e06fc16e8163028600ec6fa80a6804b091c16e81a1006a0a8c1258024806b17240b1400d801a000402c8ae901d22b5c4f3922f02862bbc367816b006a029e125817280b300347df800101de029c08080ab0fa60164239805b01260ae4275806e814f000400684910ef225dc09580a70bd22a4c5398f13078104ae5678ad1065629ea053c00109221de44bb800d1f7e03bc125838702e6439c2cf89390256029a0b9c779092211cc6f38efd10d61b7c2358169141208b41ec83be81df4a94455814325b5038e6b48188814f388457189a502d6029a02cc65d0fa61b745d388ab1ec20fe43fa826d02e608b402c8e8d06520f6c1dd40258ef61f4c0128277065102ae08f823b1bca0622006c001001a2a6c5478cc302863c4a04fc243050d00a60fd816b03bd0036000800d01d2047c11d8de502860622012c77b0fa6301414880f080470584275839a801b00043bd825909220d044bb8387001a2ba456b8a7115de2104367810f19920c3c1b088611722090c2b881c2801b0004006824b0ef612444bb891306160094011886b0dbe11ac0b482270e26166445788ab07f21fd41dd88530aba457a012c049071e439a011c9d909221dec5f0871f10de2f9c102830d09d60ce406789ea801b1dec2488977070e00145508aad0007020c5534001800600040178307013e0a12000c00d0006068401280030002008c15581bf01de038c13e8282804723cc023400d8006058c1428029048e00140df8025000206a43ad82e50d8e0b2c4798b9d0fea02ac15a8023001902ae52487bf02c61e8c05541e184da0782155c003055501a62e18561016e489c01c910f03b6013c28785451c5e395c03442138122203447a40e381c60092006c001095a02dc8878a49001a076c2618483091a01bc1628476805300a4000858300060a1416580250d2606a40b18685056900a60018025000223cc01482ab037e011c40488f306161dbc4c78857042638ba014c0030352091c3638285229600a2034c8f30b86443c2b080b7244e00e473c81db1746013c1c1924e8053000c0b18025050a0004256805b0b91009600182dd02c600940f2860d005e00ec4474025800600041428029004a068414988ab0002058c16e82ab037e0a141588299056a0b2c380402583420b740d48247054601a40df829303420b740b182cb05321bf445783f91c560092014c0030526068416e81a9000200a415581bf02c606a4696828500020ac414c82b50ea60b2c71080a7814e0592158c1630f7e00ec05186e3101218342b68186855701a41424029850a058c123803300520a64151d1fb05690a664478df50c0e016a014c1630f961f341658e2102ca1cb404a8dab057d00967b080f1004a00a2054c0a916420afa053ce19014e) (ReplayFast.packedGroup 6 0x1c455a914514d101c62b6930f156e4514535404d804a14740ee88dd0ac2174401c8dbb1e1e220c223402583ba23742b085d100724b7c6dd8f0f0cfe301c4f28200800b01c4000c003018a00bc0f28001004a00140a6818902020c3c745811f102221d41d28497200900960008005004a030408f402580060314006c30f03ca15b4017804c800b000c062802f03ca00346e28004801b0004377800303ca00bc062800d004a275c019c007159d009600086ef0006079401780c5001a0c3c2e9400d95a2276c306865b0ada37d46b589a10bca13f4008400ba59629a2002c005171e2a8455380078cb614aa001c00d0002002c06c800b1536001c03d856d157a00cc1c98001001a000c03c802515de020c32c92de810703a418780cd13ce184c187886102de023a005c0330726003439280070ada17a43358bb9034a31fc611813f1a9a383c00580830685023e30980e705be0f3c44b403380f60034392800700660374064856d0cd6069406f855519ae02ea019c00100060034057800700f6023c06a811d006615b404d81b302b602cc0a680bd0296062204dc19101362a2a047c0010006023c00640df81be2a2a06ec0e901ba2a6a05dc0e9042207c204dc0051386042a006c09b0212001c001800100f6058c1458613050a003462f8282801b1de42b088f3048e0684142803925be077403c800d081a06f405d82b5007600240cb86cf109e3c3c6ea40bb881a1de43e98ded03921c8c24784850175003696f85d10ef215842b68247001a143c15a803b0a8a131423a81630516184c0a285930662225a04dc109000e000c000809b1536044c1ce856d01d215843bc8133157a184c66f8c5d08ea29c40ce859b25bd044e0748133157a184c26f80e902662af430987790ac24b7c03c850f0a8a15fc0ce409b8212001c00180010136056c54981210225026e00188f302120e4c00380010ac21de409981170366047c0a6866b01361f4c0068a4902aa066c05e87f50eba3fbc7f29229092e17d40ce860708ea00e40f5409b800219ac099814d0ace047c0d982290312026c05e875d16f6383c24e849b0732064c458409b91e6026c52480790616457c5f381db088e0fe40f84117800600040998109000e046408b812180061034000839d03ae1de4479811b036e335c1e187bf088e055418481971bc607b411684850e45046e09988f301c619ac3e98ce702a904660998113022f275c0958ab482271de4006813311e6044c66b87bf03de439a089c0ff01c5042601980d5000e04242578a888213000c0038001022604cc00288f3023e06cc08487d31492055412c80bc822702cc4e18071021704ac54e410981660c440a6811f1d16062206ecaad14e22f8c55e404d96f60622003c001009a000c00380eb00ff01fc0eb84d1081a059c03281c5022e0ca203fc8f30ec61aa406e81db00fd037647987630d5201f403fcbe7109e21442af8df080fb23cc25f83db07a6046203cc8f30136457c21c400781aa01340018079151200040578a95000e160452e400782b626fc000800715163d0c0fd92e118fe3c740c64079809a000c000807900fa054c1088d7880fb158447992df0072134425f82e70d52105203cc07f000202bc00280df176a2fcc5539209035a26940b281f500f201f40544007895a11cc4798763201e001c2688c68815f1d8c23887d325ee0d1a026c07b009a091c0d08285015e000c00080a700120a2c05382b500761bbc07582830aca1b3c5bd8bb318be1e6c18983150a0a114420e404d815e01ec001800102122a6c57486ef014e2bbc02686cf150e1d743a28b7b06260c5483a8b830e8a03a455e869301d629c426f80dd176618940d1841d0cee3e82084c0af000600040848a93014e2a54026832b14e50426057807b00060004053810913ae047c5718ab50aca36046858bf3134a31fc0548164821301ec05780010006029c02680e30dde03ac084815304f202f4114818901ba1d74367811b10c207ac7e383152452141420e41098002000c05780a7009a03ac027807b0ef2158407188f30dde086c085875d1f8e0cac53585651b02333c5d9860708ea177c2648109092e10747c492290cb207bc17a8be68217038c5da900d02e503ae47992df03ba00e426184d105ce0bec00a40e394ee0cac55b40a78dba1f4c01881d9058a029c6f68ba308f2172c25b82b905cd013604d877b009a457c25f8be7058102be05780d581d22a6c0028aac815f01ec0018001015e056c08f8279016602940c486cf1dc9029647987790ac21f4c006854b03ae134418480a4815f23cc00087790ac202bc4df8a8b15262a247a192e118fe10040c682a903f60b9c54a800d03ae134435f40af800a482455289c302e62a72052c2e70d7d01ee001807182660002026c30b013623cc8af82f317ce076c1e98070801b1f4c03d4003814a000c16e800d0002013401280ae809b000c06a828b014a0b740d08163000200343b1830b015e1f4c02640af82c600ec6fa40a58006058c16e80d50516000400680a5004a0482052c16305ba0a2c00080e30241000e001800d014a273c0808a8f00fe04ac55840a580062b5c4e78101151e000400680d515622fcc0578025014902be0808ab117e6273c07180a595a226943d8823c8007000c0d980e9014a02bc0a68609054a042a057c00301d2)) (q (ReplayFast.packedGroup 6 0x6e41da865124fa34b424b82390b7a192c42d812902c9001e5388c1714c900165568a5f254a22ac6528e970fea125c25985b48007001c08f8003016600d412980bd0eba0c5c0198153005e062436781b3114e0012019c001005e06240f2819f006500d600380030202079402b8d3f02a500ce71d814c801700bc03a81e4800f000401a8003005e07940a780330eae00fc02b8007026615842b6800b011e147455a83170c2600040f2856d11ba21842c686c508ea32ac981871b22fa01bc4418dce811f15b43ab875d013e29da019c0350006023c0038001006629a40a781e50ef204cc2b08ab50ada027e309810f19be11d4647819c8067000446e837f0066077428e80ad089237dc60384191106144c9a288370e3500ce0178ae313ae00cc0f2408f8002000c0038057006a053c01781e5026615b4047800b1dde027a005c3170015027e8608a80811f2f542b6808e800f015c001802f03ca001c2b68534800f492400181e51a7e001c5354099875a2a8202bc037000100d604c91530006094c01a8056813300d4001802f1b16079404c8aa5066e2ad204cc003005e00d46c581e5181615b44308317011f2a9c54e8d5f0059015e017845d009a079201ac003005e00d46c58003154a42340f24045800226bc4da805d07d2237434082c70ac2131c022841113ca301c25084270131011600089af136a01741f488dd0d020b0c22385610b4a133c353882b05d900d60008079000600bc6c5845d03ca015c8a9888f0c1a185c30c8c0b112200d41e58203127a023c022819f04ba2d8c10a8696811f0e541cb8861140a15d42f0879f15b62a042948b6280af000c017845d03ca015c3ac8253012d015e000830b06fa000c46e802f1b1611740f2888f0c2e186460588910786110c1fc89e50a4209a401a404598162b340f48534806b01e45518029825218fa007c0010fa61b741b6832510de11e41118fe08007000400780e90166047c001814f1f9e02f2007c001006a003c55689e715d2000c377814f150e011455e8567062e00a447983c116f61fd41188aee808b00040078003029e2a1c01a8aad15d20c5c099856d13ce2b5c1e088610e56401201ac001001e2ab457480030dde053c5438317006a00a43a28b7b014a2bba014cabd04820c5c3ae89e715ae0a3c93d8893111e0fec1fe83cd079600a400885030a0e1a542c6831d1a9100a601483b10192483201ac001029e0d945748a8704820c5c4f38ad724f60fec1fe90bb022218042fc400f806a12bc0008035008a23cc001814f026615840478b010fea07bc08387bf17ce0c0c44781db097e0bd4007853e808b000405c824b0006053c01a8779006e492402b86dd0fa61c740638d51044611e4022407b8a3e0cf42d6404580021b743e9821712ee32ac38e848507ea01ec11180ed02be0112047cab509961af202bc40100e63fb470b8095068624b44928029243a015a03dc00117ce45f403780d10456085c981872310d647941cd405f80f201ea02bd27d01620c5c1ff8ef307463f1404f403580f2000c02b8a9d1b0200d466b8141036d00d602b8001006a2a84552814f14ea0cac0528aa680af04cc077403f80022a943ae814f14e9000e001811f016603a406186c72525001618b810f10c215c42b78b29217640dc1fe824300be12043988e970ff20c72001c00100062b845518581006e299a001c07900062ba44f38aad0d8e1d6418b8cd90bf22af44308a870252158c2b8856d0ade032c121864b070a24ec4a5821516c61ea43df845d0f96023c0b283c3112605dc94d4003800600145528ab50a760c5c1ff8cd90d92105a002c0030d8e1d64605812920a23354002920900ae2a72001c003007e12bc552403f8002000c0578759181604940cf803e815f01e48738c2311523de478683710c1a0e82001c00108e6000c25692b9015e2a942c08a68815f000c23984ad0d8e1d64605812919aa02dc002c0050db20f340578892816f000495c8a5f0b8602dc2d481c721d9026e00085c30489000e000847301760df404d80030173478c97c400396024654239824b0eb20dc43fb80b900062b42033c079036e051c03340c5874e2ba205dd153181602ec0628ae915ae07f4543844b0d8e0c5c6968fed148a2d5459381df019314cc2d540c5a2a6302c0628ad9243a29f2062d195018a2b3c97c8d2d1fda385c18b908f0cca1712062d1950006487453d40bba2a6302c5528aad14ea2a84551872d148a34b470c80950db20afc311897d0382224a05cc78b181602ec56c8acd0802025470b83171de6182c1ff834304863f144968925017102ee000878b0b06465405d83c3079a0924437830d018a2b3c97c8d2d1c2e19948478a58818b46542d382728177465444988910a1202ec7f68003049e4be44ce8665062e423c4028b0081771094057c1771b69026e55289c3155a2a8455186c70eb204a466a8e190db205c43118893055e0f0c71781f7011f00041be8249011e219c4b081cb090e46b2047c00106fa0924185886f0d160c9412b8499235a09c2041c07915c22b3403dc60d0b1501e6196800080e30f647164057a5c207d2026cdf519ae2ac2006c5cb0b6e0052002c675080622ba000c0570001000e7f68e1704e5000600180c50002001400683a9023d001600080030752000400180c5005e0794002856d009a) (ReplayFast.packedGroup 6 0x2b643388ae080ef000c0848181020603740e281f703be067410281dd1cb6092c0f280771bea025c5b18ace83bb117401781dc83ef05fc0e541dd88ba018e0018063038a06740e5824b03b907d65ac811883e311cc0018109012606020a5c4ed09d6052c076806e83df0424239886e83db1bac193400184ea00020f5c4ab0001063e0c7800083d315f400041e386d6000209cc1390001077e133800083bb078c0004137826e0002082c10500010766144800082db05b400041d7867600020eac245000107466ce80008397086400041b5836a000203cc0790741072616a8000833f067c00041c780f208ca0e2c7d10001070e37380008383209c00041bd911200020d5c6ed0001050603c8140807b00f400041a788ca00020d1c1d5000106760d38000833707e400040e581ca00020ccc2170001064e4ff800083232d0c000418d97520002043c0870001061e1928000811302240004181839600020bfc96f000105e61f2800082ef10a40004173a60e00020b7c0790c7d05ae210800080c7018c000415fa02200020adc4bb0001055e4e88000829f4b4c000414b994600020a3d1b5000104f603c8586825f39a4000412b9d360002093c68b0001049650e8000824733bc0004121977a000208ecbfd000104665fd8000822f2ffc00040f981f20002089cb03000104461a7800082170d2c000410986420002083c3df0001040e1eb800081e70fa400040ef868a0002076c22b0001037e111800081bb0df400040d986fe000205fc24b017d035600083210dba03849838d3c817f000402584791ab102de00090cb177902ce53b875d156900861738020815b29ec3ae8ace804300041908020812b29dc3af8ab2804300c40258020805345548eb80790d92223c0c18003072643f47f38028804311e4010800d090e1eca025c00100620a7451686eb21961f5c0c04043a3ae1d64105404180020c2c1eb8ba9081e23749384037956a1d645594003800600dc02b8e94806f00040a78003008200dc0f280c7008602dc309804a808700040a78037008600dc0018367005e23746c58041067e031c930875908ba000418588910e0a023c1e1820510da219c0b682711ca247ca047c00119ca224201bc001000602cc04a8003006e010406380ad02fe31ac01a40418082000201bc001012a02b40018367006e031c04f807b057a02fc404808e817f000c04f80c7016e1874157408f80020c2c3b7895d22fa02fc04784a31aee19441358960811f0004185876f12ba45f437180cd015a023c73f854f096a09ac429835101da38ba047c00122fa023c4b040bf80020c2c3b7895d22fa1b8c05691bb141a33b402a88cd002a01bc0e88bff017e128c3db84951086133a05fc4cd108602fa03dc001019a02b43b780890676117403d917d0396081c5a481b510ce128c3bf848310721d4426482a704d605e41f0835080f70004078855d091a37d4276807a81a3204c2a98852819b1f8c00040cb80be2ac2064c0bd06f6054a04ac003012a015c063c37302a502ee5d18e2f10a9025600080950166000a05cc4c30a7d0256185809511e6000c1b380571aca39b42b08787017102c60008ae915c21d640978475016233c457740b991220f0c42b895f088502de1b98a60812b00040018095016700dc74a40958002053c01b8003012a0dcc52f40b19c5e16ea04acd65012a027e1b98a64812b0dcc70b8fed14d226dc53380950205022e3bc8ddc8017155c4068852800b00041be808a8007027c002800b00061b6c43a81e510220fac73f84971c1a401432c810104b60bb2005c0050166002c04fc0050162000c060814d01d202cc0d98725062e14ec66c8d390ce6027c847860b17221b5c3ca40b1800a02c407480b3000602dc1088c22816f053405a80f704c2336a05ac14d00a6030a058c00501d2000c058800791e6001a058c0050166305c08040af87f222bc91140ad86b60002021c0010112010a04fc317027902662c28000811f08941174075800211e410e89868067000436d9302800b001400183a9006500fe000876d0db64c0c655806f097e01d2019c0010006001401b88f3000e15843b680330db60d6c9818cab009e01bc042803f0f7e223c30382f50cb201d43098abd099622ba03ac0010eda1b6c9818cab00de076c479857707a61aa400a804d8606041a01fc0010eda1b6c9818cab00de45f423281db11e6001c0aa8c6910923cc43fa847504460d140ab81990c0e0b9c2b690e70b1a2af2019c0010006001401b88f3000e00cc924845d055e22443038183078600d4027803f0796011c0cd85770c26185c55b816501e62af2023c76d0d5231a46e481bb06060c2403780150a36154201fc079153a2a9c53a8aa31b02265c107863e806b00045ce80b5202100ce4798007101203dc03087bf1c5e223c0ed86070c261a849798abc800f000402380891491001600281e50006001c026802f0f7e11740218dbc800f0004002802f0006030422e803703ca025c6fa888f01320c5c56883530bb63b8a002c00100061db40198037000a001c01a86db0b022b5c5c58abc806b160456b8ae1157a09943a283f680670004001876d018200dc9248005000e043c18b8581165240dc56b8ae107fa3fb401982af08ba2bbc31088910d9207ec1cb81df0f3a1e7c297834280673fb485d82371012))) (q (q (ReplayFast.packedGroup 6 0x6204ec019005a017c001407380ae09f4530405f8212001436d84710ec61f4c40482e912ee087c3da86511c0e2bec249405189da13641ac402d8032015c001812300be160c063805b249201cc5748a8715de1d141208051005901ce00c80030246017c063805700b6492405a807311e61a4c0818109013a2b8c0d692e11a1614ec67b80a90cb224cc0b28da50552426c17380cf0d42042c0ed843b17ce152a04ec09d1bca1b3c37f8e6119aa06bc1aa409d9502090467b83c111520272039c0730b0604d45748aef053e1d1401640c780be000c00c80bf016b015c92480030726184c2b381b70e1a223c7ef8d8d0143141c09e405f8032000c091805f0142016c0538d3f02660742053c473049607bc0828193029616b202fc057003249240018123016a2ad455e805f1562046c053405f8006017c05f40b58032018e00181230496035202dc05714e229a40e68a6a8053159c26d401980ae00a40a9805b029a000c00c802f031207942b381b31efa00b469f811f022a0402010c021020e02d200cc0290192034c0748063003200a402b827d02a500664798693005209840c4805700b6053406180cb018e02f43b98ca70af6015c0a9814d036609e407380190c5605f406d909a81a700a408f80c9031203a411480d3018633d4110823701ba0c2c13882051cda2d8a069c02901861b1c074805b029a06cc0808cd519ea3794730866706a903260018029020603a402b815300c609f405a408f91e6023408180dd011d02d60848031039e0082031c029016a016e06480630052016c13081890006371404480bd000e00a407480c300ae054c0d9810101ea19745d380d3027615ec3ff840705c6115413782090a7a2182064c02900ae018c02d8089019202f40f28189000e00a4074805702a636ac0d981010476034c652813f02623a5a031c0630052047c02d818900ae054c0d98003020603ec20788dd02da02f42b6810f1e4e0f042de831906361fec086848081f7018c014805b01d208a407a82210006040c08480dd02fe04ac0c7805c81eb00a46a0810081a3040c23984ad015e07140b6816906ea0b12031c02900b607940748229023e030c0318d0f0179018e00181030052016c0f280e9045211cc08480dd038a060408584ed010e1364645835880b7015c0148153005e03a413e804a80b300bc031404b805e000c0f8847300b6040c038805909d613bc1db40298052012c6e28002819b011c032c40d00c9032e001810300ae04243b781b501ba0c2c0dd81eb05c2035c0bc88131bd502be0848d57017213ca041c10308f20a745168de309c21ef4162400d8006015c046821f0f7e223c303861d059a00343d88659168d015697381bc805711cc084810301ba07140c081f703be1364178401f8dc6202413690630b86026c02a801e8053000c1c98083015e1174157889112ca060c06580290056185c5598ab701a229da014c057010602bc065804f00960abc30380290aee011a014c083015e11744488029055d032e02b804b08ba2244157818312ca000c08183930ede037407f80cd005618940b782a902b603f40b3816902d61aa43728e5301ea1d3425380fb037902be02580830e4a000c3c586e3101209b405780210056069455e40af80ae02bc027804b0106000c06582bd0062038e0898055058902be04180af0005020e02580070096038c044845d00060e4c4488965055e060c041804b0112015c02780030206042408b82c5081604963b6913900aa155c2528b2d0992168408841178006012c0448113037a4b9c174809782ce1db489c8cc12436128c0b440839bea185c04b808315a203462bd816e8113000c081805702121dbc0c0830b011203440da82c511e607d41dd40e38006040c02581090dc62024046826d03ae038c3df8e2f111e03e430381110396016c5969139003d038e1368139025a0b140e580f903c101de0848103031a103c07e81bd25ce0442025c04b005e117403b80570006012c74a88911816079444786190c2e0e4c08b816f14fa2b6412088b681432af40718ab48097012c03b80a1022f302c6c5845d00060e4c447889102523f9c0c1816e80e311cc0848103049607bc0f192e703d9012e038804b00ae00ac530827d1579012e001804b08f200c402b807702060164089865907f222bc5438ae914e2090404e40cb8056271c0658abc80e301dc001808d020604241258e5b03ba2e8c00a8117111e1efc09680f1010e078c09281cb25ce01c43dc853723f9045e12581170c0e18340e888f300d10776081819b081a138a0e8c05706a619ac56b41178006042472d810300ae11cc018804b00b2074422d4097950e017c53d407780ee025c00180570212040c06e818d01fa042a04bc077000603fc08b8d8b08ba000c1c9889118160abc3138625012d045e0018077015f03fc057802b8c2600ac44740af8006015c06e810300ea00c402c81130cb202ba04bc16f02520ab456c8ae115b647c4985408f822e0c2c06b81db1c5e084a046c40b053606f2015c5670c26000c1c988930b1a0adc01580678a0e019a03bc0030212040c06e81c5033a04ac0fb81df00ee023c0f2818d081e00740de808d03a5023e02b80dd0006040c0c7810903ba07140c081f703be01dc04b8d8b011e299c13e8ae0812f362c001810909da13641ac8659011e) (ReplayFast.packedGroup 6 0x6a4008800d003a0024172875b0342092c00c8561021223cc0348e5b20c6190c0ee830901750026001810311e60684047816d00120bf200ec003002215b413d8246801b000c00881a105ba00340848103003a0ecc145401d80060b740a7801b9a7e0a0a008c003048e06a40d080110036007c01082b5003a0084081810911e60374185815f087205b417081db00ea0b1405c8787149230bc0f58359096e05e200fc00300360a2c12381a90d8e159412a401b8006004447981a90342091c00d802101a20ad400ed27705c9006e0018011095a23cc0d08247037e006c15a873f0971006e008824b095a11cc093809a8023000c00281a105ba0034008828b0c3a006c0188dc10225006e15780048023000c00681a90342091c00882e50eb601c400ccd6905690046001800d08e6040c08481a101ba07140ce8181021613b404981d903be15ac09b805124020462006c003037e0b7460b81a08017000c165400582c6000e00d80050eae002c00880330db600340018cab00de00640d980c1029a3714074805f03120a9408081db11e6040c00e86a1032a062c0d5812e803b00440028757001600cc36d800d0006048c655806f0206015c0278019036603040a68dc501d2017c0c482a50202158404281a711e6076c69d81091c62143c89c8db908462cca00dc011000a1d5c00580330db600340018123195601bc0818057009e00640d980c1029a3714074805f03120a940808561010a069c4798f310a96037c211815d016d0066001800b1b8a003400880c101690046001800b1b8a040c006800503ce030c00c814d006a014a006c00b000637140028757001a002c01986db195601bc0b8801b002215b4001839317aa00b4309858d008606da00dc0050eae003400580330db632ac037801100ae006c027800300fe058415e80e280230034060800a801b002c0018dc500360014008809500ae002c006845d009e000c0848cbb055e184c0668005159a1d7c53d4011801a006c002838b00ae013c00580030212040c0038e95055e00743038011003e059c01380910249009e0058003058a015490d401f8006040c0058057009e04240898d57024a0b12008c4730006075400881cb0b5a05dc2418168802311cc001800b000a1d5c0e180f90b42021c29c84a3236e13a403782c5022606f40b3828d0029003600d8005003e025402b800b00060e2c74a8011003a020c006401f80360014005838b00ae013c001804b1d2a007c00e401b8006048c00580031b8a000c005801901fe040c01a801b0c260abc0058057000604240dc801d0766027a00ec00b0e4a01240e8401b8006040c00580350032028c447805701ba01d40058003014603fc39283930c3a189431391d714ca273c448816f055a003411f87b10d921e7c08780e70b7a1dcc528400d801a002a00cc0890017002c002802f000600643ab80570212040c0c6840f11ba06f400d80fd022206ac0ab81d31b4e0c0c6448dc9110d006e02b800302662d6404e400b80320014001800b023e1d7409180bc8017006c00280190006048c00e80410166184c2b3800b0726163c02d802701b63f7c44980438142223a020c003020600143ab80570212019401b8be7013200a4160847902d202ba01bc1db00f9007600c801b001600140018123016601cc1c980ad0c3a016c64d8893111e0adc3df8029003a019c7ef401d8006040c084801d035604440b480ed02b50076001810300ae042407e801d03d20472014c6df0115007600287570006042406780ef0b2a11d4235400b800a0064001812302061d5c36e808d033203843e98cab02e6022c03781a703ba057400a81130846002a00dc019000a000c0918133015a029c0318d3f00b5004602b9249000a000c3c580210c261c347ef81b719ae00a428386fb056e004200cc00522a6000c00c82530081006600291530616000c0818757003a00644798dc902da1fd41fc88ad018a001200cc0050036006401b8043055d0076002801b003200dc8a980030726023c0218cdf1126223c2838140803700140618759023d00660029153000604240bf81c501ba0164078812b00ba010400c80ab01d10066002915300b2000c08480dd025605fc0e280f100ba010402b81810aba072c04382af0c0e11740ce810302b615ac5ac801d0232014490080b0800b000c002840f037a0634081801900ae042401788dd003603f40d5811102ae369c0e988c901220c0c69d88870d5e05ec5f38dee8037001446e802f0006103c0de818d03ca006402b809d030a06c45ac8be7003600740e480810542021c0ab409d820604242238d3b061237e40e9811101f23a32002c019000a0274054805702a603a413e80b5829a015c0a9807f047633da054c057000a054c07480190006048c110827d017d027600c80c1000a00640018123017a047c120814304bd01fe02b807f00050016002801900e7000c02b81231d2900160638005016a00b60398abc800b00b400c8005018e2af436d8763171600fc56b4005805a006401f802d00321d8c01980c7000604240028103013a015c92480c915a2299453d8ab10f6236ac0878d0b1b024b842de80a9063e059424b89331122369445b909b046e033c32881510356369c0cd40c980321d8c36d8057026a19846618bd314c22c246528e9715ee3802063c02d0182)) (q (ReplayFast.packedGroup 5 0x684005866b000e0a2c0048001034617ea005c005001200fc000400580060014003828b05ba000400487630db62e2a004c0030002002c00483a90341002600180090cd6001c14585fb00060034183800b0ac2000400488f3000e0a2c06c803900263b7c66c8c410292106c08180d6801b000c004866b0016001c14585fb11e6000440480610fb21db45ce81910e7a051a005c003000a0b740058df50011002e001800102ea20243df8159000600140058175005e0684003828b0012184c2b382dd0cba071a004c003001a001c1458565001200043b680f7060e003c0278191008e019412a400f8012000407b8035173a292407986a9188215da006c00901b2158496f80391dbe02e2004c00300160014003828b05ba18740f281a1052601e2003c0010182001c00083a9000e00240f280030b2d001e003800305ba00241418d3f000600140058001001a00ac16e80a305320ad42398393035234b444782950c0e188c0b782a9001e004403780f9004616b2008c0010eda00240278103021212342ae855109920b143a4812107724b9c04b400f88e607bc0e081c3039500360068007800e0002006c003001a0b940df81a10012005c141400d8006001400082dd01ba01ea004c003029e0034017830700110036001814f037e06841ff819f060100060018001005e2374007800d026600440a480e50206063420781bd01fa06ac0ab8da7009a0a82008c003048e003c006800103ca04cc01781450569003e001824700020034007802504a60a0c172810f04820dbc03b8003217606fa007c003000200340d48247005e0ad4367803b033e003c172804f0eb6170c02284750e05003e0008253001b000c00081e505ba091c01782b50d9e0024072801a8013000c0f2856d04a900060018009034219ac000800d05160044084800f0fce1fa40a385fa801f001400181a10012003c01d8df505ba000433588f3001a0a2c0aa854b032e0c0c00a854925be17ea008c003001a0024007814904a1003e0018001001200343e986dd034219ac14585670ef232ac0148199030e051c6528282801b001400180090002003401d8df502660b72006c143000100260018011001e00040d08247001a0ad401d800300120b7408181090ef203ac03280371bca2f9c04c865900520b0403640118002029c007c003048e003415a81a11e1206fa006c003001a1fd400081a1014a000c66182dc801b0004125800e8013000c0028cbb0515000600181a90342091c008800d003a0024172875b003e0064001866b051617ec04685610206042447980d9189a4b7c06b80130a9215040008e8500d600f200fc003048e) (ReplayFast.packedGroup 0 0x100121d8c36d800511e6000c43a85150ac211b40f940038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458062 : (runProg 6 (evenMask 217) (s2458062,get4 s2458062 0) p2458062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h43 h44 h56 h58 h59 h61 h64 h91 h96 h100 h107 h120 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458062 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z837 65),Z3952,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1549,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z301 71),(R Z3099 u122 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,Z4043,Z1019,Z1019⟩,(R u100 Z1720 100),Z2418⟩,⟨⟨Z472,Z3327,Z472,Z472⟩,(R u120 Z1196 120),(R u6 Z1920 6),Z2560⟩,⟨⟨(R u6 Z651 6),Z3696,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1414 96),(R Z2112 u107 107),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2846,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3976,Z876,Z876⟩,(R u96 Z1617 96),Z2343⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z4082,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1773 100),Z2462⟩,⟨⟨Z532,Z3390,Z532,Z532⟩,(R u121 Z1249 121),Z1958,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z694 7),Z3854,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1453 u61 61) u157 157),Z2158,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2898 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z907 27),Z4000,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u96 Z1634 96),Z2367⟩,⟨⟨(R u65 Z403 65),Z3257,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),Z4133,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1841 100),Z2486⟩,⟨⟨Z576,Z3500,Z576,Z576⟩,Z1303,(R u71 Z1999 71),Z2633⟩,⟨⟨(R u71 Z730 71),Z3908,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1480 u125 125),(R (R (R u43 Z2196 43) u59 59) u171 171),Z2758⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z975 u148 148),Z4021,(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1661 u161 161),(R u43 Z2388 43)⟩,⟨⟨Z442,(R u120 Z3301 120),Z442,Z442⟩,⟨(R u71 Z1139 71),Z4152,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1881,(R u121 Z2523 121)⟩,⟨⟨Z616,Z3613,Z616,Z616⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u120 (R u100 Z2054 100) 120),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨Z792,Z3934,Z792,Z792⟩,Z1513,Z2281,Z2787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2833 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3962,Z849,Z849⟩,(R Z1558 u32 32),Z2330⟩,⟨⟨(R u71 Z309 71),(R Z3104 u122 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1028 u5 5),Z4049,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1725,(R Z2430 u107 107)⟩,⟨⟨(R u43 Z478 43),Z3353,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u120 (R u96 Z1204 96) 120),(R u6 Z1925 6),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u70 Z667 70),Z3757,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1418 96),Z2126,(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2858,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3980,Z886,Z886⟩,(R u96 Z1621 96),Z2351⟩,⟨⟨(R u1 Z370 1),Z3231,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z4087,Z1057,Z1057⟩,(R Z1798 u107 107),Z2466⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3417,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u121 Z1261 121),(R u7 Z1968 7),Z2601⟩,⟨⟨(R u7 Z701 7),Z3896,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1457,(R Z2166 u122 122),Z2733⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u120 Z2902 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z925,Z4004,Z925,Z925⟩,(R u96 Z1638 96),Z2372⟩,⟨⟨(R u65 Z411 65),(R Z3261 u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1103 70),Z4138,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1848 100),(R u57 Z2493 57)⟩,⟨⟨Z580,Z3519,Z580,Z580⟩,(R Z1317 u122 122),(R u71 Z2004 71),Z2640⟩,⟨⟨Z746,Z3918,Z746,Z746⟩,Z1488,(R u100 Z2263 100),Z2762⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2942 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z979,Z4026,Z979,Z979⟩,(R u65 Z1676 65),(R u43 Z2393 43)⟩,⟨⟨Z450,(R u120 (R u96 Z3305 96) 120),Z450,Z450⟩,⟨(R u71 Z1148 71),Z4157,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1889,(R u121 Z2531 121)⟩,⟨⟨Z625,Z3641,Z625,Z625⟩,(R u27 Z1377 27),(R u57 Z2072 57),Z2677⟩,⟨⟨(R u1 Z802 1),Z3938,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1518 96),(R (R Z2300 u61 61) u173 173),(R u120 Z2792 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2837 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3966,Z860,Z860⟩,(R u96 Z1569 96),Z2334⟩,⟨⟨(R u71 Z313 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z4056,Z1035,Z1035⟩,(R u100 Z1733 100),(R Z2434 u107 107)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3376,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u57 Z1223 57),(R u70 Z1941 70),Z2573⟩,⟨⟨(R u70 Z674 70),Z3816,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1425 u91 91),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2704⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2889 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z3984,Z895,Z895⟩,(R u96 Z1625 96),Z2358⟩,⟨⟨(R u1 Z379 1),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z4115,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1830 100),Z2471⟩,⟨⟨Z560,Z3446,Z560,Z560⟩,Z1275,(R u7 Z1976 7),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z714 71),Z3900,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1465,(R u43 Z2181 43),Z2742⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2907 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z945 u91 91),Z4010,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u1 Z1647 1),Z2378⟩,⟨⟨Z424,Z3293,Z424,Z424⟩,⟨(R u7 Z1118 7),Z4142,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,(R u57 Z2502 57)⟩,⟨⟨(R Z601 u5 5),Z3545,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1321 u122 122),(R u100 Z2038 100),Z2644⟩,⟨⟨(R u96 Z768 96),Z3924,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1500,(R u100 Z2267 100),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z3026 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z4031,Z999,Z999⟩,(R u65 Z1684 65),Z2398⟩,⟨⟨Z457,(R u96 Z3309 96),Z457,Z457⟩,⟨(R u71 Z1155 71),Z4165,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1900 u69 69),Z2542⟩,⟨⟨Z633,Z3651,Z633,Z633⟩,(R u27 Z1384 27),(R u57 (R u43 Z2080 43) 57),(R u100 Z2681 100)⟩,⟨⟨(R Z814 u145 145),Z3942,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1523 96),Z2304,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2841 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z871,Z3970,Z871,Z871⟩,(R Z1586 u91 91),Z2339⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3198,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1043,Z4061,Z1043,Z1043⟩,(R u43 Z1757 43),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3384,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1949 70),Z2586⟩,⟨⟨Z682,Z3821,Z682,Z682⟩,Z1431,Z2147,Z2719⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2893 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z900 27),Z3994,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u96 Z1629 96),Z2362⟩,⟨⟨(R Z391 u137 137),Z3247,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1086 70),Z4120,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1836 100),Z2482⟩,⟨⟨Z569,Z3472,Z569,Z569⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1991 71),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z723 71),Z3904,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1476 u125 125),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2911 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z4014,Z951,Z951⟩,(R u1 Z1655 1),Z2382⟩,⟨⟨Z433,(R u96 Z3297 96),Z433,Z433⟩,⟨(R u7 Z1126 7),Z4147,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1874 u5 5),Z2511⟩,⟨⟨Z609,Z3602,Z609,Z609⟩,(R u27 Z1336 27),(R u120 Z2045 120),Z2649⟩,⟨⟨(R u96 Z777 96),Z3928,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1509 96),Z2276,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3052,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z4039,Z1003,Z1003⟩,Z1701,Z2410⟩,⟨⟨Z466,Z3319,Z466,Z466⟩,(R (R Z1187 u32 32) u56 56),(R u6 Z1912 6),Z2551⟩,⟨⟨(R u6 Z644 6),Z3668,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1391,(R u121 Z2098 121),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u65 Z828 65),Z3946,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1534,Z2317,Z2818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2824,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z840,Z3957,Z840,Z840⟩,Z1550,(R Z2327 u125 125)⟩,⟨⟨(R u71 Z302 71),(R Z3100 u122 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1022,Z4045,Z1022,Z1022⟩,(R u100 Z1721 100),Z2422⟩,⟨⟨Z473,Z3328,Z473,Z473⟩,(R u120 (R u96 Z1198 96) 120),(R u6 Z1921 6),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u6 Z653 6),Z3746,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,Z2117,(R u120 (R u100 Z2690 100) 120)⟩⟩,⟨⟨⟨Z35,Z2847,Z35,Z35⟩,⟨Z880,Z3977,Z880,Z880⟩,(R u96 Z1618 96),Z2345⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1054 u69 69),Z4083,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1775 100),Z2463⟩,⟨⟨Z538,Z3412,Z538,Z538⟩,(R u121 Z1251 121),(R u7 Z1962 7),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z695 7),Z3866,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1454 u61 61) u157 157),Z2161,Z2729⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2899 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z913 27),Z4001,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u96 Z1635 96),Z2368⟩,⟨⟨(R u65 Z405 65),(R Z3258 u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),Z4134,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1842 100),Z2487⟩,⟨⟨Z577,Z3501,Z577,Z577⟩,Z1307,(R u71 Z2000 71),Z2637⟩,⟨⟨(R u71 Z732 71),Z3911,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,(R u100 Z2260 100),Z2759⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z2936 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z976 u148 148),Z4023,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u65 Z1670 65),(R u43 Z2389 43)⟩,⟨⟨Z443,Z3302,Z443,Z443⟩,⟨(R u71 Z1142 71),Z4153,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1883,(R u121 Z2525 121)⟩,⟨⟨Z618,Z3632,Z618,Z618⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),Z2064,(R u120 Z2674 120)⟩,⟨⟨(R u1 Z795 1),Z3935,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1514,Z2283,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2834 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z3963,Z854,Z854⟩,(R u96 Z1562 96),Z2331⟩,⟨⟨(R u71 Z310 71),Z3158,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1031,Z4052,Z1031,Z1031⟩,Z1727,(R Z2431 u107 107)⟩,⟨⟨(R u27 Z480 27),Z3372,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u120 (R u96 Z1207 96) 120),(R u70 Z1935 70),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z668 70),Z3769,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1419 96),Z2135,Z2700⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2886 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3981,Z889,Z889⟩,(R u96 Z1622 96),Z2353⟩,⟨⟨(R u1 Z373 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z4088,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1826 100),Z2467⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3441,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R Z1263 u91 91),(R u7 Z1971 7),Z2606⟩,⟨⟨(R u7 Z703 7),Z3897,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1459,(R Z2167 u122 122),Z2736⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u120 Z2903 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z928,Z4005,Z928,Z928⟩,(R u96 Z1639 96),Z2374⟩,⟨⟨(R u65 Z412 65),(R Z3263 u125 125),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1105,Z4139,Z1105,Z1105⟩,(R u100 Z1849 100),(R u57 Z2496 57)⟩,⟨⟨Z590,Z3521,Z590,Z590⟩,(R Z1318 u122 122),Z2005,Z2641⟩,⟨⟨Z752,Z3921,Z752,Z752⟩,Z1490,(R u100 Z2264 100),Z2770⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z2943 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z980,Z4027,Z980,Z980⟩,(R u65 Z1679 65),(R u43 Z2394 43)⟩,⟨⟨Z451,(R u96 Z3306 96),Z451,Z451⟩,⟨(R u71 Z1150 71),Z4159,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1890,(R u121 Z2532 121)⟩,⟨⟨(R Z627 u69 69),Z3642,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1378 27),(R u57 Z2074 57),(R u120 Z2678 120)⟩,⟨⟨(R u1 Z804 1),Z3939,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1519 96),(R (R Z2301 u61 61) u173 173),(R u120 Z2793 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2838 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3967,Z863,Z863⟩,(R u96 Z1570 96),Z2335⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z4057,Z1037,Z1037⟩,Z1736,Z2435⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3378,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u57 Z1225 57),(R u70 Z1944 70),Z2574⟩,⟨⟨(R u70 Z676 70),Z3817,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,(R (R Z2142 u58 58) u170 170),Z2706⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2890 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3987,Z896,Z896⟩,(R u96 Z1626 96),Z2359⟩,⟨⟨(R u1 Z382 1),Z3243,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1074 6),Z4116,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1831 100),Z2473⟩,⟨⟨Z563,Z3469,Z563,Z563⟩,Z1277,(R u7 Z1977 7),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z717 71),Z3901,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1466,(R u43 Z2183 43),Z2745⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2908 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z948 u91 91),Z4011,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1649 1),Z2379⟩,⟨⟨Z425,(R u96 Z3294 96),Z425,Z425⟩,⟨(R u7 Z1120 7),Z4144,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1860,(R u57 Z2503 57)⟩,⟨⟨(R Z602 u5 5),Z3546,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1327 27),(R u120 Z2040 120),Z2645⟩,⟨⟨(R u96 Z771 96),Z3925,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1502 u32 32),Z2268,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z3027 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z4032,Z1000,Z1000⟩,Z1687,(R u43 Z2399 43)⟩,⟨⟨Z459,(R u120 (R u96 Z3310 96) 120),Z459,Z459⟩,⟨(R u71 Z1156 71),Z4166,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1901 u69 69),Z2545⟩,⟨⟨(R u6 Z638 6),Z3661,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1385 27),(R u57 Z2081 57),Z2682⟩,⟨⟨(R u65 Z821 65),Z3943,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1525,Z2306,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2843,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,Z3973,Z872,Z872⟩,(R u96 Z1614 96),Z2340⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3204,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1045,Z4062,Z1045,Z1045⟩,(R u43 Z1760 43),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3385,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1950 70),(R Z2588 u122 122)⟩,⟨⟨Z686,Z3823,Z686,Z686⟩,Z1434,Z2152,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2895 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z3997,Z902,Z902⟩,(R u96 Z1630 96),Z2363⟩,⟨⟨(R u65 Z396 65),Z3254,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4121,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1837 100),Z2483⟩,⟨⟨Z572,Z3488,Z572,Z572⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z1993 71),Z2623⟩,⟨⟨(R u71 Z726 71),Z3905,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1477 u125 125),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z2926 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,Z4015,Z954,Z954⟩,(R u1 Z1656 1),(R u43 Z2383 43)⟩,⟨⟨Z434,(R u120 Z3298 120),Z434,Z434⟩,⟨(R u7 Z1127 7),Z4148,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1875 u5 5),(R u121 Z2516 121)⟩,⟨⟨Z610,Z3603,Z610,Z610⟩,(R u27 Z1339 27),(R u100 Z2048 100),Z2651⟩,⟨⟨(R u96 Z781 96),Z3929,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1510 96),Z2277,Z2784⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3088,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z4040,Z1004,Z1004⟩,Z1710,Z2411⟩,⟨⟨Z468,Z3320,Z468,Z468⟩,(R u96 Z1191 96),(R u6 Z1914 6),Z2553⟩,⟨⟨(R u6 Z647 6),Z3670,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1395,(R u121 Z2100 121),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z830 65),Z3947,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1545 27),Z2320,Z2819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2829 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,Z3958,Z845,Z845⟩,(R u27 Z1552 27),(R Z2328 u125 125)⟩,⟨⟨(R u71 Z303 71),(R Z3101 u122 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),Z4046,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1722 100),Z2424⟩,⟨⟨Z474,Z3351,Z474,Z474⟩,(R u96 Z1200 96),(R u6 Z1923 6),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z3749,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1416,Z2122,(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2849,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3978,Z882,Z882⟩,(R u96 Z1619 96),Z2346⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3210 u122 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1055 u69 69),Z4084,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1778 100),Z2464⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3413,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u121 Z1252 121),(R u7 Z1965 7),Z2594⟩,⟨⟨(R u7 Z697 7),Z3868,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1455,(R Z2164 u122 122),Z2730⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2900 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z916 27),Z4002,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u96 Z1636 96),Z2369⟩,⟨⟨(R u65 Z408 65),(R Z3259 u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1100 70),Z4135,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1846 100),Z2488⟩,⟨⟨Z578,Z3505,Z578,Z578⟩,Z1309,(R u71 Z2002 71),Z2638⟩,⟨⟨Z735,Z3912,Z735,Z735⟩,Z1486,Z2261,Z2760⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z2937 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z977 u148 148),Z4024,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u65 Z1673 65),Z2390⟩,⟨⟨Z446,(R u96 Z3303 96),Z446,Z446⟩,⟨(R u71 Z1144 71),Z4155,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1884,(R u121 Z2528 121)⟩,⟨⟨Z619,Z3633,Z619,Z619⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u57 (R u43 Z2067 43) 57),Z2675⟩,⟨⟨(R u1 Z798 1),Z3936,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1516,(R (R Z2297 u61 61) u173 173),(R u120 Z2790 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2835 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3964,Z856,Z856⟩,(R u96 Z1563 96),Z2332⟩,⟨⟨(R u71 Z311 71),Z3178,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z4054,Z1032,Z1032⟩,(R u100 Z1730 100),Z2432⟩,⟨⟨(R u43 Z481 43),Z3373,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1216,(R u70 Z1938 70),Z2570⟩,⟨⟨(R u70 Z670 70),Z3793,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1420 96),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2701⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2887 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3982,Z892,Z892⟩,(R u96 Z1623 96),Z2356⟩,⟨⟨(R u1 Z376 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1065 6),Z4089,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1827 100),Z2468⟩,⟨⟨Z557,Z3443,Z557,Z557⟩,Z1269,(R u7 Z1973 7),Z2607⟩,⟨⟨(R u7 Z704 7),Z3898,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1460,(R Z2168 u122 122),Z2738⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u120 Z2904 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z931,Z4006,Z931,Z931⟩,Z1640,Z2376⟩,⟨⟨Z417,Z3291,Z417,Z417⟩,⟨Z1110,Z4140,Z1110,Z1110⟩,(R u100 Z1850 100),(R u57 Z2497 57)⟩,⟨⟨Z596,Z3522,Z596,Z596⟩,(R Z1319 u122 122),Z2011,Z2642⟩,⟨⟨(R Z760 u32 32),Z3922,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1491,Z2265,Z2771⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z2944 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z4029,Z986,Z986⟩,(R u65 Z1681 65),(R u43 Z2395 43)⟩,⟨⟨Z453,(R u120 Z3307 120),Z453,Z453⟩,⟨(R u71 Z1152 71),Z4160,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1892,Z2537⟩,⟨⟨(R Z628 u69 69),Z3644,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1379 27),(R u57 (R u43 Z2076 43) 57),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u1 Z806 1),Z3940,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1520 96),(R (R Z2302 u61 61) u173 173),(R u120 Z2794 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2839 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3968,Z866,Z866⟩,Z1575,Z2336⟩,⟨⟨Z315,(R (R (R Z3182 u61 61) u64 64) u190 190),Z315,Z315⟩,⟨Z1039,Z4058,Z1039,Z1039⟩,Z1744,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z501,Z3380,Z501,Z501⟩,(R u57 Z1226 57),(R u70 Z1946 70),Z2577⟩,⟨⟨(R u70 Z677 70),Z3818,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1429,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2707⟩⟩,⟨⟨⟨Z88,(R u120 Z2891 120),Z88,Z88⟩,⟨Z897,Z3988,Z897,Z897⟩,(R u96 Z1627 96),Z2360⟩,⟨⟨(R u1 Z385 1),Z3244,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z4117,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1832 100),Z2474⟩,⟨⟨Z565,Z3470,Z565,Z565⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1978 7),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z720 71),Z3902,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,(R u43 Z2185 43),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2909 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z949 u91 91),Z4012,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1650 1),Z2380⟩,⟨⟨Z428,(R u120 Z3295 120),Z428,Z428⟩,⟨(R u7 Z1122 7),Z4145,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1866,(R u57 Z2505 57)⟩,⟨⟨(R Z604 u5 5),Z3550,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u27 Z1333 27),(R u100 Z2042 100),Z2646⟩,⟨⟨Z772,Z3926,Z772,Z772⟩,(R Z1505 u32 32),(R u100 Z2269 100),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z3036 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z4034,Z1001,Z1001⟩,Z1693,(R u43 Z2401 43)⟩,⟨⟨Z460,Z3317,Z460,Z460⟩,⟨Z1158,Z4167,Z1158,Z1158⟩,(R Z1902 u69 69),Z2547⟩,⟨⟨(R u6 Z641 6),Z3663,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1389,(R u57 Z2083 57),(R u100 Z2683 100)⟩,⟨⟨(R u65 Z824 65),Z3944,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1526,Z2311,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2844,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z3974,Z873,Z873⟩,(R u96 Z1615 96),Z2341⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,Z4079,Z1048,Z1048⟩,(R u43 Z1763 43),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z527,Z3386,Z527,Z527⟩,(R u57 Z1234 57),(R u70 Z1951 70),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z688 7),Z3824,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1450 u61 61) u157 157),Z2154,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2896 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z903 27),Z3998,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1631 96),Z2365⟩,⟨⟨(R u65 Z399 65),Z3255,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4122,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1838 100),Z2484⟩,⟨⟨Z574,Z3491,Z574,Z574⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1994 71),Z2625⟩,⟨⟨(R u71 Z727 71),Z3906,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z2927 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z972 u148 148),Z4016,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u1 Z1658 1),Z2385⟩,⟨⟨Z437,(R u120 (R u96 Z3299 96) 120),Z437,Z437⟩,⟨(R u7 Z1129 7),Z4150,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1876 u5 5),(R u121 Z2519 121)⟩,⟨⟨Z612,Z3606,Z612,Z612⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u120 (R u100 Z2049 100) 120),Z2656⟩,⟨⟨(R u96 Z784 96),Z3930,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1511 96),Z2278,Z2785⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3097,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z4041,Z1013,Z1013⟩,(R Z1715 u36 36),Z2412⟩,⟨⟨Z469,Z3321,Z469,Z469⟩,(R u120 Z1193 120),(R u6 Z1915 6),Z2554⟩,⟨⟨(R u6 Z648 6),Z3689,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1412 96),(R u121 Z2107 121),(R u100 Z2687 100)⟩,⟨⟨(R u65 Z832 65),Z3948,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1546 27),(R Z2323 u125 125),Z2820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2830 u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z3961,Z847,Z847⟩,(R u27 Z1553 27),Z2329⟩,⟨⟨(R u71 Z308 71),(R Z3102 u122 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z4047,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1724,(R Z2429 u107 107)⟩,⟨⟨(R u27 Z477 27),Z3352,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u120 Z1202 120),(R u6 Z1924 6),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),Z3756,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1417,Z2124,(R u120 (R u100 Z2692 100) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2850,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3979,Z884,Z884⟩,(R u96 Z1620 96),Z2348⟩,⟨⟨Z368,Z3211,Z368,Z368⟩,⟨(R Z1056 u69 69),Z4085,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1784,Z2465⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3415,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u121 Z1260 121),(R u7 Z1967 7),Z2598⟩,⟨⟨(R u7 Z700 7),Z3895,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1456,Z2165,Z2732⟩⟩,⟨⟨⟨Z141,(R u120 Z2901 120),Z141,Z141⟩,⟨Z921,Z4003,Z921,Z921⟩,(R u96 Z1637 96),Z2371⟩,⟨⟨(R u65 Z409 65),(R Z3260 u125 125),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1102 70),Z4137,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1847 100),(R u57 Z2490 57)⟩,⟨⟨Z579,Z3517,Z579,Z579⟩,Z1312,(R u71 Z2003 71),Z2639⟩,⟨⟨Z739,Z3917,Z739,Z739⟩,Z1487,Z2262,Z2761⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u121 Z2938 121),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z978,Z4025,Z978,Z978⟩,(R u65 Z1675 65),Z2392⟩,⟨⟨Z448,(R u120 Z3304 120),Z448,Z448⟩,⟨(R u71 Z1146 71),Z4156,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1886,(R u121 Z2529 121)⟩,⟨⟨Z622,Z3635,Z622,Z622⟩,Z1375,(R u57 Z2070 57),(R u100 Z2676 100)⟩,⟨⟨(R u1 Z800 1),Z3937,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1517,(R (R Z2299 u61 61) u173 173),(R u120 Z2791 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2836 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3965,Z858,Z858⟩,(R u96 Z1564 96),Z2333⟩,⟨⟨(R u71 Z312 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z4055,Z1034,Z1034⟩,(R u100 Z1731 100),(R Z2433 u107 107)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3375,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1940 70),Z2571⟩,⟨⟨(R u70 Z673 70),Z3810,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1421,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2703⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2888 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3983,Z894,Z894⟩,(R u96 Z1624 96),Z2357⟩,⟨⟨(R u1 Z377 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1067 6),Z4114,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1828 100),Z2470⟩,⟨⟨Z559,Z3445,Z559,Z559⟩,Z1274,(R u7 Z1974 7),Z2613⟩,⟨⟨(R u7 Z706 7),Z3899,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,(R Z2169 u122 122),Z2739⟩⟩,⟨⟨⟨Z188,(R u120 Z2906 120),Z188,Z188⟩,⟨Z937,Z4009,Z937,Z937⟩,(R u1 Z1644 1),Z2377⟩,⟨⟨Z421,(R u120 Z3292 120),Z421,Z421⟩,⟨(R u7 Z1116 7),Z4141,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1851 100),(R u57 Z2499 57)⟩,⟨⟨Z599,Z3524,Z599,Z599⟩,(R Z1320 u122 122),(R (R Z2034 u36 36) u56 56),Z2643⟩,⟨⟨(R Z763 u32 32),Z3923,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1499,(R u100 Z2266 100),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z4030,Z998,Z998⟩,(R u65 Z1682 65),Z2396⟩,⟨⟨Z454,(R u120 (R u96 Z3308 96) 120),Z454,Z454⟩,⟨(R u71 Z1153 71),Z4161,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1895,Z2541⟩,⟨⟨(R Z631 u69 69),Z3645,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1383 27),(R u57 (R u43 Z2078 43) 57),(R u120 Z2680 120)⟩,⟨⟨(R u1 Z811 1),Z3941,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1522 96),Z2303,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2840 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3969,Z868,Z868⟩,Z1576,Z2337⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z4060,Z1041,Z1041⟩,Z1746,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3382,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1947 70),Z2583⟩,⟨⟨(R u70 Z679 70),Z3820,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1430,Z2144,Z2712⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2892 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3993,Z898,Z898⟩,(R u96 Z1628 96),Z2361⟩,⟨⟨(R u1 Z386 1),Z3245,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z4118,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1833 100),Z2476⟩,⟨⟨Z566,Z3471,Z566,Z566⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1988 71),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z721 71),Z3903,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1475,(R u43 Z2188 43),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2910 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z950 u91 91),Z4013,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1653 1),Z2381⟩,⟨⟨Z431,Z3296,Z431,Z431⟩,⟨(R u7 Z1124 7),Z4146,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1869,(R u57 Z2506 57)⟩,⟨⟨Z607,Z3598,Z607,Z607⟩,(R u27 Z1334 27),(R u120 (R u100 Z2043 100) 120),Z2647⟩,⟨⟨(R u96 Z775 96),Z3927,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1508 96),(R Z2272 u107 107),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3050 u91 91) u107 107),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1002,Z4037,Z1002,Z1002⟩,Z1698,Z2406⟩,⟨⟨Z463,Z3318,Z463,Z463⟩,Z1163,Z1905,Z2548⟩,⟨⟨(R u6 Z642 6),Z3665,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1390,(R u121 Z2096 121),(R u120 Z2684 120)⟩,⟨⟨(R u65 Z826 65),Z3945,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1532,Z2315,Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2845,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z3975,Z875,Z875⟩,(R u96 Z1616 96),Z2342⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z4081,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1769 u36 36),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z528,Z3388,Z528,Z528⟩,(R u57 Z1235 57),Z1952,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3825,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1451 u61 61) u157 157),Z2156,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2897 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,Z3999,Z905,Z905⟩,(R u96 Z1632 96),Z2366⟩,⟨⟨(R u65 Z402 65),Z3256,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z4132,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1839 100),Z2485⟩,⟨⟨Z575,Z3495,Z575,Z575⟩,Z1301,(R u71 Z1997 71),Z2632⟩,⟨⟨(R u71 Z729 71),Z3907,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1479 u125 125),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z2753⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z2928 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z973 u148 148),Z4018,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u1 Z1659 1),(R u43 Z2387 43)⟩,⟨⟨Z440,(R u96 Z3300 96),Z440,Z440⟩,⟨(R u7 Z1130 7),Z4151,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1880,(R u121 Z2522 121)⟩,⟨⟨Z613,Z3610,Z613,Z613⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u120 Z2051 120),Z2662⟩,⟨⟨Z787,Z3933,Z787,Z787⟩,Z1512,Z2280,Z2786⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3098,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1017,Z4042,Z1017,Z1017⟩,(R Z1716 u36 36),Z2416⟩,⟨⟨Z471,Z3323,Z471,Z471⟩,(R u96 Z1194 96),(R u6 Z1918 6),Z2557⟩,⟨⟨(R u6 Z650 6),Z3690,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1413 96),(R u121 Z2109 121),Z2688⟩,⟨⟨(R u65 Z835 65),Z3951,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1547 27),(R Z2325 u125 125),Z2821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458062 ok2458062)
