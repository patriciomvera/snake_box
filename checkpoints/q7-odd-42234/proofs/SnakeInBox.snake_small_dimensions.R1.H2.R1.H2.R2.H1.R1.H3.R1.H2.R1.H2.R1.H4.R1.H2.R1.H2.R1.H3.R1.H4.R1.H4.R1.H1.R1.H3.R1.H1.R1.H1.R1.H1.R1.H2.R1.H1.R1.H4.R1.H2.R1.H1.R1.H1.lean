import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2267137 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (lf 12819243183) (lf 1513254010252525640) (lf 130307900350637)) (node (node (lf 118208171548823) (lf 138552693194836) (lf 118208171548823) (lf 118208171548823)) (lf 105015911276699) (lf 136903761928345) (lf 25233924200)) (node (lf 14966595743) (lf 55530505183301) (lf 6376005665) (lf 3383707)) (node (lf 57727649128457) (lf 8560262142083443769540) (lf 1908841) (lf 3375445))) (node (node (node (lf 1417373) (lf 139648178307096) (lf 1417373) (lf 1417373)) (lf 11879686313) (lf 14295916739) (lf 69826438324271)) (node (node (lf 6789122479188201341064) (lf 138553766936676) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100906021021) (lf 122610245066907) (lf 25502392380)) (node (lf 1335331) (lf 1026937276696404162) (lf 15369789635) (lf 3195157)) (node (lf 1400875) (lf 129206509461699) (lf 15638257865) (lf 3375457))) (node (node (node (lf 5570224147) (lf 1753174) (lf 5570224147) (lf 5570224147)) (lf 12819259559) (lf 119311307415701) (lf 140203773485263)) (node (lf 120409073885339) (lf 140200551866527) (lf 995415378645057692) (lf 210015244501054)) (node (lf 8338730055520019054755) (lf 127007486189767) (lf 128108474425509) (lf 3326247)) (node (lf 1053944579064430763) (lf 14027432133) (lf 59930565173323) (lf 3391851))) (node (node (node (lf 1243039678521843730) (lf 138550948364346) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 136901614182553) (lf 122609976631447) (lf 17248886993)) (node (lf 12684861595) (lf 5570617411) (lf 69825364451407) (lf 141304291885304)) (node (lf 1324083581899038754) (lf 12101532530700077023300) (lf 13208337187768711561254) (lf 3522881)) (node (lf 11879686309) (lf 7449731143) (lf 1941613) (lf 3424633)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (lf 16040452267) (lf 114912791199944) (lf 15906676941)) (node (node (lf 14429642899) (lf 126458199326806) (lf 14429642899) (lf 14429642899)) (lf 855787295844155546) (lf 1117012018828214424) (lf 206716307046456)) (node (lf 12819095703) (lf 11953940561512800755778) (lf 193520355377184) (lf 3178765)) (node (lf 97318121824421) (lf 8560262142083443753096) (lf 66527500755017) (lf 3490133))) (node (node (node (lf 647199) (lf 116559507521576) (lf 647199) (lf 647199)) (lf 3959840787) (lf 14430134419) (lf 13503584176538449985582)) (node (node (lf 7969822190145161560200) (lf 138553901154406) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 138551150084252) (lf 999920078253867162) (lf 141304224653501)) (node (lf 2886000675) (lf 47833655337027) (lf 15504007331) (lf 3211543)) (node (lf 96218878664867) (lf 1053955576194228418) (lf 128108608430249) (lf 3514795))) (node (node (node (lf 12013707411) (lf 1917034) (lf 12013707411) (lf 12013707411)) (lf 104465954128022) (lf 990910679573217428) (lf 9372022478413690945710)) (node (lf 120409073868947) (lf 4228358201) (lf 1826911) (lf 141304358887615)) (node (lf 1315075283132653602) (lf 127008023044291) (lf 130307497435301) (lf 3457325)) (node (lf 3020251173) (lf 15906480325) (lf 13355938164155175485482) (lf 3244399))) (node (node (node (lf 117108525703317) (lf 125357748158536) (lf 117108525703317) (lf 117108525703317)) (lf 34638576115739) (lf 972895731106496662) (lf 1071986469257216176)) (node (lf 12684861589) (lf 14161584323) (lf 122610245099727) (lf 3219847)) (node (lf 11745435815) (lf 119310502125765) (lf 128108608643239) (lf 3342661)) (node (lf 15906218149) (lf 14966989007) (lf 68726792478797) (lf 3539321)))) (node (node (node (node (lf 40134926082057) (lf 109961363914776) (lf 40134926082057) (lf 40134926082057)) (lf 8781505959783715651750) (lf 5704933443) (lf 139104127590605)) (node (node (lf 18143619768341) (lf 139652339056726) (lf 18143619768341) (lf 18143619768341)) (lf 4094124077) (lf 1558295504352788506) (lf 136904835801273)) (node (lf 1318945) (lf 125907840311491) (lf 7181475939) (lf 3326221)) (node (lf 128105521160359) (lf 58829979607107) (lf 66527500738601) (lf 3473751))) (node (node (node (lf 1695919) (lf 126455112319016) (lf 1695919) (lf 1695919)) (lf 1466515) (lf 1744981) (lf 16040943791)) (node (node (lf 50031738707987) (lf 139653681234026) (lf 50031738707987) (lf 50031738707987)) (lf 8523341871) (lf 121510733455565) (lf 140754468831420)) (node (lf 11476967587) (lf 56630687899719) (lf 1876069) (lf 3490073)) (node (lf 129204227498147) (lf 7315497035) (lf 136904835899593) (lf 3457381))) (node (node (node (lf 12013756563) (lf 109963645616186) (lf 12013756563) (lf 12013756563)) (lf 1515577) (lf 1761367) (lf 17248936169)) (node (lf 1286173) (lf 4094107681) (lf 6376087583) (lf 140754603065534)) (node (lf 125905692598437) (lf 1035945575462789314) (lf 1062975421309026468) (lf 3309875)) (node (lf 4094009381) (lf 5436465227) (lf 131407411962027) (lf 3482023))) (node (node (node (lf 1237015) (lf 138551887888456) (lf 1237015) (lf 1237015)) (lf 11584834534455803985946) (lf 136903762043093) (lf 811091)) (node (lf 2214846487) (lf 15235342531) (lf 140202699612319) (lf 3293443)) (node (lf 127005338427555) (lf 114912455614601) (lf 131407143526567) (lf 3162443)) (node (lf 4228259887) (lf 16040714443) (lf 13429720636300764741676) (lf 3391869)))) (node (node (node (node (lf 13423018121) (lf 126454038577176) (lf 13423018121) (lf 13423018121)) (lf 3288703017) (lf 5839151123) (lf 69826438324327)) (node (node (lf 101715094462613) (lf 139652607492186) (lf 101715094462613) (lf 101715094462613)) (lf 68723570860061) (lf 122610379350171) (lf 136904768684216)) (node (lf 270361) (lf 125908377215173) (lf 6913024067) (lf 3260687)) (node (lf 8560081976655523119240) (lf 129206509478091) (lf 136904835916005) (lf 3391835))) (node (node (node (lf 1812111379) (lf 139649252048936) (lf 1812111379) (lf 1812111379)) (lf 12416606359) (lf 186922681532436) (lf 17114718415)) (node (lf 102815008792731) (lf 12819325103) (lf 139103053766813) (lf 2089087)) (node (lf 12013854883) (lf 12027736546106405347394) (lf 13134568226422340206628) (lf 3277083)) (node (lf 129205167055019) (lf 14027432139) (lf 15638012073) (lf 3408231))) (node (node (node (lf 46730922074131) (lf 125356808634426) (lf 46730922074131) (lf 46730922074131)) (lf 66524279021593) (lf 1540278906820018198) (lf 17248936113)) (node (lf 4093911069) (lf 1441184869865881632) (lf 8523603999) (lf 141304359002361)) (node (lf 125355869667493) (lf 44535120453641) (lf 61029942616135) (lf 3375425)) (node (lf 11879686315) (lf 5302214727) (lf 1071986469458690218) (lf 3506547))) (node (node (node (lf 87421443301523) (lf 125358553464916) (lf 87421443301523) (lf 87421443301523)) (lf 103916399648939) (lf 136903762043033) (lf 1859763)) (node (lf 6375596059) (lf 1613893) (lf 1004422578034032798) (lf 3449251)) (node (lf 1384489) (lf 119311039013061) (lf 1071984270166999206) (lf 3178833)) (node (lf 7449468967) (lf 8781650092566125297862) (lf 15906726093) (lf 3506557))))) (node (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (lf 16040468655) (lf 14027448525) (lf 139104127639757)) (node (node (lf 14429659287) (lf 139652204838996) (lf 14429659287) (lf 14429659287)) (lf 105015911211163) (lf 1117012018962530504) (lf 206716307046456)) (node (lf 10671579287) (lf 55531042054213) (lf 23623090256) (lf 3178761)) (node (lf 89464347826477860678582308) (lf 8560226109437932765320) (lf 66527500755045) (lf 3391829))) (node (node (node (lf 1679517) (lf 1376296) (lf 1679517) (lf 1679517)) (lf 97318457409704) (lf 14295916691) (lf 69826438291535)) (node (node (lf 7969714099905612644488) (lf 139653278580836) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916332482716) (lf 122610245001371) (lf 208915598770236)) (node (lf 2617548835) (lf 1026937276964839618) (lf 15369789603) (lf 3227925)) (node (lf 58827831877675) (lf 129207314800843) (lf 15638257833) (lf 3408225))) (node (node (node (lf 3422773267) (lf 1785946) (lf 3422773267) (lf 3422773267)) (lf 12819259543) (lf 121510330671253) (lf 140203773485231)) (node (lf 102815008776339) (lf 17114325167) (lf 1135028616763703452) (lf 1720444884026638398)) (node (lf 1351717) (lf 127008023060679) (lf 130307497681093) (lf 3457321)) (node (lf 1053944578930204834) (lf 14832771277) (lf 61030076801099) (lf 3457387))) (node (node (node (lf 86321931657363) (lf 139650460008506) (lf 86321931657363) (lf 86321931657363)) (lf 136351858360472) (lf 122609976533143) (lf 17248886961)) (node (lf 14832345243) (lf 6644392003) (lf 69825364451359) (lf 3162371)) (node (lf 96218610196643) (lf 12101532526851584983048) (lf 13208364209916567142438) (lf 3547567)) (node (lf 12685025453) (lf 7449862223) (lf 68726792478821) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 92369177608216) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 1728595) (lf 15906676909)) (node (node (lf 14429708439) (lf 128657222615126) (lf 14429708439) (lf 14429708439)) (lf 846779546229620890) (lf 1794139) (lf 141303956185305)) (node (lf 14966579351) (lf 117111478853827) (lf 23622975520) (lf 3195149)) (node (lf 101716168335525) (lf 1663051) (lf 66527500754985) (lf 3359063))) (node (node (node (lf 148439304618014) (lf 117659019165736) (lf 148439304618014) (lf 148439304618014)) (lf 1378133375235407890) (lf 14698569923) (lf 16040943847)) (node (node (lf 1269787) (lf 139653412798566) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 999920078253801626) (lf 141304224522429)) (node (lf 3422871587) (lf 56629748359235) (lf 15772442819) (lf 3227927)) (node (lf 102816082665643) (lf 1679437) (lf 16712016101) (lf 3375461))) (node (node (node (lf 10403111059) (lf 2031736) (lf 10403111059) (lf 10403111059)) (lf 101167016493206) (lf 972894631594852500) (lf 17248936173)) (node (lf 837756402579759250) (lf 4228358177) (lf 6376087639) (lf 141304358756543)) (node (lf 95119098552483) (lf 127008023109831) (lf 1062977070778040516) (lf 3178801)) (node (lf 7315234859) (lf 15906611405) (lf 131407546245323) (lf 3285391))) (node (node (node (lf 85772108734610) (lf 126457259802696) (lf 85772108734610) (lf 85772108734610)) (lf 32439015923739) (lf 999917878962077846) (lf 1153052362329948336)) (node (lf 14832345237) (lf 15235326147) (lf 140202699612375) (lf 3227907)) (node (lf 127005338443943) (lf 128106595147973) (lf 131407277777095) (lf 3227975)) (node (lf 15906349229) (lf 16040730831) (lf 68726792478765) (lf 3187075)))) (node (node (node (node (lf 145140366901257) (lf 116558433779736) (lf 145140366901257) (lf 145140366901257)) (lf 1450033) (lf 5704933395) (lf 139104127590573)) (node (node (lf 18143619751945) (lf 125358956118106) (lf 18143619751945) (lf 18143619751945)) (lf 4094124061) (lf 12765570287405265141786) (lf 140754200363224)) (node (lf 270367) (lf 125908377182403) (lf 6778806339) (lf 3162383)) (node (lf 101716705222821) (lf 12175256455500821782594) (lf 57731139051561) (lf 3490135))) (node (node (node (lf 13825851550) (lf 128654135607336) (lf 13825851550) (lf 13825851550)) (lf 12550824099) (lf 46734814781461) (lf 17114718439)) (node (node (lf 10404224882845128286226) (lf 138555109113976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8523341855) (lf 139103053766869) (lf 140754468700348)) (node (lf 12013838499) (lf 56630687883331) (lf 59930162520133) (lf 3522841)) (node (lf 129205167038635) (lf 5436448837) (lf 128108474212521) (lf 3506533))) (node (node (node (lf 14161240211) (lf 116560715481146) (lf 14161240211) (lf 14161240211)) (lf 3825541145) (lf 52232641470535) (lf 16040927441)) (node (lf 1946378261) (lf 1441185969646010416) (lf 8523604055) (lf 140754602934462)) (node (lf 94569275629730) (lf 1035945575865442498) (lf 1062977070777794724) (lf 3359035)) (node (lf 7315234853) (lf 5436465223) (lf 131407411765419) (lf 3359091))) (node (node (node (lf 47830836387863) (lf 139651399532616) (lf 47830836387863) (lf 47830836387863)) (lf 11584834533905444192282) (lf 119311441764505) (lf 679987)) (node (lf 4228128799) (lf 14161633475) (lf 140202699579599) (lf 3326211)) (node (lf 15503515811) (lf 128107668906183) (lf 127008828350631) (lf 3195211)) (node (lf 7449485359) (lf 14966972615) (lf 13429788191944845393964) (lf 3416479)))) (node (node (node (node (lf 13423149193) (lf 128653061865496) (lf 13423149193) (lf 13423149193)) (lf 1369121227842879528) (lf 102157552558725185994768402) (lf 61030076833871)) (node (node (lf 119307280507029) (lf 126459138850916) (lf 119307280507029) (lf 119307280507029)) (lf 8389107757) (lf 121510733439179) (lf 2072701)) (node (lf 10805821596) (lf 125908377247941) (lf 6913024035) (lf 3293455)) (node (lf 8560118005452542083208) (lf 129206375243971) (lf 128108608659657) (lf 3440987))) (node (node (node (lf 3422724115) (lf 1523770) (lf 3422724115) (lf 3422724115)) (lf 12819308711) (lf 119311307530389) (lf 17114718383)) (node (lf 120407194837147) (lf 12819325087) (lf 139103053717709) (lf 69826438225983)) (node (lf 15235080355) (lf 118210990497987) (lf 13134550210374361710628) (lf 3178789)) (node (lf 129205167022243) (lf 13758980293) (lf 136904835670185) (lf 3424615))) (node (node (node (lf 46731190509587) (lf 126456320278586) (lf 46731190509587) (lf 46731190509587)) (lf 12416524441) (lf 1540282755446259734) (lf 17248919785)) (node (lf 4093878293) (lf 4765294659) (lf 52232909938767) (lf 17249067261)) (node (lf 1368103) (lf 57729796874309) (lf 61029808365639) (lf 3408193)) (node (lf 11611234469) (lf 6375989323) (lf 1071986469458493610) (lf 3252619))) (node (node (node (lf 10268893331) (lf 126458065109076) (lf 10268893331) (lf 10268893331)) (lf 103916399648923) (lf 136903762026697) (lf 1728691)) (node (lf 4228112407) (lf 55530236715075) (lf 1144036915530088606) (lf 3482023)) (node (lf 26940786663461) (lf 128107132035269) (lf 1044962122311188646) (lf 3211601)) (node (lf 7449600047) (lf 1712209) (lf 15906726061) (lf 3539325))))) (node (node (node (node (node (lf 548899) (lf 3473791) (lf 548899) (lf 548899)) (lf 11745452199) (lf 14027448521) (lf 139104127639725)) (node (node (lf 10671546515) (lf 119861129461846) (lf 10671546515) (lf 10671546515)) (lf 855787295844221098) (lf 977398781112287384) (lf 25233924152)) (node (lf 12819095707) (lf 55531042086981) (lf 23623090208) (lf 3211529)) (node (lf 89464347826477860678582280) (lf 8560262138234951729288) (lf 57731273498697) (lf 3424597))) (node (node (node (lf 1679533) (lf 102265856147496) (lf 1679533) (lf 1679533)) (lf 1466419) (lf 14698602707) (lf 69826438291503)) (node (node (lf 7969822186296669536392) (lf 128658296356966) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 138551150198956) (lf 120410684874907) (lf 208915598770236)) (node (lf 2885984291) (lf 1026937276964864197) (lf 15772475619) (lf 3277077)) (node (lf 58827831861283) (lf 129207314768067) (lf 136904835915977) (lf 3440993))) (node (node (node (lf 10134659219) (lf 1867876) (lf 10134659219) (lf 10134659219)) (lf 12819161239) (lf 990910679573217476) (lf 140203773452495)) (node (lf 120407194820755) (lf 17114325151) (lf 1135028616763637916) (lf 1720444884026638398)) (node (lf 55528088969251) (lf 118211393151171) (lf 130307766132933) (lf 3195179)) (node (lf 1053944579064422562) (lf 15906513101) (lf 13355938164705535475786) (lf 3195245))) (node (node (node (lf 117108257235091) (lf 116561655005256) (lf 117108257235091) (lf 117108257235091)) (lf 1531963) (lf 999917878962176198) (lf 1153052362330144976)) (node (lf 10805813397) (lf 13356277955) (lf 69825364418639) (lf 3187075)) (node (lf 11342766243) (lf 12101532530700077006856) (lf 13208364209366475784230) (lf 3178821)) (node (lf 15906250925) (lf 14027448523) (lf 59930565189709) (lf 3473785)))) (node (node (node (node (lf 1597603) (lf 1245208) (lf 1597603) (lf 1597603)) (lf 16040452263) (lf 5839167571) (lf 16980484301)) (node (node (lf 963857191877664914) (lf 136353804124246) (lf 963857191877664914) (lf 963857191877664914)) (lf 855786745484361882) (lf 1558297154224275530) (lf 141303956185273)) (node (lf 14966841503) (lf 125907571876035) (lf 1859683) (lf 3244301)) (node (lf 128104447402149) (lf 58829979623499) (lf 57731273269289) (lf 3408215))) (node (node (node (lf 1433759) (lf 119858042454056) (lf 1433759) (lf 1433759)) (lf 1532083) (lf 14698569875) (lf 17114718443)) (node (node (lf 50031738724379) (lf 136355146301546) (lf 50031738724379) (lf 50031738724379)) (lf 4228341791) (lf 990912328639266970) (lf 139104127525053)) (node (lf 6644129827) (lf 47834058006599) (lf 15772442787) (lf 3277079)) (node (lf 129204361732267) (lf 5436448843) (lf 15638241481) (lf 3391845))) (node (node (node (lf 12013723795) (lf 2064508) (lf 12013723795) (lf 12013723795)) (lf 104465954029718) (lf 990909030104334484) (lf 16040960209)) (node (lf 981871590655615122) (lf 4228325409) (lf 6376087631) (lf 140203773386943)) (node (lf 125905424130211) (lf 963883583378350274) (lf 1062977070778040484) (lf 3195187)) (node (lf 3288703013) (lf 8707854109071898132676) (lf 130307900334283) (lf 3309935))) (node (node (node (lf 116558702747794) (lf 128656283091016) (lf 116558702747794) (lf 116558702747794)) (lf 11584834534455804051498) (lf 999917328870719638) (lf 1153052362061512880)) (node (lf 14832607389) (lf 13624729795) (lf 122610245099679) (lf 3252619)) (node (lf 15503532199) (lf 119311039013063) (lf 128108608413863) (lf 3342663)) (node (lf 8707709976289488486564) (lf 13893198023) (lf 68726792429645) (lf 3219847)))) (node (node (node (node (lf 110512261243017) (lf 117657945423896) (lf 110512261243017) (lf 110512261243017)) (lf 26941189365801) (lf 6107619411) (lf 9298226494919463764140)) (node (node (lf 10330428900450345598984) (lf 136354072559706) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 8389107771) (lf 122610379350227) (lf 140754200363192)) (node (lf 2214830105) (lf 117111747322053) (lf 6778806307) (lf 3211535)) (node (lf 97318121808009) (lf 12175328513094859710530) (lf 66527500509225) (lf 3539287))) (node (node (node (lf 1204243) (lf 136350717116456) (lf 1204243) (lf 1204243)) (lf 12550824083) (lf 186922681647172) (lf 16040911055)) (node (node (lf 10404368998033204142098) (lf 139654620758136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705583) (lf 121510733455517) (lf 139104060407996)) (node (lf 15235063971) (lf 56630687948871) (lf 59930162274341) (lf 3162395)) (node (lf 102816082649251) (lf 7315529805) (lf 16712016073) (lf 3539301))) (node (node (node (lf 7748434236364146507923) (lf 117660227125306) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8120639529) (lf 1540282755446358086) (lf 16040927409)) (node (lf 4093878299) (lf 1441185969646010400) (lf 6376054815) (lf 1153061708313116862)) (node (lf 125355601207458) (lf 1646665) (lf 1892455) (lf 3391803)) (node (lf 7315365933) (lf 6376005711) (lf 129207851638955) (lf 3391859))) (node (node (node (lf 1252017190694215698) (lf 117661971955796) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 105016045559979) (lf 136903762043081) (lf 203416228479026)) (node (lf 6375612447) (lf 15235375299) (lf 140202699579551) (lf 3350935)) (node (lf 15503581351) (lf 119310502125705) (lf 131407143297191) (lf 3244363)) (node (lf 3154468903) (lf 16040714439) (lf 15906726117) (lf 3441021)))) (node (node (node (node (lf 630813) (lf 136349643374616) (lf 630813) (lf 630813)) (lf 11879702701) (lf 14430150867) (lf 61030076833839)) (node (node (lf 119309428007063) (lf 128658162139236) (lf 119309428007063) (lf 119309428007063)) (lf 8389107741) (lf 121510733439131) (lf 25502392428)) (node (lf 10805821592) (lf 954875284611965122) (lf 15504023779) (lf 3326223)) (node (lf 8560118009301034123400) (lf 129207314784459) (lf 128108608659625) (lf 3490139))) (node (node (node (lf 1812127763) (lf 1638472) (lf 1812127763) (lf 1812127763)) (lf 12819308695) (lf 121510599237829) (lf 140203773485287)) (node (lf 102814874558611) (lf 17114325179) (lf 139103053717661) (lf 210015244632158)) (node (lf 12013887651) (lf 127007083520195) (lf 130307766132963) (lf 3227943)) (node (lf 837765199746654370) (lf 14832738507) (lf 9150634525732254580904) (lf 3457383))) (node (node (node (lf 46731190542357) (lf 128655343566906) (lf 46731190542357) (lf 46731190542357)) (lf 16711622825) (lf 122610110881991) (lf 17248919761)) (node (lf 10805813403) (lf 5033730115) (lf 69825364451415) (lf 17249067257)) (node (lf 56627600613411) (lf 44535120437257) (lf 13208364209916567371846) (lf 3440961)) (node (lf 12684992683) (lf 7449731147) (lf 1062978719843958954) (lf 3375481))) (node (node (node (lf 118207768879251) (lf 128657088397396) (lf 118207768879251) (lf 118207768879251)) (lf 103916399583387) (lf 119311307448473) (lf 15168323762)) (node (lf 6375858207) (lf 46734412128323) (lf 1144036915530023070) (lf 3514795)) (node (lf 22542605918217) (lf 128107668906181) (lf 1071984270166769830) (lf 3342673)) (node (lf 11879702699) (lf 5436465225) (lf 139104127639781) (lf 3359103))))) (node (node (node (node (node (lf 141841429446674) (lf 3506559) (lf 141841429446674) (lf 141841429446674)) (lf 12819226795) (lf 14027432137) (lf 16980484325)) (node (node (lf 118208171532435) (lf 125358687682646) (lf 118208171532435) (lf 118208171532435)) (lf 855787295844221082) (lf 1117012018962432152) (lf 206716307046456)) (node (lf 14966579355) (lf 11953868503918762827842) (lf 193520355377184) (lf 3227913)) (node (lf 89464347826477860678565896) (lf 8560262142083443769480) (lf 57731273498665) (lf 3473749))) (node (node (node (lf 13691617436) (lf 109962437656616) (lf 13691617436) (lf 13691617436)) (lf 3959840803) (lf 14430134467) (lf 13503516619794991923246)) (node (node (lf 7969822190145161576584) (lf 136354877866086) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 138551150198940) (lf 999920078253867210) (lf 141304224653533)) (node (lf 3422855203) (lf 1630279) (lf 15504007363) (lf 3326229)) (node (lf 10994520702001000833058) (lf 981897982156300482) (lf 136904835915945) (lf 3490145))) (node (node (node (lf 10403094675) (lf 1884262) (lf 10403094675) (lf 10403094675)) (lf 104465954128038) (lf 8117540287063797563540) (lf 140203773452463)) (node (lf 120409073901723) (lf 1144019321196232862) (lf 1135028616360984732) (lf 141304358887647)) (node (lf 55528357437477) (lf 127007486173379) (lf 128108474179749) (lf 3309867)) (node (lf 1417261) (lf 14832738501) (lf 13355938164705535475754) (lf 3342701))) (node (node (node (lf 117108525670547) (lf 117661166649416) (lf 117108525670547) (lf 117108525670547)) (lf 33539064487963) (lf 999917878962176150) (lf 1153052362330144944)) (node (lf 14832378013) (lf 13624713411) (lf 69825364418591) (lf 3195139)) (node (lf 127004935774371) (lf 114912455614661) (lf 128108608643271) (lf 3195205)) (node (lf 12684992677) (lf 14027448519) (lf 59930565189677) (lf 3506553)))) (node (node (node (node (lf 13020446866) (lf 102264782405656) (lf 13020446866) (lf 13020446866)) (lf 16040583343) (lf 6107603027) (lf 16980484269)) (node (node (lf 1253401) (lf 138552827412566) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 1558297154224275482) (lf 141303956054201)) (node (lf 8191210140627843104918) (lf 117111747289283) (lf 6913040483) (lf 3260685)) (node (lf 101716705222823) (lf 58829979639883) (lf 66527500738633) (lf 3424599))) (node (node (node (lf 1695903) (lf 125355600674856) (lf 1695903) (lf 1695903)) (lf 1466531) (lf 8043744303020015894674) (lf 16040943823)) (node (node (lf 50031738740763) (lf 138554169589866) (lf 50031738740763) (lf 50031738740763)) (lf 8523341883) (lf 999919527894007962) (lf 140754468831452)) (node (lf 11208532131) (lf 56630151028807) (lf 8634112179769926238370) (lf 3424537)) (node (lf 102815948431523) (lf 5167996997) (lf 15638241449) (lf 3424613))) (node (node (node (lf 14161207443) (lf 2080894) (lf 14161207443) (lf 14161207443)) (lf 104465551376534) (lf 990910679573102740) (lf 16040960177)) (node (lf 981886983818403986) (lf 4228259873) (lf 8523604059) (lf 140754603065566)) (node (lf 125905692565667) (lf 1035941177416278210) (lf 1044961022799544484) (lf 3277107)) (node (lf 7315267629) (lf 1695823) (lf 130307900334251) (lf 3342703))) (node (node (node (lf 116558702772373) (lf 136352864600136) (lf 116558702772373) (lf 116558702772373)) (lf 11584834534455804051482) (lf 119311441764553) (lf 1153051262549885104)) (node (lf 8117414157133615939732) (lf 14161600707) (lf 140202699612367) (lf 3260675)) (node (lf 11745419427) (lf 128107132035271) (lf 131407143526599) (lf 3457353)) (node (lf 1433647) (lf 14966972619) (lf 68726792429613) (lf 3375485)))) (node (node (node (node (lf 11275534473) (lf 125354526933016) (lf 11275534473) (lf 11275534473)) (lf 3288719401) (lf 5839151171) (lf 1957999)) (node (node (lf 10330428900450345582600) (lf 138553095848026) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 68723570860077) (lf 122610379350219) (lf 140754200232120)) (node (lf 270365) (lf 125907840344261) (lf 7181492323) (lf 3244303)) (node (lf 8560118009301034123428) (lf 120410416455883) (lf 15638257893) (lf 3359067))) (node (node (node (lf 1543675923) (lf 138549740404776) (lf 1543675923) (lf 1543675923)) (lf 12416606375) (lf 186922681647124) (lf 16040911023)) (node (node (lf 87421711769747) (lf 139654889193596) (lf 87421711769747) (lf 87421711769747)) (lf 69823216705567) (lf 139103053766861) (lf 1153060608667254972)) (node (lf 11476983971) (lf 12027664488512367419458) (lf 13134568226422340206660) (lf 3195163)) (node (lf 129204361715875) (lf 7315497029) (lf 16712016041) (lf 3359079))) (node (node (node (lf 1220629) (lf 119859250413626) (lf 1220629) (lf 1220629)) (lf 8120639513) (lf 1540282755446358038) (lf 17248936145)) (node (lf 2214830101) (lf 1441185969377509408) (lf 8523604047) (lf 140203706269886)) (node (lf 125355869642914) (lf 44535120453701) (lf 57731273482311) (lf 3350935)) (node (lf 90673421238059478307651620) (lf 7449747535) (lf 1071986469458690250) (lf 3424627))) (node (node (node (lf 1252047977422446610) (lf 119860995244116) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 105016045559963) (lf 119311441666201) (lf 1859795)) (node (lf 4228112411) (lf 8338874188302428700867) (lf 1144036915530088654) (lf 3416479)) (node (lf 1035923583082487970) (lf 128106595147913) (lf 1071984270166999238) (lf 3342667)) (node (lf 4228243495) (lf 16040845519) (lf 16980484331) (lf 3473789)))) (node (node (node (node (lf 147339658756124) (lf 138548666662936) (lf 147339658756124) (lf 147339658756124)) (lf 11879702697) (lf 14698586323) (lf 69826438324303)) (node (node (lf 119309428007061) (lf 136354743648356) (lf 119309428007061) (lf 119309428007061)) (lf 139100906021037) (lf 121510733373595) (lf 208915598770236)) (node (lf 10805805208) (lf 1026932878649893058) (lf 15772459235) (lf 3178773)) (node (lf 8560118009301034107016) (lf 120410416439491) (lf 16712016103) (lf 3318163))) (node (node (node (lf 3422740499) (lf 1736788) (lf 3422740499) (lf 3422740499)) (lf 12416508055) (lf 121510599237781) (lf 131407411994799)) (node (lf 120407060603027) (lf 140200551866543) (lf 1135028616763703500) (lf 210015244632126)) (node (lf 15235113123) (lf 118211393167559) (lf 128108474425541) (lf 3309863)) (node (lf 1053937981860438178) (lf 15906480331) (lf 1925227) (lf 3359083))) (node (node (node (lf 1243008891927830546) (lf 136351925076026) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 16711622809) (lf 122610110881943) (lf 17248919729)) (node (lf 10537361557) (lf 5033746499) (lf 52232909938719) (lf 17249050873)) (node (lf 56628003282983) (lf 57729796874249) (lf 13208364209916567371814) (lf 3506497)) (node (lf 15906218155) (lf 6375989319) (lf 1071985919098699946) (lf 3408249))) (node (node (node (lf 10671562903) (lf 136353669906516) (lf 10671562903) (lf 10671562903)) (lf 105015911276715) (lf 136903762026649) (lf 2039929)) (node (lf 12819112095) (lf 55531042021443) (lf 1144036915261587614) (lf 3547567)) (node (lf 26940786647049) (lf 128106595131529) (lf 1071983720075411622) (lf 3227987)) (node (lf 11879702695) (lf 5436448841) (lf 130307900350669) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p2267137 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x342174a918a2214e238bc7170055250e4a18680951f165c2a54a8d80561c643e5872d00e91ff649487fc9517181c46e4a898f161ffc3d08a5c950f046428287e10d111e9e3d487a6919b10744664a85801603245174a838c5a1b5a540c9110b8d29fe4b386a48ad7152c2b582f694ef29dc2824a7d851e1a8253dc5890d0129e615e86d094ef26ec3d04a7593921a82539c9c90d7929c6370866a94df14143508a6d92ca1e8a535c5170ab929a6116828494830c9c520495b8106256a533c2cb0a092996529867c94c717441464a618bc214da52fc4750d31297608c850494b7200c52cc7e30f75295e29285d694ab020c0534a538012002c2974a518f1a1fcc3ea48e7881a0cc4181845511ce10d2527c2bd0519293628e867c9497095c08c8685131b14143f0c98d0fc129264dd87dc948f028c11e80a8948b185c3344a43881a10d2520c6170ab928fe30b86bc947b0aac3604a3b84ba092a51cc58f13be2492463c40d086d1fc646386848def1bdc3f8869c946f277c29c48c38cea230c3434a3582e615fa519c1730af528c612b8684945f0ea42574a2d855e28ae08c82d4945314bc33e476190120b5437fc6ff0ec1289e1988a258c321572511c4d30d79231646287ae9443160c3404a1f8b021a0250ec6190abd286e2c8868086030c0429b42fb85f60ca41b14a198bc61a7a50bc4110826234a50ac5110bca0c1429b48e98dbe1aba373c7ed0dcd1ba637482ff11d11cf608b87158e2a00aa376c02b0e2e1bb439e8160942717242e383b1072528462f1869c8e031c043ee86808e131c2400f48c7918e1f82507c58f060614da372c2f907051b8e37286e2941b0cc422a4a0b8fce1bf421b46f98fea1be43f0868494130c0c29b8a07918e1eba4b9c42512e5281601586270e361e7c3e64a0383460694247848d015a02c4500c391071a234a3b8c7eb0ee10a9e17383bb06450a961538021054927fe20f84a893fb1acc35884bd131127ee2878511114e18ac45649f982da06724fbc3c50782152a4fac63702e215e24f9c907074d27661a589d893e30f1c18e49ef878e0c8a4f6c6370cd927ae28e854e93d327a44358593106127a62c28587104d279e233836d08d9239625c88e493cb18e4202866c93c70d042bb495b88e6256a4f0c5a10af1277e47c86808f071e0c37b87a30a0927760b2824a93b7200c4c186808edf1f443b749d98c6a15da4ebc5e10a9527564a487de93a7079c01349d184be1a5a4e7c5250aed27360ad824a93971c043c58454939325143f749c788f21a624e2c62d1219270e38087fd132927062698995137f24bc22a49bd8fc61e3a4ddc7ff0f1526e649387aa936f0cc42ae49b5883e19f24d9c51f0cf91c76064805487af0f541eb46f580561bd438e49b1932a26be3fe87010f4214124d6c6790bb126ae06484ae93530b941a749a78c461af24d2c0c90519268e3048026934325143d5499f8632152a4c4c60d13112676287855c9337143c2b0499982da15e24cbc22d057a0a1a4cac4d30d81264e27986450d9d26461a18576929b1b444a686d2931f082c019498d8df21e924c5c50907af0f5c35e47ad8fe61eb24c4c60f004d1cc63d48730930f16d434945658c3215924c2c3150889260e37c87e08e6b1fac39a49818fc21f8c3ae497f8d820f8c35f47378fda1cda4bec9470d8125ee22a83e10d7925e638087fd0d8125de116824892eb1f943de855e8e870a5435046fb8df61d0a4b9c4e9074612ba4b8c22d050d25be309802692db18cc368496b869211b24b4c6a112cf1f7c4b2c7f30fe1258e37b87f10d412586238869892bf11c434b495d8b3e1a4a4adc41d08d1256626786c092af14842a8495589da11b24a9c7010ffa1afa4a8c3a5095d253e31986ce929b13d44a5c63b00651e263ef86848dfb1bf43c449498fe61e0a4a3c7dd128b1ffc3fe49438aba250649387dc927f13ac236493d8ffa1c043ee868492771f6c39e47538e021d4a49cc5a10c6615f249bc343125524d62fe86b092670cd422a83e30ab924c622a86c5125f1e3c3f188028ed71f6c3b5492d8a2e19d226dc41509b60cd422a492b883a11bc23449298e021f7434349278ffe1eda492c3030a75248e2878538920f0ef44834921883a11c4233491f8a9e15341e4860b004d24762a7854d07920c7248dc3f5121d246632383f50065245e0dd85de922b18ac2ef49138a22178c2e249118fde1efe3ff87be921f083c019490d8dba1b3a485c5110b9124260da828c920f0efc35749058cf609ec254490383560a22480c6db0da523fe291867c91fb1b6c47dc6390d9d23e63d687f30fbd1ef63e887bc9197232c00348f7858213d436b48f58db61b42479c0ed050d23c6143810d095123be06484a88f631bec3d848ed860610d2473c8e70f1523ae292867c91d31b9c00348e78e021e02472c4b7004d238e150860291c317642ef81eb11bf0efc01348dd8db61ac246dc5f70d69236631685d891af1b6c35747158e2a1c2e00f86e90e151b8e371800691ab14ac1d285dc91a7001c00f86e30fd61c22302c7130fd61de2301c6050c06009a468c3a309de129a467c679117523361a18464919700ac37387ed0e29232638a802a918f1a74462c6f90fe9230e3e987ff0fb9230617582e70bad22fe12d80a6917b020c23448bb82da15ea45cc573049d) (q (ReplayFast.packedGroup 6 0x10d4247848d044e08a4181830505fe02b43718b810e3e1154544805e842b10343c687a308aa115c281850507a603c45c387810f0e1bf43a8848f091a02b405882df075a19d4113826704d61b9c37588c90eea1c341ca8215028e075a5c4c50f0a22211c31e8848970f10dc21a80910606203441e84810fa61a5a5c1cb831075035e3b18437091a10d428280d7006e0b7c1d783031702208a5c1c83f113221044218845081a213c41186c1100620044038785137a1d8c3d38435118e115422b848d0a0a0c0c18282ff01ae00dc5c04a038da62e0a3dfc7510f7e280c2e34b83970620ea0ebc5e703ad2e1612f869497072264427883f104621144218841081e2e0c4a48763086a123c2468303060a0bfc05780ad01622e0422a874d100e1b0435e82b504d20f74464877f0a2a1b9a5c0c7ad07b22e143bf82270dd62e043ba870d0b0e0e542f38756970b143c28a8b80970720045b94b8187b20ce4003876c96ff0e54375877496fb132c42a4b7b9086132c420487790ee132c43a4b798fbe1f9c4a487630efe1e9c21b848f091a144c28a850300720f444654b77882a115a5bac25510452dce15786c09133226426784d31109226644884cb11312dc60d685da96df112c172846896db13cc5b5c4f500652da61f483f3070d2d9e00782f108d123860dd88e096cb0de41be866896c70824106814096c305c42bf4b5f83762cb42ec4b5d965a175a5adc03107de2d662ef879d03792d5e2d0857696ab16445434b5387e60fbc17b4a1d8a2e28725a6cb4d16a322c42f188a2969f041c0654b4d91622d1c4514b4b95962d262f18536968f144429b44fb805a13fa27bc4fb005e13da574c6510cb6175a3ffc4210a5619f23f9c10b01191fb629385768fc71f6c26284448fb7112c07584448fb3008c06547d78aa21e5e09887968fa7097c40647d18b4a1a623e5c22f0462003a3e2c3a505ed1ea623d879f8b621a623cec5d703be177a3ccc11904a60b623cbc1db02a51d5e0a38922803f1d5c00f40078eae001a3a0c7570e811c9e3ab872680571e7c01546f18f3e1bc2387c7cb0e1d1bce3e586f28ddf1f2c377441b8fb6106a375c7db0dd51cae3ed872a8e471f6c39147078fb61c1a38cc7ed0e311e4e3f687c48ee71fb43b947458fda1d12390c7ed0e411d263f187488eff1fcc57447638fe61e623aac7f30ea91c6e3ff871a8ea31ffc3cb47338ec61cca3a7c7a90f391d363d4879283af1f440eb46758fb219d23a4c7d70ce91c6e3e9867488371dfc20d422b8e9e08aa38cc74d04551c463a8822a83af1d240eb402b8e3600aa387c7190055007e388801e8e1b1c3400f46f38e1e007a003c6f3000d1bc637880068ddf1bbc00346eb8dd6001a48bc52d122d26e628789b88ad7149c2b54a6580a22992517c42d145d2a162168a8495cf143c5734b458c0e21122b2c5170ac92be62cd8af8960308bc58049f58a5227d248ac5251229297e2d88a5e962f076c58b4ac787762b1a5a1c22d16052d0607684c7167f00941544b3d8746129a496c34b0afd1f563f987d512592cee4c486b096730e8c2eb4b3787ee0fa433643eb8cce0fac3374b3587460fe23e1c7d10f8529fe53f8684815300540544b33927a288a598c415137d1f063f987c0965f041c1434b2d8bf217ec0134b2b83660a12389c71300552ca60ef81be964f0f1c2a84a6b866229aa592c4d90d812c8e26e8b21882a115258fc6710a6d2c7635089650f192c6e28788788dcf1b9c0034b19864e1af4264846c935b26b4142477b8ef61d9e3f68766962f04c40ab4139827204dc1424b158c321af2589c4010c0b18140154b11899e2a8a587c1bb05092c362dd8698961713ac36b4b09884a19f2088c1110a112c1e20a8876960b0c5c2a548e1851a0a1407088e09347182c4d14a6580a62992581c16d048d1eee3f187bb0abd2c060b9824e95ff107c25986b313fe2bf625381eb01c2241c0134afb89661414265884295f314741a0857a9493162419886811492116a57bc7f50f4a2ad43504a338a5228ca57ac34d07ce0fd43344af38576246a578c4bd0976009a577c4cf14952bb6011802505452bae08682c695cf160c34189410ac12b7614a885c878b0f14204494d95ba1b744a682c315cd2ba63ea867495cf2b745714ae5829a1532571c2c500652b8631d8adf857e1b42564c5b715912b7627988fc95b718ec56cc2c30da123b620788ec930f11d44c34ad78b56154a56ac6af0cde03b4569c1e305452b4620e847108912b3e084846c959b13d416286d285e712a425582f307512b2e287851111491fae07084ac8e271fac3894ac984ba1a52563c2e7075126e62ae89b90a6d294607489888f1719d452884548e031c043c54ac58db21b3a561c6dd0d252b062f0869c957f056c2b04abd893619f23c2c7e30f092aee31e86ce957308b433e47af8fc61eba397c7e30e5d2ace5598804956f175425748cd88de233255ac0d90a092ace3de855c945f002c0258a2e95631b5c1208578955f17541464aad8462032a555c1190a152aa636d894e954f0cc4494c4550aba1ef43c847b792521eda552c9470d791ff63fe86c09547276c35e4aa194b61af23c7c69d0fea1f8c3c78454953f260c3444a9d92ce1a0a54dc28f12d12a6634089d593aa10d254bc5ad133d2a5620e846495270abc35f442f8012) (ReplayFast.packedGroup 6 0x1ac42da8ad48eb313242698841084a09a425c88e51762203408c87cd0eb21d7c4a947cd85aa0a3c59d475f8c2e183c358828f03c60b543af87a71746142a374c5930b0e20f4423898712ba210424084d3132a203440386ad82321e9c282408184ca0204129880d170a2ec442084d3081a26545c189be8103184c04086c1100e1e9c30385ab174d02063098aed051e13242698841084a09a447286ad03c60204406811905aa1d644a286bf0c2e2ef2040c613084a09a447281e70d5a12e423c808117321a4c23283f50b3226a44ab834e8c271acc358861311c90bf6426882304ca0abc17e85910d021f7c3f287dd0fd2252437d876f128a1bfc35f86c1132a0f8c26484d9108210945ba8059028a051c02d821705ae14041b08433823220321b0cafd010620f42368303064e0d8202dc71311922f5c5058435060a0bfc384805b0dcd01664a487ad1786232401587cd178e2f74406811905aa0a4c1488bc100b210cc3744bdd95fa20f25edc5a113212bf623b8ba885fb21145ba86850fba251435f86c1132a185c2648afd0d621abc57688e503ba078c333866b0b5a165c204884707ca18642ed884880bb1c4c464805d17ae282a02ec05d00b21c2417e86e68dd3144c38d853b044e1ba2289c5150a261b9a548ca9110912f662698afe97af104420986e697ab147c2a64bd3826e06f25e8c4c9179f109423c8ba8973312045cc4bcd881a22425e5c4e900652f261a58032978f164c3d689250a22143c3134bc58606164c21a867112492f0e0f981f903052f063898709060a10e217ec41105fa10d25dfc3d70a052bf63038887084a2bf41344bbd8b56199a5d7c51111152e662d88692972311d41c44081884a11e42338465010201f406584af07da0bb41d4800f0c062de629681b10bb12bfe206845695fb12e44c449078a9e152c0978b988b8714742fa85c28fd714742e1c5970a9909a635986af15fa12a210cc6030d6102be25986b30d5e07ac20f8aff015e17f4308802701c203a4256844d01630fbc56340af89661acc35781eb083e2bfc05780e9004e241c2568047169d02be0f5841f09661124226847b07920c7c01382e70fd502460488219109e20fc411884d108602c442580af108a09a434085810b161654423883d0a3a0d0c3038a330a9a1ac40f3815284d320fc421840f099e1f7c3ee8763128a123c24686c10d7a09a430b877f1722170c42440af881e133c2c886810fbe1f743b18945091e1b0405782b504d22de2058c83f1086133c058884516fe201c3d385050b562ebc34a4b7f9766210a058c4cf01622dcc1148227081e200c40088070f0a1d8c3d38435091a140c17f830506060f443718779080102c62678b73081e200c40088070f0a1d243b187a7086a144c28a8511091e1234281830501620f445bf4a0b94161a125ddc62b0aed2ee6172846c886719c4219853a976f0f441ca4bb58822104c3714bb3899e2dca5d8c47913a1086610c8091109e208c422884d1086133c15786c110121bfc5d884710d2e2ebc238869704a20b5414789fc9763212c2c887fd855e09543fe4baf82321f4a5d6c4710d252eae20e84731753020c23342198432213c26788429197057c0ae88ca843308644274ba795aa0fec2814ba5822e14125d1c3fb0cd52e562398444954b2a94341421984322e525d0cb9d0e112e7e5ba8684973b0ffc2814b9b8a9e152c5ccc1e902a52e5e303866493ef27dc2044afb8106092210cc09108e22bea06bcaf10d5d024606b8219109a213c0488899172b208c4258b731006260c12a86849397272c3ee4b938f4e140a5c8c51f0bfa175c35783578d62241c5c74091909e210429888990b562e44424883f108610345b988031002201c3c289bd0ec61e9c21b843508aa115c246848f0a06141401b82db071a02b41ab80910612017c39387689723147c2fe86af0d62152c1e38b8f81da13025c4c25f0909086606b8b8904312e3637f880897132e244274b8b87fa1c525c4c8991086210420a82af132a200c40389bd0f4e11545c1869308fe2e1e52e880c970716642d88847066220f257dc5ab0d252a2628b86190efe200435e49c387ea0d3210cc84f1096086442044938c0e15320d1c3e70811035e42284f704ca035c0d1884d1082226442788231096210c2c8841515121a0458887df0fba1d8c3bf89bb128a089c114845508ae1b041f080fb056a09a438b849305be1baa3bac2b7056a1c521ecc679049108665ba8685055e270c3ee41a39132068c42041d7812214120d1c84315f621341558415109e208c4ca8a89100620044028807137a1d243b187a708aa089c11481d70dd61dd42468503091e0f641d680ad0e1a068c1ca41d786660ca442386751079068e0a382910432068c0eb4b8188fe274257dc415109e213454482af132a200c40389bd0e921e9c22b822500e2092452e87d2958b167c4234a89882a144c28a851110920abc4ca8801100e1d8c3d3826b15f62bc42468503091e045c0e383ad140702c446947878b3e1a5233ac47b0b4a1a4a135c5f70d5d035e50182ab170620ec5bd80d6842b221c265889281af0854422883f10821034411884b1086164434087df0fba1f9c4a489bb0f4e115406b8456842b085442240078612001c3b44215907e2104421840d104621345628b89042a25243b1877f086e))) (q (q (ReplayFast.packedGroup 6 0xecc5214c2784f206f2612c1b90bb114ce4b285330d39308e3158bda8a6725243bf853308691d76086810705111cee08c82d50eba260c5184149976a1cec0a44c218cf208dc348857a983f09042bf46ad8d5a1fe260ec0731195306e08284ae98331c6c3f74c1787de12b260ac10102351a962f7829b0d49185601180210c29304e17783e706a5274e35886af0a9a03b44e94c11853e0a84578802707921aba607c0c109593036172835298170a1c0ee828c981307d409481a6980f0af41424bbb8a4a2eea602c527174f14a40074ba387be03f44644ba182da09740cd4b598cf22d625bfc31517f9138627089a695fb18ac2bc4aef88d20fcc4d44ae786362a3a548c4e10d7925be207848e8ff70114035472b8fde1d44246462786d60b9418f450194b226f428042e38c2225ba148c01f0ef9020628e82e280b3213c41180590102165426484cf09a6210c42087430ff61bfc1488bcf101916561578a910d811406198855d0ce211521b0c59f0d310a461298ba283e70a64350417f845e2e9a096c7a515ee2e82040c0590d361b8404040598102213436f805880bb094c08c82d680b321344278823109607cc41f805d0b2a1a043ef87e50fba1f9c3f486fb0ede25143d386ff16ea0abc3fe897f0d7e265426484cf09b2185c4208843084a04b4406808302fe11b442383270c3221242fb8291108a0c0c573805902fa0d8a148c51f0cfa175c1178231034b0e94007417f8992020c236832706920694422830300b20d841b1850102fe0b5a0d2c51d03031f2c33e412d855e046451682d705260a4410b88c90e160ffc285405d90962dd441e884b109e1a143ee894500ba203415786c1132a13242678841108601de2128afc80bb212c42681f3107e1a143f486ff0fce1cc43ee89450fca1ef43ef87551292213c41182af15de046451686c112fe1afc4ca82d705260a4426c821700ba232437a87170002001411387370eda1f3c39580b5066e09cc03b81a5025a04a404a8627030215821e8c51b02ba157a0f9c84b16ea212c41183d116fe21142c886810fd21bfc3f387310fba25143f286fb06aa213c15787fd12fe1afc4ca84c9099e13645598841108612cc25381f3101a11cc601c44518030b9c5ffc3bb063d07ce2188011023228b40f98097012a0a4c46480370e4201825bfc84b10460f444228591107a213c41187fd0992133c2698ab31086210425984a908de2fe457e899087a3212c5ba884b109e208c0408b7f107a165434287dd128a2ffc406884f055e1ff44ca84c907a12ffe34287e90dfe165442787fd145a133c1478843096630025bfc84b17fe12cc353884316fe133c3fe4bff909624f45ff4c018c0e1ad25ffc31917fa21041578994937f166c4df4b278a3e2c9c28f85510a9a19442d688c106390ca6194841697fb1074237844497f711cc2244bf9883e12cc224479f89021e7a5fbc5b50d312ace20e841f11310cbe311832f1566269a5fac3190895105e20b845497e7029405380e502352fc620684548fa312043e84bef8ea21e825e2cbc5094d2fb62fa854a97d71e5c2ee4be9885a2f9e118867c8927165c28e849297cb22b4288889e97c708bc5f0c52d0cf92f7e11788fe97bb02b42474bd180220d8a5e3c10700a92f1608384ac977f05d42bf4ba782de091a4e7c88b139e22224c8c0df008e01aa171c59b132102060408a9105c52e6614b869f039609b25a2c2b7056a2322171c081109e2d14171883f173220343a187fb0dfe2e9c5b94bbd8bde1d5a5d3c4d3108211c434b825117470abc59d4b9985c62e0441f4b458102213c171883f168a200c400898312ca212c411869d0bc22dfc3404b45909602044278b991689233603380ee83e7096431281f3108e1654466883c9733208c12c8ad483e707cc31281f9108e0614466801110792d1640682e3107e2d145b94b7f8b0216442c58595108a211c4df883c968b132426983d197562102171cb451086133c2078b7f1006200440389650ec61e9c34e86a1091e12340ea83b10532099c00f87490eee0b8c2e0839507a2140a5a2c823168a094c5cc880d10960abc5d18a91952220025d1c9950d822f444204b9996ea2d125c1c3b908112d1656a884b055e1d0c3f787fb128a1bfc4ca86c1108213245e7880d16770a545154ad58d0a2b163ef8a9192ca1d0a4dfc51d133d261e4e486c0875b0eb4281497b806e106422b49578c32229a3afc3190aa51d6618c8444807b106401e84568dd31ce405a42fd81e61412068c4e512f502be1f084548123135c5df408184ca02444278823109a020441f841f096602bc13486af109613243fe859116890206426882305fa212c1578081108a03441288253101a2e145d8869710821204269840d132a20f440189bd08aa0cc456240d18eb21b0440387a701a221045d88b8681a3103437487590d82200c3d788090dfe201c3d388010f821e1413289870c2e1d7c0a2814701a21ac435788e50a06078c5d140d18f5e17842fb8989109203442888a150a6e1d2438482ff12ad261e4de840d08aa1e143d782650ebe05140a389870d620a3c16a82d30a06290c0898117042e0f4c1828714930f1ebc2f085f7131221240688511142a171438485370e920b744abc2290dc51d7e3af86af0bc217dc54847cd8a2221223afc4b90a062f144c483fb107a) (ReplayFast.packedGroup 6 0x2cbe0868b2e9b3b12c42564d9b8bba175c10481bc9b2f175c6cb85da9b3318b45ae85db0da2365e2968d95840e06f26c9c607160a274a6c8c3190eb2152c2a787db079607a40134bc78cf219dc0858bc69b1f0fb417683a69b1b00341d081be9b17169c2bc4d898112093a6c3c2350466003a046c00b0119361632386d69623160c2078b109a93040c6a44d838a1e283a6bec10d1af936062cb85789aff166c2bc4d7d820a12a26bdc33f08c935e630c88489a6316e46984d77858a35d616180329ae7019c02a4d71843a19aa6b7c15b19f9021e043800e9adb1e145214d6b821201526b4c4d311ce10344018801100e1e144de89650f4e290c46384550d3a1a84646830501b60cd42f7829094db19b433383fb0bc229b42814b8387ca2e0a03cc079001d359e02c883a963f2c7c3d14d658342171a6b1c4751969358654989c919b1357e0ba85789abb1dfc40086c494e729cc5084d5b83ce0a126acc3310c3226e26abccd913922dca1eec9450ea21b0435e848d03f60f745024d558a222d226a9c3a5069935461de83a89a9f132c2814d4d895e129c07180ca9a9700842634d498096032a6a3c2070bbd351615384af094e038c1e384c69a8705a41234d41823604740728015014934fe07482a89a7b0974146813702ed34e61618d389a7713cc32086ce9a73190c3684d378c7200ca69ac385070e0f041914d338212246a698c015033934be1068032941316145044b5584aa2d525a5c5bf1695130e06f8026897f12fc01184c2964f17d45934cf38b122a9a5b7c42116dd2a1e12b8a8695cf182457347578b0e1d5a5adc3f716b5289628b8a2496cf19dc5b34bbd8b0e2ef25b0c52916c132ce2968cb2991f18f46474c07845a301a5e9c20517a532d61f68cf28a87150c65a4c27827a309a648c131192134b61c283e70711278e4f180329903012c6404d2b910222dc5ec888e9a5308cc33e473d82261cf2693c41d0cf9349656384a69a4708b415e82469a43116c49789949a3f00240354d1d89ae269a68dc2610d31346611a867c9a2f08b44d94d158b561a62689c47f0b56339a504c50f1411344623e84489a1f06ec2ec493f884a24fa58fc9490f5a2c7a686c165048d342e4b28a10963f2c7c21a49e18c662782684c6250d7e07dc67e4a9b95361a0255fca59157d341e005806a9a0b1414536ca6d0d390d8623f83608f1f134c206878e9a070c1454c4d01839e075416c4cff876a142a67ec50f0abd33ee26786bc99f308b45844cf7900626f457f4cf5833e0674097815699e70bb41a74cf1927a1af2677c41509ba2832676c0c913fd33ae36080fb08ad33a62068a9899cf097c34c4977857a25da672c303153114ce299830899c704dc1464ce1885619f266fc2bd049102be1f180ae81a326ec4a280d091df10b44774cdd8562189435f4cdb900620043c2896513ae10d266cc2950d3d335e1d284a69177167445d42e985d219f24a3c9470d7d335636086bd0e120ac41598c3a99a70bc41a7435385e20d4a668c1cf05a5333e12781910491333634088f90a75332e5628680999303241454cc780ca121a662ca9d0d390a46148840099871ef44028a22998310345534cbf890211ec0374cbd85d60c8a65dc0c9095932e6175831e996f1eb43c64cb585d60f22115c6ef0455275e17c89d70d3930361c38c0d07112ffe4608bfe98ab092c62a8248996706ec2ee43e189a61af422a83e106711ce620e84710889144e1e580ed004d03de3b1848d12de1b041ee80f70072034c0fd870f0e2e232439c86eb0a2602cc113877e9623133c34087df0fba1f9c5888a990ec625143d38305060625bc36080910a0603dc0fd8b1299630a7c3584caf8d661abc1508988860317b418043fd973a140c28283fd01b21c52656c5790aee0cf4655c173001d32a600f87c70be1305e20f8c1713fd329e02787f2994b19ec123824b02120232609c38918260e12651c0e900d532861be89f0882f0b6c20b4c9f81da038c14443c987920c7a64ec4dd0d79326e23e806a99330eec1d34c2783ba309a64bc2570e75325607080ca9927185c2bf4c9183b606f2647c5250afd323626985029913143c6458c89191a323a644c9230eae3222647c8cb1192060c0e7870a991b057c5e1855e9917051c644c14511a5321e292863f1849321631e86d0990725a43444c818206023263fc5a3133131f61988c7b882a132c22a4c7980e2093a26fc07309be2bfa63bc7dd128a256263ac29d0d4131ce045824e89cb13944d34c6b882a31aa638c6190d7d084e1fd82130cd131be1fd838298db18ec15c86d6939b01c44e64c6b89ba115a634c1130e29319e159871498cb13743604c63882a132c22b4c618dba1a525d0c5a71741317e2538c5d87ee175a62dc64109de1b5a07ac0f301ea1b0262cc24508d9315e36b86510da53156105817698a7042c0bb824e98a3091c127808304c50f5628583d50801313e2078436839b07341694c4d851e0a1a625c1b9051931261ef855c988f06e42ef4c4583720afc1464c43837e0a2a620c6851303260416a432d89ca0cb422a4c3f8b4e1a6261ecbd7119130ee30f8712987317b434e4c37840a06fa61ac41f089930ce26786c1091e0aac0558286986329f414342fd89aa0bf2617c46d08de0d3a616c71b0fb90ade15b8b2498570b5c06c82d29853)) (q (ReplayFast.packedGroup 6 0xaac2c082230cd61a341258071196e1b0440187af14b2394c4ab8871111e22bc51388a89ca72274443889b10d20cc45124cb790e622dc44888ab06622d3465b845a9c0f050c60b82770d6a0aac17c8581057a394c26483ef1966201470385a31cba23e2703c143182e09dc72983ef19660af41f483f70d6a00c400682f90b0239b4012831f0b42381a729c143182e09dc15e841f001a1604253839707460c7c2d085b91ca5398629d86be9ca70be4703c6b513430aac4bec80511f220843ef87dd0f5a25144be88af18e222a24bec6bf0a76255e5a5884891f322b444f88a7116631c44d08b4a900b22d445b868111f22d3239dc957115914ee44e86191135050e00681430b6a16ac19041438466003400482ab0b02050c29185ad0a8e16bc2cb831d004600941dd83c1196614ec40284c909d20fdc72986b500da0a3c13a814102b6091411d8e070e7625f472788211bda22b2410cb750d111cee45a882116ea1cea729c0311cd9394645a8a99110520160a1853b001a16b418e83bb1966165c2a3852304660aac2c08e531cc212ac72882830c2e20140a04e4f8d02229a402c15b109e20143de8e631cd514ee2d684ef0c7239847284143801a160419182a7064200941e08cb30b4216e473886771cea050c0ac83f7006239bc2648233055609d40a0815b109e25f434088ad1bda229a0a1c00d054e39d42c082f9064600941e083210b4216e473884250cee32cc56582ab1ca612ac72782830c2e39dc0a18e730d7e200c3d789830a761a0444f4e77959608cc155814102b6213c40287bd0abe39ae73588a8900b201435f4e7589de18e47274e71895a129c13b84ef07ee39c2739c8b5199a228a738c0311cdf1ad4736c22314e139ae45382c9111139a645b84d3111d399e26988869ccb134c4444e63943a158c436833111152b2e565889d0a2e226a730c52319f1397e269888c9cbb276c3604e5b8a5219f272cc1650281395e2888ccc9cab14a46944e539ca60e5c6f04e53895609dc35a4e518a8e148c119800d063a0eec1e084ab07f20a0c1a8856d0281393e253841f06460c841e0836b07f1393615080269c970de4724c3c106391d666e787589c8f009c1ce8b5c9c8b0424081828c8f6f160c3db8cfc99af10ac66b4e4387e6334a720c15f0c3a157a71fc41f182e2b1c2564e3d8cd619940fe81d90b5e088a71dca43086a103c4424e2184521c6a70fc63d0dad382e24687510fb9280e28e859d0af102b60568a029b4b01ec1314d898a3a166c6c84bc9820e08b41468b2f03ba06fa5b5c6c9125b13cc49686cb0d8e2dac27a84f3129e05d45e48679045e387a5e4c175049e38842318b60929f08c401981751b1124b63198da48d9324b4364894e925b385c49682c3058a2f22496ce1704621b5c2ba8d888d931b2436b8d851c162c047118e09001d1b2616182c50d9224b45e4800f0a4e38a4122857e9c73031c0194e378e6a02ca71ac28d040a093a47ac63b11e935ee2378d7a9c6705a41274e3188961f6c0354e2f82d2093204dc44d01361112716c5a9067a233a715c25b1c4d31ce117816518e538a601983451c1136e63228db89c4f0b14712c07f0499388e1a4800e9c17022c7054e2198e636247058c051c3f38740074c73858a31ca45dc51d117538761a4857e9c3708043354e198b0213245438820921f0fdc086890e9c2f0224214846c9c2b18d431b803283cb19b433281e50445384e27a808b058a00b458085751c1211b4214800e9c230e946cd4d659aca0a12496c1730a5200cc322892c967705d44b1cbc908d91d6e14a8b3b12c61d6a707c63b1a6d2bd61118af49c1b05d416182469c17191432380329c132db4213846c9c0f006c24180a481bb028406e811a9c0b0af436b4e03843e19a2700c5db0bae04fc0de4c3b8c4230ea679c6190a2e33ca6ffcae11a6e1b42533c16d04950b262698dff0d420b2434287dd0fce25143d38a6713290b2626982c905a226c26ffc4d30fea1fbc3fc8983128a1e9c3428995059a14126fec6630cb607b2505c40f141537e66fc84a89bf7107c4ff8df9894e03041ce80269bef19dc2ef8df58f3a2f4a6f9c42b1be310b40074b2b84be097400b4a9588e22a522ddc29f16550a662dd847b04ba1a6214bc47b0b6a2b0a138c27304e2089c1148299052e234a6f7c14d0a9d37b630c8aa11439270e2bc89c30af537ae3a188549bd3042c0868b00836f06dc0194de78c8e1b426f2c2b90065378e26483f30d7a15fc30c88889bc31ad46efc2a11bbb0a7c0134ddb8d661abc15082e29bb31b6c6ea89fd053e2bc26ebca11111d375636d8cae9ba70af469186d7049e096c3f94a818a2228642f18a809ba319dc32286d707e615fa6e7c41d1081373635f897f140933460ea8cd0839b07440e64dcb819a009c082829f035e0a126e4c2831b29371e31786310065370e6e1852b1b8b14b40074dc38bae1774104862f006537060328d109b7f36fc417858b113536fe2c18591106136f62068c2d0d0936ee2d086351b730d042be4db78a1e160c29b4a5584b629526dac5f70bb536ce25a84b1004d36c612d8afa9b5f1484291800e9b5b13bc6d5c4f1006536a62f18a089b4f16941c183810902005a6d2c6d10d9e264c0868d749b47180c2ec4d33849615ec69985789b430fc421284af127e129c6cfc0e31a91) (ReplayFast.packedGroup 6 0x4d433181ed051e3b24765c89f10be22b445985e31d461ec45a54ec98d021f7c4b286a1192e207a763cec100653b0e14084ae9d8300bc0828ac7095d3a260a183c7054e23fc4f78cbd064a002c215837d050212bc756810d08560b1c08680311d1213fa75fc2430cf93a26584824308d139ce674889e9cc31ecc3d886fd0fca2ffe340887f148622325adc201041e29c2495c2a713de002c140842b095d1f66565869d0fea1fbc3d78945169a14dc730428181c60414065414382861f644958e730a7e39f45ad83131d120a0475b800e8503107c4ff828113652d6e3ec8e730a7e39f4495814316b6043475b8bff061a003a5ffcb5b021a24ac3ec8e730a7e39f470c8ebe96b71f64739892b17fe2d6a739ce731d1224ac7608ec31d6e1f640a18ec70616003a763cc01121e3af2762c4ef00653b0e15c892a9d8324ac3ec81431d2b335c477800e9ce724ac3ec8143054e39cc65d8b5b1d2a3afe75e83f700653af62eb85db0cee0a0c2564e95841e23040074b5b894e12ac33b82830bb924ae4958e951d121f6429f8e7d058e3a5474487d9125614fc73e81431d7a2d6c36586cd0bb23a440de81d90cd53af673e89ff167a032c0108d950bb218b41634e958fb224ac29f8e7d02863a540868b5b00653a563ec892b0a7e050c66b85ad1d292cf62168b3d00653ad6082800f085a12a274ace191d2a0c725ffc5ad1c3124ae49581430fb23ad474482c702861f6475a8e891256107c4688032944f107c25384a9180239dc513492b82861f6475a8e89083e00c41078be711822ffc007837d06d6112473b804513fe24ac16184fe9d6b0a9c7398be7006637cc2538b5b07ee32f40128d969d2b00946cd4be7841e2dc46cb47d98fb22f9c29f8eb5083e3a5471f4ebb94b631c275ac1430fb23ad45f34eb991de34942534eb58b5a3ad275bc03307de32ea75ac53f045a338470c8e9a9d6708b46704cbb885a32ea74cc8ef1a4a3a62758c7dd128a213c755cd790d7d2f464368833114a222c5e8881a9c330eec173831c97cf3aac3ec853f0286386416380311be62b1c75886b5095a03845f380ca9d631f642d58e191d560b1c100820f00623a445384bd186622f42757c8b5115a21bc44688a718e20cc452d8a249c333864756c4ef1aed3aae0178ac71ce53aa602c88629c331f6429f81431be619f425484a700a23492515c4c91c311f663ec8a2b028638fc0648281083e19f4175800e9c330be47474d2585ce003a515c7d91d12107c15585811a4a1ad471f86af051e39dc0708bf9019635241be868b00a2300425384c90d960b1c018820b09fe11cc12582511c321b04401880913061bfc3448a2b1039386670c88b49d4f16047474d799af2211a73cc89f115a22cc4378d59911a229c2f18d588a0318643628501100534963ec8e891cf20b1c10782011a4a00c474884ff0cd61b845688e771c7d34963ec841f00623492752c2e506993a8e3fb8cd89d4322bc30c88a89d3b3a44335868b0dc139e63ec8e3f020a39e42778d749d230dec1e084089cf31f6471f81051cee107c25383bb05ce39e273fc6630b72055415281ec8fb31f641538e9102863a742158e7e9d3f05540f64e9d854e3a6e6f884ad1d2f03240074e9182861f6474b8e91054e16d4190842b05d612b474ac2810cf93a4674a82ab05f2160474882a711de3a66253842b001d3a5e15c87d982861f6474b4e95854e39cc74a4e97854e39cc16382a71d2b00cc749c4ef1be6129a748c4c91d1f201436088031002260c4b28681113e22b450888b2992b325435a47d9805a0a9c0a18df3095a3a3c2538e910fb20df401888ff09fe11a46a480e10d693a4636586ae9d1f0a9c0a18df3095a3a3c2534e77808e39da747c02d0fb208041078e7b0cd616d436586e09d1b11a427f4b519146220c43988b711562d445044b4d969a22da743c95710991f66190832500161f6273dc37b07820c9247fc36b05ca0c820a1ce7b028623fc7448de49cf7050c47f8e890066081c4c78e870a46151c73d4e8b88ba0d32744c10d020a27fa743ce870a5a39f2743c02d11fe107c00680091c7e032c73b80231cf3289c18f48ff8286003447f8e790a46151c7438033018e04342558ac7073a381a743c23304163a160da81409d070afc740c2c1006539e647f8143054e39e40868de49cff1ad413b84ac9cf312ac0638de491ff050c47f85ad1cf139f610782070bb139ee11781409cf3050c47f837b001a0c8c1538e730046002406584ab1cf212b421284fe91f323e445a4e798012032c25580330402083c365866a91ff0034190831d0a46151c01183bb11fe39ce0868105095523fe0048033131e032c10384ad0cf605020a1c14311fe39cc1be802f083e002460b84491cef037c0654e7391fe39cc20f8bde9ceb01644304e73805e050c47f800d00120c7c01180cb182d289e1be844891ff003447f8a27072e381a738c5170abd39be21284649cc721542068852944f00bc0a18031144e0b1a72ec6811159289e47f8143005e00340048a270196008c703c5ad063923fe0a1800d11fd289e27784aa91ff0a9c018802f1cea0b1a0a1c2330286107c47f8143001a0be470385b5063e00941dd83c11cea107c25384e907ee13246598c1704ee1ad41198d290276289a65bc7af14b2255c7294a278b3e2b2c2db85b50062)))) (q (q (ReplayFast.packedGroup 6 0x1324774800e9dd721ec43a8a0d10c93ba6019816f049e01c442588210fba26ec22b88409d133a240bf4ee79dae00ca616cc2d0d013b9633e8ccf0a5a3b7a76bc5d704121772751c64316e13a360b482109cff052c0a04e018c8606b42ec4c53818a003a513c6d706d6129a47cca271c7e3b6c224436b87e22b1a0bfc17f11f23a8c5fc836b1dae2f425fcc677083e09ac1538ae886d705fc4f785a106d60df409a88f91d46235c13586b50ca2380418a8bf91db239fc07482a307462de40ee8da30cf23b9427f802d18a538067518323054e008c01284a7095a2f147008b4f009600c474648f982fe23e433b841f06420a9c2dc85d70c5a359a772c4691dbf01140074e9d8a5a06dc2ec48f991f23a741e38bd11acd3a7647c817f1dbe2f442dc8023004a0eec1908ed3095a3b645e28b4f0012371c2ed81bd089200c410f8e9c9cdb2f141ce802d1dc627fc08580551cae39b2771c0bb018a395c0134ee1820603141278137001d369612782471b4a003a76fc8f91acd3b765ba8aa49b8b11a433e80891b893b662538edb095927be60085bd0c56295a47cc17f11f20f1c313831f06f62cd409a89ef1b6618b462b84f1092e2dc40194e7f8952130c0238e5796f2003a47cc7cb026a05fc62b84f10c5a1b4476c837d0b72234433e852d11f2395c18a8449004e39dc25685d51cfd395e15380330bb612b41028e5691f3008c191844900d2019c13188f89db304d40bf862d18020c7c2eb85db095a008c012867917a6395e6a4824e86ff223c4548a0d10e105fe0bf837f083e36741904b8d911606044ca48f9848e003c0b7803286ff23e47518ed51db20df42d0817f0b720dac1bf81350b023a8c76e82a7095a0c8c0118b4f008e00240838d4909923aa423484ff006205dc12682510d6a30541478e570146217c40e8b73171a28b276ece3f17f23b6e0838e769caf132475182f906460a9c01183ab095a041c6a4846909fe0f3c34087dd0fce25143d386c10d7a06044fd86191cae20c442d8147174a1dd276cc8f91d460c7c76bcaed0d6928fe4a28a3e999b05d412748f991f205fc09a8ccd1b3b16e46b34ccd89920be42c08c01063e0c844028023075636745a78d49020e01446b385a3199a13a47198032999b39e456586810fbe1f744c187ad128a1b0435e853b199a14dc0e98ea11696217444588a509ca2bdc3ba4b4d914622c445b8b4d118a284276ac4a7144e0a9a4fdc2af10b123e676985a11a8a0dec0bf86e105f2160440288f913f6289a769cc01063e0f1c25349fb9b661a044fd87df12ca050c556c2af10c123e642f82af11f10606157885c82ff04d417c85810302107c2128c5713de0c8446b85a11b5a37cc0bf8251155a2132751c4b313dd289e2538a27005e2b1a4bec7af13062d2c72e4181826a25f462b84f109de0604297813f006604ec31d86d10cc60842556cea3155a39ca751c8ad15ba320a556c5e316961ec63d887e51d461a0442f497d8b4218cc600831f06421b4436b8023004a367433184f109de032c55680090066070c10885690cf9050e4d086a114222b7209ac1351d6625f40a183c71d913b465e58a949d9316ac7644ec7840e08040f64c43857208b46214e7390f239cc4434ec5857e3b12760c1b30bb925f609a897d1d670bac7594ca187f200ca4bec143078e25f45e8c5af0b720c7a5d7c4d311152d6e0868ec09693361c33e4a47975e221a4bec143169212cc09a844312fa165c18c853f194236cc25a8b5b05f216043708ec719f2006c15582bb0236291c4278bd1036617741d1803297a33abc34087e50fba1dbc4a2897917a231c47324ec780623b1a4bec143078e0c7c2d0837b19422d246d984b3026a0be42c086e11c3625f2767c23302a925f615582bb12fa06cc761c0331b8e0e8c2ed4b3589de190459a4b4982862d244f74e6391ca0a7c3094ca1857a04d25adc43d194126d6511885492d325a434046cd8856002c1d28ec2826b04d42d586cd1cc604344da81351cc604340a1854709d200cc748820704022d6c47281ed0d56386a5adc6cd16b53b1e7488e1a96b7398c2748e91021a2d6a366c6cd1cc53ab6440840d111d398e0a18e63001610ac7634ea79102223c67488b297ff1e144c18bfe9cc7398c09a841f1d1314fc0c04e63826a050c5a4c5ad13e124ae02c824390a6398c54c4135826a050c121849717ce043475682c6848704d40a1824306f624ac221830b169212cc20f85b516b62f8c0848105001e08c402a4b49828604d4121837b078e189c3168b351aed26863a1885884870f1c5a48324826b04d44d0810d048626d627f8031058d090e0a183c70c4e3a2420f843d1d4e11a42da8cb9048626d2753c9a1099204d40a18e8909660aac17c8ea696b72d6c1634e1b841e386a4d0c9a10b6a3b3a3ecc05910ba216443085e30fb126867448ecf026a050c2c082f9096616842dc89a09d9f050c1e38e891693107c6008ecf063d27ee4fd866b0442359a4fdc6170d7e200c3d789830d02227c45688b313f62d22767c00b1d853b362358d49095d04d609a86cd89de3a443664ec98b6a0c7a366c4ef0d9a1b2c0868e1b006504d6744841f028604d40058ec785ce3b0a09ace89083e3b040a18db3096610f422184b5078e0be418f837f05863b1c2da82ab0236060452385810b4218e429786cf027e) (q (ReplayFast.packedGroup 6 0x10447784a71d7224142418ed3054e0df42248ab91c9e328a020c4a105fa0104036817f026a02c465d84ad04f625f4357868d0cfa174c00749ef8dba2b824bec2fd02fe01b402084a1016212b40608b3f1d91174e09d824689430bf4020806d02fe04d42508233050a04fc55c44a18b3e16ac2978ab885fb010403682fd094e0eec76442fd826a05fc55782fc86f726ec5fc42fd808216ac0bf85b518023a6a020c13502fe010417e8aaf18f227bc09a817f00820bf4557897d094201b42de837b0ba52abe65984a30ca9174e2e98e9b12af19e42518aae8ba7255c1dd82a71bbe2d8c4ab84a3045a0a340d981b90ba6009c074800f1cda3ada4f7c04102fe04d458789ee98f32f441dd8e9a982319e41274b0f84662c3a4f7c2fd008201b40bf813513dd2d8e190800e93df27bc2518287144f08d400749ef99762f146e1497d808201b468b817e92af12b413e85dc8cab08cc795432189e208d40648c451d6d0bf603684a707762f4417e804102fe01b46fc81b30952031c25383a3026a195414289ad1d9e0c8232ac8ef120a079c007852d11c22d8c01942fd82fe01040368df9036614fc2ec854705fa0c8632a81ec85fb01040bf806d120a26ca020c4a1144e255c0908c7900da05fc09a858113de132405884ad178a010417e81790b720c8435a8c1104fa1944331897d00660f3c274884f1dde22b44538eaf05620acc3768dec9ddf1a04770c7dd128a35666bc86bc92fb058c10842fd93de128451385810992213c4258d791db90106036817f13de02c45e284c90942289c4ab8233024231e409a82f90b0225f42dc8ee1050a06d401984e9100a3a3c4a08d590d020bf40204d59915a21bc6ac889e85fb2b2c34087df0fca1f743f387ad0f7a25143d38e530d7a14dc5a581fb0bde222c17e886c9dc325f45e8802502fe01b44f780b1095a29c606082a880831f7c3f287dd130625943de89bb0d3e394c2f185ef114a222c4368a490652283409680410dc5299645188b11e4e22da4beca2718f205fc03689ef016212b40608bc5099212844ab8233026a0be42c085bd109e299414281390f2e06bc09f8e85004e13a418a8e731e1221344be86810fea28444564a65909e132417c828f14ca39ec4568f27116527be513817f12ae08cc63c806d026a3b4c25389ef06f60dac0d78285053e078c5384e7b90421f7c3d68e8714c9393e09d8098944f05fc0368957026a289c46b8ef3018208cc6d6863b036a0a14154821d042204ec33e4a2780da04d45134de3915a22cc793889e98f301b40bf853f1a52255a60acf0d1ca12fe650686710ac127be25384a907760304013495780da05fc75c80b11d352426063828c91ff16842d189ee8f67149455c44a180da12840bf85a1180232ec72a800e8dfb0fcc1fb857e894305fc03684838a7e2ae2036c41f00da3c942d5806d885a107c33d817f026a16040368323064239ec15388ff004a120c35788d717f216e43288159001e1284063828d026e3b82250c84b084a1a043ee867b081619dc37e83f909420a3409b8c791bc51bf633d86771ddd06360c682108907107c03682a7085a05fc2418cb3001d120e0368483083e109417c85811ce621344ab87b30dfa3bc2241c41f00da1684190406d80da0df420f8425090501b62cb842d001e109420f806d0b5a3864205817f05f2160465989091ca239ac7868ef90d021f7c3ee8949128a3c1c30c8a23153221d2484c67b121101b6216800f084a107c0bf86af085a16b418e802300da0f0470c85470cf6102c33b81350b0232cc46b85af0ca2006c79b84c90942305414681b5026e3ce405180711dee00cc6f187dd1042393c437888d116a22b428b8619154d378e26489451376115c4458de311213ce613182469e6f10941a8867b0cee12ac1fc80c71ddd3cd608c88189e5706ec1464941916622dc454888f115e21c4340851712813c9e5a588c51431299644f882f0a762992742ce8500653bbe01981b502de0502532c25515492426777853f02fe04d433e8df318ae13bc2508909006506f63168e4682ff05fc2cf817f1e4e107c7918f2b0b6a3b246008023004a0f1c7998471094e12b45e28b4f09fe002453280310c5e06f227dc03109f506f60de85da9e67107c76c84489e6305d41234f2f9dbe3152796c02f1ced3cae0bf81350dba315c794c6d109e213bc4a54f2782fe3c8c792c5b506413c8e2d5817e85fb0bf41fe4f2190c222dc447883709a61ff278fc74313922a4a78ec6810fbe3c6e4b28f198d423c5e14a883a9e2b01fc0194f138fea2a7e5ba8a9e9d13220c67488909197232c2b0417f9d1205fc788c5af1acd3bf677e88b48133091c04c824e928318644a089b69e1f0abc4284f0d9e12393c34088ad1e1721bc43f888d0c32145c6604f098fbe1f744a489450d7a3c1c30c8889148621ea783c88b148621f2782c6c11e07060430c8efa9e030fcc1a74eff8096003a77ec85f055e3aba4aac42512a939465e68e509df70abc42d4ef782163bda77cce5f11693bde08184aa979b2f3444149b5952626d2770cee11dee093a62fc3a318bd3bde08584aa98bb0e8c62e4ef589a62152779c4a9095a13bc5634e899dde3a22778c841148620fa777c4f11dd304d462b4e8982fe04d47448425085a19ec2058ee918ad3bb633d816f049d3ba62c085af09de) (ReplayFast.packedGroup 6 0x16bc2c084830a8f213c1be8e6b0a8e22b477c86190ba5151e73588210fba25144208a230d76186438044838b5a109424184a7196a11b423280830911120e2d78581109e1b8424182ab109614fe41087dd128a3aaa241c22d16820a1c14280e3098e00941e18e3d041206fc09c8c5086fb3abc7588820864b079c1544323996a0a9e4d5800e826b079c14440418486167c3d8813518ae01020bfc42b0066031c2574041848601040bf84b3078e0a9c191417f84861ec402082a7064a05fc47f83c70c4e10ac17384af01c6352400580cb12aa0be42c088050b463552192c325083e090c02083c7054e168465c8ab8864b0a9c02083c704860c8e2d08324854f165c121c243090614fc02042438f6204d462b848304860a9c02083c7064610ac3d889410972151c313832506fa3b3419285b905f21604495884a9283120c1218041078e0c8c21587b11a89151e02083c70906090c191842b197a2ae229fc3c7153d090e02083c709062a7c3d8813518ae120c02082430a7e3c8c18689410a8e23944a38b2711aa077435849478b5e0be42c0892b1df92506020853f1e460b9c12184b908561ec42578d4917711f6630c894684871ec4774853f1e460b9c21587b1095e0104241830d05ca0be42c089411182185c3ec8ea7048622d478f885e928312bc17c87d91d4e3bf4121cccb04851f660718d4908d914fe2a384830f6201041e385ad1c320c7421582e5095e038c06380270fb20a7c30986610ca214fc6fe47d9890616b470c8041078e0c742418041078e1ec421584af01c6131a241c7b1026a315c24187b100820f1c2d58627152a16d42db8cb90966107c17c858113922ae453287d91e0625024e4c4830b5616d460087b100820f1c3138a950b6e32e476484b31b6623047608617128126d628789b6928339d47548f19139226d2241c13509061ec462b45018a2e1582241c041087a1ec41e384830a02189c737453f83563282280c4830a7e0c4c67c817e8907010425984831b660be42c0850106162d3c5a689411cf21a043ef87e50fba25943de89450d3a394c2f1888b1af2288a5a7c2eb05ce23047608617169e3be434087df0fba25944a28f19136a22da280c0410966120c6d9841f0f620f1c09a82f90b0205fc5e88c15169a1404064800f046606bc142828f1bc639ec4108e670fbe1eb47434501895e140460582351a4930566d981b3182a19e42968e971815120e20f8313090605fa60acdb30bba127c62e4a9f8b5616d419247b18f62010424a83c7026a16ac2da85b719722a7c5ffcab91acd2a7e36e8f28920b3cd428247b1996e04d40208499182a239463c88e912061ec41e389051b3a0c92482cbff196e04d40208499182a23944828c7911d2240c0f781c7099216041868597153e22b445a88a710de317c28b832f100e1e9c5ce8ba518d2141254fc597182a16bc5ff8135008212644728c7911d2240c2648581153e32dc60a85af026a010424c88e518f223a47548903853e240a63cccb70082305447287b117fe241424c83c7026a31e265bc041182a239427784f10db63a44019863b1ae131e626482f90b0231e419285a118ba212c34087dd128a317c7444c7989921604186859718ba3aca60ac041078e1ec426380ed093204d460a84eb18f20c942dc89711acd31e660a8bff09d6241417584c90b0216bc2cb8cf918f103ce07983fc982b01041e387b1098e03b45ff89050932132460a82f90b023a9c4cb8f1d1095305617c85811ca23a9c60a83251ce639842d08b4b1e12397260ac2f90b020c342cb8c148f632ffc02084b3196e241418982eb05ca0be42c087b11b5a18ec5df8ddd1d951ec618985810f6132de09a8041192b12646d98c5d845a302a5ffc90505d6010424b82f90b02230462e8ed70c2e23a40198c9509e2132472886bd17fe200a64ac9050082125c1758ed718ba00cc27884b311aa36cc0d988c10c2e13242c08b4f909a3c643fa87ef1306251434086bd11692416020813502fe0f1c4828e070645241624c8db30a02289c6054501846606bc1464041808210ac1738501094d23a627484ed00651a2e5a388488a033254474804105ce0bac17e8905192a16d42db85ab0856002c280832500462d3c7798d668a0304d402082e7192a0bac17e89050b3e16d42d584c905f2160465b84710d163ca42804cb7992a010421582e705d60bf448285ab11f114065328501196e200c62f4aad93de00ca280c8af10e222a44478aad0a01355e553889a9aab355442f88b3115a227c72f85e31aad35563408f210fbe1f743d68945171a3ae47478d551ccd3ae64fd8d5515593a361318248992b0104173842b0016241474684ad178a3252515c8ad1e16229a3d8c2f9100a28ac4fd8aad030214442f187b10a6d3ace75987dd0d023bf2759c9451376317c439889111562f345064e8d920a393a736c21f1d19393e2c0884b1bbb1a046e1c7df12ca3c644264a6590c622dc14a8a6498f331e443188b5116e20e414a8255190531e654f885f0b2a22ca54fcc5f153e200a62fcf050d792fe635a830f1bb92abe557886c96c714ec551470190da1c04557c87d114a222c4bec40d1419241675980408d1b0fa41fb866a8ba73b7435e88ad10de229c44684a19006145c52c89b685fb10ac5e28c5f1dcd01b60b78210808301b40bf81350942))) (q (q (ReplayFast.packedGroup 6 0x1d9c3ef87ad0fd21bfc2f9870b1b6e248c08b830705b615742b086bb02f60b5a0aec58106aa05743ef87ad0eae1f943de87e90dfe1bec4a481cf19a105762c0835502b9036661284c901f616f41aa85810e0e20c443d88a90d021f7c3f287dd0fce25244b286fb128a1e9c732869d09ae136435085ed0bde036429a818304b201dc40c418397861afc0f881f7030514d60a2853508722a6406d8a1681b31c4c06c87148e0f30942c0870718f320dc3408c698fbe1f943ee8965186e1ef44a2869d1a1217bc62e47078b021a0461280fb0e0e16f2409c4c91026134c03b887481b31de406c84010a151f1629587c482bb1f943de815f0a1e1f7c4a484d309ae1364229815d0e2d1c1e2c087e50f7a143c3ef87ad0fd21bfc3ee89450df625241aa8c690e0e2202634c7df0f5a2ef461b85810fca1ef40af896518bb135c26c88c918ea1c2a0afc15f0c4a33f22e4c7e90dfe1f7c3d685c898a306cc0134c3792ca30e2612c0fb1089305602c8858961f17dc5e881b3053e23544a3800f0a5a08cc5878329116e0a2c082803297a323946fc4a61873a0f320aec76b02b91df600f870b0efa232420080f50a111e662c082f914c2090a283c70b0802045c283471998ea319a383c25509b2135c26981cf0d7e189438b876b02ba016c2e4ccd10ead073e12a84d909ae1aec15883d108a61c5c3ab8147039e075438381870f32004a0aec00502ba0cdc2b0453f860a17b429b445389b2016a1c9c61915450b861ef845305c20cda134c849108e186429f80fb0b7a160476e84c90726107c25982690952196c0208445186a11f44c8439390421f943de8a1d0fba251463881f70c323b7451283df0fbe1f043d68acb09162114411883f17460f441578a150e8a1dcc5eb877f0e32000c1c985c50b92179c604453f8a7e2132465c46f1cdd14fe07d858110421f7c29f8965045a050a29fc58101f620843ef896510921f943de8847143a056c30c8edd0f8214fc1558acb048e093c13180831ace399c50c85e311952f2e044833b001d2ee612a825710152ebe42d861910b90df6549883a81f70df430380fb1e212d4e03d800e969f14642ae454788da0dcc233453d81c612ba1bec37d0b5e151c1be85af0b0214f473a4b4d958a1a0a2a2c5450485151e02c885e8a7b3c4c78c448383be0a121bec0fb0a8a14f42fa85af0b5a182c4d185810a8e1324060822d19f2120c14382ab06f92c9e6d98c168907144c0748c350906213a2a3c5810a8e0aac67c837c954336cc4ff4547818216041168cf9050e144c4ff8546953f0af462b84ef0a4219e46d780c918160a1c154802301da15061d48cba89473adc47743238082154419185af01f61e5c25181530a82054c3cb82bd04660a3406083248a8308cc020854105161984060867d004e12941e647018e023a4a534c4ef11f528ae143849918ad0c8e07d8041064615424d5c8710662223a191c5af0f2e0c8c0a98db304662d044d5828a864716bc3cb83229357127433e454184660a2c14280c1057e3a0c01382230c72100c33544a38b5e1e5c07d832383ce301a07dc04101f60c8c28f8551073e147c2d786510f2e17621cfce630d5d0c8e427839f0a46148433c867701f616b42d78581094636bc45688a7064613246f6815b1b4a0aac15d82b917963aba191c0c911de0c8c4728eaf0556302a251c39f0a82148c290867901f616b42d780410b0228ac4d58a690d5e1ad433082a1053e009c1e684a309420a3461b8da494d3239424c829f18162cbc532cec7006526ae0178031001e13a475b80c911ca302c41082ab135528ae29185210cf219dc00780c911de12bc4728cb518160aac4108e1713550e7e1cf884e89430aec6f2439f8b5a16041cf88a7115a21bc30c8cf91cbe1284446439f8b5e010407d85510f2e16041cf8233029e04bc47286af0d6a198432886630542009c1e68397092a0aac13b8a2b021a2c2427f4a2b8952109441089ab8fba25e64a289791cca31c45d7449584660a341088e38873f16bc07d80410aa21e5c0a981e70d6a251c1cf800f0eba125424c8b5300660ae409a4947846a33221cfc04101f615442d7858102a6079c35a86130cc2194400788210fba1f943de815303ce1e5c1cf89471356127c4e4c22d051526ae15c817e928f054c0f3879714d10e7e1cf83f9064e0d141168285055625e47328a25175d24ae06488ef18160a1c2578db301da0ef426348cb851e359209ac797026a054a07dc0fb0b5e010428f8329116e00cc2a880c70f2e2354465815305761952465c1e7029e289c14548b78c62309245acd5b02a50ff665a846c86530e8c31785d681f70ca42d688730b5e22c41fe80fa81e736cc3508505038e03ca1fec8ab0b0220e428b88b50d021f943de8e410fce1e9c3ef8965116e1324350869d0a0a17ac08983fc89cb132477744a1954229aa241ca2b0d021f74423894513761af430c8aae8653160407d84c91dde212a07dc84f0b5a16bc241858101f6229c43788ad111a18642508a2281f7160442386810fba26ec4a287e50f7a24ac436888b10662654269833109ca2924506832901f619c420c88ca92831894389492b8d021f744a288ff8c32288c42044838b5a120c20f832399f214842918323100b385c6d747b1981636ca380c39f001d189e1cf80328ba700946a544838b5a) (ReplayFast.packedGroup 6 0x1f744a282719df61b020a4c14910b101763d6850f00ba283a0c3cb7310a505264ed8b7281eb03d4282405d8bde017207cc3030a1e061c50485ef02921ba43fa87ef0f5e1e1452c875301f10526181850f100620043d7878514b21d5407cc925086a05242088123024a33f435d83e304e203e413942a7854e212a374c4d709b207cc0ae870912821afa0a5c1b3128e052a153c0fb000216e40bc858109160a9c56586e9113614ec434874b11391ba615380fb159600042dc81790b02122c37488a9115e21c4750874b8d021c1e3ef87e50fba1f043de8945143a289463881f707be2e8c19580fd0e2e1dcc49d8a1302520582374c2a7143e1f7c6858848854f1ba415380fb0b021a043ef896513422282374c707109909ce33984130292048c0928cfd0d761894139826d0e1e035437447078b021a041538581158a1c1a382c52d06521c140194719801a14ac708470798d2216a382c6311d39172629583a505ee29045ae414b801e052c0d881ec8a6f1d0c42d45358e862142153c4c901f600042dc8581054e17842fd80130d021f7c3d689651582228445488711b062202153c0fb054e2112252c39d19650a9e00085b9054e132400981b30a6a13240098221004a107c381800f019208d449584af07461b84204866b0576371a153c5810002132434087e50f7a14dc3ee89450e060a9c6fc84a5037637c2252c67b0cee17642ee8617094a1afc155828c854f132438185c9037606e46f88705098e0e74153470581d6030425783a3001e08d44958d6b0065172626487050b92131a382c0c101da2722381c52b074a0ca445b817e8b930e742ed85dd0c5e18c471c8677095d14de2e98cd711de211c0d9800f0a5a08cc5bc8e7f0c2e35ba29ac52d029608cc72c449b8cee126c7604507914e22b4229c61914e50006000884a876b031c1d5cc0b15410dbe21280c9046a24ac4b9828d09da0c1e0dc803285af14b411988e0859f08d4495426985621c6210dc4010a05073e0ad8246830f17b4503853e82bf2ef446286a4802736cc6fd400181f6211407d85bd04d2000420f8013096617dc02086b5088a2ff461a847d1322098c65184a9182e002402284ff09f635f40bb824c8027211c00980fb0b7a1604411835510423b743ef87dd0fce188c31289450f4e1b0415988c90e261de442687ad186e2ef428340d99b661a840d9828f1359004e07d85bd04d200040a2841f09920364732846f002617ec6d98aa109861122009c0fb0b7a09a4000814501b222a4418825500262b5442d401381f616f41348001028a036445485810d021f7c4b286a50fba251400982b1187231720a2c5f9073a101c18a84b10799036613480010992160406c85fb1b662a8426189df0a1e1e6461a40d98b0231e42c089db0b021a046b385810fca1ef40af850f0fbe1eb44b280fb0b7a000400986bb0aba0c9c06c8bbd186e317206cc4c9119639a2009c2690002132435f86170026335c6768e571bf5004e07d85bd09921b846d981b30bb219e4009828f03c61a843358e6906de232a009cdb30366073c2ed400184d203ec2de85810002004c418889b01b217dc02081850d021f744a286c1055601640a2885a81b30d542c088a901b20eac34087df0fba1f9c4c18af712ca25143d3869d0d7a1b04048818681b322a42c080d8830f17bc0fd877c81b3286c3fe87df0fba216c4b289450d820aac1168a7d028d004e00080fb04d216f42c080d90bee01040c280130d021f744a2818683e3377c46d41878d820aac0a289fa80270d542c0801310521a043ef87dd0fce1eb44a287a70a1e1af44d3862502f5004e2fb80410b0206140098186839f127c145418794361ff43ee8853128a1b0415581448027095450d8aa50fbe1f943ee87e70c4a252437d89450f4e004a0c2c5f7073a101c25b83cc82f7141428180f50e261de42008305076a14da009c6c10556269c2fb83550ffa0acc009817b073a101c1e6417b90760516116805b828e16ec72640138e261c0c12a88e50a0a2d540e382cf0026016c0a2818681b3000407d85bd06aa160406c88a10d021f7c3ee87e713062bdc4b289450f4e1a7435086bd134e140c0ea8625076a1df206cc00101f616f41aa858101b220dc34087df0fca1f743f3898315ee259461b87bd128a1e9c34e8d09134e17bc3be415d83e61dd206cc0010b02286c3ef87ad01b22ef44264147850e0a140608c5081b31f943de815f0fbe1f744a289a70d82213402ec965186e1c62000c0fb04d216f41aa85810992309406c8001106221ec732868104aa10943f287dd0fd21bec4a286ff161e216c26c84c90b7e01dc549805d1b9a051c5e14077855607c477d405d89b2373435f8217178607e4615805d028a061400987030e0a2ed4681870a800313242c0815d1052134c340882b0fba10944a28b0f104a073c54986250002095c03b880a80031a043f486ff0fbe1eb42878001039a334429c400189b2135c46487210fd21bfc3ee89450fbe25240bd8453003a00040c1805f1781073e15582af03e220920bdc6bf0c4a2324389870b0e96086c615415d8b020954341858102ba134c43a84250d3613242df835504b217240e7817a84b30aac157885303e308b42dd8bd0839f204c0c1c7e70f4e1f7c3d6811919fe142c1d98db682f713643f287bd02be143c26b88c90f26)) (q (ReplayFast.packedGroup 6 0xf7e3658dc9095d0a9e03482a687271d84638436f8c0612e447186b286cb12dc6ef86b0865711f422242a7883e344213cc39d1bbd09ce30186b480271e74009425989922ea20fbc80f0e86207a0f8c41300bd074e3848bb51c421b8a0e5c15b0f6d0006000884e830f2cb4382414b84660a2a07dc207050d024e25989fd04d61abc4c48a5101c201de71f8c3480d7264461a405d965a18c45b8401d94a63462000c84b00ee00042c084e4800301dc02e80010b7203ec2c0801d00d6024c44e889b0d021f744a2814993f631c2049c58104ca1a0444e88690a76226c565848b0fbe1f943ee87c10f7a251450e8a251ca62c5463881f707be0cac5d184250e8a1dcc2538a13071630240e585c480d7211c03b858101f600045658179029201ac24586810c321f744a28707162901ae03b806b0b0203ec00085b900ba0074049841f13fe3b542538c35143e32d406f8e770fba35244a289551719024e56581790d021f744a28c5f0916024a0a4c0010b7201dc436806b1e1e1f6450f406b908e160403b806b07262122035c05d0b0203ec00085b900ee00744778acb02f2122c0a4841f13fe129c0608c01088a30d4035868108e61f943ee812d12f21ef435d89b50e0e222a0a4c5b902f2160424580930d01007656581790916239425981c70d021f744a28149003a14ec0a5401d8fba251434d81790916211c0498b150d82269c436887d10ba00745a241498d021f744a287e50f7a1f7c3e08acb04ca052444d853b10d2227435f8e710aba2c5426b81f706562e8c3a287731812284a0a4c7dd128a211c0498b151091024e3f287bd0fba251404988490c321c1a049c86d10ca31c45128a1d09a6135c26c81f70dea1db419b82e105fe2a6203bc84b0126017400080fb0b0201dc0c381490bee010407e81f1004600941ce8a61197632cc329800f0a56391a07ec8e5092e126407e41878b72160412c818704e6160413c41878b0216e412c85f70082143c0c3841f0d6a1abc61a86610ca203a434087e50fba1ef44a285c914c2009c0ee85d90cf21b041558ee4830f16e415385810d021f744a281d3030d0a9e2c0825904f31a043ee89450bee010435e86c10c2e0aac13c805b073a0f3433086ae84f319e42ec82790d6909c66ef86b684b317dc472849709321a043ee87e7128a1e9c07e86c106ca3bea07ec29f03663b0433c828a80ef024c02e80010b7203ec2c080fd00ee226c43488790d021f744a289bb12fa221c2128b0f16e6216203bc0fd0b72160403b82590d021f744a282710bee2c3c33b8df30d5e06ec32885d884b316042dc80fd0d021f744dd894500ee1af4360861705560dbc12c840b084a3bac787897d1081096634087dd128a1af430b86c105560dbc12c81d38d021f744a286c10d7a18944d387e70f4e143c3ef87ad16e621445078a3903a60a9a1b7ccd711de048e16b800e80ef1a043ee8945024621ac43d830315321b04205807682471a043f387a70fba2514091836591ca071c35e86c1134e189478782a7973a2e946334093909603ec02e8001012621120a5c9fb0d7d024e264809301fb17dc020841f096627fc25386b519ae1abc61a839d0ca2130c771829f1ced024e2c085b90bee01040498e650b0216e407e412d89a6219a07ec6810fca1ef407e883d136a210200ec7210f260072091c8e50bee126c09640938992109404984b313fe111461a84731321024e42384c9084a143c34087e50f7a1f744a2883d012603f6340883d0a1e1f7c3d685bf0d360f8c31284d9107e28e450781d30e1e1bd439287c70039024e35f855d19fa03f40fb83df04b20c0c51c8a99024630f200ec50f0d021f943ef87ad0fce1e9c3b789490606283c54c84390be6104c00e83ff19fe0d94049805e825b17dc3818bd1053e08840a5405d81f60a9c02e812d113e141c459424388a621b2096c05d054e00042dc80fb0b022d8c2c080fb04862b2c096886b114a1a043ef87dd13061eb44b2894515ee0c041b78cd4825b160407d82431596276c35e86c1134e1864312886d0d021f7c4c18965025a0dbe2f78a3703a21a7a121cea1154505ee1178d0c80bb212c07d88450b02276c02e40f38e0a003a02ec05d054e03665b9883a80bb16044ed805d054e160406c88a90a1e1a043ef87e50f5a1ef43cc80f3083e1af4360861705560b5c00780c9046a0b3c1b78c0b050e13ec6d984a3021635cc15440f3883e0e942e480c1096a12b206cc17b00ba107c15380fb000216e42c086bd0d82185c15586810fbe1f943f389650f7a1e9c06c82430dd2211c35e86170d820aac4b280d905ae07ec28782ab083e03cc42080c9046a32ec5248c0b073a01c46b980268dd31af430b86c10556259406c82d706de003c29583a519ae311c474412d825a0acc38940d99b6617ec06c40f3883e003c07983a5181e1722121c2431802303c596417b800216e441e405d80ba212a0aec1690065017615380fb000216e42c0884700ba2114423884d107a20fc287832f0d021f7c3ee87ad12ca30dc4a28a0f0d8217bc0ae883a80bb16e42c0805d10d2228443c86810fbe1f744b2894513761af4360861705560b5c4be888706de003c29583a51582175a02ec84d0a1e16e42c086810fbe1f943ee87e70f5a1ef44a287a71a12269c0bd883f128a1b044d3805c82f705ec43242738d02) (ReplayFast.packedGroup 6 0x35843ec4243825a090a3ecc8550f73330c4db4149952a0c9c0a4818180b221720a4c5e3144a1bdc3dc4125800216ac2da8581024a226c452887b10d622a42f18303142223145a341258002106c2db8e75000216ac20d85b516a21f642c081430fde25140a4812510da3c3c63841258ffa217456e8181024905260a4889c8ffb0c0c2f18a0716951f66440885310fa21e444187c90bc635823ebc2250efd1f3e6bc884e8a7714ec45147c990fa186444147c590b6226c45288a90bc6244c4888cd88837000436e841a8c23184425b86ae8f63129c6cf84ae8f3b0fc41d4479983ce0a8a3c9c11910351df616186d68eeb0b1436b476784ae20323b0c8450a1e211a3abc64116711d2e1fa8da08e07012c51784af077a12a22a2c1db11a90f8e1d1879c873f0f8c36940ff81fe042405340018002212a191c6db012503be1618c56800303bc00087030eae13c42d785450e960c8c1b98000864700041cf865b153e0c8a1cfc607073d1d5e3b087028ea70b0400782cf885a0b3a1cfc6db073d1d0628f83288e0703bc2d680010e8213bc27887030c0e1b6c46b88dd11ca12dc0f18409129619aa3a5c51f0c5a17d43eb85d88e8303bc2d6854500021c0c30386db04da235c46e88fd11ca12dc0f181e70812154433586770a4218ec62b80330752306a390c3bd095d1c1e31685f50da91c0e42685811e391ba64ff8c35020a39da36ac51f1cfa176464885508a7f23943078cb08a7b08d41ef41d38746074c29e88d080270e8c00942fd840e36d424b826a84db1b6c17e41d3965a0ca2092c50f0d421fd43d7853f0fde1d4c3c28303124a282421a84390bde19cc208826f04da034c09281d28d6f18ec3684653890e112a077c0ef10950dce15e8dfe81df000432984f109de03bc1b98ae10065194e000874b06e518a62f38756893f127c43443df89321ec2077c0010db603bc50f87df108a21244b28a1110990dce000837307be13bc2788033094b0b0c47a449f913621e44be888687bf00041ef841b94d2106a24dcadb006509c6212827088371b3c62b83e38c762b8a138c4eb0a6a29a462b863b006613ac084810504e212ba1efc0010db60dce0778a1f064306343ef42718a8e0ff20c6c96502862132077c00101de196c0c68ae10c5a36b43674123857e048a0c6c0ef0bee17842c08681109a051e3ef896501fb336441d40f3883e12a473b844c81df03f40c6809301e6000407e818d04e20dcc27884ef028e18b402083210b7200cc3828155054a06f420f800f07be03bc1f143df854a18b476386d0864316f4204866b043e00ca138c00105fa063607e8041000218b436d866101e60a9413885bd064213bc27886cb0e0a0dcc0de8a610066003c0c6802700ce30d20c6c663093606b40c6432181e6198407e841f0082000431683df19ae12a4530832087bf160413880010b7a05e433080fd0c5a36cc5bc849f07be1a043f287bd0fba10c42df86b9091600cc1e78b3506520c9c178800f0a1a0d4401a8451108e15742b081f90c521f3c3e4874102c20014095841b0e35127e000844785862a0a138c0010db603cc15280fd008216e413884ef09e21c140aa8373037a00cc0a2841f001e126c01380ef817e019c22380ef08fa047224dc1ad1bf90dce27884ef1b66125c751803284e303f40a280f3083e0104000862d04e2335c25483219dc639dc61a42718002315c07e8db300021b6c07982a50b7218b45bc81551bfa06b433086cd001e2b8c20f8041166a0e8c1b984af008e112a0c2c2bd150503ce07e841f00021ba46d98df9064206f427880f2828f008c01283e281fb051c2dc80010c5a061407e8a6911ae239425b8221081219aa07ec0010c5a061429a80fd028e16e42c086810fbe1f744b289bb09ca114c17e84c904e10bf631686ce830b03f40a385b90002160436d86810fbe1f744b289bb08a6061462b84c909d61394138cf19115225f444041bd8a560e9417e4185800206141628704830b000436580fd0db606141618706830b18b42e982710d9a003c6cb8d95085a0e7424f85d9004e19e4075818481fb000431681bd0db6126c36a80fd11ad126e36d849a837b000431681bd0da2126e15f8652837b18b435b84a50e42126c060870303791c863168b41135a1c0e0dc8dad18ad129615f82c10d961c1438184a50946003a252cb41001e10b411a83078cfa19dc0648ab7128d051e0008721028e239446b41478b02051c18343df858a315a183cdc3104109c629685d90bae04f455e418580aa04241618ec2828f1c842de80410002051c36d818511ca09c20a3c721000218b40a3849b018229e4000876109e213bc31686cb060e06f62ec86790519051e000862d168229e4000862d028e008c1ce84a5037a176c33b867907be28aa0a3c0010ec21b2c24b81470cf22ba23b0c0010e970af462b4721800218b437487210db629a436786d109e21d2c24b88d68e972f9c019472180021ba43168b7902aa0a943908a690d9e1b442788a648e4300042e986e9054a18b45bc81551bfa06b46d6870799ae315c0078eb516791ba600086b78c5a06cc2ec85db057a255c62b4653858217ce53480328b9329a46bb453589d61b3a1f1c3e3004d141e21587c489cb37ac447449b808218b4013839d14c23af433086d088a714d4438407d80fa003a1f1c39d1b31))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6429f8425045a33e4595841b00de27fc00e833f0676003c250813f050a28245a08463094e35141d483b9172101be11684250a42148c037441b845a17242128a9f143e01be308800f00de23a21b2c66f0cca080c1114307860e14fc2e48cf9107e1724212884d108e20f44248da9108a1484291800f08360324044881b095d0c1e1b285c9045a287c2128a9f060e106e27684e9045a00cc037800e860f17241168a1f084a106c5a0830686cb1b7c1b24307953e361c183800e953f08cc5f04a7d8d3a28be42485e3108928b6516880c82bb117c0ae824b049a19e41178231058e081c1078a2f001d288e0df8288941f12bc6a884a894132d9c09d824e93ff0e141758d3493f708b415c8d42879b3aec512436f8d6a0f346ef406f819210941b780890572015414380e900dd277615d8032922f07ac154479f810627721b7c22d179e097c57d84e909410d961b783648ea733dc58a467f89e21d4a304c6091609172642088470cfe126c2e486170f3e381427784f115591e7e33f849b122e172442786171af2147c2fa8a730bae176446089fb1b0e10b44d9471d981606fa2e4c67f093628242e488031446213a388c22d048d1bc61998b4e8b9326f43c2883f081a245c33f849b0de21604507884f0b922f6442680711446231c66d80570cee19e429085230e3a003a378ca59137a1e1441f840d122e19fc24d82650f3e283c427882309a62f641e8845514860ccc46382f9006e29cc378871113fd29ce2d5851a94cb16ac36e8b848f3f26f441f840d122e270442784d3141a288c41e88070f3e1e9c5c34a6189e20b043694115822a141251dc22d1475294e5298be886cb0d943574123824608d40648c4494bf0e940bf41238c8606e4091852b145f0e942ef49178cfe126c48b853f8dbe14fc65749178cfe126c5078a2f108e210441f8845109a213c6b4899514460aac6bc822d0746245c65d80c916820a1a48bc3a30c5e287c48b800e945f283c33f849b145e13fc27d8107021604345204a51846a2cbc6058d3f00a9290611682491a7a093a51ac249049e09740bb4a2f941e19fc24d8847108220fc422884d109e35a44ca8a230556185c6bc822d059e0b5c50f800e94571b0435e82ab0c2e0b5a50fc52b19c1286e12f8a1789022fda507c67f093628264f786dd14d236ac36e89ef140f3a0436949ff951221224fdc3a50376003a4ebc94912ca275c521449b8936212a28dc51f17d9146628d85190a1e0a5435087f50ff21e144de87a71486231c4be8aff0a0600dc61480068937126c41d47d9881a1d0c3fa87f90f0a26f43a487a71486231c20b8229044e2e9428286e302321c7c02f449b893626d43ec449b893603e24efc25b1c5d0bf617e88f493b725f443843c58cda0f1433349d385861ade36e86b69393147c2fa8e7c938b1b7c56449c18dba2b222e4c6df0b56172434949b58dbe2b2402c49938b6a1204561449b89de13c436e849a81ef103c07b48f9883e23e2067c009019d25ce08689728aff16b46c945358b0a26d2248c40f092113d631e85350a4a32144c986cf09ea00cc10385df1cfa0efc4c78d8f0afd26de2c38c8891f323e422240cf9b96033a4b9c02d179125562c18d0883a713bc0e9494b821a3ad24a0c2331d090a9e25a82a680bb008402e41238c86048a366c6cd19ad24ae0868ec49247108c6e049138a5228d2488c41d1af5238628e8d7e8d0f160c34348db8a5a2d7a46ac3f31d15232e0188d8c918b147457348b788c2329a441c2e71931144e0f58512855b0ab40898c4090db17f45ea44d589aa219e089850490cb134c58a485d91fa35dc48047418bea1d0222ccc191e3103761c1832707da116403880a101ba046c07384aa90a31b5c124863b0c723c52417c51f0bfa152c417854c9037119c6b1846c90270c9c637461387da0e1a308c47508ce2f2c23245c98dbe184c30386110d5e148447281e703c62b5c725866e81f3172407c87038dbe2b246b346198cde0fac20445c981f21b642e446118c22181c4e940b58e6a02d207cc0f90dba204a07cc12501f21864428881b0d260df41fec6cf0da629a431d83fc8c33186440d842501f2049423a846708ca0cfc19d87b10e06147c11c867c8e071c0c56383a91b5e2172409c8130c33206c07c812514be2194428837d909a211c4278f190fde2514424861906f921960928c6090bb0efc2a5485190a2147c2fa854b0a9a38645f548518a3e17d42a5854d1c3205440a68d9a905f3864414ced71922177240dc83b10361f62099c67d026615323cfc2610f3d206e36e86d3121a18e46bb4381864e0fec1c040f981f2202e36e85c98b921b4a1fec42508ea00cc082810907fa12ba07cc0f9108d1ff623c8d1a81f320ec09280f910161a6207cc83b0ffa11d42458845107e016441e884f109a05e42c280f90b29204e12e8d668ffb1ff43ec885510c6218442c84d31ad203623ecc84f10821f64426480b84ba01623fec8531102220c43a87d989a616522c6c3cb078619ba0a4c58d105d0496092800102921b6436988fd1aed05260a480008837335c21284a70cfa32d42968e17001d090e097800e83030cc44e04125800204944e281498b6e359a092c847083600042db8e75083600042db8ea9000216dc20d81810b0200042da85ab0b6e106c0928c151596052412185e30c32) (q (ReplayFast.packedGroup 6 0x10618789470082003a180c21d078a19a436589170905074e27589ff083e30d422284870136027c4bb4041846600cc0da8e830509004e009863316160b1400980410c662c2c20f8d75038b13ac018834b1c2e189a0bfc0c5141d010600984eb0769004e02085250026107c0bf8e1f0d9a074c1a68c8f058a263a0bfc0410c7a149427784f11b5a02644a7891c813318f42928099074a0d34647898f040a321432d85d88133149431f8ae9040e3212020c41f013201040bf851d0cfa18cc558417f8082026420f817f14c23b4c31987ec82ff18cc0bf84b313fe004c0e2818d909606345ba8788838b107c04c804106020a040e24301805e2b52140c6d7058605b401983ed0af9071604c86d7002627fc20f87b1095e0a040828e7700a2299c12d865282ff0264009841f094e300437480ef8c661b5a020c5970132004c20f86330646315c2d186cf0cc6196c02086e91b6603bc16280330c4e002415281c4813302642cb817e813313c42778633013200cc4a7834d0e41026619189ff0992004c2c080991b66071c6d681ef01961a04437888d115a227c459851102861fd43fc87af0f4e0c04282850309aa045c5c540cb8fbe1f9c4b287a708a6050c44785050a06135408b83ff171502666d680cb01320f24020409989de13c429f80cb001e27fc009809911f1032e27784f10a7e004c54285270c6613c420f86630d962efc00582ed0ada12b410880cb0042070a0d5c64702d615e4562857c82ff13bc278853f0a3a297c189891c8133331c61a401380260ed404c841f09de13c429f817f1b66125c0d58dad057e14f400741ab8c66149c4958dad12da06ac10e865b042201042b682f682ff13c4277853f02fe36b46ea800f046a032465d806f098f251c1d4417f883e149c55c4099883e02645138c0102fe13bc27884c71d4a18cc53887ed156d289e28e831301f6289c33e417f89463b4c60082cf02fd026604c83b4859f149c16743b58946381415e822d0c8a0ed4019409993fe107c27784f10c662b7401986cb051230d42228487045a05d404c48df915a227c2f188b2851336cc25884990356087420488df0511297e27884ef0a3a17242a78a7102a636b448c816b1405004e20f88eb153e048c11a8013001e36b452f491d89de13c448e4adf82d615f256ecadf00652b5636b8105141e12bc17687ec958b149c1a647878dba1e1a560c63312192ade65c84b11d352ab61618ccc950b0b0c6f34a75845e396a0e2c1c51d3d189e6a68627157a003a4ffc6dd13fd29a627784f10d9600cc0b4824d048e08c43f94a6185ca3b4a009c41f09de19041d18013095e14ac74b4a5180ca112a511cc010bb630042a185de93ff29a44e98ae31b561b4a4b8c543008124761a68a70863b24745cd8153004a0c7236cc16d04ba34cc581463f8c7e177a2f9c271034a17cc01784f10582031c5308e1f0db219fc11982f3050d19fe06382c109e200b4017867f085612a417985d3144517ce0d286dd13de17ca4a7c1750a4e15e229fc00d00660d343238b6089f7191c007833d0fd9128e15f8d84859f19141a38576834b09c416781a50a4e14a429284a3018e043438e44a38a7e09c42cf81a50a4a14a42938679059e128c2748c0500660ae44a744a389fe13ec00783f307d20fdc06484a30afa18d42e9816d0446310c46fc5130cd11c860ba857c8a83251c5a085408e3b00b400782350c69131e4fa8032872f29d435e41a5859e09c42cf88ef034a27d46f48032834b09c4167859f11de14fc6f984c70c560e5c72380c10e3a24240d28032898f09c416789730b3e23bc4848721001e00cc26388de8e43167c477800b0e4123be1f983f70aed1c8627f8e2314e11c76086871d001e0e945e28b4112e11c76085810d14a118d638e828c834b18fc0dc85df11be0692263c205041215e21cbc1b30bf61762167c2710a7e0b3c33b85290a4a301406488ef0c6a12bc2e98031072e131a31ac0c90e4223ba167c2710b3e18d455b82ce85e72d04179894780462cfa31ac2710b3e37cc1678635141215dc25783471d2d0b3e16782710b3e0aec48444c7898e06fc0768946923706bc14547218e422a121bac37503312426538898f123615e2167c53f059e09c42cf8c05121218d44ff8577068e32aa484c53f04e2167c556823313ea2424019862b018e302c14382a9004603b41794aad8a7e0b3c138859f155a003c2158ac515820bb40bf84af0c6e03042bc84c703fe0f2c1e18668958b129c25480c714e20bb40074aad859e2ab4596800f018237cc4a84ac18a7e174c138859f0af615dc31b8d2f037e031c5a08288957b0fc41f68912956f05cc4ff4aad8a6e321c01949098af205c409b890900652a8e12e8b4294e315ec697857694130fc41f6857693ff15e41fa857a93f700cc4f4c25d13f5276e1198495050a0a340f18a70934b245c14248df846a26920a4c9e910d2052444d481b844607640f182848f9322044ed88a88e07172446f854a8b93153c0f4854a8a6f0ff406382cf0caa003a1fec02d005e297a138c5c9003a13ac36e827107fa1a4a20dc2bd0da50df63e4887a860f11d4586415d843e05a40ce40f98a6e22a200ec01d01f20df400e870281f3172400e80f902ba00746b3415d89da13a42db825d02ba1a6207dc5231a5101be07d828a803b172418384750b6a) (ReplayFast.packedGroup 6 0x1dd402489ff0026014407980410c5a36cc25a8b2d006610141d18300828b14944f14041883e012446880f300ba18b4020803281e70174223804880bb01246d680f31b66125c02e40f3809203cc69c411d8cbe07f42ec40f389e2004c0248155061605fc08e832301e60a940b8841f028a06f4313414593fe004c02484f102aa0c2c0bf81450c5a107c59680270e0a2d94700800f089219e402281a882ff248c1538187001d05c60a2865f043a1c14013800f054e04740de4155809205546d9849700ba36b20aacdad02aa34e402441559b5a1b2c19180f3054a13c40098049028a18b40b8817f165a009c38281ad1c0207b428f8e6d02a906f605f88cc82ff0124079841f089a3b6403383a50c4d05c620f865f043a1c140de8027001e019c22640f389e213bc144804880db002c0bf404b9b7e1a0a024c01300960c2c18c8049064627fc20f80f302e218cc1b5863b0c721ec4019806d02fe2d6c00787cb02ca093a0b8c0f30026012c18c89ff06460124028841f0efa1b5c5ad85e281e7012c024841f02e20dac07984a682e30124702404b82e201244ff801300a2107c02584b51b660dd44d1814f0b92154c29081e1001e05fc31c84050cd105fe0bf803286eb0dd4024832313fe191c36b863310960c86190856c8c8f0dd40b889ff0646004c02882c50bc700cc190884b173e131c2b6c8470a9f288442244c782da36e21dac10506570cac2574375809203cc02541718092037e31d877c80db191c425404b8ada01264ff801300a201b427784f1006601240258db3043a004c18c863b0586294c0ba857d04220d9c0ef866880a31684000404b89de13c403680330026012471f804b00a227fc49181a8809327fc009806d009216b427784f1006618ec26480df096a36cc4d1821d0aa619a40a883fb109605c45cf40df802616b431d800b0012107c06f8c3500ce3b644d183a90aa600942038e0302a50c6e0ba89e0809313bc278806d006601246d9821d0012002c31d801313fe107c2f18a5304620b0c0d485a11c1a05d449c8edf04c608442258b1706e906a6161831a809301b427784f1006630d40228049155a294a06fc00b0646032465d8235057e131c143406d9b5a004c06f830b0c76003c1da8db3043a06a4161806c876b037c009830b001e13ac1da87f302df0b0c0b7822f049d0ed606f80130616003c058847d1e6618ec2778323057e06d40b789da81bf037c6d6417197261f9a06fc4ef0026107c06f85ad1b5e36442a786090b9211f46d98c351322328c25683a9001a054c2778db3083e30d44c884ad075200340b881c30c760b0c73641719322265a06fc41f0026037c24b817113fe00042758db306460ed44258171043a18ec32382c3090605a473687f3162e06a40ef853d0332003c334867906e20bda241c25b002a05720b8cc0502e10ed624180de863714f4746417187fe27840b8800e81bf18ec2778323002627fc20f844506360ed461a847d0042328c06f84ad0752003417a82ed132e070c5df884b0c760b0c73686479b7e0c84410463f802a3032313cbe3001d178e23e8a508b0b00bc1d18d4c8adb01ac00945498b6637ba29ec2c31c6512c62cd851d0b910cae1f682ed141d01ae20f832b00d5120e15e8c9488a70ecc28143ff867a0bda1dac023062a0c6e20f8445193630d20c2c3b50a99004e4ff80131095010666b84a709520e7405d8b2d1dc5004e020862d002627fc00081850636147c2fa874113ee15342ec83b58cd2324410f879686370c6c0c283b5028e3c721dac013108d0c6e020831b04da21320c2c04106360612035c41f00d612a218dc9ff10960104009832302c613c427782888603176c0ec86688513048c019404193fe010442540f381e636ca0cbc6391c0903ce15e80f281970fec5224041819612cc020801302c7213478c87f513061a044238589107901060658db3057a0104079c22d1c0a302c31d86391c71032e0208013083e129c2548cb50196058c236804b020600cc70787011c0a03cc5ef8c0082c727fc0b18197083e01042538c01158e0f941dd82e706d60c8c009800109521f2c5ef867d0e02150c05f8669004e08845ba81d39b861a120cbc16300821ba44ff8323083e004c000816306020104253838b095203cc61a84451322027c4228acb1c4e1b5c0ad86170f8a28842c18974829f148c0a7854c82c7107c02084a9018e383c70241478b061624434413385c6009c35a81e70a99032e20f8041094e00c4563802d18da03ca020c4ef008212c42048db3096a0c8c4ff801309d613c400080cb006621bc44688ad1166229c31d821d02660cc428b83c50cd2217c14a86cb0bc2268c0ef86a3113e08443fa8585157d032e00989ff000213bc02084b1081236cc0e384b5064613ac2648dad03de18ec10e8133078a19a436589a303be0844065868102d236fa099c4ef0c760afc144404193fe212c00989ff0002010419184eb083e074c1808e3f06260c6c27884ef006613bc20481330bc2268c2a480bf001e21340a3868504a22dd40b1821f032d04ce31d8669043a009c05f8daf0266003a180c41f186a111476c848700d201946d7870283a701041918013109a211442485e3028e2884340858f10d501060e980b11c7e32ec060801313fe000419184f109de08b41b980330d8e01042048301004d))) (q (q (ReplayFast.packedGroup 6 0x35021bbc5c109190dd600083750bb2175c6ca80251b1d0dd600085ff0c02363c6ca85de86e3137459841fb8d7a07ec36042e985d2152a177c9c305de15ea1b5c5e90d390cde2298434864713244944321855626c218dc60711ad0c062db8698854f0f1415381e481ef03dc35e42fd802e0e2217bcdcf08910bce1c7861b0b89000e4b28949081e1a8434e843503aa036c1db86f3003e1c943b487c705e6017c001803b0a650bce4a4840f086a0edc3b183030be2017c01d80390efe170424842cf800600e4248896f07b60e52153c409004a088a152c02109890a263c985048503205c35689a084db36ec01942438232341211ac4d3132a24bc5f84231979a0004092c231024a21d2118c125160d087e52e8814843b00c41114211981634fc143420b9bbe361c14341ed8466246a0f4c471083a2bbc4904045883a112c718804500162484780846883bf163c34041db88960e2433b841d0846195c6568c12838b0b6c19b401b86ee006a0e1c5a70db106f650483a8835b042c0cb4049809222c20c4c18910fd06ae33c867b05ed06a62878a36832f13e400084fe831310dc092c40f081a2212084c4cb0fbe1f743f3894913761e9c5218c7b0a060be440940fd8002215a07cc5450e31004e1b6857c80030004405801281bb1f2c716833d1b4d0316176834c8027004c425405b818e283a009c05b084a000406280dd01f21d2c5858109002624fc4028ebe81bf182c334401380021d2c21280fd024a00bc06f8013067e0fb41a283e71a9a129c25787b10f96174c4f880bf134619a42a9822303260624125410981f2000402d80c50e962c2c06e842503860c8407ec02f084a071207cc0c50002065a077c51d0b2e15da06ec0c5000223f2062c0df000200cc06282c51505031600080df00b6109401980fd02122c2c36980ef024a192c045893f08ce03740d4833b06d2283c3e58553018a090c12740dd80b6000406f84250066022c49f832702122c2c07780dd0c2e03f456581ab0676283c3e580c50492003c1288c730d0a36fc3ef894312ca03e20d5cacb108e051c4a141a999a626a42a540ef8002016c06f803301de04262128109020a0cac49f40fd80b6109406f800100263a0406e8033018e19fc0068a0e81bb0004480405b8002004c06e805b01fa126c31e86cf037a06b207ec05b01ba00040d581ad0c820e8c62d86cf0d9a1d040de81c30cee10b46fb87570bc2197c32e8b3506a2211c0d486850fbe25944268cd901f906a61288b751a62329207ec859035203f20e1c3a30c82004c2c288d1095e174c05f8b2d1b2d06f61d18525122a0f8c5748bd30af106b600080df01ba2b8c54141ab81ba0004136405b81ba037c000805b057a316c29b803280b7037406f8001057a08b462d85bb00b600cc472839d018e12aa0c6c1b30bb5037606e884a82ff18cc70240dd908206b40d58001037a05fc206818d03861a040008125108e16245cf802f0d0a094420680011462203441d883d002a0a5420286a10fea1e144de88c71486015c17c80dc83871a144238d7704a228c4406884910a2145c1128458831b06340d58dc2837b06ac0d681bd0c66070c0aa8f1912ce2e7a0e1c0df0c66000436b82c50066050c3fa89830d0a09445cf82cf0f961b5c162899914ce19dc14087b0837b160434087df12ca165c0a141ad831a21320d5c013031a037c0008e05045a18e401980c705e6031c16082868353259c510419991fa2b8a0c6c00110b9061e0ed81be82c722ec0b681551c5624620aac16d1405037e00080de824714746c04099923e054401340498a221e2a020c5190fb100066d6804100021adc00982710a4a190c27884ef09d6082c1038909191e177c2d28d52800313ac420801309d602640b184c90082048c24d800102fe211c41d81870d0216242c5883d1462012428c8154830f010409181631b8505fe009883e82c7058c020417184a238bc5ba409989d6010432184f109de149418d8175013215e20b1c6430db60bf2020c4ef002618ec02082710d6e1b742cf820b040225742be83c506da27b20aaca3100921f644128483101d012641b8483103d010600984a5009213ac0aa849b0082000431d8dc3173e1a14128848314d22b620aac84b09d6210402084eb009200042788155173e1a141288373090629a20aac013099220fc020835503de1f7c3ee87e7129226ec3d38bf115fe290c281850508a60f4c20080f10c0903ce0a380c990d601762c7889a808313ac02480130082126c0b18049000218ec27786db078a080447a4041909613ac2778841019213ac31d804100ba2e7a020c4ef01e605c40098041009220fc00087df0fba26ec0aa4171819236ba0aac4eb099210344eb837e81e7212c009804100921324275863b14a601745cf87df0fba25944dd8aaf093e342c3e48dd680bb08b40b48dd280830afc0208dd4809318ec024859701e501465258816809313bc0aa805113ea13ec00580c9009205d416182311b4901264fa863b043e05ac02e817103320dc41618e6d009219a20b8c63b162e055c10881e90d96199a064c00b00260afc064823511ea1504037415589d613c4277853f1be605540b882c311ea06320b8c2bf045a05d455c85271b4905562d181aa81e714746af405d8b522b7a024c1df0385010647284991205004e024862d00ba) (ReplayFast.packedGroup 6 0x2c5200bc525190a18f455d810d0922065a009c01d0dbe005c5d8806d002616d42cf8193107e11c420e8697024a011200ec06d0039005e0368017003b007441f4017907601b441f80130b3e211c0c980130b6e167c00b814910821b7c5c08581136a03740ac83cf11fa132450687910f2a1dbc3de8733101a2114198899b10460044129811905f6025c04a8037183903761988049058a185c316890115960c8a036c1490282253421880170026167c2db81930dbe01b406e884080db01b4009859f03261b7c2868acb04d617dc31683570bad037656d8581108e05f430b86cf099203720bec581198213240cc8c568293004c2da883c8283004c2da883d0326211403688430dbe05045d8884f101a133c27f88ec8283004c2cf806d03262264422884111ce211a06ec845141a1e443de876f0f1a1eb419883030a1e266c1b1892502fa208a00bc06d002e0374238840b0dbe064c009859f0b6a2e04022801d0d2e04960f4823913fa19f45768cb881bb01b4049c841082a210a036c0130b3e1b7c0498270803b1b7c29989fc802f210c207883e80271b7c0098caf138a005c35c8d66802f271436f8013003a1a4c0a0848108ea0524657860f0bee17840c9884f00022b6c111806d01ba056402482c50c2e193448084c9108a2b2c00b812510b5005e5658017108d05060a486df0d261a540a0825f090a2534427414182921b7c34a82510d26271400e80130d660a3c65785f70bc2064c0e08479107a21144118593107e0c0c34581410f69070636f869504be1b7c0a484850d25052636f86930d2a004c359828f195e024c238847f0292070411bc2af107505264e286df003a1a4c23d84710126183c2fb8193046e224c10a8887114621a420a8adb044601b415386170c662b2c0a48d56846f024c11b823f105a20e4413882b0996105456d822300da0a9c30b863302922a9c418423f8126213c421884116f620f456d84150b26088c03682a70c2e18cc5538846846f1434565851111622b6c3198aa911de0a9a0e0c6b911321b04128880902831bfc516883a80ab01540074013803a183c36f80130c9e050436882011592088a0a0c6df1592007430780131312088c10081fd193e359a075c7cd1089004e36f869504ba004a024c6d1021a1b3a009c6df032600740098049129a01b407589930282056601981970c7624320a0c60f15e21ae42fb8acb1312038c47285130bc2265c16289010da2132430b864d108e2114092c83b002f005c11888411092208c42185870f7e24a43d583270dca2d1a075c6df009225343498695003a183c5788b8880db2cdc47e4049802600740c986df0d26183c57888e50a2617845c2804908ea226442784fb1acd01260a4884f108a08dc41e40138dbe1a4c34a801d1312038c3078af111ca064c2fb85130bc22e1425f801308ea25344278c1506f220f2009c0490ce6089400e85f70c1e2394289898901c61b7c34a84bf170a064c0ac869301d6039c578860d090a037444c84f7109e004c11f833d06da19b44f68e150aea15bc0e08141021d004e24282ab0476004c30b864d0d8a200c40389bd0f4e087c0368454809300742fb860f0a26262407186df0d2a12fc5c2869301d6039c57888e5032618341f584850092037656d863315522794019810d0da10126242812502b2226427b8c15009208fc19e836d06d219b44f68e150ade15d40e0810f01ba05060a08085810a003a11fcc210ba62d5c2be87ed0cee2e9c11f80548ba7193470a8da7021e32f411f857a80930aac11d80130c2e1934024806d864e369c65e857a809301b4024889080db01b46ae4013802619b21f5c60f15e223940c985e1129a0faa25fc22d050e0aec1458c430476385409f857887d711d441e8845109e0de64118593046f210c41f880d099e0c0c58f8a5c80db24c4523401d80da1b7c35786b101da1a543498379004e078c337861908f60db42e98001003a15ec11b867d146637ca036c6df0d5e1ac407686770d260de401381e30cde199c1f5861908f632fc1b685d3000200745dd8e150c6e30145e3806c86f31b7c076802509760f0c1b284bf0545064e36f85ab0c0e0de434a86af0d6203b40f18027078e0f0c56b819306c90de630385ab0dbe19bc34986af0d6216340768619004e0de40f38ad68bff16b430445f183f62a322f1cd3b1a722b3401945df90822dec26982e98002213a03dc07b1b5e0ba400745d38d5e2e3c35845cb8a3a2a3a2e4c2230cd117161b38e4887ef0fdc0cb45858b4e1ff22a4c3f3021600ca2a2c25b1c49150600685291385018604a8097006e018229fc33b1179109e33b85d907e217721dfc677084e10942ec85df077e0e9a214c429084e003a29bc2b9189514ce6ef86df097632ba28cc8cf14cd13fe08c878289f7049440688430232141411687a30f421d8c4a28c3289f30aac5a144bf8be6271425f44f1896a09c2033c067001d10ae2158950829706ec0a542b58c4a0ad435f44ef8e561a72275c4230842003c33b83190a91129629283bf1b1e1292263c46d08ce0d0c24444ab821a2b3a252c5cb0aed126e227844d083a121a05dc0bb095912660b685a3085912461f786fd1bea24521a0c34116ad10b62928afc87c714945ae42819142085414043db85860b142638032878b1d443f7437f802a2ea40418a550202)) (q (ReplayFast.packedGroup 6 0x792372c6e5062615d2372c41d0aea2f7c24846df8f96093a369c41d17f5172601886390b910a9601282a487ff149c1ff42ef817a10740b982ee843b0d9430c821d0811059e0b380bc8a83185c0aa416782ce1502366c02101be078448f46c7864e03ba362c9d91c2a357c01946538b5a1d7a06cc0d9109d0ff608c825713021a22195ce970ca502ee11680bb006507ae20f88e906562a52011c6c50046107c1fe83a50a562f146d981b31d8207ac3ae46c58046003406386b7805a08b405dc2bb0c69016e37c8a7c8047031c0118aa11b0e0aec60540238046361c20f810d02160f7c05d8bc48047107c6c3802f00b604341ef8bc50752008c063828d06c604dc20f80c71c7e1114226810b021a347c04f824c8cab22cc50c889e8177031c1438c0b073a195405d8026838303ec0e083628caf14842918656872b223477c84cb0002225205ac0b50e11007e00f83948d672c6c43d466d8cda22222bdc841108633bc41e453594b614d21a1c85f10aa070c429408186861474040859b0c8a15ec7098a708d5f14a404446ad8da21b3c73e8b6c8d472b6c5b6436d84b60db234cc5230a42191a100c5a113da08044b646979be602fc02a41bb8ec625ba05cc1bb0366030c05c839b004d0e563bb83948d2b11bc18c84eb0fb51a2e33b8429025e1532177c67705dd19fe00780268c1b1f2c185860c8ceb0c2c22246278b3619d4313864b137d19be3f086848ad7149461143d587aa1412176c2ed0c960b942b5466d8a1e221a333c51f11b1116e198845a8c231494308466388fe05f232fc30b1a0e112a32bce970515194e6f98e99016212b2327c4d110cd145628a82270e3502ee6f980ed01d202ec1d280548c8f0194225460f83ce03a401342799be63a5c25682790c1d0c5e2d885f50a3e153418b854a87e332440188882862f1e5c18b830d07e10e0652182f90a060e045f845fd8a3e21b42fe88290a96220c18b830d006232441f841db845a076c1c48991080a084419189dc8c071084224844500d2180c5fc40958232094c04a464388e20112320cab9045a1ffc05e81bb07e2109c32043f18bb217741f883a68c83251c31ec4a10509189e31388e08c6f00c401681970945189e23d8d89063202f409789ea814b097c0524585883a11c45688585089518961168a1f083e2ae45f18e951d2e0c8c2568c170066252c4ab46118c561762307c60f00de12a425683ef0065183e06388f08c1b19ec222460b89c61c4c61d8a908c13264410841d78996075c63146058a4a2d22300c053145101260248ad90065174e292822d1572321c05e8cb303762af425080331c8a2c022d3c52701110d8631c8a06803711fc12f8b8106c21a6450b86dd159616dc41e847f04be1a642c087cf108e359c42787b9003621022c9c29d19050ace1598b248b0b0f1c65c41f98ac207e42ae457588e2097c0224267820e2902078c4cb0fbe1f743f3896513761e9c35081d50ec6105422b8ab50a0a1dfc24780f1007e1c241338e368adf105446141598b4605622a2c679183d14de0ba8c11177d01760a3805c8a67167c36e8a850c662b044b68665058a0fa401944e789ce33aa28ccc770d0913fe27f8103001113fe77f8103001513ee4d386231891091e699824689c7138c15986c089eb0c9c63d401789ea005a11cc5250471130e23f8d06897f04bc0a94491811207a223cc11908e9116e58a8803137a296422d89cd0ac911d62658a7718f9111e2da869486d73c6443040fd89ae133407e8862859f0c243bd84008053103c247848d059e02cc014839484d331d41b5870904d230ec35f4423986e255438a43eb8992118c64986bc81eb136407a43e381b610e2001c9490006313a1bfc25b08ee0dfa1e7c085016e01521dfc0bd0cf90ed63e58da486f3134c69042f38f963712101c51705e5051631e8144823b080c08e436d845e1e7a1b1c0c30e390d5e31583e2869b10a43084323845a14da183c63d14ad033671687ca817b1084066400f817a003a05bc0b7001d030e061800e81130224007406380c6003a032c065001d014e029800e809b013400740cd8846003a023c047001d013e027800e806b00d4007400b80160332004c00901990c0619f847708d50bee018802d032e111a163c015117d098644b84cb111d08fe66d86bc84732fa431340bf817e003a10ccb751e2e29fa0e1c40d13961a120e0cd87136506de20680d0834b103408dc9d50d0903fe33c824b02763152052c47f0d31006e20e808304be08b445e80a50036271a06bc0ff053e238c06b40ff8d6612f410c40a58492029c05280ff00d2046a0ccc41f1b6611142248e3f062a130a0c9c47b17ed05f612e830082af055c0be847b003211c42d3819882d738542be415788fe098461f414384e2050c13087d10286098413885a7000206940db816b02ae2664163819282d7169c018816b1b1615f42938585069906de0a182710002069431b8e1502af09842d3800102da037403f85450a322bac1da414384e2050c21285a704ba0c1c53a80191742055c4fc419984ba05b45d089f90a82055e0f081568287004c1748001034a21340a187ef1082251426980d8832719e4581417d84ba30fa0acc16d0af905261a487ec828303a43cc41258a422ae206ec67b0cee070a04bcd7700db13cc47d4037885206dc1df401d899e) (ReplayFast.packedGroup 6 0x144e4018807137a1e9c631821e89c308ec4278843099e137e423804f125e15ea11dc23b096208bc2cc82ef0a3a2ae211dc4df0d361a743fc87a70962167c052823b0bbe2e1a11dc4b10b3e0294116841d08e203142cf84b112c20aec15c823b02d600ca26fc4b10bc2174c5174361857a1c541b0437186e23192261c00f051512c600984b0897f138427844b1909a001c41f449f801a10841df82eb088a130c22642c195e20b021bfc37f05ed1216328893489032db4702444f8bea147c2ec8a970bae2e0c71e41618a5a343a094c1610252001450941cf82f2162c13181cf1439111e1168ab911d614a4293836301122cec12743d5822e0f521a5c0d70d4e0d2a21dc6b5069726b40d98af084eb18b436d82750da105ae1a5816a878f301c70281b916d9033e25e80ce875f315c2a6400981c200221cfc1070e090b0605e86750581034e2d980d2871b0194131437f8c0601921bbc22d0c7a0cbe34c828c817306e40d980b900660e64465867e863b143c27d8422848f1a6414241ad857a06b2117c51d045e091c066867c85fb2644307828a80d7132444c8db300d508be2cd851d06320bf41178b9a85fb147433e824785fa13ac18c84b10b3627ac25f8af90f2e19ec28e899f0bc2091c303862713c20c74227851300b218f442f821910c10c7623e826285fb13ac18c84b10b3627ac25f88e10a3a267c21d83191346193403482fc848f166c28e8247063212c42cd89eb02da12fa160c0bd088a112418a8067004d09e66c3827884ff1624535413d8fbe1d8c4b2869d06ee03c2026cd270dae176413f841d0bb2175c36a813d196a0c4c026846c840311f410042bf8d1a23f213ac2c1057e00cc31c85f711fa0fbc2ed82750d6106b631c83f7035a041c116897319c6093a18bc73707610c263198597172d09c6554863312da05641f98d7680fb01f423641538a4619e43cb81530cae0a9211fc38d091907961bf836d085103d63f387a70fba251407a41a98b0633440e681a8828711bc3ac412384e2344c00d40d5822e29ba062c6090892031422540d382a21d7a062c3c7098a038c479406d94120312024c75112dd00e6570806d16da281a003c03904be001c3c380d48073001c06a8039125a035400386c90073001c06a80390d3a178429940398862177c3fc87a70a060fec00380d50dba167c56189c103ca1212003c0d50dba0354024831d0862050c24283550bbe0004421832f04ba048c2988317047e103c3fa87ef0f0a26f43a88437086a211c424848d091e00e41d782dd0612145c06980070eca1d2439a8227101a210426f80b282470354024831d0bbe0004421869b06c220ec3a1812305010cbe024831d0862050c2238484863b050c240883d0286120402485df01aa10c418e832f14ca2c7424f432f81aa0d8478b431d81aa000442188ed0f0a1fd411fc3611e31050e06a83610092035436e8f170bbe27440a1404981aa1b7402480d4828710cc53740f7881e1fd43f787f90f0a1d443d38437091e29745d2803900bd03564278143108603dc06a84cf0b2a20ec0278801100e1e9c390404f845a1b0435e82ab0c2e35e416b85f514e6147c4d985d91182014c0dc804f1481035607b884f0286210c2678761108a211c0918c7518721a94385823f0b0216d441e80d5065e13c211fc84f099e0c7411f862309e1048e3fa87f90f0a1e9c4768a5d107a286c40640f7909e050c42184cf0b3e048c11f86c109c60aac0918555109e050c42184cf0b2a20ec116840f108a03dc52e87a30f42259450883dc81ef133c207880d0fa62bec124884100e203dc5ec423f909e133c11f431d909e133c35e823f900e03543d3839f170d048e2cf884f0286210c2678595107608b4207851d0db2048c30b823e824714742cf884f086203bc091832702e6241c17285c5063a1b345ed81530fd6178438e4143909e10c413885f31076016478f854102850ec601c80d301650356427880112ca29f42df86a10d3a07543b188030f0a103c267848d091e0ec406a8ca911da20f2390c5050232000a38ec78f10810c5e0008316812b167c04a40e581ca047a38dc013109903de3c689bd1292200c521843705fe03da38cc0c3050d18961828a4289e3138c0fd88c887af23b4440414384e212640a143ab845a1894011841f143e13c46d98dc717c62cb40d983aa85db0f5c58940dd8a3a1b644cc88bb01ba0bb43e5439f8902339a153c2bd05ad02563198ac10de60a9a008c0110129012602486390c762db41cf40498dba01b402447158dba25b2382c02d058218d2173c52105ce152a1b9c67906e51a6607084fe8757176c74b83a3064600ca1b9c5211d2e0eaa0f6c0011085033e25d8af10966377c06781ec84030c6454b86770d31078633b8448833b16e420383888337096c5a9824a815301a407380a88203066c0f0819c814f2da40d681970202029a0f2c5a10c6608040f243618dba09941b98360869b0384191426788f608b43ff841d0ad60bcc5f1833f069a022427e802d0576099a381c41d08e21ce43ed84c48e031e5c45a46fd823229ba1b0c83b13de0d843674373857a274c1b9810b04cd1be62fa85af0bae0f9433241ab8356361a379c031005a065a0d1c1a303c91ba63b58716870b1f2c0448c5486a70c641c2838907ce0d4c6098d90854f1b7448682a707d2)))) (q (q (q (ReplayFast.packedGroup 6 0x22cc40f800104c2292a046c581064e15641c186c305f235b4401407b8002181c36d820111ae23742bf80ed0cf2148c260807b19be2bb2020c2bd10760b14421884d1e323c5c3fa8969137a260c2c08685173e0944046883d03ca00541ed88410bbe211c631807100822fcc23e883e811b077c2c4884502c6211a03bcdc300e61d9c3424073800e212a00cc41d157208b400980551d2e030c01982b9049e05d427e8c2f08cd004e116813b0942093a008cb091085001e2588011000e1b742cf8297175a270404a4007803220ec02c8013109a001c41f80110b3e055c06e8ac88023004c258801100ee198c4278019109a3c5c41d817d053211c42ef8847101a20f442080d9055e04640c083311002201c23a867308320de44b287550f4e01cc0f98b9904de2e7405a4077802200646b3401189620a5c36e801108e201da008c6dd09620a5c56185b7002201de5c08847108220f4406800108f2210a008c013109a001c41f8013109a006478b8d670dba1a844af87f504be15d439781e900e20042022c131030d008e6c38a631691006e22287e307960ef42eb4019845a12c4022841f00321ffc11c83aa80330114258822d0026006c12f80a50c1200646058db300ed00660228013109a08b4258841f0cfa0234011801b04be029430485850bbe0064640824f02763a5c29382eb02ee112c0ff820d0d1e1a4453640a580360114009884d0046023412f822d0962107c33e8001109e0aac15c80ff1322161405240ff80262134000884f03d602962ef80a48047023400d8045045a12c420f867d0a3a1b9401185210a463a5c31a86f306e5008e022800100262134258822d083e19f428e8019011a006c37285210a463a5c427802305560ae411e8979006601543f78c170886019c4d186a115ae0a3c0a9408d80362cac12f8045002608b4258841f0cfa11ec0cc80210cbe0234291851d17ea16c474b860906a60ae40f5408d811a16d407f408d808a004c4268001003612c412f847b033200840468d1f045a107c33e81e114fa1fdc3e1844b05f204fc09d8e55024228bc0e380190a1a213c0118265051a0f7c12782851902119414781e312220c9c24a80330c2e07bc1cb84d909ae23243a281a70b8e229444e88330b0e26e207fc04500262134000801b096211ec20f8a7d0fde2514595884f0556128411e8b6908ce177c360408d8036097c258847b008a107c0cc80210cbe2cac116867d004614bc74b85a518160ae411e803300aa305c2218d2c803712c40c98019045a0114258841f0cfa006c238896112e21ce422587db011a0bc42b38cd307e60e145e78d1e811b12c402280231da22a5415c8c94803712c4022822d083e19f400c801b0a46147429080ff1a2a3b7c046843d06550236022822d0962107c33e80190026113425a89a315ae0c940a9401b808a004c42685df045a12c420f867d0002213c00d85290a4e3a5c04682ab014b261c53e408d845a3cc431a401b8032011411684b1083e19f401180ff014a0aac388813b0a5e006c04640a5808a004c4268001109e25e43f78a7c80330114009884d0002213c2588023045a0a6412e89fb02460aac2db80a512c200642ef810114ce25e43f787a103b636cc10f82211092067c5088151031a21a20edc12309620a6412e80450b6e2584116802313f6029400c8101083e19f451d813b182e030424f8e96831b226c22d889c820309146408101164d048e4f4825d008a08b4258841f0cfa008c551817b049218d474b82f11da2048c640408581da0aa2022c3610089013e09b832f02710116022871a808f107411687ff153e0222022c04f109e08ec42184b1008a006c267884f145e1bdc40087a30d7a14ec144884f14221fbc3fc89450f4e2c544824045809e08ec34d84b1045a1ffc1df86410a5a011c4a38045062a30041e0849109ee0d440428285050e06e477f8a34810b0aec15c818c808b011c258869b077e19042968677045a1ffc11d81db010a191c22280c5008a0f0c1de82bb057213dc1a8818c810b1a6c0ed8047128e12c41df86410a5a19dc11687ff009e08ec238847f09ee0d4400c8085089a2644304832305160aec01985d50ba2100a042c4b108fe11c4012822d0ffe0f0c1de843f010a015410e825d0d221a3c1b2421d845a31541248ac90b6e33d414186590bb502166408085064606366e38ca0808f12c434d83bf0c8214b433b822d0ffe213c11d884304ce177c0c681db0fc6011c23f8019043a113426280e301da015414380710556144c360421d896208b43ff80671dbe009c62a81b3044216dc17e819e808f12c43f1822d0ffe0974348868f0c3208740f182a503660a2c023844c83b712c40c9847b0b6a097c59581db0d250636258869b077e190433b822d0ffe013c18f8ec903260a6423d80a51656031415d82b91b8e00cc20283870cd2363c0c6822284cf12c411687ff04761a6c13384910e050efe02784b1045a1ffc34d85e10bf22cb434e87ef128a0efc13383c90e050efe258822d0ffe213c2ef8a2b0d820efc00782ab0b9e0a32201c40307f1013e34d823b0962013c2d583190f5211ec59583531722101c381404f909e210c26785ab047612c4027825d12c2137a027c4b10b56029411d84e10c8607a4038804f10061cbc008c823101a004441e404f909e210c267823b009d) (ReplayFast.packedGroup 6 0x29e417d84c90cb602e406e869d0fea26f44c1868504a209240388b7701890376026884c818b221c51089ce81730af4116854907e6093c124803302ee094412d8b2f012a0a3c53f408580e61784026862d0c6e021474180330dae041c085822d132e0924147825114fe2132042c62d010a031204ec88f10e231ec3a687e703be2282042c62d0cb629e203ec9d90065014e70283c7069a2db2026c5f711ba1b6c13585f704ea18b400080ed0546078c0ee82bf1b4614ac4f98db48093163c67240378522140a016c5ed01e1006e2dc863e8017006c15e801b001618b42fa81610a3e175c05c802d0a3615442d78134805b006c31685f50a3e175c000888307de381200dc51f0c5a17d42eb800b0002006c2d6854d07e2146a00dc51f0c5a17d42eb800b170606142c0862d0a3e17d42eb801b170601cc1c5800b1c7a1b6c016800110861a043ef89650ec6123420a84e4805b000442182610d021f7c4b2874316f9006e039851f0c5a17d42eb838b0016000435686db009a014c5c1804900fa00c40168207023a220c01b86d70cd213242c0808508e6006a042c00110861a043ef89650ec60dac246840f0e86220203ec62d0bea002c28f85d7009200045b686d700fa220c383407d8c5a1b5c2fa800b0a3e175c024805307da256c70c8706809323dc0b081b9006610a45b68048809b18b403e86d7057a18b403e86d7139217d428f85d7001632442a685510b8616b40268e1880fb17d4316851f0d5a1b6c03985d7001600042648b6d09e606e408e888300fa16b428d407d970619a42c086810fbe259454381f680a716b4000805307720f9417383a680a711dc33481fd03b2088c00a838707120cfc441404f800e0004421888d082a0e54246404987420fb403e400b8bea199a004c043057a08b40008009005a0124127816f040a05d4142828d0c0203840054049801200c402182bd00020ddc10282091a46381412884c90092020c027805b0169013e00380430012000401882bd06ee01241048e050106132445988df04862072024c009000200c415e8377041205f2004c0071096001c1168001057a0024024804f1a460374143825102a604fc33e8053081604c40d7807100860844042826300fe020c04e8941085e0bdc6e8804b0c721f7470289bb0992115a06ec22d00020af40048049009e348c1288153027e19f4029813100e2010c42181031282374431c8e0509922db421780730096373c3ee89bb16ed014e02980dd132d014e15e817b04b622dc702861704a208b4000804f02a604fc0d0813100860a3c029808b024a02545178a7e824b001c45988ad1502227a06ec2bd02f6096c45b8e05045a00040278153027e04c408180538c722502024c63502ae091a004c009045a0af40218249049e0594029818f199e01244b98b6d035a04bc0cb40538c2a014a024c007045a0af4124824f02da09440218e05009228bc34e87f513061a144254049914203744544009845a0af412780010092049409b8009051a041c702864b0835049602180490c2a08b415e805396522692024c22d057a093c024867d027605dc2b485270ae20d8c702803307d2206c3344049800e08b415e824904a2093c0ad8043000201240bb8acb026e04e4004828d051e041c702861700a622b444f88a7106a19542c387bb0fe9014e565804b1b7e1f7c3f289650f7a157c53e88a8809308b415e8001160218d40298125037e0a140708048824b0af4580822d00020084024c00b073e05fa021c043045a0af412780490272301c1028b29037e009401081d9045a0af41278125199e026433b8521038200cc31c8e05025f0fa43344049845a0af4021824f009204dc102827d0c6903164778e04809308b415e828d01c2010c127884d0002268c0628163009204945b6800d160204bc0048c570aa600bc345846d08ce0da41a74049909a010c06280e1134602ac147822d057a09241278001006200b40b7820d03fe05d400584291c0a132438081870b0216b41a780070002210c131895b0d4225a43f7804910fd061e33485530782061c204836708d1061e1e08b650811058e11682bd049e058c092820d02fb1bcc7024163845a0af4146824f0002148c0978009020e0eba092c1770c6603bc70283f312e600ca062c00701c2268c055828f045a0af4124824f000214f40b68ccf04b605940c5855305520be40928163017a034c24380c482c7000442186b904621a843fa87ef0f0a1d4421a8877091d04965b6842908ce381423683690c7226a2021c2bd045a0004021832f0509010e02182bd045a00040ab82091c0a1bcc04484610249055e31a81bf004213fa021c2bd045a00040a981b50085054e72280088087054c7028043011634da021c84d02a638141168001057a013c6918251024201c402186850fbe2594350828f132e18e408180328087001c0008843115a22341ca841516ee1e344de87630dee123c24685eb0b821dfc57b80431401054e003822d00020af40278d2304a201c42648b6d1096048e00088430d0a1f744dd8b7710810406000884312de2202004c28500120a3207fcd870e31037600386171166092412782510395030e2ec80b90bad02d6525881e80af37cc67488c705f2015c05a842b1b0e015205acdf30992125c22a83270a0e06ac02a40a583720ae47364095800e)) (q (ReplayFast.packedGroup 6 0x28e29085230111027608c82570a12084c16c40958112093a003c007039d021e003873a810b001c1c64077800e0e52033c0070935014e00384c6809f001c1a1404d800e2f92025c00704c5010600388ac807b001c3704037800e21ba016c007090d00a6003888c804b001c40e401f800e229a00bc007113d003e00385bc8017001c2df86b90002210c316800b009a003c00b8025009608c401480371166227c453888d072a21fc00f88e700ce010417c802d148500de35c82310002210c01b88a1111e22a44408087012a28842dc8015021100de01b887b10ee21d4359807710f100de01b82150996133402488890b0628844b48a990fbe1f9c14e829b060a000c3d38291155500de52580030f461f7c28285030d0a0b4435087f50fde03dc3c287510e3e38ec246877108a60b745db401f800e1ae41188001108622cc44f88a7111a0e5443f804100ce239c43785b9005a38ec17f80370f4a1e8c4de89650ec6136c352801f009d00de003850314ba0fec40e8003002a1e3427a8382805b1e044a4878513761e8c3fa84db0a061a941484029800e1ae41188001108616fc01688b3113e229c446839500a621fc41a80410a1e019c473858702be1c2438687d90e6a1dc4391883b02c200d401487811292249c4dd87a3126600da014c00710fe0e540c48e3b00be0bfc52e8bef005100b600088431b7e1a043ef87e50fba1f9c3d689490ec61bec3de89bb0f4e00b4450888f04c222a44408101106e193c63d84db0c4a2e9401e8255066626da016cdbf005a1a02025c017004a003c026800b0c5a012c29585d70716014c0008843010a22844478261115210547058a20810b21144238001108600b45104053800e14ac2eb83a10716003400088431166227c453888d009e014c28784150f361d3c0618e830e921fe41128c308097001c0128017001e0134005862d010a012c0b082fb057a05dc1da402d8fbe259434e884510821d8401640858002210c005804d002e00944238431013a0214039409d800e212c0058017108e153c3ee89bb0002210c0268017004a211c007862d013a16e400a847d015202942eb852d00ca028a052c5b9014a0eec0ce40a98cee304c2eb8315014b0e9c1f28612814711f400a80010892112c18a84c50152039c12880a300e2177c091409d908231f441e408793560272042c0b5010a221c33688150b06288412b8119149625a43f287e703061344266829d05361ef439887a70e1a1c2428587230e260a44030835903f1021620a84cb1496205c2878077944201043ef80f10ded019e14e80d4808317b437b84ef0f460eb2012c04100e60094026800b109a3c6c3ef8a31108a077c40681e510790106012862d1c0a02945b64025801e01343168001004a00c40208067037226b42ec85db0a56251c1d340678016013400b804b800e212c426883b1b7e2dd45a64041858600963168b6d0dae00946bb8007002e003c005862d067e0fb41f385bd0bb619a40ec85c8804b18b45b68e05004a2db431686d7002e01340058d7700960104236404b801e18b433b8429084e175c0d883e50b910106155808300ce2ee46e1804a804b001c3168b6d0d9e005c007804d001619842de802502c20104041807680cf001c41a881d04a6019a020c6d71aee0c0403b4025800e16f45b686d70852151c255803307f20e840444017801e18b400b8c870902001c007862d002e058429280c3060e0e2c0268997051e0094459804f078a1a82012c62d001e0c1c0428525004a16041c5804d0002210c020888f04c21a0420a8e0a810b003c00b8c870c5a05841838525009a00041a085a116ae051419e8e831b1e251c07f4041801e18b400b81610a4a030c18380250b022a6c4cb402580da15da00bc00f060e0e2c31685250bb20134000801717a6081409b80251b1e2eec2c080411bba014e00388b310be013c1e2874280832db42148c590dad005e003804d1c9e10b2007c0010bf6003c02080170cb612942168bd31229010600785e1009a002c000804100a6021404380b584c202d2043c0850d3a1fd414089831462021a042c0071166217c40e8395052a1bf2029c0070002210c005804d0bc2003c020808f00a622cc44f885f114e22341ca869d052a143c20a86f714de1fd43f787490a2a1e34089822916422ddc03a83330dde1cb2029c84d0d3a1fd44c1856c8083003c59685e1009a002c020808500e6000442185e30106211c05b867b044a1f2c05c805308ee051c34087df1292259434e88a107ae21c2029c83b010600044218ba9117a2db4365833b13be05c40a3821900a6143c45040b988e601a45b740b78cfa10a41b6821910990216003800f0bc2013405b88b310c2207c0428a30816f002c2f0869d0fea260c2b68072810f288440c40858fbe259466c884c808301042f14067800e22cc42f875b1039014e6168b4d081e2202020c0070c5a0134596800f0cee19e4296852b010a1734000865d00a613cc36b83f9067e02242a1846700ce0154071844d091201040394067800e019c0318488810b021c05b805500c601da029c04d109a001c01985cf0a5614b42f0800b0c5a1a743fa89830586022473683d904a2012c425400f965a18b40298b2d010a19e4296852b0b9e003c5274085810a01cc2f0804d001618b400088430b7e08b470282bd054e) (ReplayFast.packedGroup 6 0x434264884117ba1bc4469412f82562d1c29c82030b8e0b6c0fa81c911921d143738229034d03b60398847008621142c180b70d061f9c3d3864f03d902de0008072815b01cc0008043108a02dc0568073108e1a1c3ee89bb01da0496420810d8db61a8c42e40ed908e31f40f640b78086211400480730d721b6c6ec8039107e08c402440ad909201cc4238583109a02b478b8a9d1431010e423804300e600040f681250db6181c545831b15da03b43428027021a2b4c3ee81e7016e26ec329883d081231f433588410c762db442e412580e600040e94043908e002c021853100e61b6c6ec8001007220fc42085df0d0a070c19a8331034a1f9c19987a70142140a091c8410bbe048a03cc0790065048e20a87df027a17a437b411d8b4605b40b540a78c5e029a089c6db04e1044624584fc821b122c260410b891613da084c4ad1085041e2548842820b314c42141019d2e210a05fc0bf108503fe25c88428183030442140c7818e210a07cc49d108503de259884281e312dc42140e789da210a071c3a310850376274884281ab0e9442140cf873a210a066cdf31085031621288428173107c42140b78db60afa053c51f0df10296210865e813316bc04c40a187660b3a049c40f047d02363e583ce80ff11440a1407b8db60c22036c41d02cd018e2938e1c802b096c00a405d89762dfa02bc233019d01161aa805c80370b942e2401581060db421480628023129c421400196ea094412b880d002221042ef8057008a000441e8015003616a40ae826c8003004442080570001004612b880d16ea0944041836d0852079441e8063108e162403d815b02d2004430b806d1b62023411687cb0f7a20ec2b1832700fe3824157884e80232dd403d8169107a0044049884f16da1b5a049cb7504ae203441e825101060db42148063108e01ec008808d0f7a36c4116883b02d2056c2c482af143a01fc4248cb516b102363f28a7a80232dd40ad825104ae2034041836d0852018c42385890556090403f832714f61f943ee87bd128a15842868761002214044278849057a0dd2008c959002101fe5ba816904a2020c1b6842900c6211c2368b6d11d229ec4278c77108501ee1288b7504ae2034041836d0852018c423883d014a093411687cb00da01ec23684ab099229ec3ee894501b20b0c714407b85561f2c1168679107a09445ba8257101a020c1b6842900c6211c2c48327068a32d46bb884f079a21246a38b5880db0aac1288b7504ae2034041836d0852018c4238617121e11b41fa8a7b1aee1f744a9884e80c705b4533824d0cf21f2c1a48e1d121e11b2000cb7504a211442ef804500c6211c00087dd03be211470a8154800311445ba8251128a26ec000845508ae0c9c038824d14ce08b42a280d90c8a35da000cb7504a2024c000884f01b213e4360406388a229ec52487dd00e225144dd824d141a0aac049899505d1015e22885df16ea056c0b6884700ae20f42c483310d021f943ee87bd06f5015e5ba816d00ad011612b880d00fe0944713824d008a211c15d80d91006260c06a805784ae006c406404588a2095c406807f16ea09440b68a671c4e093433c867b045a033442782ab020a043406c883d1006260c0ef884511761674193806d06e200be2578842803709445ba80b9108e015c03d884f002a16e40f285df10820234022854f0fbe1f743f38949128a26ec3d38865109217dc1c0883f00c6006c1c4802f0c5e0c2c5f9816116a5018e1fd8c8c808b02dc031883f1092103458a87531512200c038803f137a260c5f880450d0102360f288410bbe00542dc883b01b20abc4018807137a260c3d38a21108a02dc41f823515fe0c9c0388387058e0fec088407b8b7200540f280a710b9015e5ba80150b72094423b847d108220fc02b884f0002210c03d81090a9d015e23b884108fa20fc20685df011e2dd4128805710922c543a98a891006201c038803f137a260c3d38bf10d02153c19980451076089c373872909aa01d2022c607066608942dc848304ca08ac090808d0a9617fc2a6830d1bbe026402284c2811b005429083d903360aac15d898f080a023202bc477108211f441f840d0bbe2dd42dc848304a2031403188450a9e160c58887df0fba210c4a489bb15fe01c4050852d0a563a5c02b8278814308b42fb832900660aec12440638bee00542dc851f10da146c2ff814d061a377c04c8b530d6a018c07380a0818b17dc35c8477108211f441f840d0bbe16e441d80d9055e200c11a89bd13062bfc340854f00e215642ab851f10da35742ff85fd029a03e4112809900c61a5a05cc0ad0016213c4268b7503ca030a056c0b91086213412b880d108e2dd405687cf00123c6c3ef8a7b107a07940628840815b02e44218849109a095c406884716ea02b4427801d099e201c1cb87a705a21412056c84900123c6c3c687df015a079406aca7b107902b678c87ef0ea220ec42185171082024c2ef8c7b08b21efc2478333044e17a42f580ac818b1f3c0048f1b1e2e1e344b4855918f502e6424884d04ae20344238b750002213c3e780b901870b2442040b981060db421481e5107a162434087e50fba1ef44a28b19144902de100831908fa13ac3ed89a2816b0fd46978649041e093a054c46d07ce279c1a740a58106096c12540958cf214a40ba85270129))) (q (q (ReplayFast.packedGroup 6 0x4423989911802019a016c073005a000434280318fba25142ef80d8805b00c4016884f15e203dc01a80370052105411688eb0b76007c1558180806b03dc578829f000224f467d89590c2e0aac1a5402d909e00c402b84bb097a03dc04f80370052005c0268077082a02041168ab90a4e32e401a8079089600b40478b5300aa02ac247879b0ec626f43a487a310020cb426a80f880f3025c012807902320c8204fc03101ee2bc414f80010d0a24f43ef8cfb12b21d8c35d82ab045a0a1c055848f082a210203cc9911a0e082a018c0310bee1ad46ef82a100e6026c08580010d0a1f744dd807910e6224463e87b3115501e600086850fba251404d895919f60aac30b82d701ca361c04f8449089a00b460083c114460d5c0dc827d06a201541fc8078813f0b5c032809e81cb14ac1cd85d6813f00b407289911a0e1fec222810f18020f04511835703720d44650409b819e0424022c157018e371a018c073109e000434287dd128a01140858cfb12b2185c1558031089211340168c0101361ad46ef830f078205fc1168ab90a520d8c5a9824f02ea15cc650409b8a862ae2018c0450062000434287dd128a256467d86bb012e0622018c0010d0a1f744a2804512b20aac67d8617005a2644222822d050e0a8468f87fb0c6a00c4752853702fd01160c2898902da377c0228449089a00b460080b117f20f04008827704f6031c08088d50de60fdc489809b1036003c334409b84b605ea022c187008a300400884c9012e03cc000812c808b061c00086850fca1ef43ee84450136027c04b8979055609340ad8045031303cc096c7cf154901160968e671cca1aec0228cfc830f00b44c880b10889061606080b1089a1114034802c82ff212441e8841108e105426e8cf282fb1ad41508ddf132211043fd832306de0e6401982bb021d05de05c8c03002103a6074844905ee02f426e8a2a81d326440bb80e9053e347c160417784e6052c01082c082e32644058416f817203a407080b1089902b605c80ad089102c608480b1020d05b64c486b4815b02e405980ad088905ae2678c5e82d3371c6da4167899e2a920b1c02715e2112407486b482bf0c2c1ff415d81c600420abc0c102a6236c080415381aa14ac2eb40cb8d7a032c281414d819e00420a2c0c1021102be20a8c9d03f6139c1f080af0dd1050e08081068037165c28e8c7f01de206c00d86688283165c28e8e1518fe03bc6af89e31d4a0d1c57a413d83f6182a09dc51d0b2e1b1209bc2f90b9502163e580851e5d04d60a0844c81db256c7808baa81bf00bc08383bd037902ee2d78107005e03fc07882e707521e7401383e50442037a037c0c5045a2ae407d80ed00de02ec0758805005e0cfc65a412f9bb61ac40788dde8257148c57241278a420c4c2a54125883a2e52089c22f0225048e0808054822714742cb82ef157104360628a4c81f319cc01480770be2115a076c10101f2148433e400591921dcc288890b1426001416f8a250aca161c37640eb81ce037401940b794ba0092059c0111db60422056c0b1158e3cb40834097957214a429380648103010400f80870a6a219203ec47d130901ee07b80b90a6211cc02e86d3088a3004187801100ca037402f89a912b5017e2948b48808718d4379810680772ae42238529012a149c06e8101017500e6116841d117a020c45c8ab880170e44246400980e600043c4803b007200240f6800b01d61dfc20a8b6b108100ee01c8043107a01cc000855503da08bc41f840f14161a143ef87dd0fce25244dd87a7086a017c2818081108231ec4bd841707a600ea02fc043107a00e404085de8087010c2f081ed001601cc004800100721a143ef89650d3a213430386db108a03ac4b6858f0ade025c4204043801601cc00080390c66010c26485df1552213434287df12ca3c6c53e88f70946165c28e807c808701cc000866f007218cc0f6800b109201cc00085030a0a0fec08c8043109a1a1409187df12ca000c78d8a7d107e165c28e8d270292361a021c0390c6607b4005800900e6000455486db00f625b433280eb1c3616042b78b6d108100ee0398a0b1082177c0e181d7174a0ce402f87270ed900263398073000200e40f6800b1092010c3ef87dd0fce1d8c3d380ad107e282c01d864f00122aa42648a4b091a123c5d2850300be0e441fd871f00f61cd437188450a2a02ca004c0730002010c3ef800b109a002478d40ad807201cc00080430fbe25940058849044a07b4056884d14fa048c28e8d26815b00e4039800100861fa437f87dd137602b40f686db1bb225b44fe883b021a044c155828f0452210441182d3192e0ab46318217151902b63398073000207b4266800b10920e3c70580438d0a01ca01cc00b00e6211c02188450b0602dc01c884d145e331201cc1ed00721054092403981da01cc4238043108a160c05b86830fce1e9c3ee89bb0fbe1eb436d80ad10921d843ea80390c2e186c30e88c90e261c5c3bc812b168e14e4093812f14f220ea097c1ed04521bac08682db18f62102095c5e50bce0f54385403980e6211c02188450b0602dc34187df109207b43ea80ed0fce1e9c3f287bd0f821eb436d80ad0ec21edc4ce812b025e17942f38135107600e442085df174a353c19a8290826b1f943de87df0ec601cc4238043108a160c0f6822910ba) (ReplayFast.packedGroup 6 0x1f744a28b730032031400286c10d7a0aac30b801501d605d404a806307d61b7a00cc0050fba155400c888b128a1af40fd82b3036e281200cc7dd128a2dcc4dd85110d821af40fd82b30556185c30f870f0e5a00040188019044a08b46de885480631444047884117b236f401f807480331f744dd803100322052018cbd917e201c4193824902b2012a00bc0010d09003e005883e800b133c0028844800f03144a18e71064e04a4003846c800b003c00084d709b22b2c3e788490d0a1f744a28a930fca1ef43ef87c10f5a1afc158802b0dea1cfc3a38777108e1edc09480050c523022007c8450bbe0314264800f00021a143ee89451526005600b883a801f177c062800b000220fc42486850fd21bfc3f387a70fbe25243d686bb0c2e136426b84c90c4230ec00b800f002a359a007c51100a6003c045858102921abc362400f8ef228540188709001e1cf420082d506060f8a018c5e7039a14e2016c0f1029900a64b7831709e100966ed812f01fe0b8a003c083000d00860668142801701cc004800a803f08b4722824e802704a450e400b8002213c009883b004a004c0058607004203dc05c86b5051e007c18c81350ca5007e05c884f10760abc4238001107a162434483fd0fba20344a280d90992177c083801108e61b4c73b8103196a11aa009c00b0c0e213c01080010026133c00f883d152e147c3e78cf0803f213c26788470b121a243ee894513761af463e87cf1b9e345a009c00b0c0e0084423884f000203dc05c801f0d6a1f3c424828f005a20f454b8201002619e4219802905560e4a016c517109e162434487e50fba1ef44a2827f0aba1af442083270992201455c402180160004427802110760abc28c85970c0e049c24988c50a3a08bc07b80b90d6a04cc0f3816f01c2058c308862b020e23545e9857c8043044c005c0090015003e39e850a8017213c0078355004201cc005802d006e003c018800b006a200c4c180010d06003c07b800b08de02b44228583007315ac423403581d6132407b8bfd061611bc22480ad0d820aac179860d006a2f8c2318e33010900de007803101ee11bc224810717522642018c0010d0a002c018403591d61f2c06a815e8017213c0078355001600865598073017202f4090840b0002373c34287df0fba1d8c4a289bb01a207ec35e84e716462ddc464871700761b9c3b5803f0672156c3bf400b8016213a009c01f08de03dc01b8038801701cc000893d0026133c007800b00ba377c23789590d7a0aac30b8021069600dc074402180ba377c237822d15720a1409f82c1004200d4297853f014900d62d389368017004c000800f06aa042c34287dd128a256467d800b006a00dc07485f70d6a377c1508315080e047c0be844c80171a143ee89bb128a1f7c3b1800a80770b7c246400b8d7621044248865082a002c0574013801e03dc00f8037002611bc01ccbfd02e21122009c00f0002004c34287dd128a08b451e8028806f11f403e84491bbe01a40b64029803e03dc0148ddf05420c5403e844d1322347c021402981ee05b40608286803f03dc2fb86b50136377a009c0f70992041c060816d053e377c18a806a801f004c007884f083a102c01c8037005220ec15780590302007c2d1806c807302e405e80011b9e1a143ee8945137633ec4ac8b230c2e3c3c193833112263bea007c84f00e6004c05e8ab30172000434287dd128a25641558dcf137631ac0388b23064e33ec30b87e70f4e015c33d8eed049e244c657813902ca1aa4007881b0195004e427801300e5009649e8bb28027004c012802d8002133c34287dd128a0362012c073000200b400986850fd21bfc3f387a70fba251407b804d004a1324073803b16e600e4407403b81ee1b4c0928c01016500e65f180f70232371c2fb81530d6a1f2c044828f11d60b5404e82ab199e003a012c00101d6132407b80ad08be117434287dd128a317c36086bd0556185c29b40138026213a00bcab90a5200ea009c073002617dc01684510002005c2398025007216040a380c90c560524302403981ae1a0c55287dd0c2e25140b086c106fe0aac355834a804b11cc12c40178002004c2fb802d0d0a1f743f389450f4e015436086bd0556185c21d8ddf01ca361c023824f0492012c0c8818f0195004e00b802d004a11cc55c8bab117a020c1f982f10222004c2508362804b005c01c84cf005a009408c89af157208b42678041003a007c2938529007602244b981110d820aac0324039800224f4016805108e6015436082ab15722eac45e80391c85014602a801700c2017c02840619496204202fc0010d0a1f9c39887dd128a1fa437f87a70fbe1eb42188b9d1092203409e811502321c7c38480610a12340402f4065849204740254055899e005a01dcab9088e149c15c82bb0112258a00bc017109d006608c898c802f00b407b804d01ce03ac01d84c90032005c02a88070f4e02dc07b86d300d205b403d8dde80bf0d7c1ae8b4680ab1af43608055010d00ee07b81b902d217dc0678de0803300b407b804d01ba00ec224844d08be30040a2898917f2006201dc02d01ee00ec092806902da377c187806500be03b201dc0f7009a132400086850fba251436082ab01d603744c880b10212111422f822d157200ec719801305ea021202ac2ab012a2ae2026c177020e)) (q (ReplayFast.packedGroup 6 0x3374159858b000a002c01b803d0a2e31c458a83d105561324003400b802e031419180250015004e039884f001e004c13281790d0a1f7c3f287dd0fce25243e087bd128a26ec3d3883f004600b468e801519ba0acc464802b0dea1dcc39f876d000a11440138037007a145c58a8129003a15942c481c505c210d2013c6850fbe1f744a289bb0fce1e9c66e800504ca005401a801b002e029c01340059a3a25240148041000a00ec5f8897d0d7a0cdc2ad8030804f1a143ee894504ca0054005c22d0646002c019803905760a1a011c6850fce1e9c3ee89450fbe25944a4801b0a621fc407a86a1012207544238c7519ba09a43898ca90e3e0edc67f8435087204640f840138d0a1f7c4b28044801f01cc427801300b2006c01380230d0a1f744a2800f108e23fc424400f806a003c05e8ab31455008e0098059004e006c342841d006a1f744a2800f00461f744a284cf1ab1008e116841d157203ec29080a3010a048a007c44f0c2e1af435f84c9099e0aac00b800f0045009e00f8f1710b620942c58c828027006c01a8013109e21045998617089e35e2009c0350036009c41e884f108e29ec2c487df0fca1f744b287c10f7a251468e8cdd056600ac37a873f0eee01144238d1d02f208b402188491af2145c00940459e320062013c5af063211bc03f86951346034c3af8027033a06542c640438b5e17d44d9812b0179006e00d8072800b00147564041800a39a201fc0051ce900f60028ea0807700146954039800a2d0201bc005115d00d6002803c805f0014440402d800a22a2014c005111d00860028836803f0014430401b908a002400d8847109e00142c186830fba25143f287bd0fbe25943d6850f109a007c1598020804b03ac071802e803b001445484fb0e2e24ec37a8777115e3a84009c01d002500862c9831c803f17bc34f81d10a71006e0048005108a213400d85911046126402d401b800a213434187df12ca006c24c8a7c8037213c42285551ace007c00d8005198a213200dc005003602e442687b3145d007e00286830fba251415987e70f4e1f7c4b2884d099e059c4ac8a11190607ec50282cb1315006e039883f0002211400d800500122134427883d0d0a1fc42c7830300921f7c3f287dd0fce03d451785ef0bda320c3388413082225243de89450f4e28e421c809101b6108c64588470932208a00dc001000a00244268845109e1fc434280f5145e17bc3ef87e50fba1f9c4b287bd128a1e9c3508091053a0b24211803910810066002884c802f030459680448023134c0e18685064e1f7451f857680170314075800a801f0354017400b82ba041c0638032800b0024039884f0016003c00280010d0a1f744a285bf176620fc267840f0fba03d44a2801507b9003e002800b001e00646b380110036006428f85f70b5e04ac417886d0a9603342ff882902a20c3404c80e301fe02fc35a80170c1e02340cb401b818a26ca008c0190a3e17dc3e5815301aa18c42ee8829184e1214436400f80e6213c0028019046e001400c800f003600042a787dd0fd2251437f883b056e0ad4008897f108a06a4389871f0d0a1f7c4a4858317821c24681818303e1006e002800b0002211c00c85f70c56006c0a987cb11d603140668ef5009e0c9c489401b8932016200cc5f7008a006407880cf013632cc0664019864608b46ef814b050e0a2c06682bb036600cc01380e301fe051200bc02d020e03fc0134011822e0a4c16a400580e6213c00c8011000a181c005883f002e103c3ef87dd1292251421a813702d50066427826500220014298801f00320084452801b002b133c4ac84bf09c61cdc00a87a30fbe14141668684802b103c4a480148043133c207802110062004403878513061d8c3d38435006a1a02010c4cf0d7a07ec30f84e3005223243428a0b0e6e1f7c1d881ba803f004400584cf00320df435e801b9006260c00b40198022133c11680050c0e002c2cb851d0b96000434287dd128a256435e82ab0c2e357c00d40119092004428b800f000a211c33886070b960be4000811a8023213c00780050032007c00086850fbe1f943ee87bd128a008462f84c9002201644128baf10b603f426c86bf0b160aac1e88cdd000f1f0446487170ee624ec5eb87d7000d004606280050c0e16bc01286790f96152c18882e7013203fc0084025818a001430380bb0b5e007c0108bdf0cfa14840518805015202fc08280b50cd20884569802701e21ad2010c0c517be08b455c852101460404012802101d60ae471a4025804a1aac037401f818a043409d87cb01ce022c4b54019800a007c00086850fba25142ef8018803f181c005849300021a143ee8945003e177c35e8b73009e185c363401f8b9614742cb8ab9019a05cc0a78131146615e40a08af3003d00160398005109d00d6246850305ba0e3c1ad80a0800b001400b4029881e1af436084e316e6187c16684f10a0a1cdc3d287a30f0a00563b18437076225ba002c015000a1f744a286bd0fbe1d8c4a4800b09c62dcc01a8879113a103c30f8029086d00d63ee8945002a138c002800b006a21f42078b1107b900d63ee894503f61af43ef87630c16187c3bc800f01261f9c3d387df129223b410d4015802a15b400280151dc100c6159877f05da00fc28481191519006658a8846802b211400b8005001e) (ReplayFast.packedGroup 3 0xe600040048073000e00144278019099e1a143ef8a4b000620fa002c84f0036001411788c5000e00d42cb851d099e1a143ee89450d7a185c0aa8d5f034603ba003c84f000a0044007801b0b2e1474006802f000e0164005801e801b001400886850fbe006c78d80c3001703142cb851d001604ec073800c8023006c002800f017214745ff400f800a006434287df1e36006c34287df12ca165c28e8999045a22ec70a8af30d42031c626400d818e1adc00680de800f0044014400580e6213c0078013107e016434287df0fca1f743f387bd128a26ec3d38023007e00b40108d1d002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2267137 : (runProg 6 (evenMask 217) (s2267137,get4 s2267137 0) p2267137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  intro h26 h32 h44 h46 h48 h56 h58 h59 h61 h64 h90 h91 h120 h122 h123 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have good : Claims4 f s2267137 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1144 71),(R (R Z2034 u8 8) u56 56),Z2786⟩,⟨⟨Z507,Z4121,Z507,Z507⟩,Z1466,Z2269,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z721 71),Z1705,(R u48 Z2444 48),Z3341⟩,⟨Z970,Z1846,Z2647,Z3707⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4031,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u120 Z1202 120),(R u121 Z2098 121),Z2821⟩,⟨⟨Z574,Z4151,Z574,Z574⟩,Z1517,Z2315,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z792,(R Z1743 u66 66),(R u121 Z2522 121),Z3413⟩,⟨Z1004,Z1890,(R u120 Z2679 120),Z3758⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z4053 u26 26) u90 90),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u91 Z1359 91),Z2158,Z2846⟩,⟨Z616,Z1576,(R Z2377 u112 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z840,Z1778,Z2571,Z3506⟩,⟨(R Z1054 u69 69),(R u70 Z1944 70),Z2706,Z3803⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z4088,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,Z1421,Z2209,(R u120 Z2902 120)⟩,⟨(R u70 Z667 70),(R u1 Z1655 1),Z2396,(R (R Z3313 u96 96) u112 112)⟩,⟨(R (R Z919 u3 3) u27 27),(R Z1820 u44 44),(R Z2618 u59 59),Z3619⟩,⟨(R u70 Z1095 70),(R u7 Z1977 7),Z2753,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1152 71),(R (R Z2059 u72 72) u112 112),(R u120 Z2791 120)⟩,⟨⟨(R u91 Z516 91),Z4126,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1478 u125 125),(R Z2275 u112 112),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨(R u71 Z729 71),(R Z1716 u2 2),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3372⟩,⟨Z978,Z1851,Z2655,Z3713⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4037,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1235 57),(R u121 Z2106 121),(R Z2830 u56 56)⟩,⟨⟨Z579,Z4156,Z579,Z579⟩,(R (R Z1533 u90 90) u96 96),(R Z2325 u125 125),Z3199⟩,⟨(R u1 Z804 1),Z1748,(R u121 Z2529 121),Z3424⟩,⟨Z1031,(R Z1901 u69 69),Z2683,Z3763⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4058 u26 26) u90 90),(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R u91 Z1371 91) u123 123),(R Z2166 u122 122),Z2858⟩,⟨Z625,(R u32 Z1588 32),Z2382,Z3246⟩,⟨(R (R Z866 u2 2) u26 26),Z1786,Z2586,Z3531⟩,⟨(R u6 Z1063 6),(R u70 Z1950 70),(R Z2726 u61 61),Z3821⟩⟩,⟨⟨⟨Z460,Z4106,Z460,Z460⟩,Z1440,(R Z2220 u123 123),(R u120 Z2908 120)⟩,⟨(R u70 Z676 70),(R u65 Z1675 65),Z2419,Z3320⟩,⟨(R u91 Z929 91),Z1827,Z2624,Z3641⟩,⟨(R u70 Z1102 70),(R u71 Z1993 71),Z2761,Z3864⟩⟩⟩,⟨⟨⟨⟨Z161,Z4020,Z161,Z161⟩,Z1158,(R u57 Z2072 57),Z2796⟩,⟨⟨Z528,Z4131,Z528,Z528⟩,(R u32 Z1483 32),(R (R Z2301 u46 46) u61 61),Z3098⟩,⟨Z739,Z1725,(R u57 Z2493 57),Z3380⟩,⟨Z986,Z1869,Z2662,Z3721⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4042,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 (R u91 Z1258 91) 121),Z2117,(R u120 Z2836 120)⟩,⟨⟨Z599,Z4161,Z599,Z599⟩,(R u32 Z1543 32),Z2360,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u65 Z824 65),Z1754,Z2541,Z3437⟩,⟨Z1037,(R u6 Z1915 6),Z2687,Z3780⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4078,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1375,Z2170,(R u120 Z2890 120)⟩,⟨Z633,(R u32 Z1599 32),(R u48 Z2386 48),(R (R Z3259 u123 123) u125 125)⟩,⟨Z884,(R Z1796 u67 67),(R Z2592 u122 122),Z3560⟩,⟨(R u6 Z1074 6),(R u7 Z1962 7),Z2739,Z3830⟩⟩,⟨⟨⟨Z474,Z4111,Z474,Z474⟩,(R Z1452 u61 61),Z2252,(R u57 Z2926 57)⟩,⟨(R u7 Z691 7),(R u65 Z1682 65),Z2424,Z3325⟩,⟨Z937,Z1832,Z2633,Z3661⟩,⟨(R u7 Z1118 7),(R u71 Z2000 71),(R Z2776 u56 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4026,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u32 Z1174 32),(R u57 Z2080 57),Z2817⟩,⟨⟨Z556,Z4139,Z556,Z556⟩,Z1491,Z2306,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u48 (R u32 Z758 32) 48),Z1733,(R u57 Z2502 57),Z3386⟩,⟨Z1000,Z1881,Z2675,Z3735⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4047,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u91 Z1351 91),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u120 Z2840 120)⟩,⟨Z609,(R u91 Z1571 91),Z2365,Z3211⟩,⟨(R u65 Z832 65),(R Z1769 u3 3),(R Z2563 u58 58),Z3446⟩,⟨Z1045,(R u70 Z1935 70),(R u120 Z2692 120),Z3786⟩⟩,⟨⟨⟨Z425,Z4083,Z425,Z425⟩,Z1395,(R (R Z2194 u44 44) u59 59),(R u120 Z2894 120)⟩,⟨(R u6 Z647 6),(R (R u32 Z1613 32) u64 64),(R u48 Z2392 48),Z3291⟩,⟨(R (R Z897 u66 66) u90 90),Z1806,Z2600,Z3614⟩,⟨(R u70 Z1086 70),(R u7 Z1971 7),(R Z2748 u125 125),Z3840⟩⟩,⟨⟨⟨Z501,Z4116,Z501,Z501⟩,Z1459,Z2259,(R u121 Z2943 121)⟩,⟨(R u7 Z701 7),Z1693,(R Z2430 u112 112),Z3333⟩,⟨Z951,Z1836,(R Z2642 u123 123),Z3689⟩,⟨(R u7 Z1129 7),Z2005,(R u120 Z2782 120),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1146 71),(R u120 Z2040 120),Z2787⟩,⟨⟨(R u91 Z510 91),Z4122,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1468,(R Z2270 u112 112),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R u71 Z723 71),Z1707,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3351⟩,⟨Z973,Z1848,Z2649,Z3708⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4032 u26 26) u90 90),(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1210 u72 72) u96 96),(R u121 Z2100 121),Z2823⟩,⟨⟨Z575,Z4152,Z575,Z575⟩,(R (R Z1528 u90 90) u96 96),Z2317,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨(R u1 Z795 1),(R Z1744 u66 66),(R u121 Z2523 121),Z3415⟩,⟨Z1013,Z1892,(R u120 Z2680 120),Z3759⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R Z4054 u26 26) u90 90),(R u1 Z385 1),(R u1 Z385 1)⟩,(R u91 Z1360 91),Z2161,Z2847⟩,⟨Z618,(R u91 Z1578 91),(R Z2378 u112 112),(R (R Z3236 u59 59) u64 64)⟩,⟨Z845,Z1780,Z2573,Z3512⟩,⟨(R Z1055 u69 69),(R u70 Z1946 70),Z2712,Z3806⟩⟩,⟨⟨⟨Z448,Z4089,Z448,Z448⟩,(R (R Z1427 u90 90) u96 96),Z2214,(R u120 Z2903 120)⟩,⟨(R u70 Z668 70),(R u1 Z1659 1),Z2398,Z3317⟩,⟨Z925,(R Z1823 u44 44),(R Z2619 u59 59),Z3620⟩,⟨(R u70 Z1097 70),(R u7 Z1978 7),Z2758,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4015,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1153 71),Z2064,(R u120 Z2792 120)⟩,⟨⟨(R u91 Z519 91),Z4127,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1479 u125 125),Z2276,Z3095⟩,⟨(R u71 Z730 71),Z1721,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3373⟩,⟨Z979,Z1852,Z2656,Z3716⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4038,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R Z1237 u26 26) u27 27),(R u121 Z2107 121),(R u120 Z2833 120)⟩,⟨⟨Z580,Z4157,Z580,Z580⟩,Z1534,(R Z2326 u125 125),Z3200⟩,⟨(R u1 Z806 1),Z1749,(R u121 Z2531 121),Z3425⟩,⟨Z1032,Z1905,(R u120 Z2684 120),Z3775⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4060 u26 26) u90 90),(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u91 Z1372 91) u123 123),(R Z2167 u122 122),(R u120 Z2887 120)⟩,⟨(R Z627 u69 69),(R u32 Z1590 32),(R u48 Z2383 48),Z3247⟩,⟨Z872,Z1789,(R Z2588 u122 122),Z3545⟩,⟨(R u6 Z1067 6),(R u70 Z1951 70),Z2729,Z3823⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z4107,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,Z1445,(R Z2221 u123 123),(R u120 Z2909 120)⟩,⟨(R u70 Z677 70),(R u65 Z1676 65),Z2420,Z3321⟩,⟨Z931,Z1828,Z2626,Z3645⟩,⟨(R u70 Z1103 70),(R u71 Z1994 71),Z2762,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4021,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1163,(R u57 Z2074 57),Z2797⟩,⟨⟨Z538,Z4133,Z538,Z538⟩,(R u32 Z1484 32),(R Z2302 u61 61),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u48 (R u32 Z749 32) 48),Z1727,(R u57 Z2496 57),Z3382⟩,⟨Z988,(R Z1874 u5 5),Z2663,Z3722⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4043,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u121 Z1260 121),Z2126,(R u120 Z2837 120)⟩,⟨⟨(R Z601 u5 5),Z4165,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1544 32),Z2361,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u65 Z826 65),Z1760,Z2547,Z3439⟩,⟨Z1039,(R u6 Z1918 6),Z2689,Z3782⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4079,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u32 Z1392 32),Z2181,(R u120 Z2891 120)⟩,⟨(R u6 Z638 6),(R (R u32 Z1609 32) u64 64),(R u48 Z2388 48),(R (R Z3260 u123 123) u125 125)⟩,⟨(R (R Z892 u66 66) u90 90),(R Z1798 u67 67),(R Z2593 u122 122),Z3589⟩,⟨(R u6 Z1076 6),(R u7 Z1965 7),Z2742,Z3833⟩⟩,⟨⟨⟨Z481,Z4112,Z481,Z481⟩,(R Z1454 u61 61),Z2253,(R u57 Z2928 57)⟩,⟨(R u7 Z694 7),(R u65 Z1684 65),Z2425,Z3327⟩,⟨(R u91 Z939 91),Z1833,Z2636,Z3663⟩,⟨(R u7 Z1120 7),(R u71 Z2002 71),(R Z2777 u56 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4027,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R (R Z1186 u8 8) u56 56),Z2086,Z2818⟩,⟨⟨Z557,Z4147,Z557,Z557⟩,(R u32 Z1496 32),Z2307,Z3158⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1736,(R u57 Z2503 57),Z3388⟩,⟨Z1001,Z1884,Z2676,Z3737⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z4049 u26 26) u90 90),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u91 Z1353 91),Z2147,(R u120 Z2841 120)⟩,⟨Z610,(R u91 Z1572 91),Z2372,Z3231⟩,⟨(R u65 Z834 65),Z1774,(R Z2565 u58 58),Z3488⟩,⟨Z1048,(R u70 Z1938 70),Z2693,Z3787⟩⟩,⟨⟨⟨Z428,Z4084,Z428,Z428⟩,(R u91 Z1409 91),(R (R Z2195 u44 44) u59 59),(R u120 Z2896 120)⟩,⟨(R u6 Z650 6),(R u1 Z1644 1),Z2393,(R u120 Z3292 120)⟩,⟨Z898,Z1811,Z2606,Z3615⟩,⟨(R u70 Z1089 70),(R u7 Z1973 7),(R Z2750 u125 125),Z3854⟩⟩,⟨⟨⟨(R u91 Z503 91),Z4117,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1460,Z2263,(R u121 Z2944 121)⟩,⟨(R u7 Z703 7),Z1696,(R Z2431 u112 112),Z3335⟩,⟨Z952,Z1837,(R Z2644 u123 123),Z3690⟩,⟨(R u7 Z1130 7),Z2011,(R u120 Z2783 120),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1148 71),(R u120 Z2043 120),Z2788⟩,⟨⟨(R u91 Z512 91),Z4123,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1476 u125 125),(R Z2271 u112 112),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z726 71),Z1710,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3352⟩,⟨Z976,Z1849,Z2650,Z3710⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4034,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1216,(R u121 Z2102 121),Z2824⟩,⟨⟨Z577,Z4153,Z577,Z577⟩,(R (R Z1529 u90 90) u96 96),Z2320,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨(R u1 Z798 1),(R Z1745 u66 66),(R u121 Z2525 121),Z3417⟩,⟨Z1022,Z1895,Z2681,Z3760⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4056 u26 26) u90 90),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u91 Z1365 91),(R Z2164 u122 122),Z2849⟩,⟨Z619,(R u91 Z1579 91),(R Z2379 u112 112),(R (R Z3237 u59 59) u61 61)⟩,⟨Z849,Z1783,Z2579,Z3519⟩,⟨(R Z1056 u69 69),(R u70 Z1947 70),(R Z2721 u61 61),Z3811⟩⟩,⟨⟨⟨Z451,Z4102,Z451,Z451⟩,Z1428,(R Z2217 u123 123),(R u120 Z2906 120)⟩,⟨(R u70 Z670 70),(R u65 Z1670 65),Z2399,Z3318⟩,⟨(R u91 Z926 91),(R Z1825 u44 44),(R Z2620 u59 59),Z3632⟩,⟨(R u70 Z1099 70),(R u71 Z1988 71),Z2759,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4016 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1155 71),(R u57 Z2067 57),(R u120 Z2793 120)⟩,⟨⟨(R Z522 u67 67),Z4129,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1480 u125 125),(R (R Z2297 u46 46) u61 61),Z3096⟩,⟨(R u71 Z732 71),Z1722,Z2488,Z3375⟩,⟨Z981,Z1860,Z2657,Z3718⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4039,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 (R u91 Z1255 91) 121),(R u121 Z2109 121),(R u120 Z2834 120)⟩,⟨⟨Z590,Z4159,Z590,Z590⟩,(R u32 Z1537 32),(R Z2327 u125 125),Z3204⟩,⟨(R u1 Z811 1),Z1751,(R u121 Z2532 121),Z3427⟩,⟨Z1034,(R u6 Z1909 6),(R u120 Z2685 120),Z3776⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z4061 u26 26) u90 90),(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R u91 Z1373 91) u123 123),(R Z2168 u122 122),(R u120 Z2888 120)⟩,⟨(R Z628 u69 69),(R u32 Z1593 32),(R u48 Z2384 48),Z3257⟩,⟨Z875,(R Z1794 u67 67),(R Z2589 u122 122),Z3555⟩,⟨(R u6 Z1069 6),Z1952,Z2732,Z3824⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z4108,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R Z1450 u61 61),(R Z2222 u123 123),(R u120 Z2910 120)⟩,⟨(R u70 Z679 70),(R u65 Z1679 65),Z2421,Z3322⟩,⟨(R u91 Z933 91),Z1830,Z2630,Z3651⟩,⟨Z1105,(R u71 Z1997 71),Z2770,Z3868⟩⟩⟩,⟨⟨⟨⟨Z187,Z4022,Z187,Z187⟩,Z1164,(R u57 Z2076 57),Z2804⟩,⟨⟨(R Z552 u44 44),Z4137,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u32 Z1485 32),Z2303,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u48 Z752 48),Z1730,(R u57 Z2497 57),Z3384⟩,⟨Z989,(R Z1875 u5 5),Z2667,Z3724⟩⟩,⟨⟨⟨Z368,Z4045,Z368,Z368⟩,(R u121 Z1261 121),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u120 Z2838 120)⟩,⟨⟨(R Z602 u5 5),Z4166,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1549,Z2362,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u65 Z828 65),Z1763,Z2560,Z3441⟩,⟨Z1041,(R u6 Z1921 6),(R u120 Z2690 120),Z3783⟩⟩,⟨⟨⟨Z417,Z4080,Z417,Z417⟩,(R u32 Z1393 32),(R (R Z2191 u44 44) u59 59),(R u120 Z2892 120)⟩,⟨(R u6 Z641 6),(R (R u32 Z1610 32) u64 64),(R u48 Z2389 48),(R Z3261 u125 125)⟩,⟨(R (R Z895 u66 66) u90 90),Z1799,Z2594,Z3591⟩,⟨(R u6 Z1077 6),(R u7 Z1967 7),Z2745,Z3835⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),Z4113,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1456,Z2257,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u7 Z695 7),(R u65 Z1685 65),Z2427,Z3328⟩,⟨(R u91 Z942 91),Z1834,Z2639,Z3665⟩,⟨(R u7 Z1122 7),(R u71 Z2003 71),(R u120 Z2780 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4029,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u120 Z1193 120),(R u121 Z2093 121),Z2819⟩,⟨⟨Z563,Z4148,Z563,Z563⟩,(R u32 Z1497 32),Z2309,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R Z1741 u66 66),(R u121 Z2516 121),Z3390⟩,⟨Z1002,Z1886,Z2677,Z3739⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z4051 u26 26) u90 90),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u91 Z1354 91),Z2154,Z2843⟩,⟨Z612,(R u91 Z1573 91),Z2374,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z835 65),Z1775,Z2568,Z3501⟩,⟨(R Z1051 u69 69),(R u70 Z1940 70),Z2697,Z3789⟩⟩,⟨⟨⟨Z434,Z4085,Z434,Z434⟩,(R u91 Z1410 91),Z2201,(R u120 Z2899 120)⟩,⟨(R u70 Z661 70),(R u1 Z1647 1),Z2394,(R u120 Z3295 120)⟩,⟨Z902,Z1812,(R Z2615 u59 59),Z3616⟩,⟨(R u70 Z1091 70),(R u7 Z1974 7),(R Z2751 u125 125),Z3858⟩⟩,⟨⟨⟨Z504,Z4118,Z504,Z504⟩,Z1462,Z2264,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u7 Z706 7),Z1698,(R Z2432 u112 112),Z3337⟩,⟨Z954,Z1839,(R Z2645 u123 123),Z3696⟩,⟨(R u71 Z1139 71),(R u48 Z2016 48),Z2784,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3885,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1150 71),(R u120 Z2049 120),(R u120 Z2790 120)⟩,⟨⟨Z513,Z4125,Z513,Z513⟩,(R Z1477 u125 125),(R Z2274 u112 112),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨(R u71 Z727 71),(R Z1715 u2 2),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3353⟩,⟨Z977,Z1850,Z2651,Z3712⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4036,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1234 57),(R u121 Z2104 121),(R Z2829 u56 56)⟩,⟨⟨Z578,Z4155,Z578,Z578⟩,(R (R Z1530 u90 90) u96 96),(R Z2323 u125 125),Z3198⟩,⟨(R u1 Z800 1),Z1746,(R u121 Z2528 121),Z3420⟩,⟨(R Z1025 u5 5),(R Z1900 u69 69),Z2682,Z3762⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4057 u26 26) u90 90),(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u91 Z1370 91) u123 123),Z2165,Z2850⟩,⟨Z622,(R Z1584 u96 96),(R Z2381 u112 112),Z3245⟩,⟨Z858,Z1784,Z2583,Z3524⟩,⟨Z1057,(R u70 Z1949 70),(R Z2722 u61 61),Z3817⟩⟩,⟨⟨⟨Z454,Z4103,Z454,Z454⟩,Z1434,(R Z2219 u123 123),(R u120 Z2907 120)⟩,⟨(R u70 Z674 70),(R u65 Z1673 65),Z2401,Z3319⟩,⟨Z928,Z1826,Z2623,Z3633⟩,⟨(R u70 Z1100 70),(R u71 Z1991 71),Z2760,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4018,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1156 71),(R u57 Z2070 57),(R u120 Z2794 120)⟩,⟨⟨Z527,Z4130,Z527,Z527⟩,Z1481,(R (R Z2299 u46 46) u61 61),Z3097⟩,⟨Z735,Z1724,(R u57 Z2490 57),Z3376⟩,⟨Z982,Z1866,Z2661,Z3719⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4041,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 (R u91 Z1257 91) 121),Z2112,(R u120 Z2835 120)⟩,⟨⟨Z596,Z4160,Z596,Z596⟩,(R u32 Z1538 32),(R Z2328 u125 125),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u65 Z821 65),Z1752,Z2537,Z3434⟩,⟨Z1035,(R u6 Z1912 6),(R u120 Z2686 120),Z3778⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z4062 u26 26) u90 90),(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R u91 Z1374 91) u123 123),(R Z2169 u122 122),(R u120 Z2889 120)⟩,⟨(R Z631 u69 69),(R u32 Z1595 32),(R u48 Z2385 48),(R (R Z3258 u123 123) u125 125)⟩,⟨Z878,(R Z1795 u67 67),(R Z2591 u122 122),Z3559⟩,⟨(R u6 Z1073 6),Z1958,Z2733,Z3825⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z4110,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,(R Z1451 u61 61),Z2251,(R u120 Z2911 120)⟩,⟨Z682,(R u65 Z1681 65),Z2422,Z3323⟩,⟨(R u91 Z935 91),Z1831,Z2632,Z3656⟩,⟨Z1110,(R u71 Z1999 71),Z2771,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4025,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u32 Z1168 32),(R u57 Z2078 57),Z2806⟩,⟨⟨(R Z553 u44 44),Z4138,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1490,Z2304,(R (R Z3101 u122 122) u123 123)⟩,⟨(R u48 (R u32 Z755 32) 48),Z1731,(R u57 Z2499 57),Z3385⟩,⟨Z999,Z1880,(R u120 Z2674 120),Z3733⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4046,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u91 Z1350 91),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u120 Z2839 120)⟩,⟨⟨Z607,Z4167,Z607,Z607⟩,Z1550,Z2363,(R Z3210 u122 122)⟩,⟨(R u65 Z830 65),(R Z1768 u3 3),(R Z2562 u58 58),Z3443⟩,⟨Z1043,(R u6 Z1924 6),(R u120 Z2691 120),Z3784⟩⟩,⟨⟨⟨Z421,Z4081,Z421,Z421⟩,(R u32 Z1394 32),(R (R Z2193 u44 44) u59 59),(R u120 Z2893 120)⟩,⟨(R u6 Z644 6),(R (R u32 Z1612 32) u64 64),(R u48 Z2390 48),(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z896 u66 66) u90 90),Z1800,Z2597,Z3613⟩,⟨Z1079,(R u7 Z1968 7),(R Z2747 u125 125),Z3837⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u27 27),Z4114,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,Z1457,Z2258,(R u121 Z2942 121)⟩,⟨(R u7 Z700 7),Z1687,(R Z2429 u112 112),Z3331⟩,⟨(R Z947 u67 67),Z1835,(R Z2641 u123 123),Z3670⟩,⟨(R u7 Z1127 7),(R u71 Z2004 71),(R u120 Z2781 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4030,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u120 Z1196 120),(R u121 Z2096 121),Z2820⟩,⟨⟨Z569,Z4150,Z569,Z569⟩,Z1516,Z2311,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R Z1742 u66 66),(R u121 Z2519 121),Z3412⟩,⟨Z1003,Z1889,(R u120 Z2678 120),Z3756⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z4052 u26 26) u90 90),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u91 Z1356 91),Z2156,Z2845⟩,⟨Z613,Z1575,(R Z2376 u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z837 65),Z1777,Z2570,Z3505⟩,⟨(R Z1053 u69 69),(R u70 Z1941 70),Z2700,Z3801⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z4087,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R u91 Z1411 91),Z2203,(R u120 Z2900 120)⟩,⟨(R u70 Z664 70),(R u1 Z1653 1),Z2395,(R u120 Z3301 120)⟩,⟨Z905,Z1818,(R Z2616 u59 59),Z3618⟩,⟨(R u70 Z1093 70),(R u7 Z1976 7),(R Z2752 u125 125),Z3859⟩⟩,⟨⟨⟨(R u91 Z506 91),Z4120,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1465,Z2265,Z3052⟩,⟨(R u71 Z720 71),Z1701,(R Z2433 u112 112),Z3339⟩,⟨Z963,Z1841,(R Z2646 u123 123),Z3701⟩,⟨(R u71 Z1142 71),(R u48 Z2022 48),Z2785,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2267137 ok2267137)
