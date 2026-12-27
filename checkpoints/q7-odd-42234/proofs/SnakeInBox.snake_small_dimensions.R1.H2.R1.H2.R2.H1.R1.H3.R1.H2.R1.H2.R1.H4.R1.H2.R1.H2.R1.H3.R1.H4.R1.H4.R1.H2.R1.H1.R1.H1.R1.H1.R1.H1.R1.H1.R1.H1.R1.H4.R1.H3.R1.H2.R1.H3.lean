import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2471332 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304359002361) (lf 155653) (lf 155653)) (node (lf 3837174991453258285064) (lf 139652607492186) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 17248542897) (lf 6376054863)) (node (node (lf 3422724115) (lf 3244331) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 1044949476048404616) (lf 61029808365639)) (node (node (lf 88520954929289) (lf 14227767301) (lf 88520954929289) (lf 88520954929289)) (lf 279253966913945638) (lf 16174948559) (lf 68726792429645)) (node (node (lf 14966579355) (lf 138548666662936) (lf 14966579355) (lf 14966579355)) (lf 846779546229620890) (lf 16711885015) (lf 132507192107217))) (node (node (node (lf 9740061023700435124228) (lf 3252619) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 163830319906859) (lf 1153024871049330848) (lf 140202699612367)) (node (node (lf 46732801155093) (lf 3195205) (lf 46732801155093) (lf 46732801155093)) (lf 16174686377) (lf 6241755211) (lf 130857387475110)) (node (node (lf 10404368998033204142098) (lf 14227767303) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515577) (lf 14698602707) (lf 132507057823917)) (node (node (lf 1466533) (lf 116560312827956) (lf 1466533) (lf 1466533)) (lf 12685107373) (lf 423388398255423514) (lf 811091))) (node (node (node (lf 1417373) (lf 3211535) (lf 1417373) (lf 1417373)) (lf 4094009381) (lf 11953940561512599404548) (lf 51683221176352)) (node (node (lf 47830836387863) (lf 3211601) (lf 47830836387863) (lf 47830836387863)) (lf 31339638579237) (lf 15906480325) (lf 136905372803303)) (node (node (lf 6241394717) (lf 12215001142) (lf 6241394717) (lf 6241394717)) (lf 12416639129) (lf 121510599237781) (lf 13503584176538181550126)) (node (node (lf 15369347237) (lf 136351656640566) (lf 15369347237) (lf 15369347237)) (lf 1564735) (lf 8389369947) (lf 2072701))) (node (node (node (lf 1695889) (lf 3277083) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 127008023109831) (lf 486445941139456068)) (node (node (lf 117659959279767) (lf 3162479) (lf 117659959279767) (lf 117659959279767)) (lf 103916265447589) (lf 14027448519) (lf 9150666052579048063144)) (node (node (lf 2214846491) (lf 16644186232) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 47834259308566) (lf 140203773452463)) (node (node (lf 12282306727) (lf 131955623329876) (lf 12282306727) (lf 12282306727)) (lf 12819292319) (lf 139103053766869) (lf 1153060608667254972)))) (node (node (node (node (lf 548883) (lf 17249067257) (lf 548883) (lf 548883)) (node (lf 128105521160359) (lf 138553766936676) (lf 128105521160359) (lf 128105521160359)) (lf 17248526521) (lf 8523603999)) (node (node (lf 5570224147) (lf 3211569) (lf 5570224147) (lf 5570224147)) (lf 62125695688745) (lf 1663051) (lf 495453140528414790)) (node (node (lf 6789122479188201341064) (lf 15435874309) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 279253416822489110) (lf 5839167571) (lf 13429788191944442740780)) (node (node (lf 8191210140627843104918) (lf 102265856147496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 14564368537) (lf 141303419363505))) (node (node (node (lf 368657) (lf 3326211) (lf 368657) (lf 368657)) (lf 12550774955) (lf 6644342851) (lf 1144036915530088654)) (node (node (lf 83418980840616371454885892) (lf 3342661) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3959857203) (lf 7315529805) (lf 57731273498665)) (node (node (lf 120409073901723) (lf 15435874311) (lf 120409073901723) (lf 120409073901723)) (lf 31339772715033) (lf 51132995624981) (lf 139104127590573)) (node (node (lf 97867944738980) (lf 126455917625396) (lf 97867944738980) (lf 97867944738980)) (lf 103916399665309) (lf 121510733439131) (lf 1728691))) (node (node (node (lf 253969) (lf 3326223) (lf 253969) (lf 253969)) (lf 11611234469) (lf 125908377247941) (lf 6778806339)) (node (node (lf 47832447049751) (lf 3342685) (lf 47832447049751) (lf 47832447049751)) (lf 29140480991253) (lf 5436465227) (lf 136904835915945)) (node (node (lf 10805813403) (lf 14228267092) (lf 10805813403) (lf 10805813403)) (lf 136901614297241) (lf 8117540287063797563540) (lf 16175194287)) (node (node (lf 125906229469349) (lf 117660227125306) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705583) (lf 51133398294557) (lf 8389361724))) (node (node (node (lf 113261375897744) (lf 3277089) (lf 113261375897744) (lf 113261375897744)) (lf 7449468971) (lf 14027382921) (lf 486445941139210276)) (node (node (lf 31338296188951) (lf 3342703) (lf 31338296188951) (lf 31338296188951)) (lf 846777897163571364) (lf 14966972619) (lf 16040681643)) (node (node (lf 2080595991) (lf 17046839422) (lf 2080595991) (lf 2080595991)) (lf 34638576115739) (lf 122610110881943) (lf 62129856946225)) (node (node (lf 127005875314855) (lf 119861129461846) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309487) (lf 139103053717709) (lf 8523726910)))) (node (node (node (node (lf 303109) (lf 17249050865) (lf 303109) (lf 303109)) (node (lf 128105521160329) (lf 138553901154406) (lf 128105521160329) (lf 128105521160329)) (lf 17248493745) (lf 69825364451407)) (node (node (lf 1220629) (lf 3309885) (lf 1220629) (lf 1220629)) (lf 11216124826914660876304) (lf 120410416455883) (lf 131407277777095)) (node (node (lf 7969822190145161576584) (lf 17046683653) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 100617327796375) (lf 6107619411) (lf 16175177901)) (node (node (lf 2214830105) (lf 125355600674856) (lf 2214830105) (lf 2214830105)) (lf 68723570810925) (lf 1794139) (lf 141303419314385))) (node (node (node (lf 630789) (lf 3227913) (lf 630789) (lf 630789)) (lf 1532075) (lf 6644392003) (lf 1144036915261587614)) (node (node (lf 117110136348821) (lf 3260743) (lf 117110136348821) (lf 117110136348821)) (lf 3959840787) (lf 14027432139) (lf 66528037642341)) (node (node (lf 119859250970779) (lf 17046683655) (lf 119859250970779) (lf 119859250970779)) (lf 66524279119913) (lf 50583239802900) (lf 62129856897103)) (node (node (lf 55528894308389) (lf 139650057355316) (lf 55528894308389) (lf 55528894308389)) (lf 12685058221) (lf 999920078253867210) (lf 141303956185273))) (node (node (node (lf 385031) (lf 3277077) (lf 385031) (lf 385031)) (lf 12685025453) (lf 56630151012419) (lf 59930430972003)) (node (node (lf 100615985504407) (lf 3195235) (lf 100615985504407) (lf 100615985504407)) (lf 33538661720085) (lf 5302214727) (lf 132506789388457)) (node (node (lf 10805813397) (lf 14630920282) (lf 10805813397) (lf 10805813397)) (lf 101716973658265) (lf 990910679573102740) (lf 140203907735759)) (node (node (lf 30239724216359) (lf 131953878499386) (lf 30239724216359) (lf 30239724216359)) (lf 11732412989545260630046) (lf 8389369941) (lf 141304224653501))) (node (node (node (lf 401425) (lf 3227941) (lf 401425) (lf 401425)) (lf 11879702699) (lf 15638077637) (lf 130307497435301)) (node (node (lf 252219172996694036) (lf 57349) (lf 252219172996694036) (lf 252219172996694036)) (lf 846777897163456660) (lf 16040845519) (lf 15839346858)) (node (node (lf 6375596055) (lf 102264782405656) (lf 6375596055) (lf 6375596055)) (lf 270248416591036442) (lf 999917878962176198) (lf 62129722499121)) (node (node (lf 127005875364007) (lf 136353804124246) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866527) (lf 1135028616763703452) (lf 141304358887615)))) (node (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 8560118005452542083208) (lf 139654083887216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1153025970829459632) (lf 105785658223678075989245982)) (node (node (lf 46731190509587) (lf 3277119) (lf 46731190509587) (lf 46731190509587)) (lf 16174686383) (lf 119860593524939) (lf 130857454854310)) (node (node (lf 50031738724379) (lf 11274616839) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552530070) (lf 6107586579) (lf 16980484301)) (node (node (lf 10805813401) (lf 138549740404776) (lf 10805813401) (lf 10805813401)) (lf 11658900734477227950108) (lf 423388948615282762) (lf 8892402629997261095088))) (node (node (node (lf 9887797121271134814212) (lf 3260685) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315234859) (lf 55530505150531) (lf 6241787937)) (node (node (lf 1237015) (lf 3244363) (lf 1237015) (lf 1237015)) (lf 12550856883) (lf 14027432133) (lf 132506789404901)) (node (node (lf 4093878299) (lf 11275477032) (lf 4093878299) (lf 4093878299)) (lf 101717107974313) (lf 121510330785989) (lf 69826438291535)) (node (node (lf 11611218085) (lf 119858981978166) (lf 11611218085) (lf 11611218085)) (lf 16980091037) (lf 999919527894007962) (lf 140754200232120))) (node (node (node (lf 647215) (lf 3277079) (lf 647215) (lf 647215)) (lf 15906349229) (lf 12027736546106338197510) (lf 59930162520101)) (node (node (lf 100066162573463) (lf 3195245) (lf 100066162573463) (lf 100066162573463)) (lf 252230719546621972) (lf 7449731143) (lf 16712081641)) (node (node (lf 14832345237) (lf 15436226662) (lf 14832345237) (lf 14832345237)) (lf 16711622825) (lf 47834326425623) (lf 16040911023)) (node (node (lf 10846928735012546469894) (lf 117661971955796) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 12819325103) (lf 68725718556749) (lf 140754468831420))) (node (node (node (lf 1450129) (lf 3227943) (lf 1450129) (lf 1450129)) (lf 11745452199) (lf 15638143185) (lf 127558718357668)) (node (node (lf 88520954929301) (lf 11274616837) (lf 88520954929301) (lf 88520954929301)) (lf 34638307680295) (lf 7583965263) (lf 62129722662989)) (node (node (lf 12819112095) (lf 125354526933016) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 999917328870719638) (lf 508967238280806448)) (node (node (lf 26940786647049) (lf 126458467762266) (lf 26940786647049) (lf 26940786647049)) (lf 12819341497) (lf 6376087639) (lf 140754603065534))))) (node (node (node (node (node (lf 548869) (lf 141304359002353) (lf 548869) (lf 548869)) (node (lf 3837174995301750325256) (lf 126459138850916) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 17248542881) (lf 8523604055)) (node (node (lf 5570207763) (lf 3260715) (lf 5570207763) (lf 5570207763)) (lf 16040583343) (lf 1044953874094915720) (lf 61029808365607)) (node (node (lf 119309428007063) (lf 14362001413) (lf 119309428007063) (lf 119309428007063)) (lf 279253966913945622) (lf 16174948557) (lf 68726792429613)) (node (node (lf 12819095703) (lf 139648178307096) (lf 12819095703) (lf 12819095703)) (lf 855786745484361882) (lf 14564384921) (lf 132507192107185))) (node (node (node (lf 11342651529) (lf 3260675) (lf 11342651529) (lf 11342651529)) (lf 11745468587) (lf 4765294659) (lf 140202699612319)) (node (node (lf 46732801187861) (lf 3227973) (lf 46732801187861) (lf 46732801187861)) (lf 8855234388183685070992) (lf 7315497035) (lf 1908841)) (node (node (lf 102815008792731) (lf 14362001415) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 119861130461395) (lf 139104396091597)) (node (node (lf 1400999) (lf 117659824472116) (lf 1400999) (lf 1400999)) (lf 12685107357) (lf 122610379350227) (lf 811059))) (node (node (node (lf 1679517) (lf 3244303) (lf 1679517) (lf 1679517)) (lf 7315234853) (lf 14295867589) (lf 6308888608)) (node (node (lf 47832447000599) (lf 3342673) (lf 47832447000599) (lf 47832447000599)) (lf 31339638579221) (lf 15906611405) (lf 16175145191)) (node (node (lf 4093878293) (lf 12482723857) (lf 4093878293) (lf 4093878293)) (lf 16711622839) (lf 119311307415701) (lf 16175194343)) (node (node (lf 15369412773) (lf 138550679928886) (lf 15369412773) (lf 15369412773)) (lf 34638576148527) (lf 6241869853) (lf 68726792364093))) (node (node (node (lf 1433759) (lf 3178785) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 126458200178887) (lf 486445941139456036)) (node (node (lf 1253401) (lf 3211631) (lf 1253401) (lf 1253401)) (lf 103916265447573) (lf 14966989007) (lf 16040960203)) (node (node (lf 2214846487) (lf 16912449553) (lf 2214846487) (lf 2214846487)) (lf 34638710399003) (lf 51682885550102) (lf 9372026984762097385646)) (node (node (lf 15503532199) (lf 136353669906516) (lf 15503532199) (lf 15503532199)) (lf 17114325175) (lf 121510733455517) (lf 2089087)))) (node (node (node (node (lf 1161964988953313284) (lf 17249067249) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 128104984289445) (lf 139653278580836) (lf 128104984289445) (lf 128104984289445)) (lf 12685025441) (lf 52232909938767)) (node (node (lf 3422773267) (lf 3309873) (lf 3422773267) (lf 3422773267)) (lf 62125695672361) (lf 1486230763086635074) (lf 495453140528414758)) (node (node (lf 7969714099905612644488) (lf 16107044869) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107957911) (lf 6107603027) (lf 16175177957)) (node (node (lf 1318945) (lf 116559507521576) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 136903762026649) (lf 141303419347177))) (node (node (node (lf 630801) (lf 3350935) (lf 630801) (lf 630801)) (lf 12550791339) (lf 5033746499) (lf 1004422578034032798)) (node (node (lf 99516339658901) (lf 3162439) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 6241755205) (lf 66528037642343)) (node (node (lf 102265185861787) (lf 16107044871) (lf 102265185861787) (lf 102265185861787)) (lf 66524279136297) (lf 46734814781461) (lf 9298240007367613317292)) (node (node (lf 1351717) (lf 131953475846196) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 121510733373595) (lf 1720498))) (node (node (node (lf 385041) (lf 3178773) (lf 385041) (lf 385041)) (lf 12684992683) (lf 125358554316997) (lf 6913024067)) (node (node (lf 84022336846697872777953286) (lf 3162463) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33538930286629) (lf 5436465223) (lf 15638257833)) (node (node (lf 10537361557) (lf 14362001425) (lf 10537361557) (lf 10537361557)) (lf 12416622761) (lf 990910679573217428) (lf 140203907735783)) (node (node (lf 125906229502117) (lf 119859250413626) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705567) (lf 68725718605901) (lf 68726725247036))) (node (node (node (lf 1187857) (lf 3326241) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 15638143175) (lf 130307766132933)) (node (node (lf 18143619751945) (lf 3252619) (lf 18143619751945) (lf 18143619751945)) (lf 846777897163571348) (lf 16040714443) (lf 15973843146)) (node (node (lf 4228112411) (lf 92369177608216) (lf 4228112411) (lf 4228112411)) (lf 279256166205636650) (lf 122609976631495) (lf 62129856913489)) (node (node (lf 12282355879) (lf 125358687682646) (lf 12282355879) (lf 12282355879)) (lf 105015911309471) (lf 139103053717661) (lf 8523595838)))) (node (node (node (node (lf 565253) (lf 17249018097) (lf 565253) (lf 565253)) (node (lf 6789194545579406164104) (lf 139653412798566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 17248493729) (lf 69825364451359)) (node (node (lf 29138736029715) (lf 3162431) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849709) (lf 13893214411) (lf 131407277777063)) (node (node (lf 7969822190145161560200) (lf 139271) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015642742935) (lf 5839151171) (lf 16980484325)) (node (node (lf 10625473221738958618640) (lf 126455112319016) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570810909) (lf 52233044189211) (lf 141303419314353))) (node (node (node (lf 368669) (lf 3178765) (lf 368669) (lf 368669)) (lf 1417261) (lf 3615931174303144902723) (lf 6376104017)) (node (node (lf 98966516727957) (lf 3342663) (lf 98966516727957) (lf 98966516727957)) (lf 12282405043) (lf 13758980293) (lf 62129454227497)) (node (node (lf 1286173) (lf 10200743953) (lf 1286173) (lf 1286173)) (lf 66524279119897) (lf 46734747664404) (lf 62129856897071)) (node (node (lf 55528894341157) (lf 102266795671606) (lf 55528894341157) (lf 55528894341157)) (lf 12685058205) (lf 999920078253867162) (lf 136904835801273))) (node (node (node (lf 647175) (lf 3162391) (lf 647175) (lf 647175)) (lf 15906250925) (lf 56630687883331) (lf 57731139264581)) (node (node (lf 118208171548823) (lf 3228003) (lf 118208171548823) (lf 118208171548823)) (lf 2213861519564692815892) (lf 6375989323) (lf 16712016101)) (node (node (lf 12684894365) (lf 15301640209) (lf 12684894365) (lf 12684894365)) (lf 136901614280873) (lf 1761367) (lf 140203907735727)) (node (node (lf 56628003282983) (lf 136351925076026) (lf 56628003282983) (lf 56628003282983)) (lf 11732696719070832476190) (lf 6241820701) (lf 141304224522429))) (node (node (node (lf 663569) (lf 3309861) (lf 663569) (lf 663569)) (lf 11879702695) (lf 15638143173) (lf 129757943210180)) (node (node (lf 252215324504653832) (lf 139269) (lf 252215324504653832) (lf 252215324504653832)) (lf 1499191) (lf 8781650092566125297862) (lf 15973564586)) (node (node (lf 6375858207) (lf 116558433779736) (lf 6375858207) (lf 6375858207)) (lf 279255615845777434) (lf 999917878962176150) (lf 508967238281003088)) (node (node (lf 1035927981531660455) (lf 138552827412566) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 140200551833775) (lf 1135028616763637916) (lf 141304358756543)))) (node (node (node (node (lf 581639) (lf 3195139) (lf 581639) (lf 581639)) (node (lf 8560118009301034123400) (lf 138555109113976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1153025970829459616) (lf 122610245099727)) (node (node (lf 46732801122323) (lf 3309887) (lf 46732801122323) (lf 46732801122323)) (lf 11879686313) (lf 1679437) (lf 1071984270166769830)) (node (node (lf 50031738740763) (lf 12080021511) (lf 50031738740763) (lf 50031738740763)) (lf 828762948696850582) (lf 102157552558725185994768402) (lf 16980484269)) (node (node (lf 725166411895472272) (lf 139649252048936) (lf 725166411895472272) (lf 725166411895472272)) (lf 11658900734477227884572) (lf 423388948615282714) (lf 9445818464107209818288))) (node (node (node (lf 1286289) (lf 3293453) (lf 1286289) (lf 1286289)) (lf 3288703013) (lf 55531042021443) (lf 6308986960)) (node (node (lf 30238247673875) (lf 3260747) (lf 30238247673875) (lf 30238247673875)) (lf 1499315) (lf 14832771277) (lf 136904835916005)) (node (node (lf 6241361947) (lf 12080021521) (lf 6241361947) (lf 6241361947)) (lf 101717107974297) (lf 121510330785941) (lf 69826438291503)) (node (node (lf 12148088997) (lf 125356540198966) (lf 12148088997) (lf 12148088997)) (lf 139100905971885) (lf 1810525) (lf 136904768684216))) (node (node (node (lf 9961593105864873607174) (lf 3162395) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486564) (lf 14430101703) (lf 55531981545509)) (node (node (lf 117658348617879) (lf 3244397) (lf 117658348617879) (lf 117658348617879)) (lf 270245118056103956) (lf 7449862223) (lf 136905372803241)) (node (node (lf 14832607389) (lf 16107044881) (lf 14832607389) (lf 14832607389)) (lf 16711622809) (lf 52232641372183) (lf 17114718415)) (node (node (lf 10847144907794660253702) (lf 119860995244116) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 12819325087) (lf 68725718556701) (lf 140754468700348))) (node (node (node (lf 1712273) (lf 3309863) (lf 1712273) (lf 1712273)) (lf 12819226795) (lf 15638143113) (lf 129757741613220)) (node (node (lf 84122774184073) (lf 12080021509) (lf 84122774184073) (lf 84122774184073)) (lf 34638307680279) (lf 7583965261) (lf 62129722662957)) (node (node (lf 14966595743) (lf 126454038577176) (lf 14966595743) (lf 14966595743)) (lf 855787295844221098) (lf 14564384981) (lf 508967238012370992)) (node (node (lf 2066251531580122365960) (lf 131956025983066) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 12819341489) (lf 6376087631) (lf 140754602934462))))) (node (node (node (node (node (lf 155655) (lf 17249067261) (lf 155655) (lf 155655)) (node (lf 3837174995301750308872) (lf 131956697071716) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 12685090993) (lf 6376054815)) (node (node (lf 1812127763) (lf 3309867) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 1044953874766020744) (lf 56631493189671)) (node (node (lf 88520954912905) (lf 14630469637) (lf 88520954912905) (lf 88520954912905)) (lf 252231819058266134) (lf 1080978823360118928) (lf 13429734148748914294828)) (node (node (lf 14966579351) (lf 98967321215016) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 136903762043033) (lf 141303419363561))) (node (node (node (lf 92369178460297) (lf 3285391) (lf 92369178460297) (lf 92369178460297)) (lf 12550774955) (lf 5033730115) (lf 140202699579599)) (node (node (lf 83417800140907063963435012) (lf 3260741) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1466419) (lf 5436448837) (lf 62129454243941)) (node (node (lf 120407194837147) (lf 14630469639) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813337) (lf 1744981) (lf 139104396091565)) (node (node (lf 1466535) (lf 119858847760436) (lf 1466535) (lf 1466535)) (lf 16980091067) (lf 122610379350219) (lf 679987))) (node (node (node (lf 1679533) (lf 3260687) (lf 1679533) (lf 1679533)) (lf 7315365933) (lf 15369609413) (lf 6174670880)) (node (node (lf 47830836371475) (lf 3277139) (lf 47830836371475) (lf 47830836371475)) (lf 33538661834789) (lf 8707854109071898132676) (lf 132506789404841)) (node (node (lf 6241361941) (lf 12483436602) (lf 6241361941) (lf 6241361941)) (lf 101717107875993) (lf 121510330671253) (lf 17114734831)) (node (node (lf 99517413531813) (lf 139650191573046) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148511) (lf 51133398294605) (lf 8389492828))) (node (node (node (lf 1695903) (lf 3211553) (lf 1695903) (lf 1695903)) (lf 3154468903) (lf 14564253893) (lf 468429893160960036)) (node (node (lf 18143619768341) (lf 3285391) (lf 18143619768341) (lf 18143619768341)) (lf 101716973625493) (lf 16040730831) (lf 16040960171)) (node (node (lf 4228128799) (lf 16912621692) (lf 4228128799) (lf 4228128799)) (lf 33539064487963) (lf 119311441748119) (lf 1974385)) (node (node (lf 100617059377319) (lf 138552693194836) (lf 100617059377319) (lf 100617059377319)) (lf 17114325167) (lf 139103053766861) (lf 69826438225983)))) (node (node (node (node (lf 73733) (lf 141304224751857) (lf 73733) (lf 73733)) (node (lf 128105521225897) (lf 131956831289446) (lf 128105521225897) (lf 128105521225897)) (lf 17248526513) (lf 69825364451415)) (node (node (lf 5570256915) (lf 3178813) (lf 5570256915) (lf 5570256915)) (lf 11215841098488869093392) (lf 1486237360290627659) (lf 468430992672604198)) (node (node (lf 7969822190145161576596) (lf 16643981317) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015777091751) (lf 5704933443) (lf 16980517101)) (node (node (lf 2214846493) (lf 117659019165736) (lf 2214846493) (lf 2214846493)) (lf 68723570860077) (lf 16711884953) (lf 141303419347153))) (node (node (node (lf 237573) (lf 3178761) (lf 237573) (lf 237573)) (lf 1433771) (lf 5570617411) (lf 1144036915530088606)) (node (node (lf 117108525703317) (lf 3211591) (lf 117108525703317) (lf 117108525703317)) (lf 3959873587) (lf 7315497029) (lf 62129454243881)) (node (node (lf 119857371906203) (lf 16643981319) (lf 119857371906203) (lf 119857371906203)) (lf 66524279136281) (lf 51132995510293) (lf 1957999)) (node (node (lf 29140078370853) (lf 136351522422836) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 122610245001371) (lf 2039929))) (node (node (node (lf 647185) (lf 3195157) (lf 647185) (lf 647185)) (lf 15906218155) (lf 1630279) (lf 1594330349893869634)) (node (node (lf 84023517438318590189256710) (lf 3318163) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538930286613) (lf 6376005711) (lf 136905372803301)) (node (node (lf 12684861595) (lf 14362484822) (lf 12684861595) (lf 12684861595)) (lf 12416622745) (lf 972894631594852500) (lf 132507192058063)) (node (node (lf 1026919682631073957) (lf 125356808634426) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823216672815) (lf 68725718605853) (lf 68726725247036))) (node (node (node (lf 139273) (lf 3178789) (lf 139273) (lf 139273)) (lf 7449468967) (lf 15637995657) (lf 130307766132901)) (node (node (lf 31338296188949) (lf 3187075) (lf 31338296188949) (lf 31338296188949)) (lf 828761849185206420) (lf 14966972615) (lf 15973843114)) (node (node (lf 6375596059) (lf 98966247473176) (lf 6375596059) (lf 6375596059)) (lf 279256166205636634) (lf 122609976631447) (lf 62129856716849)) (node (node (lf 15503581351) (lf 126458199326806) (lf 15503581351) (lf 15503581351)) (lf 140200551866551) (lf 1135028616763703500) (lf 69826371108926)))) (node (node (node (node (lf 73735) (lf 1157564759124410608) (lf 73735) (lf 73735)) (node (lf 8560118009301034123428) (lf 136355548954736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 17248428193) (lf 69825364418639)) (node (node (lf 46730922074131) (lf 3211583) (lf 46730922074131) (lf 46730922074131)) (lf 11879702697) (lf 14698520779) (lf 128108608413863)) (node (node (lf 1269787) (lf 1187847) (lf 1269787) (lf 1269787)) (lf 7010591510958326464662) (lf 5839151123) (lf 15906676941)) (node (node (lf 10805829789) (lf 131952670539816) (lf 10805829789) (lf 10805829789)) (lf 11658617006051033448476) (lf 51133398278171) (lf 9445818464107210014928))) (node (node (node (lf 630813) (lf 3195149) (lf 630813) (lf 630813)) (lf 3020251173) (lf 1613893) (lf 6376103969)) (node (node (lf 116558702772373) (lf 3162443) (lf 116558702772373) (lf 116558702772373)) (lf 12550840499) (lf 14832738507) (lf 66527500738601)) (node (node (lf 2214830107) (lf 10201735192) (lf 2214830107) (lf 2214830107)) (lf 66524279021593) (lf 50583239688212) (lf 69826572574799)) (node (node (lf 10773132750418941878276) (lf 116560447045686) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 16980091061) (lf 999920078253801626) (lf 140754200363224))) (node (node (node (lf 385055) (lf 3211543) (lf 385055) (lf 385055)) (lf 12684992677) (lf 56630687948871) (lf 57731139264549)) (node (node (lf 118209782161559) (lf 3309923) (lf 118209782161559) (lf 118209782161559)) (lf 270246767524986916) (lf 7449731147) (lf 136904835899561)) (node (node (lf 14832378013) (lf 15302008932) (lf 14832378013) (lf 14832378013)) (lf 136901614280857) (lf 52232641470535) (lf 17114718439)) (node (node (lf 56628540153895) (lf 138550948364346) (lf 56628540153895) (lf 56628540153895)) (lf 11732696719070564040734) (lf 8389369933) (lf 139104127525053))) (node (node (node (lf 1187977) (lf 3162407) (lf 1187977) (lf 1187977)) (lf 12819243183) (lf 14564237449) (lf 129757943210148)) (node (node (lf 252219172996694024) (lf 1187845) (lf 252219172996694024) (lf 252219172996694024)) (lf 34638441930791) (lf 1712209) (lf 1941613)) (node (node (lf 10805829787) (lf 117657945423896) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 972895731106496662) (lf 508967238281003056)) (node (node (lf 1384489) (lf 139652339056726) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 1135028616360984732) (lf 140203773386943)))) (node (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 139654620758136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1153025970829394080) (lf 140202699612375)) (node (node (lf 29139004497941) (lf 3350935) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833321) (lf 5436448843) (lf 127558852591782)) (node (node (lf 50031738707987) (lf 12214255623) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552431766) (lf 14430150867) (lf 139104396091621)) (node (node (lf 1368229) (lf 100067638165556) (lf 1368229) (lf 1368229)) (lf 11658900734476825231388) (lf 423388948615217178) (lf 9445818464106941382832))) (node (node (node (lf 1417361) (lf 3326221) (lf 1417361) (lf 1417361)) (lf 4094042157) (lf 55531042086981) (lf 51683221176352)) (node (node (lf 47830433718291) (lf 3342667) (lf 47830433718291) (lf 47830433718291)) (lf 1532083) (lf 15906513101) (lf 15638257893)) (node (node (lf 2214830101) (lf 12080783412) (lf 2214830101) (lf 2214830101)) (lf 136901614297269) (lf 117112149942421) (lf 13503521126143398363182)) (node (node (lf 15369314469) (lf 126456051843126) (lf 15369314469) (lf 15369314469)) (lf 139100905971869) (lf 6241869909) (lf 1153058409375531192))) (node (node (node (lf 1302673) (lf 3195163) (lf 1302673) (lf 1302673)) (lf 1433647) (lf 15503843527) (lf 59930430971973)) (node (node (lf 117659959230615) (lf 3309933) (lf 117659959230615) (lf 117659959230615)) (lf 270246767524872212) (lf 4058707078566841499718) (lf 16175145129)) (node (node (lf 8117414157133615939732) (lf 16107315312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614182553) (lf 51682885648454) (lf 17114718383)) (node (node (lf 10847144912193109417990) (lf 125358553464916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 17114325179) (lf 105181121517887267174711324) (lf 1153060608667254972))) (node (node (node (lf 1543675923) (lf 3162411) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 1044953874766020804) (lf 1062977070777794724)) (node (node (lf 101715094462613) (lf 12214255621) (lf 101715094462613) (lf 101715094462613)) (lf 30239992635415) (lf 12396716465226540220432) (lf 68727060930637)) (node (node (lf 10671579287) (lf 131951596797976) (lf 10671579287) (lf 10671579287)) (lf 855787295844221082) (lf 136903762043093) (lf 508966138500743216)) (node (node (lf 3837174995301750325284) (lf 136354072559706) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 17248542909) (lf 8523604059) (lf 1153061708313116862))))) (node (node (node (node (node (lf 548871) (lf 141304358969585) (lf 548871) (lf 548871)) (node (lf 97318121824421) (lf 136354743648356) (lf 97318121824421) (lf 97318121824421)) (lf 12685090977) (lf 8523604047)) (node (node (lf 3422740499) (lf 3178801) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 1044953874766004360) (lf 61029808136231)) (node (node (lf 101715631349909) (lf 15301640197) (lf 101715631349909) (lf 101715631349909)) (lf 279253966913847318) (lf 1728595) (lf 13429788193594314162220)) (node (node (lf 14966841503) (lf 100066832859176) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 16711885013) (lf 132507192074417))) (node (node (node (lf 237585) (lf 3293443) (lf 237585) (lf 237585)) (lf 1417387) (lf 5570601027) (lf 140202699579551)) (node (node (lf 83418980732527781374738436) (lf 3293509) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3691421747) (lf 6241787981) (lf 66527500755045)) (node (node (lf 120409073885339) (lf 15301640199) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136309) (lf 51132995625029) (lf 139104127590605)) (node (node (lf 1466539) (lf 125356405981236) (lf 1466539) (lf 1466539)) (lf 103916399665325) (lf 121510733439179) (lf 6577340466))) (node (node (node (lf 112161730035856) (lf 3293455) (lf 112161730035856) (lf 112161730035856)) (lf 11879686315) (lf 15369674949) (lf 6913040483)) (node (node (lf 47832446984211) (lf 3178845) (lf 47832446984211) (lf 47832446984211)) (lf 33538661834773) (lf 1695823) (lf 16712016103)) (node (node (lf 6241624093) (lf 14227767313) (lf 6241624093) (lf 6241624093)) (lf 136901614297257) (lf 990910679573217476) (lf 16175194319)) (node (node (lf 125905692598437) (lf 116560715481146) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705591) (lf 68725718605909) (lf 8389492796))) (node (node (node (lf 1695919) (lf 3244321) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 15637995717) (lf 486444291670442020)) (node (node (lf 18143619768329) (lf 3309935) (lf 18143619768329) (lf 18143619768329)) (lf 103915996881045) (lf 13893198023) (lf 15906463915)) (node (node (lf 6375612447) (lf 17046683665) (lf 6375612447) (lf 6375612447)) (lf 33539064422427) (lf 122610110881991) (lf 62129856946257)) (node (node (lf 127005338443943) (lf 139652204838996) (lf 127005338443943) (lf 127005338443943)) (lf 17114325151) (lf 139103053766813) (lf 8523726942)))) (node (node (node (node (lf 172037) (lf 17249050873) (lf 172037) (lf 172037)) (node (lf 128104984289417) (lf 136354877866086) (lf 128104984289417) (lf 128104984289417)) (lf 17248526497) (lf 52232909938719)) (node (node (lf 3025491222364862709779) (lf 3277117) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11216124826914795126800) (lf 1486237360156401730) (lf 495453140528185382)) (node (node (lf 7969822186296669536392) (lf 16912449541) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107859607) (lf 5704933395) (lf 16175177933)) (node (node (lf 2214846489) (lf 119858042454056) (lf 2214846489) (lf 2214846489)) (lf 68723570860061) (lf 1117012018962530456) (lf 141303419347121))) (node (node (node (lf 368645) (lf 3211529) (lf 368645) (lf 368645)) (lf 12550791339) (lf 6644359235) (lf 1144036915530023070)) (node (node (lf 117110136316053) (lf 3227975) (lf 117110136316053) (lf 117110136316053)) (lf 3691405331) (lf 7315628109) (lf 66527500754985)) (node (node (lf 119859250954395) (lf 16912449543) (lf 119859250954395) (lf 119859250954395)) (lf 31339638497305) (lf 50583239802948) (lf 69826572574823)) (node (node (lf 55528357437477) (lf 138550545711156) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 120410684874907) (lf 141303956185305))) (node (node (node (lf 253959) (lf 3227925) (lf 253959) (lf 253959)) (lf 11879686309) (lf 47834057990211) (lf 1876069)) (node (node (lf 84023517546408279781031942) (lf 3342687) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 31339638464533) (lf 7449747535) (lf 16175145189)) (node (node (lf 14832345243) (lf 14630469649) (lf 14832345243) (lf 14832345243)) (lf 16711622837) (lf 990909030104334484) (lf 132507192058031)) (node (node (lf 1368103) (lf 126456320278586) (lf 1368103) (lf 1368103)) (lf 69823216672799) (lf 6241820749) (lf 141304224653533))) (node (node (node (lf 270353) (lf 3195173) (lf 270353) (lf 270353)) (lf 7449600047) (lf 14564335813) (lf 128108474179749)) (node (node (lf 2066179465188917542920) (lf 3219847) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 846776247694688404) (lf 16040714439) (lf 130857723052202)) (node (node (lf 4228112407) (lf 100065759117336) (lf 4228112407) (lf 4228112407)) (lf 279256166205571098) (lf 122609976533143) (lf 62129722695761)) (node (node (lf 15503646887) (lf 131955757547606) (lf 15503646887) (lf 15503646887)) (lf 140200551866543) (lf 995415378645057692) (lf 141304358887647)))) (node (node (node (node (lf 188423) (lf 3162371) (lf 188423) (lf 188423)) (node (lf 8560081976655523119240) (lf 138554572243056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 855787295642878112) (lf 69825364418591)) (node (node (lf 29139004465171) (lf 3244351) (lf 29139004465171) (lf 29139004465171)) (lf 132503030849705) (lf 14698537163) (lf 130857454854342)) (node (node (lf 32437539397651) (lf 10200743943) (lf 32437539397651) (lf 32437539397651)) (lf 855785096552530086) (lf 6107586627) (lf 15906676909)) (node (node (lf 10805829785) (lf 136350717116456) (lf 10805829785) (lf 10805829785)) (lf 11658900734477227950124) (lf 51133398212635) (lf 9445818464107210014896))) (node (node (node (lf 630829) (lf 3244301) (lf 630829) (lf 630829)) (lf 4094009387) (lf 46734412128323) (lf 6376005665)) (node (node (lf 116560313417877) (lf 3195211) (lf 116560313417877) (lf 116560313417877)) (lf 1482931) (lf 15906480331) (lf 66528037642281)) (node (node (lf 1946378261) (lf 11274616849) (lf 1946378261) (lf 1946378261)) (lf 12416639157) (lf 119311307530389) (lf 69826572574767)) (node (node (lf 10773348923201055662084) (lf 117659958689846) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 16980091053) (lf 990912328639266970) (lf 140754200363192))) (node (node (node (lf 647199) (lf 3227927) (lf 647199) (lf 647199)) (lf 15906218149) (lf 12027664488512300269574) (lf 59930162520133)) (node (node (lf 118209782210711) (lf 3178861) (lf 118209782210711) (lf 118209782210711)) (lf 270246767524986900) (lf 6375989319) (lf 15638241449)) (node (node (lf 12684861589) (lf 15435874321) (lf 12684861589) (lf 12684861589)) (lf 12416524441) (lf 52232641470487) (lf 16040911055)) (node (node (lf 56628540203047) (lf 139650460008506) (lf 56628540203047) (lf 56628540203047)) (lf 12819325111) (lf 8389369885) (lf 140754468831452))) (node (node (node (lf 1319057) (lf 3211559) (lf 1319057) (lf 1319057)) (lf 16040468655) (lf 15637979273) (lf 1062977070777794724)) (node (node (lf 252219172996677640) (lf 10200743941) (lf 252219172996677640) (lf 252219172996677640)) (lf 34638441930775) (lf 5436465229) (lf 68727060930661)) (node (node (lf 10805829783) (lf 119856968712216) (lf 10805829783) (lf 10805829783)) (lf 105015911276715) (lf 999917878962077846) (lf 4169459615997977296944)) (node (node (lf 26940786663461) (lf 125358956118106) (lf 26940786663461) (lf 26940786663461)) (lf 9371806279240076607646) (lf 1826911) (lf 140754603065566)))) (node (node (node (node (lf 9739988966106397196292) (lf 3227907) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 139654889193596) (lf 1400875) (lf 1400875)) (lf 1153025970560958624) (lf 122610245099679)) (node (node (lf 46731190542357) (lf 3178821) (lf 46731190542357) (lf 46731190542357)) (lf 16174686381) (lf 5167996997) (lf 1071984270166769830)) (node (node (lf 10404224882845128286226) (lf 12482723847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855784546461073558) (lf 14698586323) (lf 132507057823949)) (node (node (lf 1400997) (lf 102266661453876) (lf 1400997) (lf 1400997)) (lf 12685107381) (lf 414381199000682522) (lf 9445818463007429755056))) (node (node (node (lf 1679505) (lf 3162383) (lf 1679505) (lf 1679505)) (lf 7315267629) (lf 11953868503918561476612) (lf 6308986912)) (node (node (lf 30238650343447) (lf 3178833) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 14832738501) (lf 128108608659625)) (node (node (lf 4093911069) (lf 12214255633) (lf 4093911069) (lf 4093911069)) (lf 12416639145) (lf 121510599237829) (lf 13503584177088541343790)) (node (node (lf 12148121765) (lf 131953610063926) (lf 12148121765) (lf 12148121765)) (lf 9298010295745849426076) (lf 6241869901) (lf 1153058409375531192))) (node (node (node (lf 1433745) (lf 3244315) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 15503909063) (lf 59930162274341)) (node (node (lf 963870386419859607) (lf 3342701) (lf 963870386419859607) (lf 963870386419859607)) (lf 101716973740197) (lf 14027448523) (lf 16712016041)) (node (node (lf 1302559) (lf 16643981329) (lf 1302559) (lf 1302559)) (lf 9150418326558640242840) (lf 51682885648406) (lf 140203773452495)) (node (node (lf 11745435815) (lf 126458065109076) (lf 11745435815) (lf 11745435815)) (lf 12819292335) (lf 121510733455565) (lf 139104060407996))) (node (node (node (lf 1812111379) (lf 3195179) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 972891882010476680) (lf 1892455)) (node (node (lf 119307280507029) (lf 12482723845) (lf 119307280507029) (lf 119307280507029)) (lf 34638307581975) (lf 14027448525) (lf 68727060930605)) (node (node (lf 12819095707) (lf 136349643374616) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 119311441764505) (lf 141303419363565)) (node (node (lf 3837138962656239321096) (lf 138553095848026) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 17248542905) (lf 6376087583) (lf 140203706269886))))))
set_option maxRecDepth 524288 in
private def p2471332 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x137658d81ef09b9123e0f48b0f11f60aa4008800f03d2123a576caed162e23e2576cb1f054a0aa447d833906320f8c5768910963f0cfc576891107c60c641598b1d95d223ea58bc6af16350bf658b88f916361a8c35b86af1216242422f86970e5a1d2c17e4b1b802200341004b198c3e15e2576c8f311e21fac3f484db15d92c5e18082a5054e0ab447d88ff06960e7c515c1bb05d109961a5839f04ca0b4e48381c905d109963538a2a80630a84210400381d205a405c800304ca030c169803085fb1fa44884031817205a40018265018623f447c82fd054a073c01688f3000223c4587831f11f60aa447f811f00620fb442e84c712222074420805b04da1fa217ec0e90006099406188fd11f2073c05c82fc962b1d143fb4b07901e0c5636f87b685a723f447c81cf005a000447883c104d6076443b881d10ba047c1b4836305a623ec159833906292bb639d805a891f2c3c58942fd95d22c3c47d4265800623e40e780e902d202e4016800111e22bb41328903000623e407482fd091e24343518b06891f23e40e7848f0d46004400786ab0d4e242c48382a116022c4e16c88fa96230edc0234265800623e40e780e902d202e4016800111e20994576c8fd019e215440e885d023e2bb4587c2b306720c6a132c00301d205a405c82fd05fe0992586c6df160d2c2e40787b8961311342ba4b0786b22c162c087ba96070d4c3dd4b018696072410a4abf8e5e1fa2132c90311f2073c008800f04ca23fc55f890915f2241c16c88fb15ff0d2c57ec39f15e9099648188f9039e00440078265157e24241b582d9070a23ec1a58af915f72bd44834af98c8e28aa57ac1c911070adc17443678dba1b5c48586f7120d0996481802f11e623c4132836711062b12515c01300221992441c265005e00b40008a2b15ea220a57bc61d0af12bd62fd87eb12222b8e4028af294570b4c47d8265005e00b40008ae31456220e4418120945728ac579c90f15df17043e44a2b80220ed43ec86f50e262aac483400381d202e40018a2b018623f4579890d039e2bbc47f82b906860c6a579c6a3039e1adc357890b104a242243cc8eb10f128ae00181cf01d205a405c802d000223c448184dd121a28ac47e80cf1572215447d881d10ba2bac08f4ad3901e2af61a187b69457073c26e890d03aa2af2412c7430d311376357848f95a62422018c2b900620c7a001c0e9002200340018204806323d41f583e900d1000e12f84dd018623f40b480b9005a23cc00088f10006016c4208843103a208442e88790242077428881cf0bf2157434386850fce24441f1831f054a1e9a001c16915e6097c0b48031005e00b4479800300022b1c090885b10c22064412888711760a3c398848f14552bce12f802d000223c40ee887510ee206440e888710ba0484288860b0aba132c26c84d10fce166448885bb005e23cc14785c10ee6243c578c6f515bf20143eb44dd81d205a405c802d000223c456f80cf10a6215442b8819103a208442e884309ba0482577cab915db23ec575c2a915d3004400782d895cb0d0c3dc459788be2b0226ec90311e6004400688f115ca074c02d8205110e00bc479828f0bf61cc427c863b0b2e16f426e8901089a2b02573c447090d2b964818ae3839e2afc4844ae18d761ed256fc0b9039e07544848abf12052b7638987d8957f004c008800f08be2b0448085330f42199455f4adb8b0e1ed256cc4550aba136c3444ad7869e2b5640987b695a71a8c568c45f0d392b3e008800d04092b364218acb91d622ba562c05b158a2102564c4470cf52b1e288860b08aa1572562c81d10fe0882561c50b0a652b0628e857b0ae92afe48386bd0d390b4e008800f05a52af6559890895770ed4210488390c22094441822095730acc19e831a956f201455ac3b50fb12ace22f86c70d392ac6154838b05a92abe153832305b12ab625f80469557191c3314aa982b617cc25a84c30de12a9e37e86ff0071150e224854305de0ecc552c3b1008d2a3e25a8a8e954714742be8572954303941814a9f8cf219d42608721008d2a5e2778a96953b1d842778068953708c43794a998e861bca54bc28300d12a5640387f68457049c09482250456011c2488068952712dc2db4a91863e0c5c1a480da951f12dc3eb4a8d87e20fbc0344a8b8ea2200c3fb4a898192031c51f4a87812214c2542c1ab0cf52a0e1f886270ffd2a0604882d894ff0df40c385b294fb29b43ff4a7b87b60df253cc43b0cc129de061830294eb07541804a738186157a538c8050fb529be37287ef0fb129b6311862100d129ae40d800a94d3026c2984a51801606cc5284a678bca011a532c3af1491298e37686f304b212dc0234a6187ba0dea52fc5830ae929763ae875b00d1296e4208a598072295e40e883494ab205c0054a538016294601c881711da20ca527c6b10cc5293641f88ed117d292e41588c294931c6c38c8046948f125c31085b0948b0ad41cf837c94870f1c3f44a4188be15c251fc1d7147b002c02d881b11de210251dc84100b528e624284830972141251bc345022128d60f1869c946703542ba4a3183d21a72517c1bb05d928b6057854c9457115430084f909b928a64d486ab1355289e4ef86ab13c128965118a07141e1a9450a4a239446280c3558a0494471a9c3588a0c9443052c095805d008d) (ReplayFast.packedGroup 6 0x2e40088815172e1fac3f383c105fe0f1c39688ff073e2f0c47c8b1704022f0448486a30d2d2f0e1a582a1082d2f0658b845f12112e5e009800f0bee18d42fe8535120a24045c5c52116e315ec2b9482b80b620ac4244ab381722acc06188fd17162dc45cb4bbd87160db25b8cbbd16b22dc25dec3210f761a8c5de88fb065e23e436486d5177f242457c8906977b0c845a58ab905662eee1fe819d05d12e2e05c8ab3018623f45c588fb06862bec5d9caeb11fd2e2e55980c311fa02e45d9834301c62e2a5dcc5110bf2166a5dbc53512012ed61e08b62976723f440788090686243c4888afb0c0623fc5da8bb311f52ed60088ab0976720244888b4596d62c7a559c90301722d145594b7f86421ee25a2c58106421eec07186df11f20ca419788fd168a23ea559c9030b022aca5adc7a50a652ace5bf89030f6a2b945ad8ab311f92dfe4818581120602e4009800f101e243c5bf8813121620244888aa30a3a15d42fb845f173e24225d8c5f70c852ebe1d587de975b1c7c0234ba9876a1f6a5cfc72f0fcd00b639c87e68007000c05c802d018623f45cf8ba912192eae223867297532df419a833311f223ec0f08b0e974f1c8c3cf43fb91ea1a8c35586a710ba242c48383b107660fec28080470e3e1e7a5d2c72317052e8e5b1891117430f8c58f4b9f800600b406188fd01722e7c1e08b4b11f60d0c57d831911fe0a945d08b9716f92e86008800f101e243c1c582da973f00b406188fd000602e45be8b9f122220245cb4b9f96c600b25cec72f1737191c3444b998c8e1a325cbc32101c62e2c47d832f062a23e25c5c2b315722e2c0ce82e905da0ecc2c380b4972b2d644804b5d8c8e1cbc352868a95f70f5c5ae4aed83d21a62410c2b907da0df2016c00302d202e400088f115da0bcc06788571042210c0168afb11ea23cc4788b7d066a0ccc47c88fb161e07a40f28b1f12120f8c1f0891100d2131c02d8b938e761fa25c7c6250ebe1fda57dc3c115f60c841998319056623ea57dc00316f92b0e22f869690bb1a9c57d402d921a00b40b4800111e22bb417980cf10aa207442e81211206000c009800f16fa0c845c787b90afa2b0c4804b9184fe01a25c7c80f1012243c48885fd0b8218fa5c6c44d0d112e2e19e87b895db240c57688fc9713181c3218b87899e1f9a5adc011001a1a8c36f8b5a970b0d3c3dc4ab38b022aca576caed00062df41908329065a23e418a890c97071c940234b8186b21eea576c0030026003c5be8329064a0cb447c88fb121a203c4878aed16ff2ccc4804aed8afa2bb25bec00f001a03da5bdc6d90f692de6223867896ef110c2a34ab38f6a073c5598b7690b723b442d4b7792121b7c0ea88f896eb1fac26d87e896e718940344b5180b6048442082fd91de2172074c7f90ff6189c52e400382d202e4074800305fa030c5a84b6d85722db25a8c8fd03162d441e083e316c624425b8c58712012d9e37b86a515552d8e30187ea96a323f4008800f001a2d4458f88fb05ba0e1420d841d067e0a1c5af4b5191fa2d4408a8b6316ce23fa5b7c7e704de0f425b3c2b9063210241be4b6396ce243a5a8c11516a22d8c47d8ae9054a0aa447f8b6d874a0df25a8c02d11e60044007800111e2201440889111216180c3f587e704de1cd402d8841163e2d425b5c3c10fd52da62ae84d90fcd2d9e0088b1f156223ea5b2c7350fcd2d8e1da833708352d86150841e96bf07ec47c4b5d85720c625adc20111f12d66009800f16992d5e3ad87f6969b14242994b4b85660cf418c4b3d8c36125c2dc4b2991ea20143ed87d90bd217ac589c729008d0bf617e83c1120603a405c8011001e2cf458988fd06862d32589c3c1000603a408a8011001e0bec594890916262d2a599c5d10a692c4e008800f16aa23e45998b1296ab20245a9c6c906b21eda594c3c1022a00440078b29169724441e388ff148a2c4a594c809169623e4008800d165208025a5c35906292cf617e83c11206000c0748169017200b4008800f000223c45a58909167a23f40678b1f10aa2d4647d881d10ba047c1b482d8967b24341e0818b022a02e447a82fb167a23e458d86a30d6e242c22f86970e5a1d3c3a6874b00d224440c48b4f8bee1f9a5a5c90d0782000c07480b90022003c58b88f9169623f419f8b4d963e0c6447d82a505b12d2e0748003121a2c5c47c80b905f62cf6008800f167a2c4a5a4c5e90fad2cf61e08115167a24441e38b48967b0f040c58115167a241457983631693291447f4b3d91ea18740c48b3794ba1ffa579c34b03162b8c20d83b515e50bf648182fd121a000c0748169017200b400088f1166e23f40678855103a217459e811e968f15f43dd4b3d81c600440078b3d168b0d0c1598ab9163e067417482ed07660ff405a8b438afa1ee25a0c1e9167f0aec18d4b3d91f60aa416c4b3b8026003c5614b398afa1ed259bcb2511f62c3447c834f16361a8c5824b358bee1faa599c011001a08043518b3190122cbe1a787b6965b204c3da4b2b8a3a15d2594c6a30d5a242c4038b278b021ed2592c011001e2c8e15382d896431b7c5824b0387ba2912576c6df1605123e36f87b485fb240c00180e902d202e4016800111e20bf447e80cf10aa215c40e882110ba210c08f8aed091e242226ec5fd0fd5123e24784dd11f12c7e15983370631)) (q (ReplayFast.packedGroup 6 0x206464a861d0bdd329e0d88664994b1c3403d807910221e7a651c07b00f21e743e78798992b206401f803b0bde14842d28c95193e2502650c72d0fcd2e365c6847e993f0aec3d54c9592d217dc64a4c9d8dea198264dc45f12b1326622b8acd959a016a64bc2bd0f5532563f387eb0e5a0f1c54d894499272564648c07b00ea117c36385810909323e05082d8991b1a8c36986df12aa24e4645c647191307543454c87973e2562642c2a70f4d320e36387b4990301ec03c870d0f3d31fe03b807518fb03541a0811098cf01dc03a83210666319a63dc70d0fb131e603c807706422aea633c93501aa0442632c03f007617d240ccc6518ce31e4632858f01c625244a685f70b760adc15d8941127a142448a88f500d6157c2ae852f18a201f406484230146002c40b881910c6064c31f4c79929216ec15b8c191279319e63387aa98ef0acc3d54c6b822224d2632c949129a31ac28485f70b76018402e863118ca24d45398c51128202845d0893c982b01e403b8321065a3052632c07700ea31940854c75870a1f22639c1b105b931c6226847e98df02e46344c6b929217dc6354c6d8eaa1fe2635c0b9129a31a6284855e98cf00fc01d85a30bdd31960488c5098c701ec03c874518c31c343cd4c5f8e5a1e6262ec38505a9316e284852e98b31cb43444c57889a120262ac3431281314e1c287de98a314242984c4f831e190a60dc07900ea0c841968c1a989b07bc3504c4b83de1a72624c8030fb1311e03c80750d461ad410e8938988b180c3f34c43855a0c0a620c33d05660ba261fc3c1078e10741d28944987b144c52a4c3b80ee01d402e80af05da042415980e0987310d42a74c378dea1f7a61ac1d50d1930ce286850f14a5309648a88f500d6025404f8a5294d70c8418282a71849206e477881a903b207421d8a6a97631cb43b68bb10ffd30c652d805a985f030c2b04c2d81860c12615c2a7060530a603c8077064e3052613c09d05ad2d360508b4c984b0d2c49e4c23922a23d403580bb017e28fa610c6cb0d2d20ce4198038983f01e403b8321064e105c1eb8940983b0f7420e4c1b843607a44a04c198b0216344a68935182f14246094a559032295260acc111281304e050853098230f8c20f4c0f81420b5a59ec5211679303602d873d108e233447348b591da22d2605c4b308950c3e0ce830f05d92d2628f85b28e4720446058b110e462d22605c7db0fb217ac5d24c0985b20b6c1908c07870a1082602c33f03d2086a588c3b91621300e0f6869c98031d3c5ffc1ed0d312ff619f831697f72a3c24c4bf9897e112a5facbf10e4e1ca45fa4bf797e21c943918bf594ce011c5f9c3b90fb52fc63eb87d9076e299a5f7c17703061072533c5e714cd2fb63a885010f392fae1f187fa97d30ed41754be788ba1a5a595c57f16552f963a1869697c71b0c34c4b8382aa130c5c14be185421062592c32716492f7e140821a97bb2c9447e4bdb8a0e14ca5ecc1df04312f5e0f0831a97ab116c2bb4bd38dea19ca5e8c2b50f552f3e0e786a0979b07bc18d4bcb8bf218fa5e4c3c716c52f0e12a8046976f0d543dc4b7f8b1a2dfa5d1c3e306312e5e2c287ba956716343dd43fb8b1a1ee2001c0b91566243400180c311fa0fec19988fb163e0f045d14b8780b60f4444cc84511ca22625afc1cf0d1d2c5e0e486d10ce90fee00180c311fa2acc48680b9162e24441f18b1f11f60044007800d05b20b7407b82a5070a062c18c831f067e073c47c81fb04020a1c35b83fb08392c5e008800f163623ec16c8aeb054a23fc57d83d7067e0c7c47c81cf162e07bc4844b1b976a2c7a571c70d0fad0fee405890a85a717843ef400381722acc486890300060b4c47e8333002600440078aeb05b223fc15287a515f60f5c299833f063e240447c81cf15c62c6a169cab3121a0ccc59240039566243400188fd017223ec58f83e3122223d41f083df00d20acc19b831b07822d7c19a88f903d2242416983fb0fd22be4397890712162d860e486d110bb1c2c33a42d387fa217457c82d296bf000c47e80b911f6240c58f83e312220f04007800d0fd62e5c07b4b2990a623b44314ae38d5e2f32132c4cd170d000e05c8ab3121a23ec571832d00062d7c4888265121e0ed43ed85bb1652004c0078bc9176d2ca61da8013001e2f2c57c890716522eda579c34b16c10996006800f065a240c07b818b166624045e48bc304ca23e41e0834b08360e1457989050c3a1fea5e4cbcd120509960c5832d178609945e488f9121600c41c2839f06da23fa5afc8fb15c62d7a018c34b00612d7e006800f156624341968903017203dc0c58b5f172e1faa5afc011001a0f0417f83c711fe0e7c20e841b050e0d2c5af4bcb978623e41a5885c919723b44654ae39566243447d890301722b8c4878805076a24441968bca979b165c4844bcb801e003407b8b970fd60f041e388ff056a2f06118837a95c72acc486832d11f602e447a800f001a03dc0c58bc112222ccc480851d0af62b0422d857308be1fcc30e8627121224140348bc315c623e41c2834b052a105a599c013001e2cca5e4c32d0d562be44838bc311f20d2c0e48265178a23fc1b68bc7870a220a5e2c2b5073e0ba2132c32d178623e415287a3055a099447f4bc383aa2c5a5e0c8fb0fc600340078ab3121a0cb407b818b0f82) (ReplayFast.packedGroup 6 0x24f467a82a7128a0c0c65cc2bd07822f0264dcc630a4220642b94c8798c6148440c8573190e25a42dd881918c614842f089491a3e32e406a8571126a113464d872f0d121e8429887ab0142331a65cc941190e25a403c807700be017465c832106560c9c49c893d076a105c1fb81bb178932e64a080b918c614846748cb9060533a64a08c630a42333e1e38c97128932c602e80d8990f206463185211a3e15c42b980b9190e0354658894099730a943d54cb1900a1fec63c8ce8990f02e422689351a06250419688050fee1fec39687550782256418187a30d11318e01d803f0bde342c4a8881900f601dc03a85bb1a62318c4ae8c8712d232e44a685110bf2341449a855d0abe113405c8cb0997320646858cb91a02256265cc8191a1616ec4a88ccf12aa34c465c896118c6257464389690a3a15c422686b10c8e1a243968d3d900a1fda643c5fd190e19fc680894d0a2217f448a806b0fce1cdc39a863f0fd6059402d884311d622bc2ae85990856116269dc1b105b134e622684849a6f01ec03a80611a6b118c2424c6398c620446984c639a62254469a8c6312d134d62fe8c610fcd34ce67f8572997334c46678d0b103234cc69a89690fee1d544ac87b50d461ee44aa86df12720d3c65c4d359a1634c46998d3498ab01e403b83c1187e315420f4c6180f601e46304d3592a217f43dc834312821fac61fc07900ee30fa699c80f1a6300ec01f85f29a5f16ec66e4d2d821624d2695c07b00f21bd43a187989a33078c34c4ccf807600fc68c85f298cf333c63389409a530f0418b4d2785721eaa692c6d315cd348e408895c9a4310d42974d1f80f601d435186ab19361212573c07b00ea2b9a68ec72f1a2934663898d189a371af45d54d19807600fc2f784470cf6018401f819f09321bc268bc6cf175534562fe87e69a2714742b84d1183921afc33c4abb80f201dc1a78aba9a1f210c02d4c79864230a463c893c9a1b1d543fb4d0b92a200ec01f85ef0be616246854c618e5a3182685cd0b12d224d440c8d050af62532682c5110bf229cc6824d0b8b7615ec49a894d16c617f43f3826f0a222454035863f0c76063c132805b108223bc45b85990aba1274684c42b0915341e02d884511ca21a40c94d059a06250260dc335183624e2681c80517d5340628e8a4099ff02e41814cfd84620e0a67dc6f70cc1333603b807506aa162c6664cf7889a338605c8562954314445394819954220644b08ce112ca16ec67b83dd128a33d43e4893d070a0d3c67d4cf98b0e1ee267bcaa110322584404807900ee10741c28ce112ca16ec3e44a5b901201e403b83e30686107a40ccce112ca2a842dd8cf9103233f44a0481994b625346708965103224d455085f70b7601e403b8a73065a030c3d285110f921f141818951070a1bd41e085a519ed33f603c807707c60cdc6794cef99de24e267dc07900ee105c3f98420903333e440c807700ea02bc1a68589022533e655085bb19c2259449e8cf5128a0f7452d807900ee018402e862b0b4a1f143e486f5070a33de20e87ef0dd532c6658810a99eb0e2c3e44cf398ea105a678c0b90abd33be602895899db147c3d54ce380f601e46714ceb8dba24e2674c3c107ba310c4a247cb87161f2a673c6f50e8a1e6a672c6c30d9e2564323895499c71d143ce4ce194b62064030805d0bc218aa66fc06100ba18c2665c07b00f2332a61ac6471869337637b87c499b7017407e80d899b31d8c3754c938d46324c3dd4cd7856a0df2649c81306b2257449c86ad1925296e52d8aa180c2017431785a5154225944b485f70b761f9c3e2872d19ab1bd43754cd38f9233461e08385082d333e03b807506420c9c196893d126a15fc666c0af0225332e3cf8cc98dea1f12603c07900ee301c3e44cc7856624f265fc3d7128932de1a187ba95432064030805d0bc218ba52dc03b007e18742f988190bee16ec03c8077197e258452d8c11128232dc49a832d100a108420f8385076a0f0449e82a70c7e2a8416b4cb7903215ec03d807700ea0444089856f1963151423f4c1180f201dc4028c1094b7206428e8cb1193e296a658ccb112ba16ec40c803b007e18742f98cbf12c217dc03d80750af6121c2428435088e113422f895512b2288c32386890cc230263b3863a94b720642bd85bb0bee32c44ae8819007600fc30e85f3197e250428e8cc7126a18ec31f880509f213ec0c8818f19921134233845f0a9a024452d86d7196e0d7a52dc9590d46245447a807900ee01ac4aa86e10c8e0d2c346893d03ae0a9c604805b0366296a664c05d01b22b02663ccb1103200ec01f861d0be632fc19089410a3a01e403b8061198e2b0405c84990f560a940d383030de20f043e787d50839331e190894100f201dc03a856f08be042c4ac8091015e24f415382d7070a331c36b893903aa201420e83c10601331e1ab86e0997f20042be87b5197e1b7c49c4cbf900215f43da8c91197e1b4c4aa4cbf92b220043da86a30f7232fc65cc93d0c8e0c844008343128207541538cb8998b0a9c16a4cc3822a166a660c2b906f532fe4008b84997b1bd43ec4cbb87821fe2655c091195532e6180868b07821cb43fc4cb7903232d628e8cb3856e1eaa658c03b007e18742f98caf9006318a656c0d5165532ae21a854c995306c45554c95886a11fa40cc03f0076))) (q (q (ReplayFast.packedGroup 6 0x368e36f87ba9b431fe43fd84f1030a01a26cfc6d70ce5367628889da9b371e842b04d9985720cfc6cbc1e1062d365627a84849b27252420f841710220e141d183a113ca1f1c02386f51b23140c3cc4d8f975a1e7a6c6c4450ce5362e1c1837b029a298a6c4c321064e26846c3c39f082d361638986ec9b071bd43764bad8e422eb26c0c6f70ee61dd455584f9047635fe146805b1996221a6bdc80513ca202c4f0872d128e24843518d7b13161b2c36b89df13ba191c37b86630cc21a243b987750846132c11d828d08ae221c6bec8ed115535ee0ea8d798eaa277a6bbc6630cd2192421f4d758c8e1cbc3454d7383d20c5a6b8c2ad078e0db26b7c1ef063d35b628f85e10fb62d246b5c5b104b2053454780469ad3117434e4d0b8bae342c3e44d67879e185c3f54d658bd617a40234d638c02190c6b0c4cb0ab9357e20483fd062d3576353868c9ab70bb41748157016935661f080d10631355e0de86749aab201c6a84d538ea60fbc3fc4d518b022dea6a7c2a9054e26ca68fc51d0afa152a546c069151a347a6a4c3f51a3f189c3fd4ccb91da20fa640c58713f931e63aa83dd0ffd30fe4ac87b312ca25542dd87c511c31bdc4ae86c31a55219e47688e08f6725543d988190b52318c08185e1129214242a9807b00ea16ec2978867086a24d42c7847f089a15842ae80c30c06347c4a0486792b2040c63185e1129214242dd852f087614c44338603187e25a2433c0e3122a01ac2ae855f0c7618fc2658163027a116445788eb10ce064a61fcc6310321d543fb87cf0dd6169c6a147b38206318c2f089490a12154c2d4896112aa245403588f50b761a9c32387b30b1e038c61f852f087614c43448ad90d1a15842ae826d151201f43028c6180b6032c42288e510b130fe2268c630bc216a408185530b761ecc2c7867f1292142403d807700ea31844b486030a5e157c21a80b9090214c4048810906820d5c4a08c3f0dc131864b0867f00f601e403b8075100a2a442988caf0a5e024421a84810dc20d5c210841f021230441da83c101722504615893c98330aa416a4a91900a31e23d9c9490cfe14242a9807b00ea018429784350f5f118c23f45a98f6625742d48959152231840818c630f5e178440c85bb12aa1a943238949007e32044b488011832112c6a0868899031424301855d1a423502548cc61020616a42a9807b00ea01845484c618206318c3d785e1129216ec6308801157624f460b858d126931862d489590f6625744b4872f188a040a603c8010fed1ece3d7880d0db232023d7cc6112ba25942dd8d4919961ecc3d78c06999725944098cca9a9b201c3da4d4998c2257408185a90aa6319636c8d3698c316a44ac881918ca1cbc6308c189a4b073c3464c65820616a44ac896518ca34942a98d47199a255432386f71a9235046a5c4350cc1296e52d89689a9316a44ac8647020634942a986891a8f1a8c69b4d4180f601d46384d358d4a1982692c58718c93186404896898331cb439787f712d12a463698d348b5320646928c6118c6349460c87a90b4e16a46a089450206154c02e89690c062f243f58941078207bc5484d4184621bc43ea83809833318c69285e11a821b1c2dd87ab129200fc22582b7127a01ec03a8c19090d34966318103007600fc2fa851f0f560af415d8945128234945e489689a831b1c63181030b7635044b285e10e2625246a2c6730a1234826a0c03b007e1f0466685f49a4b206467fc75519fd33362c38d2498c320046864103929a040c4b0858118c625342908c9f1032318c4a6810312c23184290857300ba203c3dc835b01b12abe0d88aae98c331840818961129a00ec01f857d0be931864b285bb18c224f466682bd19ea2512680c8090f7133366318c9b129931866318c650206258440c894d0a4215cc630805d199a036267fc8090fed333e4098b8499271e942984c61929a040c4b08c630a42206401d803f0bea15f42b8857d06861ee44098c9314b625a4648895d089a25645ce8d2512a9040e4a6810318c1331e2bd8d0098c325942dd8d4112d21f241c287c50dea333c631852118c2331c49e4c6180f201dc19b8417078231843f4479b80f601e403b87c50f921bd41c2879b0e5a32c43f44ce5878233fa667c9411a8225a46318521199e3392685c13f0c7d33966a0896912ca318c29085bb0f8a1fa4651c6f518c31cb46a14c3f92d2204461f8c60820725346858c8712ba35044b48c630a42206465185710af2040c4088c6192d231843f44ca398c6321c4ae85211a8a328c3968ca512b211343518ce50d11328e4ac844d19461a8c6a187cf0e3a31845cd89549a87350c3d54d4598c614843d5870d0e86350e0d386ec9a17342c4a64d41990e25743a28819190e2574674c80b0fed321e674857b190d32c61e0841c82070f044a0807900ee0f1c4a283a5082e040c6584ce999d2206463185210af2342c643805d0b060362674c45f19d134fe02e803b025533a66318c651292321c29088190b762564355844d0b0624d469f87a1182633a269fc6890e5a1cbc69e89689a63028429a4d1f9a0625a2685cc631a0b148464f4c9b8a421eaa643cc630a4216ec6438c9b1a0a31dc49e4d058a422594663ccf51a4e251264dcc8712ca318c2dd8c9b0a422504663832719d332cc49e4cc7817225043e483851966) (ReplayFast.packedGroup 6 0x114c2fb84fb0c7e10fc2eb85c11146276c4758a6d106e09e401c837b03660ad44d040df9b3226d406f8afd13420a9c36b80b90cee154c06e80231566278c1938305039e379206fc0df081a19dc2a98d991bae038206fc9dd041e19dc2a98d8101be279c6cc86770aa6083c6fc89e11b2631126fccd990cee154c6fd83a51bf2105a06fc9dd1b32204c40789e113ca1bdc55980df02ee2a326c9c72d1b2637e60bb80e09b03277410780b91b3219dc2a9880b100a27844f286f71bf2277c70286630356360410e4e058f42157c2fb8e038eaa1ffa6fccd990cee154c4ee880b13c220144f286f71bf2360601180dc841f19dc2a986cb0dba277c4f08d81041e37fc4f38d99100a279407086f7030a36fc700c72d0ffd360636f89e30d96277c32386dd13c202e46cc89b50cee154c1b081f5128e248470089e7100a279437b866303562f144d082a7064e0c1418181cf03ae084c01180df02be22646c04e018dba278436589df0cee37fe3978c449bf3154c6df872d0ffe06140704df7969e15e26e6c949060a02e42bc8dcd169e279a33bc9d90cee37d64ef8df388be1b2c51a4df18e5a1a5a6e6c7ef16e5372634e8db5839e0c126d8c485090612e42254a8d9bc2105a51cc0231ba119de4ec8d99136a07d44a389011242252451c8db50c9e1b5c57e8b051342278c15383270cee2a344f38bdf0832106c14382a10536278439787750ef61bd427a8db112e636ec3ec89e49b770c9c39782a70fd20f3c1e68df09b631b5c2c18023033236c42434bdf92920e141d283a307420b546fb89e4951b1fe43fd8dbb0c4a008c546829517bd19de36b8b051292372414382a1053610344f0867713ce1cbc3ba86f51be6205233bc2a113c2103414a86d71292373437a8ddf16e61fbc2bc857308ca06f433b4dc98dae2bf44d08d99136a0a9c58289e3064e37244a48df91bea27846ea838507460e8416a8bad008e06ac6fec4450ced37d658289491bea37ee3b288149bf31b5c58289e31b3226d457e89a1064e0a9c4a4880513ca37541c283a307420b546fbc047035611143e38dd38dea19da44cc7310e66016c44c83d29b93160c011810f0222024420a82d9035608726dac9d9129227746e48db51b76279c6e989e105421b7420c8de3870a0e941d183a113ca011c28187c70dea1e7a6e9c72f1ba627941d28419050e32f43ba4dc39b660df26ddc7f90ff613c43138a8d052a10646f1841e9b6b37244ec8db51b8636ec4f38df713c20a844f0881113ca25246ea83850746103c1d087c9008e364c2dd85c10e5a276c5a78521092a16c2526c4fd149a016a6fbc9dd0c8e25243978d75039e37dc143829b081a1dd437a86f71be627926fbc9dd129208540d586630dee27946fac3a51ba936ee4ee86471292202c40289e113ca1bdc33181ab1b9a08540e78dbb0d15373614382950eea1cb45b9ca8316e61ffa6e1cdc31b9937ce3ef8a671bdb34544ed4ddf8f522f026eac2bd1bbd373636e8dd51b99379e15e8bc09b871b744f089dd100a279437b8dc3057a20144f289491bbe37861c287c69bbf0df46d984169b87083c6e14dc7856a0dea6e1c6f71b8528e66cc89b513b207d44a38901124202e46e3864f0dae2bf44d082a71472279c58289e31bc20c9c1818305079e0f340e78de712e6377c4f28ded050e37c415089e09be31cbc3ba877b0dfe099402d884111de37be41a886f154e06dc04e82d89bdb106410a8deb870a37a60d582d49bcf1b5c0118de5837a08626f0c6d71b3226d457e89a1054e02e46f28973064a0c140e78de09bcb2bf44d086d70b06008c3dd89e3064e0a9c18281cf0436086420a81ab1502044a51cc6d7129228e43fc87fb0c4e189454682950502106420f821b074604040cd4a399b3226d457e89a1054e1b5c05c88091016278c1938305039e28e46f0cb371bbb03646ebc17d1b9f0af41be4b37870a10346ed4a399292034c2c18023166e18942b78a389b8f36644da894913ba191c6da89e31b8e279c6eb8dcf12e60cb46ef89e51bc227841508ddd083205dc6f1c3a3033537863978dd29bbf0e946ec841a9ba71bdc3ba87c7050e0e1420c4dcf9bae27746e389e713b2034c0118ddf13ca373c6e94ddf8046160c4a483a50832106c14a829b033201a4023845b09fe11fc5fc84c10fb9373e37b8dce9baf36644da89dd1b6a278c6e389e70c8e37244b9832d1bae27846ec8ddd8dba0a846cc89b51b26105c3968385073e1a2c3f489a1039e0be46edc2d5035608526ecc17701b1375e4f38d99136a191c3b2872f1aea1fa417c8dd71baa27926ebc3a51b32252406c817d030a05dc3d387e7082e141c2fe829b13b6299c2d94dd58f8220526e4c0231b92374e4f082a10dba374610e819d0435373e3978dbe9b9327746e38dc91b9b27946e5c2bd074a2f026e4c9e70e5e008c37b8dbe9b8f27644a480e91b3226d432389d9101620144f089e50dee198c0d58dc50e5a1dd4345828704be073c6bd82149b8b36e43ff4dc39b7636fe32386630eea1a2c0d58dbe9b8318743ff4dbf850e36f60e782129b7320144f2880b1b7227826ddc72d0ffe36e630e89db1b6f170466e4db5964227626d9c1750292066a6d8c445008d366e6cd86889b5f19843b98dad886a13d423f4dab8eea06ac14382129b531b6c3db4da78daa1eda6d2c6f70f8d)) (q (ReplayFast.packedGroup 6 0x295c4444843839e030c396884313ce1a7e3f28563089a1a1c34f4843928e240440588050ffe27844f285f70dee29cc3d08d7a906b084406f83211b3226d41a589a108220a9c4a3892113b220d44f0880b1022279c4f28a7d0fd21f9c68a83cd079e17dc30389db00b6148442188eb115e36244ef845f0af202e46e44d898c8e1a243d3842d08ad29f63968a7d0e5a251c48089211292191c39c873b0f4e35ec37a87010e061e6428185010dda08bc1148069008e057c0998c309af71f1c3e2866107260e442ea84271a7300e421f8837114723ac451483593b2084406f8359081220d44f38afd1bf608ae68a89db0a42252459b8229169e299c2d8822b0b652cde15e837a95fb1cb43978a7d9586277a41ac3211b3226d41a589a1054e07d44a38901100a279437b8dc50e5a1f1c3ba877307260e4427d8039106a23bc444828d0cef098412f83008423037c19083591b3226d41a589a1054e0d5c4b983610d961b7410889df13c2191c33b80c3060a0c0c53e89e7173a1cbc3f385550f4d29f62a98647128e24843f188051bb627942c78d9b0dee11346d746778dba278436589df01be3664204835713b219dc4f38b9d0e5e113468a89db0a422d3c6ee85788cef276436589df0c8e36644da89490cee2dcc396868b03ae35ea33bc9d90d96277c3238d99136a09746dc87ff0e5a35ec34540df9b3226d453e8afd134236244b98325054e1b5c06f86771b4e278c59b8bb103162f7c20d4b379b1225cc33b8a7d01be36644da8afd13420c9406182a70dae0c141818b37054227841438d931b4e154c2c78d38966f36644da8a7d15fa26846c48973064a19dc36b80df0832107c1c2818b166e2ec46d389e29b430e141bd4d8981be008c6cc89b514fa2bf44d082a70dae19dc4a48da713c60c9c6d082a1052a0a6c4f08d891c0e06640cb804700d2111427f848108ba13bc4ef87f91b01381e20d82071c0b0e146fcc09105ad368620c8deb0439228647788a09aeb0e943ec4a7d93ba037c6cc89b50cee29f44b980c31aea0a1c150829513c236844ef86cb18da364a6f4c3050f4a15826d0cd991b4226d26bacd99136a19dc53e89730186037c20c841f070a0e7c0c589a1054e0c9418a89e305aa0c145d881ab1b7929f64ee80df1b3226d433b8d75050e0a8414a89e11b1236844ef86cb14fa106c103839f074602da6d0c6471b02251c480892112921fe43fd872d0bee29b43bd868b0d12276c27c84530a222a242af4d8981be19dc4a480b91b42279c6228d890e5e1b2c4ef4dd58b1a1ef26bac02313ba037c6cc89b50cee0d844a3892108320e141cf89a1054e2a9c4f1832705aa06ac10e82130d961b740e789df13c20c146ba83010c8e032444c868a954f1b7c559420f8e5a1f941074a4b829602da107c563089a1a6a103c0230211037e06f8d99136a19dc10782a1082a10344f08a4b13ba1b5c1038aa713ce37544b980c31b11375657e89a11b3226d44f183271ba92a9e6cc89b50cee037c1078a4b13ba103410389e30aa62bf44d08327054e0a844f08415050e0d844a3890112421f8c40289e51baa25cc2c780c3060a0c0c1358d39176206440c783d3112a226c47788cd106a211c553805b0eea133c3be4d39839e1f8c36b8361128e248469c8de593be1d5434c4d399bb61dec6cd84f51a71376e44c868702e6158a6eac9b513420a9c36b80230212024416c81ab043236d60d281a306f5081e15089e1082a20246da89e712e6081c36b8dff1baa277a6ebc72d1889364e4f38d89988a1cbc6eb89de949719dc1078d930542278414a82871496279c6c481cf1aea078c4ef4dd78c0631142b1872d089a1a5a6c4ca4b13ce180c6c489df19421a626eacc450e5a1a62103c0c3039e081c5e289a1054e36fe19283049b6b008c2c681109b27083c15089e1052a0a1c33b86cb13be36266c08a4b929220144f286f70eea1cb43ff8a6d13b621262e087c4841f36644da8677041e1b5c57e89a1054e21241c2840f14960a9c36b87bb0b1a25cc06183251b6a0a9c6ed4b37854e37a410e48499b3226d41078afd13420a9c36b8677128e24044a48417031621244f183271762087410d81ab038e073c16a82d9060a050c06180c712e6029c0cc884f008e23ac24d883700720e444f288050e4e279c3ef86030b7618fa424c2a70dae1eec2c6897301860c9418281cf0436007407a469f8d3e277a107cd99136a19dc4ee8d93041e0e141cf83a5081e26844f282a71092292e4f18d8905aa2cdc0d581cf043a0c1401188ab818625ca424c9dd102636944f0420f93ba364c6cc89b50cee251c4908417031636fc4f18bb1043a086c0d5820f13ce22ac4f0881113ca31143018b891ace2d8c13786430c7e016c2ea8849149613f2455c1cf031607d44a38901124235d44ef81e714fa25cc061832d01ea0c1401087a30f4a20b4332855f0ac223b430a84231156116253ec949032e01a422e87570d2d083e4a4880b100a27844f2820f0dee277c0f387c50b821d5453e89da9b7f27746c98949156637526c9c6dd13c2364c1c283a51b4a27926c9cd99136a19dc36f89e30dba278436589df082e062c5d8820f1b0337fc4f3420f882e062c402820f13c92ec600e802312e6030c19680f4841f1bdc55581ab0c8e19844a389011292084c6df81cf0e5a2ec434687ff0efa) (q (ReplayFast.packedGroup 6 0x213a418c8eb10611936477864c916f23bc46c489391de22da43fc8ef10fd21be477886e909b23bc426487d91da224a43ac8ed10f9214e4768874908f23b4429464d91a21932422c8d30c9920f646a864c8a37231428d405b908e016a41cc84500b500e641e8038906f20dc01c4829907200e2005c8290015209e413800a9047208c005481f903e002a44cc72f11312a2600b8a88947f006451f4b8380ee2e0a5fbc81117ed35763238d5c98cb161c632430f85760c3a6b7c2bb1add35661a08d5899531aa46544c29864230a2066c01701990a3e038828e852301c4148419380de064a053c00f014d02a600780a8851b01c414641b5802206d20dbc011036d033e00b80ce8197005c06541db8032076a0ecc01903b1077600c81dc88af006c22b445980361162220c013088110fe009843e803f003400f44fd80e613f2010c00d0041029600780a49c5b1b4c5824d75901e35d2715c34f17892aee4078aba8a0b01ec28242a380f20a8a0cdc077033536ce03b8db29c5317e42888a730b1a25ca713c2b91ae5387e4088e1e9c4b008c0884e23892e1bc2710c4610d4136a61ac8da89c3f0e945c184209c3b125c3754e1b89e2138c3ce4e19839e0c0270bc4970eae1baa06fc0df07ba279c4a483d907b601a41e087e916c61fac39689d90bfa276c24b8b3d06f21bca6fdc49709e537de29085709beb0f043f44d8f864a29da06fcd8f1bea279c6fb80df0d4621046fd4e13879a1fa26facd8f0eaa37d2703c0230225363e06f86a31292277c7038e1307460e840238e1713c6289c35382a10a06363c4ee4e178d460d6470b89e10542140c387879e9c2f1a946d389dc9c27381c4ef8df501be1a8c4a48e1313c6289c35382a113ba10641ab841d1b660dfc3728d569c270d6420c82a11c25381e06f8e0713c6289c4ef86a713ba37d43bf86a31aad385637286749beb25246fa4e1393c2037c4ef8a270d4a278c4ee8e1186b2369a707c60d13b538360e386749c171bd4704c2310dd9381e40489e706b237dc06f86a3160a37ee62289d89bef25243968df5857a37be1188d8a9bcb052420d420f839e083a6f1c8e70e79377e38a8dfc9bbb1c5437584b30ce5376e0c0837c9b9b14444ec4b838fb22e0c3ed4dc98e1e1c440234dc594921f626e1c22906f536fe0a287c89b7711842794ccb9996016a6dcc4f50c8536be2eb8d9987261f226cac26f04da0c026c9c3cf1b1318243f54d7b838e08a412d4c0987261f245efc14505ad2ec653987a5060920ee01c88cd10752dce3068afd8a22157253ec7a10cc1297637a867a914f17044ed48178f2e12f43ce422b82f6107a108c2a7018636fa091c0b9060903a636a87ba81bf037c1ab8973069626846cc89b5054e048c0fa832101d2279c11580c306060c140e786030fce08444ef86cb041d08ae4ec8df501be0d5c091822b13c20a8436e8816912f10b43444817902e25246f148179292205a421c7c713c920d632389dc8457276442181f51b3226d406f832106b2278c1ab834b1342048c153883512e603a44f389d9054e08ac68a8a5d0a42276a41ac385074a27943e386f713ba1b5c5ef422b83ae25cc07489e71a2a276c4a389011242252411589dd17ea27946dd8287102f0af441a422b93b2251c4808647173a205c11589e4902f1bdc3e386610722108c40b484383ea36644da80df06420d5c4b9834b1342048c07489e7054e1cb410889df107f117c61042118e5a251c480872f13c20a8436e87970dea1c2c38689dd13ca191c6bd87a681d30a9c07480c3060a0844181481b9036002a41acdc30839205e3ba8773051a1294445843f0d3f233445342118186251c480892112921fe43fd85f714e6158c28985150a22276c536876113be11540058a3f102e059447680f5105a0082074c94901d22762091cd99136a037c1a589a1054e0d5c4b983210422277436b812301860c14181883513ce31140e7872d0d3d20d606f83211b3226d41ac89e306962684153835712e6048c0618303060a154c10889dd06c2202c40289e113ca163c41a82a701860c140e789dd0dae379415380c306060c1413589dd0dae07d44a389011242366c226845308aa20fc5398515147e05945d88d950c8520fe3f18947120218141e98897112a23bc53e4835901627843f181cf0dae251c490872d1bb61a644ef412381be0d5c4b98d99136a0d2c4d0841108120c8410889dd0dae276409182a703ea251c48089211086277c41a89e71a2a1f9c3f489db0c12181c1e6852100b6297441f82ff11da20b401080f3012628fc3258689085a1e9a52ec3050d1e02e42268df6906b202c40289e1106a2792421c6d71083117c51a4835854e251c4808921129220d40e781d71086225c37f8a5d02be29f447788411112016c14684f90ef529f637f8dee912f251c4808a7c908725245b9822f050920d63f1836112022484182868b06021a3c0b780bb0c961134005881f1bbe23ac6e6889704ba0f4a091c83513ce2bf44f0872d12921c2c37682290f3208bc2818501008e01a40918dce906b1cb440588050ffe27844f285f70c3a276c2e08c090f89084606f83211b3226d41a589a1054e0d5c4b981f5042220d40618305060609ac4218d89188a279a6c4c9471202202c40289e113ca1bdc53ec7750ee61f1c27d83930722295e14688af8072) (ReplayFast.packedGroup 6 0x3b4c4ed89d90a220f8c4da8a7312e60d6c71487b89af3191c6bc4ed39da626344f48eb313453b4e2848ed3134a27fc1548ed9980e1e9c323875513f13b4e2848ebb135e301c76987a7055a340c4ce4ed38c8e1d544d44eaf9d5e3b4a76bcb3b0b7a14c42cc852f00fa10ac24f801b1d453b5615487a69da73a343f589d69d5f3a3475787eb13cd3abe7468eaf0fd627d2768c35b0f713abe75787eb14013abe75787eb14153abe75d87eb1361132626487fb1d1a3abc4e388ff123e27344cf89cb139216f42858ecf8a5e31442cd843b0146026c7664e9d9d3a047a766c55f02d2047c40f885e9d73058c0428135023d3abe7468eaf1342269c47d891b134a268c2de850b0a5e166c2cc843d087604742ae8ea389a23a8a75bc6471d6d3abe1548e8d1d5e27744ec89e513b6144448089490f4e191c3248ecb0b76166c2cc811d1d713b2e3eb87db1d930ee45244eaf85523a347578907124e27ac4fb8ec78b7a14443d3852f18a21664214809b093e3b162208a55113d3b0e1e48ea49d830f246304eb190ae343a757c2a91d5e142c760893711f224642de87a70a5e191c32d89931d623ab2760ce8d1d763aca758c3211d612ca60b18119023a064c59480ca9d7f064c75ec82910d13aee2de850b05521e9c59d8c510b32191c324809b1d733adc2ae48bb8326122c45d88689d6f006c2688eb588b2002c4594eb38362142c491894b12060aa43d38ead0c8e0c844f68eb18d8e1eda757c98f13d23abc190832f07f625da757c5090362253c49289051d5b0aa43d382d918321924051809b070e29544198eab8b9e3aa621e852e9d47122c40f88b89d37191c3d344c98ff6132274cc9a50bf2268a749c9db0bf22762264ce8d1d5213244f18997140e27f44d689d3055206c44af892d1cda3a8c1908341191e25fa264cea91d1a3a4c4e3891f1286267c4e589c90b7a142c68a8c510b3616642af87eb0c76028c04d84c89d273aa47468e931d320c841a087eb0fce0f2c1e48e9b05522bac7558991131624dc48c898d131e144474f4eab8fce3aac4ee89471242276c4ec8973036214442ae82d90f4e1364049864914793aae75580a105b206c44f589f70b7a3142755c91712663a944bb4ea99d1a287450589111262259c4cd89d713ea279c50089b1036214442de8331055214bc21e843b0a620b542cd807f026e0e1c5294e999d32278c4cb892d12be281c4fe89d31d4626b2753c86303253a8e2de81b10fd60f2c1e48ea3065e3a9628585bd0c7618fc132883910d2064c09a859a9d4718fc0c5841b1d430e1460c4e999d32271c48f8943139627242de850b1a2a14c42cd85990abe1fac31d863f027a01fc264c169023e13241378e9d85fa28ea74cce991d3a26444c58985131a263c1548511123223e449b87eb07960f2474fc5bd0f4e14c42cd85990c9218ec03f84c914793a7619889a1134a16f42858d150b361fac08d83c91d353a663f587e707960f2474d8aeb1d32262c49b8919131a263c288855d0b7a16642af84d90a5e14c4212807d14793a6e4d0891b127626944d185bd0a161574298863f0b36157c26c813d00fe039451d884d01493a663f583c907961f9c1548e9913ba249c4a989eb13ee14442ae85bd0f4e166426c863b0862127451d889309153a6657582a90fd60f241e586b503620b541c28389070e106c20c818b050e07f410281cf003201b418e80b91d2e276c4ec85110abd3a5e31f8b890b9e30c274ace9506560cc44ce4e95930a0c9c4c34e939cc21fac4da89b7130e26744dd89b90a120cc415481b10b7a0b54748c3630b353a367468e8f8bfa180c4f44e8d93ea17e45004e8b855a0c02744c5c113f93a1e27184ed09093a16486892d12be28544bf863f0c7606440c78e8389f613e46184e8181620ecc1754e7f8186158a733ce67130539f673e8987066a25ba73ec32d065625aa73dc5c1140139e650586b5133539de0bd819a9ceb2eb40238e73889219ea738c27d050206a2737c1ed0d4139b64e089d31cc22872735c2311b921bb2734cdc90dd5399e4b88e6112dd399627684629cc706040954e61878e1faa61aca0b1336284c61a89c49cbf13c43b1862d80c618c2314c62d00ca18a272ec1850ae9396e3c2878b0dd539660c280da9caf110c23f4e558d661adc5034e53856e0baa728c54d0a9612fc2f9815508ee044a727c961008d04c6056813102b939362e089f69c9726ec5ce899c9c9325dc06189b89c87069c24c86f291a7234c72187c49c8f39142f985469c8b15340ac854691df20642ef88ee9c871f1c1c585c1134939061518253048e1bb271fc0af021938f667a87c50dee269a71dc69908d61a8271cc7a70d1a38de2ac83049c6b1bac46a872a9c671eac2a582a501220b5c15d899c9c631bb4717c19f0cf52e760d88ab096db147c2a6854b097e23be2d285e311aa011a469c8d30f8923b62c388eb8d8e1eea472c58711b31b4c3dd48d58dd6093437948d38b82272a468c1af155523363528b9c918b1a9c57c489d87ae2db200fc06d003d00860368020803f005400f4021802a008201cc89d0071002e44e800a90d72274435405b919a016a413c8cd104d20e6472883890532394414482391ca208a45dc8e5117522c647288b0914b2394452484591d6211240fc8eb103d21c6475887090af23ac42b484f91d6))))) (q (q (q (ReplayFast.packedGroup 6 0x2a3c731ce630b6d3c7628f85e11d3f161c2a54bfb870a15f468f87b901220c8416b44c997f613244d889a111f6246c49d89af134a3a7c4d389a50bfa3c7274fc5bd0a1617f42cd87eb02360f241b48e9e9ccf192c51e48bb8b8a3aa2264cbfb099222ec488893112ce266c50f89e71402142c2de8e67143a0cc42978edd14163d6c60c838515b93d6e21a8f1b83563bb6389867a9dbb06c47564e6793ce16f42858c131da2260a45dcbfb09923bb473388bb0bfa182430389db120a24944a789ff1dba27dc7ad8a3b1a1e332c4318f1b1ebe3d9c609852f0a62028c52c84a51e713d9e2e985cf14b13d7e1988f2785523c9a78dc9db124a2414286850f103d22ee7768f5f0fce22ec76e89f71e3627fa76ec3310f5a0aa40d886b51dba3d9616c8f638f4214ac33248bb8fd60f241e58ed70a1616f47a88ea50b3214bc298863f000e014c24f80a311753d7e77689db13ca1fac3f38f1b1ebe27727b0c5bf14b13d7e4a4833103621ad460c838506c63b2c3ec85bb0dea166c77ec7a10cc5399e73385fd13b627f477e89f70b021ed43dc86bb0d9a0d0c4fc89fb13723d763978a429eb70f2478d87e89eb306b46194f578da61ed27aac2a91ea93bf62fe82a91dfa06c47aac32f191d3bce22688cc9ccf398473389fd1de626e2733c7eb07820d8473389e31cda3d444bf8f5381aa0d0479ec2bb0631399e1b08f3d0a1616f47334f518b7a3d3e2858c129ccf16043dc8c1315ca0d6c7334f3d9cc226d4779c3431de53c5e3698b269e1714342878a549dfb25dc768c5851da13bce2c087b89ddb0aa44cc898b131e17f43f3872d1dda3c5c4c84eed8bfa1fac1e483cb0a16246447c89371d3d3b3e06a810c97f72fec7794cbd8a32207a5fdcf3d17f613247768ecf1e163bf40d8833105521ad416a851d0fd60d8c65e89ff1e9b15ec7a24f4b8362191c654802d1e93199451d84ad14b13d1616c80910a9632ac2dd87a10b3532f60d8833105aa0e1435a851d0af60b64048854d086a32f43344f438e0e00e446f4ecf9e163bf476786a30d663d1459c8f429dfb17f477e4ecf9e8e3b3c50d8f4914213b3e7818ecf1e9315f46414f479cc23d1c50d89c30afa2b927a3cf030c8e06c4154851d0afa1ee41908caa9e8b2ce450d4f4392c21c8c50a4f4192ae24a46184f3f836232aa79ecee1143d32ae3328cab05b13cd628e857f1d8703542b94bfb97f63cd42fe89511d8627fa79dc5170f4d3ce60c986449e6f074c51e4bfb97f63cd64b48ec3143d3cc6665889e97f713245fd8f3114221f9c3978a171e671c2c68b4f318d7a1f9c3968ac29e5f062c20e4f2d998e165c56184f1030a18ba795c3411e53035418c4f27870e06b416a4f2583ba080a763cd7d113d2fee3898bfb0fae318c6b24ec38e262fec6b287d698bb146428b811b14792fee39487d904961bb437884eb17f5132674684c918ba3b1c4f289ff135e24bc4b189f3143e14247614f238a6202847524f1f8da62af2763c64f1d1a3c7c488893113ea279c5008ec713613c862858ec38b7a14c42cd87eb0142046c7614f1f9d1a3c763f38f1b8e5a3c5e38986eb0fae1f645478f169e33398455e899c9e2f056c2f74f1581423c4e2de85309e231b4c55e8e6113853c3e1ad87be9e0f0f1c1814ef194e626fa62ec4c90c9e3a3462e89ff135e27cc50f8511055221143d34c5d9de231747704f019166116262ecf011d1a3c1c32788458fd60f241e587e70f42157476b801b085e1a0426c88451a1d1326314836109923174785cee514113c16144877a9dcb25547574c5d8c520d8426485251d1a3b9462e89ff135e243c4f98999143e14440d88f0498bb31747784f079e163c1a786c3cb079230c2785c2a91e1314443d34c5d9d1a31747704f0792a23aba62ecc5d1dd53c162ae855f1dc61faa781c9611d5d31763f583c103620aa4757807700f2258420e833118b93b967468ee513e63c064a68eae9dff039431f4ee59dca3bf64a88eaf13fd3bee053882310a122be457828e9df31a8c3314ef78b163bd61a487b89dcb3b94779c9af1de324f47574eef823a294a776c9991dd724e47574ee59dca3bac3f58ee09dd72d8c50f4ee98b163b42772c2a90a223b943d34ee382de3b5c00d83c90fce136441c8ccb10a221a4774859b0c7e04647714ee98552170c2df8833070e0b6c60c807d065e029a772c6471dca287c50883c71dcf270c1a188ec9dcb3b8462a8eae9dc70d8c0c9832f18313b864b48eae9dbf161c6414edb80360f243f384d91db32b3422c4ed780e601bc3214ecf92b23abe76585eb0bd238a65248b110fb1132626483c11d5e38a44e388ff123e27344cf89cb139216f428585f91d9d3b36766859a9d670d241fd4e299c523a4c75d8eb31d323b5c4f485091db93b5e28585f913e22634481894b12463b6a75dc9eb0bf227da759ce991d76263475989e89d770aa428485f91db227fa751c95100d138a67148ebb1d453b1e1548ec69d773aec4ed89d91342144415487a71af21fda75dcebb13e22634481894b124627a44d183310362142c7564ebb8a123aec4d2855d1dae157a75dc5091d763b764828925129e263c4fe8edb83620cc47564e299c523a8e4ee89a713d627dc2de82a90a121e9c2cc855d0b7a14bc24f8531013610c449389071d453b4e21785310a5e026c2528ec49c53) (ReplayFast.packedGroup 6 0x2ba42c88fe399ea17546d783c907960aa41c58f271fda20ec7f183709fdf0f241e58fee9fef006c00b85629feb111c2a34ff39e4e294a7f8c515010a157a7f7cf2714b228ec3038fe89fdb0aa479382d7105201fc43081209fd73c9c52c4fe990ca28ec13281930c853f9e0b2863e9fcb1fa4154838b04d20daa7f1c88504413f8605182da8b0b14842c28ec29fbf0aa477282d7013604825b4cf8909911ef636c87bc8c2b18545b44fdd89b215727edc61500593f667d889f09f13174467a4f87886e14ae3038f86886f332c21b8a3a899313242958f889faf3a0c31d4fd593561cbc4d44fcb999628ec7b38f550a6214bc21e843b1066026440d4fb58d862b0a7d9cf550a5d0e7635a8b6313461fac30485f70fd2136c396893b123623ec5f8839d188625b47d982ad060207540e78fc913513ece35a8bf10c12136c7d98fcb0a62174c7da4c438b0615cc05c80d5188626721cecccb1476016c446881d10f60ac403e807f01320c0c1ce836c9f133e244d74fd3835e3f3e6658a3b1ece3f3c7e8cf550a613f3e04f8095086f20cc21b881a9f6b28ec02d8fa1103a21ec47382b11f693f3622f85789f97343c42b8a3b05fa1e843d2850f0cc6033c07881911f42048411c83709f93117c350481d9f3e20743324f9f8c92206a1cecf9f07393ece35a86070c06332c51d805b1a1e223443d88571f3e0e747b3813f02863ecc2984f9f847a09140fe8aab03b93e2649e8e289e3f180c6344bfb8d9e1e5a295c4c917f614ac4cc8a1f1f1226047cf8f1f14353f1e7b38fc598263d56286850f10353c7e7aa81b114123c7c7e28b6313e53f160d88a09164e1b3435d8fc3942e2afc5084f1f878e3c7c4e14f9f81420cbc4878963125e0aa42c88ead1dca3c9c16c8a091f4a3e7c1e583c90e5a1f947ce802d0e6a284450b870b0d721bb47e0c1a30d313b061e58ec09f1326647c4833116fe286a7c4c5911332243c4b18f27125e038c7df8fbb07920f2c7728f889f7f3c9c7728fa51f3e0f2c1e487e51d2d14ae5fd852b09913dde051809b14a514ae2958f769f7b1c4c33a4f578b1a3d5a7dcc50913e93dde4b48e288a5714ac7bb4fad81aa3eaa7d4c96b18ab17dc3018fb1131914ae2958c5506623ea27d5c58308be15d27d4c9611c5114ae62a82a90b223ddc7d6852b15d23b9479382d901423ee47d48fab1f760f2c1e48f899d2e181c7ce4e979f12064c74b4fbb85520b64050809b1e4e3b9457487e90fd618243038f9d04c609a413681fb06e6048442f8831003d3ee61548ae90d6a3edc7568015003208027dbc06d00e208127dac5330f4e191c32981dd0e7a0a2c0fe4fb38a1e033c0784fb18a423e6a295cfad0a553b7610f86ec8a570aa429582d897e3098c13681fc8a572fc44af892d12c224342958edc9f5f09a46184fad8552164400881b1035a3b947d48fab1f3e3e943f283cb07923a5c7c4819301423e74132802d0c76173c7ac883b107b1e9c299842910793eae48a8bf5124d3e963f586070c121fa4772801105523e940d681b100220aa42e78f671eb220ec51d87a70e7609a441e842906d60b442994fa980d62fd44a94fa594d23e94286852f1f4f10a43d34fa59046207c4308d0f02423e925f8c96117ea281a295c7a10a56199c37a8bf09f4b09a41b94f959dca0aa45348fa305a23e527d1c5310a6a3c2c21e88329f43332c51d88331ece10f429a4f9f9dca1f9c3f486090c0e0f247cecccb1a1e28ec4198f67086e29a440f4ead855206c435a8f651d593e6e06a8f998b0615ca534c50f14d110de28684370a5d3e5e15482d7013624b44af8eb18606365475880cc9f2b0db45a8836a9f2714bc7c8c4350cf53e361c287da9f13218c4328ccb1ece3e1e132863a98ab31547bb832f064638a44a08eb312693d1e2178eda9a7f00e4454844098ab3ddc1b08f4718aa17dc3018f871f1216a44a685211a7e16ca62acf8d18aa1faa7c6cf891f193e3e0c5863e9f1b3a843ec4c838b02320a7a3c1b11f0e3d1c7c4cf8914913e2e1ad834312dd3e262f38bf29f0f1f643eb83b70b52299a7c2c35b1ba93e0e2c084869f031dd43b982891d053dfe11386ec9eef24e47144ee585520e2405182d697f713245fd8ee51eee287a7bec17b08393dde7bb8f7b8c0617dc1548f7b0fca27cc4cc8a1b066227947be8f7913c93df64e1830103aa3d6a7bdc9e51486270c7bcc51f193d3dde7b589e49eeb111c34c8f73833a19e27b8c2fd10fe08841b8807f02413db63858f6c9edf1c5c33d4f6d8d7219d27b5c51f1cc23da664f89c29eb7331c5084f1d8e26282a772cee51e393d2637c84fb0ee53bae0d8864719521cec7a44ee59dd63b941988f029e8f1c4c4aa4ee59dd617843ed83850fae3c443898ee49e2306c460c4e4f8dea10d426086690d6a393a6b6c1b10cd12fee2648bfb13ca266450f8d6d0bee180c4f9857d154602e43dc8f4705520d0c78389c29adb35b47888a089e8f0c8c19789c31dee26026b6c99913ca35b44f98bc9138633e61a18cf89193243c4b1863f0c86129c01c88c90bb935b63d6857d16721a8c7a38c8314212fee1b08bfb12d235b44f34bfb97f63c725a8c26916a135ae3ed87d71ad616ca78ec9491c533b2c2f285e71c512fee15483610bc21f6c6b68bfb129a31545b14d6d8bc21f6c3eb82590a3e35b478e8157008e)) (q (ReplayFast.packedGroup 6 0x23ec7f4836f1cc21fac3f38d0b133a0f2c1e4872d1c6616ec2ea824b147629641c687c70dea1c0c37f902a849726c43f3872d0fd60f043e084c7171200b426c8735031626a44d5905f070a1f1c37a86ed04960efc0ab814d1692159c31881851add159e49e861f20c207c4350856716d9417e20e829920c2417c4d18563017235ba82fc0d71add38ce3f583c907961f243e2863b0a560e342548c3086df26142c8893b123623ec2fb86090c0e180c4d1905f0b7617542eb8e330fd2419451d82fd14b20e343e3823906d60dbc15881209c670cd428f893b123623ec1e383c9147629641c6857b1c65417e30189a30c0e18242fb893b123623ec3e487c5071a0e3c37a905f0fd21cb48328a3b14b21c0437e902b934e40ac4d550658e76331c4d4505f8a3e0f1c64f899ca09f16247fa4fe992da26b474889a10a3e24ec48d88fb209e17542eb905d0fd61f9c1e583c90e5a3fa452c838d0f8e1bd438189a70dda067c564505d8bee180c4d1857f1e6a267474a82ad1a670f1c699504f935a3a444d0893b123623ec3e487c5071a0e3c82787eb07960f2482a504f92da24ec48d88fb0bee182430189a31e6a267474a82ad1486365482a4e91a09e269428585fd0ba21fac74887c8a0b30e343e4504f930a413c82e8329133a41944d6905920be1faa82ed06520d226741e3896d20ba26b2651cca30f8941a64b689ad20b22d8c3f589a30bee1612832d04f130a3a5419a906512da2d8c3f589a320cf17dc7d8506587920f2c2e8893b123623ec3e487c5071a0e3c82a5063957a1b3435d8fd4a0c324f40344ca38c06268c2908ca2a0bf180c4d185d1068638b471e89ab0b021ef282eced120b72d8c4d15059878e26741a183c907960f042e8893b123623ec3e487c5070a0e341c7841b0316415c52c8a3b0c0e18fa82bc7010dfa269c80f89aaa09f174449d891b11f61f243e2852b071a0e3c8278b630fd21fac4d1872d0c12415c82c8fcf0e761cdc4d489ab0d722b0a82cc72d1276246c47d89a71c7a1c044d58a5914761cec7da89a8a0af17443e2852b0f920e341c7904f16c6268c29087eb0bee310c4b650558a56332c807886309523ce2827c5d11276246c47d83cb079228ec52c8fb3895a3eca5a1c4c91686413c73d8cf4a09f2d0c2649051209e0cbc1918b430992410c82a8b6913723bdc4bb5055a09e0cc42648b4320a5229e2e888a6a0a73a2467a504f96861324827905196d2263a2c9c38b055233d41b685930fd5413e5a184c9209a2da47f6c905129e3fb2753ced70a5618fc665813d1d4d41365b48fe2a09714742a64fe3929e24147f1504993be1cbc4f05047891622f401c89130015410e7c489db16d3170467a4b4396d22d0c4cd89e720860c8c198832f138a287477b898282d305a40428120a0872da45a1904309914116223854ca087279c4cd8fff8a3e3ffa820c16f02ca03d281fc1730c0228ea803c6470d52199274fc0911d3d3ffe67a85bb0716279c7888a0b05523ffa802c26704412d0e5b484c9200e40144c5903f0fd60c84301898d204a2d0c4cb50259d2a0ccc812896aa07f1fac30386091b5e246447c89371f5f0e2c67a87c70baa3eba81ec57d1672151c2338d129f5f0aa460c836b0fd2090c7d75005a00a40f4190832306620cbc3f58603202640443dc50139382404c4bf503da00a164480087eb206b33d42dd82a90716180c81a8ae9206e252c6fc8d1ea06f36bc1548fe5002e0c0c48e503599ea18d430185f7206a40dc036894b1e6a2a8c81dc933207302e407a503799ea18241c58f270baa36bc1548fe510520014430812106d9400681b859119ea16ec8008fed121a2c9659288fca06f164467a85bb20021fac67a85f70c0618d47f6903596fa240c79a88f6a00b40bc819832f200940ce4908947120236bc3f58fe58c0e182467a85d51e4e29647f28a3aa00b2d8c8028972a05f251c480859113c60cc47f6c2a9071633d46d7836d0fd617543048feca00f2da426483c7200e262c4c3902f19f2265a818c235044140be2c8901d06660f1c1e483cb131640b64c3896b204a0e2c67a87c70baa1f9c37a8daf130e25ac812891911f224dc3968fe914b21bfc3818995132240ae376819f0d9e19d2814c4d9204f158c2ae8089019540962fb86031e6a263280ec8f9126e0f241e582a90716407467a8daf0f8e306416b85d50486024c414883310c221d4090902384420dc280ec91911f224dc1c58cf51b5e1f1c60c85d50486403a803cb6909923fe480e9007078e0cbc67c8ee912dd401e7fc832f12e63b4480389d8a04301f428a855ea01f29648078a3aa00f180c1e389b5128e240480383c907960e2c67a8daf0f8e17548108a591fd1408638186ff13ba278480fc6cd157940762648b691ff20cc44f1832f0642405280dc0910a9540660d682daa02f035479e5015878e27044bf90130a3e257c4968961121a0f241e583c105520e2c6858fe919ea1f1c3f385bb0baa1bd43968a5904720dc408a8b490b6e1bb427481a3045a0c740688068a02717dc3018f3513e140462be858b12e9403e303852b04ca40362ea8ebf0c85402e4348192a013003c006800301e5401e4908ee9122d401676889d8a00726d44b9858513b13fe667a85bb1ff24006154838b128e3c4428f89531fff0b5c7fec0911ff7111c2a74ff98552) (ReplayFast.packedGroup 6 0x266449b88f91232265c4c58811132a1cd451d82fd1ece3d1c1998e909e8f1f9c39789931cc2261c49b87eb078225ac82b898d0a123a5e3f3872f0fd60f2c74b87a69d230e1c1548c191fbe08d41b84b438fd60f241e587e70b763a441978b4313ca252448089471242278c7af881113c21adc39a8c271476296424d84af09562c447838d6d13b93c1e38987de96870cbc3f583c907961f9c2e985cf107a286c486892d12be204450a87351f2d20f6050832f0fd60f241e582a91ebe2bac16c8ed703622d0c41d8053005a3d6441e4e918fd60f241e587e705523a444f28901128e24844f183311022278439a883910d23d7c7608bdf87122f7a760c1931d06190a748c7e70fd60f241e58e610552174c7488a1b121a24b44af89c112fe204450a87350e5e28ec5078f671e0e0e1c0d689f10a120b6c04d8ec10abd3a5e7a3855c9d231fac1e483cb07821f9c73083311ebe2bac76b8e97125e24747fb89171246204449590570e5e24a262ac5bb055217dc30486070c063a4449b88f91232265c4c5898d0a4216cc08a8c5512d60ccc05082d7070e3d9c1b78fa498ab246447c89370c0e182462a8fa58fd20dcc1b6823704d23d9c51d4c55878e31544c34e918c66180c30386090bee16ec1548e91065e3e944f28901128e24844f189d91ebe14842d98115184e20444f086b71f521fa41b9873715893ea63f2836f0ee612bc52c4fa5865e18d40508fa500da03da7d2c32f0c0e18242c88051143624344968fa50fd2204450a87371f2f3e5c51d4fa580a224b4486832f0c0e0dbc7cbcf271ecd3a4630186070c1217dc2dd82a91d22251c49089e312e627641988f5f0a4216cc08a8fb1136a0f1c5218d95158a0dca748c6030b220aa47488f9712be24fc499894b06620f1c29083031d1602e40ea8fab12ad3e5e30186070c123e9450d890d125a27041e3832314863e5c1c38f67102228ec39b8a149f4b181c15483311ebe2bac7b38fd7078e24741b74e918c0617dc7ec8e9112663ec44a54f078782415a748c6030c0e17dc2c883311ebe2bac7b38e911f0e245c7d889229d230f041b789171ea6248a09ac24b06c204d47488e611cda261c4da893f1f8a40f2748c2a90c12181c3018e91126e23e448c89971316261c74a83c7148629a47588d951f493a4630386090b220aa4783832f1f52251c49089e3136a3d7c1e38a43184e0c0c6ca80bb14760bf443f8e909f5316448158051143627041e38fa914850146303860916860f240284f078c06181c30482a91e0e251c49089e3136a0cc479cc3c714863ac41818e8b1b2a002403e808903aa28ec16c87a703621932783d02b0c06181c30485911e72286c486892d13820f1c1918a431f2e0e241c38811142a1cdc7834f3985523c1479c8fd79f0e005c00c8fbb861224727c3c33115d63eea79cc33115d6181c30483c70792270c48e881119963fbc4df886309f63ce209ac2a9049604d47c387eb07960f247e28999126e23e448c899713160ccc0508811132a3b9416b863b070e3a0a7e2c7eb07920f2c1978f9513ca24044a3892113c63d7c40889e1184e3f5a7cac32f0fd60f241e58f951436204479380e31d093e56815852b16853e1e2c882a90c12181c7c38999126e23e448c899713160ccc05085351dca0b5c16c8435070e06ac40889951f8a1fa47ca8eed13213f16303860907921f941b78ccb1d06296444384ad051a1de27c3c6031f0e34144ec4e9182423a42613c2a90712309a7c3c59120563e1c3f4805114363ea64088a150e6e16448158051121a24b430486071f4b3f1451d405181420cbc303860905522d0c0288fa505b13e1e1978ee50c12181c1e48b43121a24b41978a691e4e3e1a5a1c0a1065e3d7c5758fcf002e0054079413584962d0c4cc8937127224647d487eb0fce0f2c1e4872d102204d44ca4b4384962d0c3f587e707960f24396905f13ca25244a38921102204d44f0505f9dae1f9c39687eb07920f2c81e8a1b12c224b44088a15026b1cd466588630269415e06a8d6e826b0aa431f819302660e2409a8a491dba0dc281ec7eb07920f2c1988f5f1e0a2bac74b863f0c7624bc0c9881110ca24ac27d8a58968717dc3018b4312e63efe7d889d89687092c5a1902b1f7d2d0e5a1902b80e601bc3224fd99fb225fa7dfc5911f7e25fc47b89171f753efe301859120ce27c448189231f770cc47df8fba96872d0c3018f0512fe419c4f84f0586623b925a1c603168600bc01b8f0513e2248c7f4c3311fdd3c1629085f71ebe3e6c4bf4b438792180c3038609168627cc48189231022332c78289ee9e333a0c79c4b439686004c007853496870f24303860916860d0448b84c91e0f332c782ce8310c63ce25a1c3c11686405c48b4b438792181c30485f71996218c0c986451d063ec4264c981102225f2125c4c9168626c412589a50bfa170449d891b11f61f241c78e329d2308841b94cf9871a1f1c11c836a99471cdc782436f87960f2451d424b968613244d88e911342092c28f836f194616ec2fb8603207a268a651ce6119f226725b6c70311a1159e1568f0686df3a444d0893b123623ec3e487c5071a0e3c1b78e610fd61f9c78c899d07960f2483190571c7a29644d58a3b0d8200b44d4436f8c06328c4d18a430afa2b944ce424b968626b4264836113623a444d0893b1236))) (q (q (ReplayFast.packedGroup 6 0x3a447b08ee306de29642df863b093a166462e859c9dc718a4263802d0c5e06142cb881114193a4628f8e61193e3c8a6f1c4ab0c7534ce0f886a099bf3c1c5024ac58a9e024416b8951870a3c1a0fcc331184e2bac7af87e70e5a1fac35b87350e5e07e43148951002a00644948201036220f449341f98552147c2f08ac5002a00647538203040206c40fc4ac58a3e178476b8c2707920f2c154836f1d06296431d84ab095e1df46b68ac503f315ec2a58ff50122280c16c859703f202e40794ac59dae309c1b78a5907920f2c741863b095612bc6b6849b0a3e17841548cdf1622378c6998091158a152a699c2d903f234cc0794de39e0e27aa699c0bd1036144c3d3842f0ab92b1628f85e11e8e153a422c33104d21fac02885250552092c5628d331bc63a447b085110f4e2114575855d0abe06c47714de39cc20cc46f18aeb1ebe193676b864c9f2b167424486ea9bc7245c48e8f351d4d34ce1258d331ec239847918f391bc63e1e28e8c9e9ef707ac18b4f61902227ea79cced70fd60f2c3f382a90a221e9c2ae88450c921a0476d4d338662309c5758f5f0fce1fac35b87350e5e25447538cc71251254676b83c907963a0c1b7863b14b216ec2df84ab093612bc4a88d6d16223c1c4fb4ac586621f9c39687eb05520d8428f85e116922b140718f5f15d6309c6998ec10a9e3ce435b87350e5e3d1c2bd8ea69e8f10d476b83c907963a0c1b7863b14b212bc2328473088e35b434b8a029e732dc43f580e31d82153c76b8331184e2bac7af83c907961f9c154857b1bc6111c79c84d91712158c07282d705b20e140d887df0e1a281279cc05b11ce3ce44088a051dd61cf279cc6b510222812760c14b0165378e40889ee958b3b5c1988ac51d4e378c5758f5f0c993a9e7fb89228c9b1f9c39a87eb07920f2c3264de386620aa41b084c90b1234ca62ac7eb07920f2c154838917be3a9c16b4ac586621fac1e483cb0fce0aa41b085531d221cd45758f5f1a6615fc76b89170c9b315441c8bdf061721a4760426980a2092c2fb860304d2265c50d89f106161fa44088a150e5e331c507430b8bee17f44fe860313e20f1c809832f05520d8418542698bfa014429282691ef627fa134c64d0666180c2fe85f700a20aa41b08269131e2634185c57b1a6509a632685fd0bee01441258f5f06161fa41348e8d102227ec3978de284d30ccc30185f705520d842f08d33169204541b982690af6252a134c2690c06181c304857b12462b125b8c81112550c2e7af8333184e2bac30186070c1217f42fb852504960f041e387e51e8e3ce4746892512a226e428e836f102229644fd849b09f61adc5888fa90ef61914143818b082e1eac1858b709e730ccc6138aeb0bee0aa41b08f391a653d1e199806f005601b481580f701ea177404988c7108e033a79cc5e10fca180c303857b124625341b7881114b227bc24d84fb0d6e2c4461b87729e4720444df4f19878e3a960ea8e8a9bc7331c4fc4d338a3e17842a58b490122052c09582d700ba3c62326c6030c0e18242fb80510552092c326892f12c6266440a898113e60cc43b28f3513860f1c5218d950602016c0ea8de28c9b34cc2dd86030c0e18242fe85f70552092c7528e8d124a253c4c789770a3a3cd42bf83311372152c1e38a4301223ac4181830105b23654004808903aa06c451d864d0f4d3a962dd86030bee0aa41b0851f169216c408a8f2306623a94499894b1e6a15fc49f85470a9635c4259809114420e1416c87df03621ca44a94f238bee2d2408a851f0c0624e44c6896b1e6a15fc4c3854b1ae202b478cc38514921f7a752c6030bee0aa41988f2306622f7c5758f5f0bee16ec5a481150c66180c303860905523a943f4837304d22b12752c5f71d221adc7d44e91878e20447484bdf85522f7a699c6030c0e18242fe85f70552092c8158d331d1a24944c789771e6a0cc479c89b89a67180c2fb82a90a3e3a944cc898113e60cc479a857f1a66270a752c51f205617dc2f08b490b62045430186070c1217dc1548ea5127223e448c9025131a25ac79a857f130e152c2a38a431b2a35c405684b310720e141c48387008e21a43ef87251e322652752c6030bee0aa41988ea51e47005c00c891712460c1479a891c9d4b0cc45758f5f0c06181c30485f705523a943f4836d06e60e141c482690fbe20e44348f190e1a3a444f78e8b198e07545064ea58c06181c30485f7078e0f241b7883910d221fc15488111d223c641c490229d2313245a8c9bf1e6a27ba5a1c5bb1e0d20f635e8ac2826b0aa416b836d06d6026c0b68b5080a3092c09a80510fd60f2c1e4883d126e24644c7898b0a1616f4791483d8fd60f241e587e716860cbc41e89e51202251c49089e313b620447af89e10e6a309c1b78a591d0616fc31d483d9ea23e544fe85d30b9e20f25a1c7eb0fce2d0c4f28901128e24844f189db066220444f0873506de3d7c74885c31ec13a464908947120231563f583c907961f9c39a883910d20aa47608ea707120b5a5a1c7eb168616f42e985cf120a24944a78fe913f92d0e3f583c907962d0c4fe892d12be3a925a1ced7207901462fe86090c0e2414492894f131e27fc4ed89fd00a23d7c7828f8707920dbc41c8f6710d220440c989fb1d06191209ac2a90496164409a8c550fd61f9c1e583c91686) (ReplayFast.packedGroup 6 0x1fa42fb8609131a1cdc3978aa31a1e02e443c87ab0576076c184898696cb234c2c28cf5078e261c2e08f79131d234e2c280510496234c5b28f891fb21fac30185f716d23fa419190329fb30e2c15487eb1ca20cbc7a68daf120224847f24e51865e303a5b2c3c710262d942fb86031ca23f6467a4fe9a006276a7ecc5d12006229a728cf4d1ca23e244904f4d928e3af62e8902a9ca333d430385d50ba224047f64b659b5e0e2c67a87c70baa174448089471242278437f8b651e192df628e851f1d192d46289855c91a701442c2838b0f820aa412588131d7a17dc2fe8b511d1a27ec28e857d11a63fac4bb87bb1e6a39444dc809106460b5a469c5fd129e24944828607065e36bc4698fe496a317f44098b7d1e9a2d447ec832320693f667c58cf50c0640442fb8fef1fd2181c30485d50bae1fa41c587370e5e28ec3dd87c70dfe1bdc7ec8a5896a3180c2fb890b12b625f44f78b511e6a0c8c81b4f4d8c06404428f85f7078e3e2c7f78f4d19e93fde14586ff0ee93fbe48b891d1e6a248a7a6c3c70782180c2eb85f71fd2181c7a6836e9fd324cc49f8f399e6a252a5a8cb5112f92df62fe832f206a33d419780e30c06181c2fb85bb0baa18d45be8fe91fda3ce44914fed9ed60dba7f4cf3912953af62c28ebd1fd22da44924fe99fd21f9c39a87eb0b0a3af4469c36119ea36bc46985d50b821bfc482894f1e193fae1ad8b6912ed3fa612580510b0a3af44098f7196d227ea75ec0510496161475e8f709fc701cc7414fd791ba1c127b8c8131cc21f9c7c58f71122e24ac39788eb12513d362dd85d50a963f5c0488f4d14b13f5e47e8903202e23da7b8ce611f16204c7b887eb0fce1cd43978fd69fbf3b5c68386429fb3241c35d89089faf0f241e5858711da24244ab8ccb11b23c845014f719ee225f27e2c7a10cc93dc62c5895b12161fac1e483cb11d623645068a05005a332c790c38b19ea36bc3e385d50e0620ca75ec0510b0a092c40985910fce39843f58ebd137e24fc48e87351e413af63f387eb065e36bc1a18ebc9e430cbc793838b05520b5c1e483cb1b5e3dc41b74ebd8b0e23b446c8f2112563af2790cb9d0e5e280a75ec90b12b62834502802d19520dbc380870314b11616028824b0b0a203c4cc458580a2092c75e880f13ca16144ff85fd12c624bc7904faf86b623aa7d4c44d1d2314242ae45859026285c4878963125e3ea430486071d2226042c289c30646290c39b8f271dca28ec7418f671a0e1912748c60313e6204c50b8e910fd21cb43978a110d8e2b0a748c0a1065e180c4f982a9078e3a447168d3b14113ea64098a171cc21f9c4e1872d0e5e28447d2c6c71f2f07bc34c4f61915a115a475c58d11d53d2e2c08a409d7b014475e8f61049627fc4098a170bfa39843f38e911e953dae1978c271fd53da62438673090612f47adc4e10a093af6028824b1d7a3d845b189f30fd617dc3f48f5b1026285a7adc72f1eb53d86028880f04953af60288ebd049516162fb86030b093d36154838720313d2e39788ed14213d1e2c38ff48b0b16144f94ebd878e3af279ccd1f1d822d2275ec51f101e3da2326c64d0b613a461a18e85901e270a028c0511d0a3af474280511d22414a771c70b0ce53a467428051132e3a44191832f0642404c80a87ea9d233a4475ecf8913c53a464cb8e9120a53a5e40d836e9d0b014474283311d2e3a9e7c4898a9d2f3a140288331204a0ccc19387eb07920f2c8164e8580a23a14828891911f224dc2c8901d0fd62dd43048daf1f5d3a160288f891d0a3a5c5b4902f13b53a5e8218f891ff13a160288e850bfa3a447f18fec9d2314947fc90009d0b14943f58ff92099391e33d8c5d833e1bc262ac19f0ce92dc62e980a318a1149e7ac852709f618ea575c5350a66173c7ac48c98b76359411984c98c7e18ec0b1819309f63af2250c0e51ac63ad2185c3311e221ad46b68385186d09a62cd84a10b4107e6217845880a30144292824b06c209a43f583c103f2265c50d890d125a257c7368811142a13244bf83411ef227f480b89f10a222114185484789161682185c7eb0fce1cd41b7884d05520c2c1c381ad05b6408405348458b8604642cd430b87960f2441c830a89930d84736824b1022265c7bc89fd065e309c79380e30fd624b44af87e7142a1cd41b7890d079229642df8e8483f309a473080510a4a07e44978963121e26644e184c913020d044228f3513e62dc44234845930239844e189990fd60f0442289811cc2270c3f583c10a4a1644423901713e5211e1988963125e1fac1e483cb0fce39847af8c551192064c43188472052332a264c1f9133209a40288f6b13fe3ce44f9851d13fe0cc46138f5f121e258c49787eb07920f2c2648a110d5e00b47a5836f1412296424d857b088e391a264c51d06621f9c39687eb055220f450481b11e221ad41b18f4c83f309a402881f90991211680b86288c9b06042db44c9849620444ca8e61130e24dc1548f79131e193428e84c9131919367308c9f130d13262888e9683f30144134824b108a07e426483311ebe2bac3f583c11cc2193448b891d1ea63a9a264c24b00a209a442281f90fd60f0473084c91e463a447a9862896e30cc43f583c9079631547f785bf0c7e14ac683449d8c86129c31f41f986621fac1e48f5f15d6309c76b81f916e2)) (q (ReplayFast.packedGroup 6 0x409c06580091db50e7618589ad135e23244d089851362092c1ce896d18860f1c4ce881113561adc77d8f058bee17f430189a51f62268a77dc96d078e26741e483cb078224ec48d88fb130a1f9c39787351e2226a41b78d0f134e415c42b887913463bec28490271ece14bc2118eda98871fac5b185f70bfa268c4d2852118850e7618589ad135e23244d089b1049626bc4c2881113561adc7828f45134e0e743f48f7705161bec3ba4f778c0e24ec48d83c90c1223ec7e7439d8bfa269430189a30a42181c304893b123623ec3f287371fa60e727a2cf050bfa269430189a30a42181c30485f7130a1adc49d891b127a23ec78887e907923f3c1198a670b6224f414587750dea1f7c24a8b109e231cb43978da513513c164c286b71276246c47d8e610fd61f9c1e583c90e5a1cbc39a8d0f135221e46d289a71f9e3bee14581af1d5b07740fe4da58e261af4575cc550dd92326185824b102226ac4d88ead11922bac2fb85fd0c0626944d18cc71ef22d0e4d48f5d13392bae4b689b11276246c73087eb0fce26741e083cb07921cd41a08f790c7e269480b8d071346144442248c986163ab44b6824b135a261446489a70d6a20444d58525136224ec48d88fb168639843f587e7133a0f2c1e4873514763de457588a1134a129c3b385c31b493ab6185824b135a261446489a70d6a20444d585251276246c47d89b101c63ab478285f70bfa180c5be89a51346178477d4f058a561fac3f3863b0c7e0dbc27d8767032222846d2cda514b13ab618589b10b763ab42fb85fd0c062df44d289a31df716cc2bd8ec11fb13ab6185824b135a261446489a70d6a20444d58525136224ec48d88fb1cc21fac3f3899d07960f2439a8a3b11423de44d285c30b7e296437d8da5835e35da575c30b12da246c4d88b4315d5232618589b11192092a61cc5b31d82153a464c8c90bc21f3c4d285fd10221f9c4d5872f1a3626a25a1c30b13622df482e4aeb8fd61f9c32183cb07921cd40a08fde9193111c80189a30c061f9c40889ab0e5e26a4434c7131a350c2e125805113360c2c1c58869143a204c50c88c91b4a282a464c99b10d22874464832f13060c8446948c9933623245ce8a0a958b147c7a348c991923e244f34a818a161662464c99b10d2287455881ab0da62de2434ccf506623e244f38fff1cf50c2e028824b143e203c18544a1906220da185c0511336259c4988911143a0cc418589e709423ab450545278c76059c32244a180a2287c125881100a2287c18584a1133628744f38f051ebe0aa412585270b761f3c4cd8a190d6e0cc43278967122221a446487a70a5e10a421a867b033e1bb43968d3f119713ec2568772919302844b389311222141c3d085090a16143446484fb1eed23264fa89830bee19140b3819310c6232c30c84d709b61a245098583148121a616c853503563e42293ca1f13361c4c19889690552149a250c0510496204425047d18a1614ba250c99b143a279c2508f051ebe0cc44b482a91432232443485bb0b7a3c1c50087d11622148424a86f10dd616c42db827d0302186c03448699306259c4988911099218fc31d818b09f6160c41488690326059418189c506820354086809105b23d6429848c99432266c50e89e709423c147af833112d2259c48882a913ea31a426485bb0e26149e783838516220b540d584450cf51286782833112ce24c448882a90142394416c838515d6204450c85271686304a185c051143e092c4088051143e266c50e83310552286435b830b0bee2df47f78051143a092c25087d31fd51286028899b0662111c5be82a915890c2e0288a1d13360cc450c86b7143e14944988911055212844c188c9141606c478882d90712024461c8a0115020c2c2dd85891e8a32ac08e86491df52a0629289311222141c28e87a713ea19248108efa919301444cd833114323fa4500900112d235944b3891105522a0428888451192157a800c05113363fa41988f5f200140462239002a00301445008983133640044fa851d0afe3fd2800ca1912ce24c448882a90a2221143d3855f0aba10bc26485bf1e0e0e1416b90211fe53fa6198896905523fa42f0851f070a2c4416b84490122153a250c051133628741988a190d6e3d7c50f893112220aa46139001141606c416c80911872280425089f50a3a0c2c2dd863f0c76063c0758fe305120812185c331055206c416c80910615128604982a90a2215743d3855f0c92191c2504c398a3e30e2800c051143a266c1988a1f0552092c2239001070a1f4454282d4a00301444cd8a19143a0cc47af8a1f200224444b38c2712d20aa478385bb1aca18ec27c84fb007222f48088a8193ea147454050118a2215743d38599085e122a801c51d0af6151a800ca1f1fd228027fcc07d01993fae5be85f700a228744cd833114321adc1548feb1fdf282c0d882d9012230e4746857b198e32ac7f6c647142530e62f0830b98720c2a7f5c051143a2df44cd833112d20aa47f48e8d1e0e3594540c4470af63dbc2a681ab15013fa62f08f069fcb09841014f4583620b640488fd91402166c2838f449fb3147c2f0854a9d4f15ec2a54b659e0e282a551c091021d234e2c688d88b0b1bf43b940518b0a234c75388d30b0a01441258b651546204c4ca4aa396d2263c28f8919126e0aa43f58b6316ea) (q (ReplayFast.packedGroup 6 0x45ae28487a6a2d30e1485951678a1215828b2c64b103d458e2d8916189e21baa8afc75b0c421ffa8aec16502ce1faa8adc7550d4145663ff87850ff5455e1a0915581aa2bea8a9c34101b5369e4048da6a2a30aac3d3514f9016452a8a6c51d0f55452e1f187f8a2930abc8a3c50f0f4d451632284cd09f9450e1d582eea283171c3e4513f8a16171c298513da266343a825c57f209544ee2b7847ea27320dc89bc871036d44d626b8688a26721e40ed51318c92207a897c6c90f7544b61178382a25717e453951298c0642b23dec8130f79449e37b91258ba21f12557c0a1155d448e1e7830302e21faa890c7011ada447e25587c4a23b01fc08f4c438722310a88dc3cf223302fc181420f841e0c1263dc81118f5445e2f091158a3e153a889c5fd0fd6166c1e0811506f9444601080f6a21f0e6c414888e97c320445f0510d878e0ab453b510b8bb21f12884c2ed07f20bba7f3c6051fcd441e064855ea20b20a44478394a207188c3fd51018c4616c287fc589021543f61ee90fb874a0dea87cc3b505dd43de1cf837aa1eb09dc15150f38d962bb2878c5f71a0536261e58d88a1df0ccc60750ed8a1614c2875c4a5094e316a874c14702863142873c7350c0e1f9a872c38b0f8d438e0f283df06394386373837ea1bf28ec86ec3cd1b2a1fa286dc22f0dd9436686787c4a1af1e9c86ac65b0a65434e29682d8a1a31d0c7da50cf8f4e195c29750cd85b2432e32f8534a19313f4863c1910c89431635a81b10cc5430e0c3818106fd43061f287f8a17f192452a50bd8e5e1dd285dc6c72173203c3db50b78db21eda7adc4831eb6121a85ac3c118d942ce2e887c8a163028c857c43d0876294a856c50914e542ae27485b6a1531d743fc50a786aa0fea852c7170e2a011a851c1d50c960c14063881ea1430d5484fc0af05d542761c282eea1371384231509988a6115451e509787760ef40234aad8fb21f5c1dd83bd15592f0e3ec87d70cea056c5e150958c0239fa849c1c90ce94246331908f8f460b52846c3ed06f5422e0e487170e2a0ba41768157008d42261c887030f8d420632386a50e5e42043445087867a0c5a841c01b2105420639787e709ae006c3f4908102e61a9432386f7205220ac459866109ae108c3018456a10b2224146508394b241e2840c26b16b941fe3d383030602192c05d80bf147d41f61a68bc4a0f705f406c507989ae41de0b98a3aa0eb0c0c1358304a0e7024c15582d6a03f204c80f4aa59d022a92838c6d70046120a837c443200541b6308802ca0d710d42a350698a16166a833c2691e19406e0d8901aa0cb144c3d3501ba0360b62831c4590ac1417e3588990a0bb1ab43979028a0b30284079505784a20a8a82ac6f70ee5414e2578fd790763f5a828c5cb0b9a3c32826ce61137d3b3e1a08ecea07b14244c55037a06e28ea40ec0bb103940de7cf87a6a06b1e843445033812214ca817c0150032249c816c1b1040140a603980710ef52c4e1e48fe88e4f1c9c58950279f6e06c44a950258036005c2b0502399964076416801ea0330814100825f051d405601c88c28b8b16842cc811d023217145294fe185520e247f05001887a1be46b64fff870a106a7f7cda513bd3fae0508d3a915f0284299424b84960e7440988ae9f231a243d0855c915f0e7418589b1135622bc2fb85fd0c0626944d185211f213fa639b87e89fbf3c447d288331fa7175437e87c49f4b175c7cbc38f0f913e462c085710ae6117c22d89a90e5e1fa41e083c7133a0d0c06b90611ef70aec7bd48af861626ac1ce88af13613dde45188369e230e34621c6ff0f8d22be3f583c7133a1f9c396872f1f4a26a21cec0cb0f820c2c4d8824b102a0e7445785f70bfa18243038603134a268c29089ad1276246c47d89850fd23c444ce8e95055a3a2c6ca8c4319f207544b689a91f9e331c4d04f118e5a24ec48d88fb1df626a439d8f11134217443e487c5071a0e3c7e790549e2315ec689857308b6035c83081eb05320f7c116828498971cb43f448af8fd60e764d683cb078e0f244ce88af0bee17f430386030fca26944d18c4b073a3c444b64f4584861f1a788cc4b1276246c47d8efb13523c444d085d120b23f3a788c57b1a26113434486471e66269a77dc6c31191312e4c286a30d5e26a4464c45f189522be4c288c90fce0f241e589ad1276246c47d88af066a25b46858e330b7617542e885c1201e26844d2838d0b12147c3e38ff50e06269a457c3c7133a0f241e583c10eca24ec48d88af12da0d0477d87391996343c416888710ae007c7888203040208ec1474f1192da26740e78687063a035481389a29df70f1c4ce89a90d861cb47cb48af9276246c47d8d0b1c6617542e889a1115e1ce4786838d0f8e1bd43818d17134d22be47d893b1236342c71985d50e5a0f243b289a90d863c445c484d91df62b0c34c89a3039e158c0738201047622ba788c3c907963032782c8e90e793bee3968b8909b22b0c34c89a3039e158c76dc0e70405232665083c7133a26144d686af13521a8c7cb40cb8616092c4d7880f01950e7629085f707820f1c3f2899d0682035482b8579063a26a42268b5e81970c2c4d689af119226844c289b104960e7474a832b066a20444b689ab1e0a25b449d891b0fd61f9c1e083cb07921cbc39a89a91a1e415c42b89a318d2) (ReplayFast.packedGroup 6 0x126454d52558b9a172c52c5253922a01ac5c352518fd605bc2af524f8e5a37d2926c5db0f91492e03b80750076492605b8112a48f33c408852458b321f142448cd4a48743642204e138e6e384a920c0c10c2e157a91fc6ff0f8e08f43ba523d867e35ca91dc07900ea1a8c35586b719dd3f7626d8fdca473070c17752378dee41aa91ac7a9246702d41775231899a136c3b94ed98a1215742af891500d6191c21787e70fd61cdc39a816f1db1303e35f8a3096b70ccc60780a116b548be2858f12a45b063c31f522b8f662bc2914c8111751489e6088968a44b051c16b5223a3921fe2631c5e118c5488662d8948a437202c6734ceb836233aa90cc7010f89485e2e587c49b7f0e4c6df82dca42b245403588f514a5484609e9015a02a13f28e3c8c109f941ae2e387c49fcf203c4b24ce780f601e46734eb5812203da60ec07900ee30726dec41f07ba0efa65fc2a7055232fc4a04d4780ee01d402e8bd29a830f3439b87ec9a5b0d5c0884c6b80ee01d42848533012202846964bd381c20442573c43517a61f12510c71312c91a565108959122a23d43018d410d86257434a85630abe1f9c28a85130e6a3ad234aca2112b22b9c6a086cb127201dc03a80b90d2a0c8419a8c6a8d2b02e44ac86c312ba1b2c49c86a30c06255448a807700ea01ac47a8fe7126a042c34a89410192031c6de8b511a8d36f6048805f00ba01846de8533129202bc83590608d2b01d403b810b0122044436589390d4601ec02f805d00c21a5419d847f20c210d4835c1b124193f9e05c89590c0601ec03a80c312821a547f3847e8d2b1a5415d8b6b063d3f9e23387e71f231cb46264dbd922a01ac47a85131a8f1f9c39b8735147935065108ae70c0625544ac8553122a01ec03c807500d623d401f8485090e113421a844b1a8215742b187a10f4a145428980b90fce1fac39683c104de05bc6a389351cfe250415d831f03d224e435a86610dea1e6440d895d0e6a28ea6a3c07700ea017c02e80610216044404880af20c20b640d883571271350603c807700ea017c02e80610642306c49a81110226038405781ef20c2086c198893895cf28844ac807b00ea1af457384851292113428486030ab928862a9807b00ea351c3018a211a822524284855d089a12143678b9f12b928864aa8a210b761ecc7f389649a8319fc2a98d370d9e111c4ae8d410e5e3e426a3c67f1a8d288630189550d4e288449a92191b7a01dc03a8507238e157c6a080b90a7a43fa6dec64720d6199490881ab0cfe154c03c8075036224e469b86dd12ba2d741ab8dbc944325543f1855300ba01843189219242a485c83580e30d4e191c48a806b00be017447a80610cc2199437a824324363a8c5108965188a420468587011fb61cec90fc03914b2230c51d915d243b13f43214a21807a00fc3ef8b4914420eac760521b922a01ac47a851122ea45e468a855d04de030405e9098a43300fc4a485090aba112c6a052178a96485648a806b00be017447a80610a0e147c8e3855f1d46030405e91751a2a484e13790989fcf180c48a806b11ea342c3e28c451fb62d8c38187010e763f9c6185211927a483e057854aa41b19943d182d89b0f01e403b8d86a4170f5c904814b1489482619b82eaa40f0a843cb51db8d7e476a36dc6db068e1eda902c3ab1b8d38de3d28e36a40708c437851fb85da0ba40ab91faa4030ad417491ff874e0ea402351fd856e0bb417486750cf2055c26091fb84b2011a8fcc26f0c063c7c284816f0aba136460651f7905623a28fac6030fce157426c84589fd309847f451f38f8a1f2437e838f10653e2e1a78f8b182e26728f8c51d0afa151a8f7c4c302b6011a65ec517197947b615a909ea3d7052409651e98bfa3454297843d20d21fac295863b02d609bc5264e9d8b4216640b5813b1d39479e0f3869890fb0e2c1c883d110fa20ca8f2c62723c70f9c3fd51e1900a477e3b090c0a3bb250403451db8d8a1caa8ecc013002219a28ebd149103d2f3e1e38a4306021cb45e751d5816204b2855c51f21562d228e9c2a71d35474627d85cf2359473e3d4917ea137121c84d8482a39b055c05951cb93da3a944e451c9870a0f0403c8075074a0fe41f189451282353c60c8301035606c40e7821312712d462118b50a38f017c02e80610a0e147c2ae85f91d4547160ad814f06fd470e3d387c51b5e109c2ea85d11a71470630687e6a37f162405951bd9e9220ca8ddc07d14a946e62598498a36f1cb4350454182b217bc2a2854108fd46d63968a42a367054420e51b182aa066a662c327198941de2669076a35f0ad41fb51ad8c0618ea528c43d087629428d5c7df1c0a153a8d4c453234f123421951a18c8e46748d1919f234146962b084d70abd468e4688a52a3433cdc51d81fd047e29628cfc1d317e21a2a8cec1af14a5466e19f83d71c4d46661f19197867e0c728cac0c301e11efe36d87bea3271d6486d519182fa036a8c7c17d0259463628885f90ab936e66dc847ea317184c3f5518981ae0c7a7bbc43f013a3dda8c3c393013a0b728c2c7e30495460e14087f8a303106c20b8793102945e62889178a2ff0c5c18d83e101b53e367c682d6a2fb1f64402824aa2f713d424051798c1a157a8bbc7a5182545d630687eaa2e7200c3fd51718a2217e42af516f8ba2316a8b6c8090f6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30144a083c714863a2c6ca913c980b01e403a86cb180933be03c80750c0e00b473087e712b2250439a8c050d8a257265fc06100be017416f906118ce24d403588f5128a33bc4b28daf211232fc02b80590c0e2dd4295802d0fce17544ac872d09b21cd441d895d11361b141e88e7f1586253265fc7b912c2018402f805d05be4184633893519de25948448daf122a01ac47a8cbf1a6e1c0401c8a591186347c4a0833f07ae0ae46b989591a9628ec6c7c18f0c1248726a5c73b0fd209ac9334d1f866624540358d1e9a6f36bc199891500d623d43e387c5070a17546688a591282347e153911b21bd32fe3dc896100c2017c02e82df20c20ccc4b290891b5e1f8c48a807900ee01ac47a87650dee337440a87c70baa0e1452c8cd1083a250465f911b1c2628ea677c1f500c2017c02e82df20c21ee44b08c67126a0ccc327807900ee1ecc1d28cd112820a9c88d8cef1a3e1074408895d1b1e02440508093129231946958d4b0eea34dc0d9823d05a9352e030805f00ba0b7c83082a70f72258463389350666446c48a806b11ea1cb46ca92571476153c7cf8d4a9b1f018402f805d05be418415387b912c2319c49a83332236245403588f505b20b5c0d98c651a5634dc3ba877d1b2a3a0c687813f1062444269bc91500d619dc6bf4d2b89f21cd43b94d1f8c9e1ecc1ff87da99df018402f805d20c20e946688941054e01e403b80750076105c1e08a77060225340e782130356067c16c8c8f057a0e040488949025a15ec7ec4cd180f201dc19f83d7082d319e030805f00ba0b7c8308c6719de253468f894901c61ee44b0891500d623d46958941064e364c6688357127206c416c80a301363d8c3d38f9f10aa2194066819320ea2e2451d4cd18f722584030805f00ba0b7c830832718ce33bc4a68d1f00f201dc03a8cd1035606c449c8213039e0c0418283c10172105c70281089a5733bc4a68c7f8b0631fa68fc2a5197e0a9c795894099df2524030805f00ba0b7c83086030a1231a45b187e70c2a33bc17d816f04de0aa49294cef8a12180c48a806b16c61f9c3d386471db247e2633c58918cd3346153807900ee01d466282d9070a024420b8ce50211319e030805f00ba0b7c83087b912c201dc03a8695129a040c28e8c7d18ce25041538cd106ae406c49c4cd180f201dc03a8111022602e492c8cd1060520763dc89610d461ad449c835724b91e6e3dc896100f201d435186b50d4e33ba16fc2df12ca20744a4805d00be01843cd85c11d46334e28f8cb28f370b7c4b287c50f921bdc3808703070a25743cd852b19a60c841ff83371282347c4a28a45056a496c1bd4d1f9b26245403588f51f4a290c15688331b2a332a669c81d12920b7c4b287e300f201dc02f805d0076018420b83c116c61fac08185f70bfa2df46698cf39d4604ac2d9481d85be25942e8803f007614942fa881d073e0ad4669837b24b62912669c05f00ba01841e087e916c61fac396894d0bee17f475185210b660de46c187c4903b00fc01d82df0a4a17d44b285d100f201dc4a2881d12820cdc679872d19a61fa2679c91500d6017c02e88f500c21f147d286f51c66180c2fe894d1d461484646d26f0dd920764a28d890ba21f8c03c807700be01741798a431cc20fdc303881d064233ca40ec3c7055a174448a806b11ea1f147d28cf91b2a1c0461842df8c9e1ecc1da87df056e0ed464682df1a5600ec91942df8dea1ee44b08c8d129201dc1da80791a3e105c190841d102225743588337128234ac49a891500d623d40d582df0cc6067c3d1837b1b26251452183c716261cd4181881d1475347e6958c8d076a193c3d987e30076347c5d483ff016a0baa695c3b50c9e1ecc3dc89610fc601e403b834d082e10841e0881112ba1ac468f82e9035630dc03d80750cd22aac21a895916c625342c1845f08fd347e02f805d056646ba646cc8d0f7225841da8c650a4a193c3d987e3245225743588d2b1a6e256468f819d196638ec5be8ca09a6f191c3978aab119a1a2c3ba8f490846097c11d81f70d3f0a3421f869f111534ae3dc89610c9e1ecc914895d0d6232341da8c650cd206ac68fc2b7196614dc1774cdb856e0bba646c7b912c21a5465a894c98cb193c3d98c3696730a9c6c747b99a5625242d485871fd62564632895d21021cbc4b2880f15ca25046468b391a3e47c43dc8cdb08ce2b02646c9590b0e323469b4c65902635446324feb9a5625242c3807b00ea324447686c7129a0d0c1ad84850c06250449a844d1cfd34ae7f5895924e225946959124a4e33fac4ac880f16a624e4030805f00ba2aec83087e300f201dc9388421074a092c4a2527183620c841a1835b128224d41538c8e9fd7017c02e806124e2259455d906124e60c841a1835906b63faa939c7e324e2259455d880f00f201dc21083a5128a1edc36f824aa4e349c402f805d00c242044ae881324e60c841a7834306b20d6c8308feb928224e449a82a71fd549ce03c80771bea107a938c07b00f21cb4397895d10261b643ce526f80be017403085f70bfa3a8c936d25b0b6549ae25784a90c8949a619d82e8a4cf191c34552658a3e3a8a931c2b3210d34ae37b895d0d8234aa930c6fb1065497e28f8948a4bb01e403a8dd0a4b7017401d823102552a1637a8a84a4b3024416b80af1279495e030803f0a3e) (ReplayFast.packedGroup 6 0x305604e8969185206c48484b5596aa2572578c09d12d21bdc673895c952b1bdc654469f80be017403085d10b8249944a442df85be2564323809d12d21a7c4ae8a95101602744b48ce71df22d5254ac69f12ba02744b4805f00ba01844058b55152a33ac8304a9585be2564323869f12ba02744b4880b19ce2d543518661086a2bc454a8961182a311a54ac74500ba01842d491f1152a334c3154c47988e259404e89690d3e25744058c91128a0b7c4ac8ce700f201dc3e38385084210740188337078224e4752894099230e7c60e4c679996115484a4c658e8a202c629c3dd0ff1311e34f8c4712b92bc634f895d013a25a46578af0988f0274657896895e32bc44b24b55813a338c4b44af192921a7c4ae809d12d2486c892469f8d3e259466e82df12b2191c34f89650dee1a94330843501c6017c02e80610b7617442e089491d46147c2a7803b196602ca538c945070a307240ecde108411a7e16f89590d4a02744b4864f0f661a7c4b088010fae21fc37a82df12b2191c02f805d00c241846548aab0cc224e40d58315103a01e403a86df042d207621a82df00f601d403082090f6a16043eec46309011a7e04e8969152202744b4864f0f6621fc030805f00ba418434f872d013a25a432787b3100a488c3ed469f8fba149416f89590d4a191c93386891e9220746548aab0cc21dd40d9842304be1a7a3eec05f00ba01844a487dd0e5a29c48308b550dea2bc25aac2df12b21a9493387730eea13e412f8b5495e3193c3d98c5301422d6c32f82dc94e31f74396809d12d2193c3d982bf15e20b7c4ac86a50c8e1a24226926712921eb4071807b00ea2aac33087730eea10d421d84f9047607dc0da847f10da163c6be855308ad1f7604e89690c9e1ecc3ee893d10ff0ed4538481d813a25a4327922a8fbb0b7c4ac8949014220743d6809d12d21a9432380e3122a01ec03a806b00be017447a80610fba32a45558661036610d47e3847f100a20bc2c787f70042187407b8ea3032216f47d147dd813a25a432787b30dea201491187dc903b252416f8959013a25a432787b30d4a191c02f805d00c200fc226868d0d1209b4398881d10fe41845aa86f50dda1bac24c861d0a4249b25aac2df12b2028448a806b11ea32a455581b31f8e3f3c417818f222121fe04e8969056e1eac2b58d3c903b018423142df90fe258440e86cb12720cd416f8b5512c90b7e40e86c312ba0b7c89389489837069453ec19d1ab5296e53e852e903b21fc16f809d12d2038c3278755103921fe04e89690eaa0b7c43f809d14b521fe3638697129232444a685091282030c43f48e181861e6a40ec07b00ea00fc561858f0896121a3cdc2a706090b7e04e89690eaa1e6c327805d00c200fc40e87ab0a3a147c24c862b0de61fdc0d182df100a38d240ec2a50576250440e88e106092f8e8fb874096ab02744b4864f0cfe30fc02f805d00c220146368ba90fb647248304a6b87c62ff23cdc1cf0f36250404e896916aa29ac15d80b907c60c7a5aac09d22b625a2535c2bb10fe1ee628387aa8f371e6c04e8969039e030c3dc479b813a25a440e81cf0f361e948ad887f889a117c2b0894c903b0ca4196893916aa25823cdc1cf0f351ee64a6845f22b51e6e18183c1013a25a43aa87ff0d4217dc226845f1cfe253216fc74b17c5027603c807500be017403087b912c20b7c830809d0d461ad4353879b103a24e44ac8941126a306c153887f05aa323c1c2894911c20c0c18283c1078e073c4a28217033e2cda470c0b90186165c4a6487f813a207449a879b12821ee44b086b112ba1a9c4ac86b512721a8c03c80750356311c10b81cf14d6030c4a6874315850276030805f00ba0b7c83087b912c201ac47a8c67126a0ccc43f8939036202743d087a5218a199416a82d9191e091425684271eed0c2e454843e813b02744ac806100be017416f906110fe24e43dc89610616259463287a311c24312632c8f500d61ee44b0806100be017416f906118ce24d4199830b12ca42246d7887f1272448441b81b1122a0b643d3809322610c2e327809d187e1ee44b0806100be017416f90610fc621fc1858945127206c463389350666245401e803b11ea0e9465f82d9191e0244049894918ca1f7c8628e4f0a9e19247cf851d115a47d44a64cbf8f722584030805f00ba0b7c83087e310fe0c2c4a283a512721e8c63290c4813b018402f805d05be41843f1887f0616251449c864f19521bd404e89650f66308e1d287de813b0274030805f00ba0b7c830887f127232a40d89007095a191c6338935122a01ac47a8daf211242043d3883300720aac52a88c308461a2439c8d8f1dd50276030805f00ba0b7c830887f127232a40d887b912c2401c2568c67126a0ccc3d2842705aa0b64122809d0126485243fc06100be017416f90610c9e245403588f5197e0d841548d8919de347c32387a70a0e21fc4a08c2312ca3c84679cd4b1995308e19f807900ee308c3f587e707821cbc691841e98471ecc02f805d007601842fb85fd19e521fe3dc8961197e018402f805d05be41841548d1f0c8e1e9c6778c67126a0ccc6138d89122a01ac1e38e6114860c0c74585fd1b2a308c51d842705fa21fc332816920620dca68fc7b912c232fc6778c67126a018402f805d05be41841998d89055207d448a806b12b2)) (q (ReplayFast.packedGroup 6 0x28843eb407b80c2017c02e8abb20c20aa401e8955071633d47c482d70b761a7c7fe8948807700f44aa806100be017455d906106621af44ac86a3007601ec4a4844721be253406d80cb151a250415d803d12aa288433d819d0635032e01e8955088e28846c3407b926a00f44aa86cf12ba018402f805d1576418419886bd12b21a8c48a806b11ea028403d85530f5e032c2118c3b006e232c7e387311ec130ee030805f00ba2aec83080a1007a245403588f50882227c4548f0b14aa304c15585d305b206b401c40cb80c2017c02e8abb20c20cc401e89550d9e257435e895901421ebc21a86a31442032c4b285d124362d5681a8c128f5f018402f805d1576418448a806b11ea14cc29a87a50b9e174c7ac82d880f71494030805f00ba2aec83087ad00f601d44a684630b1e036c64a8c6a8077017455d807900ee01d401d87af129202dc92581090b0602e4070894d1e3e484c4b447af807a255403d807500c2111c86f85890f5d2aee55d896116aa321c49c8335126a0c8401e895518fe253463181c318763e344a48c6f007a255435e89590d9e257455d896116aa321c49c832b128231fc4a68c6317422e7c4b44c8796aa0c8401e895500f201d40e48ce298ff2aec4b08b5506560cd44a08c7f1269318e55d896116aa00f44aa805f00ba018430185f912d23a8c5488965127a1bd463186d712720cac4a0921524be31da631c03d12aa30960e1867495772d54190803d12aa1b4c716894d157644c25aac03d12aa2d5455d86d3069e25947168d4512992d5601e895500ee01d44b08fd90d461b5c36786bd127225744ac8c8d18c6437c643894910fe259490a894103aa309449a8583069a04445aa80b9128a48861568304984b24f437f86fd0ba2486c64487a10c963094298521b927a1bfc2e8891500d623d439887330ece18ec32281671f9d318e01e89551442318c6a3c44723ed318e4a68c630e5a3f6401e89550d9e257464686bd12b2288437687330e62245403588f51292142490a89411a8e0d3449a8a73018618142b08d0f08a61a048eb4d47807a25540d381c31f4619ec2398d4698c73f64351803d12aa323435e89590dae24e448a806b11ea318c4a4921512820754644868f0f46428c22a8305060205bc0618d0f126a0f0c1a68b551289485603c8077066e484e1f18c11082e45a44b24c639fb200f44aa8c8d088e318c4b2893d23f31bd48fbc1c30cf54726159833707c60c5a546c1d5151a1a3a631cc6310fd323601e89550d7a1b3c4ac895d12d21cbc4b08c8d235f31144a64c8d80ba017c030895912ba25a43978d15191a3a8a6facdf5062d3236290895d190e25644b4872f0fce288464651319a8a259277cc03d12aa111c01fc435007600fc77c85f49fb300f47ec8954a1bf154c081803d2022255280dc3c71d153fae04882ea9fb3070c7bb4d45927a1bd401e89550ce6351422389489a8b00f44aa893d0ba21bd46a24fa38386356a7c6c03d12aa3dde51086749e4317f42e0863a9e1f16ec8d681029df316ec0818c6324413bae04982d8991b017c03089690ec63232510c03d1442255276cc2b907da0c5a741c2b301aa0cec18d4e4f8aa6040c01d851d0a8e153c2bf80b294431bd449e8a209c0b1e842984dbd8566356a065c7650aa6040c01e895500be01843e08adf1e0e36f41da83a50ec6251435f80ca9b7b00f44aa87131c61363e2c184869b0f1cb401e8e3112a934f60cf86ec9a6f20141d28c1c9a471b3456b4d1f81723c7a677c5230f5524f649e9125129133ae050832505ad30fe36a8c3e99cf181c0164ce38dae087265fc0af06a20bb2657c5bb0f8932460e4834b05d130fe2c58c2986ba1eea60ac241047a07f2546c44d007a255448a807b00ea01ac47a8e37088e11fc2c4893514e6030c3028305060e1e8c15792130d1524f6546805f00ba01843e387c50b823a8c3d582bd12792a3634f87c494e31af434c493d928a0e2c669893c8a9306943d542df90263c3a04ec8091dd100f601e809d12d2152416f893514e220245db4a7185be24d42c68548807b02744b4854905be24d401e88011dd20d6c2c6924a807b152404e89691012152416f8935013a25a41ad803c8f6702e48b84549813a25a43d988050a91207622886888a9329c43d982df126a02744b4864f00be01740308965103a1bdc60a9061151a0c841ff83570682102449c894103622e741538945195236d44ac8c3f19ba1d546b682d90ba21a7c71d8435012215244a44a8d903a259437b809d12d201e403b8c2907ba2a32614c06100be017460a9061103a259437b90e51289305640e896519ba1a7c6594b5587ba361a40ec7b3013a20744b44af18b12152a538c7b312c202744b486b1103b202c4ae47b392c21ecc35186b116a91ece4b082df126a01e403b87b312ca2bc4538834d10392bde2908af694e302744b4806100be01748308c2912ca0b7c49a803d06ae29c449c403d80f201dc01e803b1b7a1082538caf1013a25a45ce8a710f8d1ece4b0806100be01746489061195e24e432787b30fae1f6c37a8385182932be16f893506ae02744b4806100be017464890611852193c3d98cbf195e0244030805f00ba41844a082a71f1932fe02e82df126a01dc03a82070226160c0708caf813a489a648c09d12d2193c3d9887e988f0d442c480af1c0d) (ReplayFast.packedGroup 6 0x213443250358c0614242e88c451b5e18fc609852b0fd6457413788d0a00300ec52486ec952300ec18d869d15221a627fec5210b722bdc2d8814f1e6d376e0c38dda9fcf1d748604fd9869e394a7e3c34b131d3e3601d880f1c511c7601d871d1b1a2f0a7bbc03b088e3fd433986791c8a130c12b80468f7f0d6440987be9ec3139c24c409994b2206c04c8117011d2b463658ad09ce306f47384f598ec21ffa7a0cd150b7a142c39791e89e6f05f40954f0f8b720de43784ef9850609ec3764ed382862962766c6a713513ade22d857094431b745104e4f896212f43754e4b865a26726c3c7330ee9351628587a682db167c2cc816d223934de3a887f69a6b13a43754d0787ce0f948304ce5855a1e9a671c3c7055a0c22668c24b133d333684089aa994b07945fe4c9583c60862646c7eb0fce166413784d51819321e4cf82ad133931fe2fc863a98df27444e68989152a273a635c9cd03622622631ce4b130d30ee2dc85b1029e04aa60fc0410be930764e886f7139930163238c049823191c69a4c058d121aa4352899497cf137c2dc85b1029e12ec2fa44df89be12c42824bcf981616e42d8814f097e17d25e0c0d30ae52e460c2896896db0fcc8544aeb8c4a2d5a55dc4631b612a460c18a96951b10d42414a5180460872510c023043525a6140805e92cb1bdc3a289ee80d300ec313806892c3229c3e2495d855a2f3a4acc7a11da5255615f894092a307d48c24051857e01424a6c51d246917c601d814b008d17b62f680430be125262888ecc8b8b142c2e244c99dae13224a2c7a323ad21f61c9887c928307d4125493d8022467249cc01114a124d63578c88922b006c84c40518fc6014247ac0191e6d23460378d06903324247a047af8d66400234fc6a911a110c62188eb68d2b1aa45b645a980e641da1cec01b20f1048e19f90e282070ae484640cb8472088203dc43508f901de24184e1090d01d65f3805e80c30f8c4028c6c80bf00ec034405d80762e4201fc9e5143e3c7c4f9403d8692234a01dc06100be017455d9061007a255401d89610da600fc03b8935064a250455e8fe70076258401f803d12aa0c8403a4077807e0c8401e89550076234c4b0403f80c2017c02e8abb20c200f44aa803b12c233344a486d300ee0d0c1ad8941126a0a9c01f8965127a1bd433a81ab191d00fe01d896100ee0d0c4a0835b126a00fc01e8955199a252436985a9101e01e44a2807b07f2032c3fd87b50bee1604856894c81972aec125407b8076258440785a90fb501e61d287da80ef00f44aa803b12c21b4c03b90b912c901de01e895500eb38b44a686d31a8901ae2e88c12807f00ec4b08359020500ee01e8955007624e436b803f12922884035403f807a255401d89390dae018402f805d1576418403c80750a4a00fc4b28ca512ba01dc190832706662a4410d8941126a25a40f4924b12b2160c39791ae80ef00f44aa803b12721b5c01f896500ee16ec03d80cb03563dda065c06100be017455d906112820a9c01e895512a20b5203dc03f12ca017402f806100ee16ec01e89550dae32944ae8abb20c201e403a8c05067e48ec4ac8c11043a086c4b481ab039e1cbc3458951211d01de01e89550dae00fc4b28ca512ba018402f805d1576418448a807900ea23d403b8941180a0cfc91d89591822087410d89690356073c397868b0d1e1e848478ed314420e1478787de80ef00f44aa86d700c2017c02e8abb20c201e403a80770356087433c8357086a34c449a407780c2017c02e8abb20c20a9c03c807701960b6416a893501220e141ab820719ca105a01fc03d12aa1b5c030805f00ba2aec830807900ee01d449e85d10dea00fc03d8941054e0e7449a8357043a086c0d581cf05b202440918206873b018402f805d1576418401e89550142323c29a81ab086a19f2081c03d12aa1b5c92e407b80c2017c02e8abb20c233d44a28c7519a100fe2e8806100be017455d906119ea251463a8c1e807700ec01f807b12c9032e030805f00ba2aec8309177191d01ee49e86f500d625242e8803d12aa19d433981a1086a1ee4297406b807a2eac4aa403f807632944ae803f128a07d40358a21007a25543398ef915bd01ae55d87ad073900fe69b83a5007601ac01e895514423c1c3398d1b007d01ae3b2803b007a255402f80610ec62884575403b80c2017c55d81f50f5a00f44aa86cf0d7a00ec4b48763073a251403d8965074a01ac0818f0680f7382c49e406b807a255434a8473144238c201dc03b007a2554030805f00ba2aec83083310d7a25640fa87ad122a01e403b807500d623d4065894106be07541538305060202e41e0816f00f625944028d37083a25141c28f2707860b5c048807d021643fc2c18949129a028c7ce8509213218042ae407b807a2554367895d00c2017c02e8abb20c20cc435e89590076032c4a082a703aa0c14180816f0fc61a8c48a806b11ea24f437f807b0dfa2264644868f0c9636bc01c883714b222cc851889508ae01641e940cb807a2554367895d00c2017c02e8abb20c20cc403588f507c60d0449a80cb12ca24f437f8daf00f61bf44a2883705721a7c2048bc08d3f00f44aa806100be017455d906106621af44ac86a3122a23d460e87f9070a1cb4839881f0c961a24211845316b625344a484471c9d032e68188051032))) (q (q (ReplayFast.packedGroup 6 0x1bca6a8c8131aa133ce2be8d1297fb0eb46e14a9d8dbe161c1a387ba94c307848e74a318b0e1b646a649658fb21f5c2f4909692ab07a48cc80d114622a745764593837a19e229ec80f1d5d04c628e851f13d229844e4813113e625944fa853d1ce643f44db83c117fa164c8be89a28a7b147429e89ef12ca27d409889f314c2272428f89e90f52496c0d1819d24ba0f1c4db81e1131a25544d1833705d23a041c283b119e639d44f5525d8a3a147c4f4896509ba27d292dc51d0a7a25944fa8a611392252c49187a90a0e495c5fe89b7055a0f1c89183011b2a1e9c3418c0c97fb14744b289f50a3e27a453089c90f52494c5fe525793ea1fa452183c1136e2ff618b8bfd066e26344aa89a2a2fb147473989b706421ea40ce81e105da2634057833512e943f628e8e73136e0c843d490fca0a32c4c8be905124ab1cd430887e6a0a30f2c7889051199647ca8becb131e221fac5ba8613199628ec92a91f2a1fb0c5c18c81e1131a0cc419a89a312ea419e057830e9ce70c8428e87a9064e0cb419589a312ea26340578a2e92cb147409889f30a3e27a453089c90a7a27bc40585c115de212467a83850dea268c4b283e507ce017c3a88d350fed259637a880b0ff61fe4278875312ca017c4f5817b038610743c386748a7b147409889f30a3e27a453089c90f521704577884919ea33741c286f5134627ac0e1867b0a7a0bba29dc75d00bd14e6116805e82631ea47398131076a14ea098c51d1ce6147c53087a9134614e41998331064e25d44c689b71ab207845fe81a91d5e089c6af84031aca1f7c0988a488a73147453089c90e4614e44f5851f13d21ea4283906713ea41de4028eaea0cf268c15489ef1296248c4a880510f4e191c83b89ed136e078c9298bfc8a7743f4177853b242939ce739851d14c227248338d65076e095c0dc917ca0cf147473989a3035614e44f5872313de1ac428f89e914c227244a589231206141c92b925b0fbe1f6c37a88051d1a27d46958c19108a13741c3836320cd496e4d181ab1d41495e28e8e731346067428f89e90f520cc4193898d136e495c5fe525987fa3aba92bc3e313ea494e1e084dc9ce7147428f81bf1aca21fc1da89f50fbe3a3428e8a6113921ea47308a49136e0cdc74045398a3a29844e485390386268c0de898d066206ac0e08d650e263a843ef45399ce61c4c3ef85390cf548ee3b087f89ce70ee41db8e72a45748ac1dd83bd1ce548ae3d482ef21fa14ec39387de94c32984915522987022de60bf812c94c31ea45bc8a60a1fb1ea405882ee96f30e1428e922913d62de487e851f13d248ec1d78aef13e548ee5d69252a1fb147428f87a90086011473a81ab033a067c0e1925713460e1466289b707da0c7c8c7838296f314743d48b7921fa27cc91d86f50f8e0e14530c23114c1495e1bd838107e204b291dc7a90a3e147491489eb16f248ec33d844924a708c437692030eb61262925c3a30742011a91dc1ab033a067c0e189a307ba0dec1c18385074604b4662817d063e26da87ecb790f5208c487e52358d7a01d28f6c3af075a011a739c0470e4e39ca5bcc51d13ea147c4f489ef245227ac8f6894b1246240c3d48231246a0f043f48b750fd61cb439787370c262a6c37689ed19961bd485287130e2a04cc4f98f610f8e1f1435085cb039e078c5bc8833182a263291ac23106f60e0c6c58385029a04b4852806500c605f49018763237235bc33d89b70356070c66289a2a45348a4915523396fa1faa679c94b1246240c3e387c90dea1c0c38085cd0dda20cc39687430fd21f9c4f681730c221a9c679522b8a3a27d428f89e90f523a3426e87e707821cb46f752298a3a08c43d4922921fa27ca914c2310a3a147c3d4922913de1bdc3e3838514c148a63d492290ea21d4c4b2805f0f8e0fc46d0522993d21bb490dc6f510912de628e921b13da1a8c0ce81e3131a1ad45bc89eaa44f08c40d4521b8d46147435786a7131a27ac0de8b78a3db147490d89b7064e47b44d1521b864214743d4921b13460cc44c681e12445486e19087a92436488e1eb8316a4370c840ce8bc4a3db0c841968975073e47b2606c7e916ea303290aca490fbd484e90089910d5e280a900c6a70d6a264a764ca090d6a266201dc03b1d9147be01d91eea3f700ec8fd51ff807648028fec03b23f92ab601d8aac954b00ec55250978076425a393c03b0e4d429601d90a49b8b00ec6e24eaf80763aba845c03b21152f0e01d8bc29ad700ec6b54e29807638a273ac03b1ce93b2e01d8eca9cd700ec7354def807637ba734c03b1cd1387e01d8e1e9acb00ec6b24bad80762eb26c5c03b1b15372601d8dc8974b00ec5d2472380761c8a5fac03b17e92c4601d8b1097ef00ec5fb4a678076299a2a1c03b0a852a7601d8a9c953f00ec54f40258076009254bc03b152d011e01d804694c700ec5314a4980762922532c03b14c947a61229104a3af14342878a3ea35f12b441b519d8d4e06cc555824505a945de361874d08ba1a6a89ec9ff22ea287a898c6470d4e198288ec03b0bc6177c02350e38f5228ba86fc3451e5129b601d8a6ca18300ec0e490930cf213048fd50998f460c12846c03b23fd41e612c825705e141de521872f1626398426d83c7055a3a2c891913c90cb02ac1a68e52909b1424298863f204204f40728193014a) (ReplayFast.packedGroup 6 0x1af4367932106ee169c90143779df24e7c1bb84971e1d0dde77c8376a6430f742d147f58c3a4c222d1d3210da61fd49908ef90cde4a6c25f843508e64d4428f85a70b461bac23386bd0dae1b3c3b1938f26c14d4694d8ef926a244749ce81871c454d4694d84730fea4c8477c85bb078210d423386bd0dae1b3c9cf93a307ee060c2bb8cb326a24e0462d9344a74737dc63b9378a7434d144fa539f8b4a1bac2788762a73b1fd49908ef92536111c33784bf0b7610d423984670dae4e3c1fb81830aee32cc9bc538f8b7637dc98893788feb4a6c3fa938ea73720245c247f58b4a1fd4375539999ea26829cbc9d3272b33d44d65393816a0bc29c7d321088e4c8477c929b271e169c37593918eb64ca29c7cef9097e0f9c9b585f5029e16e49c6c49700bd4e2e1958a7497eb203c5fa53898496275a9c3c9e50a1227ca9c2c5f527070adc9bf5381938e279c02889a09a63278c4bf8d3113594dfe0ac815b05dd4d860329360a67f0ce499f537d9392030c4b8537ba4b64b529bcc24b26e7271c986852ea6230acc988536b900a2fd29b4c33b267d4c86990929b17f2147c9b4936b193e178488e851f0b764d9c032806326e54dde4ea89f313864dd65e48a1ea6e73dfc3b186cb1966092c4ea9371983a1f129b7c6651411388e1138e2300bd4dae88e851f07821b6436186dd26d632cc125935116c627229b6cf7f22394dae7bf87490e8e0f8402f5369a5362fe488e83e707ca3dfc3ad805e9d4b27544e18a111d4a2662990d29b2612061c2d2861b26414d9e77c83f6a6cb496c175536383d21a829b0c06707ed4d7e2bb8f370b714d764078ae4a6b7316c4ee43778ec61bb41bb87aaa6b3423417752f5a5ea28629abc51f0b664c5c9aac4730a954cc65038a1d14364cc4507535393760cb44bc4aa585660cdc55282e8a6a3275c4e282ad26494d3e4e98a1d12a2265a9a4d34913a93f0e7e18a1ea69b3cdc2da534ba6220cdc259933f262e16d29a4c9511331472e4db91cb13194d1e92d82eea68b272402889a2a687402447b5341a61a27245398970a67f0acc176533d98d6267a99dc9c5064e26c299cc81315c94cde4e890e513554cd61598be8a66741ec98b8112a663420450a5323837e096a94dd29b26464cbc77c805ea65f061c0bf8b48a6570fbc1f8805ea6474a6c2338473086a4c8c35e84450d9e3be402f81871df2017c0bf8183078215dc2d9850726564c4c97f932d8fd61fa4979872f25ed4cae77c932987ce017a993c9d3138e43bc4b85325933628744d883311336284c53a89c4a6474a6c60592ed2643017c14186eaa5db061c0bf85b4a5374bb428f84970dd64a6c2d8531fa6364c7612589d4a637092c4eb89cd139e42044e8531985764c4405881bf008d4c5e0a5812aa2c313a48b05315837606a25dec2a9177915262a486a0a5db125c976530b93c214244f7530593c226ac5a6897ca5db4bb498283c122c24c2a989cb110fbd4c4692d930f866e0ba2986c9c90a12271a985c065086a16d42d8812b0a0e0534233847109e61cb43ef87e925fd4c26290930788e6119c2b853058c42119c238875b09e54c0e2e889dca6030d3484f52ff943e4bbc4f34ca7994e26c297ec6651415329e4cd8ca714154bee50f860313e54be630189eaa5ef180c4f652f59336282c5098a9513614bce50c860313dd4bc64fa916f13cd4bbe2e8852ea5db125c90152eb8c0627c2974c1e103514b9e17482ef06a202d283fc1311fe9399e83f87a7079a399a972ca3f06014b8e02392e1892a39a296fc18302fa0e0a96ec17d01c14b6e40d92d6a5b31a9c93352d787860f1451d52d583920d2c17852d3831e18fc0b880f4a5a31bdc33152cf85421b1410d43b794ce0edc2f3889d07ae04a420c841d0682066a8a1c2b5228537e66fc854ea59b316c297850b13d149b6023925b24d94b2e0dd8c94a59312fc92d52c785621e9a962c6cb25871d5456152c18eaa20f295fc57f256e02bc2a584bf1aca425c95ec1c505e14aee069805ea573221c14643d580b6226c1ea52b7815e412a777c6bf0d31046608c8eeea553331c945c6270c4a017a384c03911be1c223f9d28b00d3189495487f30fde01a415d81f1063e15bc73752a98eaa452a945d28b0ffe4aa46b7528b87e60fd494552b590b6047a959cadf0fb60ee439352b181aa0d0418e4eb78af63ada957c54d1c8a02ca956c29504254aae068831ca553035c93e518987ea4622953c74f0d414a9606b83e1063d4a8e2309296a5430f5c1be529f952248f294ec15103354a6e27881870506017a94cc38f14ad4a5e1f0929587be017a49ec09512794a4e35092918eb21d5c02f474f8e9a1d3c02f487190e220da947c0d707ea35ba946c2b3067235ca945c1ef00be1d7c710528985660ce492f52878766066a942c62525071d6c3ff5281849e0a8a93fc1c305d949f63af876100bd49ee1f687fea4f3271c4da89df2336262a139c273054549de261880f24ee107420c815506b6011c1268db306fd49de2618253008e4714138870d054549d61ac841908360a6c0aa8046a4e70d0457d527187ce1fe2937cd530ff21d4402f52658faa4992936c0ab05d5499617580ab1749497e0f4831aa4bb171c2cf525b87660ec40235199839e075474189baa1fb43f42d9517d8a3e2d2487ec5b1024e12540234e738346)) (q (ReplayFast.packedGroup 6 0x277c4f08f5d13694e0e15b93468feb042c13b8447097e19bc21a85f50fea16ec9b993f719ea4e0c9e653ff81a2017a9fbc9e518b627ca9f9c9351365042e13b810b0fbe111458853ef85663ca46de53e985da101417753bb93a201444d54b198a422c62984c9d50ba2271a8a9c18522a54c169758a1ca2a705f42da4fb99f72279a085c2770d9e09dc35e810a841b4604106841c9c4702b42a5410ba60a042c13b866f06ee1b5c22288152776388c8a99163892e458a8a9c37704ee19bc085930527ee1b5c40a84452776388c8a985f70f560adc9e08ca12711454e13b86d708ee11cc1bb85b326124b7498b812b1bca4fbc659835e9c471ea48a98067092e458471186eb0de24fa42da82a327e54eee03280630ec6390420e819527754ff69f387e6a2a714e48a953fb8c0627229fcc2b306720ba29fbc10b04ee19bc21a84470dae11149889381263a0aec2e88c9b26f14fd612883bea7e31a043f353e3851a1dea982c10b04ee0e1422386d7088a496c9c090b32639454e3768969035140163d493ad22a640128acc9ed14e625ea802d3f100bd042e13b936b021534c63bd823f0ee5042e1bb93e30c464564701810b0a0e1ea428f85211a621ffa6cdc371200a0db2698c72d00c609dc3378377086a1a8c36b8445260a06a40f993111ab2366c6988a1aa60b1ba411385b51fe704940234d9ba62235649ed93cd27ea353c0e78019260a45bc18f902913be02e47f98d9aa7eb4f346a79305204a40a48b78ff30d1e277a7f9d16f138e0e2c7d28901138e277c4b9898b19ea4394229833520e612bc7f94d4f9392495c67a410ba7c6188c2d98125220212cc13b9159277a1cb40be81750f5632cc15282bb088e12cc02382330b66045421a86a31a9e02dc23984770dae042c9ed8d311d2a2c749fa93cd0716271c8b789c8a7eb4c9c1b8836d0f92099c110925710ea4c148148fdea2b3188c8ac4de5829a37929f9c14908394f8e1bb915f27c54fc63d481eb063d46ce0ab91b2a7df066408553cd934645bc4d053078a761fe292bc5d113b1353e30e930684ef495c13b93a31a9e1ea428f87d70fbe112c6058385008611cc23b93cd00ca018c37586f103464fbc3b183b50812103c6af86cb016e044c643824b264f4c9c4cf53ef84ee4e8c56f53ed8cca198437d93eb90e206d29ecc533028a14ba9e6cd4f0a3e112c0218c0b04ee4e8c37593e90de14ee615689c0a75f39bc02f5341892a4c4a97fc0c71229398e4fa89e7138a42b44c14d79a68226ca6a7c2772746353c22193129a9f4e8c6058e630b6109de92b8377086a09dc28f8bf90896302c021847308ee1bac37893cf03464fa4032819f043e147c3d485070d464bfc37087630c4616d408a817502fa4ee46a780b7016a0d2c0884d4f82164ebc6438d4f13ca26bc45789809a9f4f646a793030ba235e29d7c34b05d94bfe39685210a3e1ea428386a30eaa1b2c9e692ff275e4ee42da52ffa5fe1f9c69687e925e64e9c37b8cdd0c661dca9f4c12b0a7213c42da53cf8dd609f43784d43864e0ccc4b74d2d939a11c652189ba84ef495c9e786cb08e209dc03280630ec6350a13bd257279e1b2c696847104ee397c70e863084ef495c9e78d2d08e2205413b53e78b4a1cbc4df8fed9cc227422d2c9cf1cc226f213bc6cb0c36017c2398e6308860ddc21a86a304ee152c88e85a504461bc213bc61b00be09dc2fb82230dda1cb43f38cfb94163fb467d4277808e055c0a8805f278209dc20e5359a1ca26b2238c46708e24d64696862327c54f964dd89a7064e0b5a9f1c05f27c31d749e04e6397f2112c60580431cc54f6e4f989e5135e2d344c04d4fa7b24c0c3308c1d0f860dc2696d257279e1b2c6968bcf0886119c2398d4f0b76151488e8d1327c20adc9ed53e1a7b24f7e50b89f3142237fc50f53dd837206a26a7c5b1092e152c9ab8d4f27ab018c3b14d2da79e2f3c23b83771a5a4f5488e53db838a4d1a9ecd3d71c7a33744e653d793a233d44d553d58ff61eac9e9c29b034e06e40d2825b0812084a9e8c6f721c934b62d993cf08e62f3c23b854b26ae05f40ba8cb31a5a3b029e7d25706ee10d43708467279e4f4470153cf8d464f3a9e8ce1718da188c3f7915b0dda09e402f53cf99664f3698e824b183a273499e8668a7971d849e3c1e70d414ede0e282e8a76726ec84089bea4af2fdc1bb84352766141c3d4851f0a42302c36186dd0dd61bc472d81a30e8a1e1c3a3819f0a724f1c97f9257083e065c6ad52578e5a0cdc92b89d3139a26244e793b71365495e3969256a7930ab48b552578fce180c92b53b3886a4ecc36e86c319664f1e12589cd13124cf480389cea78b0e2c1b853c38e921d1c02f53c18a721bb29dfc2270de14ef609293bb9efe011a9dcc17d03460c7a9dbc1d525b14ed62d893a90b6d45661bb9158a7671d141bb93b190161fe26a7c5b31efe17c2698c9e30ba234c2643cd4f190d4ebe3d4831f062e0cec72c53ad862e07ac02f53ab878e26d29d4c181262d4e9e4ea83c713854e960d889aea74717845fc539d869e0baa992c9bb064e269a94dc2290de133ee5058a1919f6287a2d1c9c513620a9c9924377a5360ddc88e85a307b20f6c711538fa0f615da9b0c9f3135e270c59c8980a6b318843ad8dfaa6a31d1437653218c3a37da787c2b526b10dde94d85a317f2) (q (ReplayFast.packedGroup 6 0x1cec3f483c107920f344e689bb056a0e7c522920b02523724a0e805e91bb27744938953120e1d94351930325f2181c30491250f9209148cc873b00b628ec46e8fb30e0946664938953120e1a2c0e991991f9e25e2a28c4950989513e25687c4a35f28244ee892712a6241c35189a7289e1e84325924d2606449453487c90a5e207c1c891aea49b0e4c926544f93ba249c4a98907260636bc303860914d21f241c8944f0e7610daa27c68b03a610da64ec6a3086a3274085544d98d245ac284816f010e24542ae544ba24a17446858e3323d21f227e5c6091f95512621e87010cc1511e26b8555085a115a46bc3311996235c3838033233a0aac8d054458ba236bc5348a52a887264464489ba9bef15ec6fb540181722c7a5a1d2970631129e33584a70e262d0c33d4ff7876a072c5338f0696871c4c0cf86f1092a4c4c0e08a6694bf072c53387de8cdb0c847fb8e7c8b47274452189be894f1b5c52f84a70b4619b49c44a5f894e287c2d189d70cd6297ca00834b056e2d0aa00ca1d13624cec5424a5f8b46129c4eb89c5055a1b3c50e8a1f1432284c498891112ce266c1958a75078a0f0c52f873123f7332c7ef508b8bb617644194a5f9426075419589d7055a1a8c1828a7507860f144888967126a1a3c325844d14be4bfc4fa4a5f817228644eb89311222259c7ef8a550176297c4c144a78dae422c2d184a713a6014433689aca117129c4e08a0f0d9e285439785a31486274a52fc52114bd32662c48a2c96870724845867a894f2d0c253866d8cd647dc33687152621129e5a185a30d9e19ac35186d7094e32628fcc66d0e2a47ea7fbc0ab05e1129ea0084a727ce136c3f28ff7137e1cbc4de4ff7855a33e48fb86f5214a1c5c3e2813328423fdc39787371326277c19585d9224620627fbc99527162832253ca430fd21f9c4c3891d11fa24fc4df8ff723f21f1c3e2877324620e3c2538f0ca883192c3444c99939e27444c489b30ec61cbc49a87a3193128b628f8a2c9687168c36786d704961a8c36b8b42a68b15e4235857296874eec4e7872f16863414622934496874eec6438e951686326648f8943139e26244d9872f126a075470991230fce192c182868f0ab6135c64c543f9c8a4292542d0e5150a2ac2a1ec5bb199150ee4d08327136950e62908c76a843147c0589420a0a70514829543787160aa41b55435a146343aa15c331066a25b27f2c1d31fc91d8e4c4832b136519ae335810a8b471d8c3368715214a049ca1585a32863492c950542b824e0ad4846937f07021b9ca1845a38ec6429409387170e2a50ac37a864f0dae168c50d8caf2865168e09386f50d46168ca19d24b28621b9ca14c2bd0701168e2dd815b0bc62054a1985a3078250a48e28271054550ce3e2890f125e28444cc89af1386285c4f2872f03aa24d43b989590d1d50c62db87a9285f08c41c0542da1fa16d43d486e707014c1e18f831706824c1a126c3a1049a0deaa15c70b0ec54a8615c92a0a853106420e819906bd509e88e8b48a84b188469b5423892a480a3b1c6cf057a480c1189423092a125c37681c1008e1d8c0938ef919f9508e90182310352125c37682810ec5508688e854ea83f0d3493650db8e92436aa0ec4970e8e1baaa0dc3910f914fbe6658887051d307e0228c1ea7bb185440c4f0f931607544da45ad9e1e0ad412493ee86ef077c9ee410b8b5a12fc1bb810b2833492c6f35417a4960dfa13cc27d04f21a82a0ac5d11369504e15a839f069e50461bd82710831503e150833f082d30b64da8c2d12e5082614a841704120a12a06c9a10362262a9f7d08d06f5354e4f789e1137e42b44be4b37900e354a2d6c10b06ee2cdc90185ad19fb0af467e4b3782164fbc87e822906ee2cdc08593ef074243f2a05c5b10b6612cc0938046a8130af4118805f280f04a41c1540589da13c435053a5a74a26629b9d37313c14fbe085837727dd500e1128046a7df480c3d485af19f94f3615a839f26014d6e50489eb26064d6a9d1cd4b186109de37593cf0ec5042e08593cd04ee4e8c40787d684ef042c3638276a60f454c06d427782161b6413b462d80ce18b213bd3cd260e042c36f8277263d4d2e0df82f0976f42044e6427799a609da23bc1f1062d09de9e6930702161b6436f86c7263e042c9e686c70db211dc239844b17f24c1c1bb804318164d2c1a78277176e31741744bb7869e33643788521033e2edc6ad534b869e302c5a582b3210e454c0ce934b27de397c37554019422285c7ae89c2968701445a189aaa7ef1cbc3475163930a32244ce4cd9a79e458c66c534da69a15ca5dbc34f176e103c5e9915302214c1e1bb810b10124c1a637cc6f133d4fce0ea8210a60f1fec3108623260d4f36369810aa7071fd44ef5379a4ae27ca9b9c5d1142d1fd62e88a1084ef1ea42db864d0255042e13b866f02161fd435e86d70d9e4f349bc934f142a2874507872f13a612fc9b953798bc216ec21a938326f24e2429093bb2702092c4c489cf0e5e14bc3d08c9f27e54e0e2f38a670bc212fc1dd82b727060ba41a680b4a79b09dc9b587f4a70b1ccc66547f584ee1af413b86cf0fe94dce9888a4313811fd63fa810b04ee11cc25f85bb0cde10d423384470dae4dcc9c28df70bee092c9c489cf173e27429c2c4bf27094dce9bc937326224e0c048853513ce) (ReplayFast.packedGroup 6 0x15a49aa9461a406379c24a924aa193334c8644c4f807229644618c4ea89b1ce422a8688989f28ec27e8c4ea8672d4421f50c9847e286c2538a07141e265c35189e32192274ca19802d2899517e1598337062d513634a86472892257c496890d21fa1faaa19c23f141e129c50389971436278c32386952192274c351944912be24b448686070c12514c51d8fa514b14326a198b6b219150ce2fb93050ad24d54864d42321914d561ec8fb387b6017a2b4c7470a02116c6fd423f894e08fca3385691f661bd438687111b92282488e88b7134e439455289cc9f6715a4253823f28ce3ecc2f092e128be51827d9c4a70ad208fc7d9824b139a237425385691f6608fc12589cd28ce51328bed11d22f93ece2b484a7047e2824085892712a6241ca338fb31a161fac1e090c9139a38cc73085bb13764c6488a4fb3a8ce496c97c9003223a37de14f8c99844e4c8a2b4c23f0e4608fca3385690e22372488e88b70496326455289ce993322dc125911d0dea191c552899f218a2622552c127286522de88e851f284202c49aa45698ad208fca3388b7154a092c46e89ce954b2844484892912ae042c64c87e70e5a342c3f583c12192273c2d28e3305660cdc92d85bb23023a0473b9464916f1a8c3b2823f28ce15a408588b713322a94125898911bb1fac1e088dc954b24dc48c88f91a16447c6a5802d243e08cca108046916f1a8c2538765047e519c2b488b715492fbe8ab899e954b1d947d987eb0782237498e94530c8e466457c8bee91bb519ca0c48b7a4b6191c3518af92332514c01687eb078243246fb896313aa4e9c1b782b3066e2a9445b91811d0206ac0c580471556127446e4df79dae2fbe34a911f005a342c90f4569847e519c28f85f71bee4bdc2bd85690e224474a1385f10a9515a6351823f28ce37dc4c992f70af618243038a11121224a44ab851f021615a44e7824b1f4a3264722854712f6011c2dd833504661f1438088191e1a3efc3f481ab04da2a9474589bc8ad317dc97b857b28ce147c2b4924b0f0a1e1c3a3874900be2fbc2b954678e1e125428184430bbe13126fbc23f0bee37dc388911d284e17c43238c9d222937de085823f0d4637dc4cc8603131a15ec3048607126e246447c851f223e352c51d805b1a1e226c565946713123e9452c8e450466011aa33c64706c215a439692670fd21a241e8944726db0be43d34df78216191c11f85f70d462be48cc9453289a4db43f2868919121134a318695223e519c3018df71295519e26b817300b6226c87e83d0a6db1fa439685f726da5192a26d24b0ad21cb43f483c1057a3af22b4c5f7289a492c15e8568a8cb2d2488a93bd262d518e2fb8df725f551367bf917c8ad34474114944d0ddd08fe253823f0ad2280c5fb8a1113be242449489570eca1fd468591250fce1fac29587010e0609bc90f456997ee15a2a2fd1ed0e1a1f7a908c5bb0a5e18ec252945f2421518612589cca8bf1ce4a2ec4cb0d1148462dd8a670a6218fc31d8233242151362d58380a5c3425c3ef4569847e129c3b28569120e254c49389dd14124c0c68591250f921f9c016863b048a1cec254921e8ad308fc3b286a30ad223e448c893713162664685911f224a352c0168703243d15a611f8ed7047e1d94351856912422794480911f1a161a54a29802d243d43f67d28f0c949b332c3218791917e13f22b4c647047e1d9435187e70e5a1ce439d8af9193a46643f5944d25c215a424d870f092a140c26285bb0c7e18ec8ae8a4c8ad31fac3238c9d0d4643f44f9861b0c3e017c2b489af263a32a41178d828ad3187c30d805f05320f0492d90c9274e0cdc15994591e522c7c20c80250ad21e4423f52e1847e1f9c396945d00864b82a2ec6a3047e191c57c87e70e761faca2683c121fa27cca2e94192639517629083c124b643249d38337056646047948b1f02ee36cc8d885b2a1fb191c8cc8af9223e43f4a254f978bb63e5a864d08d056a3af61be837b024e500a11fcbf7047d23761198706847f23742fb87650d4608fc4ab89291212264c4ef8a110fea4bdc89286070c121f2438087031d7a3d347df832b066a26f47d8897a9f7f2fc43f4826104d607f27a6c65f0a6a14bc0a18c329d7b24a44ab8ccb1e9a206211fc8dd0eca1a8c11f88f9123224dc4c589990c0e18242e8911f224a352c3818a3b1996515452c88bf219108fe46e85f70eca1a8c11f832b066a3efc75e92fb13863ec44c04ebda8a61a5475e945c9f7f17dc4da89730c063efaa2ed11f0c8e466457c94558c0e18242e88ccb201e1f247a6c8bf027e235e27e8644847f1a8ca29864723322be43b28f4d12c62794303860928aa28ec6658033006e1a7c0d7823f105a199410281fd0876007c0e781d51eaa235c8d089c3135e025415983370a620c6c31a80b901e13d367a68695223e1a8ca29864723322be430386091476332c52c88bf0bae13f43e4945b827e1912a2cc3370566116ca2bd29727595156a29864723322be43038fcaa8a7074c39d9266a35f12bc330511f8e02447c89851998036006434650fd8c8e512434a8af9036249343328833106e10ec7859151103d3ece49d8331204d23762538a0313222fdc46e4ed394ce43f246eca09235e27744938953120e23743d08fb32606181c30491250f9214bc2988a3b048a12b47694fb384ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc509864706964b440d58bc70f8d37d683c911c9b4329cc4e243a787823682106c23f094e0e9c5028a030e5e0834638d2f90fcd083625383a7047e1b8410689a714122814501872f124e254c48381f50d46310c6d787e721ce1fa430483c10ad2384ca3d89ba8ad3016c7f1888b27c5083629084a7074e282411f8a0514061cbc40a86e10fce1fa42fb8609078215a4a3d8d2d073e335c6d9820c8ad3439c15f872f124e254c4838583218e3b0c4ee9303137644943e48e1314861bf48f481431fa228ea1d3c23f094e4cc435183a70ad231c495b90810dee255c48489a925ee27b43f387eb21ce1f146d790890e6e175441988191afa05bc2af85630a261162638c4a7047e1b841a586a326620e9c2b492b721021bdc6388957125224246fa87eb21ce1f143e383c10baa0e1487e9181139e36cc66b52b794224ab697d8b9e9f974ab43f64c71a1021bdc7a687c50a3e16eca46456992b6242c4958a17141a4bcc4f78647223e342ca3c944d1a96487a1d3c23f094e4cc43708c710d46154c1d385691f9637d4323872f210226044d786070c120ccc96c88cd12c624bc0fa87e904d64ab468788311596008422b944701e6108c3d382c90cc931c6253823f0dc24cc41d3856918e23f2e9f690810dee51a44d44c718b0614842fb8ec318e2243c4978963142226bc4e1872f0c0e0c9c15392d903ae46744668fcb089a518c4f24c71a10226a44de86070c1233742ea85d72112384c40c45699356283450b86a30ad2283450b892b1216256c88f90891b5e1f9c3f5802d1e1a1cb41e08def13a115a6495890b12b6181c304911f211215a21d3c52106960e9c63892b725924fb65cf8a10a59315ec37b8cdd0b76152c2a387c70162110c1c29491008d4ade6388b9f1e99431e15b92c898e31a8c4ad890b1256285c506864718e225f488f8d0b28f2352c0168c4e98e32834323892b1216256c15f911f193a512c95b89e0874f1a8c63890c7074e37d650886f70c0e182466e86330baa175c3be87730f8e098c11e8818874f0d2c15f85210aa607d435186470e5e4204487892f12c626043038609193a3d244668b5d039e37d44e18a4327da27544f2857b074e44742a34df5856637d29f6c64703ae3f3c687803315964fb421d8456a18f256c485892b142e28344be86470c0e182488f94791a96332c45f883309fa175c8634c718a42008c15b92c91e9a191c2c185f70a42515464e88cd17ce31c2a2ac6a3141a352ca2a52c9a56e52349649300a8ab28343238a171256242c4ad80e30d46447c64e92b7194e51e4a2a5469942243943f387eb139e511639683c11bdd4ab61e081cf01720bfc8cb89c283bf077c9564c2b864e30aa991c5d50f893d365068a03142237de4ef87f519b936fe0a8815305d5329e4f0908113c91e1e4f7908113e508fe5fb86dd047d0a7604180a6847f08fc50f84a71416284c323829d13ae092c3c3948b193a445405894671b92496c6fb80468f0f3d344eb429d894e08fc4cd8a1f053a17dc5058a130c8e287448889670d461e1c2928ca7136206c419890c50dea1c043818665264627d45a88dbf1a714c8e30f8784994f282c5098647056a0e7c6ed9323193a400c318884d89d213c454d4787853a17dc253823f142628744f385d10c7e329c15a839f1bb6520415a839f1bb60afc2fb92a119ae27141e083d90656075402f83070c36058c42689f4853b2fdc253823f1416284c3238a1f288a275ca44948f193a1e1c4d890e519ea1bd42dd829d28d11e1e253823f1416284c323948f193a5224a228787069644741d89491856e4edaa47c23f291251144eb84a71416284c323824b291632743c3d1150162519c92d8dc90f0d52362c4920ea91708fc1258a1f0b76447414f83b10f8a1bd464c5489847e51144eb8a1f094e3d364f385d11e994bf667a89b09e9b1f244f386a31f4a282c5098647289224444b3838d10661f144988f4d25fa521e21d94859e164b1c52a5483889a2e62a22d48324961c3ca114ca794161a8c3239449136224c4488896721121b74653843b28894c8e2f1911d1b9208a49918380a8cb0e7ca4153238b564efa3c3c51f0b6212545a4810b28ca1e1c3749115264617c2a41c231057a379c1c0817f2903049c6e487849efb061c7be547f84f60df2095c12b0b6951f628489b49ecb3d943d3547b867e365aa3cc7030cc609043e34d978576365aa3bc2b907ae3af69258ebca8eb0b2429950fda8e243f290cc5d5243130ce29a852f014630caa39c51f0a8d0e9e1d381c5056a0ba2a38c703071a1f1a11fc6dd047d51be3e290e5261151a628f911d284e16c424a85f122294e8e84488328f0b50743c2805ea1930adc0dd92e68f0b1d249e0429d96920a740208045021604ac9de817f02ea2a943c2841f06ae473488a4aa58372089c12d45699b5e4e8a11fc5690e1a08fc55289d3143615a437a87111b92092c89288b713c52a9611f85690e22372438790c9223a2a92864ca1b0dea237689289e2876f299c14f83b68ad32fdc11f90c9269e08fc864946911ba519c2fb824b260a274c2b4924b28db4d546f35469847e43244d68a1b094e281c5078647132e257c496890d0eca1a8c4f194690ba2512434a946c9bdf0af46f7546d9b5e00b43f3803914b21cec4618a3b09fa51ae8ae8640a8d317dc125930513a6) (ReplayFast.packedGroup 6 0x83437081f50d464f8c4d8921f0dea292409985e71bc6279c28f8e970cc606cc6dc8c9d2006153c7608b49215618c40af8fe30ee61df43988d7e9d2f02b4a314de38c8e36ac15591469b731ccc933825f0ee934ae37c8d2b1065350661388329a570b64785865f0a6533662648c688a4f1ccc3b38527147531f63238f64971b026c49c4b4f8df230ca104c209094e08fc370820d140e280c502872f124e254c48381f50d4631f44bc91c3134e0ccc5a78b8d0dea1c64524871b00761dd4695813319b227345898d890ad20e1c11d8c1899b304cc37a87750666249c4a98907024e50b4a1885f713760a9c88d8d410ad208f411d8cc498fb0824253823f0dc208345018a050e5e008c5c68a4903321c6c3f385f725f214842c18c7d1da634b25c6c4a7047e1b841068209169e280c502872f0fce17dc97c8521268216c25a7c5e514ce2c44a4042098412283c11f8a150e5e2e344bf93e3135a08343518cd914921c6c2f3803b1b72278c5a792eb0fcd2d3e28f872f0af6152c7608b4f169136e609986f50c8e257c4968db913a63b542878dab8c8e36aa6dcc127285a4a842fb89c11b7242b44f84db98a422cf42db935521c13366106810b19b2147c2f0911518464c4c24a93b499b30824507864727c626b410689e31b72308c4e98cd9159936ae55589390cc12b364f886e78a123b52104c6a327c636ac4d48b8d12f608fc506820d243e523c37a8d2b1f9e277c28f82090fce17dc97b85b30af63a5a104c20d1b5608fc90f86a3094e1b849f18b8d291e26a44bd8a0d0dea34ac7e789df0a3e2924099892912ae1cb439b8de30f42192456689ed0af6152c760815702a22d2485585b70bee187c37387eb00be0f041044acda3ea49045664de393521a8c69589091252293c64e86610366400c88a92f71d822d24855863102be3f8c6f188189f9f1c6c5248333141a242449489572916273c5328127285a17dc95089bd054e350488d90ef191e09047e74e979d82152a6d5c6a3094e08fc370820d27c6487c37a81f5149204cca498e970e5e191c57c8aab226240a43ba8773119646644668b5d0366097c27c80391076108c45488b310f610fc22b8dab03b13a5e11f84a70dc207d410693e3171a487c37a8a490266524c32386a3291e256c485892b193a44c4a44851f222a400c760815725e627bc5a490ab0b6e2d44a2686310dce430c4e88ed5265a145474b54898dea25f433181b3066624ac485895b149204cc3e089e1291210f449c8361107641cc448839aa927191c35189ab1faa24ec47d86630eea3d2411d93eaa91f1c6c533548b86660aa46c48b13184e439c8778c8f04823e7290fc10b047e36e4a458495243e5142a45c20d1b724c4a66ccdb9041a08fc2909313092a3362a44c95b121624ac4d5897d13c2274419980a105521e9c7b282d70a1a143c0d98389103e24e441b85cf0a69512e4cf92c9982625c2923c7a5191d36e610685e51622129c11f8db90dc148464cf833312e136ae5558939018e3c7a5c6cb8d141e36ac11f92eb22772e7c50a4db9978e299a6d5c4a7047e1b841068357004614842c1913b094e08fc2c185210dc236ac1064b8d894e08fc370820d171a2834494895706ae038c6dc84790b1211cc2c189df25ee27b4284855f289602e49088a490332081c04885330876439c99687e723ea05bc9645211a8a24c4a6dcca0d06ae008c071921125ee27b4a258db90216327452487a10332491a6dcd47313be31a428480b90aba0444226818b1b71512e48485bb0bc2299c4ef8233289548461ab80230a42484489dc7191492179c0cc8113022202b40a58b3d227548462908dab86ae008c6d587df074a2c441dc84950b6e4ed479b810e9b5717945338b11178d2e3690884a7047e1b84106835700461a8c5c6847908e62d740e78dab0dea522458885e528a15226a4487de9b571cbc6d58aaaa913299ca40c71b178d512e3018f1f18a218fc09e84c8971b08fc10694812422129c11f86e100462e3437a944aa27714142db85b3181644ea5c6cb8d0fbe08325c6d211094e08fc370820d06ae008c2f28a670e360a6c5ae8b8d039e137c282821309ca067c3775211894e08fc370820d27c64844a40cb110076179424a810b098a487e27f8276a423484490f858325e61f9a90fd2110c8e0d5c01186a3243e1c64524819902260444056814b0172278464e86891e3e11344f7847f167a141290fc6a302161f7c32385e514ce0a6c9338689039e1134109847f033e137c28284e50ddd48464d5892b1216256c32386a30e721cec90f85890b06278497989ef261648447558f1f0fbe1bd45248663226204cc0d9893914b2031451d521f8e761ce439689ab1256242c4ad864706ae008c35194810fbe1bd452481330332044c04880ad13c2198c0d98fa12262182421e921ea903299c38d8f7ea8d316242a354638a3e2bc2a2ac25504a2084aa25c72f0d461dcc27a8b8d8d46191c3978c9d17194f8e10684a7047e470c37052c98e6e2b328e1c34b0376470a95bc4350cd1470e1da888299f70d2c1da85e114ce179c0e29392978f0a6c552420d894e08fc37086a3266208344b389111426282c50c8a1f0c8e1bdc5e389b1149e06cc7e88cfaa30308c415e81a9039e078434589c526761cb418083c11b153f463e382c523852f1e50c8a0b143e)) (q (ReplayFast.packedGroup 6 0x271a45bc51f0bc235aa1fac3231359025e45b820d26d622dc335878b012e083450d88dd0f52147c29089e3215638c43ad875d00be0fd42e8939703e647dc0e186e5035138c604b88dd0a3e278c3d48a1b116e19ac10687f70ffe0ffc71891f91a5f17449cb48dd916e19ac10691af148e16cc2d8849511ba1d7402f81251a5d237610691af0b6212542d98a47116e23748528125228e017a8d7c097143616ec6599396a28f0f943ff5101a72e286a855c6d7116d40fe1f387fe9a5f011c0e08f6e8b4f299c2d3871b277d2e360518b8c916f083470e88b691bb4ef49e048b7812e281c3c58a1514361bdc45b851f11b922de04b8a070f16285450d86f70dc2083469785b30b62125481f89ad11ba496c1a590ab116e0f9c0ba8cc8a07f025c503878b142a286c37b90e513a534be04b8a070f1628546978a1a9feb1ca40e0867a9f9f072c33d4ea583924cfa04bc0971c3a083271ac9b5133a304c4b74e1d900a38a26fdc4ab235d1fc64d38647135105fe0e293f881fb1d6c70e40dd896a16ca04bc17f0e5a037450880970dae26643518dfb041a1d6c3ae805f02be27544b1890f0cd61e2c71a89f307ea270c156832b03aa3f3c53a40dd9bf6025c36b817f041a1d743ad866b0f1638d402f83f50fe219ec0cf92810de2125475285a70b5e07040e180471d2a03749848a85290103763e483e7032a0e140c4841702ba03f406e4ea583421eaa1fac3f5193e1ea46ac84630b1e009423f84df0a0a1c5425d867b033a4c1a71ac521268a1eac02f817d0b720684371867a9bf7025c36b817f041a1d743ad872d0cd61a8c28f8dfb1c6a27cc02f815f133227545088963121e1eac65982a505763a544e18ea503aa3f3e1e1868f25fe0c1271ac20d012e19ac0bf875b0eba017c28f87ab0fe2068433d4dfb8a3e15ec9a2914d0a9a391415b805f01a602ca6f1cd4f13451fc637a90a50dc61f1409285bb0b6905fe04b866b0fe205fc106878b0dd2270c6fd8999065628440ea89d5055a258c497890f13ca378c53a89f3078a0f0c2848305018e1e9c6fbc64b1036245481f855c8fe31fc46fb8fce9bf71b5c04b417f841a1ba40bf9101092e1bcc375821f0dea37ec1e087fe9bf71f142dd9309282a16d4156811506e5378e2908de308b62f9c6fd4de3841a14846f1417f812e0834335817f0ffd37de28f87f11fea2d2423c8df682ff05fc3f8c5e30fe137de09290a528a24ef26f1d1471b812be624b88d48fe3429471846e987c61ffa236c5091d350d9e24b8e34812f083404b82838ff61fdc1419390822f05e40c18110812f1e2c04b94930dc2083435181170e5a1d743f88367142e243c4978963142228244ea89e500be191c9338f4902be1a240e791bb138611b415681d71bee27cc284845508a628ec54480990df6198c2b4c23b0ee911b60e7844d2376191ca4a85bb13ca27544b1892f0a423ff42bc91bb092a034c4e185f513020ab4099815902b60cb498a89af1bc6028486643678f16524c04b820d022e1d743f8872d0dc21a8c2b4846d00be057c3748df706ce4dcc9818f110c8e2be437b91990f8e36e43b981471fc50d9e35183670f9137de29085b302fa4d12374d30926e111b62dd872d0d461f24374846d06cf0e3c1c687c506ce37dc4a98a0526b61bf441b88a3088210a421186889bef191c37b926708f6073c8dd46e98b761f241c2875d0e5a1a8c290934500be05f42dc84950dd217d40ac846d19ea1f146fb89a7262b0d2c0dd82f09bef1bdc93393d7039e0adc98a486d86964d9208bd493022d15a65068df7140511ee9858ce5137d11b64e689d1224e271a08bd1010419025e28f852529261e2c37081f5041a1a8c236847b142e284450489d527a6045c5a485b1092a1ffc396875d24ce017c0e7815f024a46ec02389c30466025a08bd3d314222824351846d13aa285c29281f5223a08cc880872d0eba499c02f81cf02be025c8dd89c2812f27cc50486470d12114c22a8f4924ce258c497890f055a075c5448a3f0ad2332c28a811710da227c047843f012e06d49b751bb867e0aec18b5101a7a61ffa23dc20d0f161b84a49851f27a611ec5068a03139e1bdc66e85bb0f8e43945a485b1070a26a424a834b291a22dc6d98cc98536105a23dc51f0d461ffc396875d00be33245a49101024a125437186e9008e042c0dc829b04b60e1420483b11b2e11ec0e78c8724ce1a2c4838953124e28144e689bb134e4c949f2864b1fbe46ec3cd447ba8aa11ec2a34cc98b7633242dd87c9070a2f1c88e53d387ca4ca2236c51f0af64d14990846d228e37043ae805f02fa16e4a1386e327a645328a3c3e5228e017aa4ac9d513ca27cc9e489c2a92701943c5820d0eb6125ca498e350257010c261812aa927125c106875b0dd5523e4f289f3182e26baa45c75307ca1ff2a44c9c71e1e3a2c4da4c2d93be3c3c61654818ba226820bfcb49222a05fc98b542d901650863a987f8a7c73724a0e4e39865607541568e38a6af0cc45ce524187e61fe290fc3f500bd451e30e818326890fbe1f78deea1574d5c7e7c51f0b664c5c2a74c9d8082508245bc8b7008d1e2e1068c9d0f163b4e3a284a70ff250941f2805e9aff18743fb4c9d841a1d144058785094f0f9c31187fc847f0e141d282d70552275a106c209094e282c5098647047e2864498891112ce) (q (ReplayFast.packedGroup 6 0x2a1a316c1c91ab50b7e16f89d3141e278ca0886e70c8e281c697862d297a1c4c5fb916104ee4e7c9a04d2f940e0afc9b58d2f14352fee3ae880b05322b363858bfa8dcf2b3416fd4110dce3e3416f89cf294e284216fc5f7057e191ca628f8d2996275c4e687e70e5e0b7c4e854cba98a5334a6585f71f12533e50f93d50fcd533615f8e1b8db2353c12542df8d9a0b7a6a7c81306b20a8470d8631030e08aa373cd4f13be27b437389ce9a9f50442fb8d4f298a53344fa8b9f13dd5336a628d4f299a533ca68835b1f1a27544698bb6a9a325c47c685092612304aa67c6e7299b53146a794cb8bee27845cf89e6a98b188431188091fce017a6a7cbf71a9e4c344e39309182625c4a50c35b0b1a1ef26a7c2bf17ee53146a794a0a993204c36c8abca98f305c4c14d4f8dce353c4f94da19b42260aa50c81313b2528436d824aa98b1884311805f28430f9440394209a9b1b642c68d4ca98729a46d544bd897a1412a60c29b038e2942a5fc445008d504623689e313a6283c04b82bf2822191c50394bd26d61c4c7de824b0ce611140e38a67262552f67c48a1aa82311b4566c9e3159a274a5d3c503174d4cb605185d30a614afe755920b14b23d9c92ec0a30a61482e37d81b315553f460088fd09bef1e846fb51a38d52468a8f9cf1123e5421e3f1932c9df3148484347d58faa35d238ec6cf0e3921961d988649aff0d4495f4b8f8a1649721d4c3a9241509ee3aa8d7f18da2e3c3fb862700ba1a8402f827b0de63be425b8f60a5cb0c0c06480c725c9468635491a09c673b5c7194d2b8df634aa09ac4db0269313e76b8c4e81333d5404c51a3a3b2468a7c0d0291f0138e63578e3892b3006c4ac4d77a3b235da9a6c521269936e63528db8a7df01c49f7535f87b25042999c17d266549de290935e8fab1f5493b54bb8d4e352a7c5c3431f15254615f8950a3770f848dd541387b2504aa29c6a928a519b63368e948b5b01142d652bf8a3a4afa968c6b125a131fe2de8c7e9ffb18747fe4e978bc63a5a863c51d218d0fbe3ae83eea78b0aa49e24eb78a3a3ada905c2b32415522e405948aa8e71784a395335866e4cd293fc2b724fd47ae0ba91ea8adb15b472c51ef84b247ba528c35714a152e64658440903b1aac8ce8dab0df23e744198731103a2952246c731147510ce219855d0c021232a5ac7e70d0245aaa0ec70b283952ce03f8d9aa5931c4c612517b889a45ea894c96d22522672778d30b13de25f49798ef0a2b345644de446d9f1a11b2455c8ab13b111b69648521012e11b41a1834f06b252cc85594b50f6a15c4409844d28a24e24125872f136626240ea94b78d5a1a3aa5ac581259152ce04b8809164d11b69648e2d08d952c64698980a593025c23692c9295f0d3c8fe54ad807a0d3ca47549f869e45b4a4f89e6a95707249fc549f93b2512ca4f4c3d8a2a30f28fec1c323f9527ea4f89c6a953025452a5375856e4302964c46d012e4dd480f8abd10124f7c6f1846d26ea00f404b846d26ea2af4404901f259226c47ea8c44a59352a44e39309261a4b22a54c09726ea2af44048343049629865308c9ea94f4e0c67a549d83aa1e6a9bad49d13aa27cc4e1828326e95276a4e8283294e27249f389d6a94f529c9bc8cf51345529ea4e8283294e4f9e30193e71889529e4f38f8913615286a4f89e6a93b11b404b949d05bf1c2c33982df2942092c4b889c7294b4c2498694a39826267aa50c8130f7e0a84237879ea93f2f244da42df8b1a0b7aa4ec8130ff6522ca129328a93706ac178549986aa234aa25c8d3291d0d761ae88d288db0a0c2364ab393ba26845ce898a88db11b45598c71869e0d6498f4ab3956611b47a64ab388da2acc98f944b13aa282450f93d5135e191c6388a43138531c64f289d518e21b9c4f9544b88da2acc5db944b1432282c9e889b0a89711b45db8ca70ba24a5671e93d698e314842c085730ae251ec06b845b25292ace236944b255a11b45db933f156631c4826948fa10e32ca638d3bf18e135ae6b5933e9567025c5594ca7994e2772a25c097160911b604b8813291e52641ac834306b642ac593938108da1744a255499812e2b52a4bc14b01692a1e15287a5150e0baaa4ac4c309761e7aa25d38104964c34a25446d93e6321c2368a08a927292c084548f812e2b5a855c24b139d025e04b8f8d012e0a0c85554818b0e4e6a983c051135142ae9838a13139e025c8559481135142ae66990aaa9031b7c02850ab812e1b4c98390ab1e99515e191832f12dd4c1e04b86d3260e0a0c04b545586462e72a28d3bb14314c1e04b86df260d4f5650b872f143d4efe502872f14154eae03293d4a723523c4c0536f89861caa983d30721564c7a7b7c1cb1edd4d6e85291f6a60f334c9834d2d9a5a282a983c0970da64c1a7d1c2b71f454c1e98393458a4232ca5dbcbb713ad4c1e98390ab012e0a0c956ca17255a287a99fd33f14154c1e9838097268a0a0c5055345a1564c1c04b933f05072024141533f9432449c4f35307a156025c6b58bb7976e27426b5cd6b209a473e97c8e61137541363f1908125e641326b5c34f196635ac843cdbd033a473a6b5c2b3069e35646b58497210e28148d7cdff13d5421e15987e30f0e4cb462283c10e5a39cc84350ab8db2025a81ed03d131938c65e4898c9ad70acca2b48dda756) (ReplayFast.packedGroup 6 0x202c8ef520f940e286c4cb89d3138251544d64df588c630b2516c3f30ffd0d562c5851f241e02bc1aa8df50b160d54516810b0f75478e15680c32a052b6e3698ada96af20248f18fe700be18845ab550386520754182550187c60d0c79e51e39012188c8f151e78eb2479aa7fc1e9068e4a7aa7ec7590de553ee4e88e8b137d53e640483dd18d923ae1aa88eaa9ef204c55e4c019802017aa7ac9b728fa1572a79c4ed09e21a5a59cc9a713d626ec59c8978a9e327d44d889c51672260aa63c9e7298e27d2388c2290e221bb2a74d4e90416125c3ab8a9aa9df13ac2738c4ca9d353a410583db29d61b1c10554eba9c6017454b869896a7203c5a954e9841653ac10592ff29d101e64078078a9db269c15389baa9d71d5c6f754e99bde539e3ac805ea9cb27744f58a0b25f23a42a71c69d12d21a5a03ac75700e95386a688980a1b71c2c86d54df939a273c4eb89d121022752a6ec229214a1bc2a3ed47d136d34be69789ec99d70a9c67554d192f625f48408978a64319e412b867288db271465389bc8417082c638861d08da1604990845b26554e0e1ee87fa98e3082c9c1846d0bee14847c68d5129a231c45908cb3263d53467168343069e0d649fe9388a8ff286437b8a0a999b26a44d889af199a269aa09c04300821caa9d9c907124e254c61853838416148464b52ad935e270c15389af13862604894c325191d1f5640787d500f10a5e14b81e504354016a3f83809f17035c02f4e0d8a1a34fc29a4c2d890a120c25c850497eb186c30f805e97af179c53387271c192cde12a81cc954f03545eb47878b02123a105c7ad0412360410587ad04121e1c553946513452a9e105878713da2a9c4f5864713b253244db82a71b5226340d886a906463d923c3c20b154e27ac4fa89ed1f1a1e1a553c20b0f5a082455386cd283a1c2c86d867500be067ca5683db0252505a553c9f5255a0af4a118ebc84172a9c830820a954f082c3d68209166e2fd41058bf729922a9c4ef89a9140628449c189bd0a124012553c20b29921eb41048aa701be26844c589b506460a9ca508c2c954f082ca648bf517ee2a9c9d986470a12204ca5086d922521edc64285d11f1544a689489b0a76726ec5058603215a52844bc4da9902636a2553d2fb29424eca105c7ad04122a9c715839f069e534440483dd22da504c20c820b25015346553834f0f5a082415a839f05d602445fa8f8d29a2536e16f938318a153465fa8aa71f1a0b7c1a787ad04120ad41cf82eb012253442e88c50a9b3282c9df8c44a9a32a9c7c687ad04120ad41cf8e2b143e4bec9ea819f29a20deaa6bca73130153561eb8de6a767270c97ad0ad130137fe6098982954f1eb41048d8117ea3e3416f93df0ba21eb410494d51bfe26c497a8359154e531a6ffc5d10a1237fc4d48a03137a401615390d89bff4ecc6ff8a05200a26aaa6ac34315f602e478f89b11426282c50c86f7299a32a44cd54cd87ae365a5facbf50f5a08240e18e2a97eb2fd43d682092813507438590db00be0f6ca304bf58f5a08245fa8d8187ba50225facbf513be36044f04bf58f5a0824a668bf5142626f497b90ad11a625ea5fac7ad04124ab49258bf51bcd534e37a912497eb2fd43d68209299a0f04a1189b1138a266c153832314e9508e1e0908697eb2fd436a93c8a55b1c54a114bf597ea4ab2469c35b11a553461e087eca99b0f5c15c8343062e36d4a3083a32149532e157881ea6570fbc02f932b25fd0b7e16f89de95271cac9b78a92a97b140c3cf54ad8e3e3632a53c2b50386489aa4fc04103962a7aa4cc35523ff0ad484691ff05d6072c05580469bab1b4c6ea544b8cf6042c33a540987de457ca04544596a21162a12c2b9062d440e2299440840b20b4419801f035a081259bcb37100e5094995910300bd50862e99411832218fa9cfc4230cc94dae1f892ff825233f2614c58d0dbe30a28b0c4970eb62a6a60fcc1f26dd44ee3f594450fcd41363968deea00b14248e94ed3971a0b52697c78713d5329e9d989c297f7032497f42df994e279a104c2df1a5e278c4f88a0f135a2fec50e82091da6191c5038e1b2792286a769cd2f17f628744f889d305be26b498282091da64b244f18509143639842e891609da7278c5078a071da6286c5fb913a9da727c42848fdb125a257c48687eb1d5643f25fdcd2f05be26b44f88bfb13820f8c159833718ee457c8028d591df12fee4e98ed326d6283c8268bfb142a286c4f1939f0bee4f9e04b93c98ba22b9c8b7539f925a257c486864b0a12157c99fc0c714aa3f7a5fdc80b0e8a50742538bfb00bd41364f18ed326d6286c2e88509209a45864e083370dcd41364f193c913a53b4e70e8a0713c641344058ed2a09b286c8938a149c371c4c0e192c91ad719ac33d4d2f85be11b42fb8d2f13523e34a628a130b4a5324a568f4c9a5f34bc7c68e1b20c235ac4e489d513ae2edca5693e69ad73e3470d906108da17dc82694cf069e512c7c68d6aa09b3e3470d906108da17dca678e1b08da17dc82689f5215339844db504d9c3611b483085f7209a42a49f3850929323682854c6d3293d413699f904d179226ea830c6d915ad386ea62846c9a5f11b42fb899f1a5e26ac70d8b9f1361386e23686210c46202468390a920c134be70d86210c465084830431586a60c52373c7a718ea)))) (q (q (ReplayFast.packedGroup 6 0x191c284855b018e1a3451f843b08651886302882b147622a4a5c8c5b0c6634c47b3461d8eba28b20b0c6210c46058402f43ef8a1214bc5a8951918a231a474890211d8a031c22a8453019228fc3558bfb0e66499a0b0d4c502c10a4e00b8c6083d71b248f3416187de18740dc83e51c3a05840f589f31bc60cdc7bd41eb8bee1e5c0b08c69017207aa0b0c3ef0c3a06e41498e1d07ca1d7412e85f716ae27249bc89f3136e05843c589ee82c30ab449189031a161f14788863b0c7e1bd47f186ed078a058410f837296af1e5c1498e1d0bee09743ce8a6d8ba214246858c511d2231a4812863b0c7e132c536479d92c6284448789c31d222fec634479787de18740dc82931c3a09742fb85911202251c49089d913be27944e3879713c22ffc4da8d0b1fbe216c3ce8455199630ec05c816902de2e845de89a08f3b24844808d408f2f06e470e89e505260f943ae85f70f17202c14c878b0f2e1e7437a84f516ad2ffe6858f111fbe2ffc22a8ccb019230ee61e855e8527477c0dc8e1d0c3a1d7461d89ef26f227cc66e829313d530ee631875d0bee30ec7484c63a3be06e470e861d0eba0fbc2fb8901128e24844ec89e113ca271c6858f111fbe318c699844d1a8330f42ae4c63837218744ec8921128e24043ae825d0bee26d45ff8c3b889a39ba5ffc5631cfe03242648fe320192f063898d6b1f792076323881c877f163c0128db084b3106420f924b24b609640a983be96af1f1c32183851e5d29b60b180e511a111be287850d1eaa207c456845709f218ec69885cf106d0a4e0f68a70837306e43a28b5711c20a4c2f1911d1b92202c23742938a3e291c536829303721d149de805e94db0a4ca4581b885272d5c0dc88e1052629b2237c29f0f2d0a4e0dc880b28ce1d1428f829907ca0a4c3ce85e323664454237854a8527372402382930f2d041e20e810708312be601190fe952714043cc48e18d861e2a0f5c3f303d619b615d831e88eb0d14011829686ef24ec81389368373334c0dc42178d6a26520dcca93042e06e2111ca09200e266210bc51f22c230ea0dccb570446111c5498af9144a110c21a851f1cca44049b58c9f1c76010410b8377016606e42bd85712a1e152c226872d0b7647321bbc51f0446440464f8e6526d62a4c57c8b570b122f046fa4217942a281c50d86f717fd06e62218e3b0466025c0af8447144a10d428f9511255e1cb433681cf003235048de82170b7606e423a854a842f00646438e7d18de318c58e81d5131a24dc4b58377132906e60dc82168cdb321c93388e1140a241c4a989270cd9085e14d82169c773fcca134df5812e111c5128443086a147c2c48e971bea011c011920f2a224abc3968e3b0122518c2dd903f0c8e458c33281b1267a4e9471e89949c77321c9908e3b134d4c8674a8c870c8e458c33282d7267a0e2c9d252af9efe1bd489889a7139a543450451019526451c02f4e659526541257cc51f15f2380c3aa8a47265e53ac23393ae95272d5c1118435088e2a4c83b932b0c461884536875d27821bd45ff95112262269c4e690e514112ffe50a8a071822283a549c6230c421d549d78a6d08ce2ffa111ccd3044523be5048b9b1421088e11188ef15f244746c08097264223bc28f822315264abc2bd8d8118762d5c57c91470bc2447411985bb144a017c0af8e650e5a4f9400d8c9f220254448decc871a824f5c3e48e3d205223fc4cf89c912e226cc4e68c67072646f26a0cc87142e243c4b18a0913aa27cc4c089af1386319c7a483331a814f9651291cdaa221a24323903f940a273471e8a089ccb088c8a38d810a3e30ec81f805e91c327cc4c089af13860ccc4704a93844623bc57c85df0a3e360461d8505152530ee0328497187538ee4e68a0907164f92549c0970a3e16242a6847d090e03ec2b9846291df147c659822328d119b64e68979137627ac1bbcc671fbd088e1118a6d0eba23ba111d32b0c3a147c71d866d291a327488a93b5092a137c73280471ede188c3108b572a2a017c11182b706ed29ae0f28a6a8cdb19b453645938dae164a336c75d2656147c88a80910a8e16245ab90770c46188430e85f715261eac1529513239a14e49e08c9f034a068437a86790d461b5ca8f813304ba19b458e8ed707ca0a14143951d1356246c4b6899f135e268c4ce8fdf187a29caa8ecdf905b25474120877d2a46549ca9280190422248aa93c9c321ca26caa92d52521ca27247f1919502ca29daa92c9d513e63f8c1e28a76aa4726048728970aa4328444d490e5139d2a4e3ae90770c4618845494e4b9a86392c4b64a938a3e151c2c491151d822a4ca89551f935a274c8728a1a9527010454993c09c771d5428f85470f56069471d532b8c424caa712c3571c4951a628f94691871547650b89ab07162742a8dc18f1fc5546625584a50c755446a888a10aa2f26ac35889a6aa2b1b840128480aa27147c2a391bf2229544650689a9139e4f4450153bd8b6216cc24a81251b924ef2a87c3e71b81319e061832d20ea319a61cc51f187154368728cf50dea16ec37585b3092a4ef28a3c75d228d41963259064aa170cec18c4c5f89ea317aa84c80b0ff5541e0e08674aa0b201445b5503815e0bc21a8c35121813d6650489af218a266257cc7551c06447457c8f592651515650b86b114113d661f28f58a3bf) (ReplayFast.packedGroup 6 0x25c4675899e894f071c54f447b87da1fea237d2311ac21dca200c6fd22150d460e1944a83731424193919d16e23aac22a8623186105863a99240813306e404c816119fe082a0e0cab3138d02660e08d8113a606e44f18e1d1436174404c852119664e52104c9e513c233744ee41c18382026424b916108b63ff20e0c0991a0a058404c8a2d0a42017c70e936b04120d4420083e71b821cb4a84864f012e06e40af855308f607047fe8b19092a1b8c05c817d0b6632cc2dd85f5190e04cc81584a7003611bc2b485550cfa33d4599896d133a47cc1968f0b060a1a143d3467d93024ab44d781ab014219f440ec4350a6911be00d902b190e23fc4e889b313aa48444b889cf264e267c83a86ab0722304c7ce84d708dd129e40e84a6838302640b08a2d0a42017c70e81b926d608241a883e72a123704396840108f6193c04b844d1966129c0e085bb103b15a42aa86ab0d121a3c3d0864b003214bc298801311963b1404a8a6912d915565088cf51351070629085b30c9a05f409284950dc615cc0238465038219f2253c9d1261225c44e7899f0d562d5223dc52102c206e4480894713ca271c4da89df144e27844b9832d1fbe11ec58c817d0b6632cc2dd939888f72484480844d19661a244d0864b0716129a1a8c0990372148470e8161179e28b402f936b04120f9ca8484011b821cb45128be702be3d3423d8351003611347fe8b192a2a125405c817d0b6616ec2fa813302b6056498a8c870aaa15a471e9029121e270c50489af064e41d4534881c8ad34f5c50b43519e9a1a24477868f06a21e84323864b003228144838953260625e431094a90a61100629080d31f310d464e68b9b139d08260b08a2d0132017c701818308be2bda095c9d1139a27549848cdc813306e46c0809904121d5409584970de6068c22e86a0825736040b081b901320824516902681fb3b4c29740998132457c1f1809902c236043ad915f0fee06e470e812b012e0ffc40580fd13b24de44f989c913de3e2466e89a323fa27aa07ec1611b02387404c875b0fee457c20083ff0256025c1e0849703720d442b480fd0de61bd40cf81a3042a47f474a95210cf210d48b794888ad306e46c08e1d01320584095875b22be1fdc1ff840110160d4424b8f4d0ad2174466a87c48ad306e44e389b513ba2784156864719ba1e9c2dd8507148d0d460b080970eb6457c1e08497142227544e182ad27162664379819f03460852095c1611b02387404c84970eb6019470b8c3b0de604ac0d18a7106cd02660dc8e1d1b0228b40b0809906a240341f195090ffe1cb42b489f300be37d46f1456997fe025c2b493c913aa017c50b8df50a1226bc99682a90d56057c497890f12c6193c81f85cf057635644c093db066602848778c8f086a33a41c381ab1ba63e0281fc9af0d56440c497890f0c9e316c53488cb1d892ffe480894713b227944e3805f13be289c4f08fdf22062ffc4d08df598ee0cdc6a08ef897ff2484480838b057635644b98333094f41cc52a4351813206e470e8d81145a05848138097094e0d44481894b12464de44f989c900be0f9ca8489ef0f8a3f7c37a8673086a3c2c29743518372360470e809906a205845169027094e409c9f346219e22422c8f9435182c228b481381b9094e4f4ca848161012e15a450b84550d5627544e182ad121e258c32787ff0e5a440c31092e5064e0d444d7879d8f5232ca310ca170d56440c22a89c313aa24bc4878963078618843ce4569a7922842253c901128e24844ec89e5138e26d402f89df02be0f9ca848a2713c23f7c1df873127090efe1569103187a318c52a81d70786031c18440999c3a36040dc8a2d02c2026480683e32a121ffc39683bf26f227cc4f78cdd13d50efe5128f4d08f62fec04b910316b215541df85d122de3e9481587c90f8a0e342568039106622a4220864729090efe512805f141223bc933844d039e46ec15d8d59077d11ee4808947124227944e3805f13ba27847d2815f1e923c4437b8b6721ca3e049f54099945a4ca40dc8d811c3a40fc0b095091e9a02649bc89f3139210cc4f54099a07e06e470e8161145a3604a848a251e9a129c5fd8b5908aa155404c805f0ba245bc3e48fa502be40ac3e2838d095a296451d8433140a26ec29382ad25ae075c881933f061110ce3238cdd08f502660dc8d811c3a28947a685090aaa11545ac8bfb02c216444b18a17138628243118eab0ab21e744158a3b117a10cc8b384531c020ab404c86fb0ad22aaa2acc7331be915564ea89cd224e2742253ca2d037224044a3892113b227944e389b500be277c4ee82ad02be1a9c32387a71f4a417c346868b0ab215543968309094e0f0c4058bff13c1417e28a851303ae28fc61e89150c02425443186890326133c321503f945a0584813d3291c05403690f8e029fe707541014f2f833a294274bc9b7064e268a737c9bf064e26aa732c8371066207c63180c720e93956090837099d30b5c16c8387227130ee3a58ce888ab115461d4e3b854e45aa6fac1d724cd35061598d409ad707a47774d4181a2542a699c28b0ee9318e6658a55018e469261dc6011d212fee00d801722ce248a10bcb57142a085c5024b579caa417c4cb4a2d82c2451a1a8c32b064e0cb44cc89af06a226023cbc2ad21b11e2e3238ce48c47181488344338c0a)) (q (ReplayFast.packedGroup 6 0x134e004807f171e41a4269848aa41f180c2fc91f3938a02644dc51cd937a34744e251bd96aa25e28d9ca1f0bfa27fa8d2cf610dd545ee2cc859b1c66430273dce7b143d458e15994fea2c313a45ec4fb9a82a270a7cccfb9013236766ce8f9913b1441e745937d060d438e72489e89b3b3e646ce50c98d822b5a860c7c50f92128c09c91e8a14317f44dc508ba3da373a82fc9d1139a23344e75027a76e011a806c7d90fb61c6c6b24fcb8df2498275dc1cb008d3a4e0f48ad096f7204c5bd4dad8b8650426c6c7730d1213e4677c42308ad33265558775047607dc9f54c61914e27fc2de89e4988f42fc3824a8d889a2a325ffc2b306922ffc8508ef7015e0bb40ce8d5e97ff0acc2a9859119dd2f6e36494fe842327244d9899f042225c25ecc18509712f5641588b30a1231a42ae8c610012116251cd4c1297d28ae5768c0f07c22a5a219c445214a390a0efc0470e4e36320e2c02306ae078c96740e186ae008c8b080e1145607142c48bd881c303841ab81df0122081c0c5908b001e07142c4858d0b0610cc35186dd041a47ac51c8abb93ca27cc4ff85bd179528e6453863f0c8a3a342668ba11d7628e44f489b913f227ec302855916062ffa51cc5f9145f33744f7443383be02440dd80e106ae081c178840b14a1077e1ab908b03be07142c48583086640fc16f8ffd0a12536c29893730ba218d45048a1f27aa00fc7e58b5c886707142c1858901c202645d0903f0865124636e855a886710cc5fc89e48867229c5fc89dd13be037c21989c683bf0714248846b089a0d5c8fe81bb0b1a160c2c483570046086452881cf0542077c51280991ffa536c5cc94e4945703841ab80ab0332081a248c35721161242315c2b32181124601181c50b0616242c684910ab6124414382a103be289404c82df1ffa1424a6d8533086a14c424093730ba213d49ea877a8ab70d5c51c4491841a077e6238bf91d2507160708357004638940cb8abb0c5603845ea81c50c56077c011835701c2043c0578091145e156c04c8c71041a3324515829b008e13fc2488487086a12fc22285b117b60b7a515c1c501c2008c1ab810f015e0264638820d2019071651780230d96117424284ff008e071414d8a508ab7077c0708e250316008c1ab810f015e02445158cc923fa156a664c35700460a848064a2b8dae1b742adccc9188e2fe44ec89db0ab64632315c1df01c238940c5802306ae043c05780910bee18ac74384ed09c61b5c36e86cb0dbe083423f843514561894623cbf90c7e229c4f24a2b85be14cc2858a0113fe27e44fb908113f518ae0708e25032e008c1ab8aba897318ac04c863083bf008c1ab80e1021e02bc5178bd881ff12f425d87de81c303fc07090c7145e2f640ef43f78fb2130c2f741df83be0384069916309721b7c10680ff145e04b406a8357004628ac1fb829504fe06ec10943f787ee0e7c15a942e94570f9402f8aeb056e0ff45154a2f86ae02ac436c1991c0d077e07080d301fe0d5c011886d056e06ec0ef805f08b611fc27f925b05d121b61ab886d01f228ba55dc05f0376077a517c2b7145d21b607090c709721b5c21a86df22c6034c10686dd01fe0d5c0118e07012206ec0ef805f250a0b7c40a841b073e14cc09587a10a1614344ff8925129e24144fd94851fbd038607082b310da2aec0558bd91576024407082b310da458c25c86df041a02e48644abb81c20acc436916309721b7c10686dd0dae03fc05c83570046381c99a818b199121b607f8357015e438c2a6886d097e5232070cabb188e065c0704abb95760382664d02720be442c66489f30dee2582664d16722e211344ff88a722de36b4322420d8132083255dc4b922c603fc1ab802300ca065c70380ab08c602440c18cc90dae1b7405c8bd9157611fc26f84bb22a643265fc902793b245c44ed4bf99f32409c2984abb97b202e46058bf922a62aec8644f998a1614244f44bd983760adc1da92e695770e1488344b9a2c603fc1ab802309720194069819723fa311c55d44b981fe0d5c0118bd9097245ec02f845b1f3145ee14a81bb14a12f6607f8357004602bc0dd91fd17b2017c7cc845b1b61458e1ab802322c1332692d8cc9008d03fe1ab802301fe458636592ca83cf079c14a821aa2bf117427f8480a2574dec2228d10a21727ec8b889eea0bf27dc8b889ea81ff03fc82f93149c7b16f42fc8e3ca0bf417c04c85830b1202e41c283b5220f44044f9917113fd440645387c8a0bf0d5c07f908b0b06162405c903f03760bc41c283b520bd422e36b91fca0bf0b7c859803ea07f0d5c797c2a10dba3cbc5105027914e16f44ff405d80ce018c14a821b00ba105a25cc3570046381c2428483033212e492d92bd008d4036797821a9ffb34bc4fa4f9981c206ec0f082189dd71d5ca714ed386660aac7754e438d7a19ca71ecc5b231a18ec21a917a9c3b02040a18a529beb0d3c7404de38a1628026e9c3b5101e1f626e0c359225e082a6c0c6df06a64dd26b0c1db10ee21ec40d805b0a261804227855c9a0b069c72186ed096e1bca67fc9cb21ca2692674c1a50f5235a434c87590dc6193402f4bff924a253c8fd89ca96ab14448954b19a6b2274a57bc1a70de52ace0e7869a948f3ee431189f4945b05940b18302944f073c5684753839619d233ec1211b3515a635f90928aab) (q (ReplayFast.packedGroup 6 0x492c1d2899923d61f1c24a86f50a3e02642d885b70c9a18c427883750ddd47ae859898a876f261404c824b13123a5415c83d704a20edc4cc8321066625ac794898d133624648f585df206a262a8f5ce950132092ca3b8988849b130c8f7824c876f20441db425186423a544c2833312d6094404c899b2b06092c4c482b91e5226343018995173e264c0f7831684a32614ac19017131e2614ac1898d0bf247ac15c898904960944ac2899884a3560c4028d030ff213c425c819704a147ae4c7898d0bf22614ac195851332561c1258989074a47aaac3c8051a063564abb87f8a3d722748f58246ab0b170431f87c919ea062c1c28989048f0ae420b9425048e0deaa12c2b9054609ce138837a84a3107c20d958304a243d413994250ff2266aa12d58300a250944c4558387c60f5c4cd805113112f068a7875117b23cf2556c7131dda2f04556551b8c7e546c31d5581804a55fa1fbc3f70fb53f6640783b51d963f646e24d4995d62db46a4805e9d33268c74c8603013226c2abfd3e5185a15dc03280d8aafb0d3c85d535b8d9e3ef295ec0ab06760baa556d2bd0fbd056e3898ba915ba2ab40ad935aaaf7148c64b5579a92e0baaabbc4f1097155d64078e10aae7106c210827505453f660ac8fd8aae31f5c54784bf26d54aae1a292aaaadf37a4509555daaba55a62c38f76aabb275c28f8d85143e0e2ca2e86f52a231f1c50f545d8ce619d462e819f237213ac3764d858e263ef43398c5d033e46e42758d84a6c3161caae40a981ea03dc03e80a896b7028419986fb26c214cc5ad87a52a214d8605083330cbe3b4c16e8147215d493e352873128ba1dca6d5c64703b51e0e40d843914b100c63858dc90e1a1bd439687490e8e1d0c3bf87830dc61d1402f81792ad20f849278a09142200c44d78a11141205e42108ca9133236ac1ac8a1a9b570f045048a11138626bc654899906ae2604615936101761a9c4978963026644c46d5843513ca14742bd8e448063191c4e1803113321aa4644556d856a0e02927c7450e861c3437187490e8e017cab483e102f21e0c3bf86f50782493c50989c508420c84ab689d7055a55bc0188a75133555be4eb90e5136155b63a487471f6555a639686f523de4bb4ab4556b98c21f12ab4c3850f8e559e50f8d1513fd559637684eb0de138863ab8e20aac71484ab0c6ed0de612dc24c555f89ce1bca724c55d0ac217e4724555d8f6a1eecaadc3ff0812379aaacc33f15f544b61f4912caaaf162c1ad87baaaab04fc468555386b62c2a93ac5bd14012c1e1ac8b0699931a9490586fb199129be53790c2849b0df4126814f008d1f561d280791aea203c3ea871924e95546925837ca2530a9c894554f8c1247eaa67d4cf1421553619e91fcaa9709cc20f55499b7e066aa14c2312851551e39d83c90fd13cee3258f3a8b27111c2c9475980be07b429c8759050955162ba93270ae1550e6d8869d03c60092aa0d2910dd6464c249805eaa7f1af4a9ed4f329c554ee3d48d5aaa731d54739915a8b47168c50c5529aa5227daa89c4b71ec2544aa9bc5fd1cc154d63e28a1eaa67282c2fe89f6aa63476448352d587b60dea395c04300820ecc05592d50e5554be4c1832d138954b62de89b8aa5726fc196897caa531ac44fd5527901e2cbaa92c2b703c606ec0d486e50d961a62a91c6c505420852813c34b1d02496c813551d8c1a3982a89c6e30d2d37a636287430d2e113441281cf2a1e271450e81c51f6a260c4fa832d018637a26c8c7430e1e3642a88c1471a55543e0f486c51049543629292f0a7c7278c2e389fca79718344ff52a988be4f2c9544b3d83aa357246acb3d092e186c29085b1029e1d5c70b88d527c629249b74a9990163434274940503462a62a85c09913d14fd620d841f1bca4fd2a82c809157953fe4ee86b113c1536e12382a2a98b272415689b6a97f0cec79445579cc2155c2b34e71a23a523259fc81b1eaa108c2994a979ad639c40f48c0f152e060c59f54a9802e00643cd891ca9131f9c13787eaa8cf1b2402854638dae2eaa5e1c7130fae19cc25f8bc2a86b0d3c585542f8a8e152c26085f0a7d708a46b25229856a0eac9149204a7cf15f422f86c7198e4f967438c2c9ba720041a78dd3076a21fc9f28801214d4f969f2841b0ff6055473b53e587ce0f948d8842104a60a8a9edc80923cb3f9c57591e500bd4f061dd87d8a77b0b6416a8143048a443a9ccd5190a5d3c661958f18a72b00b439c84d70d1d4e163d287a10d5e32243f2938aa6eb2c7c125536b8e26391a80ec32b03aa3a2c1e183c5055a2b1ca1a8e389fcb075419586af0d161e8c182830102de192c34780c3018e245452a901d1fc94d6665e87a69a1314443068e9d1a12157211bc3731ae208dc110533f8a56234431f532f8b0e2dea42ec6cd10b94cae3068b9ea653279c2e88a1e9803034c60053278ade0614a714e5da9e63974a715321813e14c2973c025090d4b3e7d58fb501a61d3a965c7a506660b5a738c1e90d7e35a46b582bb1ade39c47c552bd897e0bbc9bf85450bdd4abe1958335138a260c956c2b3283d4a1604880af0a62279a930c1310a95490e1a380e8a48302644dc89fb0e8a453a623c94f0132259a040c50b22821f142978245028612b441988290072214445488df010202941638c470f4d020600480812485) (ReplayFast.packedGroup 6 0x13be38986f509de26bc89289a089df0264389870b0f5a205412c92290e2e429438a87cb143e27544f2931d0552476c5628c0f15da479c277805f152e26045158195067e3ffc8774a9783d20d1454b89f316c60f049554ac593aa287c9d389c3064e1fa4745872d039e3bba3e5c71324521bd4a37425981321c4c38592290e2e429438a86f5158a2d2499b81330dea0964a9087cb136226bcad4899e8f971aaca378a1f125e27544f293d5162636243b9898105520ccc80490ef070e3f8a12cc6f504b2277c8928a1084b31bd4ad5825913ae4ca43e589b084b356ac35587ad102a1bd455f83c104b20d5c85ed1252701096637a8259050e42f2ad5c6ab0f5a205437a8a1f27aa4c743ba87e9050e0d5c1e0825896931eb404c8815223a4cdcad58099263a284450f8b9f1f8617dc1e08b49274d56ae04c95ab13ae273c39786ab0ee61f9c31987c4ab57026487289b1135256a648d88fb12764fd65cf86071626553a99bd337142d2b16562871324521bd4105951e958b1c4c91487170dea4474562951e96932d2419f814927e9569e05c8e24a55b0c8495689950c5626fc196872b12f94ab61958335137e4ab44be55a597f62482ad1ce611af156864f388dd91ba1faaacfd49529d1566e35b898aa92b147c64b5229a14a049c38a9023a49650a266fc5090c2901d603a805e98c7318c4d59023054a0ed417481ab0f461f7c37a92290cc6337a914ca150386281451286b52a4a265283cc0b12429408e1528c6313560ed41748be92046274415689bf20f217a498c507993c20a9463189ab17d216ec0488c92a04716ec04887a51da214c44f04ed182b235942f082492451318e15489d1054e26fc5a2c3d71b9509a62d0826909152ca6261841b083205541298046949b154c2fc8ed125e521ae1da95250fb1132e43f84c30fb1113e2a98589261627840718b29137e188c227809913f617e42de8c7f231a314431f90eb099613f409e819310d6230a227c58913c22ca44df85532616188c83c949501c6256c495890b14324bcc7308e9113a22d1481189ab054e4cb488585cf27e229346b1844f0326318c4314a4d92b624ac4688a4ca7e30f346ca87eca2173a4462d863f0c762d440c984cb10c635f422c5023874a0d3415a8be9012202acacd8530968b154c9798b29137e286473089d10b1227845dd8a151d22442c063930b0c4641e4071895b1256242c22a8453147e2d144d580e120fa26540d586af1fca080439d9022968b154c9798a1912b624ac48582a7265a4b941e68ccb11a222fc24e921c965316244f0910b017252542a9930b06822d1407089ab165228649798bb51d22465c0f48a0d27e227441d2889d1496081c0c581992b3b18fcacdc5bb24294fc69f88ed496530d0417980b90aa64c2c4f080e30132340c4fd8afb0bee16f44e88b290c7d2d161a0858913c2442c05c8b44a217154c78f910b013228625a2c55305760c641f18a1925e62d12accc0ab266952562c4855301c6525404c8bf8a92b162450b855313c228649798a6ca6d309d49405079977628541958327132a03844d54a6da91229b24b2c0af10fe0d344b290791ac94c6e0579334968b2bec5a293ba9e7f04fc0a3863e9deb02e43cd4ed1813227ea6eac0af26d12ffe2c587ba97773ebc2c6835b177627ec04c820b0a3e23941aa8bff137e2a745858d27263d2ffe5dd89fb1f5e082c1ad88e5140a0d544d58a0d0a3e16345ff82a70c8e0c8c3548f3e97ff30a44ca4bbb86b63ebc5068bbb137e2ffc1538ef51baa3b4450289ef0c8e3c2277acef511a6281277ac80f142e2ffc7d78a0d177626fc153895b1256242c3238c29132a0c8c35481b105aa0e441c987a7224252525ffc35b0b1a340450c89ab177626fc7d78a0d11b22c2c50b85fd1cc22edc15a88650b222ffc0cf839f2ada4b540964bffa0fa3fb25ddc35b0b1a566498d89ab1dea0acc5ff89ef1d062eec794559986b6340298dc03d1f5e30a415f858d06b62c2c50b8a192b3227bc306913b263556661ad8b0b01aa2bec98f43ada01a0eb45328d650fad565e02a80570e7956561ee841a97f327844fd8a170b82256c495890b01022fe2a75c18729d552962c387bea41f15f45c04f4ba41e26da561cf4b158546c6a52897082f3108420c81792361564e13f81f2ab23017c0698576ab1f279c5008f51130556366d4824aaac7068cab154e1a9c2260a69bc6251a6d562e4c08c1313c91fbe3f785392ac546268c4853b8eb614ea9d7c56b0c4e1fbc9d75275a4ea279a1a3c347164156264e589c712e23d444cf4e599cb20c62ac3c05f01a20f8479e526f830a49baac2c5fd13b5560e4c7850b131555164fa8511140152b62dd8eca91bb23744f344058db21012a4accbd106d101638684048aab26cc2aa89c69bff275c15489b09bc737fc4d8480d9bc6279a202c80d0fae1f64588880d0f6e1014a4a4f4b8b021b1c22f8f4b09e25512a3bc80918a50eae15a83ab22860e040a59228978307bc74146318d9e52b21dbc865174909464c2833312d63a541908251076e263c318898904960f8c5e08f5313192f061f1855316d226645e08d0296532ca42cd46319d2a0f5c1908985066625ac15c8f29131a0edc4c787b324e50ede04c8e95049626241eb8de7076e026474a8985049626241eb8321066625ac15c8f29070a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x428e3d190a2a25b191c9274e1d801e387287fc6030ac53be62e887cc954f0aec5534e718d4a482a607c2b7181d380615992bc9b1b147c73845598d4a15626c3c51f1df12e8e15c912c95f30acca5f4a898eaa1baa3fbc98f0b8e262a395c153196517b622d83d58b0615da130d0a52ac9054e3d48ba301ae03542b687a907c61ffc3ad93ac803b00740a990a50a3a15ec2238e4482a71c2c3898259143600742a98a17142207ac4ff8963125e429409987150dea193c4f2850b18c214bc8dd87e302a60f0413087330e6238042fb863f2a32059444c83d514760ab44508f3b0881098628586ab0a5e258c497890f0c9e1dcc3ba84f904c217b431f816511a23f8c544828b133117b63ba82610ee613e42ff85a91a1e228456594b90c9636320a9c7130e16285c50d86ab13ca07ac63085ed13fe142c497890f214a04cc38a86f50e56062c0a981990c7e2604ac585f70bfe2a244d789990fee1dd41458f808e571c4c0f589ff0a16286c29880910e16285c355892f121e429409987150dea1cac6098a89135e266492d815d022a2be43ba828b05123e042ff951a95f31c5492d871303d627fc3fb85f720d11fde3968a1b1c020f8c3fb83ff13862a1c9c5472b8a1614c404889810b063b3c4e1872b135e30ac15380b9271638944cc472b8e56496c1a68a8727162662544cc130a6226bc048937a803b1c4c0f591e70e1609644f98a1b003a26044ff8511142e28443558963121e1bd48dd918d22e229cc06080bd13860fbc4cc89150512361a1f7c3e328f5007638989f30e16285c12c8a1b142207ac4ff90a523ce476c0cc83ef13e628444b1890f231a2b1c8b8845301722a2400e43ef92c624bc48789e518c20fba00ec6ab12c624bc48780ad0b12111c57c90ff021a15444cc801d064216ec7f282030eda18ea8edc71313861c4c38581eb23b54ab627486f30576068c18b52ab8682561a30ec06700c612e430e51db868227cc4ff91bb22e20f8c79ec0b91e7928de0118a369f87183c064c0c918d109660f587130dea09640a487cb1f86476a8fdd06b13d1479e4ff85f913e5476e1ac8c6123b61f14a5851db98c2038c3e29390a37746cca674fc382921f761ac8e2c8f97164c0a447b5934a01444e541499bea00f63da87130fba096438b90a50e2a1c2c01e931d06860f5ca18924b0292509420b403d8f961ed43ee81eb0e161bd401e91bb1f8641ac4fd51bba0d627e27e1c1eb0e5e0d0c7168e8d0fcd00f63da803d0fba096438a9381068650c457d8e2d23213df65dd897c958b024489f47cb8f6a1f7412c89b103d6280438986d30f964d84aae47cb943e279c2e3803d068638b4a6347b58e2607ac3ee870b0dea2b147e18df51efa1bd438582590e261f7456286d3210e160471687b507fe1f2a7beca0120d6279a562c259078246ec3ee81eb0e163df42c08ac4a3771c54a0c4f7d9bea0f043ee82591ef93f9e2e38c16958b2b149c44f7d8da61c4c37a88d90f6a1f2e2048de70f9537d63698587088e55a4469851d004a426a3eec6d30fba2bde40487b490871e8464447dd9bea1f8c0f587170e261c2c37a86d30b1a16040128f9910123f9c8b682a305062bdc1c283f90ff21d6c25e8843086a1f72421cc610a5e210a57bcfe71efa017cabb84e90a462bdc3d5512f90122b926fac80915b509663698258981f070c0d44259869e45b412c82b50e2a52648528df5069e3e8a12cc259069e239212ccc0f05661c4c38582590e2607ac37a956a9fff17f44fc4c718b1a260a607c71303d61c2c37a834f23f23184aa687c504b3287c50893a704b12d264e194d713e52b1674693fc8a8710849b4841a83d702640f58543158a334c6384ac58a8607ac35d94ae8a8707ac56282b30a86070c0f781a90dca29c22a1c1eb158a50e438980990e164f7c38590a503d62b14a1c86f501321c4c15987c7070a1f1440a83370a8636fc84383c108352b165628521196607aa562cb49041a2b140f580990e261c2c91486f519a6070c33c843525e21f148439309078e3ee25a4cac5013207ac9149345169228744e989c125d639825a4c6f516921f142a1c09903d6429438985bb2652147c64e80b1056e19c42a1854a969307ac91490a50dea2d248928c0f138d33a60708970969307ac389870b0e2e429438a8b4919d20cb41958fff132a476c9564fff83d60f1c5898e6116ea3ffc897954f002e0064671512f926642f607089369fff23dc07088f896931c2c5a48ce9937e24fc48e88fd21ce2c4c6c491fa96931bd4389870b0f8a07ac85282ad078e3984521856716ea365400b8b49181f111c64e4b49a6e6449448089472a9d2b1604c81eb0e2648a450f89d5138639849a292fa89df287c12cd3d50fd107ae04c8713245209640f5851f193e2d242778a1b263a2b144d74b4983d6147c38b911d1e8d13be04c81eb0a3e48a464f870b214a04cc37a84ef2712092c9dd88ff1286247c4cf89b30f8e0e443e28d9321ce384c2ea8c3089df1c5c0f5911d0a3e096438a871323b633a43d541eb8e2648a437a84ef2a3e1bd43898099245207ac3e5d0bd263907ae389809904b235a491486bb0f961bd40f5805f1692160460793769ad30d648974c0f981e275c99492fc981f1f142e893790c0656825a4c1e923752a5e7d78099269d1f2e24b87571ce635a203ad1e700e9) (ReplayFast.packedGroup 6 0x556c76f555da9d25572aa6ca0b2a9a1b1cabe834f15ae287c4768a192ad31bdcaa9d3290f895536aa68581286a287c6a88a192aa6282aaa6ca0b2a9a52847ec8a1f1432554ea91955caa9b282c4c1954d138a554c2c3932f286a286450f8cd32abb36dc500555393ea3e641058e8d14e555364fa9521169602e4a9191711401548e669820aaa430f8406d82b3069e0c6c53e819d0b0e31041fe8b84aa3f092c10854d799ea08426b4c23114c650a2676c2b919d92a5e37686f109d612621f4c37b07d60fa402f48eb8b1a1eb410594e911d635a454b4a3d91a6120e4728359004a120a060c0c1017a28f2927cc0729d6493a5ffc34917fd533e2768c06972f0d6c5cb54c790c2047c2cf54bf95f6464495041799aca47bc1298178a96b0f84aa45299a7aa28426fdca2329be11b469685a32052290c4888a1f1426337478886f70c8e15646fd87750f8e322494c54b3986a290c82f54b18a3e349aa56c6bb0ce5528e3a186eca93310ec332522b8c9e1eb473c86a72add29fe53f90050b6616dc274805e94ff04a453f4e3f8a860ba26c3c34d1c7d13863b9877d0476098c52b44bda966029a241c4470da6161c243848309c212f2676cced29d115166c387aa877b0ef41ddcd65077615121ded22b05ce1c9c05883bd0a9e19c466d42e7a946526433d82e70fbd528e915854f2933112497045459aca072c66d8d65039617ac39385450cf53bfe2fc8eff22e151be37d8a4ea8371704a0d44f78bf616fc27b863aa84b3eac2c180d32a7e15c2a00c24b29d208429b8c5cd106d1236399848ca56b17dc1415287a8ae25b4194899ca4bf25dc05089daa4a34a5c7945185a30a0842307c5110c1e03042af50158b8e02026ccc45b090909b6346826d0d11235e19d909e8e9f0cfc5534163a976339c0b1860926ee332c2eb88bf11ad058e68590150c85021e2fc85c10f920914288855f1e7e18fc81587a70b36058c043883306ca4ad2234c5cd1b310a5e1e0940122f109d60f4917705761b0c6b9925f0306017c3a78275052e4f1c2348798a44b06eca914b41868a2d02600c46118012d0606a8b40a363185c9284b4385662d0a629d29715f11d2e405874b18a545ee1e3891c9a131f144ea89c32a6e27fa423c5111a123fc40048846a26b20cc7e581b30cd100b601687392269434e5488316a1631afc1064d5581460c9c15392250a6933a619382a7224532de0d18824976f191c3d38b67058a1f1a3b1c2f30422274c193832d0ec633a44cf4b2d8cb6434a55ccc510a5e29a48584211957227541088cb7165a4dc255ccbb715720d0c4d94bb7a1762eda65bccb7101e32dc5db86c7178532de4ea8ab913662edc3638d55138e2cbc2c093c913912cbe3638cb695732edc3638ab923622cba55ccd55138e2ae44b8917b1392084460b899ea3632ae48bd937d139235544e388091e3e275a8bdcab905e62cb45db8f478b02117cabf8d6900492cb65968d550b024c34108858d12e2271c5db86c115ae528a6aac53d176e3acc9978bb71aaa2ae401286bb0b0e111c241848708ba12f26aacd55265e27426aac9cd13aa1bdc10887c495733ebc5db457d867a0acc0f783171572060c06d42119aaa271c5db8f4713a243248bd91b10afa08428d8cf4713a22cb65db86c1165908465db86c10b160844412517b9e8e27446aa89c7080a27542e08f7913953d1e7a389d5216f203ca564f47a16e35544e385c11396147c4c487651aaa271c2dd8bb70b0e23b47a38547069e273460e8435133e1acc6b650b79aaa271c5db8eb386b223b2108c1cf0421355629285bd216e4c22561c6c70a422b0a5edc2bb17b531be53a87a319112ede7598c6f04162edc1a79588976f31bc6aa8bb70da6082c4e589cf22da38b44eb932b13913ace4698bb69aab2744a508bb7203e35444d98c6f138e25c410589cb1aaa42b44e44df58356217225ec4bd175531be6378df5176d31be1ac88e5176f2edc759858718de41dc4ea4bb7976e4cbc75950b79f1a272a5dbc9cf176e275429e8eb38416272c8d88eb31366273c1a189d722f616044e4932b13a2204c85b517b96161ef49434eb38416272c8d889d71d66271c4b882f30b7a17f428588ff1286247c9fe840513aa342c609917a9d67082c8d889c71d66273a8d8c20b13962734a1289d518de16342c089d5138e36dc4e886d915ae46c2637c809170a123c5bd8c6ea84b3f644cf93db139250944b8944f8b1a554aa12c9c70416272c2de8c169e7b3cf48b84eb39396142c4e6864729422edc4ea880f1fb23acc64387a695ab1b3456a405780ae2752342c7a30d0a0c12a0ccdfb1d514c4e2f09312a7bf136c1318ccaa50f2edc4ea405791fe142c2de85310f92050c29787c5095a250c1228833116a216c2cc84250a16166c2cc84d3023e015c2454d558bfa17e44eb8d5513912bce150880b07c62e849d68af302ee4a1a9d6c3e3067e1062915c1c324554e4652c88371476251483a45db8bb64c829bdc5d9289e316a9bbd11f297630c29b4cdb713a146de2fb856f236e1f9a9b0c60922ba18fa916c609245928ae35f8a2b24790206040913ea66f0aac04d82d8a5d71e843d28f648f073e7c3c18660a57f26ec35889bea57b15ec7bb5183ab26460c0f9524f90021fe2529d19914a504d67728134999300dc664520b8d4a4afa8edd4b51d21)) (q (ReplayFast.packedGroup 6 0xdc24d84ab087212947a495190c8a1df4918816704c62344687805b11160a34862833503ee26c440f9311138a0abc05d8304846b287450c86b10cc2293c0d5816512ce24444988235036206cc4cd84e1106620dc41880210476279c49c8f0b22a124f619980f69083160c23f848708be083211dc91112ce20dc45184350d62149421f84231082024411d898311aa162414d94731aca28042a3918d026123561ab802314a2084c36581cf1732284a11dc3330475210688b8a01231a27d4098857b0a9908ee488893101e603dc05c818f0c6e3f8c5a88db913ea165c5094235943228743588a4f03561984327816513620ed411a87cd138a08ec2138423056e4c041748983069630d44208c2f13e921066638597030a036211dc52512ce244411d8d388f9b0acc987423b876a06ac11981af1aca266c1a5907905e108d60b289b1076a286450e86b1149e06ac3308967122224c44f3843b0f9a08d4120823b035e1df44cd84f906964fe45e282e9138a275c152914925b60daa3e6c6b10cc2279c21d89b1076a293c0d58967122224c441988370f9a3c2c3d347cd922224c4152894505d20cdc4e246398356259c498809105e20d2c1a6899b127a260a0b2ca19143e03b437b8165265254d20b2ca1f143203b437b88491402334c0768a1f14321bdc4d887cd0a4a28743588967122218e40d8899b02ca21044fa47cd8726175c3e648419222259c35886f70a4a18e40d981f521ca275c4248a011262210433088d50f9a0b441658e0d094a3d24a8c877d0c0a4f7c13192b89c1b06ac0fa852512ce2444498883709c220c44518021087e2d442fb86050c6e45f47f180f7053636e44c1953314a123562ea883709c2228c3199432908306cc37b90e513ae259c48889310f421e8c323864919ba1f1c50985d50596466c4e286231cc918e633186690f8a1f1c32485d70baa0e4469c4165943e286437b89b1143a1ac40b289831b5e18e45558df3142518e60fa8a1f1362259c488833321121bdc3588cdd0f8e1754168883709c220c431c911082cb287c50c86f7136243944eb884914020d5c8aa89c5054e210432781651426235466386cb264d059650e86b102c9210637b89b121ca275c50e86b10b2e284c0b2cb670c8e06ac8c040ed9432282cabd80ed0dea2eacab78e7b1a36284c223867b143e059428e857b200639142f984b50386480c97e41659cf6280450f891113ea3a34aa28d0b0b361bfc37e80870c963fc4a5740ed9416287cabd8a190dfe1bf437a8a1d12ce244449889e7265203b40b288411c1a1af4ab78a1314022034a2e913f0bfe14bc0a1883714b2228c24693ce9c1b279c37a8673086a14bc97882b71867326c4064841943a287c50586f5265205944f386ff0dfa259c48889311362383492688372016228c3228767279e30ca0b2c6a30d561adc3398a13133610d442092f081db286450e957b13ce4ca450f86ff0dfa1bd44b38911126218ec31f876f0ece062c0b289b11d9e260ca10951b106e228c9e792f10a5e14d43d2880d01ca03b483a943913894f3e50584352972390c21484230d12284a767d57b2652282c37a881501c20d3476784350ce619ecab78543070a5172767c9e70a6a024493f416593ce18fc4b38911057e38349268ecf25fa132475f852f02ca141c61595809d9f24444b38e0d1306493441b88a308821434298809119b218fc26489f503163afc2c18ecf02ca30ac4e24e0d814214c49268e0c9d7b0f649e784951d79402e41481672015560669389c4aaf7282cac0957b143d5606a9a8447265155ee4248a012ade07ac339556f8d7a0832aaec1eb2895553622c8ec7087d2d3e5a78a5aaa671b2c5095521905220dc430881f084a05b2887c1b10d6e0cc4887946f047a42fc10254af8c7613e48238598a8bb39ec3e48a1ea7ff11dc9ff8318a5fb4bf44eb46e7869e4644035945d0d8e082c7ec82df18c246cc8dd94af140a27ec506850b0c8e1b9aa57ccdd173e280a8d9d533280217f48d9908113f151768c88fd9069e2c143dd858d28ba082ca708d9d295e0acca908a7d24c552be7468ffd14e611b2a2ec2b7069e1eec2c68b0528ba1cb453e8698a8bb51740358e8d29d208442be8a431e9551763f3806aa80317f44fd4fe79efa27844fd8fe713dd4646a2e94012322517636994aea3231b4c0a48faf2a9a0d0c464951f15f651748c88715286155367d786d31e8e092cabd821082931b4c0a4945c86a307ac1a84e0f9c1e2762475c6d31b0901ae03586d311d6203c5e148eb80d61b4caa6955d0cea06ac3398445147a266c50f956f1362067c4758983065e2ac410894e9152d23ae51e86d30ce611144758a96aadf01ac3698c252abb01acaa68a3d0dea1c4c0f58961143d5536035954d1a4626c2aa6c40516f652846a885871bc755bc4c1406b80d6378c29e8a1e9bc755344d8806b0b0e2dec50c955d1426266c54a8a0a8fab0f5c3ea406b941655344d8955d13ce082c406806b143e49d4a278de280d7082c5008db71432279c105880d294201ac4c1555d8d8e5574641845f0b02204c7d78b2f2b0155763638a0b2aba5284a2795572ad32864ab48a1eaabb55344d889832aba1014997956f943e279c7cc806aaabb55344d889832aba14f47c6958eaabb28644cd954d13620cbc5058a1f173a0844aae955b91da) (ReplayFast.packedGroup 6 0x2254471818d0cee0a2c6d58021060a0c0496980e507a64b5c27c8644831b1dd43be8d9509f21d020b3c9e7143a286435881650b76173c2e9927502ce0ed43ef86f50166191c3248a132a4a485438d871913362194957818d047e18e42968668847f49d49a289c5130627d473186352329063615983370a89059e4f385d30b9e287450c8967122224c44d8818d047e059c3d18647165a284c190933b0662266c12fc6cb04b707a415d929e82cf287450c89e71362259c48889310166059c5ad8982847f1ac489a8f0b0a6506364d889e70ba6173c50e8a190d62259c48889310142026c2968983226a42fc0b3c23f016605943e08a1d02ce28620a0c23f138a279c0598a1d143205943e0814113624cec15390cd0142260c0b3c167031908fe0a089e70166287450c8967122224c44d8823f13062d6c19980a11926433211fc34101c626c44f38165143202cc37c86fb0dea28740b3823f13ea3e6412f825b24ea125c15d86f103460c6a12dc9f516e2259c4888cd92016096a12fc91114321bec4b389e70dea24c455c8341252e16ec93a82bb27fe4d0413b425b8d6227d45b88967122229a4297863f08763a3470b8a53142508fe1a09155154e4e2211dca3309da3b0a0c6c9e713621be44b389111262271499d82a7031a160c11f93bd0cbe06c46aa823b133508fe4d88967122224c41258ee504770d5c0118aa31a5506364d889c513ce38ec4fa41719b5a02f452941678282059405986f5143a02e40b38171031a1f7c61183b916223cdc221900313ea45c4500851f092a16da0c6c0b90bc228048b88131193d05c650c80b302ca3b840a089b10df21bec37a8a1d0d62259c4888931138a4cec1538171140245c44fa81310af632ac0d581b1133606346b287d30536096c11489d70f4e4d6428b8881106e04640c8c3891b3506363ef9261012208fa0b8c5e10a3e0b4c9898385088637e20b3c9b114321bec3588967122224c44f381670cca2d3c2e98fcb1e1614cc16487a682cf286435886fb13ce02e44d88967122224c432f843b02ce05c42968b5b0ba63d9c4c188ad01aa27d4634860122ce18cc3028fa108b21ccc933825f0ef505c64f38967122224c453490af265a028c7f087a505b6275c1c294d482cf26c44e2933b054e3d920a0c165143202cc37d86f5076a1f7c2dd814113ce05c40c68191101a14bc0b38a870f4d059e4b3891112620d340b38982846b0adc5f44191876a1f7c0c88a6683ef06ac66d4191812206fc66d418d94321bd41da87df0b7602e44f386fb12ce244449885350a62143c40685e714ce0adc0c682eb06420d344c180f1032242ba0c6c0b5037e06320b8c9e70dea0ed43ef85bb02e20acc99a80910a6230cc7cc417193ce1bd41da87df0b761be437d8a1d0d62244449889c502e218ec31f87710ece07dc0719421065a546c11a899b069633ec543880d20ea0394298423583a2080c0fe80eb219507de4f389671222260c1a680e1150e266c1958c89145a284c75f813d0a62141c7d58f9882e31bd41da87df0b762874358864f0bee05c44c1834d01c207dc7cc92851ca507de2c18577089a117c61a41718bee271437a83b50fbe16ec37d8a1d01c60cb40fb8a010b4e33ec4cd8235148e05c40b98fcd060e075450942358bee27144f386f90df62874358864f12ce2444498823513ea3f345098c350ab2135c41588cf0c3108d61968c5118b61804061809f08764e420fbc9e712ce2444498850b0a5e14c40b3c09f012a42ba0a0c165143202cc37a83b50fbe287416985e91402050428e857b218e260c0b385f70bfe331c15b8a13204e266c19a857312ce24c405c818f138a035ca2c8570831f24d40ea8305060e0ab444c4167a18e260c37a83b505a6280450c87df0b761bec50e86b112ce2444498863f1b5a063c7e5951b10b6059c05c81f7138a0cb483a82af055a047c3d2859a83ef147463b41678af614742cb8a13161209b20a0ca010bd216ec4fa8e8d2a8a46348b8863f0c76113405c818b09ea05046d082b3266a409c0128540828316246c340b3943a2864358864f02ca293c33081ab086a059c099814109ea13e40fb80b313620ed40c68983032218fc21c823b1d1a178411a423b8af608ea21cca1d14321ac40b283b5031a260c0c8863f0bee04cc32789e7013e14c42838f9908724e4c190834b01e25454252c0b91f9910e6226845f056e0ba41a58337186908ee15b82e90696009423f848708be1b820c6c34d110502ce21a81ab143a259c48889310362266c059852508762dc45c6853114d2206c4fa880d105e00840c68983004621020c6c191127902ce4cd82bf026610d435889e7047616440c6851d0af6400c2a68d650bd20a6c05988d5004611342a0418d8b2200d44b3893113ea3a348c68b510c7e553421f818d1b723cc211dca010bc251cca3485890bee50444c141f7826610d42dd85c30ba628044f3911728e608d48df4141826600cc50e8a190d62198421a8a4f12ce24c43be877304c607dc2dd81410b86174c3218a0113ce17dca398235136230e40d8857f051a27d4443860527bd08d61da921483ef1ac43b9877d04c600cc52781ab12ce244449886450c7606440c692311306016c51d888b051a43144d883b5069a0bc405792851eaa279a0b3ca19143a1ac452781ab0cc2259c4888931046a))) (q (q (ReplayFast.packedGroup 6 0x4cec15d8d7322ca284a065c3c90796032c72a46c1a86e2ef436080ca92d70e2c08587330f9243942578c430cb20aa42c891410b9a4f8c4f38901124220a441d883710a222144a8888718320b6c19984bc910f0e2c3e485cd21ca12bc32c82a9197a221a4a2d031286d099e1c582a906da4f141339030910f21c43d3480d8c8e27aa399c80d01320e2c3e48e4d02163a243e08c6121ca1bd439980990f82318415f833128c60942406c099101a202c04c880d21ca1d1437a87f907823b74a1b46ef8dde087c65d836a901b0e2c87286f710191b3685f87a68217221c36690e5021623545188f710dee2da44fb493da1121bfc5024871848621c433b4887910e2356821810b8d9a042c1c5809900d624f44a28dc113ce25ac46a8a0a92d70264035950f138a33ac63849458132221a49ec0990416221e366810b1416221c46ad3d11431221ea52806a8d9b221c04c810b0d9a33d43e085872651233ea7994ea910f1b343e08cf50b0e318242ec7f92a021d6c5ec480d95de27ea366c6cd0216490c897806a8db7087c0d18d2906d51b361c582a9021603a40358d0106420b5c0488ab103562ba44048ae1013219643e090e50f92090c2dd84af18c22f7c414854b10c21ea48c181a9043e0dac1b8816b00fe1aee577812081d30d640744471857e4a1c4c3832512d5042e238810b1bea11c408586cd0d760e2c60c8321168e0aa416d800f0c9e1f2487284af1b5e2bbc3b285250fc619647eb823319f208e41e583c706e2045403f812110be213c053832f0db61d0680f89b88db71b3428f9427193e353c4c3410b87161f242dd90e5095e1bd46d78aef08e21d9435d865905521b6c4fb890710263f5c1218cf905b60f1c04889bb222a042c55e46dba1ca0e2c3e484af1b5e2bbc23886bb0cb242243a08905107620a4409888510a21b6c0d894a5131d1b6e292838b0552306416d84bd064a0cbc4dc86db131d1d061c587c90b7611c435d82a90a3e1d0474f82da8e8343941c587c90b761aec28f9089095e36bc32c82a9002206c441d88851b3604542d985f71cc2327ca52898688e31aec32c838b21ca1f24257847127a242247be890b15de175c4fd883b10523de44428861137e35c41e38325286e2ac483990310d83015409044718d821aec51e87e30d76280c9df8051153a11c2360c38b0d760afc57786c113ee147c64f89bb078e519c0289557241e2ce2360ca3d0d773e24821820b0fc6439437a86bb27a227843a186c1196e1bb235dd0e50dea082c15f836113ba1aec33a81bd270119667c489470cb2257c4068741156206ac6d48937036221744a9480d9f12251c406893f12b63e244a3865912be0e2c87286f50dee254c4678ab10356512c44348cf86460c9449b8c3f126520361c58aef1ef2253a3a0c8130e82259c02886db0f7e24fc2c5832512651d0604e8da912660cbc49b465987160aa4406809105ae0c9c49f802b004e012c026802900921d049d982db03560c849ab89370f5a244c47990e50f921bdc32c895b0f4e0a84467894f0b2a32f44408d9a919f0a2c0f08214901b0e2c406888795de253a441c6f70ef920367c489470716164428f8c470f9216ec2a58ed70af6180c4a547419f12251c1c582a916d2253c28f90e50f921bd42dd8ffb01220b6c0d5944a8e67111c54246778cb206da31ac4271f4d15162e687c88103279c50f85c712ce244449881650eca0202268c4290b323a4424f843109a211662208ec708b114fe534852f265a42ba270c359094f161c6d1448397b6082a1f5c5bb0132120c2708a1f094e0fac035924303d6424c339853f0c690fae2a284e10132120c2dd81650132287c1f592fd0cd71f240e4838527f1151604c84e102ca129c241854507d7436ca0e805f07d64bfa2a2d389066e47f2253c09909c2151435d86b902c9120e04c84830a8a129c2708a1e8a8b0264106866b00d5129e25384830a8a1ccc105867722391cce04c87218f82059233bc1c72ab9151604c87c100d60592253c0990906284c4e285450b7624c43b284a7143a19dc4d8949f223a279c0f58b17289619cc4cd81ab086a1abc0ea81fd216614bc60a87a10f4a467c345868d27160c1426c816f27dd129e04c806b094e082a33bc0990cee1c844f3467781323e24a0489d6894f44742f184a689070d4404c848313622fdc35c8677130616ec39989e701421d023b8cda900d51d0650f8ae70a691cce24186b9223a178c54f81c70e65120e04c86770e82178424181648e8302644d885bb09c2026450f816529d2535a33bc0990cee01ac3a0816509c3299c2708ff48e8319dc399c09928124e22390d11d0e42541a33bc0990d7e2f5c7d781651f5e02646f4466b8daa08322a2c1eb01320d444d886190b76512c0e38a67223a287c31a8a1d216215143394635813253a497e461980d6266c1988a1c8ad354942b44605938a0cac4cd454581320afc19983312676260c4cd8545088e279a2a2c4350132287c3a7950c8a83425c17780910a6913863358a670e52541a21cc2c719250b260948a7a85171b14106423f89f217ec31d418d8f5248e20a0c16513ce063429887a1101a050470d8a0a831b19fc0b289e7031a282c78e8e43086a14bc2838cb2831b279c04a809f143a0cb450c8967122224c435881410f421e8c85f8f9f0a5e433c857882d10ee) (ReplayFast.packedGroup 6 0x48543d580af05d2169c326c19f0bde18e625a86f0896312c44ad86b30c9e07d403880730efa0ddc37a83b50fbe17c62dd902a89630b6c40883eb8e861c34375879509620dc65888c7a85b70fac16d837106420cd41958331126624fc49d83b510ca0acc1748d59033e07bc949869120010b6e4b1802900560124025804d004e1af49d982db0dee1b0c4ad43eb8d8e257a1b8c02900560124025804d004e1af49d986a303ea0ddc7db81ab06e21b0c4ad82b705de01c403983b51106258a1b8c6a30d7a07d41bb82b701221a8c7db806d0d7a07d41bb802900560124025804d004e4ecc03780f7126602bc4a382db0cbe1ee429942db8d4601c403986c30efa256a14fcfe9051907de16d89d703ee0dc2145d22b0d6228620fbc29f069607dc3e0806b037612f414582a1042a068c378849524b6165498a8aa507d512f60358164853f1f04035810b02c9065632392d082170b6c4eb8371032a07dc3a18f7f032a07dc0858cd307d61d0c31c86ea832b042c0fb82db13ae01544d8829f097a147c0ca84950be1065602380b1032912f614f81f702160b6c4eb899b142601544d883eb097a17c431cc495032b06543c245f18c9a1e1225ec06b143a244449889670a421e144fa81950086125497192ed22a61cb47f28b1f13890656023925b024a06540ae43eb93ce07dc08582db0f8202441f58507265214c21f5c091276a12542f885b30f0a018c25e429f85b6275c02a89b103ee011414f83ea897b279c5fa89f5265231421f5d25b1931042e0fb810b097a447431c83ea8cef0acc90446398e863dfa1f5c4bd223a08cc2ef83eb1416042c2dd81f705b6275c50986391336092c33b89c5037e4c4233bc06b143a24444988967055a07549c587c50f924b646ae83c3078a1c041c784d9186118e614f837124b62a922cac2b7204d12f61f58a0b00d62874085922b0b760b6c4eb89111262259c4f387c50f924bf43808703070a0e3c41984bd0cae521a294d1450c7d12f629785350a1a18e47b1410b87d6282c2dd810a83ef0b6c4eb8371097a37241d981f70dea1f04aa941f783d6282c0358a1d2456372437a8c9d016210d40fb8668897b01ac390437180aa26c216dc2bd05b61bd41b8822f07b237841bd437185b601ac3e0823106e22a6c25e93c302c912f61ed940686e31b8c24b8fb31bdd0b6e15e946124063af41ed938c81970d2c5e2406b85b6032c5c0806a85b71b7c03540cb8b0e032a133c51f0b620adc24a90268197032c505877100d62c1cab4410b99ba2862065c06b160e287c0658d811361032e3e085870b0216346f1405582161ccc0a28a1d00aa0e2c154861905ae032c4cd8f5f26ae004409d865921ca414c3e440559f4a07d406580110cb20e2c1548aef21ca1f24257887100aa1e9a0a2c38b0f92175c872838b0f9212bc065824300221964154882910762184442805103ea21c43d38267028a015606590e504860e2c3e484af0cb2004441d8885105221841548d9b011a048402a816b1289099e002804f15de19f211cc6490f4d051606590e504860e2c3e484af00221964443937081970aa41c582db001e04ec32c90e50f9212bc0a280cb0c9e3f5c1c587c90ba20aa41c582db21ca08e41b8807f19f205ac3e481451832099c19980a71096216c35d42678216278c13390e50dea345c065c2a907160b6c3e4814521ca12bc37a8267001e3064399810b0cb2032c2948083097a029c1998325065e24b450e8a071382265c844950f141e16541b68ce71e19165641488610b2a04844fe815f0f0912f61c587c921ca12bc39986590552212c428885b1052422411c8cf914160dc41e585950241032e154838b05b61f240a290e5095e003c60c810b0cb21e9c0658333012624b450390bf2745032e15487a721ca0e2c16d87c9028a12bc133800f183204ec399810b0cb20afc25e8a07124e282c7eb8331264a08e467c82512a1e0dc4501807f0c96208c413886110a222140659141014d12f61c587c9028a4394257800f0cb20aa48448829107621844288885097a366c2e386c084cf0aa41c582db001e306409d810b0cb2285449590e50f920ccc257814504ce281449e8829107620cc4288885097a14a404d86cc84cf04ec1c58c1902162854199897d064e26fc15482db0e661f043e485bb06c20afca28809106424dcc57887a9037a1b6c974413b821619641c582a921ca1f2462186f5095e1bdc43a8525027617341338c1905b6003c414883b10a2221425e8333065e281ca31899684cf04ec1c5873318861f2487284af0cb21734008883b110a099c2ca887305520afc3d389410ced04ee39982bf128225ac52890e50dee0e2c3e48c43027525ae1b082bf02161ccc87286f50dee21d45039463269d21d632c810b14f6243439989e30c4221d442d924d143a25ac1c590e50552254454282db01361b04065836c94f725ac39990e50dee310c1c587c914a229ec4f3895102772a1409d8267226e2202542c01121ca1bdc1c587c9095e310c32c913894f7294400890e50dee0e2c3e484af18861964154924d0c4220ec42d887510e6099c36082d7066206da360d24d21ca026c090816b0d8129461c587330f9243942578c430cb20aa415f8c1905b60c841988333001e05141288829107620dc4308851110a12f4294809b0f4e1b041e080cb1262)) (q (ReplayFast.packedGroup 6 0x24cc1da842103323712338c3210cfa24cc199893b076a0acc20c94b5084112c63388642863b0c74814433b867624ec1998933064e24fc25889630cfb3b5c338c5f71a06259c30185fd12963ec44a744b1867624ec193893f066624cc19084b112ce3b5c30186711296251c8aa85d119ea250a338c5f70c063ce2258c0ef126e0a843f1880b275a311c1c28aee87c324fc19680e112650cee077893706420cec499832d127e0f844b1806f00e640ac2dd85c10ba2253c4a386430bee099a1f0c2a1266a0ed44088be108420f8494e4377927e0c9c196893b12660cee07790bc863b1cb407789370e5e43cc4ab41ff81de24dc35886ab12a6255c0fdc2bb145507ae0dd8cbe81df03bc4a581ff00de01cc36040ef8d9a257c077833512660cac49f833112761aec741819d0ce207ec4b140ef8092012c014804d004e00ac0f5881909621cb4038806d0d9a257c35783770676258c10181d5127e03bc19b893b00aa250c1eb8dee81df0c744998049009600a40268027005607ac40c807100da1b344af86af06ee0cec4b1820303aa24fc0e78fb7035601bc31e894300aa24ec1598317063602e40778091221118f615c9222863b01240258029009a009c01581eb103201c403686cd12be1abc1bb833b12c6080c0ea893f039e0d0418e894b1d06455449d805512850c760ff8b630092012c014804d004e00ac0f5881900e201b4366895f0d5e07fc10184b10d0e075449f81cf07821f94958894b0682338418e44b183fe31140ff8049009600a40268027005607ac40c86cd12be1abc3f483c100e201b410181d5127e073c4a584b1128e4ac44998049009600a40268027005607ac40c807100da1b344af86af0406075449f81cf00de19f407a80a1017224ec159831e896301240258029009a009c01581eb103201c403686cd12be1abc0ff820303aa24fc4a587e70bee1fa41e081cf0fc607d40378f35126603d405c831f05720acc125894286ef07fc024804b00520134013802b03d61dc440c433b86ee24ec1da8049009600a40268027005607ac40c807100da1b344af86af0406075449f82b31f6e06ac03782e905de0cec04884b08be30acc1da930e86ef01240258029009a009c01581eb10321b344af86af03ea0afc7db837703564d6a0ffc9670be2256c0ff896310061b344af863d06421aec1988335127624cc5d483b524ca1f6231ec1ff12c617c44ad89670e46251c62385bd0d9a257c024804b00520134013802b03d62064357807100da01bc03982030c7a07542fb8d03127d07fe2f8895b12ce01240258029009a009c01581eb10321b344af86af00e201b4390893b0eee0cac19a893f12662e8440591c901aa2fac05c81cf129617dc0ff8c69035637544a347778e4224ec4b38049009600a40268027005607ac40c86cd12be1abc038806d0406073c0ea91c9127d1c862f8895b12ce01240258029009a009c01581eb10321b344af86af00e201b419880550e42080c4a1893f039e0fb415c831f101649bc9c145f18be2258c62386db8b8240aa2f8c9670092012c014804d004e00ac0f588190d9a257c357807100e620142f8893b0ef61c84396914b127d17c62f8887e8d9b1b344b1877712ce311c03780730db61cb460385f70f2a251c2de86408f2b1b344b1877720ee259a36dc6cd12c601240258029009a009c01581eb1032101436d895a8eff28f48c847778092012c014804d004e00ac0f588190d9a258c2028771a0ba256a36dc6ad20511b360f586cd0db6252c4ad8049009600a40268027005620643b8894f188e082c8408a3d12a51dc603780730b8217e432046db8d9a256c024804b00520134013802b03d62064356807100e61dec39793db12cd1b3636686db12751c86024804b00520134013802b03d62064038806d06463fca36dc049009600a40268027005607ac40c86d929423544a7b893328ae252c49f80c329391b3603780730db23544598894b12ce1b0630186428d770cc4195893b056624fa359c94f0bfa259a348c6bd1dbe3dd43bf8d1a8cfb01b4037833501ed19c619083b505d112c607b893283d712c44b181fb03d50b6e0388073110507ee81585c10ba2253c669894683ef030c07a41eb8962258c038804d00960124015802700e600a40fd895b03d64ecc37b86b30ef907ae33881fb12b607dc16d807100e607ac33a872d0dea1de20f5c1f705b619d40f595130de519c616d8fc103ee0b6c70a42579bca463a0fdc1f71276013402580490056009c0148f6d2766095c0e781b100e201b40fd8331065e257ca50893284af0b6c41241f783ea013402580490056009c014819f03ee4ecc0e6819d04ae19c4a51895a8ce312c44b182db00e201cc37b86b30d321cb43bb45a78e16528a0fbc19f12760b6c0fb85a71dc6256a2d3c93b033e07dc0d582db00e201cc2d3895f295a3dcc37a86990e5a1de20fbc1ab0ce212c44b194a312b6169c4af81f50d2202640fb867d0a3e464233ecc970cf91a4637686f10eae46e233ec0511285169e19886b71f6d12c616d84b112a63ef43898bc3035619cc21a880f1022257c4ad86b70b4e24ec1988fb68b4f0ed47fb8f07129e16ec1dd87d1128d12c616d84b112be42e429e8f8d2a4e0d6c4a3894f12763d4449944b189620c8419a832b066224cc49f893b2b320acc99a83b51492) (q (ReplayFast.packedGroup 6 0x1aec00c801b07d624ac35d80051236006400a8b6112321b3425081ab23fa0c8410044a1800a246c25086c08d9b1b3c49546c1800a246c35d8679088a0adc98882e9123a0c8402946bb800a246c33e892d0d461aac35786a71256246449381c906962bd4250d25b0e3e37f2029c019002e42648cc404f8af64112003c09101e6245a002c67d125a128449880050d56202c4954005804e12844988099124a201449785c1101624ac0298007009e001447887331092506c6d791990dfa411c41487a1298d128633e892d0d760c9c48e832107c2248c199891722aa247c00c801b028a24bc40884a112551aee1f089230d8224ac408892f028a247ca5482b90d761eaa360c67d096224b233ec67d0d051aee290913b0bfa249233ec6bb126219f449390810d811aee33e8927013220044038925125e36dc495467d8d7619f448c80190036204c495872f296d1b06407892e8d77202449846b3922e2be448e4683902624aa33ec3e10fba248a32cc2cd0f910f861f080170036026487f89308c83357449344b18032006c250c6ab27ed0fae5cc892687c32494288902486ef1af422f8f730d390bee1f2942c85b7009c63480c719be1faca4482fb206d07fe2de89d883ef0acc0f4928d06722a42077c9c713aa45044e540cf8e1a10144088ab5135a1f6440884050e3a281c20283a513a61d945fb80cf10223abc4f1850b055203bc3d340f78dba481a077c811080a191c50786c307d5033e4fd840513f902a69e589f280e3290c037cf4b0fcd01b6206804d83c6086a025cf4b29e9012634b94cf249d00ae2ec8ea8801b009c00684a1004100a6013800d002a30c2013c37701de24dc0138b0d12bd009e03680ef126e00a401580490096013401380cf276601bc35381e312ad01be037895b05b600a401580490096013401380cf276601b40e780a9127e07dc40c92d90e5a01c44a1901b1d16259c1e093b080e300a401580490096013401380cf27660b6c03681cf03ee206496c872d0152068c037895b127e03bc49b807107820c0473582a7074624ecab6814b262901ce1d28c7a80e300a401580490096013401380cf276601b40e781f71032413496c406f80e201cc3be86f5005200ac024804b009a009c06793b300de1cb40ff806c819f01b4026804b009200ac0138029019e256c07b81f710321aac814872d03ff068c37641f781de24dc0f1806c81ef033c4ad807100e61bd407b89570ef21cb441e8376836b117ca1240f78dea033c4ad807100e607da067c70b01de24dc368806d033a19d2036c0ef126e01b44ab81b515a2252a037c6b1205101b6038806f00e607fc4a1806d12b61aac3bd872d0e5e259c62383dd0ff21ffc40285f712c61704320406d85b603bc49b806d00de01cc1338933019e258c4088723128e03dc32280a10b762ea449d40cf81de24dc133893305b601b4037903901de24dc133893300de01cc3218645019e17dc2e085d11296253c5c5894684cf0a841f041ff81de24dc037807303fe258c258895b0dba196402a880b1276259c32185fd0c8a17dc4a785bb0ba2099c4a3465981de24dc15080a9127e013402580490056009c014805512760d2c5808215276606ac3538aab0dea481c39687451486259a258c0ef126e01c403986ab00aa24ec3be86f50dee254c36b909283ff07fc258838516220ee432c41ff902220144ad81ff12cd19660778937151e19644ad86dd05422e94a5e4659815224fc156807100e61aac3be90290dea1cb439786ef12cd12c6077893700e201cc2588967100a1f6437a865903ee256a32cc8050dba0a845c18bed27a61072258c0a9127e0f1c55f895b0e46251c054893f078e07fc4ad82ad05b6290c74586830f4e142c815894f0ba22fdc4b143e186ae28820ffc07100e61cbc355877a83ef1aac3be40cf815224fc16d806d00de07da054c37701de24dc19f80a912760b6c036806f019e258c32c894315f6455481d40cf819e07fc4ad433b89da4a5a0ffc06f00e607fc32190f112cd033e03780731022033c2588932819f02a449d82db00da01bc03980f70c8602842fb89471a0622dc35940a981de24dc07080ef126e0b6c036806f12660cec49982b301de24dc19c82f305b601b4026804b009200ac037802700520f8433e88190d4e02a44a580f701ea01f4067467d856603bc49b83390ce307a494686cb152102a615f82db01de01b4025802b00de009c353864701ee02a4048884b10a20bb442988a50356199421f845303b22e621f0c93305b603bc49b806d009a012c024802b00de009c01480f701ea025405c928910321a9c0678377929606d676b85f90c06311a067c049009600a40268027005603bc49b80b92512206415f82f3122623cc2a980cf161e215442c81cf10de3e7c4588b9908ae108c0da86648677254c75a8ea4863b0ce436b862a85b70cec4ad82db12c619c4402896706ee07fe0ff831c85b70cec4ad82db12760c9c49f81ff0db60c7462342db81de24dc16d82b307c10b6e07789370676256c16d895303920c84174925b05b6254c3d680ef126e1b6c4a790b11bbd0b6e35882da8ce319c41da893b06660c9c499867d127d19c607789370ce20a6c19d895b00e201cc3ec87db0dea130c02381590efa1ac435581ff12a6255c49f912b064e24ea338c3210ce224fc193832d1276) (ReplayFast.packedGroup 6 0x4c044da834d0b7a142c2988307138602445f4407b802a0cac15b8255260226d41a6819900f6270c5f4809105a626fc7918ba517ee1f844dc85bb21d90b4e15b834d002a0cac03d89c317d2024412a9301136a0b4c91789b885a7005419582b704aa0d3403d89c305d206ac5f48105032e066404c89c506120b4c4de83e113762334546900687c31c9c52f43098f5a0834169c19f1492400470b94e680f7065c0c5801506560adc12a9301136a0d3407187ad282a18fc2fb8f4b00f626fc18389b90a420b4c520820c860f3fac89f42d3802a0cac15b9301282a0d3466e91fd137501ee00280270c7e191426684f511fa1eb43b290151372026447089c50c1244943e4926b048a13f445f88c11996296412e814323ba14d422d807a84ab00541958385076a0ec44e182531b1a2bbc4dc4253802a0cac1da89c3070a3ee43e4420199ba26ea00dc0270ba214bc86c8fa50f8a1f2425682451a7d005615b8014802f10841299572802b038400a834d002e006c4cc8be905d2219404881bf0402299c90a420181c2080200dc01b002a0b4c07089911316261c0718255060e33744ca90d128ca40f43cb8988860f17444c542d381c226444c580e31326480432382550132266c01685d1000a009c4c88099133642044ca88f90f921f1412286f50f0a51940af8989071e4dda12ac027000a262c47c898f0fee337480a42019316263cac18f128037005c1a6801983860ba200bc01501c20ed44cc838523d500561a68589015e001e98082ed24b6110c2a884c3096a3172002c309125a005400c8005123a0cac19684a0800b006400a8321061224b400289290566001c48b83350ce22462003c0190566001c00b801b218e375446b892304aa363449285110ac1006600a8321061224b4002892912360cc4193891904be247200ac3e1002a0c1c493892305a624bc00289290dee43444954015804e001c002892907c2248c66385f7060e249c22f8309125a0b4c4978019002a23c4424892501322fd449887c50f8e1f9c3f58d0b0baa0e1439693c7123219f435a8201182a246c0d591050f9a45ea1f5d48b00bd0b4e003800512520b4c68d871305a50c1e184892d000e04c4491800512521af495e42d3800e0c24496830705a6246419a83310656245c48d931b12390b4e184892d000a24a435d83eb122e0b4c48d8327123a2d0432042d3800e001449483b52a4a1acc6bf93cd03ee0b4c4988923123e2474a8e892487d70c24496800512520cb4199891d03ee246a183c927060e246c1f594a88cfb249c184892d0d6a40ba1f5c309125a006400a83eb12321ad481643eb800a24a47498640860f005400b83eb122e0c1c04880f2860f006400b9335123a0c1418382a5055a0f0487c891f033e43ea1f5c3b5000e006400b80af26024cd415283051239001e49080051252001c48c8df317f5001e184892d000e1adc4958921000a24a48688bfa800f24845fd8309125a0014494800706560cd4198891d122e2f0448d400783ea2484003891d0cfa246c341891722ae247c1f5805112611a0e00a801720b119f6003891d002a006410081ab124200144948017066e17c44978bc1122e03cc048916905e1001e00a801904020fac498801719c61e6c182891b054a06ac48f839f002a005c177907d000d0fae002892912421b0448d86830132249428583eb124e1af40e18d210cf10fae4908309125a1a3448c83eb123a0cac360891b0d060264492850b0032005400b86b5040206ac2978531060a197c04882ad123e450c3e2892e87d70064184892d0d1a246400a867d12461b0448d83eb1242001449486db124e1ad410081ab05661a0c04c89250a1614c404886ef0d8624ac6db90f9125d1bbe00292c312511b6e22f883d0d7a1d7c94794e287d70c2449683e307d51b0634689190cfa248c184892d000a24a419887f329511aee00286cb12511ace402886a8d1b19f44918005258a24a2341c0990b7a249233ec5532b490c26184864187c2248a184c0051252320c2c086830eca001449480538d8e3ebc5978f46800b014c00283e112460c2432089270d521e1c48c464187c2248c02980051e2d0c261f0892300a600148cc86471e2e249a0b0c1612515014e496800500a624c418483e1124612c63a284b08613014c498892b0d560f8449180050032005c00d868d0d1e1e8c3968d490ff224741e0830889632bac9e987f880a7014c258892a89432464070891680a7128448e867d122e0cb432089190d5e014a320c6b3124e1c2c58b86408cfb128448e867d064e0cac48d80e1123119f635d867d12311aee00d80191aba249c250891d002e1e6c5b0891a89430f8449184a101aa1b043d4874f123219f435d832106361b362f684e909e239ca360c4a107c2248c2c18a3308b60aec35d8919252e437a35dc4a107c2248c33e832124a11ace00d80191ab9128648b84a112320cd433ec6af000a006400a801b040612c45cc868f050e24ac493872d1599128648b84a10c83246c1998019002a005c00d8d5d124e12c4079892b01421c2c68b89208943006400d84b112562d8432043eb866a0cac3594005804e0fac35d80050cfa24b400c801711e2006c25891990d1e24c43d087a30e5a02644028925125e170442487c90dea1bf437584890b3e166409c85f723d21ba41b18fba87d7))))) (q (q (q (ReplayFast.packedGroup 6 0x14842c180f90ae90a162c182b70aee03e41754253832e02ac1f08bf504a502ae1cf845b076e017a03dc197000e026402b834d0f5a205410f82b704a6116c03d80ab00bd094e29085830ae101ee1a6800700ae065c04c816300f6062c86380e308be116c02f825d24fe009c00287ad02ca4ff416f94df1bf6182415683c7253244949358b331f4a33e4807421f800e2fd42fb809900ae1eb440a90c702c60d3410f8253073e0ad49af42538f5a02640b2852127fa5094730812a843f015c3d6881502ca001c1a6845f056e02ac9fe407b81321eb440a81650a42431c2c1834d020a03e47d5820d00f617dc5fa93e5089a0adc8fe8e6120be02ae1cf935e80f714847d5820d17ce21048fe8bce80af01ec1da8007218e19f415b80ab076a001c2c180e1069a1eb45f482e9020a03e402b845b0bda067474384e309e211fc337821e80af02ac1a68be901f20ed417481970332038400390c700ae160c0b1862f00be15dc1fb844d08be100c20a819d0386067c9099205050a1cb4a5940ab81560d3407080810f9e08d2055c007218e0ed41a687df056e2fa417480ab0c99087e35086e081030ed4ab980172781015e1da834d04a5001e070834d010202640038057076a094a02bc01502c60204003809901c20d3407182bf18c2087c08582af05a60f041f283e700be0db44e589c90bf2015a1b6c005004e131c3b28d9d055a3a2c18181cf22ee472c31180c706da332c45f83b1027f00d409f85288763009c0028ccb10962344052863f0a6210a21b6c1d103ae264a169c0e301320abc1c2880b18c2106c20c818b032e0a6402f87510ffa17dc31f410b901602641a68b0307ba042c6f281970259087e04c8c6117f2087c1698057073e0ad41ee837b04e23e3c20b427184e2536a169c027013231846ce82bf23ce0b4c48189d913d214c48a08961028610048f442d38132318415f84290f921f1420082d2843f009c6308d9d06c20ab4157821f23ce1f14788838f0dfa0db42148b59076110a62fc89da86db009c214421f804e0d8415782ad18c2367410f87c51e220e3c37e836d0853240c4ec83b1807222a4320436d8abe2e5426442af98c203bc3e491e7043f009c0028c611b3a27fc4cc89f3121e19c44f2410b873e5652040c081021636341d88254821702040b18015069a038c085821f055e0e1492d839f092a0db425087c908520ab44ea436d8b764c2415683c71cc20db42fb81150b690abe15789d90942180c5e4913b26110abe34682af0122394a157c7ad26f2337c6b38b590a1214cc21a84ab0d760a94156930905921b04157956f245219ca360c25d079a017c3f484970e5a2a6a157c027000a0abc6878a3b29962cfc21d94e48d77009c0028cdf1ace2d6428490dd22d618d4665882b1476227c45984411f3e191c06390628d6704f4885468d950e10a6013800521ba448c2958ccb1476227c214890313e644947aa86418a5e436431a84ad088110a6013800521ba448c2958ccb113e45ac8d6850916b2316c301842921d60b6c22044a193b227946c9860309f9087e00a81630102042c71482350b761f3c5338273043e27645e489c6843f009c00283b50b220d34543912321ba12841e38a430ace2dd439688390dda218410f81388943009c002930d13921854297860310562d442ae91db1e0109ce0df907c846b0ed4432921482171eb40708f9902162fdc1da834d02ce4a1411a41678b76059c5b2410b8f5a05940858a1e8103058c07187ad04e6001c2508641140219f4040464181c6190433ec81110ca0fda320c0051b3a3a3463087eb29120f3c27e89ff13e627948348615245e2aec09b88d089fb0014a448d0b267d015e4e58057138d12861c2839f076a31843e4945d13e64e9c89e4007869a162405782b7000d09ce0b180e104e60ec412a834d01c6190427e824f178909ce0b180e101c6128432084fd073e0ad415183d904e513f6746834d01c6367427e83b50c820ad45f48091015619f490a85bb0d0714c488989da8cfb49d49424641804e00146ce8e8d0c8224444cd8a0124ea279c4fa89d70ce32114311901d2215190600280271cc21fac3f3948913a2272c4e489c7079e1cd441591d1117a211a27ec7ad102a059473087eb078210641c2839f01dd12861a68589015e0adc12a82ed17d2507c0cf8443155215421b5c98d0d6e27ba169c02716b20b4a0b4c22102730dac1b9813902d10f861cf83b787b208bc6e3430993161adc4f0430787b2371c138841685a743a48f44255856e4c020b1c2551386058c2dd85c11f72523428f89b882c709544e187c9070a0adc1a68255138603844c387ad260226d47dc8163137e0c1c4dc91250dee26ecab791fc82c7001401389b511fa038c3b29015137202644e2852b0f9244943d688e102c509561da834d00f626e415b8be92602024491789b484a720141fb87d903320edc00b407b856e0ed41844015802a0cac15b807b0b12160c4da8253136e3d2c16989b9013227145368309138501ee00a832b056e03841a68255260201ec16989b907c22fdc3d6832b0132271447089b501c6270c7dc91250f9214ac0b1c2eb012214c429a947d095a47f40138005048a1d9447e89bb21a226f4a29816322ba55521f0c099069a1eb418488151c7d0c261a68be905d202ac90a81bf14cd0b4e00a832b056e) (ReplayFast.packedGroup 6 0x1401381188ceb001485f4671800a009c733466f804e0014828464d804e47a2320c02723ad18e600280271919189e00290348b8b009c0028f408b5300140138e9c8b47001465e4575804e21f22b5c005004e24e22b2c027000a46822a1c0050b5114a601380052345139600290a2873b009c1ce44c1804e3f7a250c005004e171223ec027122910de0139082885300147aa4421800a3c2a20ac0271ed510460028f9e826b009c0028134880f00147c04403800a009c7ce43f9804e00147d0436f800a009c1b743eb804e001478643e1800a009c80743b7800a23421d8c005004e10da1bbc0051fc50db60028e32801700140054367800a208a183c00510350bee002881e85cb001452a42e3800a009c51d42d3800a009c68742c9804e001466542af800a009c4154299800a009c41c405b800a009c02d4285804e20a213cc027107500e6013803884a7009c41b4237804e296210fc0271065083600289488353009c47a4167800a009c44c4165804e28fa0b1c32902a3264c4c89081132905061a7824a825f0e7c96a410d8a22183453940fba772274a077c6dd08f9036637984e92ac102ce5098a0b0c8e02ca055c2b703862ab202bce912151005600a85f708be0264945862723c21d84a9f91df04f2015c63094fd0dda122437a87c504122a044ff4057802a189c00380d90b2d00560038015198e117c701915b04f60ffc60d4015802a015c03ac6cb00e9015e00a845f00ae1af4775883c80af005422f8057033a1a8471094e680af001c6638e7d01de3f3486885210a0e005415b953b01560244a4b82e3016a4dfc3d6942900ae03ec765841107fe1d6471081cf021a14c4a96901b245e272a086c9b5138e561473040fb98c214c410440ab856e331c884934705de4fa405587590e5a13fc2498dba81df001c06c8015802a32ca03dc34b15e9015e07d8164802b015c03280070f5a331c22f87a90a42159400a872d21a201ec34e86bd015603bc11892d481df1eb42d18d2d01de041407dc16701f504163f38d152142290c4e540fb938a05044c140ef98c23374ab340ab870a0ed4880956680f714843d48a7d00f60e7c1d983f9080e03ea03dc1a3033a1ea453e852105de253496a9497008605440ac8a9703121bd41ff87db18c234240b2405780ca117c00385711be6009400a80570d7a070c242957f0f0219d202bc7ad000e331c03282b708be15c400a8df31cfa15dc83d8183148a05dc05c852100c6550c361869300ae067c13886e500f60bbc4a6841d00860564970881480f70e141da80ef28ba44042b389c280af06a40df928100ae0ed41708815083d015e20b841d05ca205402b804302ba1f3c54b4057808e48545248638802b117cab186a0800f001c8638163002a038402b807b01560e1492d839f0766126c082864f088a0ddc0028c610f9227fc48789e513aa2844917850b055a3cec297810d00fa3b12082c3850aa6038c09780ef055a041422f82ad070a31843e489ff13ca282428590cf020254d48ad87550346298a097d0d118c21f2407789ff13ca284450482ad01b904363e4830513320754508410598c23d343e489ff13ca282406ec50b1d3502ae659810d008601ec02b8007218e154c0b1801501c20d3407187a905d20bac0e1819f020a02ac0cb8285025a113422f845b0702017c8a38236815706740cf8045008602ac06e83e701a64b5407dc12f031103763d6820d043e1b8407d93d301ba105a07dc58308b617b407d8db0843f202c69b83ea841b117c93e86a0815706740cf80430f5a083409683810156117c95388150a8502ae3d685830aa6038c11b844d0aee03ec6d886e101561c3c9b3420d8b06154c07180d325aa15dc226845f046d04160cf87ad020a087c10681870836105c40a878f0f121bb210fc6252516189c17d87ef0a8504162b585830f5a065c0828db1041a189494582fb07ca1b849d7923a841b18bc27484f10de504361a68cb30f520ba40df941e81bb43d43ff40ab88361e4c20b407b800e160c3d6852101ba496c055807b11c2087c2b8407b800e160c02b807b01ba496c0558253218e0d348fe844b08fa0834086425381a6187c2bb420d8a0213941b3410d8a0a017c3c282990f1a1082055c099000e154c0b1801501c20d3407187ad089a117c10682b723fa08dc16480aa81bb01ec02b87ad0132001c2c1855302c60054070834d01c601140868815043e55cc1cf80dd089a117c11b820d23f9037602185210aee49dc79b80dc821b011400385210b060d343d688e10a0604341cf82b505920c1c0558bf508fa12fca05410d800e148496785030f5a238404c80070b06154c0b1801501c20d340718253021a0abc23e844d24fe08da157c00701a60b4a129c5030f5a238429080990b06154c0718631046e113423e84b3097e4ed211bd213186a04044e789cd167a2622080c027000a0ab45218e61078e159c86e912309b63ac402d8085110a08da03dc0570f5a001c1a68199032e01ec15782b702020414129850310820b4e260878484a7496c02381bf05d1040615b834d26ca065c003845b00be0a6415b87ad11c2094c0cc85210b060d3428182d30bee15cc0808841096612fc9a642d385d602641c2840f0f3e205c37a872d0fce5442157c8e10a42160c1578503090a04042ba42af83320d3492d80472696)) (q (ReplayFast.packedGroup 6 0x8443f18e8d0bee4bdc04b908125e62b5cac64a218fc6567c746496b84160264864834f056e0ba40dd86e692cf026c0518882913f180c2fc806b01320c52062d1311b72546421f80c5113d258e1a6950292bf257ca0048b7876a3abc15a88b712c6308c6b2822917fa0eac1ff8ed117d1258e15a8eaf14923a0405883ff2286067c90248b78bc2485409382bd116d257e3978ffe925b3abc28e857f125a258c056895e92c715fc757851d125a21b42a5495f90da48548378b1092b702b41a24957998e117c30f953c92a70ed4a9287de84b70cfc12d400b8f460aac332800b061521b62f48d650bc2089c54b4547866234ea1a2c35710d908664f989eb13de3ff46db950a82fb1174280848482eb05d40be811083cb008c1a2880100be079410c80470886121c25d854681a3034451b480180460d14400804703c2086610c824f0435200622184ff090d1d067438bd9097205ec088440593fe318466e431586a60c544ff880120ee4f6c14189db13d217dc42e89b9215a513c4bb4315880a27ec3a089f70f821bdcab58353101210144fd8315131e1d044fb8ee912ee52044d2832f173a0844a3b8755152a27e243ecd411371101683089a5080a27fc1a98c650e660842191c1b1054e0c8c16a425786862bec1eb825725411f6e2eb887c86a71f6c4fd8353265e276a3edc06b062a254c3da806b0e8227dc3ed89ff210227e41a9955b13b5254e035874113ee1f6c4ff908113f20d4c4ed834f11d9238639a82e28fb70d4c29e89da86a70d4c29283150fb61014407834f076a02045d4815507ed1f6e0358353062a1ed43d6880f0fb50d4e3a089f70a4a27fc630895311c227a47468353137242b4a50897691c301ac4ff874113ee35444fd908113f21ede2c0805286a70d4c3db83431aa227fc035874113ee27ec2c090810f761b1c4fc47b786a616049ae435380d61d044fb835313f21edc4ff9081299227ea3dbc3150f5a203c7ec88e086a70d0c36385250f6e0d4c05c8315129b01ac4098afb12971b9c8c2435380d63c7c4f4431586a642dc18a435386a6318418ac31513b60d4e1ac87ad1902368a18ac315185225da18ac94b134a0d4c4ff880f06290d4e4a589a506a61b7c8b6894b134a1d044fb894d13f243244a9ccdd13f52536035874113ee42046d489fa9297305c58689e88e831d04407894b13b631844a6895306b22bfc4d288d3164225dc60b89e892a71d044a58813101246424a6c94d0e82252c40488131b021b9a4a7c07b0392377c92d494d84221d04407894b18c227fc67a89a492971d044098a3c919f233c686485da7b60f8c42e48cf919e31b23a0c74115b63d5c78b86d312ee27a459889a51786276c6308c168e8325344fd894b0e812536708876515b646424a5cadb1eae3c5c4ed897713d23a3485648e18f6a1f6e4fe8079074a37140a794288dcb0ad487b427b900a1f6c3ec8eaf15ba371438d8a0702aa09ec4d6894911c20f748e286e50ff123865078647013227f44f1850b12960f8c470494b813227f4285841b083a252c5b6833f0545252e5078647190a27024a4c805128b343463693d309d213b4a9c427b813227f44028eaf13c6142c3ed8dc5029e056456e8a070cee2c0c4a28a0f04f6251e2918cb2928b191c470494385a621e40ec4941865229d23a6cfb5198e165c361874d264d24fe1ac8da6927b17e44bb493b95960b4a49cc039115124de15d917e9267111c84d49239246122a2b6c56d1add235e15988d6926302bc93f492f8eae1bca496c7cf1c462922495ca4d13dd24a64fb91bd1375249e2a88ff51ac924963d481ea9247224c17149219b2a1fda48fcebb26210fce1f9921e923b02c47e7804692372b7c3ec85e916212466223936a818b0b2406282e4922f16242a84915934a48144e541ad835a0e4466249138376032a47aca1d14164b6450948f38636073c93348f19a860b52470c0fb0f4d23464f893050bf202644fe43f59d2a265c1fa89c0916f147c53f48b1838641f2272c7a30656205c2728d9505a5229617d82d291330d9c4304835906a277a394c5e91aca2c4439487d8901b20344f64887a46e280a3dcc59b0b3239843dc488385ca087a43ec2c9043d21d64c99081132121c69258418800b0014a6542db800a0b6a013c0271fad14fe00280270a7d05c60138170831f0014013818e90a7009c75f484b800a009ca904847804e00148874845800a009c80a40c1800a009c0604841804e44d2246c005004e123241dc005004e4fd23c1c027000a1e0a41cc005004e2e1a41bc027000a4dda419c027199120ae0028b3e905300140138b5a904f009c7e54823800a009ca61481f800a546a40dc005004e553a40bc005004e3f923fec005004e38723fbc027000a2f8a3f7c005004e2f523eec005004e42ba3e8c005004e35823dcc02721811e7e01393bc8f2b009c0028c66877f001401383be8f2700140138e6481fb009c00280fc8373001401381b88c43009c310478d804e4b92149c02705251e260028c3c8f0f009c9054785804e294a3bcc0051d891dde0138a568ee3009c7a14709804e1c22102c02704091d6600294848ea3009c00290fc8e43009c0028b8c8a4f001401385268e3f009c88246ef804e3f42360c027000a37da35dc00527dd1a4e0028c4e8d1b009c0028c0c8cfb009c00292d68233) (ReplayFast.packedGroup 6 0x1634abe899c8b1b26dc2c589b500a60d6c4b789c31f1a54b460b458b87f623b476f834f08120ffc404899d1bce16321fdc4e1136a014c58389c286b73ebc1ad83fb1026027449f87b10b162c2c472846c927f555c1ad43fb9dd20d6e1ad83fb136a014c742436d9a1618ec3e287c906da12a432649298f424912249cb110076124c3754001801200041a348f3895a009a2ecc5d90b96171c48082368bb324144ed85d9046d1d763ae928a851b0a9c83a4263806e13dc7a486f909f616fc3be863b04c617fc14688d580b6222a403c0ad21491e3e4248a1088eb200423a805e8dab105c3c7841a8d9315ec83f46878a3a4af2315c6871cfd11c6943847113091636108805100d507ce0f99593050237ba12bc34307ae095c18c83a3231e33f219ec36710a108ae245816c8403525ca144053867a014c115939b0b1a08ac0298b3101320c54100862b028a1b5436988070d9121966db8a02900f449c49446d581320c5428589ef137e2eec539897c8d9336dc4f5462b8456014c36c8b3089072194734422b84560cf69ed80528457014c04c8315028a0cf411588f31b6e241c241422b84562eec6a680528907142c2e8924d0a5e310c2008599084a0d1e49c8440867b08ac19e805318520522115c201028a08ac1a3899d215a268a1a3c22b00a602647a88314845708040a2805301320c542928347090625e436f8db71aa6201c150835917da2c549e9822b0971120e1a3893f00a50d1e4b6833d12f608044b7805301320c54285834686bb026418a850b12de25ec4b68347a3a605244bc433d80a61b1c51f420190ba014a09bce9116b2256463f4053826e532402941f78fd607dc3f3416b8bfa1faca448ce70b3605ac41c41f7a91216642cd816b09aa20e209bc137028a07dc100833d00d617443f38fd50f923e241c28de704210cf603581372846080636380530a4a01ac09b8bdb06862af48c88483129a0c5405c917913de47ec37b89ea83ef014c100833d0d9207da19ec5250dcd080629286e700a60cf410086d50c55080609b87c11ffa014c03590870782347c5a5413780a6149409b833d16421b9a09bc13700a61edc10091572a3d08063e0852504160c548c88ccd1ea2538209bc34700a501fe03f8137023d014e2928053041608041ae86d900d60c542fe8ad7049608443f583c12282221e1c28de68d2f0284422435d80d6149410583150bfa1f048c886e7199a0d745dd8b9f110d0d763e0850b0ba2304ca70405380a608040358525028a0d74373913b230911ee650869686bb1b1c10085252192092c10894e917ca11744128743147508060358525040253a418a83538bfa44ea029c58121a2014a100c2010a4a2354108420186a61494035835d041653a41088ac3028a36a42e88e61040226fa1aecc2906a61b7c0358525062a17f46d48359160a1fac1e0847b06ba354c479cdb7134d11ee03585fd042239844df8db713750d76522839f056a525c9ce43539b520d7436f806b01d20d642c0814511e60d4c23d8aff27f90d4e292820b00d60d4c7f348f38a4a23cc6a9835308f523ce57a8d11088a496a23dd3c913450d4e1a993c9136d0d4e1a980a1279225d21a9c5d106a631444ba43538ba242b448187c91a160e44a44881e829302640a4430fa8ee20241a1847b0c7a2bec2788b90815328ac054830f06a61b644f294a11026260464189f325f642b4a7b89c286a702a436c835315ae26ba1a9c30f041628ac63089e506a6142c0548c1329422602054c30f145602a42c08053041646ea054c30f0152082c5158a1f270e4bec2418faf1691120ea748483129502a65158a1f015223cc94c87e691e70c3c51589f3270e287c054855d089a1b1c6f88a2b143e02a43f34791a04219d2352d48905c515f620882e2861f4cbc187434984ca0b243c8430f869215f418786c9241d1a463ab9296861f15f41a4830f004a4f9a2bec57d09c226622bec1f5145627cc1a4830f1302287c348851f0afa270c19480c30ace325c4ea457d99da15f48c2469186923b9c4f98a2b06a60c3c5194349945646ec2c383490dbe2e021a4ca2b0d22282450b8a110d4a4a644cc9523263a322ca5889c2861f30a45268bff0d8e29342c5933917fe1a8c77b83490d2228245158a112532294498f82b3015e427c6af830f11e52946508858b2672285c5158a1f22ae27cc99594b113fd29364cc8691141228ac50f89c3149a28440ea8ee910262d7450b4a4d8d8e555a348ca2b0d221604074477f8a3a3dda348c77f0d224e1c5268a2b25f652845a4477f94561a4452689c313e646441ae8981018600fa348c77f0d2228f2526ca2b0efe07ee1a1901f03f623b48c8477f9456287c3bf901f25324bec3f3477f91a6270c4f98a2b1302030c0748587007d03a65bd80e90efd29062c68af6947f02643aa86990d2e117451dc1a32ac128ae42e89c301320c549ed91e713e628ac680835b14672d544c04a2b90ba270c2c3858d25ea279242ec80910ba0a0a510c3ed1bdd25ae82b841a86a30adc91c41458bee0a0c746806b028a147c510955d2b3e1eac10882b7037a092a0a2c5f705063a3410594e904220514864958c828b17dc1418e8d29d208440358351028a3a621a8c92b0bee0a0c746806b06a24be437b8de112d528863f18e8d0a3e1eac15b92f9144228ac75991849457))) (q (q (ReplayFast.packedGroup 6 0xc544fe8c9f0a0e04c45be855e94570ab41e38019120a3984304860721ba206c346480181220c544fe89f700d21d544dc856d13960ab45158e030bee03640d1822d0d421a64945844d13d21b2c4c78547134a20042b14a2b8eaa28ac519c0d9030e068ca02853894570f046868069137215b44e582ad062a27f44fb8805187627fc4fd80190dee33fc05782b712ee1eac53b81308adb1d541f6c3dd1bdd01a603489cb07da25dc1a081ef1db10fb603489cb05720fb451580e30ada1eaa518d0890362087c769867525a101a603089ff0e66269403089ff145601a44f485f707c62c7c05c819518d2276a515c3e31c05130e0b784c29447035c2bc4969a11a258622491f692b30abc782494da8062a5a4a5c90513b6497c298850d0a6a49341a3493d89e2017a493c7e71401229e2b3911b0176059243ec2a721b9200605790e28ddf27a44dc897721c62ec2335c3c107ba3a2c4e5465b8e0208da32bd497254118865b0898e880b1f044828c6106d90ea658f83a9231e291211dc1950476101463a86208477141c6ce8c530b0608ea310c19513b610142988463812219da202c8a7032b0cdc0ca89771262118a0cac337056606541749311070a110c3e387c90b76400c4f48337178a272c7d293110936038c49b86f5062a27f448281cf03de27e433d89f70e063574323821f04a6114c3c492c705f5065619b82b3033a4724500831707824a5c5b187eb13d217dc75b410b866e0acc94b84172a9205dc5a140d196260b24310401981a20c8418a89fd0f8206544c78335065625dc4dc801913ee118c4ed840513f6195c085915514023a3453689e88caf00644fb80d1032a0c544fe898f066a0cac4dc846313b60c843e08c610d6a45a437787c50cae10ec3808703120a272c7d28759043d118e4fb82b312ee24149e693011baa272c92d819d093647247418a011d1a342ca388d8929120f8200cc31513fa06544c7833512ee03441908019070a42cc49889da8033034418a89fd032a263c19589b905660c8400c419581a2065423189b8832b034432d89f7032a1f04630866a8cb7034418a89fd0c9e2004a9484630cb626e2231c31508c627f2400c1950f8231843e286f713f61c043818315032a276c4fe87c118c2034419089050f920e14377865701c225dc19689b92a1e2bcc4fc8a01297600b49b0834928b620da377c52f0a6a0244a4d8f6284eb06ac95b854e832b034418a832113fa03844bb832d13720acc18e89f7032a27ec5798a0104ea27e435386ef13960e7c1eb837d0f0336cca074275aa4a09d2377c31513fa24147d294711b12543c4fc84758c8e00b441b4195862a27f406880e112ee0cb44dc82b3204e126c18e89f70a4a24143b28195139654a437b8cdd0bae3c443e38253070a228c9fc81ab1aed065606882b5032a07ac4bb419581a20c8418a89fd065a26e457f8bc507ae389c4fb81ab032a27e2231c0e1065a25da068c31513fa269419883270666263c4bb8781062a26e44d289fd0b12256c068847513f6079436586d713f227dc49386f722624b440d986ee83cb16244ad80d108ea008c0f288010a3a30b412d846288eb162436e847481a3065c0684781862a27f41998977064e26e4190878122aa1f3602a89ca8f03276c3e08c6113d21f241668c50831f21f44bb40cba1022804323831513fa0e14482893d134a4b440d58db9225a1e044bb89610f9a26e419680cb1396130415682c9078a4462065c977062a27f43e689b9065a0ad40658b0305de263c8ea893502be1cb40c78a8321c524fe0a1871e927b191c18a89fd0d56198c32383910ddd249e323859313ed23968b98a8b07e5196e18a89fd0d6a1a9c4c7950f13f1176629282c505a2229c92689050f8a14c429a90cd0a1a12b41a342c79372176402a89cb0a4a4cdc32d87c3058e455c92f8c9305b10b1e926890513d24b349bd8c5104a60b1c435c63505f5196e29291008bb314941c89100876327e415383b107223d1416a43b1862a27f450082a721ba33a49268525120a196c17185d914d20ec232dcce71401001621d865b000a1e9a3c0c31513fa001c1c281ab056649a2237cfdd08dd19e64fb80991415130e0b98c68870314cc9ec80a483430af491340ed8eaa078c77740ad8d7a111c33c81a10f56111c35e86791756164c435851f033a067c53880ad01da249c2a884c30be61d541c040ed8f02111c35e8679033a29c45d5864f0e26161c3968a3f01d9201e28f8507026215742b080c3127903b65be87e701d91e0622386bd0cf214de0ce874314e10e063d486f50b7647bc0a7824b07021f144ea40ad8d7a2eac2c984470cf206745388537100e111c5d68781015a4b9a403c5370b261af42238bab1ed2201c012486b888e070c33c47ad8f5a288c435821689d71bc437693ab09d625a20dec1bd0d7e3252407d3610a5620e227ed36109f91ec61508d910b29162e37a90a50f8e02c484e43fb8c8e2e64136894286b7162c4e1835b07f6271404c89b913761ec46db8a31137d0fee1fd89c30b1714f43d843fb86b61ec42c589bd0f824cbc653435b8f620d6c2c380e886b71ec42c5835b07f600943698587088e28c44998f831eb612ec8f847b18b1626d402989c306b6082c4dc952d0a163f6471a458d84e20dfa2c5c58b136a014c4e1880f1906162c4da80531386) (ReplayFast.packedGroup 6 0x24144ed8c6122de10048b38cdd08460d1a06cc2f301b20cdc05589ff032a08ec0ce8dbc8157089c4fd80ab0be204140ce81ea820b02ac0ad8a0113d23a3463b85070abe02e458d40ab82b628044dc81050cfe02ac4a985bb05e227a45e489cb116e0b9a178c1051be602aa175cbd1139502ae11389fb020a26e40ad8a01076a0c544fe8905131e0cac05589f705d608d44bb80cb13b60bc415b87ab0a0e0eac4e58b13055a36242b390e70f4e02ec2be43ab876a379c118935507560e760ce8e2085e327a48718f1e85d70c544fe81051372263c195815b140216ec1758eaf0bd222dc3e789cb203629340e791a50d410bae18a89fd02b626e4082898f065619fc50082bf13b60b9c15b87ab0a0e14c404890f908be06740cf895d1c4224549aa89ca85cf276c50089e91b3a3a346288d9314e61acc31f41059372056c500822713f60ed418a89fd120a27e4173872f020a263c19581d525b227dc6378f0719121a3c1e685bb07761e84217868513b62e7c298839d00fa0c1a082c22713f6056c50089f90e5e0bac4fb8aff02090bae17580910696089c4fd815b140227e439782e713720ed418a89fd120a191c08288b7056a2f144ed81ab16ba198c37a8baf000e16ec4bb8683245a00b432042eb8696089c4fd815b140227e439783b505d60ad4082415b876a089c18a89fd20ee21fc40289db07ee16ec0ad8ab50f5a04cc0ac89f70dea4cd452d89b9087a10ec23089f91556191c0d5914905e214a47e34461a0ee00544a343af901612c2173c9f9062a27f417386ab13f50b9e18a89fd13f21a9c357814d8c4227da06cc9b923922804a2f83c1066e18f474189cb03d627ec94b82b3254a05344fc822713fe03644fb8337032a3e8a113c3b518f507ae8e48a0128be4a5c1e082b3254a1d943f487eb12be05362309292827708c4ab24103820649ec117928a819704ec83b89ff0276032c11389f903d6141c17389f70c8e05343d389cb055a0f8c4dc42e793fe04ec06583dd13960f8c17341eb8276032c0f589f7193e0b9c1ee89ca85cf26e400c831513fa04ec06583c1044e27e439982ad134a4e2c18182b70386263c8a68cbf21c507ae00c831513fa04ec06583c1044e27e4323814d13961ccc4d282b718ee45344dc89e9055a38e4181898f03d6438a0a6c13b07ba032a09dca0101960f049198c97044e27e406583c11402272c17389f701b227fc3f587e90e46257a06cc31513fa24143f586090c0e3e941df40cb862a27f409d89f7044e27e40a689ff01b20ebc3ff874513f61bdc89880cb0f8d0ebe18a89fd027627dc11389f9029a27fc4828a01223e339c1d789a5196604c45be8b6322761d444e543af862a27f46738905211201546d789cb106e182489d414da0ee0ebc5be8c9f20ee280411389f913721c8c4fd8f5d029a272a1d7d077044e0ebc39189fa875f28045cf89f8829b37bc6f38cfd27560ebc096413b81b211ac0a689cb0276269415b81c3077a27fc2c58ac8827741dca8489ff027627ea0a6c46b062a27f415e8def0462379c67e853b070a053496f90a5129a11244b4867b134a06ac0ce8cc5063e26e2235c227062a27f450082e713960af46f78de719fa1cb41c2814d025a42944a693ab008a25a473a89a50356067466289b9188a4a944f442e79402089c23589ff003a152443682e68a93164c125446b862a27f411389f9120a01544d281c31b12339caa382c9098227ec385867b08922c5c4c78f19262226e21dfd471106d036606c818f9bce33f40c0814d0259036606c872d0bee089c4fc89cb08d627ec2a4853b0eba27a40c7907713fd063e0af831513fa1aac482805509822694881878905ca0efc2af80bd031d152627893ab0c5d11ae39685f70e8a249a06cc0d9034e08b40cf8def044e27e423584e90dd6152494589e920ee1bd44e589ff0f8e43941c289a505d20d3419b834b12ee26e48f1898e88d703640d3846b0a934534314446b9bde272c06c81a3034e08b402f8185063e26e4156815f033e4a2c4f4846b0dd646e483b89cb044e27e44ff8055134a32cc33d85071d3627da235c9cb055a089c4fc89050dea41dc4ff80190f8e4394832838f071a269465987c50a0e17543c9422792c61d542a48e0318da03640d1822722b61a6451d8a7108ce2a2472d846b100215443e7936e8a93258c3aa8a330782258c03489b90eaa0c544fe8d0d0a921ea42b6844d14762a6c54489cb0dea29144ff90e507fe0ff4403909f1349291683b89629477258c3aa84e71ec255848dc84b5034602b434c880108d615422b6c96300d226e418a89fd22b6073c0f1898f06563a2c2b689ca8a931d543d58549034e557c68249638cfe280451d83c112c627fc3f487eb0e5a3a345be8c97139628ac4dc92a31899258e51d83c1062a27f45008963148a26e45298c9714a1294e5b18130948b327c283813116fa15743f6844d1f21258e18a89fd0642258c4dc82bb03de327c18d850702622df46784963862a258c4fe4a3b94020c544fe8a3b137229144ff8a5312c70cb4195832712ee263c4d283b50376258a529ca01147626e452289ff1b9629464e58a4d062a27f45e4901b13d204c40e78e211a0a1eaa526d1b51401291633f89051456272c6f78de72276364c3968743070a181c3f489fb0f8e1f241e686fd0dfe1f6a51dcd6f0172)) (q (ReplayFast.packedGroup 6 0x8dc2ea863a827f280487386a4827b00544d2806913fe04f402a89cb030e060467e413d8bee04f409f8a010c5e131c18089f701ee27e418a806913fe27f400a89a5120a1fac3f3826f00aa422490c8daf139609e411b88e705c6364c4dc919b22ae263c4bb8a310e790c0609f862f09e203dc4fc8067246904fe03489ff002a269402a80f713f204f4945876107ca18944e587f9275e325a09ec06913fe00544d286292aee01541f689ca80d303dc4fc813d00d227a41808a01002a04fc3da83b1109a18ba1d8c0f713f2005409f8315027a01a44f4830114021ed41d283db030205ec0c28ddb218622743d483c91f560d7a09fc0f713f204f403489e9060228041d8831513fa00544d28e9313720a9c1938e6113960e9409f4301a3c24a2a034c13d01ee27e42a98629100a42d407b89f9027a154c314880518da03dc4fc85530c5201a44dc831513fa00544d28327054e0c040e783e7097213b48ad43f787820e5615d923c827b03dc4fc813d072a27a41dd8a0107622d1407b89f9002a1ed43f38b6303d21cb41e086a119ee465a09ec9b907ee00544d2831513fa0c9c15380f713f20ec41dd8a0127e20e544f48d931cc2272c1d287c1120a27ec20b852508aa27dca94813d0b761f7c90a86f5026611841bb86430ee61cd417183b70f0614545394461806e06cc2ee82d9149e1e44463413d864e0a9c9f88d93235a18fc27d84f905c60b24450813d06ee209c0d98d76827b3cfc09e82d688ab03dc05689f8882f0ec400a89a501ee27e41dd8a01072a27a46c98e6113960e9448289db1b3a42b45b882db13ee3c1c2dd910a880b0ddc429864287ef03dc4fc83bb14020ec4730807313950e5607b89f9077628041d883f7137239841ca89ca87ef03dc4fc801507760fdc1258b4513950f2620d8417102209c21d8c0f713f217dc1dd8e8d076200544d2831513fa0c841938331066626e44c78aa712ed0ec607b89f90bee0eec7468a01002a0f244dc83f704960ec44e543f781ee3a4c4fc43c9802a269407b89f90bee0eec50086070c120a9c1e489cb00a2406c86e81f522660b4a1e4c0f713f217dc1dd83951d190eee4028d0c87633a3c1d2839529aa26e21cac3a501ee27e418a89fd002a26941538327027f379c1e093551c32388207bc31513fa00544d28905027e27fc07b83a50196276c1ca855307620f041ee83d726aa28044dc84c7054e0c9c615830103ae2dac304864105a64cb442b8403233a27dc78385bb14d2304c06643b1827e27fc6e580f6872b04fc4ff80f700e627ec07b813f13fe0e541d48a011d1a1faa1d4c3a5100a0f749c187f914de55da1cac31513fa032c4ed89e908aa1aac6ce813f13fe03dc1d28361002a269448284c302ce0e54500880515ba27dc933878704d60b8a1cac7e307290baea2387a685cf1a2c347864b08ad06e62ac81b881ef00544d289cb05520bac4fb8647075203dc6ce87a681ef0c544fe83a913b60bac4fb86470d4e272c09f89ff002a26942a983ab1402092c76a95471b12339c173850d055e27ec45988110e1a115c62c80f6875720148f242e7973e551c6c48ce705ce23321d4c2eb13ee0c544fe8015134a272c09f89ff20ee1c8c50089fb12a21cbc55f87e725b20f1c1e483cb0c0e250a1caca011d1a2e7a175c13f13fe0bc41754347897e391a178c8050e262b74ab88b1085d704fc4ff80151396092c36b8d8485cf24eca234195900a1ca40adc805256504fe00a89a50f9a0c544fe8015134a24140ca815b140236bc673813f13ee48648448837046e18248ae88c124390b1e1db8644827f06544fd813f1e66276a11dd489101d056e0ca8c6513f504fe1638015134a00642e8813f0a4a06544fd89050f8a1f241c8815b1b3a0ebc2ec823a858f17440ca89fb002a26943e287c9095a14d496682d1075e08ee00c867f002a26941d882c683d70e4437f8ef8832b00544d280cb13b61f04630813f249a24142008c43043e10840adc7a70a62192c4b3414d8e62149a09fc4390f91041627d858481b302ec33840ab879a2e4a00dc245111a22fc09f8394802b00544fc80ab13fe03644dc8905020a27ec0a689cb055a32cc28380cb0f4e276c325801a829b2f441cf82b5002a27e405589ff0a0e032c4ed8c610a620244177818d03562d9c4fb4105820a280405589ff01b226e46c9801513f2339c0a689cb02b606540f5851d0276534c4ed41eb820a280406c89b91b2600544fc8ce7029a0baa0cac39f28d9053600a89f9015627fc18a89fd01b226e44828fa51e320efc0a6415b940200544fc80ab13fe006406c89b9057e27a47468c45179210144e593cd12ee18ac3774105802a27e405589ff003203644dc890518ca1d1440583af13961fe44f482ad07824f4c83284c70f19005600a89fb0e8604148ef880b153249c475141058cfe02ac4ff80d91372280451589cb020a3a3489d4105802a43444fd40158cfe02ac4ff80d913720afc48280cb13b6318400a8a01224a28ac20087c91396193415a87ab0286141c2984015815627fc18a89fd003203644dc8015020a073c3358e030bee001c377410581b20c544fe80cb002a36744f4915b089a001c7244015862a27f400a80d9815627fc15f80d9020a280474681950809041606c89e9015627fc179924107c62e841d480b913963e9478880cb13fe) (q (ReplayFast.packedGroup 6 0x1d14401870d15c6312458884b50dd5026663280e9075e1d148a7809f013200540a088ff13aa27244d989cf139a14442fc86470f4e212468582a715de1c043264141875e027c04c80150282144428c8517120627cc4f588491f4a2bbc38082451105050607483af0e8a453c04f8099002a05140a08f4b0bf20ab440687a6828b28444e1878b141105063a28099002a17042cd892915de0d943d340e9875e202c3a28c3b153249c425c40db84da1cfa054c6490f25027e04f86cf0e16315204fc70b26a1027639f82af11d101e68b889f280d727cc97d855c80a714bc298809f0fb901262c48932807b25ac20f4031807a00c442e835a806300f4404807900921b7c36386d900d600c46e990a70152014c0a28140806301e401e87e300d63e6404e80490d8e1b7c40480e90062513c95a814901b6268a0a4c7e31f324ad40a08099002a058c0a4897482c742b40ff8c1281d30bcc5bf847080d74f6c01e4031806201ac054404990123e14593804880d7014c0e04049a56a1f8c7cc8b3100d602a485c835901d220240248ecb028216ec0a48c1312e9052617990ad06b903a63f18f991662268c74c8a4101b729cc4b6409d807a202404c87e300f2234c3698f172a0a3e641ad806b11d602a2035c053028a036a01ec07900620844035803d013a0d6c07491911a46092a074c03104220d64aba8e2d01520514730409d8da601ac1a181fb203e2b4c716820b0152005402989d913be4cac4f0403d80f200f404e80e9013a5324373409d82921b7c6d48ad30139052636381492192458c3734149868642ec05480530062084402a89a0807b01e401e835b0292058c054807900a627640358031179208420b1c03104222d4cabe824a829300f41058e8d00d600c41088e6106b505061058d9d01b727645398972807b00c41088581007a1efc667824a807b036c01e85810062084404e8149286a092a06dc58106864d7425887bd013b02a402982de80f301e42c3809d01b613840a090c7004a058c14192631696035ca2c8cf31ef20962141c2b309c2431c0128587170a4a5c1fe8eb708b6138c9ce8e572631096631784e3033a395c988416382824cbc3db8587286a28f405482b702c628345018db703ef326c00a416380d600c4108835b078e2afc035803104220d6c1e382ad265e1edc0a08587286a28f486394e109c225044ca414189c203a6018951e81b70274035803101b623b41ac834f2309036e04e8587265e14f40748ffc813b161c018821110124e6c680848f15b60c849ed89a3131a27ac5ce81f6812f181c40d40798aa601e41a1932f0b0e2364476935d225e01ac04b801501b602745dd40db8aa6025c2c383430062084425388ed225e2b9412582b3265e24dc0ce81a318820ff418c80db00ca4eacab040978b0e0d0c0188211094e23b48978ae504960acc3dd8355012e396449b819d07fa310204ec0a9188a1cbc4324079913e00c4108835b00f20274730806a80f3138429e8587265e00941ad80310422154c054814100f2058c04c80152736170494a4163815200c4108806b29c2030c0b18566828300c41088edf11da20240a041f78a7a02a20c7c099002905261ac8b0a80f3161c3698932807b320c3638813172e3d1a018c03129d200540fb835b00f202a4029890101be262c12c803d13ba063c4d0940d054e0c8c1c983911e76401c90c8039061500f612c867f00f202a4029803101be00f40a4806b05060de63968e088293096433f80790152014c01880df02910a0e03c80a900a600c4a748dec84b300c4a7480790152014c4ef94f900d6561489d425790921bdc4f0418f806253a415a839f1c564e740cf956d06f6052c5bc40799aea29945249429029e01e2018c53d0062325c28f818f0a5202a40a28283227601aa065c3ad0fa63594114837e8063095c1bc8c970a3e2de40218a970a7a4d5406580310eae0964a0940cb992e14741ee851f04ae032c28381151536122474685a084af08c412b830faaca4d5212bd4952852005437a8a65109202a20fbc4ed29620c3c0fb87d5015107de29383430c7a07dc56a825682ef05dc0cd425789da1f2c11884ea83ef0ae40fb881304ad07de29387c1002a01ac27691b30b8207dc294c51d192d07de3e0806b05e60d84697851103ed149e1a184f983de18f2276c7d50152014ca7484ed061e01ac7078d9d002a0bcc1b08c6103ed13b618787d5068602a402984b11c5a354416f40498eaa0122258c6c7119111ae10889d288c301ac50e4455836243142a382d50286209a20bcbf10fed0fb611b91c687cb342c24e821e87b749ac99143c98f4243521d8c2530fba213c1c0431588b6017a180d519087d04f63ef93eb0dd903de15582fa80d31824acb87e6802b01a400a80cb18c100660d88fbe802b03dc4fc813d002a269403489ff00aa272c63c801913f6061e3a1813f9c161f1200cc06913fe3f4c07b89f900323a34500860900d227fc00a89a5062a27f462190e71b5e01544e58905046e0b8c70989b92336455c4c789770d6e328c518863313ee02b44a5401980d227fc00a89a5062a27f400c80f713f2310c6d78a0100aa272c48287e7291204fc6c9915d26c226e424e864318c2466c129876b0eda263c4188879015a3c944fb8a31003d04fe03489ff1402522400a89a5188636bc482813f06ee) (ReplayFast.packedGroup 6 0x4260188e4b064213d426f847900ca065c28280430976008c25c8185016e042225cce4b0aa612e405c92dd22e2161223cc47909c616e427a84df0f9e00c47258023097316e41908c7f031e16d430191ad0c8616ec0c594930b0911e62dc84f509be1f3c0188e4b0642154c282805f097212ec01182951ba211e40878a4b18fe16123e7c55301721f3c1938f4b18d11f3e2a980b91d3231a23e6c511238252248d891f51fba24ea356c6ad0d560eb20b8c5f902e10a2614480028f970afc19882508f7f1b5c056802300911ef60ce867a83d307a48cb47bb864a0a0a3dbc5f70b6518c6318949f24d91ed606b86a08f6314f43f5478d8bce1e323d6c5fd06d91e460a7812d037e1e362f280468f17187c30d805e8f071f643eb85e516211dbe19782828db7174c99044a38b0e4ea400a43e78b122dda031c06307cd124e04a86c880c7018c03386f527c10f9e076928b0dd22e8406b853a845b45c44ba41958dea03b43aa86ed045a065213ec9f31d2227920cac6f50eaa2a243748ba12516458208dc5f7023505866f980231c7a268a0a0c457060e22b208ec80302c2239208dc5c70a164912076c09f135604744d7818f10921bf40a487c9048a06542a98141133a23ec11f811b0bfe0f9c13e823701da214c45682e3006219143b3876f1be626a40eb82e684fb26ac08e89af031e05243e4838504f90f9e4d5811d135e0c2c0c781490f920e140a0899d065a03b413ecfa5133e07461ee8de681db063c08d85ff135604740a4823f135e212437e87c9048a09f44d38141133a23ec32682370cfa03b4171411b831e26ac08e8149061608fc4d788490dfa1f2412286f504fa269c0a0899d11f6342c31f864d046e087c33e811b0592214c19680ed9d16075c0e889a901da261208dc18f02be046c29d8f94832b05044ce88fb031e268c74c8b5522e2027c4d5811d135e05244248d0b0f92091426441418282027c4d54141832a05044d3827d831e04746db89ae832b23ec0c789a31d32144408e89af029216648c68d0b10921f2411f842b0946193424588b5098105063b286db0b1626a40c7811d135e05243e481411f4a050c4cf913f057245344d04141823a26bc0c781490f92212412288fb0282035406b896d0a761ba42fb928b04ba207a0a0c8fb023a26bc0c788490dfa05243e48245043e22d46be864d046e154c1f1823f029a0b9c0e7831f02821ea41528ac10af23cec4d085f70916128208ec19507ce20141528493023a321c87d83a506fa1fe43fd827d030224f2249c7a3054a201418583e31a061fe439684f11a9231b45ec89a9063e10c60e7857c87cf10c41f183e6886304741f3c805031e3abc63689a10fe235120cac805031e056c0ca85bb1342142c297843515ba1c4c7768b11151e317208ec3dd1a0e267c643811d07ce201456e853b092504760c7880511f61f8c4d38ecb1d5e2bac2dd89a31f323a642cd859915fa1e9c08e84308ef30afc19985dd00aa26023b9c1ef21a509fe741827f15f10a7e24b858681531e8405441378bf204da148c29f052100be019802e8edb180c536476b8f462cb2123c3d7048d17ce402891a8997201426545ef808253722c8c5910be516de2c885ee825b164409645238b22148a24cc591093100562db80148b6716cc00a45df8bbe00522f1c5e30029179e2f380148b5716ac00a4125824a0052093c127002904a609480148b5f16bc00a45e18bc200522f2c5e50029187e30f8014892f125c00a461b8c36005224ac4950029148629080148a3f147c00a47618eca07fa054c7a3015104de2de81368ebb003c425402f805e20ca102cacf04091d4e3548c8a81fb03f416b4751864e21f2036c40900d91d168ec8782848f0d0412344d38b8e134a399d2190ea11cc64958d528e531b743d846ef92ae3cb20bcc7cf02f11b9e1b093fc8dc33d641a746df8d4e2aaa36cc00f12cd108e05689328183108caa6400380060302369c6d714711b2600987dc8d8f004c3bc43df87be32920e0c2bb03811ace2a986c88d4b16244ad417d8d8605f212dc6cb04b504be15a812e87d30ae41f446a1866e2d0a265c3b509951a668f78b288d1720144b246858dae5302027c51d009d1a0e59283668cdb17a4837436b86d60d0a335c7170ea50a2e14584608c5f4afc1ad44eb813e13aa315d4ff064518a6a8b830a8c4b3a5c1a14621a8aa0d3a2eed21108d5176699282108b7350ec19145b5a67611822d8cec9069d167673c84608b1f23141b3458b94520c2a128c2510759161e2d880148b0b16d400a45818b7200522bec6ab0d1515b69f68a168aa30cb44bd43f5862e0cdc19f824a806300c41fa42178062085a2a4c03111e914f601888d084f700c413d40fb806203ea293c0311cd902ce01880b289db00c463144eb806237a2270c031163112c60188b56894f00c4998448f80624e5a238c031269d107e018901287e700c478143ad8062265a1b3c03112190d7e018858e86bb00c41af435b806227021acc03114290d560188814869f00c450d4343806227c2191c03113c50c2e01889ac850700c44bf42598062283a108c031140d082e01886e083ff00c451241fb82460f7c9ba41c181ae2f320b1c0131202316c48141498b8226ba06dc45301b6440a0a2c36710b1050622d83f30cd9047e08f859c81d312242cc409f8132)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3e0b0810902ae063c14ac3590bb236dc1a74157859e00c400081090bb205842da829506160c84524803b0d4a16e418a85e702ad0c5615383670dea142c2fe85bd1d3609646f9834314d2296c26887a682af1a940cc8023043a102c2c1852102ae0c54999856f0b65102e235832597920d0a167c031000204242ec8161052a0d643b08df3059e00c408487611be60d0c000830b054e176419087a70ca6292401d81990d4a16e462d85330b76024410392dd02b90b3e1a1850906460b2e3528a48852b008c18582a706ce1bd41a784a70d9637cc1a18295059e44943d390890f8e48646d7851300720b2c454843f0ccd0b3e1a182a706ce0c843d086490ca621248b790890f8a1f1c90c8daf0646094c2dd82cd0b12147c17d87410b66031c08a808e852b0d3c18583670dea42243e39125243236bc01c82cb115235da0b0c0e30212176437a800100620c9c73780ed136223ec0b089af199a37cc4d18e9919ba1fac2eb85d505ee0f341e784050abe1f1c12087a1149d05860188001064e04242ec8a4900761a942dc8161052a08744cf4295806203b44d8800114862f247ea8df30c49058607689b10b8a26a43658160843b049ca1441bd975a06641d186d48313015423540d381a6055e2c18e24822f008c36b8d8e82271c9c1dc827a82130004018810906160c9414180230dae02dc2dc87130dea44941a74109a14a00041938e4b0dea00c435285b90e2644944d740ff9e0e161c24a8b1080df049c2d9404d8c12181c3f2877b1a623fa446a8290809717f42e084fc809312542c3400186b6392c01883210046012400089bd0d96012c205804c80cb0ee40ef400180920d6c10e8e6f1c9600042da803100462674397806f0bb21b5c05b85b91a2a019431280710c4e26cc1d289c280cb392c01880230642160c07f806502ae0d1207fc0d3032e045c0ba861f031102de2c4877f084501be33f835b11fa193c323846d16220e94643805d136a19b47a58b9e80bb1cbc35586890f4e2e7c28685090a1e135c0a0404986b608747378e4b000216d401880230092065c0cc805d1be6160c4de86ab0e5e01942ec846d0c8e01bc07f84350d12113405b847e81ff0874000835b1c9600c402e8df31cde01240cb8199137a16d4397806508da03fc49689b481ff0d6c725803100ba37cc4de821d1cde01240cb8199000216d439780650bb2191c355855311fa267423c86652262174c167882701f3108429940b781fe1412037c21d00020d6c725803100ba37cc7378049032e06644de85b50e5e01942ec86ab0b06154c011845b00de11fc26f84e30aee03e482585b90b8a11e429085bb0b0d01be10e800106b6392c018805d1be639bc0248197033226f42da872f00ca11b4496835b1c9601240cc80010b6a01740188df3137a087473781970e5e0194225845b00ce176472585830062008c27f8e5708fe16e460584bf0b8a14843c5858680cb1aac72585830062008c19086d70da641c403b844d00be0a545af821a80bb0d6c7258f4b009206640cb818b043a39bc00085b50062008c190863f0c8616ec27a8b9f137a1b2c0f3805f08ba485424285891f7101261ad821d1cde00042da804b137a1cbc037821d0002012c024846d037a0d6c725803100460c842c18113016e0d6c4968e4a8093012c0de835b1c9600c401183210dae1b4c02e80490b06389403b92ba809300c436b835b043a392c01186251e960124a3e810918ae1572025c35b1c9600c46f98f4b0c4a0194226804b0ac6188e2c495a680cb0d6c72580311be61b2c10e80230642188c2c48bd300ca30b2311c00106b6392c0188df3043a16d431286cb00460c842dc947d02121d7478f41bd86b6087472580010b6a00c401183210d4a16e40de86230d9637cc312947d0096042478f844d0ebb120405c84352066081a311c00106b6392c01886a5043a39bc2da85d900460c844de846d239a1cbc46685e7089a01bc18ac5830a42044c52580151816137c23f41bd86b6392c018821d1cde00042da802306421b5c02e81bd137a156c355872f050e1dec27a86230c4a160c712848501a60c52311c35b1c9600c435285b9043a39bc4ce80010b6a1cbc68a86271386179c78341bd86b6392c0188023064206f2266c4970dd50876018835b1c960c84797400186b6392c01880230642000415086dd04ce067410e400186b6392c0c786231386170426681991cde00c44ce8cdd0bb21a142c980470b72126c28585c119ba07ac926852f000201543ae85308c470d6c72584cd031639bc01886230bb218bc3e9907713691f4e0c7835b0b7a18fc5e585f708f20eec4de462383321a1436b81de899b063c26680910c4648bc2dc4623a0ee063c1ad84cd1cde00c44e185c10c46164c3e7ccdd0bb1188e0c789c30b82024487685b8899b00c41908e07040e160c05c91710c4911e63238e4b0c4a160c018802311fa26741908e7114d211e4311864509ea133427d87cf01460b3c41180390cca1d9c459843b08ae2e6a3e7c5310a6a142c21a818f08fe3bcc2da46239c960c840c58113012214c4286850b031e16d429584b98282233223cc63f0316044c04885310a162e7c8f940759c9600c40718e6f0b7214243978fdd0e6e06140af862300ea26f21c0c127002906167488c690a121fbc1698327018e213c56594450701) (ReplayFast.packedGroup 6 0x147c2f0812516221fac2fb8048853717843ef851f242a1c64093838109d24d5484541258fd613742fb85e10fbe147c2d98587242a1c6c24b86e3024a052ca17805f0a9e3a9c2328473210e07b434d42959cd62a6c021849884ef0a0c7a8830a833339742b84181892a1bc2084c79d0642549484f83ad06520a0a069c39f03be464c9aa805f0252335a065c1271cd500ce0188033054212441674077832e034a019c001006601dc23080cb031e0d3c2dc85c70616196489f40cb8062164c019807708c2063c000829480ef00cc000834f0062042403b80cb0dae2eac2e885b88197032c01980010fc600c40c084a680ef00cc000834f06b21f3c065800100660424167803100ee06066f9853c80ef1b5c5d58685069e0d643f1802306160c8412c872f19ea11ac3f483c106aa14f42fe858303020664369804700ee060e24a82768303106c1d183ba819700cc1ac8031019637cc0ba405980b2115a0bacb9f04b1032e0198001069e0d643f182cf0062008c0848321019616243df85d9094e1bdc36581e70e821f142dd85c10a3e077c2d9817500bd032e019834300020d3c18585b90a12174432c8530800304240c08b110fbe00cc1678109030617cc2da85e10bfa16ec000892d068614448ba8e61078211ac66180ca830716e424085d9030200cc01882cf00020c2c1538321030600c40c085e7008e0a6c58881091549060e28585b71d3606640ac8259040e37cc0c1448183022c440198031059e0c84342804703323c1c2f381591c0e081c2c18183817245c41a141818306060440285b5006612042fb85fd0a7a12ee2908048890300cc0c181810212201461185268777160c01192488307060440285b5006600c4084800106160a9c2f485e5097612fc2dc850b0306096474d8d9f0421060e01985fd0b720b3c01880230d9637cc2408fa9068506060198031059e008c00083211d9616ec2f484bf0b7206043658df303ce457c1a1805f18a2065c048820703062f6420d83bb074a16d4282cbc908d5060676585e90b72179428580430066000418582590302141417891d30bb11416019846b000254dc2da4181874a37120b0c1df092a00542c3818102c113fe114929b26aa16aca0b44e3892e4d5226fc5cf119614d223cce130fce150c3f443b985360e846bd4399857a55421cbc73711c10bd67098d9311c21f9a10dce131b261f9c39a83b683bf1d5c266407584361baa019c031059e042417a81c500020c9c6f986cb004601d44cf80ed13623a6401985b90d4a16241dc87e680670004193803105ea37cc74c80ed136200cc4d788fb0ba20db203ac03100020c9c07689b105ea0f1c6f9905a8067077c000832701da26c416784791cde01d40198bc9125a1892019c9b10f8200cc4478e131b26439c14c407588f200c4000832701da26c417a85b91be601d44d14033872e00cc1cc4479806200041938109064211e217ac001064e03b44d882f51cde3f544d481df070a3d743f48cb9133d0bd6167803105420bd4351855a85eb000419389a90062000419380ed1362077c19082cf0eca042407182f50bb211e44d78ce71b2602ac23f85930b7111fe15788df05921744892824500361c147d2843f876e49aa17ac03100020c9c07689b103be0c843b288fb02120bd42dc8479135e447c2e891252976339c6c987030592087c18ac38f00350bd6000832701da26c40ef82cf11f6038c39189af223e52ec6738d93059210fc18a872d24ce0bd43f4443f8f8a1b7c2eb824107c10c5647d8703043e04cc1c78e6b133d0bde37587110437125402341df80020c9c47d80ed1362086c0ef82f70bb20c544d48fd50e761ce439189af223e1f1c3e48d930e061f6a18ac31503be086c0188001064e042416780ed1362008c35285891be6268c5e4899f038a0ee639686ed0dd608a426f80470966121a18ac0310dba077c0008327006203b44d886cb1fa90bde0ef803100020c9c07689b105ee1b4435f8fd485ef04246ab803083bf0bdc000832701da26c40ef89af0f9205243f3821b0a3e1a8c0188001064e042416785f71d3215fc6ab85d90c521a9c18a89a883bf0bdc10d86a30e460ee42f581de87731a8c08487230fbe0ee40ef42f78436000419380ed13620424521899f05ee26bc1d287df086334542f042f780020c9c01880ed1362290c4cf821b021207d43e087c90fd231143f385bb029204c42fb8633009a16cc4d581292786382210dc001064e11fc01880ed1362086c7ea8df309c5086e0008327087e26bc07689b108fe39bc521899f074a0bdc08484e31a2a10c410e80310212355c0238001064e00c416783210536086a0efc001064e0b3c01886290d0a077a218c5e51845086e0118df3043626a43f8843085ef11fc2718553000239bc19380ed1362384c35190e71b260b4c56582f713523f543f482f505cd0bde365803080eb3a6478f807505ee1fb2271c47f00020c9c4d180ed13623a6403a87e6890b337c6b382e288ff16e40188001064e04241908479216626ba23cc2a101da26c44088e1f0f0654dc4cf443fa16616e2211c7e718be18ea084c2cf00620c84797810888170f341e783e0862b28d46008572859f000472587bb0615058602f853929f9055e3e2834e821305840848157031e000418582a70bb20b3c83b88050b7225142858e9b04b1)) (q (ReplayFast.packedGroup 6 0x213642688578bfa212a314c0bb085218a2426c8dd1cc21d8c425c52119651d8e2de8d9305ea0bf403f4705805e01bc14d8e13024a439c6c983c705c623fc4b88cb527f6272453985130a2a0c1a14dce7d190e092c4e688ff133e26cc4c4897118d6446c76990e71c260b2414d82e28ca7142c2de911280df44ec03786530bfa0ffa329c02f00de194c017806f1cfa4d0c38289bb136a26744b789870142151c3b0cc930f4620a48624705a27600bc03786030e0a3a6497c89d9131a2abc4ba4705a27617f43db4653940a26fc4ca89e113562abc4be43ff874a0ad43b0881b0bce1794023822917fa55b41ff957885b714246c982da8aa3280c397944288ab3f5449a89a88537104422a41358bc2206a090c60f107100be425829b026a00bc50289bf13c225f449589d1078e0cb43038df3141a191c382402f826a212c090829b0bfa00bc4158f4b00e23d74396865325ed00be4258135053617f40fa8df303fe1824303884d10ae00bc58982d310f21d8c7ae855090af26d44e38f5d13bd2136303860903fe148442e802f16260b4c43c82390ec726ec4de872f03b2499a11ccf5d03b6406a017cbbf139a26cc4b889cf0e5e1564933802f0c821b6c1344135853604841da834b109604d442c82388dcf1d8c4d94239905601c4373872d0ca504d646e884d0b7a3bc4543823882430a6c01981f510960484778882b162601c46c490e70e5e0b4c43c8acb026a3d2c3f281db220d04d6ad189b5133a25bc4db947d169a2d448fa4121853600cc341884b190e215c29088590bee1824303885d1be621944368b13100204d414c8ee5022a21842d981210b7629a2436c683140a26fc4d58a0d0ea21eea09ac0330d06321c43286070c122c4c400805b110a04d469682f9148626f209ac7e5026a0dcc1c3822090cb27344e8899f139e1cbc17c485d93c226d44e38f5d094a277a42cc84b1099215e64385fd109a08e4778484da7fa1f9c396883e90970a6c1b080df10962052094c29f0b6604a402f484b8b7a17f49b084db00fe1f9c17e83969067435c647465386960ed44a985e7056e4edc329482ba7f635e2252ce610bee129240ac81510370e9410e9214902b0e942f385e5102729245e380468f6f148464b429b8536178403791c30f6e20547a5881327f520569fe87e70e5a2052107ce6126fa083c4e448158d9634623dbc51f0aa615ec377926127fa3b043db429b80de0a6c68a84dd0fca4ff44a985e90b29166e3368594853701bc6438815053608e668a84dd0e5e1f942cd89bb136e144411c87cc853701bc14d86ef8d961bba14dc5fd27f901be1d283530bc2147c14d806f242920564df89d110270f1c092480b882219822cdce610b3520264df892b1fd9201ea15825081030d340404803876a3242400c9a9133a1fc47ea857d157e2e7c0b987a88c1726fc4d591d3141914b63e0809b266e0b5c120839a800b1e9c17182c905a610444208005266d02a67e185c90cb20a9c3d38649015206cc37d82d505b24cdc33483870a5a0bec3eb885f1172182c11547ff8a163732064c2a7019245ac709864905a62b2c17d81f9018e459a3fdc0c722f112ce25984988fef0c1c14647ed854e04dc8b547e18bfe28b431f428d90aa0b8c066828c8fbb073c77a47db8e5a499c0e791888f3b3cec17d44598b7a08fc29785f9231a2d443ce84588db31b641e482d88bf720d43d344098bf610223ecc6db09251f5e534850b0a5e10ec44c807e8fab16f426d47d39c7a27d226dc5fd0a164d8431c879d0a5e1664a44906d084a248a04ec4db01391f3e32386a7005a1eec169840301ee06cca4c4049809216cc2f380468f77191c67387a708520b8a3cec5cf273101fe285807e84ff14843ce827f0f15190e210821e80ff14c403f90688693522428491b11e3e3a443d38eab05c620e4158829310560d2407286428f5319049b6479d9d0603540e794830af1129625285668093179402442f996ba191c30486070fd2017417c826b055220e210dcf510023086c31f400f8026003c008920d11f51a0e34188fa8eff2d6448147619752179c2f290971b891d762908d268e8307e453c473598b616ec75087e08b93142c2e4925c8e37437434647199d9a269a388d307139d1c164e8890b137e53ec15691230c821e9a134c2e3059208dc413843d1821022e23e82e30116224c13446e38876229236ac50905b51b4e09380468cb3142c45d40c98c2e0322329ca4900e918a620887a6863f0ae496f831e8c4f1c4c70446258e261f7c1c291ed0892153c04882dc83230aa42d181191102064412944e789ce12622bbc2a71e761e9c28c81410aed188e22f8c4c8be72b2c0fc45eb87da190a09ec7e70e5a04f2215c009085616a22ecc12706f916e624a80150197032c09493c28b6b183489d45abaaca12622aec55d0a9d152e2f4851f0aba152a2cdc97116aa27222c3d4ef125d15de0b28d5c8ae317e42fe89f48adf1474753455d892a128a274c495002912462218916890314744928a6082130bcc01983b502121f7a232c1ef126d0b7633d81ab05b910262ff82e286d31e941b4859a8087010c524816080030eec2f4804307e6485483b83fd0812103c1d2846108e211ac6cb800106b6188c2b343bb876a095219dcf35202e0cec65642cf962217a41f387a90682496418c412589ba) (ReplayFast.packedGroup 6 0x2d40dd84770a5a46bc5014551805e17c415983b51c02292490a819f037e1bc425a941e8a9f0674741423d847a081694b93fe816b1ac40178009066e17c499a83b5016a06ec23b852d177e2c4c6c490e705c60814a47854b876a02c42f092148a5b0cdc2968cb318361484929945e8a5b4cd4336931888ef0cdc159823d252e042c23b9280847b067c2c341c183824a420ddc02f006e0022024c78b009102d601780090be206ac99a82b3076a067c02181bb139e1b7c39786f51a2a1f7c2f085e7016906ee0178009056617c40cf804312e24cd404883370f5608f44e3922f0a421192021c3d721f500de0dd85f0801300bc0218341001200dc4e6824b04be280c3978b9f1a2a17dc97c84038a423e6a004c043005e0024201824b09861ac407182f3177e2c4c6c490e70e9e14b42a5860325ee203474c82a900b9152e5cf87ef13d914b64d090e7162636241698acb2092277c41a87e7119a511c76a44c38682097a201c009005e010c5a288ff138e100c4e78865173d100e4e390e701c60bcc33f805727f627243f5948909861fba02bc0d50c461d5c94b8d6e801300bc0218b4501c60bcc49690e7024a0f0402b824b162636241ca85890d4a00242f083f98a960d4e5889214801334542fe872f13da45c43e680090525015e021892d024a00bc5a290e705e61f0447f899f27f627245cf9489139e20e402b915d23621f2c99e849d0f421e943cf8a4e80af0b2c68a8b730e5a11349b14043805e015c0218979134e27741a9833312a22c4c6c482a921ce0b8c8778c8f10de0e1c0db404380ae1ac40178043100e092c0078b45100e4cf49c0898912e2267c64780a10ec1010e01780570d620c4412d8bbf03ea0bcc87380430bba2c4c6c482d310f201bc1fc8333055225ec323805c87f326a40ec8b5c80df25cc19989a0808700bc02b86b121ce0c4412d8bbf03ea0bcc037860908062c4c1698879008614b415487bb07f225ea296cfd51352076496c43f985523b9405090ef070e0fe2021c04313bd100e43289c680df439c12d87e70fd62e7c7ea904900de0dbc4bd82a9014210a44194311874a0ae440a865301bd015e02b802f0622092c1a9cb4513990c4602b802f05f2280c7c391ae85f3096c01742399d322e7a02bc037005e0bcc09290e70472092c4c48971047a1c44a298057173d08f68738125005e0bcc11e93fb1392522441c860f0597147c64f423d8a3a1eac6638597062246da11cc125078251ec01742059626439c6c482c90d6234542fe872f12f61c144f6406fa1ce0bcc1fb89cf16ba2e7c13580578c1220e2021cb130d62191c55f8b5d005a0f2c4a14037968a00be017800700de00dc5028033101226fc4e882ad005e0814496852113c2398430484a510d900de0178007006e26ec03789cd078e092c55f8a031be64be47304037805e001c03780330d62003c01b8043136626744da8ee5162636248738403070e06cc60c4043806e00bc071806f00661ac400787c10086092c99e93811312267c66292eb266e3aac9968846808701bc0198c87006e07d4358800f21ce384c89182c905c60b4c44688790472267c11e89c6806f00cc037802f01c6439c021824b1366262401b899e808724b409280570a3e178416583c71e96010a165c92d024a015c28f85e127f6010e9fe804316221a9490a40578066439c358800f190e17f4a448b9f00ae26cc4db8d890a222dcc16985f30f4d015e2fe82f5078e015c4e4406f805e001c0378a05137e00bc01989ab054e081409a881506d2278410b8995082606c463e8a0c840b081449682358faa2782102c9ab137e27bc68a85110c16364c30a867f0ea22562037c02f000e08144dd806f13220cac10b890706c200bc07194ed134e0d4c09a83690826277450185510e5e31bc0ea87a10c96205c1e683cf272a4cb43fb82c9111a14b2102c02f05961ac41b0802f046a003c102899d0a9e04d41b48413136a26f439782f9173d153e92a85fd09ba522441c816f22e226dc49689b50b7a203a11ac3a5046a41f40cf812f0f2255b2102c02f00de0d840718353026a0da4209820488ab11544c242058d62003c8738e131b26081416482e31002223411e44139492308c0ef85e509fe011a1b4c3a5043908f61538429265a1e9c2968410840b262c4d080379c261ac43e082a719d206c42a382c9198a050c446839b047a00dc10242cb800e00ca037c81506c2495403791cd0bfa1374a44883902de37cc8b889b680df20541b0802f02ba01bc06f429b8a421e2c094415d8bfa1d8a037c3a5026a17f4165813c80af1fec2088f08800b33a41538e130d62184432c85c90a160012017c06f005e015c4df89d10496398442b880880af01bc017829b00ae26ec4e683c71cc2137442592f880af00bc10b806f053618a447e89b312de2c4c6c490e705920b4c565815d136a0da47a58057136e51f4a108b9f23ea209c3a04369a1ce362458982d312de23f442b87eb1096142c2de922f06d214bc04a886a82bb18a4017806f1366439c6c48b1305c60b244b788fd042e0a6c1da900d196a3d2c4db87050bc2147c3ef92150dea02c4729854f082610d40ae8661101604543d087a3204202f404747059b5a45c441380bd00062d444054629805e39f4037829b0e0a4d0c426882b00e2159c1568bc91b1204041cb86291155))) (q (q (ReplayFast.packedGroup 6 0x24443e0802f01c6023c4f3803b1336092c0d885470f5e0b54053d3370146211a01dc009141600bc04789e70076038c50c86b113622714153803312220d5c40a89d71dca008c05389f51f32291c0dc8eab14261b2c0f380f9021e1bd437d882703be214c054805f1ac602440cb82c9040e02e483a410f88de24843ba40f9850e3742053c02313ae3b941ab82a71432282c48885210b0637cc50980b3233a156437c8827046e02a40488e07021e029c0c580b90b7630ac31f85430c8902a6591865f01f1029e011835701c6043c1a280b91e6e30ac2d983c50bee1012047c03b001204d428f85e100cb4e2435283e706a500ee0718009143226c44e282a7006624443e0803b1336092c0d8854705aa050c03289e70cb24cdc4234065801226c44e282a70076266c2a3803303620b540a180e31222149449689f50ae2144481087a7014e192419e403b8012286435889b1138a0a9c01989110076279c285922f0b7a026c3f0823f00ca02a44fa406581c624442a98df3051a1e1c509403b86ae0024770892d13ea15c48b880b90d4a162401181110316103cace402f8012282c4d889c5130600bc01d899b27122abc09a89e6807700bc00489831432282c35889b1138a0a9c0198911102a275c613803b13ce33ac0508c8f070e0f2402180b30cc237cc21d843d13ea3e6452387928087028441490cc807700244d88a19141600cc4c1802f102a275c61381f5138a0a9c48885e1007627d4a7880c3078a0f0c182804300ca284c0598795104d019633f87d080871454049907306c6023a01dc6ef0cda02cc5888c36805f00244c189b1006627145aa8f5113ea279c28e802f192e4e22017c00913ea0a9c50c8a0b12221bbc3368a1301662c4432386f50fbe16ec3f0823f0aed0026004803b044a00bc003803b8012019401d8713054a072c9dd403b807601940178009008605041258311173e1c443898234862317dc20193fa846b0d040ef929705764ffa0a0c0090076019401786850f1a0c4201dc03300ca00bc0718009054a00ec4e88809137e154c080403b801201941528c870e2600cc11a802f0076092c9c08989133e23fc4d986b705ba3c1c2dd878d14d20fe4388872f03aa205c49a868f0c96439c0a043f98d7a541a16ec38516220b542228f1a854b1c4c40d878d0bca0a9201dc6850dae00ea11ac065001203fe2f08f071622112424a936a80cb03fc032823481ff0b7400480ff0bfa0be45cf8b450e210be638986bd1b4a390c7de8757088a067c24c86f085bb002438981cb8dae355a032c0090e26345439686ed033e0be2017c009005e0b741da85f10396019410dc78d1e0d01960328009005e0b7499a8091245e086a16ec065005e002416e83f900864eea1fcc2dd038e002216ec06512fa26ac0048f510437086c4f04065805e00240328225838617c2021c89d0572010c0938727184608943c6406580ca00bc004864f0e260fe45a281c7100e092c9c0899f12e2262405086b707fa1c4439784df05ba3c1c2dd853514d2304c21386c685bb0e14588844505b90ff638986bd1c863ef421a81ab248e22ba0e3c6d71f7a071c01d4213962210340c084950346317410943f98012019401782f307f2092c2fe87e729121fac5cf872d101e16f47f743f980121c4c36b8fbd0ce6111462e819f0b550c4619f8ecb1e0e0ff46cb42f9888e3bb2017c2f9005e26fc4be8ef113c200240dd89ab076a3c1c2dd84db109506ee0508ceb22520e140dd42f9805e002410dc037077a4eec09a86270e5a3452017c02f076a0024783821b048f1e340e582b71559086e004802f0e2617f43f38b9f0e5a382496486bd0b4900be032802f0496002438980ff048e1e342f282a5105600bc032824b00121c4c07f8e7d048e1e342f282a5131225c44cf89b30b76086c9c087110e5e07542be87a118250a9627f84970bdd091e783881b070a155210dc24b03ee0a9409285552702267c4b88385191e02840ddcf07035616ec40e8eec824b206c2f3841281ff0024032802f049617f43f3872d1b4a47340ae904880cb0024389812500ca111c71786ed0e5a397c68a851f0bc203fa092c0090e264044223866d1232178471785aa80cb21a4004402f801200bc15b880280771e340328f06806f1c4ca31402f801200dc2c9802f007606ac0e38124805f26744d08fd5148600ba092c033024a321c15391cd1029049600482d505b20e140a18f070b761e3468a85fd239a086c824403b80121b5c7de40378e261afc6ab402f82ba20544cf4009806e1544004802f006e0d042768a0512160bcc3e089ab0076085c4ca93bb04961f2c0d883a522ae091c49589ef031652243f5849d171220e43cf8efd236102d636581e4807700240178037068213b4502874f13de113c2618a0d0c8e1e9c98585110d4a17845a283f8806f0024017803b0be200dc19b84ed266a0ed45028477141a14b432389ef0f4e14442a5930a806f00bc01b803b801200bc01d8b45277500ee004802f067e13b44be89ab140a02d44f782f9141a191c3d3930b0a22141c0ff8009141a2814323944d06664674017812503761784588803b088646aa0ddc5150a222d142f089d10fbe309c1b786f50e8902d6004897d13560ccc502890b005e3a4c5068f8713c20c444e88c272a8e36243e74009805e00242f883b50aa2) (ReplayFast.packedGroup 6 0x6004803b000211840ad811304f62c4425a83468077002401d800101521182000c04900120d6400082590e5e042629e87e680db00241da827a807700241ad8211000209643238049068600ec230818f07521444672846a80771f8c004800104b201241a183590a7a4cac40a85268003096c365800906b600ec23081411d5e042401180010d4a01b4409410980920d0c14180c302aa178409a81090ace11aa0aac04922f20d0a0a0c03b001211841ad80490a7a0d0c1918509024a20542824125801216f4730846b057a0e9488940498092044615086dd10222e9c1b840f38142304c2e785d30a6644a40d9856b001a02ec079408f8f061c945d2878d17e50126047859b0012023c1da827b08c20d646f9825901c23474290881502220acc99a817f07be525c024411188c211ac12c872f14860d6a047c3ab006f023c004803708c2043e1ac8471054a17f417c817482170704311408f811e00dc00480dd968a11c2047c009006e0eb4108846106b20d6c040800908c200dc238852906460e9409285fd0a1616f404780938eae51b2047cfc9034603a4379408184b21cbc3a9403780120c2c01b8081011e1d3c004832305063d440e3408f80120c2c0408461006e0c8c749825904222d1423582a906b2154c1b38e9b0a1e143467384b88103002401b832308c20c2c1ac835b1be6096439780811a2a0a94030408180120d642308259054e084406e881500c33d742354037801211841ac80370dde096439784310cda2c44004821106b2400c3ef84350dea3042017c411046e024c0d982d88013010c0478009100a21fc265818f005e16dc0aa808100c20d7c0128ab70e262524105844b1eb5023e0048043099621fc0c7834b011e16dc004804310fe0ed40ac9314811f2adc43f868b02f1010e00482f1008501861d580088087010c0308009011e340c40283e30ff213c439680ed031e1f8c6a4907716da3e64955810b13ba3c544bc410b82160d7c012820b180a11349f2410b93be3c544bd406180120184047c10f0012201483b91e50752023c643810b1409043e4a480088087002402180a9900a0cfc1f18d030ff213c46a4853b1d962f640bd86990632106c0d386f1096a2c42021c00901da02a450289bf054e010c085ca0d0c8e002440287e320ee4794059cf990f4d02a60178043011f07fc0048bbf006603b4402818f0fc647947cc83a9190e17ec04789eb026e1e9a047c5bd0cb203f405489b7011e26f2054c5bd047e29a47a8932d0fc202a45e589ed0f0e0a32054c3b710a615641c389ce8087002401dc8050d96233a017d077001300ec01783b50012091c78340098012010c01d802f076a279c917809106a1010e01d83bd005d00ee01783b5001200ec99a85f1012202a44f3922f008603e405986f50fbe06fc3c640f9866e0acc11e847680870ed40bf878d008502a62f89335076a235c0588a49242a3594032c249049e5594085403b8012286450586b1005e0ed44e2803b13360cac03289e7015203e450980b30c8e075437a89350fbe1da42dd85e503fa0adc0d5865f0a8103e6004802f000e260c33f80a900ca279c50589c50076266c1958a191222049442589d713ea3e6452382ad215a030c53b8eab0db618048b3907505a610dc56581af03f251ba054c00900ca279c50589c50076266c1958a190d6200bc488850b0b7a48bc32c852f047e001c21d89830db602540548a13016615642b286fb0bfe207a054c9c513062d544fa89e70a161b6c04885bd047e266c505867f0152275c15690cf0fc2124c4908d328153372c8a1839d26a901960048a0b14321ac401783b500ca178428f87df0dea152c13a8cda80cb002401783b500ca09544c14065801227140178b55026232ca01dc009005e0ed401d804306960ed4a48878c8087254c3ef86f5016500ee017834b0012271450c8a0b076a244401d89e70a1616f4917852f012210ec5f48007150e08fc15a89832a5e275c04a8b55060e27d4867867d0166289c745403b80122714017803b13062d542cd89f480770eec017c0090076010c01781c7001226c4017803b0dae00dc4f3850b0b7a304c4c180230e9e1f4a01dc02f00121c4c0329389054a308c2dd803b13ce142c29784351dda4dac0cf84b52aca16dc9aa91c480770024032899b005e4e2401d89c5122224b431389f50e5a02b440b8a1280cb00ec0178713001226c44e282a7006600dc4f380650d0a0b7410d40658a1616f429784351b3d00ee0178713006600244e289b1130606ec4f380ff006e2d549c481310c4a35942f482290b5617ba017c009005e00ec021cb45271100ee0048a191416010c4f3802f00760d044d8891100ca008c3a7825f13ea3e6450980b30dea023c2dd83410f06084c3ef408f8d6239c43238eab16e229a4297843b0f0901961a080e3122217242de874f04be27d42b88a131ce23362021c03b005e002402185e10a3e2d140324043801200ec49689f5005e45c405c804324e64e22021c6a50b120b3c90a8a370b76062c5e5403b801226c44c1803b13ce0ccc0178a19141624445a293891bfe0cfc021825f016500ee004802f141628645a293891bfe0b2c4d8898306661ac448881f51f0e098c4fa918d22e2113405c803b1426191c8ce845302e100ee9b1869103d100be0048a19141626c44e282a70066)) (q (ReplayFast.packedGroup 6 0x2cdc0d04003813e033c001825908c2020401982f306460c2c01d80fd011f1d3c04740fd80660c2c1418f510a42044c079c00100aa0d3a01dc001069e14f41a185091fb63e243f594890075033e04080370065020600180810645023e8ab805108d5020600080cf04b20d3c185821101fa0eb436e82a101020d6c047855b0505023e10880a101e600041a785d10f920e44926808f04210206000834f04220c2c067825901fa0eb42e88081023a0a0c3a783430a12449432e852e823b00041a785d101c61f241c2838b08d60f5c3c092a0810300041a7821104b203f41d685d101021d3c14187c918260e2c28381139a4e11aa07ec6470ba21a540d886a91eca1e94155924d0d9214ba067c0cf061503e629e90ad0685033e108803706b6434400082a7069e174407c834280874224015800f008500ae3d1802a80db000450f8d93121e4bec36a89f280070004001806d134227943e580df016701544e3406d800601b44d387cb066640fc4bc406d813e000c01980cf0f96096c199806d01fa284c4c180990c8e1d3c05940fd800600cc06787cb04b60ccc07e874f12f623dc3538647008503f600180cf00661f2c12d80990ba2058c07e86a7249a4d84411870319ce20da07ec5d113da03e628490d8813317441618c9280db00041798a1f1422260435386470e9e4bec9c389f319be1fac76a8d4b007746c441c4003800627743b2809f13ce00044f289a11b5e48644809089046e222412988791062087c02a89c701be262ca0686b51f7e4064147801f03fa3b4c33a8665110618d415381dd19ce20dc3048692800700043b280cf0006241c50493031f12273492687c90f8a0e141c88099004e12a4505937b095a49ac79093610a5627ac29a80cb21a202849508a03076e02ac4dd4003819e000c3b2809f000201b4844924d00762c7401580430d4e1fd4509912524324d8429590cd07da028442986448077000492690890f461e94155803b0d921a9c3fa852e80db00044878a1f14221a9c3238d4b00da1eec3d3919d0c1245749b08421093a174c10f406d8002287c67386a70f4a0aa415380f913aa270c2a9915700da2602001c09f019e03f40018055211200ac868811280571e840154113800245ac9bc81871391044637a810f8e863822001c0fd163a19fc8688001143e4bec9c389f3007e09f4a4487a705b6337c8d8842f00061fba015c64900561b6207ec0cf0f4a0aa415382ab01fa03fc844924d0d924bba07fc00113aa466c4e140fd819e1d94868800101f216c435a859d0eda263207cc0010efe0a9c3d287a30076287c97d89f30fd6337c1a440cf800226bc8928001135e174404f89b10a561f244d3870326c223ec3b2876d1346434438c89a91a9620dc164831481530aa4153846b22ae0d6a051c2c10cc9026e1eb846a811f143c3648534810300041a1850904b2191c1a7803b8f4e4224926803a80ff144c28a888280e71a9ca5d802d21121e9c8d882a7055611f441b856107f60a4c0d88331230d01b600083330d4e191c050890f0f4e506429982ab087603dc18388db10ee22b46778b9904da07648628c73048a1c1a021d089249a512410f84210f4e00ee15586c928ea199200cc7510032261a01bc6c303de2092004c68310890006000803700761c8c0048461008614f42fe854b0bc215ba021c001006e00ec391800908c222dc23580a31cc20d6a01dc72300d900de01b80a306b600041da80cf04f6118401d846b2a6e212c29e80a3000200dc06783b504f6149c01dc0010076206c1ff82730f1900ee00082b5006e033c1da827b011e118201bc001044e0022000c03b0086000440283f28003010c01d800108c200dc38980ff0bfa01fc238403780761184021830b01460d6c0008211019e0d6401b8471068604d42888c850a7a0d0c1b3807280ff0e9409e407385ea1fec208404380860bc4021803b00021184067810e808700ec191830b01460d6c1088043031e142c4a491d304b1010e01d8211064600041d680a306b61184067803706b20d0c29e847100860da4209808080871424092403b808603e40218723008600ec021809f01521ffc0218811014600cc2b88073141627d448889c51362279c15385bd0e1a316c07e8c5101362d44874902106c20832039c0a9008601cc03f40a98152434402140a9814600cc02183af0002484c3b287c1177e02a450589c51362266c4f38a13054e172432c8ca9233a1dc2054c0012426028c0198bbf00860ebc3b287c10bfa1f5412589a113ba26d441a940d0cc6199415395190f3d028e05482270152028c07cc8110e39028e054807301521c8c051811d01f200040888cd10226282c4cd859d13ae37fc4f385bd0a16433c52d85c914d23d7c36441138eca01443ea89c6814702a44088723013e1c34088807301371ffc000807f141627d448889b10c32279c4cd859d13ae37fc2fc81b10b7a1cd462880a301363d94867882309a101fe000824b139201fc4e34111807602a207cc0cf01530024054806d0616340c40283e30ff213c40c787e316da41dc8f292ab1f320c8c78a82828153002423080a9000217c41da835901f209643978c450686347406ec521193d02a6004800101b9023e329832280030444000407f8c1a16f48ba9361291201fc40782fd090901263018e91089a11ea01dc811011d) (q (ReplayFast.packedGroup 6 0x7e002801f140a092c4e6811121a20004504890713d64be43e3839107261f14a4485d500fe46c430a93b2803f0004002867f0006149400f8217142e242ca2889950362422490c8daf1f7e087c1298867114601a416486070fce1cb470486f51aed007e868824b000a19fc0018525003e03ac3e387c5028e422408e86b511f226340899219043e35f409286670f4219248fa41258caa0b143c487a6823b1f1c3e281472112003c08e898d0362448449c8d76823b1f1c3e281472112044c3348661058a1e84324921916c631148d8879304de15d2089c1470956094c30188a316a20c02075d0890cfe1bd438087431c12272499e93fb13122ecc6858c4529121ad413c887b1116239c80c80690e7a03241f08b8901d62c8a00fc001049619fc4f992fb0fce522400f86e10f4246c430a8958803f00043968e0b13a900660008019003e28143628a0b14120a8407e401f8032007c2758a18803f007c002908908d2015400c8113121627448cd85c10bfa48644df9489046e33a429582e282270a8436280fd9a2a13743f288490b821bd421140cf93de144430691c10c2a46c4a448958803f000450b801f003100ae21587cc803f000412d89c3000607144c08b550e9a27ca00cc0191416281433f90d1000227ac3068511141217049b086388033000400280030a4a006450f8911133616740d884692112448412988a31aee000450f899b14324484844891108d208dc41782791116087c0d89019003e434476989f50cea021a00cc0191092000400c8005142e16c44cc93a50dc219a43d087a30a8e424407e80011332033c01540fd800212ac24f85990c1a43444f940cf800216c44cc8233070e30540e689d5039e0682015c0010286243c13c889112a20e6a00cc0050cfe033c015800f01fa1c0c3808469003208dc089898719d20b8c2e0852a82271c0c234870104f2222c129887b046e06c40648cc519d21f0c17185a30c2218e207ec001001e19fc9d289c3054e33a4125879f0bfa12b42578fc50c71033e00085b1042e1ad4328870111f24344043898c80570bcc002867f001e00ac23487030e02015413c889b11ce17f426e806916dd03260d88fbf051e3ab2053c23b09b900ae00086f5049627541bc8d14800b000433f80030a4a26bc47d89a7136200144ce80a703ea033c66e86f70f8e051c70986b10baa364c064802b048222846bb40cf814e00144d8899d135607144b6867f1b2643444d18e991cfe3114a4484d912b1032611b871f10ee0ab480d90dd03b5029e002899d134e000c29280a7000226bc66e89850dee1f1c0a388fb1362384c35a85d521ce364c12582d30e3e228c1208d76814f000400180a70a3e26ac4d389850d6a00144ce89b111f626bc33f80c90f8a1f1c2dd8385028e092c4cf85d51b261c7c1208fbf0d1a1d0c1e08e091b92049c8708380819326ac4ce867f0dea1d0c704899f190e0f1c891871a814f00044d780a702921f12053c001134e26c447d89af0e02025c3e4824b0c9a028e2fe8d0a812f00040a440059362269c00280a3000226bc47d919b133e2c4c04b90e70e661faa051c001135e269c00286f70f8e0e14a6a8cd0800b096c00089ab135e334415c83d702221f1c424838501960df2001c001000a08441a7800306b21bdc892832280871b2c4aa402b85c60e5c1329054800b000400180050056279416f818f0b820822015c001000600140ff802b120e282498189a7140a280c0f5924d14d21f24200843904a61e740c78001140a28243e28907046e05344568a0b29b24d8455f90e7276600be13582e68057000c00280c9005600bc0198043031e142c2e381ff177e422429f404380020ccc3e584bd29c21db43a78ffc805f03240ff80428057000400180c9000a07fc50b8a110c8e39c401580330f960ccc4c0874f04324e1c5b887a705561b24051402b8002285c487802f031e029a002c0010cfe00144d089e500560cc4193805524f100ae000800513ca27744d0800313c21bdc315890119ba17542e085d7031e01544f390890f8e04ac8738237070a037ca6a89b50032364c1714005800600144d3800114124c0c5028f890256493462184010056282c33c8c790eaa046a015c00114121f241c290e726c24ecc70994d51375001600180c90102001400180c9019e063c01540cf8b8e3374485803b8d2e48ba015c0050006032402182171be600aa002c003019202040008003142e243c064802f031e0012017c50b0b7a48bc2e48659047e29a4297853f0e4210eca37908f05f60e1c42f88b90455001600080030192285c48784bd21ce033c00289c3054e364c70982e308523aac99687a7005e00ea002c001019e000c06480050a4212f47498d272691001600084bd1a2a00143968622819f000c01580c9800226bc89389aa814f00040ff8bbf2532285c50f8a1125b21fa447787e70c8e39c46a5817309ae09a43d48ee510710206190803304be1f2a01dc001121e285c50f89c3054e37cc3d38999274a014484787af014e151a002c0011676172432c850b0c42285c50f89c3000a49543a88ce9054e39843eb82c90f4e1dac420402b800619fc01d80810086422431786b1005638ec4f7408180021dfc50b8a1f13e6270c66f80c88077000c01d804300aa085c358919b13a100ee0008a1f04b64d241eb81ef1bce) (ReplayFast.packedGroup 6 0x94c35386470eca01fc3d38ad901b603da044c6a7243236bc02a89d70c8e51e45df81130112028c4cd813d024a271209ecd9503ae1522051c6470362467a044c6470d4e51e46d7921904f2239c129821f00aa191c35387a70a3a213c4eb87650a4a028c4cd8125138a04f41e093551856131c044873f112e0bea09ec5a3023f032c08e839882270a9c4e283d70d4e2efc3238253046e03dca3d899b0362467c353811305c611448268b9a8227057c9e18dee81471e942a380a3053903c63538005177e191ca3c911f005a36bc23a860922ba03c207ec5c102d503c63b285ea814706c48038ed3084e0b92034c06b00521a9c0028bbf0eca26c406680691f4a175c4cf87c9070a028c072c0cb285103363538647005a447ca3c8e991a1611d4064c03922ba230c90e408d81960df480293550f16125c2c0406993621a9c323947908ea36244cf8001223e1a9c23a871f1b261f244ce85bb02920a6c0658ba2805301ac0028a130006149400289a9011a03c4014921300aa273c3d28069024a43744de4069800614940028765135202342a99089121248646d780f100521a8c90982a101fa015435a823711c621dc0ed8069139e242411b889510aa1e943b2868d10320f041e880cb060a02240668b89057a03941be8385259500a64849219211236bc11b88e3111221dc02a89cf0aa61d94014899301921d4408940c9a112242490c8daf046e238c0349089121248646d7828500aa08dc471821f10b6032443b88890052076c44a88550f4a1e84346881907a20c1404480cd0a3618d42958b890cc203943e182d6819317f468a85190b82522439e84d52b2e047a014c7a10362032480c90c5198a3efc03480290f8614aa078c003000a26a4046851d12121d9402a92191b5e42244e7823711c603c40658069227617dc3038581103212543a894311379044e09289bc81e317f42e080690c71023648492f713da342c90c908900e7522410f878923624f72035c001000a000c4d78a11143e044c035852900e5020e3c5858080e7000450886a7027a1e948ce8d4b0c8e00b44ea8d890532016c430888500e6270c9d3856709ba05a2039c00114221a9c323802d1a96362402d8885053204f43d2919d0aa607d429282f300e60fec110844d085a32b428d898101060234044907301e20dcc1c2818b0782503a039c51700e504f60008a110c8e3b543d389d5054e270c092c33f299901ae0008a1f0d4e352c323802d121e27cc5b1806b0a0e14442898515024a275406581351386359c0b28e371ab904d6179880f0b7613a4a18412580021a9c323802d121e0c1c1b7406b8c8e1e9c155806a8227000450f800514221a9c6a58647005a26bc48780030a4a4e94370824b263a088c256879f0f4a0a9c15589c300d614740898121819650c408ec5df0b71044e000890f095a1e7c15587a50bfa13742d48425001501ae0008a1f121e27cc03591b108f9043e30586f7176d0306060838f0a890306a3886a70c8e00b488f883707d6462a039c0010c8e243c16980f70b461e9a028c07f00e5003e0909174801b1e9415891b108fa0abc1718b73117a469c1834005800200340028755031e28242e080ed0f8a015437a8cd5139a31e48c984890bee4a2c2cc851113d50036002818f001a36dc0028003001e4aa40008755031e27cc8c6844d1841003e000800d0d62003c00280ed031e000c29289990eaa01443708d6d0f4203043f989c30b2e1f747e440c1800219fc4f985f9231a11bca8c80c080a300043aa93a5031e1bd454486ed091201440d18fc880a3000435889f30a2217e48c685990b42170c7f888270cea4e7c172400d801a0014076818f00aa027c4e888490dea00ae3aa8e08801b0004002809f142d0016006800500021d9425e4005800a000c087802b00aa044a015c003000a0034087802b0d621bdc66e95310dee1f1c1c98c430d6207d436586ef243209e411b821f11160a443be87750c661cb41cb87eb05ea2bb40b789b70f12157a015c005000601440158113939a44ec2fb8cc725f100ae002800d021e12c4621805100561bdc90c91d90f8e0e4c12988a32432000c28f85251aee325c635410f8006043c00086ef13e64bec5b187e70e5a43cc89d93a6821f00049a4802b000603ae28f8c9680570034002802b08d2310c6db8019120e08dc2e085fd1a2a21241cb876728d500ae0068d1524aa1cb439b80eb000219fc879883f138627cc5e4802a81d700042fe913b269100ae26e85fd0a2200ac8c6401f9392466c4db40198dfa485a006c00d143213ac000800d1222282c50c8a1f000a000c292899b0b3a4e240d890891b5e448412988a3022235da006c0050006007c0068a050e9a0004502825b13762824483867f13d64be48e78c4502261f1c6c98d0b07221f145b1875112b2175420584d92129003600f8019000a000c075800d0dde242c49589ef188a01546859089243227443f59489043e466c4df8d9308160b2426c8e7e801b000c3a690892432015408987c70726096c341821f070a07d40e2800d023a364c3a883e10592181c5ba87e70782136484a89c9021e372415e85d8823b3d2c4b787eb291241042ba411384b61b1408889c927f6321c4d98c4516c6071410740eb8002006400f8003142e1d34000825b13864bec73089d5021e1c3c6e4924b0439))))) (q (q (q (ReplayFast.packedGroup 6 0xa418580830066023c230409ba8f603cc04d4097841a15ec689878b05760f7a014c123012e048c04181dd00521d94199813d11ee07ec01d806e824700a40ee80830066201c09282a10da2083409180d70e164f0c11386ed0a0214e2091c52102461e2c2bc42278e164f0c3cc420d88b64a5ca3d41fb8106083440341dd810600cc8ab81dd0e9e33420eec08300661d3c3e540298052077404bc8fb1362050404b87ac83bb020c00181dd100e00cc09281d88053000c0fd88fb1362269c0a087f10e3226a4a3c82250052267a112cfa51b1211d20fdc00303ba020c01481d883bb020c01983210675048e019812303f61f2c4cf4083813e020a0acc6cf0af6013c22386b302b2121c28181dc844705d44e38f4f12e108863ff8103134625d44ec85c7182502ce05989a0842726cc02a899c841f305c1414209888a492ca1882090407049ca0141938faa047a074c5c10bfa1f9ca4493610a562562041c0830002039629b8f6c814302b400040838002083c109824b01421184191846b0e1605242e880e5010608ea072c50b0bfa1f9c39680e88107148406580e50746492c17b84950e92020a0b5c2f3044a142c0b540a18426083c000864f0142279c0878911036226c49c4924d04561f12050c20f0426092c0c980a102d2050408980db0eca088c3ea8155054e08849c540a1841e084c12581930002193c3b285d1224a2ccc3e483850142080c1b685fd01c9080e2e887c9070a0914599864f1b5e089a050c5d10f924494122852b26c22ccc12589892156267c3578daf004e12b4935852f0a6a1e8405082d1233e0eda0c9c7651342047c48089df138e262c3578daf19ce091c4da8f0f015633a40d6879b0592087c35d88630baa080c3e2926b01ce064a123c2f3014e089211dc7b104430f0411042358ba2108a115c7c9048a0e14113c765004e12b4297850b01c902ce059811e844b0f5c110422387ae1d943ea8221819633f210dc9a102821db44d14219938e03143b689c88427000438586d11aad021e0438848814f17f42e080a6841b1474223857b0419083e7998000841b1b447228bad0ce5082e15c914c84130f5c660400182ae063c00582110292000404f8156840f0844000c3590dee170400041eb9cc21fac1fb835a82af002c0ab830b01e611ac29e913b08c1079e0f5846b022304440f340e981d21baa0f5c4611cc2092c12d835a83cf1f1442485bb0029048628f812082af002c10881570616000c0f3852908d507a61eb82b922ae4a841bd8db304e210720f3c14927a20d620abc00b000608440ab8461061605240f381e9109200a20f4c4e10291079e0a4805508d600a42fe81490b820d9c38087030eca36bc01a8ce729120fb4a3582e282af434412c40018002055a0eec0010b21076e000827c83b300043bc41d7800215b20e6c00129bd01e60008078839700043c741c78002504a0e2c0010431070600084bc837f000494c41bb800253820dcc00109dd06ce00093868363000499441af80023ff20d3c001041104ae000812a833f000460f4197800218820c8c00108d9062e00082de830f00047a6417f80024bea0bdc00126e505e600084a682eb0004984417180024e9a0b4c0012639058e00085b0807f000401f415f8002243a0adc00106a9055600089c2829300041a74141800226ba09ec0011301047e00089e4823b000450b411380022842087c001143d040e00089f281ef00042fa40f18002282206dc0011331031600089d4806b1c0c32d400b8002002c5048035031e269c02a89cd0b821f24051c3dd110d02268b88bcb1d722ee201ac00b134e001401a8a03140a07fc50593bf00022afc50487e702e6310c4838ce7188a36bc08293b300ff094c135806b95960b9a01ac09f006901a627287a6802b147c065811f09c6005201ac0010016282450589a7006a4be402a913b1399014606c8304806b00040058a0914161d944d389071b5e00d4424941b004e12a479040358002002c50489a700aa273400180298a3a04740659022801700040028029031e002c50885c119ba027c506400b800201440348a170d4e00145df8647005203b40c780030a4a00d410c9171231a144456385f90172114c3d380c505520a9c37c89d51386002caac93a4806b00040c786a7142e39c45df864700d600d429489d505521e9c79d819080d700043538a171ce22efc323818f00fe0aa43d38519011213ec37c8db900d502261548f3b0c8e1e9c738819080ff000429489d480d743143a290850ef901a6353800500a22efc01480ed031e1a9c234864728f2170490c88491b6e4f5c3e48253010e0e144f780690b46043a034c2b90fb6040a028c09f005300040028029097a07fc6668bbf00a22844506921900aa42246d786f719ba36dc87394df0f8e16ec1c2806905364bdc039821880d3019c12e822f10320fa467489bc80a3000401484bd000a07fc6a58647005a333402893d50fce1fa44778609055e22cc034836110720a9c17540698002001401481ff097a191c0168d4b199a01449ea87e70c12285c2be87e9263a537c0fa83c71285014600084bd03fe352c323802d177e447c02a90891b5e4204a6f847519d211b40348051043101a60ff8609177e455c34994d080530014001806b00521a9c3238bbf28f201a40788daf243202244fa827911ce) (ReplayFast.packedGroup 6 0x28c2df84f7058d028e1e1815f0e1208dc20292310cf901ae0a087cb01b600a4089811d054e075418280b90d5a07040df87e70d1e17dc0bf844d07a90166011834100b2063c1f18f531e7a040a02cc0090052008c0e081bf02d21f9c8ab817e8047038c004802300d603b40c785c100b201fe02a87c90146273a02cc0090046038c03580ed00fe063c2e087c50f92006437f839300b21a0c01c8237116605340f0823f0d5a26dc4c681d505cd00c634189b31312205c01840598012008c071806b01da063c2e0807f0f920e2c1c983850f8a1bfc00c87e30aa60744018c0310d5a321c4d988ff13123cec13c803903aa4e2c44d88b3060a05bc0b383d300b21a3a03fc0e300d6063c2e080310016193c0148a0d121626fc4ca86af054e06b40ea938b0f8a302418280b902de01fc495863b0952009a03fc90b031e17040718553108a2784098857f165615cc22685f725161a3c31f863b04ba133c1db406b80520704014807f1faa162c4d4899d1356261462287e7157e07543048607079a01ac169407f80620794113872f188a01fa113c9bd13260a9c7098c09035a364c873821b9fa6206203fc6ad0e5e2afc3f386090c0e36bc62181050d0601fc1f041e5806200a4506890b137e265435782a703aa4e2c0d68c09079e0f349ca83b705c60f6c11b4023804607940fdc3e3057235640f3c53b1bdd079601180ed07c6063c1a0811700aa3cf44e4411787c63d4a047c05513a1008e00480290496070401187cb135226ac4cf91570471008e01481c10046455c0478e9913522e7c4d5408fa2ae00240718daf011e05ec621811703a7277c3b689ec82f700a40bd892b09f9023e8ab8daf01c6012c00580090166310c08b89ed011e311208bd0e70d5a1cbc5cf8c45020a1824481898d07c200e40e988b305cd02ce014800b12561f9c047c72d01f9008e01481c100124eec855872f157e31141e08f53274100260718029011e00cc005864f0046063c076800902be044c08e8155054e3cec059859301be16f4534823f0fc21fb43fb40b380520474089818f054e3cec0af80e30166154c08b811f0b7a29a411f87e10fed045e2c9800a8013045c1b0802301da063c047803300161704004868308d22124a0d87c9047e1bf401c8285117a21840de812083c317e42649170837b142c91784390a5e05b431a848a8013008c0c78117011e00cc00580e3001204862c980de822f008c076818f011e038c05980f38aa6321c076818f006600a42e0868310920154234941b27ae26cc4e787e1047e1bf479d8039046e22f4171828d091641d428c80850b3d02de2c989e08047023c019800b03ea038c01481c101e6045c0af81bf0282044c08e81550d562afc15383cf079a1f9c36b80230c0e02dc171804d01be18cc534805d0c960c1a08bc0e3011e03cc1b08029038200cc00581f5024223ec7ea858b135226ac62287e7157e268c082804d09ea18cc08b87c50f92164c21a864d028614d44d0416b846e1ddc23c877a8243038c04780f3005207043418daf02d606f406f876d224a174409089b70dfa4d846218e1307c106f604780290382038c079816b00661efc005416b806636bc341800b01c61b5c01185830b2601dc06f85d10f924d841c8812108020f84429825d0c8a017c27a8d98824300cc2e887c9072214ac9b091251b5e1a0c005864f005228344df80ab087e009a079c02903820484079817102262afc08e4121805226a44ce89ab1eba267a079cc8700520704019821300aa1a0c4e789d10d561cbc55f8c09020a310c205408f86ae023c1f18d96816702cc08980c502060aa428887a70c8e03c409b87bf023d02ce01480f30dae008c3df80b300aa38f44e440f380aa02669b489cc811f00a40e08121011e26a44d58239005226ac47d91571076267a047c121011e455c0b580f3005207043df80df01321744014876d13de240c4f687c900ba0b34702408f82d600a404781c082d700a40e0812100aa07348ab81af0c0644ea090c0290382075c3a7817e81e7055c01481c101e6033207ec3d70572362c11480fd0e2a177c22484951c9e131207ec6d3286103ce014808f22ae421c1b082f30dae079406f924d0efe1db42e880f313de203c3968c43080209ac11b88ad13da14ac35582e681e7382c89240cd80520704089811d01372afc1e0947a811f1b5c0f2874f03b1020ea15876f061500a604f808301ca00a2041c08f08c2020c014803304b60944185832f02920bcc001841f03cd023e01480830066096c3e580ed010600a4019825b0f960c8412584f9133d00a604f802880df0f5c4384029810600cc0378149061600a4141832f011e0eb2014c02900de0964230830b0292020c01983210136092c23583d7037a345c19185d102d5023e0928188805300a403782590686000c2308149010600cc047824b08d60bcc090851101f901be014806f13521d944d880cd134e020c01983210d9e086c2c9844719a23dcc31e40cd828223ec066406f8052020c19980f303c225d44c1860301060ccc09e87cb0da20a843858d17046a01ba0f0c08300661f2c0f0826683bb1dfc01d41d980aa0862079c0830f960ccc01480330006023c4ba89830c0644ec0ec408f8dba0792014c029011e03ca091c1490b82123a079c08300660c2c141832f075a049407985dc811f)) (q (ReplayFast.packedGroup 6 0x160c601875f25165642021c01f01da063c014800900861f2c00280ad0076008e02a8023006311a42e0941b10921f2411f86fd00622ccc48040318072087c45e885b037a02244ec402383ba278200fc0290382008c00f803300623a64026880700120aec5b5923c809b038c011803113463a6400f803300520704004804b0eda268462287eb2912147c39683c104b60aec1258cd11b1604d41ba94d48063007c0408008803f008c01481c10012001400f89a30eda02b44d0401f80460024026801f268600140568029038200c4778401f809a002401481c10046001402a801f004a0bcc05380ad0d7a07641af82091ed10136011802900120704071804d17ba0014056817b006300c4028c9b70eda26d2026c029001207040118005068202b435e81d905721dca00fc2f31ad6375c00f40238046092c02680330f962fbc403404d8046092c01481c1001201344cf8005015a1af441e845f13421cb434e85d10fd21f241e083851b6900c67098ce9006101360268009000a008c125802902b6070405686bd107a117c396869d0fd21f9c14083c10bee00ec1ae81a3034a00f46d98dd91f9a14841c18222809b00a40e08009000a20f40da872d1a2a148201dc6bd119100c66218daf005f439c1718fd3046d008e6f98008804305c455f401d972a240a00ccc430802493411b400b8c2e0f2c3f540098052002400c815f0282044c09e811d0666002c327801d02aa0a9c01080db03aa4fcc3cd80bf0176008c087818f1ea2047c0988c97018a3c9c153815f066607543cd80bf0176008c087818f1e764e2c01d84f7060e19f2011cb9f19ce4e1433840218032050400e8155001204f4199800b03ea00bc0148113023a050419986ab038206fc0dc8b9f079e0f34673804d0c060b4c31b88311596008403482e6803b00640a08009027a0ccc005802902260474355815f0046036c018818f1ea2047c028810322e24634563860f003a02f42298447035219ec0d5828903f901460c78f511f0e047a01dc333184e1aac0af8415091a1c242034031804600a400c8113023a00240a0813d0666002c0e0815b037e05a45cf8d150bee05fc29081e92496007424a818106ea1602011c0190012050409e83330016008c017c18f1ea2047c00e94628047033400cc03b0012008c7258029003223ec07689a9133a25b44d589b1130a2e7c22a81d50c12181c3d087a300a1006601d8009004600bc0c785c100fe0024011803b005e063c2e087e300b200643e287c90dfe0e141c9838b0d0608dc0a681d1006100be02c8e4b005207041258227005e1ab43978b9f157e1a0c15386090c0e0f3460482e31886041411b40599c9600a4506890b137e2654047897d054e4e2c0d683c100b207040c785c1110e1f2202cc1d5060a02ec05f938b0d5e4e541e6867105921aec9c28edb07c900ee02c80ed031e07d400480231c96002c32785c1007601ac34180551b5e310c424823f0dfa09e401c828504a621cc45e8861011227b44db82a71e76168c0db848b02da0b62035c059031e03b400480231c96002c035897b03961bd47a8946313bd01ae0118683007601640c785c101da0024725800b00321f143e486ff07260e2c11f821f10b622d40de8121007600240118e4b00b2063c2e087c501da1f241c986ff00321a0c11b8253047e0e2c64380f313663cec3f082e305f602ec83a403b80b2063c07680090046392c0058029121600ec05b405983ea00240118e4b0052070402c8fd50b1626a44ce896d135631143f38abf079e0f3430382c905a620b4565804d00420b9c31b806985fe03d202cc029038207d4011806906c21a0c6d7806b1886439c02c89bd1c26364c10d40598d561cbc55f8059020a0f340b5406b805200240118e4b1b5e1a0c0058a0d137e02ac67382a71b260b8c03e82370baa1f142548f2100d501f61c887c7048623c2035c49b0baa492c3e286f5077208740234069805207040fa8683042601544e789d10d561cbc0558daf188604140b540238012008c07683e300d2201c0c780290b8201ac02a941b1b5e21243e49343070a01f437e821f10b602244e482210572026e09887aa80fb063c2e0808f13de208408a8bb880d7063c2e087c9070a379c0c785c10f920e2c7c3822280d30fbc011c0290382056c01188fb1faa26a44d58d15173e20ec2fb8e99133e04940f4838524961f242dd84ba804700a40e08023049601ac03e8009100e00a417980a7001600bc388806913d900be3978c45005d01f62a9802300d60024125802902b60704179802f0e2207a41c287c90ba2082c4ef402f900e1ab43978abf0fce18243038c431b5e04149a1802e80d70024403824b0052070417993bb014e01ac4f780b30eda2782035c02903821d749dd4069988a1db439680fd2091016687386ab0e5e2e7c0828c450c1200be11b8839115a00ba011c0290382008c04d8055024a273a011c02900aa04944e840098012008c0af81410226036c3e5805902aa0a9c0ea938b060a05bc035818f00fa040c2888ac700d101f6011814100b20554153802900121f2c089806b031e3cec06d811d03aa0c149c5816f0d5a057c0718553014607441c282d700fa05147fc40a38aa6063c0b7814102aa0a9c005864f005204740af80e3018a3c9c05185c3071208fc16b807d0fed028e1e1815f06ee) (q (ReplayFast.packedGroup 6 0x1f6001800100fa484c5df806b0106280c50589cd13ba4c0c892836d10761bd42fe8a0500fe4f0c3a387b48107000c03e9213177e01ac0418a1313ce275c4cd81b10d2a191ca248fa5050a190c42887a70a6214bc15887d90149020e03e9213177e01ac0379471000a061c4ef8765224a17447d2852b24321f5437a83eb189601fe00082b30dd61bb424b81a3252e0fd203ec00105660f7c03e81ff05420834070934303fe1a8c035808313ba00a489285210f161bd42bc80d700fd020e35389cf13be51c489285d11f4a486410f865d084214ba03ec00105660f7c0358bbf00fa284c4f381c1141606c43b282a10c8e1f14a3c86f5041a0204285922f108a1f6429740818a421e2c2bc80d70dba01fe9e18a9300bd01f65df806b00de01f40c58187224a3e946c48ce72a8e20ec1718035806a281203ec00100d601bc5df807d140627749819547224a3e946c48ce70f920b8c1c2838d046e12b4231853480fb00043b2806b00de2efc19c947100fa277c89285d124323e9437a87d50a560fac3f4872d1b2e133494b407d80020acc1ef803301821cb4290878b041a15e406b805f0a0201de24b84f280df000c0e689cf138e05d44e687652976449467387c900364d84164405b82be044c062810f01e205540b886a70c8e0ab405584dd16ea362480d856700b60a6408088a7110a218431a813920621992035c51d007101a6000859500b3177c8374055a1ba206201cccb3000100ce00082b325b21fa40e7803187820fd2014c0031416008e2e087ac803f00042a78dd48033177c3c584ba800b51c41124003857e0006002830b00520d64001864f0002063c00f8019015a00e2000c0010066007c00283210616008c0184003800a00a41ac81490422000c026cdb7031d006600087f30065000e00280010066007c23080190a7a000c04183ad233607ac2354003800a000c0008033003e0c8405a803189f211c200cc005003e0004019803101060062018c001006600143a7915708e1007e002802906b20c2c00f818f009a193c02a8039009a001400f8149031e015400080330642016404180310759016630e83e325561d6c956928280ab00140a4801f031e170400080330642054c693848e809b00140a4801f031e00a410340499b6e084200fc00504b200a41ac84610e5e0424002802906b21184397800100660c8400f84710fd20f046cb401f800200cc0029157010604941d6401187c648f2000c01100021d540c7800502920124191801f023631e2024c0a10001010e1d08dc28003000432780050022063c01483590616010c02480398a7a0d0c191850b02920d9c8b7932d10921bf437f803911522d4422040498022007c0c7800500860c8c28581490b820c2c026804918260a0a024c00500220f7418580a922ae07cc024404d8022063c0028043064609dc00f801107ba01dc0f3404380020014008818f003e14a41a1844707ba010c1418b5506b628841188de70a760e8c18f90a50f79010e002801100860f7418581fb06b607cc15380499bce37ac0d04043831e0524018d21b28c5007e008818f000a048a00cce930759004600f81570052056c002846106b20c2c1b3814900620c8c008847100860d0c29e8c4500920d6c00c82f480930f5c15c800502921744014830b0e5a362c138820f05720d046ac806f0e2a5502021c005002211c40a480310646007c0ab90b3070a024c41e4011800a052401883230ba2007c014846106b20c2c021853d00460d6c07c924d0021010e6f9801e8063007c0568156804705248cd8188803f0014014846106b2096439781090052001400f847108c20d6412c872f02b6052401180310646174402182f306ba1f243f483850782106c20c8db30b19010e0a485d102b60d6c63a81e88063008c0148005003e11c4230835904b21cbc0ad815704160d743f483c1000a0524014804f088e3b0480185bb0f920e141bf82710831008e0148005003e11c41ac825908c21cbc0ab815b06160d9c0a4915706b61fa41e0802300620c8a011c51d000a00a40a4804f088e413c2dd87c9070a041c3e286f51c1219ec12790f4803f00141858149003e0c8c2e88cf508d6008c092835a804700140a4830b0ba200a43e48391249a11841ac825906ce100411b802280630064011cd931c26339c171401f8b26055a004c9ef12fa04344df40058012007c0a080230066055400282a70c9e01240c78043020614443d381370061010e024818f0012008c0198005003e05040268043027901360248023001200cc0268004809300240118033000a007c0aa8029023a05040e0804902fe364c8738e1305a62b2c081867f015a047c0ed81f91c75012600f802300120124014813d038200cc002814102aa0a9c05686bd107a117c6f9811f0e5a1a7406d81691ca20af43f481a3074d012600480230066007c0aa80290382001408e80ad036a37cc08f852104960572021cf51006302b408f4023803e05040048081001200a400f811d0cfe0014327803b015a1af4081811f036601240878459031d007e004801f01da010c0118033000a063c01480ad00aa4b0401887308047007c1f180ed0012008c1ca87ca8047016400f80ed031e00a40048005015a008a02cc01f0fe60022021c01f01da063c0148009008600cc00280ad0046013635e883d08be) (ReplayFast.packedGroup 6 0x8fc77f8095020602140aa82ad1e761e743f0802707860b4a042c001066e054c64f407b831e02640aa8b5500d6040a02ec085013a014c006818f016a21249a180010c9e063c2e08aef070a091403d80a11f4a017405284c1047e1bf46be88b5046e094c45180bf0d56053405e91030a2217e42458598817f26f44ef82ad0a1614bc31a8440817b08fc0a682e71e1e142c2978cef28821102052c9e10a16029202ec001031e0cdc5d0872b0172017205ac085000200340c788490dea351a04dc92b13de26fc550897c813300040c782b3174202e48b8809a810b014c006818f010a02640ff8bbf030e21242e08fa515de069c122850b227e14bc256821f04a622d4269879d0ffa0d942128b8e810b0034029809d00c6063c04c81ff177e17047d2884915de091403581c50a2245c42fc8bb9010a456431d836509521e74129406380022e8405c8003031e21248b8806303890276000809d001a001c000818f01532e8408b80b900f1028647f89d1138e100403e405d80022bbc8b8838500ba276204ec0910019023e8e4808f17410246000818f000e0acc6ac811710921bd430e853b255634d4374408fa0ce0002039c0e10001014e04f800c804f0ab47458303017e0592010c003139a51e438f400d804e043c006808f037e3452006c027021e044c006808f037e047401087e7157e0f040b8802d82b602a40bf4021804e023c08e810f02260034010800102b606fc0878093123e1f9c02c817e804f014c0e0800100a6275c509800d0c9e1d945b0899b005a01cc01389c480e7014c016800d0eca275c3278072805b0004029800d16c2266c01689d7142602444e282ad013a27d42888911102e1e9c340918c813b00045b08033004a0562048c075001900b602981c10002014c4eb8a13001a193c3b28b61133602d44e2802d004f279c15686af122206c49c587c90f8a0f0c1e2838f071a009c25484ad0c7614bc04e8842805b00045b08a13133627140ea82ad12224e2c1e183c5244200b44fa80c70d8238e2039c00113ce24440d887c90f8a0e141c7838d0cee0244479853480a7023c0398053210e0f1c06480a1017903267a593fc817b0004039808f02b6003419b8093123e429424a86eb23ee49fc9d58e5f097e4c5c2c240b791fa008a05ac089001902ce00083370d9e0acc31840a980020acc19b8093123e0114a2f8f2b163e035c6ad95490392552a039c0a100e50296479852e8143012c804802280e700042908073001a023c06e93fd0bee028405283b30002070c1a882b726fe525c2d940a580024294051844523ed028e0008521008e03dc3358f6f0b66119c239938e8143001c000409380020cdc1598041076636fca559572811f0034045c0010d9e1c2c612408980020cdc36791fc80e701cc006803301074d0c011c003004501d600082b3066e3a0448f8bad12c101ce016800c80a700340298219139e4fec5cf8f3313a101be2e3914120d6142c122807d095a14ba02ecac50ced014e0298003138e23fc4e78175224a1f241b69361048a17f403789d108021c7c0a1853119261e8402e406f8006000429089cf19ce1d9400d82c9015631dc4d94053801a000c47f8023005900ce000834d126100b600084470d66013c02c943d1239003601980530226031408780f10206191c0068155055a155c3d3400d80a603c408986470066040c08780c502be00b408f81b30f4e1a9c323944d056246c4a0c95470dc60032016c05301e2044c35386470066043c01680658002040c062810f0016044caa382b3066e3a04078864702be05fc0eb87e71b921cb4032851116e61e9c229808a80cb000419b82b3011234f49884053800200cc0298065141627344f589bb221a001c4bc406580a6019450989d7138a191c15687a70a0e00e2032c0650066074c037806580a601540018d1509ba1f942d2858f00c9015628f803880a700cc0298a0b13d601543b689dc80ab00cc02980551416000c4f5860d120e01962e0836c80ab000419b82b31d02014c0018907006627ac4e68a0b14064be4622872d0e721cec9df8dc91a160db400585d5276608cc03a4053806601540298a1313da51c448492f71f4a486403940538006015401986470d4e2efca3c808313ea01947cc89e70f4e51247cb82b1043e1b2456c83b1116a1d6402991a880cb00cc04189f50d4e2efc323800105660cdc74081c11b924864043808924b64c4402388d700c90226000851f0bbe12542518c5d05d9020e3538bbf00aa1a9c002405b87824a5c3f585f7053d01561798033039a273c4e489d70eca191c353911f28f252eca2689c911fe4fec5b18d0b019220e2019c0550066154c02d407d8006450449f913e80ab000c019806b00aa280c50589cd120e26ec4ee93032a8e364c41d8ce7055a406c2b387c908fe190406c4055806601ac02a8a1313ce24444eb89c50c8e1a9c7d29219055a51e410f84210f4d0156019806b00fa273c4de89df28e217447d28d93243214ac156805480fb01ac037c6470d4e163ca3c822500dd014e28585c7227e0254029403380d601f40628113021e03c408f954719ce36241698acb05c617140af80330e5a06fc04080db00fe1bd46e484290d3e04cc75582368103000419b811301e21a9c32382b30aa60f7c150820d01021bd433191310dba06ac6778d250429)))) (q (q (ReplayFast.packedGroup 6 0x8c0eb40058002016c006800500fd0146302807500a20cac7184005800a0034190806480ef1ca4000407581b60cac0aa407182aa0cb409e40658002078c912405b806e0012018c0db066a04f200fc0750595001600080050226003400f813d066a036c5b080f10c8e1a9c1968155021e03140af87651a96339c6c482af1166016c08f85c5010200c202dc001000a044c087800d003e04f41968155066a036c5b08ce7056601941068076803f001406280010eca001c0598001022603c432380e12426001c179810f02be007c08f85c504fe339c018c10302fe0d245b1401f8002001c159810f003e37540bf819d00621faa014c99b066a260a00bc9b5065a25ca002c001001a001403f8001000a2d84003800d00b625c419689b2800b005c0028029011201c203ac04b00460cd447c4071a4262efc2b885c11092008c31d8a1313ea282c2548647010d001600b800d005200144cd8335130602cc4eb8a1313363e9450582cb0c8e1a547cc89e725e201c43d34005811200a400b800d24262efc04e82cb043201d419a8993000a264204ec00d0642027424b92971ef64aaa04ec001056635649e184828053005c039800d0642298200bc001001a00a400b807f800e39f200bc0010052005c0068b61000e016ea978fa51b1201d419689bd11fa016c4dd40759b123e944bd88f712f2016e67383be807b148430d84970b020a7c0a78e688053000400b8765001a0c8402d807f005201d40598fa2805300049098bbf0052038c00f8af9108a0f0426e89e68053484c5df8029007a008c19a899a80ff005c006832100f6148430d8747092e01fc14f8581029e372203dd2971ef6026a02dc00105660f7c04d82a10dba016c90d807a813700047c586a080f714043a3879880ef00042bd90270a06110c077405b8002083415983df0a421e2c2bc80d700be14043a38076807b23dc4bd80c11305005e00689d70dce000415982f3014e07da006c00d002e009c01e4017802e003401e805b00f6040c0008155031e001c5aa813c80f7005c03d800d007a016c000818f002e0034003813d0136142c035811e8137117c0628155055a03c40c7815f0f4e19243aa8fc92a72073c0d1848924423a2c37680b901760f0c0e384b715821044023811f081208cc250407b813e00f202dc7f3007f040c000818f0f662e8201ec017001a043c062803d00020554003813d221a040c22f895c807b003402d8017021e0314006803d007e05540b88a43203645d439681cf1f92040a01fc03d002e043c0068001066e042c081829722e900f600b810f018a003401e81551486406c39681cf1f922f24081403d802e026c0068001021e0b2c04181c7007a00fc05c8b1f078205fc3f5403d80020cdc12d845f0a4201ec7d6809d2526056c189819b03e200f204dc00d01ca026a04ec45f0a42187c511409b802e026c08f8765021e031400687d5023e03c4087803702aa01b429084a48137005c08780c5001a026c2fe80371cc2055204dc10f0596055473085f7198e05fa04cc5690001017602e8b3b014900260048a18810b012c0e0407b80020cdc1598bcc80bb240404c405b80021af40f781c314e23854607405390960002010c0cf1431005e00680170042009e35e8a3e80430004006805d002e0084003818f004e117c0c7875522b621240d18d82804f026c42486f712f227ac5aa89ba8043000c0c781951091005e00b921b004d005e0008055004e1bd402e800d002e1af438b8715056e507c3e2802103ee07040ba9257013a01ea010c0530001005e000805500ba005c0038085001a01746f98020802f000402e8027038e003437a83370f8a16ec3e3838501421194000825b066e14840e0815b00b6005c0bb8b1e8143000419b82b3047a0ba204cc9e70132271a038c2b10d91009e013805d00e2000400680a10d7a3092050c02700aa017405a80a10043085c006805d26860704095802108be2574a0a89b5137e4d8429580d081430174006802700aa02d46f98085a68604ac050807a804307044049343017e1f143e38147010a25c49fd89b31392273490c8a730f420082042d343010a3c44589800b005d02fe60e86f7239d02f628f85df02c102d600680272686020c02e80a580460702041c00103be4a5c0f7945e80e3020c0e0402780020034003834d056635641028071004d026633789e0804f019c00680e300ba042c9489235003a077c01380990f8a171c4f3866f138d026660e86f70cde282a038c001069a0acc102845d1ab237540ce929280bb027c000800d0d8601c401b80072686026402e807b01ca0282028c05113890286042809d141627144f381b11f321e5a04ed10d00a10266868800c812b44944b940718002003436180ad006e001c868934300ba01ec0428071018644345058fa52442073c3a1828b0d36486422685610f121e84a3c821e80e3000400680ad006e434400393430d860174042807b0eca19fc4e289bb1e9651c403892191f4a522434982371712136443b88890ac60a3c39480e7130e1ad4792408593ea27ac4db94c528e2362490c8fa5078e437411b8b7505c501ee4c1896f179225d202ec9d712e24fec4d989c90fce29cc73f872d089a2acc71b4053866e1dca013c01d108a2782006c053001a027402e80c5027a044c08e815f031e01ec08f85bd245e) (ReplayFast.packedGroup 6 0x6fc0dc868902e6135c5ae8d4b0f5220e2006c7650012043c009811f01e21f540064013800a00240098007027a02c40aa8b55026200e2009c009002600540c7810f0a3e001401d803f02b60094052914d0082040c5da824c802b044c0c780050076001c0ad81b90782025467e8db3083a106c01682708027001c004813d000a00fc04f810f00aa004c010914d02aa043408140138012026c06d8113000a02c40aa81d5000e015404f810f01e204f40af8361015635749ca80a7021a0b4c56585fd09ba115c2d1842a8013001400480170026063c0158755038e37bc6b483f10259004e04f8009802a002400c801304ae277200cc035000a006400b8009002a00ec05286f50f8a16ec026800f13ce056c020404d807608c4a148de70b5e24bc9aa404b800a00ec0038051297d00d63db80048033005c004800501be004c007c00529a60292004c015002e19fc0038005007e0d848a680190136003c0108e7d00121f144cd8911130627d450c85cd0b9614443e3846f0c1e01d41208417247d0086002803f229a001c11881ef08ca161c0d0803507d1002600a8007001236dc0548978801f005400b867f000e00141b0947f00421bdc4bc89eb24aa04348e08737001d01060028007007e01f40528129038e17dc6ed95771cee1fac7208cb0804b020405240158096001c0208025002e005400280b506be032c67e817d26a9012e86880168083005400280df0026006a00ac0050076005c01f87431c121bd46e487c5009a16ec0208015033a45dc14a4043805e001200bc005002e00be01d81d0802f02cc5df801700b6070200bc0b30032005c025401981d6001200bc0b3013600640c58bbf000a01f414d85bb0f92001c3e2947f048a001401d81bb02b607a491680030322005c66e8e1310ea00bc50193850bb50066002803f00fa02bc00c829b0dea178c023804304520c3a05ac0131202008c4f340b3800a02cc9e1813f0b82006a059c231010d02c601d94d48027171c00987c48037006c00240af800a01f4657829a80fb0f6411780948027142c2e3800506c21f242978245002612b403e40a993d604344dd409b81360012053c613079e1faa000d1f700010296069800081432474000400380060db204ec0030f71026e4898000813322c40004097923e000204ac6e50001024633b8000811f0d44000408da3fe0002044c18d0001021e0978000810b2c0c00040839baa0002040d525000101fea53800080f3431c000407580061c7a039d1f9000101c62d6800080cf4f3400040659f460002031d1fd0001017657f800080a30cdc000404d81620002022c2b3000101061778000807f0ad4000403b873e000201ac2e1000100c60e18000805b0d2c0004029869a000200fc00103e6529a00ec98b0d6a277200dc001019608c4a14908d0e1e060200bc0030ba214ac0028361141a006c05582c8801b0004002839f0016032c03692a102a9001e0008005073e5354003400b800214841cf82b501190016000800d0642001400580171cfa1cac000800d0016005c0028e7d174202e40c79171045a0cd44c640178002002c002818f001a005c0548074802f02440024011811e0002005c001000a063c006800b003a01cc03880170a16171c00881c90a5e10d452e87c4803b164c008c00b001a0044039952b26a600340058071009a0012008c09f0009002e000800d06420acc03980110c5a001400e800b007d0076000800505660f8c535928b2506026a008c001063a00040028ba10172063c0358079001700140398001056600445798062800b00040068321003e00a47d18001000e00a400f800d003a0314002800105660c8410284c70cfe047c08780e30076040c0bf948900160612002c005003a00a400f8113021e075c0dc83c10059007600e80290062038c0028029010a1c54041403180020acc48f8041283d00760008029003e001400683210382056c049891f008a126c0188051003a00d410c90a50cde060a01ac035000a019c26382a3000a056c0e0801f001a0c8400e9087078210641c287c70f921bfc0ba8fa507d501464f0876d13dd00c600082b31e52035462983c1166a17b2014c005006a007c00681c1005200c473e806500ba020c37a8095224a0cd44c540298002007c002812b038200d4006832101c600a402882f30566012c33f8205098e01fc08f811d02fe040c6c48b130fdd01fe000800d0052007c002812b006a014415983210096081402e84970eae33543e383850141012e0e081af0316180c3b681d6805300040038e8301aa1b34629401f806a00340258e7d0052007c01840658062534419a8150809700140068321000202bc003858904aa0adc6ea925b033a124422183170bbe15340e083c122ea04c201ac0350132000403f8065000a0704006800700e24d4c02580170ba21db4517404b80020034032800700e200d400281c100960004a9280bd0b29012e025832d016d01fe6f9803480cb096c01ac005001a01cc01a806500021b5c4a7406583220cb40dd403580020c740018001056600140e0800d064207fc5df805b006a06bc30181d706da1db42dd818b0902409c221855c806b000400281c103fe2efc02d81cd1b120acc17981f507be026c26380970316061caa382e3006a03c408e894316b900d66c48fa5224a034401a405b8bfa)) (q (ReplayFast.packedGroup 5 0x1f43c5829b003e028c0a7800f09c6160200cc00506b6290c2354015800a000c0bc846104b200a400a801f01190056002800b00c20d6a008c00b000a0964230872f0212000c002851f02f2111c02c857b009e50fc050400d8016001412c84610e5e0374006400b800600141ac4003800a001c0048019013e11841ad80110646000c2e3850b0bfa0272001c00500220c8c00c835b00060a0c00a80f880070014004800700161b0c00883230ba2063c23080030b06148422f8198803300dc0054015a1a2002a008c09f000e0044088800a8023001400c83ad08d611840088283002a0d6c194953700a644341a140158022002c02884651df6002a008c09f000a00441ad806708d60054230401980ee002a008c0050052002c02280831ab206740088057254e0c6c2308343089a02e487f400b813e002a009ca730505003e9258dcf024e525c0388046801b118400281088017022c0058005000e0024011846080170014230800d000a032c0058cfd176a0d0a006c00504b21184235800d06b6003c0028323078e362467387e90e760b240028007042248640028007001208447cb9471043d003e002800d01f60d6c235846104b2003c1d680130506005603c832480270f1c4a0400f800a00341ad846b08c201a4192400d800e0024002846105960c8c2e8800300a201ec3a3803c800714f40014009800a0d9a003c149000b00240038005023a065c35b801301b500160068005004a006c0038005001a1d2c08787650012058c00c8192800f00740078007000a00ec01080070136003c00e80151cfa00b40028361268601bc007801d002a001401f81f7005500b6059801d01360c24004402b8166026c004836b000e003c00e86a31de24f24acd401d805a003e04d8009042e027c04d8009006a00742ce84b10056003a01ac09b00121674258802b00a900b6056800c8057003433f80e8801f003c006401980ee0032009c05d000900360068013003200aa006c02b00121a8c343800c8057002404d921280430214a4b808e802b001c0288064801300240108014804b169c35c870b0e86068c05286eb0d3637742734021800a01fc11881ed010e017c01d82612852052c047401f892a1c549014015802a002400cc00500ba007a00ac0150095005e925803f1b9e080c1bd40158012001c002820b002a1c54925806500fe0c346f3401581ba04ec00084b32405004e002803b000e195c048400d800a0174025801e8013010c0048013023e0034002807d002a00ec08780f1007e0d840ad8653009a02940cf829b008201b407f4015801a002407881130c8e043c009811f02be00141b0811d03ae) (q (ReplayFast.packedGroup 3 0x14c19240038006056c0018001000e024c2198096800f00240058007000a0c8c893821080130154002800b0092001a000c005001a0964000800f002200140c7835b00260d0c0048b55050500260c78099000a001c23580fb10920014004800b000e419419185c70dfe1bf408c8bb8802700141a18511006614f40094011801e00340358007000a063c1918849000e063c2e086f5031e142c0188f92800300340c7804500a2003c64f815300c6148c03984470001003e0058005000e0034024818e801b002c002825908c21cbc68a800500160964230872f0212002c002800302f21484008800d04b2118439780150032) (ReplayFast.packedGroup 2 0x200bc0014001800a1184002800100120d0c2da80028003000400280090006001c05287150a7a2dac00b4009800600ec01f80070f56453404480990401000e0008007004e0014001835b08c211aca9b800500060d6c230846b000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471332 : (runProg 6 (evenMask 217) (s2471332,get4 s2471332 0) p2471332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h58 h59 h61 h64 h81 h96 h100 h112 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u36 := (R u100 Z1799 100)
  have u53 := (R u117 Z2700 117)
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
  have u113 := (R u121 (R u117 (R u81 Z2532 81) 117) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471332 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3291,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z975 u148 148),Z4139,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u96 Z1622 96),(R u48 Z2387 48)⟩,⟨⟨(R u1 Z376 1),Z3521,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1155 71),(R u100 Z1848 100),Z2606⟩,⟨⟨Z558,Z3917,Z558,Z558⟩,(R (R Z1344 u59 59) u155 155),(R u100 Z2043 100),Z2770⟩,⟨⟨(R u71 Z727 71),Z4030,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1479 u125 125),(R u100 Z2257 100),Z2888⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3322,(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R (R Z1027 u5 5) u17 17) u53 53),(R u96 Z1639 96),Z2422⟩,⟨⟨Z437,Z3633,Z437,Z437⟩,(R u96 Z1207 96),(R u6 Z1914 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3957,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1375,(R u121 Z2102 121),Z2792⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z4052,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,(R u96 Z1509 96),(R (R Z2302 u61 61) u173 173),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3384,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1074 6),(R Z1716 u36 36),(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z481,Z3690,Z481,Z481⟩,Z1271,(R u70 Z1950 70),Z2678⟩,⟨⟨(R u6 Z648 6),Z3986,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1407 96),Z2156,(R Z2832 u53 53)⟩,⟨⟨(R u81 Z878 81),Z4074,(R u81 Z878 81),(R u81 Z878 81)⟩,Z1534,(R u48 Z2332 48),Z3158⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3446,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1118 7),Z1789,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3818,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1306,(R u71 Z1991 71),Z2695⟩,⟨⟨(R u7 Z688 7),Z4010,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2850⟩,⟨⟨(R u81 Z926 81),Z4119,(R u81 Z926 81),(R u81 Z926 81)⟩,(R u96 Z1566 96),Z2361,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u96 Z3297 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z986,Z4151,Z986,Z986⟩,(R u96 Z1626 96),(R u48 Z2392 48)⟩,⟨⟨(R u1 Z383 1),Z3546,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1170,Z1852,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z574,Z3927,Z574,Z574⟩,(R (R Z1348 u59 59) u155 155),(R u57 Z2067 57),(R Z2778 u53 53)⟩,⟨⟨Z735,Z4034,Z735,Z735⟩,Z1487,(R u100 Z2264 100),Z2894⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3327,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u117 Z1039 117),(R u1 Z1650 1),(R Z2429 u112 112)⟩,⟨⟨Z446,Z3641,Z446,Z446⟩,(R u57 Z1223 57),(R u6 Z1921 6),Z2651⟩,⟨⟨Z622,Z3967,Z622,Z622⟩,Z1383,Z2124,Z2797⟩,⟨⟨(R (R u81 Z840 81) u113 113),Z4057,(R (R u81 Z840 81) u113 113),(R (R u81 Z840 81) u113 113)⟩,Z1513,Z2309,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3390,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1089 70),Z1736,(R u57 Z2496 57)⟩,⟨⟨Z493,Z3749,Z493,Z493⟩,Z1277,(R u7 Z1962 7),Z2682⟩,⟨⟨(R u70 Z661 70),Z3994,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1411,Z2165,(R u117 Z2836 117)⟩,⟨⟨Z886,Z4080,Z886,Z886⟩,Z1549,Z2336,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3472,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u7 Z1126 7),(R u100 Z1832 100),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z533,Z3825,Z533,Z533⟩,(R Z1317 u122 122),(R u71 Z1999 71),(R u117 Z2742 117)⟩,⟨⟨(R u7 Z697 7),Z4014,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1440,Z2203,Z2863⟩,⟨⟨Z933,Z4123,Z933,Z933⟩,Z1571,Z2372,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u96 Z3305 96),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z997,Z4156,Z997,Z997⟩,(R u96 Z1631 96),Z2396⟩,⟨⟨Z421,Z3603,Z421,Z421⟩,(R Z1189 u32 32),Z1880,Z2626⟩,⟨⟨Z578,Z3937,Z578,Z578⟩,Z1362,(R u57 Z2076 57),(R u117 Z2783 117)⟩,⟨⟨(R u48 Z752 48),Z4041,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1499,Z2276,Z2902⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3353,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u117 (R u81 Z1048 81) 117),(R u1 Z1659 1),(R Z2433 u112 112)⟩,⟨⟨Z466,Z3647,Z466,Z466⟩,(R u57 Z1235 57),(R u70 Z1935 70),Z2658⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3977,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1390,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2812⟩,⟨⟨Z860,Z4062,Z860,Z860⟩,(R u96 Z1518 96),(R Z2323 u125 125),Z3096⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3417,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u70 Z1097 70),Z1758,Z2542⟩,⟨⟨Z506,Z3767,Z506,Z506⟩,Z1286,(R u7 Z1971 7),Z2686⟩,⟨⟨(R u70 Z670 70),Z3998,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1415,(R Z2169 u122 122),Z2840⟩,⟨⟨Z903,Z4086,Z903,Z903⟩,(R Z1555 u32 32),(R u48 Z2341 48),Z3199⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3491,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1139 71),(R u100 Z1837 100),Z2586⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3895,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R Z1321 u122 122),(R u71 Z2004 71),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z704 7),Z4018,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1453 u61 61) u157 157),(R Z2217 u123 123),Z2875⟩,⟨⟨Z942,Z4129,Z942,Z942⟩,Z1576,(R Z2378 u112 112),Z3246⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3318,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1001,Z4164,Z1001,Z1001⟩,(R u96 Z1635 96),Z2408⟩,⟨⟨Z428,Z3610,Z428,Z428⟩,(R u96 Z1198 96),(R (R Z1900 u69 69) u97 97),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z590,Z3945,Z590,Z590⟩,(R Z1371 u123 123),(R u57 Z2083 57),(R u117 Z2787 117)⟩,⟨⟨(R u96 Z777 96),Z4046,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1504 u32 32),(R (R Z2297 u61 61) u173 173),Z2908⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3376,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1067 6),Z1699,(R u48 Z2450 48)⟩,⟨⟨Z474,Z3665,Z474,Z474⟩,(R u121 Z1255 121),(R u70 Z1944 70),Z2674⟩,⟨⟨(R u6 Z641 6),Z3982,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1403,Z2148,Z2823⟩,⟨⟨(R u81 Z872 81),Z4068,(R u81 Z872 81),(R u81 Z872 81)⟩,(R u96 Z1523 96),(R Z2328 u125 125),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3427,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1103 70),(R Z1769 u36 36),Z2548⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3811,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1977 7),(R u100 Z2690 100)⟩,⟨⟨(R u70 Z677 70),Z4004,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1419 96),Z2185,(R u117 Z2845 117)⟩,⟨⟨(R Z919 u17 17),Z4113,(R Z919 u17 17),(R Z919 u17 17)⟩,(R u96 Z1562 96),Z2346,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3501,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1148 71),(R u100 Z1842 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z554,Z3905,Z554,Z554⟩,Z1333,(R u48 Z2019 48),Z2765⟩,⟨⟨(R u71 Z720 71),Z4025,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,(R Z2222 u123 123),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z963,Z4134,Z963,Z963⟩,(R u96 Z1614 96),(R u48 Z2383 48),(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3292,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z976 u148 148),Z4147,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u96 Z1623 96),(R u48 Z2388 48)⟩,⟨⟨(R u1 Z377 1),Z3522,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1156 71),(R u100 Z1849 100),Z2607⟩,⟨⟨Z563,Z3919,Z563,Z563⟩,(R (R Z1345 u59 59) u155 155),(R u100 Z2049 100),Z2771⟩,⟨⟨(R u71 Z729 71),Z4031,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1480 u125 125),(R u100 Z2258 100),Z2889⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3323,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u117 Z1034 117),(R u1 Z1644 1),Z2424⟩,⟨⟨Z440,Z3635,Z440,Z440⟩,Z1212,(R u6 Z1915 6),Z2647⟩,⟨⟨Z609,Z3959,Z609,Z609⟩,Z1377,(R (R Z2112 u73 73) u97 97),Z2793⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z4053,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,(R u96 Z1510 96),Z2303,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3385,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1076 6),(R u100 Z1730 100),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z484,Z3696,Z484,Z484⟩,Z1272,(R u70 Z1951 70),(R u100 Z2679 100)⟩,⟨⟨(R u6 Z650 6),Z3987,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1408 96),Z2158,(R u117 Z2833 117)⟩,⟨⟨(R u81 Z880 81),Z4075,(R u81 Z880 81),(R u81 Z880 81)⟩,Z1545,(R u48 Z2333 48),Z3178⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3469,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),(R (R Z1798 u67 67) u97 97),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z527,Z3820,Z527,Z527⟩,Z1307,(R u71 Z1993 71),(R u117 Z2729 117)⟩,⟨⟨(R u7 Z691 7),Z4011,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1431,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2857⟩,⟨⟨(R u81 Z928 81),Z4120,(R u81 Z928 81),(R u81 Z928 81)⟩,(R u96 Z1567 96),Z2362,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R u96 Z3299 96),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z990,Z4152,Z990,Z990⟩,(R u96 Z1627 96),Z2393⟩,⟨⟨(R u1 Z385 1),Z3550,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1176,(R (R Z1875 u5 5) u53 53),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z575,Z3931,Z575,Z575⟩,Z1351,(R u57 Z2070 57),(R u117 Z2780 117)⟩,⟨⟨Z739,Z4037,Z739,Z739⟩,Z1488,Z2265,Z2896⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3328,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u81 Z1041 81),(R u1 Z1653 1),(R Z2430 u112 112)⟩,⟨⟨Z459,Z3642,Z459,Z459⟩,(R u57 Z1226 57),(R u6 Z1923 6),Z2652⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3971,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1384,Z2126,Z2805⟩,⟨⟨Z845,Z4059,Z845,Z845⟩,Z1514,Z2311,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3412,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1091 70),(R (R Z1744 u66 66) u97 97),(R u57 Z2502 57)⟩,⟨⟨Z495,Z3750,Z495,Z495⟩,Z1280,(R u7 Z1965 7),(R u100 Z2683 100)⟩,⟨⟨(R u70 Z664 70),Z3995,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1412 96),(R Z2166 u122 122),Z2837⟩,⟨⟨Z889,Z4081,Z889,Z889⟩,Z1550,Z2337,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨Z315,Z3475,Z315,Z315⟩,(R u7 Z1127 7),(R u100 Z1833 100),Z2579⟩,⟨⟨Z538,Z3854,Z538,Z538⟩,(R Z1318 u122 122),(R u71 Z2000 71),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4015,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1450 u61 61) u157 157),Z2207,Z2865⟩,⟨⟨(R u81 Z935 81),Z4125,(R u81 Z935 81),(R u81 Z935 81)⟩,Z1572,Z2374,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u96 Z3308 96),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z998,Z4157,Z998,Z998⟩,(R u96 Z1632 96),Z2398⟩,⟨⟨Z424,Z3606,Z424,Z424⟩,Z1193,(R u117 Z1881 117),Z2627⟩,⟨⟨Z579,Z3939,Z579,Z579⟩,Z1365,(R u57 Z2078 57),(R u117 Z2784 117)⟩,⟨⟨(R Z760 u32 32),Z4042,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1500,Z2280,Z2903⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3372,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1057,(R Z1661 u161 161),(R u48 Z2437 48)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3651,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,(R u121 Z1246 121),(R u70 Z1938 70),Z2660⟩,⟨⟨Z633,Z3979,Z633,Z633⟩,Z1391,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2813⟩,⟨⟨Z863,Z4063,Z863,Z863⟩,(R u96 Z1519 96),(R Z2325 u125 125),Z3098⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3422,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1099 70),Z1760,Z2544⟩,⟨⟨Z507,Z3769,Z507,Z507⟩,(R Z1290 u154 154),(R u7 Z1973 7),(R u100 Z2687 100)⟩,⟨⟨(R u70 Z673 70),Z4001,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1416,Z2170,Z2841⟩,⟨⟨Z905,Z4087,Z905,Z905⟩,(R Z1558 u32 32),(R u48 Z2342 48),Z3200⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3495,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1142 71),(R u100 Z1839 100),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3899,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1322,Z2005,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z706 7),Z4021,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1454 u61 61) u157 157),(R Z2219 u123 123),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z949 u67 67),Z4130,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1578,(R Z2379 u112 112),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3319,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1002,Z4165,Z1002,Z1002⟩,(R u96 Z1636 96),Z2419⟩,⟨⟨Z431,Z3611,Z431,Z431⟩,(R u96 Z1200 96),Z1905,(R Z2643 u113 113)⟩,⟨⟨Z596,Z3947,Z596,Z596⟩,(R Z1372 u123 123),Z2086,(R u117 Z2788 117)⟩,⟨⟨(R Z787 u112 112),Z4047,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1505 u32 32),(R (R Z2299 u61 61) u173 173),Z2909⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3378,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1069 6),Z1701,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z477,Z3666,Z477,Z477⟩,(R u121 (R u81 Z1257 81) 121),(R u70 Z1946 70),Z2675⟩,⟨⟨(R u6 Z642 6),Z3983,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1404,Z2150,Z2824⟩,⟨⟨(R u81 Z873 81),Z4070,(R u81 Z873 81),(R u81 Z873 81)⟩,Z1525,Z2329,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3441,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1105,(R u100 Z1777 100),Z2551⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3813,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1978 7),Z2691⟩,⟨⟨(R u70 Z679 70),Z4007,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1420 96),Z2188,(R u117 Z2846 117)⟩,⟨⟨(R Z921 u17 17),Z4114,(R Z921 u17 17),(R Z921 u17 17)⟩,(R u96 Z1563 96),Z2348,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3505,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1150 71),(R u100 Z1845 100),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z555,Z3907,Z555,Z555⟩,Z1334,(R u48 Z2025 48),Z2766⟩,⟨⟨(R u71 Z721 71),Z4026,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1476 u125 125),(R u100 Z2251 100),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z972 u148 148),Z4136,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1615 96),(R u48 Z2384 48),(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u96 Z3294 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z977 u148 148),Z4149,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u96 Z1624 96),(R u48 Z2389 48)⟩,⟨⟨(R u1 Z379 1),Z3524,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1158,(R u100 Z1850 100),Z2610⟩,⟨⟨Z564,Z3921,Z564,Z564⟩,(R (R Z1346 u59 59) u155 155),(R Z2061 u112 112),(R Z2776 u53 53)⟩,⟨⟨(R u71 Z730 71),Z4032,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,Z2259,Z2890⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3324,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u81 Z1035 81),(R u1 Z1647 1),Z2425⟩,⟨⟨Z442,Z3637,Z442,Z442⟩,Z1216,(R u6 Z1918 6),Z2648⟩,⟨⟨Z610,Z3961,Z610,Z610⟩,Z1378,Z2117,Z2794⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z4054,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,(R u96 Z1511 96),Z2304,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3386,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1077 6),(R u100 Z1731 100),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z487,Z3703,Z487,Z487⟩,Z1274,Z1952,Z2680⟩,⟨⟨(R u6 Z651 6),Z3988,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1409,Z2161,(R u117 Z2834 117)⟩,⟨⟨Z882,Z4076,Z882,Z882⟩,Z1546,Z2334,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3470,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1122 7),(R u100 Z1827 100),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z528,Z3823,Z528,Z528⟩,Z1309,(R u71 Z1994 71),(R u117 Z2730 117)⟩,⟨⟨(R u7 Z694 7),Z4012,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1434,Z2200,Z2859⟩,⟨⟨Z929,Z4121,Z929,Z929⟩,(R u96 Z1569 96),Z2363,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3301,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z995,Z4154,Z995,Z995⟩,(R u96 Z1628 96),Z2394⟩,⟨⟨(R u1 Z386 1),Z3598,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1184 u32 32),(R (R Z1876 u5 5) u53 53),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z576,Z3933,Z576,Z576⟩,Z1353,(R u57 Z2072 57),(R u117 Z2781 117)⟩,⟨⟨(R u48 Z743 48),Z4038,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1490,(R u100 Z2269 100),Z2899⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3351,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u117 (R u81 Z1043 81) 117),(R u1 Z1655 1),(R Z2431 u112 112)⟩,⟨⟨Z460,Z3644,Z460,Z460⟩,(R u57 Z1229 57),(R u6 Z1924 6),Z2654⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3973,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1385,Z2135,Z2806⟩,⟨⟨Z856,Z4060,Z856,Z856⟩,Z1516,Z2317,Z3052⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3413,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1093 70),Z1746,(R (R Z2511 u17 17) u53 53)⟩,⟨⟨Z496,Z3756,Z496,Z496⟩,Z1281,(R u7 Z1967 7),Z2684⟩,⟨⟨(R u70 Z667 70),Z3996,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1413 96),(R Z2167 u122 122),Z2838⟩,⟨⟨(R Z897 u66 66),Z4083,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1552,Z2339,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3488,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1129 7),(R u100 Z1835 100),Z2580⟩,⟨⟨Z539,Z3866,Z539,Z539⟩,(R Z1319 u122 122),(R u71 Z2002 71),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4016,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1451 u61 61) u157 157),Z2209,Z2869⟩,⟨⟨(R u81 Z937 81),Z4126,(R u81 Z937 81),(R u81 Z937 81)⟩,Z1573,(R Z2376 u112 112),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3311 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z999,Z4162,Z999,Z999⟩,(R u96 Z1633 96),Z2399⟩,⟨⟨Z425,Z3608,Z425,Z425⟩,(R u96 Z1194 96),(R u117 Z1886 117),Z2630⟩,⟨⟨Z580,Z3940,Z580,Z580⟩,Z1369,(R u57 Z2080 57),(R u117 Z2785 117)⟩,⟨⟨(R u96 Z768 96),Z4044,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1502 u32 32),Z2283,Z2906⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3373,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1063 6),Z1693,(R u48 Z2439 48)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3661,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R u121 Z1249 121),(R u70 Z1940 70),Z2662⟩,⟨⟨(R u6 Z635 6),Z3980,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1395,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2814⟩,⟨⟨(R Z866 u17 17),Z4066,(R Z866 u17 17),(R Z866 u17 17)⟩,(R u96 Z1520 96),(R Z2326 u125 125),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3424,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1100 70),Z1763,Z2545⟩,⟨⟨Z510,Z3773,Z510,Z510⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1974 7),Z2688⟩,⟨⟨(R u70 Z674 70),Z4002,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1417,Z2181,(R u117 Z2843 117)⟩,⟨⟨Z907,Z4088,Z907,Z907⟩,(R Z1559 u32 32),(R u48 Z2343 48),Z3204⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3498,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1144 71),(R u100 Z1840 100),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3900,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1327,Z2011,Z2753⟩,⟨⟨(R u71 Z714 71),Z4022,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1462,(R Z2220 u123 123),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z951,Z4131,Z951,Z951⟩,Z1579,(R Z2381 u112 112),Z3257⟩⟩⟩,⟨⟨⟨⟨Z141,Z3320,Z141,Z141⟩,⟨Z1003,Z4166,Z1003,Z1003⟩,(R u96 Z1637 96),Z2420⟩,⟨⟨Z433,Z3613,Z433,Z433⟩,Z1202,(R u6 Z1909 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z599,Z3949,Z599,Z599⟩,(R Z1373 u123 123),(R u121 Z2093 121),Z2790⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z4048,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,(R Z1507 u32 32),(R (R Z2300 u61 61) u173 173),Z2910⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3380,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1071 6),Z1710,(R (R u48 (R Z2457 u44 44) 48) u176 176)⟩,⟨⟨Z478,Z3670,Z478,Z478⟩,(R u121 (R u81 Z1260 81) 121),(R u70 Z1947 70),(R u100 Z2676 100)⟩,⟨⟨(R u6 Z644 6),Z3984,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1405,Z2152,(R Z2829 u53 53)⟩,⟨⟨(R u81 Z875 81),Z4071,(R u81 Z875 81),(R u81 Z875 81)⟩,Z1526,(R u48 Z2330 48),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3443,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1110,(R u100 Z1778 100),Z2553⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3816,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,(R (R Z1295 u58 58) u154 154),(R Z1979 u167 167),(R u100 Z2692 100)⟩,⟨⟨Z682,Z4008,Z682,Z682⟩,Z1421,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u117 Z2847 117)⟩,⟨⟨(R Z924 u17 17),Z4116,(R Z924 u17 17),(R Z924 u17 17)⟩,(R u96 Z1564 96),Z2354,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3517,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),(R u100 Z1846 100),(R Z2593 u122 122)⟩,⟨⟨Z556,Z3909,Z556,Z556⟩,Z1336,(R Z2034 u36 36),Z2767⟩,⟨⟨(R u71 Z723 71),Z4028,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1477 u125 125),Z2252,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z973 u148 148),Z4137,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u96 Z1617 96),(R u48 Z2385 48),(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3295,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z978,Z4150,Z978,Z978⟩,(R u96 Z1625 96),(R u48 Z2390 48)⟩,⟨⟨(R u1 Z382 1),Z3545,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1163,(R u100 Z1851 100),Z2613⟩,⟨⟨Z565,Z3925,Z565,Z565⟩,(R (R Z1347 u59 59) u155 155),Z2064,(R Z2777 u53 53)⟩,⟨⟨(R u71 Z732 71),Z4033,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,(R u100 Z2263 100),Z2892⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3325,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u117 (R u81 Z1037 81) 117),(R u1 Z1649 1),Z2427⟩,⟨⟨Z443,Z3639,Z443,Z443⟩,(R u57 Z1220 57),(R u6 Z1920 6),Z2649⟩,⟨⟨Z616,Z3965,Z616,Z616⟩,Z1379,Z2122,Z2796⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z4056,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,Z1512,Z2307,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3388,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u70 Z1086 70),(R u100 Z1733 100),(R u57 Z2490 57)⟩,⟨⟨Z490,Z3742,Z490,Z490⟩,Z1275,Z1958,(R u100 Z2681 100)⟩,⟨⟨(R u6 Z653 6),Z3993,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1410,(R Z2164 u122 122),(R u117 Z2835 117)⟩,⟨⟨Z884,Z4079,Z884,Z884⟩,Z1547,Z2335,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3471,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),(R u100 Z1828 100),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z532,Z3824,Z532,Z532⟩,Z1312,(R u71 Z1997 71),(R u117 Z2736 117)⟩,⟨⟨(R u7 Z695 7),Z4013,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1436,Z2201,Z2862⟩,⟨⟨Z931,Z4122,Z931,Z931⟩,(R u96 Z1570 96),Z2365,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u96 Z3303 96),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z996,Z4155,Z996,Z996⟩,(R u96 Z1629 96),Z2395⟩,⟨⟨(R Z391 u137 137),Z3602,(R Z391 u137 137),(R Z391 u137 137)⟩,(R Z1187 u32 32),(R (R Z1877 u5 5) u53 53),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z577,Z3935,Z577,Z577⟩,Z1356,(R u57 Z2074 57),(R u117 Z2782 117)⟩,⟨⟨(R u48 Z746 48),Z4039,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1491,(R Z2272 u112 112),Z2900⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3352,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u117 Z1045 117),(R u1 Z1656 1),(R Z2432 u112 112)⟩,⟨⟨Z463,Z3645,Z463,Z463⟩,(R u57 Z1232 57),(R u6 Z1925 6),Z2656⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3975,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1389,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2811⟩,⟨⟨Z858,Z4061,Z858,Z858⟩,Z1517,Z2320,Z3095⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3415,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1095 70),Z1757,Z2541⟩,⟨⟨Z500,Z3757,Z500,Z500⟩,Z1283,(R u7 Z1968 7),(R u100 Z2685 100)⟩,⟨⟨(R u70 Z668 70),Z3997,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1414 96),(R Z2168 u122 122),Z2839⟩,⟨⟨Z898,Z4084,Z898,Z898⟩,Z1553,(R u48 Z2340 48),Z3198⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3489,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1130 7),(R u100 Z1836 100),Z2583⟩,⟨⟨(R Z548 u140 140),Z3868,(R Z548 u140 140),(R Z548 u140 140)⟩,(R Z1320 u122 122),(R u71 Z2003 71),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u7 Z703 7),Z4017,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1452 u61 61) u157 157),Z2214,Z2871⟩,⟨⟨(R u81 Z939 81),Z4128,(R u81 Z939 81),(R u81 Z939 81)⟩,Z1575,(R Z2377 u112 112),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3317,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1000,Z4163,Z1000,Z1000⟩,(R u96 Z1634 96),Z2401⟩,⟨⟨Z427,Z3609,Z427,Z427⟩,Z1196,(R u117 Z1892 117),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z586,Z3943,Z586,Z586⟩,(R Z1370 u123 123),(R u57 Z2081 57),(R u117 Z2786 117)⟩,⟨⟨(R u96 Z771 96),Z4045,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1503 u32 32),Z2285,Z2907⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3375,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1065 6),Z1698,(R u48 Z2444 48)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3663,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,(R u121 (R u81 Z1251 81) 121),(R u70 Z1941 70),Z2665⟩,⟨⟨(R u6 Z638 6),Z3981,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1402 96),Z2147,Z2815⟩,⟨⟨(R Z868 u17 17),Z4067,(R Z868 u17 17),(R Z868 u17 17)⟩,(R u96 Z1522 96),(R Z2327 u125 125),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3425,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1102 70),(R Z1768 u36 36),Z2547⟩,⟨⟨Z519,Z3810,Z519,Z519⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1976 7),(R u100 Z2689 100)⟩,⟨⟨(R u70 Z676 70),Z4003,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1418 96),Z2183,(R u117 Z2844 117)⟩,⟨⟨Z916,Z4089,Z916,Z916⟩,(R u96 Z1561 96),(R u48 Z2345 48),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3500,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1146 71),(R u100 Z1841 100),(R Z2590 u113 113)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3903,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1328,(R u48 Z2013 48),Z2764⟩,⟨⟨(R u71 Z717 71),Z4023,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1465,(R Z2221 u123 123),(R Z2882 u184 184)⟩,⟨⟨Z952,Z4133,Z952,Z952⟩,Z1586,Z2382,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u36 36),Z3321,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1004,Z4167,Z1004,Z1004⟩,(R u96 Z1638 96),Z2421⟩,⟨⟨Z434,Z3632,Z434,Z434⟩,(R u96 Z1204 96),(R u6 Z1912 6),(R Z2645 u123 123)⟩,⟨⟨(R Z601 u5 5),Z3951,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1374 u123 123),(R u121 Z2096 121),Z2791⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z4049,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,(R u96 Z1508 96),(R (R Z2301 u61 61) u173 173),Z2911⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3382,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1073 6),(R Z1715 u36 36),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z480,Z3689,Z480,Z480⟩,Z1269,(R u70 Z1949 70),Z2677⟩,⟨⟨(R u6 Z647 6),Z3985,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1406 96),Z2154,(R Z2830 u53 53)⟩,⟨⟨(R u81 Z876 81),Z4073,(R u81 Z876 81),(R u81 Z876 81)⟩,Z1532,(R u48 Z2331 48),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3445,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1116 7),(R u100 Z1780 100),Z2560⟩,⟨⟨(R Z525 u67 67),Z3817,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1297,(R u71 Z1988 71),(R u100 Z2693 100)⟩,⟨⟨Z686,Z4009,Z686,Z686⟩,Z1425,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2849⟩,⟨⟨(R u81 Z925 81),Z4117,(R u81 Z925 81),(R u81 Z925 81)⟩,(R u96 Z1565 96),Z2360,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3519,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),(R u100 Z1847 100),Z2594⟩,⟨⟨Z557,Z3911,Z557,Z557⟩,Z1339,(R u100 Z2038 100),Z2768⟩,⟨⟨(R u71 Z726 71),Z4029,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),Z2253,Z2887⟩,⟨⟨(R Z974 u148 148),Z4138,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u96 Z1620 96),(R u48 Z2386 48),(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471332 ok2471332)
