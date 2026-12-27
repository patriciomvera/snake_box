import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 2039929) (lf 548869) (lf 548869)) (node (lf 56628003282983) (lf 3375485) (lf 56628003282983) (lf 56628003282983)) (node (lf 35738356260897) (lf 136355548954736) (lf 35738356260897) (lf 35738356260897)) (lf 123709890977949)) (node (node (lf 401425) (lf 3252619) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 12482723847) (lf 15906250925) (lf 15906250925)) (lf 98530627489893313900199942) (lf 141302345375905)) (node (node (lf 10330428900450345598996) (lf 3424553) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 101716973740197) (lf 102264782405656) (lf 101716973740197) (lf 101716973740197)) (lf 15906513101) (lf 132506789159081)) (node (node (lf 6375596055) (lf 3473749) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 131954281152576) (lf 105015911211163) (lf 105015911211163)) (lf 990910679573102740) (lf 62129856897071))) (node (node (node (lf 1613957) (lf 1040509) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218145828) (lf 1106053) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197744801) (lf 69825364418591)) (node (node (lf 801725406134829203) (lf 3178765) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12819243183) (lf 15435874311) (lf 12819243183) (lf 12819243183)) (lf 12101424440460528091144) (lf 1603340847750348836)) (node (node (lf 101715631349897) (lf 3522869) (lf 101715631349897) (lf 101715631349897)) (node (lf 170428463366166) (lf 105564391079976) (lf 170428463366166) (lf 170428463366166)) (lf 14027448519) (lf 130307900334283)) (node (node (lf 53330676293663) (lf 3375457) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311925) (lf 14631469140) (lf 68723839311925) (lf 68723839311925)) (lf 123709622509781) (lf 132507192058063))) (node (node (node (lf 6198790635083801870468) (lf 69826438225983) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160329) (lf 13422862408) (lf 128105521160329) (lf 128105521160329)) (lf 5033730115) (lf 140202699612367)) (node (node (lf 117108525670547) (lf 3227925) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446953) (lf 12080021521) (lf 62126769446953) (lf 62126769446953)) (lf 128106595131529) (lf 196819964190790)) (node (node (lf 120409073885339) (lf 3440961) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279119913) (lf 116560312827956) (lf 66524279119913) (lf 66524279119913)) (lf 62128917192777) (lf 62129722712109)) (node (node (lf 8265006124671624773776) (lf 3457383) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 864795044787683484) (lf 14362312790) (lf 864795044787683484) (lf 864795044787683484)) (lf 136904298930377) (lf 62129856946257))) (node (node (node (lf 918828892453732484) (lf 141304358904001) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128654538801323) (lf 16107217008) (lf 128654538801323) (lf 128654538801323)) (lf 125908377215173) (lf 12986944728738600452128)) (node (node (lf 5838675991) (lf 3277089) (lf 5838675991) (lf 5838675991)) (node (lf 8855301943827497320592) (lf 15301640209) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119860593524939) (lf 128108608659657)) (node (node (lf 10537361557) (lf 3408201) (lf 10537361557) (lf 10537361557)) (node (lf 864792845361676440) (lf 123157785346106) (lf 864792845361676440) (lf 864792845361676440)) (lf 8855446076609772716176) (lf 132507057873069)) (node (node (lf 55528894341157) (lf 3441009) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341883) (lf 139653010145376) (lf 8523341883) (lf 8523341883)) (lf 999920078253801626) (lf 132507191877809)))) (node (node (node (node (lf 9518817198302440767492) (lf 25233924152) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6912598055) (lf 3473789) (lf 6912598055) (lf 6912598055)) (node (lf 11806208975238779568160) (lf 139654620758136) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 123709890928797)) (node (node (lf 1450129) (lf 3350935) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 13422362631) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486189767) (lf 9445746397716005126304)) (node (node (lf 101715094462613) (lf 3195179) (lf 101715094462613) (lf 101715094462613)) (node (lf 103915996881045) (lf 117657945423896) (lf 103915996881045) (lf 103915996881045)) (lf 8707854109071898132676) (lf 8855486620552901755048)) (node (node (lf 12819112095) (lf 3408215) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844155546) (lf 116561655005256) (lf 855787295844155546) (lf 855787295844155546)) (lf 188022797295638) (lf 61030076833871))) (node (node (node (lf 319495) (lf 1040443) (lf 319495) (lf 319495)) (node (lf 97318121824421) (lf 1187973) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728417) (lf 123710025195735)) (node (node (lf 29139004465171) (lf 3293453) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 16107044871) (lf 16040452267) (lf 16040452267)) (lf 114912455614661) (lf 128108474425509)) (node (node (lf 7969822190145161576596) (lf 3473719) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825639449) (lf 14631108648) (lf 3825639449) (lf 3825639449)) (lf 14966972619) (lf 131407411962027)) (node (node (lf 53330676293657) (lf 3490145) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570810909) (lf 128657088397396) (lf 68723570810909) (lf 68723570810909)) (lf 123709622509769) (lf 140203773485287))) (node (node (node (lf 368669) (lf 141304358756543) (lf 368669) (lf 368669)) (node (lf 8560118005452542083208) (lf 14362386518) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530236715075) (lf 9371954918371161194702)) (node (node (lf 117110136316053) (lf 3375385) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318524526761) (lf 12885426193) (lf 97318524526761) (lf 97318524526761)) (lf 7969930299079227113608) (lf 1612349146650951718)) (node (node (lf 120409073868947) (lf 3547567) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524816023577) (lf 125356405981236) (lf 66524816023577) (lf 66524816023577)) (lf 114912858317001) (lf 68727060930661)) (node (node (lf 2886000675) (lf 3441003) (lf 2886000675) (lf 2886000675)) (node (lf 1564735) (lf 15436824678) (lf 1564735) (lf 1564735)) (lf 9150593986187843240136) (lf 1657386792662171728))) (node (node (node (lf 1433745) (lf 141303956119745) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 1089660) (lf 3288703013) (lf 3288703013)) (lf 1026937276696404100) (lf 141302345490653)) (node (node (lf 84023517438318590189256710) (lf 3178789) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 15704342545) (lf 12550824083) (lf 12550824083)) (lf 5436448837) (lf 132506789404841)) (node (node (lf 12684894365) (lf 3539273) (lf 12684894365) (lf 12684894365)) (node (lf 1531963) (lf 131953878499386) (lf 1531963) (lf 1531963)) (lf 186923151433748) (lf 132507057823917)) (node (node (lf 125905692598437) (lf 3539313) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691405487) (lf 136354743648356) (lf 106115691405487) (lf 106115691405487)) (lf 53332555767885) (lf 132507057660081)))) (node (node (node (node (lf 1089541) (lf 141303956054201) (lf 1089541) (lf 1089541)) (node (lf 126455112851590) (lf 3383707) (lf 126455112851590) (lf 126455112851590)) (lf 106115691421873) (lf 1008927826794610844)) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 14362001415) (lf 7449485359) (lf 7449485359)) (lf 1035941177416278150) (lf 15772459235)) (node (node (lf 119307817394327) (lf 3211569) (lf 119307817394327) (lf 119307817394327)) (node (lf 846776247694688404) (lf 126454038577176) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449747535) (lf 1925227)) (node (node (lf 14966579355) (lf 3539287) (lf 14966579355) (lf 14966579355)) (node (lf 35738222026805) (lf 125357748158536) (lf 35738222026805) (lf 35738222026805)) (lf 122610110881943) (lf 110621361578709332567834670))) (node (node (node (lf 1368199) (lf 8389500989) (lf 1368199) (lf 1368199)) (node (lf 128105521160359) (lf 11275378728) (lf 128105521160359) (lf 128105521160359)) (lf 141300197630113) (lf 123710025162959)) (node (node (lf 46731190542357) (lf 3244303) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715651750) (lf 1015815) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311039013063) (lf 128108474179749)) (node (node (lf 1269787) (lf 3178813) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 128654135607336) (lf 8120705081) (lf 8120705081)) (lf 16040845519) (lf 1071986469458690218)) (node (node (lf 123705863954585) (lf 3391845) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187765) (lf 139652204838996) (lf 106115557187765) (lf 106115557187765)) (lf 119311441666201) (lf 140203773485231))) (node (node (node (lf 1417361) (lf 140754602934462) (lf 1417361) (lf 1417361)) (node (lf 58826892337187) (lf 15033475168) (lf 58826892337187) (lf 58826892337187)) (lf 46734412161093) (lf 9371950412022486253726)) (node (node (lf 7822230218758660702340) (lf 3490073) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030849705) (lf 14227767313) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443753096) (lf 131407143297191)) (node (node (lf 1286173) (lf 3227973) (lf 1286173) (lf 1286173)) (node (lf 136902151184565) (lf 136351522422836) (lf 136902151184565) (lf 136902151184565)) (lf 132506252353743) (lf 68727060930605)) (node (node (lf 29139809902627) (lf 3342701) (lf 29139809902627) (lf 29139809902627)) (node (lf 69823350956091) (lf 1785980) (lf 69823350956091) (lf 69823350956091)) (lf 9150593986187843141784) (lf 132507192107241))) (node (node (node (lf 1695879) (lf 1157564758855778496) (lf 1695879) (lf 1695879)) (node (lf 7315234853) (lf 1105937) (lf 7315234853) (lf 7315234853)) (lf 47833655337027) (lf 123710025179297)) (node (node (lf 118208171532435) (lf 3326245) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638464533) (lf 16643981329) (lf 31339638464533) (lf 31339638464533)) (lf 7315497029) (lf 136905372803301)) (node (node (lf 14832607389) (lf 3440975) (lf 14832607389) (lf 14832607389)) (node (lf 105016045559987) (lf 109964048269376) (lf 105016045559987) (lf 105016045559987)) (lf 121510599237781) (lf 1067481769849749676)) (node (node (lf 1026915284316102788) (lf 3424633) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 140200686117023) (lf 131956831289446) (lf 140200686117023) (lf 140200686117023)) (lf 68725987057693) (lf 9445818464107210014928)))) (node (node (node (node (lf 565253) (lf 140754200232120) (lf 565253) (lf 565253)) (node (lf 22542605918217) (lf 3539327) (lf 22542605918217) (lf 22542605918217)) (lf 106115691389089) (lf 53332690001951)) (node (node (lf 12013707411) (lf 3211529) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 15033171975) (lf 7449600047) (lf 7449600047)) (lf 44535120453701) (lf 59930162274341)) (node (node (lf 88520954912905) (lf 3391797) (lf 88520954912905) (lf 88520954912905)) (node (lf 170428463513638) (lf 10201563160) (lf 170428463513638) (lf 170428463513638)) (lf 7449731143) (lf 13355938164705535279146)) (node (node (lf 8191210140627843104918) (lf 3211615) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064504349) (lf 136352864600136) (lf 33539064504349) (lf 33539064504349)) (lf 122060287959190) (lf 140203907735787))) (node (node (node (lf 79790579942186610048679940) (lf 2089087) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160357) (lf 12483338298) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595480224) (lf 140202833862815)) (node (node (lf 83418980732527781374738436) (lf 3358995) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446959) (lf 10200743953) (lf 62126769446959) (lf 62126769446959)) (lf 119311039013061) (lf 1062975421309026468)) (node (node (lf 102815008792731) (lf 3309887) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953542185) (lf 139649252048936) (lf 35737953542185) (lf 35737953542185)) (lf 62128917192783) (lf 1941613)) (node (node (lf 123708011454621) (lf 3539301) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399665309) (lf 126458199326806) (lf 103916399665309) (lf 103916399665309)) (lf 123709622493337) (lf 9372026984762365821102))) (node (node (node (lf 1679493) (lf 141304358969585) (lf 1679493) (lf 1679493)) (node (lf 129204361732267) (lf 15436128358) (lf 129204361732267) (lf 129204361732267)) (lf 97926090784102505085681668) (lf 53332689952801)) (node (node (lf 1677910035) (lf 3277083) (lf 1677910035) (lf 1677910035)) (node (lf 132504104607917) (lf 1785873) (lf 132504104607917) (lf 132504104607917)) (lf 120410416455883) (lf 1071984270166769830)) (node (node (lf 4093878293) (lf 3227975) (lf 4093878293) (lf 4093878293)) (node (lf 106115288604825) (lf 109963645616186) (lf 106115288604825) (lf 106115288604825)) (lf 132506252353737) (lf 110016824881924623630434348)) (node (node (lf 55528894275619) (lf 3309935) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823350956079) (lf 128657893703776) (lf 69823350956079) (lf 69823350956079)) (lf 121510733373595) (lf 132507192074449))) (node (node (node (lf 927837191354318982) (lf 3187075) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 11274616839) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 123709890961569)) (node (node (lf 963857191810515078) (lf 3309863) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1387139475112755220) (lf 17046683665) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14832738507) (lf 136904835899561)) (node (node (lf 4228128799) (lf 3342673) (lf 4228128799) (lf 4228128799)) (node (lf 103916399648923) (lf 123158187999296) (lf 103916399648923) (lf 103916399648923)) (lf 990910679573102740) (lf 69826572574827)) (node (node (lf 25841275035683) (lf 3539321) (lf 25841275035683) (lf 25841275035683)) (node (lf 1144019871287591070) (lf 131957099724906) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 12839492374438441746460) (lf 9445818464106941382832))))) (node (node (node (node (node (lf 286739) (lf 3080313) (lf 286739) (lf 286739)) (node (lf 6912548903) (lf 3391869) (lf 6912548903) (lf 6912548903)) (node (lf 35738356162593) (lf 16107143280) (lf 35738356162593) (lf 35738356162593)) (lf 121510733455565)) (node (node (lf 663569) (lf 3260675) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 12483354682) (lf 12684992677) (lf 12684992677)) (lf 98531217785703672605851654) (lf 9445746397716005191888)) (node (node (lf 10330428896601853558792) (lf 3457321) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101716973740181) (lf 105563317338136) (lf 101716973740181) (lf 101716973740181)) (lf 14832738501) (lf 136904835670185)) (node (node (lf 6375858207) (lf 3490133) (lf 6375858207) (lf 6375858207)) (node (lf 102816351084699) (lf 136352327729216) (lf 102816351084699) (lf 102816351084699)) (lf 1761367) (lf 69826572574799))) (node (node (node (lf 1105927) (lf 1024107) (lf 1105927) (lf 1105927)) (node (lf 10920724715757726105608) (lf 139269) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 141300197728441) (lf 12913153249393488019486)) (node (node (lf 1220629) (lf 3195149) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 15436144742) (lf 16040468655) (lf 16040468655)) (lf 1477220814650114056) (lf 1603340847750348836)) (node (node (lf 119309428072601) (lf 3359031) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515577) (lf 109962437656616) (lf 1515577) (lf 1515577)) (lf 14966989007) (lf 130307900334251)) (node (node (lf 35736342732825) (lf 3408225) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311917) (lf 123159530176596) (lf 68723839311917) (lf 68723839311917)) (lf 119311441764553) (lf 132507192058031))) (node (node (node (lf 7379382255801213173892) (lf 1720444884026638398) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 14227767301) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1450199766641705027) (lf 140202699612319)) (node (node (lf 117110136283283) (lf 3277077) (lf 117110136283283) (lf 117110136283283)) (node (lf 91880723694654925561987088) (lf 12080783412) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107668971721) (lf 196819964190758)) (node (node (lf 102815008776339) (lf 3473729) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279119897) (lf 117659824472116) (lf 66524279119897) (lf 66524279119897)) (lf 101553310987325458780586000) (lf 68726792478821)) (node (node (lf 8265006124671624741008) (lf 3506535) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 864795044787617948) (lf 139652339056726) (lf 864795044787617948) (lf 864795044787617948)) (lf 123709622395033) (lf 62129856946225))) (node (node (node (lf 647215) (lf 141304358772929) (lf 647215) (lf 647215)) (node (lf 128655344124075) (lf 16643981317) (lf 128655344124075) (lf 128655344124075)) (lf 125908377247941) (lf 1585320401457250336)) (node (node (lf 47830836371475) (lf 3359011) (lf 47830836371475) (lf 47830836371475)) (node (lf 8855301943827497287824) (lf 15302008932) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128656686547147) (lf 128108608659625)) (node (node (lf 12684861595) (lf 3424585) (lf 12684861595) (lf 12684861595)) (node (lf 1116998273120764072) (lf 125356808634426) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 1744981) (lf 130307900350669)) (node (node (lf 88253503491431971867082756) (lf 3457393) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 126459138850916) (lf 8523341871) (lf 8523341871)) (lf 120960977551514) (lf 141303419347177)))) (node (node (node (node (lf 1204357) (lf 25233924152) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 3506557) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11806208975238511067168) (lf 17046683772) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 8265136760400524181660)) (node (node (lf 1712273) (lf 3416479) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 13422878792) (lf 1433647) (lf 1433647)) (lf 127008023060679) (lf 9445746397715736690848)) (node (node (lf 119307280507029) (lf 3309867) (lf 119307280507029) (lf 119307280507029)) (node (lf 846777897163571364) (lf 14630977560) (lf 846777897163571364) (lf 846777897163571364)) (lf 1695823) (lf 9150634525732254580904)) (node (node (lf 14966595743) (lf 3424599) (lf 14966595743) (lf 14966595743)) (node (lf 846779546229620890) (lf 117661166649416) (lf 846779546229620890) (lf 846779546229620890)) (lf 188022327394326) (lf 61030076833839))) (node (node (node (lf 581639) (lf 876603) (lf 581639) (lf 581639)) (node (lf 101716168335525) (lf 10200743941) (lf 101716168335525) (lf 101716168335525)) (lf 106115288670369) (lf 123710025195727)) (node (node (lf 46731190509587) (lf 3326221) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226791) (lf 16107233392) (lf 12819226791) (lf 12819226791)) (lf 119310502125765) (lf 130307497681093)) (node (node (lf 7969822186296669536392) (lf 3506487) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8120639541) (lf 123156577386536) (lf 8120639541) (lf 8120639541)) (lf 16040714443) (lf 131407411765419)) (node (node (lf 87045020344130017658339344) (lf 3514795) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 95507501207548606221221916) (lf 131955623329876) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 136904298930391) (lf 131407411994831))) (node (node (node (lf 630829) (lf 140203773386943) (lf 630829) (lf 630829)) (node (lf 8560118009301034123400) (lf 1785861) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734412128323) (lf 8265145767599913156766)) (node (node (lf 117110136348821) (lf 3408153) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783085) (lf 12886089792) (lf 106114751783085) (lf 106114751783085)) (lf 8560226109437932765320) (lf 131407277777123)) (node (node (lf 837756402579759250) (lf 3490115) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279021593) (lf 126455917625396) (lf 66524279021593) (lf 66524279021593)) (lf 132505178595533) (lf 62129722662989)) (node (node (lf 1306066984232058915) (lf 3178861) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 4362592315) (lf 15705260138) (lf 4362592315) (lf 4362592315)) (lf 8265118743802991411352) (lf 1657386792662171696))) (node (node (node (lf 1695889) (lf 141303419248833) (lf 1695889) (lf 1695889)) (node (lf 4094042157) (lf 17046683653) (lf 4094042157) (lf 4094042157)) (lf 1026937276964839556) (lf 123710025212065)) (node (node (lf 87421443301523) (lf 3195173) (lf 87421443301523) (lf 87421443301523)) (node (lf 102266662445202) (lf 15704662122) (lf 102266662445202) (lf 102266662445202)) (lf 6241787981) (lf 136904835915977)) (node (node (lf 14832378013) (lf 3162443) (lf 14832378013) (lf 14832378013)) (node (lf 4228358203) (lf 136351925076026) (lf 4228358203) (lf 4228358203)) (lf 186922681532436) (lf 1080994218402152652)) (node (node (lf 125906229469349) (lf 3252619) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691405471) (lf 15301836900) (lf 106115691405471) (lf 106115691405471)) (lf 68725987057749) (lf 141303419314385)))) (node (node (node (node (lf 73733) (lf 136904835801273) (lf 73733) (lf 73733)) (node (lf 126455515504774) (lf 3441023) (lf 126455515504774) (lf 126455515504774)) (lf 106115691421857) (lf 1826911)) (node (node (lf 1234000593027235859) (lf 3547567) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 3154468903) (lf 14362402902) (lf 3154468903) (lf 3154468903)) (lf 1035945575462789254) (lf 15772475619)) (node (node (lf 101715094462601) (lf 3309873) (lf 101715094462601) (lf 101715094462601)) (node (lf 846777897163456660) (lf 128653061865496) (lf 846777897163456660) (lf 846777897163456660)) (lf 5302214727) (lf 7449976939)) (node (node (lf 12819095703) (lf 3195229) (lf 12819095703) (lf 12819095703)) (node (lf 35738222026797) (lf 126457259802696) (lf 35738222026797) (lf 35738222026797)) (lf 122609976533143) (lf 110621361578709332567638062))) (node (node (node (lf 1630343) (lf 8389369917) (lf 1630343) (lf 1630343)) (node (lf 128104447402121) (lf 12080021509) (lf 128104447402121) (lf 128104447402121)) (lf 7121298999747529801888) (lf 140202833862871)) (node (node (lf 46732801155093) (lf 3260687) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 1106044) (lf 1450033) (lf 1450033)) (lf 128107668906183) (lf 1062977070778040516)) (node (node (lf 32437539397651) (lf 3277117) (lf 32437539397651) (lf 32437539397651)) (node (lf 3825541145) (lf 131952670539816) (lf 3825541145) (lf 3825541145)) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (node (lf 123708011454623) (lf 3424613) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557187757) (lf 14631485526) (lf 106115557187757) (lf 106115557187757)) (lf 136903762043033) (lf 140203773452495))) (node (node (node (lf 1679505) (lf 1153061708313116862) (lf 1679505) (lf 1679505)) (node (lf 10994520702001000833058) (lf 15301640197) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530505183301) (lf 1843297)) (node (node (lf 7822230220957683957892) (lf 3522841) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607919) (lf 14228267092) (lf 132504104607919) (lf 132504104607919)) (lf 1663051) (lf 1071984270166999238)) (node (node (lf 2214830101) (lf 3342661) (lf 2214830101) (lf 2214830101)) (node (lf 101716973658265) (lf 12080611380) (lf 101716973658265) (lf 101716973658265)) (lf 123709085556937) (lf 68726792429645)) (node (node (lf 55528088969251) (lf 3162479) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592303) (lf 17047437438) (lf 4362592303) (lf 4362592303)) (lf 9150593986187708924056) (lf 141303419363565))) (node (node (node (lf 1433759) (lf 1157564758318907584) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 1187975) (lf 7315365933) (lf 7315365933)) (lf 56629748359235) (lf 123710025113761)) (node (node (lf 711652314142883974) (lf 3162407) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 33538661720085) (lf 16644186232) (lf 33538661720085) (lf 33538661720085)) (lf 7315628109) (lf 132506789388489)) (node (node (lf 8117414157133615939732) (lf 3178833) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105016045559979) (lf 116561118134336) (lf 105016045559979) (lf 105016045559979)) (lf 119311307415701) (lf 1080994217999302828)) (node (node (lf 1026919682362613892) (lf 3449251) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 140200551866543) (lf 136354877866086) (lf 140200551866543) (lf 140200551866543)) (lf 68725718556749) (lf 9445818464107210014896)))) (node (node (node (node (lf 1122437) (lf 136904768684216) (lf 1122437) (lf 1122437)) (node (lf 26940786663433) (lf 57349) (lf 26940786663433) (lf 26940786663433)) (lf 141300197744825) (lf 69825498701903)) (node (node (lf 10403111059) (lf 3227913) (lf 10403111059) (lf 10403111059)) (node (lf 91277957943850287122169894) (lf 15033491552) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 40136939708425) (lf 195720318328900)) (node (node (lf 119307817394325) (lf 3424565) (lf 119307817394325) (lf 119307817394325)) (node (lf 170428463513622) (lf 139648178307096) (lf 170428463513622) (lf 170428463513622)) (lf 7449862223) (lf 131407546245347)) (node (node (lf 1318945) (lf 3277151) (lf 1318945) (lf 1318945)) (node (lf 68723570860085) (lf 13422788680) (lf 68723570860085) (lf 68723570860085)) (lf 118761685827734) (lf 132507192090831))) (node (node (node (lf 79791760533807327459983364) (lf 8523735135) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447385737) (lf 12885426181) (lf 128104447385737) (lf 128104447385737)) (lf 9445602264933327044768) (lf 122610245099727)) (node (node (lf 99516071190675) (lf 3522835) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416605737) (lf 10201735192) (lf 35737416605737) (lf 35737416605737)) (lf 128107132035269) (lf 1062977070777794724)) (node (node (lf 120407194837147) (lf 3350935) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953542169) (lf 102266661453876) (lf 35737953542169) (lf 35737953542169)) (lf 53331750395977) (lf 62129722712165)) (node (node (lf 123708011454617) (lf 3359079) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138605) (lf 128657222615126) (lf 106115557138605) (lf 106115557138605)) (lf 136903762026697) (lf 9372026984762097385646))) (node (node (node (lf 1417373) (lf 141304358969569) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 15704342533) (lf 129205167038635) (lf 129205167038635)) (lf 97926681079912863791333380) (lf 53332555735073)) (node (node (lf 47830433718291) (lf 3178785) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607913) (lf 1786001) (lf 132504104607913) (lf 132504104607913)) (lf 129206509478091) (lf 1071983720075411622)) (node (node (lf 6241361941) (lf 3260743) (lf 6241361941) (lf 6241361941)) (node (lf 136902151184553) (lf 116560715481146) (lf 136902151184553) (lf 136902151184553)) (lf 8265082710607389065360) (lf 110016824868412175078228012)) (node (node (lf 29140078370853) (lf 3342703) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823350956063) (lf 131956428636256) (lf 69823350956063) (lf 69823350956063)) (lf 122610245001371) (lf 132507192074417))) (node (node (node (lf 1187857) (lf 3195139) (lf 1187857) (lf 1187857)) (node (lf 15906218155) (lf 11275395112) (lf 15906218155) (lf 15906218155)) (lf 47834057990211) (lf 141302345474257)) (node (node (lf 1253401) (lf 3326247) (lf 1253401) (lf 1253401)) (node (lf 1387141674136010772) (lf 17046839422) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 15906480331) (lf 128108474212521)) (node (node (lf 6375612447) (lf 3375445) (lf 6375612447) (lf 6375612447)) (node (lf 103916399583387) (lf 125357211287616) (lf 103916399583387) (lf 103916399583387)) (lf 120960776315028) (lf 62129856929871)) (node (node (lf 2751782947) (lf 3187075) (lf 2751782947) (lf 2751782947)) (node (lf 1144019321196232862) (lf 136355146301546) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 12839492372788570325020) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 548883) (lf 25233924152) (lf 548883) (lf 548883)) (node (lf 56628003266595) (lf 3416479) (lf 56628003266595) (lf 56628003266595)) (node (lf 35738222010417) (lf 139654083887216) (lf 35738222010417) (lf 35738222010417)) (lf 121510733455517)) (node (node (lf 1187977) (lf 3285391) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 12885426183) (lf 15906218149) (lf 15906218149)) (lf 98531217821735768159698950) (lf 8302034753247350751392)) (node (node (lf 10330428900450345598984) (lf 3506473) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916265447589) (lf 109961363914776) (lf 103916265447589) (lf 103916265447589)) (lf 15906480325) (lf 9150666052579048063176)) (node (node (lf 10805829787) (lf 3539285) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844221098) (lf 12885917760) (lf 855787295844221098) (lf 855787295844221098)) (lf 52232641372183) (lf 69826572574767))) (node (node (node (lf 73735) (lf 1024059) (lf 73735) (lf 73735)) (node (lf 10920724719606218145800) (lf 1187845) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115557105825) (lf 12913288357932668928030)) (node (node (lf 29138736029715) (lf 3244301) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 15704342535) (lf 11745452199) (lf 11745452199)) (lf 1477224663142154248) (lf 130307766132963)) (node (node (lf 6789122479188201341064) (lf 3408183) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543157) (lf 116559507521576) (lf 4362543157) (lf 4362543157)) (lf 16040730831) (lf 130307900137643)) (node (node (lf 53328528777241) (lf 3440993) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311901) (lf 125358553464916) (lf 68723839311901) (lf 68723839311901)) (lf 136903762043093) (lf 140203907735759))) (node (node (node (lf 7379454313395251101828) (lf 141304358887647) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 14228168788) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 140202699579599)) (node (node (lf 99516339658901) (lf 3211543) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494582086001678942224) (lf 12482723857) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107668906121) (lf 196819494158374)) (node (node (lf 120407194820755) (lf 3506497) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953443865) (lf 14631206964) (lf 35737953443865) (lf 35737953443865)) (lf 101553901283135817486237712) (lf 59930565189709)) (node (node (lf 8265006124671490523280) (lf 3539303) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 851282596235411612) (lf 15034171488) (lf 851282596235411612) (lf 851282596235411612)) (lf 136904298930329) (lf 62129856716849))) (node (node (node (lf 9961593105864873607174) (lf 141303956250849) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 16644087928) (lf 1417261) (lf 1417261)) (lf 954875284611965060) (lf 1585320401323032608)) (node (node (lf 5838659603) (lf 3391779) (lf 5838659603) (lf 5838659603)) (node (lf 12550840499) (lf 15435874321) (lf 12550840499) (lf 12550840499)) (lf 1679437) (lf 136905372803303)) (node (node (lf 14832345243) (lf 3457353) (lf 14832345243) (lf 14832345243)) (node (lf 1116998273120764056) (lf 126456320278586) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 51132995510293) (lf 130307900350637)) (node (node (lf 88255274378863047984037892) (lf 3482023) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 128658162139236) (lf 8523341855) (lf 8523341855)) (lf 122060489179290) (lf 132507057856721)))) (node (node (node (node (lf 1204359) (lf 141303956185305) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 3539325) (lf 127005338443943) (lf 127005338443943)) (lf 11806208974138999439392) (lf 1008927827197264028)) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 14227767303) (lf 3288719399) (lf 3288719399)) (lf 127008023109831) (lf 9445746396616225063072)) (node (node (lf 88520954929289) (lf 3440943) (lf 88520954929289) (lf 88520954929289)) (node (lf 846777897163571348) (lf 123155503644696) (lf 846777897163571348) (lf 846777897163571348)) (lf 5436465223) (lf 9150666052579047833768)) (node (node (lf 10671579287) (lf 3473751) (lf 10671579287) (lf 10671579287)) (node (lf 855786745484361882) (lf 14631370824) (lf 855786745484361882) (lf 855786745484361882)) (lf 1540282755446259734) (lf 69826438291535))) (node (node (node (lf 1122439) (lf 1702429936700964922) (lf 1122439) (lf 1122439)) (node (lf 128104447402149) (lf 10201636888) (lf 128104447402149) (lf 128104447402149)) (lf 141300197695665) (lf 140202833862875)) (node (node (lf 46732801122323) (lf 3162383) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 16643981319) (lf 16040452263) (lf 16040452263)) (lf 128106595147973) (lf 130307766132933)) (node (node (lf 7969822190145161576584) (lf 3522871) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4362543145) (lf 125355600674856) (lf 4362543145) (lf 4362543145)) (lf 14966972615) (lf 129207851638955)) (node (node (lf 87046200935750735069642768) (lf 3539297) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 95509714830349899919622172) (lf 136353669906516) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 123709622509721) (lf 131407411994799))) (node (node (node (lf 9887797121271134814212) (lf 140754603065566) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 1785989) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530505150531) (lf 9371954918371161194654)) (node (node (lf 6641530511650192507012) (lf 3424537) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030849709) (lf 13422362641) (lf 132503030849709) (lf 132503030849709)) (lf 8560262138234951729288) (lf 128108608643271)) (node (node (lf 981871590655615122) (lf 3178821) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288703145) (lf 128654940913716) (lf 106115288703145) (lf 106115288703145)) (lf 123709085573321) (lf 62129722662957)) (node (node (lf 1351717) (lf 3195245) (lf 1351717) (lf 1351717)) (node (lf 35738356244527) (lf 16107913328) (lf 35738356244527) (lf 35738356244527)) (lf 9150593986187843240088) (lf 1657386792661942320))) (node (node (node (lf 1302663) (lf 1157564758855909600) (lf 1302663) (lf 1302663)) (node (lf 7315267629) (lf 17046741118) (lf 7315267629) (lf 7315267629)) (lf 8412670172896167501956) (lf 123710025179345)) (node (node (lf 118207768879251) (lf 3227941) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 16107044881) (lf 1482805) (lf 1482805)) (lf 7315529805) (lf 136904835915945)) (node (node (lf 12684861589) (lf 3195211) (lf 12684861589) (lf 12684861589)) (node (lf 4228341803) (lf 12483264570) (lf 4228341803) (lf 4228341803)) (lf 1531274456545656852) (lf 1080994218402152620)) (node (node (lf 125906229502117) (lf 3375481) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200686117051) (lf 139653278580836) (lf 140200686117051) (lf 140200686117051)) (lf 53332555767837) (lf 141303419314353)))) (node (node (node (node (lf 172037) (lf 140754200363224) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 3473791) (lf 1384489) (lf 1384489)) (lf 141300197744829) (lf 53332690001999)) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 1785863) (lf 4228243495) (lf 4228243495)) (lf 1035945575865442438) (lf 128658297356515)) (node (node (lf 119307280507017) (lf 3326257) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825524759) (lf 131951596797976) (lf 3825524759) (lf 3825524759)) (lf 6375989323) (lf 7315742763)) (node (node (lf 14966579351) (lf 3277149) (lf 14966579351) (lf 14966579351)) (node (lf 68723839311931) (lf 128656283091016) (lf 68723839311931) (lf 68723839311931)) (lf 122060287959238) (lf 110621361574202983892762670))) (node (node (node (lf 1122313) (lf 68726792364093) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 12080685108) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595545776) (lf 123710025162911)) (node (node (lf 46732801187861) (lf 3293455) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622121) (lf 17046683655) (lf 35737416622121) (lf 35737416622121)) (lf 119310502125705) (lf 1062977070778040484)) (node (node (lf 1270031589472165906) (lf 3211583) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 8120639529) (lf 136350717116456) (lf 8120639529) (lf 8120639529)) (lf 1712209) (lf 1062978719843958954)) (node (node (lf 106113677893785) (lf 3457381) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187741) (lf 123159664394326) (lf 106115557187741) (lf 106115557187741)) (lf 123709622493385) (lf 140203773452463))) (node (node (node (lf 1286277) (lf 1153061708313116862) (lf 1286277) (lf 1286277)) (node (lf 10994736881380318609451) (lf 15301910628) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55531042054213) (lf 53332690051153)) (node (node (lf 7822230220957885309060) (lf 3162395) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751766697) (lf 14362001425) (lf 106114751766697) (lf 106114751766697)) (lf 1486230763086635074) (lf 1071984270166999206)) (node (node (lf 4093911069) (lf 3162439) (lf 4093911069) (lf 4093911069)) (node (lf 136901614280873) (lf 139650057355316) (lf 136901614280873) (lf 136901614280873)) (lf 132505178579145) (lf 68726792429613)) (node (node (lf 29140078338083) (lf 3211631) (lf 29140078338083) (lf 29140078338083)) (node (lf 4362592287) (lf 125359358771296) (lf 4362592287) (lf 4362592287)) (lf 122610379350219) (lf 132507192107217))) (node (node (node (lf 1695903) (lf 1157561459784024256) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 10200743943) (lf 11879686315) (lf 11879686315)) (lf 47834058006599) (lf 123709890961617)) (node (node (lf 963853893275631750) (lf 3211559) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1387141674337476644) (lf 1015825) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14027432139) (lf 132506789388457)) (node (node (lf 1302559) (lf 3211601) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 117660629778496) (lf 105016045559963) (lf 105016045559963)) (lf 121510330671253) (lf 1957999)) (node (node (lf 1026919682631049348) (lf 3473785) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 140200551866527) (lf 15436054630) (lf 140200551866527) (lf 140200551866527)) (lf 68725718556701) (lf 8892402629997261095088)))) (node (node (node (node (lf 1220741) (lf 1153058409375531192) (lf 1220741) (lf 1220741)) (node (lf 26940786647049) (lf 1105925) (lf 26940786647049) (lf 26940786647049)) (lf 106115691323553) (lf 69825498701855)) (node (node (lf 12013723795) (lf 3260681) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 15301640199) (lf 11879702699) (lf 11879702699)) (lf 44535120453641) (lf 195720318328868)) (node (node (lf 119307280490633) (lf 3473717) (lf 119307280490633) (lf 119307280490633)) (node (lf 170428060712982) (lf 98967321215016) (lf 170428060712982) (lf 170428060712982)) (lf 100949364644900102929465414) (lf 131407546245323)) (node (node (lf 35736342749209) (lf 3318163) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221977645) (lf 139651399532616) (lf 35738221977645) (lf 35738221977645)) (lf 999917878962077846) (lf 132507192090799))) (node (node (node (lf 79791760605864921497911300) (lf 8523735103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 12885991488) (lf 101716705222793) (lf 101716705222793)) (lf 9445602263833815416992) (lf 140202699612375)) (node (node (lf 117108257235091) (lf 3178773) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695672361) (lf 11274616849) (lf 62125695672361) (lf 62125695672361)) (lf 128107668906181) (lf 1892455)) (node (node (lf 102814874558611) (lf 3375425) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524816023605) (lf 105565196386356) (lf 66524816023605) (lf 66524816023605)) (lf 62127843418185) (lf 68727060930667)) (node (node (lf 7084274890716363292816) (lf 3408231) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557138589) (lf 131955757547606) (lf 106115557138589) (lf 106115557138589)) (lf 119311307448473) (lf 9372022478413690945710))) (node (node (node (lf 1679517) (lf 141304358969537) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 15704563818) (lf 129205167055019) (lf 129205167055019)) (lf 117111747322053) (lf 1585320401457348688)) (node (node (lf 2080579607) (lf 3211553) (lf 2080579607) (lf 2080579607)) (node (lf 7084346957107568115856) (lf 15033171985) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129207314784459) (lf 132506789404901)) (node (node (lf 6241624093) (lf 3342663) (lf 6241624093) (lf 6241624093)) (node (lf 136902151184537) (lf 117660227125306) (lf 136902151184537) (lf 136902151184537)) (lf 8855378520966094717072) (lf 132507057873125)) (node (node (lf 55528357437477) (lf 3375473) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341807) (lf 136354475212896) (lf 4228341807) (lf 4228341807)) (lf 122060556427466) (lf 141303419363537))) (node (node (node (lf 139273) (lf 3219847) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 12080021511) (lf 11879686309) (lf 11879686309)) (lf 56630687883331) (lf 141302345474209)) (node (node (lf 18143619768341) (lf 3375401) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363464596172608667668) (lf 92369177608216) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432133) (lf 136905372803273)) (node (node (lf 2080595991) (lf 3391829) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 126456722931776) (lf 105015911276715) (lf 105015911276715)) (lf 118761551593620) (lf 69826572574823)) (node (node (lf 56627600613411) (lf 3219847) (lf 56627600613411) (lf 56627600613411)) (node (lf 1581121) (lf 15704490090) (lf 1581121) (lf 1581121)) (lf 123709890978005) (lf 1859763))))) (node (node (node (node (node (lf 548899) (lf 25233924152) (lf 548899) (lf 548899)) (node (lf 6912532515) (lf 3441021) (lf 6912532515) (lf 6912532515)) (node (lf 11806208975238779568176) (lf 16644014200) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 123709890928845)) (node (node (lf 1319057) (lf 3326211) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 12886007872) (lf 15906349229) (lf 15906349229)) (lf 118211393167559) (lf 9445746397716005191840)) (node (node (lf 10330428900450345582600) (lf 3522857) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916265447573) (lf 116558433779736) (lf 103916265447573) (lf 103916265447573)) (lf 15906611405) (lf 9150666052579048063144)) (node (node (lf 10805829783) (lf 3359063) (lf 10805829783) (lf 10805829783)) (node (lf 855787295844221082) (lf 139650862661696) (lf 855787295844221082) (lf 855787295844221082)) (lf 188022797295686) (lf 69826438324327))) (node (node (node (lf 188423) (lf 1040491) (lf 188423) (lf 188423)) (node (lf 10920724719606218129416) (lf 1089553) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 141300197728433) (lf 12913288357382309134366)) (node (node (lf 46730922074131) (lf 3260685) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226795) (lf 15704580202) (lf 12819226795) (lf 12819226795)) (lf 1477224663142137864) (lf 128108474425541)) (node (node (lf 7969714099905612644488) (lf 3424567) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3825639465) (lf 117659019165736) (lf 3825639465) (lf 3825639465)) (lf 13893198023) (lf 131407411962059)) (node (node (lf 53330676293661) (lf 3473761) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570810925) (lf 126458065109076) (lf 68723570810925) (lf 68723570810925)) (lf 119311441764505) (lf 140203907735727))) (node (node (node (lf 368645) (lf 141304358887615) (lf 368645) (lf 368645)) (node (lf 8560081976655523119240) (lf 14362001413) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734143692867) (lf 140202699579551)) (node (node (lf 117108525703317) (lf 3277079) (lf 117108525703317) (lf 117108525703317)) (node (lf 91882494649641645491191824) (lf 12483436602) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8560262142083443769540) (lf 1612349146650951718)) (node (node (lf 120409073901723) (lf 3522881) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524816023593) (lf 123157382692916) (lf 66524816023593) (lf 66524816023593)) (lf 101553901350691461298487312) (lf 59930565189677)) (node (node (lf 2617548835) (lf 3391851) (lf 2617548835) (lf 2617548835)) (node (lf 864795044384964764) (lf 15302606948) (lf 864795044384964764) (lf 864795044384964764)) (lf 136903761928345) (lf 62129722499121))) (node (node (node (lf 1302673) (lf 141303956250817) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 1015813) (lf 3288703019) (lf 3288703019)) (lf 1026932878649892996) (lf 123710025212121)) (node (node (lf 5838725143) (lf 3522851) (lf 5838725143) (lf 5838725143)) (node (lf 12148170899) (lf 15436226662) (lf 12148170899) (lf 12148170899)) (lf 5167996997) (lf 132506789404873)) (node (node (lf 10805813397) (lf 3490121) (lf 10805813397) (lf 10805813397)) (node (lf 1116998273120665752) (lf 128655343566906) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 186923151433796) (lf 132507057823949)) (node (node (lf 99517413531813) (lf 3506545) (lf 99517413531813) (lf 99517413531813)) (node (lf 96114251527134608856825886) (lf 131956697071716) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1810525) (lf 132507057856689)))) (node (node (node (node (lf 9798992004) (lf 141303956185273) (lf 9798992004) (lf 9798992004)) (node (lf 95668787273862) (lf 3359103) (lf 95668787273862) (lf 95668787273862)) (lf 106115691421881) (lf 995415378645057692)) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 14228185172) (lf 4228259887) (lf 4228259887)) (lf 963883583378350214) (lf 15504023779)) (node (node (lf 101715631349911) (lf 3178801) (lf 101715631349911) (lf 101715631349911)) (node (lf 828761849185206420) (lf 125354526933016) (lf 828761849185206420) (lf 828761849185206420)) (lf 6376005711) (lf 9150666052578913616040)) (node (node (lf 12819095707) (lf 3490135) (lf 12819095707) (lf 12819095707)) (node (lf 1548349) (lf 123158724870216) (lf 1548349) (lf 1548349)) (lf 122610110881991) (lf 69826438291503))) (node (node (node (lf 1237127) (lf 8389501021) (lf 1237127) (lf 1237127)) (node (lf 101716168335497) (lf 11274616837) (lf 101716168335497) (lf 101716168335497)) (lf 141300197695649) (lf 123710025195679)) (node (node (lf 29139004497941) (lf 3211535) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040583343) (lf 16644104312) (lf 16040583343) (lf 16040583343)) (lf 110514274869385) (lf 130307766132901)) (node (node (lf 7969822190145161560200) (lf 3391803) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362543129) (lf 126455112319016) (lf 4362543129) (lf 4362543129)) (lf 16040714439) (lf 1071986469458690250)) (node (node (lf 106113677910169) (lf 3375461) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714816837451367415836) (lf 14228095060) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 136903762043081) (lf 140203773485263))) (node (node (node (lf 1286289) (lf 140754603065534) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 15033171973) (lf 1400875) (lf 1400875)) (lf 55531042021443) (lf 9371954918370892693662)) (node (node (lf 7822122132367603810436) (lf 3473689) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783081) (lf 13422960712) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769480) (lf 127008828350631)) (node (node (lf 981886983952629915) (lf 3195205) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115288703129) (lf 131953475846196) (lf 106115288703129) (lf 106115288703129)) (lf 132505178595529) (lf 68727060930637)) (node (node (lf 24741763391523) (lf 3309933) (lf 24741763391523) (lf 24741763391523)) (node (lf 35738356244511) (lf 16644784248) (lf 35738356244511) (lf 35738356244511)) (lf 9150562459341049888920) (lf 1657386792527724592))) (node (node (node (lf 1433735) (lf 1157564758855909568) (lf 1433735) (lf 1433735)) (node (lf 4094009381) (lf 1187847) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 141302345490649)) (node (node (lf 118208171548823) (lf 3309861) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538930286629) (lf 16107315312) (lf 33538930286629) (lf 33538930286629)) (lf 6241755205) (lf 128108608430249)) (node (node (lf 14832345237) (lf 3342667) (lf 14832345237) (lf 14832345237)) (node (lf 11584834534455803985946) (lf 139650460008506) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 121510599237829) (lf 1080994218401956012)) (node (node (lf 810742502202318980) (lf 3408249) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 140200686117039) (lf 128658296356966) (lf 140200686117039) (lf 140200686117039)) (lf 68725987057741) (lf 132506789224625)))) (node (node (node (node (lf 303109) (lf 140754200363192) (lf 303109) (lf 303109)) (node (lf 26940786663461) (lf 3506559) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389105) (lf 69825498701911)) (node (node (lf 10403094675) (lf 3178761) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 1785991) (lf 7449468967) (lf 7449468967)) (lf 1646665) (lf 1876069)) (node (node (lf 119309428007063) (lf 3375413) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228177943) (lf 136349643374616) (lf 4228177943) (lf 4228177943)) (lf 6375989319) (lf 7449960491)) (node (node (lf 14966841503) (lf 3162463) (lf 14966841503) (lf 14966841503)) (node (lf 33539064504365) (lf 131954818023496) (lf 33539064504365) (lf 33539064504365)) (lf 999917878962077846) (lf 132507192090855))) (node (node (node (lf 40134926082057) (lf 1711436585126035516) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289445) (lf 12482723845) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595545760) (lf 140202833862863)) (node (node (lf 83417800140907063963435012) (lf 3326223) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695688745) (lf 17046757502) (lf 62125695688745) (lf 62125695688745)) (lf 128106595147913) (lf 1044961022799544484)) (node (node (lf 1270046982769180699) (lf 3277119) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8120639513) (lf 11275305000) (lf 8120639513) (lf 8120639513)) (lf 53331750412361) (lf 1071985919098699946)) (node (node (lf 123705863938201) (lf 3506533) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399665325) (lf 125358687682646) (lf 103916399665325) (lf 103916399665325)) (lf 136904298930389) (lf 8855513644349823500462))) (node (node (node (lf 1417349) (lf 140203706269886) (lf 1417349) (lf 1417349)) (node (lf 102816082665643) (lf 15435874309) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 53332690051105)) (node (node (lf 1237015) (lf 3195163) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 14362484822) (lf 132503030833321) (lf 132503030833321)) (lf 1486246156383649867) (lf 1044962122311188646)) (node (node (lf 6241394717) (lf 3211591) (lf 6241394717) (lf 6241394717)) (node (lf 136901614280857) (lf 105565599039546) (lf 136901614280857) (lf 136901614280857)) (lf 132506252353741) (lf 110016382146554406048989228)) (node (node (lf 55528357404707) (lf 3285391) (lf 55528357404707) (lf 55528357404707)) (node (lf 8523358271) (lf 126458870415456) (lf 8523358271) (lf 8523358271)) (lf 122610379350171) (lf 141303419363561))) (node (node (node (lf 1695919) (lf 3162371) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 10201653272) (lf 11611234469) (lf 11611234469)) (lf 56630151028807) (lf 141302345474265)) (node (node (lf 963857191877664902) (lf 3227943) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1387141674337476628) (lf 1187964) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 13758980293) (lf 136904835899593)) (node (node (lf 2214846487) (lf 3244369) (lf 2214846487) (lf 2214846487)) (node (lf 103916399648939) (lf 14631305280) (lf 103916399648939) (lf 103916399648939)) (lf 120960776315076) (lf 62129856929895)) (node (node (lf 1368103) (lf 3506553) (lf 1368103) (lf 1368103)) (node (lf 864796144299262110) (lf 139653412798566) (lf 864796144299262110) (lf 864796144299262110)) (lf 12839366271999003951132) (lf 9445818464107209818288)))) (node (node (node (node (lf 1351813) (lf 1153058409375531192) (lf 1351813) (lf 1351813)) (node (lf 89462576903014139050622984) (lf 1089543) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197744817) (lf 69825364418639)) (node (node (lf 12013756563) (lf 3326217) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 15301927012) (lf 11879702695) (lf 11879702695)) (lf 1477224663142154308) (lf 195719848296484)) (node (node (lf 119309428007061) (lf 3506485) (lf 119309428007061) (lf 119309428007061)) (node (lf 1396149973103722518) (lf 102265856147496) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 14027448523) (lf 131407546245291)) (node (node (lf 53328528793625) (lf 3342687) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221977629) (lf 117661971955796) (lf 35738221977629) (lf 35738221977629)) (lf 122060220711062) (lf 140203907735783))) (node (node (node (lf 110512261243017) (lf 8523604031) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289417) (lf 13422362629) (lf 128104984289417) (lf 128104984289417)) (lf 4765294659) (lf 122610245099679)) (node (node (lf 99516339626131) (lf 3195157) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446957) (lf 11275477032) (lf 62126769446957) (lf 62126769446957)) (lf 119310502109321) (lf 61029808136231)) (node (node (lf 120407060603027) (lf 3408193) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339638497305) (lf 109963242962996) (lf 31339638497305) (lf 31339638497305)) (lf 62128917192781) (lf 62129722712141)) (node (node (lf 8264866511433774596240) (lf 3424615) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 864795044787683500) (lf 136353804124246) (lf 864795044787683500) (lf 864795044787683500)) (lf 136903762026649) (lf 1974385))) (node (node (node (lf 1679533) (lf 141304358904033) (lf 1679533) (lf 1679533)) (node (lf 102266259734699) (lf 16107044869) (lf 102266259734699) (lf 102266259734699)) (lf 125907840344261) (lf 1585320401457348640)) (node (node (lf 47830836387863) (lf 3244321) (lf 47830836387863) (lf 47830836387863)) (node (lf 8855234388183685070992) (lf 15033573472) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129207314800843) (lf 136904835916005)) (node (node (lf 10805813403) (lf 3375433) (lf 10805813403) (lf 10805813403)) (node (lf 136901614182553) (lf 14631256122) (lf 136901614182553) (lf 136901614182553)) (lf 8855446076609906966672) (lf 132507057873101)) (node (node (lf 55528894308389) (lf 3408241) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341791) (lf 15033401440) (lf 4228341791) (lf 4228341791)) (lf 122060556427418) (lf 141303419363505))) (node (node (node (lf 270353) (lf 3227907) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 12080701492) (lf 12685025453) (lf 12685025453)) (lf 56630687948871) (lf 123709622460577)) (node (node (lf 18143619768329) (lf 3408169) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916265447603) (lf 98966247473176) (lf 103916265447603) (lf 103916265447603)) (lf 14832771277) (lf 136905372803241)) (node (node (lf 4228112407) (lf 3424597) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276699) (lf 128655746220096) (lf 105015911276699) (lf 105015911276699)) (lf 120960574849172) (lf 62129856897103)) (node (node (lf 3154452519) (lf 3309947) (lf 3154452519) (lf 3154452519)) (node (lf 35738356260913) (lf 139653681234026) (lf 35738356260913) (lf 35738356260913)) (lf 123709890977997) (lf 1851570))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x222c448891f19b2356e4b088ff0032005c0098d710446129c51785411ab5373632d84a69adf20542cd846f0032004c4818965094628fc6b78d469b9715042534dc98c26198a6e3cdab1b7537160a4838c9b871d9c03049079126241a480c9f31201370600c8017002a0c8c1998329065e28bc5198a3b1a1a363440b85a50b5e1be45218a3f14a636fe6888ca49b7b186c4214dbb8032005c34f4db988c21aca6dbc7670ff536d660d891a9b671df43604db188f21b126d7cd57148536b63be86c29b57360c47f4da98c8a369e3d9884c9b4b1a3c6d1c48b0da5368600b80150026041c17e8d9f9b16232a6cec2ab00f1366e4bf86651b3322344d24d978dca20526cac46f0d81364e6c5893e9b2323444488d8f93ee201a498c9310759351e00b80130e06351a6c6c3511031362e502891899b3005c00a8cd89ae300640098d71094e36262a08a5e9b0f18a42cc4959802e00544ac88189adf16bc6b74d8592c2360e50289b09b0327dc6bfc9ab11a135f631988509af71bf440a4d79924635de508893c9adf20546588d6e9aeb22344f848d5921e27ec46a4d7393e227cc4a04d718dca1bfc6b6cd6d14ad35be52b87031adb080c5174d6b928235a644689f11009359e3818d009acb065c1fc4d638c8a01e26b0c2e5070d235e4fe88d69abf005c0098203044e295c16086e514bd35763a4869c9ab71bfc52f4d5985b610ea6abc019002a15aa6aac7a50aa21fda6a9c9f51aa331e43614d4f8ad6290a6a6c88f1205352e31d8d4989be17926a3c223145d35163768d4386b6205a6a0c5eb0ad934fe3cf884e9a7b27bc69dca05140534e62d58d3790d2205269ac5a5103534ce2d288189a53248c44a8d289a630d4440b4d2f986a245a696c3ed184534ae2d086330b31335e00b801319ae088a694c8fd0445349e31f859e9a4b32ec51f4cd399a6248a42ac2db08791b465128a1d0da2191432380788da3289450e859f091a1b4403c83f110a9348e65c82f49a43128c51f4d1f8bfa177a490c893124134761ad82db0495346e2d58cb49a3315ac4be888b1a2f27bc4034d15901227bc502891905f1344e44889829a2315ac687c9b513ca2602686c85d19b9342e17c8d099306341e4d5891e9a0b2584681ca0512f934061aa881a99ff1a7c67ecc67123933ee283860c99f3168467bc5990c52292a67aca11141d32de00c8013196e28fc40489f5111e2594251846f0dae1a3c679cceb14a533c64058cef8d8233b665389ec99d7006400b869f19d332044044ce793e233964f989e099c718f42cf4ce192ca27944fa4cdf90b633765358cdb9042299a47bc9eb11ed33664ac881699af332c4814cd580ca142c03c4cd3912a27b44044cd1802e005417c4ccf891632ea666c46109a125661a882f91465220636f88148003288c00c80130002286c03288b111022564405848513ee128c4b3c89112cd332e4478cc993ea202a65bc019002a32dc24589ef1976222c521897d0ad5331e2dd8814998b11fc2c3851b0d81330e1a88867102d33064588cbf93d6256265bccb1196d32f623c84a29977168c2cd4cb9901231fe63f8918996700640098cb2996f202c5314cb590ca2052659c4a30a1a129a658c48b0b5e166a657c39b05e932b6193820305f232ae3628ca9922e329e50889ba994b115434f4ca390b6171440c4ca18e9e1d440264c9f8776018264ec5a50b31326e35b86b50a0a1da40304c998d6e1ad42828464992b14bc64a4c978f6a14bc03c4c95855e01e2649c8591099324627d827b00c12a6e54d8c8f97b232364118bde99171ddc5eb4c8989f6178a643c3790bbd321612b838899070fd41f98078990326c463fca0513dd31f607380e518ed31ee4948c7993ca270263bc2070412307e60f800898eb21e407388ad00c931ce0508c6f814615a254dca9b17bd314e1fa864710ad311e05182f89537311c629825d04b62b7c54d8a5110422f845e284df09ba003c03c806118de052417483f502e20e1a638c387032e177a637cc5304ba2b7c54d8a5110422f845e28c5b001e31b60a485de98d7316c42b4c6987d60e1a633c88f13693196070831a98c711542b34c6184060c6262ec5890ad2315662a8986988f311c62e4c5f8a0e1cba62ecc5d0bca2f12391c7230ffd3176629825d178a2b7c54d8c4b18b7190c320807898b3222c48c82f698af1a4c3ff4c55912a25ea61dc00903c230ea629cc4b18aa311c62987fd071a2b7c54d83f507e601e45e286410bc931566238c530ffa0e3456f8a9b18922f841fa83f300f2137c5e24c5395362b7c6248be118aa311439b8c4714a22f1426f807907e6314a62acc4917c2311c54d8a5107ea314e1c68c5185d2003a627c7310e6e0a1c27d8060988f311c626ca511536003a625cbe1189320845ef4c4782922f12622c7b10f5e01e2621c8af1883013443ec87d114530fe3bb86c290ef21dc0044c3d801230ee026887713f6228261cc809063230de4f68c359422248a616cc2d115930ce2c38c31930e30be44a89ed100530b64fd89729857225423c8c2993761b02613c4df184b19042ee4c2385ca0ec41c34c218916165260fc06510f627f44574c1d915e019260dc88d140d306626784cd09fa157a60bc0c90af930561988806982703241874c11981a303c19a833103d62c82607c3230616303619583311679) (ReplayFast.packedGroup 6 0x3812703cd5712fa222c4f78c14862b087c18a8e059486006400a8e038ad638064be8de3911637464f78802862b0c5410f8dd1062a087c6f18df89bff284c6fbcd751005378e10f8803043e0c541988a3b000228ac6fb85bd147e16e452780d713ea223c4b28ddb14be21846f14dfd8032004c6f94dfb93ca25926fbc21f062a37dc6fcc32b146537b66f68d5e9bef0c8c10f80011456035c5128011019204a42be857b02d6140c03081e7062610a41988a3a9be7128c6f6c965111e377e4fa88029ba30cd45174cf399ae28ca18ac21f062a336e6ac8a3299af356410f4315843e00045158019002a0c5440389ef13ea222c447897d12ca15ac52185a70b7a291c51f8d5f19ad0c5610f80011456035c5128a1d00320054008880713de27c44fa888b111a223c4be89a512ca15ac52180c9062a291c66d8a6b1ba204ac094819b0afa33cc51f80451abe295c2bd85e70a0619f40b58a4f00c2376c33281e714be14d4189879f05ae0a1c37487f499e7087c2308cf29ba3087c0008a2b06a628bc6eb8cd794ae299c4128823146e296c335c2e518ad0c5600c8015043e201c4f7888b12fa15ac52189f1111a26940008a2b19ae19ac1a98a2f1bae0c5452b4dc7802e004c1a78353147628bc11382230582080c52f86dd14ad362623786da99af000451580c901ae289450e80110b3616642be857b095a14b428186690922119c3718cd7008a0d3c093816b1bd9357e00c80131979356e4038d571a1b340c4f7466b800228ac06b80c9025215ec2cc819b0bce19ac3098cdf8cbe293a66bc0011456035c5128a1d00220324095857d0b3612bc0224a0f8032005c5078cb78d3e294a507c4610af90c5610f80d719ae07dc65b421f800228ac531821f06460c5440b8df310310c56531821f1a1a28ec18a832514650c565318d0d1476087c1918a0f101a337c18a8a4699bf298c10f8d0d14760c8c507880d1ab628fc66f8a4f003200540098dc7148636242b54d5b9ace0cb4517421f94c60004515821f002e00546ad8df31ada28cc17c89191116206447f835d06be28ec6af8a2e9adb0d5c40c4d5b8032005c00a8d2114660be448f8891102a260c6b64d2186ae205a10fca631a1a28ec00c8017002a087c6908a3305f224646e8891c9a43298c6868a3b043e377c407880d19be293c0008a2b01ae289450e8019002a0044690856b148603240958d5b0089377e00c801712fa26046e8c88b111e23fc4da8dd10d3e297c52986f91bbe28ba6e3ca63000228ac06b8a251b8e378e6f18a6a843f087c5074d6d8b7e353a507ca631a1a28ec0008a2b0032005440d85bf0b8e17142d98a43147e293c523856b12f622544c38a0f1ada29ac1eb88270c2e296c2c3884308de11e43ba8a571beb1a4c3694d6d803200540008a2b14c616fc521856b12fa222c4b085b3148e171452785c7147e004c42c8a6714be35b42a085850941087e5318d0d147600045158017002a0d5c1af8a33145e0be448c888b11fe24fc10f8cdc9be7006400985bf0b8e17145218a3f149e36246ab4df1912a261c2c34315862a0cb451786f90dda359c5298a57147e11e46dd8d470d8936264be89811116223c4b089b51b12129a6f7c7991925357e00b80131abd37b60c581c09bbb281447f421f802e004c42c8a5f0582087c18b8ddd080d36266e88d889bd733f417e498b93e6262a6f4cc550b0d379e50889869adb16fc2e38a43147e355c2f5854112fe366432e4d5b8df2359c5298a3f1b76360c6ad4d219ace1bac6b68d209abf357c1114ddf802e004c6ef4de585060c3a6efc2c1044d351e65389ae9a431bdc6908d469ba31bc46e84dc786ae328c2d980c9193a04a42bd864702d60702690cdc714a5000607080008d431a8452949379166275c49b4cf988f21b024acc6910ffd00064ac8a63066e2564531880701ae25645318015002627dc44888d1020e05dc4038a471bbe28ec07d8019002e005400989ef13ea27dc445888f112224644be896511a20be42b581071466290c67c8a4f1bc629ac6f28a57000234844308a5e9bcb375c6758a2f14a60d340f58dd9146e20945334de3943a00444148a3714960b940078de1818605240504ddf900e006400a801313de27dc445889112fa23442b58107148606a467c8a4e9bbb0e845334d59802e005468a4d258aea0c42368c34d1ab1000652389650336289450e801114ae348452f8ccf147e00040218a2f069a0b6c374843b04960fbc368400192ca32cc66b81ff000134866ed8d211a4921561a68854932f27ec4cb4ddb8032004c6e54d218032004c237848b1a41350600c80151a81376617283b10615375e1018cd69bab0d3416d8432916f1a3c36a4889933e22160328889116d188e45988851336188a4acc0e112b1374e2a086629b8326ec508895e9adf1ff4398495981ae291c6e0895899b305242f2495992b2293c2d58cf692b3374c00c8015002625642d285af148628fc2b5897d1116232c08381a919b228ea4accdd3002a004c6ea8107035228ec4ac8d6f123937564678d6f911e35ba6e9cd0d1476374c66f8a4e9ba7287400c8017002a004c00881a9020e232c466888b111a24644be89a505f215ac5198a430b4a3274309865f0bce15ec061800e9ba336ec5294dcf8bd6299a6cdcd9b0ad935c64be8a05134533666ab897d1306)) (q (ReplayFast.packedGroup 6 0x2b3c01b8ea518c62b8a752c6df0de22b9c57782031d470b041124ea1811602143758ae70406159c36284451d3f11bc2644e9b80a6013c3084e9981c206a42c48987112a268432f4e9581663a542b44c5d80a6013c30880d715a62b5c30985e7010e021474c8ac31d3e2bcc2c48c5d130e028c0598895157627b474d4e9f95a6179c30986691d322b0c06b8ad71d3e2aec0598c5c9d3f035c56b8087010a019c53980f9012a026c04e812f06460d7c1ae8abf15963a7c4958891131e162274fc06900a20c7418d820307920f5c1e58ae715f62b1c427838d1d3b1ea41304e99810e02140338a731d323a7457980f706ae04ba74ec0d715ae021c042806714e616244c3889513da03dc74dcdf9025d3a6606b8ad70146317274bcde713d93a56744897a9d2722544c385889d173a2c17b4e9185821f2a747c62d0d113a363ba86c09d17379c48b4e89912a261c743c0e10b113a163098e838eea2132740ce0d194939fe1aa88169cfb067c3314e7b9c1a1a7273cc80b19021a72714ce2915d539de27185e49ceb0d244044e739b8e115468849478d2a1ffa449c893128d39c627185e29cdf281c736c88d13661a72735c7751cd3080c3614c1b983626ca733c5410f9139962a087ce9cc7114c34d4e61889211c42514e5f8432040a72ec0e11cb70f2c18d4e5984061b1272bc5eb15bd39561e58e53901230de61b831a9ca306a4727c80b13e222341e5894108111d163a284570d3539364918a111191392e2f58af69c930e3c1854ce599ca2332723c73b0d3539162c5849b0205390e0d180af0201390600488f510f727f443d4e3f8eea1f146e488569c7b069c621cc4300c938ee19b831c9c7303842c54e378116022402980510f3e1dc43fa4e3584de09a42064e3381c20c72718cdc1093d38be23c85411c5b1f244ee8c29942230a2715c3d501ce0c6a712ce2515d538a64138afa9c4f06841ea840a9c4b208c57b4e2386aa0932710c74315ed387e05782f69c3b02cc2b54c2f985e26ea70dc1a90cc538661e483189c2f0e442044e15867a384e1c882f49c231cec6e34e0795ae37f631e8ada914322840264df9864620226f6c6130d11378e0ef8ca49bb70cac4034dd787da10e26e7c0b30ad1371e22a869a9b6f383434d4daf8686201a6b4cd110d3521e63168ada90ef21e443b4d5f88f2161a6adc8030166356668c89f69a9f282c68ccd130ad133ae6b48a0699bb02cc17b4cdb9bc6280a66bc4550d36343c2b34ccb99fa1a724b5c9fb12d50f0627b846a877f0f0402d83be996f155c6db4cb3813a03ca63ac50109fa1aca527c50308c928fe281846a945f1e8c3fc4a238d1e1ada50dc33f006e041a507cbc30b4a2ec24b2c5990962167a481c7a50a9e1fe210fc359037604b2023c21f196e28bc19a8046862b170c34542c789121b4a023c21f19b6087c66580011456087c5078a47196e28bc6758a3f1ab6290c06b8011143a2894022831514760d3c064812b0b72293c0238a23002e004c50d890312ca088c1138cb31bb60a341638c75121d283e10f8a0f147e200c0008a2b01ae006400a80131a9d283e10f8cb7145e0cd466b821e8d43377448c4315800228ac0088a1d144a32dc507804501ae087c5178a3f1ab2291c1a38d5b1486346451980c9062a04940cd8017002620244fa888f1206089c1608a5f00322594251846f1abe295c11181f713e222344a0831719ba102436d838f0ffa0c3218ac21f062a32dc5178a0f147e35645238d191466005c1a38013101227d44478903044e0b0452f801912ca128c23784a70a6a357c52b82b3044607dc4f7888b136200045158cdd0db21fdc6e386a09ab3087c65b8a2f141e28fc1a380011456035c00c80150026202c6a7c9ef13ea222c447897d12ca128c2378d4f0b4e166a507ccb7145e087c5078a331a330d1c6ac4ceb843e00045158ceb1ab6294c521846119e716f460b4cd781ae006400a8cd714ae333c68c8a4299bf1b9c36a4a0f843e32dc5178347000228ac7038a430b7a032440489ef111626c45074cdd8f3e337266bc21f196e375c5174cb7996e087c6fc8cb70646335c51f8cf3148e0c546d78a3b043e00045158019002e004c6f688031bfa295c4f789f113ea1614445888d111e25f44d889a512ca355c2538a430a6a03246e78cde9b5f32dc198821e996f087c66d8cd7147e087c6798a47062a00045158019002e004c1a98cb71476356c52180c9101227bc4fa888b111e26c44b28d5f094e295c29a8daf1b9f16e45278ddb14be0b6c37487fb1b9e1a826d7c21f0032004c40589ef13e227d4445888d111e25f44d28965094616146d78cdf800228ac1a980d7019204a42bd819b0376179c66f4cb7800228ac1a9821f1c0e290c0648019002e201c4f7888b136232dc6e7ca1d002207ac1878cf785ce003a679c001145633cc2d68a4f0b4e290c10f8019002a200c4f7888b12fa373c2b64cf381ae33dc10f8e1114660cac6798e11843e006400a8e111c06290a708ce11000228ac06b8a2500220324094857b0afa16640b58503031601840e081e707760c4a708c21f000228ac191835319b5383e19e88069c1b32044014e0b86563562702c2ad0495335e7028a33043e0cac66b4e0985461fc2702c21f000228ac70485bd1c091a8639c86a09c13087c0008a2b06a600fc06b812b0192) (ReplayFast.packedGroup 6 0x33ac78cc7fd0cce179c5398a2910462bac007869102922b8c2f287490e5a20dc1c7838a912b29cc5148ef2911729cc5148ef30c1e0fb456588470792199c4458c9315e60cc44028af715960cc402780530c223c044f6889512461ff43338a7300a2013c514800f02921794396838b078e030c68c80a091171ff402780530c222b7c57b8acb0cce179c539805114522bbc43a8f01001e1a440a48ae30bca1d24396838b071e0f1c41b8f0514062aec445832f035224fc2044f15829239da77fc4c9159d3bee222869a9de731443ff4ee98f32215a446c88d0146246c17b4ea58e761a7269ecd3d106d346606b831a8e4729cc5148c508c1f29cc5148c511a32199c0358053009e215c77d87230c1d37763a4869a9a33199c0358053009e183442b872398ba05242f2838d0e56138a333cf150cce3ba4579872315de3a847798ad70c26179c03580671d4a19a4424884515be192c2ea85d71596377477f89a1112a261c68c8f05810e02141ab85bf1dd93bfe04380850cba197c2a081a9159e2aec2dd83571dd937765658af70116021c0428051009e2b0c1e383a1064a37747828a011406281c44a888b111a261c4d1891b0cba197c17b85410352028c5678abb0b76133c093846f01ae1632752cef315ae3c545658ee915e6199c30985e71d4a3c6440a4ea58bce184c3338ef315ae2bdc7748af31d423c54565872315de01a45398051145237745618ea5071e0e5456382e51dfe222c4d88adb0bae1ffc1c582610d22003c57180c30e920c44791c1cd0d393c7e3a48ae29dff3c545658ee915e61c8c57786670c26179c4d18eff0cba197c2a081a9159e2aec2dd8d6c9d4b37745618f1f157e0cb41608f231406222c49f89df080e0f2442787751d4a1f2a791c8371d4b1d247528ae29bbb0e841928f1f157e0b046ee82f5122e246444a888b130e23fc49f8221080e3c8618b85889e3f1be4376870315c62b9c567874908f220dc6f88a009bbb077c6ee8ae3159e1b7c5738f1d840611e42c38f1b931a223e44789c10d89377637586f715ce2b8c101874903be20dc1108ddd14053a9678c8815103235b437b86f906462aec5678abf1d0e00dc4c889071d493c662df85b715763a6456f4f159d422bdc7878ef315ae3a847748af310ba1c8c5778089010e0144027843b08720c8c1a8835b06ba0e3c1e28ac3157e2aec42780e10eea3c545008a03140e2254445888d1246277c48d831d05ea080c0e681df042e2b9c57187cb0dbe1a3c39c86b49e2b0e3c3918aef15ee179c41b88230e721d245758adb15c61a442ea87ff06ee1cd277ec6131d0d3ba677e85e7100627b444a89870e462bbc3098adf1d9a2b3c7798ad70cce184c0458087010a16242c38e8701ae11bc55d85bd1dd2049a784c0d70b111c8e57b8ea11de62b5c33386130bce01ac0338a7314521c8c3348849108a21644308adf0c962bcc56585d50bae3a9c55d8331100e27b44f788951116261c5018f090192209456382e5001e162406b80a09e132bdc5658051009e2b0c1e383a11e0b20dc41188250e722bac563872f0ffa0e1a391c5e71de62b5c7508f0515962bdc04580891e2a2bcc78c87f7100627bc4458a031e120e3c1d0839510462b0c5638aeb15b60b942eb872307153c667818af69e2b2bdc7818f149e2f379c4d04f15811602243fc86e50dfe1bf45738abf159e080c1968479109e1b14789c3c91e232704447892906313c1657b8f051e1f0fb4786c825158d3c1657b8089010e10ec21c8323071e3c245008f05112a2bcc491835b06ba213c55f8abb0f3e03845738f0b84060c72784c08b011220dc41187391e0f2bac3cc87f69e0b0c8c6754f038f323c064118aea9dff3bec56f4efd8cce3bee2fe8ada9df3329c5004ef79422277277ac7bb0e5d3bce6fe8ea09de3208457d4eef810e0214191832b066e2b0c55d85a71ddb03240974eeb9a76268a774c57509913b9e3bb86c09dcb0f244274ed981463b62448c89113513b8e3e58ee18eea213a76fc0c306213b761b3830e9db70d8c06483669db311142be4ed783be1a7276ac5b31ad93b4e1eb88429da31ce434d4ecf8d82329c4bd4cc199820192766cec51b3336644014ecb8b5e206a764c0b305f13b1e3818e69157d3b162a0865c924f27cc4934ec394263b064f989be9d7f077c17a8cfd19493af60598d589d771a4c39746678cce014c02786110c52183a333c06b00ce3aec333864e9d77014c02786110c5a183a75cc1530cbd3ade10386c29d6b11e4759c5410b0e261c44a89a10cb93ac64c188919cca22444f34eaf931e26ac4954ead823e045c0504eab92fa222c4d1865e98ab11e422a858718aa159a754c08b010a01ac53980531452125423584ca98bb29cc514800e8ccf199c62e4d199d0e2aea62ecad315ae34645798c5d0c26179c7548abb1d130cdc4038e8913d93aa60438085025a049c19180a31ab335644034ea7869206a4403865f1b3336644f84d1980a6013c68c86690c21346668c88189d432bec74dc82115ed346662e8ad715a6184c2f38087010a0c8c74d86691d422b0c7538abb024e0d7c0518abf102a2b4c56b8ea915c6077c17c8d19123d3aa637b86df159e2b9c23c8de99bd215a2753cea11d2a2b0a750c32306ae0d541a88abb157e2b2c0708589130e263444a888f11fa25ec4e088151d42))) (q (q (ReplayFast.packedGroup 6 0x27b27eacd3b13bd3f4e22f86b29fa30e341c28163189d3f3e191832b16820ec42194fcb964a08345d3880b13ea27944e081f71f9636b45d84fcb964a08345d3880b13ea27944e081f71f9636c45cf4fcd80ca3e0c44b4fcb855a0aac7e4c8571b8718f45d0476d8ed2370a3b5c76b00be1db27e3ca8f15a620dc41288230bce2e845ad8ba90bbe051c6224fc58e921f243e5869d0a7209a41618fc380ca3e0c4874fc196e62ebc4308bab0eea2e245688a8d1f822c9437786fb174e2e943a4869d0d361b043e487cb087e143413482c30902243c4aac9fb12a93f063ba8203174e1b845d287490f963efe10b869c9f7b064c0cb8c9c9aef35dc4c34fbb88f2200c74b858c9f73123c290852f0fe93ede30a86630a1a161a7dac5410eee1cf43e44fb3900a33b667686c49f632d9c1ca8b7e993332647d7c0210d6d3eb6280855a9f570cb47d4c3cb06313e9e37f8e7e9f4b126432e4fa39f3a1a6a781c2031e0536760188d9c9f431e9c7cfc3f3109d3e7622a8b8c9f370074010857c9f332a5c03c4f978de21aea7cac5a50af53e4e1938f8c9f2326e449082f69f1f0c947c64c8380f2320c32388509f1b077c7c08ed69f172abc03c4f898326167a7c3cdab04453e165e5882b16bd3e0e4fd88ac9f0333f417a4f7f88f23dea7becbcf0b762e327bdc6c11a8e1a6a7b9c01d004215fa7b8c857109a0fb443a49d393f6274a7b4c1db073a0bd27a0c5671a1e1a7a78cc37f02953c4610183271e073c443634eff88aa127c68285669de71d3434e4ccd8c2e3b4a539c77d1da526d642c88148c1f183c577866715ee208457d8f031925183e7b98ae70cce01a4033860f0eea1df47b88f7a92fb0b043e7460f8c1e3dcc573897d159e11e4539497d8c1e3dcc5738af712fa26d42c18ccd1e822b8c3a48a731de6111434d89af142226ec7634a739ee62b9c36089bd140a280c5394ef38116021423784791dfd29ce57b8adb145229cc4128ac71e323bca4dacf7315ce25f42dd8acf0c1e11e456d85fd15be15042df8abb0cce01a403385e7136a3da436087750efa3dc67b88afa9ed311e47be49b59376270450889e51342257c4c684a50b1603fc332497d95ee183c7b98ae70cce022c043804f00a6179c56986111ed21a2c2e285c115762b3c23c897d15de26d47bec6c11ef71dd43be884d15f526d64e089e5131a38e24becae708f225f4571808b01121bc43fd875d1e0125f6045808908aa159c4bd897d1302284450289e5137625844da86c109463d343ba803715de2afc37f87f8936727cc22289b30d353dce57b8e250cce01a4033882115f61ea47b94f719ee2215a666c5bb199925fe4f9897e9ef30e0c3ff4f778f5221327b5cd0f0d3538de4f989b29c5338dc71449838ace260c4d5891f05e923364f988cc9d37077c656460f9d36183c5798ad7009e014c2d285ab0c213a6e57b8e9b0e463c32782c85d10313a6e56d860f15e62bdc3338ad70b323dac74d8a2914e63c14076800e9eeb219c6cb4f058b320224042806900ce01445148a7300d6014c07980950afa3bc42cc809b0b2a1ffc78785e50d221a4c393846703ea084c42684ad048e21741b0881a9d372b6c7b5860f15e6199c56b859900d2019c539806b00a63c140798cb301363a6c57d87ff1e1e17943938f7390ae21347b8c85d11160fda7b7c8671b193db639685e49ed7199c3078af315ee022c043804f00a618443458f6990b63bc24b1c9f312c5183e3078ad69ecf168c610460f8c1e3a827b2c92706353d8e1958c36925b25244964cf1866233c27b0c6910d653bbe198831a8c1f3bbc56d860f15de199c045808700ce29cc035805310be1a2c42685ad0eea1e7c3cc8ae7100627d44f289c10d8211bc7b0859e9ddf2b6c3078aef0cce019c0278a7300d6014c308880313ea27944e08eef0eea1e7c3cc8ae70d8211bc2ca859f0b4e3d860798f0f813639da777c66715ee213467bc88b1e19183e56d8cf70bfa2b7c77785a3159e150457b85a71576179c40189f113e6269433281a915963a84787860f1e193d7e396838a9ebb1cb41c64f5b8efa1de4573869315d53d660f582429eab027c0a54ce199c2127a67bcad31dde013c0298af70c2216a42d68acf1576179c401882313de2bac50289b11e9a2b8c3488d5b19ed3d363a48dc69ddf2bdc3338f551dde2b9c40189ed1422248c4118aeb0d263d341958cf799ee2b0a7abc4550ad93d364118aeb01ae3d347784cf7945229cc67b87fe9e9b1ea47a64eef9eaa035c57b86670b2a208457d8eef100a27b47ab8a110eea248c7a6cf4d10ad3bbe333808b010e013c0298eef0662184456588630d153d5e2378cee9eab199c2cc4f539b662b9a7a8c0f319663d3e04d83869e9b0f2418d4f4b8792102a7a4c541035219927a3c1df05f13d162c386c11e8731e44c64f4181160214539806b092a133a79fcf3712853cf655f8703099d3cee1728958999b1bdc6664f399d2e202a666c08b010a333279bc9e513c53cd623c8541093d3cce034806b0d221a3c3db4f319006343668685669e5f0b9c3ff4f2d8d1e07ac37186b69a0f260c68382f69e5703841978e8707ae3abc18d4f29863631f418c48b191620192793c0e11e4b11e42c54ceb99de200a4d4c813087522564d589a891172b6c57b860f07da2b2c445885b10be2bcc5778331112a) (ReplayFast.packedGroup 6 0x125c219819b1e9e38fc8028bb09c7f10cc0cd8863175e38fc5d14f4f806a00fc58380e1066e041271fc9ef140a26c43a4869d039a1a6c4f889f3134a27d44f289c113c62a3c5688a4315a6090c80081f70eea38fc36288570f9e11f4309853f0cbe11642f88951174227ac62d88a5054a01341c281e105ca2d0274ec823175108fe5478a45047e109c7a7800e847f08fc80b8b410df6035c0868583151e38ec5d6832b100a27bc4f68a0514222464491831d03ee092c809803f0866061c07b4e3b975e306642e900c847f38ec16782d5084e2a3c08685831e9e03e40c68c23168203d401f82db17562e9411f80d720522eb474e8c190b8638145d84e9d951e3d3c07c8195031a3fe442b83891d3a2e9a71dce3b201d3f6e04a8fdaa053171c40d502184ee0e1271dcba5047e035c42e8861175a2eac5d78749100627bc4f68a05142226c4491869d039a091412681f7007e38ec5834fc58f52215a11fc10d0b061bbc3818701174e2eac7e28427047e40147fc8bb0a00b2eb43be8803205a40027fccbad151e3d3c5d780f90e92200c0ca90011fc71dd442b4fc58e062eb43778ba70e022eac06b810d0b060ff41b48215151e2b4454690111762218c5d78ba30e92200c4f789f513da28144f28a111362278c491869d039a37645a0832b063a0c6c0fb8209048600fc07b817520663f12702cbad1746185c7498802821b2e7c0868ba709161bbc702868f202e3b2c36b8b41175a07dc106832b1ea320144f68a1112460c7406b8fe29c0b2e7c7a88ad3151e04345d386ef1c093d465cf810d174e122c7a882cf1ff23f8e7f1859e9ff33d4421382cf173e04345d386ef09162a3c06b8ff9175a40145838337100a27b450889231e9e03cc0c683870ffa1b5c803c1f7063940165478ad30b6200fc07784cf00f2148c2ca4f519ea2403a7fcc6ef1d953d465d28b9f021a2e9c377848b151e2b4c42e8bad1ff22c1c19b880513de28145018f51200a1ff436988450b3d3d464308bab175e1d245478f511f9210cc422838f1f8d3fe6377848b0b6200fc125820d204a21142ca410d973e2a3c569810d1ff21bec8038e05a01e213c428902b0c8a00fc64182cf1c09401e37d8ecb175a405c5a0832b100a27d44f289e3200e403c16d8bab08620b3c5478ad3148a40a45d7873d175240944228c450332050c00750078df6405c5a08ecb175a0cac40289ef140a24648039021201d40de4138ba8a0432c1c37d8ecb175a405c5a0832b100a27b4508892313ea27944e089ef140a24641fe8369151e2b445468ad3148a20e443088631756408480981f7063a0c6406e90358d8640ce3bf8781126f019449b83e6a043314481050078b6200fc095812d014610c417c81cd04993fe65cf8a8f15a6401c7fc900f2057213c42885310c8e18cc64182cf086a10ec1da81bea02b1c0c2d7881c9ff3401c0868b9f1ff24054815900ea0631514616cc2d00c940be34e902d8e922eba815cbad160e0cdc40289f513ca27044f189ef140a26c45d28a8f15a621845d58baf0e921a740e69029048a07dc7fd86c2a0530acc16787cb0eea40966298d6310ad405680a900e9fc72a3c5698fe300f218fc5d050238a6201e280ac70117562eb45838337174a2a3c5228baf202a3144802cbaf10c62b4c8108429200a3ff43238143033140861c38ff50865405611f9020a00f2e940868b9f148a16c401f9023175e3f7c5d69015173e2a3c569900717622144322902119060cac1678b41076210d2811c5b1007e04b435e8a8f086210a47ee8bad20461c04125824d03ee084c0e682a5204a0cac5a0902785ca0e12812c8051f6627bc2378a05099a26c4222869ea04716c47ee8fef10da370c2cc50218e9220147fd9000a013025c1c3410d973e4024086900ea03f0b6c5d5501d914623ac65081e5015e0be2623c38f039a0bd260cc32b100a27bc4f68a0514222464491831d03ee092c1248431039a311c097410d8df62a3c5698c19109e214432386330c8a320c16782ad086a10ec12583b5021a06fa60cd01716821bec06b8a8f148a21744318861175a2ebc195880513de27d44f68a0513ca284448c89e312460c740fb8c1920263d3c079818d203731441c35013871e109c8094c1997562a3c56980ef0b6200fc60c824b10ae0acc3ba8c450f96406639e8ba8a02f07ac6ec4c198c8a164c60c501597560b6c3808435049a0ec41d981f4a00f1d24803501385ea07341224f51830e10a47a8501190422eba7a7c2e91e9d40265d29009201f40345d750078efa401a806c821176140265cf90092017370c42850099ff22eb45cf849707fa21845d58baf0e9240245838337100a27bc4fa8a0513ca26c44f189c10d3a07347e487750f961b0c159828d03ee3f04122500990c22eac5d78749007e3fec803c803200327bc4fa8a0513ca26c44f189c10d3a1f2c36181cd200140165478ad310462ea45d08c45200718f442b500185663ffe0fb82429ffb2a3c522800e9ff71dd47e44ff99fc22e7a7fbc8c902093fa62378fe89feb06140af81be9fe706cc7f8c14703313fbe01f81bb0b8604b27f6c69b0f923fae2228fe98a6a13227f3c6f9102d3f963e48ef79dee26ea7f1c63b17413f863818eca9fbf1c0c40e4fdd8e06206a7edc3b1076a034a7ecc84f10a214c40ca80789faf185c2c44e939d26)) (q (ReplayFast.packedGroup 6 0x33563a8901c988f2b445218fc09083354c40241398eea3fec5d88c47175604e46d28ba682731dd45478ad3148a1e1c5d486910eba1cc412d87f504ba15542a7806100f204e480d423f821a0c8c1ad8bad069a2d0440289ed1422261c49189f513ca278c4f78a0514060d645838215047e3354070831d06360a54420900f07fa2b44521886110c63b8c5d58baf174621143a48fc18f961f247e3853f07520e9c7a7c2c310fb013443e8910908307dc07087751dc62ec4420858d08de1afc7fc4ee39dfa215a66accd51c0b2eac430900e9adf35bc1c24df5809a1164452895193d6254266acb9f021a26c48074c51831a1792623c7750efa1de45d38ba9091637d24d8c32306b62eb41a68b41100a27b4508892313ea27944f189ef140a280c1fe821515a2290c4318baf17461d247e48775108a3f1c3e587c907520e9c29f88ad809a228c4fe891105860f96147828d063108fe086832306b62eb440289ed1422261c49189f513ca27044f189ef140a26c41ac8b0706d21bbc3808241174e2eac11f80e1063a0c6c1f28bb1107e3a4a1f2c58307fa2b44546883910c640ec5d785cd0d821d242378fec847f1c04086835b047e21b45cf86ef174e0434191835b175a20144fa89e51382278c4f78a051362125c1fe8a8f15a60f9481287750d8608247e043e5973e1bbc5d3810d06460d6c5d6880513ea27944e089e313de28144d8849707fa0a2c6e188570eea3f04361423f90c6403a086cfd905b62eac16a82b31ffe405c5a08c47160e0ca437d823f021a2b4c5228fe7175a20244fa89e513c60f9411a8f4f033610dc1da806108be404435d8bb10e723b8a1f2c497042a2b445468a43188e2c1c0868fff047e3f9c5d6901716820ca440489f71356234407089ef140a246437d89ed1422248c18e81f70492073417a838f086e066c082803d112e27ec456831b052a261c4fa89e51382278c7ec82db17560b5416782b307fa2a3c5698c51176238141f281b319a931467f3858310a2314433885cc9fb33ffc80b8b41188e2c1c194810d01c21bec11f843508760e3c0cd902d1e9e3f9c5d64f4f901236047a74c47948a08fc7ed8ba3007e3ffc80b8b410df604345478ad31fce2eb4195880913de27b45028a111232261c62382cf05aa3f647f781b5035e018403c845f0a92132c237852f109e2ec430b85869fdf10dc214838f01460bda623c435188e09324a7c9fd129d3f6e01f8fdb1fdd30665478ad30eea30644294fff974a08fc0869001160e3ffc15982db059e2eac81f8bad066e20244fa89e513c6408c5d39039201d408e5478ad3206a40445d8884f10a218e4811503f847e40227ffc10d20022c1c070823f086a10ec1c783b103362d041949009175a20244f789ed13ee281450889ab1232248c46882f5063a3d3c0e68ffea0131c0c40b5001974a08fc0868a4520120acc16d82cf175640bc5d68fd91fde200c4fa89e513c640d45d386ef20722ec48008827086e10a45d483b1076a1a4c069903d85d21ffa81cc84f0eea1ea43e5873b175140d65d6880313ea27944e08ad114862a3481a8bb11b5a36cc23f847d18fa381281aca8f15a630644284fd9847e40bc01f810d151e2b4c52280d71fb22ec47028fdb8b8606ec0978fdb086d40be381881d8b8e2072804c03f047e04341fe836915a22a3421a838f07622d046358bad0656200c4f789f513da28144f28a111232270449182f5039a093412186ef0e0207dc5d38bab063a36b418c80e7206931ae38190289273025c0b080d2885300fc092423fa01e043411f842918d62e9416782d5084e38ec5d68583100627dc4d588d113da28444c3892313ea27944e089e3202e2d0419582db175610c415983fd06d22b445218a8d1072218c5d78ba320122c1c2e680e1063a0c6c14a8c511e9e06940cf83e7126a24e44fe899d114622d465080650f9614443e74c5183ee20e481c86fb06d22a3c5688a8d148a40f45d386d50f523144817503da0761f34360853508de133a81dd0330d7e060c2c65009951e291401f9009024940e63fe8691205f09841c24c6b88520b6c5d582cf056638ec5d6880318d6403a804cc512012003a809c03f0b8e04b271fc317108531ae4fa89e513c62a3c5698baf0e921f2c3ba8c6a9833316c5d04429821a38fc37d90171682404c1c78429183140b6126824b039a07dc17a8d2f0639404e71f901716821bec0868ad114862b4c5228433033638ec5d6832b100627bc4f689f7140a28444d58919124623447a7824d049607340f481f705ea0be418e815901c2039458380b9036a230403089eb09ca229402683a7175d3fe636c8ba69c7f04345d28e3f1ff20e3c1d88429168230665d78c19175a3f3c40189ef13da2814508891912460bd480981cd03ee093418e803f200b03845834ff9974a38fc0868433033638ec5d6880313ee26ac4688f4f049a07347fc900ea0032a3c56981af00f212244138ba90d261eac3694ff993de28144d88861205e2eaa635cc6b174138fe086849715a2290c5698a450dde1c0c3808ba7175a2eac40189ef13da281450889b1140624644c38e3f071e0ec41da842907662d045d78fcf00c21d2417b82f509ca1a6c41b81e102b6013445388a513ae27ac461895108b2001423e8e39017138fe0868703175a200c4fb89ab11a21c045d586ef174e) (q (ReplayFast.packedGroup 6 0xb402141bf810e06fa64ac033192903ce01780f281ef00bc07b40f5805e03d2107c031041d03e601780f888cb008423240d5803a0352170c08905c1070604381c0842300c410842138062084a235c02108d5119e010846688db00842364fc1803e07d20f8c01f03e107ce00f81f283df007c0f74f83810e3fd249cc01d12713d4627b84e2878300841e04ee38df2206a74ec1e704c137260d4833b0811358e0b886111aa7017c1e34cd5807e04b2650c0e11ca5320e26f85dc988b1a2434181bb0b9d306626f872e951f14c429187f894071fcc29287fa93e7137c34987ab0e5d27c67438b0693cb00fc26749e389be14ca086c10d07da403a4e3c32918c9270601f812e93631c942f1491b93e6246a4c3c1e90d6924de50289c69247057c21b49198ec61cbc27b86b291a306441c348a38ebe1d84030449d84d20bd211fcf8300c904368088bb1136204345d18ba1036718b4428410d847e2eb40868b89176206cc1ac8b07069a2d046d789f7135623444f68a11130e248c4f889f3134a27d44f289c113c627bc5028919064626c47708a8f15a6291402183fd06d208545688a8d11462eac16d8a03173e038418d831d052a07dc49b849d071e0bd40e682470dd2335224ec439033621440828613093a1632501c8511f42191464148a3960e0ff45688a430a821f243e6826d07ca0b0c48889fd11462ebc62d8ca0836726c411f8bad021a3b8c5a0832b100a27bc4fa89ed140a2794508891913c6248c5018ba31afa2e7c6a982b3059e0b5480f8c190f9a1f2c29a8baf0e722a3c5698a450e921cf45d28ba91ac606cc03c8c450c6e214a6b1c691086e0e3c1da82f500c207347a88c450c721a2428186b89aa72a3c5698a45086a10ec1c781bb05ea2c1c02181cd01c2401c1214a03847e2eb47718b41065620144f889f3134a27d44f289c1136204345c48a8f15a62ebc6e4873914062eac16d843b0336354c5cf8d630eea1e7c66a4d6390a61fdc30985350cc5354e16d843b205606bc4288fa11ac5280e0868b89047e2eb44d88e9d175e372439c8ee316820cac40289ef140a24641c782f5039a0ecc5698a45076a018432989f513ca27044f18a030e921cf45cf8ba51752354c7a8c6910e5e13dc35c4e9d886a10dc15982db03363a745d54dc9821a2e2411f8bad1dc62d04195880513e227cc4d289f513ca278c4d88dc91756208c5d48efd8f32213a6e4c5411cca1f2415987750876214c0cd8dc89dc708fc5d689b1021a2e245478ad30762308c21a8437030a0acc16d82cf03362eac03c8e9d174618dc4284e9d8a82200c4fa89f113ca27cc4f189a50f9a198c702c7750c26214a4d8c9b11c09370e14c8297063126c680889b098b702bc1d482f6936308fc5d6810d1712316c1ac8b07069a2d046d789ed1422261c49189f113e6269419183fd06d22b445468bb110c62e8c2a089b1173e038418d831d052a24de6e186190c2a24da6e1c6630b1a067c23a8936936304345c488631746150462d8359047e174c5d78bad160e0d345a08daf13ea27944e089e313de281448c832307fa08545688a4313623fec6e187cd0f92215c136873d17521ea45d38ee31d6e08247a846238c46019262dcbaf18b64032454c04d133a22a271dcdf713c1316e11f8bad021a2e244318baf1746200c4fa89e513c627045018b9f18b6354e2a087750f921cf45d487a919ab33e45d34c5b847e2eb40868b89100627c44f989a50a8208545478ad310ae184c331819b1742316c1678fcf1f960ac412e8e9c940708fc5d6810d17122e8c40189f113e626944fa89e51382278c4f78a051232150410a8a8f15a2290c5698dc310ae1dd43e487cd0e7a1d243a8874f05662ea45d287a9188a405c5d38b411d6e0cac501838f05ea0bdc0f288ef133a22a402685f1188f054c3324a03886606bc0c385d30b3124d623c89f3126926fe33f87fa93771fcc28087f8926b26fc360423f847e38ec6a148b7831610ea11fce3b175e08fc5cf810d17121be437686ff174a2e9c5d5900d08f22ebc3a4884f10a21dd436089bb142227743e48541174618b45d048af81c20ca418e8eaf0b1921ee69d8988847f08fc80743e78b66206211fce3b201504e60dc8438821b0434191835b175a0d645838139201e08fc40489ed1422261c1f3442d90f600221f3cefd10a108fe8058b9e8273403c086832306b62eb41a68b41100a27b4508892306b22c1c09c80e106360c7411f8ba5130e0ff41b4886110c62eac5d78ba3085a20144f68a111246038418d831d052a07dc5d286fb13ea27944f189ef140a280c10a83e7174e1a3c36a88450f52406462343e7900a27b4508892301c20c6c18e8295130e27d44f289c113c627bc50289191406085475b8e8710722b4452186130c32215c1f38c47126a27f466a442d90c22eac41c81f70df60ff45688a8d0eea40ec45b8ba6827304341ad8bad06b22c1c1a68b41085a108c191823f174a1bec5cf8139042a354c5d388af201d3d4666a82c313fa2442771c9ed1422248c4fa89e513820c743638da581ae11bc2ce48af87fa21844318bab175e22bc5d14d538df6122c34786d703ee08347a848af900a27d44f289c113c627bc502891914062a3c5688a43151a2b4c75b884104123f244228c470ea21cf45d48c4502ea33544fe88af1222019416185390f99) (ReplayFast.packedGroup 6 0x3401850e78d1e1d7487350eb8d221d9435c50e9806e129a873c6dd0d6943963a5853f0f91438e0ef8d22a1c3077c35150df8172230445850dd8a523d4286dcb3f1d8a2d3a86cc7970da5435e2f685e9188143561a090b49a5f34bc54150d399fa0be2868c33f1a1702cc6858dcea19f17a485e50cd8eb201344e850cb887e1212864c5a510292a865728aa11885431e0ef8ed99b06362c34f8ed905f1431610081fd183d430e29a865ca18308fc4a650bf90062f3a85ec53b0cb942ee35b86b3050a07ba85ccc750ab542de1608406a16b0e5c0ed82f4a1670b0452650b185821f32857cbf90a822e52856cd710acd42ae29b8c42a15311e47a250a785820ce420350a586ba207a851c3e10635428645e80b8a13f14bc247509d8d1e1b7c369509b973a0b0473250998dca205a845c5bf2115425e27988a0a12b150425250938dd62052848c08300fe198a847c5c710313e6656d8f98943b0b0450e508d88b600244a9508b86ba20627cecf9d0acd422644388e0a10f00244ae50858bd2420e22b85669aa3080c6a85081a1020d1c19e8b1ca1032c841a08b3ca0ff201483ec33506562c72541c391150541ee5e98bc50c2e2eca83cc2590e6541de291852d099d41d629f8539188541ce2c480e1162541c625c84bd0fe941be41189aaa0db032c1de830ca0d703842c65069866e0cd457e506783220532832c18b037d418e3b6806108c61ae2830c8a30e5d417e03b852920bb1cdc534825ea0b71b9c3695059904a415e4118b66a0ab00cc017859aa0a72c545888fb5160941460ca80f6a09f14b424a504d90462f2a825c0750a5a03cc2cd5045a08a41265ff874317d9411e0c8814aa08b1a6c5f650438e861a6a820c69b12d9405e80b8bf90e862f9a7d7c01f1f5d40fe2a08037094940ee59c8e5917ed40e629887bb206b01cc327464d803e007418746498c9a01d4324503380e201b4327502f8fae1f8c397502d904a40ae4108b6ea04b1624811ceaf0639407e22e84c8a03b065407c4c8b99162f6280dc1f1062501160428044a0330cb41978afca02f1cf43a48be4a027002c175500b854a097c028800ca00f0384585500189c21cda7ffc57d02de15da555c6670c062aaa7fdc82516bd2a9e1738aa69ff301740a54ab7803e00741894ab3806600c436d4aaf8e5e29a43b94aab8baa18145348060954f030c551c30f061a2a7e14181f0952f13742ea8a9388ce15da545c5bb150f1bac40d4a83867229fe0ef82f494f70f2c196840694ef16ec538c6f7103529a6397827b0e6d29360d483450819288613b81ee943b0f2c1968203063228466bc8406940b0cb410182251d0e00ea4ffc1dd0d39003e530800e93fb29244fe49fb947a27ea4f5ca6913d5275e53289d6939b29b44e649ab94ba26aa4ceca411339264e51a8992931f28b44c7497194b225c24b6ca5512d9256e518895a929728e44a54949949a252203cca2900f124ee513893a805b006c0164023943e008a497c011125d07d600f81f4808b006c022404180360102021c01b008500ee03e803a807301f401c403d80fa00f201dc025007500e60128038807b009401e4079944201e2006c00d00f1003e555800e93fb2a4c00749fb950e003a4f5cab3001d275e557800e939b2adc00749ab954e003a4ceca8b001d264e53f800e931f29dc00749719546003a4b6ca9f001d256e53d800e92972a0c0074949952e003a49dca71001d01be037800e80db01b400740338066003a018c031001d00b6016800e8047008c007492f943a003a038c071001d00be017800e809b24ec02640099276002248ac93b122923c649d88f091f724ec47d489f9276227a032c99d00c9229e4eb88a6910f275c443488393ae220a486c9d712b522764eb889c90ff27ac43f48ed93d623b2460c9eb1181226e4f5889a921327f44e648f393fa264a475c9fd12d9239e4fe890891cb27f447548bf93fa22fa471c9fb11e5072e50281ca91a7281449748b3942222ca455ca11115522d64a488b48127252404948bb9292234a221c9ab088522e64d5898e905b27fc416451d92e21472221c94b08850a6e486829a839723940e548b591ce072a459c8e30395024e45d8092915722e40494065916a0192453c8b300c90136455804c914b22940264887914e0132004c8870011220e441800890ff21fc0044ca1866e32827fac77d206531f60138c7c98ef00a463b4fb980663ee27f7c09f128d246634889189c870cec7214fed8eee33e27edc35f205d3f6637c8d429f9f0d7c8094c978066325a074c02701d10b1604082c4835701fc0d541ad80fe06b205cc01501710b0e04082c283c7005c0f141e5802e0792105c029041512060158480890b00ac24244838056120a22dc01908b5116600c84588a87020c2a1403b802600ea01cc0130071151e04185468a8b020c2a2403d802600f205bc015016d3f2e37b8eca83eb09dc0fa4fc986a237627e3c34d202d3eb60458fac949f00845274a3f804228fa659c02f196512560198494891f00cc24744938066124a248c033092111a60108468808b00b40224561811615822adc08b0ab5157e045855e8abb022c2ae40cd803a0332068c01d01a1033e00e80ce81a7007406942df81120b7a16ec08905b90b8e04482e2837b021c0de41c3810e070a020c02d0081071604381c48087))))) (q (q (q (ReplayFast.packedGroup 6 0x3994160895aa4ff002c4f58f73148a29442f59283147a4a44503897f00aa007400d882512962524172927d24fe264c6e78a2d024a204409352918ffa0084005801f104a252c17289930742208441b8a6d0e72216435c800f0e922952941c00b13d64a0c947c85d251b2084536528b8e721d2435c8a54a507002c4f59283251328d4943c2e5250b209451c528394a23dcc522800b13d64a0c2f58a4905da0bac1bc8371104229b442892850c260d7474a898ea50b3dcc5228a49003a006c02c800b10a2213c309901d0a623a545168125035e01e432587b11ce14a0e2f58a49003a006c005928313260bac4108a6d07da21444278613203a14c474a8a2d06ba049421a81af054601e2941c351156d4a061728829147149fe80e80f9031a177a93ec1c1030a49b42ef527b8a52178a93cc18f07ed49de197800b117624b4080831b01660f2c93aca3505ca252a939c5a51f3549c631e8948a4df07140de867103122142936c18b038149ae3aa9269874620da933c5a10af549960f0869ca4c71d943b18060a4c30324186525f80ba016c3b8525d871e0c4278dcf1b0b15496e6e084a4a4b3080c0708479006e38e44c689911a9a22ec4968225020a100c18f52578dfa134292ac47d08fe307a929c1410bc549464118bfea49f1d743f8524d8166341c2b5524b8c2a41aa924c0e11635316662c8924a48f2e1c1e58b6ea48b0e3413c83c6a4870e1c13c838ca4833b5c7c68203135e0e846538c350d860c7418c817f1fe948fe5c38b39247b0e5450e523b8f920a4e673880483930a4c0e48252a47307ac35a523783be39b2901d2030d3548d63ff8099006548ce74892319b06277a917c3a503461032916c31b242a0f5411f522ba3da17f48bd85df24532a5c2f15227831606f2912c82515362d82911cadf001a313261dc1d91875436634990d8a4433bdc3e5521f869e376290ec6450f66215a90dc85d07cd48660c680f2a42f145c0c18c1ca42b0c6c14a831ca42711c42c55211814a0bda907c4491879327e8368c9ea41b1bec905c03f099941763fe905ca1c70d0487152098f2e1b52903c01d00421602902c59b0a5a1242901c4450aed451e041807d228d480616c8438a3ff025406651fd814632e28fdc2d90fed47e60598daf18ff31fc17b4f399e7216228fbc0ad10fd47d645d8990a3e71d243e44cdd867633728f8cf950afa181c8f7c4ad08cd47b62fe857a9d4b077c75251eb83be088a8d3c083234d444e88981df15c147a6228849ea3cf479c043808b0cce1a328f3c08701161a2a8f2c02b004e162a8f1c23f112e00ea8f0c04d12f1477e1c890b6a3bb16d42fe9142984316a461051dba10220128ecc6e51035475e148829704494756620874b0f9d474e1a291d18352102a8e7c74d0f9547360fe86c2a327464c39851cb89ee119a8e4c5df238f45ec2bf515f8dc2457a8e2c479093d470e44d88a4935b224c4d651c18a8211e42c391a5a34a127a8dfc65d02f619928dec53f09e21f228ddc4710b0d46e60d3815b0cbd46de051857ea36b168c2bb51b38b4e15ea470c8e1035929c62e38a70a363150459151af92260b0c3e651ad8d6a1ae437b8464a35736d417b51a98e9e1f228d3c0810f9941d60419074a34b379c4af511b8676446a8d1c5b3103546860fb8dac950f171c543519f8a821f32853c391214d46762dd9142a3373e548bd85dea30346042ee51998eba1aca8cbc8c1017146565108734a327288435a51918bda463e05a8568a31b05dc18d50898cbe19740bb81ab0a7e42228c5c3911b9146262a08ec502ae198a8c3c53d0e7e1f226c4c1f71b11461601b84a2a307064405051818322178a8bfc1ab11c3229c470517d8cc613ac32f517b82c2025c06650cb806e129486584a6a12b00ac0129095151145e686b8c1c9c3f0e6470f517783a244a28bac039094945ce3aa89fea2e303040b9516f89da310a8b6c203187145ae27a855aa2d30e548b3c1a90811459622884a6a2c72b0c0068992a2c317ac5d0515f8d1e36e20bec807179d02460be80910269457629b84750949456e0bf8179020945660c186151839455e2fb9155910e265265cccb905ed454e48e8dfb093d454644a865ea17b17bc85e514f811e16228a6c6910d71452e29b8662a29316942df8b088003005400980010205451e2538acca28b247c6bf8102a28711842bb514183a230f289fc91d227b3534110513b82f2197a89cc1ab1f6d449e8938369205944de0568568a26b206437b85caa26714642c35129847e44a460e5131847e307486b8d590ace115c22788a1015610b26d1c6e71b4544be22a8f30a25b023c18d512b847e307486b8d590162029c894c8a1089610b2893c8291815449686b8dce9b9b247c6bf8d13123a37ec059803708aa318c6e68a1aa24708fc60e88b110fe228486b844aa24323fc110511f8076088a88ec4451e61446e1c890faa233171c88251179a0e15a210cc2190d89445622a856aa22701f40408226a2230a4414b8220a21f201c4f78d03047e22c460e88a121ae112c43f910d815a3562225c44b0acd442e056856aa213115435151078b5e424a882c6f71029440e0599101949228b41f3c35d07cd43fe2d784d0a1fb1f2c3e482b720e943ee0598dc921f3364c17b50f7872243d60d08408a1e70e64878c0b505ed43be0c58438a1db) (ReplayFast.packedGroup 6 0x17ac3fe801f00b246b439c89df13ce34ec44a8837104a3b141d088211296184c4fd929314d94a266558a1b130649cc522800b0b5e20342d985ab1482263c52880b30bd63ebc52a86df0de225c40078541243627844bf8568a4371ff400f8059130649cc8d68739001649d43e489fb0eea1df4536884d109e191c32283ef00f13ebe00584550ada26044c28c6712420be40ef8a310dfe3d340074cab99560c8c4c1800b10323ebc516832513f6486c9464faf80160cec94789fa9957260c0058caa9437260c0058a1b0646206c655c5b30652263a50dc7fd1f5e29544c19273148a008400d800b143616bc2668815103611bc2458971251202cc516835f06ba256c51e81df0742080c65582f4a513002c9448e9b12b54a264c19273148a002c1af835b147a0e8417b891b140e4a442f385eb1292294431485df2432361a50dc7fd1f5e29544c19273148a290422a8a1b123a247c6338d1325124a8c51892ab103616ac2b685eb14a14aae4c19273148a002c1af856d0bce17ac4a48a510c52177c2d592190b314a8e3fe8faf14aa260c9398a451bc62902944ca410ffa3ebc52a898324e6291400580b3145a16cc40d835d06be28f44ad914587423afa50dc7fd1f5e29544c19273148a002c50d80b3145a16cc40d835d06be28f44ad8eb1874229fa50dc7fd1f5e29544c19273148a115400d800b003e0bdc17c83a103be27ec5188d3906b6093452882b305b617ac007856d0e923ac24c1c00b1492260c4f59289255629149438993255a263c05992b714aa451453088651436205440b85c114821154926856b074226144fd892106b64a8c17c4a1b8166002c37286fd0dfe25c4520895b03be286c17c52b780164a1c4c9898325562914956898f0166292494487fd0042007c35b86f70dbe1be4520897112b600dc23c80e11c7247d40814a1b88f200dc059891d122e247c6fd8de71a2635fc2528d5f0ad2286c29a86130bce066c957c689101a1a128a2c00b250e264c4c192ab148a4ab44c789eb25124514957924d08aa26742e088152567216c94652afa28a002c4f58749250e264c4c192ab148a4ab44c780b325120e8495989fb14b221a46a2881512b617040ef8a4105f2115448e8c6721c1451600589eb0e924a1c4c9898325562914956898f0166292494492af01c24acc52c86ed0dd6256c52081df006e451417c52b3801627ac94389930736252c4c183a113f621a41c787492512289c50f8821248229b4518929307da0d6c31c8637086a0b3c03c52af8016493422a899d0e063e344ad52ad80164a1c4c989832556291494489eb003a006c2e292ad06ba28f41d092af102a4ad400792b30336049c80e80f90326214494652b58de24a6452a52b393061714957881514924ab40059287132627ac1ae8a3d07420d7c4ad9289058210344a0891b1d820bd40ef8a550dee1b7c5208971256311e472c52af80164a1c4c989eb255a0d7451e83a106be256c4c192890ffa216c432880f14da003c7d783d714aa1d2473652ad93061714005801d003604bc09581b101f129ee1608a7aa55716dc7cd52a9904a27aa943c00b250e27aa944c00b13d64a24191800b13d6260c1948a2d19464a32953c0b31d163a1a736c1df058239b44a084069307002c4c189eaa54b04bc0958187038142b622a90ad1d893aae0d48eab1b9d4a8e0ef895aa5432624743529f88aa4a760ef8f40a537190c4a452838c82252278cc6eb091d260e4c185e714a2292402a8059001618447cd85bb0b7e29044c7928314aa3c64309861714da002c41188251356252c6f782e5001e264c3a48541252628f40d49297874219947758836a5270fb442e88509e33292452889830bce015402c860d0c223e6c2dd800b0b7e263c9498a410036007c78c897108f24a5c3ba8821104a357c536894b131a26441728c79125a264c362832901c207dc101831b14620f241248811109d4a5e23c86c1138622e48354f19a51a1ff402a800b252e1b4c24780750c82149c42b8f190bc94a5e3d4929590462972949ca41250629543fe805700b2002c409880d252a1b9400787730e9215049498ec5134e3cdc41187c91356208441287750e6229b44a5837d109d4a4e02c86130c2e29b442688510f521ecc3da9292a52b2954520800b12e211e494a86ff001e1d242a0882114da3acc309884d0eea38b294ac709251a015c02a92950c82190c03c87a71f42213c1f783c3156e404a94ac059192637bc42887a70f4a4a4e2718079031e1792941c7fd0042002c00f86b70d721b7c37c86f1101a1ce44b8895b001e11e401b8541094a37ec4b189a713c23b143e486130c2e1dd44268a6ca4ff1d2400752758ffa008400f86b725261bc453049839ee6291400589eb14a217ac52487fd0042007c9418a3d24fe49d4516929713260c941d0929514c2260c52a86f10d6d260e0059299102e20541af85c712b629040ef8455130534266848566a533002c37f86fd12b63afc5205295874229142f59299252a295294cca450bd61ff402c801f235a4a4c39c89df1a7620da94ac74925294a5e02b805505ca0d5c1e18ab6a52b289c50f8011074220dc503897f1cda15a42b3913703c2076405a927788ae113c61e52758bd6002c07081a924ee26146e7882524e94a4e3fe802100b2002c00f91ad0d6e1bdc39c86f91482)) (q (ReplayFast.packedGroup 6 0x16697280590c154a6e95b88088c17002c1f8860b25354ade4f68a5d986a0c72305c60b14690eae44389330755182e209801d003e0c3c211831080b3002c97283f100b227f432389eb252a2524209800b104a252c0a392ed0bc9016697292f307e2015402c8a5d25ee4adc30592fd8c86214295bc00b13d6002c412894b256e4bee32192f9828e177a97bc41300aa0164005884513d618443ff882313561c9c97052f5828e1784976c72b0719297697681750eea3e6c97a8a590f52297297ac00b13ae0cac40489f518f23adc97a8a2d0b7a33e452052f593ee35fc4f68de7186a002c4eb858314a20cac5138a1f002203ec0708e870ba2485418e858b0c2a125c1019255047e029444b803d02054bce97292f187e2218c31c8850a5df051c4a452ed87e2002c42e929aa5d703844c752e5a5ca1ec452e52e984060cd442052e788260c8c195864d14694b9603c87af14bb297400592e3904627aa970c5dd12914b7e2d380f2a5bb0a8c16f52db8792184c42b50f7879e43da96cc34323f136f63c18dbca5af102c0aa8406a5ab13a42758566a5a74b44204815702a615a2968c15d02b215a2967c5b10b314b064fb889513ea3cdc3e684030cc94a3e1bb825e93070ae46e187ca8827002c209800f1306275c513801113d64b04412894b05ca264c195928f13de27b44fb8d3b1bce22549678a511ee620dc41083a9074e0e84536894913f60fb496888570c2618f45248e8721121622968c00b13d64b3c528882114da260c4eb8413001e20944a582e513260cac94789ef1a763dcc41189ab258220dc1d383a913da30d44fa8f37143e00443ba87b10f5e1f2c3e4807907ca05d483a52cf8016260c4eb89eb104a252c172899306564a3c4f78d8b1a76360c96087fd0042007c9628a451042208c5368949135618b49668a3d07420bdc41b85650bce1a6c2ef85dd14aa0dfc35c871d10ad4b361f6886303654b2e3da8078a593150433252c79b0e2522962c00b0042007490d857ea58702b417b52c18016104c00787fd2517008400f928a8827002c4f5928d0826002c4f592c313de34ec96088251092252c41183f506fe0fcc4a489ab0bca137c03c52c38016260c4eb841310c228f4198928ea583104c42f8a51001627ac7b98861147a1ff4412894b10460b944a489ab13261e641d08857106e190c320873900f24afe12e87309ee7002c2f385eb1ee63ff2209cf0314da002c4f58413109e21340cb92b70c8201e47d09284a56f002c4a452ab801618b44a452a3874227aa809c3d70631104e20983230016260c4eb8805202628f49518a6d0eea104c19189f513da31e495592b70eea002c3cb86c112e14aae2378c3519ea002c1eb831b1086035c30985850b3e27f2951c77508260c8c005898313ae289c50f80110f3e1e9c3d2897100f205d440289f513da31e461a86c30d8211bc95188510792064c2cf8eb704120c6c52480e524a9404e209800b1e0629b480987a70f4a01e41f8929ba5362142809c00b109a213c0cb83c920260fbc1a78079131e19149558a48a57b159417c52bb8f2e368a947c00b13064a0640389d6a43717f44a444138016104c90d4f038016440a209c413251e3c0c940800b0f4a4a0c426528f80164a3a809c3ed20254ae61a09298a56f209c52e529983be39e2940c0791f42404a781c3f520252ade06b819b0249104e209928114d9104e94c800b1306275c55b838f00aa007400d84131e061914319864714a201e43d3884f07de28f49368331256e28b4092859121c14ade005898313ae40760d48409128235d473a4f0388264a64005898313ae006c00f8851109a1dd43cf87a70f4a25c4109807907e2064c51e85990b3e0cc4237849109660924781895a8827002c02c841310a221343d387a50f3201e4271818f0bca2522209ca4925322adc02a801d0036002c80e92a3255628b409581250ce249b4209884f255b1e9c3d28078a557002c4c18ca113ad4a8e005929aa5330b9451c800b07920f84536928f909e21443d387a5253601e2944c8691b194a1e36986d70f46083a4c1c983250e28d293ac00b2551486e5369103904227aa880d02d13d5260e005898313d5438602a801d003604bc09580ef038137360ef8dcd05f1434e160820324421b0a825cd070ad93ebe2d98f8186be2062655c2c10441286e10182209307260c9398a450b06002c50d8cab1f02267437b87030dfa29544ad800f03be20843a4869d14da3e344dc83a1124227ec17c885d22053e069448cab1436260c9398a4500aa007400d904b14aa3e0440792b314a217ac7d780b3145a04bc0958187251e07027c0c98324e629148258a5508aa4a246558a1b0b06002c40c8f81074227ec880835b0166256c7d781df106a434c3514f81930649cc522904b14aa11546558a1b00164a64007874924361bb44ad81df1f02438290dc00b001e260c9398a452096295422a849714361c247a6835f136e263c68980b32555412e24b92891436260c36f86f924362944959881924ea260c1f3904b0b321654948ccb300ea1242825c00b209618d42488cb30b3549d61768a29104229b46be86330b321654426836101de325290dc00b14361bc400786df12e21ff400f8059130649cc8d687390a824a4493a87c9243627ec3be885d14d94a460058a1b0de2003c4c19273148a) (q (ReplayFast.packedGroup 6 0x243602c8ebd145a06c423880ef00aa006c00e812724da1662463c5a70af911c6005847113d5231637486d488e34a34005927108e112868e18038890b169c7cd40e9944e287c00880e9118a231c86b8c41113a243429d90cf08a2112c01c842d0942081c28b8484945306c45288059147a0c9420481a1080e160c75e8a2d05da007400d800b01ae049c09285b30b62169c1b189d71482291410a8807221a27bc4f680e91b1630d446282f50632239413481c7225e0792238c059036201540e0858314a23af45168a3d064a0bb451380570022002c4f583c707424c4423885b30b62169c4eb8a41148a30542f589ef13da27e48868d031a76362c61a8893106e0bd4275831b081209c40d0856701d2114462088c488e3016451e81b11d7a28b4192801d0036002c870812701ae11c472989d688e3016451e83a11d7a28b4192800b06be256c411831b1356249c6f78941216e003a0d8c05700aa0bb402c83c71e0629b4005847113fa18cc75e8a2d03624c4451452cb8f664b2a988c059147a104c02b800b07920f2c4a583852622215a0d8c5ad003a006c0d880ef024d28a6005847113fa3c0c536863300b228f475e8a2d0b5a0c9451489491b0e165406b80ef063624b44fc931b109a32546be531b8016216c94048f791ee082a90dc2af07f1419e02c8a3d0826015400583c907962144427894b0c6e18e43169066a2cb0aa403c50f184ba0fcc1c6447188e23c0c536885b001627ac4128823129626ac4a4862d109a21443d787b107ea01e24cac3a1080d11c690d8a450ca63af45168059147a0c9400589d7132a170c520880913de27b44fc8d8b186a224c2758e2b21e20f4c1f2840b035a237446f889b08e138ae1928e2aa1e3016451e83252436291400589d71d7a28b44ca85c3101227bc6c584eb13da379c4fa8dfb1482289c50f90f11132307423a85870b16143c072849f094a1144223803922ca4c0e95182f4a2cb289c50f80112283076c8a050f180b228f4192921b148a002c4eb8ebd145a26542e1880913de362c27589ed1bce27d46fd8a41144e287c0088471112e226c11f84750b0e162c28780e5093e114422388a5085a0e740ea82f489d70e7c8784471901227bc681800b254620244f789f51b1637ec17b82f5015a289c50f801108e210b40e881d500724592238ca270022111c2388567093e128c2759303007135ce4038d730811459662092d522c94c660cd8126932b002c4ca89d69c2f0c941e58e16a6230aa403c87af04c1265602c8a3d064a201c4fc889313da30d475e8a2d05da015c02a801d0036002c4f583c707424b144ca8126a58b160c02c8a3d064a104c00580d701f2063418d8193079649361c3894a932b3af45168059147a0c94209805700aa002c0cd81b108120f241e583d7129629b41c38385029a18b442b8851055219f41308c8300f117e644389950bf1486e75e8a2d001616e490d9206a42f061c07c516f8dda206a75ed16f14a23af42f3800b00b228f4192924d13ae27ac8fc8ffd258a292407083a1144e287c0088daf13de27b46c58c351bce484417a831b242a0c740e392070b163a1c2da92171482484c21652c5804200742d085789d7b002c02c8a3d064a49344eb92c51d7a29128fcc3a123f14b168b792c514a14ace1e38386a2df002c4f5800b249a275c02c8a3d1b5e27e444989f7112a27bc6c58d3b0352194c19283a118b60bd46e48e3507a60f547b981a9144e287c0088ea7106e1994287916ea49b016451e83250016493452889eb25664c5c1eb8ffd262229b298bc3a1016617ac88b531180b228f495983d507a6002c4f583a1249a29440d483251f3649cc2dd8a4914824c444d28f730cca197c41185410c264c564d58def14c1452e30a914aa62303845138a1f0022246c493898b24220bd418e9213038e10b48ac8c1d08ea41aa959c059147a002c4f583a1249a29440d4832521f610247fe894124e6249c6328a48a0cf419c03c82a9071949369598a4901c2016451e8325001627ac1d093110b6e17045228a411c8b02cc92682f7122e247c6f38d7f1c894c4602c8a3d001627ac1d08325003a4c542f38d0726223ff2683c0b31a0e373a98ac059147a0e849598a4901c20c94010801d0b02291405992a705ee184c48b891f186a35fc18d810107ae066c536885b0d0d4ad640c88150df20d82959c5ab1f36291402c8a3d001627ac1d085ab01f60c9405982f7123a319c95992b4a6271d2441b52b580b228f41d0832505da002c40c881506c24ad437c8703001e29547a68a409b9b02cc6e65311a3da2522987c1031c9a0c72457c20308f222ba986cc3513414c2e43386fd103d4c2610786d4a60f083c36d53059e0629b2981c1db18814b9e4038e979d2e162a7b9cf7314a10166973805925194bfe010801f0dea1aea973c00b13d50eb61d69283910e24ca305cc7d0b110166005860b25060162220c44109a90166305800b13d6016497f89d725ce4c0c4318a5110c2003c412894b100a27bc69d841300163dcc41189ab12b229543a4883712920e3c3218641070a097403c530380b2213a980c92d06394bfe42e884ea5070fbc1f8928300f14bde36c8a588c17016430552f388321a1a976c35d19454b966af89708c17182c42b52b788fe1b0289dc61922754a1607385888c17002c4f583ed2509) (ReplayFast.packedGroup 6 0x1ea4522923b0f9625c42fa85f3057e1b04620850d1839193609b8059147a0f5c8338a6c8577016451e83d714da216c8334137826e06c602a8a3508260c8c326413780aa28d402c8a3d08260074005801f036224944948927125a360c6818c79128227e44028a65061e0c441aa8357071e256c4c78409080e0ad416082bb033a06a40d18a6114a204dc4328d9712e22adc52a86c5196228a47fe4cb1944e287c00886c50d86146460e8c4108ae1a6c2798566956f1bc440a4a298016365c4b89273149211e440a86fd133906c600581b1128235d494081b106320c6c06b8055146a016451e8413003a002c00f830f06aa0d5c4ad898f0406038452c89fd19622904963800b14a206a423889ea913b1594332447194a2251444a800b1ee6197c33288211046184c2a0931514d906c618d80d700aa28d402c8a3d0826007400d800b003e0c441c784090336049c4c780e10352294400592c713f904de02a8a3500b228f4209801d0016007c187831106aa0e3c4ad840704060b0452c8a6101d321946cb4055a60a03a452481b114a23af451682ed00b228f400e801b001649d44a58137113a11c4494892b1e6e22e402a83f307ea01e407c8127024a171c1af8811102629044ad820f14522134309852d1abe4bda514c00b0eea4ab400789098582467a02ac90900b20bb40d8800b24ea252c09b889d1d7a28b400e801b1452049c02a812494532424005927512960164176818d1e050156209805700aa2044428819125652426238892b1172016417681b1001649d44a58137113a03a45248ebd145a007400d80f9024e04942e388111482213c42892cb0c264b92238c05905da06c40059275129604dc44e8ebd145a28f41928413003a006c4848127024a16fc2e3881110260d7c5228a4112b628a44f583a108e2213c4288387070a14c40c8916488e3008400f847094530164176805700aa0f1a238c3c908e20c62484c0e914920bb402c8908913b104c02b80550382062485b4137801649d44a581b11d7a28b402c8a3d064a0bb4209805700aa007400d89d7100e27b44fc8c35112604dc44e83c9145243840934a298016016451e89d701d22924192880713da30d4176890980ae01541e392c4913b06c475e8a2d00b228f41928055003a006c18d80d71ca6049a200c0d7263104de0748a490362294400589d700b228f4192880713ee22544f68de7186a3af451682ed0802291409b821506c6242444e83d303fe0c6244ec059147a0c940748a490362294440389ef1b163da427589ed186a38ac4fb88951a06002c93a894b144e287c0088c1d221e435c62081fb25aa0c6418e889d0cb9242600e801b0c2a3edc55b8588826f002c4eb8059147a0c9440389f9112627b461a813707a60f949518406826f28c402c8a3d064a03a452481b114a2002c4eb880713de362c2008a4509d627b461a8e2b13f2224c09b831b0632039447b8909038e4c0a484c80713da379c5138a1f0022443c30a858724aa11ec720820a91ef0e7417a8269080d04de07481b10802172424b8059147a0c94524800b13ae201c52289ed186a38ac4fb88951bce27d463c92751296289c50f8011079204dc0728317113a161c23788f712e2495423f8c1d121228a442787751d6d28a6528800b13ae28f440389ef1b1634ec68189eb10ea0e842f588230f7e0bd441b856703b20754278875691ef2944010801b00161bbc26585350cba17ac4f5489d8792201c4fa8c790826015c00586130b0a25243628a5910ae4b2c3da87a9028e09841c6413780b228f419280e9149206c4528880713de362c27589ed186a38ac4fc88931bce340c5138a1f00220c742c4858b22b2185446b88b1026e32fc44e88f70ace10fc63b848291ef289c008865721ae0e7471a82f4913b02b4049440180b228f40748a490362294400589d7064a201c4f68c351c56379c75e8a2d144e287c2de8a41113a0f4c7cd84010006039418e85890b16185423c88f71161100640389f9112627dc44a89f51bf627bc6c58a27143e100444c8a29183910062b18a27143e22fc200914b1f864932200c1a7080202e417b524d917e158c005924d01724a8c17b524d80920e7c17b840d02b64b241624f9b85da016410a8363001649d44a5889d079206c475e8a2d0826015c02a801d00363e6c06b812521c3070485bc18525653e6e005889d079203a452481b113ae016451e8325100e27b46f38c35063a080c52c85890c26214442b879f10e922760d88a510016275c02c8a3d064a201c4fc889313da30d475e8a2d05da015400e801b0636035c51c889d042a0d8c0928e53833607040c481851ca528e61cf81a71ae5227602c8a3d0ac6002c95180e91492016451e83250362294440389ed186a0c6c0728e2b13f2224c4fa8dfb13de362c75e8a27143e0bdc20383e5017222f4461823f113a28a601c915c88e3080c52c8a231d7e2952074c00b01d24aa451c40e9801611c497780e8921b1e6443a40e980b228f41928ebd145a06c423880ef090a2914005890d0b66275c528880713de362c27589f9112627dc44a89ed186a27d46fd8d030b6229040ba858305da007400d8f9b0792065c0c4831b063204941b182151292177c2f3910d14520e740744f9b85da0164781c41300ae01549594e5380b228f419284130016102470b838f2499)))) (q (q (ReplayFast.packedGroup 6 0x16451e800b0b6216a44c781a914a1296603c800b026e06c418d80d901ca28b42d889fc890b002c02b89d70362201c4fc889313de340c03c805925a628f2209c00b034626740d88059147a01e402b89d7100e27e44498a29080e0acc4f78d830576298424281f704363efc4ad401d80ae04dc02a8a3500b2104c00e801f0b7a3b7210dc01b003e1c0412341a38362002c02b89d7100e27bc6c1821b14b2398c0d14a598016015c4eb8a29043606c402c8a3d00f2201c4fc8893080e27bc6c182690d39068e0d88059147a01e4005805713ae201c4fc88931452101c10d8485051a10244fa8dfb13de360c15d8a27002229640ab8c411222068c1628a45042e442210dc00b00ae275c0d88079100e27b461a8319144e299427980110362016451e80790016015c4eb880713f2224c514840704da10240ab8c4112ea24444fa8dfb05760a340d182c5148a086c22a84a70946196c2a3c50d0a8d29960d88059147a01e4005805713ae201c4fc88931452101c136840913da30d44fa8dfb00aa28d4209801d003e121452c845309da129c10d8a31061e0d4c4c780ff06352966005805713ae28a42428059147a06c403c880713f2224c204840713ea37ec52c81a31ff91216005805713ae06c440389ed186a01e418c41a3944e00440d18c411222104c00e801f00aa28d418782bb00ae04dc02c8a3d051a0b1410a83670b7212140d08a50834704dc02c8a3d034e068c52885b914591216209801d003e015451a830f0576015c02c8a27143e00444508c41047e237448882c5042a086c1b380fb090a06b48ae8a4894b3002c02b89d70362201c4f78a419a06318a514c055146a104c00e801f24b922764f784719b063d3215dc2bb14a2002c02b89d700b228f403c81370362015451a84130042007400f830f0622202c1c789ef13ea27b44fc8d831bf630d4449831b080e10241608a3106a6263c07080ff13fa16842d48a45148211c452c8f2d14aa11546e387c7094d11c609b81b10016015c4eb8059147a202c4f78d030576294402a8a3500f227b461a831b0826007400f830f06220e3c4fc8893080e0b045188353131e03844fe85a1148a102407e85a9148203640d182bf0632081c005805713ae06c45138a1f002235642b584ef088e30f215dc00b00ae275c02c8a3d00f206c402a8a35003a006c00f8c1513da27e461a889314ca0e3c203840905660b040cd81a9146228b41a981250486035c0fb831e80f3015451a8413003a007c92e800b13d64a5403c8a6100b228f41eb8a6d0792008400f8799109e217c15d8a550eba453215dc00b00b228f41e5894b07ae29b402a8a3500ae275c4f58c1513de34ec1e48413003a007c1888f73145101e6005805713ae016451e83cb129627ac60a89ef1a760f5c53683c90576179c41189ab12923dcc955885708261ebc3d892f500f10aee00588372626208c55b4057826e06c402a8a3500b228f4209801d0016007c187831106aa0d5c408838f12b6263c02b800f058211c41e483d7057629b452881a913d621442068f730c2645444a244718016015c0078055146a104c00e801f061e0d5c4c7835512b60c441c781370362016451e847113fa49cc2d585af148a294452081a9006e15042048941128a23344b18895020e2274253447180b228f40058055146a104c00e801f061e0d544ad8057001e0b041ab898f06220e3c0d880e114220c6a02bd305026e104c00e801f00aa28d4187881100b228f402b800b08e20f241e5894b109e3e8442892ad0f3209840c8838c88e3002c02a8a350826007400f830f06ae263c188838f026e06c402c8a3d1ca627f42d585af14a229044f581a908e21022729c00b1ca625c402a8a350826007400f830f06ae263c1aa895b026e06c402c8a3d1d7a29442e0925914813af60058e5312e2015451a8413003a007c187835512b6080c0d88357131e038418f89271d79394e0058055146a104c00e801f061e0d5c4c7835512b604dc409881103620084511879f14aa394c52480e11a7e3c0c52885b70b82291452084551eca0c7c0fb86d9091e18dc4264f65806e2494494892b1a0637ec6bf88b90ace43a408285890bce14d46f6c19b1bd93c0e0d881370826007400f8055146a0c3c7298a4900160d5c4c780e1102234fc7b28ebd92820c441c7805922ce28f269fc3c91a7d394e0058055146a104c00e801f061e0d5c4c78311071e04dc40881b100b228f42d585af14a229044f581a908e234fc720c3c9081132c642c8d9694cb015451a8413003a007c188464d931e038418f413780aa28d402c8a3d0826008400e800b003e04dc1e483cb07ae252c536864d06220e3c4f58f7314ca20dc51488230e7229548a689aa94cb193402a8a350016016451e81370826007400f831113d63dcc528838f061e0f5c53683c90362281c5058a0d1aea2254449880514ca0d541ab895b131e29340d482c10cbe2984309885910a128a61c78413001620dc98988230e7229844d589490f32215c321864100f243c412e85db0e65193602c8a3d026e0f5c536800b0c9a217c4f5800f001628a439e8749156f4a2c4d5869114a928a600582bb13ae06c440289ef1a7627d463c8055146a104c00e801f06220e3c79b8059147a0f5c53683d507a60f245138a1f002220dc95588230bce215c4d592070eea) (ReplayFast.packedGroup 6 0x1ac42183c91f3205247ae85e2a68f05242f153458426091a99fc6911e0139267248ac29e671a447124f078a8211543e492310d35021e75091e715be20543078053010e2bbc37886fd15c62b3c233857715a62bdc5498ec78bd6335a549c08b01121ce43a18f06810f479c56f88150c1e1efc57b80870d1e3ccc34886f70d4e2b9c4268aeb159e15dc3098fb515a6279c2f588951d89021e99f8af723ce2b7c40c8323102a2b8c3a4808715860d441aa835715962afc55d82c103522a4c3758ae71d8e080c3ba884f0792474c9a1c93d268330d418c4a93957e2b8c3a487fd00a22b3c01b8e6513c23b7446680a3020d021e571933f15ee479c56f8819064620543078053010e2afc1ad835f0e062b2c55d931715262b4a043c749104a077c563869d137224840438acb1baf0e8417a40878112021c6eb533f95ee1efc40c881514de01ec034806700a2013c035933f109e1dd43658f3315ce2b8c3a48ec722c60f1c1e2835b06d2459455f4ec795ce1efc1a8835515962afc3848e911dee3b1a99fc38f15ee479c56f88190c1e014402783c9081e2b2c1e3835506ae0c1c55f8abb0af60b0456991d30bd624fc69d882326262bac3488ae2a67b360c4c44e8f9d1e2b7a99dc0510d2601a41308c5d15ee1ff41c7806900ce01ac1cd8ac7071605247cc53398c5a3e6215bc68f0ffd07e615b81f904491e161f1878510854cde04580870c26185c3428adea66b04b4097809501f14cce6f38d5ea66303242bd532f892a133a996c2db0fe5332e0ef8ccb1505447e4f68c35063a0394070831902fe27d463c8d4d0d8611e46e19255047e074c44b911ea65720fc3124757904634ec68185eb0ace44dc05a8757106d4c96187830b02da4c92994c2e506164c9e1db83b900c14c961438060a64722144ed532187e61ec442b531f84ba0e141578730a63b0d541ab8040a637172c02084caa6330b044028ce70f954c5631f81450bbd4c462d28576a60b141c0b88060a6070b9493052ff82be053297bc5590b6a1a0a97ac20d0da9398e3a98e62a5df191c972c3f110a14b2e1f7884ea593244c16152c78bfa499a962cb851f522db2959c55910d61a32956c019002e1a8a4e8cd8b1a76340c19e83a11a2244dc4118d23043613ac3abc271187613c402689d10ead4aae4028c811c8d4a8e06180cb029949ee93d85de9ae302d49458d710ad14a5655d800d131d4a3e1928318a51b14fc2f48de2a517069c2f6865ea5031ddc5a65275a4e20c6418d820301c22c42939cb1d16962d3c59e8a1d167549c66308bb8a4c712f4527525d8e42178c7cc524d8112021412388130485490615f8c42944f0784513514d888a15fc0d4880713ee35fc8a64c9f887e161a005c00b193d48d60059262a24b002c91a50ed801643b2831c00b20c501be005806ea067002c819506180164182555c00b155501b6005806c805f002c0174071801601c2018c00b0061415600590548067002c0194ab380162aca3b6c00b0ed93f460058fd09147002c4514c918016324264dc00b193501860058060989f002c627482d80ca20b217ec0b303520bf40839125113200f2903cad70c7a3e62747cf990116021c747516782e205941c45165864e4902617cc2f1fd945462828466a29b028c52451118b7a0332884d0e5114143862de8126a0cf002c83350b784f24a3a84bc27f05c1419e2d29054a03b0d2480e4fc384ee097a7dfc16708713e6e0b581be9ee70cac6914f59869a3d627b2c2c123a6263a781c6930db53b76186831106aa07c275ec6171e55394e41389aa9bdb18841ed88429bc7185c32e4d11874220da61dc457089e30ea536ca5514a229945364ab78b16145c2c44a518d3a27fc5284a6da18a3074110826d1881299610091110d85298606f858902f6040252cc5891bda040252ac1dd14a3074c61e4a4981c20402522c6fd0c99288e0598a22947b1bfc40f4a358ce61322518c6930f5a4afa516c7a9109d28a61608e9112fa29342888542944f0e9c69147d58faa1a22511c4551a22378a50fc7390d3919362e0881485fb0e740f082fc890b12442cf441388f211548c242bb8352040210dc82f1e6106c60d08c4283471bac265419d8b6e216c40c413790ba205a03cc5eb0acd01662ee80578a621cba02ac7af0c82215a010c8570fae214200fcef70f99007669d893e80230a54008401b838e0bd2008c28d080d002e00582bb14c2004452a801b14624bfc3ae929513d5006e005801b12e201e402b89d7036245b200dc01114aa0aec5308021003e1b7451140118016015c4eb82bb14c201e40d88055146a016451e801b003e201c4f689f9186a224c514840708120acc0d1899d14ca29240088701043609340fb83530c99004602c8a3d036201e4005805713ae04dc40389f9112628a420481a3133a299452489ed186a2964203841304da27dc44a8de713de340c5138a1f0022256c00e82b5148a12140ce8a2d0b8629440d08a6d1162229430a84ed09e61972536c00b00ae275c0d8880713de340c4f68c351bce016451e807913f2224c51484090826101c13681a3133a29645328a4912b60ad400e8a45090a06744fa8d4d00aa287c008889b118200ec05b856b0d32113c11181fb10fd067603c81b100b228f45138a1f002203840ce8e87063e162c28b81fb047e425c8944a65826e)) (q (ReplayFast.packedGroup 6 0x10fc72c40538752348a028cef100a2014c03d86a515ce21e40448acf144a1dc43908c5d14521b3c6fe808b010a019c0358053092a192c26485e308d6025c2bd4a2980f6014c02886a510f22b9c0448acf144a1dc462e804f15e62b8c39c8613100627bc4f68d831a76379c34d8a29088a37f45618ad715a6327c2da8a6f15bd289604580850de61aac26584d10b1e413a43cc05100a61dbc34887728d4b014402986930d1e1dc2044ca2500f601a4033806b01124ce443c40898116022435287f90eea013c579880313ea31e467c8e06944b217c99f8879809e2b7c24b807b0e72014c57184671d8e2b4c62e8dfd0aee15fc307c0bd0ba101ee03d860f15ce1a4c780460f809e2bcc309806900ce01ac40189ed1bce357c903408787420bda03dc60f1c422bbc043804f15e6022c044806900ce01ac56786f30e022b8c55f807b1bfa2b0c56b8ad30aee15fc2de85b51c4a2aec56f88030f320d2c4f78c5d0fee360c061886122c62b2c0ef914d0d3d01ee0278af30c1e38845778087159e1b9c5738701157e1bcc57186130116022443c8adf00f62b4c2bb85bd1c4a2aec3cc8ea70fee2184565407b809e2bcc309807b00d2019c512806b100627bc4fa89ed13ee360c6818c791bce22548b9865d0cbe3e6431e8ad70ad24b546628e5782a6392e8f085449c9325d42a24e21809e2bcc710857715a63924561c06900ce01ac2f58ac29c4301a4033806b1c4237f499c804f0b9217442bf80bd18b9392666d882315d61a4478f8a289c433884714d33f15c538860278af31bfa2b5c309806900ce01ac3a4880313de27b46c18d3b1bce389434d8c9f18ba28a45378ac3a6722b7a537c4ef092e013c579807b00d2019c512806b0bd617c456984590afe16f406189531576458c0268343144d28a662e87fd00d2019c0358837104a0e3c7cc8ac702923d7c2f1460f888a013c5798053267e2b8c23584670c1e2bbc0438701097a2afc2bd880313de360c34f81df1c962b0a367c85f23cd183e0278af3088a104e3a48db6810f022c04487f5108a1fea027c04f1e662b8a027c0870c1e01a4033806b00a61a5c0278aef14de2b9c20985a50b761b3c56b8acf0146389423c8c5d0186458c7108a290dfe3a6c55f4e2180d601a4033841300a6183c04386970d9e389462e809724b928a604580891c521fd2209ca6f009e2bbc34b808715a6104c56785af0dfa3aa2209ce25009e2bbc51486ff157e021c406845514de2b9c04580891c921fdc39c869b15ee26dc763896715be16ac2e28ad708262aea514ca6f15ce013c577808b011228a456b8e2508f238843ba87990e363d1457d87fb0c2e219456f4e21811602243fa87f90e72219466b8e5715ed28a60278aef010e022c04485ab15be388472487f50e7228a2724c04f15de38a63cc8ea09c43021c2d58adf15d638845144a6f809e2bbc34b86930dca38a24bbc8110495013e3df86970c1e014c0278ac312ee3d4c57b874910422bec53784671c922b4c2bf8e4b81863172724c7bf12ee3d4c57b874910422bec5378acf0c1e01a4033806b1c923b1c7474a6f95ae1a5c04385bb1d52021c2dd8ad30b822b7c2f585c71576183c034806700d6204c4068703157e4d249508613109a3e643db87270bb925de04385af159e16ac56f85a515a64d2c514404f810e013c712869312ee16bc2d28acf15a63d3457b497795ae2b9c02782ed0d2e021c537807b00a228947e08c5d011a25dc567847915ee1d247318f4d1aba1a6c76b8ad303c207642248abf0b6e21fc9268adf114a07dc2f883a90d8a3be441b49778d2e021c2dd8ea90e062afc9a58ed6809f1a5c043860f00a626dc689804f0d9e2b4c4bb8acf0b8e170455d8adf1c96373a4bbc0530c1e021c34b804f0d9e2b4c4db8d1308aa25dc55d85c515be392c2b3497780a6183c0438697009e1b3c5698455136e344c70e46cf8b76119c2bf404f936e259c68989af194e0bb434b808700a2013c712869315ce3f043678acf12ee16942df85b715ae2aec56f84790a821b1425281f7006e493455f4977809e0bb43678acf0146445456946cf8b8e16ec06a40878c1e022c044808500d2019c028806b00a625dc56985770af6028c9a68aef1e662b8c23380870d2631743758a8b15d6030c267832322c63f04367933b048e2afc75281df1bd5021e029860f12ee2b4c2bb8f3308ce2b8c9a68aef0af6028c222808701160214034806700d62b9c62e80bd01862aec8b18f9115f64cdc7ad8a131c6e3b0434f8db303be3cf27c8c85d15962bdc19d874907423e4434d4f3d88de3cf29a6d34d010d25de043897715de4d3642c8ea092ef3ccc5718087269a25dc7248ace9ea71a4c7124e4994522b7c42d8ea094533b1c57b4977a69a014c2b18f3308d62b8c043860f0ffa022c0428051092e13444078703157e3d4c57d885d10b62b2c57b8adf0bd64d2449f89df12fa14fc62e81f112ee319c50488371a2239224bbc08d157e2b8c3fe8a6f00f6289434e869b1dae074c2278ac310fe29445518977074a02ec5148abaa6931ff46c18d3b0d3a3b5c41b81cd1c913d4e99b8f5318f228547ad4f538116021426884c90d9a11bc7a94f5b9eb6209c575882926922b1a99bc06900ce01ac309933715ae16647cc85df013631729a6cf3315c64d2e3a48af6a69331743fe806900ce) (q (ReplayFast.packedGroup 6 0x50de156820ea34b46942c5534188d6017c7e052d7809e181c3048060a3ab0b048e98b1906ae101c1c78af51562299c10191d516da0b9418581cd04424d0447e51d59c4e101c96b8319072624a479b8c790d8a1b0c28c878120ea475460e4ec390863b0c36154358c06178aa19c9eb286320844e6542f97a650b64108bd0a857300ca14c8211809509e39a872f0552097a8e7c2bf239d5096027800d1295508ea0d8732a8430f2ca0fc3311e5150763cc8733109e506e153825ea83305bc1865417809e11848a186b30d6e3ffc283828500c150569fd8b54a827270c45c86171abd28f61ad88671479163623c8fed1e8616328c1c7fd032a460aa08c52709c1503e02784dd00c2180409d85dea81b310421680ab0266024aa05c2e9132550263da8856a77706349dd54078dba1b52a02c455093d500e37086d4a80305041c553ff890e16529c2c70127094ff605e80ed02514fee4108b52a7f31e0492a53f7998a3ca29fac5390f914fce101820703c54fc61d182bf080d2bde4fc889313de34ec1d28af7106d14f629e8453093d4fbe4508983047d4fb60dd868aa7d71e9442653e987e20fbc8b153e78326028211ed32f009e08f402053e586be27029f1c72b0bc94f862ae8682a7bf190c8b153dd8fe609d416e53db809e19cc0dc88a30fed4f662d58594a7af11547bd53d5811a21da9e9c82516754f461ae835b15fe2c741018e871e861b0a9e7c04f0ab21704985868306ba0d6c0208a3f24ad4f3622a8f7ea79713e427153c9864a396a9e3cb6916c62c7c5b28ac5150244529e2cb6303be2c7a939cb3d16760e5493953c383260fda9e0c5e50bba05940a553bf80b618429decb690e922d8a9ddc09b02954e3e0278851271e21329dccb3d15fe2cec7c8c32f1f214ede027800d005d4ed65a28d1116ed4a065a7928116954ece8b08bc4a76307340fb82b30489431630c90c4a75f4eb42f285dd02ca13fc30853ad8a3e13d42af53ab878217942ee81650a06184215dc0b306760aea9d4c16d078d477e5418d9323bd4e9e1f883f5170a0e445b653a58c8a4e8e3d7884ca7431ec4427539f88f211542a091a51abd4e7615787b6a7370c9407080b303523194726810094b30384059832918ca24944958d031afe22e42b485e714b1316662c8c64a733013c00689eaa72f12549cac4cd099e13f4235539390462f929c8c2a104954e3e0c98c94a71b216c426538b839a35729c4cbb716ea2ef45938f8f87421d247c75387807e09329c2c03f04954e0e15690ed809e43b23abc2f30ead373619f8dcca54f1d1c9325089809e05840304757802a1d5a736d0912111295619c8e6c802f005c52a4c3b802e30ea92cc32d24b149560159254a18b00a486251f9869247e28bfc329254d2a8603f917e94af295c5504f6986723da282fc53120bd3c0e3d48f02a7030a9412f537f8a4e1242355c6ab22a1486604d9218a6fb1a4c4d5537b888a131a9bcc04f001a25c29bbc04f001a27ea163c2c726eb013c0068ab2a6e702f40504d9d809e36729b8c5eb26df3434405536d98163f5c5e0536b820222ec4c24d09839a11142f58d0926bd4da630a8586a6cf11842bf536587c20c629b1c0a3061936460d480e11b2204029b0c3a126bf0c9417a535d87ae080c947535b88ee307271ec1a11c794d662f58f30a6af150491d535586560bda9a9cf510bb938ee71d87c8a6a334842e5534f8a821ddc7f28feca69b202c676c20319d94cce99989eca2f31e048bc534b8de2330a9a4c0b306520bda99fc39514f54cee37c9316a673032499bc353061d4cae0fb86c49c4707ac71153178b7e4c061af881aa5070f5c947525d84de09ac110524d8d8e492e98089c4a4831b7c40d520790ba422a737c1df1cdd479e94183aea3c316f42bd516588aa07342b680a3062545366818566a2670d4c2de80c9138144563a491649f230f2c8b44f5f87423dca7adc23f1ea711fc9254f3d8f322184799c3ed109d3c7e1a48f0d81623562780c781058538663ba8e1910ad3bee71a869c9df3071c34e4ef1a6461e5266fc79f19bd3aa677d857e9d43073473d4e8f9b061a6a694cd2906390d1601b834503520b042a08663134a269c48089631e6e089c87486991cc938a62df91d89c4b115c7984e2184da09cc2064e0789e613b43324e0186764c5a6fec347100937c619682030d862714496901299ef169c2cc4c5da1ae226257dc46726212bde0ab840890fb21f4162404f95ee013c7864af385ca1ffa391c9d31141013e391804f0ffd2bbe0c18c7695d717cc228856695cf0ae49204ae38ea20afc3e54adf98ee1b1256dc6b30d7208e43864ad788f237c44af4a93a2c60cbc05983a118b22a4a569c885133e1892567c51b22652226444932a9597321c3ff4ac7819e0c42561c2e506212afe287851b0f912aee160840c95270f5c6324a6f986a3192514c73b1cf5289613684069117200c43ccc810d3d1b3e1e48dc88d4b11f423f860b0d85199e32d840c811731e44fa8e74809f013c57b40518eee4ba2027ce29009e2bcc0288adb0cce179c3fe882110062bec4f78d3b011620dc4128823071e2b1c575888b109a317439480d582920e2a045c0510e922bbc67b8a92811338042b440858e861a72035c8c1016d01a61cd82f680cf047c06a405198ba0144034806700d63e646368f0c80f7) (ReplayFast.packedGroup 6 0x56d659c8dfd170d56ce0c785deab6340b4ad7c82916d956b643a884cab5745b457e55a9855e0a9c39855a7a05a5502ad2c86b0fed568e82c8b6d2b4320ac5fe559f832e063c2f0559da05a5662acdc161029556668938b6cab2f2f0c5fb8db11739565625e857aab232facac88c02ab271a6c5b155919c8e2ff2ac7cfed2b1b3bdc7da558b96962d0c5a68fed167d56266008bf1172e2ef46f9c4791be5561e43183f6ab0b04ac096816701a5560e5eb8b6516fa2d2c8c58b10ab032da45c08b4f17b6446c58a557f980e300c5fe8b3700a22fd2a2bd4571655555eaab8bc2aafb12f4abdc4ad0b2955e66af8bbaaa8b55145d2557780ee01d41fc55758d3e410c5a681df166154fe410953e882f106c20b87f6aae70d3c93051d196fe2f648e88b12aae3217c341556f9812302c5d8935917c135ce1d08d72aad355a45aa556d90422fd2ab2d565181555ae4458beaaad3302459c8bed2acf077c445556598122ce45f690492ac74ae45aa556186aa0c2a135cbeb15622bd45fa8b3704d62d4aaafcc0b1782185c5ef555d95f22ad459c8bed17ee44545aa555b980a2ef430b8bdaaab311e45dd555797c22e745d88bf70bd63ad2829d053162555565f88479172d554eaa79540aaa3209c5f2554f90424942aa6cbe100f22ec2aa5cb3317ce300495c8b4eaa932fec4138c08aa8f2ff45148beaaa8b17ac5ea554386160c441a980ceaa83302ca9fc82717f940de81b8bb0aa7b2edc5de8e47177554eea459539912626e2a9bc82317dd54d64118bbaaa672d4ca98c823169954be19e916caa5b208c5fd552b924a27bc4018b17138e2efaa94c8230d362f92a92d52516a1549e6018b8517fa2fac19e92aaaa4b2d3c5a68b49181a4aaaa91cbfb2a43208c603551f897213f4232551d904a252aa8dcc77063154660a085df0c7e5452a8bc82129955456a6588212731418603084dd20c150069939400aa270aac1fc418d831a026c07c55118c0a3e52a87c05d00be0f12a86c12f1dc60112a85c1df0672088aa84c86b27d9541e174838caa0b0f741ef8c1caa0707ac1a68312833f067c32f818102095406100878b0d8553fe3a48e7aa23f0b6c374824a9983080c4fa8c790d8614644f68c35223e0c7418c8dc3090205fc66054fda4f63d442f154fba3fa15faa7cc7f70fe20a7413a86f505b953de281949c862b156418a54f58ffe0b9c01954f38ffa0c3aa78c0f10b3d0a4e1a382c1052553be2d39330a9db079c18944a1834e06a425054eb921e0b0aa74c1531541539e06488c685270a4c73254e58d1e1b8c36a54e38782132aa70c0ed014151fe347947ea9bf1a3c3709416a4673a9439d9232a9bb2cdca6dcb19180640fc5ef53ff8b464ffaa6cc1d910ed535e2be8fff0199535637794718f6651c2462c79f1189534e1d08408a9a332fc45254cf85421fdaa66c1970a620abca65c00d139953263fc87f105020b72a63c8ed114953163cf886110a5530e246800d0065530600689fca97f51bc9ba86cd0b3d52f644b803ca97721d44284d6b9ad6522a2a3c4a30a8e129aa5cc24b049209f417054b78f5e215aa5ac06108c615daa59cb9b2963208c5ca4d81869600dc4058d81020552be13e82dea95b148424754ab8b724b5c2bd54a98f661ed49db54a7808a04b2a07c62f281d52963ce82d10fe9528e74a80e11d9245fc2f585ed0bd20aec0f083aca3d34b548f454a187e2213a74bce971005527e3f687e3051152761de83bb00c1526e2ef85dd0282526626e8060a92f34846b685c70e11364e2038d9305e952562d28594a9270cdc1988b02a9232c4c1a48b7ea44f1a349138682a91f16ec37e89b4a91b389c83a548b8582474a84fc6d5213e1b5aa44c64b10ad521e36d86d50dc2123aa42c7b5109d520e3f58686a9030ed41d98060a8ff1b841634edb86163b6c1884a2584e628920fdc32d03f6404aa3ec84f10a20aa4298800ca8f70e04a0d54798f361e740065305817a4782027c04f26094c76027931ca64b013c9925329809e4ca298dc04f263548d60279234a0c7013c8315061809e4182006c04f00191db6027876c9fa3013c7e848a3809e228a64bc04f192d32460278c909937013c64d4041809e0102021c04f008532560278c9480c3013c0304c4f809e313aa3bc2f505f21a7c0ac84f1114951d60f0869d04e60bd2a39c6e70f4251c624486d8a8df013c876800d00661b62a36c04f0c0a180c030546b819251a60b5857a80170324005546785063f02a32c33b2421518e14283109f17013c32086431f1551867b48c40a8bf1d0c66b5239809e07ac91c86b70a0a4c92a2ecc0507ae2e02a2dc59320a151666538e58a8af080c5eb54558d0e1a2c27f855ca8a73b9c63d831aa8a3013c3198d7d109a0fd464a8594a64f013c993400b809e4984187800b0506513e0b883c2a89b0a1c1428312a89715a432f914f02a603f40d580b7117e2372725c65d2372392aa24c04f0dd6132c26385c700811f562ca859f0b6203ca3e9c7d30fa9511e0f5830ea88b14aca21c5e519c61774a20c165277550fe2cc943d812a03caa1dc3f3070a0aa442b48d1832e2342a1cc3d707c22e147e48b6c9f0f3e1c34f493188ee14dc252426b864e080c0ef869f135e26e46538c35120e248436186c506320c74532822105ea0be428c817f04d60ffc0ac823f1261)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a6c1f883ef2d1f5a3cb4ec7af2d195a6eb4d87030dd65a74157884707ee4f0c40c8189031e049c1b085e50e4e5a62b4ec6050bfa2134407969d00da2a9cb50d6a116da5a965c28b532d470e44b3b56a1a4e65a7e41293c6ad3b07041fb812f2b52591403780f70ffa1764050569b8bfa0f2443a884d055e0fdc9e18189031e049c2f287272d2e5a66797806cad2f5a5c5b68bdf170a301c5a98b1907224072b4bc82516c22d5c5808b6b16765a561d0901cad270e6c1ca8b3cad230284036568f93c65a36b2b9398ab0732ecad196810976130425e96790a061e6423585fd0aea51b4ac1968b90c247eaac1c79919261b9c38083c92d160fdc9e18189024e0d9c0368aa72b56560cb4455aba10240645c15583ad062504ac19687100a56ac4f68c3518ca49c2b45c7010dce1e641e482a705421fdc03795eb154e0c8cb44882516ca2dac8b68b1ead132fd4603916d166d5a1e4128b6aad0b20945b15683924e35d44028b3518c22fcab40c50308cd59e665d850323de5a0431e9678ad03568c65d9681032e1754b2283faad0332ec28191ef2cf359e425e8594acf3140c23691cb0c0a15bcb3c567fa93a0c32a67c2af299d59f620b830cacf7219c8fd56798b3a4eec2f2567796da2e145fa8c03143a2cdab3ad3991f1659ce00689ab2bc225b2b38c075031e59ae7a885e4ac132e947988be89a2726dc6338d1313ea200c2b38baca99b2ebc7988c069ff305940c7814a997758247fc8cbb0d4e56a4adf966f299a59aab37d66b10961cc4b36c37d0ffd59ae2ef837f12b1598e6369432acc31cc41be8958acab0cc48b64f65a64e0c4265dcf652b7e3fe4b308cbb299b58f4a194f65a99a56fc7fc9661197658f41b49609088a0fb4424884b0c7a190431693772cba57ec6ce95ed09ba472c78184bd26f225b4011893b24460f249cc965513ae1bf4381800f12b61d2488a869b22c626e499888931ec959569cc896d079259542bd4cbbacc25334adf8ff906d258242228077055e0fa41f982a72b5228c4037965d0ffa052426e91cb071612f425684bb260a4c9c2bd943d018232ec32792272cc61bf4381966984d6599e4109665aaba3012b31c86f0e0209ac4109568acc35334adf8ff918da1774037896d00e2472c9cc94312c123fe4636806f00e256fc2ef8375273200cc01784bd0b3a0dfca4d825b00b600b42ee83c9088a0fb44fd87ff0e4e2134b3089b918ce224c4fa8c1513ae37bc381885b101e003c4ad922303824cd47b25661a4061a7c3a481cd293e003aa66cff92c120f049a385dd2cba212c88194ccacbf1bf437587baacbb1ccc1c085e29ff33fe4adf96090d4e56a4b2e905f001a27acadf96091ff21a9cad4965d20be595ab2ed5a919064aa6954894aac4b00344eb8ffd0c5a5892641cc830019596eb16964708c959667fe80710d621a9c22285dd0bbe1374b16814b235a12f425d815f13ae1a14b124ff99ff256fc1fd8ff92c1256fc61393992c1256fc7fc8c272caf2094a125655a4460034445880313de27e46c188930d361d2400787f70e020acc4ad81df22c64cc4065898f00c2474c8fd9376aa5717742ef91cb2bae56527fcd6091ff21114b2291cb09ba01bc25e84ad0af6025465d952b2b39594e65c8b54aca33024b27c821180d588e71b8d750d3e201419b8b0eaa57030c98282a1054e0f241f79623039a07cc381964d17d22d4434f8d832a555936445964b96c659264128bea9ff30f04acf96451ff21774298846b00be508a7fcc3c11ff2178ab23c05f284d591615790792845590ea7e81492c2d5906aef922185821ddc39e9220ac7f31b4b0285dcac7b00342949346a6b318b47c5800d2732488c9ac8ffcac772dac4128c06ac733024aff88049dbf0b9c76f561f972a2cc45f78bbb2c3e2c4ab1bc82516c958d62cf85950b664862b19d07f2c5158c64128c0aac5f494460547b98f724dd2979c41b25e558b627b8464ac574edc242562996d620a46045271a4e22c9ab13d49d062158969ac9222ac47030c06083bf05120182b10cb5322362c62b0fc479230958760008a2aa9bb53745cd561b97fe1cf4602561980de0fdab0bd06f13d558565ae8e871601584e5ba8b7116fa3fb45c0561193d63ff4626935913ad415eb07882920ad583e8938b6eac1b01dc1fb5609ab4653f40a496052b7e5824aa9560b90e21fdc382560987e63094b03d06f273158160388f50ac074cc42bd943d018600cc2cd5601a78a2cea6c2cd8521d157fe1958b54abfb030c03755fb895a123aafcc82516d157deaeb857aabeb19b433787f6abe72ff43c38bf4ab8b2e445f28be3176e571458755f187422952af7c353061957b625d84fd0ab557ae3f6870110c207cc1df8288abd307cc14455e7972a55e6abc8beeabcb1bb498355e3801a003aaf0c8031902410aaefc203187d577627590ccabb730341928b829ff300347fc846aabb3073412155d7812e566aaeacbed17622e7460590491d8e2f82822d0451815574e5b68b53170a2a0c59b55d180ba017c1e155cf96f60e845a455cd87423e32ae5d0592b932e6c5fe8bf51782300cae28b18ab8f2fc45998b97162a22bc5de55c581c21632ae1c58f091d57065cd8bfd17ea2f046178c02ab7f065cad955bd85822deaaddc873103156e619592aaa02f405c5f58bfd0e76300aadbd4931009) (ReplayFast.packedGroup 6 0x5b5c1fc81972ce15b5e03b80730c9e3c5403756cd8ffe5b1e1749054acd70fec12083710e0e554c3498a3107f257a63ff82e900d935ce17293271eca09dc1c58147029201bc1fc4371997635ac120946d07f635cc358837107660b64144954984b6554a84bcbef22da2cc21b8ccbb1ad60fec6b986b10d4e17f4120946d10e2425c1fc8075028e065c1b8966aa12f01dcaf694ce9ae732ec6b5824128da15d41fd8503088a119c373909707660b64aa482e51ae555261b4826b2a92554612d95e8aa935524ab2907f2aa227bc6c19574a12f32ec2818467097609046b5946d0aea17f41fd844510e2533c84b83f90326051c0cb96712cc207cc1b856618ffa5a421b8c25b0ffe1cc43ed8370a3a30fe40c981970b39425ea3682e5264e35ce7b281cd04ee0e2c0a4896d1116275a120ccbb1ad615d430285fd24c60fec28183c907e60fb41fa81c11ae61ac42308f65212e1b8c37a856110ea587c24982412dba00349bb9223276e458c9cc89d7005a5b32120d523100627d44f691d118f230d402182412b1604a4aed8d18a3a327d44f689f918f230d444996b12b16576c18d831901ae07dc093836504860acc41191d0ac3f18f481b8c951099425e6b58d730d621a9c1fd83ed07e632eca3696d9197635ac1fd8d730d4e51b4b6383fb1976498c6b583f51ae61a9c23080450bfa0fb430281c10aea140c3588f6506c604bc84b95230dba0f24222907f13ea27b46fd8c352c3e208ca92cbc116a6271c58c50978c7a1ffc65985989ae732ec6b585fd07f60fb430283f503820fcca36857524c6140c1e4844523de119c26084bb206e425c14182772cc254940f982392db604bcb6e9295001a4ddc911916327320ca40d48d7313ad549613b828305ca079ca9256618e0259841729525861a0e2c1b3818d21c1425e1fa83ed07e60f247b296d72cc2549437796db04b6084cb6e800d276e4e64093909713ad5b7632087af13c5425e3fe83652b6e090c4f790971b060e2c0a4952792da377400755258ffa1c1c1b18c570d9604bca928f712b56549c7c5566186d21b9c380826b06c604bcad5966104b61e6439984df001a4de44ad916d13ad5b5e1fa83ed07e60f24b6b96db04b61cc43d7800d26ee488c9db91632732275cb66c3a1024e5b32b6dd5252bb6548ca93d0172a4e2014747c82313de3a3c5f256d985c60dc43ff56d786d21b9c380826b06c604bcb3096c784b61e643985661ab5654b440189ef1b0655d45f1916d165940de31e85949ecb0b947b24d6b99760fec51f8a4f0d4e1b843798d6b206d560eaa9957fab52096c398873509be1eea81bca3f088a40dcad493a72afe137c39a83810bc955fead487bb2cc155ee0c993b6a06f179caa48f31206d35ae65d8a3f149e1bcc37d86e109821ac4353926307f6140c22283f307da0b8cabd957f1ad6180403093ed86e225626b5c3ed27da5b1c1b183f507da0fcc2f383c90c2205040b585e5266a137c0068d6b13ad55fe2f384452afe560ca9656bf9e623ff21bec82316fd0dc61be8371051155ee31e957aa74f175439785310f75498e2b7926287f70fecace4d0d805a090a1fdd5a307f61a9cad486b11976140c9f696bf1a1a1bc436f86f90dee46b402285fd0c0a15d42b787ff2d924e9c1f896d2a74f0f241fb93c30312049cb6796d5104a4e9cb3b56d596c22da458f8b5716020c9c93a96d19af2522ab67d27316a55b26b4c83f72d2f21746c653ed8baa212c3974d0dab460fec35886a71976140c2f384451a1a18042fe8a4f24c6130425d86e10df656a41e493ed2d2e064c0c483f106c604b4ad5968920965ab641296acad2f56a4b6a53edad320fdc9f6949d2d520c2c18982e7019d343665d95a32d7e0fec35395a91a1a118430285750ade51b4b6496cf2da25a5c1f896d58ffe5b4e1758f551a920032b4bc3c907ee4f0cb4b8189024e090409456d1ab460fec35395a907921c3402287990e5e1cc426f82752bda1fdc430969706c64f0c09556cf8d4e27cc37187a92bf64c1ab66d01d25295b2665d95a31a1a51b42ba83fb08c21a9cad485032d925b3438695032d955b361fd86a72b4656a435887990e5e1cc426f82792bda0c4c20b96cbad320fdab64c6e30f5253d49834d0dab460fec3538cbb149e498c26086e10df61bccb638d0cad574dbc7fe4d0dab52140c2f38d0d07e218440b285e509be5a32686c3c9088a0d8c1fb93c3031204b4ad59683128234345ad8b2517562dcc8538b409a1b56acb4189412b02343483f8b6b2d562cd2b63c3c90ffe0b9cb62c9712d87275c4ad96c1866a45b2b5fc3fb0d4e32ec3ff957b0ade1664b5ec09d005d55ee52792632af55aee3008060ad73200c60456b785ce4152b5ad6ad100627bc68188250ace2ebab12c06f2c49412e5b58b5107362eb459a8b1716a202cc19f904aad6705bc0b88310ab17562c5a756b197fa2e6c5e08bf51fda300aa81d49d2a055abe157884cac5358a489396ad9e622d6ab55cb83214e2d42b54c41908361a2ab53cb6b10562feaac1c8031e6227d45d48bab174e2c9463c95de9ad73cc45d58ba3164a2c1c5b983491ad54fb643193ec94b32ebc5e08b5314b22c621fdd5a31976560c2ea9645032e0fec0cb969b8c825a32ac1d5832b3959e68158b6cab0732ecad19681147e15d425d84c1097a59e428191ef2b06)) (q (ReplayFast.packedGroup 6 0x190c2bd97271ba1394672795a30d4658cc3828241097a130421784ad09765b749a08643088a3944a3685d52c46589c9cc56238f6241e2728ce4f2b461a8cb198705097a12b425d96dd085e190c12084c12682117472884450af63746051962300c2374412084451b06362ca9387b105920964158822d05120e3cb94972d2e564d545a9572da6aa2d22b95c74924055ca69aa8b4eaa4f0034a9356238182588a728c4452e4e179c2ba8e5128d95c9e2bd80c32c47200c4f78d8300de549ea939398a683190c2228a3f08d60f0402e805f0bc65be49dd90471eaa5ba43d88733270251f414e88752c76200c4f78d032c464d0412183592c4e5c965d78b531c3a2c62b11c34d061a0c3c095838f039a222cab596232a8a281cb23442f9c9e10bcb91c4452e075944b139598ad1f43840958359038110be72795a30d4658cc38293ab097612b42608241088a5c0c302842f28d9589e40189ef1b06564a728c1e706220c3cb13838f06460d4cadb89ef1a76591c5b68b8517be394458c5647ac8e20dab26c7b104b21cc2217d6dd10ae1ec421787270bca5c2cb74442f90a221d416a88570f6258ec3ff968f2da601b404e809f042606642178243039a5932b47d6992d1d5c0ead186a32c66393c38284bd27565c0c2bd5593ab26591e41293bcab272094ac956338dde27cc34996472396119cb79872f286a01743d681912dd11a8ead18e4f048211143878707095a1a8c880d6331f891a8e38386930d463cbc88056338d2627cc5168643108a3c0c39882a526e91a8eb199599224e27bc9de8b632c02360c35156478d2611ac1e09646ae431ed410686daae3f215cb8b85dcae3b079c185571b8c521652b8cc2cf08695c5e2958f50ae2b09e4188571387ae2d5a727ce4f2b395c462cd809520a95c3e17380a0ae1b5c2c2ef9691832a5a42b85c14500d95c26b849398adf7018412f80c100dd5be62ee96f90bc55a2e8e5870b0f2e3aea727d5a30f32393c2818a3f28da119c25d968b2b46393c28191ef08ce12ecb6e82412df61e6451f946d27da15d4b6c970b0c862aac2ea87fd0e6641e413b827906225c22b85c24100415c26006895b284a275c8b1896d2d26438a727d5a30f320904727970590c2213ab81c5df2a56025c0364e4fae0612f438082412b465bec3cc884f1c9e1ff481783c10af60264b73c97113f6256c4a589d72bd70cc4b824e4f8482568c01086430c261e6442797030e025bec25e84bb2dce5b64256903709821ffcb84926d1c9e0d8c99a970b08ba15ec03095d72bd61cb42f1570b888a5c2c825cbdd175a17ac825570bab56201c4f789f713f2362c6bf88932c3a4ee44129225158a2d8c5ae8b0129462d6a727d70b0af64cc4061898f13f631344a589d703520cdc1ca8e4eae1711ac1e0805f2ba2178c0f895d706215c2602e846b0af6031c06580c12b565c1e4b889fb12b6252c4eb9705879645b2b81c2412b465becb7986130c7a58ecb80c80313da379cb7e88252dff2d645ae8d5f16c95bf65e08bf51abe2e6ab7dc6e70d2628b48e5902eadf30644aeb521787c22db2822c12f154e485c0954cc99812411458d8c67066e3322b7bcb6b17d22fec59a8c0717062d443a18ccaadeb16846c356f3a396119c28185dcade32db41e88b84addf077c5a956ed85a61fdab75c6410c8659d2b74c00d02955b9e316885f0d065b962fe8a3eadb32db46038b37170a0cd41e59688acd32e6c5fa8c07178211e4a498fb2aa770f2c5bd53b9a7722d1a3c3c7870efa1de45f7552997e22e5c67c8bbc8f0f2fc43c38bf89977184c2f243fb8c5614ca120c24107f632ec28196db2a5254ec35386b10dbe1be48d6946d2db255faa9dd5291976140c12096db07f60da422291ef08d6119c2fe86050aea51b426084bb0e061bac12d953b2afe1ff4b7285d907164c9cb3456e58e660abcb2f85312dc73364038553b87920fcc1f683f52dba07040069223276e4e649bb895b001e25b487087490d3654ec94a55299976140c12096db07f654a435386b10df246b4a3696d92aa559aea4a966b0b355b661f983ed2db154a665d850304825b6c1fd83690bce111423387030dd6405cb70955307da09aca949531104634445bf5529940e38dca9456e185ca251ab6fc2e503e55b6e37886fd08cd5b5e15382a1051158262f281650c21344e6899609174a2eac7238ba8ac13344cb048f3117f6391c60056959806560e4118bf8a3a30cac5a44d7384b61cd26b5c5e510db0dfc3ff437190462cc2120c3fb1976140c6b5946d04820dc49f6886d0d4e1b8cac1486d997635ac2fe82410a060dc49f6886d28da15d493183fb23de119c26086ef1ae60fac1d982d523a2554c12d957f05121ff411c838b087a06340958f9aa3a351b41d9955304b655fc3fe80d520a935ce2fe946d0c0a35ccaa9957f0ffa4744b4a83f90326051cb4856958792554c03982af20f201bc0e085d90142035c07b89c1064630dcb1c88052c9d37765f68c051bba302a8e8d46d23a20abc83c85d50b2959c65f08c09170e302c5aa969516354fb637a870108cd0dc66b5824107f60dc49f683e907d65b5c23096710e195b5e12083fb27da0fac1f483710e0e59c6aa989f32a2959ae31d93b6a7db0dc41208cbb1ad651b42fe926307f6140cb3586a70d62118438696cd2ce228c417193ecace3) (q (ReplayFast.packedGroup 6 0x3c4fd8971247a27aa665c241043206cc222975f147e11ac23483c100ba017c25e86fd0e06332c42e8d8d10a2213ca87864325ba10d421c835d037d332e665976319fe2d8cb008f4116b533febb8882517d62cdc94e8b52999706ccbbf976319fe2e945d78bab164a2dcc5a08749199533febca85eb15072fac59b8b8516a6077c67f8a82af2b20945ef5763aba2017459a805f2df23b72bafc2190d4e1ac437b91ad149e58b402e8b350ffd34165ac8b6d16c22d945ad8b691a0a2d72ba1c9811bf62094bcb56b59f562e9ab51d743178158ceb518b84abdb2f7c5958b792d2628728e2cc030bd62f6a7d5d63317e93146188830b06ae033a59ac5e323023d520d9c85b036510be1318b2484335674b1d8241166a498c10c842f0d4e1b845278fab0dba17f42ba86e30bce200c4fa89f71bf6225482c8045088a2cdc6018bdf17363b142a0861321d2199442b94091632066c3d99717273231440934fab9f8a1ea45554219ab3a0864b1d426384063eaa10cc241166a498c21797952d6a11849a1946d0aea1ac43538445238a1bd4401821913ea31e4af6877504c65e64ba9426385b2098c14455ed90c247ec42985232bd9098e3d3879904c50866b6c880313ea31e46fd97992ebe20945ac8b1f16ca2cec5ab8b5d08f23d7c10c84a2aebf0c44189970785ce5c1a8e2c241166a498c21797952d6a11849a185750a0611148e2870ca68740dc801852f092147162b085e72686540c40189ef13ea34ec6fd8c792f2e57e48e2974b2ebe0e6cbb151c5ab1220dc3e0882516b22d948e28b5caf3309e4ac487750e6241629a1c8750926200c4fa8dfb18f2568cb6e97972f32190c9a1579990a61dd4ac4579797ea2f046018bdf1e6a2e6ab5ac4452c76179cb5a5795966a58ec2fe85e7088a5ad2bc9c825163e4ba45b2534d866a11e49a657918fde10eabc7c5b92661055e0ab840caf1b2ff45ec807917515e2e31485dcaf131cf43e55787871e5e160518310af07026c017578192ce279abbfcb6d16c217ac5ad43d196ca0f445be577d90522d6a337c66f0cda53e6a7c8730aef720a44108b6c80b3137c02c577985960a2202bc4df00ad5dde5aa833d170d5dd613f83c4aee72d6cbb8c825175d2cd659a959caedf137c31585dc9e13184c784576d8e625dae03787baaed32dcc5c2807916f15d9e5b4882b17f155665f78b95215e556424f57658bbe178c3208f50aec72d645b08f3516c95d868f286c3198a0824032575f967e2d1c79a8b4aaebb010c1b28242aeb72ee47438b10a0e741cc5dd5759962a555471c57578f9a09b43e45755960e2c948598b72aea72fd4ba8cbc12e9f33e45cd574d82760182682c54108f201e4682849eae9720945ae4e319c621b1a59acb350c8657eeb8585deab1320945ac8b65209733e45ae4b35885e1a9c8258463166a18b42ef95a3184e372c805c00d027e3d66b2680609be71e644294ce1801e31344fe89d7133a25c4401854108f233826e5c06f2d192cd659a904b2b46309c217846108c61ac43538241088a1ffc9a188752e9618f442295fb0e6244043868f5901320034805857b053a17441ac8243006a56246e58c0717ea2f046f98b9a9b975a1c40189f51bf620945ac8dcb16c133466688a329eb300c4037802d05d6097c16a8f58ae97177c7e295d7013e1c34a8182eaa68728b4428884f0c7a1dd43d8800d1f1653049bc899d228f200c677c47919dd2cd6ad1842f0d4e1e648258c2708c21bd402286dd0d62090422287ff0042400c427861310c25b9c04c82e7013a00342bd8363051659342e896d9024a418c0cd8151228e2dac59a8bf317062d44196820307964d0c70b5147a0fe42044f789f513da27dc6c58dfb186a22548a3973f104a28dc5408b59163e2d8459d8b57217a452c71594611839248e0b1892299db11e4676574986c60492b83c3232e0d5cfe5ae8b75079649c2b2dc395143a003a825d04b0c5a10bc35385dd0bbe58b425e84bb0d0a057cb2ccf550ffd55f65d38b9f1abe2e227dfc16d1f7d4d6602d813f00de097a825c42f0d4e568c613965b08be1bec26084bd2e7e55f422287ff26b221d4b2c8613108a1cbcb1285db01320034173809d2c9a0184ba5904b180e2ebc5a98b190166380a825d74b2e92412aba5c1b5024d5d2683f89ed1bce5d2c0b981b52e915d2e0b481272e932094b0a5741a1222b72b2cc6a70ffe309c12085df10ae027c3d89658a6b3309c1208445109e5d043d89358ae8f20945b05745904a2d6aba1cbb50bd62e7aba0cc270482214c3d8800d2cb359649cc573f8d4e1bccb2d56258c8258944f5573d9ea25c5c3208852aafb18f42ee957d2c595cee445869b0e9a531ea6381e2ae73380c0ad8f30ab7b56f45965737a1c625b2b9ace87163531fe707833118fd5cce04a802eae630f2c5b9572f87965ca65ba8e8716055c8e1b38aa2ac6717ac5eb4e4f869a0c3a217ce4f085e58ccb9157278e5e0aa439a570390522d8ab19d6e50c5a5bcc2ee85df097a12ec1e08685030a54aa217ce4f088a10bcb8153419ba21df4728c82916d137464148b648d473034402442fab461a8cb198e4f0e0a12f4256842f0c8612ecb6e84c1048211149a0963b1ca21ff46e8946d2c9a589e70695269ba3111472795a30d4658cc38284bd085e12b425d96dd048213049a0963b08ba) (ReplayFast.packedGroup 6 0x56e44d55589adde2cda9e3c00f12b626ac4fd877524654dae5f58b3725722d4a90fc06f00e201b43dc4c4590d63112820c0e126d54086a9a8bc09c9f47145d54d8590462e545f78cf917753326b08800e95772fe45bf8abb166115ce60d824105ca4f1c2b985030aea51b499390211ec915ce9e38c1b05ca09042228cc9243e393c6c284bd0ae6169440688132396119cb79830f268e460402f81f1133a01bc4b689eb00e227f481986ed0dfe4de4427800f08f21dd43a48f7a9b0b393c60d93c71992487c222857b2662030cac486eb0dca1bb4007895b133a25b44f58c4d131e1d242a08d85208156269e3857b01864cc47278c1b1992487c12095892396119cb7994352e5640cc31d84912432166ab95c6130af6030c9989343133a25b44f58971131e27f423c906b131226346c18c792e56396400786ff12b5580e6f388232bcd5716ae28be6ab13032c90f82e508ba4c9c03083850ffe096c34a4e4fa78e33242db91ed01860904bd14cc998364f1c1728445199212f42b9958923965bcc9a396031c9e315cb0b57a585ca0ec4ab94e4f8c261c2c17289d712da27ac6268803111627bc0e68d831c9e4cdc34d89fb131e20bc7535603a78e332425e8c1b0ae65624b79861323964d1cbc785a113ae263c74489fcab131ac42318f64a0c722ec4dc4cc9a78e15ec0658cc90482306c831921f01865624b7991cb230211144eb803300de27ac03896030c9e4404b39558985ca111422e932700c20e146b0825b04ae051c4eb89eb00e259ca831ccc9278e15ec06180cb2662306c120844520c6562427b845d2302177430989d700de27ac038898f2a2e57864b8807100de26749a197a529815626172932700c20e1412d89d72bc225b2831d7ad05ca1a9c358846320c64c9cac457ad888a589c17286b108c2118c994932700c20c8c1c2825b13ae26744f58c4d12e2003c4d585410eee5e6e39e923a9993090460d93c70af65e6c0618cc92de618b4a194cc98af65e6c06180cb26620b94222845d264e01841c2825b135658fc316882719915e960708fbaaf37030c06582e508c64c9c0309589870a096cb0b53c7983609049e38503147e293c99386e10dee1bcc6b081492b11584661789aa85c30b8412153c7983609049e39347088a5e6c23496110dfa5e947b557aba02e5e9c34d8c671b0628244ef97ab166e2fd46018bfd170a1ddc74857ab904620dc54d97a98bd62ea2bd3d39317d53dae7fe896d001e27ac62687491ed601e2bd2d3472f4706cca19579f90422faab08cc1b04824f1c9a384452f3e5842b13c9d700de01c40369626abc326acaf089eaaf3f306c12093c7268e5e7ca1957a1828e18bc2f0579f8c5a1772bcec1472c0d5e6e60d921f85ca5e62563c2e50762487c56357998d4e1ffaab8c62d2ae15e563cc9060aec701c4ae5575f8c565a96aa995cb8e5e5c9c3dd55898d620b9437d845f264e3d941c28d612112096c4eb895b135625c4028800ea78f0b9427b83c1264e1ac41c28d611eca0524844825b2c0940d603b9034a47f5be42bd4ef597ea300c59b8b851bd71df46f846cb8d96302a665ce691639306e10c959c966b287459e4a83adf253f47a880752bad29ee5bf8bef143a2cc2491d72700b23bd2365cb6f17ee48fc60242198432090449186df0dd6472c233846900ba140c59a96f90ffe15ec3658a829247090410c8ccb1246562460d84bd095a1c0c53d90371e0a2174903832306a2214430992a117d62cdc5e08b531bd62c62950c825208f4f1c59d4deb83be3b649504c1ba396119cb79805d0a0650d432186412df2411cb74857b1fde1ec4541c80d109d29ee49182410432332cac48a7b088a1c0c60d8a8316d9306e10c87030482332c491958914f637ac2f3882516c658045b493bd16762d5c6ae8c1b1a2137ae38184bd2b1229ec2bd80a3104a2d8c58f960116d22cec5ab8d5d07420ce46f555898dfa5b6c42c802123960174a1a884f0c8619043d396e894f729ec8e584670e12017428195d106aa2cd4b7c830c94f706cc3818a7b16da2fac5ef8bf518062cdc931cb8504c60f2c19689271282475253dc703088a209453d4cff965a48f45bd4a7b96c62c7c5b493bd16ae1a6c6c189df1d221dd4427880f154e252a491c2191996090435386b10de21bdc23187ff14f6217490388510c26190c31e864119fe248cac485d52d4a572a491c85d24c6204cbaf8b351246178aae3d5c7169d5a96b93950eab1315ec7a0c09905d533fe6c68351293a15cc1894a7b8432332c35387ff0dee1be437886b1048206cc2228cff077e29ec931946d26863d04af68b5916da2d845b28b6916ba11e42a0849f12be329cad195892e4e1dd482e55ed904a5a927a0c5d510ae5c5c3d8872b05c70b8c1444a7b8432332c35386f10df21ffc12081b319fe1bdc2228a7b2ebe2cd42f1813f05d529ee9a1857b014629ec5ac8b1f16da2d845b28b6916762d745ab84790a820e84af64a7bad4a028cb498a7b17e22ccc5c08b4f06720bdc48b8c3504c529eeb4980a31e822cbc5be8b4b06720bdc6c5893f14f55d7e4068851109e5cf432186410f62543e00682ea9e835a4c0518f412d9e543c5938a1d16e9543ebaf8b23164211e42a083252a1d5d7e50e8b7108f21504193950eabdb0ce4a87d15305ed3d065eb95ed17b533fe797895b1296)))) (q (q (ReplayFast.packedGroup 6 0x5c44170850319d25cdcbd4c6eb08cd5de61a28b18ae6f5c4481c8ce905c251b4b1282410bae140c10c836924860b9417484670e06502c011893b12b6003c4f5896d222a25c2674c2412c4a06cc30986df2f32306c1748c4d001e27f46748970a0730b84281903908d65cdc170946d05c2175c1209778ae6f40e4b7282e0a0735c44b1282e10baa1a9c36f973720721cbcaa957799836490cbafc2e920655cdeb1286df0d4e5c4417085d52ebd5c46b1296db85c2140cb6d570d96b22c8c5c9826316e15c16ba38bdead570aa415286daacd7049c1b3562585c2090460d966b0a061114b55846b2f320ba4a19806d2c495aae2eb946d24860ba4b0b566b85c2090460d85730baa179c222966b0ffa0ba4a05873513ae0cac12d946d2d5559ae2eb838d2f32096ca368a3eacbf16fc99852dd90ba10e496e884eac87033c55156138b4a59aaaacca9b10465562abcd61316fd54eebd48bd8aa330b941d8835129070e1414e843499c352046708060a6af520c342534d8512527c3f78688a56738cc583527daa762d8a118c2cf086608c415847798e761de478351c1ae421c3a880c8031ef327b46f396fc9ed74c9c1c24ce184ae5de2618cb95186255e2394c5230a621fda27bd41319f10bee42c8fa085c3590c60d824105c20bec63685dd190e50cc42b87270ffd12b682a903285f7090460d84f70c260b841c784ad0ae6111439481b3220218f4be48c4d12e227f4007899313d633a47b5896d0e921a6c4d789b91bce24846af899d097a1c0c2bd895b0146077c17d472998365ec43948241183612b42948f5d23961bac1bb87fe8e53306c25686a70dbe01641bb895885c312b460d8573048213dc1708c6d0bba177ca4d8993005e01bc036802d00e200cc4f5814104b635bc2cf872903664a4c4288c4d13f649f4406880f266a03344c7857b1c023ff2394c7bb2cbe1b7c8e542e18c2613dc1208c1b095a0da42b98ce10366440431e97c9189a25c44fe800f132600c4011893b00de00b44f58ce912da3de42f18acb0ffa0e140fa825b0e52213c88a880f10ba0b844ad4f7992da24ec011836923961c0c77ed11512b533a622286f723822672670c2412fa2306a565cf790e6913de12084ad09ee19be42c8efc89ef12b43788c1b0dfa5ef2256d64326ae306c2b98241088a2b2c33784ad19c213dc7ae93472302275c4c9806f00e233a227bc4452f9e13dca8c97c92c4d338633784ad1836111467093472c4d338633784ad0482306c56584450bb60e1c1749626895b306cb2184ad19c24fb427b93470bc60dec39987992865338625682411836590c565866f0ae60e3c6708f5d268e275c4c9973712b53d763fe85db1eb9338622297cf09ee33843cc97c90e6221e412d83b500c13386be785db2f6a0e3412d825d00c20ed40b688792e1a58f2256cacb0c264d5c60d8573088a12b49f6870109ee4d1c8c089d7132624bc49d806f12e226744f58071065620144fa89ed1bf6379c41089cd0c7a18b4a608c4d08f23eec8dd8fb3093e14dc63e44ada6ae19bc38584ad097a2b2cb218c1b0ae609042228ce10f325f24b82887899c31114bd884f70bb60f041c383890af60ba412d9711206621e403081b9256519be565964326ae306c12084450d4e016433786f50df64d34be784f719c25466be785db00b20ddc1c6825b04ba01840b694332f9a58f21bbc2e906ee5db29a6d34d19c318f431697c919c14d36a8c95ca8cdf2b2cb2193571836090433797cb0de64d34be8d7b12a33176cbda8386a69b18f4be489fd13ae25c485bc95b269a2672337c6a71596590c60d82412f961bcc85b97cf09ee58b4be785db2f6a0e34337825b032a01b4030816d014119bebe785db00b20e3412d825d0e560184b1e83b52a3205b4819866f0af55f3e2f1837b0e6942de3538c1b0f325f24398806f216e2562be5c6a71596590c9ab8c1b088a1c3423097cb2f755f360ca80a0af97190cb1297c98c860ba40a490f12c792b2eb218c1b0ae609042228c6d0bba177ca4d84f709be051c12d8acb2f924fb4be583852816275c0378ce9865633a2be5cc6d076650cc0a3932113ae3034674cce92a4d5f2656585732c86306ca4d825b26ae090422287072f920e146b796df0fb60a22be4cc6d076621e64eb899312da256c8ed81df10f12b2e2b996431836526c12d85df028e177426f8c6d26ae1a9c35887310eea5f2437d8acb05120b54164962b13ae25c44ce8c0d100a33bc4fe57c99836590ca4d825b0d4e1cc43ba8c6d26ae275c4b892e912b55f1e16e87f6af8b3eecbe1d1bb18f95bb63d388612dd95f062ee85df09ee05040305643ac86306abdfd0dd268e585ab45c6e70dd25a2abded1cb2f614d5e9ab910118361a4cbddd03d286544064f9824122021ea42569003091d5ed61749432af634d1ca195357a6ae306cbd886e72de65ed4aa957b991161a6c3a19588af6f2fec5f28b4d21c62cc2bdac6e723964d1c22296eb80de5baabd8d357183615cca7e81492f615ece29685310db55ec62229610a6af306c2b982410d4e1b7437186e129fa554c0a4971f0c5a275c4ce8ab3001e26ac4f58c4d20fa1dd439e9356af5f20846014e31840638c2bd6cbf716722e745e18b8724b22c6abd1d7972e573704b58556793ae264c4b6956712b55bbe11682b0ac23275c4c9896d001e) (ReplayFast.packedGroup 6 0x2f6485787c8b01b0c8cc069068b02b18bc2ef5813904a2dbac04d7bb3012583ac08c6290b52165aa4cc6910e721d443a786b9188207a40a89499284d603e35787632649603606283128967167c2598598a2eb226c8ba580bafda51b48e357e381965f8ac04d7bb2b6160160c09804b00f035c74b580582f60412c01c5fd2f1d600619a8b1eafff1ab410c49b193620e2abfed4810bc61c948d680d52fd55fee1eb8b84aff3357c5e14a73a85620845fa8a7317095fde2d68cb2afeb03141b357eda8da177a84bc0210de61bd431e8613212d33b66768b9aa12f425ca9157df9d82396284bcc312fda200a677c6f519de0f241f69096ad870fd41f9800d2d85425e4a3952d2102425a677c6f30dea008432086430c7a5f7c4308fa1109e458c7c59379001a53043ba832b19dd5f7e3fe97df0292490c1c383c700ba05c4bf9c4e3268d5f7e037857299db2e242f58b8e8e5358f4636421195e608422b9d37913ae256c9db9377133a00cc6718c1519da27f2108c2410d721bd40f786f51442073437997bb04fa0a0c06a821100e25b0c2b980210e520644422886105624ddc8b193991f160e84bef56c387920fcc1fa96c326f11ca651080d50ae600840c887290c7a3e84427937913ae256ca608775066a33be4048cef1339425e4119096afe319049f557e9afd20e1abf6c8232fda2fd4bf7cb9b08f22f02bf6c9f518f2208c5fa8e59166d5fae1e496c4afd3175c01057e792b645b49bc57e58c32357a06ac2e901a95eeeaa986912f755f8ea36857eac4b0b940a4962518d95f86b99857cafbf3dcc4c957dd97fa3b9c60157db829231b492183870bca51b4b5d81712fb313e430851118afe44442bb57d7ad761a1e34484c30d0d4cce99988028ae728842b981eeafab00344eb57d3ad76526abe8d1670c214afe3ce92bead7717fcb5d57cf90422e6abe6c59f01de174abded37f0b3d5ed626f879b0e5d5ea62fe8576af470d2c58c57998aee15fc06485d0ae930b940a48c6d0186589430181ed1ec95c463018f64ad4b490ca3648b383a207f445953bf80be4efab45c617189958a6017859eac4b179427c93272c2335841c582a704c154be8fd8060983716542d680f2928f2fd459b8c07170a54bc5a9487985060f1a2b9c283071111b61a88aa285c33f14ad142418432090417085030dbe5ea2120c241043211b42b98fc510ae5c5c3d9940905c2306c2818f152f3a1792353cb9d17c2467c6024573ab3a0b8423682410d4e51b42b985d924865a943fe96248ae71a9c10c846d05c2140c2b9824128da15d4b6d84450bca05244a388790d2658424a3c2190ae65a2caa946a78ae628fc170457388da0b8412086a70ae651b460d89470bb25a94b12c25b2c49251e17085730432306c353946d0dba11b42f28d730292487a2b9c2190dc21a9c23682e10a06179c222962d0bca05942b9962884330b84281821908d6251c60d56df82ca1792b5fc3e1248d5ab60229748a40348040305609964e39a45dc4efdad5a53324a3c21908da0b842818241128e3bf437b81b32c5a58229f1cba30a822e2277ec9470d4e086423682e10a06090422296bf1dfa18440a0916727c6215a77ec5e70c0201846b985d91dfa490ab5fc5e7299a208c1bb49478d4e086423682e10a06251c37b962d0bca05942b953eda64e0b94628494784320b8428185e7048211144a38061028205c41c38efd85d238c24a3c24105c21a9c4a393ec9c635afc4eb494788da0904010821905c2140c379962d08da17940b286a70ae721e4030437984062c921bbcbfb1e622ea2171c55107f508661bb82190ae611b417085031c6247bc1bb824110a22174010946d0aea1114b6d846709761c0c77e81492e22251cb6f8379070601bc1715711828e05241b493212dba256c9cc937922c6003c4b680231276445277ec3692486502c174826b12da003c4b8802312763bf2718c46d06ee09042b988570eea008417085fd0ade111437c86f72f324d0c60d82e9001e27f44ce8971189a256c2a084791c6155660f3830e86ef306c170955904820ddab6dcf6505ca09dc7b55559adb615ce170946d08da140c12084450ae65564b888c1b2f6a5e8cb5257b5a8da5ed43fe92432f470524b1355598ae60b842fe856f08da140c12084450d4e11849a18c1b2e225ed4bd19523100627d46fd9558af6b17f4a36825b1ae617648d694baae2309042b9846d004115ce17082410ae6306c1bbd55328da0ddc3fe92432acf0524a1953edaaa60dde6b9825b0bb2137c9218377071121e66b995528d6300cc017859c8ae7559c17086b10a0609042228c1b0ae64fb443c9552ad4b179492182e92c0921e6a36825b2c4a1ff4921814910f1559e35882e128da18142818241088a306c2b993ed29025524b5283870292559ab52c3692dbe0ba4670807104d601b4b3989d6aa93096c0f995488d630b8412086a718361ac4aa99625a8da1cd42ec97b52485552616c948105111ac6aa4946c88db589417085032f7a11b437b846a88db5ef4358863b0c7a5894b8882e10baa140c23686a70dbe5a92be5cc7b04c55ef6358863d0c520b842eb82410ade51b460d924305d212b2b9bd5f9180546b6a408388a0732e545ec8eb517dd33a65ac8b611d6a2d92358c2e10a0633a423582e10a06589467486a70d6246b2674d0392c4a)) (q (ReplayFast.packedGroup 6 0x1c0489795490c2609b49ab82d704b6017c881814905d25f6c06a85e507660a0c26f88710ab6533c9f380bd04265d72aa4c6130bfa5522bfecffd0bd631329f3c2e92fb64f9c00657a3a802137439a559580c24c9c0b78312a8335064030555182821792a00c2e528020182897c15d0e02184caa485e710422e6c8978baea227155c8895357876e0b5c9ab554998da440a9abc25b03ce0a224d8c2e5264e26c297bc5651c9505760ae964ea56f052417497db1a960e3431f825d001940c617497da9b4b013462089791b4939f63c692b69b4b30742a28e7c944b327c22c483b983a15140d08660875b05244eb415db0120574bcf426da8da526a0aed8090e16554c13691f70f7e20ec1d687390ec21f8c3f288a328da28946cc815d165e4ae45a5415db0121c2c6cc912728da1ce46fe8da502ba476c640cc8123cd37f659d92b9163d36960a097fc9b3351b4bf180cb2b2928962da868d02ce47b21d6d56d2aa609b497b82411076602438591f70f7e05741fe95b1105220845338af5166e28945a9958906824ae440289ef1b06362c34f947505f20bd427881590759289667997a320611886bf1806082bb1c444108c4914ce2bd459b8b851bfa27d463c8da502ba2d4cac48d9882bb2cdc5c28dfd13f2224c4fb8895068e2bd45588a6705da18846798b191d4e06a48be840902ba289297bc24130125ea4385483bb0121c2caa9826d23ee20ecab651f78ebe13742aa845d0c06142241dd55304da184c41d876128da5fb48448e0d23ce15fa41dd8090e16554c136861325ee0904ad8882110762cdc6f88b8526ae1e6c3ce939907d6051c8fb95492fd94d5ea40861326ae608ca4d82d92aa1608eaa4946cb04301fc040840aab37177cc0e857f2e16566ab45c40b264e0b941e49840a6af184c99382e507b631b48da968b13f90f6ea36825b07b61cca97bc5b50bfa347c97b93570fc621ac0af8185048260840de8579017a00ca136c26d2ad94f6e006895a9b334ae41a38dfd13de360c6c582f51ed21a7c1cf84f121991d6628686c087b717641c5434b89ba1554284426db0125e7c1a5826d27b60f6c6cc974087b740441ed93db3012554c38595b1104231244018b8513de360c68191e7210a0cd44fa8c7913de362c6c18ab114ce1c4424b87bf0eb240c43af84dd0aaa14242f38f3128ef113c6608e588eb3299c5a995891dae51d43ac5031a3ee0f248b6483d812e0c421edd3db04da6024aa9870b1bfa27bc4fb8d83112a479cba090111bfa27d463c8da5306e27bc6c18dbb13ee2254681834707fa1c4424b87bf10423124a3b8b532516421451283db107a1884360875f09ba155428485e70cba14348184a2593da33d441489f91126210c512878d21e94f6e19a955330121c2c2ac9835304618bc315983d30724f6aa97c8a32a5d47dea4e82e523ee308a9edd5b110422e149cc886b29021e7416983e927b610e2c1ec82115e960e63df901107fa20144fa8c79306e27bc6c18dbb0e2260f2c11d809100a27d46a695530e1660e4c1f880513ea31e42ac98351042608c5c25843a64e0b94c20c38723ef0e140a091f6b07f404440283fd13ea31e4c1b89ef1b0636ec2ac98350e221efcc1ec82128ee2d4c310916c9c0f27dc44a89ef1b0606a4703866509d21a6a136c26d2ad960d63af8241222560c6c168c4084db09b41a5c821166d09b6401834b306a6024385833504d9187e2a2866484db27d44f78d831a9a125c4108af5175e2f7c30f89ff03ba09b450d49cb81ae040230fc9f518f23694c1b89ef1b0636ec68186170c361874898983111610d2e40198090e161564c1a86132aa627bc4fa8d831a9a31e48f389cb22260d2c4108da530462e1431083470c3d608e73598229b4b08043c786c28c430f24b7882e5264e0e141c3825b03e24224188461f93ea31e4c1b89ef1b0636ec4fc88931a06184c5128da51782187c5d78bc1307618849698c42944b27e444989ef1b062892c1dcbaf08ae5334a84c4f30d350d2e2ac9839068e0d2c5649509157160e6040807d04060892c11c55910d6608c3b091fab04701840dc97d6a3ef096c03051138ebe13742ff8508939727d463c983713de360c6dd8d4d1b16184c38887bf222620845a98baf2b120d048fb94772572299434f87750f1a2e142789823139618845e05837805600a4362511395820d048895835b0125e7aa84c5c32a1160ce26e85089b4b16a46d25831997e07f2c11c86b0ab216a4c1186830ec25aeabd4c5b52f51479e2228ed1043143d662091e721ea3072c17c27703e1289651289fe9b4b27b461a89f518f2080c3628da5063d44c630e913083fb001c0fe84810d8960b622b87530d3560ae86b95dd834e199228ac51508811d661a08759139e22a405a82f8a3ef077c1a0880513de360c34f844f13ea31e46c592b9239a51d48fb547783be0d0440289ef1b061a7c95c84f113ea31e46a68a6513f2224c6c594770f1a272c1ed8a252bb9272e1a0823f139651d43ac547783be0d0440289ef1b061a7c22789f518f2362c95c91cd1ed247dea3b91f705f160a60c2982782be06f2c12c5fd25ed608e43585590b5218a48fd96bb0d0502160ef8084b043347c2ac85b50bfa4bdc9ab87e3030a057c12081bd099204642bc581f8b4215dac0ec0c30afd606e7348b1eb0334954360581797f2) (q (ReplayFast.packedGroup 6 0xb942f385ff2d7615a499381e72f0920ee41d95529bf3079cb5d96629bef17fc2a9868294db20845e0483bacc60b9430085ff2d764c9c0f3825b01aa550a0aeca6d02ba302c41d87011bee40b46048bf7173a200c4f68de70c265fe4605863b0c7e532c1f4954f256e27326fbc15d181640b40ae980917da29b4309883b0e022e746fb8c09100627bc6058bf71b062e1c824887123ce27b46f38df916aa5ddcbfc83a110462ffc31d863f29960b443ce825d257a228c30294faa57b1fdc8b587329bf32fb43808b9d170e41246fc979928da4d5cb174df997da184c5ce8c0917c24124a738b1b1d4e179c6fc504997621154ab74df7907605745368701173a2fdc3148bc31812184c999483b82ba302c41d902c990327bc6c191e72f5120eec04870b092e057459c8c0b14da184c5f68c0914d62be441d8c8117c237dc2b1904916aa55940ef8341257247dc40287530eaa52044f789ed1b06379c34f91651786327c6fac0531be9459631d863f30b541265f682e50762200c8b289ef1b06479c6fcd81d139937de5368613301205745fb8c09176217ac40189f7112a197c6fb8b5506824af26fbc80313ee22544f68de7186a27bc681985f05ca0ec446882ed07fa184c6b083c907d20cd410194cb063e18ec0bb944b1785320641d815d30121c2c6058a6d181218ac317886b0ab2532c1698df716722fb464095629bef0b4c39c90490f3a5692640c62b0c5e532c1f48bed05ca0ec4a418c811bf211bc4fa8c79207520eec04870b092e057459c8c0b14da184c5f68bf7181229ac57c87bf170e37dcada8347134a27bc4fa8d831b1631e48f3917310762f84bec9569163633cc7588b54aad33a9c0d485ef0be255a433157d98c2629ac57c8bb1305a17ac945865d2ad331044ba85450a221d6241dcc092b6a27bc5c38c0b2f5218ac31794cb0f7e2ec4aa7983510764c9cbec483b97da362c59c8c09068e2ad45358af916aa55a441d89d0afb30b94c1a825d071650042ed8141299d29b60ae8c0b14da40b266cc5bd266129b60ae985d02ba302c66c8a6d176251b4aa783b3303d29b62f3815d14da302cc048c092bfe4af65f68c09100627bc5aa8a41173a1c0459c92b903be20c46914a6d82ba302c66c82e5076229b4c2e9165a8da208c5ff825b30be0e2a536c15d30ba05745d88cd90762302cc048bed1812179c5368be1100627bc68192bd06460cd459c8701173a459474052bd82ba60245f68c09257a1c045ce845526e14af6c04815d18121c2c24b8bf717da200c59c89f518f22ad45358af926e2113c660903a94db302cc2c954e8c3f2284620823f12ea068430f483b83be4af20fec8a1188229b44aa887712ea20ec30c81fc99b30574c048bed18165f648168c0b071e208c5ff8c0919b209b413f83b716aa5ddcc2e8c09100a27bc6c58c0b10462ffc136876100be17f44388cb905ea028c0ef8b390e02617c2f284df0ab61fdc3ce94cb27ce01b2c2fc149139933666048bb130ba0e3c2f3985f264e13e466c89ccb0bf2d54bbb880513de340c6c58c6305ea2e740ef870116715f660ae8c0b205a0574bec985d98da2732beccc0b170e3024b1788252fb22dba6fbc15d1bee3022becd8590f7e5f64c2d89cd09be3362becc1472fb2607cbf657d9828e179c6058ab514d62be45d8880313de27445aa82e51ac2064c4e680a10bca05bcbec585ba996273412e80d4b0b35aecc0fc25b01aa2732b27c69f19fa4d7a877c19721dd58f615383868fa3136428487d10a65582e496831eabeb095c1c24c81887210d433881bb064601044048c810991533e451879d20f14c56a4083e90871483e1a681e7048544be34a903ca2070cf4a7d51019abe2672706c08300fe19920aed5532c9e6024bcf815d2b6137fe2fe85770afe032c45180612b360b5cafa42198bfa5e2c8e5981e82bb37fc897815d0e02208440189ed1bce5bf410c89b1a56e27aa10cd85904322084897880313da379c0ae87011c1a26c44f78d832dfa27dc44a8c351b162d4c1e488430eea44044f58c6d262a58f41f48c0d170a21c4a3a83c915ea2ac4533808d029231b498a93471a9658f426e855b299e1ce4451928f0d363be40a88453241d44065ef87013012179ca36865d0ec20b5c12d853513d61fdcb05841501a926c6706815d26ae26c4a3684dd268e440a10cce0d225e60240ae87010bfa0864c0f88212201607e2fe981e95ab020c03e8ad508f21292929c47920d5086610c91cb24a6228a4d8d357136161660ae87012f9d615ea409840936351b4c21940100c20e04bf189b104313836706964eb06b155cc1a4e0d8e2260240ae87010f7e20845338af517d62e6c5d78e0d08aa3a04401827113de340c631973909e64332897d12f2c9d538605e94e0b0ab082436153578ec24d5ac29c3ad0bc944be8979552b0a30edc0f3982385ca0c2a706ce0d3045613e636805b05ca0edc0f395428c47060c31145478e861d4c41a8ae914b62e545d484550bea4b64620889912ea00e42a3584d80e2138ac25d6bb0d1261260af85deb08f51b4bf685dd09ba42242bf423982de5acc11c830cb08b21ac42a512fa25e56c2c1fc82516b120f6173883ca25f184cc04815d0e0244bc39c876104da200c4f78d83104260e65f598239736371c5d7512fb01244bcbcf554989ba05bc030512f82ba) (ReplayFast.packedGroup 6 0xa5600c80d317c20574602980917da302c3a48bf7156a29ac57c96510e0a125c5c3862316aa5ddc70783a11cf227bc4fa89ed03c2360c69d8c791bce37748f38d110bce17ac2f785f119722ec44528c41014625442bc84590b7a168c21f96711786161c362829522b1188e00c80d317c20574602980917da302c5fb96510e0a1c1c10a8623163606a4401834929fe27bc4fb81cd1b0635fc8f3882516de21bc5e189151762292405197110afd245640189ef1b0606a43a4834913f2224c77d89ed1bce30d44fa8c791e6e2ad45358af90bd626c4c168cc51d4e18649f7486f900627bc6c18d3b03521d241a489f911263bec4fb88951afe27d479b8a6b15f2125c2c1886f1762168c2be91b50146179c08393131c0e00f41d291c290df0d243a485eb136260b475388a1114a2afc4cb889b0c4e20ee01e819e8c4700640698be130122fb4605815d180a5944382870706a6200ca7f89ef039a360c6818d3b23ce33cc3114625a89a51b2311cbb10bd64c4c1c78c6f0625034eb2888030ca6057400c8c0530122fb4605874917ee29ac57c96510e0e085438289ef13ea27b44fb8d831a0634ec6c58f3718f2379c6bf8ddd1aba479c0698bc30c462d540f0895707fa20ec58d834318b6267c6628915176217f42da8579014629843128e869077302c1ac81bb0b8600fc097883b2f522ec241dc0a316aa15a441995ff1971188e00c8c0b30122fb40ae8c0513de360c6ae81cd0e0e20ec00c80d31786302cc048bed17ee057460289ef1b0635740e691e713f2224c4fb8d7f13da379c4fa8c791e6e194c3a48ab514d62be4b288705092e1c1c10a8b8710de20949138b6f176260b4662862316360d244d8895d0b12161c06f80db146a2b8c0eb93f8946b2284620823f12ea1e042a1923a92bb194c24b861312ba099471a819b2fad26c62fa8f1e92bb228462089971132189401e98048c470d4c2e1803f0c46184c2c4858701ae11bc51a812c8c47170c1a98df72651034ec04801917da27bc6c191e7181605746028d5d1bba34ec32987492ca21c1438386290b52034c5aa81e112ae257458d899f176217f43118d1e933f4b644198d5a922b26644cf8c41122a13a43e48f010f9d25762d48359037600fc09797330259255e5aa8a6b15f22e1cbbb83a11a2232e4277815b0aca455a069d80902ba00646058bed180a360c6ae81cd0e0e034c41dc34d0b3b376481640d3b012057438286290032302c383886f104a489c41d8b6e8033602400c979e8093019483a91ae80335944401815d01a60064a15882113da33d44fa8c7917ea557c5e0877d1b5a38fc7494019b012057438387052ca20064069804910422d4c6ed980902ba1c1c38296510032034c024942b0b3a20845fa877d13da33d4421953f2b620f2441fd2b7286516764108a6715622bd45fa8bdf16a61df430d832b10822014104820713de27d44f68d831a06362c63c8c3528ea36cc898846f0b3a2eba024c049285655b43be8821100627b467a88432a7e56c41e489b0809320fcbd7956d069a0bb42c18497042a1df44108a6715622bd45ef8b190c36187440189ef13ea360c6818f3718f2479c8728db31b5a20a40248b6d175e168cc28946d0aed012619b8eb7041244ac4588049197e5cec2278480907f16c401f96b7107e55b42d886132f5e200c4f789f51b0631e48f38db3275e3a7a41fd4e719b253dcab940d3b012034cbcf4623a2f615e2069d56d02ba6024b2887051042034c4018c030efa27d44f68c7919ea379c6d98dad108611bc3118f2114d9188e31485a90b29034e0ae98092ca21c1441f80d289771a1425d97a881a75944401815d20222084601877d15ea299c00c98092ca21c1438389ef13ea27b46c18d031e6e31e461a91e71b6636b4237851712ae2d4c3118a6d307616144ae865306b206ec2e1803f025e04b426480a3012a034c29a856902a25d5c2fc462395ea2ac432985833022035c2cb82090c45255e309895692bb2c6419b956292af0d344148b6d1bf2376241fcc811005165e195831a80330574c0496510e0a00644ab979f2ada20846018b850b2e2d4c19e8e0f13ea27b463c8cf5186a36cc2378a730b3b184caaf883f0b4634642ce45979006208460189ef13ea27b46c18c7919ea479c6d995af19e611bca9f85970c2629ca2cbc2e504da017c1db825b30860e2c06a818f01e629ccaaf85a30b2d255ec04815d0e0a594400c956d12ae184c8244957af3e40444108c03170a200c5ef89ef13ea27b46818f3718f233d46d98dad2b5e255caaf8a7292af300c3be90e515ea2ac453384970b060f5c4218dbd0c3a255c2f3966292af15a4798844f0902255c4ae8955110a0ae410287cb085a1d3405588a08033057443798092ca21c1400c92272f3e20845c28b531902383a913c5b50bfa600c8f68577019612ec913401982ba006430996512093200c4f68cf514e50066ab698092f3e56c4824815d30121c1480896632ca2179cb5d82652aca29b44018f3113de27d44f6801908ae113c6818f3718f233d42b498371cfa50ac410877d234e36b45c28b531bda44dc05a88a110ee081411f5565aca2200c4fa89ed18f233d461a942b104236cc5c28b5308de0cf4c088a7301ae558e41f831aa0934124ad855439602209458c5049b0120574b288707100627bc68190112cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x27b46f38f08a03b55145f54f09a55202fc9ac92a905ce177c05086130c7a035c528c5890e5b5d2c5e0422d9c6210bc11c944d00321e643fe8c2714a21c0495480bf027e177c2f180a10c8618f4396800d05a24af442482b1045a569407b4a5194a24aa405f972294a3016c0f8870b00320314a708aa306224aa419181631006177c05089ed0c26035c61a8de70b125cfa217ce310472090400c842f00c21374c1987eb283910be00c944d1e12200c4f68de71c6208e43cc8a51085e309c954870103ce0b5c24885d3206e407401086130c86003412c82b103ee58544129668a03b4aa413283c92bd6003414596d7071e44ac5d18b73203a2c1a895c80313ee35fca49961d13da379c4fa8c791bf627bc68195951f5633b4b518ad5306e11e47928cf91abe4fdc36281810a362c645ef820722555656b388c632c9529463cc9594885f1c2c24b804100321e64132944d100627bc718823904821efc3fe956d07924aa404690692b6e0d9cb4189f513da27dc55189411a9a31e461a8de7012e177c309863d2c2a5cfc5288ba7085e2dcaab6c0190042213c801904f0fd655b2af5c6432b653c26718823900323c2441e979500c20f0c3fe84dd2df257ba41ec79903ce5694bda87312c9a09e441e55a586a653cc05d92a89e1338c47848ba716e62d6caf58b249e1300643cc824104721c2c1a5806104ca38c47849595af6a1cc4b26827904ee20f6954883d001a190c2ef4f0980325134385880313f2224c4fb889513da379c61a89f518f235344f78d031b06125c17687bf0ffa5384954808d01762a8c191973f1aae2944b6c83c927ee00842b496372d0a5d1c89d8613198a60b4ba085891c96512a528d1e51a06355c44a8d832d124fdc77e96372d0a3c24ad2982d089e1a64c10882525a6294458f53f78bd64892784d1e51aae58dcb4297472b4a3314c169821104a4b4c30f8a65163d38c611c944d00320b94784805d0282610c87883c907ea1ca44f58ffd12e2008c497893b13f625b401780332ffa200c671833113ea27b44fe8e3118f230d46f3844f27ed3c2611c80192aca4d5c784556584821e6403084dd306659743f5884e9e1308e4120870b06960184172805f076e37e4c20897113f6256c1e496548473513400c879904724efc4308c6f1e1205c40b588552ade1cc439785d52836214aa3dc86110aa406a784d3bf2bfe1842637c3ed10a6175c6114239a89a006411c8baf1e121c2c4128b5b2aca31bc2e9947aaacb0b9402e816502e25784c2090f12f6a558a637c79918de3e8442797f12ac73ff41fa800c9e1308e45d7944d277e0064380882516b60b940f895952aca5acc6374c73801a3ff2637c2e5277e1e6430884dd1ffa1ccca7b80bb02925f6c050825d00aa190c9db4239a89a4efc00c87991e121c2c40189ef1a0631bc2e9956318e6578411c8730ace360fc5cd5663976a2f045ae916916e908e60b8825f00de0b9c11c55e182e21ff411c4c73a77e200c4f78d030bce1e64bca86110ffa1374a1187330042400c12f85d700de4144639556385ca51ec0b88238a8f74efc2f387990c221374399825d2ac60fd4a3d94f70bca5fc4309929526ee3a9c911556380aa00843098643252a0034af04c6f86a631bcab1816f02e205ac189823b025e04942e495b581da00baab1d3bf06a61e64bca861107861ff426e830b2bde1cccab18fc298df0b94637816f02e257ba637c2e506a64efc2f387990c22137427f87332b6a31bc99b55b5846e08ec3fb94f70042400c321926d0b924cd2784d44d277e1c0478495952b6a05bc0b881f106ce0c4aadad3bf00321844ada95ff89ba5072acac701277e00640f895652b6a01741b39594ab6b1fac3808041277e090400c87990c22137439994f70042400c827956d8b9a1322784c701289a0064784956cab4b45b4590556da77e55b40b78171203607c4b838310aadf1ff40f896b2aadb4efc3cc97950c220f0c3fe84dd03e21ccc188825f2ac702ec0374f0980325134380880313da379c4f793bf05ca07c4ab295632d660b9430884dd12da538405d814901422edc78485e4aacb0b94b5993bf0f3218442aa8fa12f8d558e6818701289a4efc0f882e5092e00643cc96b30c221374399825d100627b44fb8de7112a2a6ca7094f700aa0084309864321224e6400693772982256c2c393791a8201e40118347087e3302a7bc84928f61792a70c63d0b621ac407684b2a89b00649fcc7990c5a4b6642f884ca44f5c2c1c083f6a3c3031c8f051bf98f23cdc3c086c3051a1f2a8d7ce1f114144c617c86990ad541263c087c1237e307261dc0ad18753fa6b7c857e9e431a7461d869a913f227c4a94f1fa2f615ea780cb3b1b9e2c0271fcb3b06862c026fcc25b01a937de63e8dac9b7b284c4214d1988fa31f2640c14900e128d62de85768b3b0a0c13f8242852b1df434e89af1b06329c4ef86c11fd21f220aec4d90929034e2af84c8803360240ae87072ca200645f68c051816034c5f082950b3a2d543118bb1133f20945b79553139a05244cf948109ba50d24cfc2e9029203541c382a704b60faca368728932f27340a492b71a960fac1f494ca92bb4b9c23e895798ee0c7248aca6904d921be0a482e929c1188e3a485eb100653fc4f78d031a7615a417988368b3b30145f68c0b2ca20d34a7f81cd0b39) (ReplayFast.packedGroup 6 0x360cb42869d104a20c47b98b3aa05f04fc060857902e616f40e14ee984b2527a758c6430c8251b42ea96232e11382eb858dffabae15fa6aac22d10fa1c04817487d80321724116879914fe0854380887d0c2618f4424880313da379c6aa97c9133a25c46af89fc9aab51b42eb825b289921f642f87990f7e09b4990826504b61ccc77484df07920fd49bb939924463034401916326f258aca60800d147227bc4fa89ed13f2382c1d0899d127625b46c18c79186a224c67c8e63251e101c14b887c94ff1724116801923b642046ff89ef28da526c6c597c913f6264c4b6895b1d6227aa2e4c0190f3229fc380912b0b92218416d87f729423554aa2d47b0c82156aa50c05d00be10ba6aac79910c2105c3168d5510a60fbcb46493985ae156c3fb45c980321e642e48e31225629fc380880313da379c396967128f6184c49c547b8f3221329accd030ad25d122e4d12b14fe1c0400c880313da379cb3885c90042184c31e872d127324e47f4cd5f17e924e66af96368b930064424822d14fe1c04895885f0fda4d643f5824130660f2440189ed186a0efcaf58fe9255201dc15384910bbe303449c813f277601840e08ce305121cb42e4823b024e3194aa153598792200c4f68c350f324efc9549423283613742ec873100c21ff40b780a101ae303418d512b80323cf453f8701045a00643cc9359100627b46f3884f0f320fcc89553f98c5a21329acc7990f7e217c40189ef13ea31e49ac947b294255940a0944d04ba008432086432f924fe49cc54a18f321efc2f38d631ade097401086410c865076006941ca8f7217c3df83f307ea2124a3d872913d64fe6bfe93f8a8f7179c6b1941d05d23db43ff541da7f227aa7b6c1491eda03529fcc93b13263ff44fd8023125e27429acc7990f7e096c398873309be08e41f983f522c64de4006939926ee60dc49d8ffd125e5ff44e84a7f803229fc3cc8861082e5fc44278d9987920fbc6cc53259e7a006253fc22d14fe40beb6c88252c023bf659d8f5f16ad0d2eb6c8f0923b627bc6c590812db20d2c77e96850d3220c441282f5167529fe11691db13de362c99280190f3240bcab2814126b219049fc801926b25f24321864121021e64a0e8849071e513412e916312b629fc4b6544d8e621ff41c6541d80321e649ac86410c865f244248d6f04ba4e648b1937712b625b40ef8f5ea05f00643cc96bb1ac640bcbf893f9ad86213a817c0190f3240bc02e84dd2f2a1ccc3fe94f72fd140be00c806102824d6442485d530821ff48175359803200846a496c2a64b00646ff879903e60efc99297f1109a213c32196d72d194c9600c93f9277e37fc1df81f3293e09647f486410c865c227f4c021255256cc6414dff80321e6412d87310e66137cb6182389b330034b6242399eba0082116c22d0472228c3b0875f24ea36642334239803208b43cc82410472200c93a8fe910c2105c6ff946d2aca10ba6ffc34d24ea017c9ab81e7077637fc42a8313019206fa93ac05b2fc53fa63808241003249d402f84dd0c0655947f452758f3201849ab8dff24ea5e6431e959aa4eb079c9ab879913da30d493a8279189e1ccc95487fd0baa176406180a11dd24cdc06b83c929260c6a93ac1e724ea0c4417392a8a4eb030c9544239848208b400c87990e1647dcbd48cf307b6016c11c8861082e527416c91fb1c6206fc261843d087215f440183230792030c4f6895b186a49d21edcd9900c108e600c822d0e1609048fb8799047209041ed51018baa588cb4643db8e1633cc9548367154d08e667982e530864c9c6fc83db0792256c8da95b720d225c44fe898f01c2080c4f68c35063d08b600c8799045a1f8c3f388a30ec238c440189ed1bce08e420b83bd264a1c041a6843507de4402992c79903e20ef420b884f2fe260341e483ef001a5f9a11cc019289a1e6411687e31c62200c4f68de713de34ec6c1875f11461ce411c87010b924c94a0e983920360e3ca3d8e310e5a213430986430b12035c9ac81c302e604fc954535986a64d64095547b817e4aa2a0ec76111461f8c3cc95e1109e21342ea93f7a8361cda9acc23b06254c96380879905ca0504c2190f122570fd47189101909a5fc4309883d801a11aea60910126f108e600c944d0f3208b43f1875f0ec2228c3f287390e16125c11c883d08d5406e41b8f09904a5dfa528c65f2e8d11ae718880314a201042e6846b0992309c24a483d82de05c441e901a9c6318f44264a51818a27b46f392a905ce04fc05085df01ae03b43098a50907b0c8c1a5c80513ea31e44f78d832db258dcb428dbb0d362094c1b8ac516b651dc58f42398ebe1d8445182e5077207c499297f5062108b6a2680190f3208e4116886106961c0416d87f7107a0174613855a907b1e6443084171e7a10bc1dd883d037e2152217d5ff00c1105e1f8864310a50d2e00c944d045a090411c870b069652742178f09100627dc44a80411e7a016c3cc81f1082e1cc4a0d956c882f21843fe830b109e5fc420b85351c613c2602d834f018a06d4a3d442f845a090411c870b0696527400c8861289a1e64a9785350fde153c40189f7112a10bc718c8612942213c426906907920fbc3099689001a488cbfe865c885f0d3c21e8435033606bc1f79399001a5ff43329222845b08e400c87991c6210bc11687311006)) (q (ReplayFast.packedGroup 6 0x3fa26fac01901e618f4309822d0ac6200c4f789ed1bce1f5c24b8701205e42046c18be517fa2d345748a5b16622eecaba91732532077c64f87531be91f5e1a587d590463de21a5c9ed1bce579a079c0190fae217c6cc822d0696125c38092df01e6200c3ea953b225627d463c8701092e208c5338ab115ea2fd45c28bc1166e0cc410186c508fa3302a9dc9f518f22f945f78ae9154a296c5bf8ba9166244041bb9477866251da3eacc53200612cc1f993b7090e1f54a97cc6d27f34efcb1240f385ca1c043eb87e30482217c4018cf313ee0d9c8348d7f154e03cc9fc8aa281e7314c07984b2a03b08b480e52df845a0d2c380901da03a40be8ed89f518f244ac4118bf516a62cdc7348713257140765fe8b4d18c72dfc1d097b6869700646cc87d70fc6090442f822d0e1640bc1a5901d1006613c4f789f513da360c6818c791bce4b7c631912b2a572b8453fd6a3104629fc5ef4c63a202318a96fcc532006177c2ee83f3070258ac26c9400a03b006496f9798869740bc00c8d990fae217c11687bf181a20144f7834b1482440496f922720394b7e6368c5320060fcc038962aa20354ec5fe434b80323664606902f18da08b42ef85dd028e4dfc1a591012256489e9138804a2032f945fe8b4d16fe0cf44018a2722010d2e1a592df0b2940be11685e7205e200c4f78d0318c644ac570c823175e2e6c22a94cc94832b84520941d97fa2d345748aa514b62dfc4e88ba895c3294c5708a9d17d62e945bd89d1169129064118baf14822e6a817c70b0fc609043eb801910be3664116946d0c060994817880313ee35fc88081e730a23d94191835327f3028c9acd26f264b208c965cb8517be2f042618b18a4df1fb45dd510193f2224c4f68de7186a27d463c89ef1b06217c60691012256489e4118a6715ea2fd45cd8bc1237727d463c84790d8a33e43c489ed1bce27bc6c187131e4a1a6c2248c7ca2032fbc5dd8b95220211e436283171e4944ae4118beaa2032fbc5dd8cc51df940be301946d0e1600646299003079240bca7381e71eca438e2b8943ea05f303440289ed186a0c6c06b834b0b3e17940a480329dfb2f945f78bfd169a2ba45528a5b16fe2f645ca94d31cc64a3c1048e3c9dd338c425997f100421e9cabd4eb18eea1e9c9bc800d298233e44ce4e7799f22e22709d6e91ced318e5f28ba918c62e52705c63d1c625fc401087a71bfa58aa343c5590c5a1a1cab885c3309249ba6ffc63d1c625fc401087a71bfa587c2d1962a9bfb18f40c9818f069617926ccc22d2b4535565f78a5b16fe2f645988b1322e655a253fcbf5175e33145f5874515ea2ac45338b9b30725bf423c8cf908aa1d1c30c86c5052e5ce462148d586a60c4a3f6cb7f17b22c4c261c1a9149110be1c89102869712ccbde422d80321e6421787e3045a3cf41a5446b8c5a18040dc86888697006420b884d0c824b2cb46422d885e1d8400c834b045a18b4be9422d803210bc3f1834b1f421e6439c822d0f7e11ac40189ef1a762134320864309865f249bb939922c65ff468844c38c8619042f3884f07e65072235c42f11460d2c00c87990fc638c43b08739045a18141368c270c26190cbe4806f26ee458c235833d12da1c0494c895a88d7200c4f68de708d50d2e21787e300321e649fc84c3085e1ce4116880313de360c1a5977f104a5b6438098388987130c21788a300321e643f18e310e7208b43f686132e021c0446a88252db123566fe8b628fdb177c09d85c9aa5621f2261c42f0ec2228c39c822d0bce1814b5d834b8986125c380834a8987200c4f78d3b1a06360cc1c967126b25a1441b912b18c60bcc5a0442f885e4c9400c8799085e218420b85c9048208b4a5087ed184e21f431688d50e02130c49c939889875bb4261857692730034a12916312b625b41cd90e291ab006443087990e16551416d87f690fb37fc2ef47ed80322184a508799082e17f4302946d2a5e5514380854f2202105c6cc8852885f172411680190f321fb4718842f14fe1c0443e884d0c2618b4be48803133a27ec49d8993189a008c4b6892f13fa27ac4f789ed13ee0cf41d08d831b16379c44a82f5197251d473191bb03b246e48a78c3c90fb1e642fe946d0c06551416b87f6885f006411685c90fda21f446a86430c5a1904a508799048224e4380970903e60efc0378d55205e10ba6aac3bf0f325b5c42749398e16156c3fb82d12d192356316864129421e64a368eb10e0224e243ec01928f61fb62e48241045a00643cc87eb10fa0efc6aa870b11aa190432188491c1660ccb46806f0fda0184060857e8fdb1fb477482592ddd382e3218641220251b246ac87d0b92090446a8cbd9c16177a46ac87d1aaa08b400c885f100627bc6c5870b042a0efc2e487bf28da09947099227197a2e145b68b5317be0e4419e8e15039a4aa4a4f808d049e00840ba89f9112627b461a89ef11a60f24203840906de0f940d3813511aa0b1265ec019045a172442f887d1aaa1c2c10a85e728da384c913807504ca200c4f78d3b2ce227e444989f51bf6360cba396372d0a20946dd8e631dfa2cec5ab8d11067a4aa4248869900422b141e494d329e2128465e8b5ca44f1e64b4684df0e66179491380549dfb209477e4e138b9251b443e822d100627bc6c583bf1dd20734606912b170a2db47098b52a257) (q (ReplayFast.packedGroup 6 0x54b41edc4df30a50d2e029963a856b3a1c0bb8aa0845b0e6c7c942018c3231da079c8a32f69014e11697a700a600640798861186208b415a862d1b320fb4100834b0e02200c4fa8c7907b5080643088530eea2fbc5dd880313ea31e41008cf916621c045ca434b8c5a218457085e7188a1f6442642b581e600646cc83ed00a6218440189f7112a27b46f389f518f230c411682b50a8e0d2c385849707b6184cba0882314ce2ac45fa8b370b0e11f419a8cc087b721844118bf504022cda1a5c54707da2184380810d15c23eac6768d5f1c0a33e215ac80313ee22544f68de713ea31e46fd89ef1a06360c43087bf17de2ba452d8ba917762ff45ec91012f1a29fcc16856908aa1c046628b3122e60804309865f1cae19720fec8232731014e07980191b320fb40fe805310c2208c5fa8b37100627d463c82010c82190c7d09398840339ac42941fd80a60064079886118621c0440189f513da37ec63c8de709ea36641f6882314ce2fd45cd8bc119f211e43ba87890d8a214c30997c480a700640798861186208b45f78bbb00a618b42fe98250bba2e548e5880313ea31e467c8775082e214c1f6887c80a708b400c80f310c22ff46188bbb17ca158c3df8839100627bc6c191e703fa1c2c24b95a307da014c1d897a518463e0c21c87e70fb61fbc16c885318de0f6c2ed850880a72fbc40189ef1b062cc48b989ed1bce27d463c8d4d14b62ba45a695750682077c95c805314ca1d4c620804d13aa254c22c843f198a1e4c36041fd803203cc430822d18622eec40189f518f22fbc3808b9519f21dd4ad183ed10a6184c1a540f3856a44ac15a801903fa03cc10087230e16125c34385e7100627d463c882314ce2ac457a8bf5170a2ebc59b947729991c8e15a801903fa194c079820118621c0440189ef15c227d46fd8d8309ea208c5338baf1bfe2e6a27acae515aa2b3215ac01903fa03cc1008c31045a1efc41c8be517de2ba45528a5b16fe2ea45dd880317fa27bc4fa89ed0662360c63c8de7305a331415a8b950e021a1c59885e704060ddc362844f19810ad623c8cf908aa371c36282970f265ce43aa872283fb006407982011862200c4f789f513da27dc6c18c791bce225415a870109ea07f4895861310465d042a38a6715622fd45c28baf17be2cdcc1d8589251654044ff8cc501ce310a0fec4f5056a1c0410080f303fa0bb46cc912b003230c41b48823100627e444989ed1bce27d463c89ef1a06360c2a38a6715622bd45fa8b85175e2f7c59b983b068e54044ff8e69198a1dd442983c925a643d22a3c823178113d615a8701092e0804401822d2a750ad6100801901e6200c4f68de713ea37ec618822d14fe44ac116801901e630c4100880313ea37ec4f68de714fe31e44f78d832a5508060fe80f31b320064100862d0bfa347cc12978f0bba051c0a0870b037a1a243f287d909ea214c99380610702079c9a64201840200640798d9903fa0b9461885470e020ad489547d581ce495215ac80313de27dc6c18d7f23ce33cc1b390691546208c15a45478e16200c4f789f71b0635fc89591e72f3251b4301882303ce61447b2832306a60ad605192ca8403006407981fd1862366411687bf17ca2fbc5748aa514b62dfc5ec8bbb17fa200c4f789f513ee360c63c8d7f112a479c2a384970e0233cc5988d5529222c4c8b986190c2a06a415a85e70bde17c42bf8c410146307408082010b0a1b1215ac1a913de360c8b989f9112627dc44a8e070cca15144b98975047e310415a922e8a8f2eec385979928da180c0f398511eca0c8c1a980a30fd907f600c80f3186208b43df87d50a8e184c3168a41092e1c040fe880313ee2254ba092df13dd290600c80f30faa151c3168613186208b43df8f788a8f1f5400c80f3045a1efc2a3870123b627bc52086870bce40bca0e4a4181e6151c38084970faa0064618822d0f7e29040fec82317d6476c4fb889513da379c4fa8c791a9a27bc6c58d832102208cbdc8a6715622bd45fa8b85175e2f7c5a98bc1166e60ec22792a72a023d1c66280ad0aca02d40fe4a41a3b627bc3df8ae925bd151e3ea801901e630c411687bf0e16085452086530a8e44ac70588231735382e40189ef15c2360c4118a6715ea2ebc6ffd839307611543a397390bf1151e5f28bef169a2ba452d8ba9172a2eec4018e8108aa11e44f789f503c20ddcb9c8d831a0637ec6e391e90a8e17e253fcbe517de2f645d48b951776579c23c8455280a19541bb4a418faa200c4f68de713ea31e44f78d83003203cc618822d0f7e3bf453f8a40986318f47748e0a8fab1f54380901c8fab00640798dff045a1f5431685fd0bba472c9138bfd169a2dfc1d091028fab00640798dff045a200c97b86130faa30c297bc01901e637fc1168efd244f208c5f58b8516a60cf49134efd900627e444989ed186a27d463c89ef1b062f945f78bfd169a2dfc5ec8b95177633e419e8775144e214c1e4834b0c2a3bf2079cd99045a5b8407949ff8e8e27fa6fac5d72d4903ce00c80f30c7a184c42f822d0f7e37d440189ef13ea27b44fb8d831b1631e46f388952e823de424b870121024b7c4118a6717ea2fac5c28baf17be2d4c5e0983b166e5ee47a392a7198a4bda96fcbfd169a2a9452d8b7f175244044e84f79900627b46f389ef1862290467696a31046) (ReplayFast.packedGroup 6 0x1c1400c80471806299c5588af517ea2fac5b68bdf00922ebc40189f513da27e479b8c791bce21343ba90e50d861b0475b820903ea2f0423f847d18fa162430c8e57183907d60fa885098bf1ebcad14049808e2db40298c030e0e0854382801918be1dd4401856317ea2fac5ef8af51562299c24b89ef13ea27b46c18f3718f230d48f390e50d861b042378e05178211fc23e942118fa082402483df1e52165c19b8b5319e62c62024cbeb15ea2ac4024823f0e9a253422c869a9c0b168c81b4c5f8152213400c4aaf89be2aba023c0a900a61c1400c8851109a0f243ba82af03ea200cad187af008e1bd61f89656808f27d437a8c79008e58dc36188250d822b145ae83c388fe34620fac2af1bfa12cc64a9445276d02a640183c317ea2fac00c81f510c62e140548baf16da2bd45588a6700a6300c3298707042a1c144f789f513da27e46c18d031b1631e461a8de71126317c5e0983b198a0cc41e5942125a6001c2278f312e7651d42fc4c5f93da30d44fa8c7917ea16a481b859908de035c360877510ae0f2477743c3ac6e00640fa88630152014c3828c5f0786200a6cacc1526ed0f0e3ba8653092e38144fa8c790b52365481b4279989e09e41e14e0593da379c61a89f518f23cdc4f78d3b1b062094c1b8b63146e2da45628b5b16ae4ef45ae91bf305a1a6c6628331089e507c1ea888512f2150c3e782bf07fe4fbc2fa964698bf00640fa88630152014c42b8c5f1c0a200a740c189032604b2702c85713da379c61a89f518f227bc6c183c9104a60dc5b18a37158a2d6c5ab93bd16ba1a6c662844f283d317e1e480530e0a006425980d70dea5384adb46f593da30d44128eef16ad07d6ad181f50032317c3ba87b1100627d463c86f517ea4e643618e050d81395ea06874d1cf6382e13487ca9c0b11bc6778bc108fe11f40ba8af514ce31dc046806c99df53c40364cc1801a49fc4b64c6f84de0eaa62fc05310ea07d400c86f518dd22ae1a6967e8deb014c43a80a9100627bc1fe8d831a0634ec4128b63146e2da45628b6116b65dfca7f8623305a15a4b23857984de12ee0ac83aa8267137462f40a9ab46014c38280a90bfa347c2da8133030a12ea099c5fd0b9102a62b181f500a61c1424b8707042a006443a83fd0af21bd46018bf516da27fc05485df0bba137442b87750f624e640ba813b00c2099402440a997ea15e45b68c0307fa158c24b821528da099463787750f624e640ba804997822f7c40189f518f22fac360847d08fe3cdc87286c313da2bd45588a671d6e082463e8c77009208fc09988e9129a22ac22c80a903c655aa637c85713ff0fbc1f893988deb006402987070e0a07d443a86f52c6e15e442b87b12cae57ec42b87b12cae51b413281750eea0ff410a880313ea27b479b8c791bce27fc39c88250d862da45628b5d04121f2cbb092c893ff179c4f78d3b2c8e0e3c6c1946d05aa27fc3958289039a57e46ae968493ff5c2c2f246f590ea0fbc1f8841f08360034876896d005a003caec94fe8af3168c25984c520061ec49db80f10d6113161f78dfd276d07d60fa95a2896f00fc74f4415aa8e300a108d5d70af107d6029801909be07d4108834b0ee6309c20a8863277d105600c87af07f701d4b0688568697141c2ee421180a607d426f80190f5e01dc03a87050e5e1ccc3fe8fc304be09e442b8c270bca01c402d83c90bce4efc33d93bb2bae023443183fb0cee19f418884b7024e200c4f78d831a06550c11c8825277a5a145408ac5167638fc1084239975e373c5a9421196b62d5c57b8f2083eb137c00c87af00ee01d43828707184e17942fe860528da3d54aeb887505aa215c20d841504260c340fa828504861314260857c83eb0904399857d03ea13141214053803208e437a8c0700a60d2c7c540538032014c37a8239042227fc702421180a608e400c86f52fe200641088cef13ff4c846ff97d484230f6c108483d8f4e0fbc42946f5847258ea379c4790ae7098c63d8e588473014c00c89ff18de184c32086430c7a200c4f68de7047233042b942398de608e441e457380321bcc37a90971f4215ca660c0191092425a637c05313fe006437986f5198231bc702ccef00321bcc37a90971f4237fc2b9c3ed0ae533be00c86f30dea218484b8dff07e615ce006857298df006402986f50de627fc66097f1042331bc00c87e310be0844677952f00e133063cc875d264231146608dff2982003485b93789bff0fd46ccd03100d93306629962a98df00646aa8c6f0de61bd41088cef212e3304ba483ed07e60fd42b94d558ed21db40a097ec998300646378cef2e9201c2637c6910f321d74398825b04d9311634897b493ff00644ff80530de618f4309970095cb1a443cc875d2942551439894f923f65bb412f4ae18bbe1a2453fc18502be5ba2520c1ed28da5e624ffc0190042014cbff80190fda568a4eac18115a525d627c85e4922b2e9c1bc92b28fdf458c1cd94248fdb1e643ae87e483a30d1c70a90d521ee43cc0e8910e8fcf177c2bf818f2bad1f9634895a90a131cc47e186b8869708e4a96405380a600641a585091f16548c11cc2390fc63e8211cc25d0f4e0fcc95f82390e651f6e7c583f313ae5f24391c2e91be9142600c850900411c2e26f80f32dbe309a343c4df1229142600c805306960fcc1fa97d5180e)))) (q (q (ReplayFast.packedGroup 6 0x1c242d784b30b2a5adc9c7880f2a5f5ccc551528988aa2e72931c27d04fe0c4270cd41d008e3864329926316da299c57a8c0317d62ebc5e0959910b621343ba927f17361c0c2e08b3725122e14a96d7cb1cd149fe22a8cf91efe26f43a6874b24fd498eb428e19008e50749318703205a216c42687752bf21d24ba2882516ba4f345ac52639c32507402387090b8240b442d9289109a1dd44128b69277a2c7c8698b569c3350740238e1917d62ebc8bc870324c6568a8bccbdf1782300c57a8ab114ce2e6c22a84790a824e7cbcb8eff0c2a18644b0895f1b06329c652869b19f209c48bc52639c322f7c5f5941d18062db40238b372b32498ca95c85d10a221343d789fe9c33568ca0e80471c321c0c4128b5b16b22d8c22a8d04aa1300344b65505977a2ed45c58b9f0e923b1a70cc821283a011c4128a3716d22c7c5b78a8116c64ef45b0977f040653345ab832d29c2249c7608e191cd1538619682c1128227845038e271d2225f4989926b0f020e9483a54cd90ba214442683ef07e21ebca1254a197562c9491e8b72a93320845fb54919ba22fdaa0ec0472b4637bca0e960ea8ef35e4131504581920d5c2df9044a8eb3b644de544b9c720384199960b1321511643286fd0dfe01141ae81bb0b8a04b4345933503265e42a20c1bb0b8a04b499a8193086d36fe22a830d0616028c0e68dbea6b74d6c2cc541d808e568c6f795b0a81f2d94a02c82517e94d3664e934d292949fe681927f0acd0f861f08b5aa4ff49fc2b553d78b56361c9adc595269b4dfc8b9534397de4c864118bf4a5bf249c76092dea5ef2db45cd8b370de62e1296fccf92e194b2623c874327ad47ee42691fb10a1173e2e78852a4ff056c2fc52279832105a8fdc8b5273945ce2ee94410bc945b60708333063944ae1e5911aa20715a461dc0b5187543ce47881e2a16f278c8014047808e58ea84bc3ef07e25f52834ce91167940be5a68e1516fd407629584e2a0172fc45c0826316653fa65dd8c6516253ec65ec81a916253e4e9ce88509ef32d8c5148b689e1f0cc45bf4f0997721ddc5de44c396c22d5c5ae84c316013bf62b48b5a82c70a0c0b18060898b2d945b48b1f16ae0b042624e0581e24eda28bc5390a2e1972686c4ef2a1132f65fc8b3121622dfa53dcfb114f51c3638688252b81306603a80730f6d011e02395a295bf0a1c18849e380ea5832386cb6516d22d645ae8c2f16cd173e2fe87e686db218c9724047808e0db42e7877513c5173e023877506da5e4a0e7d2350e3a18042e740478032073c023869106da5ffc426885710c602a430087ff0bbe027cb7346af9cae5aec2ee43df8f5e30621b6c0470df6014c0e786912ffe00641b696bb2ede124438683df18062fd45cd8bc1100611e44fa89ed1d2e3cdc61a8de72dfa060435787b127322356b5d940f0bb91abe57a8ab10ca620e46868857170a0f243f2873906620c641048abf15a5173e09d85e087bf00640e780470d225ffc1b686fb2d76014c1ef976f09221c342ee85df09ba503caeb855d00c20544c25815f02c6218c34285cf0d5e1ec4b4646af8df6215c3f28adf0d5e235256fc80313ea37ec27a89f9112627b46f38f3713de340c1e487e50e72209451b8a8116ca2da45ac8b5b16ba5094b7f8b3b16ae2bac792828b03022afc19e93f118851c36b5d978b0b3e40dca0797f70ffd0f7ebff91dd07be1c3245ac52f2889097e04d8f0f0bca13e42ef41cfab46011c12f86fb039e1dd445a89e3966e4ba45fa48b5808e073c12f86fb0eea5e4a262ca1b163d097e00c80472ffe014c38683df039e1ec43d784c515be5ffc00c87af0f62014c3868775104a097c0ba9424898b0064b158dfd09225f349a143dfb08e0db60f490ea84bf20949128a3715022d945b48ac516b2200c2a089f51e6e31e43e687c90d821b0c146949926b5073ead180472ffe32f4702805304be2cdc19a8bf504061c345b68bdf15ea2ac45338baf1006278cb6c916d13de27d44f689f713f22f041fe83df07ba340c63c8c351bce225418e80e5198a1b14a82925506da131445a81cf21ad13161018335186a0c740728de707ba0f7c72c836d24aa1614459944a84bf381402980472ffe1bec12f84c5197a2b7e5cd8bf5178211e45ef8af514ce2ebc4018e9713ea27b407380e51bf631e46f397971fd2111c30a8ade997b1a447748cbc9c0b568c02380531c0a3bf437d89e3100627dc44a8f931e120ff4bc98825244a3de45408b6516d22b145ae913b1fe93e4e0298efd008e1bec00c887510a60f247bcc82516ca2c7cc00916c93c7131424393af13c53d1e7278ced2d465ad47f691009dfb568c00c80472ffe014c386825f1a1a56b2284c6910a113a7e805806e9a1b213442b83f107de107c20d87e51b3a00343578d0c898b006442684c510e9097e348807709be395c12f87369c0b006402995ad1c0a011c00c97ff1d3e215a777cac507553ba6302946d246a43ac13b87309d3f1f9c1f883ef0c0a180c0548e12898b400c2628dfd07de12ccb154e058032011cbff807510fa181470288569caf137c5344e05ab4602a691a87e4809343acad1404780a6006441c870501520124329804714ce2ac457a8bf5109a1dd40fa8803178227d44f68c791bce331436186c118be11f41048c7d2b4616243d8939902ea2b4a024c0a900a6) (ReplayFast.packedGroup 6 0x25c0b080cea99b20945a954999c022c6aa2ecc551735514e5c392471636446c5aa541d892a132a9ebd49917e94e369128bdea53f557cb7e4eff88f2150477f527396822d2466b8b3ea0d33fbc6fe4f41a0d22c726fed01d0bc937ae61489dd0f992cd65d5945d2b0122368938b1f16ae52446f592de89672d545ce929f16710126a46897c808f503ca0e8047009212ccbff86f70df256746fe888d04422cd45cd8b3717822d4c23c8f7f240e54acb9594da966b2cd4ad14d2f969e2d1c59f958b2b1a2d3259ad41d008e12cc37b959d1bfa0124bff888d04421be434887ff166a34bc788880d0b7e21441e488252da93c467a0857c9a5f217442887e707de0fc430296d2966b2d3c939885d10a221343d78b34911b507402384b30dee56746fe86f9009222340d9885b079221343ba8d2f17362cdc5e08b5308f23c42697d41d096656744468d2f2b453d0e7a18b589a5f011c37b8dfd0366216c42682af0eea1be43d7882516b250947a181890b8a515259acb3b163a4fa4b498b34911b0124a0e80470966567437c888d16a63dfc654d52b2b452236a0e804709661bdcace8dfd00921be4ad195f9111a55ac41294a1146e2b145ae8a81163e2d645b08d052efe2d5c67483270406114422382c10742445c05680b514220f241e9915910ae10b4a30877519523ada508ca11251d2236023956b24e51726bc084a489670124a0e80470966172464e94952b3a37f49c7870327ad172602384b3009250742e485bb0e0656744468c0317d62cdc5a995891efe0c9ca958ed917fa26f4aef488da83a0124023938d0b9312cc024941d008e54ec697888d16da300c5f58b9b17822d4c5ef854128a62e141c885c919f226f44e18ec11b16259c4f0935f2f2e1a643e445c9809222345a98047283a12cca9d8b6d28a62e14192839107962e6c5e08d2f17d6300c57a8ab114ce1dd43bf884d10ae20342e496810afa028c17b891d122e37ec61a94cd2f2d514e5e08b9b17d62bd45588a6710ba54ac9038851109a405c9ce96b116320f2428583292ad12236b429559008e12cca9d80492e961d24697882516b22cec5b084790a82514c5ab8325111a1dd47f2488d8742213442b880d0b92179cb4093130afa223450345c9ab7e1722ab4c9bd138a360c496869b299b1124794545390ba481ca66885116022d9c1e480e10652514a63dcc7b138d3f967f28cf8aab35074afc5547938e31ec67c553b808e12cca0e902d18062fac5cd8c0b178211e46d989bd2826360c5ef91e7044134be2fe82210b92472c8c044b380925074023959d1a5e37f438184b30b5e16549c793d790ba5a8235cc6b917cd3dfeb198b6c9bfb37f40234d2f80925674a0e80471efe1c0c9eb8b6d17d62cdc5a983270406568ca958b851a5e4b129ebc047271b1c0c9504f7fab3a011ca0e8f7f14ce2bd46018beb175e2e6c5e091790ca6216c741927e9eff5a14ace8047283a57e43a4882516ba2d6c5ac84551a0a3dfc3ba938ca5db177c2ee937f2c694b7e7288c04a5532eac5f38cd7172d14265338af518062fac5cd8bc124fe1306601877d18150db68168b6d175e302c5ef8b19170a2d4cb78911a847308e458c42958a0e1dca116c749045906de5f58c0b2b120a52024c047036e0db4bff8509098206dca36836d2ffe07b40244e199d824b7cb044509a83a0db40db97ff24ea568cbff92350a1113062bb87e7101a21421b6c1b706da011c38196f3098133fe036807100de384a260c04706aa4aa4c0e82e701865564a36436d836e011ca0e870906da54ec260478790a221344f1939c89831e1c222824108ba130439c8773050e0a148228edf13fa25b44ad898f0d360ccc070820314ba26ba3c3c5bb044233cc2bb857d0082180c06180d28d7333fc5b140d3806601c4069436d86da06da354c7870eee2ffa1b6d41d0e120db4120845d0ee60a1c1428edf28650db6a0e80470e1216ec2be80c3286508862fe85b70aed06de023941d1c321bdc37c954706da2db460181b725da2f0497b885d06a2489c428884d13fe14ac11086a90bca575ca7942218a5630942f287ff02ca3d520dbc6f9166e1bdc5cd97ff2a561a445c282c10406098c19689291e6e35341108225039a00dc35c8b190e7248d473281b686db0db4ad152ed808e4d6c40691fa8fcb2ea4ab48b8886db551c0238e190df21bdc34887e527ae06cc42d884d0f621ebcb6581b307924bb41b6800d2982256c94a899d289711e4101944a8fcb38643489547008e1bdc3f2935b0ffe16cca7a96991966338a3f2d547283a38643f28775008e1be4afc86f72ad620945ae8b61163e2d645ab84790406007e2a082c1003e1b1a3f2c047109a203c3f2556d965648f45bc47e58d22011cbff884d10ae20343f2980f05ce01bcb6454a1a9422d6aab5c825299955a65d1958f173d559653d8b66a4b7496c3605547ab46011c70c86f90dee5ffca0e9545205a14246018bc117362cdc60592350efa11e410192170d8e512ca098b19036f06dc5ef55458d224d6cb4c87ff0b6653d4659859e9e872d7458f8b0108f2080c71c8f430d8d06de1ab85c5018a06dca8645098d221ae40f6942709be1424797806e8a131eec2844e199c325514a9d9598aa8b3864816953b808e5074a9d87031bfb4d6c406885123f621346fe93a5055e58aaa9dc047283a)) (q (ReplayFast.packedGroup 6 0x3ca41e78451047a073cacc4451879e3ca422895989b6b36d489e54278b8a364a9a8cb7d16ea2c0c5b8944b164146562e28357103d3ca68168f29079e073c11e45e18d12609c2f041cf808e216c40a85c103662134157878707ee1a440e786b30d6a58b4ad94f299e520f3a89ec6910eba1acc35a962d23293ca6228902c9b270d7c40f4d059d960cbc57f445190ca06cc6f78c932fe21e9c9e583f6879f3414acc8047047a34141e784511b26300c5c28bf516da568c3488f2919322cdc0e6832d0582098c101913d1251364e6018bdf17822e145b68d931c470f2c0d480e1065e397449589271afe2504082948b081600d459b82b31c453ca634895e09b27576458c445199261e9c3d2956b27310f3e68284512b310f361c881a901660cec88d8cdd222e0f3c1e68917123e362c6f38895127e3edc2068c1d057e435a228c23d008e34145d78b5317ea2f7c5c295692052206c6018b6d17822bd45588a6707964e6c58c85c71736568c223869117822ebc5b68b5307960c941c88af51562299c64c81cd26be364c48e8917057e0ae463c8c351bce435c6628e2b1839111e1e583250722445c75a80b50c2a18642238941080e0afc15c8c1d18821144ba18566888f25fc4938567088e3ca2682d6371a0a40b26dac6910eba1acc35a962d03d2509a682d5b1047a011c6da882516c22d5c5ac935116d2208c2a08b671a0a1a4422286b70d6607340f58739163e0cb44be84c5120e27a29a8c9b510b24d426dad5b1047a011c4128b5716760e84ad18def0d22341422286b70d66073439c935f1b6a406aaf0c1eb193156ce7e18734ab6340b411e9569104a56c4ad995d986ae29c2ad9c23d2b661a443ff82e7129556ce023823d275e1e1c0b18811263a513aad8c82516ae2cec1d08b6116b655a45b4823d008e4ebc1928e01160229c42e3835f289e2c7c01a82c10406089450888fd0792329c7358856a89f133c24a852f07f5058e02395b1289e058c3fe82e71eaa017402d81650ede56cc2ee544f8bbe17949df84f90c22513c3b7816f061a1ff417395b3ac0a1acaad8c075183256969e58856ab370d7c53855958d225a62ab5c85910a2324c3d28def2797063c9c7c5df27961792815d1690d7335e472e423d8d7208f4815912b2b3145166549598a05708f45e09599047a2fd45f58baf15ea299c35c8653008e216c4268775102a17045cd927f2ad2300a11ec6b9047a4f642d58599104a40aa895c5ab0b3244ac9ec502ba05644ae42d938ea14b21a42e290a4847b5a14ba2823d0d72011c4128b65277a40ac5ae885b109a1dd49e68b590b820c548154e5d865e3972722c04710290c5642d8814847b1ae4023886522560c8cba2823d279e0d441ad835d1a720c545b18bb716922c3c5c880e10736391218ac82516762c7c5808a2316b108f635c8865008e08f42d58814847b1ae48959745064620945b18b57047a17141ab835f062a2cec58f914516b108f65ab8b5d16ca21940238b012ad62d642e08559047a1a2c0d98c932fe206243d39424aad7115423c92591c722c7c4c483551a06387459d431590ca156418a868302425b9492b423d90ca1564345868302d65aec0de807500e608f43fd87f90ec21ef2895c6b910ca011c40f85c10b561714021882516ca2d6c5b18b0116ba2d6423c912b16ae2d9433f8b1f2a5703841018f1aa257219440f85c116b216ac5ae85c51602010c23c80e11c72496478d8989163e07dc6c19595049126fe16d824d28ce3f0421e8285137d19fe16d824b04260ab415587f90cfe10ea765c32506522c0a35cd59d0d7232a435c956b1d960d441ad92a09d97567435c885d008e205a35cd56b0d722db45fa8baf17be2e146018ecb20522d4c1aa8357166e2c641e59477291540a65c28bdf16da0e448958b1906be59da765c6b9170a2fac5d78b6d2ad6011c40d93d3163240a4a50956b0d722e14023881b175e2fac9e98b1920522f7c0d48c031d9654ac5cd85e7277e150422a944f0cca366c4d280a31c6e0c4cacac1cd1949528619783cb17ea2f7c0d48c0315ea299c5e0917918ca038424b89251256249c6818d7f1282421408291d508124b4c01e839323854f4e5fa85b30b8e45e2814cb6d16a62f7c8958bae8d7355ac81493d306aa58dc35c902927a60d54ab594a116c255b6ab68bdaa94355ac81493d306aa52841ab931d008e56549d593af21fe20945ac93bd1d8d5656a50882515df2bbc58054a1a9422e9a9e9d685244a011c40d956b27a616cc2e397452c6e17aca8295f91dfe60fa9e9d3d32c6d560650688931f214f4eba280472ad620949de8b011d8e2d647658aef96ba2d5c0d48b69277a2a045628a370bd6038419793d32c8e49ac1d28aef134a199432f85390a7e18644509075245a46fc4944aef96ba03845628a371c6e25fc493898b0d363bf418e831b1d0e2adc57753d396ba03845628a37140e282c71b897f124e262c44a869b1dfa0c7418d8fb71d0e2bbe22780a715dd40a6814974527a65d1a814d56b2b0240a29e9d3d3104a2d5cac6ce01160156061af92a0aaeb20945805029a44a55ac023882516b62d8c9de8b5716763b1c7008b5920522c02ab5d59d2ad337bcad155598b5e58ac0c781932f7a1792a4ccb8729322d520b1d4db061a0c3cae88162aa770a0c030552b808e206c2d792eca9b7) (q (ReplayFast.packedGroup 6 0xfbc9d0530b8c86190442e8825273227fc42787b12b41464e1ae85c726153b461f7845190b2111e3d3884e879b55bc1e6845116d9062e2e3803f0e0641dc327819503163f3a1e6d56f1da2464c2288613079a111c5e056338eee3262223cb85088e58ca242ca1d1645111e1c882ed17be299c57a8c03090a2ac4538832517365bf42238989131a362c6fd82f70aca5e5ab26c00d133958ce1c882ed17be300c2428beb2cee4e7c9e98fdd17350f36ab784511da2464c5ef8b8514ce2bd45e08c0315620f3458c560b86be3f9a716c7770e7638b2768d56f08a23b445b64ee58d221d74ad44ed1a24e55bc8c984510c82190c42c8ed10de226d440b8bc11dca171c1af92f69da355bc22888590c8619048c986132c1645dc5e0939917d62e6c3d384551abe213c4c482a1054e568c6c18ed12579582e42c86430c823b965ef8b8516324e641c890fb0f4e3b928c9c451175d45de37e85c713691146b05882516ba568c8168b5b2efe2d843098b571ae20e84b19869116d233a47558b010dee171c17686410c865094145911914e22114191835f163e246416082030abe28441ea845120361ce48c9445196d22c7c5ab83a1222e02b45628a371502281c228897f1202246c3bf84c51ed245dab19cac515024ef45b19647140e38dc4bf91371e415846280855eac1720945ae8b5b16ae5dfc8168b610c263aac58083a10c82190c42c94250f4e213c15095a3064a5844b058b62ac2331545ac86fd1fb61fcc58f87391f19583637f87f2ac17446457249e58b8615644f2560590ee236c4a681ab09d2150422d55ffa10a49948c7cc4121ae463a932c74d24c957be3c09854aadf058c5b5882502c6301a725c0151c95475619691d4a9c31d24a7054f9807e57ba94cc33925314c663ae94f8868f0d1c98c44a180fe1282a51c6912add1aa63df86a89b531ea47188693145a36a442686472945546e3d4885b109a18b43498637109e065ca51cd9d0db64dd415387372b5213eca0853ef8636039c072951aa55b4ab49f742fd86760bf287ad82121e936968488da4a7a30ca4a514e4ba122392a87ed1a721f928166af8a049df71d5477d49bf86a24f42435c86b137d459631e9164a7cf05249f355ef8b7a5a3aaf5c6912cdd43ee19d90fa9a5f1af46974a11864a2842069c02d01a553e634894f89ddf28dc7775445a88a4292a41c3e92905579e17296108943004c25054bfa76e52faa86ca712a194f3e43393ce9ae317b46b8556f80b655ba774c6911dd11c2e320870aaa330fa4a8c55e180be5b6a541c5751505510e31e944294730cf451c446b90c611aa8f0c60523c1533e02d94cea41f0b5490746a98d7a1aa2aedd7c918d9570e2d0971aa8071a3ca0155b18a0e1dba9fec5a727f944ae1b496be9a0b0ff4682483d8c5244aa28ac8611079139e2738514ab2b0bb4aed540b8a5a570a220c4e708814bfe172940a830b061497f404f850e013aab5cc41114230741028876aad31864942555986b24e1a0d5cdcf0cba199430c81aaaa8b46f422d54918a721972040c07f01021032a29c0b50bda445a96fc6190342197a102c781040a1b0a926c78100221b0a26bc77f1839110e45c84430b0e185426b51fb98022bc45568be90e763c82887c8f7221d0f661ec878f10851e2e3c59854a2d31d5c7af50ff904a2e12622c75d1889415e5d88b6f28a62f82814cbe3174e2f5c5f88bef19322e4a68ccd190d8540165d88c0517da2f0c5fb8be11dfe2e7264cc73b1e0d097e3fd8a030ab508f68c58d79138d073e8028b9e82c7073c0b1912b2b39058e0e7804702c60c8c12f835b2052524411e88150b32165443380d708de4b7cb0791270efa2c7c101924c847b058c12f823d039e40a41ad8351008e16bcad3869125da32649df81eea053011c42e8815228a40a212fc163039e08f4023825f263a45a440885990b2a415c9d7935b22e643fcb5b848712b23d4282bd16910b2566411e81cf02c645a4408921710b2415a8b4c25f039e011c40a85af2b46073caa2823ca05321348fd8851274a1ec4aac4db5970e2f8458d9247167251dc8b4425f82c636d412f8485975e40a45a9425f839e08f412f95a30d221ffc242951c9b6b011c11e825f1b69451642688512fe21e9caac425f839e08f42d785990b2a121c8a2825ea6f720945ab8b69163e0e8410182c11421097e12f802ea42f16648a2c6910ffe0274358416382c656640b1902c9f9707ac1268249059e084a7a1c263166d058e7a181cf047a011c40d85b3102e217442c81630d2256543ff8cb329ea338a7a1d5a3039e08f47e586910ffe0bac242c09f013a352c2424db59b6a568a500d38304950e5e2488ce2839f011c1cb81cf06a204dc500959893e327c45cf4ca99cd22c92500c047039e0e5c1a88137205911465038a0112fe30a403c846f26f50e6620f824a872f073c11e804708a2194c8528f4316da299c57a8baf17822d4c58c832901c232a460592172146316449283970732340c6e785f9ae4a13bc2fc4f43a05a011c8528869109a20547ec85c10eea20947a18b6498b302cc1948c5888a3073c2289144a8975fc44ff445188a240b29f2c5c727c911460e7804710ba2144426881707de0fc4191835d2b461ebc2284f2990ce28f416d84b90ff511463f793e9001a4a54bfe8d071ff90f3e92c8b36839f) (ReplayFast.packedGroup 6 0x11f41eb832527dd27c61ea9074939306a496f9075016241042b4420181c238dc466898b1d821a6c5248e87156e1b0c22780a704010bf64bf88cd12360bf2473c2b90f95139e015802700523c6a0e4d3e91002074c0e48b5310422d54a9890f12cf21356b2a916283934fa40e48c4b1bba2f045fa8baf170a299c5588af509822fac6018c0b2abe35c47a28ded08fe11f44c58ec11bee4db20e4d3e91002074c1b489f117822f7c5fa8baf170a299c5588af517d6300c8bc96b517fa405c90587771392278487287cb0f920afc15c853909ce18646b88f451152013423e890b12de135438c82530392000c3618d471e41139e29c8777183a41d447388eb016a35c48c88d6909ce25ec38c8ca7039230fab5ad67921e259549cc520b9d82246c466897f1c6e125c5f58bf518062f7c57a8a6717fa56447528ee7088a2cdc17e846f0e062c649e9920a93e34fa440081d313e24e4cb59d6792c135954a8490f180de0ba40a490f0a2070fcc1fa950893e34fa44f8880103a658243a49103140e489441185eb106e34441c78b7f2cf259549bb825d2d13035403756558c8637faa82c3f307ea4dda881c7491c6e25fc6ae869b2a0a2de45428ac90bd6440aa82ca9b0e9238dc76b8e012caa54145938b092d07171c980c703260159562f5898b12fe38dc2b49191226e4794b2a560997b62e048e283a12c12281c411883717f21ce4b3c96832d1233043d8825d2d4b01bc0a4944cad13190c818800ead070fcc1fa8cc0ac130e84554897f123601e4b04856893e320040e98b73174a2eac1d08823175259e44f88a072626179caed8ffc93e31d244c5923713e22c92b3cc64100aa137c3d78c250bca4efc14a83810e6527c640081d32ac627c48188ffc93e3184cabe870313e2171c980556387e6558a8e7ccf90d82439423e84589bdb3d1423f89a513c2284c94683d91bda08fc8e788a09bbb20846258bb1156a2be45c38bed180a17ac1d08749106e281c71b897f1bba440c6ae565587421d249898d5d1e4228341788893010158265768c3b26bd55369df8294a7d34fa4a0a965500ee01d49f4880103a655345fa8baf17d65824b3bc5e72cbb1ca40385609aabe2bd45588a67170a2f7c6058bc10f7e5822b2ac80103a64fa4b2a864f032206540cb903327530ba4468924327520282b2ad3e9282a4fa440081d32a9a2f046058bdf17ea2ebc5c28beb2abe2bd45588a670f7e58242f38c6d13d5582619283d718aa58244d28a130cba4b7c1ec88430f1a08fc4b9854525aa25ec61a9689000a4fbab04c97f124e262c89b8e2b251e161c1049682aa9b4fa441087bf17ee2e1c5f68bb117c20e842f58af9156a29ac5e18325222e514caa689a5140e4b7c41b926b2c121d4c4508615047e08241e9928f124a362c3ab82f4ac13315432e84ed1c9614442868f44aa9b2ec45f085eb222e2be455a897f1236553461d82f4a7d320040e982fb10b25fc49f486130c86458c9cc800d26f231cca60896d2ffa3154b2a91772c994fa642c82fb10a20fd49f49398aaa3137caa880f2aaaf01cc0a385df0bca13e4308816f27ce01b29f4c85905f621446f783f527430034837530b8b821bdc40f5097a12e058c3169678a12f59dc0b1444790c24c2cbf88f8b212e111a985c86110a25fc484b4efd83d646620e9c1d31dfa301a8ccc24d04920a7c109502383520cbc72e8e4d14913bf60e996868fab1a448cc41d38faa074a68ccb3916365cd4101833301c2408a674c6410c8621749f493a122c52bbeaab8c048fab1f54b3c87d5104a56623ead30b02c50f36760960884c7143472541d3a81e0f341318b3b16ba2d845ab8ac5146e058c309965d16d2074c5b7877d07ae210c509898b1d823f5c2c3847f1a31074eb2e8b6916ae2d740b186130c82190ca12828b15de2c7c0e98b632efe33a45b041d396ba2d845628a3715022db4bbf94e11c6e25fc4c58d5d1dfa16242c381d3011e1f52577cb5716c22da45ae8aef2efe33a66748e992bb22c02577cb6916ba2d6c5b1939f16b2359c2e38aef16d959765ae8b5b16c22d5c0b1861316da5dfc74c8b01205a184c320864310b2509422887a7054245dcb2e8b5918aa2d8a131c3cd04c65dc2b49d5df1641098e1319126a0130d5480454a1931226f47e6c5891d5f31f461f4a059d0e3abc72e426382c6190c32096930c2620945e08bdf15ea2ac45c28b532732300c1458263166e5284b7e8b9b131a26444c584790a8237ec49689a51e8a12943318e5d0efe00e40d08fcc84c70b04131832d125224ac4938d4d18f222e44a08cc5140a389c7e654a197be2f0460187031ace171c58c8e2329422faab49d12710b2058c30994cd1f4e5a4ab50c7390fe55a4eb49882525ef4bdc5e0569390b245dc37e8817064620945e08b3716325a3e10180e120490f361e6963aad1330d46f38e2b251e161cb41c20724a93f7e1ad8fdea2ff45fc58d567f8376171499a556f8b8244126c9c6ff1b250f36ab783cd0c5a59e4ab783cd2cef18b4893566f81c22c122acc5c10ab228f4020932e90d70d6c4358a3cac1b2e1c66e8b1a951f0b44b0648b790ce0d6c16d8a8f0c9e065c45b56699f861cc2b2ec6f122323eb63fc8fad0fe559569bb9223252a38049cc43cda81e55bc1e6930b2cf2449c985c6430c824c2ca12885d07de213c3d895a2ab43))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3334acd8b9c86f32b9c3e642bb9816557c76940dbab362e6c6768d1110461ce45ca869121e20f7c03ed6552c99000610a837911b602cc19d81a900fa25ec4c28ca71bce22ec490920b23ca000415d810701b600f444b88770d86071c764407d91b606a419d80b3042a1a5c03e898d132231e445d920b199501f66a38d57042a1a5c46d80b3067606a46e78e1d0bd2111451588f1138635fc083807d007a1b2444c8c9f21ae1954bab955a91e306a419d80b3042a1a5c90586c908b6041c4a988cb11e2362c4f34a2b9cfa55024f3c33b1d6e3374764839d03c9236e6668b1a86f31a5c1bc8989131a26446818c791176199c7008a7511b50de61bc897b130a329c45d89212416199c1d085eb25be1b0c6628cdd14562ae463b832525850de637c8379138635fc3338e010bd601e46888823088a1ce47b08b1286f30de48f286972416236c19d8e0103523874601866715ea3edcaa288c901c2253461a922c91b7482c6ab8ddd16324fa42f580791d6e44dc84643798f7e0bec42c8ddd2fe238045c493988357037c0e4880103a625fc493898b1d820de45bc8ac914762cf40d58b870c2e3f5c6af858708de236c59091cd064e039c10180e506320f8c92a48db96e2038458185c7241a1114bb441aba4162de459e8ac9150a28ec5c297690bd611146e791371606478c5908ead239a2e0443b88db129a06ac23c8d5f0d8e185486241aba26e482c8c886972566551429f89e7112a06aa8f1d59b19f22dc2665cdcf1c3a041c2f486c8913f200454d81d2844f225c450803b03b6089a364c03d113e116a1bcc0df03920de43648ec1199540fe23c903e8d933b044bf8b53168e482c2f585690d92566c67c8b3e8d9308545198a7d1d822bfc0d480a719f23b044668d051d6e038443b94bd02090de60e480df06f22bd453389270d922cdc19c91e30406039418e46c99d822334333959b2e9d0de61bc880103a6072406f86c915354f8e39c873d17b21a4487883df2caa488a364c97f0bd644dc4c591e500f23504760896327d2482c959847915aa1b22959c6971d6e4232905c47d0d81377658a82fb10b25fc45c492948d93262c2c386150b1606044bf91371aae3b0463b86c886f30de4a0a83791896037c1bc897f0392355c905898b124e3772905c97f00f21114aa7942b1cfb1bc43ea43799002074c654880103a607241bc8ec101be39f4959920b28ae1b0a905c97f1a82482a959cc0322ee5d3a905cec112fe17ac03c9137088a3ab45768b3323c73b048e68927040638ac363928f07a64952756c6f1136a21648bb881721761ff467c899d02923ab273ec80103a607241bc891b12fe037c6ab8e7d161a2f7c806c3a119b939f646686671d8225fc2f58e0100f244dc58a8ab915fa111437882fb10b247343ea97f116264a54a80817530310de61bc941506f2072406f8c4b12fe355c4c589271cfa377657a8c0b2abe377273ec6f912fe01e422295530faa50aa6a3ce0110422c6a1bcc0df039220040e9837919532d3c17d88592fe2458c5c4c64312030fd442843799d820de4acd960b10b2555436043799236233433383a106f233745864667963202cc19d92ca86f31be44bf8e0100f22c5422287d510462c4a06fc1c91002074c5d38b731682403406f8941134a27845038a1306f21dfc3be8bb12bba2ebc6888ba30bde17c41d08b8912022c9419c82c10cce25f2480d59b12012e265d18a8d15a2290c5c493e31cca2b9c0d089e98c32198a480ca8d15a2290c583833b0352372420683d515cd0de65b98ba3201a0de45928e912bba33345d84379974633345d895dd17460de458387c92b364f8a1bcc1a916820cec5468a43175e5774688882315c6534c3e587c90be22ea41e482b920ea43c402a817518e5037e40081d3039240345a089011236249c4b1898b195220040e98ba70efa2ec4aee8baf0efe1e046a38b73164a0b0419c83a117462e9c06f8379171239944ef89e92afa34ec4498d110cae10321bcc0fb164a0ce45468ad1092e0de471591e30449037e5b98b2505820ce41d08a8d14862c1cbaa893f128634ec79b8d1118b61f3c32a85891ed2037c83a4d479002074c37c8ba70efa2ec43bb8ba921e21efc5b98d4706be566c5c493e308f2129401a8e77842652e26a3c775160e0cec6a392db18c9351e583906b0d7e4aca654c1c91002074c5d38ca916e62ec47608927174e2d045688a431cfa351c3604ca996e640345a08baf2bba39dc65451f58be217bc5734e779746186430a83a11d82246c5468ad1148647d45838e77164a0ce41608e911e7e277c32b8d3b1a2139deacd8e76a3eb482c1d0833b03523cfc62d8ae69e7f1f2c79f840c9dd714fc2f7865d1dd63442654cb731d8247d465455dd975e1ce439e95fea3eb2e8c5d795dd23ea069c2f8865f134634ec68888230e7257fe5d4869121e20f7cb2a8c72abbb3b044c58ad114862b8c4ee86a58d4a30a28fac3a123ea4fa63a7920b8a7e17bc3e48fd51a2147d610a8ad114861a5c45488ef1d82246c9af8eb703c940365d58baf201a45f617d88592fe2558c97e8c72a083284c769461d934a27843e682b90806187430d8c1d30562b9a201ca1313c22694331884308061f32790cd571a1e36ea78dd5dd188137de6c18d032bfd37b615d91f50b1136960d4917d1b4937762c3847f1a8f) (ReplayFast.packedGroup 6 0x20040e98af300011dbe02e876e95ab2a6c9a18ac90bd6353c41b4ac998062e6c9a78bfc8edf016c3b747e5974e2eac3f28bae95834d3c5b84a858bd63a6253ec2e52c4a052482895e7060e0282536c05b03da326a51dd32700c20504af349cfa68e27324d6c76708be3e5a416c82d2aa5236eaef8ef71d21227e89a8816905b00044008f3b03a520765c3875b90422e1238acd79063d1b26348876309ba5c9c49193a70bca0524bb146c790422c6214cc2e5264e4ca418681ed018a01820e4c6f71039000640081d30392000414c86a9978207e4a9a43df85f62164bf88b89298107e634890f10d4e0fd4a60864107be137c3d7884d0eca07e2353d0f100aa0a6eb2a94c0853300040c5ca6d178500060e4880103a600049eb8bf501b654da06fc6131d89036e34890f101060fd414d9378810743c402a8015acaa4de2000c80103a62a6c40081d30392000400a8b850106199c26a8b810eee2dfa041c821170d005640081d3039200043ba80df031620e406d801519520e8414c80830c26185430c8c9315da2aa444289db10461e4a14cc29105320a5c5084083874217ac192911710721dd4353891b124e262c9af8e2b23ca161c35f83190792208c427808310b2268c57687568d4f20e43ba89a525be1974411853501062a9455488592631020e848865d0a2202069918792802b20040e987750d2e1ddc00a8b4d0d2243c4040864127bd02068788857109a0fd48b1801d9cae137c0fc40158efe1e042f5877507420c94a299117002a076c4bf892713160074041807f010226b4332401da3ca38ac03c83a10bd60c9488b80ad002a514c45889510d4e184c42b83c9251e081c894875127e2007468846a78bd63ad464f845b09e23baa0edc3a10f0225044d28a07010234443e187c10ea21d3c203865d1882139c8ac40db8eea036c60182fb10b2324cbf886432731036e5588af516a620e43ba83690eee1e043bf80db124e38ac41640db95622bd441c8369134a036c96f882c81b725045a986a716320c945588af514ce17a42f686c701b62cdc16082031c4e307486b8f6903b644fa06dca07134a085406d85410d511b1e30986190cae215c5738f4a8d5311e46af8663131a06846fd917511611a9e070939b25b637b20c5c0df03920004353818b10422d5460286f10d52281c4bf8079088a39f4aa946a98bd6344439c8a3b2a9d062e40081d3039200043ba84c11816557c37895f312321a4473e875d188a4afc35a873127321194510955703163cac58c46a78f7e1e043bf877d0d5213045aa8a6b156a2be434883a10d4e25fc48d8927232201e4222935f1c56073460e86b70dee1be45ce8b3915d65182353c5eb07422be455a8a6b134a281c96f8d11183a0c943a8874f28a63102000c1c91002074c0008b8510422e1c26a837c8ccf0bec42c97f12a0a4bf49bb44d58d2206aca82829b8c821ebc72b84df109a07e6a7b8736835743c402a965526ed0006000889e8247490c13040019002074c0e48667000206ac4f08123163a32a45a98e912a621ce434890f107be1352091c80103a607243338001035627844d2894101be07e41928123074217ac040945325be445c00a84e7215233e430a89bd1a06362c575935f06f21d5a091c479166e4964101890916321b1c60189c3138a1bc44da82fb10b222e449697f1102e357c18c9399022e048c30983c91fe107e60e48667000206ac06f8325140e27844d2894105360e842f58d111046020488b92df0e72139c35381f91cd226f46c586c88d4f2c8c59886f714750a6e34b8a67166e2bd45588b9b0dee0a6c601885922ee1a861b0881685370c944f089411d220b0471387cd0d4e0a6c68386a0853714fc1608203073a0e7c4549075139e0f4c3ad871505351a8629c853f064a0b047139453080e0f4c11f86a120e91a9e2f6865b1c4228ac83a41f99c0217ac1d093e915c6469c27383390582514c88b87cd081a0054056865920ea31044508f45249a226423e89c5007621dc48381f88ccf06ac50988db0392000406f81ab140e27844d28a7d092e11e427b8c0b16720e842f58d110672080c41192df0e721b1ca298bff137a1a448548d030cce185457586f10d4d29f606f81ab1426281c0e482bb199a17ac6888b9d10461ce437b8bff14771a4433348f1874242ca350cf690d42089a000c0df035627844d2880103a600045608a7d146623c459f8a3b19522d4c2a085eb0f92199496f8ec50e9e069c30a837894772cfc27b8b5491e300045198a7d01be06ac50389a51282072440081d311e232a4acd8b5315fe17ac0d486651a0a28ac4e4875124d128ae1e982b9081523c600081ab1426236e6668b548ccf0e8435a8d090d6500060e480df0356284c4f0880103a6000446d8a2b11e211e46ab919119f2270c6bf89671172199c56a91e923ca357c70086150c320de46ee4a2b89ee279e6a38c0a91b711e446d960b10b23b3c23c8d57232233e44de89c3138a362c4b388b9125a2b548f491e51abe38ac30a8379238a300c2b483a10d910de62a0837891b7236c478cc2b12f5236e8c884f715f22ad423c8497064a33e44de89c3138a362c4b388b9125a47a46af8e2b0c2a1a9c3df82bb074217ac88b86c98eae4d7a353caf9156a29ac6028ae70d4d000640081d30392037c0d589a513c2281c509800101b6)) (q (ReplayFast.packedGroup 6 0x299c5a980bf166e015c08ac2e913d502fe1938203204a1b0c8548f4501c2039c4de89c3138a31e423f8d03112a241c50a9191251a1e1411f8227057a228202bc0012abe302c40081d30df2015c91a8763076a0504c20838b07921c9442185e31426179c0b7816b12fe262c11c93e5253d015e34886b503d21b24a40806130824c7c0a083eb2732137c02b85e4800320040e98001017e045481083df21e259e414d4115800220040e986a9017f062c000c001017e20040e9811505f62164bf882019712326a096c8591f4d000628080bf202e04b40008ba716e62eac6668ba8800304b405f85011002074c00093432d2a405c39496952f4e405c17282bb06460d5c273820085775e9c15d878f0a960e3c185830d039a028c6ae8d0f0ad1152ebd3878f0a9620dc0518a07061e38dc79144e78f1e3c8415d882309ce2dfc5898ae916620e8c1d28e9921a6538430a86190f0238dcc188c1c8f1f2e145fe88db166d08069a190172f4e152cbd585650e52080441b8a0d1126208c5bf8fb1157508065fe87770401152e9a1854b0e532de464590d31655152e15d856912f625fc6538a07106e2ff4aef8b36857744042f58777170a434c59b412d825a02fc11acba910462eba096c00106aa02fc280880103a6405c172812d2ac20c340e681e71476579c02e8147031a536c0e08fcf2f4e08d472792a8846b0c3405182350ad225ec4c08ca718ce3574b5842359b7e33b2096c80103a62a6c40081d3000202fc2808115202e0e3cbd3812d2d2a4d0c1aa82350e06359c2e382bb0eea1ddc5bf8bfd16263ec441b832f1d32283430988931c82215a1b9cc6d13550aee1008837140e282471b8ec11e6e357436193b10f9508062738f21170a2bd458c832f03523cfc10082b9057e26944e48664846b335ca588ac8825b3eac8e291010eee4f346768d670b8e3c842738a9b0bd617b45c28af516320cbc0d48f3f04020ae415f894113c210244f887c8822b554c05fc5011002074c05f87bf022a43c48be88590cce37bc3cc97f1109e184c3219103001a4e6491193792ffa315474c899d22ee377208ac0011002074c6159433039e40d405f880103a60004172850118560454a1987bf046a51e40e7861302920fe4006872924860e1c29185e72946013c16e87f70fea403c0e086fd101a203c02283732a5e04b441097ac846b073c309814905ca05d468388d1032e460c9938f5d014613949a385e7201e0aec6f4856908f225ec6f3975a839f05247b68a7d0bc9045600080bf1002074c9ab94330292045481a825d0bca1374a0041159002074c00082e50a0202fc615943302920d5437f881b0f7e073ca3c83f9001a1ca4c219031070e179c51f804f09ca152c309904f0fea403c11a919929e6045402180a3092e15a415d897b1bce4a1211ac23509960dcc4108bf717da31545ce437397ea51745f541cf9002074c00082e5017e50cc0a483550dfe206c9ab87bf00ea05d468383731a8e172c8cc93290146125c2aa84bf006a13943af84dd306617942f3861305762dcc5d881cf160e0f5c1978a6f1192040a15dc2bb1bd215a4015851912f6340c6f389a32e6a5d04bad878f047e25cc2a28de3153537b65fa8b85181637c459b42bb8ad225ec67a8de705762084b9a4d4f82920fe40068729070e013cbda437382920b9403a8d071a8e0c2406a88d106e5351e0a480a120a24f9a683c0bb01d6028215dc2bb170902fe280880103a6000417280bf21e25ad4b5996792caa0034876922319824ddc6399379001e00b449780232ffa3b1c4ce8d0712b6538419682031c6e25fc493869d0ad20734051830f06ae4bac18e4d0786aa1c0ca5c40bf8a0220040e9800105ca02fc62588732866403c0a48d07292e1eec68485eb1a8e353c7b68d61206a23441fc4d4f82920b94993830709ba028482885e49a8f53cc99480a309ba15a42f2897b0c2633d46f38a732e693426c1781f105060352683d00f18960d5480488191a0e172a05fc501017d341e64485eb10424012644d3d317d51eee77a8c0a817f20040e9800105ca3224683830b06220d5ca6d838b1ac2096c12e83f900ea01b4adf87bb017e04cc0304d07a64e0edc26e9433029220b42f280572b95322640081d305ca32240f8982f050a0a0cabf8384991320040e982e506aa079ca198149105a5e8c1b980570c9e572c4688a7d89ba4c9a416c773052a32221b9c14905ca526c81885e506e61374a0c41158176045405045019002074c416850105f62164bf88a7d2caa326e006961695ab1d9c7e94a7d90b21bc44da8e7d0f32547c98c4501905a20040e980011e7630ac64d85010dee1be43f28ccb14fa332c17294f30616028c05d838f076e2b54b1286132b92341c9f18bda9a0f17ac2b4897b1302379c79b8e8720a5333659288db8eee236a280c80103a600046668d070a0229f61ab8a7d00be4efc9a38c6d0a52138a280c80103a60b94a79830b2652206c05d83b70b96589422f904f0d76140498d4d0782920b94ab083551fce0edcb1286410c862124006838d053a0a941224ccd805a00c466583550491326e40081d3000220b479d81eb1996326c54d4ccb801e26ac4f5895b13f659044b84c9b83da20040e982e502925894af386130c860c2405080d701ee1624aec898d131631e44d296b11e8e197441190ae9857) (ReplayFast.packedGroup 6 0x428cb89459d96c22e8c5bc8b0d168e0e4466e43e187c22dcc5838b4123162d6a2b6d34110525c4c42144038e060db61af91a2821b015cb07800100ae058c309810d00860db431d863f2a2a403c625821514e6284c71b897f1d8259c4b81840306aa503c22a8ca5039a01bc173830b061e57440b680a300c215b42ce91a123890db6253836c821b21cc10a80fb2c16312c086960e894f1be41aa8efc88072cd420183d187a22df2201ca1510521df45ac8b6308aa150476984031e0e285c4b1874b0e9a22544f884a6821b043450ac82916ad0436bbe8dd11ca220a408649f18942198a086c77d146e2a045628b59021a2d8a4f3d0ed297127265ac8b1f068a2c021e8c3d116222d2c88d8b6480af015caa949bf80024fe4976491590462f62483c2610711227e90c938e905b2ff45a98b85180648cc59b47e597b23ec485786628f0b2f645fc8b9516260d145984729864a0cb458e46a9864a0c6a30ecf371251045690c85e480af000402b82e512b21ffca1992b70292073c6a5863f001a486c12e80d5264e0edc26e882d0e65015e02b900e817f16549bf85dc80af02fc02b811506d2599a08dcb5513ce2e1a05fc115023602fa2a5c2a3049502fe05f8c4a8a030a1c1e344e7850e20b208dc8731f5e000208ac7bb00ae000408a8c4b10e62fac5c28bf516a6299c6058af51562300c58c84c101660cec08d8b9b073316bc15ec7031029046e2a08f070e961d3430e897f123644c208ac21501f60d7c4398beb170a2fd45338c0b15ea2ac4601901509822e6c625810d88aa1504783874b0e9a18744bf8963094e00e462e856680af403c54d8057000202fc4ac82e90b66415205fc8212931015e08a8958800320040e9800100ae02fc1f68bc10d4e54d205fc18b00af000440081d300ae02fc08682e51f920ec408d83ed025a0aeec1783848237403c086800106a220040e982e507620c3405f88672a323f2402b82bd09660e2ca6d91930732046c6df82ba89673a74c1742bd86a20b941d88fc9057a0e6411b81f11042607a1cccbeb1b7e2e6a15ec6fd1985043600080bf10ce1efc02b880103a604341f6917d1da25fc44288ca917124de49cc86132a12488c2f58c551d2a59348c98ddc821b4f5c807880103a62a6c05f8057000220040e98369021a17ac11b811b057a185c5aa8b3903be0c9c2598d0b23262c6a15ec5eb18aa08dc15d91931042346215dc821173908de43386ff1a8504364338b5317d6299caaf82bb23262e6c94f8455131209ac8548d8305b61bfc3ba96a10d3502fe000880103a602fc7e483b106a2043442e83ed026e546421a8237295d04369eb8057000202fc8078c4b06a220040e982e507620c340518fc9039a04342f585691302319c08d8d5d2855046e4108bec821b000405f8057201e0d4440081d305ca0ec41868fc917d6302caaf84c122f20434635982f166e0e1410183c91d850436a6d8b1918463a1c1e4898b1b7902fe02b80011002074c08d80bf10ba0fb44289227109e19043db82a3021a0af4647410d86d22e9c5688a8d021a2d045d28bab175e445459242bd90ba0fb44288613268621741f6884f0eea0da415e835d2f4e26fc79082bb0bd6208c1cc42bb95ea0aec58c42bd90ba0fb442787751e0a10d421d83b5037e42a464485c72961046e02b80011002074c05f885d07da2144b3c90f12d6a2e24b5980830c2633a49118c73276e17ac0068c551d2a00b4b26929506ba171cac240bf80ae0004625900f017e17ac40081d306d220845aa8bf717da59945358ab515f23014802874906b631ac58d80b306523a546e78d69222e185430c898108ae0ea41d391bf188502fe02b900f1896000440081d306d22fd45a98beb14ce302caaf8af51562300c260939f17360aec58c835d017e046c59b42bb9d0e26244c88d8b11764f4208dc703201e322440d40578002015c9a5800100ae0d4440081d305ca0ec41868fc903da3f1c15d885d2d2e0fb496e811b113d0aee000880103a6015c7e481ed06a20b941d8830d2aa60ec417286c93082018484483eb07d205bca8a81c989be178a02bc0011002074c02b87bf0de2219c0e483ed22fa3b4465481372fe221445c4835d0c264e6491192950bd63a520e4c00100ae20040e995530de21a446228e7d0eba1ad40e4913d1442464c56a948101aa27ac6268ffd0d221d7435a81cd0bd620845aa8b3921a22c6a0e4c8670de20b6c79490b90ff5015e0008057039221747ec82bb174e2d045d58ba9164a1f9419395df057a271449689148577015c9a1880103a62a6c00080570392217440081d307da2144309884f0eea0aec2f58823169a2fe481c82bd07333a5458942bb9fb22d4c59b90a917360af458c83272d1d089e10190248393554c02bc0011002074c02b885d07da43c406d8b8900aa21448b18c73273200349118613001e5ff475a8e95133a0af44c74057a01e4f5c02b880103a60004912882116aa072459c8203044e0aea15ec35d14e10aee4108b5516720c9c34886c9290261041e48319124a24a46818c7900f2565c22286f72175072640081d310420724113c2e91399072640081d30002208491286c9290261041f583e92996084c26f81c90c2617742f281410c2107261ad86f90bd62bbc74a8b1b039200fc1cc405797be20040e984c118062ac457a955f1816))) (q (q (ReplayFast.packedGroup 6 0xe34993829d196d33a60008d43070519c60008b350c5e18ac1c186f110ca509c02184a715260b4465b8d0b0c020504674838f111a0ba440a80d10ce205ca674c38300022cd430988650de2509c02184a70c5e18ac5498ce92a7e33b65d88bc322fe2d52674c75d0d224afa59ac3830de200044328ce919da01dc2a883f92062353c6a18d0f0bfe1804b5d8b350d41353e2a886f110ca509c68786012d761db416b8a029a1f1a24c1485de99db00041c18ce919da343c6a18d4f1ad235cc2ff86012d763c5459a4d7398da01ba6b4d377298259349bc929524b24f6a6a7cd431a8f1bc443286a09a871bc468cc8650b8a2052687c0010de22194a138043094e2a4c1688cb71a1618040a085de9a170b44378876d00c22a3c0f49383048d2a4e9bb9399298231cca658a93252933b64328e7d2c5a293c23285570d0617142f04ce98de20004432807500e6205467492f90f7a180433a876d0fe133a673e8d992c5a293cacf438380020e0c84b4ccd86b65c62652d0a506ba06ec2e293350df20112644c35d2cfd31ae434835d28811cd6aa9869104b648d439a45098b8a3e04384881487070e0c30997bb0002194c807850910422fdc5e18b9d180a2fb46af933d1e993176021824c98572bbc35984fb00c12cd60f693ec870700041c18653201e1424a198c6d0bce20845ce8c0517da2c963a48cd68707554c000869107061804b5d92351ae6096cabf84df0bb25134818976a8707000463686912ede177ca4d895907061d94bb64aef8d6e0a143594acb828e6052284c50917e929c61748958879f2f045fa8b9b079e2c621bfc35f1dc5000600080570c7a058c1bf85af206e16642439655276e0fcc4bbd03107b11e3e3c78c0286ff000402b863d02c64a4c1bf88591862451440a456d87da21421bfc00100ae18f40b1856d06fe59e4897863d07b115b600080570c7a058cb2a92ed06fe58ac1f990f12006405c3ba82a92052459c30884f915de11bc3608ec113c2323cc0b882314e22eba1bfc00100ae18f40b18977159615b41bf96552c5515b600080570c7a058c97693bf15960984665856d160f358c06a437f92b201541bf8d4a959718f41f990f12062332a4bbc00100ae18f40b186f906da1674021965512ee01dc10994b9102238c4295852f15dd25de31e962b07e6400c4289383054625da500c86706b628f416d86ff0b663eb40218a0080af015cace406785d2052400680a1111a05b4033483f94b62a945748c4280af554c0008057107e2b5456585af09592b562d785950b32121c3589733256e0fa49f34a13895a16cc5094acb8c7e18ec95b83e90019284e7fe895b133a25b4626898f1b9a264a41fc057000220fc5094a7d9aba2fb241fc63f0c7654541f4883e94e32fac6018f0717352946109824a9427000402b9433256e05241f583e91a9658aa4f8cdb516dd26b62f5954303522942184cb6d1e862e1202bc0572b39046e37f836c80af015c18486fd000216bc40d811b05ca4c741ab87ff135a4e542439553137f0b943ff80330292073c31f945b001a0284183888c935b0d5c17285af0d22227c256863b0c7e0524006888d264e0c144d6411b8236554a446d63d07151d7e5fa8b53170a4d7459b411b80020c242d780570dfa206c08d836106461efc4f8905505d20524076859b014211bc051875f17ee2ce45aa8e9b17d91d7e388836910421d7a3c6d5b50b311d7e5d78bf514ce2d4c5c28b3715ea09ac5f5820308ae404c4928d831b163b5c2758f6921990c2618495528e971fec3f882a305b915b600089bf07b300ccb1443098002046c18480570ada2b5431d863f07b220845d88be1173a27345f694cb1d8e51e412e873901aa164653e873287b337b44f593990eea097406a93270ebe1374399430980ae046c1848b8716722d5460583a1173a0ce45d88ebf0e962fb2184d55300ae15b408d836910420bf65d78beb17361154135411b80ae000418482fd17622f8437f85af1a020db408d42fdaaa6223400080570dfe0c242d78d01092e08541b68c4910421efc5d78bf514ce2c645a98beb170a2bd455883d705fa43ec4d28a13071e0e741cf85910c260f64421878d1b4916462cc86b101e24adc1748f6d1a9e0a9c06a4309911a015c37f800114e2575456582e51a020d541b68ad50b22010c4e691652332052418480a09597015c37f8a7118162f845d8800106da5262538c0570dfe0004538835506da2b2caa94aefac6a1792565c04305ca1ffc4108aca95ab0b943ff81cf00e201bc036962a959727ac95b8149039e352c31f8d9d27320b441254a71911a015caa9901100021bfc1b68c490e2220843df8a6716322d4c5f58b8517362bd453880b307ae11542f485ed21f60e748668d6894e73f048cc4a7194ce2c645a98beb170a2e6c57a80b308aa06a41eb8f571b3643ec4c0853b073a0e7c63390cd0d3528664bc8544942f2c14589945f161d2236000888d13e2554a44fc5950b32121c44f49f18b5e5b1c4ac488d80ae1d2e2b695528b3b16542cc937f022915b63488e7d0eba58b45658a4f0bc5043626784cd09fa157a02bc0572c1e043402b888c87c3402c5b443d186ae468a086c05702c6184c000810d0b5e1c0c6b38403166a415c2b68a131432246c4938ec1112616741e8832310350f461f083d11b6611bc2cd80d70636) (ReplayFast.packedGroup 6 0x8e61728239286605240e7862b0c5e545490d82a70b22223217ec6910d9208e43b296bb2802097439297a107f10b8e171813900020bf41dc93272aa60e0e2ff84dd2f610bf609c95530d92610a171c1390002019c2e08d66847356a4abf83f92d7618bca4d41398002019c09c823907060bf41b482e2847304e41e480010ca608e4410846885fb04e41e482fd0bf220845fb8c05170e2d5459c866d87420b041018a108bf32fd4605875f166e13046a8892885fb0bf4aa9446997622f0c5c38b5516360e761d08c5885fb000432981390792019c1c182390d220bf415395a90eca48d4b5d81410bbe184cb44838f104233b217ec691000204e41fc862f05fa1d94be942fdaafe5aec56542399782299c6058af5170a2d4c58c82fd138e0e7c1ce89251a0617e411c43838b8200fc1af8e8107f201dc1c14465a06250ca1c1c5c10e0600fca13835f265e1a0499a42fd970a0f5c59a42e3acce1eea0dccb431d0e2bfa09cc001037201dc171806f05d205244469243071a0f1c02e96bb09c604e2171c25d00de0aee1748dc483df0ba403741b9819e545431580d1a06201c2067c62f1b31019e000909700020e0c067806705ca3f241d88351061a4d2c068804329b60e2cc1786ff05f903468528c6b0dfe0112033c0cf07060004432806707d60fa40dc80d1008a11a451181ef2aa61e6c674866d06f506e600088650de2329402182fd05761544315837b05c6280c3b4876d2d7606e43e942bb857631ca1bdc5510c561fe416c841d2d761a2215dd295298259349bc916327b603840598329006e080c98740678706019c46a83830576019a09cc37b0bc5019e1c18001019e019c09c80d1008a11a40f78d9914461e6caa9442b976e2e445f192b1165904e600088650de2429402182fd227a1ef42a8862b05c632dc501948102721db2171c86505b25aec344842b102d019e1c18001019e019c17184652aa519b62a888652cf60904b5d8689092606e43e8806088d351143178c8888cb034402298352902615c63587fd03de55446cc8a2285c7000403380d110ca42940f7903108ca03d47f98a230aa21fe43f882d90ee21364171446583de3664511855119d21fc20f7c62b0c5e288a068c8650dfe21aca13804280cf000443286f1214a010c17e80670aae11943f980d105b207ba232c55729021da43b687e92d7606e40a08fbf02e503462328f9680cf1fe43f882d90ece1db4b5d9481037205040b986890d1a10dcc0a80d1287a18ac03342fd90ca0d6c33f8a3c819f0e0c06788d500020e0c43282fd019e0aec15082a708d2554cc1a93272d1111a64dd87f3264e500406a805b0d410ee61728d61070a05040a4982f18a10aeeaa9825d05765a9216ec14900dd0aee45181412a0e01ba067c66d0ce20e0c000886508d2033c17e82e505ba1f641dc83f9206219e42ff8601264e0aec9f643b98fb201d46cc87bd031260d4957932700da37e4b5d42dd80020e0c338866d05fa11a406782dd0aae15441dc83f9001a532cc218e5287734c9c172814715960e2c30096bb305e096c78a8c5085bb0b9443282dd07720fe481886750cf21fdc2ff86012d761a8614293ec87730b94432807507720624957868b0bfe18042e288131e2a590a1dcc14705ca19d46b09243071a1fdc1dc96bb19225e8216ed83519d24c9cc2187f707f20b746fc806c85fb19c4336836905fa20845d88b9d170e2fb45aa8b3907421ca475f46799a1e171434142e389260b8a234c62b0c5e5452067c66d0ce20e0c00088650cf2033c1fc8075028e1a843de84692b7e01b488996bb264e37e2350c2e52992155c993838b27ba09ec54940cf80020e0c4328679232a0b943368671206219d43508d991ad21544501879b1a1e497cb5d80cf2bc11a8617289bb0fe64c9cc21877124be0a1462846798cda0e0c00088650cf21a82643cb7316fa2dd45b893cd16f532165e08baf17ea2fac9e68b9a94474a549ed95092c9a31cc51191628cf30e0c68c80008ceb0b7413a827f070919b61c1800110ca1bfca1380430cea18ac317951505a219e41aa881f049619b415687f88cf30e0c00088650dfe509c33a862b0c5e5454021867105a218bc31586ff10ca205433687f90ff64e0c12382851f8119d6000838310ca1bfca1380430cf201cc168867506aa092ca898a8fa06201ba33ac3830cf20b44039800110ca1bfca1380430ce219d490d9513151e26ec123828515275aeca4d87708ceb0e0c33c800110ca1bfca138043102a19d40a08a931146554a549c00110ca2a3c46ac79d2aa519d633a85df2d76013c642467585a21bfc4328a8f0ff60aa446a8675190e0e2246ac07300ee0aa49c1838d070a091c0a088788cf300041c188651f4e00041c188650dfe509c02186791526154468796bb05ae280c14293448cf30e0c37f800110ca01d40a38679031223543de8d0b1a861a243f887f905025aea6a1c6753029342e37f8cb48a0309ec280838a91ab00041c188d519d31d84be948d580020e0c43286ff102a33a416b88d499d300040a388650ff619d42ef4b3597822ebc5a98c59163119e60a388650dfe509c81880f50332205433c98148ce300041c188650de22cd4315862f0ce233a46b48d471a16486c15082a7196e1fcc3b494009a17342c0a094db0eda578403085571c1232da685c2e51ac2)) (q (ReplayFast.packedGroup 6 0x1a3c9be800f189a00cc018802d1ffa01bc03895090db21dd464c899d08d228fc26587b989fe157a3b4c1a303660004316885b1b4e0fcc9cc951b27411d9e02787f48ce710f46b197f2834700043b381a28b1f0fe409144e7854a0aea0d1c1a30b1e18bc00084e70dca1da431f88b700e619cc3cb93088ce7163c0d18147032e01cc03682e90245163e3b4800109ce1b9443381a30f7a10ac339864f0b1e22042458a010d02330c3e887e9142519ce3de87b90f460b4c51789bb0ce64c52273c1a309ce18fc317975f0ffd139e00081a30ed2554c3dd886b0dbe139ca8a86df09ce1bb43fb486b8f7a10ac435864e8f77000457986290c561eec37686df0dd6139c0228c8914451eee3158681085618ac3dd87b88fef083cbd947698002068c3b486e50f7a2bccaa9879721b21a3483081410fee1a043dd946e90db2d4c9418b848fd31de415d47bd8a5a14c4369476980022bcc3b481a30f7a1b7caa984e72a2a051c3f4806c90d7163cb6644e794621eb412e87370bb6139cb44483d8ffe20b617485e08f7b1ef43b481a30002554c416864f08561a0495b8032905b000457981a3028e1fde2f087e9832a065c9d447d18c9e530c215412382460e323dec0010ed2068c317842b0d021ee4aa987bb84ba0aec01947b98c5e00342f04779854a0aa436a47698346000403b97b30a5a14c436986ed041d068e00081a30ecf1a4caa9473596921b265db89c7161d1abe5e18b55138e2c6a2c8c82d17d5068e0d180010b22554c26f87ab0d5d1a3612d87610e611646aa9800103465f4caf4859118da37e4006804f1461068e00081a30d2607140a48c6d0d4217949df807709b21a32350c1490d4231b2338c47b10ed15666b185de887b01746a941a383461564aa980010dca5544000868107d619c20d1c001034601dc21e869300e2052463685e509f21b1e9df868d8c2209840b880d4887b068c81e8070834700043468693034610f40a486a192ea3c52346c55900021a341f583e90d021a843dc468d8ab221b4346938f0d430004350814702921642350c0010dbe15642f285df09f2553430895a902de4f9c03685908d1b156400086810ce3051c33846818856367464a86d48ce3000457985df0bca358c27c86110bc205bc174888d27cd15662ac9031000219c40e2d2e326f903d607a81c5033119c681880010dca178601880330dad15660009031034615642f0867100ee4efc36f86812b621acc28182612fa11a063d58ab28347000434781a28bc31784aa94559887a19b4340443d98da0004349868f0ab210f437684688d0331b4000921f0bbe051c6368591000119fe3d595528cf3208c5c24671aaa655344f9466d98da01c20d1c43d27564ebc019802d0345178681880011b32164655987ad2a291566000869318da1774b1f843d00664eb4a24446998da1774b1f8033005a4eb42654465903612d4125443da6fa27340078c4d1ffa25b43bc899c88571b5c9c186d2873b1bb409041b785d20f620b1c52b0a4e1b4a090c48f00621b5a033cf8d27b5000603380010c5a058c0d983f510b6213464a8775252606dc2e0881510321bdc38186fd05c615343d786830d161dac3008241037a048426442e387ea0fcca829509001a4de49cc93db001e1d2486941b78002019c316816310b621343ba81b307ea0fcc41e81b705c645f4bf88def07be5934a84800d26f24e6496489aa85c70004033862d02c606dc42d884d0eea06cc1fa9293107a1424171839d0f5e14ac29290170bc2321c64285e70bfe1804b5d92a920d24fb40e681e7077238dc760869d08550ee64f08e9106e10e761fa83f32c9a558ca84800d26f24e64a60800f0e924f32171c62d109a1dd41fa83830f5e14ac29290170bc2321c64285e724e63444503897f046a15a40598a16836f0004033862d02c64a4c0d9885b107a06dc17197f10de20e0c2e289b4836f019c000862d02c606cc1fa83f32526216c426883d073a010c25381b71ad10e761ab8ca285c70004033862d02c606cc949885b109a20f417185c5036e0e0e1fa83f30792458cab19505273253041ce929485c718b40d9929310b6213440a86f9027206de29596e282730fd41f983c922c65414006937927324f6c336800e819f149c26340678002019c31485ab02c6033c43483e70b3a2b5444f40cf8002019c3148163019e554c17287ff039e50ca067c00100ce18a40b185ab0b324f64067900f282a04e424381b7225e00ca0dbc0d728665ccc95b82e9029203b49f38ecb0792223418d838f124a362c9a486c72c1904e600080670c52058c9ec937f2ace1792067c62927b216ac067878d113e29c401940cf8c524f642d580bf26fe180439a96ba80cf000484b800100ce04e406791930dfa156431582e3279d033e000813910d2019c2e08fdf019e0b947e483b106a25464a57930b087a0c34c1781bb29b60e2a067c001027221a403385c1019e0fac1f495150c561534b548818819f04e400080670b8221a47ef8383019e405c0db40cf8002033c232862b2a2a09741dc41b786d220641ae81b687730aeca1941b78082599c5fa8c0304d611140db4383800204e4434956f00cd0b8e2e08869220908e60c4868a8273000403385c102721bf465a413982720b8c11c955285fb09ec06a423980020bf411c8383264e1dcc02d8df90d41) (q (ReplayFast.packedGroup 6 0xa9c57295fd0af52b96a3686030baa2aac2af87330ffa1254264804f050a349256fc2a304022b7c3488f2f2d32586256fc3df04020a8c3848815111e21343d896f307ee4f0c3f39699031e15c4b30488f8546190c42583f7054e223c5438ac1a3961aac3994a87b03a01ba447d46d0baa2aac2b887330ffa0a1456f43df84020a8cbf8948f150e1e646f7884f0c8618b41e483df025a1bfc4da88171f5a16fc19182d1252a4e64a6093772446458c333c1a901c232121efc2010f32213c1e48def0c862a1ca4797f10546011456082fb07be199cb26937927b611e41018ad522c64a3c447892895ab4f6c1728959208a241c94a4ac1840237bc316948f15ca1e644278a872fe20a8c62f82a705424af43b0946d0d5615dc2bf80a30b7e2b545608b35966a328e4128c9196ba2c7c5ac890716011e1e4128d1116751aae8e586ab0e6d08061008641109a14acb718786991316fc7c04c8786aa6142618cc312a6923565c088d516fd30c664389151c5e2c546188bf8990f2e5c8698b2298634d3c509c90716651e1e100864105465fc43c342018546284c10087b7109a213c71886130c860034a6089ab1862321c2df8f811ada04e2643d379001a003c3bb82a3252a03842c6899d0b76188440a870305c530c615183f68403284c15187bf150e08042df8f811ada26d440c86f10646568c5c48667195244bc9cc93db2a120e844d587431f192a1e61890c88403284c1008a86990b0c6c6bc94d2950f284c54382a318be321437f88170646321c428864326ee4a549119399298250941e5902a990f0fdc42593ca990b0a8ca479059158131ae94a964d2982241c9ed4c5f9926213c32183f698a32f545878b6320462eda59acb1117ae2ee48118b6495ab2df45818b7516e2241c5904ac1a5ee2fd2557c6ab04812a1e2fe82210c5a4d4a509ca13109e0fccad14a7b817a01ba511c4a705d5284e15782a90e371c6c03742bd8b760af2501d7650afd26a66978b4a91ab2df45bc8ac116e9121653d873d090a2c445978bd716fa0b040d48f3e890b29ecab68e1913c23ed42428b708547217446a82a312ea280400690ed135200cc7814a018c82369a4d4c85d054625d446a8c9a92eb0fbca4242a390ba0a8c320929318be2132151c2a311aa217400683ef2b4251f438dc2bb2b45188637b8cc68547235442e82a30c824a4c31042a394020a8c42e89eb12e21c6c42783ed2a391c6e4ba800f0d2225b442e89eb0e9201c4ad08a030eea1c6c4d44a038bfa16dc31681b325e606724d4c8d50066584ca60802d12ea488c717899d0b760434120920714051886426852b27810a8e3ff88d510ba188404f8a870546190493d884d0c0637f2151c85d11aa18843ff809f150e02647978975240e00349c783ef0c2618f4316884f14461dd415189a9102a16ec50990bb0ade53f24d4c9a92ffe2a4e3b58240935315fc2be8f9b13512a1ead0800d14e319046a4462180e21ffc4ba88d510ba2804ad093792732419c00789fd14e243b4016895b06b63f64782819d198216ec911964d0a823f943ba884f07da0bac82e920f09ba472c3104a71a40e4a5483389fd01c20ccc101831d124a24a46c18c7914e22a1c483964c950f1bdc2dd950919825a5c76b916294e3419c4fe885d1a62205417585bb07da213cb26877519f128064ba88d5240e2174500835b1e0a06742d285bb14464a549bc87b72982593400789ab109a0384309858c94470d6c42e83ef199a0b3c428843b02d24192500c97511aa481c42e806f1401284eae495c72b8a405c5098b2b165e285e5988b23269e2c9a509ca1714262e4a50bce691a5e26f46c18ed694272fbc5eb8b4b0a823a9491887c894075a5ca6b4a01a7b64a549bc87b7001e26acaef884f04060ccc789497591aa481c42e97f1291e3b4411b93db001a593494a80332c2627f44ba87698dca1da24bad379120f11e4a9548d590ba190c97248b78f5a4bd23f4c7ab155d1e16247842a83fb00040d181fd0c860fd49498fc5036615660a383f50c8601cc09182e50bbe15649df890683fb068c00081fd0dca216417d97f10ed31e7ca3741fd83fa068c000885d07da4a4ca428a2d0d8f190464d41fd834600043b481fd0c26190436386ed0dbe1bac3f482e902920034684888d07e643c4a42880f0ce60c3c05d96952f4e21ac411878516fd21ae5c28b3717365de45ef47e9834607f400086c70dd61bb436f86410ed201bc91190ed18e64ddca84964d27b6003c01985411e0626ac39d8e11246225f2363c1a303fa190431e86130ed2000436382e90292003444687b507e643c41c782bb053a0a9433986d908de123c23287f70fd208d23fbc357150d1fa60a482e901ee028405196950fd2208c5c28bc1166e2f7c58c82c1149a35dc83547e9977644046f4446586aa1192363c0010d8e1a3c2f047d1841a42ea3ddc3f329091b1e3b481a303fa1b1c320800100de488c639946f2a12593400785e10eea32649be46c7834607f4320863d0c261da403794c1244631cc9bb9399150a00cc01692950b8e4e520fec7690d8e1eec00086eb0dbe1da436381a30f7a1f449be807103f91f463b486c70002068c3de807124464dd463995092c9a003c3ba87a9193226aa363c00103461ef40a48c6d001a179426f84d90d8d1ef61f994088f771da400085e10d26) (ReplayFast.packedGroup 6 0x10c113804702e62164151854b12960b8c1198857090a306434887ff05d61794bf6871d130d121611382a302e6011c021854b05c608cc42b894b2b461a4402a87b12a1e1ffa119c9e30466063cbf681e927961a443b286b48467278c1fb8d9d04660a84408824703d25fb4a3695f685c7252c0b9885b10b21c5411380470546406417196cf090a0d841d0869110361ffc59a87b10f5e287417585df2fda15bc57742eb828a0baa50ed3db143a509259ac8590546215c1e4937a929705cc42d88590e2a010c15184a705c612143488f2f12b648f44a544858e2a0b8c80c95650eee32441ca84848a9705cc42d88590e2a010c11382a3194a2cd461e88570eea20945ae8b651c5e2d62121c04706aa090c42b80470a96015429585e51fde4f022a5c9e72706152a61ecca5008e0f2454b8c3d031e177c2f387871947283444993b907423724aba4c3d879208cc1918667904a2d74580866716752a5e02383550466090e0398e768467278c1fb8d9d2721089e0b9885910b60a8c31e86410c8621244228227048618942df8b5317ea300c5ef8bc127323dfc1af837f2602206c5f58b9b0a8211e47168bfd152e48fc302946d24da305c1199334982f096416482b0848718942df922504864c0495086f71605090e31285bf2b46090c34887ff155615ec05e82ea848716fc3098a97104a2d745b28b6916b211e41214a05817a15f2312c5bf266203241ab86250b7e0d5c60b82411035090e75985e7247d089e1518995054605cc42d88590c2618f442295a3044e1a44555919d04862db46018bdf16322f045cd81a91cba15049868662848705cc42d974702e6216c42c863d0e2a0a8c30988452b46089c3488aab233a090a113c227132b43fc5ab4227844e2db458c8a051781089e38a8ca5244a328c2dd8825146e2a045628b5d16ca2c045b1832f0352089c59d83a11dd626543c385e70af63a1c0518e8a932b281c506888f132a38dc4c58893015e029471a81d90d36327c61e422781c216ec6b38227163d329638a93bd0e922f5458783e1176d328e9128243904a2d745b28b5904862c0259ac71519460b8a46acb8116fe1cf446a4b038b7646742308603092a157c263493596da0f2c11e478f8b76359a38acb1517b62ef45b483e18d723e42100d01707be08045be8b8116062dfc5ba8b2101c20cccb49820324950f7e80b878f17e908060d9956504020b8e5888b2f17722d9435c933e84031ddc8698825163d06ce58a8bdb16d20f846bc8f9082e705cc1718c89057a0f7c10082a3171243c438a81b310a2213c02a81ab0106488c309863d0eea003494a964d035253040078541126a26943314715840243c45c482e319120af41ef82a307921c54426826d0eea1ebc6439379001a4a54b26962b22c6551c4fe47158c2618f4320862d2a0a4de4006929529825934911800f048706a423c854120d607d678b866282e70b8c64482bd07be080415181f50e2a05cc428884d008e0f243d88815102e0fdc2db8323031e17942ef97ed047a1c7439587270bce18142b78c2b15ca0efc12182b3051207344ca8a23ad0a57e43a48786932b281c506891b1126375c9dc42438486250c79b96852bf259c4ba387491cc9090e4ca93b882e707d41718c89057a080415186410c8618b40b9884f0eea1ec4a12939926ee4de494a94c12c9a488c7c88935128105ce31682a305c6322432181c30e2a0efc15e80430402212c1fb8243054e1a443ff8aab0e621cdc51192350bb602640b9424387920a8c316871503ea0b8c15e8243047b2db45c28bdf16322d4c11e8bc084870a8c572820110960a8c32183f703ea41444f18d9d054e0a8438a862d07be2cd462f82430e724ef4ad487330ffa01bc2ed80a1014631443a48b1517b6408c5de424380861c540fa82e30546329440b8243039a3f0414282410afe028c628869d1372248444993b91a0a0be2652c0430e2a0a8c0fa82e30646204c12381cd1f82017c233857f01463144412869d20c6130a62fc5d7155615c43fe80a100dd2cd640c8a9706461ccc39c86ab0aee15f42f380a315be2db45c28bdf1632408c5e04adf95ca1e1c447ca07141a246c449808727711c560fa82e307be080480483551cfe20640ce8fe7008e1904321888f109e1dd43d8939926f20034a60964d24463304717800e85c70f7c10082a315be0da45c490f105c61c540d98851109e01540d580830c7a1dd49cc800d24464f6c8b186a7004624ec00782c1222a5824310964d08f215046f5471585c6080456f83df05461c5442687af02711c56320813885c7080456f90f117120f7c15182e512b2525c171884f00aa06ac0418775273200349ed8cc121a6003a171d0f117120b8c426862d0e290b8e3ba87af05c51c561e4863d0c82541494a94c126f2003491193db203206a4070800f0582080c38a840a95bf2b7c2db862d1c892b7e1ef82010546317c1518adf194a011c1ef96cf1efe07d4100884b166a1884b4f4ca5902a205c2df8360966b2cd42df88150e125ffc7748576966b5b3c7bf8361102e1c24bff8ee90afe028c59a8ae5904a2d5a56fc2a307be07d41008c5f15ca2b7c98e908f008107d6864863d109a16940fa935a98bf214442780550c861ec49cc937726f200349ed965b28492b9610083df0546278c56f85bb102a011c321884b07ee))))) (q (q (q (ReplayFast.packedGroup 6 0x80c72c89bd138a362c496889305ee0c7455d80a3080106ae0d582c110462f645dd8b951cca11e4bef89e08357285c595407d803e05cc42c82a305ca189402184a72caa332c07b8de080cf007c151806706fa06ac482950480cf01f42dd801f02e6216442d837121e259540d9888f07422414b04800d19821214019810d0e061ca403341b382e6007c42d885900fa0dc4b2a90f10b760b94312878f0ffe40640e7960926f20034660922329824a549ed800f004624bc070820303650dc62dd8369202e0dc431293012f4e54dc46d8823154a2ba459891151699236e3948be7169e57345994371a25e1dac2dd837129ae090440d8323202e535c22293930d3626dc6338d7f1412208c5898bbb1f622d345248d110ccf028c2f3857a86e3405c3c795832a6e40641b88be511b62cb21b8c5bb06e2080c8698c8b0eee296c5528b13177603840d9c31d124a249c6c194e10bce480a03ec01f02e6216442d82a300fa23540d588490fca541203ec01f02e6216442d82a300fa16fc0d990f12caa059c333835f266a1214482c6410fcb137cb71466782e6007c03e86250546216c42c81b3111e0e8433385bf01f61c2440d83230fca2f8c0418b2f0e920f2452a47e587425954878885910b60a8c9c489050e921f947c68b228fcb11e423287e516552416b0495bd165a015410183c914211f962a084790e9211947178a79157a4f6c3bf8781184e24142f392968ccf0a8c0b9885b0b7e007cb2a816721e2189442c8bf1177a55545f38b4f064a1194599835f266a121432084df0bca05240074485801a00b20b3c1c102ce51a2232ce5903be51d20d9d5370c4a26a4ac18325191e0e843b590170b7e06cc1af881b048215dc2be85e70146090e8d58d108367405c9c497a71f1a2c8c9a78b3080fb007c0b9885910b60a8c02181b3042a090c87882130cce1f9403e8b4b16222f5c5dc80831a0a121203eca9b21e234142328b0517162cfc0d480e1190a0f2402a807c88cb3414878854108ca2ae453a8aff16122c3c23c87491fca1dfc3c08905252e179c6139655252924163a485410342069c458889b007212944b0895f12c6360c61a89e124ca1a9e73192ac88cb150487881a908ca1a9c5db8b4307ea1d2494b94c10bce309a232c1a901c224143a496091692119402a490581c206a42a0888f07424a5c6d08c850bce17c42f783d307aa309caed9609004624ec7f2854b0efe360c60e92651881223e87896551326458c0a48a708fcb43c458a8bdb177a2d3c0d4832f01c232141e480552caa578a333c2e5190e0d543ff946d2972203455785768487090ca9b454b8a82268c4ef914b0cc61994732861923e9090e0b98859202e216c1218d051352560c64782eba962208c5898bbb035211e49a78e2f01c2089c3ba92db1909090e0b9885b10b206cc00f9583122a52c442c90172a6a4d3c5898c8728da216442d8479269e089c3098372844f1f9478b906a8367007c0b9885910b640640d9822704860bac5888bd717722d2c041848583520384232c3c919090bae0b9836910b60bac54c8add17aa2d1c88a8b2a85d70bac2328afd164e2cb45918b1d035203843a48c851c5e0f247f1446586d20b04232822515122b3459f91151721119655c8a7515fe44545874225840600dc11288fd120a30d44b38319207e0f2435342eba1e219043218c6a848754dc100c8230401089e021801f05ca1ffc11390f12caa073c1219378839f19040e780708487530456a964c844f05cc42c81b32032216c80b822716222cbc5eb8bb9172606a4160803701c239946728104844f405c0d982010eee30c2100cb1317762e544838b3083672fc458a8bbd14262e5a00fc17310b20a8c1138047036616fc312881b06be5b3c7bf801f193a4d3408488c708c24a8200fc1b3044e011c2df881b06be05cc42d82a310b21894b678f7f25420bac00f8b7d17022de45ba8b2116e211e42a088d50d221ffc7888445093e51644af401f8366089c02385bf10360d7c0b988590546189442d96cf1efe4a841759225074208045ae8b6516d22d6458f84790582080c50883c910ae1dd400f42018366089c02385bf10360d7c0b982a310b21894af641b3844e011c0b9885910b60a8c10085a5193a52549a6881b01ae48648b9846f113e0c8c2ef85e7046606cc5b68bf518062e145ef8b19079606a418d8929124e31e44a086c52916385c20581f7166e2d4c159846484671a44a0b41b395ca48942d2881b0646327406b81b30f1e288c503888f1c6e028c2be84452b2506ce40d832306c25adc3ff872710ae0f240d98825146e2a045b28b63163e0c6c49394e08403089c023817310b2216c151820116da2fd46018b8517be2c645e083cb03520cbc72e80e1047a24ac4938e231afe25045f5810523aa00d459b8a97048508061518ae504660bac0b9885b04024892175c5bb044e011c0b9885910b60a8c8ce84611606505c301857d00ea278c34895d71bfa215a100c17310b621641138047046616ec40d8323194a08043c782eb00be199c1e48857090a015424a855f021a131c01a844507962d745808b6301c206a434d906302091216175805f183241a49e0971729ad0baebf6946d1e3d08062dd8227008e05cc42c885b05460104100944f275a1774301855f05c7278c02a423385462b940b9885b2e8e) (ReplayFast.packedGroup 6 0x123c1bf842b0f6a0c0a033c01f05460804033824390b21b943cf83791369019e10080f50546090c2bb857d202e179c250862506be02f44fd89eb00ce264a250c2430aee180c2be8fff0402007c15184a107f618748bd938e8c3b030c67f44a18486080411080f5003e0a8c30986410c8612843768355102a535c422800d091e0f7e10686d88487080411080f5003e0a8c2df88111026405c26a83790eea090a1bcc84d109e190c1fb82ab06f1090e82c861c8403007c10088592fe21b943cf8b8906fd080611080f506460a8c10083df0aee15f480b85e70146090c312835f017a1c546018b8517be2e6c59b8beb16a656242a0897d1db2277a38ac71506f9090e110820107be15dc2be80a30bce0a8c80b80f50646007c39f835529ae40c41e4824317822c645a989c71c9a4b2a121c24306f91de61138b468ed3069c204473f86c22bcc06181c487bf007c3de80f51022204c5008b890d421784181d39910464df2100c22101ea0c8c15183df0aee15f480b85e701460804312835f017a0c0c3b4873f13d51da6427896d278e264a39fc6412a0a1c5611389928607175c2f390170c86190430980f50646007c4078849108a37d4a3787fd0ef20e241c78303191e20dc6018b9b17d62d4cac48ec51db2268a181ca071416246c44a82f721b62d1a100c5770bae51b42be801f04420a8c10086ed06aa2054a6b88490e4508061b0830301860edc446820087bf190c320801f04420a8c2df881110260dfc3da884b192e003421587fd040237d40918355238d0dfe7cf946e833b0b947b283b704ee0e2a07ac01f01ea067434786df24821ffc2b794fd013e17820cec0f5003e16440ce82a323961c542df856f23020f7c2ee86410b22010c1bf861309aa10044ca9225104a27245b143df81ea472c00f85910e2a15bc8c085bf00860674151963f184a0dfc1ef47159526206a1efd1cb054615bc9a383de8c3b2e145ef8bc117362db458c85411cba18743e440f581ea568a35cc6b929150fee3d983fa8b23216484c44a18942135660187151701128682c840190d62faa112c1a720e903d600f82a301ea1a3c36f92410ffe2bcc57788170b7e0ba485d980b10b2211402194e500e2190c10689e681eb007c07a86410c86089417d8768844b089407a82a3003e010c320864306fe06742008aa707bd100682886430c820a8c20082e902920034050888d07e60304922440185460f7e03782018c8619043099509252a4ddc91193db040259321bfc6ed22de205c42c884513ce08341bcd40b0db103d600f80f505d71e7c64940f5844a010c1758379003e067415180f515e62a9c172937d12b62a8c626800f133a27f44c789fb12da0b0419680a30a8200dc070873b0f9e339408140f5803e0a8cc05837f00b620341b880cd01ea0ee62f3857e844b067400f82a30b7e08948b78fff0c860114936933481eb016c3de80f507ea211c0fcc07128dd03d680b87bd10ae1dd43d9859101ea4ddc0fc800e86ff007c3de82a314022e2442686a12a124ddc9ed91630eea26ac919800e86f3007c3de82a30dda205c42c94b900620dc617481491bfe03dc636857101410d161fa80f5828e03d2175c225033a007c8ec916f05d62bcc55381c485d715f405185770bce0a8c80b94d720620f24b4a82eb170a2f7c59b8bfd17d62c645a9948b2a723a92175c37d2032090ea9882278742090a112c19d003e0a8c2df862523b245bc2bb9017008a179c1128e8110ae1dd42c8958306fa07e61dc8e3703f2277c69d8d112a6108960b3933484030d1400741f9b02e1f243e58f412b7a3a948d88b2a839f2e1459b8beb16da477c5a941ab83522c020b9c495021901f605e80d280cf20946888b631cde2c7a00fc17310b2216c151801f00ce2e145ef81b300fa18f42d2949508de06ac3c6889e8357300c5fa8bfd0eee2e6c2ce85411dce3b044f087c91212405c1bf8b3680fb05cc00f80670366216442d82a300fa16ec0d585bb1782300c5fa8bfd0eee2e1457a8a67202e44bc5f583df0f1e4c045a98d0529ae2c6422295911ef626bc4db847d08fe329c61a8d7f0d8638ac96580a518ed06ce8789655120a4e6203ec17310b6019c5ef885918062e6c2a08bf5178211e41518b8515622bd453396b115922ff44e189c51d82405c39f87410eee35fc44a892d13c201f492d890916a6128459b83251c5619948a5933b2596056c1bc4067803e019c31e85a5193a59540d981cf113e21bc35841cf803e019c31e85a50b3a21bc82a41b3a1e224149db40db8742344419291aa80cf007c0b9885910b6019c06d85bb03571bdc2308b030c8201c40a485e5275a033a06dc01f00ce05cc42c885b054606ac878895909aa036c0fc9655120a084c17482e524465934242888f08f2003c1d0854103661be499d94b9252a204407094d7088a46920d9d65521e2216c482922310b22564174800f0a8207e423c82a309aa0b944478325090a03e434893db058208944c785bf02ce4cd4093880f014642ec17b844522a506aea9b817310b2216c033807d13520a8c46a801f064a06ac99d958303664f8c39e87510e9e2eec5ca8b131f6211e40708227190a185430c83d3107e390c6cf8c5a8367323c19282ea835705cc42c885b00ce01f44d482a311aa0c941d080452b0608042df81ab0e7a2eec5ca8b3108f2)) (q (ReplayFast.packedGroup 6 0x18f40f7879f12b6008431e82fd03de1e7c80189c92d02180ca368e3110c2026c00f8a03297e36742ad89e705420f643fa938f012e0a1414388c71dbe5d743b34a038c7a0fea4f3c60313ce1b34271944293cf181431e9659271d27260f782fd00421e7c801863d0bba472c3f342fd83de00843cf8e3110c2400c1e4801f0c7a1ef462994bf091a167c2ca80d70b4e4864a1e85df2fda180c17e819d0dd2548c83f89ed186a21145c286a916a526a60a2938e83df568c010809b0c7a07bc3d982018d420f620f7c63d0243007c7b8409b8c7a5bd468f95c3013600ca010c1ef004217f43168d1f184e3f140c7848f1b3a3c0a010c1ef0f521a4c100812100421814774896101e626a2010c1ef004204847e287a90d26309c3f389a9891e2454369412183de315c3d48693155604845598915013215fa100c1ef0f521a4c01082011f8a5bcc4c3870b091e3c0c36982ab0dd2083a4c3cfc50fce25863d4884d1f8a1a4c00f946d1cae242443a876f87e24dd2100c1ef0f521a4c320864301ea1dbc100878d8f521a4c2478f031b3a0a9451687e30e611dbe320864303de1a4c3d480f5003e123c8e0842a82c71a3c0b18f510d661dbc61547678ece1e348408d1692b701d4ad2422b85aa10cc115828892972f0449ace5d17092456356824092131ed4a0488db909a21be1f78874907b27dc44a967120b25d045338ab117be2f045c2865f0cba4b7c0d3853b21551fae43089748f1b362c82c95d317d51d9e22396f6846320945ab8b63163e4a6459d41ef8042568a0d8c73b1c75027e427823110e9008604f802081eb190432193748043007c07a81b10f3e1b7437481ef0f7a008442683c907ea0fb442f876728da180c132878d0fd61764271984d0a1621ac41e952290d7030c0ce483d900627b461a89ef1b0620f4422c8452a6120f65338af515622f7c5e08b9b17d62e145a98b37251e562434f8a391c5607fc2298c428fd71b343f586dd0bca14cc0a48375070254249cc97d526fa527c3a18ea08f1b06c43cf81ef01ea00841fa87bd0dd24dd43c68527260d1e360d881ef01ea35ac01047678fc6090436e86e918da5e6455989d726fa256c4b689eb132627ec3a1929883df190432181ef0e47326c387c3f30e4601ba0f7c6430c8218b407a81b10dd21b743cf801f03de3e2c00693752a124f6c9cc89ab155e1d0c95c9799132507be00f8fa100de21843f182e902924d1c120888d09c65e6421e41b183621ef441e801f0ece06c607a801f0c82190c31681b10d1e1b8c3ff82e905ca07bc7c592232c9a4dd483e800f135615043ba979b273107be0d8868f03de1ffa0d8c0f50362183e8a88240836303d400f870f042a18b432186410c26183c7c59509001a488cb26800f135624ec49780230a8228a4766873b1006179c4f789f513da27dcbcc8d831e6e30d444a91631a1a1f3c3e491890cc60cac0f083e50ef606c47a7460f803e18b41f99485060601bc0a48a030c1e15da181d46d0c06175c12b91ad10e903d607a880f2de603d4222801f0c82190c86e848f08561a3c18193472dd503d607a87bd0f1a1e7c42b83f528de19b4a3782fd28d921164118c6285fb01c40a485e50a3e149c36c820f05ae1fd414382fc8f1b03d43c687bd107b17f468f882d98da051c409c0712c0d203e347883c8f1b03d400f87679ee21ecc35087bd2c0e1c560a3938e86ff007c7b887b30d421ef443a8b892c0d03d600f86410c8618b409080f50f3e0dfca37884905461c5239fc55b0fe91c562bf86b98aee29ec2e8461d97f62fa43a18c0689432facae7972c873b562417c4389874232e2151d46d0c06175c12b82cd0ab61d9c1c441218d1e080207ac0f50242405c00f862d2f32190c320857f0aee174405e806f1f165934a37922322c6003c2a08775065648ea090c3ed0c8237d43fe82e9024103d600f86410c8618b443a837f0f6a326a033cbfb17b23b345ca401f803e019c07a863d1ecd03d603385bb003e1bac40a885b29be523c15180f5073a1a4c3d48c570da61b54244803101323cbc04e857d0af612bc2f38aab1f8a0f246ce8189024e08f457292251946288a1cec0f52b450de65ef8bc1166e2db435c8b18845f24d45c240f580ce16ec00f86eb102a216ca478a8b01ea0de43de839d00ea1ecc2449471058e083c3fe846900e24c04117814901ee13342ba80a0873b1a84016803302190de607a801f00ce16ec37588150c82190c424884528de01bc17481491bea53f42bb4067803e019c31e8c9d292a12341bc839d18ae0274833439da2e6138c9c7805d27750de600f863d292a12342d280f50d424152033c01f0546019c34987a901ea0e74320864306f24dd424796ab213a1aac398439d8f521a4c7e283fb091e3c0c36982ab2bc90de6033801f18ae1ea434986410c862aac9ba857f0487026403740f5803e027e62b87a90d260ba45594067803e0a8c033868f0dbe1ffc07a820107f64e3c2478785013e1b5c039839d041d080632086430f0903d600f868f0ffe1b7c4164067803e0a8c100824300ce5bcc07a8067152608048e5801f05461904321830308ce53f491f805d10225ba43da83788403007c1008cb100ce5bcc0338a930402007c8e58641091e0c0c9a38815108a00c436c43038c06119a100c01f00ce472c07a8811102615bc5008b89268e) (q (ReplayFast.packedGroup 6 0x84401081170e264d6c2d3905917ea299c57a8ab117be2e6c5fe8b5316da2c646d7834313de27d44fb8d8b1e6e31e444a8e1f051a300c430944b10a10a362a087771d9a461c8cf8ee7187e1994620828d08ee05ec60e4713822e1a9c10883ed12ed045ead1801f0ba21a9c301946d0bce0844010811500a61c4c08b87df9aaa147c1ec4117981a201c4f68c3513ea31e46fd89ef1a76008400f8053042254dc4118b9517ca2d345bf88451a223d7c16b87390d321f7c0e681168fbf1dd480187f5079214d494786bf093d045e36086c308de07dc08b471384221744a3680210d4e045400f85e717ea2f7c5fe8b8516a60cf440489ef13ea27b46c58d4d18f230d43ef8713039a2fac9af81e9128e2cdc1ff8a1a8e272e145a9833d173600845fa880913ee22544f68c3513ea31e44f78d8b1b062ac457a8a670b06099441c87df039a4d7c34f8e7b073e114c62088a113321c4c36084771f4a48b40c086268fbf00845a98b85003e014c3ef83c9128e4a3c2cb82d703ee035c67b975c8fbf00845fa801f200621443ba87df0d821b0c734846f03ee2cdc08bc59f0b2a5d7408b8244822b007c43a8f712caa21449ce8c952c3e14ac2cf85a702291ae616b81e704991a9ead1802104221a9c3f683ed20621ae23f6c3ed0e17218442846a78ba2180ca368605003e1a9c2b785750e160b9499395e1033a3d9418683f5031a079c0e080452cd51c2e2e8801f0c0651b4108802110721c2c3df80530fda0f24606895b100e35544f68c35107a41bc28fc1490d4237f42f2851f0fea09d413f80d4907b2f045c28b5313d6271c35482e902922c6406b93728fdb084481896168e1700842b1870b07920fcc1fa883c8e17008400f88750422214c3ba8c0d0e16201a353c01f0ba2180ca36860500421a9c02988d50792261c99382e50fda201cadb832326051fb64fa8c79133a54dc4118bbb172a3c3c23c87ed13263eca4cecbf517822e6c5c28479066239647d98b37132707dc16b971d03ce091c1a98042930f008400f80530f7e084441c895b1aaa1aec43c81e904ee0354b62495b981a201c4fa8dfb12b52356010801f00a6084446a82e5264e57841c280c904ae09dc13a8043268a3b6a46acc0d11aa201a4adc70b12b654dc27a837d181a201c4fa8c79306e27b46f38c3510462eec5a68e2b198a370c040495b97ea299c57a8bc117362ff48dd8bea91ab215c3ba870b93ea31e46c297528d4f007c2e8946d04ca180c010856310ea1d9c38583c907e60fd441e82e5264e1a9c5208c111eca028c064880b13ea27dc63c8d7f2d62208c93746a7a02e200c4f789f513da0cc46c18f371bf631e461a8de709ea5ac457b882306362fbc5528bbb172a2fe45f280e7198a1a9a41ec767181a20f4403802913de27d44f689f91b1631e461a8893191e5ac4ac598212a6e0e84a6986a92742082417b8dc902a60684047850b21bd1c2e1088850823f21842ef88530f4a29fc43e857f0aee04ec8bd811f0e1517462e895a2905b235442945d18422174441685de91ab1e94b03483d900e27d44f68c79186a4a3cac545d1804208442ee937f0bbe20f410885dd00ee3d44039887d0422174428a807700421a8435c483d817e167c2d392188ba3174410885dd00ee3d44039887d0f131e9c3b6c3f310ad174603b82110042007c43a8f9310990a8e0d08ae68423007ca9182110042007c029862d0c821744a36863d0c860a8c43082d90f121db47d642a38422008400f80530c5a1744a3682650bce18f430986c705160a8c41e8802918f032418946c78c861b1a151c62d0c821e9c1f982a28ba3568c00f85d12a451e263d3886105a63eb22e8c2110c7a190c32080210ba221841f68fa1109e1db69bc94c12c9a1dd48a345d1af7e0844010801f00a618b431e97990f1215fc2bb80a30ba2031c05e876d0d661aec3fe887913d627ec4c98c1107111e26316863d003e5e64108802100a6190c32086130afe15dc2e880c7023e04743c488c700c2231c2ad8c0d100e27d463c8eb1108a0b5c12682850fe9231e02f8a7310891fb65f78bbb172a4ac4598478997ea299c57a8bc117362ff45c28b53100611e47dd833d13da30a47d98de70f125f0a108c2112b451d9e46a8b848423008431e8641042218b432186b90e1e0032108c2112b451cf61a992388e1710dcbba843a842318b431e8021042243749a386b99356003c62689fd133a25c4ac789ea85fb2fec6008c070e7a0bf2108c57f0c7a007c31685770ba202f401086b904223e2a35cc57f0c7a007c31686b88423190c320863d26f20844a6046879d1e200a17ecb99177e2fec5ee8c01269e2fca108ccc92c9907be4f68777185106de411936a813744bc0374021804218f404d8fc5036e07bc17e82110fda15bc90b42fd8042026c6d481ef10c21a4c385885f0c7a3f140db83c90f52007cb7982fd0c0a51b430188a30ab61cc4ad4827507b252fc3fa8f2f03121ba41b193fd2b5658ec118c80313f2224caa185a104624ee44128831278a348a2d0cbdf16da2e148c58b5285fb1f9c7e241ef8042026c0db863d03de08442fe896084233f143498c270bbe1f9c0c789150d0107be04d80210c7a3f140db96f3130e17f4b7a8d1f0b42064c10841b78f521a4c31e87bd0d0e314ca5f409b8042026cad1868f0ffe18f40db409b8042) (ReplayFast.packedGroup 6 0x8c63cc8c2709be1814a3694431146148409d42118116047c3cc900300421a9cb1541b3811600543cc811f10ae022c00a87990042007c029812105a206cc03a811f07920fc40c4818f0326084460680452d8a0d8c11880bd02490b46348875d188a42e435a87310fea3f0c1688a20836706cc04580150242008429e880313de27d469d8dfb0e7e309c2f384932fe25b7443085352ce25a144128b3b16ba2d5c23c8f5f0f0e1a6424f473f802a0484010801f00a65a340458799023e1a9c42b470dade621f2353c2a12de61f9c302860311461cfa29ec1b3002a04840109636836700845fa8b9b178211e440189f518f214f40d945d18eba59a435a453d802a00845fa801f00a61b1429e80750116047c0108bf50f3208441018b368a7b0054045811f0f3213d60c7885684231794bf6916b0ec20b5c3fa41b3803e022c08f801500422fd440189f7112a27b461a89f518f237ec4f78d8b02422db45ef80530f3206cc5f586910eba311485c86b50e624e64a528a2083672e6c23c8ab115ea1efc388883919f21b140fb829703664e642858c270f26179c4ec97f100ca218496f8b8483672e6c5588af514ce2d4c28a8b851c2a0734ac482d1048e00d4730915d28410486010801f00a6022c08f879904da241402f87610ab61fd416b96c310ad02a60d9808a802b047c01082110152005427a853d00ea04822b0d003109a0fc443a453d8116047c010935b003e58ac9d28c271a961ebc02a807110ea1814301856f0ae23d54774841b11562a9a27ac0a9003e022c08f80150042011c10885610a7a595c0ba85d109ea60fa2a8c0e1066e48547ad44f589ea1a442a8844514821ada2a8d5f9100627d46fd86a689eb200c4fa8dfb09ea57e4412880313ea31e46fd8f3713de360c1768b6115022d742a893bd16c611e430a8e65237e1a7436288b104d223b49f945d180420054b1b853c8b9f1a44577453d803e022c05480210ac208445fa939914ce2bd45588bdf17362f0460181750a8211e440189f513ee37ec63c870d112a5e5c25287750efe1e0422288b1047e5e6444d85e728da3ba4332826517d614f472c88a1034a00e2054c211023e022c01085cf01521ebcb158121892233ba054c5cf0042005408f935b0b4e010c09080470422022c801884d07e2107c20d962b1006309c26f89f50c0a15bca218dfb015211bc109824b254253722e7c0150b9e1dd42e8880313ea1c34c1f880313ea31e4412877520951c3663c97508ba3008400a940e8b9f00542b081210042047c108808b281e5a342e7983f104a200c4fa8dfb09ea3cdc4f78d3b07fa2d8451b8b5d16d22cec23c8541093e1114afd85e728da3ba41329647208e4ef45b183a9042a39948df84531e9d173ea0788032d1a27d46fd84f513da379c63c8a6717be2e6c5e08c032f2e11e422295fb0bce3ba47668beb0c2a11243628c7d1e4915860458021184e180c24985612db9048608f808b0042007c43a81210f5e173c2e888510326124469345d1802a59c401080150242503c3ba85d1104a200c4fa8c792095174601080150242503c40189f518f21dd467c8bc08b9f084400a808b2d3a048600f8875023e213200ac08b0422008400a81210eea1ebcb2a93b7072e593440182cb93ea31e467c94c0802b022c01081210f5e0052090c11f02410846108808b0f62007c718886f2005084604590f12ce2047c04587b10b9e0fbc0108211100627d46fd8c7921e21744afc808b0f620fbc878870d28da0b2c12c82b1104a07dc6d88b5c8e1b022c8788073023e21f422286a7ae8e150424f84792e9517460398bc12f2e11e4222887d28da0b2c12c932b0561173e00f811f01161ec4ad6437b89de127a108c02106f6022a08fc01f0422047c045455196c22d745b484790a823b3424f85e7088a5e6207fc80313ee22544fa8c791bf62ac45ef8b9b1782300c67c84791f7646242a0877f094a198c0bb80ff15410dee878940e84230dec04586130c7a00842e782110aa260fa1bdc63d0c26022c01085cf042215441bd45cf80422fd404596370aa3190c320863d0c2643c4b269379266653021bdd3332e9508465cd9333178104ee39982750fe9047e7c58115a1e258ea045c211004204542fe85dd26fe570c00f9523022a022c43182110bfa177468f8021003e154402985150ba20dec3d2971714fe2b8443e85570fc204ec1f8806108720eec08f437b90c617f42ee85cf10a60dec7a845d18a2a218c1f68149028e20b22a8c11501160084966870c8117007ca918211022a00842a885d13006022ca588021042204542a885d130061a9c5f78bbb1626200c4f687139bce3c9a353c021042204542a885d13006208c045cb852d62022c58c45518bfa177435385570aa2138a353c85f1a3e17f4ab886890b7260a22e8c115181a174401086a717de296c5748bbb172a2fe45a68b7f1c1e0e844f789f513da32e46c58c79186a379c0518e2b23da16e45898cf901c251943bf921312ad1a9e41185d1842204540108bf517362f04ae0885f100627d463c84479d0633e208ac01f022a548a146c01f088d045e1fb971e822b568c08b86a70ba251b4108811507da5e94af0965521c50456353811705ca1744301932728da0844010801f022a014c3ef846729ce16742b88f65061a079c1b341178d4e1744a3682650bce)))) (q (q (ReplayFast.packedGroup 6 0x530440189ed1bce1c1c301823101a51c1e02890f1100627b46f38705802a15dc118c5bd046110be0af8bdd16d62e0c5df9023162d057e40189f71afe27b46f38c0d09860464217972882332d1c57f8b4301362cf2028c01500a217f431685b51a3e47742ee876b0e0a3d4412080750a9a149c3418685099e218c0af81bd023247b2382c0510d935ea400a46c7807e083a353c0a320451a1e173830c89eb31445bd405180a2568a235c527271d11a608f801486ff306427a437386b2335208fca3523910146028801f023e0dfcba4841506e6548a20ac01508c251b430181ed1eca15c4069437380a20dfc08f801508c21054ba485dd0bbe15fc1b9805f30990dce0a3908909b20dcc0378971001e11a43bb86fb25d24f6a1bfc01f2a46047c028801506fe117480b846b28da15d40ce8f650292073473d896c88d7005422e801f08d617721bfc11f06fe51b43018687029221aa343c11f05ca0dfca3683b7096e093c40944b787e657d21bfc05106fe047a235d01d1ee10dfec0e89eb10460dca08fc051023e0054230846b0afa0dfc0388149017a17949d68527098e132437d804086ff0144350846b023e0054230837f0c06034a235c05106e201c42354371802a168c2de837088d701443509616882b0054370880e823f007c08f952286ff177c63681412221093e1fa81472485047e80b811f088a1a1c5fe8c0317d656e45a9411f88d6093c08f901728da09942f38015092e158c20a837f225e535a1bfc3690b46200c1bf89ef13ea27b49408d3b18f230d46f3832b2a6e3444c1b882315d22fe47f4907303063fd220ad01717fa300c5338af515622f7c5f58b5316322fd43bb832b1b5e210491d92ab13ea27b44fb82090a7214fc63c8de71afe5f7421f8459129a255420a823f09020294530424f823e405ca3682650bce014400f8f710eea093c1bfc80313de27d44f689f71a763cdc61a8d7f106e54c468883a906562a6c411961d15d22fe45f287cb21ca4ae4456424f80a2007c08f8f710f661dd43de90170c062ff49cc880307ea051c4f7837f0bca24dc8d684d3049e1c62235c11f00a21a9c25b801f002a01442de86c71ee214bc292846a8d8f007c02887b71ee112de028811f0d4e005408f85e70c0a180c2de80770abe405c3b5880313de27d469d8c79096e54c4688882317f22f945bf94ff039a338225bd01726d62fd425b97dc8d4f00542de8603003e3dc43d9855f0e2a1a9a35acf7316a51a9e3de8c97090a132208fc0510bbe05042ee8c6d002a007c88897171ee1026e0d4832f1491014600f95232b46014432186410e450146ad1809b023e190c00a8461303a190417282b70d4e3f1c037937927b6003c02889aa8d4f026c31e8015228616f4230857f014608622dcd22329824a549bb855b866e3642289c8070a26524cadb89f71afe4c9208fc11f2b4514f61a194fa823f026c00a84610afe450c2de917b0bc614f4051806f05d2047c446453d8c86190400a800d0596138a289c9f71afe49ba220c6e10d1e500c3e8947e8137007c04d8bfb003e548204dc6430c82026c64d42a985ca37d204dc09b0552212c38d43038a26110204dc09b0c82190c181800d0a431c3cad143038c861904b03809b2b46007c1f98303109d13bea12882b1355124e27784e90cb911ae26384c9007e1c1a211d27d0d91105620a8ab117d653645a9409b8136568a168c7070082132a165c05d08ba444204dc09b0d8d08c6743929481370fcc04d82e504624c9c1c28257147508c600a845d150d086640189f71afe524c9ac411f90060e3c4f78d8b26aa54ca04dc11f013506de1f98875109d047e1f98641002a007c42781b709c6047a0dbc875202e017c22e8fc100de0ba40a482bb111a0a9414e838f0846086411881b7169908c683e94fa84331bbc12241218eee30fc3e5826927e5047e9a3806e81170fbc3d88852802b007c00a963b002a022c00f90f1120a0086b2a97d4802b047c045801500421e6496c40a98d1a09b2010c11f002a347c05480212e1617f4090808b023e177426e8c271a3e086404585fd184e5a3210cc6911d3e48d40d9c13f00dd0486045811f0bba137413698430eca57aa010c11f002a347cb858015023e17f42ee81211a3e575c8f685b901524b1c010808b184e13742ae81b3281e200c4f68de7104a2d645ae8f27160106ce3488b6d17822c649cc88031d3e27b491a8c3508d624d2090c11f002a022c05486910bfa309c68f802104da43c40a3825b0eca4edc9bc964d22c60cac3988d2b100a1dd416540a9802a047c68f970b023e022c00a85fd0042086461380a930061c3440190f113da4de4b2694c10e264a52054c11f002a17f4386801f00421c1400a82190116047c2fe8c2706d209b487880a92bb6223cb04825b21da4de4b2684852982330449d892f0046003c401832b222a39e44f789f513da4f6c0e68d8318f230d4123952719f209fc14084490eea1dfc6b783c927dd005608f808b0042007c00a879900a604840d982d104621a443ae8c4514da246435a87312fda3a7c7e142d180ea57ec302946d0c06228c2ad87f504fe09f476f806c846306cc00a812101161e6408f870d0c0a51b4451873f042301dc26f80710e6641740618fc32e2906ce00a81210042007c029808b0f320b440d9900304621244108819319c5) (ReplayFast.packedGroup 6 0x1b9c02941b980fa18f400a814505ce60740618cf30bae057e82880a0828b1904321807d001a1484320807d0c860034ad18029002a05249a382e907e60e1c271855509f65bb421e407d8c86190400a801f028a190c320960700fa057c0b9d5a307e60aa20afc07d24ea190c00a8cf3037e00a42bf815f10c20b4c1f7843b060e10e20afc07d0afe0054679863d003e028c10c952280fb190c3208015003e01f40a2c44508c201bcb3a4119ace64e62069c12921c200fc1b1407d8c861904b03807d2b45027ea7c8363025101f63878641002a4444165857f02c239c2028c5132a4500a6014862d002a347c2da8051012e47b2028c029002a477400f82310d9200a60288015003e01f4230845d0052027c08c82d105ce030c0af804701a606e41088075028a108c2ef8d070142179c2b780f102e61c1c0204211801a320c3d7821128d906e6028809f0371034e1178772813f00a400a807d08ba014431e86410c86027c17380c3001a1ec4069930520a202842ed813f00c241e4117c287050a3b7a069d46d0baa130c83c402981a60b440288015003e00a49ff85a30b3203c40a5800c805308bc00f807d01a60464222801508c20144168815f2c76011c22e82810eea1ebc0068175028a108c2ef82650bce15bc0b98415007e1c340148550850308bc06982d1068601440af8015003e16f405e8857109a21d41f8841b0842003409484df22e508be00f80d3029601420afd0f10e41046600a845d08c201444b08fc50d261ea461395bf1b3a1a048f786da81a701f4222801508c2014432082d10c860034878801f0c7a0a0425e963b1006057c4f68c350f62034c1f796491b6e046439c946d0baa588a08cc44508c2200c4f68c3501a627bc6c191e7088a36dc44581cd0232077c11782cf056207dc38642b188ba305c15882472df612fa117cb370e922cca0afcb6916da104c5b140d389aa057c0698749045d12f63208643001a1ec400a869318ae2aac04c84bd0af50a0600f801500fa1184028864105a2190c00687b121e2117422291e1260a01842eb85d515560964b1187fd0e72013c140828526e658ec06b85cf07de0ac40fb929b1b6e47422e7c875181e213c40283c9186d12f625584bd0da512fe25f857a8abf091c12482d506c9108eba697ec882b41fc4f78d832c961a7cb0088252b110b4600f801500fa1184118c4452c4d057e40189ef13da360c61a869b01a7108c5a4409f803e014403e8445002a11840af86430c8243c4b048f8b2732104c007407d80a2005400f807d013e179ca36860312c208c467980d305ce030c2be85a3082a011c2e784c30e0e0b443d7821085a3157c24a82d08e0f030c17381e711563b7c1c7870710062f745b58c07162e2e0cac096468e0f27bc4f68d3b186a591caa185b992962db2261c04f28c51056878890527cd034e118805100fa027c069853d00de1c52069c60300a2007c87889052caa034c20a95092faa4e642b8800f29fe07347b2423180fa027c118805112c251b400a85b90e42011c2e784c327fe168c702859889871c8c00f805100fa027c4b080150b721c1c118872128da09942f387750f5e130c006802b02ea1c6a391c07d002a16e4383823106870144390801f10ae0f24b1d880313da30d41a1882516762d744e38b0086872f0458c8b5306863192390c9052caa0032383c5bd140916e62dc94d7002a168c383471bac76154640189ef13ea27b469d8d8b1e6e30d46f3940f0e365d1cafc9647104a469c51b8b3b16ba2c045b185510752442238dcc0314ce2bd45ef8beb16da2f0458c8b530aa243941a191ae8e0f01f4118870700a214f438ac06d2d191c3640189ed186a1c344128b5d160238fc719470d97822c645a983431c651c1e00f805100fa027c4b0823128da09942f389052caa4a5444797d52732488c9bc94c11b5e0d0c4978023001e24ec07089ef13ea27b44fb8d8b1e6e30d46f3889518b6319418e92152276080c7b8855120ea1dd448787cd25820b0a2dcc09f0c0600542de80d28a7b01d426f93c0898758ec164c80313ea31e4360940e81a7034c00a423180a206e600f814b8f62236c42b40f586ca091204fc07d00a2005461385dd0bbe137404f8cd924ea60748da857f014603d40a5806d10f9052e028801f028e610cbea83ed0b7103d603990f10295027e234807d80a21904321823101ea175404f807d037200340af41b980a21754a369623009e0a1476f815e813f51b430286911dd248d487587b12b6501f607a807d003e190407a86030abe17542eb946d0bce08c4321863d00a200547cd822b0f620964b118aab0e72013c3fe8693092a01bc1689051014206e405184c7013e0f241f7823d15be090eaca8c0d16a108ae321969a83731ec462f407d8c0600542de807d0af903d611880f5303a057e32186411b9503d611886430c82005400f85770b7a03d47c5939922c64a543f7853c81eb01442bf80f50d22090c3ff4119a99a2cea07ac0510f6218f407a82310afe5be482793ad09ba028c00a85770b7a007c30982d100de030404c906500c21ffc12c87212c76200c4f68de70592057c1f782b104560e3c08c832b066e2bfa08cd4fb037103d602886930f521c1c07a4069981a0464261806925951c1e028857f0486315a118c6430c8218f43098051002a007c8788f8b001a)) (q (ReplayFast.packedGroup 6 0x1a442ec87f500de215c29a83c902ce01a406180a101ae03dc899800b2db20c8cb43808d100a27bc4f689f71b0630d444a96372d0a5d1c9388dbb0cba199430c861500fe2572034c3bf051201a40f941678b4616542cc84a92fc101a603485bd017a4dcc4e080d7064630dc402963a80d358ec07b95b7014227bc4fb80a31b1635fc034411f8b4615ea08bc015023e00a403e85df00a21e6487880732bae47dc2bd81b3022d049e03980771f8a1a4c340411f80a243c4039887d00fb007c00a8029037e01443cc86130c7a1904321807d10c2047c7c594c1024e1814a3688a302bf0b643f941278052007c00a81bf023e1e64093916319b23a2494a41278052007c00a81bf10c20cac40389ef13da360c6f38705088a1184a84869b0d3e1ce40ef932d27b5047e0148861002a47dc3cc82d307de047c3fc86051f7e15fc25c857a80fb190c320863d0c26007c00a8029037e01443cc807d02be3e2ca3793b724464e649bb8485209e05cc94a80c90b7a059c0934173890a51bc1a48ea70352201c4f789f713f2360c44a88930cc614d4265932f088a1184a84869b0e7220d483882b30819057e028802902e601f400a8cd90c7a014401491f70f322a1c03782e7018615ec08b813f02bd045e4518061059a41c203ec0510052045c03e8173a8da05762ea94ce822f045c115411f9146018416687f28233228c7ac407d8052045c1df801500fa190c31e8051003e047c0ae81c302e62f745b58bbf033a04644eb419d802a00a40ae801f162e2e0c3cc88a320e21a9c2bd41738c860054014805102ba070c08b83bf023e05cc08c806e82e718f400a802900a201f40ae8117077e118422291f70f32228c030907104b215ec14480a3039a222c27a415da60a01ba08fd1f7059a018403791e10386046208bc01500fa118422286430c8218f4309801f005206fc02887990e221f6c87887212c12223ca379223273253049bc9377125e008c49d8ddb181a0e844f689f71b6e32e47b98de7112a1d4c3aa91b9229e0764450896b10ee11f4221407d8c86190400f8015005206fc028879900fa045c302946d1dd2175445194cf0e663e2c8769399090a3f0c13a82471271046609f9170822f045c03e863d0c26007c2bf80a3085d045e51a801480fb190c3208613003e005401481bf00a21f6c878872124464ddc2428033181a201c26584cd13ee14d42de88951c364a52028c029002a007c0df807d023e014428a8861022e118422e8119293a08c42ee85e50c0a51b416c890302e629fc7fc8438822f00a40288861023e0054679811728da0b64ad183bb05ca0fb41278f9b0871045e03e802900a2218400a811f19e608bc93a8515003e06fc2ee85df1f06045c0dc87e70f3e0574a4e920082bb155427d815d0ff6132c16d8040822f0054679802910c20fb41d88dd5298a214c21c80410f4a1f84a0e4051823e045c302946d0c0601442ba95a3019f005400f82e5264e3d940ce824f061a079c0a481c106ce00b401790e080a3007c0288015023e33cc03e822f044e5a9a028c015023e33cc08b860328da01f400f8029037e0b94993824f096e033c11796070f4a0b9499384b72c0e153c0288f65098609f43fa4051814615c402884d0822f01f42ee82771ea201d403b811700fa58fc13bc11f002a336403e85df005215fc8da80a304ee1e9c3d295a303d3007c0a381e884ef568c03e811f05ca15fc0518015236a49d466c85dd003e00a40df82770a9e136429384cb00c24c9c028c0412e3a0c8c02842778bbe051c2bf80a3002a46d466c801f10ae0fcc0f4d29526ee5f54911855b2981047e03e811f03d20464ad1423190c25c5c7a8854f12061fc416c8770823300a44308515002a1184222828d07da214cb9e87a50bca051c08c41e9ab46047c03e802903d25c5c3d387a50bca1a84bce41e9802a047c22e8461088a007c014807d037e08c4302946d0aea09ec13b809f045e215c1e481e92a4509de014801504ee0fcc9db93ff031a03e417485010a3d09de818900301f108c603e963f023d07a660695b713de27b46c18c350e6a54948218fe8837300a44308015082e21f4302946d0c060b644818e1282e726a4709414588d6179208fd5a300fa00a408f87ed0289047e00f8029002a06fc6aa811f22be1aec6dc946d0c0609dc0f482830ffa147cbf58384828b06e403e801f002a00a40df8173028a181411780cf04621e941a296068463007c00a8029037e01f40a280cf02e606e413d8230819f00a400a8371019d08c61b2946d037e581c2a78231008200cc26542318a9e0b5c3fa8285006209120b9c07d003e005401481bf0b7a033c0b9814707ea09ec2f2885108d61f7426340cf8d42052406785e482e701f40148015003e06fc0dc85bd046218142f3817284f70fd442b41738b7a0704b03854f09a2131c01f846f091205cc9ff8363014603e4094417382e6303440389ef1b1612844228b5317ea56246568b36846317742ef8c6d028e033c2718033090a155480f40cf8a9e033a0dcc1b92b4508be00a85a3113d027e0e085bd013d089eadb89ed186a550c82c85b8837300a403e878882e72d44603861d17065654113414588d201f600a802900fa1904321800d03721e9c86e814502e61174a7e9347247e04fc03082cd045e41c210cc27b0fe9084601f8246837f) (q (ReplayFast.packedGroup 6 0x2f645bf8bef17ca4a2c662908501a711f407380e52ad649543a681d71cf5027e04f80cf9046300a04fc0090016200c4f68de70c26007c176809d0b12161c4f78d031aae27dc44a974113ea31e404f8be300533314014409f8012002c40189ed1bce184c00f82ed013a16244f78d031aae27dc44a974113ea31e46c18e47089e00244118bf5198a3aba04ec80313ea31e479b89ef1b062e8c5d48b7317562e9c5d2873b1452391c3bb8c3f239e3a443e58ef912a60afc879402988fa3aba004c009013e5a9a004c09f00122d9c4128bfc8013027c067809f0c7a034c04f800910562d5a004c01f013e002440189ed1bce184c3da858708de27dc44a97410c861904014868f0db6367443a948480d3150423a8e650546198a014c80313da379c2c4858708de47944f78d031aae27dc44a89f51e6e360c3da8029251620ac1458b631ef21cec7088e470e8a2d64227807d163e005c4be81dd01c641d2014c82b16c1002600586130c7a200c4fb88952e822e8c5cf8b7316b600240148ba4809b1a3c37094f5085500a6347800b0ffe0b9c7fe40099486200c4fb889513da379c61a89f51e6e27bc6c1873b1c8e20942498c9f005211644a98e93151a290c19883cb01ca0c6477c800880533b348c48e650bf60afc8aa401f801618f400f8069013a2fec5ee8b511706074c1b48c0117e61ddc0058bad0c2618f45df8d7115e22ab4531849705163d140268d0300521a5c0b38589131a264479b8c79125a30fc23e847f064a48b41038e2b129a4954aa2910a82cf1a5c68187771e8a11f423f8af1155a298c1458c7d01ce039461f9255183a270c4e28ec1129e225449689e12a8a057c2b3825121ad01363bb8f4508fa11fc5788a63294100a66008be90e762fcc3bb8af114c6360c49b91fb254e1d14001804d115225bc48582530051027631e80690c2602745ed8bbd17f22e045a78bf11c1e27bc4fa89ed13ee31e461a8de7112a161c0b385888277057c92a8c1d04a204ea0b3c63d177a11f423f800b14be2aa45768bab0516184c63e815f0e2e1b0a0afc47f1a0635c471580e524aa30740e581d50277435c62092d50cb9046623f847d2841027631e80690c26200c4fa89ed13ee31e46f388952e820274519928116961a945a1411788fe182a04ec00b0c2618f440189f7112a27d479b89ef1a0635d4034828b013a2ea45ec8bbb16fe2fbc8c8833d17b22a9452d910117fa197496f81db15c641d204ec63d0a8e01a408b880313de340c4f68de70c2616242c38d5713ee2254ba089f518f2027499041178016184c40189f7112a5d044f68de713ea31e431e8a43173e2e9c2c38589013b0f0c61f4069813e5a9c04f87b5003e002c31e86430c82184c03486e128061a3c0fb820d085630341b191db00de27b461a8de708821ffc25784ab0132027418c812b2e5e5852034c0692ecd033e4158b6880d3184c40189f7112a5d043da806900a2033c5a6882b1675033e40189f9112627b46f389ef1b16340c14580cf14b62a945dd8b7f17ca2d9c81791910b0e0cf41c881d903c242144508c4121ee32e460e80ad0ce1033e40189ed1bce0a2c06786ef041a1b64237858701a720ac5ae40cf93f2224c4fa8f3713de362c84080cf14a62a745b18b7b165a35c487b90b503a241d43bd90b0819f28a441593c480d3200c4fc889313ee22544f78d830516290c5468ba317522dcc5a08ba516b601a4953833d21ee197c112865c813f1ed40db407d8dde0f7a028c9ed1bce27bc6c18bb500a21bbc106858708de1b62034c80313da379c4f78d83092e290c5468b9f17522dcc5a08ba5067a4aac6868a2903b2327c22c806f27aa2532028cbd917aa2d1c7528b2a803f568c31e8613036e1ed400f40298e320c0c34d401f85fa1d9cae08c152c0627b200acbd7171e357c5da400b802a00a4005862d10be6092005c02900a21e6400a801f037e01a4302946d1146002c430815e801700a4028879900fa027c005806d2e160b9c06180a10326215a005c0cf002a00a40288799003e06fc034946d0c0a228c08b800b2d19033e04f8015005201443cc801f037e01a4a3686051146045c00591f72caa1c840678485006615d42b884cc813f01a401480510f32002c03e801f002a06fc04f811900da58ec06985a301e21662069c857079206249e18c0d01a656dc4fc8c371126550c070966281a716f405e80d28233014400f8015005206fc03e800b00d2027c3cc946d0c0a228cb4681178a9e137c09d40a98d260b1a04fd46d00521e6430288a3003e2414054965504b651bc3fe90ed090a1ccc42b85d92d860e2c16b8879048d01a6005807d003e005401481bf00a247dc3cc8c270bbe57eca3797d526f201a466c8f83013e2184a4e885510a64f6c1e496c0813f014403e95fb0016309cb46801500d23364028807d005257ec0058c83184e4edc0198ce30bbe47dc136814103d2028c067406980a2309c005807d00521e64afd939900d22184429807f87da595a034c051184e002c03e95fb2732595c0288c27003e002c03e80290f3257ecbea939922c64ddc19e83a119064edc70789ef1b160bdc05182f5039a00b48768015037e51bc2ef826d0282027c42b855f2d85002e03e801f002a00a40df805123ee1e6403990f10a2a049c08b85e70c0a51b445181c10232533c12c82cd0ffa) (ReplayFast.packedGroup 6 0x73c7978ab281c71a4c37688b6813f002c00086930c86190431e82ab0d02027678c8f0280d30024878863d0e5a067400490f10c7a002c08a81d3013e0fbc1fe87b10516184c9c6806910c20b4c02989bb0fe61fe409d8535064620144f689f71bce22542c3858923ca19742f580e280d30ff414580670bd62094540809d16c9019e6018af517ea299c5588b6d100627bc4fa89ed13ee03fc6818c79186a379c44a84970b0e1624662847d18fa039407380e324aa08fc29f816905da019c40189ed1bce161c23e89f518f233142c480d300d105a65338af516a60cac8c8831911420dac0ea86b4822b002408a80090c7a43c43968803033a0024349809f0fd6002c1fe87b121e20a2c30989ef13ea27b44fb8d031a76362c79b8d4d1bce22546ab85870b1247942378f032e4207dc15287310e6e1ce42ed8ab303625c14412858901ae300c59b8e8701ce2c640d9816916a506ce8f2919121aa41d487e8663159e2a820d8cd5716c22da45b6977f30022c7c80d865d01ce4b4492e9074833b002400590f12ee505a605d970e813f002c309863d001243c404f81d302d2059ebb9872d132a1efc1458167281e05cc015847f08fa200c4f789ed13ee340c61a88951aae5d04a10416796c22a045628b6516da5dfc60a89ef13ee059c681889508fe11e403c92df0cba22142498a1882d30a2ca078169100627bc4f689f702ce340c69d8c35112a00ac396847f08fa26546ab9741284201366ab8b6116d22db4bbf928b00f24b7c32e849320ea01343a8901a82d305a45cf4119805604645eb416996b62dcc5688a432e620cc440589ed186a379c18c831b040e039407392550b0d027e00490f1013e58ec004816908de43c431e861302e7059c40141698d261ec432186410c7a436482d878c81fb002cbb9409f80121a4c005863d21e2184c43a8a2d055656a4781873908de059c4018bbf17062dac6038587072a21ec80d405186620c62004c00b00120144000885d12e90146a91863d20420144005800907de0a2c309809f0f4e2184169805313761fcc3fc8535046a04ec191880713ee03f444a8bd92202197209dc43508765204a4e828702d20f1207ec3fd13da27dc6f388950b1247942c3882301c72fd45ef847f0cba198c74380e70bda2a8204fc051001600241458613003e5a5403ec3fd00fa2a945ec8bef2202027640189ef13da27dc6818de7112a15a42c485870cbe03f423f817729d101f640189ef13ea27b44fb8c791bce22542c485872e8200a66818d57104600a45fa40678bda3ae42b440518c7a4084ad195231006007c00580090f6a1fac31e83ef07fa184c4f68de70b0e11bc033805100de139c36c40518c2627b46f3858708de01f42c489ef1a06355c4fb889507fa1b8480b809d2a964dac4118b4d00a217ac5f28b3123220d045138d5b1cd9027616e8c2280cf02745fc910100cd0276646882313da379c2c391e50b1227dc44a828b18062e6c8c4854108ea0ad4331401f801608d2004c641001600243d3801f0002114442c86e505560a846cb86d91f5a12c4517404d8bd64a2c96f823f0746228200fd5a32a4618f48108009009a007c029809d01c601ba04ec6a30016184c00487bf046a013424b828b13de27b44fb8d031bce22542c3858923ca5d0454d809d0bd601e432e865f092614342a281771859027600f800b0c2608d44f78d031aae27b46f3858723ca27dc44a97411536162461a828b17fa2d4c5c28bf51ae211fc23e80e501ce31f409d404daa4618f400f86130fae200a00fc6430c82027404f804d003d027e320863d0c86002404e86dd0d1e1e1204ec009013a027c0df806f01c6568a0b3c9ed1bce161c39640e38f4e0fcc0a482bb1ac20a7499385550fea013c27d9346813f568c31e800b0c2608d404f8be9176e2dec5ea8b9117d630542f58f3113da27dc6f388951f4a161a04fc00b046a027c5ca910108aa0dda04fc63d0a8e002c04e82352a420b94309880313da379c2c480d700de052405080a31c061154a59409d8c82007e03795a300160524174867311190026004800b002b07f4ad14009aa4618f4810801f013a1a5c00482ed00160a2c30980151752200c5528ae917b22dfc04f8bee802b027434b8009003e0bb4005828b0c2600545d58aed15522f6c5c08bf11006027e4fa89ed13ee31e46f38895198a16242c38d5f251611f4034c80313ee22544f68de71d0e039c0728c1d117e253c05b8e030926116a00ac63d0012027c309880313da379c4fb88952e8227bc6818d5713ea31e479b809d003e0a2c00a880313da379c2c3858913de340c6ab89f518f200a424b880313ee22544f68de713ea3cdc1768bd716fa5d6c94580690a721dec85887cd165e0acc0f586fb06a64e1a034c80313da379c2c480e501ce3a1c8f28587183a22c445f8cbf016e120c64f8e02802b47942c385892af20054073802925162e4c867847500d21d0452b409f8012002c3098ba70eee33ac23f847d10062b4452189f513da31e46f38fcc813b18f4004800b0c26200c4f789f513ee360c79b8c79112a5d0404e8bb9148e2e7c5da8bbb177a3c245ba8bb72a7a58cc9458ee70362439439d844f0a721f2c24082bf29a1027600586130012200c4fb88952e8227b46f389f518f227bc681801f05da0a2c04e8d570b0e16248f2809f17f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55a44f78d031aae27e444989f7112a30d44fa8c791b1646440d8871702be081c18b910e82bf340c6ab86c50b0a057a0d5c47f26d1048610483d3063100ae40189f51e6e1ddc8d389ed1bce31e4662920b187e30bc4f78d031aae55a41048c7d183a1624472813b0e7628a46fb8120804f00ac013858b1521052e11f887701ca2ada04ec68f001a4dd42f087750dc20272093c02b004e3a5c5484081801a0202026c7b30eea5f549bb8c972a12121419889ab001e1cec9558347247611149ed85350099027634797d526ee488cb268785001e200c2a086e313ea4f6c79b90b0810331cc911964d2a1226ac64c800e805300240058029000207f4a0487b5054e324c426808103661a4c09395a90e6e1b7c406954d09f61dcc2cc85df00b64eea040c009001600a40009409055601dc0d9809d024d00a6004802901020fbc42b87b12a4502060148c07001202041f996868103214442b87a710e900a60d9814b0f6200a4040872d20063b944018009010206cc0a580290e5a06ac41289ed186a27bc6c187b1200621340e8804705420aac1e4851500ee2fac5c296d906620c6c06b8ce30b32124425a84b1048e52940e68a1e835727dc44a89ed186a27bc69d8d8300121ec428a9003079203f442681d10016503c02387bf146e2a045628b6d2efe2d5c5b18331305a49ac4e881ab0e722bdc73d88a911de4fcc18c41ab96c20a8403b96450fea01bc8b5853512ca199407681aa83a31a4c09387e32b51052e004814b03650706347940683670204ad1417396c20f2c5bc40818012012e1f98a8e8053002c2c181b30052074c8789522805306cc00580090052011c040977303821454a07804b244a209428a8b57182a27bc6818079088a208c3ea8b668097160c1458af514ce2ac45ef8b6d170a0cc41e5880713de27b44fc8d0311a630d46f388931cba3ea418d956925a6081c072925502e6185411f88a70096236445080918122034a0e5c1cd07fa1e1c0f584c483633a5c35f831c82cf20945b3408183660024014858300160a2c41c81b103821efc28a95a30e22059ca078081038f4894b428ae5100627bc681807908ae11542f5856913da379c8f286190c2a355c4fb8895186a27d463c8d3b104a49ac562861f110a0cc4055896f022f05a44ae408195ea299c5588bdf16da2e1430a86190102045a0e1c9d90f25070600480290296568a0dbd82d1aba188c13788251ddd06c607e802980120fcc01487a710ad033e3a292a7231d01f640189ef1a06355c96888a104e609bc73d4029801600240d990f1036e06c434b828b2686070454d802917f22dfc878800b100627bc6818ae913da379c8f28d5713ea31e479b869700120a2c662876d0eea482c67c813b00f900a69a180cf100627b46f389f518f233143bb8c2f1dce482c01441c1801606cc87881b7100627bc9a189ed1bce47946818d5713ea31e479b800907e606c434b828b07fa21d4429877524162a6c0e08ae917f2331467c86c30d8204ec07f41c1900627d463c9343241627b46f38cf9198a1b040678029900627b46f391e513de340c6ab89f518f23cdc8d3813b005216220d8c3690516405c40189ef1a0634ec6ab9343153607041fe81b115d25e348808bfd17f22f9422b88371cf6188c9688c6e8363033c40189ef1a06355c4fa8c790eee30fc41181b117d507061f994ba83730df45c241b7a1e2007a0d9c583001224243de95a328120aac03980770d26049c66f878c82d318642c280e50d8a05a463b41b1900627d479b91a713de340c6c18a290e761d140e387cb042e09a41618f4f122246440cec8e503c505a622784428233200c4f68de723ca27bc6818d57186a27d463c8bd715ba2d8408c85871d2e33144ea413b8c32221460e89532a8a3cc432a975721ad045e198880b13ea27b463c8c352416508208ad3ad29c503fe23e811681a70e4c203826706dd012e45388c3100e27bc6c58d03009617a46ac9129016e071c70a40698d1e521a004c00b0c82190c00490ed001a00cc034800103fa3c0c27740698c861904004800d244618f4a60800b0c263e2c03493992ffa00b69bc800b18e60034019893b125e008c01680d326ee027c007805310c203fca84880313ee225432e853520de1e6492740ff9006315479889f72c9a111444a90c30995027e4018ecd13de27d44f689f71e62340c63c8de7112a327c24985690b12161c743914f0cbe039c23f81531542027c102908c81a74de40068033127624bc011802d066230546ac89ef13ea27b44fb8d0318f2379c44a80790b12357c2c3914f2516197496f8445193e124cb26847f0a6a132c029800f013e423422d82052181027e072847f08fa039c63b880313ea31e44f78d03210a034c3c086c280d300243208643001a00cc8768f031935013637784ca801303fc00586130c7a1904321828b001243c43d8806900021a4c04f8451145a21740ce882516c22a045628b6916ae2d74bbf811508de161c4c4898b1a0634ec4d29491009904565b4909d08562d8c37590ad16b103fe004806900160004071809f145a217422886930f6243c431e861318062f045c28b6d166e0f2c19682c106f203fc2378587132224b444983190636429c20581f701ae2d4c0cd86d50fee0d5c40694a681ff027c228800b000228b460180e310ba1a4c3d890f1213a) (ReplayFast.packedGroup 6 0x5dcc04f8047281e02ac5ef8b85004e2db2055c8250d222d84bbf8b57066230544f789f51a0634ec6a68079088a1acc3ea86b70e72072a04fc01f00560144348802900121ea442688750dba174203ec07d16c1014e42b890d10a10146005802b003e1c44014883900a2014c04f83f12cae27fa04fc02b0e5a01440058009003e20e401487110056014c041880313de340c07e83fd271a01f4412800b0056200c4f78d03281e4e3403e89ed1bce06ac6ab89f518f23cdc6c189f913ee049c004801f0e222bd46018beb2ad24214af78067110a30744b781691d2e11f47f180919d6e50343a68e0b0d3901f65b6977f00fa15a2041c8611be501f65b1880313de34ec6c1964716d205640db40538e5a503cbb98053132a5dcc03e80278662201c4f789ed13f2340c4698c351bce224c6ab8027035655a41e58fa930424b4c18d8209040e307407288d70122448a03ecb61146e2a045628b6d2efe50945b18331182a05d46ac89ef13da27dc7988d3b1bce225422b926b0356020c04f83d3183a08fc620807d25164c4c0e340838c4645a2028c02b003e00a40048fc50f521a4c9ba884d07920fc443a80830daa26540fb8c1513da30d4028409f96c228dc5628b6d2efe2d8c60a833113de27b44fc8d591a0630d44498116813b303461c40838dce1ba4247820f1e05014e40189ed186a2f5c5bc817302320cc40af402d8636039444180ab11b204d4069402b803e00a4004802b07b60082015c01f00520024015829b09be17940a489fc8057007c00487e500560fd41f683c900160024014801f003a4e64006922326f25414497802312765ff460a802d13ea27b430a8c79186a014c7b887750365014e1fa93990016558c1f69505182a27bc6818079088a0cc41e489f911264b4c4f68c351ab2003449d8023125e1efc029916903621f54b04408182661842015c0092062007c6cc800b00520074041805510ae2144639939924461dd43cc892f0046003cbfe893b10ea200c79883fd13de27d42228d031e6e31e42b491bd24163adc051802b0d2e1a4402692ff22c6615c1d8830d0ec60d3c56d9295092e029c846404d86560272015c00b18e6200c4f78d3b27320da4b048cc129fe188c2bc8836803b3f143d4869307ea213400e9374803f548cad190210016002400f804d046a0fb401580810e16560a040c00b003e0134004823500560fb481883fd00522a6c040809f07620b94611838502822b1c0f68260813f17ac40189ef13ea27b44fb8d031a7631e461a8de7112a35042b493432a62009c0d58e0d016a02b404f832b2ad225742c286c10d8a1e0410391230ea20e9c41b40818bd61efc80b88031a2627bc4fa89ed1b06340c69d8de70ad2208ca9b883703562f940ac9569237e357422b826f107d00ae1f6800915622f7c5fe8bf500561c2c601404dab460204004801f009a3dc43d9800907da40c4014806d27410206040801e81572294450887f0296039490a40818102568a04ec80713de340c8c889f7112a4434b02856681030024026802907da3dc481887b300da4e62026c79f10c2213200fd5232b464084040804d003e06e4055969510720cc440389ef13da27dc6818de7112a009c04e8a9b0bd601e4ab48e0d10462fbc0d583311ab2028c40389ef1a06355c4f68c3513ea31e44e88b4d0242033a0afc2090631033e1988697183a22c4442894f13b61e4c9058eb710fe039467c831d08b6080c2728b3103d63d9204ecbfd17ea0274198880713da379c5ef8af5004e27bc6818009019e0f240af85690bce19b20afc331100e27bc68189f911264b4c4f68de7035655a44fa8c790f16307445f8d57186a507c63280052416057c05b40cf8f4a215a055c1b926860cc440389ed1bce009c0678331100e27bc6818d5713f2224c4fb889513da379c61a89f518f234ec6628a9b0bd601e46ac882315d22f944e8908524d6115472580ab022f4b4c0d840ab8662201c4f78d031a7617ac935908515d235644f68de72ad230d44fa8c7913ee0f4c8ac883f11d602ac08b40cf8662201c4f68de7004e27bc6818d5713f2224c4fa8c791b064d0c1b4969500122bd45ef8bfd17d606acab487450f16307411f80cf00fa02743d2885707924b4c20390f504d21d1c73d409d8052002c2ac9398809b568c810800b009a007c004879f10ae0f240408803024e27bc4f689f91a0630d44498d57013a2ba45ec910117fa2dfc787856913a24b4c5a681b103a22f920d8cd3b1a064214935888711860c6c63280e5016d027633c880313da30d400f80090f3e215c1e48029013a1b740e08823036107463478af2836307dc3478ca1251e2c645a992ff0e7a083a04ec0090f3e215c1fa836900522a6c411880313de340c6ab89f9112627b46f38c351b060f2457a8beb27320cc4ab487450a164b4c04e8f3111161a6c701827121ae221c60e893307ca101c17983ae813b4e641e4844508aa2e6c0df94730912153c65084cb0d8e2c62040d5a32042002c40189f9112627dc44a89ed1bce30d44fa8c7913de340c04087bf10ea08d49a181271aae02745748bd922022ff45bf8f0f03564b7c0d883c925a64fc40d98781107e112ca0f41b3a416507a0d8c00910a102760158a9a81031efcad1804d90ea002442687751b4e002c0148b89013a0034026808082bf201c4f68de70356)) (q (ReplayFast.packedGroup 6 0x2eec5bf8f0f182a27bc4fa89ed13f2340c79b8c3511264b4c9f880fd0bce159c07f868f28fe03445758b9481ff2fe480b8be508ae0c6c4c180e7107d03f603a965c81a330544fc889327e227b461a80d081a7208c02540d198822374c10806701ce038457381ad0815019e9738d89063d0136004885f0096007c316804d0f6e09ec9d0404d809654d4005804b0012217c431801f27420fd40a3862d10ae1dd44118b7f182a27bc4fa8d3b1e6e013406985df0dc21b8c2f3867d172a32f41bb81990932601a026c00910c62dfc42f901725f6179cb5d8d11049e0b945a6404b803e0024316804b00ce35f4426804d015700ac64a852b2c3e338c2f285ad2431019ead1801f0096019c5c497f12731019e03380090c5a15b40684067801218b4500885127320fd4ad1404b803e0024316885f10c602ac068808106fe4e6403380090c5a0dfc0a4804b08de00a2068cc0317fa2fd43bb880313ea31e45c289ed1bce30d45e08ceb1562299c57a80090ca61b0c23e847f0f1603fca0f83d5111102aead1801f015602040a381492732123401440ab803e02ac42387b301a1034e004862d10be058c2f240d1801218b46cc93988157002c0048baf1782218c5c28331100e27e444989ed186a27bc6818d8310be300c5fe8ab115ea007c316865310ae0f241fa92d32732142c18d831918ca039c0fb80cf166e5354a7280aa819f0b040ff88e1081502ae5cd8e1117d5027eb578d7c81231ed44264081801218b42ef81450cee165203ec68f29e9012e5fe8bf5170a300c0f78c14805300243168c1b19c5007ead180090c5a012a00ac0090c5a215a004c00b001200a400f800103fa00547e287a90d260f24426885d010242749e1807d29ea16642d9899501225d144128b612b1a2cea048cbaf17be58845b6407d803e020400580010dbe00543d486930daa00a4107800b003e000400a87a9010242740fe80091f8a01f42478029109a21741fb86930dbe1b540fb83c92d0601b4adf8f2f0bce4efc11e93810e621ce4572823d1a0a0c644928d3b0f0d020600f80090016000400a87a9109a21743498fc505d607f40149279278602042ef85990122203436a40818016007c0fe80290012000400a8fc50f52213442e82eb24f21a4c04086eb0daa177c048d3bf2a9a4e0439840818016007c0048001002a1ea4349802900fa123caf286d280fb002c0fe8001140221741fd40278dda39fa00ac00b002a007e013963b004e007c014807d00420eb46a5407d804e2feca9080278012009c00f807d116a002c04f80911a96309c348853d027e020204fc009003e009c03e88b5109a019c43090030016024426f8c27277e0a54a114091ab4601f60138009012201f43d78c451ee101f6013800900fa0fb4068407d80fa009a048c027003e024404ecc811a9502460138091225e01c2048c01f004e48741f6807d80520024005807118da4efc1309625160d019e45a90b680a30b9418640278012007c014802b004e53c40178d26804f007c00480290056009c005965500fa014403383f120061dd404880fd0d2211bca7a880313de340c04e8ceb28090276bbf8f0080cf009c028869100fa0024014801f0056595402983c90326063c67185df092253d42f3806701fa56dc4f789f91a06224caa185a11b9e4ee2028c01f001200a4015965500fa01441f890030eea0b242378cee812303bc033839680a301f401380090052007c015965500a6064c671846f0922019ca0795b713ea31e4746800b003e0024014802b004e014c0c785df0bca137430881512caa01f40c98ce30922019ca4980fd2b6e503c24b85e708de15843df809d0122014204ec01f001200a4015802700a6064cb2a807d19c61244033800b2b6e063c2ef95430bca1374308816f13f2224c0c781932cc20f24b4c88250b4102464fb8d7f2c3a27bc69d9543112a2d845408ac516ae2d8c5b689ad1c0e3ecc935851b052e187a03ec027001200a400f802b00163f143d4869307920fc40c98189031e15846d185990bca177c2e984dd0c2205bcb4c809d2d5a07dc462406781de4b3a028cceb16c9009e01395a2809b064c0c7814519c500ae00683d8804f007c0048200803f00acb1d802b0e5a007c01580270f5e015426f80510d220132028c00b003e00ac013800905c60ff402887af00aa213420d841f10c2019c40189ef1a060244412807c8123002cba240678012011c01487af00aa0f2426f850b0e22002c5d78bf52d822cdc0338beb0d22395c39b8fc327020912033cbdf17ea300c40189ed1bce55a461a89f518f23cdc4f78d031b0627e44fb8b6d1562299c57a90852bde019c4428c1d12de05a474b832108fa1afc04840518012007c015802709be1ebc7e28693009b395c9fb402780561cb4014801f0056009c02880ab0dea002c00f802b00a2009c055800900521a4404f9773281e489441280830d22027c02383fd16d2200c4fa8c791fc617ac7988445150228dc34b8eb72416013459d86b703d6606a055c00900521a4404f800b2ee60ff49cc89ff01060024a078bdf100627b46f381ab186a27d463c8a6715ea1a4434b88570eea482c05593ef06565a645a940ab9806200c4fa8c7924162f7c4f68de703563cdc5b68ab114ce2bd41ee8cf90276019a04fcfc50f521dba013c01f00a2002c01580090e5a) (q (ReplayFast.packedGroup 6 0x4440858359007e0b6c380955903d6033ca4e83bd01021554017869500fa228ca3c87f4810307ac0e685b10b7a042c2e185c701ae0d6401f80fd0e02155404080f081fb062c6259651100627bc4f68d831bce16249b68fd714fa556a078c1eb099611141e085050a0603c416d87f504960ab410940f1a01e5944aa98f311246034e9d98bd081a30b9c45540cf94a202ae03b8073059e092c6ce8432813f0d6401f89c1099e13340da84fd01175274a768060810356d41ac803f0102092c041c21300ee1252040c46f01ae020c21893e50101020e06b8e7f0103594474b818a80ff27341ac82e7061a302c1d8902c80fb03ac0d7842880d31494298868a80cf0f845b7405581960d5c2df946b025d0136026916f000101361ad8bd30346491c5c3835516aa2ec41af8b1b16de0e4462c8bc316aa2e1c58d8bb103462dbc1c88cdd122e30d49e480d71b0e415a025c1fd17a500b65e981a301862732015c20b11ea23e421680650c2a11ec2c3402996aa1abc58d892712823722011c0090e6e4174a0d807700e65222010d6bd0b35007e0bc918c803b0024aa040158012554a007c68f0dc610aa005cbb125122fb2004c009001e002c00081fd2a36568a007c0090c5a007c007807500ee1ebc48288572b0e2132007c00f180e5a1c007801f21e20082007c01f001218b400a93a3003e005400e80090c5a003c045802300521e64041841700fd00a6004862d0046022caf196552bf1008e60189ff0105003e00f8015003a008c004862d001e51ecafc4023801218b400f80151eee003c023801d0052194c41c8c0315ea2ac45fa8b6d17822e14b6c8331100e27d44f6849518f230d46f38e5d1cb64b1458c80e7041233144f28ad32df9003e004862d28f6003a00ec01f002a002c004862d1eee008c014801d005656849789656805700243168f77005200b45c289ff10a100a6004862d1afa027c0158193031e00a2016c02307fa00243168f7700160072014cd8719c617942d4937e80471efc00492cd001d005600f80150012218c03b890500ea0fdc02a40158012218c42f801f001e0054b9b800910be218c007899500160024316885f10c6003c00e802301ae00a4412800b0012217c431800f0c5a00740118331100a27b461a8331001218b406b831b0792400c3d8942501e20f62014c3311caa2db2011c0091b0e338c2d48490803b194c41c801d15ca2094198880513da379c61a89f518f2194c41c8a3715022b145ae8b65198a008c18c831b27de0824073847d15a6161a011cb65066220144fa8c7916ba27b46f38ac515023314329883907920f541e98ad30b120c5c7f186c2803b2fd45e08b85175e2bd45338ab116da200c1e5833113de27d44f689f91a06234c79b8c79186a379c44992d3258a0c6c104820701ce039492a858715a62b3c55f920b005a13c4279936e802b007c004885f10c6003cb9b801f002a002442f8863001e0074572801d104a002c004862d18420074ba283311f8a0f24349886316b230544f789ed1b0630d418c831b03ee035c7818d870b5a19dc58085df23f249e459d95a900fa1ce46e38b62803b00243168c211f8a0f2434987a910c6002c5c28baf16da2e6c198880313de27b44fc8d83186a224c9628e5b03ee035c7818d870cee177c93c95a90e72371c5f594e500fa2cdc8538b52802b002c0048653003e218c42f800f0c5a3f141e4801515ca5d2c19880090c5a3f141e486930f52194c40389f513da27e479b8c351bce224c033831918ca039c0fb882523ca60847818069277a2bdc36a846f091e161c3778abf019e2c7a00ac6930f522f045c28baf15ea2ac45b68331100e27bc4fa89ed13f2340c79b8c351bce224c72e92c51cb64b4c0fb80e71e061b54237848f0b0e1bbc59b80cf159e143c858400f801218b400590f1003a59549cc8c73276e00349bc9377127624bc011800f00660cc46718d95298227d44f689f918f230d46f38893198a00a43a4874f043620c4926804b07920f5400a8c1d0eea253c67c812680974fbc20387c3241500a64fa8c7913da379c6628c351e6e27bc68183310012194c4c1802907920f5400a823f0eea25cc91d8cf925aa150a014c9f9112627b461a89ef1a062bdc18c93f10636081c07380e5183a44a42f98c40803f548cad18029003e00243168b89009635f4055884c809700a4004862d01a6012c2b68b7e8097034c014801f171203445008bef1776012c19897f117f201343a880fe809b2fbc5fc800b17522eec60a89f9112627b461a89f518f227bc6c58d0306620ff4285804d022e1d3c41788310102356492683d5023220fa040d2d30632082407e404d97de2fe4198901701fd00a6025804d01a6059c0408149028e00cc01440d1801a26aa026d5a30012218c025801f009a03440698bef1e1e002c5d48bbb0012217c5fc880313f2224c4f68c3513ea31e44f78d8b10c62dfc2858117202e1d443a7882f10623564926811901f9049e905845a8233028c5bf89b109d6054c5898b4d15760d4c1729446822f2eec07fc00b1752200c4f68c3513ea3cdc4f78d3b1a06142c03a967713062ba452d8837074a0e8c07e92d508961f3c1ff93ee81fb2ba45528a5b114220fc073922c81a301343d980090c5a215c1e4850b00ea218c42f800b0096007c32980d31752296c5528ae917f2) (ReplayFast.packedGroup 6 0x6a41eb812f0811051609d891f112a247463385a510360c8c1ad8135104229ac55a8af9170e2f845f68b9d16362d541d081a91b9242f4331865f07aa0f4c29b85f1047e3bec450413b8b4a206c191835b0146049c3ad85a510360c8c1ad80a3026a049c9fd917b00860bdc1d08bdf163206a41eb82f908160734159824703ee404c4958895025d04d605189411236049c9fd80a31282246c0938945112a45ec17b875b025f16941d08bdf163206a432f942f2aa6179c914919a824f2e1c5aa8087181503fe07f943c824b0e4487c8e16822b0f5c5bb41118d822f22085d71d00c103c62d280f081ff01d40ca8491292903f62be94d7012a03c69028c9c81df16fc50240c5818a4d7a075c5eb181501360268bd281a300045e940c58742302a054c98b1e4d027e0258b6e8117158c2df9249141d02062398477183d01fe4338d7a80fb271c726809a80af1bb440b4033832a033a018c24b04920b547e0402fa1b2554a007c359007e00bc04f80310dde020402b8061001e0b6c88f807d21da06bc09280bb006501f62aa807f0f4214143fa400f801e16f404f805700c200bc018803f06b21bbc04085c301160b9c05d807d001a02a4214848900fe045428280c5049603441d8938101fa00fc01886ef06b2020404580bb00fa00343d9867e81a30d6404580bb0d0d0316212830c811700c41ac803f0dde0204038806d00f327ac4a480092a2d015e01886ef01dd00c602b80a306b200bc00785c70b8616f42d8809f007e03c4214819b035e00c40628079039a022c5f58c07175e2f7c5e88803001227dc445955f112a159432f408b80ae028c01882e7005e022c00480a1029240b2045c03f06b2015c05180f1001e171c2e1802f0b7a16c404f8429033606bc01880c505ce4e345e793b3100627dc44a808b0cbe053c309907b07da0ec4a1d88510862020a062c2e700324e345e7880313ee22545e893b30116197c0a7861320f60fb41d883850626215ca1d800d0f5e12ca018c02f06b2015c05184290336003c2de85c70b62170c0188019030a4e345e7880313ee22545e8808ba766197c83d8d2d1ff500c6017835900ae028c21481af007e03c400785c700f20734018824b05b60b3c4f589d712da01c46608e7a80f300bc1ac842906261094aac4057801e16c42de85c30b8e015c23780eb0012403cb28818b1896200c4f789ed1a06379c2b485870bd6557a02bc09f0116015c03b800f0b7a170c2e3803f00f1027e0178359018a06d4214408b807e01cc00785bd0b86171c03cc079010601e415982db01d6002480796511896200c9eb89ef13ea380c6818f37088a15a42658e4f0bd614d426087cc81070d6401f8a5080af003c2d885bd0b86171c1ac803f00ae02ec00680f101160b3c03c800d019e092c6ce9383054a020c2aa87f50a0a132a041c0eb022a40c4ad1834b0e65015e00785bd0b86171c0758009286500ce1ac82db00624e12007c02f06b200fc095821f0106028c06480bb013e03443588033001e03fc00480570032042a007c03301a200bc1b981af007e0d6409580c90dde003c9ca40ff81fe042e99784cd021a13f435c8060806700bc01f8359025602ec01940ff8e0603aa07ec7332b45034607e803f06b200bc09580c90146020c10f80d10012015c00c80ff05aa01842a484d1088a5944701900e81ff03f4017803f043e0d6409580c90012015c00c80bb0062092a07ec083007e1bbc24484cf0a920184077c1e705aa5562068c077005e0dcc1ac803f01a21c0c7ed843114a10346017803f06b204ac06480a3043e03aa04fc02f06e6066c01f835902560324051821f0c26034483b86ef0e0600649c690bf13de27dc6818895013e197c9d98bae81a300bc01f8359025602ec019803f005e0dcc0d7821f0b36033e32580090c9d020e1ac80c5036a2702017d5b5005d01e600c80ea805f00bc03c9133019206bc2be8cd901f2140c0684079819e020c3818019005e035c1ac803f01de4cd40cd81bb17424e345e78bb3100627dc44a89ef1a063a5c2378bd1276601e47f586648033002400c40ef805e0d640d79733138103ae5e7880313de340c5d0809f81a615a2041c0cf005e0d6401f808300ea03bc0d78fcb22664e5a041c0cf005e035c1ac803f2e66270404f80f10376359c04193b7090e41dc29791990426073412582db0862107442980fc810700bc04f80cf06b200fc167824b010603b42c983d8819f00bc1ac803f0dde020406793b709125ccc04f4081841a0b3c125407f89121524265402f8216020403f8359005e0b9c18680ab87625dea054c0ab2a05020604086ef02160d6405483132ab20ec42088427145a568a055c45f1e5902a604086ef06b200fc05583b101520b3c11480ea81531bbc125820d01520fc40ca82e0815352a405495a281570204377810b06b200fc08885b1015603ac11480ff086503aea3893b7019f03ac03640818b620204067812707da06346b041278102046600481179ff62f4207fc3f10d0e03e2067c081001200fc1ac80f1022216f42e185c7071e0ec407f80cf05b6218448193850da20fc46ce40ff80121c04067d0bf13de34ec5e893b32c8d02061ac810b0b62170c2e380d701020c4c1d880ce81e31bec7e540cf9896594440189ed1bce40b49b6408181ae171c2e185b1010207340f580fc8103)))) (q (q (ReplayFast.packedGroup 6 0x3ef431f8d9881ab05e40f4939904ba035482a41e98a5a121c2ce41db970a2d4c5ef81732b322c6460583d710da249c4a08dc9104e0e3c5e88bfd13d6035495b825d1f7a0fe20bcc5950b3618fc31d9219276e32cc446407d97ea2f7c0b985a516322e146058b37040601f45a983610ebe17e440d89290dfa1bc46a68b9b17d600dca85407d97ea2cdc1018bdf02e616945c28b1903520cbc03e41358afa140c7ca407d98160f5caa9977b06320b944938959128227ac204838f02f100be5ef81730b4a206c0e9807d06c215f409a850308ce122c01741d38dca074c2d2807d136a15ec0e8959883a708dc0ed85b717be074c0b941db8dca076a03ec6e500fa16944da95990b4a5b3203ec1d506aa2d4c11b80a30d1e5ccc03e85a51a36333c4da809480fb01f40edc9b51b2e05cc4328bde80fb2f045c28b190b6e20445ef81731a7e01f20eac3231632028c59b89eb01862d4c1b08867219220545e085bb01c22e6c01b930f020607dc465909f1b161a3c1ce8bea83a700245e841d1a85e554ca3686930f2e1a320b9c173178103ae0758bb08397164c0ca842a838f00245c641c1805a2f420dcc68f213a50dc36b41b782d606f20d9cd3d100506c643485c11fbd06b643385bf06ba0f9c8c98e29103e28f45e18b9d17ee1bc459c847908ca2fb20d5cad900122be20b4c915044105162df80550c4a539c99885030c19048e3a495f080cf16dc8f6402d82462084016816917c100b6410806706ae0d5409181350dca330c0a2861305d606ac2c1907b02ce00b45798693139a3424b12805f1ec906ae0d681450c262084033835506461b94661814b170e2ce45e181a90b4a3d9c2ca8c9d173a11bc06b8037020a233c6fd882309462ffc2228693224a15f20a2c821028a20944118b6f0cd62ffa0a2c145001221645d98da920990516410806706ae05140d541ad80ce0d5c41081ab96360024585414590421b946618145170e00245bb4145828a3a620c5c00902bd05e617280c302f215f42bd8edd0a06061602d860c82f3342476f406780ce16440bc8c0b10522db40fe8bd082f3019c2c8814f9042012cc09406782464e347148a8b00861b940a786b923b216942c88123198605e4309907b2abe51b40338825035a2d72033c6130c2e2e1c58d818500cd05e68ec85a51c521b942c881451986062c0b98821170e3a6458d417382e62c620a7c6e50b2204d40a787972aa505ce0bc8b8482cf058c5f08b8718162f0c58d8b6f203240aa0a7caa700da01bc0fc4145824605143728d01029e169406981fd2efe04b4893414f828a1b94680812d0246059c2df80d303fa053a0b3c6e51986048c0a2812d271a059c0b981ab03fa034a0d5c5e7190e06c40d981ab16ee31b44fd41b38bce2c2c636898e8363179c5d981ad98da27f20d5c5e702f220840c2c02d17a65f042bf41799d7a302a0b9c123028a4e34372812d198605ccbbd8c0b1786019c58d4173942a2e1a0b3c6e519860514096881d20a21b946618123028a04b49c6817318162f0c58d85eb065e2ec40b3816320562dba0b9c12d02461924bbd81fd02cf19241728de12065051609181350dca330c0b981450012164442c89b506460d5c8648bd1178a002440085f10bde3df454a8a4b178e2b645858b7716522ecc01b81a901c2041446588cf119223346c18dfb186a25048ae8efb245a22820a2c5e702e61b94661814523b20d5c0bc816716322e140c28c0b1d7a2f020b3c5e702e6051409181990af615dc0618167095a58fc54141859f2a030c82a417982464e320a2c6e51986048c0b985bf0b4a16ec0a28179030a48942dd85bf0ac620845c38b39141e2c6c5ce808b203206a401b8105119230d472e8b6f005a2b0a0d1c037035223344938963020a07ec25290e92196036421f9086830b2c6459b8bdf170a302c5e08b9b287206a4197803701c229bc7fb417982e616942dd86e5024604d42f381790d2607c402f84670afe030c819984d25c105e60f8827d050a3ee49434145826a2a7c0b9813502f2204455385a50b7e1b946618123030a028ca188b19170a302c1978144833320845e94185a9e617820bcc1730b76048c09a86e51986205c18382ff030a45440bc805f24c6097a0c2c3b902e505e63a584fd08cd05ce091814b0012034a0b4c0091789059e37290d90d2653d20a7d1272efd052eace81fd285d04ee71c8b0a82471b9409a88651cfe330c68d88150b8204ec091814b0f3e205c1808305305e059c1c58385031e486a0a5c6d9041e07c414f82850fe504ee24794ad00ee04ea091c6e510ca20542db85c11cfe346c8ca81351986436494387fd02d207f40b981790f421e8c0a581230b1e064c036814f0141052ea6d98290622052c02787d3032219420bcc6d9041e0a7c15582a513763daa0b9c6e50f3e0bec10786d882d31b944328cc302ce1e7c649884f0db218e415583f682cf1b9486c95a682c7491c8959712829f028c0a7815f978e2f443a18bca82a7401c5d9414f978e2e847398b8c82970c447b283b70aae1d2a0a2cb1928722f049658a6f119104ee3d094c8826b1b943478f2f0bc104be37f8d00819b03c42488075287902562d280950af65a042be40958b4a04bc3098c9d012a535c066805d08cd04be8bd85a510360d6c19181350276247c44a814518162f7c58c8b53170a) (ReplayFast.packedGroup 6 0x14a401187fe850b217494982a9290243bc1444253827216bc2e386f705ce05ac069836f246a1d743488361179a205c18490bb088a12e4255806d03d604f41b9838d0e3e0a1442b861304a50dce39c83c9108e21241c185330e4a0e2c1c782850ace25ec4bf8c35140e20dca92434597a20bfc5bb8bc501a62ca45a28b8d058234447ea8e6482731d74173836f027221741128321ad9e3fec7bf42a7879e2e1209cc16b05ce48d4190813910a2213c38f828903222f447fd81eb071904e691a83210c420dbc17382a702720fb4ad083f1001a1ebc4268613068a2fd459b8bc11632241c5cd43458c420d121b8c5e70b010d165d9983f168a20945b28b01115e2c7a18bd75b0b12357cb37413985ce2f447fd836f0eba1a4409c87af109a14a4b368736854f48d42df8317102905ae0ff83470402216c17392350ec61d7434881f3068a171488c816b0502212c1539000868b0dbc0ff83470792080442d82e7256a16ac1a240c18c1203021a2c5c106890dbe173895906d70b9408b4367979a0c265bb8b291ff62db45fa8bdf16320c241e596d086c73fec5d741ff90b60d1c1fa83f303fd0d662a0897d16510d2e1738116868f216c428884f0f620a021a2d3511ff60f3a1a1c68510221a22190c5a521920c5e3568ffe81d703ac5f043078bd6373a182c77d17be2f0427b8b9a827f04fc03642e7844a061e004959c829307ac1c3412b829201b207cc3e31b86210a063c0c70c0a15ea077c0c906ae16fc02280551dda04ac0c380ef028a03e482282e708c64984a9d830e828b051476a40ef82560d5c2df8eed030e03bca7380f886070c9c863430184060c9c8f54211842250a217fc211285507161f68436828b0d5c2d99331028a19f477640edad9a071436680ed0b350bf6a3685770af653f422e908885d7032495242e98dfe0d6c51e886705b616ec11380771f590b8e2d2812e85c317f42db862906da34048cd42dd8b4a432416cc81b05a70d6c439417382e62f7a168c5bf06be45ba167c5c101d10b365c38be121362ce2165c015057502464288da701220fd400641bd837a06de0348525036d0b260de8189831251520ded45502d606f2163c64527d50aee8268bd0856b1ebc3d8800c856334147658b3c855724a463c8d4d124a360c1018e5903be542c24d869e8143028403642a990ba3cca0b5d45500ba05ac9f042a587e20032151c00916510a7e3fa84270fe10a6e4488f48852f16ac18a410d821a165214ac6f91cfd0a36173806c850318dc14042898a62033a142c87300122e82140c639001909f60f5888c84f716dc65a42498b7608ca117cbed044b25640f5c2e900d907a640d88190dfa21ca0edc79b0f3a00320c7c77f0eb21f220b0c42d089a31020a6c2e5071501be172814d18ae01ba0a6c1e905ca01dc12e888d070a0abc90c814d06220c340b081f10492169402f907903fa13820b0c0770b3607c412489bf00be138483c414d85ca223412e838524320fcc039809702c2536c0ed85a5193a18a4256406f85ca01bc185830d305e0e141c5818f029a0032037c1e905ca08bcc17831100da5ccc04b8387044a00340cb81eb00dd089603a822507f108be1c2838b04be063c90c800d044b19149d288110b31053604b816129b605342d2863b287d07a61728fc907620d44c17830d070a08bc1c583e9001a025c0b094db243205342d2859b044a07a213bc84d109e3e840cb800c84eb35746d58caa84e74c9c183857b0a0615f2133c0c702e215ea095c5bf06ae032409542618b7e0d7440d415582aa2a8212fc38b070a063c1fc42598f724cba129cb4516ee2f147558b0a849f2f845c38f49180903062db824f0af60304036425198da01b20e5c5950c62166c0e58594849f4b5ca5a4249850a07c2114c69309f65044114423d9e5e01b211ac85d285d08c61d88116845f0fac1c2422ba8360a9c085c3eb001901be0cb8f8880db01b40374071869a41b4a4e810a80df01c4037800c84531c7436942278dfe16fc0218a50844b352c26f863b0bba05943d5869313e629a40798294843f1a4c904421180122f3207ac21101e901668e585dd2302033c02c85050fd106de0db8682843751b466c42178c8e191400642138df204da106c6fb1b710806978885b2b4207fe0068637274507ee37b8a7708c2188498e84d10cf646720fcccfd0d3507ce4f1884f0a6221420f5c5990b5e12420eac0a303a9076e172814d111a0fe46b041d58ad22e82086d0770219074e0048bc881ab2174ad093a500f34bbc06a400d801a01e20d1c6ff1a3905e62dd807e81ab00247cc407d83d62062017c14b17be05cc06a807d02f21b948ec802f03aa15ea0bcc6bd166e160c5c28b19065e302c1eb8bdf1562299c60188732916441c4408941173610042a0861b0345035606a8355025e56ea06ac1db17be05cc5c28c0b07ae2d4cacc92b510e61bc440d836103a6035449386a901ae554c378823301e103565a98b1907ae25046e48827071e2f445fe817901a9076e0ed8bf522de1bb41af881503a621ca0f7c479282636ca0edc1db03db0d7c7c081eb90361bfc43941db970a2f7c6058b1902e606a4acc81db03ee2f44aa98beb0d7a2d4c5c2832507ae05e406a838f087a519c20489411c6e246c49382f70d52028c06b857d2a22166c07891e7095e018413f824682f3)) (q (ReplayFast.packedGroup 6 0x4262d580210232206c05f868f039612340e3942f0b5618a46c3810f02120d0c8f696bb149e2bba05fc5ab004250bc31480bf0bfa000208cc021023205a4a17411980421b7c000942e81230084a174069ab3a0086165811910b601a4048881906ba0c5437b888106fa07fc1a380210d2207ccad4818880d3216c04881bd00d2046410088810c660c5437b837d0c2600240e98bb280d3080442d809102322064440837d109a21449ce841900d106f608c8091062a1bdc42d888106fa06f40ff834700421a444f195a905020b220dec11901220c5437b885b11020df411c8633050a0f0460c81bc850b024442d94508473216c0488119110200245e4800916ee046404883150df20024594811901220c5437c885b11020df411c8bbb177a3c241608bc12f120f344f042398232024418a86f700122e341de811901220c5437c86f710b622041be86f306e60a543ba82a719f208e44e188b9078908e69108fec836f1e0426b4119850a0464048885b036e1e7c3da87b3058e0626140800d00ea06220dbc1190122216c18a83cb10a20abc0db87a50fb208e400641b790b6024440c8315050a04641bc870906b60b2403a81b687970f2c08c428582320a141e5c2810f620b2a142c1190122216c14282a51032291484988512d5215349ce4285850a07fc165428590b60244142909302321dd400483731ff62e145fa952d166d0f0e157957a8233216c14a81188783214c4f182c8852f1d245e84295909e21341f9828081230244a8d82ca838f31d42ae40918b5600245d980091792170400482cb171a11e42d585c500120f2c1e181c70b5602442e2820106e60f242e0885b001226444968b0b1cba271c9a882951679071e04883730b82171400481c717222f8c58784791c7226447c2892d1cba08045bd41c78b8a170404883c10012071c7c28def0c260a5a1e0c009179200242e285c10b6e02445e6885b0ca6071c14b86130782360c6dd8ffb109a2b645c68ba10eea49fa1e0c00910b617142e081c7052e184c4de84471719071e4c8892d01220dcc2e280091f0a08041e04091812216ac2e085c50012071c4e188b917662f245c684790797054c2c543c5aeb22ef20e3c3c307ea0fcc006885b050221343d28775012217042d595290b8202442d583c307e6216c140884d0eea00240e383c51715071e04883c307e6216c140884d03fe00243ba81c7079633e45f743cb9fda2f221e2cbc919f22eca0e9c00903a62f340a98bcb0b1a2e320e3c5c1038d0b1e42d82c687870d1c16543c196ee397458542c7a90a0a04428409190b602443dd8280850b17043818314836b1e940da411b90b20bec1638284812b1bfc171811b01290efe2d28f6e877b00245e543b980321fc203cced1058e01e21d7c52d0a4e17721d6c63f0c7600321cec6071f290e5e430879f1e650e4e32e865f09da38f21c8c77f0f823c6c824410d8b5e441c2458869021a01041ad916e81d316dc07443838b6e34da1bfc5bb21250df63788cb486f3216c28443778b7e206a1b9cb6d06df56740048ffa86cf343471243639bce55a21acc51b052208fa1a5c97d245e52321a2c5f51e190c8605180a0862f1a7434d81d902c10c2624c8566860b60dcab542df860a302a158c009132d0a5e2c18316842700244e741d18012607a092c3250249050e2f581b2827b0744ace40c38f523aea036c0c300d904e609e806c8183050c03640bd817a01b205dc0bb00d9026604c806c812f025c036408d811a01b2010c7390eba48d40a882e706de04e401080c104261be43b1831510b608041a381ff0b8217141e489e30aba3fec52c421381a6084c5e68ba114962d145e88bc9178a2ddc5d9829705be566c5038a0914162e344bf8f37112a3ad470686190c2a2a545c68aeb15ce3992060c2e717a20b9c01080c101a604e437c836d06de1ce4a1780d506422d14158829706110c86173802117410a5e5bb8e011615030609c86f905ce0a5ca17402182721be4348824901820db42d280f10ffe4a4401040c182724cec3b29235018204e4124836f05ce48d40a8875d0e720c841588bcd178a2ecc5258ad9168a2f445e48a95171a054c5bb8b0b0a820e840d480a9252e32144a089a50bde0f54206914b15cd0c86173813904270d6c109942e84a708bcb0742498df20922011c2e700462f4a0b5c2e717a504e61738023285d0126bfd8c0a80470d2c173816b02720dbc91a81510eba1ce401186f704a603545bb82ff01a62f445e282df140e2824506891b124e258c79b8893212a1ca4668835913062cfc5918f6905820122184cb47161a2de4059877884a7008c09c816b06de0b9c3b287630eba1ce412986f706890b7e6888b4480470dbc011881510ba0b9c0b5813901a61ce434890bb088a2e845e8856712fe281c9da402385ce05ac3ae8691004616cc3ff80d503d60d9a142c217036b24040064023804604e40b5836f05ce1d9491a87630eba1ce434881b5068a094e42e95a105be0a120dac3210b962174ad081b506ba0a9416f843b07e2417c0064023827205ac1b782e70eca1d8c3ae87390d221bdc2e385af0082094c42e95a1026e0b7c14282a500460e3c207884f0f5e5844184844528390c2606983630ace26144bf8921140e406c5a9934916310a9642e95a1109a21443d782a480475684877800d0512) (q (ReplayFast.packedGroup 6 0xb605e857c804720840b94001819a00b40008b55004609a42dd8047170e011437e8c0b07422fb45fb8b3903be4d84b27891d088a353463c8301207600d423784cc808b011c5c3802d04d216ec5f6802317ee2ce40008b55180a0b040224047981600b400082690b7601fc6028023104a5572011cc0b104a0dcc08782ca8003071c1468047170e2fdc016802316720cb4000806f13e2302a037c0d1004600b4023813d000216bc0f482cb04e601ba09ec02d027a00060008bd2828b0324930857d08ba4c9a000c3570002086c0648de524c104f65e18047170e2ce41968bf704062fb4016802317c229ac55a8041163606a40708bd3000216ec6058167027a30140a285350aaa153c99381ad07920c7c4958d7f112a026c3338664835b61041c2838705fa095c0a3800c828b1bf400085bb24ae4cbc267845d00ee55dc1d7852f264e19d412f821928d904f6070832d04060b043a48a5d04ea434c4ee893d03ba1e041a54047808e027e60582cb17a60ac48164047808e302c81697a5029d011e0168b3917ee2c6c06885bb17860d4440d82cb17a6027c309804704da0ec40e8409f840603841999024805b2ce45ce802d027a2c6c0a28b55013e05ae165869315e656720a2c2cb02d62e7459c813d163600b45e1802317da051404f8b3903be04f458d833f173a00dc01686e5043e07dc11188fd186a08020a2cc0b17c230144128373028a259c81f810f17ed05163a481df136e1a7204fc09f17ed04f60168b3904d216fc0778b55028a302c06f81df035a2e1c1d09361123a31e4b2784450aee04f45fb82032b2d06b62df835d10ce20620a2c2cb04d203bc605960f06d20334b32810f8d2607fa016c02d18150116101832703be0c0c890402dac1e011401685b31046043c5ff4045808a00b41168bb1028a2d5459c83270b662e745fb9127019a2fb4aae821103be0c0c0d688ff137a2e1c180903b0742126cb27422d8ac609a20e3c1c7059500b6016814a826b2f846e98c0481bf094c165402d805a03360b582ca805b169401680cd292a166c0ca943d026903360168b3916360ccc5ce80370046037c06693110c062f4a08cc5a51eea0efc07e40cd88de16945f08b9d1636111428184a31f2a25a46fd80a3019a22ec4d38103020e035c0d48599170e184c7ba8ec51809037e2d285e726223e548e580cd05961a4cb6696f917a500b6025802d0bce2bea025c5a5292a166c0ca8118805b2ce458d83330b4a2e7401b802317c211bc0168c050a8212944b48dfb1176269c233857d0146040c06b80df0b3100b62378b3917da16940168b5500960d847ba903b03fb0c0c4de404b8b4a476469a91ef01f900b66058b3916360ccc01183bf005a2fdc4f8932700de4942011cb3900462e740258c05029603a45fb81fd01de2c6c05f809e83fb008c5ce8b39009630140a580e917ee302c4328b5504f61bc45f681df045a2f0c23c81fd20762e1c4de8d8b26c108b659c8b55009630140a5827b0de22fb40ef80e917ee16dc4328023173a2064191822d163603f401b844504063e1a116c14b009630140748bf704f61bc45f68b3903be008c5ce85b7181621948458b8707420c0cb2788ff137a0c0424d903a80970b2c025825283fb2e7484589071635027e4838bc28097302c01187bf0e921a5c1658b9d205a50bc0fe85fd2ede0884034844523962f0c34d97a1135e0034653825d15821dd43d68cf917ed008e0258023013e21a443282a716aa50bc000806d00cd07ee196840c813f170404f8b551b1a193437e8023013e2d5402585c118162ce45fb820317da30145c3832d04ea0734365881901a2060e1728273021b01b4188409f8c9a1bf4602802317da012c59c8c0b045a0a8a011c04b00460b2a025c5c10096027c440404b96722fb40dc81df05da0b3c3758c0b0ca62be455a804b064e0a9c1b98383214a04341cd8caf17622c6c5e18ced18b2245c070818307ba379c55b8ad283730b2c3498b552c622bcc1b9409f90d22e1c2e0822f16aa07ecaec8b1b0dd606e4237848b178603842c58991125a397404f422f98160dbc025c2cf0596012c43482a70d2e08ba153cb87180a302c59c8f8f17d9012e1bf804a8547302c17682cb2cca008e01186910dee36e40684285980a399c5f042698096583a127c82317a108e61518b38840345b45e141ff83d61ffa0f9c351026d01561ab85bf00aa0baa0e9c4c117e9072e1278b9c838f1a4c11e41bd837a22342ef85e30a5200320dec14718e106263e487cf04d20a447a74169b086137430181638256178a091c1eb056d0426426884f07e6085a04cd12703fa0dca034c0690b5603b404c81230cd2181c3048c9d23fe0422091c5ab0042499cb998d87285d026603485ab01324f642cd8635024650f41ce4099a19202642d591f08133432403480cd0d9a02643ff41238b564f642cd8635023350f4084c4670af903b6076806d24cd03b62d5860708ce01b42be40698b5603b46b6835707a201a499894e7019219f433486072a1a47bca4a406980d207f404840ed8232042407686ed017d042643483e681db042417f802101da0dcc0b1959910522e1c5f68b5502462ce2076c5ab021204640768708823316ac0108d3906da567408c8c0b1dea043caa04119804216ac08482ff06da567441083692aba58bc087c6932d99) (ReplayFast.packedGroup 6 0xbb40008095180a05742a0849f1816111417b838f07362dbc5e9803f0afe45ec06dc1eb0379034606885630b76283c5ce858317ee2c6c194800106b6125c23c85cb0e26245c4af82f905ea0e3c0ae886705b60ba406d843482bb028c5f08c050a82127c2228bd3007e15fa06dc2af044d026643195a110c6026497887af00190266427884d07de0a0204aca3d0dfe0d6c16d85bf0b763172041c009152901f640189ef1a0644dc798919124ed00fe0238009012a026403e85bf180a2fb46058749007e38dc34d8445005900fe004804717da02546028001013201f4168862516aa16fc60587490bfa2f84a3682650596179c0d589a513c2281c6889813170e096c16a803f1786100c5ce8e670eea2b04016403f970e2fdc5f08c05000208542f38ab50b0600fc5ce8541039500fe381803f010601dc12c407d80120254602804717da026460587490bfa2f84a3682650c06000410a85e7156a06ac58d815d17ee01f41fe835b01b62f0c0e38b9d0b763f720e5c65d0f921f3c30c878106b253aa0e3c5411fca11e43c0877f1d66186411f890f058639944f0898b1c71036e00480010356179c0238095013251b430185fd02ba01f41ad85a51fc21674025863b092101f65f68c0516362f84605856300022e1c43980db141e2f0c16e8399009601f48f7835501f9036e0d4832f0e9209940008ab501c20f845b78c8716aa344406d9297190a281c50480af0a7214fc1ea8e37124e3cdc956415d80122c6c04a8c05008e2fb404c8c0b0e9217f45f080010bce1bb40ae8b8710e606a473f837f16aa2e742a0929682bb002400082cb01321bb4605946d06b60b545458043038e093204ac0950133002404c4095801217f45f08c0b000202542dd8a3d170e07a4191835f06aa2c6c5aa81a903962f0cace800928da07ac10083c91f7a0fe464280d70596057464e4201a8da37d492192191939072e04a85bb00120004a3685fd03d20d7c1aa8a3d170e302c5aa83a117c22c6c2c183e1039600a20f4c009000216ec37f881a83c31bfc31280430d71025600485fd0002011c04a8bc317c251b46058237170e0784191835f06aa2c6c5aa83e101c206a464281cb96de0f240f581ca83c300240008237170e0b5c60586ff06ee2c6c02183e1049a2dbc14181d12aa5072e0959242838f0a0c0e89812835b08dc00040478012011a0aac6dd003103660a38c68813f1ba400c406f800a0ff46048c0517c22be45358c0b01be1d24b5c89ef1b06340c0378bb101d6050c73d882506ce09bc2b48623097501be602800501be5ae44fa8f3713de34ec6c18c0b0e9230241fe8be115f229ac0378b9d0a82027c5aa813d29fe4ae47318188813f302c60280df0e920014b5c89f51e6e30240378b9d17c239944f789f71afe360c04f8c0518161d24a7f869b1cc6111422494e71636604c0e68af9156a0ec41728dd906220c8c1a680a3167208746c0810701b2069400b409f9816301406f8749000a5ae44fa8f37181201bc5ce828517c23994148854113de34ec4fb88951afe27b461a8d8307fa2ad45e194ff0d361114bcc85e71d9a20dc33281ad157e18640aa406f9816301406f80052d7227bc4fb8d7f13da30d46c18c0900de027c3a494ff0d3611146798b1b035b07345e1902d07620b946ec831106460d340518b390402038472f409f9816168ca7f81cd205a060c6ec406f800a037cb5c89f7112a35fc4f68de713ea27bc5f08c0b180a1d2469d8b55027a360c6048e7b03be2ce4aa9809f00de2f0a09ec3a90be220da037ca6b15f21d242b184971cf6078410a882516de2f4c79b83fd156a1a6c0d6883705e60bbc03784e921ca124c09e861906b20a44a75406f839a085424b85631e6e0ff457c8a6b156a22940c4889b12a200f422c8c9f0c26186432c826d20ea041c16a91bf163601bcaac41ad8bde22940c489510caa28920b3cd03232104f64018ce70f9d01fe5f6804785ce554a002c0df180a01fc5ce813d18162e1c6048be1100627bc4fa89f713f2340c69d8f371afe2254449882516de2f4c0b380051cf6344441b954f039a2d541c783a505ca011c5d897850ad1011e172844515f229ac55a8cf306162c6c188832303523a9c05186650c262afc08084e904da060402f8ae72d1500162228b87100627e444989f7112a35fc4f68de713ea3cdc4f78d83173a302c5f08af914d62ad42f380eb0bd617c42f781ad16aa5ddc1d0804724ca22941c4889b11822544051803d08b2160400285a301722f0c0d48dc91f6e10348ad8ae6835b17bc2f885eb0bce11145ce8af914d633cc58d91b50afe0d240d48bc301463bec08388a51136254401e845912fa195464f41679b6e302209ec07f18163014b0d8c0b0e922fb43488739173a302409e8bb101d62f4c0b3911d0d65059e3708018827b302c3a48bed0e72457c6dc801917a501fe06f8c0917c2301440189f7112a27b46f389f51bf63cdc4f78d8b1a76125c6058b870d2e1d244128bd31cca0a141668b6f08261114005844908a653fc03f82bf0e920a4c2a08af914d62ad419e83a11a220e240ec85e70be2028c45088a50b0221dc44d9211011e2c6c01c85a7094a2f0c28c85890c322b9a03fc1cd092e2e1c5f08b5505ca4ce458d81a9039604d42f3861304a101be3778bf6808f1d2494c404582da028201ac5fd1595))))) (q (q (q (ReplayFast.packedGroup 6 0x6b60388f4e8357020c0388ae68347020ca70419180e2020c61d418d810601c4824418780e20eaa0b5c08300e2507a0b4c07101064ab20aec08300e21d5a00bc08300e2005a0aac07124a905060418071222904fe0389156826b020c550412f810601c48944129810641d2093c08310ed049604180711839040e0418071116103e60388083047d03ae04180711109038e0418071114d0196041807100c9037e038888681b701c445440d980e22292066c0711881032e03888a08157020c0388ff4812b064414440518e02131a00ec01d04620d3c14680ca803b0d3c028801d0b6202ecada812880a300740c381af015602541d68050812b0b941d8809481570b941d88487001a0256095888c80a316c42ca401d812a0074055834f019a0024068800901a62e846ac80a306e60ec402840d186d2045a066c009069e06ec431811707620712055c5bd01920344a4e845d0af90076a17801d04360eec068401da85e007404a800f069e03ec06680ab2022020c038849707fa201c4fb889513da379c61a8cf513de340c6c182ed01be5a8c6ab882118925decaaf8b3726da17a42f6836301f2039407180b70ad6327c06c823f154225344b988a10cc6116c0ee8ef30a89036617280d90a163edc006819b01b5038e0418071117a230411f88df2271037ebbd8d5905ca4d8a066c00b18150076a17959d037600742e180df001e0254c0180cd293a038c006854d0d0a179c1a7829901d6028c6ac900e81d70b941898129305e06341c540e3a93a567417280d881bf00741a781bb0b860334a4e80db2b390076315862f001a037c00e8c0b10522db41d883e904ba409a06fc8210015036e1f49027053a10ca068c28d2ae5025619a8094819b154c2ff8684819702ec1864095801e2cdc0078b290012208459c4083812a020a062c3b105ca15b4a4182168107020c55a409590422ac2045c13f014101ce039825e80ff043c37680e30d261ea436a86d300121ffc82e822928221cc402f938080fb17cc841401380e2004c8e1803c804b01c40098025188501c6c1e81aa80b70c94642405982720182026c0c92672079ca55403f90420002005d02d2a9e50bc005803f00fa084c02696ba807f50bc300803e809b0ecc0e8400b809a2ec4893942f2a9e40b41fe800118122ad457c8be100de03ac3df805900b6011c5f688031e6227bc0058d03037e15a4051807f05ca01c45aa407f800201bca17807d042618442aa807f03b60fac0a396911b3101fe3fa87f1053e107c095838680fb1374a4081d100c1016e1fe954f285e449c0268bb117c2000403780eb00b23024798844500b61a440aa86b280b701340758bb1000230245f0880313de340c2b480a31e62553c816942f00ba0ed402d83fd224e01bc02c87bf156a2be45f6800b00e22d5417294013086036411581db0a9e59f2038c80313de360c3ab869d10623dca02cc001181229ac55a8af90e720b9c4518bed02a239ec798814308ae09bc1d581d900f901364cf942e807f05041da80da8063040c0bb810680530d346ec4001829600040188c0b007e3014165824917da1d2401481b1170e013419282ed0b8250bc8f68221014611140fc8126809b000401880290b82359c5aa40318062052a01fc0290b6e342c000403197a601fc01482210bfa16dc34b91cb042648fa014c001005200c401f86ed22de0b4c40a403f81be2f4c0188c0518161d245fb8059178601340148be1007e15dc2bd84450d3626dc6bf89671e6a2e7405e8001009a00a4381857b01462f0c5f08b1b01362e1c1ad881a80b30134018802900020b7437c870317a600fc3078576806300c4026c029009a0002018d55317a600040148a3d170e2f8401f857b014600c45b7923f09ba02f458d81a9024a2d54065806106aa07a40f040318052000451e803103da2c6a018c03f005215ec0008029147a2e1c19780fb014600fc6058be1025e2d548bd82510742178c0938d8b03fe24fc3678f5c80532f840a585bf163600c45c380290ac6283c165869318160f840ff8b6e806300a40dc8059056600a4000835b0dda302c0a581ad180a16ec5ce85bf00862c6c2b18a0f17c20bb40668bed00621d2473281f713c2249c070832906390166014814b035a0b2c349800106b61bb460585bb0b7e010c58d8563141e1694126824b039a07dc070807116aa0ca418e89251b16209417c8b6f17a6028c01f857f101e0162038c16b0053052c2dd85bf00860004045835b00520b6c0d182e9055a089a014c08b07fa052c2b18a0f0b762e745fb84790b7e010c58d8be1000208545358af9180a0b2c2a08c0b00522d542538bed0e922f4c01f80710c26494c7598989131a17bc2f88d831e6e06246ae40718bba0a3426e80708117052c2df808b00522d52045cbe1029616fc58d8b8703522fdc2dd8b9d0ac6283c0008c0b17a600fc04582cb07c202a45b789a5190e526c30981348117302c00086ff029616ec2df804306aa1ae45f08563141e2c6c5c38bd3007e169416583e116de526c0b490351ac900a65fb8b1b0ac616942dd808b141e2e7438989a1127a245c464895f005203440628b86805311e458d832917c20bb4000821514d62ad457c81cd012a2e1c0d4809b1c8638d48a582f3005210341e983d500ca30744898c41058a14ec1bd8f48812b11e458d832917c2) (ReplayFast.packedGroup 6 0x17bc2f8819910ba04b45bb8bcd035202a42a08749134a27848a58e6513d206aa01fc03f17a1010e03f8bc900862ecc0158201010f3af410c800080ff00ac0218bb3004e07fc5e3813b179a0154000885d17a22ddc2f785f107420cec0d48bb301f6292c0a9805b07a60f5403f894113c2103415f81ab02521dfc8f9407f9c6e23344c59265020a3d4c0124055805607bc02b835b1d7a2dda021c0270bce4c447ca8bd1088a028c0aa81ff178e1d24410869b000226e442e892116ee0cec043403f904201fc000402b81222f12013c1ff004e2e840218b45007e0af46448b8d161601545e6802b0dda2f2404d8bc5004216dc034800110322ecc3be835b19f2045463d409b80561bb45e48027174200fc15e8b8d00aa194c04d8b7706b634cc0588bb28137009c5d0803f19122c2c15e8b8d00561bb45e48055179a010c5a281ff06763d240d489a5119a029404d8bb2814b1bb464482bd0b4a03f40c281468137194c058402b804e2e8401f82bd171a07fc5e38055179a32245858043168a085452590c9102a205c5d985b706460d6c5e28b7702a63af47a48001134a38dc4668927131602a404d89c71c56485418e8bc9014a0f24516802b17961cec77c4055804e2e8401f8c8916161bfc11b8bd1219220545bb8bb30b6e06645e283e1036a184c74c403f82762f4402a8bc5004200fa02ac0271742010c5a2805517921bb41048a0b112a2f3432980af16ee0d6c42e80571a6a41ec76240af8ca601540598bc880ab2f340ff8bc70e92010c5a280271742200452588210002008442e8bc516ee0e846888a071412282c5068d3b1c6e246c7608f37112a224c9328d5d0d3607b40ec844500aa2e347be805726020c8c585808724223724057816107aa063c0924055979a07fc5e38821000200845e28a4b1e92015458591490059015e4008b8d1efa3f7202ac7490372398c67c81a1034e03340db4043804e2e840ff8bc706aa1e3c5c6805700860b8c0768d3517a22f345e28821000221745bb80d51e922c2c02a94e70192597c11d85030c1a05c418940d5934a268c71b8d3b1aba4c4c7fd81cd071e608a021c057027602445d98bd100ae010c5bb885d007d010e5e680431792015c059c3fd10e601fe03f904c8087009c5d0878f171a2f142a0805706aa07fc5e38a4b08f207bc000885d17a22ddc3a48eb310463f9430c8bcb0eea06dc021881b01662c2c02a80c904764cdc18994f305ca099c13c40b38e9206a414d81b9057e360c69d8e6326260e94066404383fe2f1c02b802717421e3c5c681ef00022f443a4885d16ee0d5452585bf101a2c2c02181a9053606e41598d832716093202bc02717421e3c5c683551a66015c40c8fa717662f242db80b197a207fc5e38bc5179a07bc00084790e923acc7428e2e804f07fc5e380b1161602445e281371fb62e3406a8b45004e3e9c76a8bc901662f3206ac15f16ee50b400081ff178e02c458581371fb62e3422a8bd101aa2ecc2b3897b1bce209441183731796084c2b640d582be2ddca16800101aa0b2a0afc0b1161604dc7ed8b8d17a207fc5e3815f0b66364c108415f97a20e84a16800103fe2f1c0588b0b026e3f6c5c684551766159c4bd897f1bce281c9898d11104a2f340af81b5042701fc30981e082ab2f3442c803e826f04dc5e6813b90b207e209bcbd101222f140588b0b03fe2f1c3a48ec72d062e32059ceff176502c65e880b3168a0d540ff8bc704262e343818d670b8216bc5e28bb3007e04dc0968b77179a086c5e48a850e9206a45258619016226944f08a070cca07b4989926b074a04a2058c6150c321d2407d8a4b1c6e25fc4c58ec10d361a74c168569089e029c05881af0276075caf78154843700fc10cc07f0595084e0598b4504262f34096942e842707fc5928bc684232c945e640b3816607fc5e38213171a3d5c10c8b7717a225fc50381ff178e08441d086ff26262f3210cc1ff178e02cc1098b8d1eae26046338237179a3d345e8421397a21c0c0598569042326144bf8921140e082411b900d16ed08260ff8bc7179a1d244108d1100022ddc1ad8136840308d45bb41ff8596089408b41f9a85a00020dac37305f606d442641f59e3a2eca0d9cf7d174105ae4838bb281cf07d46af40e5866230544f789f513da27e46c18c79186a224c18d831902d6039407382092416049407588e513b61e4c3a48e7927e22bdc0e593f282933fec0a4838f036503fe07f80f0830b140c8f7804a828f3e5405189cb01e101ce1018c6120260f24337800080bf017c0c2404586a653b201ac81510ca26d4017402397362f04bf78cf91b82461200ac25b235900160a380450bbe00d40f597ed24860fac00481f910e2005412d807304fe013c0c985e50ffe028434987270ae202f400c87f30b32008c00241f9828e01142ef97ed001207ac92183eb006a064c00080a10ae202f4410802e808b00540f58197032a37d48c08147070e490c26e804500c107b63c088e683d33adc0aa86c083cf0c0c49241e19792357c5c641db873e1da2093c1270195062607c80ca80e301c40c4408380e2020c1c841d1810601c41c941b7810601c40db41cb80e2020c18b416180e2020c0b041c780e2020c8a04081810601c404041c580e2020c778402b810601c401541bf80e2531a0dcc0710106152a0d7c0710609)) (q (ReplayFast.packedGroup 6 0x25e201bc0230dca012c661803716a5012e01180e90dca00b402180350b4a05ca01bc07f17d6077c0168b190666008c372886702f243245cd8bc1006e038402a8d288047010c6058023104e20a45fe810f16d9008e021942f0086302c01197cf0b76012c03382bd0e060b62033c043181601fc01197cf0b762fac5fa81d3166e019c5a981fd1cd1019e59b804b0086302c03f80232f9e16ec5fa81d3005a2c640178333040639a44e2892d26ca2db4172806d08d9012e02181d3181601fc01197cf00960884222806700da20a4135404b80ce00b40218c0b0f1e06c4381917b170a01241708d1f2a4a184c4939040804701fc5f58bf50086074c0168b19092e012c625806904425fbc2228023166e3dec11085b70e72405c1208d012455012e021849717ea194c04385a5005a300c2a0807f181602442f38603009611bc6d989c3112a1974309859c805b16fc04a9683262e021401087ff155e00b204acb370b7e01fc5f580431816026c5fa8203012a422c4338c031b5a26f45e8862506062d4a04ac09b012a010c60580a501de1bf477a40a5970a2cdc5fa82030086302c03f8beb16a617e494186fd05562e6a04dc0431816550408795ae812b0ddc1ab8b5300fe16fc191804304c2012459b8beb012a2fd40f38c60812b0ddc1ab85bf0086098419180951806449c5b68bd1018e0b2c10f88a31462083a04ac07f008601243df81cf2a82043c2fc408785be300a042c1eb0086566203fc043181620a45b68827044a2ff203cc043029501ce00483f304ba459c39984f90c19016e3618ae327e5015e05680b5024d01560fb821f0595010e004802080830d3c463403f8682077c68a402b804242fa013c295285d00865e8942f0042009c5a2803f022d009e08b82cb285e00840158bcd004e2ca40ff8bc706d20aa43d4814117910086a17802b00422f345e28027165207fc5bb82c1022e0154585804111e229348e98b45071e0f241728387070a60bc188806d29b5010608b802b179a07fc5e38749285e00840138b29128224fc71b897f246e34ec34e8b45039a0b940208ba101a620dcbc38568808300ac5e6802716522ddc160942f00422f140ff8bc70e92250c79b8e65171a25f429a89411c6e1a6c2229237168a24fc69d898b00aa010408b88011efa010c264883708de179c32a858726222eca02ac0551282009c5948b7700562f340ff8bc70e9250bc010805513c225f45e282c11cca2e3402b865b106607ea02ac055022e00ac5e681ff178e1d240138b291c6e48dc34e8b45039a0b941ab8c1280ab00ac5e6802716522ddc16081ff178e50bc0108bc51742034c02d80551719016e3a48e6508aa45344ef4055a85e0084069805712fe015202bcb7700562f340ff8bc70e9250bc0108bc5004e2ca45258a071a222d143fb81a317910156a17802101a6045c0158bcd03fe2f1c3a48027165238dc91b869d168a0734172835703aa0c3a021c2e5071e1a740e6810c807f0d4442e80211a5a15b40628095055100ae1658027165200ac5a2803f16ee0ce40ff8bc703be2f44a1788590f3237bc41283731f4209dc29194c926c21b9448b8bc9186a01ca01fcbd1285e00fc5e58f3d06dd00fe0158b45004e2ca401f8b0b067e07fc5e381df17a250bc04289af1372329c4908caf06e60e5c1548e6b179100fe0ff8bc723262e34a1792071742115401080d3004e2ca4015929d168900aea178859004207fc5e381c1179200ac0f986fd171a00fc58592071daa2e840698bb319ae31540c58613054900fea17802b03e61bf45c681c11792009c594816b285e00ac42c807880572ddc0218373007e1bf45c681c117922f44a17885900422f140138b29005615cc58584791daa2eca021c03f0dfa2e340e08bc9285e21640138b2906d23e840da8613042e07d201fc1c117922f44a17885900422f140138b291002348440a8b0b00560dcc0da811b0c262ecc0fa8a85036500aea3b8f90804f00ac01380d30042053c5e8402b805607e401f8b0b262e1bfc5e681ff178e0b445e4835f00ae009c2f38bd10e92010c7178e67176627844d99310808700fc58593170dfe2f340ff8bc719122f443a480270be217bc42e8b7706be015c2a082d117925a0c2f3821514961e043bf804300b62ecc23c80550c3203e40d588971cca00e42e4405b9f2a5ccc07840558a8211e43318ad7094a068401c889b0205010e0ff8bc70e92292c4d289a71c6e262c79b869b1cca11140d593112fca2eca01fc02b007e0af45c680431792016c1aa8fa71a662f345d9854100aa000403f80870eea3b845e8884d0c26026c5bb81a901cd026e1f6836e810f38bc5e6407f83fe0a5c5e3405b83fe2d145e3803f057a2e340218bc9005603ec01385e7042a292c02d8bcd0a8202445d9871300fe26bc4ee89171192257c6868f35088a46dc1948a4905f2069434c807080ff06a42a0832901f6401c38989af134224f446492651a1a452c3318a2b1c86041430c802480b7010c5e4832903fe2f1c01f82bd171a00ac07d80270dfe08dc5e890c916ee17bc2f88bb302a606a4389805b135e268449e88c907a60f5477d914b004a0412021c03f00561bb46a290c916ee021c5d9403f80862d143c780fb004e179c01f807f1766024607f8f9480ff07fc5e38043168a0d5402b803f179200ac0138a4b17a2) (q (ReplayFast.packedGroup 6 0xec0318021179e0cc40268b77171a06ec1d89845100622745e640638042016c5e7403b80422f3c01d805b866a2ca201dc021003e2f3c01d8bc706622ddc7e38ffa809b00845e78331066e2ddc0078b0a807700845e78331178a008401d8ba1179e200c4f78d0301a6007c1768b77009a050c73d914d04de021a026c01f06461d245e682db1ff650bc1d883ed10c210d201dc021003e2f3c198833716ee2c2cbd28116806f0cdc585402b80420cc45e7402586622dda00fc021179e0cac5a2400380422f3c1988a4b0e9200dc00f8017100a319c79b8c79000e081c4f789ed0d361a7475b86c51a7630d40eb831907aa06dc4a780252626019c68680030ac6126422c4025874a0ffc06684e90f9d000e3a48021179e00dc79b897d16521f3c0128c670d3a075c77c8031168a001c00181cd18f2063c4108bd3149600ac4f68c35104a2d7c1728331063a0c6406b817f07fe06bc03385f126722f146958152806f00846ef8bce804b00845e78031168a00942f38d0d0be617bc6338ba1178a27d473a978f161500c63a4833d03b239e2012c021179e009466d9312804b1d2401287cf13c235d401540258e9200845e7840507fe20144f789ed1b0630d4012401780422f3c3a48c1513de360c00f869d13ea3cdc63c818f0d3646fc4f68c351a760cc4525803712fa1f3c15f80311a1a4c4c688801307fe2d140f18017063623a458580dd01f100c63a48c1513de360c34e89f5237e31e479b8d3b066200ec4198043009600c40ce403b8e924c4c68883a5037d00de0108bcf0e9230544f78d83003e1a744fa8f3718f2063c34d91bf13da30d469d8331149613a401b931324d634441d281bf019a31841ea8124806f1d240108bcf182a27bc6c1801f0d3613a434e89f5237e27e44498c791e6e0cc44198043009623944798031168a016c03387c50ac6103401b865b0bed00c660a89f51e6e1d2463c818f13da30d44f78d83066249941c4815b02d1007e0108bcf182a27d479b89ef1a76360c52583310e92007c57187cb23e60ae434e869b006213a45a283a107123444021819102b604a409f40318f7e00845e78749104a2d7c5e48c1513ea3cdc00f87cb00760ae4571803113da30d44f78d8306620ff434e904d285e1ea4026403b80422f3c60a89ed186a27bc6c1833107fa3be4012869d20260f240ec8bd310462d145e582e50d261ea401d401f979200845e78c1513de360c3a4801f0ef62f2c34980630d3a076411e8b4480c700845e78c1513ea3cdc3a4801f0a221f3c15f8a4b104a1e0c5e9877b1796018c3ba8031179227b461a89ef1a76360c5af833107fa1efc34e869b009a2d141d083891a2206440ad8d0d027e00d432983c910ea28b2026c69305da0b940f188e911c6082c18c83c90077215c7e88a2d04ba0a0443a403180422f3c60a89f51e6e1d24748897d0a22007e0108bcf1046208400f40259df20c6200fcc1513f2224c4f68c3513ea3cdc4f78d8306621d244c18795038a276c00f83d511f6102c18c82c11df2082a00bc1cd004220945af82e507fa0e3c01d8ba1009a3b6a009c021179e39ec0e6801307422d141ca8b5f07460e945e28021179e0e3c525880313de27d44fb8d831a063cdc63c91bf1afe22540c780251742034c7a684570076113c2b480cd1616029c44c81250692005c41d402585ca292c18583110646028c0648b0b0352041c08080dd025200946868664802720845e98021179e0e3c5bb8013168a200ca7f89ef13da07341378d03186a00c40438ffb00532c2c0108bcf16ee0cdc17280291a5a0c4459492a325d21dd47858c5302a5021e5258ba101a6115c412856902b2061a018c1cd071e00ec0208ba0802700845e78e7b10422f4c5bb839b16be0fb40108bcf178a188c5d092b916520e9c1d48a4b05de0bcc40289ef13ea27dc4fc8f3718f246fc6bf8895031e021c04887cf1cca13a40948b8d002605d441981492f0604e404b94f900622c2a048cd8325720b0c0d687c5121e244468680f903960524098809302ee060433040878f9646f40d640858e92028c17982f1100a27bc6c18d3b0d3620dc222837080fb1bec1194027804e3fea03cc02102f900ee07d82ed04de00845e78a4b0e92200c4f789f51a0611c479b8d4d171a01f400e807916ee0e9406580cd13a6226401d80851d2225f47518823104214448eb82030f29021603e826f01be230c0df8003016e20cc2b4407f80422f3c03f8b4505e620cc6ac407f96ee09bc0108bcf100a27bc2388b8d1a06292c176801d16160d1403e8825030d01e66c18021179e0cac19b8331168a2c2c5bb801d1f4501a604c904c80cf20bc0108bcf100a27bc4128b5f13ea3cdc0f68c791b062e842fa85f31496458482680430096033457182bf0efe1f3c07c89730a863d3479d8bc680971af40db81250f921434088404393f2224c4f68c3507aa007c2044027a85e413442f8799004d00de1d28156806b0cc44f78d8b05ee27e444989ed186a23dc2cb8dc901b2023c8cb402f8f62085a016c0651225008e03c807f008600b40118037006a2e6c02585a5017e0244033802e806b008c01685bb02f21bf401a40678b4a219c08c81851029012e01b8bf5005a2c645e0804b120e2cda025c023005a010c11b86ff006a16dc0b94037809600dc59b404b804608dc025405581d6) (ReplayFast.packedGroup 6 0x201c4f78d8b05ee028c4fc889313da379c6918ffb144e38d45e381a926ce2c2c8d98bb302460782014c003178a004c2f785f10bd6034c2f3800716ee0e8400f8021179e201c4f78d8b05ee028c4fc889313da379c6918a4b117a032c71a81a9161602e48d9914f1765006e0018bc5002617bc2f88021179e007c0038b77100e27e444989ed186a0e846918a4b0cae1034a698e3507ca0f540c4401380422f3c00f8003178a001c5bb880713ee22544f68c3513ea31e44f78d3b0742348c176942f104641344108a4b1a221ce4138801b005200b45c6803b007a3e640098613008601045e48fc501860f24293928f03ee3c0a020c12101c601944cd89d90c4e33e43c9874f0105004e00d82ed000e2ddc0108bcf00062f1400f880713de34ec6888739005200b45c6803b0742348c1388d8b05ee27dc44a89ed186a208c4108a4b217a46e40e88ecd02ba0484009403d80360bb40038b7700422f3c0018bc5003e201c4f78d3b1a221ce4014802d171a00ec1d08d8b05ee27dc44a89ed1bce340ca1788231ff620846298bb3007a184c85e91b90cba161c6af8309002500f6a178ffb18a62ecc1fa817513da30d44fa8c7910464134410801f000e2ddc00180211f8a214c5e4887502421efc03281c319f100ee0108bcf003e000c5e2880713ee2254a178ffb0a1614dc006865d18a618545d9401b800e2ddc1d0801f00422f3c0018bc51a46201c4f78d3b1a2209c44fc889313ee22544fa8c791b1650bc82687750f521e6415a8bc9179a05d43a4924d02221b0c00d851701f223a410181e4805b001c5bb83a1003e00845e78003178a348c40389ef1a76344413887391b160bdc4fc889313da30d468182ed285e3fec5258029005a0f241fa94d303b6101c6e48f9903420f94947912d0a16006c09780f9214100b6176800716ee00845e78003003e201c4f78d3b1a221ce4014942f209a00b45d9821700a500b6826800716ee00845e78003178a007c40389ef1a76344424b83a11a4609c46c582f713ee22544f68de7005a50ba01cc65d0b0e14340e8402d80a6213c30988750cba161c3df84ed04c500a6a17904d1ff6001c03b825d07e635bc399843d09c1004e0108bcf00062f140038b77067a201c4f78d8b0e7235d45e583a101a22d7c5e98a4b17921ea40618a3109a64d8401a804304e20f241e980db019a014c427812513b2184c10b88750a6e2ecc3df84750f221472003cbd1104a001c5e48bd116be043c826400797a23feca178007179a3cf415d40078042000c00f8bcf00522d141fe8bc5100a27bc4fa89f71a063cdc44a80131742034c0b380070a7e019c32e86650efe1e040bd83070269001e0108bcf00062f140148b4500262e8401c801f100a27bc68180d31046059c4fa8c791a9a27b41b48a4b000e036c594890b005a15a42b382f314ca0954459807b00ad00b65258021179e000c5e28039003e20144f78167019a340c89b89f7112a27d463c8d8b0d7a4dc40a182f5005a071c21f811080730e9c3a88142800f00845e78029168a007c001880513de2f140098ba110462f2c3118bc70d2250bc1f680d31a06159c2b48307042a059c4fb889513ea31e46fd8f371b161af41fe8a4b01b2226c4768039000e015c0f2843f05ea07ac088838f070e0e143ba803b027248d4397400781b225440668007040a116c0d68931233e0634732402d8efe0632009c029168a00845e7801f000620144f78d3b13ee22540208215209a016402d87810efe35fc4fa8c791e6e0ff45e28069074e20c44198013178e00f429f87cf0cca1974161817b005900f610a8003003e2f1452580d9019a06b444d804b1cca00f45c6819f00fa16f45854013803e00845e78003100a27bc6c1801280d300a45a28021179e007c001880513de34ec4fb88950082085402c805b0ac627b46f389f51e6e362c6c183fd178a292c65c82f5014601a441b85e70bde01c42a08655171a4d9c5e392650d36021406c85a312a228945d940698efe00845e7801f000620144fb8895178a292c3a78751105e03340c6405b8042000c00f8bcf178a04f42f883a90f8201ca02cc041042a41340108bcf00522d1400f8003100a27dc44a89ed186a27d479b89ef1b1634ec1fe8bc500b2019c034805b027a17c41d487c700e7311c65c4069874e1272033c53f2351016e00f8a4b07ca06b202cc003178a1f2c8cf87390e922e345e38691041901061b48b2900422f3c00f880513da30d41fe820306320c740bf80ab25d100a602d8bcd0052045a009c0130d3500a602c8bc917a200845e7801f100e27b461a89ef1b06093c5e583fd07623cec5e388211aba019c5e981cd174201040144067803e00845e78003178a1d246ae807f0285016e02d942e80c7053439981391145016e1278bcb1e7a045a02cc24f17960dac62b4031a9de2c2a013c1091092085c12e807322ce33ea012c82515e62d7a001cbd1004e00945bb8bd101a22d7c4118bcb000608945e34027804e2f3200bc25d0d223f42001c021179e000c00b8031168901361578045832e14c4006403b84ba096c060800d09b6016201bc01f00f100ae1f4810a804b50bc0348bd0803f00845e7805b003e00ec0128ba100562ddc0108bcf066e2c2c06494ab07760112012c117003e00845e78063006e2f1c7e38024806f00845e78037003e)))) (q (q (ReplayFast.packedGroup 6 0x47f2002c001001256740f5801509ba137c393872b0e3a0e341c595a900560f0c026838f264e003400282430bbe179c05080a3002e20845a99117175d005e0049653000d00562f28001001256740f580150a62058c2f396bb28da01341c6838704ba0eb4b2880330142028c010882100162ec46b18b871ab202ec1a48b1a802b490c15780450bc9003e004959d02560024ace81eb001e01740b8816f111a610404580152aee0032007c001001256740f585e7180e004c5c2800f09be352c2f28bc10c2618ac5ef8ea71632005c05080d70b1222e41988d8e802f02f4010400f8002004c5c2808d0012003cace81eb180e299c006828b04ba09f400b838d071e013c62793271b3a0a841988a310d222d4c43c85f9100e348c5fa81d300322fac0ec80f5008633c40408b9a801f0004004959d03d6006c451812b0026003c006825d1462513400c82a10fe61fd433d8870803756740b88165111a003c00640138012567400980150392178c01584dd03d6615a00ac00101ae0024ace8c070bce005401583eb09be352c00780f70bca2f0460186130c563ce45ef832b1d9a2d4c00e8b9a802b0004004959d03d6035c6038c23071a615c5a9825d09f2179430983ad17820cac79c40138012567400f80130046006a009d46d0026180c00a40238002028c2f38c0701122eba00dc00900365672010c001175e301c0518088803f0004004959d180e178c26e81eb014206f4051838f29024c9c5c28c7f16a5006e0f580a0801f0004a17959d181654fc3df8c0714ce142c3cd8c4509be02740e4800f17d617945e085e7166e184c3158bdf100627bc4f689f71b06340c6f388950b12197406b801b01e65ed455581510e722ebc73d8dc706ce0774012401b8002301c3fe80a1014615a401f8baf00da2d4a007c001180e302ca9f959d285e027426f85e50c56148c3098bc1188a072400787fd0d262fd400f880313da379c2c48e8701ae2c6405080bd147e006a007c001181654fca178c072b3a01dc04e84df0bca18ac5ef80750c262f046228beb039203ccbda8133155605c439c8baf03d661040108d6501ae03dc7eb8f3913120cac6c18b531b8e003c5cd4021a85e302ca9f81c901e605bc050401f8002301c5e0955f1865006e000809f08de5fbc02884cb014204742e640178a0e13e439940018002000a009c02b0392137c301946d0bca520412d804d07161ff472b4001801200044108022802305c41e3400780023022001cbd100262f247fd8011168a0b94a17904d003e00845e78003178a001c5bb8a4b0036005c3ba8799056a2f3443a83f5100a21444f789f513da27dc4fc8613005e234469d8f3718f2379c44a889317660e3c41b8ae3249a00e200bc01b00262f247fd8011168a0b94a17904d003e00845e78003178a001c5bb801702ea314c1fa8bb300a6213c403861311a221d44f689f7264e1efc61a8de7112a13946af85870cba11fc2a2812100a9006e7fd8011168a413400185e701a620bc01b89ef1e76360c0368ea9178d005e0098bc9285e3fec00f8021179e000c5e2800716ee292c00b8bcd10ea2014084884f109a27b44fb89f917660f243098c35112a224c96f865f0cba4fc40d381210251005e7fd8011168a50bc826800716ee000c5e28021179e005c5d0801b1f320fcc42b8613019e3a9c013803080373fec0088b45209a01b479d942f00ee006c30982171766001c5bb8003178a00845e78ea71616004c01b89f7112a27b46f38011168a3fec172865f033607842de8cd92266051402f81f1030500960668e488037142c0108bcf000e2ddc0098bc900222d148268ffb1e762f1c01b89ed186a0b94a1788231042007c52594b707920c6c07280d71766167c050852706ea0e040314017802e006c0064017800e2ddc0018bc5003e00845e7880713ee22544f78d3b1a0635647fd8011168a0b94a17904d14960fcc00b8857178e184c9359085011a46e4753806b01b1006e285801b1766001c5bb8003178a007c0108bcf100e27dc44a92df13da30d44fa8c790f7e004c5e488231042048403289d90f26004c5e48a4b011a07a200dc01f00422f3c40389ed186a27bc6818011168a50bc8268ffb0c8a52dc1e4831b01ae3cec2cf8bc7090e3e72009d04d0d2600440128b44802350bc8268ffb003e00845e78003178a001c5bb8a4b0742201c69189ef13da07346c58de705ee028c00985e701a617ac2f885ef0022142c00d8029006a0f240298a2d0c2621d401680d9118200ec6298bb3229e3a1c05c403b8d260034067825d14624aec2bf90e70d5500a600880030026034c2f3800716ee0e8400f8021179e2f1440389ef1b160bdc05189f7112a27b46f389f518f22f2466280291766144428d8663035246cc585402997920044001801301a6179c0038b770742007c0108bcf100e27bc6c582f7014627b46f389f518f233140888bb308ee047c5c6401b8022004c4178021179e007c0018bc5100e27d479b942f209a1dd43cc93f5179900460108bcf003e001c5bb880713f2224c1d0801b0052004420694d3051e010c07c40119496000c5e280130bde17c400d802d01b2230401485eb000e2ddc1d0801f00422f3c40389ef1b160bdc4fc889313da30d40d081a901f202e4008808f063900b6001801301a6179c0038b770742007c0108bcf178a) (ReplayFast.packedGroup 3 0x1840b680a101ae0654006825d071a0f24354892d13f258e200bc001039200244108b55170e001c0f5825b248609fc14182870e620f24adf8d9d0d2600645fb96c104720e24122824701460d9408980a080230024009882116aa567400d8015000e0e3c0f58011002e490c05183c90142201406b8f628037002400540158012004c4108007002a002cbbb40158012004c41080072b3a0ec41988b86802700046038013170a0cc400080090026301c002959d03d6005499384dd286a058c5d785e70bca003c6ac8195064100565c28b530012012400a8001180e0024ace81eb0142035c66986a8802b00045a98c07071e)) (q (ReplayFast.packedGroup 2 0x1bc5d88b8717da1efc4018f3113de27dc22a84571a0634ec44a856924d6028c0508193001a142c26f8cbb1c9500460008005001256740098821003600441db932709ba058c02796bb09fe04cc438806f0d260ee2008c0092b3a00140098821003610f400a801100020724128800910422d545c381eb002e) (q (ReplayFast.packedGroup 1 0xe2c12d81bd000e003c410800b0001001e0cb81930bca5524050400180020024ace81eb00220e2c12d81bd2d762a6ca3685e7070e09f44108007008e) (ReplayFast.packedGroup 0 0x165800300125674ab380092b3a07ac0028011070e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h64 h81 h91 h97 h105 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3052,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z905,Z3873,Z905,Z905⟩,⟨Z1590,Z4162,Z1590,Z1590⟩,Z2359⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3322,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z3951,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1768,Z2481⟩,⟨⟨(R Z550 u44 44),Z3510,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1297,Z4018,Z1297,Z1297⟩,(R u70 Z1947 70),Z2692⟩,⟨⟨(R u7 Z704 7),Z3712,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1468,Z4098,Z1468,Z1468⟩,(R Z2169 u122 122),Z2813⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u61 (R u57 Z3106 57) 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z973 u52 52),Z3898,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1623,Z2401⟩,⟨⟨(R Z417 u105 105),Z3372,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1144 71),Z3967,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1821 u44 44),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z570,Z3570,Z570,Z570⟩,⟨(R (R u27 (R Z1348 u25 25) 27) u59 59),Z4035,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R (R u27 (R Z1348 u25 25) 27) u59 59)⟩,(R u71 Z1991 71),Z2732⟩,⟨⟨Z749,Z3758,Z749,Z749⟩,⟨Z1494,(R Z4114 u45 45),Z1494,Z1494⟩,Z2250,Z2838⟩⟩,⟨⟨⟨Z188,Z3231,Z188,Z188⟩,⟨Z997,Z3916,Z997,Z997⟩,(R u1 Z1647 1),Z2422⟩,⟨⟨Z454,Z3415,Z454,Z454⟩,⟨Z1181,Z3983,Z1181,Z1181⟩,Z1841,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z616,Z3616,Z616,Z616⟩,⟨Z1390,Z4052,Z1390,Z1390⟩,Z2028,Z2757⟩,⟨⟨Z789,Z3789,Z789,Z789⟩,⟨(R Z1530 u126 126),(R Z4130 u126 126),(R Z1530 u126 126),(R Z1530 u126 126)⟩,Z2266,Z2862⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3299,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z1053 u69 69) u81 81),Z3932,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1733,(R Z2459 u64 64)⟩,⟨⟨(R u27 Z484 27),Z3472,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1213,Z4001,Z1213,Z1213⟩,(R (R Z1900 u69 69) u97 97),Z2676⟩,⟨⟨(R u70 Z664 70),Z3653,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1422 u91 91),Z4082,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2063,Z2783⟩,⟨⟨Z863,Z3828,Z863,Z863⟩,⟨(R u27 Z1547 27),Z4146,(R u27 Z1547 27),(R u27 Z1547 27)⟩,(R Z2326 u125 125),Z2895⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z916 27),Z3877,(R u27 Z916 27),(R u27 Z916 27)⟩,⟨(R Z1610 u64 64),Z4166,(R Z1610 u64 64),(R Z1610 u64 64)⟩,Z2368⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3328,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z3955,Z1105,Z1105⟩,Z1778,Z2485⟩,⟨⟨Z556,Z3519,Z556,Z556⟩,⟨Z1312,Z4022,Z1312,Z1312⟩,Z1952,Z2696⟩,⟨⟨(R u71 Z720 71),Z3718,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1478 u125 125),Z4102,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2818⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u61 (R u57 Z3118 57) 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z978,Z3902,Z978,Z978⟩,Z1629,Z2409⟩,⟨⟨Z427,Z3378,Z427,Z427⟩,⟨(R u71 Z1152 71),Z3971,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1826,Z2571⟩,⟨⟨Z576,Z3577,Z576,Z576⟩,⟨(R u27 Z1378 27),(R Z4039 u45 45),(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u71 Z1999 71),Z2739⟩,⟨⟨Z758,Z3762,Z758,Z758⟩,⟨Z1500,Z4118,Z1500,Z1500⟩,Z2254,Z2843⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3247,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1001,Z3920,Z1001,Z1001⟩,Z1696,Z2429⟩,⟨⟨Z463,Z3432,Z463,Z463⟩,⟨Z1190,Z3989,Z1190,Z1190⟩,Z1847,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z625,Z3620,Z625,Z625⟩,⟨Z1394,Z4056,Z1394,Z1394⟩,Z2038,Z2764⟩,⟨⟨(R u1 Z804 1),Z3805,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1534,(R Z4134 u45 45),Z1534,Z1534⟩,Z2270,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3309,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1069 6),(R Z3936 u126 126),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1743 u97 97),Z2464⟩,⟨⟨Z496,Z3488,Z496,Z496⟩,⟨(R u121 Z1261 121),Z4005,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1918 6),Z2680⟩,⟨⟨(R u70 Z673 70),Z3660,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1428,Z4086,Z1428,Z1428⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2792⟩,⟨⟨Z884,Z3832,Z884,Z884⟩,⟨Z1562,Z4150,Z1562,Z1562⟩,Z2340,Z2901⟩⟩⟩,⟨⟨⟨⟨Z35,Z3097,Z35,Z35⟩,⟨(R (R Z948 u81 81) u91 91),Z3881,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1615,(R Z2381 u126 126)⟩,⟨⟨(R u1 Z379 1),Z3337,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z3959,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1795 u97 97),(R u121 Z2519 121)⟩,⟨⟨Z560,Z3546,Z560,Z560⟩,⟨(R Z1320 u122 122),Z4026,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1968 7),Z2700⟩,⟨⟨(R u71 Z727 71),Z3724,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1482,Z4106,Z1482,Z1482⟩,Z2203,Z2828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u61 Z3167 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,Z3906,Z986,Z986⟩,Z1633,Z2413⟩,⟨⟨Z434,Z3385,Z434,Z434⟩,⟨Z1158,(R Z3975 u126 126),Z1158,Z1158⟩,Z1830,Z2583⟩,⟨⟨Z580,Z3598,Z580,Z580⟩,⟨(R u27 Z1382 27),Z4043,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u71 Z2004 71),(R Z2748 u125 125)⟩,⟨⟨Z772,Z3776,Z772,Z772⟩,⟨Z1508,Z4122,Z1508,Z1508⟩,Z2258,Z2847⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3260 u123 123) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1011,Z3924,Z1011,Z1011⟩,Z1704,Z2434⟩,⟨⟨Z471,Z3437,Z471,Z471⟩,⟨Z1196,Z3993,Z1196,Z1196⟩,Z1851,Z2639⟩,⟨⟨Z633,Z3635,Z633,Z633⟩,⟨Z1414,Z4060,Z1414,Z1414⟩,Z2045,Z2768⟩,⟨⟨Z847,Z3817,Z847,Z847⟩,⟨Z1538,(R (R Z4138 u45 45) u126 126),Z1538,Z1538⟩,Z2274,Z2886⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3313 u126 126),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1076 6),Z3941,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1748,Z2468⟩,⟨⟨Z513,Z3496,Z513,Z513⟩,⟨Z1283,Z4009,Z1283,Z1283⟩,(R u6 Z1924 6),Z2684⟩,⟨⟨(R u70 Z679 70),Z3683,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1455,Z4090,Z1455,Z1455⟩,Z2156,(R Z2804 u126 126)⟩,⟨⟨(R Z894 u81 81),Z3860,(R Z894 u81 81),(R Z894 u81 81)⟩,⟨Z1570,Z4154,Z1570,Z1570⟩,Z2345,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3101 u122 122) u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z954,Z3886,Z954,Z954⟩,Z1619,Z2389⟩,⟨⟨(R u65 Z402 65),Z3352,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1130 7),Z3963,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1800,Z2560⟩,⟨⟨Z564,Z3564,Z564,Z564⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),(R Z4030 u126 126),(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩,(R u7 Z1977 7),(R Z2723 u49 49)⟩,⟨⟨Z735,Z3752,Z735,Z735⟩,⟨Z1487,Z4110,Z1487,Z1487⟩,(R (R Z2219 u105 105) u123 123),Z2834⟩⟩,⟨⟨⟨Z162,Z3211,Z162,Z162⟩,⟨Z992,Z3912,Z992,Z992⟩,Z1637,Z2418⟩,⟨⟨Z443,Z3401,Z443,Z443⟩,⟨Z1172,Z3979,Z1172,Z1172⟩,Z1836,(R Z2592 u122 122)⟩,⟨⟨Z609,Z3611,Z609,Z609⟩,⟨Z1386,Z4047,Z1386,Z1386⟩,Z2019,Z2753⟩,⟨⟨Z781,Z3783,Z781,Z781⟩,⟨Z1513,Z4126,Z1513,Z1513⟩,Z2262,Z2856⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3295,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1034,Z3928,Z1034,Z1034⟩,Z1715,Z2444⟩,⟨⟨(R u27 Z477 27),Z3446,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1204,(R Z3997 u45 45),Z1204,Z1204⟩,Z1880,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3645,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1418,Z4078,Z1418,Z1418⟩,Z2054,Z2777⟩,⟨⟨Z854,Z3824,Z854,Z854⟩,⟨Z1543,Z4142,Z1543,Z1543⟩,Z2311,Z2891⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3318,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z3945,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,Z2474⟩,⟨⟨(R Z526 u91 91),Z3505,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4013,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u70 Z1940 70),Z2688⟩,⟨⟨(R u7 Z694 7),Z3696,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1460,Z4094,Z1460,Z1460⟩,(R Z2165 u105 105),Z2808⟩,⟨⟨Z899,Z3864,Z899,Z899⟩,⟨(R Z1585 u91 91),Z4158,(R Z1585 u91 91),(R Z1585 u91 91)⟩,(R Z2353 u45 45),Z2910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z907 27),Z3874,(R u27 Z907 27),(R u27 Z907 27)⟩,⟨Z1595,(R Z4163 u126 126),Z1595,Z1595⟩,Z2360⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3323,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z3952,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1769,Z2482⟩,⟨⟨(R Z551 u44 44),Z3512,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1298,Z4019,Z1298,Z1298⟩,(R u70 Z1949 70),Z2693⟩,⟨⟨(R u7 Z706 7),Z3713,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1471,Z4099,Z1471,Z1471⟩,Z2170,Z2814⟩⟩,⟨⟨⟨Z88,(R u61 (R u57 Z3110 57) 61),Z88,Z88⟩,⟨(R Z975 u52 52),Z3899,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1626,(R Z2404 u45 45)⟩,⟨⟨Z421,Z3373,Z421,Z421⟩,⟨(R u71 Z1146 71),Z3968,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z572,Z3572,Z572,Z572⟩,⟨Z1375,Z4036,Z1375,Z1375⟩,(R u71 Z1993 71),Z2733⟩,⟨⟨Z751,Z3759,Z751,Z751⟩,⟨Z1496,Z4115,Z1496,Z1496⟩,Z2251,Z2839⟩⟩,⟨⟨⟨Z189,(R (R Z3236 u59 59) u64 64),Z189,Z189⟩,⟨Z998,Z3917,Z998,Z998⟩,(R (R Z1661 u41 41) u49 49),Z2424⟩,⟨⟨Z457,Z3417,Z457,Z457⟩,⟨Z1184,Z3984,Z1184,Z1184⟩,Z1842,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z618,Z3617,Z618,Z618⟩,⟨Z1391,Z4053,Z1391,Z1391⟩,Z2033,Z2758⟩,⟨⟨Z790,Z3791,Z790,Z790⟩,⟨(R Z1531 u126 126),Z4131,(R Z1531 u126 126),(R Z1531 u126 126)⟩,Z2267,Z2863⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3300,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1056 u69 69) u81 81),Z3933,(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,Z1736,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z487,Z3477,Z487,Z487⟩,⟨Z1214,Z4002,Z1214,Z1214⟩,(R (R Z1901 u69 69) u97 97),Z2677⟩,⟨⟨(R u70 Z667 70),Z3654,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1423 u91 91),Z4083,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2117,Z2785⟩,⟨⟨Z866,Z3829,Z866,Z866⟩,⟨(R u27 Z1552 27),Z4147,(R u27 Z1552 27),(R u27 Z1552 27)⟩,(R (R Z2327 u105 105) u125 125),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z3878,Z921,Z921⟩,⟨(R Z1612 u64 64),(R Z4167 u126 126),(R Z1612 u64 64),(R Z1612 u64 64)⟩,Z2377⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3331,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z3956,Z1110,Z1110⟩,Z1780,Z2486⟩,⟨⟨Z557,Z3524,Z557,Z557⟩,⟨(R Z1317 u122 122),(R Z4023 u45 45),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1958,Z2697⟩,⟨⟨(R u71 Z721 71),Z3719,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1479 u125 125),Z4103,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2819⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u61 (R u57 Z3123 57) 61),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z979,Z3903,Z979,Z979⟩,Z1630,Z2410⟩,⟨⟨Z428,Z3380,Z428,Z428⟩,⟨(R u71 Z1153 71),Z3972,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1827,Z2573⟩,⟨⟨Z577,Z3578,Z577,Z577⟩,⟨(R u27 Z1379 27),Z4040,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u71 Z2000 71),Z2742⟩,⟨⟨Z760,Z3763,Z760,Z760⟩,⟨Z1502,Z4119,Z1502,Z1502⟩,Z2255,Z2844⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3257,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1002,(R Z3921 u45 45),Z1002,Z1002⟩,Z1698,Z2430⟩,⟨⟨Z466,Z3433,Z466,Z466⟩,⟨Z1191,Z3990,Z1191,Z1191⟩,Z1848,Z2621⟩,⟨⟨(R Z627 u69 69),Z3629,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1395,Z4057,Z1395,Z1395⟩,Z2040,Z2765⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3810,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R u27 Z1535 27),(R Z4135 u45 45),(R u27 Z1535 27),(R u27 Z1535 27)⟩,Z2271,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3310,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1071 6),Z3937,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1744 u97 97),Z2465⟩,⟨⟨Z501,Z3489,Z501,Z501⟩,⟨(R (R Z1263 u81 81) u91 91),Z4006,(R (R Z1263 u81 81) u91 91),(R (R Z1263 u81 81) u91 91)⟩,(R u6 Z1920 6),Z2681⟩,⟨⟨(R u70 Z674 70),Z3661,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u61 Z1432 61),Z4087,(R u61 Z1432 61),(R u61 Z1432 61)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z2800 u126 126)⟩,⟨⟨Z886,Z3854,Z886,Z886⟩,⟨Z1563,(R Z4151 u126 126),Z1563,Z1563⟩,Z2341,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3098,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z950 u81 81) u91 91),Z3883,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1616,Z2382⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3339,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u7 Z1122 7),Z3960,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1796 u97 97),(R u121 Z2525 121)⟩,⟨⟨Z561,Z3550,Z561,Z561⟩,⟨(R Z1321 u122 122),Z4027,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1971 7),(R u61 Z2702 61)⟩,⟨⟨(R u71 Z729 71),Z3743,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1483,Z4107,Z1483,Z1483⟩,Z2214,Z2830⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u61 Z3168 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z987,Z3907,Z987,Z987⟩,Z1634,Z2414⟩,⟨⟨Z437,Z3386,Z437,Z437⟩,⟨Z1163,(R Z3976 u126 126),Z1163,Z1163⟩,Z1833,(R Z2588 u122 122)⟩,⟨⟨Z586,Z3602,Z586,Z586⟩,⟨(R u27 Z1383 27),Z4044,(R u27 Z1383 27),(R u27 Z1383 27)⟩,Z2005,(R Z2750 u125 125)⟩,⟨⟨Z775,Z3778,Z775,Z775⟩,⟨Z1509,(R Z4123 u45 45),Z1509,Z1509⟩,Z2259,Z2849⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3261 u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1025 u5 5),Z3925,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1705,Z2435⟩,⟨⟨Z472,Z3439,Z472,Z472⟩,⟨Z1198,Z3994,Z1198,Z1198⟩,Z1852,(R Z2641 u123 123)⟩,⟨⟨(R u6 Z644 6),Z3641,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1415,(R Z4061 u126 126),Z1415,Z1415⟩,Z2048,Z2770⟩,⟨⟨Z849,Z3818,Z849,Z849⟩,⟨(R u27 Z1539 27),(R Z4139 u45 45),(R u27 Z1539 27),(R u27 Z1539 27)⟩,Z2275,Z2887⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3314 u126 126),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z3942,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1749,Z2470⟩,⟨⟨(R Z521 u91 91),Z3498,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1286,Z4010,Z1286,Z1286⟩,(R u6 Z1925 6),Z2685⟩,⟨⟨Z682,Z3689,Z682,Z682⟩,⟨Z1456,Z4091,Z1456,Z1456⟩,Z2158,(R Z2805 u126 126)⟩,⟨⟨(R Z895 u81 81),Z3861,(R Z895 u81 81),(R Z895 u81 81)⟩,⟨Z1575,Z4155,Z1575,Z1575⟩,Z2346,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3102 u122 122) u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z957,Z3895,Z957,Z957⟩,Z1620,Z2390⟩,⟨⟨(R u65 Z405 65),Z3353,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1132,Z3964,Z1132,Z1132⟩,Z1803,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z566,Z3566,Z566,Z566⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),Z4031,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩,(R u7 Z1978 7),Z2727⟩,⟨⟨Z739,Z3754,Z739,Z739⟩,⟨Z1488,(R Z4111 u126 126),Z1488,Z1488⟩,(R (R Z2220 u105 105) u123 123),Z2835⟩⟩,⟨⟨⟨Z163,(R u61 Z3225 61),Z163,Z163⟩,⟨Z993,Z3913,Z993,Z993⟩,Z1638,Z2419⟩,⟨⟨Z450,Z3410,Z450,Z450⟩,⟨Z1174,Z3980,Z1174,Z1174⟩,Z1837,(R Z2593 u122 122)⟩,⟨⟨Z610,Z3613,Z610,Z610⟩,⟨Z1387,Z4049,Z1387,Z1387⟩,Z2022,Z2754⟩,⟨⟨Z784,Z3784,Z784,Z784⟩,⟨Z1518,Z4127,Z1518,Z1518⟩,Z2263,Z2857⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3296,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,Z3929,Z1039,Z1039⟩,Z1716,Z2450⟩,⟨⟨Z478,Z3469,Z478,Z478⟩,⟨Z1207,(R Z3998 u45 45),Z1207,Z1207⟩,Z1881,(R Z2646 u123 123)⟩,⟨⟨(R u6 Z651 6),Z3647,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1419,Z4079,Z1419,Z1419⟩,Z2059,Z2778⟩,⟨⟨Z856,Z3825,Z856,Z856⟩,⟨Z1544,Z4143,Z1544,Z1544⟩,Z2317,Z2892⟩⟩,⟨⟨⟨Z315,Z3319,Z315,Z315⟩,⟨(R u70 Z1093 70),Z3946,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1757,Z2475⟩,⟨⟨Z527,Z3506,Z527,Z527⟩,⟨(R (R Z1294 u25 25) u58 58),Z4014,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u70 Z1941 70),Z2689⟩,⟨⟨(R u7 Z695 7),Z3707,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1462,Z4095,Z1462,Z1462⟩,(R (R Z2166 u105 105) u122 122),Z2809⟩,⟨⟨(R u27 Z900 27),Z3866,(R u27 Z900 27),(R u27 Z900 27)⟩,⟨(R Z1586 u91 91),Z4159,(R Z1586 u91 91),(R Z1586 u91 91)⟩,(R Z2354 u45 45),Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z911,Z3875,Z911,Z911⟩,⟨Z1598,Z4164,Z1598,Z1598⟩,Z2362⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3324,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z3953,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1772,Z2483⟩,⟨⟨(R Z552 u44 44),Z3514,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1306,Z4020,Z1306,Z1306⟩,(R u70 Z1950 70),Z2694⟩,⟨⟨(R u71 Z714 71),Z3715,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1476 u125 125),(R Z4100 u126 126),(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2188,Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u61 (R u57 Z3112 57) 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z976 u52 52),Z3900,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1627,(R Z2406 u45 45)⟩,⟨⟨Z424,Z3375,Z424,Z424⟩,⟨(R u71 Z1148 71),Z3969,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1824 u44 44) u52 52),Z2568⟩,⟨⟨Z574,Z3574,Z574,Z574⟩,⟨(R u27 Z1376 27),Z4037,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u71 Z1994 71),Z2736⟩,⟨⟨Z752,Z3760,Z752,Z752⟩,⟨Z1497,Z4116,Z1497,Z1497⟩,Z2252,Z2840⟩⟩,⟨⟨⟨Z190,Z3245,Z190,Z190⟩,⟨Z999,Z3918,Z999,Z999⟩,Z1693,Z2425⟩,⟨⟨Z459,Z3424,Z459,Z459⟩,⟨Z1186,Z3987,Z1186,Z1186⟩,Z1845,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z619,Z3618,Z619,Z619⟩,⟨Z1392,(R Z4054 u45 45),Z1392,Z1392⟩,Z2034,Z2759⟩,⟨⟨Z791,Z3792,Z791,Z791⟩,⟨(R Z1532 u126 126),(R Z4132 u45 45),(R Z1532 u126 126),(R Z1532 u126 126)⟩,Z2268,Z2869⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3307,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z3934,Z1057,Z1057⟩,(R Z1741 u97 97),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u27 Z490 27),Z3479,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u121 Z1249 121),Z4003,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1905,Z2678⟩,⟨⟨(R u70 Z668 70),Z3656,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1424 u91 91),Z4084,(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2135,Z2786⟩,⟨⟨Z868,Z3830,Z868,Z868⟩,⟨(R u27 Z1553 27),Z4148,(R u27 Z1553 27),(R u27 Z1553 27)⟩,(R (R Z2328 u105 105) u125 125),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3095,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,Z3879,Z931,Z931⟩,(R Z1613 u64 64),(R Z2379 u126 126)⟩,⟨⟨Z368,Z3333,Z368,Z368⟩,⟨(R u7 Z1116 7),Z3957,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1789,Z2487⟩,⟨⟨Z558,Z3539,Z558,Z558⟩,⟨(R Z1318 u122 122),Z4024,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1965 7),Z2698⟩,⟨⟨(R u71 Z723 71),Z3721,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1480 u125 125),(R Z4104 u45 45),(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R Z2195 u44 44) u59 59),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u61 (R Z3129 u45 45) 61),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z981,Z3904,Z981,Z981⟩,Z1631,Z2411⟩,⟨⟨Z431,Z3382,Z431,Z431⟩,⟨(R u71 Z1155 71),Z3973,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1828,Z2579⟩,⟨⟨Z578,Z3579,Z578,Z578⟩,⟨(R u27 Z1380 27),Z4041,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u71 Z2002 71),Z2745⟩,⟨⟨Z761,Z3764,Z761,Z761⟩,⟨Z1505,Z4120,Z1505,Z1505⟩,Z2256,Z2845⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3258 u123 123) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,(R Z3922 u45 45),Z1003,Z1003⟩,Z1699,Z2431⟩,⟨⟨Z468,Z3434,Z468,Z468⟩,⟨Z1193,Z3991,Z1193,Z1193⟩,Z1849,Z2623⟩,⟨⟨(R Z628 u69 69),Z3632,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1412,Z4058,Z1412,Z1412⟩,Z2042,Z2766⟩,⟨⟨Z845,Z3811,Z845,Z845⟩,⟨Z1536,(R Z4136 u45 45),Z1536,Z1536⟩,Z2272,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3311 u126 126),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1073 6),Z3938,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1745,Z2466⟩,⟨⟨Z504,Z3491,Z504,Z504⟩,⟨Z1269,Z4007,Z1269,Z1269⟩,(R u6 Z1921 6),Z2682⟩,⟨⟨(R u70 Z676 70),Z3663,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u61 Z1443 61),(R Z4088 u126 126),(R u61 Z1443 61),(R u61 Z1443 61)⟩,(R (R Z2143 u44 44) u58 58),(R Z2801 u126 126)⟩,⟨⟨Z889,Z3858,Z889,Z889⟩,⟨Z1564,Z4152,Z1564,Z1564⟩,Z2342,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3099 u122 122) u123 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z951,Z3884,Z951,Z951⟩,Z1617,Z2387⟩,⟨⟨(R u65 Z396 65),Z3341,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),(R Z3961 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1798 u97 97),(R (R Z2537 u81 81) u97 97)⟩,⟨⟨Z562,Z3551,Z562,Z562⟩,⟨(R u27 Z1330 27),Z4028,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u7 Z1973 7),(R u61 Z2709 61)⟩,⟨⟨(R u71 Z730 71),Z3746,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1485,Z4108,Z1485,Z1485⟩,(R (R Z2217 u105 105) u123 123),Z2832⟩⟩,⟨⟨⟨Z141,Z3178,Z141,Z141⟩,⟨Z989,Z3908,Z989,Z989⟩,Z1635,Z2415⟩,⟨⟨Z440,Z3388,Z440,Z440⟩,⟨Z1168,Z3977,Z1168,Z1168⟩,Z1834,(R Z2589 u122 122)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3608,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u27 Z1384 27),Z4045,(R u27 Z1384 27),(R u27 Z1384 27)⟩,Z2011,(R Z2751 u125 125)⟩,⟨⟨Z777,Z3780,Z777,Z777⟩,⟨Z1510,Z4124,Z1510,Z1510⟩,Z2260,Z2850⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3262 u123 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1028 u5 5),Z3926,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1707,Z2437⟩,⟨⟨Z473,Z3441,Z473,Z473⟩,⟨Z1200,Z3995,Z1200,Z1200⟩,(R (R Z1874 u5 5) u45 45),(R Z2642 u123 123)⟩,⟨⟨(R u6 Z647 6),Z3642,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1416,Z4062,Z1416,Z1416⟩,Z2049,Z2771⟩,⟨⟨Z850,Z3820,Z850,Z850⟩,⟨(R u27 Z1540 27),Z4140,(R u27 Z1540 27),(R u27 Z1540 27)⟩,Z2304,Z2888⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3316 u126 126),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z3943,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1751,Z2472⟩,⟨⟨(R Z524 u91 91),Z3500,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4011 u126 126),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u70 Z1935 70),Z2686⟩,⟨⟨Z686,Z3690,Z686,Z686⟩,⟨Z1457,Z4092,Z1457,Z1457⟩,Z2161,Z2806⟩,⟨⟨(R Z896 u81 81),Z3862,(R Z896 u81 81),(R Z896 u81 81)⟩,⟨Z1576,(R Z4156 u126 126),Z1576,Z1576⟩,Z2348,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3103 u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z963,Z3896,Z963,Z963⟩,Z1621,Z2392⟩,⟨⟨(R u65 Z408 65),Z3355,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1139 71),Z3965,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1806,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z568,Z3568,Z568,Z568⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),Z4032,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩,Z1979,Z2729⟩,⟨⟨Z745,Z3756,Z745,Z745⟩,⟨Z1492,Z4112,Z1492,Z1492⟩,(R Z2221 u123 123),Z2836⟩⟩,⟨⟨⟨Z164,(R u61 Z3226 61),Z164,Z164⟩,⟨Z994,Z3914,Z994,Z994⟩,Z1639,Z2420⟩,⟨⟨Z451,Z3412,Z451,Z451⟩,⟨Z1176,Z3981,Z1176,Z1176⟩,Z1839,Z2594⟩,⟨⟨Z612,Z3614,Z612,Z612⟩,⟨Z1388,Z4050,Z1388,Z1388⟩,Z2023,Z2755⟩,⟨⟨Z786,Z3786,Z786,Z786⟩,⟨Z1519,Z4128,Z1519,Z1519⟩,Z2264,Z2858⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3297,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z3930,Z1045,Z1045⟩,Z1730,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u27 Z480 27),Z3470,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1210,Z3999,Z1210,Z1210⟩,Z1886,Z2674⟩,⟨⟨(R u6 Z653 6),Z3651,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1420,Z4080,Z1420,Z1420⟩,Z2060,Z2780⟩,⟨⟨Z858,Z3826,Z858,Z858⟩,⟨(R u27 Z1545 27),Z4144,(R u27 Z1545 27),(R u27 Z1545 27)⟩,(R (R Z2323 u105 105) u125 125),Z2893⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3320,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z3947,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1760,Z2477⟩,⟨⟨Z528,Z3508,Z528,Z528⟩,⟨(R Z1295 u58 58),Z4015,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1944 70),Z2690⟩,⟨⟨(R u7 Z697 7),Z3708,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1465,Z4096,Z1465,Z1465⟩,(R (R Z2167 u105 105) u122 122),Z2811⟩,⟨⟨Z902,Z3868,Z902,Z902⟩,⟨Z1587,(R Z4160 u126 126),Z1587,Z1587⟩,Z2356,(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z913 27),Z3876,(R u27 Z913 27),(R u27 Z913 27)⟩,⟨(R Z1609 u64 64),(R Z4165 u126 126),(R Z1609 u64 64),(R Z1609 u64 64)⟩,Z2366⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3327,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z3954,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1777,Z2484⟩,⟨⟨(R Z553 u44 44),Z3515,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1307,Z4021,Z1307,Z1307⟩,(R u70 Z1951 70),Z2695⟩,⟨⟨(R u71 Z717 71),Z3716,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1477 u125 125),Z4101,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u61 (R u57 Z3116 57) 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z977 u52 52),Z3901,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1628,(R Z2408 u45 45)⟩,⟨⟨Z425,Z3376,Z425,Z425⟩,⟨(R u71 Z1150 71),Z3970,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1825 u44 44) u52 52),Z2570⟩,⟨⟨Z575,Z3575,Z575,Z575⟩,⟨(R u27 Z1377 27),Z4038,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u71 Z1997 71),Z2738⟩,⟨⟨Z755,Z3761,Z755,Z755⟩,⟨Z1499,Z4117,Z1499,Z1499⟩,Z2253,Z2841⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3246,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1000,Z3919,Z1000,Z1000⟩,Z1695,Z2427⟩,⟨⟨Z460,Z3427,Z460,Z460⟩,⟨Z1187,Z3988,Z1187,Z1187⟩,Z1846,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z622,Z3619,Z622,Z622⟩,⟨Z1393,Z4055,Z1393,Z1393⟩,Z2035,Z2760⟩,⟨⟨(R u1 Z795 1),Z3803,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1533 u126 126),(R Z4133 u45 45),(R Z1533 u126 126),(R Z1533 u126 126)⟩,Z2269,Z2875⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3308,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),(R Z3935 u126 126),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1742 u97 97),Z2462⟩,⟨⟨(R u27 Z493 27),Z3486,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u121 Z1252 121),Z4004,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1912 6),Z2679⟩,⟨⟨(R u70 Z670 70),Z3658,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1426 u91 91),Z4085,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2791⟩,⟨⟨Z882,Z3831,Z882,Z882⟩,⟨Z1558,Z4149,Z1558,Z1558⟩,Z2329,Z2898⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3096,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R Z945 u81 81) u91 91),Z3880,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1614,(R Z2380 u126 126)⟩,⟨⟨(R u1 Z370 1),Z3335,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1118 7),Z3958,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1794 u97 97),(R u121 Z2516 121)⟩,⟨⟨Z559,Z3545,Z559,Z559⟩,⟨(R Z1319 u122 122),Z4025,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1967 7),Z2699⟩,⟨⟨(R u71 Z726 71),Z3722,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1481,Z4105,Z1481,Z1481⟩,Z2201,Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u61 Z3166 61),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z985,Z3905,Z985,Z985⟩,Z1632,Z2412⟩,⟨⟨Z433,Z3384,Z433,Z433⟩,⟨(R u71 Z1156 71),Z3974,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1829,Z2580⟩,⟨⟨Z579,Z3591,Z579,Z579⟩,⟨(R u27 Z1381 27),Z4042,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u71 Z2003 71),(R Z2747 u125 125)⟩,⟨⟨Z771,Z3775,Z771,Z771⟩,⟨Z1506,(R Z4121 u126 126),Z1506,Z1506⟩,Z2257,Z2846⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3259 u123 123) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z3923,Z1004,Z1004⟩,Z1701,Z2433⟩,⟨⟨Z469,Z3436,Z469,Z469⟩,⟨Z1194,Z3992,Z1194,Z1194⟩,Z1850,Z2636⟩,⟨⟨(R Z630 u69 69),Z3633,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1413,Z4059,Z1413,Z1413⟩,Z2043,Z2767⟩,⟨⟨Z846,Z3816,Z846,Z846⟩,⟨Z1537,(R Z4137 u45 45),Z1537,Z1537⟩,Z2273,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3312 u126 126),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1074 6),Z3940,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,Z2467⟩,⟨⟨Z507,Z3495,Z507,Z507⟩,⟨Z1280,Z4008,Z1280,Z1280⟩,(R u6 Z1923 6),Z2683⟩,⟨⟨(R u70 Z677 70),Z3670,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1449 u25 25),Z4089,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2154,(R Z2803 u126 126)⟩,⟨⟨(R Z892 u81 81),Z3859,(R Z892 u81 81),(R Z892 u81 81)⟩,⟨Z1569,Z4153,Z1569,Z1569⟩,Z2343,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3100 u122 122) u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z952,Z3885,Z952,Z952⟩,Z1618,Z2388⟩,⟨⟨(R u65 Z399 65),Z3351,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),(R Z3962 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1799,Z2541⟩,⟨⟨Z563,Z3563,Z563,Z563⟩,⟨(R u27 Z1339 27),Z4029,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u7 Z1976 7),(R u61 Z2715 61)⟩,⟨⟨(R u71 Z732 71),Z3750,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1486,Z4109,Z1486,Z1486⟩,(R Z2218 u105 105),Z2833⟩⟩,⟨⟨⟨Z161,(R (R Z3184 u58 58) u64 64),Z161,Z161⟩,⟨Z990,Z3911,Z990,Z990⟩,Z1636,Z2416⟩,⟨⟨Z442,Z3390,Z442,Z442⟩,⟨Z1170,Z3978,Z1170,Z1170⟩,Z1835,(R Z2591 u122 122)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3610,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R u27 Z1385 27),(R Z4046 u126 126),(R u27 Z1385 27),(R u27 Z1385 27)⟩,Z2016,(R Z2752 u125 125)⟩,⟨⟨Z778,Z3782,Z778,Z778⟩,⟨Z1512,Z4125,Z1512,Z1512⟩,Z2261,Z2855⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3263 u123 123) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1032,Z3927,Z1032,Z1032⟩,Z1710,Z2439⟩,⟨⟨Z474,Z3443,Z474,Z474⟩,⟨Z1202,Z3996,Z1202,Z1202⟩,(R (R Z1876 u5 5) u45 45),(R Z2644 u123 123)⟩,⟨⟨(R u6 Z648 6),Z3644,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1417,Z4077,Z1417,Z1417⟩,Z2051,Z2776⟩,⟨⟨Z852,Z3823,Z852,Z852⟩,⟨(R u27 Z1541 27),Z4141,(R u27 Z1541 27),(R u27 Z1541 27)⟩,Z2306,Z2890⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3317,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z3944,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1752,Z2473⟩,⟨⟨(R Z525 u91 91),Z3501,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z4012 u126 126),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u70 Z1938 70),Z2687⟩,⟨⟨(R u7 Z691 7),Z3691,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1459,(R Z4093 u45 45),Z1459,Z1459⟩,(R (R Z2164 u105 105) u122 122),Z2807⟩,⟨⟨Z898,Z3863,Z898,Z898⟩,⟨(R Z1581 u91 91),Z4157,(R Z1581 u91 91),(R Z1581 u91 91)⟩,(R Z2351 u45 45),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3104 u122 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z972,Z3897,Z972,Z972⟩,Z1622,Z2399⟩,⟨⟨(R u65 Z411 65),Z3359,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1142 71),Z3966,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1820 u44 44) u52 52),(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z569,Z3569,Z569,Z569⟩,⟨(R (R u27 Z1347 27) u59 59),Z4034,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u71 Z1988 71),Z2730⟩,⟨⟨Z746,Z3757,Z746,Z746⟩,⟨Z1493,Z4113,Z1493,Z1493⟩,(R (R Z2222 u105 105) u123 123),Z2837⟩⟩,⟨⟨⟨Z187,(R u61 Z3227 61),Z187,Z187⟩,⟨Z996,Z3915,Z996,Z996⟩,(R u1 Z1644 1),Z2421⟩,⟨⟨Z453,Z3413,Z453,Z453⟩,⟨Z1178,Z3982,Z1178,Z1178⟩,Z1840,Z2613⟩,⟨⟨Z613,Z3615,Z613,Z613⟩,⟨Z1389,Z4051,Z1389,Z1389⟩,Z2025,Z2756⟩,⟨⟨Z787,Z3787,Z787,Z787⟩,⟨(R Z1529 u126 126),Z4129,(R Z1529 u126 126),(R Z1529 u126 126)⟩,Z2265,Z2859⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3298,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z1051 u69 69) u81 81),Z3931,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1731,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z481,Z3471,Z481,Z481⟩,⟨Z1212,Z4000,Z1212,Z1212⟩,Z1892,Z2675⟩,⟨⟨(R u70 Z661 70),Z3652,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1421,(R Z4081 u45 45),Z1421,Z1421⟩,Z2061,Z2782⟩,⟨⟨Z860,Z3827,Z860,Z860⟩,⟨(R u27 Z1546 27),(R Z4145 u126 126),(R u27 Z1546 27),(R u27 Z1546 27)⟩,(R (R Z2325 u105 105) u125 125),Z2894⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3321,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z3948,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1763,Z2479⟩,⟨⟨Z532,Z3509,Z532,Z532⟩,⟨Z1296,Z4016,Z1296,Z1296⟩,(R u70 Z1946 70),Z2691⟩,⟨⟨(R u7 Z703 7),Z3710,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1466,Z4097,Z1466,Z1466⟩,(R (R Z2168 u105 105) u122 122),Z2812⟩,⟨⟨(R u27 Z903 27),Z3871,(R u27 Z903 27),(R u27 Z903 27)⟩,⟨Z1589,Z4161,Z1589,Z1589⟩,Z2357,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
