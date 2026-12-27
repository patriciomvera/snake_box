import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2438206 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 126454038577176) (lf 286739) (lf 286739)) (lf 10994736874783114616866) (lf 126457260597442) (lf 9150634525732254580904)) (node (node (lf 954848893111279762) (lf 139651399532616) (lf 954848893111279762) (lf 954848893111279762)) (lf 132503030849705) (lf 5436465227) (lf 69826572574799)) (node (lf 12684894365) (lf 12416622761) (lf 51133398278219) (lf 68726725247036)) (node (lf 125906229469349) (lf 17114325179) (lf 6174670880) (lf 3178789))) (node (node (node (lf 13423149193) (lf 131952670539816) (lf 13423149193) (lf 13423149193)) (lf 1417261) (lf 119310502109321) (lf 130857723322538)) (node (node (lf 252219172996694036) (lf 2064508) (lf 252219172996694036) (lf 252219172996694036)) (lf 31339638579221) (lf 16040714439) (lf 140203907735759)) (node (lf 10805829787) (lf 105016045559963) (lf 6241869909) (lf 2089213)) (node (lf 10846928735012546469922) (lf 1548449) (lf 59380406698052) (lf 3309881))) (node (node (node (lf 1812111379) (lf 139650057355316) (lf 1812111379) (lf 1812111379)) (lf 12684992677) (lf 129206509478091) (lf 62129722662957)) (node (node (lf 32437673631771) (lf 136354877866086) (lf 32437673631771) (lf 32437673631771)) (lf 103366241058964) (lf 114912791199944) (lf 16175194349)) (node (lf 10805813401) (lf 11658617006051033448476) (lf 121510733455565) (lf 3350935)) (node (lf 31338833158153) (lf 55531042021443) (lf 56631426072614) (lf 3342663))) (node (node (node (lf 46731190542357) (lf 119859250413626) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 7315529805) (lf 139104396091621)) (node (lf 1286173) (lf 31339772813337) (lf 50583239688212) (lf 2039991)) (node (lf 55528088969251) (lf 139100905971885) (lf 8523603999) (lf 3326223)) (node (lf 128104984289445) (lf 125908377215173) (lf 132506789404873) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 138548666662936) (lf 1335443) (lf 1335443)) (lf 102815948431523) (lf 40136939708425) (lf 61030211084331)) (node (node (lf 1252017190694215698) (lf 126458065109076) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 16174686381) (lf 7449731147) (lf 61030076833839)) (node (lf 14832607389) (lf 136901614280857) (lf 423388948615217178) (lf 2089087)) (node (lf 1026919682362613922) (lf 17114325167) (lf 6778806307) (lf 3211559))) (node (node (node (lf 1417373) (lf 100067638165556) (lf 1417373) (lf 1417373)) (lf 3288703013) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 119307280507029) (lf 131956025983066) (lf 119307280507029) (lf 119307280507029)) (lf 33538930286613) (lf 5436465229) (lf 140203773485231)) (node (lf 12819095707) (lf 104466222637210) (lf 51133398294605) (lf 2072825)) (node (lf 100616656707747) (lf 5033730115) (lf 130307766132933) (lf 3162431))) (node (node (node (lf 5570224147) (lf 1490998) (lf 5570224147) (lf 5570224147)) (lf 1433647) (lf 120410416439491) (lf 68726792429613)) (node (node (lf 102815008792731) (lf 136355146301546) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913945638) (lf 5704933443) (lf 16175177937)) (node (lf 2885984291) (lf 12685107357) (lf 139103053766813) (lf 3326217)) (node (lf 252227970163589128) (lf 55531042086981) (lf 15638257863) (lf 3293515))) (node (node (node (lf 10182981046451145187346) (lf 131953878499386) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040452263) (lf 14027432139) (lf 139104127590573)) (node (lf 6241361947) (lf 31339638497305) (lf 121510330671253) (lf 139654621610166)) (node (lf 55528894308389) (lf 34638576148511) (lf 140202699612367) (lf 3277077)) (node (lf 128104984289417) (lf 1026937276696404162) (lf 136905372803301) (lf 3309935)))) (node (node (node (node (lf 1122313) (lf 102265856147496) (lf 1122313) (lf 1122313)) (lf 129204361715875) (lf 43985364615176) (lf 495455339820105802)) (node (node (lf 100615985504407) (lf 138552693194836) (lf 100615985504407) (lf 100615985504407)) (lf 3959857203) (lf 14027448523) (lf 69826438291503)) (node (lf 2214846487) (lf 1531963) (lf 121510733373595) (lf 8523595838)) (node (lf 30239321546787) (lf 140200551866543) (lf 7181459523) (lf 3195179))) (node (node (node (lf 385055) (lf 1474612) (lf 385055) (lf 385055)) (lf 7315234853) (lf 8560262142083443753096) (lf 62129722712109)) (node (node (lf 119309428007061) (lf 126459138850916) (lf 119309428007061) (lf 119309428007061)) (lf 252230719546621972) (lf 62127843418185) (lf 9372026984762097385646)) (node (lf 14966841503) (lf 1548349) (lf 68725718605853) (lf 3162371)) (node (lf 127005875314855) (lf 5570617411) (lf 129757943210180) (lf 3178821))) (node (node (node (lf 10403111059) (lf 128655075131446) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 981897982156300482) (lf 132507057873125)) (node (node (lf 120409073885339) (lf 138554572243056) (lf 120409073885339) (lf 120409073885339)) (lf 12416639127) (lf 12470404363979179180050) (lf 16175145137)) (node (lf 6644129827) (lf 139100906021045) (lf 995415378645057692) (lf 3260685)) (node (lf 92919941079177) (lf 112713432342723) (lf 16040911015) (lf 3277139))) (node (node (node (lf 99516339626131) (lf 116561655005256) (lf 99516339626131) (lf 99516339626131)) (lf 62125695688745) (lf 14027432133) (lf 9298240007368015970476)) (node (lf 4093878293) (lf 11511025036863824265240) (lf 120960574849172) (lf 16712016089)) (node (lf 95119098552483) (lf 69823216672815) (lf 139652943790238) (lf 3162395)) (node (lf 8560118005452542083208) (lf 56629748359235) (lf 136904835899561) (lf 92369177608216)))) (node (node (node (node (lf 145140367032329) (lf 119858042454056) (lf 145140367032329) (lf 145140367032329)) (lf 1053937981860438178) (lf 128107668906183) (lf 131407546245291)) (node (node (lf 100066162573463) (lf 1884262) (lf 100066162573463) (lf 100066162573463)) (lf 3691405347) (lf 13893198023) (lf 132507192090831)) (node (lf 4228112411) (lf 279256166205636650) (lf 999920078253801626) (lf 2089151)) (node (lf 56628540153895) (lf 1564861) (lf 59930162520133) (lf 3211569))) (node (node (node (lf 1695919) (lf 128654940913716) (lf 1695919) (lf 1695919)) (lf 12684992683) (lf 12175256455500821782594) (lf 68726792478797)) (node (node (lf 7969822186296669536392) (lf 138553766936676) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996881045) (lf 114912858317001) (lf 62129789829168)) (node (lf 2214846489) (lf 68723570860077) (lf 8389369933) (lf 3227907)) (node (lf 1035923583082487970) (lf 111063963566275) (lf 1062977070777794724) (lf 3342661))) (node (node (node (lf 46730922074131) (lf 139650191573046) (lf 46730922074131) (lf 46730922074131)) (lf 7449468967) (lf 5167996997) (lf 130307900350669)) (node (node (lf 120409073868947) (lf 139654889193596) (lf 120409073868947) (lf 120409073868947)) (lf 12282290327) (lf 51132995510293) (lf 679987)) (node (lf 11476983971) (lf 12685058205) (lf 6376087631) (lf 3211535)) (node (lf 101716168335497) (lf 125907840311491) (lf 136904835916005) (lf 3309923))) (node (node (node (lf 117108525703317) (lf 126457259802696) (lf 117108525703317) (lf 117108525703317)) (lf 1369155862660481064) (lf 15906480325) (lf 69826572574827)) (node (lf 10537361557) (lf 101717107974297) (lf 136354006204616) (lf 68726792364093)) (node (lf 125905692565667) (lf 11732696719070564040734) (lf 6308986960) (lf 3178785)) (node (lf 32438613270563) (lf 127007083520195) (lf 132506789159081) (lf 109961363914776))))) (node (node (node (node (node (lf 548883) (lf 128653061865496) (lf 548883) (lf 548883)) (lf 10994736881380318609451) (lf 126457663258823) (lf 9150666052579047833768)) (node (node (lf 954862087519248530) (lf 1736788) (lf 954862087519248530) (lf 954862087519248530)) (lf 16174686383) (lf 6376005711) (lf 69826572574767)) (node (lf 14832378013) (lf 12416622745) (lf 51133398278171) (lf 68726725247036)) (node (lf 125906229502117) (lf 12819292335) (lf 6913040483) (lf 3195173))) (node (node (node (lf 630813) (lf 136350717116456) (lf 630813) (lf 630813)) (lf 3020251173) (lf 128106595131529) (lf 1071986469458493610)) (node (node (lf 252215324504653832) (lf 2080894) (lf 252215324504653832) (lf 252215324504653832)) (lf 33538661834773) (lf 16040845519) (lf 131407411994831)) (node (lf 10805829783) (lf 103916399583387) (lf 6241869901) (lf 17114800369)) (node (lf 10847144907794660253730) (lf 855787295642878112) (lf 59380406698020) (lf 3178813))) (node (node (node (lf 3422724115) (lf 102266795671606) (lf 3422724115) (lf 3422724115)) (lf 15906218149) (lf 120410282221763) (lf 68727060930637)) (node (node (lf 10404224882845128286226) (lf 138553901154406) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163456660) (lf 131955422773452) (lf 16175194345)) (node (lf 88521290514584) (lf 11658900734477227884572) (lf 139103053766869) (lf 3178761)) (node (lf 2066251531580122365960) (lf 46734412161093) (lf 60480052314150) (lf 3162443))) (node (node (node (lf 46732801155093) (lf 125356808634426) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 6241755205) (lf 132507057823949)) (node (lf 2214830107) (lf 66524279136309) (lf 121510599237829) (lf 2089191)) (node (lf 55528894275619) (lf 139100905971869) (lf 69825364451407) (lf 3178773)) (node (lf 101716168319113) (lf 125908377247941) (lf 132506789404841) (lf 3342701)))) (node (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (lf 129204227498147) (lf 44535120437257) (lf 59930565173323)) (node (node (lf 1252030385236402194) (lf 128657088397396) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 16174686377) (lf 6375989319) (lf 69826438324303)) (node (lf 8117414157133615939732) (lf 12416524441) (lf 414381199000682522) (lf 69826438225983)) (node (lf 1026919682631049378) (lf 17114325151) (lf 7181492323) (lf 3227943))) (node (node (node (lf 1679517) (lf 102266661453876) (lf 1679517) (lf 1679517)) (lf 4094042157) (lf 8560226109437932765320) (lf 62129722712165)) (node (node (lf 119307280507017) (lf 136354072559706) (lf 119307280507017) (lf 119307280507017)) (lf 33538661720085) (lf 5436465225) (lf 9372026984762366017742)) (node (lf 14966579355) (lf 855787295844155546) (lf 68725718605909) (lf 2072817)) (node (lf 127004935774371) (lf 5570601027) (lf 130307766132901) (lf 3277119))) (node (node (node (lf 5570256915) (lf 119858981978166) (lf 5570256915) (lf 5570256915)) (lf 3288719399) (lf 129206509461699) (lf 110016382146554406048989228)) (node (node (lf 120407194837147) (lf 138554169589866) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913945622) (lf 5704933395) (lf 16175177905)) (node (lf 6644080675) (lf 16980091067) (lf 139103053717709) (lf 3178765)) (node (lf 252227970163572744) (lf 11953868503918762827842) (lf 15638257831) (lf 3342667))) (node (node (node (lf 86321931657363) (lf 136351925076026) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 13758980293) (lf 9298240007368016167116)) (node (lf 2214830101) (lf 66524279119913) (lf 120960776315076) (lf 2039929)) (node (lf 55528894341157) (lf 69823216705591) (lf 140202699612319) (lf 3211543)) (node (lf 6789194545579406164104) (lf 1026937276964839618) (lf 132506789388489) (lf 3252619)))) (node (node (node (node (lf 40134926082057) (lf 109962437656616) (lf 40134926082057) (lf 40134926082057)) (lf 129205167055019) (lf 114912455614661) (lf 495455339820105770)) (node (node (lf 100615985488019) (lf 139652204838996) (lf 100615985488019) (lf 100615985488019)) (lf 3557187619) (lf 14027448519) (lf 110620845065368920025317422)) (node (lf 4228128799) (lf 34638710399027) (lf 122610245001371) (lf 69826371108926)) (node (lf 56627600613411) (lf 140200551866527) (lf 7181459491) (lf 3244331))) (node (node (node (lf 148439304618014) (lf 119858847760436) (lf 148439304618014) (lf 148439304618014)) (lf 7315365933) (lf 1663051) (lf 68726792478821)) (node (node (lf 6789122479188201341064) (lf 128658162139236) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270245118056103956) (lf 7583965261) (lf 1974385)) (node (lf 8191210140627843104918) (lf 33539064504365) (lf 6241820749) (lf 3187075)) (node (lf 127005338427555) (lf 13356277955) (lf 129757943210148) (lf 3195205))) (node (node (node (lf 84672462880915) (lf 131953610063926) (lf 84672462880915) (lf 84672462880915)) (lf 4228243499) (lf 1053955576194228418) (lf 132507057873101)) (node (node (lf 102815008776339) (lf 139654083887216) (lf 102815008776339) (lf 102815008776339)) (lf 105015642742935) (lf 1744981) (lf 8892402629997261095088)) (node (lf 3615787041520735256611) (lf 139100906021037) (lf 1135028616763703452) (lf 3293453)) (node (lf 128104447402149) (lf 117111478853827) (lf 15503777959) (lf 3162463))) (node (node (node (lf 117108525670547) (lf 1638472) (lf 117108525670547) (lf 117108525670547)) (lf 62125695672361) (lf 14832771277) (lf 9298240007367613317292)) (node (lf 6241361941) (lf 11511308765289750265880) (lf 136903762026697) (lf 16712016057)) (node (lf 99517145063587) (lf 69823216672799) (lf 139652943691934) (lf 3195163)) (node (lf 8560118009301034123400) (lf 56630151028807) (lf 128108474212521) (lf 98966247473176)))) (node (node (node (node (lf 110512261243017) (lf 125355600674856) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064430763) (lf 119311039013061) (lf 130307900137643)) (node (node (lf 100066162565266) (lf 1917034) (lf 100066162565266) (lf 100066162565266)) (lf 3959840803) (lf 14966972619) (lf 132507192090799)) (node (lf 6375596059) (lf 279256166205636634) (lf 120960977551514) (lf 17114718399)) (node (lf 56628003266595) (lf 1564857) (lf 59930162520101) (lf 3309873))) (node (node (node (lf 13825851550) (lf 131953475846196) (lf 13825851550) (lf 13825851550)) (lf 15906218155) (lf 12175328513094859710530) (lf 68726792478765)) (node (node (lf 7969822190145161576584) (lf 139653278580836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366442524836) (lf 132505178595533) (lf 508967238280806448)) (node (lf 2214830105) (lf 68723570860061) (lf 8389369885) (lf 3260675)) (node (lf 1035927981531660455) (lf 1613893) (lf 1892455) (lf 3162439))) (node (node (node (lf 29139004465171) (lf 109963645616186) (lf 29139004465171) (lf 29139004465171)) (lf 7449600047) (lf 7315497035) (lf 130307900350637)) (node (lf 837756402579759250) (lf 855785096552431766) (lf 50583239802948) (lf 6577340466)) (node (lf 93469629776035) (lf 16980091061) (lf 8523604059) (lf 3244303)) (node (lf 128105521160359) (lf 125908377182403) (lf 128108608659657) (lf 3178861))) (node (node (node (lf 117110136316053) (lf 128656283091016) (lf 117110136316053) (lf 117110136316053)) (lf 97318524526761) (lf 15906611405) (lf 69826572574823)) (node (lf 12684861595) (lf 12416639145) (lf 136354006204568) (lf 8389492828)) (node (lf 125906229436579) (lf 12819325111) (lf 6308986912) (lf 3211553)) (node (lf 58827831877675) (lf 127007486189767) (lf 136904835670185) (lf 116558433779736))))) (node (node (node (node (node (lf 548899) (lf 131951596797976) (lf 548899) (lf 548899)) (lf 102816082665643) (lf 126457663250626) (lf 9150666052578913616040)) (node (node (lf 30238247673875) (lf 119860995244116) (lf 30238247673875) (lf 30238247673875)) (lf 11879686313) (lf 7449747535) (lf 69826438324327)) (node (lf 12684861589) (lf 16711622837) (lf 423388948615282762) (lf 16980484317)) (node (lf 810742502202319010) (lf 12819292319) (lf 7181475939) (lf 3227941))) (node (node (node (lf 630829) (lf 138549740404776) (lf 630829) (lf 630829)) (lf 4094009387) (lf 128107668971721) (lf 129758144315562)) (node (node (lf 252219172996677640) (lf 125358956118106) (lf 252219172996677640) (lf 252219172996677640)) (lf 29140480991253) (lf 8781650092566125297862) (lf 131407411994799)) (node (lf 14966595743) (lf 105015911211163) (lf 8389369947) (lf 2089209)) (node (lf 10847144912193109418018) (lf 1597507) (lf 55531914428452) (lf 3244349))) (node (node (node (lf 5570207763) (lf 109963377180726) (lf 5570207763) (lf 5570207763)) (lf 15906349229) (lf 129206375243971) (lf 68727060930605)) (node (node (lf 10404368998033204142098) (lf 139653412798566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499191) (lf 131955422757064) (lf 132507192074417)) (node (lf 1335331) (lf 12685107381) (lf 121510733455517) (lf 3211529)) (node (lf 252227970163589156) (lf 55530505183301) (lf 16040927463) (lf 3195211))) (node (node (node (lf 46732801187861) (lf 126456320278586) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 7315497029) (lf 132507057823917)) (node (lf 1946378261) (lf 66524279136297) (lf 121510599237781) (lf 2089143)) (node (lf 29140078370853) (lf 1564735) (lf 69825364451359) (lf 3195157)) (node (lf 128105521160357) (lf 954875284611965122) (lf 136904835915977) (lf 3162479)))) (node (node (node (node (lf 1597603) (lf 98967321215016) (lf 1597603) (lf 1597603)) (lf 129205167038635) (lf 43985364631620) (lf 59930565173291)) (node (node (lf 87421443301523) (lf 131955623329876) (lf 87421443301523) (lf 87421443301523)) (lf 1080961229026328744) (lf 7449731143) (lf 69826438324271)) (node (lf 1302559) (lf 136901614182553) (lf 122610379350219) (lf 8523726942)) (node (lf 1026919682631073957) (lf 105015911309487) (lf 6913024067) (lf 3309863))) (node (node (node (lf 1679533) (lf 109963242962996) (lf 1679533) (lf 1679533)) (lf 7315267629) (lf 8560262138234951729288) (lf 68727060930667)) (node (node (lf 119309428007063) (lf 138553095848026) (lf 119309428007063) (lf 119309428007063)) (lf 270246767524986916) (lf 7583965263) (lf 9372026984762366017710)) (node (lf 12819095703) (lf 103366643761306) (lf 51133398294557) (lf 2040049)) (node (lf 100617059377319) (lf 6644342851) (lf 128108474179749) (lf 3309887))) (node (node (node (lf 10134659219) (lf 125356540198966) (lf 10134659219) (lf 10134659219)) (lf 4228259887) (lf 129207314800843) (lf 110016824881924623630434348)) (node (node (lf 102814874558611) (lf 139653681234026) (lf 102814874558611) (lf 102814874558611)) (lf 252231819058266134) (lf 6107586627) (lf 132507057660081)) (node (lf 2886000675) (lf 103916399665325) (lf 139103053717661) (lf 3195149)) (node (lf 97318121824421) (lf 11953940561512800755778) (lf 128108608413863) (lf 3178833))) (node (node (node (lf 99516071190675) (lf 138550948364346) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 14832738507) (lf 9298240007368016167084)) (node (lf 4093911069) (lf 66524279119897) (lf 120960776315028) (lf 2040041)) (node (lf 10773132750418941878306) (lf 69823216705583) (lf 139652943790286) (lf 3227927)) (node (lf 8560118009301034123428) (lf 1026937276964864197) (lf 132506789388457) (lf 3187075)))) (node (node (node (node (lf 145138219417609) (lf 116559507521576) (lf 145138219417609) (lf 145138219417609)) (lf 129205167022243) (lf 119310502125765) (lf 495454789460115498)) (node (node (lf 86871620378770) (lf 1785946) (lf 86871620378770) (lf 86871620378770)) (lf 3557187603) (lf 14966989007) (lf 132507192090855)) (node (lf 6375612447) (lf 34638710399019) (lf 122060556427466) (lf 2089199)) (node (lf 30239724216359) (lf 9371806279240076607646) (lf 106993846205060452603936802) (lf 3309867))) (node (node (node (lf 1433759) (lf 125356405981236) (lf 1433759) (lf 1433759)) (lf 11879686315) (lf 58829979623499) (lf 59930565189709)) (node (node (lf 7969714099905612644488) (lf 131956697071716) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270246767524872212) (lf 7583965257) (lf 62129856946257)) (node (lf 1318945) (lf 33539064504349) (lf 8389369941) (lf 3195139)) (node (lf 127005875298467) (lf 13624713411) (lf 127558718357668) (lf 3227973))) (node (node (node (lf 1220629) (lf 136351656640566) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 1053962173398221003) (lf 132507057873069)) (node (node (lf 120407194820755) (lf 138555109113976) (lf 120407194820755) (lf 120407194820755)) (lf 12819292327) (lf 51132995624981) (lf 811091)) (node (lf 11208532131) (lf 139100906021021) (lf 1135028616360984732) (lf 3326221)) (node (lf 101716705222823) (lf 125907571876035) (lf 1071984270166769830) (lf 3318163))) (node (node (node (lf 117110136283283) (lf 119860189937736) (lf 117110136283283) (lf 117110136283283)) (lf 1369121227842879528) (lf 15906513101) (lf 1957999)) (node (lf 6241624093) (lf 12416639157) (lf 119311307448473) (lf 16711884985)) (node (lf 125905424130211) (lf 11732412989545260630046) (lf 6376104017) (lf 3244315)) (node (lf 8560118009301034107016) (lf 1468216364308684866) (lf 136905372803273) (lf 100065759117336)))) (node (node (node (node (lf 11275534473) (lf 126455112319016) (lf 11275534473) (lf 11275534473)) (lf 1053944578930204834) (lf 128107132035269) (lf 131407411765419)) (node (node (lf 1253401) (lf 1966192) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 16040714443) (lf 132507192058063)) (node (lf 6375596055) (lf 270248416591036442) (lf 122060489179290) (lf 17114587327)) (node (lf 56628540137507) (lf 1564849) (lf 55531981545509) (lf 3178809))) (node (node (node (lf 1204243) (lf 136351522422836) (lf 1204243) (lf 1204243)) (lf 11879686309) (lf 113813212455107) (lf 68727060930661)) (node (node (lf 7969822190145161560200) (lf 128658296356966) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366442524820) (lf 132505178595529) (lf 62129789599792)) (node (lf 1297054836638056472) (lf 68723570810925) (lf 68725718556749) (lf 3293443)) (node (lf 1035927981531652258) (lf 46734143692867) (lf 60480052543558) (lf 3211591))) (node (node (node (lf 46732801122323) (lf 116560715481146) (lf 46732801122323) (lf 46732801122323)) (lf 11879702699) (lf 5436448837) (lf 139104127639757)) (node (lf 981871590655615122) (lf 1515577) (lf 50583239802900) (lf 2089209)) (node (lf 1351717) (lf 16980091053) (lf 6376087583) (lf 3260687)) (node (lf 128104447402121) (lf 117111747322053) (lf 128108608659625) (lf 3195245))) (node (node (node (lf 117110136348821) (lf 131954818023496) (lf 117110136348821) (lf 117110136348821)) (lf 11879702701) (lf 8707854109071898132676) (lf 62129856897103)) (node (lf 14832345243) (lf 12416639129) (lf 136354006106264) (lf 8389492796)) (node (lf 99517413531813) (lf 12819325103) (lf 51683221176352) (lf 3277089)) (node (lf 58827831894059) (lf 127007486173379) (lf 9150666052579048063176) (lf 1245208))))) (node (node (node (node (node (lf 141841429446674) (lf 136349643374616) (lf 141841429446674) (lf 141841429446674)) (lf 129204361732267) (lf 1646665) (lf 1925227)) (node (node (lf 30238650343447) (lf 125358553464916) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833321) (lf 6375989323) (lf 61030076833871)) (node (lf 14832345237) (lf 101716973658265) (lf 423388948615282714) (lf 139104060407996)) (node (lf 1026915284316102818) (lf 17114325175) (lf 6778806339) (lf 3309861))) (node (node (node (lf 147339658756124) (lf 139649252048936) (lf 147339658756124) (lf 147339658756124)) (lf 7315234859) (lf 8560262142083443769540) (lf 130857655943338)) (node (node (lf 88520954929301) (lf 128657491050586) (lf 88520954929301) (lf 88520954929301)) (lf 33538930286629) (lf 1712209) (lf 140203773485263)) (node (lf 10671579287) (lf 104466222637226) (lf 6241869853) (lf 2089201)) (node (lf 96218610196643) (lf 4765294659) (lf 59380406452260) (lf 3277117))) (node (node (node (lf 1812127763) (lf 116560447045686) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486564) (lf 129207314784459) (lf 68726792429645)) (node (node (lf 87421711769747) (lf 131957099724906) (lf 87421711769747) (lf 87421711769747)) (lf 34638307680295) (lf 6107603027) (lf 16175177961)) (node (lf 2617548835) (lf 12685107373) (lf 139103053766861) (lf 3227913)) (node (lf 252224121671548936) (lf 55531042054213) (lf 131407277777063) (lf 3244363))) (node (node (node (lf 10182836931263069331474) (lf 128655343566906) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12819226791) (lf 7315628109) (lf 139104127590605)) (node (lf 4093878299) (lf 66524279136281) (lf 119311307415701) (lf 1892535)) (node (lf 55528357437477) (lf 34638576148527) (lf 12913288357382577569822) (lf 3227925)) (node (lf 128104447385737) (lf 1026932878649893058) (lf 128108608430249) (lf 3285391)))) (node (node (node (node (lf 13020446866) (lf 100066832859176) (lf 13020446866) (lf 13020446866)) (lf 102816082649251) (lf 43985364631560) (lf 61030076801067)) (node (node (lf 100615582834835) (lf 136353669906516) (lf 100615582834835) (lf 100615582834835)) (lf 3691421747) (lf 7449862223) (lf 69826438291535)) (node (lf 2214846491) (lf 9150418326558640242840) (lf 122610379350171) (lf 8523726910)) (node (lf 1368103) (lf 105015911309471) (lf 6913024035) (lf 3162411))) (node (node (node (lf 13691617436) (lf 116560312827956) (lf 13691617436) (lf 13691617436)) (lf 4094009381) (lf 8560262142083443769480) (lf 62129722712141)) (node (node (lf 119307817394325) (lf 139652607492186) (lf 119307817394325) (lf 119307817394325)) (lf 270246767524986900) (lf 5436448841) (lf 9372026984762365821102)) (node (lf 14966579351) (lf 104466155389082) (lf 68725718605901) (lf 139654890193136)) (node (lf 127005338443943) (lf 5033746499) (lf 130307497435301) (lf 3350935))) (node (node (node (lf 10403094675) (lf 126456051843126) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 129207314768067) (lf 110016824868412175078228012)) (node (node (lf 120407060603027) (lf 136355548954736) (lf 120407060603027) (lf 120407060603027)) (lf 12819308727) (lf 6107586579) (lf 16175145169)) (node (lf 3422871587) (lf 103916399665309) (lf 1135028616763703500) (lf 3244301)) (node (lf 101716168335525) (lf 11953940565911115702338) (lf 16040911047) (lf 3342673))) (node (node (node (lf 117108257235091) (lf 139650460008506) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 15906480331) (lf 8855504637150434525356)) (node (lf 6241394717) (lf 66524279021593) (lf 118761551593620) (lf 2040025)) (node (lf 10773348923201055662114) (lf 69823216705567) (lf 122610177917086) (lf 3277079)) (node (lf 8560081976655523119240) (lf 1630279) (lf 136904835899593) (lf 3219847)))) (node (node (node (node (lf 145140366901257) (lf 1376296) (lf 145140366901257) (lf 145140366901257)) (lf 837765199746654370) (lf 128106595147973) (lf 131407546245323)) (node (node (lf 100065759912082) (lf 1867876) (lf 100065759912082) (lf 100065759912082)) (lf 3959873587) (lf 16040730831) (lf 140203907735787)) (node (lf 2080595991) (lf 34638576115755) (lf 122060556427418) (lf 2089183)) (node (lf 56628003282983) (lf 12819341497) (lf 1876069) (lf 3178801))) (node (node (node (lf 1695903) (lf 126455917625396) (lf 1695903) (lf 1695903)) (lf 11611234469) (lf 58829979607107) (lf 59930565189677)) (node (node (lf 7969822190145161576596) (lf 136354743648356) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447589) (lf 12396716465226540220488) (lf 62129789829200)) (node (lf 2214846493) (lf 68723570860085) (lf 6241820701) (lf 3219847)) (node (lf 819750800968704162) (lf 13624729795) (lf 129757741613220) (lf 3293509))) (node (node (node (lf 29138736029715) (lf 138550679928886) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 1679437) (lf 139104127639781)) (node (node (lf 120409073901723) (lf 139654620758136) (lf 120409073901723) (lf 120409073901723)) (lf 12819292311) (lf 46734814781461) (lf 811059)) (node (lf 11476967587) (lf 12685058221) (lf 1826911) (lf 3162383)) (node (lf 128104984289447) (lf 117111747289283) (lf 132506789404901) (lf 3195235))) (node (node (node (lf 99516339658901) (lf 125357748158536) (lf 99516339658901) (lf 99516339658901)) (lf 1369155862660497452) (lf 14832738501) (lf 62129856929895)) (node (lf 10805813403) (lf 101717107974313) (lf 136903761928345) (lf 2072701)) (node (lf 99517413499043) (lf 11732696719070832476190) (lf 6376103969) (lf 3277083)) (node (lf 1400875) (lf 113812943986883) (lf 136905372803241) (lf 102264782405656)))) (node (node (node (node (lf 13423018121) (lf 128654135607336) (lf 13423018121) (lf 13423018121)) (lf 1053944579064422562) (lf 128107668906181) (lf 130857723322570)) (node (node (lf 18143619768329) (lf 2031736) (lf 18143619768329) (lf 18143619768329)) (lf 1482805) (lf 14966972615) (lf 132507192058031)) (node (lf 6375858207) (lf 279255615845777434) (lf 1810525) (lf 17114718431)) (node (lf 56628540203047) (lf 1548465) (lf 59930162274341) (lf 3211577))) (node (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 120410416455883) (lf 62129722662989)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (lf 101167217803412) (lf 132505178579145) (lf 62129655382064)) (node (lf 10805829785) (lf 68723570810909) (lf 68725718556701) (lf 3326211)) (node (lf 1384489) (lf 46734412128323) (lf 60480052543526) (lf 3227975))) (node (node (node (lf 29139004497941) (lf 1523770) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 6241787981) (lf 139104127639725)) (node (lf 981886983818403986) (lf 31339772813353) (lf 46734747664404) (lf 2040039)) (node (lf 29139809902627) (lf 16980091037) (lf 8523604047) (lf 3293455)) (node (lf 97318121808009) (lf 125907840344261) (lf 136905372803303) (lf 3244397))) (node (node (node (lf 810733705035423890) (lf 138551887888456) (lf 810733705035423890) (lf 810733705035423890)) (lf 11879702697) (lf 1695823) (lf 62129856897071)) (node (lf 10805813397) (lf 101717107875993) (lf 1794139) (lf 8389361724)) (node (lf 125905692598437) (lf 12819325087) (lf 6308888608) (lf 3293473)) (node (lf 10994520702001000833058) (lf 113263121064130) (lf 9150666052579048063144) (lf 125354526933016))))))
set_option maxRecDepth 524288 in
private def p2438206 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1faa53bc9db0df618f441a49558c3e1f5c33948618b6e1f560ab87d48fdf05a449847ed8a1a15143eb802e8fd701d43f3c2bf057a09040c347d18fa21bea3eec3db0fb3113c1dc47d78c3e08ec31347d5846e06123e8c52510c11f260b3892c8f5f0dec4aa40278f5e009a003c7af000d1d263d7874880671f54019473d8faa1cf23e2c7d50f911dfe3ea877e8ea31f9c3a8473f8fce1cfa39dc7e70e751ce63f587388f0b1fac3c2476d8fd61db23b3c7eb0ecd1d1e3f587468b2b1fbc2ca47a98fde1f723c8c7ef0f891e3e3f787908f071fbc3c147658fde1d923afc7ed0f511d763f6878e8b2b1f5c2ca47558fb21652268c7d109a100ce3af80328ea31d7401940278eaa009a3a7c74f004d1cfe3a88026800f1cfc003473d8e7a001a39dc73b000d1ce639c8006831708dc0c54a75860a25ea50ec301143927f623589fc94e705cc0be821894e3006c05d4a6f889a1892536c44d0c3d29ae226851494d31134351861e94cf11342524a6586e21c3a531c01b017929863e184389497186c28d475982fe16ca3a6ca4f0d1600cc3ac87ef0e9a292c31d8639004d297e1ea83b894bb196430f846b0b61296e09583288143015c0504a598ca619540174a578c521ae252ac20d064d1d5e3ab803294a7110430f4a51847608621e7c40f08220e9c1e74a4f8a76293619f86fe94971bf437d833f067a14e40134a4984b609641644a4786e629162b08710948703cc1574a4182ae0c9a3a9c0270faa1d4a51fc6d50b4128f631485b6947718b437e4a398a4a221251bc5390df528d62c188868e6b1cd400347b78faa1eda519c52513211cde13a80270e6e1e623dac7eb0f6928c6126824b05911ece3f787b28107013c07c80828317055c0c54a2f803602ca516c159064d28ae29286fa945308dc1934a27833a163c2df4a258d0a1c32511c55b0e19288610a8326943f155c3864a1d830225ea50dc12101ee050a50cc6b902ba09bc0f54a1786621bf250ac3df0b6125b6197832701f62422336c66512d919ae335802d0cd91eee3f687ba9427168c2d385870795284614b836b0635283e01580290cdd27be29d89ef0dfd24761ff849309421b4a1c7c38f1239283613282188a9b15342a5802e941712d433b862d0d6d282615f82bb020a0202503c3c710e928160ba85b29407131c4874a0185220a3c42149ff8b06161445e47578fda1d5a4fec3b508a51f963f687e493f70a4415649f9878e10324fbc6330df527d631486fa93e7160c4ee49f18db213724f7c0ed0af527b62c58685138d27ae375872e93d30c2c1d149e7830217742da49e58c5626e24f1c5dd0b611d6e3ad803291cb175c2d84195800e065447249e180661d743f3877d027926de00580d9136d277e28f86fa93bb18f42d049db866e1bfa4ecc3310dfd275e31e86fa93ab1ac430f49d38cee162c2de49bf87de26fa4e8c0750581273e0b4892c939b18a42d049cb8cf61c324e4c0630561271e0cc85be938b12d42bc40ad816202b402949c382d20ad24e0c6750da526fe33a85bc937b19e438649bb827215fa4dcc5850b4526de229851c936b1a142de493b878e24ea4d9c4b50d7d26c634285be935f147c27843c5878a16824d6c5570a2926ae31989a98a6a1bea4d3c6290e0d269631986fc9347132426588fa9343161431a83c90b41267e2c2899d8c56168239ac7ef0e6924164828032933712d435b49998c2a184c22d8438932f017c157499589ca0b024c9c5570a2d1d2e3a58026932318b437d498f80c613724c6c3c70b411cce3878365064d1cc639987309317018c15747e980661a4c3af87d50fd11f0e3f687c293130ed423583ea927f0d7c49f498788ee0f924c2c47707d5260e17480130149242e2a4890a93030d6c15e497f8c5216c23d5c03306ea1d743f387aa92b7120c4ad47d38fda1f4a4bec27f074525ee1a282ba8ec30c0414583a28e8300cc3a0876092f30cdc18d4977896a15fa4bac0d90a3925ce36c84de92e31a3c386496f851e0ac24b6c663005d25ae1ad82ba92d30f842d849678cf625962c185bc92c7160c2e049618b0619ec2df495f84ce00ea4aec55f0afe256e242870c8ee31fb43b849598e22123c3874957806603143ac87738fde1dca4aac34b0651254e21e83b892a30d44194494f857216da4a6c3d709d5252e334802e9293155c3884947870223c24a2c55b0e21250e0c082ba9283113c28e493f86ba00ba49ec67b0e1d24ee25a84109273149437f493787e616f249ac5830b491e2e3f5878a8f7f1fac3df493387de16f2498c291066e0ab2497c3c70b4924b62c185a292570b04494c359124f0d5c01749258f861fb43d849238b6a16cc23c8665005d2476250891c924316143158612923f16143198610923b09ac01d491b8b0a185248cc46f047600ba48bc05509b924560ae85b692270ca409885169223036428b490f878e136a486c199059123e6003816b11f1242e2a3802e921318843138245120f11bc01749058eb2240e01387378e6e1d32480c6770b7d1cc6398800691ff113c31248fd80ca23ee00388f9804e1cc43f6874a91ef197c32e802e91eb1134479c5690a2923c61a2832891df0dac38748ed87ee23ae22483b891d306740cf88e7800e239601987350fde1d62471c759006523861da861e91bf01ec27748dd830216d246dc0f9005d) (q (ReplayFast.packedGroup 6 0x16da35dc55f0ac20db43858b670eae2ac4481879708ca09d435d4b439686220a4cbc291066a265a5a1c4ff16f62cea0fcc72b119e1a0c2ab85610abe238c0fc82e900c6238c14882b102be2d0a59dc06305d20a4459d82b096f715842af836d16f2227a0fcc29104420ccc485898f0a2e2d0405f81f896f3018c1748291160e0ac40af805896572cac40b4b758e56208433d86e710392cae59587110e1a0dbc1b6867516f22244395888d15be1a043ab877916e92de63868b7111aa2dde39588cf0cf61b9c4604b75852215ec09e80e1066a038c47b831d03ee18825b8c71106da0dbc5838b73095d2cae4418b7109fe227c0e1c2eb1656070a5b8cb71113e2dce1758b1e96e32dc4012889f05d62d3a5b8c36d0abe15844508b6b8e561d5c5b5889c96df2ac45764b6d8eae2dae558877915d92da619c86fd044e0c6256ac68315a92d9e1b7836d11c51f2632487c895b70a5c56d4b658e220db41b786ff0df615e4594833908c224125b1c4f516a9130623484c0947314d451c4ac3965215ec3ab80eb15852d86444867b11192d7e29289da822f045c02380c48eab0a444fd83190e1e08c43aa4b5d949e157c2b089db0a722b8c48188e30e1e0a4419b825506312b46568806896a70a4419b89db149e0c6c38885390ac22d4a573c53915cd02861b6836f05220cdc5ae89db149e1bf44fd82af0a7208c402b80a112061cfc3a587530e1a238c3bb875d0fc21d3434080c50c960c740b1820096bb0cdc4ed8a4f0dfa27ec29c823116b7240c471855f1652256c29c8b3f959215fa2bbc60d040102861b6836b06de0a442af85770ea2238c3bb876f1206089c18e80c5167e02822dcc3e10b712d66276888e96af276c29c8a4f06da0dbc148833713f62b8c5a9815f12061d4c18e88e30f2a157c100874d0e192d561f084ea969f0db41b78ae31206238c2af8b4e96a70a4457182af0e7e01045a8c77701891346000800509a12d3e3bd88e312b604f42bf460f8c1e08025a6c53513b52ca62af8b2896972ac42bc4b498b0a20e25a3c83b0cf620da1dfc8390cf220ea02cc75711c62c2402c8b4109b9016603080590e960efc39a4b458b12161c39a4b439612263c5a0c4c909961cd259fc04701152cde0ac821696572b8c58f815f16762cdc1b7836d0e1612ba55fc3c709bd12be595813d157d070e14882b100c601745718b1f0e1e1c442b0855f049e2cd43ab88e30e861de43cb874b0ee62c2409e80c50b020c7c25784b3029a005c13b81c283f307e418e4259878e136c36a892e849f093c12c81c48eab095448243ad8db6137c1d6875496771c442af85610e1e2c7c0af8291167605940af8169052214cc5848b010ea6238c36d868d0d2209543aa83ad06320aac26f4b3b96662cec26484db167b0eb436d4b3b8e761ce43bb875b018a095418f495782c62c7c1488b3316760aac4ab4b3b89ba138457e83c90e952ce63ab88e30e962c241e484e0966f2c7c386870f0ac2157c1b68b358eae1d6c471874b16120efc39c8b338996017426e43bf89920efc26d4b3185220abc02e8acb85962924565808892af0c6c4ab8318965f136c596c3bb0b6d2cae3bc877b0eae2c24594c95b0af12c9e1e385a6964b22d433c88b29647161444d4b218416188258fc291066a01941574b1d8026072222dc61308b6185258dc65116292c6632d85b6962f004c2084b158bae16ca589c63f09661ada57bc1690b06273c3488af6962305a42d3495784aa255a587c49b13f92c362948ac4961719e44774b098a6e14cc4814b0785d62b8e1488ae289af0ac436a84d70b492c162918902960719ec4774b0182be05944d14aff8a42131c4c74afd8992132c3984afb8a662b9a57cc4cf0e712bde2d288e308ca240a57ac64d004e1f8a579c4b50cf21ada578c59115df133436d4aed827a1602575c1970326239a574c52315cf12bc2bc4ae58b6a16c4121818495c70ccc0b282ac95c3231c25a887a95bf222c4de888c95bb148426e4adb86d60b2a56cc58b0db52b5e33c8a2295ab09c435e4ad386de0db44824ad18ece1d3a567c3cd000f001c3dc4acd85221b6a565c76d0eb52b2609e873f0ef92b1e2998ac58792136a561c77902792b0626385210af215ec4ad87510efa04f40718506957f15ec4ae853312092af655e82e505d620a255ec80d05c6203a55dc8a30ab6225255cc29705912ade1038622956b1494455449f892a127c217496d842a25b2559c8cf100e15ec2bc813b027304e4558c4b3095a241220dc41b083e1b4a557c07d155b0d6415e4aab90be2a2445147f18fe2203c17787f48fe30b9c17287f095532144319884c954f0bbc00981ca824b04940a14aa58cda00bc1f185b695470994134815a954321544358a8911ad2a7e52c861e953b00e424d86270fae085a54dc49f09360ee23fcc8051002282c3fc4a99825e02624d8c58b13612a4654888cd0c6622ea54bca8910a626f44284a958cee1842549c12b01b52a464668a8b11752a3e4ff8a8d8c661682545c5850b412a0654088c70c6622d2544c36b0e212a1e25186b10ae300d42b9456d8ae200dc2b64a858d861b1c30f4a83825e0252540c62d0c7a22ca53fc0db0a3529f629288a494f7098401d4833909a1fbc41447d18fa220cc37d4a7989de041c27547ed8a821fb2419c6fd066e149441947eb8012) (ReplayFast.packedGroup 6 0x27925c0c70d137a19ec45e4b7f86da2df6341870e9297199c4a54b79875a22225bbcb6f16ea1d2c29c86430df52dd629d8b7386761bfa5b8c53b15a52dbe19c8b6d8c8a1bf25b5c1c9038e08a413b4b5f8bd625a25aec63b0df92d5e2c781930b7d0eb632b85db075a18825a9c4eb169f0ed423583e68aef15dc4184b4b8a2e16542784b3b8bb625a2598c579022a1602583c4b308ca1ada582c5930db52bb626384da95c724541584adf855e0154278403f807e0222561c3e109f915de02d88a282a305442bb4ab381b6145a02dc05b102d269e5a688828eab16cc2db85ef07c9016e02d8755134e1cb4561889d15660b7c5ae4ab395661c3a561c36b15831b8442449a780b62a24386872d134e2ace33d86df0dc2213a550c6d50b49269e54486e110a5255e25a86bc8eab1d544504819934e1ae23aac72900b5095612a85148c5f19442d8405b913e016c050c2eb102d016e02d862f01422d7c40c40a189fe028438889590ac2293c19b89db0dfa14e43aa462f80b618bc2ad8b5716a518be3888b5f16ad12c62db87d50c490eb63ea85b2838712c431786b680b70c4402d870d038623545bb8aa08387228402d870d1512070c5ba880e84ab04ac28d41c38386016c4ab83ad04a9117e2bf845f0af50eb61d682eb160e1c3438889bd0d0215b44cb8b6712060db41b78ab10af2118c2338b1108ae150c49f889b1656225a4abc05b0386255c12a83ad05d6265c583870d0e2226f4340836d06de2ac45b385791206147c291846308ae119c4538b11127e2cac452495785d61c343888a890a86145428b8255013a2c1c4cb859509e20ed423583ad137a1a0433d83bb06da0dbc5588b670af2240c2338b1712ae0f84588884d0dce22c24abc3e710f61df649f8b2a8b2b03e4027807e84ab0bac1d68b070e1a1a04388836d06de16543a884af0efa2aca02dc89f1142016c40b4145896a1adc35e822d04e9016e02d81c3160e255c3878abb0aae0a442a18517017e0c7c18d83310e0e09542ab85430a2a145c2af856111c61cac3c7889d0cf2226c100844f11ee0514521c0cf001d255e5838abb05da265c2a1870b0abe2d9c3958903113a115c259893f134e1ada35dc1991571057e47b870680b7070c450805b1576205c17584af160e155c28f8517017e15d42af856109a60a4435d870f063e095447187650f1e1cac44e8679040200040af806905611aee57183ac895f0a44521405b957622842ab85430a2e145405f881705d62c1c2af85610522016c387831b063e0cd412a8b6a875b1cac44e405b8abe15841b6870b16ce1d443be878f08660a44395889d16de0cd44fd82af063a057c02a805b040213c439a846b0b22184449f89a683f3147c59541c383f2070c388836f06da0eb440c8815098e14844c78ac0875b1c441b6836f0e1a12bc17483ad1122223c442872b160e2234340899716ce240c55885230af10eb657f8957115614dc29983ac895f1c4438684af1122223c44282eb0e5622343408b67160e16542938b048b2b1c441b6836f0e1a1a043a8877d05222acc5618335055d12be388836d06de2dc456088aa8387156c2b0855f103222b444288ab15da2c1c5b981c306da2d9c3a88b090efa1cac09e88a9156216020fcc1f90b2a12bc412872b10421c3433d881d15121b9c40744af8e220db41b7870d0a3e12bc17486bb1122223c583872b111a2b7c340899711c6240c22b846708c624fc5958b11110d2cae32b87068d770ba4388836d06de1c3429b8533075a235439588cf0d021aea1d6c06305d21c441b6836f0e1a0a4458382b102d2057c5bc875312e21a2c58083ac895f1c441b6836f0e1a0a442578891111e0bac395888d0d021d443be8b071566290e19a8a42956704f4558857e895f1c345448537095e23545bb8854895f1c441b6836f160e12ba2cac8170aea157c2b085570a3e0a442ca82e9156622444478b070a2e02fc4cb872b111a2b8c387831f0cea19e434181f71116238c3c789030c420804231865702be05442d2888695c71c2c5b386b708ce240a559c2e90abe158427f8aed11aa2acc387872b119e1a0c35dc6bb11c52ace174855f16ce1aee5718b088b2b220c44f855f09fe2c1c5848b67038507e618886bb03f22a24550880f108e2acc5b841f9852215842af81f9104620544078abd06d623bc5998acb15722924031898f11c60ac40a38b4083f3157c2b084ff0522165417481f91122223c4238b0706d623bc4cb82cb1572292439580850322238c44687730f1e19e40628201063d07e627f8aed11aa21540fc88ee95db157c2b08b7906da2cea2cac55f0ac20a445768891111e211c175836b11de2b2c1658ab914921cac0008003007e01240cc88e3111a0ac436d867902d21652576c55f0ac213fc57688d510aa0dac16f88ef16620cd4199872b119e1a0c5b64aed96e6070c175855f0ac20dac1b688570e561d5c5a788530ef212cc57646bb85222cac35d871106de0db455988251046205417680630e56208458f82af0af20ccc5584ab38e220db41b782e912ae22444478b070e5622344cb8b4a92af0ba4388836d06de255c46a872b15c602745594b4382be0ac24abcb2916f11aee27f82910ac2157c5a1882510462054176806309c22c7c15782b107760ccc0ae872b10421aec387867912ae207c40d8b7b8cae))) (q (q (ReplayFast.packedGroup 6 0x3486312861f04ca085a68fc107057934761f08b550b6216d453c847b1a37090c017444b801a112c10c4d198196145a551c175154533d60938cf49a2f18b441c4d1582623442689c585134a18cc4fb868d0b460f1407a822f12061584471494986ca2522688c1290a2d343e068832c9a1b1a1441c4ce98bf233a25fdc2e7105106760cc819d02d9046e285850502362fea685c18f194134260968052861b0c3453144c189221302683c08d001d34162bb882a9a0706ac0f844898e221c34282825b09121fa2546c5851519340641582971051273e43488631022273c4324cff90c605a440848339066203a67ec51d0a2a03f406d4cfb876e101267cc0290aa933de434863d10c533d602880da989720ec625883699e711cc2aa4cf1892211a42614cef9312147428a80fd08ee1552676c405085a10bc23883ea99d7006c0fa4ce9803607ca673c2690075339651c86fa939f18f44e74a8f853e12824dcc1bf1855262e176898a80b70a7c02d46ad8c0e2a3a355c6371371154e35580390d59153e2a7802b0aa52b9e19f8ae6894306fc2bb405b8e12016a21ec43d0941318e2c28c62972b198c5ca4a9d89462a724dac58b13692f7e17d8bde97630ea45d84151844e054259bc261166d30fe0ab8c3e892710b42498430985b014461641b1904606c44604ce387c213c2670c36b1571337e004817b141133763d488e299b72dd45694cd980ae0ac266bc9fd0a2933563ea832699a7002c06d4cd18e2e1452667c06305c20aba666c55f12e1332e18382be99930604663c301057533162c1898c9987055c0c34cc186a21c1a499c933085132fe27a8428997b13d42764cbb842a188265cc30709ea01ec5314cb7801205545044cb5851e0b32659c589028e168a658c34b0e0d32be348870f04ae3282656c4ad0d021ada5d4c339175132ae0ae85a299530c0c5e247b78f6e1e6a653c5830b413296005807e947f28fc26d4ca388ce11842c04ca18b0616fa64fc6330b0a26942d1833102ba0aea64ec6410e951bc637884ea993706f40f54c998a7e1bfa64bc53d192b0f0c26d4c938b6216dc0f2860294cb1a0c5324c9182f60b02647c6910e1d25fe1dd897e991b020416044838906123c35b4c8b889e14524b9c2ed1316018c4b94c8981b20cb2643c6330b45321632386fa990714bc37d4c81949e1d2a63fc535132131f606c851a98f7147c26e4b4385262d0a63cc3710d061c4a63bc0bd0176013404d4c758dce026a639c07b09d931c62d286d7056131be2178bbf086131b6019878d0341128632c83d90c3e12841dc4c6b86f631a407c88f098d30bd415e4c6786be23da632c351064d318e315861098c3210c43789ed10cd317e10a862498b30afc15d810518b1317615d834f869a0d3c0174c5b857e0aec2d985b5020a11e462cc245005d315e109832704d618825bec24d16f9315637d86ff0c860cec3a54c5386520cbc0848239005d31461358395006e1aba57cc47b021200ba266c4cd15f1313e27885af05810f1632383c495cf0cdc19e83750ebe1d2a255cae70af215ec25580ed1209313601387e30c95312e33b88388d77226435d885e989311e41f34c4789ea01fa622c46b08a1310e07d80da9883087c1234c3f846e085a61ec237058130ee081814298730b8c14782ac986f05340d148f987920f0447c4c35832e093c2df4c3382c60a4c1584c3185f60b6a617c6a517ad30b6093809498571c242bb4c2987461b443974c278d0a1c3a612c58d0b1e1ce2611c5151843128c30f4115822604543884c1f852a1b6a60ec2f7057d2f361e38bcd1319306e29a86fe98330d441604c178a561bfa60ac4c70a561372609c391064d30463c2816e981f122c2de4c0d84260e441974c0b84320cb2604c6790e1d301e091809a980b1cd45ce4c0380c60b841478c0182d20ac25ffc68b0ead04761b982cb023a1c425fec4630df52fee02080c296db0cf45b6408786e6021c1654a3d947a1bea5fcc55b0e22141c1b280bf06512fde1a1873f0f4d2fd629e86fa872f0afc1cb82c097e70ea421c4bf18a6a275a5f7c73f0f4e0d025f6c56b0a29028e00c80a297d70d2c1934be9868a0c9a522c36f14892f9e25a8be594621af25f1c6810abe1c325f0c3370df92f265e4851697bf06b41c182da97bb1adc2ba89bc97b7186c1954bd986e229243874bd7842618822ccc5990df5136626c82b08b331b6c2cc84da97ab12dc09d858097a705a42d14bd195fa1e040b64bcf8b0e16243984bcd8daa137a5e5c3c9078223ea5e4c49b0a3526e60b589b8978f196c32c802e978b01ec15e4bc386c20d8c0174bc181a2146a5dfc3b308092ef607e832c97770ca411c832e977309440a681fe976f0ca4196826314a12ed60c085b297671b5c1564bb188b20f2a5d7c1810cb6196415d82bf175b041401748f982c623e25d5c33d1753192437e4ba58b120a4c36d4ba18b0619ec2de867b0e1a122c5d2870f1742047c2c1863d0e821f042d0848b174f0e9c1fa4ba58cf618f44cd4ba392062e725d0c25712c12e7e181897a973b122c08f88e297370b2c12b82cc9733015c14a82ae924f2abc49349018b1624025cbc56312e12e561f188e49727158c3864b91898e141a5c7c27703892e360a4822304012e2e0a5816e971318f435b4b87882e0ecc1f34b85876e12641ff4b8382d2) (ReplayFast.packedGroup 6 0xd946f58d6901b20c843838e070a2a0e046f1c5571bc5381e1da800e9bd7369c6f54cff99fe20aa6fccdd3152137de17a8df69a1b343441b4df390b20b8c4204deb9bf237ac1b283bb1bb237ca702c03919ad380e1988a809c030ecc1ff4dff8aee219c431886d102220ac6c9c6331b2537f64658685118537e638e8df89bf70c1c15e4df99bd637ce6b481291bce145423583b515660f9a6f8c189048d37ae4c483bb1bd637cc6f885151bd3155c3958de89bef15dc6fac86710c6267c4344df19312171c6f84df39312171c1b283bb1be6376428a4df3931237c6479803a9bdf15dc42e4ded98861c1a6f5c0351312145438e80390ae537a61b287111bbd379e0278dac9bcb0d946f1c3bb0b992a0654086fc9bc3107423883ec9b9705742d242d582ee091a0dac2d5036a34546e642d5836a345401d82d50b5a372a16acdcf05a9377e45d88cd133e234a16ac03505aa00246ef841f09da36b46b44ddf806a003400483e70056036c6b44dd79502375c45c4dd58dfa218c19b883485ab06d400682d51baa16b46ed8ddf0076035c098851913fa111c10a83e50c42176c2f586b09bbf099c6eec20f02b5376e1c883930075375616a81b51312375428a4dd98aae17326ebc8cb0c5623426eac1311b9b0df401d42d5836a0b542d68dcd13fa373c01d81311b9e344401d4dd38e1e22746e8c67b1131373e13582630c41373628a81311b9700ec4af826302b537263888dc7904e235c42082eb104e2314486885885ab00341f5898900560b5253fcda111ad0b5616a85c7826204a428c42d5801229fa0dac5c7036a0b5420f803700122f246d684ec9b87016c436881110c6368c4334dad81f2036a16ac0370b8e00e438c8395036a00246d685ad07c636d43738dc30936128c30f8dc517920b5406d8029043537162f88db69b8729ac01b8039072a1b9c0048bc901b61b84014821b05a937062bb886c9b7f15dc4354dad806e171c006800907ce00ac06d8bc89567107c2764979852225e20ddc15b0dca06ea0dac5c7007200dc0068dad0b5a06d421f844d09360f942ed85f3156636ec1ca4db38b1616fa559c38703762aca6d5cb4d10612ace004815b043600a45594d9791a2232c41288571186363e33b8d438b16271a0dacdad0b5a171c01c8037001a00244798395036a350c3aa802b005a036c28c85570946187c10d815b031e1ca42f785e911420d946c787111b2d350e2e38dad006e00e447983950b5a36ac6d984a30c3e350c6dec5f307be36ee6da8db69b7324fc3834db78aee217a6dac9291b630bd415d4d43801a0f946a18db09b6700dc004851901b603ec383872e836b16b401c800d14d2176c0da83e51b63056c016821a9b5700dc2e38dad001a00242f58dab07c936be29a88869b5b171c01b8989001200341f58dab805629fa6d3c3990e0d17363888a908b8f00e42e38bc9064a369c2d685ed0bae17326d3cbc906421c1c2e3800d06ca0eec6d385f50bbe0f9c2358c5f11e614542ab8711119a236435688ba9b531694356883902d2207a6d3cbc906421c1c6d3849b18be0eec1c0894992922a426d3c5c70702003428a843f1b4b0f9c2f08d9a9b4718cc5e94da19192309c4604a91952223626cfc70f1b3b22cc34288b09b370dec37442d582b60b5437445c78dda171a6ccc8991742225a6cbc881112614d44e24d8f91a622fc4d888c68ff31fe4401499d91a2232c4ce88b893ff27fc459858b116117360ad82d50375171e6c785ad0b8e2f241f083e3064a0c84068815b005e172c12382850c05171e6c785ad0702171c24d8d970b9a146a6cbc51b0b960c940ad45c79b1e16b41c085c70bb6145c2e6c6e9064a0b540ad45c78b5a0e0400683e50b9a11ac62f85190aa60c942e3815a9b1f363c2268d958776360a6c9c58517a5364614282469b1f2f24190870707020eec62f85151b0e155c1b28d849b1b0aec16083070101362e2c285a49b13172c0ad4d8791a2232c4cf88b89b0b1c445484d83912e22744cf889a9b03211442988511416213a6bfc28f121917362d6800d07ca11ac2388519094a0c9420085cd02b535f641d8839133e20d26bdc47107c935e623d861e9aef00bc2238a9e9a1f0d3c6874051824e014404d4d7586ce0da44714d73830235c618082c29adf065c34485be971f064c5c74d6d8c7a168a6b5c28b0bc607ca6b4cbc913fa146a6b3c3d1085611a41dc4d51805e24a46a84d0382e6340a4bfc6b712fe10326b2c17d0585358e3a280149ac326242154d5f866e28ea6aec27f03d5356e04882da9ab30dec1944d578f0a1d3a6aac44f1a41282650480810052061a11ec23d0519354e0bd82be97ff1a345ff4d5180ee0af2285c52b0a151b4636886c7048d2b762638adc9a9f145c28a80d11a9b111c0174a5586a629526a5c1750b6935260b982ba97271a045c94d478e4e22726a2c2110075350e0da81a90c053506196812901b934fe34288989a7b0d241a3802e86ab0d541a9802e9a771c3c4ac87e89a7308241934d378d321a6c01d4d3580de32f2699c23317dd23a626484cb11d134c60b5892d04660ab2697c5e10d3a0fec2ea4d2d8a8a15040174d2985f234a2643c585190d34ae12182c08ce315343384c5983022ed42da847918b134a64938bc49a4f01dc18182bc9a4b23dc3104a5b8262296a691c5410a35)) (q (ReplayFast.packedGroup 6 0xe5e0da8129130a261c2ed87191b350b3e428862d10a504a60da8477025216b41678dcf0e321c746f485f10eaa13a41cb8db68e3b0034718871c9c23143430f84a30d6137a638c81290b5a06d46f484e90a860e5c6db85ed0e5d37a62d68477130e176c2f98dbb0dd1345611c82c0953b0b94486471d8016113c68a471b90e2271444642cf8e3a04a416783db001a37a409881b50b5a11dc708871b121615cc01c821f127e0e74123471b86ca388c00583650bda386454e871a9c3304c470c4a9d8a3e29bc54e4e1d8e2222044e288d29c33372c2b94e118e3a37a409885730dce372a38ec71d1bd1383e7078e110df537a60da8de9059d37e64458df91125383e4ed883b132220e2702c2c105760be40404a9d953a020417c82bb13b222826fccc2711112a7616089d91196230c61388d894df041c08482c0859f04a40da82cf0e3229bc1b28a9d1c45372e01b8e36953b150c27485ad06ca17741cb857710ce21b44348e0510dd29be38c81b5059e13a409485ad06ca17b42eb83970e3715dc4338865184e21ba1ccc9291ae50b3e09485ad036a11dc4c385db0be617ac1678399127e0e6c15d8db6873311dc1cc81070aa90e6628f8365072e387c70c8c4b0df6276c70e8e0e859f1c8423b8755059d0e1e17c82be86431c6c25242cf88ee0d942aa889f020e04241c382c1157a1aea094c2cf036a04a4286832102620e64696813114de1c7454e8572873326140068e2e82530b3c0da8477170e372c20e8e3509d2150c1e98df91c6638a469681290731171e45b88c10b06171a714c6e10e5d04a601b8035025238a45904a6f841629bc01d4e339a5a17d42f086e91c661a6c34c8e43870a00ea719ca67164204a41c1803a9bf306d41678dcb083a11dc5c3838b071237e4353803a9bf3299c01d4129825a04a46f2c053001d0e666e78394859f0e642ab8719036a0b3c2a18de49bef24a415e4399873206d423b82cf0e32150c2748365077638cc7218df91bea179c2bb89291c8a37dc15e4e43859e38cc38c81b50a860e6427485f91bfe390c722c9dd0729390e23b892918d138ce0da8dcb88ee2d3c71983e6873306d401c89fd1c6606d416784770e3234b42a1851f07760f9c131839913fe367e2f08d8287332a441b28e3d0bc2367c1cc8dcb0da138de01c83949bd3002c1da8d149bb31b8c4ff49dd806e04a44fe851c8b8f22dc46a89dd119d0b3e0da83bb1312261400582cf0b8e147438e8de88b8f06d44c2898906ca0eec2e38dd91c6d39066888d869c7f27fc71ecd11133938de0da8e3593122614719c00b1a2b0b3c28e4d119bae1bea2e3c00b059e1c7428e42cf81fa04a406d41b5836a0b3c71985c71b9e34441ed8d151c6a37266e4800e9c5317143584d11859e171c6e78e33036a34440988dc91c520f540074e299a2204c471982cf1b9e388471b4e1b869e0b022e3c5c71a2a38cc6888e1b1b920b3c0da8e29169e146c19286249c77322c71ac911001d171e71982cf036a26242e38c7d0a2a38d471bce371c73128c01d4e378c460c9428d4e3584d623840074e33859e373c0da8d111c6304c4717ca9d007534461678dcf1a2229ae535803a9bd738846f583e49c530f4c0074ab38a2a145c5a78de71565386e6e782ce9c1b213417387fe9bd700b4690432184d6187a167c2cf1bd61c1c1908d689bd706d46f582cf1c1a0f6c70bcd691c2b03640074e0d836a37ac2d682cf1c2a38341b283811b4e155c6e48e07001e0f6428d8325064203440178247051238a270ac03904c6097c4fe8c7d0a36003c19080d107b238526e4c03b093631f26d3c9111c0e1452167cda71bd616b40da8719059e0f6c1f18dc9001e389c6e24dc99bd60b3c1f183db0e3216b40da83651b92003c7138e1b0aae385a6afc86b119223544678d5f1079386e6f585ad059e0f8c0da83db0e3238346e48e2f072a003c01c89fd04be098c28c80cf1c3600ba717c3650dce388e6e988a29c0b19e470c4dc99bd60b3c1f183db0e3216b40da83650bda175c711800f1c0a155c6e48e2792522742702ce0d1c0a0e52711c7191bd617b416783e30b5a0d9471185571c4e249e17a89270575388e0da8383043e37ac16783e30b5a14546b48e07019e00bc1448e1b8732091a705c60906310b3e38c8deb0b5a0b3c71185e90bb217c42f78e0b1c1a0e5401c89fd060a0e6470d4e2d9196215c46189ed104938ae37f8535111628ec4464a0b919a236444088d314162312711c7191c1a0b3c1ca803913fa37ac2d683650a2a146c2ab8de7072e388a70bc71110de385c46c4e239c4638a63888dbd9b7a2362713c5770e2221ba711c5570bda175c6e4cdc90aee28044154e1b8586379c28d4dbd919a224c63f88d2815702ac0f54c6190ca318440842cf8e3238346f585ad06ca0b3c70d8dbd1c42146c05f8de7057e155c388886f11b225e44204e1b9c1a16b428a8e1b1c45389626284a49c4738842f98db6877f0efc4204e2188d60ed41f24e1f91b2230c49e88d09c3b219433d88689c3736d417a846b057e379c28c4e198e1e21bc70bc8cd11a6357c42046bb90921aec40b4e15848e00ba615cc2b10bd384e03880529c23219c31688689c1f233431688d29c1b00dc4fe85c69c1737047048e0b00b6219c42d8865141621a2705c83b106e20b450588389c1315dc4374deb836a) (ReplayFast.packedGroup 6 0x86c0ad8e0694d301cc2f5838d9c4233420b6cd5702d90b5626f80f309b501ce039838d05aa00dc12a89fd0643111c6dc42d5864201cc1c682d514d217f454983dd1b713686026800e95270e344c48a930a2929a61908073071a29a46d08ab30dc615ca6fac25f0e19377e6ef8a971be9394e06d8d4509461462728c2db0dd1393e13284471c4618841038dc284cb187c13286249c9b0b8c17687f49c97218c723c8ef109901ce16a80730e5d1a96302867b10a62a24434460590ca2a24427412b840e391c007407385aa0c84302812b0bfa1a9420b841d0e3a2a4c2b580731a5a143401d8ab78d522ada039c2d50642181409585fd083e105c20e871d0d4a15ac54983dd09da01cc724ce45005d391e0d3815a9c8b33dc01d4e39909a20d417182ae80e701cc01d86a91c6f388c0074a93930a0fac4c4802b005a2a4a352c2d50d4a1cba71ac17102b538ce01a86b08d4b0b541908605025617f467783dd0d4a147c2748d2d1c6205f44954e31914238766808dd594ee275c4314d0190d2276c41d4cf78d5230f61038620981718f45f046a58642181409582d50bfa107c67783dd09da1c54680412b8bce29a46d08b4f07ce252430f8d230d4a04ac01d460586420b541dd85ff1b4218142748d2d0dc617fc67b85c50c4208e461e460586420b5430285ff083e36841ee83bb0dc633dc276807500fa17146054cf79b8215dc4318cff19ee169a6d0ca69130a0fac4c4802d0c4a09546a28d208d8b375c3624d959bae361c2d08dd4933b05f415d4935857a079416046c59c7a26742d08dae8643365416ac3bb0e4e0b5423b83e71b42178419089348c3b08dc310432186421b0c23b89851a5a13a4310823712550b5639383210776387412a844713122d3c6d0841f0bc238c4362861d126a13b403e8075125200bc16a800e9c630c8470e8255169e178420f84471b42262439383bb09da24d403e8075181524d62bb89349c3b0c8470e8da10bf200ac016846b12922a4e28d8a9300123482717c337063938761908d370642343420f8e1d07ba18842768d29089a388c6e18207007538a61b5890c9c4735143104e1d9312187a6e7c0cb01aa302e605802e9b8700bc6d2c073001d34a628a84230a3534365a786010d2a187a49ac86319fe24d44324d018a2e236c0278c0b9642003a541cde7058128065008d008fd70dac42344238256379a190c72b0642155c39381290776302c2f085f90846155c6d283dd1b9e2a0c3f58d291bfd2a0e4ff8dc31a191fae6ff87eb001e2a0c16d8155057e13a403e8a931ad1343638682f51a19373e1dd8a909b4b26141f589890a3600ac5498cf5025600242b9803903720b6c6cdc2f51bfd302e2ab83bb1522302c2f18d9a9817301c373860088472a4460584230e21366e3868d9d1bfa1ab444d4c07952229fe2e6842313bb21b41b58856884727741b58a7e86431c9c4a485e10bf22524211841f077633bc6d2832109d22a446ff8d9b060602f43f58c070171366e6cd84949b4b252467783dd1bfe24a417a832109d20af2554ca9111422aa445b8a8d11912aa63f88aa89b371fc46308e2d13ba0dac35d4c0b90da230c46588570d0a23ba554c9dd155229fe53f886293bb27744264aa9852e0dac50888ef023a2da44ac833b1492241253fca8d10cd27764288aa9151525265a783e70d4311dc28a449590d621541b58a7e872f05a441f438d8a862612192c5690ad600ea190c515156600dc4fe425f84be19ec33c88bc84bf22fc34288c682531bb409441b58b4222cc45a8a95116104a609481b508ee147c1b28397076a0ecc6e789dd129216b41ea838d12160d4c12f803b092a1314190839d048e0c9428e85571c390c866cd8320892b1cac1c6c39712920f6c1ea81291b9e27741da81b508ee0e3424a425f84c6097c12344958a3e0d942aa80d10a3a155c6cd8e1c871b25242eb81b508ee04a41cb83b50766373c4ee83db092a17b42d6800d06ca155401480d1020e042428e8e1b0aae0e343888da4871b0e34605449587221a8401d84951c33147407e8554929304a41cb89491b9f0ed43128dcf11c20c9428e81311c7125264a48d949bc700ec2e284a49b370e442b4803a92930e5c1da8129036a25246968dc7072e0ecc1da81291c32378c6cd4e1f909a0b8c41a4de3836a25242a183bb02520e5c1da83b31a5a0f4c4ee8e19001a0d942f1837d068e0a2401d869d1bc614742528325094e091c0ae81891952387c6c588969c3f207c43d8b171005386636786a09b8f083431249498e5625246774a67894a00ea4a4c129072e0ed41d98de10d420eec09889491b9e238434c803a8d430e441c9803b0ad21a842524397836a11dc1cb85430e32299c3978da18bda17e41f34a67836a0e5c2a187190252147c1b28a6706fa0dfc6d083e10c06371c534803a9b8f371c6f4c89d0e1e19e444d4dc7919a234c4c888d893bb04c44ee4da1836a04a41cb8d2d0a3e150c53383bb0bfe39046bfc20d0b8a1882591cb23112d299e0da83970a861c64696822109d204a423b851f06ca299c2d685d71c360dec1a38289048e08346d28da1157a38b4387871112b21bec37f8d0d067e35fc2b08dc69aff22f440f8d7f10a1371e31c868d1209369642c8841051e371a533c1b50e3204a423b8da48eab2324467899111a91c762b486a714cd)))) (q (q (q (ReplayFast.packedGroup 6 0x232644b863311351a5e2ab8e6080e700f4464807302521a5c69c8c7d1a1b155c668ce61114531f628a851708d603440174697807a23240948cd10d2e03442358e6e9193385c01e43e78bc2178c686407380e600f409483e70b8a25b21f3c03d02520f9c2e6846b0a2608e6194832f04720d2401745cd98fa003a1f3c073007a35fc6a74073807a01cc6de8e770bc2178c5a783e71ad231f4016818d001e173438383231b1117366de803d1cee17844a48b4f04aa01cc2f18c7d0dc6003c1f3802d031a377423f855708ae0eec54885cd0dce39e441c8851119623241b98371067e0cf44824e798e1a39ec42683731cf139ee6c58a8b0c660e5a73cc68d106a1d3445c48c9919222cc41c881f10a205a461c4e77807a1b8c658872e9bbb37740d9803a9b7b00f42d68dbd1ad20f8c06c80d1005e39d62e5800f0412056a6dec5db007a175c71085150dc632c42ab8dbd113626f444e4e739706203a738c1d304d90e5e1cb8824892b12544464e6f805e34e61a38d389cdb08240174a75842a0cba039c03d025201cc53a847709d234b4514c34f1452386a53ac6ed007a01cc53a841f09fa396e1a28ca894eb00f4660807302520eec276807d00ea29d472d8e6d1cde178c6868a8d9142226c54688969cdf00f46608dbb14e9396e2eb8dbb8dc61cba53ac03d00e604a463984ed00fa01d453a8dbb08d6348c50d83dd0c02396c1a2876094eb396c2d683e3154a0d3c53a4e5b9cb617f4736c3dd1b75396e1f18dbb869e00bc53ace07064d01ce01e812900e611dc4c2834f0b5a0c9c19482c101b2396a1f4c2c101620aea039c03d025236ec63e8a7507d600ac1f4800f068a0c9c0ab80729cd714d444543e994ea0fa401e8cc11cd6178439786e31cd729d401e83e9025236ec73685f918fa0fac016802b1cd63232736ca7507d600ac01e81291b7631f42ff800f02e631f46464e6b830e055c5f44e67995e241253ac03d0b5a29d42d6803d025236ec63e8e670bb639aa6eecddd0075399e2d6803d025236ec63e8e670bd639ae1f2802b191b0d145cf8c8c9ccf00f40948dbb18fa399c50e86029cd3187c13286b09ccf16b41ef834f1c360c9c1948e5b91b6381e104800e9b7711ac4c4834f0b5a0c9c1948e1b01b2236c1048e068ae300e42b84d999522357e4508d9911391bce3798d5f04820af201ec6ed0079357e37982be98c320344e38828984334a46b489fd14f700dc6f349d584ca308c4ea49cf939e20aa4c3c30911111c7e6cb88a0892b14d446843098a6a230a039c2c105760c24040403d80e616b401e84950a86261c2ed85f30bd61c7c6db854308ee147c1dd8db514f6217a38fc721092b1c7c0398495007a176c4c384e90bba11dc2d68c208e3f1b8c24ac71f007a11dc03985ad092a17ac2f6898709d230864958db694f724ac02a84e1112622244468b03108d1c7e3938495807a01cc24a83e109d211dc301851f0732228442f89db1061125623b85ad0aaa147c42f88a113b629bc418403d80e600f424a87070e3e29ec2eb85dd1b720d6c2358e091cb6396428a8557137929ee01e871f00e612543838a7b07c624fa53dca7b1c421cac451825f135a1c3238fc71f092a36e423585c50c3d1c7e039803d092a1c1c53d8c210bda1c7c1f18db898431c1c53d872b0c0529ee1ef893e892b00f40398d5f14f6175c2f68dbb11461254630889918421a14732c8ef10913086433881f18422142731c8c9104623044f688549b7700f40398a7b0bda16b473183e31b75398e01e807314f6175c2f58d5f1c42228c4d68e618e1a34fc44d4e5f9252331a714ca971c52219a72eccf50a2d363e46988cd118a209c6c788589cb721a402d883a9cb3219c02d88389a2f345c41d4e5790da14d442e4e5584be394e4248e4f91de217a724c12f024e1462352c6a50e1938a64de88689abf357c039803d14f6175c3744d5f80e6357c1f1803d14f617b42d68dba9bd71b0c6e74d5f80e629ec2f58e211509308e2268c2299af081c665c27d048d308614b82e51c512fb62268c2085ef0bdc15d4a7b807a1cba38fce2107ca37ac30f862504ca00ac0048e53006e1ac201ec72100791a5e28b851b0ad227f21c6c31d045b0c6410dc1190189080635e822d0d6d07a618e831b04a60802056c0cb005d00f601e856b015a2fb428b846b03af1c546e740ad8ad600dc66b40ab8076033c67b802e807b01cc1c683e107c616b401e88f503ae1b8c30180ad00761aa467b8e4f04fe188401784ed14f6033c05540ad825201cc1c683e1007a075c37286e30c0623d404d80ad0a2e1c7c71b40ad9bce036c27680fb01ee07a427e40ab89fa02b4055805283af0e3401e88f500e616b40eb87170a2d075e34b8e2314863914552403d80e60e341f083e309a616b46b48de709da1c9c37186e50c0613f404e8ccb1402357c41888a11b020b8c1858cd11142180c2d6812913fa00e40eb802f01b608841428009007a087c1238331113a1bf437f82af0c8603cc56841d78b5a03ec07b821b03ae0e8a0f4c30b016607a41d14a93908e363c40a438d80e60e3438b88f515260f7c28b87151c57388c5218e489b57018c26f4d978a6a220a549ce2114d3099401d438d80e629a437185ad0dca0e342f983df1b2e38ac66889fd0ad2145c6f3892b10be36ac19b882e843727f401c8029019e) (ReplayFast.packedGroup 6 0x20045cf815d038e06440ca45ad8b5a244428a851701a232340c1817b005e1736221800e8b5b38b42cb851f0dfe1bec59482330b5a0d943878df90e22309c348856110f6207c42888e305ca066416487a90db2325c32545ad86a60d142cb88f1064e03640688511191a15540bd84570432092400783b907de26d4428864b148e337220bc2930326054a1f3c44900750d4e0168cf883131474236834f016b0ca41968263043100f610f86df043e1b8c01e40738076035c28e403d843e01cc05a854308ee0d4c1f685e1031200f41dd8d830b8a23821a9c073016a150c10f8189007a17641da851d001611dc2d685dd151a36da0c4c073016a150c485821f08ee0eec0c4898907da371c6cf418980e602d42a18549043e176423b85d70bb6131471083e50a3a0ecc6f680d71bc504a6440895711a502d610f85d900e604a41a98189007a02d41f3872e816b11dc1da851d01fa33d400580db024202fc28f83bb082e138c27483d31c82178c0108dff016a24a461482f5112e2aa464288a0882f0eec6cf83ec831301cc09484171a5a17bc20b807306a634b428f83bb0312371c7204189882e176428e80d7043e01cc23b8353170e04a469684e9145217842f18949001a062469e8ccb00761a7471f44178de60d4e039812906a634b41ed803d0bde01cc1a9821f07b600f469685ad0bb2147406c8e7486a7087c2ed8e70843f1bb462087210bca105c4c4807308ee0fac2ec8c410a3a152400583bb06a6036c01b821f1cd2360a10fc5e5082e2624039847707d61764620851d001615241a980db006a242c54283ed0bf20fac00683bb13fe087c6db8bc30da205742d2889686a7179420b898900e611dc2ec8c410a3a242c6f08b8702520d4c6e380d70d8617fc2a984a5007609ec2e646c38bca105c4c4807308ee1764620851d01ae242c1a98de1170e04a43618a7e9883179420b86f38bb233ba20bc6f30e52105c39086f2882f105c01e800b00e61bcc2a483b50bb2147406d8035006e242c1ea800d0b5a11dc395893f0c0639a41428c408de7105c01e83b50bca176403984771c31107640b88991136350c424441780e604a46cc890b14aa04a40398d9912162eec2888d890de6366420e841700e6242c1a985d908ee04a438a8327094a081470346f39b3201cc4858d890de617942ec8477025238841f284c50766147406b83530e2a29fe53f83269cef12d44384e718bb201cc23b8e211c31362637985ad0bca176403984770252366448585491b3639dc20b841d1b12154c7388e0787aa26dc7034e779c420f942628dc70766154c28e84a501ae00ea6ccc07308ee04a46cc802f01a2314a738c5ef0949381e01d80d71ce2003a6ccc5e500e611dc67c46f38b5a17942ec807308ee17ac71083e50766147407e80d7005e1bcc1a986cf0d8629fc36846f38bca01cc23b85eb1c42176470c45f7902a066442345e59c0e1b742ec80730bca17dc2a1854507761bcc01e800b076a147406d80371cd23662379c0730bca17dc2a1851f02520eec3794e3f8d9e1292703c0730a86147c09483bb0bee17942fe83d3007a1bce3798e3e9b1317bc6e34a7f840a299a379cd2d041a1bca2fbc0730a86179428f8a7f076a2a142fb4a7f80e634b423b8129007a34f4194832701b2381a2f2c0730a86147c09483db007a1794450872393b20c9a379cd2d0c4a17be2888bba8bd30a2469e82468bcb0f6c69684770412385462945df9a7a0caa2ecc5d90dba29fa2ecca7f0e52177c53f80730aae11dc2ec85710bd20fb42f28e110bdd17a653f86df00e634b42ec85df0a3e2a1c2f485f7914217d644d89f7112d17a6039850d11c2188c106803c8bb3177c53f80730a1a155c2ec8a870c3e17ba2efca7f0e4601cc53f85e908ee17d41f685431a5a13a42fb85df0a1e04a41dd8e7917761bcc2bb8d891b812fb64e2885a94ff29fc5f683bb1b0629fc0398e770aae147c1ea889d138a21ca668c8a1113a301e4c8889a94ff01cc23b8a7f17da155c39388a3180e0fb42f08e60980f175c6684a7f97da39dc039851f07760f6c2a18e4117da01cc2a18e7b1cee151423b81290e4e0f4c1ed85570776301c2f18dff125229fc65481249cf701cc28784770252314a5f6ce7700e614344708bed04ca19d401d856b0aae1c344514e7980e614345424e7780e6143c23b812918a600f2738c209065d2a4642f8be11061282e29a88468bdf0eec36f8df5141617bc5484ded8b5a0f646cdcd3d199600ba6c4c8670d5a218a039c6ed00e52a364948a8305820aec0658303010101ce03983b5151a1452621c28b05f60e8a541cc4315052a3603983b500163624546851b04aa37b26bfc2e5108d301e1dd8d7e94ff30a460385e31522366c53f4c078c020a2c1d182fb180d385e13f83a303b609b26e4c62b15e536f6417816910293626546834b0e0e2a3638b8a8d0e5d34361a38ccb840a332a546c073076a0c8c68685d707762a326bfc697152129a637c84e08b9b08147388246864709546118a6880e71bb41918073007a04a451085cc99031d5c64045cd9afe00f409485cd0a260ca2191cd7f00e600f4094832308d6144c53a83230a260cbc6c4820d025e003c017810500a536261918513065e084c6e443238a360c8c3124d7f807a01cc6a7820d02520c9c039803d068e353a69cc1a704d9)) (q (ReplayFast.packedGroup 6 0x3b425b858095cf1acc45087c9139a065c203855f0ac2238c3ab89030f9a14ec25b86ff01da16020cbc1970d223282547c4670b41296e106802e93a7083459088ff001d27363238bfd194d064e2c183170f9205a443085a512061d2c3a783c10f7a064c57e8c1f0e71247e4858d4e9237111c23e4861867e32623d3c53919091ab601389030f9e238c25b81150afd17661dd89cd043d105e11b8cc2868326a429a89ef16ca1762094c1291135064e002819307ea170218bc3c90c8e1682094c12901820c5c40e88b1082e218414f8c870d5a27dc4d2816708c603d439f87a70e1a1c443458ad30681105e45884ff082e218639588c2882f321c35689f7134a08bc23180f5004e1d2c3e583b1123e15845ff43b1890e2fca18bc0c10c021a1416883170e1a1cac41283af990e1ab44fb89a5136a32bc613822f08c603d45d1431793fe101c61389b50d0a3284386811f091606640cb80330eb61eb43df837506420c5c36d432189160ec41fa4317853a0c5c57583af12350b46060889682531cac0944203936a122c4d886ab1342309c08f8257174600cc4718b1f00ca1eb4619837516820a3c36d419597721852094c0c10252230c45c88cb104a37f441f870d1942065c0cc8203136904a606086010252065444d41c38f660f2a0cac9ff0386065416284d313fe101c34282d11b52321c4fb89a5123e118c11780f51762009c3dc42d18d0a206c41a870d136a35bc101cc270916047c54787aa825327fc09488b3117a20e440f888b05d62f4c0b486490c8e36a43f78c35078214d45278b330ea61d3c3ca87390406105a0e9c68f15ed04a64ff81290387207441b8da3116104a60ca89ff0d0a0b142bb8129190e26943198cff0662184c1bd886082531a1440d8daf0e1a15846b78129184d06560ca881d106e364c458419593fe1a143868557026e206c4e3884c826f27dc52d891e82531bec37f89f70c722b9c41a40c183a60b442d480c10cae06542db899306423822060c2d101820d6c66481d305a203046cc872b1b1d03060e982d10e56234c46288cd0cee21046f1886f1c120a440df85f3110212d40e181290402274c48083f3049609d43cb87990eae240c19a80c1026e0c6c08f857e9bc7074c168872b11a623144668677032a18a44a580d10f5e363c2f986b7096a22026e6c07509e1264e6e68de283a716a416881d30cae16dc4c98df9064305d40bf8d2112160c826fcc5a905a2074c32b85b7132636dc6f6c35b1bc7060c4858b2a9b9b090432b817b1786111c69041d39b9a0b440e98d9985ea0d6c15d85ab0306242c38341d39b9a36644c982d11bc617cc12f8cdd1bea0d942ab81d30c521c1428a84331b3e18442c58879133622fa6cfc8c715c21ada0e9c5a91b3e1c1c1af8ded03a616da6f6ce5d1861378e4c98db69bc30d6c3834dcd9b32264c72a4d9f921605fc2db499385a206544a5854901a2366432b825f13261c326ccc72b05a133e629f853d0e95237e27a88de975f06045d785b69983023c0074aad8b1a16f248acbe1126218a448a431391b613c2168c72f0b5233e418986510b6e3304374818302f619446908447005e113c0078071019e014c1688aac955301f45544d89866e0a4418c4d4385d60bbc3f9431391462284660831296e30ce419d831508b62b4a189c89910be226c27f8685136a309c386848b06261bfc37e84670c762dc2189c48b0b161a14189831515b2185422d83b108721e445b345a98b52087a67cccc10bda36da67ac81d106e2a3c4324cef9a7a356266ec25f0e1d33561a3823b064d332e23d851499831cbc3638194991b34b428b4c6b90fe14d44384bd78e320c9a5c3c37b064d06560ca803d0b6e2e1c0bf8c6a970f065401e85b7170e180c5eb817918d7242c6584bd78b6e2f5c3ea8185048232243688b5d188f0dfc6e64c419132309c44d4bd79982060c4854b878e5606525aec18504823352554cd2d09e12a3628b851501a2110c0174195832a1cba53fc8cb13a6234252dc51f08661452476c0d912222eec194851d1a5a0424236855490c307dc19346f389e2311c27546d191da003a15bc03d0b6d065645186d1032a1a642f6803d10c216dc0bd81b90de604c40978a5b056e3942470c3031aa1218643086210cea287a368c1950d321a5c2f6803d0076035c47085b7030605ec28b851d1a5a111c2278c530aaa003c09686d091c31a5c34c803b0b6e035c3ea862511c2111c6a787d511c200bc4abc10906592386120832c8de71a6434b803a8da3041c02946998d362f5a34bc44d0d32187a0cac8a30d2e0652361c33d16b917be342889a8bb334cc37f45ad867a1bfa0cac8a3032a17ac01e85d90b5a179627584f100f613f22ecc8a11132179428a84331136162c34286110c7617622f2c51f1a5a1bec110889b0bb31a144da89b1184e18e438682571062293c5d14189801203644888075031215040c18e1a8b5b34b40c185b6838f1d5c3cb8276832b17ac2f686b3007a071c2d68195114516b61a2837b05ea31ac478832712f60af461480d9030605ec04080a70432098416d41c79146226444d8685136a26c4386848b0e3e205c44188731062158459983f115d50656731829f062238b42d6881d10f222f4444884f061226a41728a470dfe2ca431c8d3301e203b426e84e10b021324265840b014a) (ReplayFast.packedGroup 6 0x26d4613892f078e268431b8146862727fc1d7831313fe0ebc18b829f150a157c2b08b75135626a445e86491ccd17a614480c113fe04942fc86971186232c43f88910d3226c44da8c27125e0f1c4d086370bd11a5e1d78697062714d41894697875e0c5c188829f135614d44d4887b0dfe0f1c4ec8a6885ab2a34007414784ae051c2458ba305aa2d9a1d7c889075e222a2f4c257028e2e8c5ce82d596820b52189c9f70dfe21ec4458839125e0f1c15584e085131b1c2f485570f9e30a41448d2d0d2e3232144c5e901820c4c43188b9051220d46d789da85130c4c2f487cf1852155c14485170d2f1454223802f0196033c34b800e8513049406088b91b5e0c0437f8331126a30a400781730586041c14443138f9e00f42f486070aae04942fc81bf0d660c4c34d88c310fe22444368583125e1a641188957053e0a440b187df0db62bf423387db0c99255e448887f1186160c497869904620f1c43686070d6613fc2af856112ae2b1c16a8af492af1b642658bd1028e0524650870b0d220c7c18c875101ce2d42189cd2d191a145422383128d3717a43e78c290aae1a6c4ab851f1cae317c0078697021a157c5ba85350a7222244178caf0eae2ff65d5874a92af1bfc37d823312ad1a6e3e785e90aae2ff434d8c5f8a2e14540678d4c8d37155c614800f0512346434bc6970d3600ea61ec2d50ea52a1642d885d1cae21946628a850dfd2ff609285e90f9e30a42ab851f17fa1bfc1988935926a111c01781e5820e079453749358a3a013c49a41e583ca0af2614c00d1aa92ff628f86ff024a1f3c198800f02e60a240838d7085130a240174a858c8e216c42e83c709c227660788d328d371a6c71147cf8182225c3e788a0937f113c1dc89bf153d1f3e2ab85e917fa00f43e7851713b2013c27849d98a2e322c014802d1bd6036a3e7c5e917fa0884092851f0f9e255e37f86fb0c8e157c2b0895713b60cec733883692af20ac4ab88648f9f147c0be89d913a2147c14387cf15092ff62f48557114204941a98c8b17fa003c28b80d51a6e30f45354bfd850e082c59089bb0cea0cc437f8e5711de282c0d48e34950b27644eec00f137705c410582468fbf230c43f8891107e160c1e3892f09b6058c26584c90e722bf451f87df0e86138432680631375274e22787d68f9f113c54247c9860207aa2f4c6c70bd11a66461887f198a22422f4c5570182049434c87c911721f3c09489d3005a08342f447c98aae1a6409287cf025208344ee88c30f92274e28f85170a2a035c22689d28f9300b42f4c6ff06621f242f449dd8aae04a410689dd0aae04a41068699001e0d1c64449758abe15844e68957949e399a3e7c1250aae1f3c6a785570d32255c10a821317fa25d42aa4bfd820e034428e844d001e2bae4768d090075255e4ab8aeb0aa9255e068895695d7111c3124699889e1a5c34c807292eb111c4ba800e95cf343c01747cf86a60a1c645820d005a1f3a4eecb211c6a19d468549d38d3200ea3e7cd3d0f9d26ee00a846108211f3e12387c9991205c400746ad869a0a1c106817d048d12de01389030f9e238c25b89ba8c0306e416d4125824a227a144c4471509074e4718b751205064e62f8e14825334b46a7412585a21cac36381d301821804094819305121ab4092857713a62192092c8c3007a237c386867513de1c441b28b5b10ca18145b282f51252147c6148aaf024a3212356c0c10d66180409481930512074c01e87c9104a1ab42bb881113a71c441b289d28d5b101c4f789cd195e25c43568221155200ba3e4c0c10d66180409481930512074c3e486b3080e1c441b289d317fa37024e9c289124f34f457b47c9880e24a4303819712e21c441b28b5b0f9221b44ee8b6705ea249c3d48c29155e057409a802f125a117c57347c98f9227344b889ef0d590dd628f8d2d0dfe0834198832683a70304300812903260a240e988988513194c22384bf07ba150423e41d38d8e074c40b424f858e1b6a0e9c03d0b060304300812903261acc0cb824f03a61c2c2de89c711421f244e6848b023e00cc3d68cdb06e9074e38782890aee370441587c9149e15840e942898e1e19d40cb8557190a147c69682211142256420389cd0dfe1584471875715d6240a127cd3d049e19d4387836515ed093e69e855713a6093c6a78289041a2c846f8424f9a7a093a642c517191637342788dcf1b59274e2ab834f049e24444e98d4e849f34b41068c850c45064e0608601049e064c458872b1186222420386b3061227bc4d4870d0e222ca4323864904b61ab20c9c72b03253216288832c8f9b15ec2bc81150eae1f3425b83c908c2168260fcbc30e0d064e12780c10c02101c3598193110e22e46d789ef13521bfc38689710af208cc34884610d59064e12780c10c02101c3598193102a20944f789cd135232bc4b886490d59064e12780c10c02101c359819311222ff64e689ef0f92065c4b886ac97ab27341a0419381821804203824f0e1a1a3c0c988a096e714fc5b94193939a064c1a04b5b869e2bde194832701a2296a127c72b049d2b9e110864c849f2b9c44c424d849e1c3c126825703892b9e16880c10c02101c3598ae7102a20942af85610a6a27344d48caf0c92238c3ab8af712061f345ea4ae785a20304573860095ef157c2b085350eae2d6c37f8aeb8f9a))) (q (q (ReplayFast.packedGroup 6 0x51e12f820304be20ec41c882f147e268463186b912ce37d46138be317e62df43c88b9c80b3062c3638697018204942fe803d03a6097c0a38059117e1f3c45e405984be101c0e1889d00b213c42ca85170aae2e0202cc25f00b218ac63186b70866129c23e8db880b3258412f880311160bb412880631866097c5c08cdd17c615d42b08257040201620e1c83b0f9e20e20a3c12503a6097c06089ff03161b1c34b85fd080e17fc28f85430a8e242c0a388bf0f5222f20a3c25f037e125c349814704a2222c42e862b0522267c56c893d0d6e32b41d58b6708ba070a0a3c967028e258224bc25f06aa125c101c883040609464b389610d9e200c315899f124228946138b3319660f041288c048407201446382ed04061c32367c2ed00c6263c6198b4117021ef419044979076125c41c41d3807a062c3638697018204942fe84070bfe06fc0e9883707921b3c6dc43c990020bb428f8543121622241108063131e30cc2708b4115fa0f243a2874b003204ec05246cf888e1b3c48d4147828e1c320e9c1d30d2e04946dc844713a91a4e41d8805111a21a4176806305221b6c1e282af0992132c0b1816b066a1ce447c874f0a6613820e9c58303161b1c34b80c1024a17f420385ff037e147c2a185471216088449f82850fca19ec4b089671106074c386848b028e1ff442f856100c60bb45bf8b1f1671074e10688ff03a5051e245882b0ac22dfc47781470d25074e14281d290e31b644e447e590762234599883b100a22341768063131e1b641e284e102ba23e41238997041a21a23efc5150866318a3edc26102b206f20c5c18b11311ea63d487cf98c626f421989ac8f53151c485893f092f0a144f2815d048e07dc490418b83161f3406081250bfe17f4185801b12c2063c3d4862b1135062e3e680c1024a17fc2fe86970616006c3638497084a107c4b0818f0f5218a40c5893f0a8e246a0c5c67b12c2063c0c587068f5319ec50c892c83170c2c485865f050a26ec0f5818b11fe003c644885f11de374c4248365011e0b6a24bc0c1024a17f434b8497127e319c2a38447007a11f4367c4b91cd1125e3e680c1024a17fc2fe801b092e18a43d44497892e1c1c34b44978f9a030409285ff0bfa1a5c185801b0d8e151c485865f050a2584367818f19e2130c0f584970316188a3e6c12511391f2627a84ea8f5319ec35b84a70d9f160c33d85d912651b1e34b80c1024a17fc1ad83010d9e27fc36387070f520aea367c697018204942ff86c7060225ac0b986cf13011ea63148caa8d9f0d6c383865d11ee197c36780711a52113c00746cf81a2292c57346c786020d6c4ce890a8d5b1c1c6fd807711ed1a6e1b28c648d331f5c0944697824a1cba0d3c1a71ab91a4e38786db04ae053c636410181fe040415e464d911a2e8444845e9913a2e8445044d789ea31ca092c1251145121613183288873081419343c589ae1b6a1d7c00901010dd6180817d03d5049639581248683217c1488830828f1d043e08320824b051c0928e60861319242d1822f0df904960608897024a051c44c88a112e21c444e6869710bd04961848147024a0d0446185830bb20dd438687110cea0d944b6800f01b22eec69683ae86eb113c4df80d10a8a146a1a0c309028e030409285f90e220d941ba8341075f17e414583af09d613f41858d3d074602bc27843af8ca6111c1d74341843e2d3c5e08a588613181c0a380c1024a17e43598309068221e44588889118620dc5d588610e1a1c4412d83c50e961f94349848d090a27e21e2c3c50daa325a1a0c8970c0e17e40df86b30b060d0443f88910d3220fc1e3892f02d6058c3ef84670c9a1f6c3f08afd18790d062c185f90d6632bc4b88439110627342c183c7125e263411885e9068110e621c88708bd321840b1874b15fa1b6c255c2a509bd0c263038147018204942fc86b30bd20c2446188b910fe224434c886d0b0625c449782310e222d9c3d48afb0c990c262f48147018204942fc86ad0d3621e4444886517521c34388825b06de0c2425586fe8d5b0a7c2fc8877110e2bec1a0469b8bd20a7c0a38971139a1c445ea885d0d2f2ea466d45e9824a088c0a3870d0e2219d41b28b5b005635da21ccc6b0f990a2627084db00ca268a111c6550d59074e1068c8913b9064e0c9851c828f030409285f9037e13fc14489ff028e22c46ce8877116622e44d889b5184e095c2458b9d07e2047c3ad878f0f221e2c4cc814d03420dac5dc863b044a1bf20a3c289018227fc09285f9037e13fc0a388c3119621fc6fe89b1136a309c12b848b173a0fc408f875b0f1e1e443c58999029a06841b58bb90c6e088c2d14147828e0a2406081d302490c4e1a6899c83a727fc2ec85f9062617e421c88671752074a1d7c6cf08f9074e45e8867139a32bc2af856103a50c4e2ab8439117a273465783af1a5a32344888515151a034406b800f005e10fc01d8281034e17a441c8bab062517a60b984f100f6007c3e443af887206541d744398aae04dc342868b1a2621e21d7c221117a25d441c43138abe15846404195805a05f472f4147851203044ff81250bf213fc0a388b11b3a21dc45988b9110e26c44da8c2704ae122c1f88b9d0f1e1e4429a89a90dfe18ec31c8b71087206520a3c0c1051227fc09285f90bd20c4c46188cb10fe224443686991362) (ReplayFast.packedGroup 6 0x51a114c6a904510dd614283748d8b16ec36249ad852238ba338c47b0ce111661758b42876311641d849ab85ea2602225c0390895268e22c8bf2876b0ed46224993848a2be24c6c30b19d51a2632b85b2833719fc0cd85be833f1a240cf8db2930f01040f448ed8cae16c447685b292eb195c4c985b292d711bc3374957830616ca4a7c917030224d60fa81f104fe06f2499c7250e5a226444e88a3158219ec727491b83020bda48bc17b18b50c3627b830c91f301b415e48ed9c4222061328c3f0c49193632688868103013c07c80808fdf1b6448b82bc8fd70d6468f47e5906a18ac41c47df80b620da16fc2df0fdd1f7613381bc8f9f234433d88d88f9b22d433d88ba8f6f00dc719471d88f619ca376ce4b11751b1612f867711991a4e1e388808c3b055400740598dda01622f7c7eb10b916ae2f788a28b53222c3428892892f0b7c41e405980b2227a02fc06500bd12564a787068893060460e438b8a86080a191c8990cee2272125c0370016112406d851c81f72cac28b824101f600ba02cc0590e42006210fc463151d084641a8583106d07f60be82f6826f1a9c5364109938e1b9442b405980b21c5400c40f782fe2c6202cc8a100320c8c3728059026e03dc2f9810919a212544c382d10a6a2a4a084c01900b21b9409b80f70be604242d481fd0a3e395c28a85171916111c10880351bce38ac31485ab043d084624b8bc7019600ea0fec6fb0dfe18a4198861f0c42125c2db8447089e081c10880350faa38ac017800f00e20af402983030131042601b8039089a187c5e3824b11e903de07b81370646180c02c871f0b521bec31485b70302383a07bc05900320c8c1c581fd00b216a409b80f7006a125c31489df1a322f1a07bc5a90646180c00c838b08061f6401d81090a2a145c2238e2b178e186c07b80fb1c2d0426301827f0b5206742aa810301fa042470b83a30a3a186c649440186022eba1c5c039089a0484313861f042e196400681db898a100438e413780b20c8c2d4838b03b6080c240813683b716a40ed813716aa145c28a84f109ea032c06a84330b2a1874017846f088616dc0bd800e8c3b060c2db86291132227444d84258b162a5209bc51f026e34b20edc48116aa145c212841903b512062a28d2d178e187458c438b8032016419186e50b52180c1c5851f1a5a05fc51e438b8bca212441882e3122a217a0edc0cb178e1f7448d8dce826f1bec31485b70306383a090c44d0fad016609083230bfe06fc27f81db13fe375c09b88d1118622e443688cb112219dc0928d871342184430986b70d7212045f981fb00b209d209bc32303b604846eb81371135076e00c871503b622820f2c3011bed076e19181210bfe079428b8515088e0e2c0ed8083032b065446d438b917e22c44c389d683b7076c1c58583116a36bc37f8a77066217f618082bc8717076c44e88971ada275c31e815d043f2f84495869283b7218c0ed886883cb147c37f8331033a15540f28d0114ee218c0edcbf110b906762238d7882430c8c0ce89ff0bfa048446888c31172232c33b87df119622e44688dd709a6101c27f851f1c7a184435b8b1309022ec44928bf282430c8c0ce866b007a375c2fe85ff0032076c1c58a810df60cc428f851709e213ac09084f50b2a0c041d181e10575076e191819d1bae277c10f419d9142006419185ff0bfa06740fe81da83bb0a141d141db8e2a07743628c8b0a2e095409080d50196111c007802f1b9e082c71a8285048a076c1d146c58a3e34b42a087d7089e27d437f8331050a00d44dd8621001e30fc7138e1c83bb077410fcab30405077628f8d2d0fae113c20281dd13ea087a0eec541098634b4142851f0dfe0cc4722823b0076385c1368c3b03ba32fa0fec389071600ea0cec1fd06461f346eb89ff00321b14372889b11421bec37e84951cae36bc505898708c60ce407a833713ca24046ab819c826f1bec24a8daf130e19dc09b41fd86461f34335803d0bfa17fc01b89ff0406147c0fe88bf1162275c46141fd89a6375c20381bf0a3e34b471e82210df6234445c886d119619dc30986b918c607f413a87b717611f361918019089a1f343f28ccb0f9e19ca3f2c44d00321a9c30f47cf86a623d23e6c44d00321a9c47a87d71a591ea61c988ed001d1d261488ade8d9f060c69685e48d8f11b428e46bb8d761a6640b869785ca2122349c535105d080e1018516892f188461f85b68793113434c43238e4e0062168ce6b119509461f38452849703f428e844d007508a61c8896d001d080e6f384f083a7113c19141c380522aa20c5c0771bf5051e03c8cbc824b19fc650824b0d71030631f80c10e95006600c88a2818330cc1588afd0b3e137a052c67f0d6a2cc4471405f80ba23e200cc01905a101663e2879a8033006444f40238b0624b447c85a08033226406081250bfe17f420386970d8e062c02c81d30c5206fc27f820304be070c44e814709a608a43e780231006329c4b382ed0276017c1d380a5079600643a487b8828f097c2c182290d6e051c29b8575144a222a101c0c1024a17fc2fe84070d2e1b1c02c8629037e23dc07082030f9a08a633d892d194e1adc583896702d612b401383a70f820fd2101c58310762d1c2d186b9162625841148cb302d9074e31481bf09fe147c2a1890b0cbe27fc0a383c9106d)) (q (ReplayFast.packedGroup 6 0x17cc00e4109816206341f0845d09de015438b840d021212cc31482cf1a2e0b8c1478ae289671c5c0c680b107c210340848d2d0a3e0e4c6ed870306620c9c102803a88bb1c5c0c686e301620f8420685431a5a12cc231845d0c5225a42db85f30faa09045f944b3816213d400487a888c700e405883e10da22cc40bc82090be606ea22ec0b10e2e06341f0840d13be042637185431a5a02c41f088cb11a2230c2c5867708ba0424412445d8be62cc2206c5171222034437943938726035c5dd418d8dc606342a18dd70a3e02c420384d30df60e9e6eb88cb11a222e446186770d6e267c25684b314fe0e9c1e587b10f760fd20c6c7170a2e034428a891101621bcc1dd8da718fa27f410480390dc61c846eb818d1c6a063c5e0418d837606345eb4367983e0d9c3374379976224944d14367983e2f0c695434788c611742bc4125824a230a125c3f90771076e6ec8d9483af17fc00e842a81631b74058889e824b22fc41b8865181622c207dcb2100721134125800f0c4601d461f8d1481631c9c07d86dd0e2e075c3718059107a076c058803b0dca04341a38873024a0d9c1dd86cf0b690d9e424889d10be12d45bb840d07e61d5c33f83670d6e1aec3148bb4824b227442f84b516ee225c31e86b7024a19f43ab43478dc62262058c6dd01621c5c07d81d70dc60164450854312ea322c4a485e483af03ec38b80b1025200b41a6838115ed03ee1a380fb0dc61c5c02c883d0e12076c4e0803b021a075c450856710fa20b442d8b77066e2f844ed875f0c5218f428f88770a2e16cc05f815d12f226b461c825306f1159e086867500b213fc42f889d16ea12d45b786b716ee18f432187d312061dec44b84b50d6e18a44bf85b307e605744188567126215fc176813c83af1b8c38b834701f6016437281d693830d1c0ed80fb0e2e20f4058803b1142217c41888f597c2276c314851f0c3e322c28b84471b9d076e38b80b10dc623d4226824b0a82076a0ebc8bf106e270443240fb8dc61c5c02c80b10a86145c645851501f6111c06588f703ad0d1e38b80b1025200b41c0834715ed20f638b80b10dc608a4546883d0a3e34b467b8629006a016407d827c95231bec461483d8e2e02c43548229006a00e464585150a2e080c223883d1c552a3639088a1113a02c41148a8d0a3e34b467b865b1ba92a3605886a9045200d401c87171916145428b84471c560e2e3148a9081f7150c1c58c8b12920f8c07d86889383230c5e8884f17c230e4314863d02ba16cc458483d88f231245e385af00fa24aa1c6c1f70719086e10d831c850f0a1c0be81f48d8f129c4e040b181621c9c2a1851f19a109f637d88a081631c9c05887170a2e145436e872104fa1b1c4e3846b09da13f441e8929195120f65ea885e8d8f1b8c38b85150a2e02c4390827d00b210cc36e85e50d8e080c06589068d8f217c6eb883d18962f84450427d8702244406880d707ce003c01d843f1cdd02c638b8515007227f401a82030e2e145401c89fd0dba17941c487270a2e1b8c36380d105aa301c27884eb120e165430180b1015e09fc13e8a8d001e2a8c69c4c078e2e1c9c28a803913fa1b742f287211142145c3638389006a13c42758595016202bc13e8a8d001e380c107c03b041e2fce6ed832697ab22745ea8bf2980b0c1c62c4bf3914228ec44d4bd591420cdc4184bd1906e0cdc4614bc193fe168445888b5120222ca435c8b9107e2f4c412483d9bae367c3088585116a266c43b42df916e2354411886b10aa0b7c41e4bbf80ea2ee21fec3fd007509f61a3827d074527a609f89e89773386c1a6823706591ea600580d90f520264488805389ca014a1e4cbbf124d09ee2b486a7079109b6103827b04d9282650487e6975f113c67e424b8a3a145407e824a95672acc1974b5b96b6223232ac20d0caa18825d0c87d0cf221ea592cb25117526de36f81928d8f036448886c7136d2e7624281368d5f09ac35748eb8cf2318a1fec3fd11d52dc644589a911952d6e33c888a96ab162c30942d59222083c10282d496a308345e38624920f2cc448385b096870a3c6674b318b6a090c2d84b1991a618f445d45a98b522222589c2e113912bee14081ad835a07ca242c48506592be633685b0924f10bc2168471098517a63f2883a831b09040c643ed88f20fb20c9c7250e5a064c44b88a311321ca42f441938e521c7c37589330e5a1ca4450889d180e064c451892706ca374a539ca73082d2bd648882d495d701b4046805295cf2a3c01d464d8c9a22220cec19d005d2b7e3318a1484cb00a40c189228327196422382651cd22754708843d03252b061a78c5d057a060c03b802e807b16dc01e85b295672eec10c40178e861d2c00b816503952aa629b8a95827615ea547c393151d2a4e6ed8a8f007608a611480d918192a3e06b8a75006a15ac3d4844f00e508a635482130452113c3134a858e221c341b2867512d91936326889294db17cc62c4a6986620af2525cc3f0c41008e5998022947b11d42614a29850a05fc4c649339266227a50cc0650a6e13724fcc06509b927de320816b12591d36346874c93eb2dbc62a40ab81aa02aa4eec3591a4d142e263850a8d8b1acc36240c18c82030209bc0d915d502ae09b80aa93730a7c4dc419b8b1e066a4ecc02d1451271e2748c20937f162c6b741478a8a) (ReplayFast.packedGroup 6 0x2b411480530e421aa4124855710be1c7c45088491a8e0a5c4f786fb16de15e42bd8629156218841b4810f03ee0c7a058c657056e1a22056c72700a6226c44e87210e3e264445040ab9cee2232029c72700a501fe17f801b15f5014e08480b100a60f841ee807f0e2e1b8c0568721026e016406780ab01b600dc06a851715d6138c1e4820b0039036e01d8a6b0d4e03ec69640ab8162014c1f083dd00fe02b408487170e4202ac067c0cf0ce502b605880530e2e1b8c03f83dd07a6042406d8121001e06ec056412180a601fc38b80db021204ac01d40db821202c41e983dd0e4204ac1f0803504521aa40078e230ce609141218a83058213a428b40cf848a090c4e8407f824a014c06d80b107c2033c084807f026e048435381470075048609280cf01b604240ad8a6b024234b20adc05301620f8406d810900fe04dc0a3c0d5069a145a092c053077602c41f080cf01b61b8c084807f026e0f7409280ab0c52329c44b40ab815633dc646413784520752067c0db00fe02c402983dd0212150c28b80cf11ee02aa06dc6e500a60eec05883e1021215a403f856b007608a439086dd01b61b8c2e381250aae1aa40048389112e329c09b86291a5a143455b413787760f840928ca70b06176409b8e4d107618f441f413787760f8465385830b4a08c40ae81370492101c4188169028e09fc0ad818f1c6222842df85c108ce12bc31e848d096e20120adc3dd07a609b40f78dc303b1051e412863d104104de434886d13e6218a06dc0b1021215a403f856b00761aa43f68d3480ff042406d807f025709ec16a407f8dba02c402983e101b61b8c1ee83d307760424390812b151e003c37280ad0052171c0a3807f026d051e08480b100a60f4c095800f0dca1c8454780db0dc61b740a3413787ba02b402c83e10776049409b867503ae063c4508e3102e2147c0ad81d9884213b20b8c7f1139e20cc0cc881682b705c40ad41d79942225a0adc28503dd02b60568c8c828f01641f083dd077613d40a383c9005e006c16f8125026e19d40ad8055197a147c1b3858318c216940b48cff072e29dc410415b9402056c13e883482b72af4500858318c216941578cff066e0e5a09bcb210c52329c41a886311ea22e2095c1370e421b74058805307c20f741e98109001e00ec3728d450d52091c3108909005e050c11f824302b604ac4af830f074504de058805307ba051c01783e10e421b8c1dd8109152600ec09b8cf681b7042402983bb01620f841e986e30e42036c2b58569064a1aa40078e23026f18a40928ca7106a218c5f088b881b715a45494053821202c436e871701b634b42a085430dc6014c46f81d9001601d409b80591662081c10581d70d4e03ea0ebc4c3080a075a105c07503c9081e4c98d2a826f08a413d813683b302c402988df02121c5c06d86e30a861504696851f0dba081c02c82d51662130c1c886750416109c27281d884170fbc1c941d996621f6421581d7001e05f410582bf03b2056a1c9c393074e16f41f3c583112d0e9e45888bf0c7a2a421c9c8b912ca230a1c8cd2d0a8a274c007840502ee082c21389091329081e2a181090452081a1a6c51f1c61048608481210075014e38b80db0dc634b4029805916620d321b3c8b510c629dc45c434d81b6147c2a18e3100a7042438b80db00a6150c0ea42d5806e113467e427d90c622e419b8e38840f04240eac27b15cd014e08486e30a8234b40588039006a08a435484c300b21b9424081d5040e002c3eb8099080a14440298426840f042401c80350452075410386a901621b745d7800f1c46101411f81d7071234e20eac059016213d4277842700de2ebc20240db8e2e042464585150a2e111c0ea81c31b9a00bc06d800f0dc606ee0bb820b1cbe06ea06dc0350452036a123c02b00522554339844f1c6d076e2f98d4a836b39345fd87f2832b286c1d14109816206541f087170212076c37183dd048e0eec0da851f1c8106d64ff8dd70a2a10cc0da4247938e150c1b3419583b6042438b819503861b8c02c8907166234b428a41958e42375c37181950407147c13e41958dba1c846eb81090162076c46f87170a2a145c6e6820309e210cc6788037048e2a04198819519f6075a0cac301032a0aec0b985cc848f232c46884251185076e08487210162091c1f083bb03b5091e08487170162091c0c48d2d04a2016459842518bb62cc2123c1090dc607542a1851f0162101c2698e0f074d075638b8189016106361858a7083131f245a541098e2e04240c681890dc6091c696834d07260754231803a848f1c5c0c6810901620f8437181890a2a145c27880d7048e00b41a681d508c60942123c8db08de2bd4107c17b0b6d06360848717016206341e983dd041e34b42748bb91c3603640bb800e841f02c41ee834f1b4e091c63e418d82120634696854105aa083c06c8bbe85ab0d34123c20917ad083e084818d1a5a0d340ea839301621b4401d41d5872210e20c6c7210cd61b7438b81090dc602c446f85150a2e373467880d7031a00b41a6820f07ce003c229820902ee126462e824703ae075471a420f85aa304a0c6c51701ae145427888db087e2bd41a2820e82131c5c05886dd031a0f84206851f0a861b943aa8717031a1b8c05883e1081a34b422e84ef0212118c06c806f0a3a33c424c84270852))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13d427b830b003601b4057812d11ba04dc0b982b9001e0fdc01d818d03e60a2c16980530e5d06360e68249037904de27a818d131902a60eb8073048e01b416b82d5015200e427a84f70616006c0d3818d03e604dc4c681550dca026c397424780e613d427b81a7048d0b5e02c830b00ee050451742d5861629b402c801b061604fc059803500e613d427b81a7031a263409b82b904930e144f4418d851602e209bc30b003604dc0f940a980e613d427b830b003602a4036803b064a09f413f818d034f0064169418d83e6339c05c84bf0da611e421540b985a6014c13640a980e613dc05480b9003200ec096c05900360c2c059827f05960ae44c640b980e613d4169409b8616006c143809b005d02a600d830b015201cc27a80af064a09f416980a709ea13dc00d80190136035400783d10a2a11cc215409b803612fc215808f87a2003a039c0590616006c05c808f00f6026c1248073031a069c0c98019025906361248059031a04fc00d830b0bce0d3401d41a7834e04b6637842d124e11c4143802e80e7016400d830b017201b4096818d027e0924054809b00f6023c00783f9076e0b540d38059031a006c18580b900da023c03d809b025a092409f80a9001e0fe41db82d500762f7c6378935129e05f401784bf00e50b560c980190a2a33cc637424985aa04b400d830b00b202e403d808f0492064c00c82d7050a00bc25c843f0d4210c216bc2d500b2006c18580b900f6064c00c806d011e07cc4c68155001e05f41fb8d67005d0b56047801b0bce0fec21784b9005e0ade0be82851319092604d805900360c2c05c806d00f6069c1248c0500e50926185801b051612f40f9898d085e05541fb800e834f17cc2fc8072825b026c02c818d026a006c18580b900f601542ab812d093e179c2fd801904d215ec51c8890825b01640c6813f014d02a60b981a70075029e2b780530ae5026e04d8059031a006c18580b900da01ec0478127001e04fc1fb803b17be0fe439087290dd1026e00d830b00b202e4036807b011e049c007835b013600bc0be8d8c81370f4421684290bf212e451e84730e0d023e1858077011b0504531405981360c2c02c808f011a02a403b80a7025a0d6c70281e105ae0e8a096c059056e026c2fc85f30dca09b2054c059011a0adc04d85fb003217e42f989ab00e50236054808c80b302a402c808d80f613bc26b847703c9016615b809b0bf600642fc85f301520c2c00d805918ee029c4c08073912e2274450863d19c90066029801880b3026c02882b701520c2c00d8037006a0234096813f025e298c02a8077049210141db82d51106016403989510a9d016628f8059035a137216ac12d1c920b4c1ad83a303c23632124c12d06a601541248da107a210a4239847508d239246f082d2849304b41a985f30bf2049c124842919e211cc72482d3910609a60d682d509b90926093800d13122614724824906620b7a124c1731b1906b62638894824f05cc1ad8d8c81370adc054830b0036026c01b8091027e253c65c8127001a33b2093c0a90616026c09f8a6300ee32e415b80910036253c01b8c6f024e04b46d082d3126a10b40be82b9076e00bc3b0847308ea392419488810e0e092204dc247056e02a4185801b00da01dc05382691b420b4c21683f70076026c13f81ac85a736841e88929005e0a1416942b781520c2c00d85e7069a0d9c01d83fb056e01b463a43678bce0c2c00d8d0301520234096813f001e298c1fc8077085e10b4238835392520774017434d835e09fc0f9430d87f60b6625c842a81530b642f380a9048d0b66054830b057a0b6402984f506620d6c16fc8a114721bfa16cc01b061602a419284f505be0b64161833106b60c32192c4490be6253a186c64d1836228216fc28b0bf2263416cc18101520c2c4c0826d0bf2091a16aca390a4222b2169c2cb03e60e8c16981bc859700e401a827f03e6257c1d142b78616006c531842f085a0504238827d92523594017427b93ca2272136cd5f114509a604d8173035207c2123c30b00360af4123839f03e5091e18582bf02e607944c08c5900360734136830d14c609a437181af0ba2174c6b3800f048e00ec25c872f085611e420d426986160afc0b9826884db0c2c1d082bc84d30c2c15e8357068a2cdc1ac898100360c3465c80b305b21ba40de805304d224243938249914228e46884247811a04fc517423f85da0a5466c42298bb616c2105c2bd18ba01f468d420780ca03b415741118226044416541d9913a155c0ec81ef937a226a0ecc0531145075e1838a6c83ab38a446641bb91261a4c45d419d8bba2ed20adc7f7168620aa0a9c17f1245051e3218bf4819f224444689d7110d02b6434886310da395c4eb4053815a051c372815b00a61c8405680cf0dc60164441871f1142217c44c8849052e2d343938831113a1bfc37d8b770c5216c45da85b30776205c35d815d09b6066418a86d502a62bf20b8cb6f19f227d20adc0530e421c9c38f88a1112e275c44e415982b206da056c0ad019e014c0ad8a930d4e1134479851d06a603440ce415b819e02b448f871914a9051e3718932826f26340aa81bc825721241718830824b031418e4121846e0862087c181060e0aea084c63104e61ae207dc3c31209036e491817f005d03566788d60819f15ac2b4803b0dca) (ReplayFast.packedGroup 6 0x146c5e4861b09320cba06ccbc701a2036421486591a7903665e380d11282196c32b8e3b01b2003c4c981071739036671d844d0a3a03f406c802f087a003a1c8c1070a9a150c03a8237072112de1b88a490e25067620c819c870f01ec1c34269911a22a44688525000609a2259c3ef0ba909c643988971136372444e40fb84e203ec58b446388c6224a258c5ef1125056e421815b10b912be5a488348127024c007435186a23064196804f01f20e42243c48703fe1e543e280330aca0ec224fc5eb15bd10fe1ed85b6851b11ec4c9843e846b0e8c1468235064d0a36146825d064d02c632b8b7b016202ba09cc57b027215e224cc131014d123603b82f9057902be057870680e301c400744818cd2255a23cc4131af511d604082bc88e7128c0534471826e0aea17fc2ff1ab5030603182ed0c8211c426f89730db20302238c06305da30cc2cf823f056a03d45e5446f8c42127431244698b2a0ca2231c521115d11761b281d6889315140c9443f8652335407e802e88730a3c589442d8202050a214c2150659109e348836d0e1d10162c68aee83b70f840ed43fd8b6616c40c183e3005d0fb6405867910050ede121818686eb156c54441d98df623620ddc3010bfa01b41ba84050bfa015420c8059024e06ec5e383ed0c520edc66382430e3a173c31381d904aa34a410983fc83b305740ec81ad1106137c60a8426880b17f4036841900b2049c0dd8bc707da0c0420282ba884f281c4524405848605cc339800f08de0ee21bac2bb02e6003a124c37f064d076643f88b9164e22420ddc02b00520d6403b8d730ce5049e124872b024e101447b412786020d6c15e87050e420c04124805906b6106403b806d024e1b9c4a582bb048625ac0dd8bb706ea076428a43758722037401a8a72837734a455d8ddf1c5206ea124c6e70e4210a42f3801f0bba1c14395835b08320c042e582bd0b920aec1ba8055010205cc213851b0a2e11bc4c4896b0ae2126c54c802f0fb20922214c7050e561c841ad841906021b9c15e82d305760154040824302e6109c28d851708de25ac2b8849b153200bc2278249807609240074427835a2aec451871106ca254442f85ef06d61374290884a8843214c173880488330c04206847908de11ec6e6841906b60aec0b9800f04961ca42f2441b8bc60a2c0f6441988320cc431486fd1141106618082bd057601d40b9800f0dbe103423c8301178a11bc125847b09fa13aa206c301155e24a40de440580562f0c0c543f38d2a194c36984690c3d030607a80c087e3223c29588aa87df1a7c34e803a87d3014c44a43d1846a0a321e4c85f052e21220dbc155036d0ef669684d6874f058c0008c33055a03c4568425b8e1a096c38843a18be625a21cac47909d50e4e27584ed08f2236a1c8c3511a8231921c4c52113890e1631e8a2a86d321dc315887a86cf14f41aac6390df50d4e15882ad01e208cc5fb434d868e136a192c65709610c4e3a6870f0e1a0dc42af8756861b2ca44f0857a85ef14942d642d98bb6175216bc029041a349216ac8930a6a2362030c06109b908f611e83a285a70c0462c40b580fa313a057c477058229bc274855080cf015403d84dd1125010e18083128007131c60b86fb09b608cc07884650e961cfc01387690f721f8c169800300ce0a8c05780b50db5000e00180430b320f32169c4c709b611941e383bd0c9602bc033804300821b6c305850a815f136c2328b33015e1cc215bc84f10b209fe33d8a2284fb23642ad88ac809b1f9c0268a0884f7282c42b426b9146014c0d6c1ad1105099e55c885e84c721fc1e388b88493031c7094247891a08020f0c55b1389075e1aa8328837b267401741a78c7e327209bc183005d037e1f883f311cd03562938a94817328e44568521112102d65e785910c9502be5d28293160a192a054cb250dd9026e09780a6811f0fe41ea842a80e700bc4a58a1480b30c2c00d805905ae02a42f3834d1a0602bc0178073051635ac4c6808f007604fc059806d01360fe430e408f897e0c3434e84790da501ce02c830b00e601b451783a1061623e4039c2d7015e00bc054830b0036179c681808f00e60fe4007407381520c2c00d85e71a06003c039801b0152179c27a89e701aa092a057c0a90bce0ada054c2d700e613d427b80590616006c054835b0e5602e42f9841f083202d413e802f00da02bc0be8375024e0d4c17b87dc816b0c2c4c0801906b60c2c05780b504fe2f7c1d1826704d6098c1be838903d62aec0ae8d25034d02d60368127001e02bc00c835b061604dc0de80b50e4215b40eb897b03d6037c1ce813283af00643908abb006e1ac40ae81e107460dfc0d388f703ab111430f41a783aa09ec45887cd0dd902d60368127015e00b41ad830b01ba0fa40f083a300aa0d6c3908395110602d40d68c7b0d5904de70281e107460e144a9803a817302a41ad82d700e613d427b80590616006c05c828504fe00bc09b806d024e003c09683e9039a1c84374818d870a0b6a09bc30b130102e6054830b13020b5c4c6817d005e05cc185801b03e602a41ad807300da02bc30e82cb031a04b2054c30b0152015405c82bc825b0f4401d83f705b102e6054805500b20c2c1d08a2e815301cc27a830b003602a41f7812d064a02e41458ce9031e22644b18896825b01cc05484150832)) (q (ReplayFast.packedGroup 6 0x27ec16e809d05d2007c411864d0bda1b9c0ba85b115f623041ed86db0b1e16344738de508fe024c01d4019824a0a4419b82b30dfe03cc28f8be10c52054402a89fb0ae213540228171044e2da418e81190a0603143ba876700d2027417682e9111e22ac411801916b225a427e4171808a1354079851f08ce015439f876900d2027417684c3111d0496148833705661bfc0798be108ce27ec1c68571024a1354022817100d20bb417088d7116e21545d586e711820d8418d8ccd15a50d8639f87770a3e02fc28180c51156043428b8bc9014d05c619b86ff17c2119c1c682910ec61da43b8873f1756089c5b488bb063a0dbc28180c4824b0a4419b82b30dfe03cc5f0846713f615c436d812505da015c45b8bcf17f9049614886db17c22324303833705661bfc079846713f603a41c68571053e05c445b88bb189a387c1138b690dce0c7445880410b1e163439d873d0eee1da43ca8125045b305c0344171866e1bfc0798be108ce0a445d58ba50e7e1d4c3bb87690f2a0d840f4852b0be1054644e80e98ae20cdc1488be10dfe28ec5b6846702e2134c07484ff0a6205444fd82b30e7e1d4c3b4879506c20bb455a415181d20cdc1c68a3b16da1bfc5f084670a621d4c3ca866f0a061e1c148829f0db612842cd40e9871a0a7c250822d02a22f8431e83370dfe2db451d80e8845b0c4414f8571071a2f84314863d066e1bfc28f817109a6119c5b68a3b052222ac45b8dbf074214a42d9862302ba2d6415980f30e7e1d4c3b487950c960d820b8c5710c620e3444781710eba1dc443088d707e20cdc37f8be1052226e411682b309aa01742f886db024a0c6a318c3f1071a2f8431e8b6d066e28ec37f81510c62224c4dc80e9845a03a44d6866f029230443c9422d97c218f419b86ff08ce2db451d82910e7e1d4c31387770f0e1e5436d816f0cde012c116463182a22f8431e83370dfe119c5b68a3b052221840b887530ee21d743c3866f0be20abc175816f000208b60a4822c8be3218419b86ff17c20a4426a805d0db6031408c85f082a30cdc1c686ff17c2119c5b68a3b05220a7c4fd82b305da03cc39f87530e9e1ddc3b4879506c2135402e86db0be204946f986e7184a2312092c36d06de054409245f19b1225e42f8815087e30cdc2b8838d0dfe2f842338b6d14760a4427f8c170a620fc4449873f0ea61d3c3b48795137218c44fd82b305da0d82318c3370dfe14c45f08467052218c43354673971a3622337c33705220c6c4d68253171919ae31386da8cb72b64460464d8bda0a2c17d81f48c97027427e46318a0613340a489ac871b0cdc49c86f700a60cdc37f80b909a615c455a863114fa2f842338629149e0e3417582ed102e1c9c454864512061d3c3a287b50742005443a83cf896a0f3a1c6c053149e1bdc19b86ff017218c453e84d317c2119c314829112620abc11887530e9e1d2c3ca87670ee21c9c4548a3b114e0d845cc891507c60f6c1c685d08c63014c393833717c218f449c88a88c4f08c46ab859a8ae315c436e88a28ae31cb42b88c0b113917c601880c48ae31b7c19b87090dfe147c5f08629134e0a4418889390c4e016c2f888950c4613c41f183db0c62179c2d98a870ae2292a318c9a7066e1bfc28f89390dc222541488be10c52188c27882cf142202fc6b446278e1222c43e686e11c8d188e02a82b302ba00f22cdc59b171518761d58b3c8007224c46c852b0e5e1acc001460b9666136c50c8bca82a734b42a281528bff38541964559854627c200cc5e3003112b625685590af10b360c882cc8bcf179c01e425584aa029c28a45fd947e18fc14445fb82d20bac5fb852304562f3c00b45738c7215ca2f7c2411759179e0ba817f005e290c64645d987be10c21dac6890cae22042d883b507be0f5401c8c3f0ba1174e1dd8b7a8ba31884312849d08a1173e01c8e008b9b09cc32289b28b931b7c2e445cb8d8a23122e4c5c904be172c39286c48b971c9446245c984be1c9446945c79186234433b88ca8b831a5431045af8b5e121428b851b093600ea2d7c0d712251256528832a86c301a40008986815f12542a68361015d125624a894b00fa0d8c62744958b8216bc24a45c189e216be1f18c1e815f15342a18705030602bc2db45238c82168a254c5590a4612a42bc45ad8a0210922cfc2f9178915ce31d8a25184e2e8c4da456f8a6229321f7c3ef12be17522b5c01f1ad515a62958002883705cc20d456791922282277c3dd09dd0e0e1c18e428acb1d2c0d3816b0b4d153e4b8868f181d14a62ee80188a4f0b8c147811c8a1b178c14584c189821b4a26cc59d09b1142e0b1832f174913de2a18db889d319040b38b2680c314fc03044e5939a399a271c38510d111262b081150af5000e0018c14878b0a5402e82b0865f1b5436c83c481bb2f1c1fe40c78126031c6f2407580a62752007c075001d0336066800e818f031c00740d381a6003a035c06b001d01be037800e80db01b4007404f809e003a005c00b01b9025e00580968013002406e4095801202520e1c4c70a52325206ccbc701b20cbc27181930892070c03e85af09da1bd415f44e38dbe0cba1c5c8d90f9e1c3a06cc657114203641c544d78a722412261c4f1158613b225cc91700e20af206cc32f01b226da197c0530cae194439740d981b22f1c068865b1a5a) (ReplayFast.packedGroup 6 0x18c40143618876046a061c55b0e22096c666850702321eaa020c04101ca030a1abc94313ce0f7c494435186762b4a19ecca5189107ee36d86110c260a6c21b843503f623ea069c0d3065102e605c88d0863f2ffc3a5405780ae2d1213ec3cb0b4909863738856817302e413e89c482b309840ac41b982aa06e218ec78f11c50c6e02e88fc86331d5c0bc403186b600c418c8cb10a9a083452a835107360e444c043198cae23dc32e8aaf00fa10341cd8c19082e319213fc1e104fd00c62a1803102bd09fe13f887880eb1c84395889d11462264439867b0e56288c44a8543133618a427b844700e9023603c808c824f0d6c0938706846f195c34485b107c60f6c49f84f70ba22cac11b854c85d70bac600408d86160232136c8a1112e2274136830d870a0fa2183c3fb097a10ba182c68111c5029e01c8035014d041e083836305790b8620083e308190b7e49f8d90857f155c28c8aba848b091421d42b38ea61f8432742318be608c2134c1731839095600784ec84631c1411842458f22238a121c07b060e060415f4137826e36d2120c1810be616e211ec6e704bd08ee01c82fb070625f2113c165067a30e20e9c173008906b6120817705f2019a0c9c6fb16ea05e631d86390e9505d655e8823092e21520a1c17b173d00f636e803d11462aec36f88990e5a272c44e4129946a222206cc3e7113100f60d680d90e5204a401e86290cca091411d82431142050c18282ba828720c40a18be110bd050e36e85c90e66228a01ec12901b206b436f86dd114600f40c182370482050c2d88dc5064e0d946204143825206b401e817f048208dc0c186dd1146050c1968c2a82871b7c0c981ad07b604a401e817f02f2060c36e8e151b6d04a606c81ad0dbe064c6968143025235a41f188db02e9050e06c86df032634b40a18d690dde0e4a0a1c6df032634b437784ea82531bc42d840d9835a1b7c0c980d9007a08f469681d318460954223802f025201f40bd82271486026c64641298dbe064c0d680d9047a34b46118255088e074c01e8143005e1b740c28db70252034424c8a74847b06b406c803d0dba05fc0c1823702f2090447f85ff1b6d06b639687290dba1b7c13641758dde13b20a1c5e702fe05d404d8513005e36946f240498052050a023c29711de2a241b58adb17b204742478acb0066012402387950db6284418f82250c1d014e01c8dcb0479000e00187211092000c159809d080e1c9c029406780da0af2029c05304d2019c0d642cd84ba0f420d6c053017206b414f88a11106225426e8c1719ca03c40a38d3280cf0b7c14b80b9035a228437d8b6f0676190c44180270f720c32001c00300ce0ef41ab8ca880cf212417080590606027420388a300ce1c7c44182cd052e0c6419883450dfe21b218cc7ef059b2f6408e8b290eae1d6c47187b10eda205c45089a9061a132c5a0808905990c3626d85990c3a11941e6406785c2212400188a306b6019c174851f0e0a242c186888306b613fc18187ef023a2f6442f836b11de2b6c4ac86750ea218843bb81f701cd0c365cf820d02ee23fc2ff42e986b627740af406791360b84001872b06b6212445182e900ce147c3838629113a19e45ee42e989fe1b5436c889d023a2f645f1867918122c2c441874106ca217c26487cb064e07dc4cc406786060ba426e88828007212404e86eb00ce0acc18688af0e56000a186c09d0e562aec05c871106e6228408bc25b13de0c32033c84900b2045c55d8303035a27ac1ad8319173e260402a807700ce0c7428f831a863b1c1c4a58711082e1a6a18dc4dd17f22212033c46300cd0c6655d8aaa85e72a2442f411786061bac03d89810e5d039e18c831f01ce045a170c69705c10ba602a898085c3016440b42b389ea01ec65484ef125109d618089430bda06041ac8922846316e40bf854c845b148444142279486379210dc215041a034c0648445005d06c629e8ac482e30a2c1858ce882a303340174125830203ce1ad8db081d3156c6fa40c580c6260a05fc3d309d5024e32885c080d31a246f684810cae16c444083b508d638842a68c1e80972df413a4045860225ea018c0d10b5d006614f838d0aee2dd40df8019066e0a4449c8be10dfe08c4233873f0c4e1ddc36d8045006200040a4821a808b0cdc37f80191b1225e40a48503006300645f08231066e1bfc23387530f2a1d3c3c2873f0eee0a440b789a503d2012c0628031023219ca00cc291066e0acc4fd80e917c21bfc23380f3024a165c00c80450e7e31343bb876900d20bb436d860d06320c7408c8041045a0312034c0e9066e1bfc5f0846705220acc092859701e601146268019071a15c446b809310aa1b6c1b5806881270a442b8801901d20cdc37f8be108ce0acc092859701e60114626865b0b7618a40a889fb05ba024c403806305d2223c41181b1167615aa049c09d058a0e342b888d7066e1bfc5f0846705220acc079804512061e7c04989fa80d318346c44045866e1bfc29a8291066e0acc5f08227063a01045b481190dfe03cc4fd804505da01a43b1877112720312022c291066e0acc5f08227063a01045b486ff01e627ec1c6857111ae223c1b5804500d21d943cf809393720bca022c15117c218a4092857116be0a445b4838d11ae0dac42a836d066e0acc113831d008202fc08c801900aa))) (q (q (ReplayFast.packedGroup 6 0xa4c14a87390f4a0d0c11285ff119a172c30945ff88fe37d22fec31d0be60f8446e85ad8bfa20c21c6c5ad071a13da2d6c5f307c223721c6c3e911420e342ff889b113a0fd42d686fa871b014c1c645ff906217fc1478ad9113517fe37288488bfb139417687fc863b17cc18e438d917a0e3445f45cb8b96234a1c6c62d071917c66238328809f002c02745918b22164c18d449f836e175223cc49f04ca3542140c3d500e6023e0a0808e835f177434f81af0502175436984790b610ff662985b30b6e035c2b585110be60ecc712803a86ff014c5ca85d70bce1b9c69e8b1507fa0dfc1be81b709660e7448e43fd8bae2c5452085e716ba0ca406683fc8bdf07dc5f441ff84a607fa2f3c3db0b6117962ee87588b37151c2cd45d9810212122e8c55b07a1172625f85d88b73165427884ed0b5f0f84277459d8866141a2cdc529005d0026005800900d912161968485024116664ac88e2849300d409082488b1f2ffc38744238a0e108c28d458d961e27f453d85168ae32acc053851684d30ebc13443f5913a226c31688a083370fd43de87c10e6a066c3a042798b161a1c49b42738b6216dc2f987d481f709cc07d404b809609e21d3c293074d136636b84d8846b0dec11a436999760da22a8c02916a113fe27f8550801313fc004400b89fe002a228c4ff08a115b627f856c8a37146c44a45178a2e22522b5ce151129152652188948a83150444a45458a8a22522a3c5491129144628888948197032c44a450f8a1e2252068c0d11129035e06b88948a87150c44a444388862252294c547112911362268894889f113c44a4447888e225228ec3e909ed0bf63598d9e843b0b8c10e40b989fe02e211ac2fd04690a762fc829c86a30ce41a8451986221a9217cc6bb09c9036e2f680da85bf00b416f41bd85f206f2046c4f501190c1e2f083068a2b17cc51442158a42280a03fc5f900fd054610a81508a271c9c451412b8256139223cc3b308f1141e28a88948507147444a41e585061b4a0bac02f00e224ac0f28186807b00f40ba4503807a179227cc03d09f113ee01e84fa861f00f418744fd807a233a27bc03d0e5d13ce01e88d489df00f427e44e5807a227a26ac03d111d130e01e86e8898300f430144a1807a22da23dc525107d0e564ff8613103e22cc5e9883886d318840a8861e863b13d468e415786d221f2090c157024107fe18e81fe869f11ec1ca420b869e082a24eca53005d12660b48bd305d60ab407881a6829b06840a680051331125e6518a36837b2f0c24681bc88e30be45e1848d08e1011e4ac8297008e000456544918daa167426f43cb868e0f2a247c70709030c9c106854c88d711542af88e288c705a412644558e9a1c32229cab1167d112e1d1872b0599110661b80e6885b16fc2e1858d07e910061e38583096a24bc653816902d6058c2fe841101822c246b143ef84ae1eaa1abc4c10c3d0b2612d83f0817f13d405f40a58cfa029215fc371191d0a9e1a282c1057a0c040c342998c760ce437e425597521392128c4c90e7102fe05f8400843b0a3c5ec421b937e162c2a789ed184e289408f87aa82a3084c106821b007611042258150840702046ac41e386020d5a091c2f507060e8c2168123006a0b6c37381b883bf253412a41cf8652286c62141898b06153c27241538b460a9c37e413199660a6416440b381e22fba047c30b00d602ca029c5db12d2014c328865708d5014e2ed8d1d09e6023c371813107c2094402989690ce2338c0ed8da500e61cba047c1530bb6347427a83e100a6279c4b48251026219c4671859503b6092c652808f08a6283424e832b0dc61aba0a9c15300a60f844f381db0bb625a412881310ce2338c68e84f50b2a18a437186e718a2023c6d2802f120e01cc69182bf10be1f440c4408f80a6176c1f085b507f2023c0e885d482a7176c68e84f507c2014c4f3896904a204c43388ce30b2a076c31486e30dce054c017890700e6348c15f81ce82a7014c2ed896907c20944098867119c6076c2da84531b4a03fc04781e303be0e8a098c05303b60f844f385db04a225a431486610cda114c37186e70262054c55d82030652073e42f81cf0311080e07e80f919c5073e10e846282a704c42ed896900a619b422983e103b616d40a98ce31b4a03fc1fc8385039e1b042ea418990ae2a2446c41318bb625a433086e30dce19b45ca805303b60f844f38d1d09ea09442da86290406338c6d283f9049612041f7845502620622240cdcb08961202229c1051326338a029c5db1a3a13d41f085b512d2014c5ca866d08a605ec0ab86e31b6e120624084f113262ef2240c5950bde0cb223fc557157634b40c444538bb625a4029866d0cc218a41f08ae500fa080c27840538dc61b9c2ed8d1d09e625a423f894b07c209442a684f10cae199c27a801d011e16d403e830f0faa03fc2f785950a9a0cb40298e0908a60afc714447f8bb611ae68e84f31b75023e1f085db12d2023c12584911479118e37e8331064e1f4221bc6250c421edc24e8ce6886b1a54369440189d613b41ee8dc287e3112459487aa822f112408b429d85160fcc20641fb8db60a740fd43e78a4a27121e8c9ef0af21bec37f8b6508c234ca1dec46518990ed61778b1c87230a3c5cd403380661e6a1c6ca2b11850e1636583a286ab14e41aa43639072) (ReplayFast.packedGroup 6 0x57c1c6844d0c36311c5f54007800e03fe42480cb83c2217a054c55b1c51001e1a58007060200c4021804503a626042a6865d090a09240078aaf024e002c12f8a1f0a0d001e05480cb000e150c658889d0d52226a003c40709a6288c4a288310e16001c147884881970d2c07f8543019604d40af40ff8152288c4a2867506ca130c1a5896d0902057c5f5832902a206cc06640a981fe02a20f0c36b007103fe277809706ea150c07f413385e6212207fc4eb01ab13b45a78422812f13bc1a580d5144625142b6867506ca0b5c240848f072613ac276815f069e31241958b4f01fe13141d980970266186206ac34b0a86032c30b40a98152035443981e109de097435341e18a3e07842a1425d996213ac19e84ec81ab22d442988c71076201443e85270d56087401c836506d621a412e851f0a862ca42ad88e301aa2ba4481425d869632c43148a8b077611a427840a984ba06fc17e8e29015200e42ad803315c2150c20a42fd86020d6c021804503a615342428249054e003c5578cb1024e002c314825f0d520bf212ec30106b6214c01c836506d621a40228be912a2048412e81948acb350c40b424f86b6332208fc837105208445a385bf127a272c08f824e80bb0f1c55f856500ba2f3a35ac6f700ba0f14157822f06851ac644584b1181110564de841511d51abe26388828d5b2e1428346a9937a30242ab83650a0e33544b546a7913a124642f889b161621221c8c88915b2222a088c55d022215ea044c76b11c602241c843a98a5a0a9218dc31b09220ac2191c32308390d3629082458ab6131c2248489069a136c282825b172e0ea412241af812606bc61f46a58996145c2a3802e8d43160c666850b0db614ce5a088e2807f155c2b08517007e31ea1a6c5330699010626380408c6f14a438346038b361c1a152c6030d5616142858afd0db60a545e584df054a362a0b3c5850c6e059a020c4dd00822e420b3c1670b451a7e5a086da849f23a412746039342180a265c52909951a6e20089610b060b1e2b0855f0e1e066c163825705221eaa34bc6570c42187c3ea8e2116f5183e57f860f0af51a4e4cf89a311d51a4656b88388d1f238c59a8b411431180e355874a8a5b131c29689f8899f2f6469d43ef8fbe21920d0c11f07dd053e0a781a082c7142c0b14483898e2c321e5c8f70c0507fe09a894a82af168c497815682c726f460486790906047c0ff4007913a225c591889b1b061b6c4f28af10796133c0b180068d0f1c441b2848e8cbb25ac6584641888e17fc28d459d89de16542ce84ea80f303442ce84f109d601e427746198c32084c533461796a6141a2a5c46f08a10cf6507833c83ff07fc49042b58a96163415a84ec8b1b1634276459d8a362c3c28b458d8846163427545498776140a20ac5570b390ad6223842283d3111c28d40e58886003a02dc72b0c52016c12f8a230a861c1c65880e5066224fc43388b307c61d2202dc72b00b6231c314843d11661904072851f0a860ad420a841f10cd039646380390c7e1904314870719620cc443389fb17c60a4420f8b6702c62b4c3c780e503d110f64f185e507c615346dc441f85220abc19a81a7148a2dfc5f18756882b016c463862919621b9c28f85430a9a21442ad82210bca0a3c459863f055e1c3435a857d0c4603b4481405b918e0a7c314805b1cb2207c658851f0a8615345c9855b0442271438680391bea096c43d86b500a615f44598113056a05a44b787aa856b156c463863f17261c3434186b5007215f407581131209092e2db815d05690416017854d09da041438341d786b632a201cc9450a8600e449f87110aae141c2238de8807300e438841b387a6092a07cc51b12320caa065c5430e0e057c32e80d1071a126c62381d6807325142a185570a0e145c01c8de90a86057c59580f9169e13c201cc5430e0e145c283803902be197c226844f0c2e032c07c8549072600ec2788415083e374c0d985d4807310cc66e8053112e2274475889a801b003401c843d043117e646489a883db07ac0f685f9003d19fe6a4800e8cfb220421182c28ce7111c312466f86d223c2335c345074a30bc623803b01ae0ca2286c50d0c3d1996227861e8cc3111c734465b88de193a1bac85f06ea2122327c20d1b8e311c28885de8c97113462346318a6e14cc5fb462d8a662c1c2704627985e32ec30f844d089e111c623803b1a7a034a182c6830609188e5328a47060a1c32307ca65148e1c3434089e0874b1a8c1d246038c06187a306c61f0caa180e223802e8bff035c69b83688b4314a465844298e1a1b1c2bc416d8b42169c2c4822f02d901ae0a0854701a210a4085806b089e146a29dc4b513361afc34189d70a7614e439b822b0df90e16336814106920e122fec01910bd172e51583e88b7b113428344539656141c223893e826b034428b404b86ca12d401989c512ee04d40778113074609bc35f86bd0c8218fc3418452806715842af870b0d7a08045be80330095132e223850689170d7c039419b8cf616f436d89cb0992132c245856103350e96226861e871b034428d429380a608c42bb889b1146097c3878df51132227408f858b1202153c12b87ab058a1072118c5fd03b60e341188ce30742252c6d283a501c20f842f985b502ba18a459888dd00aa014c37b872110620ad415886d70522)) (q (ReplayFast.packedGroup 6 0x95c02ec5610f55011e5bf89f70b0624f44b0854f15a60dbc636863f1965005e00387af0b2a286c00b805d008e159202ec0070f5e165400b8a1b008e001c1bd8beb03ee1b9c12f83951242016c3f2404786f60d2c17d86e703ba0e8c12f854d04de295c65840178f5e0dec1a58a2114aa1534373815f09e201d41e980cc800f227444b800700ba000c138800700ba000c00b809d008e075c5f1806b1086211c4228b7f148a0f1c25a88e30eae10443a1801509d20704584825880d7005c02e80070006075c5f18047013a025c1728a4714ca1d5c3a1801500d62c0c4778675017e049c40b40bf876624ec43c4047800e01740018017013a075c5f180471086211c4228b7f148a0f1c25a88e30eae10443a1801509d22c2451f84e10b0203ac0d3404780062f8c04e8097148e299405f88e305d2147c065836b008e23ba065c85d10b609644878161168102fe5f18a4714ca238c3ab875b0ee61d0c3c5833d002a01ae42e893b10b5017600b812b00d601744218829108e2c7c5bf8a4517c6142c59a833302d627ea02ec06b000e027400b812b14021bdc05f857719fe37bc408882b18720cbc1e28ac714321b6c02e85fa817f005c0958a0100d6025c0df8be314ca04743ab88e30eb61e8c3b9878b067a20ac05f885c812f156c4a28a89008212c2035c0ff002f227400b8896804b12d40194017804a001c04e806b002e000c1818b9f1cb626040ae805513ca21ec44580cb125d005e188812b002e220c07c8097041903e6095869100820ea4428401782560c44269823f01f2150c20a885110722f8c00b40f982561a445c98b83002e2142035c025000e0c2c0358003173e396c4c0815d110601544f2887b02ae032e36a8abe80d7009418880070256015c0358883019621440b1882881970c4402b806b1106025e5f18a65148e1d5c3a088e30f461f2c05f8693107101ae18581bf069602742a180390e0e10541b2804b141e03e443d84f519aa0e4a02bc55b03dd009644b800700ae0094035812a804b015c003806b004a2122035c9dd173e23dc20b8be908de311a012c00700ae0c4404e8025026601ac0658be314ca291c04b875711c6047c3d180be819723dc65883a50a52193c017406b869601aa05fc28f0a162d0450c86db0d6a2d12012c311013a2e4c0208a65148e009404bc815002e20ba012c94506ca156c542834b013a1a1c24088f70cbe038405f89e112ee21ca00bca650dee0a3c293816905d61d5c61c80f10f460d0c11581a7004a072c35f8b110816005a042c2671105015e42481b30622001c0208057110501062ad804080af0c2c0df834b013a04cc01c855b00961a1c47b808d10e5001e44e88971092001c3f88057012e217c7328ce115b60a5c1b58a45008e0c144418085102e2d140c8869e8083148452386230ee6010204bc0cb00af227444b8057012e097444d4267898e14845fc425d981219e41b285ef124108fe40f89bd0cf223ac4cf862b17c6156c4cd837880af2274003809700ae2134106c8511ce620a202bc007012e0c443f88057110604e42b0855f041a2c9445987ff106a206c387806302120dc422c868e841b08341df85e9107235f440684af14ca18442d1861302ce0584243420d82c6207c601880280af001c04b87f10072225c02b8543082a226a02bc37306e2156c3488b93144626f4311828f0eae0fb440f82eb00ae126204bc097047e09742ad820c84bb001c11f825d000e08fc133884d108e20a43fa880f00c60bac060c9f10dae03045e94267800e08fc41888971106205c60187fc847f025c2ad8132812f001c04b8267041a08fc12ec8b510a62084446883b18062012106c34b026a151c294802f041a2954196839b08e908fe04b80070fe208fc12e87fd102e20c46018896847f1fc4426884710521fd4407806302d22aa41758c33047e31c436b85231795097663c8887105e20543fd8dbd051e08fc08e8be304ba188a133c007012e181c1888a850e220d941a382f304ce22321a3c8f114aa020415342678fe22e4c12d871105e6221c423882f102a1fec6de862306e60a3c11f825d8eae2d1424c4097812e2272099c5430269025e018800709a60d2c3438629012e101c4248623102e1ecc418889702d22c441a38a12800f22740998007092104ce44e8133000e099c2ad825c8767211c42e8b0311110dd6650814f03350cf65818ce115b60a5c1b58440826704cc003c2670602001c16b8981010223c41b289450365099e0038267067a38a42b0855f076612441ba43b38d62223219ec267000e04ac1888883067a15842af83751062226c0b1889686eb04ac45a8853118e20ec4028585051e018c36d821d186614ca0b1c62b0d56058a19ec12b027222d442988c71076201414784b700c6262c04389c915521c34117868b167104e609586f7137a21444018839051e12dc4c589c9155208bc318813884cf001c09581bf067a227442f8b7f1cca29145f1867b0eb61e2c0998831112e2124385888304ce142c0d1434f90c621a441588650cf61a6a19ec607000e0c4444182f303650bf62de851701ae00ea179c5210ab6112412280410e1a1dcc18242d786b625ec2ec898084bb217c73286750cf62264093c30106b6049c2a3899d0795078673285190e16374a0d9c1350a8e14a447b802f041a196a09ac34b0e0e) (ReplayFast.packedGroup 6 0x1d42c6808b04be287c2a185170b2a16bc278408b8dce012203ac5430b721eba034c05301d1001e2ad805b000e012202dc0490002195c06580af00b61f5403486730a861df2034c0010cae032c057804900b61f54026862080b72dec1f086e700e9012644e80010092016c03480570d4e0d6c16b839b0652020406889d91296166c658406980b60d6c0008b2b00d2166c0c180b080d3000402d835b1656147c32b80490ab6251438689cb138a0d9433a866f00d2025c30285db1089016e024805b00021bdc2bb80a3011602342ab85610abe21246f4883110be226c3fe881711060dc43858063168610e4084845901b2238c0ae863116822cba045c0a30092022a051c04900b615dc0008657014602fc2cd852910be03c6327844d0aa102fe59581350662056a051c0010092016c2bb855b0e1a19d434b83ad056e01045b04049800202bc00080490526012427780570a861674276404980b6000432b804900ea0f8413986210cea2a1c511854308a5012600082370bb613bc01c8365009204cc2a182b50ef901262778657061e288c33a86210c3e1f545bd843f07c624fc2288105089600dc024405b8002093c0df80010b2e1bdc05f805b0146156c2b0855f109220c444d87fd110637a41b88b0b0cf2018c5a184390eae1d0411787810f9618c40b784e10b2605241d8861481b31c140ff405b817e04ac0df8001046213bc07f887301b2097c620805b004a26f206cc001046210f4334894b0cce19c41c9807908ba251205fc00101b202fc0d981e110bd036606586570bba179406c81b30b3623b4075c48b1655036632b855b14461abc33a861f14ba10cc49f81f90a09032e32b83a1087a01d2060c879108a2c0c42d405b9072016c6cf40a3952e023609c88828117156c5118a9702722d6a018c12b0062280414782b7036500c600082ad05620cc40788b2b0a3e166c511855b056e183c5b040078dce37d2000c89d112e001c00080f3006205744f2889a806300040458031112d022e00380f313560d6c246859f11ee057c0458417011a05dc312846d11c1023620b806d030e00b431284ff089d022e1ad8007091a057c47b80f3135606f40b9852900da0754026c675144500c6003800105ea03cc4d580310dce374c1b280bf011602040268cb7075e0b6c2a38095025e145a026c417076e013421b82da81170d6c03e854302bd00c60188311000e00044d582f506b607f437380bf0116020435285570119022e1ad8075019619fa018c007000203cc018841710be02161bd8bea806303cc0ae835b03fa05cc373803110ca19ec511892d0c52180a018c37b00620d1a000c8970002001c16280850aee06fc373825f13fe288c5bf8a4517c61d6c3a088990f161f2c44d814d12c1021600386e710be000412f800706f62fac0fb89211135000644b8007000202142bb86e7037e022c44c80d910620a44200819a811b272c44c408b905e2f8c5bf8a450eb61efc3ab879716c22224094870d12ce05141908acc810b0004003801710ba1b9c432834f1395011e33d82c70e1900060038001002e011c2bb86e700ea13d404680bf0a860ad449f815e808f001c42f8017858a0c441bd87af00d62fac511855b0ada084c0a886750d061a0433d87110f56043408a803b12ee15fc43984a711320fec2524001800e0b1400b80470ffe20d4443806315ba0004431806b164a22cc4de8c0917c615843d58b7d04ae047c40d862d0d7a042422c83b50aea2ccc4c7828909922b3a000c2ed00c626e45bf8a45132e0a445f188e30eae1d6c4c589c90f061d0c3b6833302de2414584800109c2022c1e180a280d70dec3d78a5517d6084c0a88084808f005c0038047018215dc035837b11062fac0fb80eb077e248441c40eb8aca1bdc0b18363103e0bac4e181690dae27c429186308183011c00386e704be03a408f8be319ba030442f8b670f2203ac34982ed1005030600b8047000e1b9c12f80e9023e37d466e8be301f22d9c060879101d5047e17d834b06f61ebc50d80d107460774017826f0a522062060ca4517c62dfc471879101822c7c08f82a5100503ae41c86910d2503064458b5b14461a4a023c017000e011c2bb806b06960dec3d78a5517d61b9c1098151010a099c5b08a22810b035c068803b11ee00bc30f84a3099501ae2b28cff1bde20443fb882b1392018c0604047800e005c04280eb080e1b9c0df82c517c6011c42f8b7f148a1d6c3c5806b024e0bb414888010b06066a093c8370422066c0a7896080d71fec176882e808f001c00b8be3010a03ac20386e7037e0b14035856101f22dfc3ad878b008e049c14886a1023e2002093cb47106e08441ba411f85222c7c031898b06662ce2023c7fb105e22244cb804681f30d3c42e406b97c61b9c386871113962d1c5b0806b16ce200414880630a162d044c784df09b21b6a075c6e701d6158442f88311132220c3fe834116fe0bb435040eb8dce1c344e580eb168e0bb440040eb8dce1c3438889cb168e2d84035880110f2018c20f8bcc810b0d2c04281b2802f225c2d68017000e0b1401c8be301d615dc40880f907de065c02e89ca81f31b9c00340eb8072005c00386e7037e01ac3fe8b7f148a37443868831006622644cb89f71561032e2a183d3089e108c27840bf9ba2288a035cbe3058a1b9c43289611396)))) (q (q (q (ReplayFast.packedGroup 6 0x1342cd40178002001c0088017113a009424883031582199c2d0402586060d6c0548143173e2b042428981049200ac0274017800e0044001830306b602740008607165602bc28f80170b36060c15d40178ab6112438d825b0af62e440718245095a2782008c89d0022005c0008033016236dc0008011002e00cc05884070062001c28a86e70b360094441889911360d0404a403380220b140188017000200cc2bb804710b6204425a8ad50092219c4de8c0917c60172019c0310022005c00081bf007208f4020870d0e1e1b9c019404186f61ebc37380d1010a154c4a58cb10b3614a4287817f1a1a08241fe40398cae0104373808b004b195c3738b2b127e0d741af8447079639a43db84730b79004644e80110aee217c01880110aee00e400b800700a2147c2cd82210256226c441883108922f8c604809d102e2ccc012884917c629940448ab100ca286422c8b4080a30d2c01880110aee00e40958017000e000437b8cb11296015c070814101a2214441c881f1116042c1478055055e0ac422c81650c620d0c59984dd04a21e92012cad50b020fc44f0828f040d004601c8491002e001c00080110a2a166c00d85f3061600e4095834b1962252c0a080d10596042c02a805710a220e44b7815d03ea07c41ce8a2d092900460df80390062005c0038001002238a42ab802500a2166c33485e4804b38a4060802519b9014618585dd0a2e141c0418e21120e050427c8051016d00460958031000e0c2c01c80170002220c02d851f0b36151c29487050bca05fc1428d9b0aa60b7c3ed820903d600440398839166601a2039c9bd1812155c1b283fc80d3097c428887b15c222f414789c50d7a103c51385611462037a02dc03111060d2c188812b037e00e400b800700021bdc65886291296015c070814101a2214441c887b15c2042c147899b0d7e0154157868304561cdc31883c309c1015e4de855701b100e644e8001002e01040188007007236da024c0410d2e23b42e284c08083195c09a859b0a5203c201cc30b007214542f98096807306cc32b88ed0bba030425a803900ea2cac2cd817f050a26ec66b8c9a807300440f385d3082100c644e80070002005c2a18b63006201046db8001002e00c40df8231009208f401c870d004a21ca024c017000200c407f80418a8632c403c894a8063150c0658b2b127e0f8c2238324802f227402d8007013a0004018801700820124046834b046a02140a087d5129632c42db83df09fd010600b805b006215dc2ad89bd10a20104445401780b600c400080730ab6015c03489cb002e0fba039c05b006215dc000805700d2156c4e5884f00822222034c6570bb60eb411486890d460f7c1ea87d508a2189202bc04d0d2d00c602b805b000e000432b80310dce01a42ad8a2313962d841c4887880d314542f9801b140a16c414083d5198100c60008657000e0c2c02d80310a2a17cc00d8a050b62122c039828107aa2cac0a08d070a3e0b2c357803b08de2fe410b40318ab6000432b805b0e1a19d430f8e2116f603dc4f1815d00622d1a02dc89d00b6001c04e800100d201262ad80491445016e02d80010cae288c4a286750e160d9431087d516f60f8c1f0893f1656123c28f857717d9016e2ad8001019608c4003809d0e1a01263418681174225dc4e28711022603bc4f040478162028a003c89d009200040038047024a26ac07982f5010205ec0c1805b0b361b9c28d85170936026c05383830c01016e0248007008e26ac04087af000203cc0c1817b00aa0bd402d806b94462b745ad405b86b6195c5958d21020e11b427f404780920004023857700d6016c42f80b18f5e021406880d7129632c42cd8511040a082401d856b07ee297a02dc06b000e011c2bb805b009200040518e591bde20ac3fb881110b619e44de8be3018a12d42b0813b01f61af2051c7af010a03443ea894b0b661b9c260408d95ae3962023c05b000e01241628001037e08f403580a3080e1b9c0468047105e20e441b882b0b16272c0cd85610abe0a6c6d98b7f18d9011e0238291016202fc176898b19ba0ccc19a831506de0db44e48be3166a2b4c0a5819b08b622f205fc803012a2002058c2911116222466e839113960dbc1b6855f0ea236cc2688c6c808f219c42e88650b16011c6d940a380d6012402d823d037e001c373811f19ba2e04019c033096a2b84055882d10b621e414880958b16066a035c04900b601aa046c5f305f60d2c1bd87af010a286c11d81dd043201cc0d480c9012a30c2035c23d1445016e00380490002165c32b805b00d602342b285771bde20ac3fb881100c61164051840701620fbc33d862d017e2cac28f84e11666263c1d58ace817f0cc449f83df049502c632b85db04521a241dd815d10e236aa051c8111056018c30385970dee1a5c42d8675018a12d44cd862d02760804159408d80d60bec373808d0be61a240bf80978b3603aa046c657003e01d4595808b8b36151c29480f71c420f9430f8e690f6e128c669828280eb24fc1ae839f0ce6111c59b888103d5016e000800700920b1402d85770ab61c3412d8711139619d41f886970a422de202dc0010cae012402d85f30d1216c40bf83df07aa122c0398b2b01fa040c3d7823b110230fc2a5405b80921b9c003822d04fd001e00080af00b6012400080070a86) (ReplayFast.packedGroup 6 0x151401740a9815227b407940fb949e22f442780eb8d860d54075874a80bb156c292805c81f3156c32889450e1a2a141b286750caa0da40c28aa506920ca200fc831003e010207bc65106ad007e00f84c2819b28ac29281110631031e361874a803f0a2c07685ed0032031c1bd80f900de007c1f081db0b6a05fc23f80f71145007e03780f906f60bec14585ed003e13bc0f98afb0c9a055409080fb07c60f6c69e80db019a0caa07dc5ed14f22be2037c37b05f617b41c28a050bce33040378de50b6203341f180da81f317b4328862f140a179c1f180db019a33ba07bc2c50e22096c1f8803b0a3e16e42b840c7858a0a2c2f6801910ca21bc66680f310ce19443178a050bce0f8c4b480db1b4a031c69b835681e7309c51281a1136103be32a849c81db001427240eb948e0c4a000c00107e902e600080b881d3000413640e38002159a06fc0010b8d0366000838a81a700040ec40cf8002098a065c00105a90326000827a818b000406740ad800202b2060c00116e102fe00082d0817b00046e040b78002361a058c0010e3d02be0008e568153000446540a78002215a051c001107d026e0008808812f0004448409580022342046c0011185022e00088d88113000443f408580021552041c00111710206000882480eb011c03a80698c96146a002c005112d0126039804719dd00160008049000a09b2024c727000213dc02080691062228c00c8583061232bc52781890ac2291c0244075808e08e4039c5410ca61902024ca250e220fc4292889b1092217c023804880d7155c1414069800a2262024c2c507e2147c0f48cee800b1b8c00280010091015e3738848809f190c64140059146225c002804f008222743738019175601a437d86fd0a3e0cfc3d3874b12062124523821d0eae11ac4ac836510be226c02b865314b20e34068806a80d318a446486950c4e217a002c001000a01a445a85e3117622e4145803a80d301a428988d280d301040278bab0ade001403486e70a4a156c3d3885304b6240c2938b2911c501a614585e30075017e4648a2a8077288c4a2870b1456149431484288063034c01d4005809e001445d8031000228ac45c4031800222e44648629116a1a5430f84330ade181c2dd85250ab6288c17b89450a12096c626811909521fa2002c8a3000a28ac0008005009e20941cb886b0b4e1b5436b858507760bac02a80010b76008c2ad86e710ae149c4d78488800b013c2dd802309a61b9c02f86490c8e15bc0188903000a203c29388e30a4a2ca2002c6490ade191c3a9879b04ee1d3c3da878d120618cc0b48005038a30e429381910df2238c26685630911017e00085bb072e215c14785270aee0d4c2ad863508ca119c5508488800b05a41268277038a069400283a70b122a9c13e405d85922512027c0010b76008c269883f106a2104373882900be06fc02e89d70c7a1bf407a8a650a7614e45238073009e08bc3d98a1280bb017c373884100ba20ec2f181bf0516000441d8829106a20fc2dd80690df61bf428f80f50a72291c0398221045e2ea464385a3105620e436b869507e62f64313802f1a7603441c6836500d7186c2ef405d9076000441f806b00ba1bea039c90317de1e2414b836b19c22f6409881a280d7000402f828b0bc61b9c4148841106a20fc31488c90c8e10d4253847b0ab61bfc544857d01da34ca02fc6e7105220d401184d300be000441f89d7101a18f437e80f51082299429c8be3148e15dc3ad8bef0f6a08bc2e68a1280bf000402f883b106a20343738829108220fc2dd80690df61bf428f833101ea15dc4158539148e2fbc1178167049a20e469d869506ca189c52c80d117b60e32034c001107620a441a883f0b7618a446486330d2a189c4158a0100cb0dac08e84ce80bf000441f805f08f61bea02fc001106a210441f864700ba1bfc2bb8d330ab627ba02ec00108f5012635984f68047000402484d5094213cc0118bf109f9013e471830512b62e22024c001004609b44418023009220d400088b91b5e22d44308b6d028e013c37188ba809f2f8c224890514ca1b9c42640498002013c01180490a3a14ac4eb805195ba018c2b4404f8046012402882e3009d0146000802311a2012428e850b098e148456e852d0752120c2568b3309b6182c02f83c10a462ecc39c83330eea1f1c1b0404d800213da024c001107e2fc441d40338dce04aa011c883112e1c9c019812b10621b9c0208023118a00e42c1826b0db5008e019883102561b9c29a889910c211240118649031100e629a82a113e100ce4418897106201343938049175600cc028803880b72b242c040338dae1b6401940498002236446185830a1632bc02486a10db634c42b0811508922bf422f85370e950136418804d008200645d5805b00a31b542c4805080b7000436d871f10be131c37d85f50c52015e34a862680a3161c0d8831a809f0004130404d9062012600086d90dae2284019c50b0db62eac4308032808f034452c85fe8083000445040398a162eac43083170e962bf436d8033852a2f2c25585a480630874231880e804b35d448640178abe1a2c38640018e56000427240118646226a000c7210001001e181814100ee02f2000c8a30002001c008835b015e005c4d580f308e201540bd81830cce01b4012806b0c6d00963338b2b03aa)) (q (ReplayFast.packedGroup 6 0x1401483e912720cc466440bd814603a205dc0af15da2172037c00500de000a054c33b0e01028e39380288143006c431809f86122fba014c0410052228a047c005089e19f2014c04d004e00a2031c70f11de2b4c14c8850805300a4261403388fa03942784029800a0bd4019827510be017401f802109f2018c328807f19be012401483591a4231a4227807080930014024813680ff0014003807e80c7018c441407f800a04dc33682f50092111c1078d5308ee108a031c5351136018c44c403f8bd601bc27d801d0b920014037801d0bd60bd449481371b6a12e41ea8431092600fc2d8406f800a0bd42f5847880bb001417a8aaf0cda04dc1f1854116be140a028c3390e9631341a8858e809300b45e384471a4100fe3668122807b0b84002403380660102013c01b004d00ce44b88991146007c42f40318036305c0598c14804f14942e8401f9752027a00dc29f000b00142724019879e1ec43dc8757048e009a00aca4917c9001600286e3003d00160208831113200540188005003e0fa42928709003606d40194005803e20c41f481bf002a00c40da80050b2e149400d8019149e2db45158a33095a190c3a980270e7e1d3c48187870f961ddc44c8849014a0a3c5138405099a05bc21d811b056100e60cf8279019900560208899002a00c400f883100360fa42928709007a00ce37d86ff009e191419f83370ea6009c48187ad0f8202942568849102e0a3c0cc8a9d022210b45f38376802b01040758311003e20c41f48031025600142cb81bf013a149400d856f14560bdc37f8a33095a190c013873f0e9e1ee43e587770e8e00540198883063a0f3c4394033898e2b742ac84db0236187421d401b80362272018c6e5003d008e2718862803f013400dc01f00661c9c2728831003e0bb43fe8023003e028409586b300ba006c01c803100920dec4418041113214d402887230dfe07dc15484dd09c2226c43985ab0daa13241e180c70c2a33345304039803e0b7409580a10046006c02e84f9009219442f6828b06f60d5c69b8091027e0bfc05d81d10b6500c604588c5112609ac01c88cc8037010400f80a1025601fc0b881a9004614540188219003601742f686b30bfa0dec4418051064e2acc69e80d7025a15aa01cc03915b100c605081710bda0a2c4c6801b0a2a0bb402e86b30ca200c40458893011e022c0d48b370ad201ba018c651014217b4145898d003605c428a805d0146023404b80a9062200fc29080308153025c30381a90d662cdc1a6806e8147028402e80a10bda1acc2fe8883011f014401fc03f0c5d01be3398881005e113c660808e80bb01bc024c5fd0081008e00f812b0046228c0208049112e23244ff815280930064162885f00ba012204fcb75148a062200fc727003d01d602985d70bce2c541ff849e80c71bec37f833b084e15ca02bc5d70d5a175201fc3df07aa34f46778b8701a239b42b5403b902a086c445401f808203b400f803b007e018c02b889301962104466826b09ba1bfc37d8639054608cc2c886da80c700ec076801f007e018c03a8a2b0c520dfa03cc5250ab61c3412d844916521fa422a83d080eb014c1bf866d0a8a01e2031c0ed003e00ec01f8e091a0a1b9c031403f81261f5458d403b803e00fc45180ed0516175c01d809f00af226c02b80751061027e34a86510c4e06bc58d403f851603b400f8b9501b61b9c28980e101da014c2eb803b0a8a00fc03c8063105620a441c8a4511de0a641aa831e80c70064421807510cd00fe2eb869501ed007e00f84e480630b1407d84c70185007e069801f01da165c3598031118a224c04580cb1082209c70488610df61bfc11983310ab203fc466835515b226fc0bc890315fa2c043cc8b8e8063007c0698577013e03b403180bd014602340408ccd0152333435986070ca2040c1a680a7008e0a3c0cc8a9d0a4e2f6465a83650eae238c3a0875100621e5c3e0876f0cea2dac5ab870d0b8610b45a084091b5600fa031c01f01a615dc04f80ed0b2e1acc29a89a90dfe0cc403180f1106e20341e8821b0aae156c07c883881e314d437f83310466165c52780ff01e1018e29a86ff135208cc59484490aee204467a882b0436293c62684651946136c27086d500c60aac61a89e0813f03b4359882f012e222442e8815149e086c666888b01e6211c2fb82bf0a4e089c65a87570e96071c3bc853903921bec651809f027903ce162805d01f5034e00f80ed0b2e03cc46288930116032c4208b4d10de218406986ff04660cc42ac80ff119a09ac56c40ff8d66181c626846108ca15e426d8557098e03e207dc65106f603fa079c01f01d6220c188828b01da17b42cb86b301e6041c020803b01f620c2083c6b30c0e19441a680410a6a1bfc2148331020b155c07c40f3803e03ac441831101da0b1408180410a6a2ca444c80f31135040e1bd86b30c0e19441a680ff8062011c33a8cef0e1a111c0354031808e29d4310861f0c1a1994109844d069200c207dc9a90a6a1bfc1198b29089221842ac80fb01fe162c3428c2715b201d406387ab09921f0c129899881ff14d4626885108ca328c15f84e100c6278207cc047050611342f840eb90be20c400c8040818f293c1aa80c680eb293c075401f9146007c2bb80ed10be01d4078c899102e086c44d40758ca203e403a807301e2) (ReplayFast.packedGroup 6 0x1c026402581b20232003c007004a1a640094007800e00bc00982dd006e00940148041006613bc02b801f0a6a17d437d862900cd015e002802f00ca232451580510a82077a028c40d000900ce00380290066014401780050082232400982dd018217d464f8dae80a3001414585e300ce0fcc52c8929031500ce003802f0052010403288c9000a285c6544029800a001c017802500260b74001803f006613ec0288695005101460098025007e17e400f4029800a0a2c2f183f31252014401483f90baa074415d40298516178c1f98037005e0014494802905750146002828b0bc60fcc0178d6b050e2cdc02883f90c420fac364843080a310bc36485c08067001401b802f08320a74464840d000a12fc1ee8a2b0a8200ca027c08105ca029a024c69d09761b4a01fc0a705ce026a01bc0050356106a012c6e7000f001c020402190020b9c427401f908e0b9c3fd4007800e130a00bc7f705ce210a007c0271145001e45180271146001400786b300260b7400b859700ba001c66f885f0042226c1aa801f05de205a010c0050ca201241ac87eb057a023c0384007800a003c00b805d007e13e401085970d660274003807f026e115c42f801f96ea291400f855f1b2e00da00fc1170e1a14d42d44017801e004c00b885f004a0bbc40e801f1035005e007804f00260b7442f801700a200ac0168653088e2a7c3398d37166e02440c64051800a24a4028844f057606b4470404f800a167c1c383311252105c37e86290ce6038a007c8a3000a09d4145801305ba013c007885f002e015c015802d0ca6111c1348d2080af00144948051089e11341c182bd074607f408083af02e9005e4648017135233344444051800a24a402884230579014600d851f010a03f403583d0801f00142068541001e13bc06a8502801f0014206854105160f742788057057207b40d48051001d015e002840d0a820f74278867f00a3110c211404f803606fc1628013013a0bc43ce879f0f421dfc42f8a4516ea04f44ae84970eae240c2138ba9116100de37d80510dfd00965228b7510021ffc66682548033009c449401791922dd42fa86fd019639ac29c8339148a1d2c569858e8027010400b804d0dc6004a00bc727003228ac00980170032175c01286b30b7618a42d883bb0a4a2bb40514019804a00dc37d851f002e006400980cb015e1b9c0648ce111de2a240c786750aae015a01bc0250026006400b804f0bae18a42d883bb006e01d437f833b0dce226c42488a31cca05e41b58adb052e18243b880e680eb032c73586f90dce03241b588ef052e382a01bc85d10ce02bc1b3863b006b006c37f80b309c100be00285d705a5009639380050026006400b8b951252175c012802f006a18a437d851f016900d60028b951252175c012802f00fa3244634819d11c200142eb85e7004a2e54017807d09de13b407e8de5013200dc01a80750cea394c4514079800a2e5449485d7004a00bc03e8545057a13b418184ee809f175c012869501262c6c3178b37187e173c2ea4017802e013c1f440638a6202a200bc0170099017e002851f0a922a2a027c07900bd005e35980791192004c37e80870dce228c03c88c90df60ce403c80f5002616ec0278017109a1bb4523868b0d1a135a00bc33901ea161410f8a45002e1d2c5ff8062809f013c4284087919217d437e80f510ce218c2c2821f014101e600986e3009a004c39386b3010e16ec03c88a2814701e4449408787d2013400986b307d2181c37388a3002616ec42f804f1091019e34a850c80cb001434a84190a19013e14b80648033004c3718018807318f444b402982fa05d200cc0190099009613280048033004c371800500260094373800310be1ff400c81e30052212414b88a31b2e226c732808717fe064a014c5e10d2a024c58d86510c5e056461f82d908260792012c01300a61b9c42f80199146225c42483c9175229143d38b7506d62f644818598802b21441678677147626442c58425067614040fd40138082028c01483e9002628ac05e85970a4a24e43728233019a2dd407484ad009e240c0618066802700142698025014a028c05e859700520fa42928a2b127218a4198823301ca00e4256864301d6130400980dd01c2031c42f40139456190c519852510ce360440f887b15c21fe45ba8297002600540888019081d03ae0028d7303020c0421f867e8073028c05e80a500520fa4515862912720cc40728233004a165c45f886910fa214c4028b75052e00e44638c4d007a11842328b1710410396002891b1b6231a4260817b0bce003a052c0bd014600a41f480e514560014203859707d2149449c8331046633240668b750dca03a45bb86430f76240c3a787b5014a213c4448297098e136c30e83cc814b12b4052842d0bee131c26d8ba7155a0f32074c8bf111a214c26384db052e2b641de40e5817a00a4372800500520fa429280a3145624e431482330482217c5ba889d0c8612b4063c90300cf21246ba82f8804b0104061809d014600a41f480c700ce28ac37280d3009e1914066852516ea12b401284b507ce036e2c0855d1591009643c884510260a5c481802481a715a444640cd90d221740a3803080cf001405180c70186130418180bd00520fa40028917145624e431483310bce019a063c00500521b9400140c3817a))) (q (q (ReplayFast.packedGroup 5 0x1543308c5705fa0f5c54d4059800601cc02840058cd6001202bc66f0009015633f8004809f0a9c002404b83a60012022cbe90009010e6348004807f0114002403d9b62001201bc419000900ce0218004805f02d4002402d8416001200dc01b17dd00ae11180048053140c0024025803634ca011ca1d000900863b08004803f0bd4002401980fa001200bc8f100090056160800480270d14002400d86020012005c01b0b0a1bec07a80030622087c04f4009800a000c1a2830300122b040a1810f057a00ac036800d07d21c9c4a3838100162fa409f82cd0745003602680050026000c72d809706060d1415e805515ba0032009c04d000a000c72d809d0d660054006c0050012000c1a2806f06062b0415e814300da0f6433188e5098600140a18303068a0af4560802d00da0f6422183b9170e003420140098006004c00b804d000a0c0c1a283e9128e0e045f48417059a0b0c1d18077027e002200bc0050006396c02c88830032020c0448017042a0fa200bc0050006396c44180590032033c0098083016e001404580031cb601640448095037e0c0c1a2809d0172012c00b8024803300140018e5b1106004c04e801907d2000c1888a2b01a6190c32280308033004c0264017800a0d140dd866a802b15a400c4013800a000c72d809d0e4e010444186b30bf215a4003c00500060d1402388f111460d9408287108007004c00a8003000e1b943f84003802a001c009801f000a004c00a8017006e00bc0018033000e0fa4295885f013a1c9c01483e7096a28ac37f81c30aba191419d805a803f1b940274017800a001c009807b07d20b742928a690dfd00560028037002a005c0108181000e0fa4009803f003e14ac2638a2b09b618a459640218026005c01b8e0d000e0fa401f8015003e14ac4eb87270841005e0028015000e0fa402c8057002e00840448005012e131c04a818115ba148402a84db07322cbc1dd86290cb2266c4f380de8043001400383e9002a149402c8057002e060404e8a2b01a618a432186450b6e0eec05d86ff06620cec6b98055182a02ac06d871a802f001402c8015000e0fa400b8083012e08540444017800a016402b809d002a001c1f480ad0a4a034c51580c513ae190c3228877096a0f9c5b980da802b001401b8023033a090c01e82750462004c01f8421002e008400383e9002a0b9c3fc4023802600dc0118e0d000e1c9c210830d007d008e00280070e4e06fc02c8041000e0fa4011889d112e001400d863d13ae1bf4031851f0a5e140c1dd816c80af1c9c00340378dca001a019c81305ca2112017cd7f102900a642982e51041005e00b8012800f) (ReplayFast.packedGroup 4 0x2401e801f06f635640dc8c2d05b5001e02080070dc60032003c04d002a001c46486fd0bea02fc0058dae800f0054441802b000d005600c88c9145600640068021001217d428f801d0006004c00d801706ca311c1be801509de00a430b83bb0aae361200ac5e11a5e0c1c25e83fb036e10ac2738014802f000c0068021003617d44648017008a105c0ac802d1136017c44b402d81ae178469784b31bba0fe42b540218006004c00485e300a20a2c01b8049188e008419440198006004c00686950caa00e43298a59005a0064027839b144100e632a80571976311c027801901dd003601f800d07d2227401c8a2a807f1c9c006403b80060c44449803b1111003600680030986006e0098b87082e00f2006c00d003600ce441802b07d1006e0068883006627fc464800306221bf42fa853f0a7a006a019c00d110600ac003804c805714ac01586fa8037006c1848225116222ec4598d9d16a900c61be8213008900ae263852b00060c4437f84db04661194018400d805600342e584c2801b000c006803f002600241bd8d59185a30c40e68194805700e46a380330056009c58c402b9192000c01586290012004c006804b00a2013c02a83d7088a07541dc84c3071e073a010ca1b004100ce464862900060164009800d00960144019804f0a82)) (q (ReplayFast.packedGroup 3 0xe04004871500ad00260098bc7051a00ba002c7270003010445180271146000400480051106227463f889a80130024000800511360d5400380030622220c05889a90c5218ec47283bb006900060048007000a014c03c8873113a0004579889a800b003c0048003000e00143148659178e1bec00580d10a3e01a2005cd3d06520c9c0688a5a8013013400380030046002c00684d30012228c44d8d3f0839002600180130012080c021400d8016000c00986b3001a011c6ac84c2801b000c188852b098e305c2b486fb15da018423280248017001c0018023001600ec007805d0985002e00380030046130c00180310026) (ReplayFast.packedGroup 1 0x9ca00043718041000600cc0004003800e000c0118001000a002437280108013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438206 : (runProg 6 (evenMask 217) (s2438206,get4 s2438206 0) p2438206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h43 h44 h48 h52 h58 h59 h61 h96 h105 h107 h112 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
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
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438206 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4026,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1027 u5 5),(R (R Z1796 u67 67) u107 107),Z2697⟩,⟨⟨(R Z469 u66 66),Z4112,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1196,(R u7 Z1962 7),Z2814⟩,⟨(R u70 Z673 70),(R u96 Z1412 96),Z2281,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z886,(R u96 Z1564 96),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4044,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1057,Z1840,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R (R Z4130 u43 43) u107 107),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1272,(R u71 Z2003 71),Z2840⟩,⟨(R u71 Z714 71),Z1457,(R u48 Z2330 48),(R u128 (R u96 Z3294 96) 128)⟩,⟨(R Z919 u3 3),(R u128 (R u96 Z1629 96) 128),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3586⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4062,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1100 70),Z1881,Z2766⟩,⟨⟨Z583,Z4155,Z583,Z583⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2059 u72 72) u112 112),(R u128 Z2887 128)⟩,⟨(R u96 Z777 96),(R Z1502 u32 32),Z2360,Z3328⟩,⟨Z965,Z1701,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3651⟩⟩,⟨⟨⟨Z434,Z4081,Z434,Z434⟩,(R u71 Z1148 71),(R u6 Z1921 6),Z2790⟩,⟨Z633,Z1378,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u123 (R u121 Z3029 121) 123)⟩,⟨Z849,Z1525,(R u48 Z2392 48),Z3390⟩,⟨Z990,Z1733,Z2679,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1035,Z1803,Z2704⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z4117,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u96 Z1204 96),(R u7 Z1974 7),Z2819⟩,⟨(R u70 Z679 70),Z1417,(R (R Z2300 u61 61) u173 173),Z3211⟩,⟨(R Z895 u66 66),(R u96 Z1569 96),(R u57 Z2497 57),Z3500⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4048,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1069 6),Z1847,Z2753⟩,⟨⟨Z557,Z4136,Z557,Z557⟩,Z1281,(R u48 Z2013 48),Z2847⟩,⟨(R u71 Z726 71),(R (R Z1477 u89 89) u125 125),Z2334,(R u128 (R u96 Z3303 96) 128)⟩,⟨Z926,(R u1 Z1647 1),Z2579,Z3606⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z4067 u43 43) u107 107),(R u1 Z383 1),(R u1 Z383 1)⟩,Z1110,Z1889,Z2771⟩,⟨⟨Z609,Z4159,Z609,Z609⟩,(R (R Z1344 u59 59) u155 155),(R u57 Z2072 57),(R u128 Z2899 128)⟩,⟨(R u1 Z798 1),(R u96 Z1510 96),Z2365,Z3359⟩,⟨(R (R Z976 u52 52) u148 148),Z1710,(R u123 Z2628 123),Z3668⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4086,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1155 71),(R u70 Z1935 70),Z2797⟩,⟨(R u6 Z642 6),Z1389,Z2161,(R u123 (R Z3050 u107 107) 123)⟩,⟨Z860,Z1546,Z2422,Z3417⟩,⟨Z996,(R Z1743 u66 66),Z2684,Z3824⟩⟩⟩,⟨⟨⟨⟨Z141,Z4034,Z141,Z141⟩,Z1043,(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z506,Z4121,Z506,Z506⟩,(R u57 Z1223 57),(R u71 Z1988 71),Z2824⟩,⟨(R u7 Z691 7),Z1428,Z2311,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z900,Z1575,(R u57 Z2505 57),Z3519⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4053 u43 43) u107 107),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1076 6),Z1851,Z2757⟩,⟨⟨Z569,Z4147,Z569,Z569⟩,(R (R Z1293 u58 58) u154 154),Z2023,Z2857⟩,⟨(R u71 Z732 71),Z1481,Z2339,Z3317⟩,⟨Z933,(R u1 Z1655 1),(R (R Z2588 u113 113) u122 122),Z3632⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4072,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),(R Z1900 u69 69),Z2780⟩,⟨⟨Z616,Z4163,Z616,Z616⟩,(R u123 Z1358 123),(R Z2086 u43 43),(R u128 Z2903 128)⟩,⟨(R u1 Z811 1),Z1514,(R Z2377 u112 112),Z3376⟩,⟨Z980,Z1720,(R u123 Z2638 123),Z3703⟩⟩,⟨⟨⟨Z453,Z4102,Z453,Z453⟩,Z1170,(R u70 Z1944 70),Z2803⟩,⟨(R u6 Z650 6),(R Z1396 u32 32),(R (R Z2168 u105 105) u122 122),(R u123 Z3086 123)⟩,⟨Z872,Z1552,(R (R Z2431 u107 107) u112 112),Z3441⟩,⟨Z1001,Z1749,Z2688,Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4039,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R Z1053 u69 69),Z1833,Z2730⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R (R Z4126 u43 43) u107 107),(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u57 Z1231 57),(R u71 Z1997 71),Z2835⟩,⟨(R u7 Z700 7),(R (R Z1450 u61 61) u157 157),(R Z2326 u125 125),(R u128 (R u123 Z3244 123) 128)⟩,⟨Z907,(R u128 (R u96 Z1617 96) 128),Z2547,Z3546⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4058,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1091 70),(R Z1874 u5 5),Z2761⟩,⟨⟨Z577,Z4151,Z577,Z577⟩,Z1312,Z2038,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u48 Z746 48),Z1490,(R u48 Z2343 48),Z3321⟩,⟨(R Z947 u67 67),(R (R Z1687 u105 105) u113 113),(R Z2593 u122 122),Z3641⟩⟩,⟨⟨⟨Z425,Z4076,Z425,Z425⟩,(R u7 Z1129 7),(R u6 Z1912 6),Z2785⟩,⟨⟨Z625,Z4167,Z625,Z625⟩,(R u123 Z1368 123),Z2135,(R u57 Z2928 57)⟩,⟨(R u65 Z830 65),(R u96 Z1519 96),(R u48 Z2384 48),Z3384⟩,⟨Z985,Z1725,Z2675,Z3773⟩⟩,⟨⟨⟨Z460,Z4107,Z460,Z460⟩,(R (R Z1189 u8 8) u32 32),(R u70 Z1950 70),Z2808⟩,⟨(R u70 Z664 70),Z1404,(R (R Z2270 u107 107) u112 112),Z3178⟩,⟨Z878,(R Z1559 u32 32),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3469⟩,⟨Z1009,Z1775,Z2692,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4027,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1028 u5 5),(R (R Z1797 u67 67) u107 107),Z2698⟩,⟨⟨(R Z472 u66 66),(R (R Z4113 u43 43) u107 107),(R Z472 u66 66),(R Z472 u66 66)⟩,(R u96 Z1198 96),(R u7 Z1967 7),Z2815⟩,⟨(R u70 Z674 70),(R u96 Z1413 96),Z2283,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z889,(R u96 Z1565 96),(R u57 Z2490 57),Z3489⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4045,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1063 6),Z1841,(R Z2750 u125 125)⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R (R Z4131 u43 43) u107 107),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1275,(R u71 Z2004 71),Z2844⟩,⟨(R u71 Z717 71),Z1462,(R u48 Z2331 48),(R u128 Z3295 128)⟩,⟨(R Z921 u3 3),(R u96 Z1634 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3598⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4063,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1102 70),Z1883,Z2767⟩,⟨⟨(R Z601 u5 5),Z4156,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1321 u122 122),(R (R Z2061 u72 72) u112 112),(R u128 Z2890 128)⟩,⟨(R (R Z787 u72 72) u112 112),(R Z1505 u32 32),Z2361,Z3351⟩,⟨(R Z972 u148 148),Z1704,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3661⟩⟩,⟨⟨⟨Z437,Z4083,Z437,Z437⟩,(R u71 Z1150 71),(R u6 Z1923 6),Z2791⟩,⟨(R u6 Z635 6),Z1379,Z2154,(R u123 (R u121 Z3036 121) 123)⟩,⟨Z854,Z1526,Z2396,Z3412⟩,⟨Z991,Z1736,Z2680,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4031,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,Z1812,Z2706⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z4118,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,(R u96 Z1207 96),(R u7 Z1976 7),Z2820⟩,⟨Z682,(R u96 Z1418 96),(R (R Z2301 u61 61) u173 173),Z3231⟩,⟨(R Z896 u66 66),(R u96 Z1570 96),(R u57 Z2499 57),Z3501⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4049,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1071 6),Z1848,Z2754⟩,⟨⟨Z562,Z4137,Z562,Z562⟩,Z1286,(R u48 Z2016 48),Z2853⟩,⟨(R u71 Z727 71),(R Z1478 u125 125),Z2335,(R u128 (R u96 Z3305 96) 128)⟩,⟨Z928,(R u1 Z1649 1),Z2580,Z3610⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4068,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1116 7),Z1890,Z2776⟩,⟨⟨Z610,Z4160,Z610,Z610⟩,(R (R Z1345 u59 59) u155 155),(R u57 Z2074 57),(R u128 Z2900 128)⟩,⟨(R u1 Z802 1),(R u96 Z1511 96),Z2372,Z3372⟩,⟨(R (R Z977 u52 52) u148 148),(R Z1715 u2 2),(R u123 Z2629 123),Z3670⟩⟩,⟨⟨⟨Z448,Z4087,Z448,Z448⟩,(R u71 Z1156 71),(R u70 Z1938 70),Z2800⟩,⟨(R u6 Z644 6),Z1390,(R (R Z2164 u105 105) u122 122),Z3052⟩,⟨Z863,Z1547,Z2424,Z3424⟩,⟨Z998,(R Z1744 u66 66),Z2685,Z3854⟩⟩⟩,⟨⟨⟨⟨Z161,Z4036,Z161,Z161⟩,Z1045,Z1826,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z512,Z4122,Z512,Z512⟩,(R u57 Z1225 57),(R u71 Z1991 71),Z2829⟩,⟨(R u7 Z694 7),Z1429,Z2317,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z902,Z1576,(R u57 Z2506 57),Z3521⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4054,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1077 6),Z1852,Z2758⟩,⟨⟨Z574,Z4148,Z574,Z574⟩,(R (R Z1294 u58 58) u154 154),(R u48 Z2025 48),Z2859⟩,⟨Z735,Z1486,(R u48 Z2340 48),Z3318⟩,⟨Z937,(R u65 Z1670 65),(R (R Z2589 u113 113) u122 122),Z3633⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4073,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1124 7),(R Z1901 u69 69),Z2782⟩,⟨⟨Z618,Z4164,Z618,Z618⟩,Z1365,Z2117,Z2908⟩,⟨(R Z814 u145 145),Z1516,(R Z2378 u112 112),Z3378⟩,⟨Z981,Z1721,(R u123 Z2640 123),Z3750⟩⟩,⟨⟨⟨Z454,(R (R Z4103 u43 43) u107 107),Z454,Z454⟩,Z1176,(R u70 Z1946 70),Z2805⟩,⟨(R u6 Z651 6),(R Z1400 u32 32),Z2263,(R u123 Z3087 123)⟩,⟨Z873,Z1553,(R (R Z2433 u107 107) u112 112),Z3443⟩,⟨Z1002,Z1752,Z2689,Z4016⟩⟩⟩,⟨⟨⟨⟨Z187,Z4041,Z187,Z187⟩,(R Z1054 u69 69),Z1836,Z2736⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R (R Z4127 u43 43) u107 107),(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u57 Z1234 57),(R u71 Z1999 71),Z2836⟩,⟨(R u7 Z701 7),(R (R Z1451 u61 61) u157 157),(R (R Z2327 u105 105) u125 125),(R u128 Z3246 128)⟩,⟨Z911,(R u128 (R u96 Z1620 96) 128),Z2548,Z3550⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4059,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1093 70),(R Z1875 u5 5),Z2762⟩,⟨⟨Z578,Z4152,Z578,Z578⟩,(R (R Z1317 u89 89) u122 122),Z2040,(R (R Z2883 u64 64) u184 184)⟩,⟨(R u48 Z752 48),Z1491,(R u48 Z2345 48),Z3323⟩,⟨(R Z949 u67 67),Z1693,Z2594,Z3642⟩⟩,⟨⟨⟨Z427,Z4078,Z427,Z427⟩,(R u7 Z1130 7),(R u6 Z1915 6),Z2786⟩,⟨(R Z627 u69 69),(R Z1369 u89 89),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R (R Z840 u89 89) u113 113),(R u96 Z1520 96),(R u48 Z2385 48),Z3385⟩,⟨Z986,Z1727,Z2676,Z3810⟩⟩,⟨⟨⟨Z463,Z4108,Z463,Z463⟩,Z1190,(R u70 Z1951 70),Z2811⟩,⟨(R u70 Z667 70),(R u96 Z1406 96),(R (R Z2272 u107 107) u112 112),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z880,(R u96 Z1561 96),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3470⟩,⟨Z1013,Z1778,Z2693,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4028,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1032,(R (R Z1798 u67 67) u107 107),Z2699⟩,⟨⟨Z477,Z4114,Z477,Z477⟩,(R u96 Z1200 96),(R u7 Z1968 7),Z2817⟩,⟨(R u70 Z676 70),(R u96 Z1414 96),(R (R Z2297 u61 61) u173 173),(R u128 Z3198 128)⟩,⟨(R Z892 u66 66),(R u96 Z1566 96),(R u57 Z2493 57),Z3491⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4046,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1065 6),Z1842,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4133,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1277,Z2005,Z2845⟩,⟨(R u71 Z721 71),Z1468,(R u48 Z2332 48),(R u128 (R u96 Z3297 96) 128)⟩,⟨(R Z924 u3 3),Z1640,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3601⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4065,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1103 70),Z1884,Z2768⟩,⟨⟨(R Z602 u5 5),Z4157,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1322,(R (R Z2063 u72 72) u112 112),Z2892⟩,⟨Z792,(R u96 Z1508 96),Z2362,Z3352⟩,⟨(R (R Z973 u52 52) u148 148),Z1705,(R u123 Z2625 123),Z3663⟩⟩,⟨⟨⟨Z440,Z4084,Z440,Z440⟩,(R u71 Z1152 71),(R u6 Z1924 6),Z2792⟩,⟨(R u6 Z638 6),Z1384,Z2156,(R u123 (R u121 Z3038 121) 123)⟩,⟨Z856,Z1534,Z2398,Z3413⟩,⟨Z992,(R Z1741 u66 66),Z2681,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4032,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1039,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2707⟩,⟨⟨Z501,Z4119,Z501,Z501⟩,(R Z1212 u72 72),(R u7 Z1977 7),Z2821⟩,⟨Z686,Z1421,Z2304,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z897 u66 66),Z1571,(R u57 Z2502 57),Z3505⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4051,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1073 6),Z1849,Z2755⟩,⟨⟨Z563,Z4138,Z563,Z563⟩,(R (R Z1291 u58 58) u154 154),(R u48 Z2019 48),Z2854⟩,⟨(R u71 Z729 71),(R (R Z1479 u89 89) u125 125),Z2336,(R u128 (R u96 Z3308 96) 128)⟩,⟨Z929,(R u1 Z1650 1),Z2583,Z3611⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4070,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1118 7),Z1892,Z2777⟩,⟨⟨Z612,Z4161,Z612,Z612⟩,(R (R Z1346 u59 59) u155 155),(R u57 Z2081 57),Z2901⟩,⟨(R u1 Z804 1),Z1512,Z2374,Z3373⟩,⟨Z978,(R Z1716 u2 2),Z2630,Z3689⟩⟩,⟨⟨⟨Z450,Z4088,Z450,Z450⟩,Z1158,(R u70 Z1940 70),Z2801⟩,⟨(R u6 Z647 6),Z1391,(R (R Z2166 u105 105) u122 122),(R u128 (R u123 Z3083 123) 128)⟩,⟨(R Z866 u2 2),Z1549,(R (R Z2429 u107 107) u112 112),Z3425⟩,⟨Z999,(R Z1745 u66 66),Z2686,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4037,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1048,Z1827,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R (R Z4123 u43 43) u107 107),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u57 Z1226 57),(R u71 Z1993 71),Z2833⟩,⟨(R u7 Z695 7),Z1430,(R (R Z2323 u105 105) u125 125),(R u128 (R u123 Z3242 123) 128)⟩,⟨Z903,Z1586,Z2511,Z3524⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4056,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1086 70),Z1860,Z2759⟩,⟨⟨Z575,Z4149,Z575,Z575⟩,(R (R Z1295 u58 58) u154 154),(R u48 Z2028 48),Z2862⟩,⟨Z739,Z1487,(R u48 Z2341 48),Z3319⟩,⟨Z939,(R u65 Z1673 65),(R (R Z2591 u113 113) u122 122),Z3635⟩⟩,⟨⟨⟨Z421,Z4074,Z421,Z421⟩,(R u7 Z1126 7),(R Z1902 u69 69),Z2783⟩,⟨⟨Z619,Z4165,Z619,Z619⟩,(R u123 Z1366 123),Z2124,(R u57 Z2926 57)⟩,⟨(R u65 Z821 65),Z1517,(R Z2381 u112 112),Z3380⟩,⟨Z982,Z1722,(R Z2643 u113 113),Z3756⟩⟩,⟨⟨⟨Z457,Z4104,Z457,Z457⟩,(R (R Z1184 u8 8) u32 32),(R u70 Z1947 70),Z2806⟩,⟨(R u6 Z653 6),(R u96 Z1402 96),Z2264,(R u123 Z3088 123)⟩,⟨Z875,(R Z1555 u32 32),(R u48 Z2437 48),Z3445⟩,⟨Z1003,(R (R Z1768 u3 3) u43 43),Z2690,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4042,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1055 u69 69),Z1837,Z2742⟩,⟨⟨Z527,(R (R Z4128 u43 43) u107 107),Z527,Z527⟩,(R u57 Z1235 57),(R u71 Z2000 71),Z2838⟩,⟨(R u7 Z704 7),(R (R Z1453 u61 61) u157 157),(R (R Z2328 u105 105) u125 125),(R u128 Z3247 128)⟩,⟨Z913,(R u128 (R u96 Z1622 96) 128),Z2551,Z3581⟩⟩,⟨⟨⟨Z368,Z4060,Z368,Z368⟩,(R u70 Z1095 70),Z1879,Z2764⟩,⟨⟨Z579,Z4153,Z579,Z579⟩,(R (R Z1318 u89 89) u122 122),Z2043,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R (R Z760 u8 8) u32 32),Z1499,Z2346,Z3325⟩,⟨(R Z950 u67 67),Z1695,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3644⟩⟩,⟨⟨⟨Z431,Z4079,Z431,Z431⟩,(R u71 Z1139 71),(R u6 Z1918 6),Z2787⟩,⟨(R Z628 u69 69),Z1375,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u123 (R u121 Z3026 121) 123)⟩,⟨Z845,(R u96 Z1522 96),(R u48 Z2386 48),Z3386⟩,⟨Z987,Z1730,Z2677,Z3811⟩⟩,⟨⟨⟨Z466,Z4109,Z466,Z466⟩,(R u96 Z1191 96),Z1952,Z2812⟩,⟨(R u70 Z668 70),(R u96 Z1407 96),(R (R Z2274 u107 107) u112 112),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z882,(R u96 Z1562 96),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3472⟩,⟨Z1019,Z1784,Z2694,(R (R Z4022 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4029,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1034,Z1799,Z2700⟩,⟨⟨Z480,Z4116,Z480,Z480⟩,Z1202,(R u7 Z1973 7),Z2818⟩,⟨(R u70 Z677 70),Z1415,(R (R Z2299 u61 61) u173 173),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z894 u66 66),(R u96 Z1567 96),(R u57 Z2496 57),Z3495⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4047,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1067 6),Z1846,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z554,Z4135,Z554,Z554⟩,Z1280,Z2011,Z2846⟩,⟨(R u71 Z723 71),(R (R Z1476 u89 89) u125 125),(R u48 Z2333 48),(R u128 (R u96 Z3299 96) 128)⟩,⟨Z925,(R u1 Z1644 1),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3602⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4066,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1105,Z1886,Z2770⟩,⟨⟨Z607,Z4158,Z607,Z607⟩,Z1333,(R u57 Z2070 57),(R u128 Z2896 128)⟩,⟨(R u1 Z795 1),(R u96 Z1509 96),Z2363,Z3353⟩,⟨(R (R Z975 u52 52) u148 148),Z1707,Z2627,Z3665⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4085,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1153 71),(R u6 Z1925 6),Z2796⟩,⟨(R u6 Z641 6),Z1385,Z2158,(R u123 (R u121 Z3040 121) 123)⟩,⟨Z858,Z1545,(R Z2408 u43 43),Z3415⟩,⟨Z993,(R Z1742 u66 66),Z2683,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4033,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1041,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2713⟩,⟨⟨Z503,Z4120,Z503,Z503⟩,(R u57 Z1220 57),(R u7 Z1978 7),Z2823⟩,⟨(R u7 Z688 7),Z1425,Z2306,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z898,Z1572,(R u57 Z2503 57),Z3517⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4052,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1074 6),Z1850,Z2756⟩,⟨⟨Z566,Z4139,Z566,Z566⟩,(R (R Z1292 u58 58) u154 154),(R u48 Z2022 48),Z2856⟩,⟨(R u71 Z730 71),(R (R Z1480 u89 89) u125 125),Z2337,(R u128 (R Z3311 u112 112) 128)⟩,⟨Z931,(R u1 Z1653 1),Z2586,Z3613⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4071,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1120 7),Z1895,Z2778⟩,⟨⟨Z613,Z4162,Z613,Z613⟩,(R u123 Z1355 123),(R u57 Z2083 57),(R u128 Z2902 128)⟩,⟨(R u1 Z806 1),Z1513,(R Z2376 u112 112),Z3375⟩,⟨Z979,(R Z1718 u2 2),(R u123 Z2637 123),Z3696⟩⟩,⟨⟨⟨Z451,Z4089,Z451,Z451⟩,Z1163,(R u70 Z1941 70),Z2802⟩,⟨(R u6 Z648 6),Z1395,(R (R Z2167 u105 105) u122 122),(R u128 (R u123 Z3084 123) 128)⟩,⟨(R Z868 u2 2),Z1550,(R (R Z2430 u107 107) u112 112),Z3427⟩,⟨Z1000,Z1746,Z2687,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z4038 u43 43) u107 107),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1051 u69 69),Z1828,Z2729⟩,⟨⟨(R (R Z524 u67 67) u107 107),(R (R Z4125 u43 43) u107 107),(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R u57 Z1229 57),(R u71 Z1994 71),Z2834⟩,⟨(R u7 Z697 7),Z1439,(R (R Z2325 u105 105) u125 125),(R u128 (R u123 Z3243 123) 128)⟩,⟨Z905,(R u96 Z1614 96),Z2541,Z3545⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4057,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1089 70),Z1869,Z2760⟩,⟨⟨Z576,Z4150,Z576,Z576⟩,Z1306,(R Z2034 u8 8),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u48 Z743 48),Z1488,(R u48 Z2342 48),Z3320⟩,⟨(R Z945 u67 67),(R u65 Z1679 65),(R (R Z2592 u113 113) u122 122),Z3639⟩⟩,⟨⟨⟨Z424,Z4075,Z424,Z424⟩,(R u7 Z1127 7),Z1905,Z2784⟩,⟨⟨Z622,Z4166,Z622,Z622⟩,(R u123 Z1367 123),Z2126,(R u57 Z2927 57)⟩,⟨(R u65 Z824 65),(R u96 Z1518 96),Z2382,Z3382⟩,⟨Z984,Z1724,Z2674,Z3767⟩⟩,⟨⟨⟨Z459,Z4106,Z459,Z459⟩,(R (R Z1187 u8 8) u32 32),(R u70 Z1949 70),Z2807⟩,⟨(R u70 Z661 70),Z1403,Z2269,Z3158⟩,⟨Z876,(R Z1558 u32 32),(R u48 Z2439 48),Z3446⟩,⟨Z1004,Z1773,Z2691,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4043,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1056 u69 69),Z1839,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z532,(R (R Z4129 u43 43) u107 107),Z532,Z532⟩,Z1269,(R u71 Z2002 71),Z2839⟩,⟨(R u7 Z706 7),(R (R Z1454 u61 61) u157 157),Z2329,(R u123 Z3254 123)⟩,⟨Z916,(R u128 (R u96 Z1628 96) 128),Z2560,Z3582⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4061,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1099 70),Z1880,Z2765⟩,⟨⟨Z580,Z4154,Z580,Z580⟩,(R (R Z1319 u89 89) u122 122),Z2049,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u96 Z771 96),Z1500,Z2348,Z3327⟩,⟨Z951,Z1698,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3645⟩⟩,⟨⟨⟨Z433,(R (R Z4080 u43 43) u107 107),Z433,Z433⟩,(R u71 Z1144 71),(R u6 Z1920 6),Z2788⟩,⟨(R Z631 u69 69),Z1377,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u123 (R u121 Z3027 121) 123)⟩,⟨Z847,(R u96 Z1523 96),(R u48 Z2390 48),Z3388⟩,⟨Z989,Z1731,Z2678,Z3813⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4111,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u96 Z1194 96),Z1958,Z2813⟩,⟨(R u70 Z670 70),Z1409,Z2276,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z884,(R u96 Z1563 96),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3473⟩,⟨(R Z1025 u5 5),(R (R Z1794 u67 67) u107 107),Z2695,Z4025⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438206 ok2438206)
