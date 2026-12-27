import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2438119 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 100066832859176) (lf 286739) (lf 286739)) (lf 11611234469) (lf 117661570228418) (lf 17114718415)) (node (node (lf 810733705035423890) (lf 136354072559706) (lf 810733705035423890) (lf 810733705035423890)) (lf 33538661834789) (lf 5839151123) (lf 210015244632126)) (node (lf 2214830101) (lf 34638576115739) (lf 122610245001371) (lf 3408169)) (node (lf 99517145063587) (lf 105015911309487) (lf 8781695141208057757862) (lf 3408225))) (node (node (node (lf 1679517) (lf 119858847760436) (lf 1679517) (lf 1679517)) (lf 7449468967) (lf 5167996997) (lf 132507057856689)) (node (lf 100615985504407) (lf 30239992635415) (lf 186922681647172) (lf 141304224751857)) (node (lf 4228128799) (lf 846779546229620890) (lf 1135028616763637916) (lf 3408183)) (node (lf 10847144912193109418018) (lf 17248526513) (lf 16040878283) (lf 3285391))) (node (node (node (lf 5570224147) (lf 1523770) (lf 5570224147) (lf 5570224147)) (lf 1369121227842879528) (lf 1695823) (lf 2039929)) (node (lf 101715094462613) (lf 31339772813337) (lf 1761367) (lf 3547567)) (node (lf 2214846489) (lf 103916399665325) (lf 2883616) (lf 3547567)) (node (lf 10920724719606218129416) (lf 6644359235) (lf 8389500973) (lf 3449251))) (node (node (node (lf 29139004497941) (lf 2080894) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 16040845519) (lf 208915598770236)) (node (lf 102815008792731) (lf 101717107875993) (lf 999917328870719638) (lf 3195157)) (node (lf 11476983971) (lf 69823216705591) (lf 195720318304324) (lf 3391829)) (node (lf 1342097980676988962) (lf 1459212463857246274) (lf 69826438291535) (lf 3506559)))) (node (node (node (node (lf 1335443) (lf 117659019165736) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 1663051) (lf 9372026984762097385646)) (node (node (lf 30238247673875) (lf 136354877866086) (lf 30238247673875) (lf 30238247673875)) (lf 11363446580124630417428) (lf 14430150867) (lf 141304358756543)) (node (lf 10537361557) (lf 11584834533905444192282) (lf 990912328639266970) (lf 3244331)) (node (lf 98967322140834) (lf 140200551833775) (lf 132506789404841) (lf 3375461))) (node (node (node (lf 647199) (lf 138550545711156) (lf 647199) (lf 647199)) (lf 12819243183) (lf 7315497029) (lf 8892402629997261095088)) (node (lf 118209782210711) (lf 11437260579666835849238) (lf 186922681532436) (lf 1157564759124410608)) (node (lf 10805829787) (lf 33539064504349) (lf 122610245099679) (lf 3522871)) (node (lf 127005338443943) (lf 1153025970829459632) (lf 130857723248842) (lf 3457393))) (node (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 5302214727) (lf 25233924152)) (node (lf 119309428007063) (lf 66524279136281) (lf 1540278906820018198) (lf 3195149)) (node (lf 10805829785) (lf 139100906021021) (lf 843875) (lf 3162439)) (node (lf 128105521160359) (lf 15235326147) (lf 16175177901) (lf 3219847))) (node (node (node (lf 10182836931263069331474) (lf 131955623329876) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3959840787) (lf 7583965261) (lf 141304224653533)) (node (lf 120409073885339) (lf 12416622745) (lf 136903762026649) (lf 3277079)) (node (lf 15235113123) (lf 69823216672799) (lf 1892455) (lf 3359063)) (node (lf 11611234467) (lf 116561924366530) (lf 16175194343) (lf 100065759117336)))) (node (node (node (node (lf 17716936713) (lf 136350717116456) (lf 17716936713) (lf 17716936713)) (lf 15906349229) (lf 14698520779) (lf 1657386792527724592)) (node (node (lf 47832447000599) (lf 138554572243056) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163571364) (lf 14698602707) (lf 1153061708313116862)) (node (lf 12684894365) (lf 103916399648923) (lf 121510733455517) (lf 3309873)) (node (lf 56627600613411) (lf 12819341489) (lf 131957033582760) (lf 3539301))) (node (node (node (lf 1695919) (lf 116560447045686) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 15906480331) (lf 811091)) (node (lf 963870386419859607) (lf 105015642742935) (lf 121510599237781) (lf 3219847)) (node (lf 10671579287) (lf 68723570810925) (lf 140202699579551) (lf 3522875)) (node (lf 127005875298467) (lf 1153024871049330848) (lf 130857051963562) (lf 3424627))) (node (node (node (lf 12013723795) (lf 139650460008506) (lf 12013723795) (lf 12013723795)) (lf 16174686381) (lf 14027448519) (lf 136904835801273)) (node (lf 7969822190145161576584) (lf 66524279021593) (lf 122610110881991) (lf 3326221)) (node (lf 2617548835) (lf 16980091053) (lf 6913024035) (lf 3195211)) (node (lf 6789194545579406164104) (lf 14161633475) (lf 139104396091565) (lf 3441021))) (node (node (node (lf 117108257235091) (lf 119861129461846) (lf 117108257235091) (lf 117108257235091)) (lf 12148170899) (lf 16107839692) (lf 140754468831420)) (node (lf 120409073868947) (lf 136901614280857) (lf 1794139) (lf 3244315)) (node (lf 2751766563) (lf 12819325103) (lf 128108608643271) (lf 3539287)) (node (lf 12550758563) (lf 56630687883331) (lf 140203907735783) (lf 117657945423896)))) (node (node (node (node (lf 630813) (lf 102266661453876) (lf 630813) (lf 630813)) (lf 4228259887) (lf 14698504387) (lf 141303419363561)) (node (node (lf 10256632915856673923090) (lf 139654889193596) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 846777897163456660) (lf 14698569875) (lf 17249067261)) (node (lf 14832607389) (lf 102816351084699) (lf 139103053717661) (lf 3473717)) (node (lf 56628540137507) (lf 17248542881) (lf 16040960203) (lf 3457383))) (node (node (node (lf 1812111379) (lf 131953610063926) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 14832738501) (lf 1859795)) (node (lf 13745439023113) (lf 855785096552431766) (lf 990910679573217428) (lf 3416479)) (node (lf 14966579351) (lf 12685107381) (lf 1144036915530023070) (lf 3162431)) (node (lf 1035927981531652258) (lf 5570601027) (lf 7584194605) (lf 3252619))) (node (node (node (lf 1220629) (lf 1884262) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 14966972619) (lf 136904768684216)) (node (lf 50031738740763) (lf 136901614297269) (lf 999917878962176198) (lf 3260687)) (node (lf 87650737709102135901454371) (lf 9298010295745849426076) (lf 1859779) (lf 3211601)) (node (lf 8560118009301034123400) (lf 46734412128323) (lf 62129856897103) (lf 3383707))) (node (node (node (lf 99516339658901) (lf 138552827412566) (lf 99516339658901) (lf 99516339658901)) (lf 12550824099) (lf 5704933443) (lf 2089087)) (node (lf 1286173) (lf 136901614182553) (lf 1558295504352788506) (lf 3391779)) (node (lf 3557105701) (lf 12819292319) (lf 128108608413863) (lf 3490139)) (node (lf 7315267629) (lf 118211393151171) (lf 140203907735727) (lf 136349643374616))))) (node (node (node (node (node (lf 548883) (lf 102265856147496) (lf 548883) (lf 548883)) (lf 12684992683) (lf 126457663250626) (lf 17114718383)) (node (node (lf 954848893111279762) (lf 138553095848026) (lf 954848893111279762) (lf 954848893111279762)) (lf 29140480991253) (lf 6107586627) (lf 210015244632126)) (node (lf 4093911069) (lf 11584834534455804051498) (lf 999920078253867210) (lf 3457321)) (node (lf 99517413499043) (lf 140200551866551) (lf 1044962122311188646) (lf 3440993))) (node (node (node (lf 1679533) (lf 126455917625396) (lf 1679533) (lf 1679533)) (lf 7449600047) (lf 7315497035) (lf 132507057660081)) (node (lf 118208171548823) (lf 11437260579666835947558) (lf 186922681647124) (lf 17249050873)) (node (lf 2080595991) (lf 855786745484361882) (lf 1135028616360984732) (lf 3424567)) (node (lf 100616656707747) (lf 17248526497) (lf 16040878251) (lf 3309935))) (node (node (node (lf 3422773267) (lf 116560715481146) (lf 3422773267) (lf 3422773267)) (lf 1369155862660497452) (lf 5436465227) (lf 3080313)) (node (lf 119307280507029) (lf 66524279136309) (lf 47834326425623) (lf 3383707)) (node (lf 2214830105) (lf 103916399665309) (lf 23622975520) (lf 3178821)) (node (lf 97318121824421) (lf 6644392003) (lf 13429788193594314162220) (lf 3473785))) (node (node (node (lf 46731190542357) (lf 117661971955796) (lf 46731190542357) (lf 46731190542357)) (lf 3691405347) (lf 8781650092566125297862) (lf 25502392380)) (node (lf 120407194837147) (lf 136901614297257) (lf 136903762043093) (lf 3227925)) (node (lf 12013854883) (lf 69823216705583) (lf 195720318304292) (lf 3424597)) (node (lf 1342104577880981547) (lf 117111747289283) (lf 69826438291503) (lf 3539327)))) (node (node (node (node (lf 1597587) (lf 119858042454056) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 1486230763086635074) (lf 1974385)) (node (node (lf 47830433718291) (lf 138553901154406) (lf 47830433718291) (lf 47830433718291)) (lf 11363464594523139899412) (lf 14698586323) (lf 140754603065566)) (node (lf 12684861595) (lf 105016045559979) (lf 999919527894007962) (lf 3309867)) (node (lf 98967590576290) (lf 140200551833759) (lf 136904835915945) (lf 3391845))) (node (node (node (lf 148439304618014) (lf 139650057355316) (lf 148439304618014) (lf 148439304618014)) (lf 16040468655) (lf 14027432139) (lf 9445818464107209818288)) (node (lf 819742003801809042) (lf 11437260579116744491030) (lf 119311307530389) (lf 3162371)) (node (lf 10805829783) (lf 68723570860085) (lf 140202699612367) (lf 3359035)) (node (lf 127005875314855) (lf 1153025970829459616) (lf 130857723248810) (lf 3482023))) (node (node (node (lf 10403094675) (lf 131953878499386) (lf 10403094675) (lf 10403094675)) (lf 16174686383) (lf 7449731147) (lf 141303956185305)) (node (lf 6789122479188201341064) (lf 31339638497305) (lf 188022327394326) (lf 3244301)) (node (lf 10805813401) (lf 12685058221) (lf 811075) (lf 3211591)) (node (lf 97318121808009) (lf 13624729795) (lf 16980484301) (lf 3375485))) (node (node (node (lf 10182981046451145187346) (lf 136353669906516) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12282405043) (lf 1513271052884099148) (lf 141304224522429)) (node (lf 102815008776339) (lf 16711622837) (lf 119311374647448) (lf 3490073)) (node (lf 8338730055520019054755) (lf 11732412989545260630046) (lf 1612349146651181126) (lf 3408215)) (node (lf 12550774955) (lf 14228750533) (lf 17114734831) (lf 102264782405656)))) (node (node (node (node (lf 1245321) (lf 138549740404776) (lf 1245321) (lf 1245321)) (lf 8707709976289488486564) (lf 120410416439491) (lf 132507192107241)) (node (node (lf 47830836371475) (lf 139654083887216) (lf 47830836371475) (lf 47830836371475)) (lf 846777897163571348) (lf 14430134467) (lf 140203706269886)) (node (lf 14832378013) (lf 105015911276715) (lf 139103053766861) (lf 3375413)) (node (lf 56628003282983) (lf 17248542909) (lf 136355080093864) (lf 3359079))) (node (node (node (lf 13825851550) (lf 117659958689846) (lf 13825851550) (lf 13825851550)) (lf 12819226791) (lf 14027432133) (lf 811059)) (node (lf 963870386419851410) (lf 855785096552530086) (lf 119311307415701) (lf 3227907)) (node (lf 12819095707) (lf 68723570810909) (lf 1144036915530088654) (lf 3178813)) (node (lf 127005875364007) (lf 1597507) (lf 1941613) (lf 3473779))) (node (node (node (lf 14161207443) (lf 1736788) (lf 14161207443) (lf 14161207443)) (lf 16174686377) (lf 14966989007) (lf 140754200363224)) (node (lf 7969822190145161560200) (lf 12416639157) (lf 122610110881943) (lf 3162383)) (node (lf 6644080675) (lf 16980091037) (lf 1892579) (lf 3244363)) (node (lf 8560118009301034123428) (lf 15235375299) (lf 1135039063399170220) (lf 3473789))) (node (node (node (lf 99516339626131) (lf 126458199326806) (lf 99516339626131) (lf 99516339626131)) (lf 12550856883) (lf 1728595) (lf 140754468700348)) (node (lf 837756402579759250) (lf 12416524441) (lf 190221619183690) (lf 3178785)) (node (lf 3557072931) (lf 12819325087) (lf 128108608643239) (lf 3359067)) (node (lf 837765199746654370) (lf 56630687948871) (lf 132507192058063) (lf 119856968712216)))) (node (node (node (node (lf 630829) (lf 1474612) (lf 630829) (lf 630829)) (lf 7449485359) (lf 981897982156300482) (lf 132507192074417)) (node (lf 10256777031044749778962) (lf 1499191) (lf 8043744303020015894674) (lf 141304358969585)) (node (lf 8117414157133615939732) (lf 855787295844221098) (lf 1135028616763703500) (lf 3506485)) (node (lf 56628540203047) (lf 12685090993) (lf 16040960171) (lf 3342701))) (node (node (node (lf 5570207763) (lf 136351656640566) (lf 5570207763) (lf 5570207763)) (lf 1450033) (lf 15906480325) (lf 1859763)) (node (lf 31338296188951) (lf 855784546461073558) (lf 972894631594852500) (lf 3449251)) (node (lf 14966841503) (lf 12685107373) (lf 1144036915261587614) (lf 3277119)) (node (lf 1384489) (lf 6644342851) (lf 68727060930637) (lf 3375481))) (node (node (node (lf 29138736029715) (lf 1966192) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 16040714443) (lf 1153058409375531192)) (node (lf 50031738707987) (lf 12416639145) (lf 999917878962176150) (lf 3293455)) (node (lf 11208532131) (lf 1564735) (lf 1859747) (lf 3342673)) (node (lf 8560118009301034107016) (lf 5167947843) (lf 62129856897071) (lf 3408255))) (node (node (node (lf 117108525703317) (lf 139652339056726) (lf 117108525703317) (lf 117108525703317)) (lf 12550824083) (lf 5704933395) (lf 25636626542)) (node (lf 2214830107) (lf 1531963) (lf 122610379350219) (lf 3227941)) (node (lf 3557138469) (lf 17114325175) (lf 131407143297191) (lf 3539291)) (node (lf 4094009381) (lf 127007486173379) (lf 17114718439) (lf 138548666662936))))) (node (node (node (node (node (lf 548899) (lf 1376296) (lf 548899) (lf 548899)) (lf 15906218155) (lf 126458200121538) (lf 140203773452495)) (node (node (lf 954862087519248530) (lf 139652607492186) (lf 954862087519248530) (lf 954862087519248530)) (lf 11363464596172608782372) (lf 6107586579) (lf 141304358887647)) (node (lf 4093878293) (lf 11584834534455804051482) (lf 999920078253867162) (lf 3522857)) (node (lf 99517413531813) (lf 140200551866543) (lf 1071983720075411622) (lf 3490145))) (node (node (node (lf 13691617436) (lf 131953475846196) (lf 13691617436) (lf 13691617436)) (lf 11879702699) (lf 5436448837) (lf 9445818464107210014928)) (node (lf 118209782161559) (lf 11437260579666835947542) (lf 1531270608053633044) (lf 17249050865)) (node (lf 4228112411) (lf 1548349) (lf 122610245099727) (lf 3473719)) (node (lf 127004935774371) (lf 17248493729) (lf 16040681643) (lf 3408241))) (node (node (node (lf 5570256915) (lf 117660227125306) (lf 5570256915) (lf 5570256915)) (lf 97318524526761) (lf 5436465223) (lf 25233924152)) (node (lf 119307817394327) (lf 31339772715033) (lf 188022327492678) (lf 3178761)) (node (lf 1297054836638056472) (lf 139100906021045) (lf 23622975520) (lf 3227973)) (node (lf 128104447402149) (lf 13356277955) (lf 16980517101) (lf 3506553))) (node (node (node (lf 46732801155093) (lf 119860995244116) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 1712209) (lf 208915598770236)) (node (lf 102814874558611) (lf 136901614297241) (lf 119311441764505) (lf 3162391)) (node (lf 15235080355) (lf 69823216705567) (lf 195719646969892) (lf 3490133)) (node (lf 11745468587) (lf 13691822274) (lf 13503521126143398363182) (lf 92369177608216)))) (node (node (node (node (lf 1597603) (lf 126455112319016) (lf 1597603) (lf 1597603)) (lf 12684992677) (lf 13893214411) (lf 1657386792662171728)) (node (node (lf 30238650343447) (lf 139653412798566) (lf 30238650343447) (lf 30238650343447)) (lf 11363464596172608667668) (lf 14295916739) (lf 140754603065534)) (node (lf 14832345243) (lf 105016045559963) (lf 121510733455565) (lf 3178801)) (node (lf 1368103) (lf 9371806279240076607646) (lf 136905372803241) (lf 3424613))) (node (node (node (lf 1433759) (lf 102266795671606) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 13758980293) (lf 9445818464106941382832)) (node (lf 963857191877664914) (lf 101717107859607) (lf 121510330785941) (lf 3187075)) (node (lf 12819112095) (lf 68723570860077) (lf 140202699612319) (lf 3391803)) (node (lf 100617059360931) (lf 1153025970829394080) (lf 130857723052202) (lf 3359091))) (node (node (node (lf 12013707411) (lf 136351925076026) (lf 12013707411) (lf 12013707411)) (lf 11879686313) (lf 7449731143) (lf 141303956185273)) (node (lf 7969822190145161576596) (lf 66524279119913) (lf 119311441748167) (lf 3260685)) (node (lf 88521290514584) (lf 12685058205) (lf 811043) (lf 3227975)) (node (lf 128104984289445) (lf 14161600707) (lf 16980484269) (lf 3391869))) (node (node (node (lf 86321931657363) (lf 138552693194836) (lf 86321931657363) (lf 86321931657363)) (lf 12550840499) (lf 132505178595533) (lf 139104127525053)) (node (lf 120407194820755) (lf 101716973658265) (lf 136354006220952) (lf 3162395)) (node (lf 1351717) (lf 11732696719070832476190) (lf 1612349146651181094) (lf 3424599)) (node (lf 11745452195) (lf 1630279) (lf 16175194319) (lf 1245208)))) (node (node (node (node (lf 1376393) (lf 139649252048936) (lf 1376393) (lf 1376393)) (lf 1433647) (lf 13893198019) (lf 141303419363565)) (node (node (lf 47832446984211) (lf 138555109113976) (lf 47832446984211) (lf 47832446984211)) (lf 828761849185206420) (lf 14430134419) (lf 141304359002361)) (node (lf 12684861589) (lf 105015911276699) (lf 139103053766813) (lf 3391797)) (node (lf 56628540153895) (lf 17248542905) (lf 136355549880488) (lf 3408231))) (node (node (node (lf 1204243) (lf 119858981978166) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 14832771277) (lf 679987)) (node (lf 1253401) (lf 855785096552530070) (lf 121510330671253) (lf 3326211)) (node (lf 14966579355) (lf 11658617006051033448476) (lf 1004422578034032798) (lf 3277117)) (node (lf 819750800968704162) (lf 4765294659) (lf 8389533805) (lf 3506547))) (node (node (node (lf 12013756563) (lf 1753174) (lf 12013756563) (lf 12013756563)) (lf 1080961229026328744) (lf 16040730831) (lf 140754200363192)) (node (lf 1269787) (lf 101717107974313) (lf 119311441649815) (lf 3211535)) (node (lf 2886000675) (lf 139100905971885) (lf 15504007363) (lf 3260747)) (node (lf 8560081976655523119240) (lf 8338874188302428700867) (lf 1957999) (lf 3506557))) (node (node (node (lf 117108525670547) (lf 131955757547606) (lf 117108525670547) (lf 117108525670547)) (lf 12282388643) (lf 5839167571) (lf 139104060407996)) (node (lf 981871590655615122) (lf 16711622825) (lf 190221619183642) (lf 3277089)) (node (lf 29140078370853) (lf 17114325179) (lf 131407277777095) (lf 3391835)) (node (lf 1417261) (lf 1468220762757849154) (lf 132507192058031) (lf 126454038577176)))) (node (node (node (node (lf 147339658756124) (lf 116560312827956) (lf 147339658756124) (lf 147339658756124)) (lf 4228243499) (lf 1679437) (lf 141303419347177)) (node (lf 100615582834835) (lf 34638441930775) (lf 1744981) (lf 17249067257)) (node (lf 1302559) (lf 855787295844221082) (lf 995415378645057692) (lf 3522869)) (node (lf 10846928735012546469922) (lf 12685090977) (lf 15906660523) (lf 3162479))) (node (node (node (lf 1812127763) (lf 138550679928886) (lf 1812127763) (lf 1812127763)) (lf 62125695688745) (lf 15906611405) (lf 1728691)) (node (lf 10330428900450345598996) (lf 1515577) (lf 990909030104334484) (lf 3482023)) (node (lf 8191210140627843104918) (lf 12685107357) (lf 2883664) (lf 3309887)) (node (lf 10920724719606218145828) (lf 5033746499) (lf 68727060930605) (lf 3408249))) (node (node (node (lf 46730922074131) (lf 2031736) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 14966972615) (lf 2072701)) (node (lf 10404224882845128286226) (lf 12416639129) (lf 972895731106496662) (lf 3326223)) (node (lf 11476967587) (lf 34638576148527) (lf 7315677253) (lf 3277139)) (node (lf 1400875) (lf 5704818755) (lf 69826572574799) (lf 3441023))) (node (node (node (lf 117110136316053) (lf 126458467762266) (lf 117110136316053) (lf 117110136316053)) (lf 6863008549520194945170) (lf 6107619411) (lf 210015244632126)) (node (lf 1946378261) (lf 34638710399003) (lf 122610379350171) (lf 3227943)) (node (lf 10773132750418941878306) (lf 17114325167) (lf 1071984270166999238) (lf 3318163)) (node (lf 7315365933) (lf 127008023044291) (lf 16040911055) (lf 139648178307096))))) (node (node (node (node (node (lf 141841429446674) (lf 116559507521576) (lf 141841429446674) (lf 141841429446674)) (lf 11879686309) (lf 126458200178887) (lf 140203773452463)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 102157552558725185994768402) (lf 141304358887615)) (node (lf 10805813403) (lf 11584825526706189451290) (lf 999920078253801626) (lf 3195179)) (node (lf 94569275629730) (lf 140200551866527) (lf 136905372803303) (lf 3514795))) (node (node (node (lf 385055) (lf 136351522422836) (lf 385055) (lf 385055)) (lf 11879702695) (lf 7315529805) (lf 9445818464107210014896)) (node (lf 118209782145171) (lf 11437233557518980268054) (lf 1531270608053633044) (lf 17249018097)) (node (lf 4228112407) (lf 33539064504365) (lf 140202699612375) (lf 3506487)) (node (lf 100617059377319) (lf 855787295642878112) (lf 15235375275) (lf 3441009))) (node (node (node (lf 82814444134824463330082835) (lf 119859250413626) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702697) (lf 7449747535) (lf 25233924152)) (node (lf 119307280507017) (lf 66524279136297) (lf 188022327492630) (lf 3178765)) (node (lf 10805829789) (lf 139100906021037) (lf 1859683) (lf 3342661)) (node (lf 128104984289447) (lf 13624713411) (lf 16175177933) (lf 3187075))) (node (node (node (lf 46732801187861) (lf 126458065109076) (lf 46732801187861) (lf 46732801187861)) (lf 3959840803) (lf 7583965263) (lf 208915598770236)) (node (lf 120407060603027) (lf 12416622761) (lf 136903762043033) (lf 3211543)) (node (lf 12013887651) (lf 69823216672815) (lf 195720318058532) (lf 3539285)) (node (lf 102815948431523) (lf 14228693186) (lf 13503584177088541343790) (lf 98966247473176)))) (node (node (node (node (lf 13020446866) (lf 131952670539816) (lf 13020446866) (lf 13020446866)) (lf 15906218149) (lf 13758980291) (lf 1657386792662171696)) (node (node (lf 47830836387863) (lf 136355548954736) (lf 47830836387863) (lf 47830836387863)) (lf 99517816152213) (lf 14295916691) (lf 140754602934462)) (node (lf 10805813397) (lf 103916399648939) (lf 139103053766869) (lf 3211569)) (node (lf 30239321546787) (lf 12819341497) (lf 136355549880550) (lf 3457381))) (node (node (node (lf 1695903) (lf 1490998) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 14832738507) (lf 9445818463007429755056)) (node (lf 963870386017198226) (lf 100617327796375) (lf 121510599237829) (lf 3195139)) (node (lf 14966595743) (lf 68723570860061) (lf 140202699579599) (lf 3440955)) (node (lf 127005338427555) (lf 1153025970560958624) (lf 129757540335786) (lf 3391859))) (node (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 14027448523) (lf 141303956054201)) (node (lf 7969822186296669536392) (lf 66524279119897) (lf 119311441748119) (lf 3293453)) (node (lf 1335331) (lf 16980091061) (lf 6913024067) (lf 3342663)) (node (lf 128104984289417) (lf 15235342531) (lf 139104396091597) (lf 3416479))) (node (node (node (lf 99516071190675) (lf 139652204838996) (lf 99516071190675) (lf 99516071190675)) (lf 12148170915) (lf 14027440332) (lf 140754468831452)) (node (lf 120409073901723) (lf 136901614280873) (lf 136354006204568) (lf 3195163)) (node (lf 29139809902627) (lf 12819325111) (lf 1612345298024710182) (lf 3490135)) (node (lf 12550791339) (lf 56630151012419) (lf 16175194287) (lf 116558433779736)))) (node (node (node (node (lf 368669) (lf 100067638165556) (lf 368669) (lf 368669)) (lf 3288719399) (lf 14698537163) (lf 132507192107185)) (node (node (lf 47832447049751) (lf 139654620758136) (lf 47832447049751) (lf 47832447049751)) (lf 846776247694688404) (lf 14698569923) (lf 141304359002353)) (node (lf 14832345237) (lf 105015911211163) (lf 139103053717709) (lf 3424565)) (node (lf 56628003266595) (lf 17248542897) (lf 16040960227) (lf 3424615))) (node (node (node (lf 1543675923) (lf 126456051843126) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 15906513101) (lf 203416228479026)) (node (lf 18143619768341) (lf 828762948696850582) (lf 990910679573217476) (lf 3350935)) (node (lf 12819095703) (lf 11658900734477227884572) (lf 1144036915530088606) (lf 3309885)) (node (lf 1035923583082487970) (lf 5033730115) (lf 7584194637) (lf 3539315))) (node (node (node (lf 7748434236364146507923) (lf 1785946) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 13893198023) (lf 140754200232120)) (node (lf 50031738724379) (lf 101717107974297) (lf 122609976533143) (lf 3244303)) (node (lf 3422871587) (lf 139100905971869) (lf 15504007331) (lf 3178833)) (node (lf 8560118005452542083208) (lf 1613893) (lf 69826572574823) (lf 3359103))) (node (node (node (lf 117110136283283) (lf 136353804124246) (lf 117110136283283) (lf 117110136283283)) (lf 12282388627) (lf 6107603027) (lf 1153060608667254972)) (node (lf 981886983952621714) (lf 16711622809) (lf 190221619118106) (lf 3359011)) (node (lf 3020234789) (lf 12819292335) (lf 131407277777063) (lf 3440987)) (node (lf 4094042157) (lf 1468229558850871362) (lf 140203907735759) (lf 131951596797976)))) (node (node (node (node (lf 1417373) (lf 117659824472116) (lf 1417373) (lf 1417373)) (lf 4228243495) (lf 5436448843) (lf 132507057856721)) (node (lf 118207768879251) (lf 34638307680279) (lf 46734814781461) (lf 17249067249)) (node (lf 2214846487) (lf 855787295844155546) (lf 1135028616763703452) (lf 3359031)) (node (lf 10847144907794660253730) (lf 17248526521) (lf 15906463915) (lf 3211631))) (node (node (node (lf 3422740499) (lf 139650191573046) (lf 3422740499) (lf 3422740499)) (lf 62125695672361) (lf 8707854109071898132676) (lf 15168323762)) (node (lf 88520954929301) (lf 31339772813353) (lf 990910679573102740) (lf 3514795)) (node (lf 1318945) (lf 16980091067) (lf 23622975520) (lf 3350935)) (node (lf 10920724715757726105608) (lf 5570617411) (lf 8389501005) (lf 3424633))) (node (node (node (lf 46732801122323) (lf 2064508) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 16040714439) (lf 25502392428)) (node (lf 10404368998033204142098) (lf 16711622839) (lf 999917878962077846) (lf 3391763)) (node (lf 15235063971) (lf 34638576148511) (lf 6644342821) (lf 3375445)) (node (lf 32438613270563) (lf 5704884293) (lf 69826572574767) (lf 3473791))) (node (node (node (lf 117110136348821) (lf 131956025983066) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 5839151171) (lf 25636626494)) (node (lf 4093878299) (lf 33539064487963) (lf 121510733373595) (lf 3309863)) (node (lf 95119098552483) (lf 17114325151) (lf 1071984270166999206) (lf 3375457)) (node (lf 11879686315) (lf 127008023109831) (lf 16040911023) (lf 98967321215016))))))
set_option maxRecDepth 524288 in
private def p2438119 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c3c24a8392f2199a540c1f1064529fe23e8a3e8f9b0cac33146b98d721f3432f4a7d8bae19ea53dc6450b6a22a253cc32512e929de48887ca94eb18242d44a7384da0c72538c31d0c7616a2537c07d01a529b64ee866294d7197c4ee867a94d322a43224a67865625d2532c5d714c71f5c33d4a618a82198c52fc9770f0129762d9867094b717543464a59814a25aa4eac179121d1c7e4ea871e94af168c19149e189ce2782490c92100552956032828894a71524528c1950ad91e3e3c784a2949f1f74391c7c10e4529363ee87978f821e5a525ca190c9129262a985a8948f17143384a4582021502521c0cb09d51c9e3b787870e4d1efe3b587cf0f5d1d964a78a348d771aec3df471b864a198a35fc2890e361afc3b28a34948317ec3464a3f8122131a4d0c4c713421dba51ec5d50c5128ee23a84a0947312640794a3785de195251ac475094527d64fa8562946723dc2b148a58c6e22943244a3183621612517c6970ce128b616c826b052128ae23f86aa8d5f1f2435746d58daa00aa514c091054d289e12c82a4944b01841434a23831a15b2363c6c7003928861678646915322a43df4a1f88ea1ab603284a28d571ab43554a1d8c86019450cca190f89286e3ea8a19928e128a4c1c4911305285e01585e50db61df43d14a15878e10b41f442ad82b60ab414a4a13891614124bdc6a51426252c2e7897a942719cc33885191371284602880aa941f0b6c506c1ab03b1252e1a9894a941717d40d7857e94130b6c1594a0788720fa2502c5f50c59280650085d10b9e23340128a0386a619ca500c66f0ce20d44466c515119927fe1bd868e93fb0d3c149496b89ca25aa4fdc5e90af927e62ea867a9333044c21e899893ef094c1d449f591ee190a4f9c24d03b527c60d182b68ec312943b086b913df1ef432149ed932e190a4f5c1b1056d27a61b0867e93cf24fc3de49e5827e15024f1c2f70cad2786178865693bf197c4eec93b0f95276e273865893b317ac47f49d78fa2197a4eac7d90f11274e33f89d1924e13124e7c7c10ed923463ec87688f1f234433d46bd8f1e19f435e87de8e7700ac1b586d90f421cea4e6c5c50cdd272e37287c70de5255e17389568dbb09b419c82908d6f00ac35b86dc93930d6c33f49c786560c124e2c63b0b55270e1e284029383096414449bf81e20c8a382c34f0ce51b063608704937b178433d49bb92761e224afc95f0c8526e62e78998936f0dec4b248a7914e1c5a4dac8a70ec526ce2eb89b18a9215aa4d7c5490add26b62a485d70ad926261b78988935706ac2bf49a984e60e0c18e47d78fae1b0e36187bb0c85269e29786050d1526962a0867b12761dfa29fc53f0886102a4d1c23300651aee35d878291a323443eb49a18d7e1f14323499f8a8a2676223867a93370bac32b47158f9e1c523c5c7cf0f1526662e880248dd71e1c37549978d761efa376c7c70dd91bbe3e486ee932709cc4c949958b6a243a4c9c33f063926462f5868c931f1314226867a931b177433d498b868a0c724c4c2730569261e300868a930b09ac16c82b48e071af438149838a4a260620b850a92ff162c17a865492fb1b0c3eb867a92f7145c337497592ea19224bcc7bd12ef1f3c3e649758f7a1ae43e6866292e7138c32c497189c6195a4b7c4e30ca525b6175865492d7122426e49698d3a19524b3c3751169259613582d30569258e29484e092c3191c4afc7bb12bb1b0c3eb867e92b70a8c4acc92d0e3d255e12983b092ab246c14249538bd61a2a4a8c4190a151c76360871c929f1d8435c894d8f7a191a4a5c351004924f649e8646929319243de87cf0e2a0a224a3c6bf0ec92516351865692870a244a0c7650f0e1c6a49fc7cf0ec11c664718718927b1eec49dc7d90fad24e648887ba926f149c27049358a92159237ec7b90df924ce351893185be1952497c5e90afd1cae361872a925b1b0c3dd864892570b7c32b49298bba19f2493c76d0f821f72492c2eb12471a9c32a49218dae1d363dc874c923f11f448ec3f30989246e32488f591ea1c5248cc26b05b20ada48bc699069e19c248ac25b06560a12489c259057e0654144856f0e2624463ec8792921f15242b1490d82321484217843d0b5d23ee21788fa9217122427184da9213117c480490783e216c2482c1a50b16160a481c5e90b61240611b803291ff1a6c34548fd8862142247dc4310cdd23e62fb86970d1523de3c588f58f9e1ef2479c097012a22ba478c2a30ada1c943ccc7ab0f3123be02c84a291db014431f48eb870e14c434948e9863a04ec28248e781e21412472c3dd0ac1238e35e878e91c3024415248df832a0a8a46ec09100ca131c25188db91a21da246cc6990ce5235e2cd86850ce123562a9863e91a7017c25148d18d861d7a467c6c30ed2131245ec00702f622f2466c5130049232e1a488b8919309e4463c27b001d23162d585b1042210c401248c386ea0c6a36ac6d50d63007435886c88d571aac00348c18ab210642d748bf800e22f600e86ab0f8e1b1a45dc7d90e3d22e62e685cb004922de20b852b0a0522d61368339063922ce1b0867c9163104c1ea48af8332066c456c00700561abc3e486d491571b5401548a98cbe229e35d87d0914b1eb43ec87ba91470f241e385a89143124c24a800e913f029426e489d83020a5244dc07d0975) (q (ReplayFast.packedGroup 6 0x1dbc5b48ab096f319fc1b1836504b614f42a0899d027e22ac1d58751064a252c558841d0e261d0436d84f30a96102a3ffc7ff1086211c42284770c86298c3de87bb0f8a24fc3b788d112761e1425184f509e6131c33f853d0a82040401c8b738246037422182230dde22aa3ffcb7316f2201c3ff88091016096c23e87d716fb19fc1b283630c862dee3de87c5127e1dbc3b98785094613d4279854b0a9a14f401c844311592de6166881d104211dc3218a630f7a1eec3e2893f0ede234449d878509ea19fc06c836300d12dce32387bd0f761f1449f876f11a224ec3c2867f0cf60d941b1806904b62dcc4038809101611f426284f3098e1dcc22684a109460edc01b8b778a9a22b2034c81d1042207c23b84c50946150427a84c7089a040401c80b711561b840344b758ea2102a5b9c6470f7a1c5412d87c50f0a05e4142832513ca0eaa5b8c47d098d2dae5b587dd132e2dbe3238b6d96da0b1c166881696db1ffc161880096d727a433f88311066200440b883508ea0b3412d81790c8e1ef438a876f050a2da617e84f496cf09841514b6583ca16b25b1c52f16c314c40194add83e22b725afc88f0ff2150429e814302822d7623484670da92d6e03f834d05252d6604884ca96af2d0c3fe4b5596aa200416887e896ab0b2416387e496a704bc0a64b51835e16125a7c83b109a27a444b4b4d83e22c642d54b4b963216a25a4c03108b22d1e2d8877903e52d1622e845907a92d0e3f589e90fd12d0609a80f2967f11843048b3d805a14ea29bc55b04de18fa299c537005e14ca59dc6190c3a16a259cc48d0ab218fa4c9c13901591f662aa857c8f9f0a4c14c826f030d1f2603d84b90236123c07b47c78f82148425b47c18976045c25b47b984e2123c31f47a18a1a1e823dbc0a705691ed61e383e30f5d1e1e00482710f0d1ece2da865e8f6316542bf44c389860a9a3d7c5a90ef2174a3d6c17912291e8627d85110ef200923c3c077041b0a54149820d030d1df620c83d48ef316a410285b08eeb05dc487473f86de264a00ec73f0039001e39f800680571df401546cd8f421b3235ac7a10d691d563d087548d671ee435946fb8f721bea371c7b90dc51d463e487508e0f1f2438346e18f921b8239cc7c70e711b963e386e48dbf1f0436f47738f9e1eba0acc7cf02b1011e3e780468edf1f3c3ba472d8f9e1cb236dc7d90db51b463ec86d08e831f643b947318e821cc23aec7870ef11be63c3876e8c6f1edc31b46f78f6a18da36fc7b10c6d1b6e3d686368db31ecc31b44878eba121a0acc6f902b11b4637b8158808f1b7c023402b8db600aa366c6d900550076368801c8d971b2c00e46b58d9a0072003c6b5000d1ace3598006920f156c4834a018d4a280249cc54912710ab613a82ac95ab09d456a4ac785ba2b1a4c5c26d1315282e2ab8a0a9207154c48149058aae241259bc6a315e92cd617586dc966709cc56b4b3187fe1612572c2f515c92cbe23084530c59115631384550c5d256e0c6895a965b105c2a985fd0b512cae1ad895e96530b044704a839506191a593c1130a392c962cf85088e2f1f0438b4b23820e0eaa590cb11142d2c7e086831c963b04d418e4b1b88fa218a4ccc671133219ca58cc5c70b92009258bc8b90ce12c560f5831a8da71b4c01546c98f921b242df85c100392c4e19986629623088c11082a2961f154c2c24b0d80c20ccc14346cf803a1df43674b0b88fa1312584c6310ac12c1e2b5863109892c1627784da960704bc1d74b0192ee1daa57fc3a90756082c21e8afd8226009257dc4e70cad2be61df856a8d5f1abc00349c5938a0c6a3a2c7b90e892bde192831a95eb0cfc338476d8f821db42634af3924e28fa4eec9dd0cc12bc62fd869295df06642a8856c95db07c418d4aeb84da0c6a496c27b12592ba6293869295cf04a4083814c95cb163432a4ae3838e0eba570c41507a92b7e23e886495bb0c8c18d810b11892b6e2d985aa8e931f1c3a44ad98bf6219a56bc1ab05652b560d882ba95a7122c28786731426140c108810b11f60092568c7d10f062a943314acf86d219fa566c5190a2e0092565c39f07260aca49cc645127215ba564c295052204540414ac786f2028415a4ac5886e11ba561c58d146d1ebe3d7863691e306544784ac18bf20e143464abf8d161a34297853115712af612d825910592aee24484e309712ae61be8032956f10d43154ab5871614c4347471982f21c644ea4ab3826e1382551c10b0a111b4e3e386d28e331c6414247bf822a26e23cec6370f7e13122f8c5f115451da63e3879c8dd300ac04c86d90f421ba2361c6c30ed12ac612d8284955f1a543454a778a9229dc2b54aa98bf62aa23b1c7c10ec52ab618c863e8f4b183435c87a48f1b1f043c6491382f2244a555c69d0d1d2aa634e868a954f1a9c4cd4a7794ee197a552c1030a811ca63a0872895471a7c3454aa18b4e0c8a54fc05501e52a76248863e953709cc31f4a9985e60e9a496c04f06391e4e49687928b23194c32b82f50b212a5e2da88a8952b27b43e847ab8bd218a23d4c7ab0f512a4e136863e93cf190c4f384a09523122426c47278e4e0a9224dc009001a126a36bc6d7005522a64548642951f10842054a8d8bf61a2a545c93d0cf52a2601586d90f421bd40a24a8786c2098433f8a4f05492a1634c89fe8f0b) (ReplayFast.packedGroup 6 0xbf65bb82cd10ca21b432387bd0f761e2c38a876f127619fc166817915620c9417e86710b6613d4318856294bb29744368883112a2d5c33f89e90ece20f43fd8afb85be2bea5abc47704b62e1a52eca5d16ad2f262eb88b296af215c5ab885c970b137426d83fd07f214e401681b696af096c17d885308ee2d5a3b3c47704b60b2c03286ad0ebe1d9c3a0871d09ea0bf41434b5782f22d5c27387ed16fb0b2c4a14b578cae0af44a1892b05ee2d5a4a1c06512861ab252ec7e10f0a1f6c3b787dd0ec6096c52e886b110211dc5c286de96d711e423d86aa93c7139c4f14a5d94ba0af4165865709ce1fb252ec1790fba1c5c558832514ba18c43ed8b6b10a529763ee878d14ba158a5bbc25b100e202c5bb88110fae11dc5be4b779016201c23b825b17921d7c3a0893b0db613d4279867f0cf6036c06c83c306c6112c5bb4bc99796195c17b8bc89797139c5e4c4a300ca1f925e3c4850d65146628c88b8978b12242728bc3814a136a5e0c4830ee52efe0c9819111592ef609f83ac9777029415a4bb9864e05d41424bb785be20ba467c8cf0f752ed608c851c9767249c33d4bb18fb619ea5d7c45f08012eb63b989ee9757114423740698a660bec5cb806897530d941b186d4974f0b343234ba590fa13125d1c0b70a812e861308b88973f13a41728656973b036c45f4b9b89d2278a5ccc6e30d952c9e09383630cf6113436686f509ea150406b8b26972f211c42f4b2785fa05141658ab090fb0d8c33d844d12420fda423cb950a32145c3aac8b9129619c2034c06906b62c9c3aa88408eff1dbc27a8b9909e51d564238755100e2194431881d10d611f412d82cd0c8e1ef43b9887d0d151d563aa8877101221c440f82cd02f211dc3bf475588ea1d5441388210c861ef43dd893f11a22e5a3aac4750eaa2b664058881139705e4166877f8c8e2dac3de475584b611d43aa881115b21b6c37b877f0f761be43ae85410c8e288426384f50586272a56cc75517361a2a423c84710a521f62a48ad8908f21541ad8475173a202c410888302f2096c557887d0db618dc3af871309420dec1ee8835057e211c0c78729054521f62a485fb10f92e7640d875510092e6e2a485fb10192c9e593884096e7096c3b94b27964e21bc4328863103a19fc23e825b0fba1f6c4e786df0ede15242a5854d09ea13cc06d8b7309892c9e42a885708ea2c9c415867f0fba1f6c3b189cf172f1dbc2508a35098a131c27983df07ba00dc5cb4b27964e19fc3aa8814964f096c23a87dd0fb61d8c4e786df0ede131427984490e9d01a6034868f164e21025ccc4c5098e2e44091877301ba1bc612e86b30de12e0e1728654964f2c9c415881d1042207c23b8b83127e1dbc25084f509e60f7c1ee80d901b62e5c26286f90fc219fc33d83630602112c45587730a9a1aba5cbc44917221dcc13387f2972315242a68b729707207440f84770ed61e043ed84c70a8219fc4f4811f06c62e4440b4b2784b62e0c437886310da219423e8b270ede1dcc2a4854b0a9a13d427980d901b61abc5b984c50df21f8433f867b06c6112c4554b958cde19cc1a9c35311712c9e432847d0ed61f6c26284c713d20fb40438b2710612e4e1b186e89707215c5c1880497232dfc16f80b509d6195a5c7c275036d2e2e4f48b898ee61f6a5c1c75510a92c9e16f82b50c7618f413a8277001e2e0c4a58673164e0eaa5c1c8fb07aa10ec21c866e908f096c144884715611d5623b825b0eaa1dac3c084c5098e14f42a08445023e2e0c15f82cb139613d43bb87630e9e1b7a4e5c11f01ae036c0a289cb01312e0e222817908ee2e0c2a5854d0e9e1d7c3b387410e3a13d42798ab101ae036c20f8b888e9f15342a58549146a017c3a74b8382f211dc12d86df0dee18dc3bb89470e3a13d42798a351562035c20f8065064e2dee0a28b798d6a1bd23aac47704b624fc3b78773094228d427a84f30a92152c2a683df00ce019402f80d916e61314468877f0a7a1504221814508161d5437a4b7388921d3e1fb80070e9d2dae12d893f0e2a1dcc1448ab10a961534423c06700be0c9c35586c70fff0f7c25047f388161acc3a946bf8a921dca034c68f171601a443588111102213444a8877104e11dc12d86bf0fba1f6c3f087630dbe1dbc3c28b8314691afe426825b02f22d3c5bc82bd05ba1fe403286be80d32e2c03488431032211c42284770c86298c3de87bb0f8a24fc3b788d112761e1451a84f509e6131c33f853d00ce017c5b9406997162dac3ff82bd05ba191c3de87bb0f8a24fc3b788d112761e1433f867b06ca0d8c034825b0fe6201c404880b08fa2dea3f9c67b0e2a1fcc43288630fde05e423e84c505121dcc226805b171b152c5bb47f38fe601940bc82888fe72dfc3f94b8b912e2054428887b10de2214415817908fa190c166825b0f7a279c49f87150ede1dcc1ef83dd09460a1427a854d007203f45c4c327117d1ffe3ff886b10222204426889510ee209c23b825b16f22e1e3ee87db0fc21d8c36f876f0f0a2e162518b838a96153427a8541007203f403286ab01b22e06379814496f3096c23b81790cfe19ec1b2836316f20b2c5bf87830f021d8c4e786df0ede128c262854b0a9a13d401c844d11592dfe23b853d0a82267436686f5028a03ec08084f509461d8c3bb4b798cfe2de43c187810e2e))) (q (ReplayFast.packedGroup 6 0x1e1456c867f06c60d9433d85dd0d9a1bd412d887d16ff2e04194828696fb19fc1b183650cf6096c606889511021a9444785dd17ba1d44547c47716fe1e0c3c087630dbe1dbc25084f307762a3a551c67b0bae19fc1b287bd0f761dcc468872e90fb05145ae85448e2719ec2eb867f06ca1c4c46886db0e5f21f4262447b89e201a417d872f13d22d3c400883108f63032397c4f104b601a4397867f06ca0d8c23d88131022201c1678a2100ca1a943de87c5101e1c543c28aa3050e14f41938b5c88f719fc1b183650596018c0efc86d10d628845f586a50f7a1f1443487150f0a28945254063859619fc1b183650cf6096c03188950d4a223c2ee8bdd0dde2e5c193817510ca2df4389847b17be1cac0ef8307002e037a5cbc2cb00ca02d45af8b970f05018e51080630f8a1e144ce4a2584b60ca45124b978ec61c5c3568be30511018e03282cb04b628845f587bd127e1c54144816f00c51cbe14d8069172e204c40387e50cfe19ec1ad836506c6175416e86a5101e17742eb86d3101a1bcc2a989630e5e20243b189cf08ea234c5f44b9780d219fc33d836506c617545cb886d10d60b3435288690bba175c32286d310ce265c37985530e5d2e5e33d85d50cfe0d8c1b2835b0536303444a87f905ba1a9444785dd0bae1b4c44486f30aa61cbc3b189cf11a62e4c4b18ad310ed258e24880a5056a0ae456a82770366003c5e983fd12c51cbe12d872f0f0615040a280f9065203ec45c8b97060d303633f836306ca30345d387c50f0a2d5a606c2cd0c8e23d45514beb859a2faa5fcc7fb0d4a1fda5eec36506c622aa034c06910352e362e08774888f19fc1b183650cc6197c29e899d065a109c36a41538fa21f2c3a084f509e6036c180844b171a1b7a091c7bd0f761f144bb893b0f0a198c32f899d065a0cbc33f836506c622ac35880bb884e14f2034c86102460bec034865d02a60af45ee880b12ba1f341ad836506c20d8c3e887cb0faa20043b189cf12761e145fc8807088e20445cf87e50cae138c2a0880901762dc2223c2bd059e111a5fcc2bd08ee1ab42234bdd80d225740a982bd05962fe40344b858912029415c82b504ea09dc5c2800e82a7048c12d806906563034405895d0f9a0d941b083630fa21f2c3ea88010e2e273c4cb874112761e1455882870cf6191c40882df02a6201c5cf86570fca138c2a08809016e2dc20a9c47700be1b7c279815317b92e064ce85410da604045c04c0f961a016c20f4bfb891212ea20fc99d0a7a22ac35886af083e120c2794bdd88960f0c456412397ba2fec40a886f181e0afc16682cb107e225c5cf87fc807b048c01e80de981f2fec40a8c0d80d21eb63e687d10e2e1eb210ec21d03c1246e48d828697f701a45fd895c981713a432b4c09980a1f6a5cccb9900d52fee5fd8804961b2c3438b8ad092d713944b54c07899613140208098980b25dc3e64bf986c60d941ad865d05f62fe2601c0370902131a600c6b117ff26744554bfd814a0ad431d87a097f701a417d8a4505960af41b1836506b619745fcc7cd0f961f5449d8785088d25ae05282b512d609d413b84b7078a003a5fbc16f03c12fd6215846e97e71f443e64a458f9a1f4438b87d50f0a1f2c49d872b0656096c1438a4506562ac40b7825b050e2194278836306ca096c195899d14ba22aa5f8cab110ca05bc45f4bef890200f42634bed800200142434beb92362b625eec86100d22f744aec7cd12ba1f2a5f1c16f17bd234e23d88d297bb01a45ee8be297cf113426249d193a226f25eec80517ba0b2c3e6832b0fda1f2c49d87d50f0a26743e889cf0e2e0d8412d81790516017c5f3847517d32e4c2634be793c621525f1cbe310222a5654a87cc97cb07841834be386c60d941ad865d05f61f343e587d512761e145ee82bd0596111e2a0867b0a7a04fc22383ab075e1b4c10486f306b203e40a24bdd8f9a1f543c287cb12761f4438b876306c60d9412d832b15622a8c432828702de017c4ce8bdc94972d7429e43d9904a175c41140638da622ac0318bdf1495018e031805d0d8e0f643574be18a9a152c3574bdf88f211ec3574bdd8da61b5c35983d90d8d2f6e0b081f297270d945c94bd98fb619fa5ebc47510f52f5636d87890ac52f4e2488bcf09c22f462928032979f0ffc0194bcd86ca0d8c5abcb5717712f2e500888e977305142a04b9783ba16aa10dc21b044206f25bbc6470f7a24fc5bb4b8787761dca5bbc6d30dae1b1c1ec86b308f6017c52543d988f20f642504b578de61b4c4cec99d0a7921f61e0887c8c1b0bdc16f87e8847b183c306823d16b92b4e23a84c69547096c1948067050d2976377870703c20c1c01c80de939716dc234860c9287246c558456782f2159a034c06910be1d565ca85130a2a1d523f1c50f0ce619bc108848b15a61f8c08a802511f614240258b408fc70844245850f097a10ec1f28025078e2a8a034c06910350bf639887e280d32e5c03482fd102a21bc44284771286272c44b494390de20544f187fd059611dc12d89430d5a05bc0ba875f127e1d0436d878109ea13cc29e80d701b60f0c20f88be85fb2e5c0348b7705fa297256cc2cd10cb096c5dc42fd96ee0b3417e86470f761f1449d878510ca0b3432387bd0e2a1e2c320825b02f22b6424fc2890c62127c2b248658cfe0d8c1b2876716fd) (q (ReplayFast.packedGroup 6 0x2fa6301868c97cb0bc45e6c07d05252f161f883f311592ee61aa835700492e9623b86ac974703a42844b97863a080c1914b9387060c6a43fc87f0ac122f60b988bc93f7154c4fd4b85866217043304b818a9a09743b94b7f85b20aca387c5d70e1e19ea5bec56116f3238c3e9865e8e1f16d44ef42418e1e09024a0c2871282128a5afc2e90db92d3e34e89e2968f04c40554b0d83560b8c0eb4aa380b6097c1434a8f8c762d1a52fc4dd08ba270a510c47709e923d60328a2111ea0a1a4d0c475134129763e5874109e5233e3228475119d291649e89e892d7251c37b4963878a0f92453c3cb08ae100243fc8e30db10d8e1b1887d8bbe19f2432cbe10ee5202e00e875a8faf1cbc3d686c70f6316ec32f47ad865e198a3bdc27518251cbe196872b8b7a198238bc9cf0ec62b4c05b8a348e0f1d8c4e78785146a2e8c56946f38a7a297c32f447b865a1982091c1230c85005e00b881a851715440c8856c80d3304425b401790c2000e40286f3000601a400b895d0d4e0a2a20fc8a7050d0a2e20f87cd0faa1e143e5893b04b60cac3e8871710a62f3403381790515107e1b183650656096c1658b0d0f9a1f443e587d50e2e1cac3a0893b0f0a245414388650cf605bc032805b10d217745ee841f14b9054e23f84c481f708fc2de860e802f1bcc60481530cf6177433f836306ca000c37980fb00d211ec19587cd0fa21f2c3ea87170e561e1400b415380d2000c37980fb08f61a9c3fb887f09d20bdc4ae87cd06b60d941b083630f9620e449d8b850cf621d423e815288f71a9c23d8c090cfe0d8c1b2825b05962c345f9871710ca2d74306c7cd14be14f223dc25b05962c34195887f12ba1f341b283630fa21f2c3ea87170e8224ec3c28287122a219402d816f083d03ee00180690de61cbc60489e90c1a19fc33d86a70ef617743e687d10f961f5438b872b0f0a0d8c1b2832b002f2f743838bb90a82005c12d810101f611ec145477b8cf6175433f835b13d2122c41c87f70ef621d45e28bfd12d51dee3fb84e909160cac12d801517e61e3438b89cf02f20a2c02c80cf0976021c1eb84c70e6318c42b2472f8de60b2c3d6471388ea13121e0c3c107ed1bce03480030d46217a0a2cb970a05000e0018c090e5e2044001871305960cac3e687d10f961f5438b872b0f0a19fc1b1836504b62e044ce854105162f74369816f02ea1c1c379814501f62f92389c8110656096c389888112ba1f341b283630fa21f2c3ea87170e8224ec3c28915050e21940b78c0f17011cbe54a80028e2729144ae46f588ce102a370c06714690abe24c82770c7d077e2a0853d023e05142348b788007000c3eb885c80c7035c27a400380c6127403482fb0cfe19ec1ad85d503be204444a8b4f0d4a223c2eb88890aa60abc3fc82dd0e5e22045be887708fa1cc433f867b0bba11f45ee87510dc227a412d86f50e26006c1938175051601ac00180db1806102c3b5876f09f11cc612d80f90652035c45c84f50b561dec0ee8731060d1bd623e836506c61b3437a887d0f061e044e7876f09ea131c06d8b928e5f154c245850f12c62e9440542af85f62d3c33d80690d4a223c2eb88890aa620442ea87b11016220439784890c7e09dc13a82af001d1cbe165888f04b621dc23e872f0e262192397c87708fa02d433f867b111e175c1b1836516be1e0c4e7872f0dbd202e2a98b7e8fcb106400741df90be19ec2ea867f06b627a4031825b00d20bec0ef88010d4a203c2eb880d0aa62a3c3f282dd17d22f145bf88091016190c23e8aa297d32fa45be853297d3154c245850f12c62e9631f827704ea003c5a484190a762e5e09a8508951f01a4352880f0cf6175c406855313d220042ea825b05f628843de87bb11a21ec45bf880b174a11cc244877310122a3c5cb4ba58cf6175c406855313d220042ea863f04ee09d400783b3172e2024157c3fd09c20abc2c24b978f76234433f867b0bae0d9423e8ba496ff122c2878503142618fc20c8055149709d400747b18aa61a943d88533091218fc13b8275001e0ff42ca857c8f63154c245863f04ee09d400784190b621de40f981b30f61077e03482cd14962e5c0ef4b7d89ca2e120efc06900c6077c525867f06b627a45fc8b7d16fe14cc27282dd17092dfe2458b7e97c709d45d3c55b0c7d2dfe33f82cd06c60d944f48ba70f7a1eec3e2871511a21e145bf8be317731b3437a8bb897c72df433d8441089a267c0a286f30dca301c5f485290baa26f435288870aa618fc13b8275001e0ff40198b2783661612547c3c10989077e166867f00c601a45f18a8f182a077c5f5864708fa1ef43dd87c50e2a1dbc4688785098a131c0bc8b26982b0b345cb4a8f80d2292e5258a8e982706b41594beb8d4a21fa525c2cd14421ef438a8a250f8a1e145f5867f06c60d945254be38916143c2818a1317c602d45fb84bd18230f1c606c42d07c92fde084804b01012fa6352887497c70b345cb8a8e96ff19fc1b1836504b62dfa5e9c10909792df63528838951f1a9442d4767917219d20efc3610d4a077a23dcbf7060d077e5fc8839178a21d2031c25b00d211ec33f867b06ca0d8c03188131016204440384770d4a203c2ee8bdd0ea2287454740638cfe0d8c1b28b7d0596077c33f876700c52df65be886d10d60b343528869172f19143de87c50e2a) (ReplayFast.packedGroup 6 0x6d2340c6811aff29346784d7d8a1a14226bdc2e7030d35e63018c069aef16bc2d4823103e535d62d48d750b592d2e2f58b4b0b5a1a346bac55b1ae708bc0f94d7197722c5a6b7c6a30ea930be3ee87830cf62b3c4de85e30a7a2b44331865f115630bc0fe86b09adb115c1e5841a9ad7162c2bf4d69814e0aea6b3c279001d359601680310802358e00580ac9ac3181c3494d37826234da6afc3170b5d357611b822f0b55356e07483209ab30b2440b4d578bee1a2a6aac4590b51354e1bf8ab8901711d43ee87db0fc21d8c4e789770f0a28ec51a84c50cbe198c29e83df020a0fcc2e0880a8de718b431384650b661bca227c44f17e91c9e1b082610e4d35461b082610555353e00b88189a9b1c3c4124d4b834e282238bc7170a81352649d87410cfe19ec27982230896285a6a3c4190801351640c8261102d350e2a48d418b6a34fe23a8d3d97f2197a69dc179100534e600f85229a6f013c0794d35908601943f54d338a921582698ca150a16140c08684390a4534be0d382b29a5b04e46934be987122fa2695c52f130d34a609b89089a4f08d40194b918b6a17ac43a47b784fe2e42001c27f00051dfe13b87b68a3f0424012451b8a36008428f433388fa1dfa198c33306612e460dd8016800719e40014a33859a28ca3dac3c90f690f0e1e18b90969311845a44b518aae2d42658c55b19612c3e2fd8b0e984f0b6c6134b9384e62e4a5edc22d17b533a622b8ce89857059c6154c8b82ba322a5a3c04f168d34961bd86991481348e4368ad310f1348619f86729a3f0d845b3405b80b60a2268ec27307060aca493c4cb124e19fa66cc26b159233640048c628e0f1f4438387d49a3701f417682949a3301f42764d178656198268ac27b0c7d344e0fd81f70379344634e8b9a9a1f0f2c5474d0d82ba061a685c1f10b5524de2488936961324fc3c58b089a13068c1594d078bd61a7c682c3750d19340e0048d0291b30d3c46c41638012058c681c15b1591340612c82a699ff1a745204cfd86f629020a8c54d02a2158a67dc059064a0a4a25fc4bd097e12242764cf9867e19d267bc5e30cfa087c6784adb95b6197a594c259165133d6005808096132c242504cf394da19f2580cb010cbd33c62a4856c99df09ac5bf4ced84e62a72675c5b90d8d33a61e5840299cf19fc09384c6971f0ad45c782b899cb13cc32f840919c716cc2d44ce1810e261266fc4970c7d337616d8ad6931f234449d898e91cf12644734cdb8832140a66cc29500922b220a0c1410a81335e32188f70ac93356078832099a725dc5894cd18c760b6c15a480b901611aa5bec5b516f9333e351866e999b0f241f44ccb81e21422664c3c907c9331e15f8718998b0f246464cc38ee61c844704cc188fa2e2433f48ed80a623b243ec36710f932fe4688ad2997b11ac2a24cbb80fa12e265cc5650c660a2265bc2d3052532d6129862699671634171865495d70d1457544c38c6a130a606c8a31819318e15b8c63056932c60f885ae99570a541488115195532be1368291195b0d041a18024995708440124ca98cf6131422683f6981324444688b07098a132c2f0863108fe12046044b07922223445834ca78eba1f82652c48909c612da651c43d023200925e3c483178d32861368bcc993f0d1c3384c9d8ce619bc1a489b88e7322e41ab867286d706a42bf433186560cc41b587390d8d326e2988c9986fe1a3a64bc699192b181c6034c9384e2154c137800f04d609b45478431079615f42c281b5192316242e94beb89162fac509499380a6264a621c259188531de234853c876b18f463b4153876a054a647c119021a0c7a646c43b07c930ae1018c2a991708040f94c89869e044c3394c87821e0eb2640c11302992efe08680f4917b0b0c12c895485df0a4c14b82ef030d1dd61ef83dd117907e62a481770eea32140fc4775921e1dd464041f9977e22ac0de81f90d6132160c9821b0ad9320e04784c682ef05dc640c171117d2cce16d836f166531fe0b9825d051131f616d82b898f7154c2ff8c22851b02a415d4061866601841464c798cf2005a63bc2b3056e31d61bc80ac98e719c434c801698e31a5c3474b0d8b162c32637c475099131b62818c6b88c216a2634c6010a561a4a633c1210cfd319616e80a51311318e11981b698c3063415d4c5f8d3e0dec3464c5d868a0a5a62dc477094516062a9858097f713945fd4c5983de16c262bc1ef070a0c8a62ac58b0cb1314e1ee86b298a307bc1914c4f836a15fa626c1b50b09312e2df865e8e570cc4395408d86d202341524a478d4a291a624c50f188f122c25e4c458cfe13d41ad80d506391cd619b86b50e6927de35289f6988715243ce4c41819e05240594c3f852a0e3c14b4c3d812e131a61dc6b50e6a0cd261cc52d0d1d30de1ba8c35867e0c6a619c339063530c6115825486cb0d9433f48f5859e23d2617c425147530b60828a3498570c3c0f94c298352091c11c4a8386562a0a613c1a706ee0ae2612c367162219f2611c1ef0b5530864bb865f183f24fc3b9855d094128ce0bc8a330c89307609d8135063d306e09b80ca983329b44f44c178a9615343554c1585ee1962609c57d0b0617fc0da4c0f8b8a16a2604c56f011e2efa603c37d0d192ff61ef83dd117d2fe636d87ca91bb11d446e4bf38bfa2a3a5f5c4590a11)))) (q (q (ReplayFast.packedGroup 6 0x33e12d89c6810b033c068810f0109378e434847510e937864a586749bbf0d2c6eec2d30521376e42284751085372e6e5802f142a002400683e9004203cc011850708c235d26eac2e91799279e44b89e710dd373666b88969b97105c6584dc98aae18fa6dec26d0b56171c58c8d5b995a356a6d9c02100460d623c9c79319e1336e24b8cda86bb0d741af88aa9aff16d44fa4d6986ee0eba62ec26d18b92c56012834b162909a613486da99cb18ec14a4b9d830a0a625b0c9770ede3392525c07d17f5035e06b8b9c8a5f09dc52542b1856214bc67e86890d0a2d84298852f1ad206cc6bf863b04ea37226bfc1b30576372c26b8b509ad309dc01981b31ad10ac66bf82b113fd35fe6de8d7f07120e2c5e74d7f9b7a09dc349857b1ad10ac615886931ac2373456a8dcf1afe003a158c38907161a1c6d98bcf001e15546ea82b10b09376637680dc810312ec3e08080818712f406184b69baf0b846e94dd580660fe46bf4dd38716374605082b89b9f0ff40074dcd815236926e5c28d1ad236946d48dc99b8a003a146c38b0519371e1bc8377179d37161fe85849b870dbc18e4dc1814e36a26dfcd2919b92406230813b120136f6053849509c136ee1bc8377006536e62ff85fd006517d62f985f500651bee37d86ca9b6f10646bb4db584d60b5456b4db38362155c0198605166136c613582d5159536be08b80829b5b18043494dab84d60b546974da98aae15540074ac99592020c00f81869b4f081c12a445188a210026d2c6050c0e00ca6bfcb63092613826aac3830d2532ae421883110ce2ccc4034c7384e209bc0074baf887a1a8c5d783ad0752044c17b8025040a2b9c18f4baf887a082c0128c8f044a171412a4afd85ea0ea41d5824d15f905a62d685a902d207ca5c8c2dd13112da61bf868c962b01e41494acb83560ada1a5c34d06960092558cabb194a045421d80249287122c509850301d2104401247c98ef22f6a36ec4e3152119961a38b14876b0ed40d1800e895719c4337851717710ab624482ad10ee123c246800f0c7a18e4255835b06c220cc16f82b3031a05840d888730cca16ac2ea8d7f0cf51996244848f091a003c255836110660d6c31e82ad10ee0b7c15981a302b60584245887108e618e436e85b306c220cc3e4867b0fb625dc3b78b690cc91f2616f86790baa16c42188cab002d12ae24482ad10ee18f433f87db12ee1f2443c895d103e0bac38d82930956195c353889d8f6621d23e4c489055a12b443b47b78afe2ebc2c146dd90f212b63518846855b190c3de897709120ab443d84ad10f21b74422848f091a003c31e87c902b622741b08833034620243db881f05a61c6c148489d89120ab44af887a8f93190c3dd893b09120ab443d86dd108a1f244f488328f93190c3dd893b09120ab443d86dd108a18f44e482b314120b4c40487b7103d0ab6244848f091a003c31e87c90fa2265c32282bd113a20cc1bd82b3056a068c40482cd05a2207c3f8807d05591f2624489430f9221d244ec2bd0912123c246800f0c7a0b0c16482c7103e1fc4404807d1139250e4a182bd091212b443c86dd108a123c246800f0c7a198c32f87cd064a207c5588bcd05220dec0c08b549287122425688790c72250c43a869f0cbe16cc558837d06fe00cc2fb8d550d152ac634f8b910d19250e24484ad14f621e23e4c489095a1ecc43c41ed83da00ca256c63d12861f241a784ac8f9312244a1848b0dba123c246800f0c7a18e440f8ab1057a0b3c16682c30fe220244198ac70346282415b816b108e07a4565839707322b340e88675018e1f2445c4ab189121b74422848f091a003c31e8473156221ec57bc699108d2ac640f825b0c8a000c3de87bb0ee624ec2a489e910e620cc0d289c9141112b657b8297095a1d9a4a1cda509121b74422848f091a003c4a18acd06a2083c0bf8c72928712246d2881f02da122c43886dd108a11cc6d389430ce61a6443d86450f7a1eec38a876f12762ac45b4867e9287207c0b689429b4f12246d2881f091e1234007815b0c7a0b341618809106628241bd8b2b10f53696244848f091a003c31e818303022b3440488d9069e21ec33a8da5057a0b445e687f09b4b122436e88450c7a19143dd893b13d222e441982d316b5250e19289429b4710042c24da1864204cc07a4c3786e200ca57bc63d00fe0a5a56dc33d067600921a4c34911870d1c01246dd91861b743dd893b091221ec247848d001e18f431c867f0cf60d6c2ea8adc918712246d0863d118630dc43c48c39b421b743de8977091218f456d88750b6a198419288c295b718f456d85f70bf22e440198661070e2bda56dc63915b53686247848d194307c400746dd8c8a122436e88330586328440f46dd857a1224247848d001e18f436e881f059a20240d18d9e8dbb0af4247848d001e18f436e8d9f86de0aca36ec2bd02b61b72650c2bd05921fc419c8ca09b3b0c5c6b94d9b8bda17bc0194c3b83fa30ea5dfc321063604cc5df4d9988ea22926cbc17b121e07f41424d958b8a16b26c9c5110a1a00926c8c07d0222044c5e6863d0971363e295852d0065363621d843d0979362e108820f0531362603c82e90f9d361e45c85aa9a530adc2c18d290afd361622d84910a1624dc2818d37821a34da6c1c04901552c7609d8b1c9b0318ec2c187d9046a) (q (ReplayFast.packedGroup 6 0x279e21c83ea918f19444f388c709f610e44b18cc91c962f424e3cadb063d231e463852d0a56194427d8439138e333473349c7918e19446c9852d0a5613ec5b28032918f194421c83eb0ca2364c46389e70792303446089c7040607fc29d812f0c9b0eb432683a6918f194427e8c0d03ba079e0f388c7172d279e50383c90ca213ec1eb88a3138e392c2ea8e77006639e429689e70cf61f743b189971c0539e6503865109f60f2472589c7006614b409788c1181a364c287820303fe39e473dc6a9075939e6503865109f60f2472589c7006623046c981ff040604bc6068b3b0759079e13c81e70645281e3288c0d03ba232427e832303d6364c5034e778a4a14a40194bd18a522f4273ac26d06720bac739c31b044a0ea2738c25305b60e9a328c65107920f1c6364a29906228a43f74e6f903a05e440348c38cea0f8c4614e6d9a8a1652735c0911a01069e0d382389cd3114c230862a98db125c0a28c6d1ccf392c0194e65904a21d4434883911ba1fda560c69b1581397e18c85ae955b2ab42d74aa18c7614045504aed84f22bb2540c279150138c601980ef064538961a386749c27332c007497d8baa25f26d9c45d08c21612667ce25102519460ee8c111996194259fc5891c611946658800e8c9733dc36a43e78b52392c30441dd83ba0f9c7098cce87cf077460683e7167e161c2c58c1107ca008401184391cbe36cc731864b09d219441d483ab04aa00b40a64e5f98220f9401084391cb6162c2458e63096619446e4820c967f07741f3848b1cbe2cfc1f28c110042008c21c8e6309c6140c2848145168214ec00480310bda399259ec03116792cfe0ee83e71cbe30441f28021004610e459f4e43817e0e9a59fc48b1cc6138c2818509028a2cfc5a0853b0012390a732c1f30b59398e2458e33097139860d982b281a30bdc0684a759c9631b453a4e5f981a07741f3848b18220f9471384390a5a14ac71980330972180c325868c82bf09ac16c8dfd0c7e057c1064e5d852e0a4417880829cb718f42848145153d396642287cd103d395e05080329cab1174201404f809e003a4f3c9e717af2f5c4374e499c9219ea729c07b097131b620b8c6c860f09ac16a8290860b27a441c421d860e08741824e518f9a2112591c10b1645071e0e383a6990f045464346fb87520eb41798ae682fb1bec0be4e4f84c220ea6edc03316a2003a17ecddb1059077617e81dc9c9b0b9c14a4e4b8b5208c42d74a1585860b3c3f441dd83ba28542c7416782ce18fa724ce450bae391e41c89e91095391642489e9106d390e2d6803103e52d963018b649c8300b43044e3f90961f344124e3d8c0607942d54dcd81da003a50acb2d0aa6285460883e51c4e16a46be85ff026a00ca50ac553165a281c1f48a15004616bc0a281ed1aed351630381a90b0926ee0c2829086071c3c41c41dd83ba25ec1f341dd83ba0bf624583e683bb38440ee8c11028907766a28c0d07ae38c41f282530042008c21683e71c4e142471980d51682013c25c80091b3635dc2d6854719a207745ed81f3006214ec2728013137605b40e882e7157a373442688951076225c413836113d20cac17e83029b9b2af432187bd0f761cb449d8dcd0cfe38a442089e9060e0cac40b4dcd90a22264415832b060d26ee6e68cd7109a20ec2b289bb13d138ee26e8e398092003a71bc55b03da16aa71ac27100ad38ce2818e2d0a1138c660885930bd229226a2cc1107ca0084011869f16952af655e8d44932718f415d82b305ae264a0d6c2b3001e06b40194e2f86c220c2716c13518d538ae0d982ba9c53213c1b0883c9883034c3c38c409c4f30441f284390a0538960bc88289c27143c5034e0785d60a4a5e8cbd10db930366068e1307920f1c24b85af1aba228c18b850b0276381a711c1eb0b5d3886464863e9c3f005c4204e1d89f616a423086089c371a744cd4e19909a1f344134e1785220a6413880829c2b26040194dcb892e372a700c63f0a6e38026e5c00b0832372a700c271001d377e08b8119052d357e1358dde929f253c51d4c0d981a357c09d84fb1c02384c70388a29c273034708c43907c9357e606843907d630441f2848b0a22142c0058d5e9c1f0d2c1494e0d835616126e5cdcb0a1538161288df09c07190c4358a3b10ed372e0868d5f826603ca606cc0d1abe30444808e049abf382c6068dcb142a37ac6658d5f1c063814703c461006538162d485ad0c720c5c2844e03846e228c0074d5f8a06141c31c8d5e9be704cc00784990a0930367038dcb1c0a37cc7058e03001600cc2308c0c9c07372c7028df30916304428480f30042007c6648d76981b303470183e49c17122c704cc110a05381e11b8c0d1c01381650a8deb1c0200cc6f68503169211846668e03804635d2700c23716ca35d2665c499199537ee44b8dfb0c892d1e27084d909ce2d1a6edcddb108a28fc3f54dff9b9e13726fec26b052937ee41f82c3105506260c48212989b162c6264df984d627f26fbc52b1bda140a6f8c6a50c5531ae0258c6a9bdb125c24c800e9b97372c6f68df31be200ca6fac4d1080137ce09d8133142537c62ad8d5c9bdf0e141c380329bdb00341f34deb827604cc2834dcb9b96122c2ad84170b5224042814de79bce37a600b884e9bcf005c42888491bcb1c3c4254c6b821203ca4e3c45918d5) (ReplayFast.packedGroup 6 0x1634402884110aa005c69b8b9b105e1fb41b0819501220b144f48a4f055133962718ece8df31be437b41ad8b1e1a9c2c789d90b1a210400b858f19ca21040d68ed38c16214c42a882f0e1b202c4f441ad85d61634495826b1a6e13ac31c8499092e2b1c20281ad082e17b4386861f08c506b61358dbb03593b3e2488ecf09b534de16c8ed299cb163c4ec858d1c3e124417585371da634dc674850b0a0604341e48b19030e084c6bb800f0096339269bc4910a6e34c42708b470efa34dc2828e3908220f2429181190f9d3b4e29b826b02be18fc63185591c713b4600580aa9c5f38bc4214ecf89b233a469b4ecd857e209a69bc5031a6e142a6e6c37d0d25254e66d8dcd0a091dd603387748827143c4a940f3805e002c20980f30a151d5634c87549d9715244114d8588be3612764c20111813b1e20b87789d8b0dec349458f8246163a761c4170f5d3b0617381810531383e1738e0e9d7f1ecc44348c79bc6231c41c4ebd86fe00ca745c24d074d141e010843d0a0d31ae1c3800f188f12647454a139426311c0998c6a993f23342e88c9e9d47105c7514ebb8bf21a32663c2610656331a75ac69f19a9301e58c870c918f09843b946d589fa1b52150c56f05421b6a30ec3890d19164e09b8133118e142a091c1230bd6164c30e81231d6a1a2c2958c0700653ae61c28e0b95ba003a5a5ce0b12a7122c2828c6b0979164e09185eb0b263ae434f82530c562d2c4a9852b08dd2d2e0108023169531b62ac841918d93ae66838122957317ac75a868d19aa2ae275bc5270d152d2e5a580249d6b0dfc29686908efb125c3be4eb380de003a758c09f001d2d2e2088b4a842f1e643d485db19e2085c3074eaf83be2b4a753c1eb1d4e2304007477580be1dd2755c5491d553ab645c8515119619ca755c90f0eea1582754c47517613a9e0f58c229d4b144c1a4867097632dcc5d849f58a9227d26adc2910c7a2c961a78291053209bc1a786750b9622e42e68b2500e61f947194b2581d22c946ad4e1785ce0d3c28788cd0a2a061470b41238246163a751c77912853a866c58d929d3f28fc41f428385061592513c2c3144d3a76087811105253a6e434870f10d93a6643a870f10f101ae01d806a97eb18ac5fa85ac84d32dac13486aa9d2f171c748412382462182749c27906413a3e117831c9473096c36d45078a0628e42834e818a1e2732684c475106119de2e883510ced127e3c58715093e1dca665c2e7030a0742650c2830ec1048e5008122967f0b6c3adc1e70efe003a35dc5650852170a091c12310b9079e13a8d088247217c0f381231081079e2c9885f10b23a0430581e71036190c3de87bb12ee39fc49d8b85162626f433d85e30c861aec3ad4a9d84e60dbc10fcadb0435079e245826d1d1e364c0f385c7082207746588ccb0df6003c2ac8a9c83cf364c10f8d5b004a0c5c59f8ca103cd3a06749885c88f711ec7404e9598ce1502749c8590c86214c2a4860b0f7a1f0c3dd87c50f161e6449d878519ee26f47414e8f8b923a3a6dbc48b096d11ee2e0847a842700342ac8db682ff05fc0f482129d2310446584aab8ab210643868aab07d1356e1368d5b00493a3e1a0824f03d606141094ca184da32b46504b15892203c413d8b1513060c8c2948e8d83de00ca56ec55b04f22b72745c27b16293a262f083f30ad52e3613582d305652de65c685c116f13a1e2df8b791cf9250e6c989429d0b319440c4e838a8214f463386d30eae11ac1ef84270ac13a063d68ba8843f32b4136821b863a0c6c0748e808433086c33e8219043e06f23bec5590ef9064e0c985e319e13a060f580249cff25dc625475b803a1ac43ad88ab08d6319c2a24d0d8402343273ec3df0b7e158273dc74707c139e66dd82b49bc310446f048b3909622cc41c4e67813a003a708c54f0ad5226e245889a9c07206c161882e967f122c03f8b3e81cf039c28242d1859a0b443f34dc390060b1c4164d5795b634e2650c3210b3e332c284863d092e32841904d3984e6370a68ccd93142533562958d56999b0c54209850a984709ec66a4c0d892e2f4620c83d50b52117c1f349df93be19f259fcd9309792c5607888e7172e0c742858d93023210bc2914aad85d22c52555c5ef1845231e67484e08e1b105c2f685a88df712dc68c84bc8dab2e5c6c946d18da61c34121465182de09740c886d08793008c69c4203931e1b520eec1dd0ca210e41f5851109163044463850b07920f9400580f30252364c60688c1040607fc32643c98ca210e41f5848b1992304446383c883bb079c4638c0d15e207721f4c497006603bc28541dd8ca2077428789e683bb079c4638651087230341f481dd0016125c1e3850b021a03cc012812911822cfc10181ff1cf50fa660883e903ce19446c985531c450fa6328843907d1079e328843903ce0faa1f4c3e9092e231c69841e7918e303437d8aab03cd0f26556850a83cf231c3288bd10a22122c0f381dd00160f1c1e4850b01e600bc1f341e78ca230346c981e703d623025e8c6fb1822122c463850b0ca210e466483e51b26303445188c11c9617b430d8203006604a432646fb8df6163a0f3cd9303ce18ec2ad8b97140f03c400741e79c4613fc0f346fb8ca2364c24588c7181a281c1e383c90a16164c12888c11676080c37d4a079c221942463c8c70ca2))) (q (q (ReplayFast.packedGroup 6 0x1f74568865f0cc6150433d867f1876319c111833084cb105c6f6850884c71d8c36f84a104ca098c6294ac38d362b0a581c26d0ab607c45818dbd0bda00cc07783211d2e32b2581c5ef03de36f23c6c78d10cd23f62e98edf11f929d624b841914ea2f447258e1d1a612b162968c6a944713fc18f46c593a231a45118032838309cc159417587e23842008c6c50d8e00440ba81c095832b0434d8cd51bde30e401941438286150255cc6951d5a3a943374a4f870e288a4e8c9d104f603c462b4a2381de2a044fcc02d0a5a31ac1f4c41907d1274630181ef1d7215644a3c4190b61248e2958c69082e18044838ded1bee142c1e48edf062e16b23c7c25917f11dd61e48ede8eaf1a8464f8c9c8e2f19fc33d835b0baa2b72386c67f08ea27442a482590dbe1b6c1b387830f123a0a2f1c55919bd15b63ba828488f70c0c41e446b8e1a22242a4870d0e2e225c426856d104e21dc43584751112286c41d846b112a28046fc888f00b2175c3c7446b90ee11d44e8870f101619ec1b2867f0bc61b4c3ab847b0f0214f4743846a88f724fc4bb87ff08f51c5e386856d104e21dc426886b0e2e20ec13589b705a6248c04389470d3223641a78ee90521251e4478475112a16d432f876d0fa11c5e444875504c21524435871712471a7c55c4717912a3504447470d8ada06b438686310c6635bc40d871710ce21cc44589f9111a30843b587db15a63914670867e8e2f15b42a4870d835a1c344338873104611d46b789f9111a1c5c772826b0d4e32cc49584eb15622b1c527853a8e2f212441b8ba11c891c3638b88411ade2b144a3870d1246226476e867b0fba273c3cb8d23010e288c48c478d9d3621ba386cd6f10be2b144a38d6f0e1a1e3250dc2611715251e42086a7158a06b450d853b16062b146b7894710f63b4c43c49479ade217c4298475158a20bc13086f70db61b7c4a387cb185e218250dc8530d4e2b146b782eb035a04ec09c812f130a0eac1d78325143621ec43c8c191065286e42f825308ea2ca400a80cb0cc6016450d4b2f8ec6128a594c4750cc61f443e587d50ec6273c49d8785146a2b4c74f8541016e2d0a581c92b196613ac5588a4f9a6e18e46034717835a206440f8a4f104a2b1441585d70cf61f743ed87e112ee1e146b789cf103a20a438b8b28958b27e40d64a4f9dae005c2c68a388e3724fc4bb871b0ee515b62b688890a9215b4426886b10ee11d44448ac5149e280475b888e958b1d5443b8475149f18bc44a456d8ada152442c4a398d4e0bd41298b2f0a7604ec581460d8c5a2b14313456d8ada18344338873109211d412d89f9111a2dcc36f86f70f021f6c3e889471ce635bc223888a8c1b15b413f860d13f228e443d88750bae19ec3ed89771cb235bc43c4a399082214c4fc860d1ade2f2c76e8c4093f314ac296869d1af200ca306c84104fe183417b86a71dae005c129858d165e14ec09d8a388c1b09fc50086a71dae293c775887b10f2394430680170f961194129858d127627e43164eeb9796217a74fce9f0ff9293e3538863149e32cc00b4ed78a5614b40198ebb86fa1a6c75d4eab91a63aaa754c00b001a09f25e5c4750c5d1e7623f83f10f3915b60d688890a9206b4435856d109928e60a483ae8adb21dc23a88890c5e225451c87890ebe2f2c5b987951d5215b275bc8970bae2ec2754c7ff1b121ac4739c067094515b623a876b0fb63aa448e856d115536262dc817b121d15b61b185db112e15b4542819b10752f2e43b84750c5e2f2c44a466d8cda2cda558c34d1b11269e6518ab08a6317ec75b85531482269c345853113461614019822f0b6235742188d6c93a30fcc4e84baf86e239ca336c66d175d362600f8d889ceb0dc473a4df3827637ca6c0c00d1b013ae63018eb89997093466546518aa21942702c5d11c09372e6e58cda956308445584a318aae28c26bec48b1af932261cc8c88969b156c5a646778d4a19da6dbc50f1b6d37e61698df89beb11746fa4ca38422328a754c7db0ed60d945698897012e2a1441d462f84b62fe43e641ad9ade06b222ac62f08aa11ba2c9c68b0d1e33542fc85928e371c6c7774a2b890228aa594c72f0f5a3aba527c86f103a20c471787ef13d2293c5944de7822604f20d6ced50359164e2488593006534fe17582f51bcd06b60d688588e9f223443984751a7e13144ce874e835b06b442f4c4191323aa443c41ad835a3b5a491cc410f1906b677581ad05ea387a0d6c1ad1245020e025810901053bbe12b863511de0a4a776c43d086a18ba775c1ad1249290e52186569dd3144c4668bb9041e19c22c7c96b094106b60d68d6f0b1d3b9e0ca8680835b06b442c4ee59116219c75f87d10f96273c49d888d10e619fc5698ce186b63382771c2bf05961fa2770c40508c506b60d68ed50b1d33a624885050a0633a45a34edd9122175c44c4e41805e39020d6c1ad1db93b7e21e85d29dbb3b5c42f4b7f84d600b41bc81b716fd3b6e2d98a6a9db338e41064ed790b61c3c4304de59bca214276ac69d0d1e1a2c1be837f0c0200ca672c69d13fd1e362a4889310de2f5c43d85b51a7e197c13087d1107e1e343b182d9132a128c0b680591bf93106387885a8e1b3a6474d870f0e1a20e20d6c8590b1e276443081ad10bd0aa603e82f109d231020d6c58f0d4e06b4672848b13b2) (ReplayFast.packedGroup 6 0x18fc13d8775001d125e0d684570a52027c09d8ab9005e1df41f68401079605141e48edf0b52175424b477d835a115c09d80ef1502027c55c857d0baa1df4007827b163a0c9442f877b10c11df620c89e307a91dee536867a892f218442f867b0fba1f6c4e789770f661df222bc1ad013e1dec24b84990922003c22b853a8ef735bc0d6809f0ef6279c4fcc4570065279e04f81ad1ade279c3bd80331ade1dec2c58db3153606d24f3c80b13b614ec1fe8e208bc320cc29184c4846308c42f0480b88ba11842be477d90ea378c2624775883205143ba85a903ba15d43be477b98f617fc0f785b10a021064405877a93c7279c0a249518a762f3c4ed422b8456089c2bf4231845a08c42bf48cd9452218a3abc00f08321eba0d6c09f0aa61d5c04f81ad08af105c2fe8906835f116c22b8a30835b06b43ab8ded035e18fc666800e8eaf06b4320c373186d09e64ed89a3121215fa0d7c4991a2906b60d68757188e027c2c38553035e17cc2be83fb1c1506be04f85870c8209e42f481ae8c831d5c04f8c4713f22c6400780e91bda25420d6c09f1572311c55581ad0922190401783ff09b213842738ced0155190604f8ab9035a1244623809f13f21dd42818cdb0b32382a0d6c09f1556233432081ac91630fec45841ad919a027c55c81ad0eea278a55cc66d14ab1a8c4bf48cd813e29544664aab8aa6027a466caab14ea239c0d68497119a027a555c50501de239c04f8cdb119929d63518d208c832cb4320877494ab239c2fe8cdb1c1527e60d689e398f600ca466c4011bb617fc01941af8afe06bc0b08e308c83144c1a488cd0a2a22e40f5864093b7160c693857c937f116c22b857c924715fc22f85828fcb1754679478d88f61fea3bdca011846359a3a5c2591711178613d89be8b272124428884b0e1e213a291cd091065134674c887288f71fd438787f6843f20fc23d8836835b06b40778c471502003a0d6c02d005e0fa204fc21f013e149c0d6869b0b250cbe1ba868e835b087c04f8527035a2ae4491821f013e149c0d68ab9065e11e64e88032865f00bc5274185805e27e20b2c7b31c7d027e10f8165035a14a42928491013e1a9c19889e31c3e0bac29b8aa709a200cc0c2863b04e2003c20c877d07d6392a0c2c5e3041a17bc125800f00e62c645a98bf5045e0eba04fcd6f0ef6087c0b281ad0a52149424884c10f1a00cc69f89db0a6e027c291863f030a151c106805914aa1f9449686630cbe3794197832d08f216d444944799c9211ec50d87dd08f21d8c3cb84a908521ac4363874b16d60664577856f0bc20fd252ac88b1132204c41e8edd1c523b9a291c63b04e2148c0074185848e14dc2f1800f10be1f94331865f064a16cc149829100e606145a98025074e104411b8d74813f276c6b7821f02ca06b429284e7013e18ec2918c7293b735bc3bd816513b6287e411882b1a9a20a24edc85f0fca24b43e68de48fcb1f2c49d8e4910c1027e24885e30c7e100c2ad809e8ef735bc10f8165035a14a429282df0ef61a9c4f18033053b092c1bb829c8ef700cc1bb877f0ef6003c2f185590a47106453a87751cb60f4e010801f0ba505966b78165043e12441e9852313b61f944da800e8fcb14a42928c371629148e10f84910fca26d429185c71556003a1e9cd6f043e12441e985250a52287a1e9cd6f043e12444da83d28a47087c248852319d1288e1608a54943f26d4019837103de2c540078559083223042d885b30baa217c535886087a7087c2488d3102ca33a43ba83d3001e1f9658a80f106e60dc44c1803287a70f4c60645238a4603a43f2850a82cb0dbc13982df043e07043bf8491153605942f1800e8cdb1a8c3368d208ccf02941728667177525ae2c6896a94033a3c19049db8ab2106473b85ef18b10f4e1e983cf13b5027e007809f09b927c6054803293b712445a3850a936b09e45d3496b85f2276a496cebf111523f613983811a5d202e10888fc8e9f02944f843eb88760faa333c9a3056d19065118e22843f1904235821f06ea2ae4362429d875e0ea4088814c843f0a74320846b0e9e087c333881e843f0a7443d874f140221e430588730a92218c10f883304b20cc4404817916f20afc0ca849f0da31c043ca87db037a33c40c98acf0bc21b423a7c29d10f621cc6b78e98883f107c331430392d61ab214ec29d0c8211ac181866786722cd45818331030e1724753429d860619042358ac106062804305821f0cce219c411888d111620dc23a825918421c843b587810fb62b4c4ce867b159e19fc14e8b208ccf214c181821f1402217c305882f1036199c43043318d4e2b9210fc64108d609cc1b7821f0b8e3a4416f82b50d4e24ac2f1800f013a13aa181c64108d60c0c59a833905d60cc434e837512d239d41d481cd1b4d0cc61818d6f0f1a0bac320846b04da0ce4149805904fe0bec1988a350ec61f4432f85bf0fa2198c32f870d95a230ea198cd6f10bd0c0e320846b1ade0c0c1ba86c4860735bc3c6885f0c8211ac198886108ea0c0c4118887106e09642da8c210cbe1dac3c087db0fa21d8c3a7430386061c3c412866790161c32198c2fb05360dbc13982df1312178c10f8087083a0cc4415888d112616d4333881513aa32fc3c4466793120dbc0f3800f013a24b43fe8325143e26d4333433195a61dac4e789770f06)) (q (ReplayFast.packedGroup 6 0x3b401b846b0eaa085442f86430f7a1eec3e28997127e23443c28ad1146a1c4c569853d0a8211141a0403d93a2149c076803708d61d541be821509e2218c433886d1086048c434864300de1ef43e187bb132e20c44bb872d0f32234456887d70dda05bc1f986d3007a131c3188a2b019e20746d5880702e235fa067c0ed13a2210c3e6886c807b021c01e8127136e033c40e416f898a132c3188a2b010e15bc6138191100d048e07689d10eaa21b401b852708d60df430180b78d3e092c09186270c5a16cc23284130c8501be13086430f7a1eec3e2899712ee22ec468878515a21cbc3eb821107e61b4c04b835f098e23dc155403781da1d541be85270c06274410a89870aa601bc43b886b111e22540b7829b03662c9c1f682490fa21f543b189cf0f0a28d4637853d0a8200dc08f80b708ce1ba2124ce1904d6264c46a416f81da21ac293887708ea085441d816f0ed61e045698a3f0a7a150404b846715122b440808b2e82df274429385530c0614ac4bb865f0b6616ac71e822d04261004587406f8a4e21540b785530c0601bc59383ed0d861c4a037c64302de154c4c387550c06274410a852d0a561ef43e187bb0f8a24fc4bb87150f521c0c46887850e262b4c1f68b51161e35146f6818d045a16ac2d885b3083214046ed82490cbe2b4c0438475112220f44098a3f012e1fec1ac806f10510d6623a8e7315b22d7411e854517ce2a22124c84b109e20b46e188030cc214f404b8c2d1a262d720b7c553130e03b43aa837d0a4e180c4e8886310d221b442186430f7a1eec3e2899712ee1c5445d88d10f0a2b4439787d706b206cc59383ed098a132c51580870492309c15c881d100e0af40b7891486b303b44e888430a4e218c2a986030a5a14ac418826104220fb45a88b0f1a8a37b40c6822d100e16ac2d882c70b66106428088cd054e2a0c6ed8087103a01be0378e348423132c5ac81de82230ea41d78adb06960844088835888271ef43e289770f0a19842a2832517790d0608f80b7151109261358930834f09240d342798b6a29da10dc8790ff620a441e82cf1cd5061650a8d590fcd03ce212853c81e30df4301869081db202c42e80ed0bd609e4349837f01da3ad407680f1030a202c09182790bd62d2c288850d163211bc34f862481e309e43f140ed892e03c410d83410bb2190c3e187990b4209e40c2848b0a6e104c76784e5002603cc017855101da364c41e81b91aa6332c57488130baa294a079c279030a122c29b8ecf01e600ca2ecc279030a122c29b8413110e2a5c44540f39a5622dc4c1841701e631a400785110a1a12c454f83951c1e1e1a209c48b0a1e254c20943418682168654b885a81db09e42458ec504d62f8c59c8e01001e1684076850a8683202c13c80f110be122c2878cdb1c4e1bea10dc0f104f2250c1a0802304da0dd410d455199b614142018131126d03c64ed8279128615441ba833b15da03c22a8c50f0b9a389224bc27908f3180c6e644138916143c704841284f3202c13c885c852b153c3ce427990160614296852b04f2048c24b803284f314b42958033137e190c3e184790f321ef44bb878b0f76274413c885f10b621043eb82951b2613ec32f85b316c90a56293885513a209e4301880b0a5a14ac24586fb07ae1ed42ec83f1191a38dc007803504e201dc35584b90aa213b4174829502da15922ecc85510b6234426584c5160e021c318847f0bb226dc2b788f3105d11e623c89db84f2190c3de897710be206c3e6884088f314b423c49bf830a216247bc199145523ae2328a3c8fc70dd43d0c69f0d1d1d5e03e82988c1b190c47b8d32892f17e434f824b0c19093e12781db041e18a213cc6990fc506160c2852715e209e46e5848b092d09e62fd85530a4e09e475188eb00650fa64148a33102506160c2848b07d22bc46e584979c4e2bc450985fb15e2154c6c98ec7137e3af21f4cd8f130e14ac29684970aa617ec3d08d8f030a202c24589db08020fa400584190eae14240108b4093b739b44ed43e988020f141f48db6937f0df46b049878d3e32521f4c48b1bea0f141e58e33189109ee0a48a98830b122c46a89b513a209ec0c2800f1b1e0fa2498c3891c55226e13a8dc884fb0e243494185891614ac30084171d46142c2ac8a0681e306144e8848b01e200cc2ac852b0c023a8a078c9d1158a003c01980f112610916005800d04fa2ce211cc1e5048a08e20eec4e9091632ec03e82f11d4213a4178889b03ba19624c0cc110b5a25466088cc50b61202e34e880b1af200cc2958986926314ac4c048b186f60b7c5c7480b8d3a14b464c436b8bfe0daa3bec1ab05c636fa3bac9bf0796276a303cac9041918162ff85b081e7142c281810d01e5115e04f81ad08ae14b41c38af0892f003401984010c0e2d4222bc1ad08ae11e6295847888af06b404f827913f2027c2a98457013e06b413c8033035a027c3028ded001e22c45578d3088af027c0d68279093203c470a4279870a35820d6c09f0aa606b2118c6a7126106b60d6823101de04ec13c8a811bd909e60d68231013e115c2c38529147204ec077802d153617a45408c4e8463027c0d684570b0e202c1188a0b006508c604f84570b0e06b440589db0a760ff413c89510462003a22bc1ad08ae03bc09d8a811bda06b422b813b01de2a0404f8ab9092e) (ReplayFast.packedGroup 6 0x74e2c4825303a5123e03b848f097915ee6dd8db4812b0d4c32187bd0f7625dc49d88d10cc2224441e888310f222647148929012908ce08382e705260a4403b81810353003c083848d0aaa18fa088c2e716b60d2c24b4107846604440d4862d020d06a621d83e50b1232443da81070aee01f40098cca8223162c0888431087a09c4137863d0c76003c1ea8dcf0df504461a5858b0b1209c413782e7020e01fc03e88b9004a004c1268ccb035215e40078401082a00cc08886a906fe2bc45a983a682230ec4096811086a7225c3fc88811076213443b847d15e627a2119c107051e09bc03f88b900fa01dc173800f0af608cc1a9457b88760d4e012801313e508ce2a9836b0c7a008c2188c9307aa15ec00981d6820f154c083878706d608cc6c683528f0f18f4247878686a70b9c6c58e0f0ba617a46494233820e0b9c6c5855311720d4c2e58acd13fa0a6476082330c7a09c40078c8b097a0f144a885830bfa070c69381470bff046c09983a6820f0b9c6c585ff020e1e7457b88b906a6172c5668df90532046c11981cd074e04cc1c6479d8b120b9c6c585531dbe174c21d84bd0f7218f43c3c48d1c9a060400745ff8b120b9c6c58553006217fc0d487871dbe174c21d84bd091a12246d147879b16154c2e58acd13fa18f42c289630979041e2c4858b0f0e0b9c01985fd0f3a22e41a98c8913fa041c7608a7304e2003c20a8a8e8f3b16241738d8b1dbe174c649843b1c9a12f40c08791891e1234007478785ce362c0a3814911720bc476f843b097d18a631488970c8617142d987bd12ee197c44c46298c5216242f48cb48c531a9444c86290b6622a444b46298b12094c21585e90aa618a45d5857c885717a42a985c70c5210ac2d441d981c614220b8c58d09d232cc009817103b10256567847d0cfe2dc43978095115517ce2a985f30d3e2a3468384591b661f24481477d8aa624ba3aac4771a7900060b9800118fe0a140828b988e6b2f6c2d8472f8cf6088c33f46c58b16000a360c3750cd91a4617589448a3f10ec25b420585b20a4a0aec6a302b906b625b84b90876147a0b7c1eb159905761a2867302de057401b850f035905be1a2867304da002458b801f022e0bba0aec3450ce219cc21e826d177e0814566802502de045c0ae82ee8d0f09b41a28da115d518b603f88b88c3b24ec3a08c448c0f1a742edcd791a56326c019435586aa19c22ecc289050a04140fe87348adb03cc25042c7858e065468f455197662dc22a2c37b05710a7e2d98d32812b025414f88648a77007c0f58d8683b712ec21c8aba82e305c40ed453584d60bac67789650362149a265c26b04de28446e784ca83bb1a8c0ee427d8b1609ac6d88dc10ef9077624484e904fa07745258cbb08721482296c01f0a4114ae192877a8a4f083402486068a332f5c01b83418a320d04431451986822b7a115c22b1409141e2c389248a03197c331842301fe30ea265c13909b111ae2358d8289330d24464831c892f26ec012447989c6122452f890a88d700bc09c89c30db9020624484bb01020124005890b1caa1372222c6710a3219ca0dfc5b719d502160528084817309643c4879111761b0438e8d01037e02e414444258b161952209c1390705100e1ac886a880318ec31e83d487931a641bf83aa8717124c26e43838a6a00dc29d435f887a14721acc4a3068311dc23a887085f306a412381d885e30d2c5ce8024854b134443d40b3801602ca02dc2cf04be016a13ec07f05e213a46c880d284d30d3c351867084930be462a423384da0a4c657807f041e0092117c63b1c19085634286870279084e217802484233b2410941b3831a1602090c121023e0a92076c3830d1d00f62fc861c806f03b401b803d1552027a0cbc58b146d05be6ef8e5c819f0b0420f403d806e00f4067816f1b0a1a2c34f8ae90eaa12440768417116e0f2476f8d7482fb05f443640cf807a1d5401b80cf0066293c10a837f0f42065c07684ef1d9d065e527849101da028c49b855108060f2476f8212807b00dc076816f007a11ac2fd85530d1606cc0178417165a3b1c0cb85070eaa174a0d9c16f006e03b401e846b019e08420a8c93f0e2a15b4250403d807a31a41bd8150832f105c2a989031d8e2cec5ed857e82a303b40b78755007a00dc0a886010d161a7c42f86430f7a25dc4968249045d05f654b886882a300dc0b78755007a105c300802f0aa62cb42f885071d8500f63aa816f01da033c01b823303660dec3d086930baa00f432187bd0f1625dc3e187a90f3224b40a887bb11a224fc0ba822f0246217c51d87ad0cc6197c196803308521ac4363811d11561524678819704d105464368843006621a43d6811d19e2272c39785b5132a054468b823d02f908ce0678ebd042a03b43aa803702de1e8432187bd12ee24b411782330493152454b88c684671d5442f40e78bb6039a117c84f152e212a10ac0cf006e084675e8af0837305840da41b395e206461c5803282df0dd4362803702dd05c60ad81b882df1a64197412387e61c4a073c19b19e1033e01b8478816f180c13e406f8932154c2d58d870cd2039a01bcd8f006e03b404f8cff01da027c2a986030a56149c119822f161e351c2d8403d90f22a5c43a403793a2149c076803708d61d541be8603007a21e454b80b710e900f601e89d10a4e))))) (q (q (q (ReplayFast.packedGroup 6 0x234c73987ff09422dcc15f83bb17e1123e1cd858d0d823aec247837f006617dc47c845308b238142e28d74891f1a844c844558736161c3508e81013d0e6e2e2839a80af015c00741b387da06ca228c033070617e447f443b90a2096c415439b8d4219bc338811907360094104845487371a8432a839b1dd9089e11a82270c4d10c634e8d04868b09b41a28c5d0642012c0848686853b00b414e440384521a32112c273074e08940ff831a844b09cc12a822506350f6e1258d6886bf19cc1af867087ab34ac5f48ab500650f3604882c50e4e28fa1a6ca4d14a109a62e28268869719bc5da867080f301e416b829280e701cc007424f81060a4a114c4610705075e1d583b10452095204ec1ab0b122b5c56581371a5217d46d485570b02029c04e84510026093c0c581d6858f0b846e841d5801a155c3db41718d5e0f6c358406f8b8e2c642e285b30baa17bc2cd85ed0bd2184c30a86170b3217ac0198133025a05c41bc806f1132222c1638829107a222c096835b07620af41a5881303aa0bd444a41d586b6222c41e8829057a0d2c40982f304b22564151818d0d7a243c0b681d4869709644ea871f11bd0b1e2a4883d11320d0c4278957102629443cc83b105d61c941638894868709b4190406f8bd617a42e28b190b3217bc2f680330b8e05c41bc812d0c2e18542ea85b306b60d0c446883f0a920ec415e806f10a209841a5895711e220521a5c851107e22341ad882b198e205417a83d51a2d01be2f785ed00dd075600981d4868717542d9835b13bd05c630b86150c2617542d98ca31bd60de4192835b06960d0c1a68adb071e196c1e681711c3d0d0e44c8883111620f434185490fb6100c3b9826104b2213c1a18828880711f423b887912de21b21a5c32506b60d2c1ea86611132225441e882905862a2a1eac7d10f96265c49d867d1bf50f36679882b111a20fc442886f0a9209643aa43c98c720ed62d5845b0b5d0e862fe8b30871b18e424984910b5616c4218841a87170b6c4c4436b887212ea1a9c38118a1055e2748c14808715241ee83df0f2e11dc4d685d713661b7c33d81570fb61dbc51084f3008611243f943418f061e043b1897718b633ec331430790b6217c387885885e31d7c251429191ae3072123c457048e215a147cba51035091e42984570a361a8c4bf8b37087a0cfc57e835b06ea0dbc42c82470fba19fc430424782ba20bc2a4881b08ee096436f423b867e29d459b86a30cda172c57e407580ea003a119cadb0639083e12c8a2283a7336c473800e83a31d8c1ac8852829b3a740a641cd83e23a4a0e5ca5d0cbd07162a78bc0838700cc0da8db2820f083c0c340f78aa617ec39a8b0e81c727a4417406f86e600ca024c2e7069e012403785cb117217340a58079155a0a647608df904da09c400780e30d3219a408d8107074e3674099838d01ee10643024107848e07340e583a10262032a071c3b10756091c0e681cb18360e8204acdcf0b0a0a3c4d1406f8c7615542ab8eb313f90126173806f020e02540718049069e0b9c0e1829905263b046fc826d0e0a003c21e8e1705e2044c1d883ab048e07341ad83a10792074c1a941c3809202546d7873881c7038c0d58db11b6a371c2bd80a71b5217f42c240e3820e025407181c309de07120e1c049069e02541738739087a36bc14c82931d820bc431d8dcf0226160c0e183b081c70b9c037c27113fa01cc45c4049820e025417380e309de012403781c50012002c138849513fa18fc2b88e3a838b0d3c17381c503a20a440c0800f1b9e0e2a0e8c63d04de37fa0e2c34f05ce02ac09b812b074e0734148863d099501be1a7826b1b620c1c0538181001e36a4249863e809301bc6d88db51bf2012463a406f8d32041c04a80e3069e0b9c037823305320a4c0e2863b04da0d4c0e886430f7624ec468867b0cfe0bf42ea83610b0a0fb42f0423380b2020c119406f81c619a434c834f05ce356c0c081c51bda19a411d85030832167c2cc806f001d08ee59e85530c7e36cc1388033001e10640a2423384661fe441d88770806220446d8a7e84670d040e886430f7a1eec49f893b0cfe0d6c4c584a31c5d038e0718669069e0b9c2a988b9046601cc11d82910c7e0604249800e847722e43348233021e01cc02c855306d61a9434c8107069e025417385b30c7a09bc136826b001e373c1d0857d0baa16641ea83d7051e0e9c11d83b50f4e1f741e6860f11650f363078892876b1d8c4f684a910d50a3e09d8ab28467154c1b588b9069e0b9c14c82931d8209b4138800f1b9e0e842c18147038617fa071c6690d32041c1a7809505ce154c45c836b04660a641498ec11bf209b4138800f0742051c08d813301c60e9c1a981c303a215fc2ea8a6284670254083855306d622e434c866905ce0424039810f046618f4137826d04d60a3c00780af164a14cc1a981d107422cac09e43a18aa600cc3ba8bf2846722e408780730212154c04a81070d320d3c17382910c7e06046f6800f079a15f42c1859b0356070c19083a706a60d6c0e9c95f03a31ff441f887b10de0b2404889a0820f162c0d44095820e04442e5809483531a8c4b6416b88fa274a04ac107022210ec21e848f05ce16cc1198325067206a400681a50302155c68d816b03a6166c6b5863f091612241da801303a20e841c88a410129) (q (ReplayFast.packedGroup 6 0x9ac0d58db505aa36c4694855705251f260f881eb01d6038420780248f7f05a442e47b9867e291a3dbc0e500491e9e687852e8f4309cc6cf479d84d60d3c6ee478d964604c23c3c14702351dfe1358cb68ef31064464477587722e1a233c03710c10ca6233853c843b0ca410e47558a9a099c36d41d99bda046408a81d90832015a3a7ce611cae0ad239cc07109751cd6006855b08b5129e32f81cb0f961d0427a85b50cbe1f2c49d87d10ec619ec33f872f0bba04944558751094e10841ee840a894f2df4253803917c11c3e6f6863e84770dbc11d448d891a12e425b807b1172230a36ec48909c61b7426e81390e1d1c9e03884b8826704cc004445b8b5616bc22d841a811f023c04588ac8cfb003c149456f8912138c55d856f09750b0623e82c104b2330a096cacd1946082c096415f8cfa057a392c7250a1a2a72392c2730bc6122c54d8be303a6281c07a850917d600cc6f98aa08e431c8450085050a121164019472181de23a238fc5dd151516362a985370b19081613582048b7316e42b14707802e115c42045718ae21c1a387cd831da20f9425d470787fa380237dc115063d1b4663c8840853b161c35382df053a22c46728c5f08c2104a2b7c439199108862b782210ad51b0616b8bcc8d7b138c553403f8f7a1eec3e2897711a21e1433181fd0ede11f42638aa50a821dcc27a811f007e1b1c17f8dd88b0316240d585808d5b09ac73c41318d5a04c400446ad809e04c400546a98c8625e458942818a921e2c4bb8773132a0a04330420784fa081a157c553055d1a8634e8cfc83bb09240ee468785b209ac12484e9173e2f9400a83a314dd04de16c826b036204da33ec26b113618fc2aa800e826f0acc48c80ad826e02b233bc537001d199e2748cf4817302e44ea42f18db60bc232dc7070f65127e0b9849f1701195645c8de08c9739fc325462d83c60562313c25f00be0a2224fc6310c6a127a0b8cbe10ac615840b981708aaf15542ab8e388c371a5434646178f2218fa05cc2c5017117fe6398ed88927124c2ff40f78bf603da30ac2750e9d0d4e4508e3a8553122c154407984d601e207ac27306a501de2fd8a48801f01dc00740e581ca003a075c0eb001d029e053800e80db01b4007407180e2003a02ac055001d0136026800e80a30144007404b8096003a029c053001d00d601a800e8017002c07a40af801602ba004c00901e902ae00480aa815b002405643bb812a09f41dd8206816f00c40168383016d184e2ea8a6a8bff2d8c26c45f98d3a24aa2f7c8ed015d178641784c701221fb22e7c4eb1c3516363dc8b39001d160e49d8e4889af13ac32942af855e2f8c00744d594ca208a269c475131d080608b8acd0a1e01dc100868681ef154c3bc80f6899f0d3c0248670899b236421e8670895701f446c82e90956362c56642a980f6144425c41dd802a0aa40ee89e089530654368449589ea13cc07e83b7117d0d1e222834711962b343374491804e00a42f2439784b205e45ea42778aa617ec6bc8b0f0b6215f40b08c4c812b0b9405280950c7a27ac450409585ca139c5e1889f07fe09dc09d80950c76199a13bc77f072d0256273889f07fe2f0c09d8667121209d413b8094872f373c26b8ad484df28341cb8db48317162c171818a849313a412442078b160b8c44d801303172c345068207031508d631d826f046904b61d883a9025a320222ac2e318a90cae1fe87d8810b0cac450863d05ca02143a78014810b139c244849505ca02121ddc2f507750cae30388610912214c195839b8922215a195c8a10c0e0cac40d839b0fda2e943af893b002e1c5c420439b88e60bd41cd875f12760eec42c867b0bae216a1ddc8a1120a133462a43918662005a195c3bb099e0cc4303832b05be262470f432b90360cc4244816910be181c430839106563b8c4018801083f0d844ae43918912181c450847307210eee19886a7091205a430388a108e624ac32b82bd10360cac1c8c3910fba1d8c429839b8d5a1fb21c8c71710c10cae42f8391065621021c8cabd1a9e005c69a841e86971e343fe428d851a09c63008603006509a63fa86ad104508d613582711b9e304a0b4c16912f6214a0b4c26902d212a441783bb103505a6350839b05be08d4337892b093a11542c3858d02d22bec14e834b11f610d41c88b8f09a602a426a80331902118c30d83ae87230e6c35082df046a0de46cd839089971fb41478856846b173c310894b13320ec20b4c455093a132c16f86a112560e6c27582350b0603140b483910b9e18844a583b082d31a8416f83db0736163433683ab075e252c31088fb02d1160e11a82df093a11541cd85870b1a1a842c1866f06960e4421a8b8f049637c22c1c6a11256127427589b902960e6c31082df093a163400a86a114861efc1d84391893a115435086710cde0d2c1c88ab6846b1a84495839b093a13ac2c382df0b1a08d42f6857a846b08dc11a83db018a0ae22bdc03301420de45c744a988aa12a42a7c85708ee214a265c023003e147433b44a98d42211a247c83308fa20d21ddc6a1108e0e6c2c3848f0952153c1dd858d0995153e430851b86c22102277ce2f10dd132e12c8805057e237c42c44a98b8a2cda1ddc39b0b0e1634390878b07762cdc2d9880513aa21621ddc39b0e421c5449f858d148e214c1928841100a) (ReplayFast.packedGroup 6 0x58407d8137032e36d42c5839305a904de07d808502c2127409b87dd0fb61d8c4bb865f0cc616cc1928205145a0164251835908e6115c10882ae826f021424e80fb02c20b641358861026e19fc33d835b0baa2614677874f0aa606c43878e6710ae14cc20a83fb08c611941a0853c826f0b64135867f026e0d6c293898481f7218432e8306810b218432e830702c20214430849d04fa025421689c90a6902160b0849d040e02143e8876301f6025438384ca81f702143e5893b0fa21d8c103816110c2127404f885710b611dc0b28a7d04d102161038161010a03ec0b2cc651c3d02160b080850aa62a6c0b240fb893a027c42b886101f6216a103c1610cba0fe44308207012a0c1a103c7d10ec6021424e8207013e132a113c28f0fd900e601c80fd01b905861c8885702c220bc4308477044e1f743ed89770ede197c33184f309ea108c07f81fd10b21b3c2a487370dbe286c12c8334844f21844f488410cf6175433f835b08ee089c3bb87d109e613d432f8663081203542d9832514e1089e4308acf0e5e11dc42c8549137a0eea0b0c39110ae11dc22a849502c21f2c3a084f308121a9c2c38553066217a44fd877d0b52171c5d5822b036a241c70f41618d4e161c32f85b3066217a43be8625044e113c0da81610b59125643084a710b5115643084770a0e10b433f835b10b61ecc3e5874109ea035441788b50a3510b63ed897707f31ecc42d4391893a115c4208391105e27a44304391893a115c42087db12ee197c2da83f9072205921fcc09f0a0e216a1ddc2630dad03b6218869d05be03b43d0898908c234b2145c3bb09d6115207dc85908ee175c33d87ed100a1f743ed87df0ec61e5c4bb876f0f521284251828b0f6203ec02e849484df03ac18e415f8912057a055c57109122a4426e81390155062e17a858b04de062a116c3e10ac906e611681b887b322143b9434582b606da055c0ab1da217fa033c05f00ce22fa079c09f091634da049c6430f8a1e143e1860d042e03cc1f080930e8509ee174875684031a044264111869e211c136827b022233e456681eb0cca0d141ca820113f9044613688471172172c5ad807f02220e5462e8d0d15d509ee245850f0ece03a45d187790e4109161ec8a6283d3299442c416795ee25ec42d886110b212b4532885c819b160c3dd40bf8912211c57b84e5116614dc0668acd0a2e143c33580bf03d6388c22d8d6d082a233c54840cd908e12244598af719f202fe70f84890a6e02fc33a84b70972252c1f1842d00e2059c2d740bf85e6122429b853115ee211c566851703d219ac12680cd096a01c40f28245006614e46ae8e4b1d1635b405f84de848b09ec1bc824483cb0fe457040cd85e612245fd80cd03ca0f1444f824483cb3ac422d81e500662d2426d45378ab2156c03888c70e7114c628782a90caa398a024c34f009219d2003c63304ba097c2b280071cf507a628b8acd0a1e07a439a449b859a126a267c639097112a644e8878893705e44a4447985d61a744b3832f0f9a218c218425182f2096415f82850e321c542e084a88313008c12881eb0e6a06221eec2df13120dbc3c68d38872f1774455430382d21a8c175834f06aa1c14089835e84eb329413a8aba84ab1004464403184da30ca016c031005a0e0a0bbc6990ce619c42d98847162e173407c811302ee209c1ee825506ea323c2cd868c84ab22242a48037110221ac23b884d04aa0dec454847884ab096c01b888108ee0eac1d6830317d20b6c12a43039112152441d83970606204417987f888f31e243af8eaa87bb1a645468a4106ea354c07bc45908ba03da0bbc03711021a64423886b08ee19cc58b810d022e03e433885b30efe259c6bc81771112154c26785fb0a622a345b481c30533126c29b4177906a21ac2a488a910fe1e243af83dd07be243c0b6829905d20b9c3fc8811094601740bb4357822e0d5c149419d8dae1bf40ce42a18c6a244446882a0865b0cb4358446b8d462e6a13ac46b08f102b613a80ac8817003c5bf8d6285df09b44838cad05dd0e261c4840a919f307429c48cd824a13d2176c07d159a19ac176452d804614b2463ccc90a2e12e2360c26b0d810bb61768b9c916f154c45b48c382be04dc3c848b78bfa16c2459c6691ca622e23a8c553153503c61c180f100650e263a888aa83ab06940ea41918712064244bc07b0235024e36980930d5507662ad85ae8193032406084ba828b0dcc0ec80ef091610640a28d7d1b2607ac4e346d5912e1e4c44641d981de07644648d1906e62e5a0ecc8c9091604ec09c86d5028a03bc18e8b9708222a040ec8024915b28544aa48a9906a1b6a44dcb6d10223b3441d472189161c82442c25904c220a44b3884e85430a84264488389d21fb23f3c7830fcd1e0623e8cc10ee61b7c1b4876b0f021f6c53f87e69043207c23e882090e3152443348658a9221ca280c7770fa21f7427a84f313d21402295c5d50a5502b615b80ad0565218e09a8228906b393c426480b919e29144194681911e222440888971076175c0ca83610d0103360a480a301990ec609884dc86ab0d3c0eb83b106a91fce1a78ab10ecd1f9e3978ad116ad129e23b85b5094d0ec61d8820b03ad1f8e4f082d912e2336201ec03d16c51f662f58abe8f9b0ce4136832f175e2d8a30ac2e10c29155e1db8b7485ab))) (q (ReplayFast.packedGroup 6 0x7c403a83c90c8101d600781cd03e2156c2d988cb10be0dd419e88610c262312007c791001e03b442b835b010a20bc256864106e60dd442f88610656388403a85470aa60c941c98adb071e302c2068971016214cc3f2826486570dd443084ad10be190459c8559082a0c4c2d885af0baa3b6a03ac085105e0dd407684ad06e619043c8800f1192388419085470aa607ac2ce85a70b4601d402b82d5065615bc058432b89d20f943e342d58f22076c05884e906d602620edc4e303b501d642b835b00ea38e4038802504ca114c22e82d509620b0216ac43f09660b061a9853284cb242c11d8a1f06960b04152423b88da3b82007c26d16720ce470381cd001d03b624589b50916190413284170a1a364c2858adb03d62404190863b1d8d021616a872501da02120d8c695068d02663c884e90e4d0216042823b10bd02160d88273010a0cc43538098810b0b7c4c481b110ae0b54042830b891209cc59c89b5014d021616f898906de197443082d504e60a6c17d84d108fa2ce404287cb0cc60c94576804f1a710be6231803283630b5416f87a103621e443a842ef8f96198a172cb1f06bd0b8e2ac859d01ca0c8216cc4cb10a50b5611d885f00a6214a15fc4b70cce12f215bc1791466126c1428105037d0ace13582b71a06318a157c55b1a150a861358bb900f2125a14cc6310abe1d820b7c3470cd205ba148c67502df05bc4e2411f8bd61a5c08f868c851f097c359428b892219ea13ec179043109de3238e7f0f7907261ba8af0838f0ff42c2832b0392071a134cc9716c5098e34c8a8c8497154c0d583a11b76337463e852f015236e46e2422b8aa60d6c320895b0741089621785a884230cfc34c8375065e1a341488228841f1a642ed42098c961ac463387591979081e3978164840b0ce413682971af60a4a0ffc69f0fb107e61a78a4682172e4c6aa81ef16c500265768a81026a042c00441d188c2390429c41c19b66104a0cec37b0d32151409c8122832f0964612414d83de07ac3e48033081a10543db412b85a609ac6dd83a7029a04ac3564193937a192a0c8cc7111f206420b2c7c50f0a03d44ce873a82c3051463688c9140e0c8c5f58e8c8277265c07a87e6826f15244d78221033904c63c187d10fba2b4429e865f0cc6111c2138c3a824b18c42a38b608247100c4ff411f870e0e1401985f70b8a23e422c85ad061619c207dc60316c503d63e287850f7624ec74a40a18a92244446887411812064c7448c8309e60fc41c4409f82f2083a04cc2df06de0f7415a82b3067a04c454080f5036d014e04f805280e7110c22587a480a70264050807300a6216c420885510b220bc1308d4280a703ec23c805280e7027c02980fb15861a6c01b849d13b217ac346813b08a2116408f85b30b922c642e3807305322d24177805903a2275a039c63b0ab615640838073187d047e4ec84590d3617ac34685a90b5a39a42ad81ff08f235ca07dc09f01420264029803710ae11dc32e80fb0c16048c08f881710463b2c3d985b51a861f443e987cb0396273c13182170542112461e86d6823f11dc3d987d10f961f543b189cf0e821e142518a3b11a62dc427984f50a82054c092811f0dbe18bc3788038824b1c4c46983c2824720cc40f84a910ca1e3a07dc85510b6026405080531036216401b885708ee20bc07d8331100903ee15f8259052a152462181790ee61b6431b86db0b1e0fcc380876b0f2a238c38e875f07be30f43138e7303f10286029869d01f6027c050849d09ad03ee07d80a1093a027c04c85871cca215432d87ec81f7027c0508053093a173a063c2f712d10286029869d0142290402940c585ee0ebc1d5820918610286029869d00a62a34029813b01322d3c078845d08b209da04cc05301320284062868919f90316029869d00a6290404c4095812a0b943428229170615dc6e940a18132014c2fd805306f61a4c0294099893a028406384eb018e014c17280fb064a0dec34e83a90132216c1d582530496031445840998f6603ec19280a110aa02d414d8053006e215c23b849d0fa21f2c3ea8763139e07443a08785094230b45698c0309e613d42a08421023e035404c89a90dce0cb442040fb8142215442c80b50536014c01b885708ee12743318a610fa21f2c3b189cf03a21d042508ad30246300c2798421023e02642ab86e6818f17e402940a180a61a741ea8052813f181c029c05302c22184198809f002e028204fc861093a014c0b082310b0e027c42b847706621a9c16f826b0682150409f83db018e0d14677835b0cfe1f743ed876312ee1c6c250855d0cbd031e24e805302c208c42c3809f06621a9c16f8a2d1bfa1f8c19280590cc607443e8408592761d0433f80850cf5028624e884108ae215c23b829b0d4e0f7419286630ef61f2c49d87410cfe021639784f309ea0494225873a80a703ec029849d10c2058409b80a106de1b42029c0c702c21974042849d10c204dc05086d105be1e842bc85730aee06c44c484570a6609cc54d805307a2338c3d785a90cbe10dc3e884630ec61d3c26540c78aa6058424e8861010a04dc05082df018e06c432c84eb002e21041398b910e9e399c06283fb044a14ac2be40c790c2070436840a185c631540d5858b02ca282415c863b12460a2c05080c705f200ca0b2c58b035636ec2a98922826f) (q (ReplayFast.packedGroup 6 0x542cd831f194601c41f189c680e312f425b81150ccd0056007804f01822ce44da801500f601d425d84bd00e213a4040407180e20d1a03ac3e300ea0092040c06f00ae02142ac85ef1672013c2ea800f095e14842078e4b04aa117c20385fb10c2028c09f89a480f726d4007804f018201bc00a8b3904da33d4274807b010207ac0f785a5004a0f8c12a8d1108be055c5cd86190aea1822040c559063e16bc48683c7096d01be03788c080f70d1c24680718cd62b340f5831e802b003c02780c10ab226d402b8085002a045408b807b021e0c7c0b086750bde07bc2d28081096601c2040c00f009e030459c805704aa117c20380330bf6020200ac00f009e030400a83c70b4a323c25e4015801e013c0608b390ab2015c2d7830f002a02c403b82710c02101c20084af0f0d02c602b8085001e013c0608559002a13a42f789b50b5e01bc42b8b39061e392c4178533016219d408d814710c217546cd80330bfa02ce15280cf0aa102c6257811304aa04f422f8032802b26d4007804f018215642d7806f1c96007c02b84b9159a044c00a807180e2028e4308533027a366c01985fd060d01c603b82710bd608542c840158ab2015c0278085016602bc01781391daa0bdc32b865901a6186400a858b07cd015e027800f010a12244da805700e2028c07280c08147122427187c1004215641e383c50dba392c26e84d90552124c05184610a7101c602b8489136a013c0078071004a076c05880b90183232452b8e20817312244da805700e200940ed80b109c6013c59c855907c6103c136825503ca392c6be8cf507fa00cc051890b01f604bc0e8896b002a0342058c04b167215642078e5e80eb18ec46483c71c4501c6007848909c6015c19d81eb06360c7c31d88c91c4623041e583b080af1224271804f001e165c04c859b134e2a4c710831f00ae009445c820b00e201d425d8bf70a5a13f448580c91c8501d62718489078a136427e852c80e3138c24484b715760f145fb84dd0182390a02bc01f191e06b2027c00f15ba1e4402781eb00de015c31d88c9061e01d42718070813310f428f40818a6604f203ac04f00ae0c6418788c904da18ec0078add00de215c0f781eb0f22021441784ad0862217c299807109d217bc03a8059096633d4010810f027a00cc20a85a904aa16cc1f683fb0f5e0cc4040881f10e62024432891280eb021402b863b001e2b743c8804f03d601bc464830f00e213a42f784310a660c640f78075097a02642d4840f082a00946f380328133003c56e879100ea12f404280570c76013c0f5806f11920c3c136807109d217bc2188533095a217c18c885703de20bc2d9859f087a09540128113027a00cc1fd8edf0662020440f88730fe220240ca81790171020623e8b010bc101d60078add0f22013c0f5806f00ae18ec464830f00e210c429984ad10be0c640f783e3095e1ed41e383c511460094353811b028e00cc23186230c3e1bca038c4ad00ea0f8c3da88a300e2009435384b90226194c310864c80eb12dc3e3843d044901c625683e30f6a228c01286a7190e18843294057801e2b74027806f03de1e440428b390c2e154c2d38075063a01c404c8057096e12e466484331c7209d4202843101da14cc231813d0065015e25684e310be003c56e804f00de185c2a98085167201d418e83250a8e1e4441780b100ae19dc21888610102033c40f84d110e6182c1988144819f0244441408189c60202058c4e3001e2b74027806f0c2e154c0428b3900e2026403a831d064a151c04380b102720622038c00f00ea0c741928add0c2e154c2a387911672013c03781eb02322b3401280cf00e2015c0ed808708260626349808190c2217c0428857001e20bc45a80810c160cc40c4881f10421db4280418984b204cc439814584a22022099c47d0df2131a040c2a5143e09643c04071809e07bc0678033001e2b7403781eb00ea0c7408c80250872185c2a98791167219dc71c8071096210c4076813d010214ca076c39d0746195a067c00f15ba013c03781eb159a217c03a831d0232009419286170b4e154c3c88b39010a20bc01780ed00b219dc71c8071096210c4099890b0476287c1a58259019d04ce22e82c081db1e4416a805680eb013c0078add0c2e154c2d38791167201bc0f781eb01ca012c07580250066076c076843500e903b60078add0c2e154c3c88b390096013c0f580e5004a076c0f780eb0066169c03784bd086601d62028463086214ca037c1ef03d605144a18d93006611645f58e130632178a027c00f15ba013c037863b128e2322037cb39140e0c8a027c00f15ba013c0378b3900960c8a037c06f009e003c56e87910c7609b446485b1078e12dc2748cf517ee1bea037c00f191e01d403788b90a4101be56d89c4809f013c0378075887a10bc2d6406f801e013c64784ad0a41013e0078add0f22260425e400f801e0c5403786170aa6151c59c8a0710ae1e44072804f00960c5c186835b010a20bc256864106ea381c03a856f01da0cc458c8981031216b410984bc81db218450f82a504b2330203ac4ad10c2215c1ad85d5120217b448582a5143e1a0c23e874a80df003c18a8b39062e26d42ad848b0266008422d84ad00ea01bc1e94075936a0dd42458861001e215c23980d5120e102427c876f0fb61c5a007c00f136a) (ReplayFast.packedGroup 6 0x1812052c2e10149032e0f8814c8143009c05040c79c06021204ec5f50139029605286151142031a064c50310ad031e0d58acb057218ec29783fd1b8a240427040c58a16215a04ec5890b0226ac1e7863b01390026004889a8183002436a40b9801205da059c009097d02c600482008157002441a40a380122c12050c0090c51026e0048810812f002441d40958012223a048c00911290216004885c81030024276407b801221da03ac00910d501ce004882680e300243fc406f8012222202bc0090b29014e1f8805302e900de06e84f6804f002401b802710b900de2f5811f0d2e17144e68a2f06a2252c346842f1ae9009e683805703fe17ac62f803710ae009c4278845105a212423e85490c861ef44cb8bad12ee1ae456882590cc616fc61d402780ae07fc2f58c5f006e215c33c860b00de18d423e84850906123c43c88730c861ef43e187bb12ee1e6445d865f0f5a198c2df81fd0d8e1ac437287690d56066457789af089a0d742f382ab16ce009c164809a80df015c2f58c5f006e215c32187bd0ede13d406a806f111620f42a483d880df1dbc27a8977024a198c17f877280af07fc34f85eb0be217cc5b4838280a708842f3404f919209ba021c5ab029a16a2017c009112a21e436184c4805b07bc1c081a6801f09a4131400b90e21dca004c0091082002c429805310be05a46b7885b0a9e003c430802d103600bc42c85d70a922ec2017c009108200b4005885300a6217c0078a55002d00b6005885300a6217c6b781a9005a21642c58302805b002c429805310be05a442d800f10c235bc42b854f0bae19ec3ee876300861282007c607005a1fb4007800b10a6014c42f86a310aa13ac46e899b103500b6005885300a6217c3518009169e00b41bf80f1005e03dc131402f8016214c029885f0d462d3c016837f01e211046b788550012210400782610a9e215c0b4885b10b20a542a481330ee61bdc2c780970f2a1d741ef80e7071213ca016c00f0016214c029885f169e0bdc0638009108209846b7854f0d4605a430d868f08c208a42098149075e03140e7858b0196216402c854905e1003e005885300a6217c351882f176e0dec4998a850c3611840078b4f012a048c209802d033a05245718b8e801f002c429805310be20bc5db86a3005d002e00588550c0e002c42a84e310c2013c35e8691060e002c42a8861009e0bac4b984e30912162c007815f0155013e00588551036013c35186a700ae25cc00488410d8a0c1a02bc0091082206c02786a310be30143ed89e9176d013e00488411036002c42a897105ea000a005c4ad009e002c350886100ae0b7c26082490b1610940ea80130315015e005800f009e130400488410006230c40d400f80122104688800f002d002e0058d111736218435383068017015c40284c110b2217c02782df001221043f6806f04620a744308017001603cc056815b10ae357c516847d083a0c9405082ee80af013c19880570fda01be42f885b10b2002442083070b6a1524430803710ae1a741bd847d0d721ecc0e58a5b1a7a09e43b587d300e60ef41338b71042e023a02bc3311a220c1c430404f80122104417804f1a2211ac5cd886110be1a9c1b0867f0fb6301440d800f060d013e417804f0012210413088050fda0244162805710ae11f45b883cd0ee22184394869d11c20a9c1ad81951482216202bc009108200dc5438860809f0024420826106621fb442d8091009e215c01b8d6f10c2217c1b0867f124e1f743ed8723139e25dc3968d51098e120423f87d70f5a1bb43a48a2b033205541fb83090052037a027cb710ed625dc198885b0f6612b442f404b806e215a017c65707aa13aa007c68703b9002e135820d0816318a004c00b10be014c004885280172cdc004816902ba1a8c69088cb1172002c2e682470226043422b82e50642166c218845710c20d6c0eb82f70cfe1f743b182d8801722e43518d21021a232c0b480850c7a002c2cd831f046e015c025804f005e118422f800e809f16644648009009e1822025c00908ae215c00588b90d46348408688cb0b360c7c02b886106b61664464804b10aa0fb40b540578c0237ba005c8b90d46348400482470016232c00a88c90cda0c4c32084150b61013e1fe804b87d6100200ac63b05c5003e26c84e109ce2842005cb37119622e40e6810d14e90026256800f00161e44540848b15da0354192800910ae11cc027885f1daa218402580151961012e2d989dd0e2d005643085d5081201c427c400b809e175400789b5002a002c4648e2101ca281c07585a304e20c6c025832510c2015c28b877b10bd015e1a48520809726d40058015009638842678057140e013c075827110ae02142a98d9b0baa20bc25680b310c1002e00a800f1672156418c800b0b5e0f1c0378c8f17a501be00a8b390632156400585af078e103c20489b500de09b406a82bf10ae013c2ea85210362218427b8071994e19ea005c01516720c6402785d5001e16cc0058c8f087a22e442f852114d6119a005cb3904da005400584bd096e0424333400b802a2ce4188826d136a015c027800f07c601c4012820b00ea12e467a81570c9a04a403d800a80eb2ce400a8311001e13a45738075075901ee11481d280eb193c1d34071809e005400f80e11b3612b42e94015809e003c0608b3904da)))) (q (q (ReplayFast.packedGroup 6 0x1a4455408388ee1872032c18f0d5d013619f8aed0105005601080150c861ef438a804d0102019441c880f10d2209404f87f681030cfc1368249015e055c0a6802503d619941a18395049d019600a80210c861f143c287bd0e2a1e2c0408b551062205c3f4880100ca05e40a1849b18fe016c65c86330b722ff2040c021002a190c3de871516aa020440d87ed013e2012040c6430f7624ec43e87bd0e2a207440387ef1cde096402d8acf131a02040f8404d8042005432187bb12760bec38b867f06b6020c026808910d1020e13688b50cca020c102408996aa1c7c32187bb12761cbc33f87bd0e2a0134418881d100e1fbc73781f106d2096402d80818da601a65f082b680ab05440574015822200845b787bb12760cfc38b82290f2222e400a80690042015c0b381251c4101460c5816901de00ca026c0c70c8e1eec49d87bd01ea095401c867b0dde07f2010c0210c8621043dd893b01c5008601082e70102190c3dd893b04da27f404189c91169008604086430f7602240598021105e234449d89e905f900860408089016600840ab814d117200944a5824d02fe0144040808901660132028c39b0aa618fc7548051014605140af8e4a8043020404480b300420136066864280432e540408089073602cc55e86430f7622ec49d81bb0ad2154c010863f12963aa433a876701f22104137804d029e0c141b280c706c6206c4c686d70dfa2ddc0cf83271a3e23d43f4404d8b9a0e6c02a804d04a205ac08d81450b3e16641cc8c28816702cc057c33f015e1d9c119812c81670cfc0ab814d117200940f5824d02fe04d2057c33f0cea1d9c0da8139028e167c46486411869022642986430f7a24fc113408182ce154c14380c70c8e1eec49d8081091218fc12b80891c8e031c32387c50f0a1eec49d87bd0e2a1c7c057882d102e1fa463b8a250cfe2ea40bd8327115902be0638a451081022614380c70c8e1eec49d8847067e022433482288113059c2a9828701021224710833f0c7e095c06386470f8a1e143dd88bb12761ef43c58cf90ece16cc057882f0e3e154c2448e2104ae21f41158acf11562a2c2ea80e10232063408782a701660f5c06480890fd903265f08560815f031c2b48839104a1fdc046822b023e2a2c50b85d5133e04fc08c4081818e191c3dd88d11276020403480c902a202ba064c0c7105e29140d740af825212dc25c8c110321026641c8a45109501a604081670aa60cfc034867b0cfe05d42ea835b15ba14ec0b782910f2206b425b84b90ece0264646831f1822043c23883c5015e04f40644069867e054410d8068850f059c1a782e700922b3432187bb0f8a24ec3c2867f06b62794745427985a2201213ac2e906a909be277867e84d320e4412888704b21afa02fc65d00be189c14381fb066d099e23b8b1a824304842a042658baa33c40c6828c84c30664316406780ce0a6414441b98aa608d42be857f0c7e0ffc0dc838c84ab11dc3de87bb0f8a03d449f876f127635243c2856d094213cc39789bd076e0e22128c1cb02d2055c012403988ee24fc3b784a3007228820e5c14d039509263828157029a35c2123c3c111c908ee23b8e72846f11dc3ff423381d2073210ec25d051d035e12d8bc701ae1c2410e86ca844b089411741a5961e17ec0d280570af908c60b98cd6845319fc33d835b0baa0a42112cbe30f4e18fa110c559081e16a2099c13302d6083610680ef1b3503262cd81ef05f101a60948069019106be3f58a7f1089068e0d788b6815b068c05640cf8c6a0c0427a4021804600843b388b90aa60cfc067421b82a219d409487670b9603a40da84590272190424c4215867209b414b829305ce34341a142138c76156c2ac867c841b03a41058b4d02c1076e0ed867e841704e42ac85a8826b04d41da8154826b18ec2ac81610641033e0e381331aee05ac0648135019d05560f58e230c8205544e3404f98f6154c15785a9028e04e4099864100662b6c0274201919208ca0fec5df072d07c643e8acf072e19ea0e3c5530bfa071a0f6cacf1801079649d84d3159e22aa0eec67b11d614f20edc36706d23002067c03303da033a0eac14b02ae01b20e9c4771432190a036c0e9039a046c096806d027205aa0e8c65f0b761ac20e7c7bb127604ea0e5c1330191071e0a385a8836b03a40b541b188fa19ec3978ce719522f9c49041a9859a20120d3c2cf0ffa1fd453287f6833b06ac63e414982ae053401241458292051401941978ce219bc0a6894a83230324716816a82ef2dc43f8400d837206d42d585b1001a172c22c8176807b1a5c01e8190832b0b3c4208c050ff5062e0a380c88003097400041898c6a13ca021c2af0085037e34c80de82fb13c428e417789e2106a0bac4f10a6505ae284885682d3141442b4161940e215a0afc4fb10ad0576286885682b7144442b41578a2a215a0aac4ff10ad03a6074885681df03bc42b41518a1e215a0a6c51310ad05262948856828f105c42b41458a4a215a09cc41910ad04ce2088856825b37b442b41298916215a092c555001a0ff4609412382a2250208fc2c3032d04662aa81c6822b19a4096410d85f63922084c2dd0af503ee0be807481ef086c04840f387d20242078c3771a9503b616b82a081d715640f240e18aaa371206fc34f0999034e6518afe81a31a6425540cf8aa6) (q (ReplayFast.packedGroup 6 0x9c00782670006031c01c887b107e20ac437864504b21ef43dd894f02461d9402f893f11a2054c6168c0305f60cca01cc00f00161ee401c400f801607fc3528015002e171457a88408007003c0fc800f0f72003c4bd8069007a015c00a80651a9e06a4001881510a210ec43784770c8a1ef449f87151702307c584823b11a62b645fe40038c16000c023884280d3015c007897b004e01943dc805f90c200e600a80171032211442181a9007100560078015004e218201cc64712c203d449e87bd0f761cbc01c81650dde079200ac00f12f607e402f80570c16019400a885280cb003c00fc6a5003d017e00780650baa017a032c5c500ca094c352862b089e303c6ca863b0ab6291c078835103e5019616d833f06de27da02fca6300af1efc0074049801a0d3c05c4015818e005200fc1970ba226e40a48a02802303a44e3400f810a0036005804900221a6446c80df0096015c0be811304ea003c33c8519069e007c0eb82bd022e37e448b85b3001a19243de87bb0f16234402f82570c66377c0b6856280bf1dcc2f088648093004400580df11b2012c173804902fa004400588d90d32245c17380d306fa0dfc0198375069e0d5c08b863b1d822d24138868a8093245c46c80d10229003e10780108017003c024801100162a1434c837b0d1a11842ea881b035219e41ea8af717d2104c28c81090c921f0c3cc805f03521524678818d0576214c42a82571b31017e4338a1d0fe901260088d25001500361318c970d32012c2fd855316d200346d98032801f0044005869905b60dec542868d08c20f545f48271172a104c09780d3056a33441d58c2b0b5e10bc4a5400b9036031c005883904b2003c443854900221a6433c8af70bb61464452400b80ae003c06380110c8a1ef43e187bb0f8a1e6445d8785018e206c34c804b0cf2176c28c8211157a002c49f8ba5046e048c02f8833009220da02fc329174a39cc090854115122dec07383271091003e0088263001e325c34c85fb0aa608445b4803308ba06945a4405795ee004202ac057046a1632008c01110c1012632187bb11a21ef43c58d89127e1b843e287851d5d011e12a86428023216c023804900221e746fc826b069e01e436088b90ece01546868023030607642178aac8047343475981870ab2008c2d7817d027101561a7801100f222e43ce8df901da06043218eb30f7625f411040498022011c3ce834f00920154169826b02ce190c15987bb0a4e24ec0b189c917190156169826b00aa36ec0958e611b4d01562a98d0d076a068c083404780be00440238055002e07a405286430f7624ec46888530cfe0d6c0ce808715a6215202ac01100be015442040478022017c02a86430f7624ec33f835b00ca005c0b38cdd0356067431e852f058e36e4023822f04720f1456680c280cb190c3dd893b0cfe00444c687c50f0a0a6c3978e950e75015614d82fb18ca015453186430bbe17744af87bb0e7623440938b7110a9015619f836f0e7e09cc5768665186a07bc065805480bf190c008804900bb005c010405581de03a40b0812d006622e401285590b5211840e540218f7624ec14d80208093004432187bb127607a412582db015a154c59981ab0cf619fc2ea835b0b0a33740ce88a71aca2a3a023c63d0aa60892008c82f0022011c321401b85d20d3c6ea807d04f6084c0b3801b18e61f3c68680571b0217342d78235114d011e3dd893b13d2210200dc84702ce0bb402440118022216a00ac2550c8d004600a80470022031c32187bb1276006a008c04705f6005432287bb1276006c008864500631eec49d8021840e19fa00dcb5f1a1a27240184011802a011c17d80b50036015402e805f0c8a1ef43dd893b131a21f456780110da622ac26a87330041017e45c855319f2071c0a681550049017619f81d480431c5449f8259093e2f7c7398bad00be2f8200dc6450f76234449d82fb016a1c7c545805d0baa175c00d8011900e004440e401b8cfe0d6c38b833f017e08a40b780211171004632287bb127621f43e187030cba0964567817909361b4c45e81050e660cdc0fb801b0021011e19f80b3008e031c088826d0c86214c04187ba808f20bc32287bb01660bec00a805d10a60444023405187360514028405d8f7624ec04687bc808f234449d833f068e015405f822914ca1c5c45c86690043052c44b80e510aa0ecc0d84015802a00845aa8099004200540348b550c8a1ef43dd87c50f1624ec468878500ca20b43f4836306ca263436986d70e9a011c418805d101620cc291814314ca32a40df824680bb2d5432287bb127626341b283630dae1fa43de893b0ede24fc33f810d013e11dc0e98755019e128402e87750d65011e032802116aa19143dd893b002a20b44c6836506c622ac36987e90f8a1e1446887bd0f1601a41a78445011220cc0478151025219d43b385b30b9a01fc3e784bd074a0f5c08d85610192035431886331806022c023408f91a2050c23e8b71037e1d54045808f02a6032204fc39b0aa618fc02b8234811b2b3c0f886ef007101960108b550c8a1eec46888bb12760054034887d0cfe263456783611156200c3f58089108a2d6451f84c308fe12040324089951639242ea8057037101a65aa8b6f157a005c3de87bb103220b440187eb1a761c5449d88bb011a016c4c6887d0da6) (ReplayFast.packedGroup 6 0x120c00940518006222c32287bd0f1615245b98773109e096441e82db06de1d6c47e87a113120634054879300661754017c0eb07ae0a7c45140118006226432287c30f321eec49d8cf7137a234445d87bd0c1621e433f802f08fe12040088051107a2b3c45784c3127101463dd893b05360592008c6450f861e643dd893b19ee15244de87bd0e2a1e2c1b28bdd0d5e05cc4fa856508520042017c5490ee62e0412f802e808f000c44c8005111619143e187990f7624ec67b854911a21ef43b787150f1620a4007849d199e03cc00b8de9126a16cc21485d90c6a096412e825f107a00bc2448047003e355c0ae8132808f10a42ec863509e60edc003402f8006226443c802f19ce2f12021c2690b6a0a0201ec5c10cc207ec2b140138e2a1e2c2a486b70dae1e6c10e87731b2e2f1c0b986bb121d004635b86d70f3608746cb85c2801b09644e0810505090016006803d0022001440d804b0c8a1ef43dd87c512ee1dbc60288bb11a21e145c28b13004e212c32f85b30b7e31ec03b86c703922ccc20486ed16c620e427b818910ea0484009403d8022001440d804b0c8a1ef43dd89770ede30144688b851626009c4258c4b0cbe1b1c4ba85b30aa617ec376832500ee31ec1578043039210244d48b63038613dc43a811d00272fbc06e4011800600140138890800b0014006ca7b00350016430800d000a004c00880470c8e1ef43dd87c5132e25dc602893b0f0a2b445c2803c808f191c3de89770cbe094c2c485b30856071c23787aa8023000c002800d001e2244005883d00a2191c3dd893b000627a442780470022056c58c40518006002c41e8589001e191c52287bb109e24ec45d88d10cf6175402880470b8e2c6456d815b029601b2028c00310f220f43fd80f703662d62006c003002615a40068891101e013632281790f7a1f0c3dd87c512ee1c0c49d8785170a312c58982190099003600b80050026015432387bd12ee003432f4011808e01442e38b1906e207bc008400d801e04a42d985c10b7e154c2f480470416191431f87bd0f861eec3e2852f19a61c0c49d88bb0f0a00340f6882c80ab000c00b800f000a04a40098813109e19143de878b00aa03cc2b3863307ae126c02380591632056c25e405580060124427404d8d9e1e8c01cc28b1801001600280390142224a01cc6470036004c3de8977170a2c4c3e287850f7624ec6028005007200f64258b331896076c41c403984a616243e287850f7624ec3de89770cbe16cc0ee400590c20014534801a800b004c2b4800f093a191401c87bd0f861eec3e289770e0624ec45d8785007a17042df8b13001a1ac40028801159e2ffa002c5c10c8a1ef44bb8b130b7e1b3c38882430d961d1437f87bb12761f0c381878b02f200140de8acf031e2f1c6a4403d800619143de878b0e2a1eec49d8569199e20f412c8acf002e176421487311a9100160bc8219048606f40d080050a9a08b201cc05d0c89004e001882914f6004a00ac44d142d004e4128013000629a441440138006005412985890026205c41588290b6616fc3d584650c8a25d43dd87c512761e144f48543020630ea00ac0030c8a1ef44bb88290cbe000c3228997105216fc4ba80170e19004e001882914f6209400580030c8a1ef44bb88251052353c32f8003105216cc2a985e9008629e469c400f810a000c00980fb002600e4026801b002a003c0634039800615a401c881d10da00f4001803910da004c53d88688073004c026801b0072031c0d48b33009f2a544204015802a013201cc013007201360018829152e209201ec2cd05862a54655401380260212005c2db0015004e429803d018e0af440d81a90036002c007c2cf001e190c3de8c05108231943f6400b8016004c0d5809d06f20b1a01ec81b0073006c00ac6470f7a24fc38a8977170a00e401e80150c8d00e632387bd0c6618d401c403d8c62153401e40498b66011e2f4804e807b152c3ff806680731e2c49f8977093e1dcc5c28b1304be2ff414184a4803b11fc240801d0d8e1d1c35583e10461008e32187c30f321eec49d8cf7137a1ef44bb8b8511a21c545d68b8119ce096412f8bc50c96132409b86e902f20b34030401f81d22c64106400f803621642a486430f7a003c5c0847510a9006e001885e802b1ef424f800f8c861ef44bb8b850f161aa473e86c716d62eb412f8bfd1942335a006c11f04fa2002005c2530b12283a001c0030016003c4bd800d00360054038401b92f6006a00ac00b001e007c4bd800d10c204444208003012e27a43ee8723002a02c41b0809b01560b14470807b055a015200fc97b0091003e001800b001e01d43df834f0172007c4208097002a026c04a8861004600f405889e90fba1f843b189cf0f0a011c05a87f30292128c2a081f502023abc01c807a808f026c04b8071013e0f3403d403d869e1efc05c8861002a025404d80970c6211d403d803900de175c1a68bc88073005404f402388ee286c4f487db0fbe1dbc3d4806309ea036c06c8be1182e07f40df860f047e08f200fc00b002a09b400f8249015e0204334814902ae0ba45af8183004627f200fc00b04da003c3df834f0172218403a847701061d7c477834f0f7e02e4430807504da08544fe80d505d22884026876f06b62f62007c00b03f20032005c057001625ec005801f0016))) (q (q (ReplayFast.packedGroup 6 0x2c0638000801f299c420400b85e6001c005881b06f6079c009827311fa2e445638e6704e200cc349800f0ab21e4400c4013809e006a005c861016a190c3dd893b0276006a003c0270056218400f8029018e002c4028073059601c40098569001e00944208c65000e01ea015c029003e031c00581a9103500a601380850c1600a441588230022190c3de87c30f761f144cb879912761e140154029803e031c430801b0c861ef460280210c850076063829b152a214401886428007000c4f7401980322d12003c0290c16197c3e5893b0cfe1c5c1ad8791000e11f400e40298ad2182c00985b30092154c2f4847d0b52102427987770ede1d744e787db0faa1cbc33d8b130d921e7c5f385e4804b21840398013083e005c0058096804709cc1c580f113e1007e0008084803b1d044668d488007000c0ca401980061ed2009c003012100460018828801b000c3fd40078072007c56d89c7063a07ac46480250272056c0b54001800600140088001111629ec01388868003000c0098023112219143de878b0f7623444bb85490022206c025800f093a00042548b71161611f448f808707e21dcc5c0809304b609642db884f107a001c1c58cce8003000c24e804b0c8a1ef43c588911b121cb438a854900520064006884f04b628943b981c50002035a006c0030096006432287bd0f8a1e143e187990ede1c542a4801d107a09640068773038a05cc5e38753005a246c07f81030a7e13da016c019020203f42a186f509ed00a600186450f7a1e2c4488d890f861e643d4854900961274014825b0ee6121401784690b6e085c016402f8c8a1ef412d81c50a921dcc3c58d890e5a1b2c06b874502e608b2014c003109e1e2c6c485490096007441e825901ce1dcc242802908d216dc016ca3302e20904308402984b2152436586cf178e1c2c0b98260803b176c00e839f0089008e00280130022206c02586450f7a25dc58985490f1600f460287bb11761f0c3cc82770cbe1ecc71f86630d961b3c01f83250e1621d400e8043107218d45e3817303322bbc15181590446078a00ec27304ca042a009c0270023000c00280110026222c53d88868027000c0088861000a287c007849d00263b7454540138006218432287bb12761f0c3cc85490f7a25dc73f8c05170a2c4c2c98193159e087c00984a9003a008a009c6450f8a1e14632814108f50046002800f0022004c2a486450f7a1e2c4bb803d006a00bc5898277005221ec36787a30d9619143dd88d10f861e643de85490c16127400e8773123a014c10e402984ee19143de89771626301442885490f1600f43dd88bb0f861e643818489007600a401b8815008200b441f40419622066c06040378a9205e464240298a9219143de878b12ee00f458982770d9e1e8c39e870b0d961b1c60285490c8a1ef43b9848909821b8c42887bb11761f0c3cc87150f16182c24e81e3006e2054016883f00520d6c32082a3144e11040cc80410bce2be4359402980520db41518a27033201045e386b3003e00e41d9820080531d342a4860b0052179c2b583bf07e900b61b7838b0152366c016403b84b220fc1b782570c8a1f0c3cc87030a921b2c36786b1043a1e8c1d98b3f102a05e464283b30c8a1f0c3cc803b11560fbc49c89b1031a175415d8add014d00ee305811d0052366c2f38add0182029c63040378c6a126c01b806a805f19143de878b0a9225dc01e8c050f7624ec3e1879919ee2c4c0c98acf005d00e60ae85c7026500be3dd893b02ca19fa016c2db005a1d6c0178032806f05e4328893500b60ee43554035802219144cb8131105500ae2a489bd1cfe1e2c4bb803d15a20822009c011000a22344a6800f093a00144118013005625dc6258b8516261b1c37686b10f3e1ad460288490ede1c54260860b0c8a1eec3e2893b11761bac01a880d006e00e408f883705b60dbc632875b0fea0e2c1d98087090e00ec55180bd064a04fc738403992ee2e146258b130d621e7c32287bb12760a2c4bb8b8518962c4c32287c50f0a1eec49d8c00806f19143dd893b1516121439785e50896124401b40358c8a1f143c287bb12761f0c3818179043200e2015c00f093a001441180130912182c32287bd0f7625dc602893b18962c4c5c288490d621b1c365879f009a203401580470ee6151c60b801f15161c5c2ea8035027216c406281ef0289011e12c821d106e0ecc16d836f0eb500ae49d828b1a91004e43986470f7a1eec4cb897712762b446258b850e5e004c32387bd132e2b444bb8b85189618c400e401391a224ec67382028023000c3058005001e1274414888b113219143de87c30f761e2c3cc893b117626f467b80470022130424480510c6a00ac0098055107a2b3c366801f00ae34cc1dc84870076010448d8a27064a0d6c0e6831f006a07bc09c81450189015e32287bb12761f0c3cc89bd19ee18d456786b70f361ef43c587151b2e1f143c280bb0b85015616d804586162622009c6450f7a1f0c3cc87bb127633dc4de87c50f0a3a54009402b800619143dd893b109e00ac714867e8057000c44586450f7624ec3e18799137a33dc1b2802b0e161b343de878b0e2a122402886351b2e13040dd87c50dd61cb4305849d0536004c5f6813703c20fb41df8a59090e1fec01d804500822a8c05e8309064a04fc1ad8e708027) (ReplayFast.packedGroup 3 0x2d6400a867a801f003c00b8001018e06a47428278801f0024000824b018d003643e8acf0e562c4c4c681d111550026004800f002200341678000801f002400781850001003e004800f04f20002007c00f1036012c004800700020b3c3fb80190c861ef43dd87c5132e2b4435c88d10f0a16f40ef81768033206c004800305b623f41bd802316c636b2007c00710c209140038009034e002e430864714ce0082004c00b001200440d480008013002c00780090001003e0058019001e0dec16e8c6504e6347405b8ac7036e09c456e400f8016206c0d4800e8033002c0038861002606a4122401390c2191c05a81ce8017)) (q (ReplayFast.packedGroup 2 0x2400281a91666000a000c0090002001e063800480030024003881b06f60ac400081a9035633740ce8dd70c7636940e08ec4800f206c00380c7001206a4599801c800f206c00780090026002c32387bb12761ef44bb88610ad2001c006882e800f001c32387bb11a222ec49d88390fee21d412c8c25159e) (ReplayFast.packedGroup 1 0x850002168400d4001804e006c321899710c204c413f80850036002400380011036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438119 : (runProg 6 (evenMask 217) (s2438119,get4 s2438119 0) p2438119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h36 h44 h46 h47 h48 h52 h58 h59 h61 h64 h96 h100 h114 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u50 := (R (R (R Z4106 u36 36) u100 100) u114 114)
  have good : Claims4 f s2438119 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4033,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1089 70),(R (R Z1794 u67 67) u100 100),(R u117 Z2846 117)⟩,⟨⟨(R Z468 u66 66),Z4137,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1274,(R u57 Z2080 57),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨(R u6 Z644 6),Z1440,Z2317,Z3509⟩,⟨Z873,Z1571,Z2643,Z3759⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4054,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1129 7),(R u6 Z1912 6),Z2898⟩,⟨Z506,Z1336,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3301⟩,⟨(R u7 Z694 7),(R Z1479 u125 125),(R Z2379 u112 112),Z3574⟩,⟨(R Z924 u3 3),(R u96 Z1628 96),(R u117 Z2738 117),Z3823⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z4078 u36 36) u100 100),(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1184 u8 8) u32 32),Z1958,Z3052⟩,⟨Z556,Z1378,Z2170,Z3339⟩,⟨(R u48 Z746 48),Z1512,(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3620⟩,⟨(R Z977 u52 52),(R u1 Z1656 1),(R u50 Z2771 50),Z3861⟩⟩,⟨⟨⟨Z433,(R (R Z4112 u36 36) u100 100),Z433,Z433⟩,(R u57 Z1229 57),(R u71 Z2004 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z609,Z1409,(R Z2222 u123 123),Z3413⟩,⟨(R u65 Z830 65),Z1547,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3708⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z1715 u2 2) u36 36),Z2823,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1097 70),Z1852,Z2857⟩,⟨⟨Z477,Z4155,Z477,Z477⟩,(R Z1293 u58 58),(R u121 Z2093 121),Z3247⟩,⟨(R u70 Z664 70),(R Z1454 u61 61),(R Z2327 u125 125),Z3521⟩,⟨(R (R Z895 u66 66) u114 114),Z1578,Z2680,Z3775⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4061,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1144 71),(R u6 Z1924 6),Z2908⟩,⟨Z519,(R Z1347 u59 59),(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z3311 u112 112)⟩,⟨(R u71 Z714 71),Z1487,Z2421,Z3579⟩,⟨Z931,(R u96 Z1635 96),(R (R u117 Z2747 117) u125 125),Z3829⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4084,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1196,(R u7 Z1971 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨Z563,Z1385,(R (R Z2194 u44 44) u59 59),Z3373⟩,⟨(R u96 Z771 96),Z1517,(R u57 (R u50 Z2490 50) 57),Z3642⟩,⟨Z986,(R u65 Z1676 65),(R u117 Z2783 117),Z3868⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4119,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1235 57),(R u48 Z2025 48),Z3198⟩,⟨Z616,(R u96 Z1413 96),Z2265,Z3427⟩,⟨(R u65 Z837 65),Z1553,Z2594,Z3716⟩,⟨(R u117 Z1037 117),(R (R Z1744 u66 66) u114 114),(R u117 Z2833 117),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z4045,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u70 Z1103 70),(R u117 Z1886 117),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z484,Z4163,Z484,Z484⟩,(R Z1317 u122 122),(R u121 Z2102 121),(R Z3261 u125 125)⟩,⟨(R u70 Z673 70),Z1460,Z2362,Z3550⟩,⟨Z902,(R u96 Z1615 96),(R (R Z2696 u100 100) u114 114),Z3783⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4066,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),(R u70 Z1941 70),(R u57 Z2926 57)⟩,⟨(R Z525 u67 67),Z1365,Z2156,Z3320⟩,⟨(R u71 Z723 71),Z1499,Z2427,Z3596⟩,⟨Z939,(R u96 Z1639 96),(R (R u117 Z2752 117) u125 125),Z3837⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4089,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u96 Z1204 96),(R u71 Z1991 71),Z3098⟩,⟨Z578,Z1395,Z2201,Z3380⟩,⟨(R u1 Z795 1),(R u96 Z1522 96),(R u57 Z2503 57),Z3663⟩,⟨Z998,(R u65 Z1684 65),Z2794,Z3876⟩⟩,⟨⟨⟨Z451,Z4123,Z451,Z451⟩,(R u121 Z1252 121),(R (R (R Z2063 u72 72) u100 100) u112 112),(R (R Z3206 u122 122) u125 125)⟩,⟨Z625,Z1417,Z2276,Z3445⟩,⟨(R u50 Z849 50),(R u96 Z1562 96),Z2623,Z3724⟩,⟨(R u117 Z1048 117),Z1760,Z2837,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4049,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1118 7),(R u117 Z1895 117),Z2890⟩,⟨⟨(R Z495 u3 3),Z4167,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1321 u122 122),(R u121 Z2109 121),(R u96 Z3294 96)⟩,⟨(R u70 Z679 70),Z1471,Z2374,Z3568⟩,⟨Z913,(R u96 Z1623 96),(R u117 Z2729 117),Z3789⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4073,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1158,(R u70 Z1949 70),(R u121 Z2942 121)⟩,⟨Z529,(R Z1373 u123 123),(R Z2166 u122 122),Z3331⟩,⟨(R u71 Z730 71),(R u96 Z1508 96),(R Z2432 u112 112),Z3606⟩,⟨(R Z950 u67 67),(R u1 Z1649 1),(R u50 Z2766 50),Z3854⟩⟩,⟨⟨⟨Z421,(R (R Z4107 u36 36) u100 100),Z421,Z421⟩,(R u57 Z1220 57),(R u71 Z1999 71),(R (R Z3102 u122 122) u123 123)⟩,⟨Z596,Z1405,(R Z2217 u123 123),Z3386⟩,⟨Z814,Z1532,(R u121 (R u117 Z2531 117) 121),Z3690⟩,⟨Z1002,Z1698,Z2812,Z3881⟩⟩,⟨⟨⟨Z459,Z4130,Z459,Z459⟩,(R u121 Z1260 121),(R u57 Z2072 57),Z3211⟩,⟨Z633,Z1421,(R (R Z2302 u47 47) u61 61),Z3479⟩,⟨(R u50 Z860 50),(R u96 Z1566 96),Z2630,Z3739⟩,⟨(R u6 Z1073 6),Z1783,Z2841,Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4034,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1091 70),(R (R Z1795 u67 67) u100 100),(R u117 Z2847 117)⟩,⟨⟨(R Z469 u66 66),Z4138,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1277,(R u57 Z2081 57),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨(R u6 Z647 6),(R Z1450 u61 61),(R Z2323 u125 125),Z3512⟩,⟨Z876,Z1573,(R Z2644 u123 123),Z3760⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4057,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1130 7),(R u6 Z1915 6),Z2901⟩,⟨Z507,(R Z1344 u59 59),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u96 Z3303 96)⟩,⟨(R u7 Z697 7),(R Z1480 u125 125),(R Z2381 u112 112),Z3575⟩,⟨Z926,(R u96 Z1629 96),(R u117 Z2739 117),Z3824⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4079,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1187 u8 8) u32 32),(R u7 Z1962 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨Z557,Z1379,Z2185,Z3341⟩,⟨(R u48 Z752 48),Z1513,(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3632⟩,⟨Z978,(R u1 Z1659 1),(R Z2777 u53 53),Z3862⟩⟩,⟨⟨⟨Z434,Z4113,Z434,Z434⟩,(R u57 Z1231 57),Z2005,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z610,Z1410,Z2252,Z3415⟩,⟨(R u65 Z832 65),Z1549,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3710⟩,⟨(R (R Z1028 u5 5) u53 53),Z1724,Z2824,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1099 70),(R (R Z1875 u5 5) u53 53),Z2859⟩,⟨⟨Z478,Z4156,Z478,Z478⟩,(R Z1294 u58 58),(R u121 Z2096 121),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u70 Z667 70),Z1456,(R Z2328 u125 125),Z3524⟩,⟨(R (R Z896 u66 66) u114 114),Z1579,Z2682,Z3776⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4062,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1146 71),(R u70 Z1935 70),Z2909⟩,⟨(R Z521 u67 67),(R Z1348 u59 59),Z2147,Z3317⟩,⟨(R u71 Z717 71),Z1488,Z2422,Z3589⟩,⟨Z933,(R u96 Z1636 96),(R (R u117 Z2748 117) u125 125),Z3830⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4086,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u96 Z1198 96),(R u7 Z1974 7),Z3095⟩,⟨Z574,Z1389,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3375⟩,⟨(R u96 Z777 96),(R u96 Z1518 96),(R u57 (R u50 Z2496 50) 57),Z3644⟩,⟨Z989,(R u65 Z1679 65),(R u117 Z2787 117),Z3873⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4120,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 Z1246 121),(R (R Z2034 u8 8) u36 36),Z3200⟩,⟨Z618,(R u96 Z1414 96),(R (R Z2271 u100 100) u112 112),Z3437⟩,⟨Z840,(R Z1555 u32 32),(R (R Z2615 u52 52) u59 59),Z3718⟩,⟨(R u117 Z1039 117),(R (R (R Z1745 u66 66) u100 100) u114 114),(R u117 Z2834 117),Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4046,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,Z1105,Z1889,Z2886⟩,⟨⟨Z487,Z4164,Z487,Z487⟩,(R Z1318 u122 122),(R u121 Z2104 121),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u70 Z674 70),Z1465,Z2363,Z3563⟩,⟨Z905,(R u96 Z1617 96),(R (R Z2697 u100 100) u114 114),Z3784⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4067,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1153 71),(R u70 Z1944 70),(R u57 Z2927 57)⟩,⟨(R Z526 u67 67),(R Z1370 u123 123),Z2158,Z3321⟩,⟨(R u71 Z726 71),Z1500,(R Z2429 u112 112),Z3598⟩,⟨Z942,Z1640,Z2753,Z3839⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z4102 u36 36) u100 100),(R u65 Z409 65),(R u65 Z409 65)⟩,(R u96 Z1207 96),(R u71 Z1993 71),(R (R Z3099 u122 122) u123 123)⟩,⟨Z579,(R u96 Z1402 96),Z2203,Z3382⟩,⟨(R u1 Z802 1),(R u96 Z1523 96),(R u121 (R u117 Z2525 117) 121),Z3665⟩,⟨Z999,(R u65 Z1685 65),(R Z2805 u114 114),Z3877⟩⟩,⟨⟨⟨Z453,Z4126,Z453,Z453⟩,(R u121 Z1255 121),Z2064,(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z627 u69 69),(R u96 Z1418 96),(R (R (R Z2297 u46 46) u47 47) u61 61),Z3469⟩,⟨(R u50 Z854 50),(R u96 Z1563 96),Z2624,Z3733⟩,⟨(R Z1051 u69 69),Z1763,Z2838,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R (R Z4051 u36 36) u100 100),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1120 7),(R Z1900 u69 69),Z2892⟩,⟨(R Z496 u3 3),Z1322,Z2112,Z3295⟩,⟨Z682,(R Z1476 u125 125),(R Z2376 u112 112),Z3569⟩,⟨Z916,(R u96 Z1624 96),(R u117 Z2730 117),Z3817⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4074,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1163,(R u70 Z1950 70),(R u121 Z2943 121)⟩,⟨Z533,(R Z1374 u123 123),(R Z2167 u122 122),Z3333⟩,⟨(R u71 Z732 71),(R u96 Z1509 96),(R Z2433 u112 112),Z3610⟩,⟨Z951,(R u1 Z1650 1),Z2767,Z3858⟩⟩,⟨⟨⟨Z424,(R (R Z4109 u36 36) u100 100),Z424,Z424⟩,(R u57 Z1223 57),(R u71 Z2000 71),(R Z3104 u122 122)⟩,⟨Z599,(R u96 Z1406 96),(R Z2219 u123 123),Z3388⟩,⟨(R u65 Z821 65),Z1534,(R u121 (R u117 Z2532 117) 121),Z3696⟩,⟨Z1003,(R u50 Z1699 50),Z2813,Z3882⟩⟩,⟨⟨⟨Z460,Z4131,Z460,Z460⟩,(R u121 Z1261 121),(R u57 Z2074 57),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R u6 Z635 6),Z1428,Z2304,Z3491⟩,⟨(R u50 Z863 50),(R u96 Z1567 96),Z2639,Z3741⟩,⟨(R u6 Z1074 6),Z1784,(R u117 Z2843 117),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4036 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1093 70),(R (R Z1796 u67 67) u100 100),Z2849⟩,⟨⟨(R Z472 u66 66),Z4139,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1291 u58 58),(R u57 Z2083 57),Z3245⟩,⟨(R u6 Z650 6),(R Z1451 u61 61),(R Z2325 u125 125),Z3515⟩,⟨Z882,Z1575,(R Z2646 u123 123),Z3762⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4059,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1139 71),(R u6 Z1918 6),Z2906⟩,⟨Z510,(R Z1345 u59 59),(R (R Z2141 u44 44) u58 58),(R u96 Z3305 96)⟩,⟨(R u7 Z700 7),Z1481,Z2419,Z3577⟩,⟨Z928,(R u96 Z1632 96),(R u117 Z2742 117),Z3827⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4080,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1190,(R u7 Z1965 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨Z560,Z1383,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3351⟩,⟨(R (R Z760 u8 8) u32 32),Z1514,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3635⟩,⟨Z981,(R u65 Z1670 65),(R u117 Z2781 117),Z3863⟩⟩,⟨⟨⟨Z437,Z4114,Z437,Z437⟩,(R u57 Z1232 57),Z2011,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨Z612,Z1411,Z2253,Z3422⟩,⟨(R u65 Z834 65),Z1550,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3713⟩,⟨(R u117 Z1034 117),(R (R (R Z1742 u66 66) u100 100) u114 114),(R Z2829 u53 53),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4042,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1100 70),(R u117 Z1881 117),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z480,Z4157,Z480,Z480⟩,(R Z1295 u58 58),(R u121 Z2098 121),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u70 Z668 70),Z1457,Z2360,Z3545⟩,⟨Z898,Z1586,Z2691,Z3778⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4063,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),(R u70 Z1938 70),Z2910⟩,⟨(R Z522 u67 67),Z1356,Z2150,Z3318⟩,⟨(R u71 Z720 71),Z1490,Z2424,Z3591⟩,⟨Z935,(R u96 Z1637 96),(R (R u117 Z2750 117) u125 125),Z3833⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4087,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u96 Z1200 96),(R u7 Z1977 7),Z3096⟩,⟨Z576,Z1390,Z2198,Z3376⟩,⟨(R (R Z787 u72 72) u112 112),(R u96 Z1519 96),(R u57 (R u50 Z2497 50) 57),Z3645⟩,⟨Z990,(R u65 Z1681 65),(R u117 Z2788 117),Z3874⟩⟩,⟨⟨⟨Z448,Z4121,Z448,Z448⟩,(R u121 Z1249 121),Z2040,Z3204⟩,⟨Z619,Z1415,(R (R Z2274 u100 100) u112 112),Z3441⟩,⟨Z845,(R Z1558 u32 32),(R (R Z2616 u52 52) u59 59),Z3719⟩,⟨(R u117 Z1043 117),Z1746,(R u117 Z2835 117),(R (R Z4020 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4047,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,Z1110,(R u117 Z1890 117),Z2887⟩,⟨⟨Z490,Z4165,Z490,Z490⟩,(R Z1319 u122 122),(R u121 Z2106 121),Z3291⟩,⟨(R u70 Z676 70),Z1466,Z2365,Z3564⟩,⟨Z907,(R u96 Z1620 96),(R (R Z2699 u100 100) u114 114),Z3786⟩⟩,⟨⟨⟨Z368,Z4068,Z368,Z368⟩,(R u71 Z1155 71),(R u70 Z1946 70),(R u57 Z2928 57)⟩,⟨Z527,(R Z1371 u123 123),Z2161,Z3327⟩,⟨(R u71 Z727 71),(R Z1502 u32 32),(R Z2430 u112 112),Z3602⟩,⟨(R Z945 u67 67),(R u1 Z1644 1),(R u50 Z2764 50),Z3840⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z4103 u36 36) u100 100),(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1212 u72 72),(R u71 Z1994 71),(R (R Z3100 u122 122) u123 123)⟩,⟨Z580,Z1403,Z2205,Z3384⟩,⟨(R u1 Z804 1),Z1525,(R u121 Z2528 121),Z3666⟩,⟨Z1000,Z1687,Z2806,Z3878⟩⟩,⟨⟨⟨Z454,Z4128,Z454,Z454⟩,(R u121 Z1257 121),(R u57 Z2067 57),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z628 u69 69),(R u96 Z1419 96),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3472⟩,⟨Z856,(R u96 Z1564 96),Z2626,Z3735⟩,⟨Z1057,(R (R Z1768 u3 3) u36 36),Z2839,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4052,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1124 7),Z1905,Z2896⟩,⟨Z503,Z1328,Z2117,(R u96 Z3297 96)⟩,⟨Z686,(R Z1477 u125 125),(R Z2377 u112 112),Z3570⟩,⟨(R Z919 u3 3),(R u96 Z1625 96),(R u117 Z2733 117),Z3818⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4075,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1170,(R u70 Z1951 70),(R u121 Z2944 121)⟩,⟨(R Z550 u44 44),Z1375,(R Z2168 u122 122),Z3335⟩,⟨Z735,(R u96 Z1510 96),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3611⟩,⟨(R Z973 u52 52),(R u1 Z1653 1),Z2768,Z3859⟩⟩,⟨⟨⟨Z425,(R (R Z4110 u36 36) u100 100),Z425,Z425⟩,(R u57 Z1225 57),(R u71 Z2002 71),Z3158⟩,⟨(R Z601 u5 5),(R u96 Z1407 96),(R Z2220 u123 123),Z3390⟩,⟨(R u65 Z824 65),Z1545,(R u50 Z2547 50),Z3703⟩,⟨Z1004,(R u50 Z1701 50),Z2814,Z3883⟩⟩,⟨⟨⟨Z463,Z4134,Z463,Z463⟩,Z1263,(R u57 Z2076 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z638 6),Z1431,Z2306,Z3501⟩,⟨(R Z866 u2 2),(R u96 Z1569 96),(R Z2641 u123 123),Z3756⟩,⟨(R u6 Z1077 6),Z1786,(R u117 Z2844 117),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4037,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1095 70),(R (R Z1797 u67 67) u100 100),Z2850⟩,⟨⟨Z474,Z4154,Z474,Z474⟩,(R Z1292 u58 58),Z2086,Z3246⟩,⟨(R u70 Z661 70),(R Z1453 u61 61),(R Z2326 u125 125),Z3519⟩,⟨(R (R Z894 u66 66) u114 114),Z1576,Z2678,Z3763⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4060,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1142 71),(R u6 Z1921 6),Z2907⟩,⟨Z516,(R Z1346 u59 59),(R (R Z2142 u46 46) u58 58),(R u96 Z3308 96)⟩,⟨(R u7 Z703 7),Z1486,Z2420,Z3578⟩,⟨Z929,(R u96 Z1634 96),(R u117 Z2745 117),Z3828⟩⟩,⟨⟨⟨Z391,Z4081,Z391,Z391⟩,(R u96 Z1194 96),(R u7 Z1968 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z562,Z1384,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3372⟩,⟨(R u96 Z768 96),Z1516,Z2488,Z3641⟩,⟨Z984,(R u65 Z1673 65),(R u117 Z2782 117),Z3866⟩⟩,⟨⟨⟨Z440,Z4117,Z440,Z440⟩,(R u57 Z1234 57),(R u48 Z2019 48),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨Z613,(R u96 Z1412 96),Z2259,Z3424⟩,⟨(R u65 Z835 65),Z1552,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3715⟩,⟨Z1035,(R (R (R Z1743 u66 66) u100 100) u114 114),(R Z2830 u53 53),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4044,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1102 70),(R u117 Z1884 117),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z481,Z4162,Z481,Z481⟩,Z1303,(R u121 Z2100 121),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u70 Z670 70),Z1459,Z2361,Z3546⟩,⟨Z900,(R u96 Z1614 96),(R (R Z2694 u100 100) u114 114),Z3780⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4065 u36 36) u100 100),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),(R u70 Z1940 70),Z2911⟩,⟨(R Z524 u67 67),Z1362,Z2154,Z3319⟩,⟨(R u71 Z721 71),Z1491,Z2425,Z3593⟩,⟨Z937,(R u96 Z1638 96),(R (R u117 Z2751 117) u125 125),Z3835⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4088,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1202,(R u71 Z1988 71),Z3097⟩,⟨Z577,Z1391,Z2200,Z3378⟩,⟨Z792,(R u96 Z1520 96),(R u57 Z2502 57),Z3651⟩,⟨Z996,(R u65 Z1682 65),Z2793,Z3875⟩⟩,⟨⟨⟨Z450,Z4122,Z450,Z450⟩,(R u121 Z1251 121),(R (R (R Z2059 u72 72) u100 100) u112 112),(R (R Z3205 u122 122) u125 125)⟩,⟨Z622,Z1416,(R (R Z2275 u100 100) u112 112),Z3443⟩,⟨Z847,(R u96 Z1561 96),(R (R Z2618 u52 52) u59 59),Z3722⟩,⟨(R u117 Z1045 117),Z1758,(R u117 Z2836 117),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4048,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1116 7),(R u117 Z1892 117),Z2889⟩,⟨⟨Z493,Z4166,Z493,Z493⟩,(R Z1320 u122 122),(R u121 Z2107 121),Z3292⟩,⟨(R u70 Z677 70),Z1468,Z2372,Z3566⟩,⟨Z911,(R u96 Z1622 96),(R u117 Z2727 117),Z3787⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4071,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1156 71),(R u70 Z1947 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z528,(R Z1372 u123 123),(R Z2164 u122 122),Z3328⟩,⟨(R u71 Z729 71),(R Z1505 u32 32),(R Z2431 u112 112),Z3603⟩,⟨(R Z947 u67 67),(R u1 Z1647 1),(R u50 Z2765 50),Z3841⟩⟩,⟨⟨⟨Z417,(R (R Z4104 u36 36) u100 100),Z417,Z417⟩,Z1216,(R u71 Z1997 71),(R (R Z3101 u122 122) u123 123)⟩,⟨Z590,Z1404,Z2214,Z3385⟩,⟨(R u1 Z806 1),Z1526,(R u121 Z2529 121),Z3689⟩,⟨Z1001,Z1693,Z2811,Z3880⟩⟩,⟨⟨⟨Z457,Z4129,Z457,Z457⟩,(R u121 Z1258 121),(R u57 Z2070 57),(R Z3210 u122 122)⟩,⟨(R Z632 u69 69),(R u96 Z1420 96),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3477⟩,⟨(R u50 Z858 50),(R u96 Z1565 96),Z2627,Z3737⟩,⟨(R u6 Z1071 6),(R (R Z1769 u3 3) u36 36),Z2840,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4053,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1127 7),(R u6 Z1909 6),Z2897⟩,⟨Z504,Z1334,Z2126,(R u96 Z3299 96)⟩,⟨(R u7 Z691 7),(R Z1478 u125 125),(R Z2378 u112 112),Z3572⟩,⟨(R Z921 u3 3),(R u96 Z1626 96),(R u117 Z2736 117),Z3820⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4076,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1176,Z1952,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z554,Z1377,(R Z2169 u122 122),Z3337⟩,⟨Z739,(R u96 Z1511 96),(R u48 (R (R (R Z2457 u44 44) u46 46) u47 47) 48),Z3613⟩,⟨(R Z975 u52 52),(R u1 Z1655 1),(R u50 Z2770 50),Z3860⟩⟩,⟨⟨⟨Z431,(R (R Z4111 u36 36) u100 100),Z431,Z431⟩,(R u57 Z1226 57),(R u71 Z2003 71),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨(R Z602 u5 5),(R u96 Z1408 96),(R Z2221 u123 123),Z3403⟩,⟨(R u65 Z828 65),Z1546,(R u50 Z2551 50),Z3707⟩,⟨Z1009,(R u50 Z1710 50),Z2815,Z3884⟩⟩,⟨⟨⟨Z466,Z4136,Z466,Z466⟩,Z1269,(R u57 Z2078 57),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R u6 Z641 6),Z1434,Z2311,Z3505⟩,⟨Z872,(R u96 Z1570 96),(R Z2642 u123 123),Z3758⟩,⟨(R u70 Z1086 70),Z1789,(R u117 Z2845 117),Z4032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438119 ok2438119)
