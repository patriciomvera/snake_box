import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2471394 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 132507192074417) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 3187075) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 14564384969)) (node (node (lf 647199) (lf 17249067261) (lf 647199) (lf 647199)) (node (lf 128104447402149) (lf 15435874311) (lf 128104447402149) (lf 128104447402149)) (lf 8412670172895966150788) (lf 16980353181)) (node (node (lf 7822230218758660702340) (lf 3178789) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226795) (lf 109963242962996) (lf 12819226795) (lf 12819226795)) (lf 13758980291) (lf 1603340847750348836)) (node (node (lf 1286173) (lf 3391829) (lf 1286173) (lf 1286173)) (node (lf 170427658059798) (lf 17047715964) (lf 170427658059798) (lf 170427658059798)) (lf 6107603027) (lf 1941613))) (node (node (node (lf 1089541) (lf 811059) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 10200743941) (lf 55528894341157) (lf 55528894341157)) (lf 4228358177) (lf 9150562459341049888920)) (node (node (lf 663569) (lf 3293443) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 12482723857) (lf 1400875) (lf 1400875)) (lf 118211393151171) (lf 14967038111)) (node (node (lf 118208171532435) (lf 3195179) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030833321) (lf 131953878499386) (lf 132503030833321) (lf 132503030833321)) (lf 7315628109) (lf 1612349146651181094)) (node (node (lf 10805813397) (lf 3277149) (lf 10805813397) (lf 10805813397)) (lf 11584834534455803985946) (lf 14698569875) (lf 15906676909))) (node (node (node (lf 1368199) (lf 140754200363192) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 15301910628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97322144410151951708749891) (lf 122610245066955)) (node (node (lf 14161191059) (lf 3260685) (lf 14161191059) (lf 14161191059)) (node (lf 3288703013) (lf 16643981329) (lf 3288703013) (lf 3288703013)) (lf 12101424440460528091144) (lf 17248805081)) (node (node (lf 119307280507029) (lf 3522871) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550840499) (lf 126458065109076) (lf 12550840499) (lf 12550840499)) (lf 7449747535) (lf 128108608659625)) (node (node (lf 6375596055) (lf 3408231) (lf 6375596055) (lf 6375596055)) (lf 846779546229620890) (lf 121510330785941) (lf 16175194343))) (node (node (node (lf 368669) (lf 140754468831452) (lf 368669) (lf 368669)) (node (lf 127004935774371) (lf 11274616839) (lf 127004935774371) (lf 127004935774371)) (lf 55531042054213) (lf 68725718556701)) (node (node (lf 46732801187861) (lf 3375385) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707709976289488486564) (lf 136349643374616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128106595131529) (lf 1153043564894748832)) (node (node (lf 50031738740763) (lf 3227973) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447603) (lf 138553095848026) (lf 103916265447603) (lf 103916265447603)) (lf 16040714439) (lf 136904835670185)) (node (node (lf 2214846489) (lf 3457393) (lf 2214846489) (lf 2214846489)) (lf 8389107741) (lf 1540278906820018198) (lf 9372026984762097385646)))) (node (node (node (node (lf 548899) (lf 141303419347153) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 3416479) (lf 12013854883) (lf 12013854883)) (lf 516143) (lf 119311441666201)) (node (node (lf 1695889) (lf 141304224751857) (lf 1695889) (lf 1695889)) (node (lf 128105521160359) (lf 16643981319) (lf 128105521160359) (lf 128105521160359)) (lf 56629748359235) (lf 1826911)) (node (node (lf 1677910035) (lf 3162407) (lf 1677910035) (lf 1677910035)) (node (lf 16040583343) (lf 125356405981236) (lf 16040583343) (lf 16040583343)) (lf 14698537163) (lf 130307497435301)) (node (node (lf 6241361947) (lf 3539285) (lf 6241361947) (lf 6241361947)) (lf 136901614280873) (lf 5839151171) (lf 68727060930637))) (node (node (node (lf 565253) (lf 1720498) (lf 565253) (lf 565253)) (node (lf 88255274414894044227608580) (lf 12080685108) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 175926021685280) (lf 51133398278171)) (node (node (lf 1712273) (lf 3449251) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 14227767313) (lf 102815948431523) (lf 102815948431523)) (lf 7896134315035445444742) (lf 140202699612375)) (node (node (lf 963857191810515078) (lf 3211569) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1080961229026295952) (lf 116561655005256) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 15906480331) (lf 131407277777095)) (node (node (lf 14832345237) (lf 3277151) (lf 14832345237) (lf 14832345237)) (lf 105016045559979) (lf 51132995624981) (lf 132507057823949))) (node (node (node (lf 79790579942186610048679940) (lf 1153058409375531192) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 16107217008) (lf 1368103) (lf 1368103)) (lf 13624729795) (lf 999920078253867210)) (node (node (lf 12013756563) (lf 3211535) (lf 12013756563) (lf 12013756563)) (node (lf 7315234853) (lf 2080785) (lf 7315234853) (lf 7315234853)) (lf 114912455614661) (lf 17248805025)) (node (node (lf 119307280490633) (lf 3522875) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550824083) (lf 17047388244) (lf 12550824083) (lf 12550824083)) (lf 6375989319) (lf 136904835915977)) (node (node (lf 10805829783) (lf 3178861) (lf 10805829783) (lf 10805829783)) (lf 4094124077) (lf 121510330671253) (lf 140203907735783))) (node (node (node (lf 1679505) (lf 1153060608667254972) (lf 1679505) (lf 1679505)) (node (lf 1035920284480454790) (lf 12482723847) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 117111478853827) (lf 14832853197)) (node (node (lf 86321931657363) (lf 3522841) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 102265856147496) (lf 4228259887) (lf 4228259887)) (lf 7969930299079227113608) (lf 6778806307)) (node (node (lf 102815008792731) (lf 3424585) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973625493) (lf 136354743648356) (lf 101716973625493) (lf 101716973625493)) (lf 62127843434569) (lf 9150634525732254580904)) (node (node (lf 10805829785) (lf 3424627) (lf 10805829785) (lf 10805829785)) (lf 103916399665325) (lf 122610110881991) (lf 62129856716849)))) (node (node (node (node (lf 1597573) (lf 141303419117745) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 3539325) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866543) (lf 14564368537)) (node (node (lf 1433759) (lf 1157564759124410608) (lf 1433759) (lf 1433759)) (node (lf 101716705222793) (lf 2080775) (lf 101716705222793) (lf 101716705222793)) (lf 47834057990211) (lf 1576312102422429726)) (node (node (lf 5838675991) (lf 3326247) (lf 5838675991) (lf 5838675991)) (node (lf 7583703087) (lf 138550545711156) (lf 7583703087) (lf 7583703087)) (lf 5436448843) (lf 129757741613220)) (node (node (lf 4093878293) (lf 3473751) (lf 4093878293) (lf 4093878293)) (lf 136351858458792) (lf 14430150867) (lf 13429734148748914294828))) (node (node (node (lf 1613957) (lf 3080313) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 13422862408) (lf 99517413499043) (lf 99517413499043)) (lf 1597507) (lf 12765570287955625000986)) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (node (lf 11745452195) (lf 14630469649) (lf 11745452195) (lf 11745452195)) (lf 8486466157489704943750) (lf 140202699579599)) (node (node (lf 18143619768329) (lf 3473717) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959857203) (lf 126457259802696) (lf 3959857203) (lf 3959857203)) (lf 14832738501) (lf 130857454854310)) (node (node (lf 2214846491) (lf 3228003) (lf 2214846491) (lf 2214846491)) (lf 103916399583387) (lf 1531274456545771540) (lf 139104127590605))) (node (node (node (lf 6198790635083801870468) (lf 208915598770236) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628003282983) (lf 16912523388) (lf 56628003282983) (lf 56628003282983)) (lf 1613893) (lf 999919527894007962)) (node (node (lf 29138736029715) (lf 3326223) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 102264782405656) (lf 12684992683) (lf 12684992683)) (lf 119311039013063) (lf 17248788689)) (node (node (lf 7969822190145161576596) (lf 3408193) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661834773) (lf 131955757547606) (lf 33538661834773) (lf 33538661834773)) (lf 14027448523) (lf 132506789388489)) (node (node (lf 12819095707) (lf 3211631) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 972894631594852500) (lf 140203907735727))) (node (node (node (lf 1417373) (lf 140203773386943) (lf 1417373) (lf 1417373)) (node (lf 26940786663461) (lf 14227767303) (lf 26940786663461) (lf 26940786663461)) (lf 125908377182403) (lf 139103053766869)) (node (node (lf 117108525670547) (lf 3277083) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 119858042454056) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443753096) (lf 1876069)) (node (node (lf 120409073885339) (lf 3162443) (lf 120409073885339) (lf 120409073885339)) (node (lf 828761849185206420) (lf 136354877866086) (lf 828761849185206420) (lf 828761849185206420)) (lf 14027448521) (lf 16040960171)) (node (node (lf 2617548835) (lf 3252619) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 999917878962176150) (lf 13577312605488510795824)))) (node (node (node (node (lf 1335443) (lf 9445818464107209818288) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 1106053) (lf 55528894275619) (lf 55528894275619)) (lf 139650796044446) (lf 16711885001)) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 11274616849) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007083520195) (lf 17114587355)) (node (node (lf 84023517438318590189256710) (lf 3457321) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7583703081) (lf 117660227125306) (lf 7583703081) (lf 7583703081)) (lf 6241787981) (lf 61029808365607)) (node (node (lf 10805813403) (lf 3391835) (lf 10805813403) (lf 10805813403)) (lf 33539064487963) (lf 14698602707) (lf 16175177933))) (node (node (node (lf 319495) (lf 141303956185273) (lf 319495) (lf 319495)) (node (lf 125905692598437) (lf 14362386518) (lf 125905692598437) (lf 125905692598437)) (lf 6644342851) (lf 122610379350219)) (node (node (lf 82814444134824463330082835) (lf 3293449) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1417261) (lf 15435874321) (lf 1417261) (lf 1417261)) (lf 44535120453641) (lf 14967087313)) (node (node (lf 1261025489527685128) (lf 3408183) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 417827) (lf 17047289928) (lf 417827) (lf 417827)) (lf 1695823) (lf 130857387475110)) (node (node (lf 2080595991) (lf 3457381) (lf 2080595991) (lf 2080595991)) (lf 102816351084699) (lf 121510599237843) (lf 62129856897103))) (node (node (node (lf 368657) (lf 1711436585126035516) (lf 368657) (lf 368657)) (node (lf 6912532515) (lf 1105937) (lf 6912532515) (lf 6912532515)) (lf 55530505150531) (lf 51133398294557)) (node (node (lf 46732801122323) (lf 3195157) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906250925) (lf 119856968712216) (lf 15906250925) (lf 15906250925)) (lf 128107132035269) (lf 1153043565163249872)) (node (node (lf 1269787) (lf 3547567) (lf 1269787) (lf 1269787)) (node (lf 1387141674136125460) (lf 125358956118106) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 13893198023) (lf 128108474212521)) (node (node (lf 14966841503) (lf 3342703) (lf 14966841503) (lf 14966841503)) (lf 4094074925) (lf 47834326425623) (lf 17114718415))) (node (node (node (lf 253969) (lf 1153061708313116862) (lf 253969) (lf 253969)) (node (lf 1333088032240467976) (lf 14630469639) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 125908377247941) (lf 14832804045)) (node (node (lf 117110136316053) (lf 3211553) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 136350717116456) (lf 11879702695) (lf 11879702695)) (lf 1486237360290627659) (lf 59930162274341)) (node (node (lf 120409073868947) (lf 3178833) (lf 120409073868947) (lf 120409073868947)) (node (lf 3422871575) (lf 138554572243056) (lf 3422871575) (lf 3422871575)) (lf 16174948553) (lf 15973843114)) (node (node (lf 2886000675) (lf 3449251) (lf 2886000675) (lf 2886000675)) (lf 1135011022429913260) (lf 14564384981) (lf 132507192107241))))) (node (node (node (node (node (lf 286727) (lf 141303419347177) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 3219847) (lf 11476967587) (lf 11476967587)) (lf 516155) (lf 16711885015)) (node (node (lf 9961593105864873607174) (lf 141304358969585) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222823) (lf 15436144742) (lf 101716705222823) (lf 101716705222823)) (lf 8412670172896167501956) (lf 139103053717709)) (node (node (lf 7822230220957683957892) (lf 3195173) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 116560312827956) (lf 16040452267) (lf 16040452267)) (lf 14698520779) (lf 130307766132933)) (node (node (lf 2214830107) (lf 3424597) (lf 2214830107) (lf 2214830107)) (lf 170428463366166) (lf 5704933443) (lf 68727060930661))) (node (node (node (lf 73733) (lf 679987) (lf 73733) (lf 73733)) (node (lf 88253503491431971867082756) (lf 10201636888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228259873) (lf 1794139)) (node (node (lf 1187977) (lf 3326211) (lf 1187977) (lf 1187977)) (node (lf 1342097980676988962) (lf 12483436602) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 127007486173379) (lf 17114587343)) (node (node (lf 711652314142883974) (lf 3244331) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 797232803100295312) (lf 136351925076026) (lf 797232803100295312) (lf 797232803100295312)) (lf 14027432139) (lf 1612345298024710182)) (node (node (lf 12684894365) (lf 3342685) (lf 12684894365) (lf 12684894365)) (lf 11584825526706189451290) (lf 8043744303020015894674) (lf 16980484301))) (node (node (node (lf 1630343) (lf 140754200232120) (lf 1630343) (lf 1630343)) (node (lf 8412526037914533249156) (lf 15435874309) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13356277955) (lf 122610245066907)) (node (node (lf 10403111059) (lf 3293453) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 16644186232) (lf 4094042157) (lf 4094042157)) (lf 1477220814650114056) (lf 14967054497)) (node (node (lf 101715631349911) (lf 3359035) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170915) (lf 131955623329876) (lf 12148170915) (lf 12148170915)) (lf 5302214727) (lf 136905372803303)) (node (node (lf 6375858207) (lf 3424615) (lf 6375858207) (lf 6375858207)) (lf 855786745484361882) (lf 117112149942421) (lf 17114734831))) (node (node (node (lf 630829) (lf 140754468831420) (lf 630829) (lf 630829)) (node (lf 127005338443943) (lf 11275395112) (lf 127005338443943) (lf 127005338443943)) (lf 55531042086981) (lf 12839352759550854397980)) (node (node (lf 83417800140907063963435012) (lf 3408153) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 138548666662936) (lf 1433647) (lf 1433647)) (lf 128107668971721) (lf 1153042465383121056)) (node (node (lf 50031738707987) (lf 3342661) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996995749) (lf 17047437402) (lf 103915996995749) (lf 103915996995749)) (lf 16040845519) (lf 9150666052579048063176)) (node (node (lf 2214830105) (lf 3482023) (lf 2214830105) (lf 2214830105)) (lf 68723570810925) (lf 1540282755446259734) (lf 1974385)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419347121) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013887651) (lf 3441021) (lf 12013887651) (lf 12013887651)) (lf 516127) (lf 136903762043033)) (node (node (lf 1302663) (lf 17249050873) (lf 1302663) (lf 1302663)) (node (lf 101716705222821) (lf 16644104312) (lf 101716705222821) (lf 101716705222821)) (lf 47834058006599) (lf 52232909938767)) (node (node (lf 47830433718291) (lf 3211559) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 126455917625396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14698504387) (lf 129757943210180)) (node (node (lf 2214830101) (lf 3359063) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 5839151123) (lf 68727060930605))) (node (node (node (lf 1122437) (lf 2039929) (lf 1122437) (lf 1122437)) (node (lf 95119098552483) (lf 12482723845) (lf 95119098552483) (lf 95119098552483)) (lf 1441185969645944864) (lf 51133398212635)) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 11611234467) (lf 14228267092) (lf 11611234467) (lf 11611234467)) (lf 8486430125394151096454) (lf 122610245099679)) (node (node (lf 1253401) (lf 3375413) (lf 1253401) (lf 1253401)) (node (lf 1080961228892078224) (lf 117661166649416) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14027432133) (lf 131407277777063)) (node (node (lf 14832607389) (lf 3318163) (lf 14832607389) (lf 14832607389)) (lf 105016045559963) (lf 46734814781461) (lf 132507057823917))) (node (node (node (lf 79791760533807327459983364) (lf 2072701) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2751782947) (lf 16643981317) (lf 2751782947) (lf 2751782947)) (lf 14161600707) (lf 999920078253867162)) (node (node (lf 14161240211) (lf 3244303) (lf 14161240211) (lf 14161240211)) (node (lf 7315365933) (lf 2080913) (lf 7315365933) (lf 7315365933)) (lf 119310502125765) (lf 14832836817)) (node (node (lf 101715631349897) (lf 3277117) (lf 101715631349897) (lf 101715631349897)) (node (lf 837768498751226002) (lf 119861129461846) (lf 837768498751226002) (lf 837768498751226002)) (lf 7449731143) (lf 136904835915945)) (node (node (lf 12819112095) (lf 3309933) (lf 12819112095) (lf 12819112095)) (lf 4094124061) (lf 990910679573217476) (lf 132507192058063))) (node (node (node (lf 1286277) (lf 141304358887647) (lf 1286277) (lf 1286277)) (node (lf 1035923583082487942) (lf 12483354682) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 125907571876035) (lf 16980353243)) (node (node (lf 99516071190675) (lf 3162395) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 109962437656616) (lf 7449485359) (lf 7449485359)) (lf 8560226109437932765320) (lf 6913024067)) (node (node (lf 120407194837147) (lf 3457353) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996881045) (lf 138553766936676) (lf 103915996881045) (lf 103915996881045)) (lf 62127843418185) (lf 9150666052579047833768)) (node (node (lf 10805813401) (lf 3473779) (lf 10805813401) (lf 10805813401)) (lf 103916399665309) (lf 122609976631495) (lf 62129722499121)))) (node (node (node (node (lf 1204359) (lf 9445818464107210014928) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 3383707) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866527) (lf 136903762026697)) (node (node (lf 1695903) (lf 3162371) (lf 1695903) (lf 1695903)) (node (lf 128105521225897) (lf 2080903) (lf 128105521225897) (lf 128105521225897)) (lf 56630687883331) (lf 1576312102153994270)) (node (node (lf 2080563219) (lf 3375401) (lf 2080563219) (lf 2080563219)) (node (lf 3288703017) (lf 17047126068) (lf 3288703017) (lf 3288703017)) (lf 5167996997) (lf 1062977070777794724)) (node (node (lf 6241361941) (lf 3490135) (lf 6241361941) (lf 6241361941)) (lf 136351858458776) (lf 14698586323) (lf 13429788191944442740780))) (node (node (node (lf 1105927) (lf 3080313) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 14227767301) (lf 125905692565667) (lf 125905692565667)) (lf 4765294659) (lf 12765561280206010400794)) (node (node (lf 1812127763) (lf 3178761) (lf 1812127763) (lf 1812127763)) (node (lf 12550791339) (lf 14630920282) (lf 12550791339) (lf 12550791339)) (lf 1646665) (lf 140202699579551)) (node (node (lf 18143619751945) (lf 3506485) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187619) (lf 131954818023496) (lf 3557187619) (lf 3557187619)) (lf 15906480325) (lf 1071984270166769830)) (node (node (lf 2214846487) (lf 3375461) (lf 2214846487) (lf 2214846487)) (lf 105015911276715) (lf 1531270608053633044) (lf 139104127590573))) (node (node (node (lf 7379382255801213173892) (lf 208915598639164) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6912548903) (lf 2080773) (lf 6912548903) (lf 6912548903)) (lf 46734143692867) (lf 1810525)) (node (node (lf 46730922074131) (lf 3391763) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218155) (lf 109961363914776) (lf 15906218155) (lf 15906218155)) (lf 128107132035271) (lf 17248788641)) (node (node (lf 7969822186296669536392) (lf 3440961) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 29140480991253) (lf 136353804124246) (lf 29140480991253) (lf 29140480991253)) (lf 14027448519) (lf 132506789388457)) (node (node (lf 14966579355) (lf 3244399) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 990909030104334484) (lf 17114718439))) (node (node (node (lf 1679517) (lf 140754603065566) (lf 1679517) (lf 1679517)) (node (lf 22542605918217) (lf 14228185172) (lf 22542605918217) (lf 22542605918217)) (lf 117111747322053) (lf 121510733455517)) (node (node (lf 117110136283283) (lf 3522845) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 125355600674856) (lf 7449468967) (lf 7449468967)) (lf 1663051) (lf 59930162520133)) (node (node (lf 102815008776339) (lf 3244363) (lf 102815008776339) (lf 102815008776339)) (node (lf 846776247694688404) (lf 138553901154406) (lf 846776247694688404) (lf 846776247694688404)) (lf 16174948559) (lf 15906463915)) (node (node (lf 2885984291) (lf 3375481) (lf 2885984291) (lf 2885984291)) (lf 139100905971885) (lf 972895731106496662) (lf 13577312605488510795824)))) (node (node (node (node (lf 1597587) (lf 9445818464106941382832) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 1187845) (lf 29140078370853) (lf 29140078370853)) (lf 1144019321196232862) (lf 14564270233)) (node (node (lf 139273) (lf 3227907) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 11275477032) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393167559) (lf 14967070879)) (node (node (lf 87421443301523) (lf 3506473) (lf 87421443301523) (lf 87421443301523)) (node (lf 91882494582086001678942224) (lf 119859250413626) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7315529805) (lf 56631493189671)) (node (node (lf 10537361557) (lf 3440987) (lf 10537361557) (lf 10537361557)) (lf 94902964506261946789871642) (lf 14430134467) (lf 16175177901))) (node (node (node (lf 581639) (lf 141303956054201) (lf 581639) (lf 581639)) (node (lf 125906229469349) (lf 14630469637) (lf 125906229469349) (lf 125906229469349)) (lf 5033746499) (lf 121510733439179)) (node (node (lf 10134659219) (lf 3178765) (lf 10134659219) (lf 10134659219)) (node (lf 3288703019) (lf 15436226662) (lf 3288703019) (lf 3288703019)) (lf 44535120437257) (lf 17248805085)) (node (node (lf 1261025489527668744) (lf 3424567) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 417811) (lf 117661971955796) (lf 417811) (lf 417811)) (lf 5436465227) (lf 132506789404901)) (node (node (lf 4228112411) (lf 3506533) (lf 4228112411) (lf 4228112411)) (lf 855787295844221098) (lf 119311307530437) (lf 62129856897071))) (node (node (node (lf 630801) (lf 141304224653533) (lf 630801) (lf 630801)) (node (lf 6912598055) (lf 1187975) (lf 6912598055) (lf 6912598055)) (lf 55531042021443) (lf 68725718605901)) (node (node (lf 29139004497941) (lf 3227925) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 125354526933016) (lf 12684992677) (lf 12684992677)) (lf 114912455598217) (lf 999920078052524192)) (node (node (lf 32437673631771) (lf 3457347) (lf 32437673631771) (lf 32437673631771)) (node (lf 1387137825643986964) (lf 126458467762266) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14966972619) (lf 136905372803273)) (node (node (lf 8191210140627843104918) (lf 3375473) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094074909) (lf 52232641372183) (lf 17114718383))) (node (node (node (lf 385041) (lf 140203706269886) (lf 385041) (lf 385041)) (node (lf 1333091880732508168) (lf 14630838362) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 7822338331541218279556) (lf 16980353237)) (node (node (lf 117110136348821) (lf 3244321) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 138549740404776) (lf 12819243183) (lf 12819243183)) (lf 113813212455107) (lf 1603340847750594628)) (node (node (lf 837756402579759250) (lf 3211601) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228177943) (lf 17047617648) (lf 4228177943) (lf 4228177943)) (lf 8855378520966094717072) (lf 130857723052202)) (node (node (lf 3422871587) (lf 3473785) (lf 3422871587) (lf 3422871587)) (lf 1135011022429913244) (lf 119311441764553) (lf 132507192107217))))) (node (node (node (node (node (lf 286739) (lf 132507057856721) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 3375485) (lf 12013838499) (lf 12013838499)) (lf 4228341807) (lf 14564384921)) (node (node (lf 1302673) (lf 17249067257) (lf 1302673) (lf 1302673)) (node (lf 97318121824393) (lf 16107044871) (lf 97318121824393) (lf 97318121824393)) (lf 1630279) (lf 139103053717661)) (node (node (lf 7822230220957885309060) (lf 3227941) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226791) (lf 117659824472116) (lf 12819226791) (lf 12819226791)) (lf 120410416439491) (lf 130307766132901)) (node (node (lf 1946378261) (lf 3473749) (lf 1946378261) (lf 1946378261)) (lf 1396149972701069334) (lf 5704933395) (lf 62129722662989))) (node (node (node (lf 172037) (lf 203416228479026) (lf 172037) (lf 172037)) (node (lf 88255274378863047984037892) (lf 11275378728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441185969645944864) (lf 52233044189259)) (node (node (lf 1319057) (lf 3350935) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 13422362641) (lf 102816082665643) (lf 102816082665643)) (lf 127008023044291) (lf 17114587295)) (node (node (lf 963853893275631750) (lf 3260715) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8855234388183685070992) (lf 138550948364346) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13758980293) (lf 1612349146650951718)) (node (node (lf 14832378013) (lf 3162463) (lf 14832378013) (lf 14832378013)) (lf 11584834533905444192282) (lf 1744981) (lf 16980484269))) (node (node (node (lf 1122313) (lf 136904768684216) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 15436128358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13624713411) (lf 122610245001371)) (node (node (lf 12013723795) (lf 3326221) (lf 12013723795) (lf 12013723795)) (node (lf 7315267629) (lf 16912449553) (lf 7315267629) (lf 7315267629)) (lf 1477224663142154248) (lf 17248805073)) (node (node (lf 88520954912905) (lf 3391803) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170899) (lf 136353669906516) (lf 12148170899) (lf 12148170899)) (lf 6375989323) (lf 132506789404873)) (node (node (lf 86441664369572614550798358) (lf 3457383) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1548349) (lf 121510599237829) (lf 16175194319))) (node (node (node (lf 9887797121271134814212) (lf 140754468700348) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338427555) (lf 12080021511) (lf 127005338427555) (lf 127005338427555)) (lf 97926090784102505085681668) (lf 12839492372788972978204)) (node (node (lf 83418980732527781374738436) (lf 3424537) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 17046896664) (lf 3288719403) (lf 3288719403)) (lf 128107132035209) (lf 6913040483)) (node (node (lf 10404224882845128286226) (lf 3375433) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996995733) (lf 126459138850916) (lf 103915996995733) (lf 103915996995733)) (lf 8781650092566125297862) (lf 9150666052579048063144)) (node (node (lf 10625473221738958618640) (lf 3359091) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570810909) (lf 12617996332616565440534) (lf 62129856946257)))) (node (node (node (node (lf 1204357) (lf 132507057660081) (lf 1204357) (lf 1204357)) (node (lf 801734203301724323) (lf 3473789) (lf 801734203301724323) (lf 801734203301724323)) (lf 4228341807) (lf 14564368585)) (node (node (lf 1433735) (lf 17249050865) (lf 1433735) (lf 1433735)) (node (lf 128105521160357) (lf 16912449543) (lf 128105521160357) (lf 128105521160357)) (lf 56630151028807) (lf 52232909938719)) (node (node (lf 2080579607) (lf 3227943) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 131953475846196) (lf 1450033) (lf 1450033)) (lf 981897982156300482) (lf 129757943210148)) (node (node (lf 4093911069) (lf 3408215) (lf 4093911069) (lf 4093911069)) (lf 136901614182553) (lf 6107586627) (lf 68726792429645))) (node (node (node (lf 1220741) (lf 3080313) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 12483338298) (lf 99517145063587) (lf 99517145063587)) (lf 175926021586976) (lf 12765570287955625001034)) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (node (lf 12550774955) (lf 14362001425) (lf 12550774955) (lf 12550774955)) (lf 8486466154191170060422) (lf 140202699612367)) (node (node (lf 18143619768341) (lf 3391797) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 119860189937736) (lf 1466419) (lf 1466419)) (lf 14832771277) (lf 131407143297191)) (node (node (lf 8117414157133615939732) (lf 3342687) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648939) (lf 51132995510293) (lf 139104396091597))) (node (node (node (lf 79791760605864921497911300) (lf 68726792364093) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56627600613411) (lf 16644087928) (lf 56627600613411) (lf 56627600613411)) (lf 14161633475) (lf 999920078253801626)) (node (node (lf 7748434236364146507923) (lf 3260687) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686315) (lf 92369177608216) (lf 11879686315) (lf 11879686315)) (lf 128106595147973) (lf 17248788697)) (node (node (lf 6789122479188201341064) (lf 3350935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482805) (lf 125358687682646) (lf 1482805) (lf 1482805)) (lf 7449862223) (lf 128108608430249)) (node (node (lf 14966595743) (lf 3342701) (lf 14966595743) (lf 14966595743)) (lf 8389107771) (lf 8117540287063797563540) (lf 132507192058031))) (node (node (node (lf 1417349) (lf 141304358887615) (lf 1417349) (lf 1417349)) (node (lf 1035923583015338118) (lf 13422362631) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 117111747289283) (lf 14832853149)) (node (node (lf 117108257235091) (lf 3195163) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 116559507521576) (lf 3154468903) (lf 3154468903)) (lf 8560262138234951729288) (lf 6913024035)) (node (node (lf 102814874558611) (lf 3490121) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163571364) (lf 17047519332) (lf 846777897163571364) (lf 846777897163571364)) (lf 12396576851988690042896) (lf 9150666052578913616040)) (node (node (lf 725166411895472272) (lf 3506547) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100906021045) (lf 122609976533143) (lf 1657386792662171728)))) (node (node (node (node (lf 1335431) (lf 9445818464107210014896) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 1105925) (lf 29140078338083) (lf 29140078338083)) (lf 105015844126878) (lf 119311307448473)) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 10200743953) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687948871) (lf 14967070935)) (node (node (lf 5838659603) (lf 3408169) (lf 5838659603) (lf 5838659603)) (node (lf 62125695672361) (lf 109963645616186) (lf 62125695672361) (lf 62125695672361)) (lf 7315497035) (lf 1892455)) (node (node (lf 6241624093) (lf 3539287) (lf 6241624093) (lf 6241624093)) (lf 136351858360472) (lf 14295916739) (lf 16175177957))) (node (node (node (lf 73735) (lf 3080313) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 14228168788) (lf 125906229436579) (lf 125906229436579)) (lf 5033730115) (lf 12765570287405265141786)) (node (node (lf 3422773267) (lf 3211529) (lf 3422773267) (lf 3422773267)) (node (lf 12550758563) (lf 15301640209) (lf 12550758563) (lf 12550758563)) (lf 44535120453701) (lf 9371950412022486253726)) (node (node (lf 1261025489527685140) (lf 3522869) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3557187603) (lf 136352864600136) (lf 3557187603) (lf 3557187603)) (lf 15906611405) (lf 127558852591782)) (node (node (lf 4228128799) (lf 3391845) (lf 4228128799) (lf 4228128799)) (lf 105015911276699) (lf 12544200348022960848916) (lf 9298240007367613317292))) (node (node (node (lf 7379454313395251101828) (lf 1711436585126035516) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154436131) (lf 2080901) (lf 3154436131) (lf 3154436131)) (lf 55530236715075) (lf 51133398294605)) (node (node (lf 29139004465171) (lf 3522835) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686309) (lf 116558433779736) (lf 11879686309) (lf 11879686309)) (lf 128107668906183) (lf 17248755873)) (node (node (lf 7969822190145161576584) (lf 3473729) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661720085) (lf 138552827412566) (lf 33538661720085) (lf 33538661720085)) (lf 14966989007) (lf 136904835899593)) (node (node (lf 12819095703) (lf 3285391) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 990910679573102740) (lf 16040911055))) (node (node (node (lf 1679533) (lf 140754603065534) (lf 1679533) (lf 1679533)) (node (lf 26940786663433) (lf 14362001415) (lf 26940786663433) (lf 26940786663433)) (lf 125907840344261) (lf 139103053766861)) (node (node (lf 99516339658901) (lf 3522847) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 126455112319016) (lf 7449600047) (lf 7449600047)) (lf 50033081294923) (lf 59930162520101)) (node (node (lf 120407194820755) (lf 3342667) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163456660) (lf 17047535718) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432137) (lf 16040681643)) (node (node (lf 3422855203) (lf 3408249) (lf 3422855203) (lf 3422855203)) (lf 139100905971869) (lf 999917878962077846) (lf 1657386792661942320)))) (node (node (node (node (lf 1597603) (lf 9445818463007429755056) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 1089553) (lf 55528357437477) (lf 55528357437477)) (lf 139650795946142) (lf 16711884953)) (node (node (lf 270353) (lf 3260675) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 12080021521) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486189767) (lf 14967038159)) (node (node (lf 118207768879251) (lf 3522857) (lf 118207768879251) (lf 118207768879251)) (node (lf 97318524526761) (lf 125356808634426) (lf 97318524526761) (lf 97318524526761)) (lf 6241755205) (lf 61029808136231)) (node (node (lf 12684861595) (lf 3490139) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051498) (lf 14430134419) (lf 16980484325))) (node (node (node (lf 1122439) (lf 136904835801273) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 14630821978) (lf 125906229502117) (lf 125906229502117)) (lf 6644359235) (lf 121510733439131)) (node (node (lf 10403094675) (lf 3195149) (lf 10403094675) (lf 10403094675)) (node (lf 3020251173) (lf 16107044881) (lf 3020251173) (lf 3020251173)) (lf 1477224663142154308) (lf 14967087265)) (node (node (lf 88520954929301) (lf 3473719) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959840803) (lf 119860995244116) (lf 3959840803) (lf 3959840803)) (lf 5436465223) (lf 136904835916005)) (node (node (lf 6375596059) (lf 3539301) (lf 6375596059) (lf 6375596059)) (lf 855787295844221082) (lf 119311307530389) (lf 1648379043718479918))) (node (node (node (lf 237573) (lf 141304224653501) (lf 237573) (lf 237573)) (node (lf 88859811084653856798556166) (lf 10200743943) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734412161093) (lf 68725718605853)) (node (node (lf 46731190542357) (lf 3277077) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 126454038577176) (lf 15906218149) (lf 15906218149)) (lf 128107668906181) (lf 1153043565163249824)) (node (node (lf 32437539397651) (lf 3490115) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363464594523139899412) (lf 131956025983066) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040714443) (lf 136905372803241)) (node (node (lf 1318945) (lf 3408241) (lf 1318945) (lf 1318945)) (lf 8389107765) (lf 1540282755446358086) (lf 140203773452495))) (node (node (node (lf 647185) (lf 141304359002361) (lf 647185) (lf 647185)) (node (lf 1333091880732491784) (lf 15301640199) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 8412634141899923931268) (lf 14832803997)) (node (node (lf 6641530511650192507012) (lf 3277089) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 17047027752) (lf 16040468655) (lf 16040468655)) (lf 13893214411) (lf 1603340847750594596)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 170428463464486) (lf 138555109113976) (lf 170428463464486) (lf 170428463464486)) (lf 1728595) (lf 15839346858)) (node (node (lf 6644097059) (lf 3506553) (lf 6644097059) (lf 6644097059)) (lf 1135011022429847708) (lf 136903762043093) (lf 141303419363561))))) (node (node (node (node (node (lf 548883) (lf 132507057856689) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 3391869) (lf 11476983971) (lf 11476983971)) (lf 4228341791) (lf 136903762043081)) (node (node (lf 1433745) (lf 17249067249) (lf 1433745) (lf 1433745)) (node (lf 101716168335497) (lf 16107233392) (lf 101716168335497) (lf 101716168335497)) (lf 47833655337027) (lf 9298154428528259072156)) (node (node (lf 1237015) (lf 3309861) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 119858847760436) (lf 16040452263) (lf 16040452263)) (lf 13893198019) (lf 128108474179749)) (node (node (lf 4093878299) (lf 3490133) (lf 4093878299) (lf 4093878299)) (lf 101716973658265) (lf 6107619411) (lf 62129722662957))) (node (node (node (lf 303109) (lf 1728691) (lf 303109) (lf 303109)) (node (lf 88255274414894044026257412) (lf 12080021509) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 175926021685296) (lf 52233044189211)) (node (node (lf 1450129) (lf 3416479) (lf 1450129) (lf 1450129)) (node (lf 11745468587) (lf 13422960712) (lf 11745468587) (lf 11745468587)) (lf 127008023109831) (lf 122610245099727)) (node (node (lf 963857191877664902) (lf 3309867) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1080961229026328720) (lf 17047175226) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14832738507) (lf 13208364209366475784230)) (node (node (lf 12684861589) (lf 3211615) (lf 12684861589) (lf 12684861589)) (lf 105016045559987) (lf 51132995625029) (lf 139104396091621))) (node (node (node (lf 40134926082057) (lf 1153058409375531192) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113757855876) (lf 16107044869) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14161584323) (lf 120410684874907)) (node (node (lf 14161207443) (lf 3162383) (lf 14161207443) (lf 14161207443)) (node (lf 4094009381) (lf 16912621692) (lf 4094009381) (lf 4094009381)) (lf 1477224663142137864) (lf 14966988961)) (node (node (lf 101715631349909) (lf 3440955) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550824099) (lf 138552693194836) (lf 12550824099) (lf 12550824099)) (lf 7449731147) (lf 132506789404841)) (node (node (lf 10805829787) (lf 3539303) (lf 10805829787) (lf 10805829787)) (lf 4094124085) (lf 119311307415701) (lf 16175194287))) (node (node (node (lf 1286289) (lf 139104060407996) (lf 1286289) (lf 1286289)) (node (lf 783718705347707014) (lf 12080701492) (lf 783718705347707014) (lf 783718705347707014)) (lf 97926681079912863791333380) (lf 14832853205)) (node (node (lf 83418980840616371454885892) (lf 3490073) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719399) (lf 98967321215016) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443769540) (lf 6778806339)) (node (node (lf 10404368998033204142098) (lf 3408201) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447573) (lf 131956697071716) (lf 103916265447573) (lf 103916265447573)) (lf 1712209) (lf 8855486620552901755048)) (node (node (lf 10805829789) (lf 3391859) (lf 10805829789) (lf 10805829789)) (lf 95509714816837451367415836) (lf 122610110882003) (lf 62129856946225)))) (node (node (node (node (lf 1335429) (lf 141303419314385) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 3506557) (lf 1351717) (lf 1351717)) (lf 4228341791) (lf 16711885013)) (node (node (lf 1695879) (lf 17249018097) (lf 1695879) (lf 1695879)) (node (lf 128104447385737) (lf 16912539772) (lf 128104447385737) (lf 128104447385737)) (lf 56630687899719) (lf 12913148743045081579550)) (node (node (lf 47830836387863) (lf 3309863) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719401) (lf 136351522422836) (lf 3288719401) (lf 3288719401)) (lf 1679437) (lf 127558718357668)) (node (node (lf 6241394717) (lf 3424599) (lf 6241394717) (lf 6241394717)) (lf 101716906541208) (lf 6107586579) (lf 68726792429613))) (node (node (node (lf 1351813) (lf 3080313) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 13422362629) (lf 125905424130211) (lf 125905424130211)) (lf 175925887369248) (lf 104575551798932480008470554)) (node (node (lf 1812111379) (lf 3547567) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 14362484822) (lf 102816082649251) (lf 102816082649251)) (lf 8486466157489772093574) (lf 140202699612319)) (node (node (lf 13745439023113) (lf 3424565) (lf 13745439023113) (lf 13745439023113)) (node (lf 434227) (lf 125357748158536) (lf 434227) (lf 434227)) (lf 15906513101) (lf 130857454854342)) (node (node (lf 1302559) (lf 3514795) (lf 1302559) (lf 1302559)) (lf 103916399648923) (lf 1531274456545771588) (lf 139104396091565))) (node (node (node (lf 110512261243017) (lf 208915598770268) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154452519) (lf 16912449541) (lf 3154452519) (lf 3154452519)) (lf 945866985711370435) (lf 990912328639266970)) (node (node (lf 1220629) (lf 3293455) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 98966247473176) (lf 11611234469) (lf 11611234469)) (lf 110514274869385) (lf 14832836769)) (node (node (lf 7969714099905612644488) (lf 3375425) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661834789) (lf 126458199326806) (lf 33538661834789) (lf 33538661834789)) (lf 100949364644900102929465414) (lf 136905372803301)) (node (node (lf 10671579287) (lf 3162479) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 990910679573217428) (lf 140203907735759))) (node (node (node (lf 1679493) (lf 141304358756543) (lf 1679493) (lf 1679493)) (node (lf 1384489) (lf 13422878792) (lf 1384489) (lf 1384489)) (lf 125907840311491) (lf 121510733455565)) (node (node (lf 99516339626131) (lf 3244315) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 117659019165736) (lf 4228243499) (lf 4228243499)) (lf 8560262142083443769480) (lf 13060754226330580041762)) (node (node (lf 120407060603027) (lf 3539273) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163571348) (lf 131956831289446) (lf 846777897163571348) (lf 846777897163571348)) (lf 12396716465226540220432) (lf 16040960203)) (node (node (lf 1335331) (lf 3539315) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 999917878962176198) (lf 1657386792662171696)))) (node (node (node (node (lf 1597575) (lf 8892402629997261095088) (lf 1597575) (lf 1597575)) (node (lf 55528357404707) (lf 1089543) (lf 55528357404707) (lf 55528357404707)) (lf 139650796044462) (lf 136903762026649)) (node (node (lf 927837191354318982) (lf 3195139) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123428) (lf 10201735192) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118210990497987) (lf 14967070927)) (node (node (lf 5838725143) (lf 3424553) (lf 5838725143) (lf 5838725143)) (node (lf 7583703085) (lf 116560715481146) (lf 7583703085) (lf 7583703085)) (lf 5436448837) (lf 61029808365639)) (node (node (lf 85837127663781805736280084) (lf 3359067) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1531963) (lf 14295916691) (lf 16980517101))) (node (node (node (lf 188423) (lf 141303956185305) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 14362001413) (lf 99517413531813) (lf 99517413531813)) (lf 5570601027) (lf 122610379350227)) (node (node (lf 5570256915) (lf 3227913) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 15302008932) (lf 837765199746654370) (lf 837765199746654370)) (lf 40136939708425) (lf 14967087321)) (node (node (lf 1261021641035644936) (lf 3359031) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 483379) (lf 138551887888456) (lf 483379) (lf 483379)) (lf 8707854109071898132676) (lf 1071984270166769830)) (node (node (lf 6375612447) (lf 3424613) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 1531274456545656852) (lf 1957999))) (node (node (node (lf 237585) (lf 1711436585126035516) (lf 237585) (lf 237585)) (node (lf 56628003266595) (lf 1187847) (lf 56628003266595) (lf 56628003266595)) (lf 46734412128323) (lf 68725718605909)) (node (node (lf 46731190509587) (lf 3178773) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685025453) (lf 117657945423896) (lf 12685025453) (lf 12685025453)) (lf 119311039013061) (lf 17248690337)) (node (node (lf 7969822190145161560200) (lf 3522881) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1387141674136125476) (lf 17047404630) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 16040730831) (lf 136904835899561)) (node (node (lf 14966579351) (lf 3309935) (lf 14966579351) (lf 14966579351)) (lf 68723570860061) (lf 1761367) (lf 16040911023))) (node (node (node (lf 918828892453732484) (lf 140754602934462) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1333091880732508196) (lf 14362402902) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 125908377215173) (lf 139103053766813)) (node (node (lf 117108525703317) (lf 3178785) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 131952670539816) (lf 11879702699) (lf 11879702699)) (lf 1486230763086635074) (lf 55531981545509)) (node (node (lf 120409073901723) (lf 3440975) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228276263) (lf 136355548954736) (lf 4228276263) (lf 4228276263)) (lf 16174948557) (lf 15973843146)) (node (node (lf 6644080675) (lf 3424633) (lf 6644080675) (lf 6644080675)) (lf 851282596235411612) (lf 999917328870719638) (lf 1657386792527724592)))) (node (node (node (node (lf 873787397950718084) (lf 811091) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 1187973) (lf 55528894308389) (lf 55528894308389)) (lf 4228358193) (lf 136903761928345)) (node (node (lf 401425) (lf 3285391) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 12080783412) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023060679) (lf 17114587351)) (node (node (lf 118208171548823) (lf 3162411) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849705) (lf 126456320278586) (lf 132503030849705) (lf 132503030849705)) (lf 7315497029) (lf 1612349146651181126)) (node (node (lf 14832345243) (lf 3539291) (lf 14832345243) (lf 14832345243)) (lf 11584834534455804051482) (lf 14698569923) (lf 15906676941))) (node (node (node (lf 1237127) (lf 140754200363224) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 15301640197) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6644392003) (lf 121510733373595)) (node (node (lf 12013707411) (lf 3244301) (lf 12013707411) (lf 12013707411)) (node (lf 7315234859) (lf 16107315312) (lf 7315234859) (lf 7315234859)) (lf 12101424440460528091144) (lf 14967054545)) (node (node (lf 101715094462613) (lf 3506487) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840787) (lf 125358553464916) (lf 3959840787) (lf 3959840787)) (lf 6376005711) (lf 128108608659657)) (node (node (lf 4228112407) (lf 3359079) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 121510330785989) (lf 1648378493358686254))) (node (node (node (lf 368645) (lf 141304224522429) (lf 368645) (lf 368645)) (node (lf 96218610196643) (lf 10201653272) (lf 96218610196643) (lf 96218610196643)) (lf 55530505183301) (lf 68725718556749)) (node (node (lf 46732801155093) (lf 3162391) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906349229) (lf 131951596797976) (lf 15906349229) (lf 15906349229)) (lf 119310502109321) (lf 1153043565163184288)) (node (node (lf 50031738724379) (lf 3195205) (lf 50031738724379) (lf 50031738724379)) (node (lf 1387141674136010772) (lf 136354072559706) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14966972615) (lf 132506789159081)) (node (node (lf 2214846493) (lf 3441009) (lf 2214846493) (lf 2214846493)) (lf 8389107757) (lf 1540282755446358038) (lf 140203773452463))) (node (node (node (lf 385055) (lf 141304359002353) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 15301927012) (lf 97318121824421) (lf 97318121824421)) (lf 8412670170696942895236) (lf 16980353229)) (node (node (lf 7822122132367603810436) (lf 3293473) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 102266661453876) (lf 11745452199) (lf 11745452199)) (lf 120410282221763) (lf 1603336999258325028)) (node (node (lf 981886983952621714) (lf 3375445) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 170428463464470) (lf 17047683192) (lf 170428463464470) (lf 170428463464470)) (lf 5839167571) (lf 15973564586)) (node (node (lf 6644129827) (lf 3539321) (lf 6644129827) (lf 6644129827)) (lf 1135011022027194524) (lf 119311441764505) (lf 132507192074449))))))
set_option maxRecDepth 524288 in
private def p2471394 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc26adcbf70a193566298847a9aaf180c5a64d558c32180c5954d538a6212026a8c7cd1035353e05280a9155e180c3704d4d8e1e29026a5c04702752efe33b8bbe9a93186c3704d47893a1cba650c5ff194135163e0872e9a6334c45194d43903a0bf44094d41915220b24b5c9e312d534fe3c0870a9a7b009c012882f13ea229c4968d129a770d044144d398d92055269bc4850e7134d623b85d49a6709241be4d319062331463589f49a5f0b6c03b4d2d84921cc2695c38b108534a61c588409a4f182c4224bfd8f862ff2692c8a7125a308a691ca091229263e4fc898e978b2f142ee4d219426262a608c38b1821347e60d89b29a3b1d0c3a78d1b9486341451f44bf822212fa68cc23b0ea61c32672c79710c1328e247871e98571e041508778934b164c41448d184761d4c3ca870c897f041c6518a4b11a212fa473ca01134912fe51b8029004a008c41889f513f627f445388ab115a26044b588e702760774529869f193a30ac51986010b6616dc517857d0ca617dc36f84850ace12fa468cca3020e292c51b8029004a008c41889f513f6229c455898112d634642fc86010d8228cc51785b30afa33942fb48a5810622944684d19949620c44fa88a7130228dc5298c2b993a30ac5194d1787a60e7a651c1111945339e2cc8ce6994728dc3018ca29a23208c2d94ca39a2228dc0838a531436285434f85f5107e21dc4398bff0e52072c6514d15888612aa5c6cb8d1051344e197835a9a2322145294c2b805200946154d0f87da219a686c1790785342e3d48076923b22bc48e491793f2245a684cd0110a5341e3c088509a0b00a40138c509a0711dc3854ce38f5a338a680cb93125d33fe5c9898299fb1b9438f4cfb8dca1c8a67cc9b5122933de3588cf58fba21ca679c49f0e5d33c6182809699df1d0c41f4ced99d22542675c8ad13fa20c2674ca09125930ae2d98c2b0afa28ec673c6950be1339624284c2936b28244da4ce38f5e01da670c9af11cd337e669882e99bb1d6c41f4cdb88ee1c3a66cc49f0be9335e23985ca99ab24dc509894e915322a44fb48eb940223aa669c9f713f2254a668c76118d1333e3298ccd878a2192665c341077923b650188ec99931e0c60a4cc787da0ef2662c029004a32e2661c6a3197d330611d87590e1932fe3ec8872997b27ec5f48720997711e403b4cb98afe16ca65bc3cd10a524664558918996b20944958a1313c932ce3538cb18a121942657c46d0b9532b63d9807699571f2443a4ca99066214c653c9f5194b28245034ca38c06221434f86e10be217d42cd8553107e134c2554c2b805200946154ca18b2217ca64fcba7125532762c885f919371a7c2f84c99987a09e2627cc4f1231325e35585f6992b0df4649cc47126d322e2c98c8a99232fc41ab4c8f8f8621ca646c50b0ca1322e333864a926b22bc49a4c898c06309a643c5b3190b2604641c8a7190327d44184c7f906627d4504892d06b531f62d98c7b915a261a63cc88b108531de24285f298eb16cc639c9b913c62612638c98718df26bc4994c6d92ce31ae504898098d30e244224c6797ba24c2632c88110c530fe61f84c298c7121439a4c618f0628fa62fc71f18bb306c4f94c5b8dfe31665f9883298af27dc62ac9f913bd314e35485f6913f227c0b34c518dca1bfa627c9e313f5313644a891f054524364f8890c98970f1c1ce4c498f821cc24a1c8b11285311e4588c4593e620ca621c027004a0d6a61ecc3d1231310639e883e92db22b44b64c3f92d630f64558c3b93f620ca61cc79d10c530de309883e986b12542ee854d0e3d30ce35086e09863127c39a4c2f891e130a616c5870d1612542ee4c2b8b0216ca5f8c833124b2fc4496489f91e2227c49282a298531d0c613c88f107d309624f87490e69308e19883d306ad308637585891049307e197825306b63076391892b1837284c4df4c198a6201da60bc4610dfd305637286fc98272214608c61d10852fde2938bf6981f16442fe85f0981b1c3c38685330f5601da605c70f0e1a14cc23d4bff8ac22ffa604c7df0ac2025a603c2b50efd3016130874b0e69300e3e0877e9803033c107837297ff0c2404b4bfd910621ca5fdc5290c9d2fe613b89bf1426244a5fbc52910c10ebe41383af0c952fd615283be97e726d45f8ca0913e92fbe08b811517352fb61be872117d724f45f4c9e313892f9e06785b097cb083c3884be388261acc43d4be18b2e20a25efc1790c952f7645589b897b704441bf4bd988c216ba5ebc25306f92f5606f8bd38bbe16c45e2cbc513152f4629a8776979f0ee44144bcd876620a25e5c8a7125a0d625e4c8a7130216c25e3c0d90b612f16458897e97871c443858757047d2eae005822117552f062d0859f003d2efe33a8076977b0fc45d24bbb868e0d2400f4bb98ef21dfc16f852900ed2ede182820c976b0924107820c91931f6c3bc48bd91922266032889911792ece449800a9763142c3be4baf81b203845d6c00b175701944498a0111752ea64f98ba7942624da5d2c7a50f4601da5d1c5090d5a19225d0c783173f0f744284b9d893e17ba5cdc25904b62e660058083112e280c4644b979192020a5cac84f172722a45054b9193ca284c4f94b8f888a1dda5c6c59b0b3a007a5c5c2610e692e2607985d0970f11c42e84b85845a0dc25c1c23b0e1d) (ReplayFast.packedGroup 6 0x2aac2d784511176186c5538461091e12d455b8abb10e61edc3e18abf0fea1fb43c0870b0e8210ea45dc9f31426262c5e2443b86322a6a0c3cab30b0e27cc509898b0bba27d45048999140e026450d8653158e213c429862d0c6214540c382cb0a8610ec03288bb140225c427b4e2195762f063e9887293ef1f4c55d48a799260dfa31ec63d10da194c044806900ce2b1c4fb8687110a2b0c41889f5114e281c4278d6f0f022a7c3bb83411c492eee2c88b9c93ef18f44368a5b143e27dc31d8c07178127de35a8a5b143e20a45dd83b51919217e2748aa68c7b221442f8e21077a27dc31e88289c432b0c3298341153e22045638e17990635ba6f1c8270a162ec41dc865090bf217c1e288851bc5382615a83c29bc72b1c56186531951348e3c186fa93ef374441448ab819e0d6235ac6bb1c422b0c45586b51163183c41f46b58ca61a244558df7155e38245638e2115861ad44fb8abf1a462a7c70b83cd15460d044588de3134a2aca6f1c5871bc6213c3c18ab6916338845618df7155e22ac3448a051162262c30786671a562acc54b8e2d8b0e373a70bcd23153e385c54d831910a6281c453895113ba109c200840315460d0443a87b70fde1e0c55b8de31c5715f44144d2387ba0cbc70b8a9b0632348c714cd0906ad385e52b8a1b01321d5c3a58761156e2aec5538783091e1b9442c8a051162262c4df85dd0bc61c8c38f85890f722fba691c21f1a462adc553873d1576094c2478e170bba262c4588a0510a5385e40f88531c2e1c8a691c7490eaa2aec55b82530f06087c42c82771a46281a6f1c60f107e34ac3aa8757152e2a9c54d8dcf008e265448e8de29c4f1e043864e219906382456386b51156194c0448069196e2a8c4278d6f10a61e0454f83c50682269471087771c4b1434711c595105138861a088711052374466549f78d7627da70ec0a9014e38724fbc6531bee2abc35a8e09158e02a40538e2115861f0c40c88330f0227da710c7c3158e02a4053881b10321d0c3a7875d0eb61e0455d8ab715362a9c12986e5091e1c8c4df88b1140a213a70fc8a7140e213a70ec7c310351ad66fb88ab0112021433386b49c3720bc3c189f69c331b946ce4e179836281270ac38110421c82709c853043e3846508893506ad276e50989da9c1f1f843bb4e0d81f2055a705c9f7105d320e6418a069c1319ec4554c77820e31da703c32f06ad38161e2878110c537ee0678dfa9c03100470087ee9c071004700c7b710e937fe07983729bfb0e4407c83949bf711442e84df9843e3052455c8ab1bef1a7c5654df58c1634aa6f9c7810df537c62d78c1b12fd37be24f87490c0e13ba6f6c0df06b537ae12987209bd326cc6f3c8b113ca0cbc412493b93f224ea4e1c9f91385379610f835718ce305a6e3cc850b612f564c989af127d2f4e4c68a0913cd22ae5558aaf0afe1a2432980a501461adc5e988ab158620c44f989f51162229c4c589811b62033c0a78bc59b9e2a5a455c6bb1156210a456c3c510a522ae5e98aaf15561a2432980a501461aec4558a9f17aa2a5c0a7838d019e2a6c197883f15562abc5e28ab7043e0d6c49988ad130e36c25e2c57f0eaa1cf45538abb091e2f146d84bd591562a7c2bf8dc6915715fc1c58389152e2a6c08885df1316264445888ab122625fc4e2883f17aa2a9c0238de317b22ada6f1c73d0e9e2aec55f8de184a6373618c827a97ab02a405187550e922adc55d86e504a616bc3918451090a13a25e9c10715562abc2bf86891b9a2aac32986890d762f4c54f8107155e15fc6f08bd5152d378654f810715562abc2bf80a50146021452d8129065e02ec0ab838d1536378449f88ad1326177a6f0c38106fe094c2008abb1596377e3e9887497a70294051808514b62f4c6ef8ac3024e0e2c0ab4ddf820e2abc6e5c57f1b952f4e0838aaf019e15fc5e94ddd9a4227ca6edcdc313e537664c9811108060cdc456893f06fd375e6428db09bab033c06f836f153d374e4198ac29ba3021403380cb02f9373e08885de9b9b2b0c6e5c5df19d733ac4c94dc9814a028c0428a5b029e031c0944dc781be36c46e2c97f1b870444458898b0bbd36e66dc83589b830fb420a4dbf86321fba6dec6990dbd36ee2bf85ae9b7334844954db78b4205ea6dac7b710e536ce1c488409b6315fc2d84daf98b21bf25c8c825172220ca6d6c66b10c9255e43f8860915f22bc4ab4dab866e0dfa5c9cb93136d36a622f86fa9b4f162444a4da58222368e201837e9b4322344304d9f8f02219a6cec2530e45366e5d4837e9b330d0c1a2801e9b2f295c50d809901a603745d64c5598aa23926cac5e1096e04da6c9c1e301b604d244bca03112d22f645e80829b2312142f04d8f822217826c6c2c7058210ba6c5c11107013626197837e9973037c65c4d87878e10a26c2ca5714360264084810d1735360e19883c706ad36063a6872e9aff22ec0324d7d8d121b7a4fbcb9513ed35ee2bf8d7981be16c26bbc4610df535d620083ba976731d437d4895912a2eca6b9c48f0bb935c641680df1ae227f2507ca0f1ae331ec2d84d6f87ba214a6b6c0df06b135ae23086fb18e616ba659c599196535a6500897087f71114292848087f30fec03883f89acf164c3254d6590ca218c3428ce29ac703140914d618a5e14ac3854d5f84ca1cd26aec7cd04ca)) (q (ReplayFast.packedGroup 6 0x281e5048a0710a13bde3e9887a9deb1edc43d4ef38f6e1cba778c2590dda1c82777c5750db53bb615a83ba9dd7125c2f74ee98d5221ea76dcedb0e3d3b9e2b384e89dcb1d5c4204ee3878a2142770c78310a1276e3c18ed8937f276c4df4edf8a0e113a76ec58716793b6e40f85e09db31fbc76bc8511dab32944ee4ed388ea1c2a768c3c3077606745dc4ecf8f021fda766c79d0ef13b2e3c087789a171eac6854ec98dfa1c0437384649d8f164c33888651ace3b1632482df033a2fdc03b4ec3893a1cd220cc98b1b1d105e20c8091082d3b06247882d1bba178a75fc6850d0601da75ec67f0d0201da75dc53d0bb93ae6039807507ed31764178c5d0e453ade1b8836d034e03fa605cc0b1d6b00c43874d6b8dca35aa759c3371d63100c1be4eaf8eba36ca4f3c9e710492fb61298bec98db31b42614cf1808233c2753c7c31d4d3ab63e8841110e93aae18f87d110353aa601680310ba133763038cdc9d4f220c752c69f10e53a8e2c885fd0b9d3a8610f8e9b1bf13a7e0ea85f69d3b067432748c79402231a74dcc6706ad347e38f8d1f0df53a6601681a719c52f4e4128bd30bb93a5e01680310ba5397655d8e6b158e26045618ab7125a061c3298667155615fc41685b913ea11845048aa7140e213c3c18abf0e8a39724e7ca01139d3a56198835698e716bc63986fe9d2739942ee4e9190fa21ca4c0c1870cd62602746c883107d26060c3866713013a2618c87f690bf02a40518485091e217a4e2c3690e1d26e618c87f493032b1c4968e8915761ad405480a50ca62aac2bf8e4d0dc2187430c8a97154e123c4dc8abf138a3a3438f86eb0dda2604504898d1b1d3a3e1e288569303260450385af0b62213c22e878b1b2d3a363db8873159527162bf89c513c626446c749b9957615fc24789b9156e02a4053874f0f2a20724dcc0a9014e1b9423085af12fe26044c28a131412278c4df896713721c7c2618e710f6e011c55f8a9b0eba206a745c63b10513a2635a8e8715953a0e3c18e82930727e44c14e87910a2f02741c4610b5e2e565ca8982936f27e44db48e593f22392496ce83125a2b0c3018aae9d0b10a466a837e9d071ad44968ac30152029472686e09d030cbc73f8d6e92d327e44b4492d925a2aba5ddc5fb177539fe505893b06fd25064ac89409cfb041c2fb4e7b910e323a496c1870cce24b273cc08500ce24de064817a925b061c3358aab126e2b1c302892d152d39de00d84a5024617da496c1870b321ad40428067125a2a7c73b8341068a36640bd8c8c9cef061c73ac599105124b641689f5141224b419780df1ce70f741ac4e718dca1e0c6bb4e6d8f6e1de249bce6b158e061c35a8653126e2aec41685990bde12944fa8a09140e39b2737c4610b6d39b67378d99943e296c6cc88289bc70cb441449379cda041c7358ac7030e166435a86530bde2b2c41789f31bc6284c3db893710f621cc200837f066e18f45514de3890a1c542cc808514b627d44fd8a0913c6281c4e2871f0e4a1b941248253109e2adc54d87811bc6358c4144de38b32029c0518a5b011204746f183871cdf35bc54f4de3853a0a543ac823b045e12ac4148de3069539b60c385990d6a17c2735c66b030d39a6200842c9ccf1f244394e6597d22642623cc47137d398e00d801d1cc30d2c4144e5f8a1a1dda72ec0a9014e1e0472dc7c1102d396655f8e57910e2b2a72acac31c9b22145654e3b84c21cc20c3c1870d6a02a405286531c762b1c72686e09ca728245038d6e9ca31cf43984e4f84920e0a726cacb110a18f45618aa31c97320c65b4e4999d6177271dc1870d6a02a40528e3b1595391e25285ee9c8b02a405286e093c3278c4f04e4391161b82720c88b107d38fe22885b89c7b12ec13e4e3b91021b8271cc3451051353e3a88d02971b16442f7418795661ad403380690d9a061c5578d4f0bf22b0c34386cd0ca617e45558601154e181454b85811c6e2e3455b4c6f84761d043874987930e31bc1ac4b8d8b021e744188d7113ea2a7c5048b8d130211442d74b8d943e296c431871106c608d45c64e3788c216e664285ae830f1b3455986b50ca6161c0c38ac30c1e18645558aa70b722adc23085af12fe284c4df8acb10e61edc3e98abb1c6b123c67e498b97aa0dfa2dccacb0d9a01a403381871586183c34386b510ee100430e8a971556194c2dc8aa313162a7c710c3ed1871385600c801d0b45262e08880df065e36c41bf8ba712fd16e635a8877010e02141cb8414830f1b3435a8653030e16e45558ab315961a343458587106227d44fd89f31412278c5098981138a24dc4c58db10b5e38547104e318e821c2a70ace31080221e43db8e150bb638ce1bd87249c2b295c04c8a1b0bc2123c2498aa70c362a5c0698b9b1c2938c652b8099143638c42f0838306fe124c19d8b9a9c63295c04c8a1b0bb6044454b861b154e114c5f78e2f8e463896410837c92e30dfc5f7837c9197232c04145b99566061c565868b0b0e1b3435a85b90c1a18444b88a969b0b1f0c43c497192e221ca62fc1111843123c2f04971954e20b44fa8a0913e6284c4c589fb13c627144f387b70fa620a455d832d091e30843928d850bc122ee62f882c830f061c565443b8e761c2a0c3cab30b0e1b3435a8653106227d44fd89f31412278c509898113c2262c2ee81870cf6) (ReplayFast.packedGroup 6 0x2e5a7c9c78110c13e461988825126a29aa7c7c4630b5d25ce27b889b12e53e3637289769f1725dc3728b4e9f131f4c5a74f878b0e177a535c3c714d53e1619b837c9f070a9c3bd4f818d621acc00b4f7f88060f342134f7d856a3b427bdc1110bc53de60e9817c9eef011c13e4f759a1601dc7b9c4790e213dc6181830704193dbe13287389edb0ad479387789ed73c9c3bb4f69812a156c7b3c77f147a0ada7b2c7450e5d3d8e021803f0be53d862af84b09ebf024c2af81230be53d760e9817a9d6b00bc75a4e1996da2bf470c8b749eb71ff440187769eb311cc2744f5788d213a27aac1d702513d4e1a1882880ab028c02a4f51801a003c1a54f4f82222b627a6c01d041614343bf4f4b8ba206a42e54be1868a2f82541c6b50cde2a0a7a3c44508da2a3a53fc019068a29fa7a2cd0110a139de017802d06e9397e02180410e712a4e37282530bb325dc39185d907012a3e3bb8a3d0f692a2e3888a1984062862543c21f18452a0e31c8673147a01da53fc0f314f70dc41b782db048129de6bf81b3118d29ce3098a6f8e922112535c33114cf087c1ab4a638806109a52fc59308e2296e285844e94b3184c528c755108928f63bb82d30efd2866167823e942b0cdc201825306fa284e66a842694132e3c23c8e5e9407087460a4a01865e3d1a4fcc59b1ced007e524801e93df28e44f749ed946a27b24f5ca5113d527a652689e893cf29544f349e5946227924f1ca2913c5275651189d4936329144d849af948226ba4d5ca2513552676516899c933328f44cc4097943e025a4cbca1f132d264e50e8992807b00ac01e4033942e00ca4a6c021129927c617b8f4480ab00ac02a405180560142029c02b00a5012e04d804a8093026c024404d81360132025c0350095012601a8048809b00d402640979432025a00bc017012d005600a80968027004c04b401f950e007a4f7ca77003d27b6539801e93d72a3c00f49e99516007a4f3ca93003d2796537801e93c7299c00f49d594be007a4d8ca83003d26be53f801e9357298c00f499d94d6007a4ccca7b003d265e52d801e9327296400f408d811a007a045c08b003d010e021801e8083010400f403d807a007a019c033003d253650a801e811f023c00f403f807e007a032c94d00c9002e4a6800a9223253448840839356020a450c9ab114123fe4d588fe917326ac45c48c193aa2302451c9d5114522764ea889c8ddf27c4377489b93e2226a482c9f11209236e4f888da916f27c445b492194062482481ca031205236650188d8923f280448f49099402242246fca0111bd23564fc88d492ef28244f340b9941202e24aeca0913312516504894491a7284c46949599426265a0e2c9590389065e4ac8196918b2564462494992b22522474c95911d123364d788cc92b726bc4ce48f5935e264a220c9e3088120964f7882491e727b441248d593d22092469c9e51049233e4f588248ddf26c4377454f92ee153a220c95b088123364ae8440838b23d40e2419791e6065a05cc8d30171231646a80b88107233c04148c1919a020a032c8c500c922fe45f806491472304032400b9146002a450c8a10015227644e800a9137226c0054d1f8dca347a5f7c03717dd2e6e01c8b9a9cef005c73b4893804e224a62ec6e518b9211e1c688469d871cfc7614efb871a3bea663c341198d30260218c08823300dc08c431b813e0c6a0f2c09d03c9039601280e481cf00940734227804e089a111c027044508a60138228844b009c112425d80720972233c02908cd119601484648adb02842b6404b8046012a024c023009115be050856e809b008c02640e3804a038a7a2c0a71e8934560218d149ab300c46ac4d538062354a6b1c03f1ac512c602184b08953010c25444ad808612b2257c043095d12ae02184aa88ff00c423f4055807a01522bdc0a90af503f601680fc820300b408040ff805a03fa081c02d02050c9605383248647029c1914329814e0ca2195c0a7065507b605281ec80a300f40284053807a014a5ffc04317fd048e01f8122824f00fc0934125807e0492135c04104d5099e0208266825300fc094447b806211ea082c02d02090c9e0538326848f00bc1234269808209a2136c04104d91206018848088fb00c423e44838062120a122c02f048909060178240848700bc121423f805e08fa1fdc03107f53d263ab884491271b9437586ed001608944498a0112013d1e410833904461bf27a2c2cd064d3d0e03a83fe9e8314243244f3f8a121df279ec4a70e713cee40a855710393ce628487d50eed03a607481ac9e6f14242b24f358b3217ba796cf2d10613cce34486da9e63013c0ab4c638492318a497c9f9125d3cbe3cf87770a4a1c2a796ca0713e93cae0e983bc9e53161c59d4f278f321e6c03b4f25974a218a463c8c701053c8e2478eda9e431a7c43b4f1f85920d5a78ec3e510a53c6e17a82f306f93c6606d83e506b13c5e0c983589e2b373c4118380918701944d588c29e27161c2ee4f11904e0ef2787c8150a5e206a786c45109793c2e197811107022f542f14ed79dae1fb2784c249020e0e0273ece7d07013c1e3728b3e9e0b127c6c04897912e002a4b0c9f112c13c0e17482e706f93c0615983ba9dff0f141dd495f9406257a423c7610c3e211a77ec209040e0eea77dc04f0c3e055277cc11115a9))) (q (q (ReplayFast.packedGroup 6 0x15fc06f89870b6545a62bc84eea2cf110c25851658b0e23528b1c19d07fd45860888ae4a2bf2704390515d86fe2f2e5e58938a2b70ef416883c2a2b30cbc8abc3dd1d4145561e68f98a2a71fb48a8cc57105d453e0e386daa29b08ec386514b87ba087c8a150a78ada429c4bd514987c2078c217514786fe448c8a2c40b118d4306428884f07c20f7c28c90c0a28726dc49791418dfa44fe4108356a1d719ec430886505be43ac03b852f227b1b6437181cd03d943ae0d181a721d544ee230858121b3436437d513984761e843cf836d06e2069c03b51378dd20ccc46a4bab84322eaa89ac3e30f1e2142899c6e9066625da898c03b1132449a897c591225b17e42e5512b87a6195c1ac8c710b6144a60e78122a24f1524892c1c3172d448e1bf82f1070144862c484870bc1447e068833506b132ee2e785d1035632ea88ec759009e13b288dc015002e00fa88cc02d0062175288bc5f30abe345288ac4510b95444e1ad8c6718a110ee23c843aa223028404d84c71549443e2c08630a21b02ec07e510b911a2192884c67b0cce2d82883d0410739441606f9046a20724941ac510183ee089287fc1890cc543f64c785e09c4f083c71350fb91d2265287cc7830fed43de3c187eca1eb1484842c8c3210943ce3298d6ea1e3252450850ef98f623ca876c311084d43ae445867b0baa1b8c36e85550a5620fc26c857aa1d33a8c2e8867921cf1334872c44308f9438e2c986670b9d43862248559095142d64e1898f2169437e63885b2a1bb1a8434e8ff0a1b7159c37050d997ba233a86bc21f04f14356050809f0fe9434e05280a9125a1b7a656c7b119594346809821f1569433e0d086e29c8b117425e46b58d6a3912866c02d006228d433d85d48d6b029405486b50dc5432e33d90c98b22173a863c50d151d431601d80370bc1430e459804aa18315b4032897ca17f18d4316816302be19545d6468f91822e5c4d4868f0b02226422e86550b5d42f6281857aa17729ac5ac50b98c1a199c2c9903a973b18045ce50b7905e2df285ac48f21671c7c40f85dc87ab0f54858c78b10a142be17582f304f542b61648850a157094c7c2424d8dda093439050a9888a149423e50a792be226410e8ec8a14b192c851d06b0ba5336e3aa8cdaa143041c6d1496592ca12f284fc5810b5d42760679046a10f121c843509b819e174a84cc6e516e9425e2ff85ce85d30ba413d50958b2619c42e7506da0da0792849c1ff0545424630f8a50a11f329449c508d8e1a1c443aa847a9a0334046b7508b8afa1742844c4770ba1421e2c485dc862b0c543c587eea10b272c3c849659a422592841c78f1afd420639e8844a0ff15fc2ee4a6f8c3e29ba83ec607173941ee1e38faea0df41bc32450798f2a1c2a83bc71120eb28643be48a7820e229a839c4f70c6934de1248d36a0e3011c261506f83a6193a836c8c111f941ae0cd80bd01f941a64a28950a0cf094c4178ba91f0941861989060a0cb1cfc67950638f3a219a830c3d11e2d417e24284c4a0bb0f1c1cf505b8092131282cc3d510a20afc1ce50578f1e280a82ac2531929414e22e84c6a0a32a7c0098017002a278a827c5910ba141360dc80b302cd412e102882893430bbc15146638cc6228c4d050498326411e5f88358a08b00544d55043802a27a2820c1f3057a0a8a81fc0ad0b16177a25fc025004612fc09b503d88ee1c4a81dc4770b9540e674a83cf206f08445d650358b1602cc2ef503388e2172a818c8ab0b9d2f1e2c28bc6a05f2fa4467502d8dca3792815c54b0bb9408e4639023172d40a606e813aa04f219443187b3177d40963a28cf2a04735fc22b8896a0431ba437388968b07160c2c28896a03f081c15b501d8f3a1c3280dc61f200540662bf8b56a02f261c6d850158c12127c2f950138136027c13e501182b2192a807c4610b5e207c60b500d85d60bcc13b500b887225da804c58501b2371a22bc58308ae16ba803c4610e0140163038f9aa0071d5441f50018e2229027ffc79d14813ff63ce88609ff70aac3bc4ff98afe177a7fbc57f11a93fd619883d11fe703841ac4ff1802e004c0204fef808e09ea7dcc70f0e1608047dc4fed815e059a490c921172d3fae3ca8fe49fd31e843884fe7808e131a7f2c73b0e193f8e3ce8b6c9fc31e7455b4fdf843e3f765f88e949fb726d4763c21f0e013b1643288611d8a192a74ec67110c21e74338886510c20b7c2c98e971d8e3a740d3807717ee193c05e8f5c9d3b0b7c2c986711d2e173c2e986130a6611f403b84451d393f663758fd78dda2e627eac6551f1d3f4e3ce8710879f0cc41e745ab86b6207c2d586fe993f327c5354fd184061c427e7c73d0e1d3f362c1858511293f2e2c7889a9f931a145d24fc780ca27327e2c5fd107d3f0e55c8a81117937ee10f89b519d21bfc6fd835a9f8316344bb4fbf84a209345cc4fbd841e1c327ddc70f0e163ee616e823e879f0f3c7dbc21b06ad3ece3ce8fb31d7e21827dac58f0b1a05845cc4fb38f66218c16d82d10e221de43be84710aba356a7d8c451041e1c3a7d7c319084d3eb63a7883e9f57059c0728fa991b623ba7d3c56109513e9639e872e9f4703dc2ea4fa197e229aa7cfca6b15f93e760b18bac9f371d2441f4ab39566005c009801513313e6618c8a149f2f1b943e98b5a9f2b20c45af45478a8e) (ReplayFast.packedGroup 6 0x290435b9195146a0cb4018802b0022003c0068a670c0e13b44228485093e26c43728c1f01be288c1c689ab043e0f741298c1d06ad307e3728011001e00346a589ab043e307a6a5c6b7232a28d419688270022003c006838d07ba0d644978a0b233e194c32b89990d2a192c8948ce694cf3ad452086b7232a28d4518846114ce24c44998bdd18f6352c7398a251ffe43ee30188449fff1adc8ca8a35104e0044007800d071a16dc329865713321a543258603225217c2739ceb514821adc8ca8a351462118410f86ff1b8b207c2d94d4b9462299c4978a0b12622f7475a8a410d6e465451a8461065a287450b8011001e008400680df01b20384511860b108a0e344d583dd233e3b1c6f2865f0f1e1b9c3748bac94cf3ad452086b7232a28d41968011001e00346a580df1446182c422838d13560f745334d4b865a39ca35bc32d0022003c0068a390d6e27ac7ff8a351b8a278c8c789d521f629048db8a49111e352c41f8619146211848e0c3dd22d5352e06f8011001e00343a1875b0eba26c451889ab043e352c1ad50fb801e00340088dc513c63ffc51a918f13aa037c51c857f006200bc38787550e7a1d5c51889b11356011c24781111b1e43ec09b4d4b891e011c06f857f126224ac499896b1a4231ec67084c51ae616c46a585670d12194c0ee91bf8dbe20dc36d51b7801e00340088dc513c63ffc51a918f13aa037c35b89eb065a1e0c8db8f459e8a0d628deca0b10a146de0068011001e1adc4f58dc507ba278a8c7c00f001a00446e289e31ffe28d435b89eb065a00b4015861d07ba46cc41f91bb003e46dc0ee814f1eaa04a40ea918ea3771d3c8d28a40a36f46dc007800d002237144f186b713d60f741c689ab1ffe0cb4037802f063210bc683c95312a224bc6528357043e341a8dcc7831d2146de30e91b5801a00b401581572347054c0f481289b8b1adc6e291a3144537167ff8a351b8a46ce4428a54a3630c645314fff904e183c7544dc5865a28e40888341145a3ffc201837f127e23d449c8c6b12820044007800d071226ac35b89eb0afe20942f08485236220fc6e28a410eaa1cf4518842313613716008800f001a371437289e50e9229128d8c011001e00344d58a39107a18645188423148a46ae39791918e6a1f5c1334fff801a003c00886b713d628e4196806f005e39dc4208843078a183c30c8a35146215fc8c8897f140a3714683ca411a0e42326e2c57f143a285c008800f004200342308dc5148a1d2c3a189ab003e1e0c86c86e70dd23ffc380821d0b6636ec06e80d30cbe2eb28c8c111065a2e9c690837f1b9e1004344918f90ee29527ffc57f0222287450b8021136626ec5d38d2118f60dfc8918dcf1b1e16cc89380d3112d3716372848f0d7323cc47a8d8e8d6f28e4008800f001a222c35b8dc5108618744ea88650d7228a41a0918f14a91ae61e288271d2e28d4196800f001a0d346dc834b0d121ae26e2c88b0d6e21941e288610f02209c74b8a3514720cb4008800f001a0d844f18dc50d123ffc5208db9144618741c689ab043e3a841ab8a4512623e6c5ee8a3108c23b1a6dcc57f01be36e46e74e91843e0c648a18953084d3716007800d11161adc432836106961ae67488a548d6f222c51c8011001e0034329867b0cd628d44cc857f23623ffc52086b713ca186441f8f9b0ec226c44d586e50d72371422d91b28d7300c401580110d723d842744dc58dca15fc6e28a55065a21dc74884011ea246441c58a229b8b0cb450e8a1700421a2c52a8877080245d44b846b78cf628d451c888b001a00440078fff148215fc329832d08c216bc4bf8ba71b8a20fc30e86b713aa295443b8e8788022f6a6e2ca390cf628d400691b11ffe2904329802d005620f474386890d7a37145118f55029d3a1e3298a390cf628d44458fff148246ac5228e8714a946ce2d7898517ba1bec6398781043e218c1b08a28a35715fc23085af12fe306c372848f23561c7a8d8c00d0022003c44588430c3a1adc4ea8a551d22463a6e2c57f08c237142d74fff802201bc01786f11ffe42328d7ca410f3a4232748c87d10ee3a441848413235b1f6404b51ab8f6e21cc52a51a98f06007a8d3c35718e331c42d751a58022003c00687430eba1d6c4d889ab205a28c28d1c06d00d60d041c583fd1ced4686231845b1759467e008800f001a32dc4ce83411ade278a8cec7810f0640028cdc8d3140946660e88414a32f28a41a0899ca32b209c2fe8ea8a31f21f4516832d0022003c0068403231e1a248c891938d3e27ba8c8ca1f0022003c006811106fe24fc47a8dcf1ff2161c4f68e9d1331463e516840310fa210c1968e910c06183c30c8a39146a28c42bf811106fe24fc47a8d8f091e46363e98a44a31707b436181cb10ed46263c783df10b143262fc90c8a30f1e843cf8076a30b094c3758381022a226a8c1c0f906dd46061e28372a2ff178473287228847094c088848f008e363c4c88995123223a44a0827b0272108c1c1517d8eb613c2258c44b0aa612c28bdc493092a2e628bcc3f307ea01da60cc86310c20fcc1fa8c189a5f218c430870d035634ba8bbc97f13122e9c474837f084204d28b9c3ef07e245ca8bac941104945ce75f80770a6621828b8ce9d0ce2219443083ef07e214cc03b516385b6458a8b7c1eb0dc545b634485dca2d7)) (q (ReplayFast.packedGroup 6 0x266435bc5810b610636216818d084d0d861968011001e00348e2801f0d6e27a48ca89f3174e2f647a891c706fa09248e9802b005e31941868319144a0a548e691530f022954440887710c60e9c1b0834aa39b474c3db8a55232f22044394c6597b2471c008800f001a46544ff88af13f627848e991c5003e1fdc2138781078a319452a4bd98022003c00691dd146a465c8ca89f3174e0cb48e3837d13fe22bc4fd89e113ea31ac8e991c5003e287450b8031004200bc8e6831123b609548f0842d084e1e0428d8a31078a063438888671afe29043298fcd17b147367a8832d0022003c006919513e62e9c8e3837f23ae477451a9197020e27fc45789fd19c227d463591c5003e209c50e8a17004247344f785f123aa18044ea8a310ad615a45cb889903c60374214813b032a12ec2db51cd9ea20cb48ca89f3174e471c1bf91d723ba28d48cb89ff115e34844fa8c6b23a6287450b8021239a47a48f58d7f118e14fc75d51eb8a2e14646dd51e9a3ce10a40c7818b1b61479e0ca81911b61475641391d4a3af041c4138011001e003408b810d23ad479630485f0a3c30924036802b005e0b8c127825b064e2894522874d0531465e8e38011001e00348ca89ff115e471400f8317232e109a8e3cf5123a6100452a9193910221da8c6c6e523193d4652a91d3001e01b47a88781238e478443091930eee1df43ed91e3875a0ada8c9c01100de464a8e3d1d3002201bc431886710d61ddc8c9c55b0c7214327a8c011001e00348e2801f065a287450b919513f627cc4ff89e1174e22bc8e3840106fe3d448ed87ef0fee10b421385410366063446388f7232607927a8c02b005e0044007800d232a27cc5d3832d08020df4124830d238a007c18c8a25052a0dfc0ec919314460e1c7a884110d46025a8c9c011001e00340889192a38f4784008800f001a46544f98d21174e27ec5f489e1238a007c19688750f6e1fbc78185630f6e1a24008800f001a471c50e8a1700424774352869f0d3228d404b8a39133216043ef85df0bba26c408b8ef122f5478644091d2a32f0044007800d07920f648cb51db86223c6c3f751d3801a004400789eb23b626741a089e3232a27d465291d3173d477e34c8876a3b7476c50588a92329476e8e991d1879a21428e3d1c70212288c0068011001e04544f78107104e18142f8869f14a9471e19691dd146a47448ed91c6a3a3465419689f3174e0dfc2008d2123ba28d42c28a5510ee3c8434491d0a3bb0044007800d0d6e27a44138031005a174c329867b13d6474c70551db8022003c006919513ea33a452a832d110227ac201899d0682278c1ee91d981b20d628e3d1c706fd475e4f78a2323ab18142f851d38022003c00691c5003e4676018802f233947462ef8a38a39f08841ec8356a38b295444391c4a3970acc3bc51c5a38a295443a887303b2004403786990d46472a8e6c827006200b4008800f001a161c2bf899913da19c42e951cb812e14348e4c3010efd471e5d49194a38b1f0c52a51c3994a1bcc42751b78f824092379cc6b12ee1bcc2d751958022003c00686b71ebf20c44f44e85843e36ba73bc02d0056055c0a981dd020e3a1250ac69f191d26ee66f84288d6f26ec5148a151cee0d0435b806d00d60ff43018c7899bb3f344808222942b1adc3018a1498ef1cbc39a87cd04cd28568db8839137628a41a08a2d08060044007800d071226ac1c589d506c21adc8ca8a35065a209c66e801f1ebe29146208749148228c40238461142a27ac43286530cd626642c085af12fe26145d3896b06fe31dc2614f5f937628a4008800f001a0e244d58319236e20e41a08a2d08060e2c4ea86b7065a094c1be893d12322fa413d804713ca1d5452086e50e4229543db8ea499bb1adc413801119ba1d0c7af4a15879a0c6450a8f7f148a25446208ca51dc229028dbd1b3107d299e37386e9112926ee006800f0022299c4f5888b1375463e14d829f05f20c9a4ddc6b71376437e301883e93770034007801114ce27ac35b919500de00bc4dd91ae9fff118460b835b103e437a4ddcfff14621adc8ca8a3508c20034007801114ce27ac196918f0e9626c437291a513aa037c4dd86fb0f0221844318653078a333e4c385b693770cb44dd89bd18f624d41ac8ccf0b6d469e3298864a34b182c8cfc38d1085463e7ff8a310d6e465451a8461001a003c0088a6713d60cb44d5821f231e26ec4de8c7b126a0d5c1e288650ca619ac84f8998a31f087c230832d1d8e305c3c0881f10c2218c32983c5234d3ffe006800f0022299c4f5832d0eaa1d843a4875b148226ac4d8801f043e3ffc4de8df90f02218c1e283571262094c48c9157863209da7ffc91d1d6b0c6460fc25304ed299e1968011001e00345338c1f13ca1d543b087490eb629044d589b1003e3a6e3c19156983f46cc60f884307ba1adc8ca8a351d6a29042308a67065a0044007800d234a007c3c18fff0e9626ac10f8e9b1d8d3ffe008800f001a007c35b9195146a3ad452084610966299c4d887671ce20e344dd89d518f6037c7ff4eb5983e299c35b875723663ad44214f5f9ebe17c42f78d63012612aa7afc827002200347af86a10956358c2f94eb5869a209c50f8a551e421a7c2f885ef10e60e3c08f8bfe9ce732946a5c3dd10b1307e30186b6983b39c44d84a679d6a) (ReplayFast.packedGroup 6 0x85452a8885069a01b40358011001e00344f583ff1a0e0d840358011001e00342008403133a21dc1de86991ef1341e1ee821514aa2214008800f001a262c51185d70c3a46d41c689ab1a120cbc016802b1a0e10a40ee814f020e3d547408fcf8ca61b72683c3dd002201bc0178d06842b342451a898b14460cbc008800f001a27a47e7861b1462295441989f513e627fc6748ba7115e3fcc367821508123c0c21681e511f223ec45b90528d9f0cbc205811706fd08561978d09146a0044007800d13d2262c5118fcf0c3620cc4fa8ce91fe627cc69089fb12d628c42bf834d143a285c016802b042a22d45cb848b0bba178429f8107022a12f4262845d08a601241378391029a1b5436791a706ae0f141ee886513d5469e50e8a17004240de10d9036842b0cbc6848a350022003c00689e91316288c7e7861b14aa20cc4fa8ce91fe627cc69089fb12d628c42bf8a1d142e008482988b3116e231c24585dd0bc214fc08a84bd08ba114c45f889707b208541ab4ff387b63fca829c83313ea31ac50e8011001e00840069053078a0f741ec89eb113222048d351ed910e21ca829c83313ea27ec674896b06b20d5c06c8a1d142e00848f68897042208540249052a3db28740108453090e36ec25e84c30a3247f402451a788ba469c6dd5053913247ac8294fcf9a120044007800d13d2175c89385a314aa0d341b0806d00d60044007800d0d323f3c200840310ee21ec4ce888107fe0ef41dd817723593f3e4c58a23069a01b4035802d00560044007800d23da220441889eb07fe27cc4ff83dd174e22bc2148fcf03ba053a8f6c98b14460cbc016802b0022003c006883113e627fc5d388af06fe041c0a781dd08520f141ee8dad13d546ce6ee8d729b0f100c6c351ad860646b2893c36110513f3e2eb832f06c20044007800d020e04a40e7837f03aa100c1de899c9a13262c5118011001e00342d2861123e227ac88c86671332161c4c58a230bae46d488c865307ba0cbc0188011001e00340178e17149a34241ab838d1356087c5208cdb0e221c3c3a78a310f0220e400f88570632281476c8fcf14aa1edc34488729d2f1b944d84c1d8e9621124c5c98b0ca60034008800f065e30744f491b313d643344f691ed147204441ee8a1d142e008441889f513e633a45d38d21223e0d5c1bf9123070207c474b857d223217846e7860d224e28c489088969d2f194c74b51ed806200b42fc85910b9946ce0068011001e30744f4898b0ca646cc1e28865110229528d9c32f143a285c0168011001e0084006910513da446474b90c90c1a15f451c8831146204444fa89f319d22e9c690911f06ae0dfc89183810bc244846e781f1112e449a4c5c011001e003460e89e9131628d406f91b3133216046e351b3801a003c008832f183a27a44c58a35219a27ac33580df025620c48828dc713ea0f142be857f18d627bc34a864b225246cc4f2860119cd46ce7379063148143361ee910493170044007800d006200b44c589990b26199c2e9498b931629540068011001e100c4ce8401183a27a4095834d2366433470b89eaa367188c006836100d61a8c3528f79012e0acc1e1498b865e47b452a91b30d3e28e40888587131547b63448a5523670044007800d02560d3486689eb1d02041c0888c9d13dd43362d2806d00d619ec866888110ca21cc1fb918b10ee1b7c208841322ef155c04b4f939ef2025c18183c2983b0cbc008800f001a307451c81112366222c8f680df1f2636e44c383591b2a1a24329893313ca338430c813503ba1b727c9cc1d147246cc8f680df02220cbc7c9917717b146ce60e8a3902220cbc008800f001a27ac1ee91b30c1e186451a8a311b2b037c2bf916b06b224ac4998d2119c236528d9c00d001e00444f583dd00da01ac1a683ff183a28e4088832f06c200b48d98653130e27b48718e810802100c4ce8a55077a22147bc8876a4071d741c7498781be261c6bd51b387ba307451c8111065e00c401685d5146a037c6dc83590d1224cc670813503ba295444286dc983b180c7548a352406194c06f812b065e0d347c98359183a29048d99207908620fc3ab838e9f270044007800d078a0f744f5888b10c930763018ea9146a480c329812b069a0044007800d126224bc5ee8a0b1f2627ac60e888f1742007a7c9c93117ba04ac008800f001a222c421883f071e1d2c3b089b114621b942308f930df5480e006800f0022480c4f583dd065e037c902cd0106b146ee3c18858983b0f74197834d0022003c0068843107e0e3c8dd87570ec21d2c00f8a41183a28c2901c60302560cbc1a68011001e003444591ed108620fc06f838f0eae1d843a58a41146226c423086e50b6e26144c48bdd126a1bec7028358a2bf094c8af4fcf806200bc6908d731f9e29127ffc21f1ffd48061338730a3ff099c39c51fd843622628fdc78d1d8e147442751f9815e0592858c3e3216147de086837ea3eb20c46ee85e0a3e7164c2e9494b9146252a8f8c00d0022003c4f68611219947be2fe8ea98b223aa28f6c011001e00344f6860f2199478632f884ea3bb092c15151d792820e024c5c98b1b9d46562c09194a3a72e9c1c051cd8d5e19228e3c71f0e4a1bac5f7519581be44aa7a8c8ad06e532f61298cbd105d31965f58f84864b0bf41924bd98022003c00686530cd6)))) (q (q (q (ReplayFast.packedGroup 6 0xcdc4fa89fb13e627fc4da8c6b12d62e9c457837f084e10a418c8a25070e2754088812d026227bc2fc8601146a28c40108a4518de29042308dc50fd6131a010c02b0022003c006806b13d220d44fa8c6b00da28a47548a2d066e29344f98ba706fe0d84016802f06e20dcc1e289ff115e109c18c8a25070e275408889ef0bf228d4214812d17b21804518810903c60c5c7c2894504b200842be8581073e266452a81590d32192a010c011001e003403589e9143a285c0108dc70b6614747aac453175937162308dc51aed29360368a2906c200b40179181149a292452a84011a9b1f0c612c88710e92936008800f001a01ac4f4806d1452100c4ce8ea913d64674796406b984a0044007800d00562934008800f001a01b45148361005a00bc1b88389135601ac00f8319071627541b983c502223534509837e9a9b0044007800d00da28a41b0802d005e0dc41c489ab00d6007c18c8373078a00ac41e8031066e267475489eb084e254465288510f063532035c06b14a93d463358ce49c8704447fc406b80220034007802b00d6293630189ee80d70044006800f00d626c40368a2906c200b40178371071627541c489ab0056183c30c8a35146228e62bf84228e6f1a245fe406b80220034007806d14520d84016802f06e20e2c4ea8389135600ac41e883b00621c3c3e48a4100d628e40888a4d0c1e186451a8a3108c2390c1c182490e6e12a435188729c87011c49c893d127e31ac4b58ce111ea36ec7f381391ff2194c2b38d7d83ba35f2526c401195501ae301802b94aa0034007801100da28a40158337133a3aa44f5806b149a194c88c8a350cae3d544cc86991f5a0f1480089e9106227fc4578f511f2629244438e429f2700ac006800f002201b45148337133a3aa44f58a4d0ca6446451a8f550cae26647d683c500d61a6480089e9106227fc4578f931ea140064428d2b10ee1b7420981ec9ea30034007801100da28a419b899d1d5227ac42887810d3200c40178f5120013eb60368a2906c200b401783729ea30034007801100da28a419b899d1d5227ac42884290f06077452488870db93aa61b0802d005e39de1f68372949b01b45148361005a0044007800d005e3d444f68ea906e20dcc51c83c510a6282c508893b115222bc4188a4d184a0e2c73b89d51ebf04441c14f5180da28a41b0802d005e3d447aac06d14520d840168011001e00340178a0b1422260c49d88a9115e20c45268885184a0dcc6958e77078a27541c18429020e04440968f54805700ac52a800d0022003c7af8881110e27ac00f8f93a33a0044007800d184a27a441889f5194a01b45148361005a00bc77183729ebf00ac7218a54984b29544428e42805701b45148361005a0044007800d005e00ac49c893d127625044da8c6b17d2254c4ff8831149a0dc41b9838907160f144d589d50852109c1878319062607840f18a491cee223c67789b11f5a290437287231ebe30944f64f5f943a285c01087230e42152c5cb889908c6314437d82130a42160c2d74c25802200340078cef136247bc51c848f107e1d6c4f2402b8022003c006802b12a622a47af802b12a232941be824906fe041c0368a2906c200b4008800f001a00bc1b8837307120e2c1e289ab13aa092c1298111148a27bc6128ea9146228d467389991f2627ac7dbc65710a53e4e2c08011001e00340368a2906c200b40178371071226ac1c589d5008e0dcc1e2895112ba25144a989171306287450b802107da222c7c98a2d1882007c5208319073e0e74230827d057a25dc2d786e70c4e18ac85f4f93911233ba015c37d005639dc526402b86fe0df4083806d14520d8450e8a17005a00ac008800f004200340178373078a10a421381dd029e20d44ea89f5022204b4635894512ba27bc7548a351eaa27ac1f68a2d224e15f42cc85b10b6626644bb839f073a07f421c86270c560aec85f4f55801a004400789ef1d02339c4cc4e818b02195c2d84e7780da28a41b0802d0022003c006802f06e20dcc1c483c51356109c1298319148a30a45244d0987b23eda683c3d906ae333616084269447098c39b498b857a2eb210ac5ff209d01be482822480db01b4035834d00de0ffc52a800d0022003c10a89ef0d3e262c5118d07199a0d84008800f001a1004201899d077646b443d4d078c0a00b401581e9023e053a666c32f001a003c008806f13d60f744c58a23042a27bc3028e7714aa1a7c666810702860dfc74089410ca627fc36e88851ebd33361ee8605005a00ac008800f001a053c64e8ce703ba28d44cc84290cae287e729895080df01bc52a48a7999a10a204bc309083901be4c58a23001a0044007821513de181401690cb065e1a7c440887310ee390c184806f13d2025c4538143023e45dc37048a78c0a287c016802b029e17d40f48bfe812f262c511800d0022003c10a89ef0c0a0cbc016802b114e054a037c011001e01bc006802f18260e3404b89aa842b262c511832f0022003c037800d005e175c68482150c3a46d41c689ab14aa22146838e431eaa21cc04bc097231a46ba7aac011001a175c52a8d0906c21a642d188289c870d840358011001e0034200840310ee21d44ce86a30d4a1a647c94bed856610441e140978c3a2214037887310ee1edc1848bed148a33bc3ee8f9b012e15ec0f48e429a0f) (ReplayFast.packedGroup 6 0x216c6e483690e194a161e280a9014a1ad44408ac7079a2a8c942863d0db54a161a086b5014a028c042806710de1a641de817d01d6030c0a74f098bae4a045658087010a02241c390511e120f74563928391021ad2699c4011a653c2641789f3174e27d4674832f014e0294051921706b2083c06782991e12053a940c0a50146021493c527f8afe47d293ec595206549ee254872ea4f3055c0aa80bb0251061e3338186a4ef03e42e752758dfe20841ad527389de459c27852718f3e11bc3bb8561089d49be1f68341077541a60d48d59003603fa531c403066e298c834839ca4db0ad43be526586e20db40d39264a4d70d041b6926987d20fac03b526786860dc41b6870d0e1e069c299926585be01da931c8a513b12ede3b782dd176e3a62930c4110fb621ea92fc74b18d10f5e42788530f120f5c6bf50b398363484859525d87120e2c028525b88a616b41af8359059207d419a8baca4b316442fe85caa4af14d40d580769f9716347e55255a4a61a0475b8ce307de218a929c86510c20fc46715251974a0fd4432524fa27e1bfa926c5790c1a1b62925c5f9171949263a3924784c61cc26d4c78d1b5149160eb8122a487199c86452419d622c927b3c3450686397c1a08f670a521114224872f0e72099c63787470f6948fe01480270e0148f60108339113548ee37a913ea46f209c43d85f703aa048a91aca97002a005c00989d4a4670cbc1be44b189e212c4276523181820402917d22706fa0dfc129811115b948a65738b0b161a3e6457f5227969e42ac58c518789ba35628bcc461176545ce05380a3053220f414a5171910236f260cc317117900360068c18a27300348b8511b801a45ca875c00d22f1437600690dca04f003488d4cad801a32b27f8c00d230d3c960068f249f93003489c4d2f801a34ba65dc00d19753ece00690ea9d8b00347624f7d801a409a7bac00d1fe13db60068f749ed700347d94f63801a3db2793c00d1ef90236006808c9da300347b54a83801a2a0a045c00d011500fe006803e811f00340474041801a010275fc00d1ec5010e00680429cbf003472f4ebd801a3afa685c00d1a153ade0068ebc9d3300347684e97801a3c9a6fcc00d1d6d35960068d6499c700346714bbf801a2efa606c00d18192f0e0068bc280ef003403b4bb9801a2ee25d2c00d17492ef60068bbc9b7b02a40528dbc901306ac0cf83be89d700344138043007a265c91487811f9248cc4d79237245e37e430989e9244e007c41689f5136a3a5c2e984eb1d3220244325227a46626bc91b8df90c2627a491a92269bf348dc6fc860f13d137e60068fc9246221944139229246648e42e98041008648bc39a89b1135e1e04046803d105a27d44da8c15041e48ec03880fb13c637e44d5829910160c9a91dc00d2452265c5d25231801a209c7e49229246648e42e98997247548be91b92331f9248a441392310c26185c41b9239245e219291dc1a7174948be2e981a7245d48e6299847ca46327a49199231135d48de0069229132e2e944138fc90b9e069c4329235a46626bc445923113d148ce3ce9228a463003437888271f9248a44cb9231174a1e8c23e85d31f92069c432888113cd48c6006882700863f249148781008248544f1860d0b96114441889f5136a1bec76386e5135626c43a687349d2f0034020804308a2137437d87351d2d489e00686f10fc63f2491488270082023401e899710ca0f1416f9215174a2ef44f182452456069c4ce92270ba63f7c26e8299135548be1b280fc9f93003491489971f9148a633d9228a44b00344139224a45b149428651e385a2478a915c2d7064d489e41385cf17e2489a914d20f13cd489e1e2832d019e0d941ac89e2a44b17f47b15223833a05ea910c2d10ef9487e3db8738a43b19ec6d0521b859e0ada90cc19f02f9485e1978c90a24b14fc892521593ce00344cb87a51d7a00344cb8ba507ea484e4408864a4230dbc1b983890481483e4408860a41b118c22d8baa919b1f0439944f9986a124c27c88cca41717842a485dea3df305450191eea413094480687209afb177c6be8134a3fb077436f51f1843a47be1098baca38b15fc2d9821f236a116c1ad835f10420cd48f386fd11360b2c45f51b584320ccc1ad51af822204d28d6c75b20a5469e30c8f9a98eb037c63a46c78d8e13a28cec75d184d34066808c22a31b1f5c8e55177910221d2893c1cf02f931d62308c75149944663db8d2ca17f222c829c619107d413e25585f6a00304cc2164fff821e3ffa0e2c161080e07127ffc68d1ff13eb6189821d04ed09d609c827508593e4e247846120e13aa6366864a948b011c5224ea1880221da0cbc1e301ba065a5ecc3c706623a8252ac6570b71293610f8fff1042305a524c4550dce1bfa522c489098529063078885108528d63248a318ac61dda516c7d90d5a21ea514c7d30e71289643d87fd10ed287622985b2942f0c641ee8ed88b0b109c4288361994a2542036c83513f627846df402f85e200ba035c1fb03e20d5a017c2e7084d003600691c5149100b65ea85e080430cec008c58512ed003e09581e4801b0044007800d00d627a401089eb00da28a41b0802d005e0dcc8ce8031878a3cb2015c7831b890086008800f001a01ac4f48a4d005601b45148361006200b40178ea906e20dcc5168835078a)) (q (ReplayFast.packedGroup 6 0x2abc55389f513f627cc247845d08a631ac5f48d210bba17842d881c1015a09d461a8b9b0e4509d641689f518d6295c04c8a1b0dda214c6fb889523ce35fa053c02b1b822b1c05280a30d6a397430e861b0afe2b0c5538275014e16e4416845108c227d44f98ab718d632944ae8d210b62033c6cb8abb091e17840838dbd02993876459905a9b7b36f46e9c781109d36f63858711051a1daa6cbcdc1158e021c04280890fa621cc344869915662f16316884f09e626063c08776814f09d472e802b0d6a1874561861b154e15fc70e80a715761cec71b8ab6814f09d401586b50c362a9c72e87c3014d09d66e08ac70152029432992950dbd029e05380a910321e042bf8d6b0f2a2ada015cbc51ba62b2c13a86b5005615fc54b8dc1158e02a40528087010a02244c086190dbe36f45538689252a2acc6cb898d1b9d375639e88409b2f15fc6358ca50b6216bc7db884f08a2118422e8453078a1e041658ab71b2e1c2c39e883d1576375424786ed065a2f4a5e2c275015202945e286890dbe26046e08ac704ea27d46528bc50d1202a405286df0ca600ac2bf8c6b152e16bc4f98d210222178421985b101ba1ad42eb85a50132286c31084b310a6213c28f82cb00ca365c4b183392057470c2334bc593e63484015857f17893dde3a18d4484eb09d472a4a9f8b3e20a213acdc1158e2a7c32f86570cc200ac2bf8a9714ae026450d883113ea27cc4fe89ff174e348467088af0222373c2f0920b1eee0f7c0328d7f117e26b48a38821247a124c13a807f0d2109d604c8a57143635fc8a383391186243c44c9131172e0e0c0f0827504b93dde41889f31a4204449058dcf1b822b1c796883113fe22bc04c8a1b1eee0b1403289ad0d22078420589ba9eef295c04c84270812102c784c8a51cb326b43484df787be1e2c7964d9981be0d7a6bdc54d20552f7e2d08bde9a7f08d41b94a9f9cb22a7c56588851ba52a7e015857f152e37045638099143627d44fd89f318d6329448c8d210b6216bc6bd8853109e0374228851f153e0b2c3c0878300ca2adc4b18711041e08ec54d83191eee09f4233812f08661782015caaf00562b0c7268f0899ff114469f406799fe3a02015ca9700ce2adc5578df7250a24b455780a9014a1b6c3008aa7106a27d44da8c6b194a2b2c6e08ac7110e2afc3c1802b1aee214442786e70dd20f7c32f8d9680cf24b455780a9014a019c3008df70db5019e5538a97010a021c0448067155e37dc9528ab30b3224b46e08ac724b6366454f525b906227d46748ca518d6295c04c8a1b07ba44146b78b9f08ba198492d52a59b822b1c2c086571062371c4fa89fb13e6037c6358ca512322a7c2d78fb7109e114422e845305961c446cb820f04762a6c023827903fa07ec46952859cba2b2a6ccc6490a163662033c067078a4a12948c3af10514a163c08dc11e5a2b1a73cc6571c15019e0338795157d019e3c0892d155e370456380a9014a021c042808900ce2a9c30086db0d2a20d4559929113e9019e54b87811b8224b45578ac7010e0214044883513ea31ac033905101be3a0455986950b32192c324850b1052032473c8347132d019e54b85a5106a27d46528dc1158e019c94292a510520d048e88aa2a54b209c2ce80ff06e54a1641a89fb1232083c11d8a9b25070c647bb517187be109a785c53f0a9a1fb26e0cdc111022b2a735c20f1829370e28586489b832b2c73588651cba021404380891cd645c455985870152029436f8dc315863c2c344883313e62e9c69085dd090a377c3e98739049210040438085011237041be9173865e4142700ce01084d3f8618c842e9e174a947f08dc315862aec72e8085010e022473591711566161c05480a50dbe1a2435a8f0b0c1a46cc5534f0b95761b9472e8085010e022473591711566161c95287810152029436f86890d6a2aac785861b25062a9a785cdc3158639740428087011239ac8b88ab30b0e02a405286df0d122a5c6edcddb1065370e95287810152029473586df0d121ad4301860f0c32187454b8acb10ca3c2c6e18abb0f3a4a1455b4dc3878a370c04380851b82377a6e1caab155e15fc5538781010e0214044905101be370c8bc8ab69b872aac0448087010a4144557873d1b861c3c6058451088e378c8b54dc395560224043808520a2037c557857f041e0d7c6e1892a9e172a9c55787811fc22aac2bf8a9708c21b9455d8ddf0fa64a9c54b8087010a1c041078f0b15363b1c6e08a9e9e17021c04280890e9645cc3978dc1049212147859050a54f370c4d952a59cd62182951c8f703c94a861f68d9ea53f118462d529d866e368a882d1051a23037c688529b858a109a94cc7971b414a5e0bc83c0a36746cc4165295810e021404486570d322aca949c5810b714a263c19288a5233294947c657109d4a361b08428a51705e432752898df62f74943ca0d109d4a1630786191cba2aac553857f2507123c23085dd0df6434e4da898c9e13180c35a4e5d955e1a7c869485b92ee24e45ed463d95964a0c5638e5d1056175c9408f0907222a6c56580a9014a021c04280890d6a221c55f8319105e27d44ff8ca5115e3dfc551863d0db61a64559885b10a6195c5554e5d9056175c9408f0907224a145654dc9819e371a42dc0a50146021407c814f0b9e031c094463d86821c5472e863d1052) (ReplayFast.packedGroup 6 0x87c70352cb8dca1bea964c6b1197d35f6197857f0222037c5ed8939127e31ac67088f50b62194c6be4bcb97962f6a963c02b002a005c00989eaa58b13b4277852b09014b0e17d829ca58307545ff52bf910a21ca74dcb4d16a23a6c57752bd860e3dd60158f74a4e31e0c3e18b50a25716048954db9865e36e291ec02b033601da853c0a1214d4836410923ca3e3009c8f85195804e48328bdc03b22f544ae198912a9f7f00e47df44fb89f649c27e1c33123291ea65218fc288771ea421d4f698ac63da2924c7cd249144960509124a19717e48655093857e424a80fc2ff203d02162ac8084a3c7082c8f1521b8406486a894c0c322514aee01580150026005c4d84d479a8e4ae60158013002e005472f4cf1805633c27bac0151ee94ade11f8710a56b23a44c452b3841e114438952b18dd62eb2957c019046a37e2956c3dd1c0d4aae223859108f54aa61e29216a54f0d1c41452a58b2220a294acc6b1b754a16068835aa5031134286525b803203f2739ce7313e9475e1e98f44a2cf0f348d84f478eae3d1a8acc83113ea32945cf514b81f244c61c38370a18f0f74708505b87a621427abc3cd1e593d1e30b8e87871a211272cc3491051395616382c304ed393e10488289c9b475c4e34ddb879a47441b091b09ba30824136494b840609021f3c94b07cd370615a87789b7b04541c04c5381f20dca5f2c59918a52b2e1ee914b23792b1e00c810295870e1c30a80f91e612abe4da8ce922812aae3c19158954f0cbc1c04aa38dd207c437e4a1ba4c61efa4fbc3c506dd265e1978bda8d6b006c07e44e9a2fa459c277418788c616e2054c4bb0275029645a804a81331b943904089878a083c1b640878f0e35fa042c449095501a62ce882880571ad472a8acb014a061c054802b15560264553860d0db61a2404380850112396434c8ab30b0e01a42428e4881471e045f240698d6a221c0528187015200ac5558099154e183436d869910d63704051808900d213a47ab8477218d24b60c78428813327dc5618dc1158e265c551809919be3dfa04cc99715460cdc20189f71586370456383cd0132286c4968aaf1e5a20c416289f513e632944a28ba7196e0e7c5ed85210312228c47e89bb03620792496c02b1556175c2fc892d159527de72686b4932f265c4fb4a9782223c8a4cbc02b15561ad4565899710da393a4cbc02b1556164c2cb8595132e37444138e0893ef00ac5558dbd0c222a5c35a86c1159622145618e59105a27cc6908ba713f62fa46ed8829065a3a1c43d81111e4627da6decacb0d6a221c0c3802b155602a405286db10d61a647278dbc9cbb0f7472bc32f06b1376e35a8e5700562aac3db8e4f0d6a2b2c4428ac3105a20a44fa8ce91bb539660158aab155e17e44964e4f811201a42c985970b2a143460389969bb73704563818700562aac04380850112209c1968341068e0d24828899707ba2afc84d83589b7b20a40c3802b1556370404480691e9a0d242e58997157f11c47a34abb8fc21de235ac0a9014a061c36f86b50d322b2a35ac02b15561ad42fc8aaf0c1e2b0c3088a97015202940c386df0d12021c04280891566161c6ed41878056061c5554a9b87c2295e33088528c7b22bc21742758cbe11742d740a788a216d2015cacb005604ac6e08ac7014e221c4428abf158639742bf82750cc2195c32f9295105a27cc4ff8ba71a4222bc31e8abb15363fe42f0920b090a295c0e18c199c9e28a252bca570d221f4c473887b0802306254dc0a71b822b1c0158e5d110a2b0c4438abf04ea4a5441689ff115e27cc690865f0cc215fc095809914362a6c3db8d7b10f6100408b8a5722e2228c47e81e5085930666e08ac70132286c47b8d7f03ca0f7c2154a5794ae026450d8ab78622306254dc63d1576029c6e08ac7005639744428ac3110e2afc05282750ca602a494a86db0c362a9c41689ff115e27cc69089fb12d6278432b865f0cc215fc09580991436217c6bf88bf1146239c45b88fd1536177424581171b822b1c52b809903ca231c18887d30fde21ec426840108552a6e0e085db0d2215a426289b90091217e3c583170fdd18f60538dc1158e00ac72e88851586221c55f80a504ea194c05492950db6186c553882d13e634844fd8be912d627d463586570afe295c50d848f1ae617840e0863d0e3e217c37686eb0b6612f4056853f0016396242fc48f105a27ec5f489f31a4215fc2f0865f0cc2295c04c8a1b08a6045477888951bee35fa31eca57013235ec3dd8f0884eb029c0158e5d0afe22145618dbd08a209d431e885f157518f62bf85d7014a028c0438085106218f494089f31b8e3484067814f020e04a43e985e10032121439c828904cd09d60158e5d1b7a1144053857f110a2b0c4438abf02563704563809914361b0430d8aa708ba11844168ab713ea27cc4ff8c6b194a2e9c69088af1b6209d455d87d310f610048f4905b15360c64213842d07ba0f7c45f88a311b623f481fc0e303ca06dc81f505b810e0214044874118de1cc48288249246539765578605125936f605388851586365e6428dba84eb029c4428ac30056114413a892d10bf217c416492d81520294557892d0d3e1b6a42fc9f31a4227d463580a50146217c6d885e1019e041c0a74275814e22145618887157e00ac6e08ac70132286c302861b105a))) (q (q (ReplayFast.packedGroup 6 0x21d43ff86e2a73327bc685939aa4e316442cb859513de164c413807300ea3db41078203046a4e7c9548b049dff164443f8b4d105e27fc45789f3174e27ec48c89f519d232942cb859513de164c4138b511dfe49c45aa9399273a1e0442883c527421e7c03b82b5041a0eec1e082490802066c9d1c37324662c129d0c07105524e7e1dd83c1082605f29cec5930b2e16442ca89ef105e27d46528ce913f624644ff88af10fe2d345a88eff24e22d549cc871108f24e6e15a877924da1f64286539996962ab451b820f045e08d45778b0521622e7c18c83dd1ade1e2413e8427085e0d7c32e88a3036a04cc47e81e4a4e33bfc2c8887f24e22d329cbc73f1a8d4e5638884790b7e4e4e433939187e24e3e1f78076a4e322047bcc67b10ca21841f88cac9ee701dc6568f729dff16445ab487f8b2221fc5ab4d65980e1de45de82df0a521ed243fc5911dfe2d547bc887f271a35941f78ebc9ef3164477f8b55271e20bc4fd8be90b2e16544f78593104e3de43c0877924da1edc3ec8f891ab602644368249077649bc10683c5160a47b610792169ef316449c788271dfe2d542c9859723da0eec1e183f11ef2464a8f6c59116a24e3c77f8b55105e27fc45789f3174e27ec4f089f519d226d42cb859513de2ab453a8a370802104c20880150a7247b41e283f107da0fbc214842700ee2c1418c83170a1e0cbc1ac837f031606cc98151ed8b2e209c2c9921924253bfe9c7882f13ea32944da882b0b22165c2ca89ef0b26209c77f8b510f06214442783c50ca60f041dd81d102fa066c5d08b0506e60dbc107822d072a1c0430884510ba93bfe41391ed0f9e1f44938801510a2104c77f51ed8ef21e64603850d0ab647b29c7c5910b2e165415a89eea71b21fc929538b86da37f41b95255911a49529c4c2b504194e1e3ee887b0abe1ce294dc2cb253533361638ccca70b2e944335383876e4cd29c0c7c50f8e004a5dbc7770efa0c0c3e29044805700ac5db52578056495a92ec02b24b949960159264a4d700ac93552518056494292ac02b24a9494e0159252a4cf00ac933400d8056003289cc02b2271446e015911aa1d700ac87550dd80564372813c02b204d32b60158cac9fe300ac7f84f2580563c927e4c02b1f9134be0158d2e997700ac65d4fb380563eca762c02b1d893df60158f7c9d3b00ac74e4f6d80563db27b5c02b1ed53d8e0158f629e4f00ac7934ed180563b4200ac02b0029004e0158012802f00ac00b4f8180563e0275ec02b1d79342e0158d0a9d6f00ac75b4e9980563a6274bc02b1d2d35960158d6499c700ac6714bbf80562efa604c02b181130360158c0c80a300ac02840538056014a5ffc02b17fd01de0158076977300ac5dc4ba580562e925dec02b177948661e0921907754dfe00c8203078248660e89218a6fb15fc5c8537b844230541658356a6f300ac7ba8013002e00540218732a6ef00ac339866f00ed4dd641385950b2e0dc4116803ea6e703e40d181a52306209c2e7537186622e429b7c19d02f94db616e8372a08700ac00b9042a6d700ac11d914d0e1e14cc932536998362e9c6ce936790420e02296c6dd0dc214b42bd4c4d989a20ba9b2c69f1e4221cc184841525ae072c2fa84d30dc14d8e015869f1e4221cc2098bff0bde17d42ce8122a4d300ac934536185b606ac1fe535f85be0b741ba535d86c2474246cc8d911f14d6e4189359880631329abc02b174a1de29aac5ef0bee1824091535380560fc41f783ab00ee2efc281864ca08b00ac00b9044a6a33b543f6534f8aba4d362cc865117ca19249a5c19f25a54d269a385f10b22167407f53478176048a9a2c41107760c0c43d4f2b83b23caa48ec2530dca087c37f89b3137a2e9c48e893506fa09dc20f835692cb25942f04c9b8c06326a9a1c5cf0ba6183423e5341805619e433e8076a67f19bc327533d8056004c00b9214a6771df43bb8303056d4ce601580150026005c4ce5337880625c299ac301056d4cce01586750cee43ac792533180564944430532f805611dc81d870b0e1e3d2c29a82dd00ed23162ac84490a190576015850300ee19b40b5864a81af226444b80d702ba2312618c74d18614cb61178f70a6570d241a389e2a6531f7c43d53278dba1b7c300857aa5a7073c96953258ca24c8e1db877c827b04f4990c1a103d94c7e18483010ef14c7639d8730a637118425e53198e7e1cc298bc17107814c561568778a627068436d5311893617ba987c7bb22f54c364848900a61716044bb530987be0c5c213530793fe22bc4fa8ca507c224b442c53058ad6117c25e53039afe22fc46389051402476a980c91f1afd31364ff88af13e62e9c4fa8945194a0f3419b8cb723a20f547c2839f073a14840c48d7f005e07e462651f98c6618b40de91f8a5ff1a8c97ec7cf10e54bee2428a28a5f3048404552f79416260c6dd52f583aa0332274c7810ace204a148c4e900560a4402852f3871a3cc2978c57f1d054bbe2bd86d8a5db0b3419140b5816a0592975c26105354ba630185eea5cf118468f52e588c24b8e2478d1ea5c315fc6b552df866e2bfa96ed19b109d4b6e5908b1d15d22aac58f52d9963a087c574522995fe0f3491452d783aa105296acb210f062c72969c0c302f54b060158877258221ca968cb0d16062c2c7388b00a59f00ac0099026a59b) (ReplayFast.packedGroup 6 0x193428182b508f61de439f87510fc152361a3830529170abc10654818822104c00a545da8ca520426c84dd263e517400a548995fa2dd482a8b7ea90f51941fd9483002a52161848776a903007423f847b0e0e01cc2929481290707640e8864ca903006400a8cf102f60c04327882704195196a3285930a121ddc9f18648a8ff066c0bd4a318ab628c268bc3311a2d393e7278738a8cb1424a32547d95ea2c7c83d8b0aa8f7054c0aa81a1020551d65a1857f16a15196a328093012a51d420d5479963215fc58b547789ba13342f75475a8ca024c00e80190d5a51cc0bd807308f6133426c87d90ac951ce356864ca8e3221c36c546f96262dfc57e8b6d043e316a9cdc389273551b65b58b7315f62c4448ec32f123951ae57e8b6d16ea2aac589546996de123c599546784d60832a32c50924d9518e1b68373070e03faa30c01d08f61494936545f865e4152a2ec69b03961b6a26bc4d70a5611eaa2dc87f2075516628c8662a8af05c40d383c0a8ab2e6c1be545380ee140c768545186821de43cc8e97262f49a498b544f83aa073c1e1544d860a1072a25c1cf018604a2a24cb730cae2d6aa23c48f0afe12f44b688f2a88b055c7a48054988f311c04c4dc38b3e370aa21c40d081e2e5aa20c343068e2c4c1e98b26a87f1a8434e943d802a4fa23d7c3f30f5e218a73bc3411ced50ee9de8372a8732dfc1e28d4112a6361c41789f513e633a45d383591b46033c09690e3286f1844572509da13a174a7fec6711ff950d640c881305ee0b343a98322a86736ec2d78581169550c66418ba0a85f14d4293926c9a9315e46a4542d8ea64daaa01c60d280550ae19f88d2a85320a41a183450085509e13093f0a84b1cbc39c874104cd508e3a687d319e550863e99064a83f1d04a0ec22f1815506e1a2834327ed506643f94178bfe49daa0ac5ff281a03e42e785311d7a43aca09c23706e950462f785f1094e047c9674bc5994a25745e2540f9f3a0e7aa06c0f90429502e3a087309f3b057c7ce5409860a099aa03cc6b0b5d501603289cd0f25500e39f932ea8030f4c82d93ffa1e20e7a988c5fb26214ff62e88f4b01f94fee36086bb0b954fe635191969f03005c2508f80a7ef129402153f587ba10a29f9d2bd0e694fc63a08734a7df129439c53ed8dc61a742bd53eb85f620629f4c01327cf005c4f353e583ae4f7a9f1c56303b20c2400a502983c640a29f0c59d0b36279a9efc7d70faa4b3a9eec7cb0f9a4b3a9edc81b10260b6419153d9920a22fa9ebc50b26754f5618c8ed8a7a71294253801300854f460d181eca79f005c009801513dd4f2e35893caa02332dc1cf865320214f3614e829b05aa0c9a9e5c7d910f54f2603b84790b954f1e2a984a8a78b18449e1d3410b9d4f0611a8370a77f1f743ef92ce9f033e042cd85f6a61b126c2fa415d8d36057215ec1f105da0af498653bd868a0d0c4f34e45a3d639129ddc6570c654ede9db864aa773164c6b393b78c9205c42818076a76b0f74017842706ae341c138930d84ba4c341124fcf87ba254c50584291ade07747e753b392762354375897081970fbc413886305a6486406583c0a7631dfc51e901ea75f167c2d089b0a75b34a4695861f0ecd4eae2138ced06ad4ea62fe8b8ca42719ec90953a791023c829d2c6130eb63a329d1c86310c21a0c87553a1845e1c3a9cfc79f0e7a3e9439888c5040e1dfa9cec73d0e154e6e116836c8f5b219443087ad21d53e9e3988fa70e693dce11a871090ff164443f8b56989b1f6c00a487f8b223dcc5aa887f16322ab451b8c4d110e4d6c5a84c4d8b223dcc5aa887f16320f34626921d8f023cb2626c5911ee62d5443f8b190b2e16544f78aad146e48743ed87c30fb200545a886a510ee1004626521d90e61de435186a51f170ac400a4f898cf6483a7b9c59116ae16442ca859710fe2c647b98b4d243a3e245828f8b07e63af49c3c88126613e2e43f8591243a16542cb8b191ee62d347c48b05104e4e6c1b985c127093e264f788270afa0cc41e38f8b041a0a847ef8d41105e2bbc4a389f5073a25dc20086e5169e3e249c38a290e621d34254521d8b2221fc58c820f243a2c149cccbf11b0548762c885970b2a27bc1168aef04623af47ee8b5110fe2c644178b5713fe22bc90983c523613f763cb921c9f170cc47ef882f15de27d41308f8a9ee7164443f8b190b2e16544f78f73046a2c1410782331d7a1e7443383c51fb93dce7b9879d10ce16fc388538d8e721cc439f84a89ee71e747b9537f8fbe21d27b9c5911ee606ac9078b569ee716449388b0510fe2c642cb859513de209c7b982d1041a092441a89f3174e100c9195271a4e20fcc1fa8f72a4e3209c1b9939b0b8232b4433487f8b2221fc5ab4eff878207440be4bb5812a107243fc5910b2e16544f78827176a3bb42c8887f169a3bfc93888270b26165c2ca89ef176a4e8403b882f13ea33a44f984012732083c11a937f160a4e3470383dd16a94e665d385910b2e16544f78827056a4e629cdc82701f60dca9ccc3c1041a066c12493a2976b164443f8b4d1dfe49c441789f3174e27d467485970b2a27bc41383c524d22c149cc84010752381c5da9232a7330f142c8887f169a3bfc938882f13ea32942cb859513de164c413939907e206ac0ce81a316aa0f0c42882030f021c4438685bb110e)) (q (ReplayFast.packedGroup 6 0x20b419b840313ea542e4a2839aa9eb164c67283fb1eb503f607e94eb253103f607e85931aa6120423f83fb00ea1ddc3be8f5b26761f147c5869b29e953f61e983a2a7033e2c3bc40fda9ce03f27aec2ab0ef903f607e94890ebe01cc03a852508fe53bc32791a320de3d7400c93810ef60adc2e7831f29513f7e83785031bfa1a6c6b34dfd82d605d4a7e807681fb541427084dd1fbe41bc1fd85cf1bfa1a6c325819b017a4b4c0e3815529c203f27efd5050e8a3f7c3db87c727021f1400a90452576410c4d794f784a6311a7efd50529ee1374a8584730b9e468c2848fdeaa170fec3bb550797e631427efc7792a0e3e2ca8482a71fbe4b1aa84c077056e03c4046550781f603cc03b8ffb13cd468e32491a30c9d541685487690f821ddaa7bd4f70f86354c5419503874e28927efc013208a4ce48219051135e0f347ef54fd9ff6022aa7bd4fd09ba1d7c1d394f70f8621d4414832d1eb61de41fd820b0b9e02fca7f5501a93a0dcaa7fc9b1135626744f4840320a953f63e190a90eed53ee5aa8b731ae62cdaa7cc40307494b7e19792dea9ef1d146ef90a91eb5468e0e9949c94ff055c53f91a297532ea45ed54f589ba136436c54f38c9a1b6c0e394aca9e317e467354efa15211f42988648a9db087c58854eb8ce2354aa74c01302f5539e3338d52a98f2c94201945c84870d041214ccf8e9e1d6c23e43a7999e531c1d354cb86020bec17054c7888a167c3be931f171e0edc32881d9299552de156877c9a472db45bd8d23170152263a9875f08f94f9e4148349068e3afa20dcb13065e5222121c34704850e9e20d8667074d4c965aa8b11132e2b8a79bc6ad0fb23cda914c7c30ef13cd63548f34979b0d049f343a78836333c6a98d590e7e1d441d38bcca30f4c7c15687790efa14243f04bcd979a168431d931f24da1ddc04787e0979b4c7c79f8bcd0a124c925e6d31f17993a2e0ea92ce874f106c6a98d590ea21d643838ccf0a621044194866d00ee0ab41d38e8b0ef90e9e1d983a705c13cfe31c87770ac61f822e2c5c5230d333e20b94b70e0e106c2988f3f1ed2333c333908ca15748a45884f3f8c7221c43bb4ccfa96e106c298865308a23cfc7b4866d0cce19ac03b8d59230e138439f8759199e15f42d0863b0efa0aac4f685b913d1333e98f840129ca531c0ea81cb07220554a2e90ab1416333c65b94cea9cb538420a4f698b3e3da2a71cd9713d953864148f53068a022a79fd31f083616644148f6929be17149bb85f103aa031479f803e9ed3006c2858f68a9bf35648c384cd1e6953766b68ae4a9b719b403b54d9968e15fc5aa54d786860d1475f4ccf96462c3c1e98b4516462b8458780df0662333aa6ac1a903560dcaa69cb1902222b42a68c30910e5533e58b94790b715336106808ca997158c00b54b7883652dc31c948503b2105279fc2ab1e7e0052a5bc41b0cce52da991c3c7264553261e98d6f21e343c41ce54c7a63e1052a61cf53011552f63729288a96f0fec6a9801b0b3e3da2a2ecb2516e62df48338afaa15724ec454882f16462be48558b70a7d70c249f55323964a2dcc5bc8f9915f53da67b486509cc343ac7304f69833e07440bd441ba8ba106c991931f1ed211c4a4393e9296e52cc04794bc979b1f845e653e98b2652dc4388bcd979a1de21dac3b510513da6991931f083651747b494c303b252cc9f4846b13cd4fa6a6181d9263e3da4a2e94b10eee158c9f454c39ed2106ca2e8dc317be279a7b4c41b1ed221c43bb87790c822f327b4c41b08264c8c98f870728ba10042288dc317be3da44f6808f008200fc0218503296228a45f2908d0eb24aec4f79043135615fc82a8c87065a0cbc067905127cf49a41b95323a98e4f9ca43841b29864c7ca59945d264611a44f353238b2642a4991864ea98f1a64a6154c5a8d62deaa61d3e7083652de6b383b513494f9e20d945d07f6520c9458f69296e1ddc438856327cd53063ad87490fc152de1848b8f01193da6991864c88373da4a43931f296e106aa5ec01313cd52de7b49487296e517423b84790d32164c98f8d671e8205ec0388199266a1de420d86490a1221b43e1857b0dbd3da698f945d297a3da40ec8013002e1a644f354bda96e4c7ca2e84011b8652d426e84d90eb21d543a894bf1e8226ac4f4801f297a418c1e2883519a63eba7a0c5a11e82004aa5fc1d10116168432554bd880227ac4ce89e9105a27fc45786db03ba0f3421454b5a96252d423d54b7a63e5174a5b948708365174a5b94870d3252ee2c986490c9642a4a4e94b989ba173a881cb27162620b41989102a96f0feca419485296e52847b48648a96f0fec00b8481296b01d499d54b38026156c945c5a1251537fe1a28dfea8030cc4a0054b18a4a111423d5227a59e34542fb4a21a44e2bba25fc4bf14414176198905ca95f025420a52d9a5b22bfaa56c5930c9a52742e754ab81e60232a54c6bf0d822062a53c44309513a461ee8e90a94b0e1c1b751ff8e9647faa51c013003d52862cf85a1011d527e0ce92d2a93b02f4a3f549b8df643645ee9479293328348e854978b3e1684046549597264742a49c4d90a56120aa48c07300ea0ff2a47c4cd088611faa32c3dd16115176a32945d290e4c7c00a45e98bd212a2a43c1d903a2359aa2ed465003a5174a4387072902523400a817703b2) (ReplayFast.packedGroup 6 0x22caa042a78b321a5432441898fd203f40c482a710ce3ccc43383c51a4611e48758b2716260cc4a1c4d239e7252c4691877d0d360a8432681592a191fa607e8189054e219c7998451299a1d4c0e9847916fe164c4338a350956473487583c5164e2dec5ba8b3916ae2c4c2478331105e350482389fb13e6254c067896b17d2348484a84c3097a18445728133025e10bc3f48edaa99b21844338f33111a1daa799c3c508a2137426684d908ee1cfc3ac84750ea243aca668b7f105e27fc45789f31a4227d46748b491592294c5938b7b16ea2bf45ab82f7162641ec6438e950632101c20280d9042210bc8bd81dd1e661772aa3c61124ed54260c7842ea96b157c25554a9878a033c1b95321a6421b7280cc4bf29f1030e061803e9edb100c5934c978b32325a17bd01916910a9e17b80fd296a0624aa38707054d0bde07e94b508f2552caa342a78b2628d4aa68593146a4e043bc943d13ce542417b82a70b9e52a47b6816f1acd55363e3943caa971a6c6b38dfd038e1ff43ff86dea96b03f4aa38751296211eca5a87770efa3d6c29587c52a8a3e2aaa3c1892a3f547c5c055458d3619340e386deaa4f03dc9e24a358a1228d2a8fcb7f293f2b24a4f55039f160832a7cd0610cc5473634a85f92399074ea58847b296a1ddc3be951300e600640e980930fc1533634a91cca93f294c593935b16f54ac69e28394a39b1664325949f0be93fb67f0869b2a3e192a7f0c5090d2e19227e3c779257a53343f04a9787460e740dd8166926f247c4d04921969e373c56e4189a41e062231ecadf28d2363a162c7f5058a1fb20c4c0fd0e0e1bc41d384510c4624dc04881af0d5e540c77b8a970afa209c2c985990b4221ec04587b703de473426e84d90eb211d436d8329175207740f381e9041a01dc12482b905c20f140c48b7d16f22bec41683190c7a27fa0c4c18914962a245608af916e22d145bb8ae106323b64217878912a625444c189c3194a16cc3908a9b01a64ac20c4c82d13fa27fc67088af097e53e40c48ae91fc22c820c4c82d13e6348486289ff115e27ec5f489e113ea25146528f2d10a614847e390d503123fb43908725104212541d1839f13420bbc4904fed9fc22bd24d0c3a313420e7a0c4c1890cc635fc64388eb1fd93f1e55e8b430f2254ec7e354f995de3f845a851cd81fa1c1c228847b0ed652c4039949104de1df432694630542056496f91cd14962a245608b23166a2dc45a98b7729f2123c201894712d24ecc2b484bca39b4b7c41889f5128a4734a7c8b24a39b27cc69089fb17d227844fa894519d24b7caa18c87239a4314a9394f9162a2bfc58f8ca301b20f7442f8893227d549e96f8b2108060f341cd51cd963253f45824ba98eea0aac326816b00ed2a5e49b86af0c9605ac8e6852500ee0e9c07e95031bfa1dd43db81cf038e056477b80930e0e20a4a70832d2a4e11dc255857b17ca1b6c1fc861105c20c3454b8b2516fa2d54571882f08062ea254bca9716462d4c57083cd0806284c5ed4a97905a27d44fd89f3128a2fa46909545162a2c7c58c8a9715a155161e68403073d549eaa294b0aa071abca814937874e24dc34c95472a4d5466009816f2a3201daa93c5931746359c41480c92a4d551e34c88871b09549ea939541a086005499c92c7003e25344c9935a944b2c642018a20926f03f438383a70d3224dc2d0887b144a5504aa3864d2962157439f8759208a005499c92bb258e55261e68f99003d551e0bd8073033211ecaa2c4dd09b21b6a49bc6990c92192ca5884dd09b21b6c0cc8936aa872aa45198b1726b22d0aaa0c8271ee2525aa9bc0df190d42665918af916e245545bb4d23a96252d4a89801481fb03f4a7590990b261684240847f29260fec03984dd1a4654daa9fcc5b0df61e1ca9ed3d9044554ee64381930b7154e618c8af2aa6f42642c9848100ea01cc1fd85a101fa53ac3bb877d03a64cea8a7d2b91ede397a84cc0fd29d6426483790a909ba136434d914f0c9554d608a917aa13303f4a7590992a6a219c43094bb078a1b0487180cf2346140c875910316fd54d684c80fd29d6120423f83fb00e6137427086490c9e468c96986890d2a2184364814f2a672dfc622cc451a422d5c5a48e4315c954c605d803eaa5f0e5453d40fd81fa164c2d08d53090211fca4983fb00e601d426e87770efa4ceca88c1d31a471a6ca8841d382f63e2c2b1864c81fb539c07e869b29de192c26e84d9229d03f607e909903a611446918b7eaa13544c28193810ef20a9ca8455138eee0c0c3be41d3a13254bc34b80fd29ce544c0e9876d09ba11cca1e87d727021de415395090b9d54bea73864929760fea84cd4e70d3253bc324864b09ba13641fd86db038e52ea691c82f13ea26d45b690991a45548e62c9522aa5b1f6c7c1552b84be0832a94c3591619548e0099522aa4f1f6ca92d3810119548e96392bb002a26bc00f878325955486115820caa3f02443f08dfcaa3b02443f0551b9ade2c32a8cc7db054e1de2a8bc175011552f65b48b7d16e252f45bb533f97d252620e9c74d1e72544c854847d29de1ddc99f80730fae074ca7455159dee3ce46ef86af10d628a43bc82ff2571544e79c8d5309020fec03a877d20de3e2c99d55118c9a1b6c0e3817a97272e4c82d550f8fbe098c39c4937926e20a2a86cb2716fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab40bb8bdf075e0b6c7e3817724c2548c8214243863a052407e8df9276e0ab432581770c921424a7683a708a21d9491383bb0ef2090c40082e0a44f2f7c1d782db06523c9c7b88014865327a44f189af136226ac41a821f2a0d0c760a4951501fa37e49db82ad0c9605dc324850917be53b41d387070ef21edc194875925220eec170834726560c3418e922713d226c44f589e513de20b41ee848f13f627cc4ff8be91a4222bc3928f2306f6109a194c0fd1bf24edc15687790e0e55b4170880105fa0ca2ab6c0fd1bf24a42ab1c323103153b607e83a71e724634a768347056a00540bb83c28c431d1431055159bf203f49db950587de219aa7ad28b13cd53b6a7680fd1bf2523aa76cf39074e54543e984cd1dd212a2a47c82928e30d244f35461868e522c813c26500293f6e154820c9bf303f40a484510b2616846fc8fdb204e11fc1fd876124da278c4d793af123a26aa813c5931bf23f6c2d080fd074e1d3c3aa94b12ae13fb65ba8afd16722d5c2118ae49fb71cf43a4847e9bf337e47f694f501fa3fb443388611fb6164c6fc83fb0b421ddc3be956910d654127f6c5931bf20fec2d080fd1fda409cab651c7a9da2bea813c593090201d4039956a9fdb3f6c2c98df9291e0feca4985a101fa55a42c983fb0b42114493695131e6e409c4f44fdb8b2637e41fd847f0b4203f40a4874d1fb6219c1e295751e7249b48c6904513d2278c4d7821f242d3f6e6fc8593029211fc3a6874507f6168407e845124da27a44f189af13d6007c4d5882d0f063f6c4fa4df98b420e9c6fc8fed2ac6279a6fcc5931bf21374a5885990b4215f42288fed13d227944a68993275e27bc247883313f627cc4b58be91a4212f46b98c210a7e1ddc3db91c69fdb03f46fc84dd0b2651826fcc5a10b2615f40a484511bf21d0439f805528e23fb2a82c3b10c9937e62d085990b2615f40a484511bf211eca58807302065414ab789e9007a27b44f189e5007e27ac9d789ef091e20cc4fa89fb13e631ac5f48d21197230844ea8777029e1edc0ee872507ba0dec4dd556f8b2652c493680fcaa0b164c6fc94b10b4203f492a920f2ad153ae4139578a8e3164c07e94611bf3164c3ac84e10b4215f40a484511bf23fb64f489ed13c600fc64380df13aa0e44a3d4df981fa0e9c93688270c8e38226a9d0a924d92ede34489e913ca27544d889ef02223b02310c7472a0905260a485931a7603f20a4c0fd074e05246a98fed1ab105261d380fd29d60524aba8f390eee1f4cab74149976e137423f870701fa0e9ca75928b0682052441e861d1bf105261d380fd29d62edc26e847f08f601cc3838075029255d4945926d2ad6023cab74149854e188494583410ed60e1c898814928e155e600a825f291551c6936951300820c9c14a4bb781fa0e9ca758bb725160624ab64bb7a8e22edc07e83a729d6523c94595152ad955de4f4808d011e409e0459522976f51c4240850f01fa343c23f83a729d64a2c22882a72aea409c3af862324da2edc4f489ed136226bc019894d132627ac4f786e51b2e20b42bf8c5b0cc227d44fd89f313fa087445f806512ee2fa4690897509f24832813c0fd074e53aca38847f09c21204039948f29264a2c2288765204e55b2abac1770d361932813d28b0d32192432686db0afa05dc0f683871e6e544c9369027208627b40a99573819e321aa38c0fd074e53aca38874f0e7a4a2cab8c1892ad151c607e83a729d6343ca38873f08f614acab187071fca224436c95450d2e55baa45d48b002955bea89943caac71a6477b547181fa0e9ca75956328e24a2cab6d26d13cd51c63a8847b0a561a64a38556b8f86514aab1c0fd074e53ac94595632ad349b40479564aacf1a5cab2c7772a261f82ab1c0fd074e3fb423d8073074e53ac945876b0e0e0d04a3186990c9a55761d8877c9fdb1c1c1a0847524d23fb2a75c3410a4a0fec93487071fdb0eec6658bcd055a48f207ec0fd03a63fb4a75888b10c154462c991a30b9d3fb607e95110b26074ca73860f21c63fb43a4955c9fdb03f4a88860f21c6074ca7385931fda1d6caae4fed81fa544430790e303a6539c2c98fed2abb42a48d14feda3be074c07e87611fda2db45938b8116ea2deca3bcafd28ee2c4a7f6c0fd2a22183c87180f30b26074ca73847323be3fb47f08f53011a50f2a88c0fd03a611fc3a4875b09ba120403a807307f6524c6a991df1c1e1ddc99d877d0b4254420e9c0fd2aba074c4458ffcaac324ec6d1555f964e2dd45bd8f9915f9557607e87570e7a1d3c8ef955baaae2e02aaccb0b299a2b9aa56c57b01261554a564e0faa2628d47075557964e2dd45bd915515f9074e07e87550e7a1d3c8ef8d5903a555565b28af514d62c2aaa9c7831bb555468aa8af2aa9f2e9ca66550d95da2c0ca3bc78317b1477e07e83a70311348e1b9836d071603fa0c4c88523bd03f60c4866b031203f4691873f2a19348e691947716fd553641394d6a8ef062407e94772a1b199c6ac54df895617d2a3bc65308a211dca6f85990d2a51daa6fcf33299f392ca6754cd84a63acaa1cc853079a35bc57f52f7879a0f7457f4d23831203f422886670d323564a6f87590ea2348c3338b4516a62df45918653239b4bdc65b4d2388a2199c6914f33968e365c5aa4d238ca620bc4f98ba7298e550c6cb8a248fd3) (ReplayFast.packedGroup 6 0x167c325864902e213fc03b549382f22f7c8ad91cca8bf47349c7c6df09c61b7220dc0fd0ea63d6c8e5943d271e3d6c8e5943d02ee106c704945e8837100420d545f8e22052650c8149047d4e3e1a08711046a4e3a9a6c1d52699410e0099042a71f20a42cf85a101154d360d480cca4c315fc61051df904e0f0a8e5c7c723953c0698f8f00a39b19a4a6d504f810a17da7efc017259e413a7adc5090f8a1dda64bc6670b951c1e11e8bcc8c7f226c491462196e62bec5be945f1621137616d83fe874f278c4d889e928be26aa194c5990ca205e415482a500861284240414985b60efa07ec1d301fa05242988667271d03f60e98329074e3bdc07e44818b3e005c0bb865081fb052433581d30652052429884810c7e03f400d859f088a19440cf817b038e188433394930906137444886e08c7f05243338481029214c47ef44818292199c0e9873f06520524298865308a252c423d801b0b3e110c328819f2a2a4b4c0bd8c970c7d0fee2f7860513f1074e0a4866b074e074c0c48f5a83a754040e981490a6212042cf801b09061374a4983fb21ce0ca432983a708a219443368f5b0e0e47340bd81c70dc2221c79994cf29793d6e0a485312a02074c240859f065219b41fd86510036120c26e9493239a05ec04981c70dc23d6cab251cd829214c4a8081d31fbf19b403b83fb296d13361ee8b0e83a713341d3818903a53cde04983ad839214b20e9c1490a620ca4a8083ad03a6167c22284cd23be006c328819f298113360a4866b075a074c22184452a020ca40a48653099a4d34228863f9e66533c5a28b23239a2d4a266c3ad03a611142cf83290ca20524a8084430ca611442668f33299e2dfa266c19f25a617da1d6c3a7075a06241d695010652052429883a708a2548c26e84cd09b211ac79a8f3724c2194c3368077296e18fc7ef915b0692538aa91d5010652052429894b12a4d1c1e79086cd1e690eb638395010652052429883ad0eaa4234a58952290130bdc7f645c5a4d20d0469143adaa020ca40a485310ca60e9c22883ad00ee05c40d58809077a209c1a383490ca2142c28482b30b8a3afca71c08b29c50eb6aae8149074e559c23583aca9c7410c00a94e3279d559ea8094b1296d5576a8081490a621d44a5883292a4f11eca91c59f0ca2067ca8ad4b700ed541e1298aecaa03199c0a454ed846e0dc2a60c17b0126559251acbcd06820b3c51a54b388062c921d6d4b7055a18fc2848fdf22b60eb41df548f808600fc2fa538f8e7a1d2424151df8e9e1d6c241463797d65332194d38f0d5e1ab40a486390a62477c31b8329090118de0a485310c6e4e3c8ef86af0d5a18e438383292119477e9c7814926ee1abc3568639296e477ca968016a71f523c0a48639271e539aa47c6370e7a523c0a486392acd523e0a486370e9e14c43ad86670905522658a8aeb299a2cc2a38c30305fe1ce231bc637029218e49c7d51325213cce7998b7c9fbf0d1c15483c28c6f05241d380fd0b8a18e431b865308a23f7c9c783490efa27a475f82ad13de4ddca71538f8c6e20a2948c6970d36005a911d2232a013f1e29088508293052422283b09dfb362c56a4df988062c72667c86708da4e3a5e7c3dd1bc928d693483ba8ab715fc6b943b18b3e41bc51a8329aa26005a121c8831d5905266fc80fd06524a441d380fd1fbe090c1948149031203f46fc9507179e0e9c07e8fdf029237e42ad90a90e920ec25e7c3a701fa3f7c0a48df90e7a28d41d8c3ad10510ca60a48df901fa0e9c776832907622f7c32493b7011a023c156877903122ede3f094c10e7a42a21d8c3a7029206241d380fd1dda37e47e3864f179e1df2194c3a701fa3bb4121c1490e9e03f43ad90a92516023c0468df920de333c03a80732a290526a768df901fa0e9c1218bb702920ca422895070a4a4e447ef8801063a55da194d4ed176e05241d380fd04863f7c6fc8451146a0ca494595650eee21ac4349576865353b45db8149074e03f41218fdf08a2191443383bd069255da0a4c3a701fa090c7ef8df91dfa0524a4485252516193c1d8877b0f86279a0a4cefd074e03f41218fdf176e53b46fc814906513f7e93686451c110ca6228950707f6523ca83864528e20f0c159877506523f7ca594efd9bf203f41d38eed1dfa522403980750a4a4a2c837808d011e5456ab5943c9ddb0d1c7764efda9da2edc12180fd02920e9c2288efd291f0c741944efd88a253d432283bd06920ca25dbc24329da37e407e83a70e0e28d45db87531dfa541c29286991003541c3228e09146a0eb41e182ad056601dc0d389e7100252ca1d6c349075a2aee0468aba9dfb3bf434c9227aaca3f1e322947107792ede383824329da37e407e83a71f8e489c3a88bb71dfb0d1c15a8efd04192ede51a948f29ea149432294b1077a0efc1a482ad00ee1a54a938bb6a91f1a243e186af0d520c749c089ef13d226c44d589e5091e20b44fd89f317d234846ce881f1ae53f1e1218df901fa0e9c913948f1f8e541eaae864ea91f37e451a80fd0f861abc18e8779270202348f18828a44f090ca768df901fa0e9c51a86992aca3f1e322948f1c130d1c704480183ae033218ec6af069205e45f694b2848753b46fc80fd074e11445ef86490c964edca8a85250a1205dc156831d0486522440083bb068e27a404695229003)) (q (ReplayFast.packedGroup 6 0x2a5eaa584f88ed32dd43b4875f16722dfc54b8b490d121a545ab88331bba156a3b4c41b16fe13e457e8b6d106627d4ac88b13111a33a453595f5164d13e627c8a970ebe2ce45ba869516ae2dfc5c0868908362db437295cd1d8220b44fa89f3136a34840e98d730afa208c17b876916260f7484e476996ae551c8b044f99ca62c9c5c0841b0ed22a5c5b68b750dca2dfc6a0882f079a282c4fa89fb13e627f44298851136a2fa4690878f03a61a5464b8b57164e2dd45488a531592188c5a482f709f1394e20d8769152e2db45ba86e516fe20bc4fa89b503a62dfc41789f51702325c34b869b287a1a545ab8b6d0dca2d24aea8e5324d23e0a729cb6d136a564c6748c6b15fa2a445298ac9162651bc72985ad23893e0e1a095d505660f0498b864502e23e0aae6c6970d3650f431c866d1f064732a3fc61524ed13e63728977067a0cfc4da95930cc235fc6b4947f09f22252a15cfcd28562252adac79929254a6612082032b6d2a5e94c8a96aa9719acaf4547f88b6169c4bb833f067a22527adc8651006219a54bc41b16da2dfc5ba8b811a82282caa583c51eb6524454b83f910a621442c986530f02370c32480fd277a51fc8f9958b0f6e1dd41b589e72b6a08327edc3471fb53d6eae68f5b1006201416f95d29eb7370c5ef89e7056a0ebc7ad877902ee1ff43ff83c32baf072c36f55cd97020f143298852aa9735045058b81083657dc59391d10f022a5c07e954b2b992a5e20d8b6d170235045058b2723a21e3c3c683cd128e2dd43728b7f1522294c564862316922a6c6bf88bf11d62414afd8769167209bc230929f105a27d44f98c6b152e575c1114a97800a0cf40f98a96abf71d7c57e954f905e553c4f955f79a82282cafb8bdf1b86279c15a83471dda0f040e881711d2e3d6aafbcb810ca632dcafb8b269a8335045bf55f78cda473474b95f7055a56ec3e287c7146250f44f381772bf30d1c1e055f7855a56ec7fd8a3113cd57d63359252a69b20149a68ce298cf1bfc6338e06abe70c041de55f18662234a6dbc6491b6e1932af7c2a5077557b63388ce49f073a5c3e38f828b5726d467485ab12ed57ae2bb8818ab9322d4ae455e98f2e03f4ad39331101e45c2af3c353190d57961e38426abc7199c15390a90cce164c89655e18142026c556848f0989577e2478f7aabbb0e1c57055db8a96150498d55d99b52207c13a55d794ae08646bf8fcd11a60d4c2d955d58f3203f429b55d3ab7a3a5aad8c79b2b6157462c985caab9f0fa411b834106d957362c995cba6ee4a5c3248503247a47ca7adcf5b2b9600529ebc01d27ad572e3e39380aa97164c03a86671916370caa5949d268508ae11582ab05c1572602484c6ab8f142c51e55c581d644c2ae1ccb7163d570665b8b16ab7f32dc4ce55bd82e247349a69522a927140c93652f58692524c97a8012ab77142c7ad91cb090156e603b926903520dd2adbd3170a061df298bc341262e01daadac249188d56ce31d94b68a6f15dc29b55b187d20c84156823705c156be8758864996705e41a4949319660f0c35582b300253c9e1a38f26ab5b0d24a4953b9a6ee4ee2a60c50b298152e69bb8593299e03eca5c5599868249a4acc55ab813a027c216547f9ace370cac591f31bfa51fa822c013208956a629e871eab4f43ac4335599877a0eec0b89598ab4b145c96555a3836e10b2ad0c78f2b3f0f7c4284f33968e118c799959d8a421beaacdc25304f5566615680768a6f1e6428186690a6d24b64ff88af13ea32941f0892d10a5565e01d80390e454a663359298a2e3140c29b4313862645c252bc3e514ad325e2c9860d192d074e2288df303a5252e167894aab2b19848f38852ab27118c3c686faab2319ac44687acab1f071cac6c19903d94e668f9861520d53246333924c88372dfc64895270f3a106c3888b27041e547c9cc8b12ab1703cc8f9551faa3e08f45df9062aa3f0b6c3ce823521d6140c99d5515866e41746d181b901662e6a648cc912a2a547aac4c6610cbe35faac3c50b29c6370cac2c651033e3fc2ac1c10b22f54f561e693d4ab0308ec7e48710aaff1c143cf9264aafb03d41ba557b8dd61c7aabcc5f709aa17c29d7cce9194a416c0518c229c67123c7198f2299235454a93879519221c4411e82352676142c9de89e70b4220a2648cb81164e1e54a938b1306620f4c3888b7f1626083c64849b1a75e38e44d854cf8b2603eca67456f914a25f42b750f5832643d2ab3c1c12acd55c61e98331073955be1ee9046aadb232cab5c6ed23094066290901885d309441745567836e04e22b7c4c3098a145c2b7555d8b26199caa355278e06074aa8ac41b0e0a1e7c7f8951502e20d0493494d507821dcca935515883654545bf5527a516193c413859f07820ad44f35523a76e19344138773078154563c0882f13ea32945c09501973e2c4a9a6c1a30dbd4a5e9bb8d66a44f1ab497e4a3186924a5a400cd0f047a2efa20dc0fd0836489ca6d89e70b424d345188801263e0764a1e54db8b3e538a913c34724da0ad4a6d85030a121de411980770fc205c498f8e08900328c4ab2850b0c8a190431c85031c122004913534d869205e4a498bdf0ca2461c98f85030a1201dc9a68012a9c7142c22787770ac25592a6dd26d056a08342848779060e1f82a67d3770ba5530624b844e89ff) (ReplayFast.packedGroup 6 0x16643bf864d1b6e21ec3c08705095a0a840ac81810802488c2b285672c4e2c944168b11066227d41e3950aac4f20b44fa89fb13e627fc6358ca513c2348445791d1145629a458f8b2115422c5458b8b192bda1fdc930827503824c2418888bcaa6b549c85c95190ed54616698882d13e62e9c4fd8be913ea31ac5348ae9162e09349be91e7230a22faa60c599298255e441492cf039e048401f8651040a1dbc388545d835e2bec5928b73158a293c414832d105e51744fd89f304a632f42068be9174e1c941c086ed2a69589660f8ae8ac472c649d78b04ab970b3c5d855858a16370cac293d6aa33164c9bd95caa7034e04a8c808cac4308d404546738ce64ddc7f88fe9059e1de2b0fc509147954fe7f89604a6f708e47f4534f8dca234a799c9a310ed34161e3904693470c242cc904f2af22ffc9a792ce89a720b42698b7316d61b9400889a3168e2c94b0087650ec627d44fd89f313fe26d46358ce917d22e9c69088af1a0a2d54799857f186a2dcc3728b25158a2a345278b7904de188c9bd87b70e3e124c99bc337266d4dee3728ac5151a293c43d8401066e25c48f4800908b6365ca9f937b0cc934164f98ba713f62fa45b985990c023cd42f88485020e1c7c3db887b080236aa269d60109a62dbc5b28b1f0f063d5a1fecbb905a20ff2269c9a32c021d9413784d31a0a20b2b0ec1cb03aa0552682c9f51a0a3b0651f8ab516ce4d6c58e4d05994a26d431186e51a0a5874652961916422e84760561da8e6586e3c191d09d831b9465289b516422a8496a8cc910a23b0496544d3ac021d8c00885990c0255e479a84d325a6194c41789f5194a5862969c64b0db64b4c0f59128ac33213c42983cd25a946a60098015235226baa39d4752bfd2f462818bd0934758043b1866719161834a3981c7134551ce33394ba89ab15c4049856528e636dc26a81990db5585e8e88b208b9b52742e6561580e614d46db5613a99a2dc2b08c48f2c1f53345f58d9cac1b104cad6808aa9d3071c0cc94e8ac17072c20a5609962e541c7c24efd9682541c77e56078f861e54b024d679ace47cc0e8949cac0b4c7cb01c77924361c42363c5090d8d580627c801098570f34652894523a230ac1ce55ff866e25da2ecc9f3174e27ec5f489f504a60cdc2ec55e1957257845524ec18a3a0b1c0ca86630b4e3b02afec11722f557ee00a8017135d57de391837911a557d612c837cabe32ca45958b010afe57c2af6cb1f16322c54a3c8d72abd32d0459d8e351651574e04980950f9e105443c504f8d5207540e8904f0ca116b62d686fea09f55e4827554b88223c9c04654bba976533e2c9864b293a174a9c1c013002e4e0a1d8c50b076152e603894cea70756fc4f551038d5221ca52dc59f14b5427635794be9eb7104ca408017002627b2775c11d007d1da643793830ca113e644387c30d3221ca173cbe913c21eec04c82e70fdd106e3c28d7f236a0d6c7e686f90b65074e15694d71762279a085c0d92329004620d8b6d16ea1b9427c8b7f15222b2408587631dd61e045d281810ed22c4c41689f5136a074c64b8b492a660cd400847698216106c27c876316fe3bac3d28ba50f0219ac5b68b750dca1d947ad94b9106236bc4fa820f136a42740e987689dd719ac07e8c971dd62d24ad38b132ba62b94aa580df164e0f1c88155d396f62dd433580fd1dd6569c589882d13fe22bc4f98ba713ea33a44da8c9716922db45488a53159204acaa58b2706620f1c7fa937b22060364a998785113223e46c38da32b9b06cc0f25591a34647caaa5c66b01fa3bac9c955338dca54ca33bcba50cee2ef44325533982a465437d5501881625c2a6bc2ad146119d633a939110c5523e17f820704d951be0bc808ea66719d4430530f8a16023290ac6e51b5d471607b90e2a13b01ccad395330d12370c7c18345068648527c1cdc300e6569c1fa836d06e60a24077819b242a19343b9820c9eb73cc43358ba501fa3d6c4334f318c360e1c07a81eb1e613d6e335933121d62174775c57522e1394e99993308ed316643008695152e19ac32582a72982140c87595a70f4a2e9491e816f06e608b4a4746c7947a4ee2085cb7f105a13e45bd841b16da2e043c189f5194a54043b48b571702106c5b68b7509f22dec4fa89b51992083c37281d313fe22bc4fe8ce113e634844fd8be913c232943c18a9114a62b245bf876309661d94137889123a2394c5938b4905ee564c61a86c715ca2a6c7758ff90bba043c0858f5b10be085c9874f5b9afe2264463897b0f7615b48a94eeb8966188c3448803057236340ee945e900735fc44c88e7116a1a4402695668d8f0e1c30d804f10061a247fc85dd020e121436381549007186c1c3880324d53b066528851153625dc1ef88bf03ea2414111476988362db44fa8b8109f22dec65287832a02106c27c87630d2a2db45ba86e5136a074c5c08b7b194a1e0c3b2889123a2394c3b48b2686a70d4c37f49a38db6136464b466580ca268c3324e538c1a199c2c9955d21c6172c07d84d922792a5e77594d6901f2b4465b8ae2900719a42ba86d88ed31664a60876917be4e3c32593b71fc2279c0e383e9046e50f4a468eec8ed30d043368669239a49a411b82ad1462518a27cc4f916fe1da42c986711eb60f14af68803101e03f454b8b13213a0cc459391712721))) (q (q (ReplayFast.packedGroup 6 0x2c8cb008b7716e200443ce87112a3e2c3c1e385651f322be22b2c79d0e224dec1178bbf27ae27a499d85a10a064e62008c765016e549c00880c90b3e16844f4822f0e223fc40c087810eb22cd42cc8b530b262d142be8b2316e25804311848f16fa2ddc5608a89149652648e889e11416260c4c782751ae617840e08f0b0d22269c4d68899114a1eec42f4011816e549c064801113461f643ed90430aca370c325864902ea05ac28189e900ee08cc7f449a381922df459180110aca370c5d1864b0c920564281863f0f0252f22b2c0b72a4e15943b2c0c916fa580484c4565a6f6473205bc0c927fe2da4b0087630eca2c8c5bb8b7100221f6c05b8565104e167c2c985990b422d145a989e90de6268c1168f83174a518c07e95a7078a48ac19b84030a0645c43be864d09ca0a841038159052a0e6c1c3894715c224ec5ed49a393d207bc5a987db0fb2410c0d787b70dca2c8c5608a8914962c3c19883c70806542c8ae917b0e3e27044e389b519d225047038ff52466083ca9982490f0208344338eb917511bce5df863b0f4a3d722b2c0b72a361bcc05b80c927fe00443ed87d9208606bc5b88b690dca58043b2826f0ec62c8c5bb8ac11512292c587833113462d4c2b28671177e2d1415c857f1fee23cc412897711a643644ef88f5126a25044e089b308c63fd461a93028acb2c3c1e383310fb61f6482181af0f6e1b945608a891496192c324951702d6140c3b781ef00ee03f415c85650806542c5a2915d22f6347c38f845b08c6270444d8ce91fea22fa379c0b72a361bcaa8bcdc32a2e192aa8dc0111102394a379c78101fa02dc0648b7116d21b94b00876316462c3c19889a30de6192c0ac8565168a3fdc201894720b91bce06493ff016e2c3c4d18b712c022ddc5a98b23078e0cc45b487870f6e1b9431186530ce22d147fb857f0de6100c80b894712a6270482e839d22ba038477882e4aa170c4412d84270132306c4a749a3a7fe58043b1801113464e9a085c0e10215457608a80d922b952f66fe938120854ffe05b9197002102de0648b7116d21b94b008b7716fa1e0c05b857d16462df48e88a0b066e23525e8c63b17a22a3a05bc0c916d258045bb8b7d0f062c8c05b864b02b218fe19b83cd23a2100c9ff40b781922da4b008b7716fa1e0c329884f297a282c502894316fa2da45b88b77136e332459186e5079a53fc5448a4b066e100c1cf839d11aa07cc8208437016e18fa7fbcff716a553fe18887bb13b553a63d982330e21530611e8710a95f2dbca33d4cd15ed517e65688670e220b6c1fb4d9b8806366aa2ec093295d1416049801b0a0a05ec3285399a0c6192c16d9231833a01da064c0c92c0248c43b2879d2a4e1c44107951f106a27ec48c939913e62e9c4fa8ce91b0655629cccb1f16422ba418c9624a463032491895270f3a4dec3888bbf27ae083c11d822f20c620b41fb89f5033a33a432585a1133a360c4f15231819258040088763110219ac9c791970fb21f6ca74864d1e831dbc907489f815e0b922b2d3992ba10b96213842905ca06c444f451d8a3a567226acb090dca2c2a269c3c7161912b62b0855d089e023a0a0ca0b23a1032626980c900225804256876b09aa1f6c2b292c7230a549c388921b17621edca9a94c116aa51742d08141046a27aa2b2c01101921f6c3db84d32c0212b43b584d52a6a549ca6085651e82167c2d0808b230a1c4411a8140a30b3fc43b7866d2a1505062cf85a101161f6c3db8711041e486c119877d239a140c323807703ce517c436883507f2076c4fa89fb035a33a44f080cf2462050436d92df0ace0d6c58689b915cd3d064149627065a0ae43d08fe9059e081411e8bb1011605d4417864b13ea194cb11882f13f627844fa8ca52a364354427878910a6570c1e691849e6b004caa045658026005caa040c989a612b42b280c9298d1596a9380912c061c147f887a10cda05acb138dc30c9a209c2d0877328ce022a064c01109a65804256876b09aa549c43d84012c0a54fc67887810e0a19b46e185650192209c2d092230c9a20bc3b989f5041a32948e8899c8193370c414864b065a03247a994fe8acb20d44fa89ff194a22bc8e88b2115d22bfc1ee8fae89ab1f64284961f239a1352256c4d30eb25804a9a95270022188c9bd91cd1b8612b425585651e6a2de45b98b37168e2d54416848f0afe27ec4f9927f13c22fa45d38d2129f607047a087b70fb61c9496382492c4e209c2d089eb045e08343b88710ac4f47340ae86489e832c945628a8d10f61004b0287811f0a096c7858f089e6b0044269952726f61d648e68dc32c0254d42568f410b423cd43ed9541011608bc3888ff10ede542e0b5864c9e6b3d042d088270022134ca93937b0eb247346e196012a6a12b4255856510f61004b028705105a27cc5d38f352906022c3b9820d04920a24abf92df06f93cd6a9f81811e693d0600884d32a4e4dec3ac91cd1b865804a9a84ad09561594324864b0a06057403b818102de3d043ed95409e831d6443d8f35905a27ec4b595e113fe22bc4f98d2113c227d46528c6b080258143c091d1145629a458f8b21162a2c5c58c9479267257b413a926105c607047859309117915968e68599054e17dc79a815d105203143028122895b370ca938093012a14e43ec8fe10a12580c7a0857d104e) (ReplayFast.packedGroup 6 0x57ec26c90a901fa14cca5694f28a0b117c5b98b1f26962dbc008850513622c2c19883d30c6e549c3ab8af503122214200887306121f6495d91850e22083c5d5c319275518de22f8b1f16e626c458583d3066214140088b4126962d940c4888510e618dc3b08b31175611845a787d9110a21cc18492bb039614b430e916b15b926c6282801108be3194a93875517560624442887306121f6495d84af230a296c388823513613196008850508be2dcc58f934b16de2d94aa087830c6e0e240c48c1315ba10045a78337022239fc8e8463788be2dcc9a58b6f16ca1e0c2828011163e2bd444288730f6e4f52282cb7508bf004422f95272bf6004422f875526662eac3ab8189110a100443987b70a0a2c9459b8afb16aa123c1298c650e4914169a5845f26661414008875517560624442887306121edc3ab95270fb218dca3a8b15267239940e5861d0a5951d63ab8189110a21cc3ec947506121d5420a918503961c441078a190efa140c2bd86df0ca63402a3acaff22aa2b9a509ca1324654cce008845f0eae525295fd02f1945117e008845f257e13663338c9709b246fc64581c729754afe22f92bf00214c8e2019514a57f164c33395fb297642a4837445f80224ccc22f8599175655e430385ef209f22149604e91a6462c925d5c599209e004222fc50525be4ccc9a5801108be1d845d58b2516d62bec5888253193e49025d5c0110ec2546c0088761110a21dc43984010f6e3a4222fd33300224d2c311845f149e2b145bc8b6b168e2cdc5aa88851b6a1d9222fd34b0a0a4b7c999801108be2cfc58e8b2f16122d341e98189110a517443987db082a072c296861d15b604446ca445fa6660044282934b28ea1e0c22f8b19162e2c5423092bf25c5117e3729499079a1e0c96f8a33155229c45818b29174218fc505949b2286475c057818508aa117c5d55475a9b64afe3db92be9d2352e4a3a87831d362ba47488afe9d373a6c2bf83cd0f061b948e88ed9141626dc4e188d519921c84198827115cd51d63728b2128ea2bdc7c88b0ca9db004c4d754db8dca2c845a8947516662c3471a8331205d3a6e58283311d3552e65a1950d162d52663c186e523a2282c50289b71ce257c2999c011292a1d849a59333170151de5bd8b81164e51dc5b653518dca2c9c9a89472a6672c9ca4c8b6ca5a3024ca8e4dffa5a22c226b1c5350f69275659c92f116ad14160088d630b261414a938dff13aa1414a938d6326ee474e11e8fe89bff358c282952729724d2ca938ff129b527562e58d67106e21da282cd6313aa14140088389148114164ea8d6300220e243b085932696141485494ef01fa192423687b50b924d7a282c0110ec24ccc1c4859329721414b01958b068a03cca7693768a0b296c28284ae93ab358c008934b0ece5804aa085931ea657ec22880fd08e611a427087810f6a0b7c16e8a7f1bfe27bc4d789ab13aa267437286fb02220cdc12991d3136558066b1934b0ece164cb0080fd08e611a43da82df05ba37fcb01cf5313cd580600895fb8b26199c30785caa2bf55447f84d639ac600448af87552a4e3e0c0c4888510e61f6c3ec84af14b610548c294e10e221684b10463796422d4457b946904a618dc39255e9811a5392a51c0152945561e2a885230af5358e008915f0eaa549c9a595e90b323b54ac394e11052182ca148d630bed57a6008934b22be1d5c3aa952729b63fc4aa888089ccb2c64a3c8ae915a2123c1298d8f1cca1c92957c343255d55461c5861d01ea07aca2254db8e22536c11e823526761424aa894971c720232aa8c7e12c0555062cc80112a821d84827ced5106e21dc439904f25920c247ef515f802255443b08f8322bd56762308b38aab304b41c25551a2be55069a587670b320044303953f952e20a216ac2d505ae0dca8afd34b0022188c8af8b25149e2b145bc8b6b168e2d543728b81110a21cc3db8765166e1d8457d95358c6e37aa3b2c57f08c238d497189c10f0e1e143b2515f80224d2c8af8b67167e2c745a6857f16da062420083cd066e3e64579876107122cbc6098419891e2b6c0888418aa372d9ca5ed5511639457e008934b0dca457c3b08389297a06244428c1310e61edc3ed8415035e51cc3c1933f27fe2c649728b14a7ff1e0c9ff8a2f14da2a9459580d7079a542e18b89daa7ff1e0c9ff533f8f062c5c99f95e8a8e72c845a8947528d22b7c6c79473131952f6008915f0ec24d2c593949996f64d463c18b4927fe2ce26dbc07300ea140c33496271b6d457e372934b00221d9c30c94950312221443987b70fb610540e5938f0dc2194c2b3915f16424b5457489bf9b7e26fc6f5515f8dca457c3c19351109d52569a5955aa2bf2bdca39915ea8c7004cafd53ffa92a39c29a5c01126964e665fe8b74a69700443a78bfd164e1d6c59c875d1f062d5c2478b6d0dca583c57e4ec59d8a2d5253fc0f90716185c53f53338bfa3b5235cc3370d7148ae47a88f2a2e319b4081515d840201023b2cc6b0eca36ea7fbc01b02451d963b285b29f07180c76ac59919ce17bc04280c89d8b2c9459b961115f5035e19b86e50afe233c41290d917d2118c22d871f0e423bc424a825b17de035c5cb4d1f8b2619c476249a38f624cca3b2c1930cc915968178d9c819319249a58650816f0f346df8ed510a9004605b95270192)) (q (ReplayFast.packedGroup 6 0x48fc981498b866e262a20dc787083547be91f91eea14f48fc85350c181424302730d3911cc14d963009364a5eb05e497a4ec9a47e3b22a64c0712b79511619894c89f67183c7d94a01a47e280266ec02719b90fee25283fa976f15745db4d65856a3592848d09128894da6129936880570ad401542578dda095a8d4c0172351461634d9184946b01d451a54bf83b252faa45c3472915507e00e941ea82b1644a0a551d803a46aa99ec0152679475e19891d6aa370cbc6d14a97904e2a5a8e2c611238954563ed954a863b0c745ef54fd866253f27b4cf691b854e6e1a1939aa623164498854198bae5062a86c3971ed93f3e34a8fcea9e71a648cb54e78ce257422f4c55f0bd150fe34f943ea7830d0c9e050698b9241a2995c341265548b6222922ca4af0b7c92b54db913235fc5cb8257112952ee04e809f085d095e3dd82570e4152e63dd802f0e4152b63dc8b96a9371b945c84f518f4e2182282c0af1341052e008814b1ea2222c33585051b5a218475c8ba5033a068c41f864d0dbe1864284857aa9331e743859333a6661c32a4ac59f1815519e59d8da515a94b4e5ab8b2715ca0bdc7c1c33722ea36927a8c14b11123d4277cc8eb02cd399677c8b3a829739942cc8603029654fc7c1414b9cca166430185f1029600449748f83105203141a582050e1e1c3426487a1239a4b4a35cc6b916422ba4a23c3dd04a60c6450946b98d7247426d3c58b1b4d499e11a9266a73308ec9b5870f08d64ef25e5c0df17954bce30f92f29d37108c57d4e659d36052c7328b80a6a34d44a33533f8c3a511a712c2531c4a37aa74dc01102963a6c73293992ab60e2499f94758c3233429ccc01127324e3a9ffc23b0712499c14f829b063e09b274dd3ff28ea052c5938e9b16ad51f63869477841e381a74dcb1316920f3496f801119ff33fcaab8e9b15c951d6732814aa8e71b7cac6864c9ccb0044442883f0c3206244398309082a4614385870d296239929ffd3ff0295519e3ca90758e161c34a589074a7ff00449cc93fea88f0e3442453ff911e210441f861d26a20e3a9ccc88f20a54e3e3ca870b0e1a52c411e823526754d463ca870b0e1a52c411c822f267533fe06f916b19fe475a99fc23b267d4d3611a8c0aa67f4dac8a68c0b104e1e84ac25333a962413ea898e64a05f0e2c8484419a8ba21ea0a5c14b08323f3c5c0441982962d5420c8b8089d315fc372902e8833052c5b98b6b168e2b1452780110c46221443987b7107e186459b876517fa2de20a5c4191f9e166497486030be213a40a58b6c9f9f16646a4c6030be2413c97444e9a09e2c9a0a5c4190b32180c2f88107029613a44428b7b0f06474419b86b9aac2282a274c4190c06352220cc4e90d722d945a6857f1f9e2c7419b8df908313f3e7e7888516d93f3e0a58b6716ca00444248b1d297a0cdc6fc838d07122b6c5848bdb12763f3a35cc4e90296004435c8b1f25aa2c9c58c888510e61edc9728b1522fb18645e7d0df164d1ae6274814b179e1ae45218a8115722dbc5a78b310f0615fc23092f123a2198432f8a0b136e260c80386fb0b66208437386e9131747445028943079a100c31f839d015e262a35ccbcf0296004435c888526a2556c74dc61d1d0d1ae65e784e90296004435c861d1d351ae637294730d72062443987b706124ffc0d78414979f052c008917d179e2dbc3c191d1142222bc30c91671d0e2bd274dc849071a0e2c64f947710e61edc74d517d82962f3c5b78b4f15ba1e0c1e6885121ff282c49d8da5866e36925e7c61900222f3c5ab90df910a20fa5e7c6e50c3213a40a580111a9222145e78c692ab53526008883e979f15fc96f88d5141647443c18b7a89d3052c0088b1716822cfc5a186e50f062d241e6888510e621443db8a0b141a4cfc4db89c313c2186437d871f0fda1144242856709cd052e447801121be052a148c1c903d9052e99990ff002213a458f8b1d28f21b94148861d07160e340a58aff25be2ba45e78b1485232c6458f801115a2352458a861905213526230848f0846363c574898d071231ac65c8afe89d34e642748bfd16d9106630c861d08322cba274d333269a13a45fe8b5689d31b9487f888f002215fc9c7838b071a4b7c4bb89391382052c27494888297223c2bc8d490db2052c8be84ef0886539a9c7c6e500223a3435c8291911e15e437086d9034a47340f6809305221e6c40e534d8c3218743728bfd0d7143fe58b888f002220fc30c86030c3a188c87f534b8afe31d235cc2f716722d5c572848f0d7140be81784e8a66700444478840a1ff2d045198aa9167e2b542018b2916761b941e6833717b624e44da8ca5128a36a465b905921fe0e7a877d19b17413e4619b917529993df616d807689d315fc37288cf17ba118471a94470df61edc27440ff817a066c07f4e7f8c163a1a5f3c32d10462f9c1b74e65a4361df2729c6e508c23192676d47d19da555264fcaf716422dbc5b38b0d193e519a31bc2dd10c5117e7be89a321d50046008845f0c6e222c3358dad10c24d3416f8eb907ee06740d1864d0dbe14249c7857a98cb43bc2d749b18dca3e4231bc45f00221416445866b1b5a218487585290a5e5514b0a44d99116394a22fc0112696117c5b78b7309b2549c3ab89b115ea2c2c58f83d3275e25448d844d9a696141400886670c1e) (ReplayFast.packedGroup 6 0x5dcad68e0901155946b27875718164dec11791cd17be022ab27c091012612026d6c61d03d236b2b26c38d1e9136b604980910fc23cfc2bd86db0cda47347f893148ceb222c3358dad0cea0fc49c8852f17ee1b7c36c95750c3a07b2b25cb7b2c931e0c5b6564780e601c43da5645860e1dfab21ca3f14fa2ad445e5641808600fc2fb563f8eba39faaf9d5f3078158f62f885ef023a125c9538ebe85fb207440982fd064551b65a38b6b166e1184a3654afa95e2c82b1dd4cd15e5349e1c58d26ac73308c7138b9eac6f1d5c1c4947cac6b3dd49e6563385b6091ab18c5990bde0214324562f85fa0a721ffc2df07fd2fee16f8bfaac5b14cc2414e0f9c1e58ac327562992960eea79fd6291e7d58ae0b88ff09e7f1e7c2818f3f29425592b14c79f292558964418eaeab6b0cec44d545186820ad4b1194510f8a00540bb83c12b6a49a208dc0eb02360332b11c7c705665142a5ccbed002a5204a5c4bfb8f6a358c5fd560d8d5e5832b10c341046a4e22606c071047a3032b0ac38b2c053cfe3cf85032a2655947078f3f09f619440bc9568ac231d5c1c4936aac070d04934926b06de08f407a8076ac031e7c98b48018f3a2004af8c71101fa1c32931d2630f791da63bf94a10ed157461c78840ab7b1024188842caaf7124cabd558d881245eaac2c171078541e63a79078ab071abc2098876aaf30cbc46a49a393464e42868d0d11531558633b8674aa970c443f746758cea2182aa2d2c72a2b104ca5c538fa9da52e4a318beda71e0d240bc8beca97305dc70494b8a9db1044a408413002e53b2a5cc0910d5e1204b0653998c3e3a1e3b08e868903142c240538f8fb60acca8a850b0efd3d6e2088f5a9a8710043db8f2689b3142c15a808a88bf052c34c8b27297213646a1888b08bd4b4e3ab914c9a87052c34c86970d36350c8afd55b07121d5ca3e914d2732457c0294d438de21d3c6a1938e94a3186452844d989b2052c34c8b7489b352e426c92d2aa2f222c99852d382961a645ab814b0d324b4c3728b6ca5a755142bf814b0d324b4c5bd8b8116da0f343c1833723362142969d54502961a642bf888f25a60cdc69489770eba24e4a8b554582961a645a454b982961a64589547d8476499ca3e44b1896220a2a3ec29f05360be413652f386860232959cadb22ab37646e74be798d632944bb88ad17cd400e8aa8aee8e4f1c5c393869916fd1c5e393869925e61c5c5934cff8c32400a38bc6990e2e19ac445886116ea1b947f147178d322dd431186890d320d343728cff25662d245ab8a9116f6294c5648b811672156c38b898d194a2a6a959d2b316d933fe37286991692208434b869b28fa2d5c5c08b6d078e1d5467f547d8dca350ea1e8b6d0f2a350a979c7270d322dd43938699164e1c9c34c868928fa222c335886110ca0b7c1e2834d07ee068c0d38b4925e652e45ab52f385ee4bcaa9fc761107d4bce5a4833111a62094495894125e6545ea668afca5e70cc497994dca8fb1c9c34c86970d361a24a3e54b9866215fc5e9848f167151f65a48b570afe0cc45c083d311e6234c47a8a051256156c8e8943d0f022ce46a18b7b0f062db43aa947c9a87223c3ad85791a854d466b68ada8ecb0c7c3b252b38e9e4d42826cdcf15c92f1e0098017178d27960098017002a27925e3c01513d91fce3ca931e8697006c00e834a8ecb1d7440a435d81be32e4959835c8e4f052c5b887270cd61d9437287f28ecb1c9c335814b0eca1fce5b4879d241e2dfa3b2c7270cd6212c0a58b23078e0cc45a98b4516e22b0452580110c461fcc5bb8b7f29e622043db87db0fb21d948218b35035e2f1c0f7903515c2037c6b68931126633a480b8bdd17d233844a8851d27761c7ca5c86652b06364a81ac61b03d21b725e3cdc313d21684a8b47f38cd60f1c198857f111a13a44698b35125615e46b686d90c362b82393c14b0e4e1fcc5be4a0f88ea01da4d3c66d1fe11fce0a58b710dca2c8c5a98b450afe2a245608a4b0c4654fc5bb871701c219845078a9a8e2f1bb4375857f178e1e2c18b83d514162834502898f13c2250c38b85e10bba269c2a6853f0fe5269e0e08691134e26b447688a5209a101482e47178e2e217a5e3cbc70cbe40d25e3c3c7066215fc6b78a0b140a260c4c78943178e226c4778923134241340b381bd0bbd40d61e383310afe47644518d7f125624bc478891f112a250c6908a0b1342413481a920b2a8954fe0a58b69002254fc5bf51d99afe476444a553f8f2a221c3e1887910261ddcb02857929611c9e0a58b4516462df41988b530afe25dc4c688cf17d220944a488d3140a0f1c5b88a891582292c3118851196e2a6c290953f2162228c6bf88f1123e552caa284950a9a482c393904d29fa07e44d05545878e214465b8521066255140de9557880e4172aa5c3310afe25dc4c6882512923fe4826840320b954fe0a5953f16ed551634889a7135a2264452840520b154fe73d8b7ea82b03842d853bb8f0e088460a498b804e262a1ebc3d507ad3ece4458fb297970cbc5e543fb8b360fea015c3470055255e3cb8956a2070e1ca0a4ffd8b024eea7b5cffd1ed51ebe3e991031bbe33dc43986b32a7d1eb644687af1d6e1eb2aa0c7d3110a21cc34c86a310ea0764a9fccf10e724ae4180877f263e14a4462545586fe045c08a9454a607)))) (q (q (q (ReplayFast.packedGroup 6 0xebc200810507fe1afe3fc8b808b8b0ebc20085c50d7e20765c0880396ea2dec589944715f91fe65a48b5716262b9436bc3dd17951afe1d781050c721afc1848301263e1dfc3d08ff10a1647340b886d70c961a2438b83c521a51c5eaf98a31068e023236bc091012a525c11794ea8d7f0ebc20081050c721074049869b02ee1f8435f87a117511afe34d9187239a1afa31cc619009e0e34b0e841d012a1b5a1d7c105075e18e41ff8537075e18e408283ff0c4612cc5a4826f16ea2d5c5298ac916f62db45c08b1315ca1e0c1ee832f22d6261c6d68db908c61984498893317ba278467093bb1e16200a36bc6190ec2013c99f838d24e61b5c93c4639875e0414ad993990a6f53145c043ff8c32222c335886507e24e442ba913c875f04143aa85c5075e041429b82b307fe525c31c8765011918e6285846b29c6269c70743ff868e4cb479343af875e14dc04a82b30c720c1c1ff87170ecb0d2468643ff87fe3bb238bcfbb08d6023231cc2b31d320d2431c43ff868e0ffca45463985663c9c3bf8fbb088a02322e2c66b134514de1d7943d0d2e142455d84dd8cda595c8e643ff9432561426e43af8d36594a082c82b020a117a122c2a10615041608285372c4609121d5d2690756495c294864c853b0d0466583bb02e205e44a58d2285170acc74c4245848a18e4082888f053a0a2c29b8341075e1ffc38b841d2b5a0ffc334866d24d258a42e247178ff203f43ff80932ca612bc0e594512baa296c8df92690116535c8e643af820a091429b829d05160ebc2bb88050e2e1074acc4717a4d20d040bb86bf07820ab48e643af911e0eba365c2dd0b890ebea2895d5075e49a4acc88192b76107419194d701151afe5ef957509b21de229bc10524aa18e4122946d16ea2d2459c8b6d16262bf41ee832f20590ffe38b861d0db10ebea648e96853b1a5c34d943c851718e4082829d05161074b27945108fe52fc0458537239a49a4a6b428b820a223c14e8d290682091414583af2ca61f1451c43af9e1e566214ec245020a223c14e95d085af2d545a38b6b166e2c4457d934b15c50b3691a904528c64f3c4f28bc72696414214ec105111e187441f428b86460b3416b83ba848b0414447875d267e014c14586970d3650f418f82450712212414e86bf060e206a122c105111e1d7499f828b0d2e1a6ca1e831f00a618e4122809710361afc41f4245863e1a6c34b875d24aa223c41f86bf1036207495e83ff05320d1c16e824485170414447875d267e014c1458091063e0ebc1c4829d053e513412f82372b5a023427fd1cd09fd0ebe082828b063e0244447875d267e014c31c83af012e51343b28f0f0532083c16e91cd00ee05c4a9183c516ea2d2459c8b6d162611843728c66875f0414145888f0eba4cfc0299255107e0ebc0b88e97111e1f1c3b243af875e1b2c8e6925717e91b2e6ff91df0c950ebe18f875d111e1d9440e830307fe1b2c1d783be87ff024404a8303257a0f0c1dd829902e21372145c105111e3abc082888f0eba4cfc029925505161074a1e85730e2e19b48e683211e760b4c16e83ff053237441dd428b820a594c2008177111e1d7499f828b0f362ea68e695692a450a2eb29964f020a223c3ae933f0c7220fc4208ba906420a2c14191cd2c4e2f7caba94bf104e13641064ba9ac9e11fc29b840102ee223c40a881d0d96192ca5f8ba9104e0f04ab4c3c516922d5cab48b129e2300747dd4639820a18e434d86971e2250f2869cb4916ae2c4c6dc8ae49e231e548e547178dbe563c0f6864b03463c4231cc1050c721c5a6ffcbdf055e0a9427f808c94734f3c4f28bc7257648d451c90448e2f223c83c8795296256ec6ac847b0aee1b6430e94728c7341e4b27965329623564a4141059056041422fc71708bd041608286891bfe19ac31c90d2acb30d04af946399bfe4734082866d0c72595e1568ff10ef9595630e919f2c571d9c41f4dff820a1a246ff95b321a72d245c08b7516ae0bdc59c8b7b16da35cc8698e70ab67222cab0556997962b928adc92b1c0d37fe082869b1bfd268e44589a310c937fe6ff8829254e383c1a4850b13cd37fe2cf85a10c8619044f38c07012e38226d6c32f1ad92aee6e18bdf2ad258ac3264483847a17121dcd1cd276d0416082867507722d2424188270b3e16844f382b51576025c20e877f1aca191caf94abb8b42167c7048f270c8e1edcab487811575120e9538e5913ce142c6e1866909062a3c52d84ad095d2aee5ba8b5716724b945b6480987ba2c4a1dcc3b90cda47347f895b3296e0ab48c392a70a12142c3bc95ad011a1f821dccbdf1b860ee440481710c8e3fc4ab448098772209c79f8dc308f6041432685090af62aeca26841d05664c7ca4b95f3041a3fc411781a30db618744044abb9c1256648ad83c30ee62f0a1dccdc317be3f8432593b7254e20a41dc87a115752f4638782dd0e1504166d6809301221f8433a964f2ca637fcb2a8bd10cd219b48e692a7055a279c51892f524d20412b2ad64f02ee2f7ca41864b297e13644138d65078137fe33a96532c9e36b45c0809301221f8430e90bd0ca62f448e692a7055a279c51892f501d60f140678dfea17b072c0499483217a1b6a6ffc853141626dc6ff9651865e48126d6cdad1e7e593c23d965110113a6e5aa8b73166e3a6c5715653ac9e) (ReplayFast.packedGroup 6 0x1e0476ac3dd1e8912be74e8f431daa164c7a984af14bd3b567e286a910e617f47998ed494bf21dc43a8a2d0d5e1f6c96392bb0026411400b9549267112be2c98f531d3a3d0c2578613107e00443578871082a2a0c2e585cf157e52aa257d45d0b263d4c2578f5b14be2f84af44f5b8b263d6c4398f690fb653927adc5931ea61abc438841506022a0c79f8a5b2b1602327a1c69917f93cfe854877e9e77185c8cf4efb8712573a770cdd11046108a762cec516e53966aaa8b1e9c9b44e4a734e0f8c2654fa61bc755186d32c63568cb09bff3744247881f1b1d37462478253022239346ce4d0d8e8634326dcc7d7248d359625485369abb302c7dd823f00ea11ea6a3c7d70efd34363e493789967007400a84a90fbe3dba1d5c3ab161129be1c58a6e97f71f4c95c4bab88224ca23fcc14b0ecb5504082464392960f02157c2f70dad052e08e810502961d0c14e82af1aba2fec00a42af820a04740a58743053a1f046a2869b153e1d949bc429d8abe158c397414bab66052c08e81050ff2209c2cf85990c860a745d58015055e0f0c54f83090e9212a47b7429d8ff216842cf814b020a525c55d8e5f13d6022c00f874b0e7a1edc20e829c8ff34a9c3fc4bfb82ee2eae0ec8e088ff304143fc873d0e9634ec0a5811d175646343eb82b30efe19142858bfb0e2d2eae34d92910026414495c92c7208a007c3db91a9142d1fe6082814b023a1a6c29b8a9f0ff21d963eb82b30efe1d9428580428ff31a6c94886cb802628c233ac2ff06061cc20a5c10517ea041408e855f0ac61cbc04a91fe823b04140a5811c8c772c2431ccb4d132e2b6a27fcb571626265c57243b596f636fc57e43ab967e268c9a8414b97ea14243ea961f29424734324411d820a047444787430f82351416b83b909fe16640a542d7855a1e6c3bc414b907e1864254411d820a047400c801d05ae1d2495385990952052c00a87d7229d052e082811d05ae4a9c2cc87490e7a1d2c33a86cb056a0d1c00e801902ee0f046b2872b029608341d583e925310b5e0828675023a1b2c15a83470c72166454f817707820f1465983b505ae0eaca49926885af041454f81cb03aa100400e801902960b5c31d8b1316da2dec8dc8afc8d7f3294770463b96f22bec5888b6b238e0cbc5d542d79df61afa0a5c1cb03aa1004082814b00aa0b5c30e90bd22e2053a16bc7f905ad0ed608286cb153e072c2cc801d00320ed48c2861924da1c34385863b04021b6c264873499670ad41a386cb153e05dc1e081cb0b320074603872f0e62359431d84a904021c3c30c8c0589921b6a365d6530d9518e6953811d823a167c2d089e6853b167c2d0808b135626bca4b8783142e0c6482889db078a0a7208ec1050c721cf43a58675023a0ee469d8c0519662f7ca6b801324ae4632659ccb30f6e1f5c82892c7002e41148d48a17003d32ce72f850b151d18e633a8105157604741dc8cb3153e56b431c8a310f42142c00b87d7151d32ce0828abb180b593c72c808a97ff01cc7a14bf58a121f546034ba99f5e2bf255dc59f0b4228c254fc53719e22ffc3984a39abe64bd2518c04100861cd24d3c017002a59024d1c32f16111b5e5a48b3916262bf45728c7516d918e6ad69653231a005c00a80430c711b2e79387d7002918e69f9914e8b8b1264a8e45378e6a4af4397414b8e9612a4602814a89bb1f546a343b589520ed460544ad8aba156439744838e62158439a445f88ea4e421dad15d0e69052e25480410e69041608286990296062444288730f6e19d41da8619107e1d543b0875b0fb2104c2089481002e518c00992bb258e411400f86e50f0626fa1dac1050d322ff40828699029619d41da888510e61edc0c48fcf0fb2104c20889e529023d6c00b946300264aec96393cf003e1e0c97243b5820a1a640a58675031222147e783b508be489c3a784ad0c3a3a321dac1050d32052c0c48413082222144398fcf09b2014cb1b8a390aba155ca3983b50cd219b48e685a1090513661c58c1288bf041434c814b0cea062444288731f9e117c30e87d909590ed61da8650895b104c208840120a23d6c96393cf0dae48d222fc6990cea0624208888510e620fc3ab952704d60ffc2ab86d9239a117ca5082331fb5117e2ae92a70ca205e425643ff8826104420090512902005c00992bb258e4114a23801e875f223c3ae933e8653282c5d0411d80ea19a49db4105820a1a540a585991a76041434a814b0b32180c2f892e916922c4c194849b092e041c2cc92a713ce54c4659834902f2047497a832f080257cc1bf83c5127233a4a6e4329820a1a540a5859925d2021432881790c0658c48e68329075e2d2424292a713ce2ec43bf87810f6e2dd459c92e716d90ebe2cc869525d24a9c1d784971cb2010a1d7c5990d2a4ba43019631010a1372082c82b08be041430c83af0eb6309a1d7c3af0a6e56cc26c83ff0b8a49a43da807129ae1b2a2e2c6690a0655d404b91c90839136679f83ff0f42473498b82b30ee655d420e43ffa63e461c1ff95b7083a47342d084d92ae914de29b83af0682171414e92690cd2140c94586390f022dd45bd8b6d15fa1b944df87b71e4e2a7c4f346398a064a2ca4983b113cd17161d78f3f2b3114de1d7947502090ffe98f9187083a473434d93b6875f04141d783ff0c721714ad9853687ff)) (q (ReplayFast.packedGroup 6 0x3242626c091012a2a7c77b4ba39f161dfa5c9ced716451b1e02782988d5f0e440a844dba1a22a720bdc69902ea322c306817b017a438a0c4d63b163905ee2c986990cce06240ba90b90d5e322c6e18ba309b6325c22894c302f513e641789f5136a4b2c79a417b82f63fea26dc699191605d485c86af0b26199c5d18dc302f606243068c4d08a23fec0459487038e3bdc36d84db0d321abc2c98667174654540ba860d1916071c1fc86db0ace062485c8b93039e589c32485031b864d0c067906b25be0554417839113ea27ec4da8ca519d2278427c8e7b0f6e1dbc115830d0fea1b1ca944ffb9eea00540218a292aed313664b817482f702443ed8c4d02f53cd67608b6a9e1b2bec3c18af697272ddc5b48b7d0f062e4a73dcffb0f024b2c5848b1d21a62daa5c9cb0f16462da45be8b7117264b2a6dbd25726d932c65b58cfd16e505ee0488bed02f531360398071151e1ed4285952493d31d649d049e38e7e2f42363cb79161a0f4c59046398d8e2c7a2e6c4cf053113e64f18b72863b37e431c417589f2199c2e68699189a004418e81890b2632c40ba89e899631a642c98c4d1b6e199c5d18189063a1abc5be8c8b02b2370c59190430fb64e043c0863e93d3062418e86990d5e2df4645815916ee31345918b690f0618fa0bacdc30c92192c281816b02ea01dc7f88e8513d1313618e818917da32c43b1d51520850c7634c8e7b0d32199c6e18c8b0b9a164c3b1831d189a00447868667189a164c34c86490a06370c5d18c8b299e3cd43ed90189e6b164c3338ba30d32370c35781891e6940669c08ff10e1205bc9799222989b164c34c86490a064ee4acc87a127d10c763b186990cce370c64585cd0b260c740088c4d1e1b589c0ba87a11d0a022a626c5cd0d320c7400887630b26199c3248ba30d5e31343ed876f258e4ce4828870d1062083c69289f4989b164c34c86670c920c74645949d21c6184492185cd00221abc5d185031b8616943118c4d217a20b44fa89fb13fa3294674896b19c257847868013002a4ce4828801f07aa35bc80c905a9e1b20b44f98d21174e27ec5f489f5194a4e043c091d114562c545908b191e462b42626cb2516aa2b8c1d3c82d13e62e9c6d2431d83121a643b186671b86164c5d18c8b0b9a4ee45f6831d02ee52e415687a1259e4aec4f28993129a1de464e882d0f6e4f3c4fd89f3091e25ac5f48d2121663b6c392957b1c662fbc1d3853f1e1a54623b1c5930cce1a646e18c8b0ec605d40458f530d32164c3338ba30c92140c2bd8c8b0ec6071c36d86111b8653bc8524aab962a2c7471a8b1893c72dbc5858ba116c91d8e2c986990cce370ca7785cd2bc62e8c3b1955d2b16453c4168bed297227ec4f992bb13ca4f3c91a801f132625345f48ba71a423c8a3b1c6990b26199c89c81890b9a1d8caf186990cce370c2c98ba327722fb4855831d2972278c9c782ad1eea4aec4f28c4d279e46a400f86e5105a2aac6d789fb208a083c5f482991c6a0b647364dfd9b861924325850302d63a5c6fe514f8b2644e66e194ef299d42ae34c93b917da32c48559544a14b164c85250d3a0b635bc3c086530eee370c32585031bf942f65b78b0b163e2dcc36392171e5a083c3c087830e1a2d92855c6710f4a54127efc24919f53f3e1ea8361261132ce5b78cb3163d3eae0d38e4e9e47123c0888d8f22423c8c40f88230b161ee43918bdb1eb7102c5cd4ed7ac263694aee8af88d5b1ab45884e8584661c32727ccad00ee219c16d870c97e720b45f992ca9acf0e1c9b54cb394862ae49ad8b728d8f2c2c1e98b728d53446c43245cd99661b1c35485cd0cce3bdc2c98ba30c96359c0e880fd153d173665986a91dee1b1c7b4859329de199ca788c8b0bf207542e646c78fa61aa45d586c717c64ae268fcb6b16223a1457d4cb38b26199c34c8c8b1746370c77b81d1095233c45144a8396f236fc57d40fd8e0603f2357c8811a3d1ab682e8b24890311c49538829069228c220cc2632815062620c861303121d2486f44199f9e06242c987d30902106435686af15064ae4a5394711f4a3cfa20cc7d31dee10647b484a914521cbc727830523fd2a0e24081890b2620a43e986ad0d5e2a0c65992b90ba6468c05f930e890306242c988290fa64a9c5f683491962397c76b84809e870d045e683e9059e0f02799c4490e5d10663ee84189daf1ab435780169d3b0f74b284e91819e194c2e74ced881645ec8bf4cb18d5a1f643634c4d8026005c01e49e397da58344f1905102f232c244fc1f3113d297e2019338940f58d495e962e93df517420a8cf1258506264428188916303b42e846b9879a19ce503893887ff184c99741898ce606242c992a717da560c1ff8f3b1c1e100434c887327721edc3ec8efb2576004c91a89e5002e3f7c82889ef0222265c49e893f17d223d479146738d32004445844af8f063b5a1ffc1890ce612bcab08f430d7221cc3ec83fe8d731ab41ff46738b2634ec257ce9d1e8612bc79980110d5e19cc3568875189a297a339c4af1e6600447a18e9d21563a4496f85a50c46100443886730c2630dc42192db193e0e3c676812b297a1e0ca0091d70d72061405781b91f553cce41f88410c2e0e3a339c5931e66185c41f87672a4e19cc2e54f339d3a42ac74892df0b260e3c42087672a4e19cc2e99605019e) (ReplayFast.packedGroup 6 0x2a245258b690f06035a08dc7630cee1a6477b919925ae046c2cc8ea919cd046e06488810cee2c8c5be888716ee0cdc20187d3185625448b38af912721d8c34c8ef723323da48218b531b4a2b843b48731049209849198abb1cbe2c3c1a2811a8ed303245a988810cee1a6477b8f6916fa221c5bb8175168a1d343a08b3509522da49788a290ca6098484e47638192220433b8b23066e100c5be8175110e2ddc34c80910fb621ec6158cf105f624e44a8896722ce2be43b180110ed242845fa476996e22c8c5a28b530e4e36945878ae117260a5c4f7823b008a013c89c8c2f16691d8e06488810cee2c8c5be888716ee05d419b84030fb630ac4a8916715f21a6443d8f69012233c417183cd168a2a245258c4d2a1e502c98f874d16d244e43c084a90c7e21442cc81591416281432589b71306250c32987010df60e740fb881f0dce41042da8927015e228233bc0c917da1d8a064c699019232fc0648bc70cee1a645e0876917ca05d46478b43157a2a145238b5116de2c8420183370ee919de34c80c90cee2f1c6478b788ed319dc34c8c8f0ed12f1e064869917822f945e34ee9847a1c325f2c6990b323c8497389a703aa07445f24bc78cee3ba434c8bc102ea188c5e34be599ce2f94328860101093ba63f187690cef1a6433592f310ee19dc20a8a2d8cd653cc7a094828cef19dc9a988688193032404a83b90126105451643b98a121f6434c8c0729420ee432895c728dd3ac600b94a28d5b0c5c16487ee819305d444088870ed21ab40648b2116f22d0c55e8a85148e2dbc201833720222d443bac83113ea27cc4968ca5128a2e9c6908cb720b2197c96140c98c4605d444388810ed22f1c5fa81070b323ac406483370806368c8698938819305d444388810ed2188c5e38bf5020e3ac496d8599163e20b44f98ba71bc6166434c80c90a16041c1bf8381080209241298ee915d21f6c3ba933902ba047c0e7812115a2192cb2090cd0d9a5484aa68afe9d632c946cdc82d066e366a5fac69919ce2f9430086cd1b8612aa5e3cbc725b63ac419b8bf49d6320c44ff88af13e62e9c4fa894521a20f342018fcf1d62368c496839d073e07e405982e4a1a34b6c5faca2b14d22a8458c90bd163d2f1e5b98b55168e2b145278a8d164a15fc4168403066e27d44fd89f313fe31ac4a289e117d22e9c69088af23d249041bf825b04b2045c08a917b20fe3c246bd8f0b2af62fd428f85211b2d1ab644388810ed21a6477b87d308021ab459090d116f11ab65e3888711021da42cc8de30d5a1a6477b84010fa64bd46158c80a5eb05d434c85990d5a4b6c77b8f69080220c44f98ba706fa0dfc12481071452339c3028ad1219a50a457f46ad8d32166477b8f69080222045928337105e27d44f98945174e49046d18249020e28a467386cd0c960564a1486ac978f05d444088870ed21a6477b84011ed24bd45e3532d8e82453297ac6991dee10043e98175265a208c19b832f06760ce496f8b17145629a45508b19106237dc4fa89f313fe24b46358ca5174e22bc8f092f5113235fc45f8117022223e444a88db03ca038c21685b30632114422d8ae918de2c72996d32d269628dc556935b16314d2e34c8ef71ed210043e9857f106227d44fd89f313fe27845d38d21115e4bd41be8bdb022e092461590c52b5628a49c692d5260e1cc424284a90bba1d34785906d15d14cb60ba92bc978f1f4c5aa8b47158a2a34592857f066e20c44fa89fb13e627fc63589e1174e34844578da52482368c8f48249022e28a43988485095217743a68afb20da35ec29f89b88ed31a640ba8bed0ed252e4a8a92c7178e005c96780132576264c4a68033003e010c5f293cf217b37dc85e532995a236b457f50d38d32434a85ec83113e634845d389fb17d227d465290bd23c31e248f050bd994a2a6c2bf88bf25864834410849321794c5e08b8382a61f430474452f5a3ea34dc1c14ff5878e3fd48ec506d8632093c836842c9a5b34b41be52f38d3253cc1848876a5cf534479052e58fbe21ca808c59919022c842018ca5128a404296dca3315524d6c58b50118d32404459052c38afe4df437586ed22460204a8052bd94664ae65548b1726b62d0a70fce1f12714a669da9232a5171d2c6d952799b4a2b8a691d4d51a4500b659d8b171cca00b4a33524391ea17827d4cfa901c5489e39d872ea3cb047c8f24297870e0a5a4d3c013134d0f5e1ea958907ad46e63dd91b8a3470cdca4d50d190620cdc8684207840e099a1cdc331078e0e6a7fdc20f1b052fd619b837f022a227489188f102ce3fea3b4cef70fa6104c43992b90a122fd4b0f8768a24722fc6bf889b234604548915223847647fe1c3836ca3bf435466287ef0fda47ac55b51c9865e4df28dcc25b0131468e4638895022a482a8c3c2bd073945c601d803724fe29d28aec0cf1ced453e2308c868a9f122c2a75139966a11845b444978036125a808c3372021434e652894520230f348084497892e4d52868cc2b13e942f68fa90ab86f21c8a852c90304454066249849514462fbc2ef4ffb8792109c15d839a9eb70f2444c4f358e7a14da76bc7bb013139ee7ba8a289c931d2c6dc4c9799d641fa4e9c89b13a532468e88b1699172c8ca3c8e491631288e2c588231eb65152122c30d048905ee3a68a2282eb05d40bd8699110e))) (q (q (ReplayFast.packedGroup 6 0x5400b801300863cd40828ab313da1e9c329865713d622247a847a7802a005c0098c7113d622243d388611ab241e2638c015002e004c4f680431e6a041455985810e9e0f74605820f20f2381c2288c7097ab094c19781111bfe2f545534ebf8bfa3afa8b4c9e50c3245a275fc5911d7d45a63ad9168a90f1004919548390721b14277547981ee07ac0a74f59a42619ec16f920e8aeb15d47ac54758cf6173aa39c60d0cf640ea9abc071055a4d5a98ac7a1262933663008cd89faf04545f787250e461eec7eb54718c2240ca777c6791ddd4b1624f92c5003a111c3978735173a0c1c86e5241a4820cdc59245ed8bda075c29b535da6ba3dfa8c8d1911f494f7602884f0a04b4054812811f27b951be36c86e1034a07b2a36c0cf01f216c45a4545190fe173a910d25703564882a23d25703561c44910c531088a488403b54018b2a11c42e992570e2140ae1d894f492c72ac41a8c0111591001e6528c6b0b023edc42785af0596064428f8d7f1146019446e8963139a500400380e306a240444bb4007800e02c4815540198d616042d7851f08c21e429f9c007015e3ff488793e98a8a13da9ebc59117c23d4c4148d3b1d7e11c41fe8774a78f03f4afd53bd8c1e438a7adc3cb1eb54ee659387f916c54a566a287c1118a1dda93dd29513193cce2008cca895b3ccc256927aa6f300747d35253861e10b2321c3411112494c1f6886319c653540cf86429eef1d0c4478db31eee007463b84490f821cc413386750efd0bde17b80111db93dde3a1888f1b66322441f861926f23dda9dbc3c10776074404b53b588020eec7b6537989524f1c04a93789dbb3b746d18b3aa7473e14a698382a7433d3c5a5538f9d0216cc9c0cb3708c22daa732ce6507054de63e593da9dbb368c76e4f4d9e9a2d52913d50d1f093cd691387cb1e694dce35086030be14db688b8d1501264d1a270d399205e51fc07c838b0b22175442284e114fd4d56129848d0f721c929a8cb131cba2e028b2c88b22c9367e2c885f30bde075c6cf51178bfa164488b51658bfa16447078fc510863cec3ab874b071202ec8b29117a22e303a8b2c5fd0b22367c04981d71a2a4ea26cfd3470246173c00d868308f902ee2c885d127fa02ec00d8c0f296a17ca458c6170b2e22c26a0d16516c5344643188650f4a3af25d7cbaf1a81021e3c28086975f4d4425980c916922db44c189b715922a445298b7b1a222e04aec87830df61c0440f86e90dce08845d785b29a232d245b684b3019224bc6cf8d110c3a4b36445919f259a2bf26cfc8a916da2d2441a8b7f096603241ee83c717022c9c0a58b630b02367a9a9c8650f4a3ada6cfc3c5130626dc2d985af06aa194c6cf9006a6a34d4425980c916922db449789b71a220ebc57e821f227e305a688c92f13062b9468894dca6a30f741e38b8124aa2c9a9a5c9c3131e24ec791530d9d0a01da97ac249154d4bce5ba8253154d4b0e3078e40a50b087c3c19142a33324bc6d68b48a27312242468b98a1a730543f78aa3058209c4a9e50d18d3a4c32850c88b213b218c43083ef1d6d404653387909ed3495c9d14f4d8c7e2c627a0d01f2c893aa65a482f70b65397e5a48b7f24fe2d5a6d1c5810afe2d2a6a4ca0b130650ca66dc01b025132fe19a9284991f1cfc3854c4d90c214bc3714c2f8aae158c3704855816206445d6461390aa184c23b8cdb1e9608d4615485581f601c4617860f10aa0dcc11a9341189930ae2ca8c2a989b17542e784711857165c4f3485598562b94617860f01f601c403983c521d649a40d58cbb17022c9c7b68ea30afa16542cb8593066e2d5cb088fed13ce2d8c5ed873d046a24e48aa870d194a25143c0839f0c4e2152617c0fb00e2209c9de84712682174a615cf4700aa2fe607d838b0c2e4dcc0ab4bf5903e3b825f6c25317f237aa5f2c58116c52f2e445886310c22f1e33f90ea97270e3460e49a78be2047c4d34a2d943e30740824a1f945a052c7b6838916262d241c68ae5164e0f1c5e58a1f16ad28b61c48b1316920e3457280df16c639045c083dd0cae594250fcb13065e2b945a4814b164e0f1c6b6892b174e546c0838ce693df0d041b7926b01f60b7403b49878e7a120c9c6486d8f3a526443685610e521f84042951290db1ddc3bc8449010a52c43a08711040628649fb859d28511dd641390328ed3209c34f8d488ecb326c96092e88ec70f7418c8a1f084d1c9e1ee8657130d0826104882709061cc43eb876f20de005234cc86b10da076a01fc5ef0be61ac435980c5007e4b3c3ed8f4c8cef1f643e984aa87fb3fc4388823d046a4cec29380768773484c90781a7195905d6446924c8237572c9eb40d7836a06cc1bf40c9969256745b6401182ea1d9434c8011012602543ec83b9082a21ea008c0c902361a645e08be516a605d45a2887310ee1f6c3e19043082628b459180110e4e2df458780d72131046e064888116fa19dc5918403066e046c1fe859917ea434c08389391b450ff644380c9110219dc5be811b21321a64008876320862c8c19b840302ea2d145a98727161e035c43d8c2b1ed2466496b81cb127236945c98ae10ed2192c84e8827045a0db489881a707f91da65a9888116fa194c3668cb702a2282c06789831b61035e0d783cd16ee1edc3b48b692a16035a3b4d1852299035e5b88b771582) (ReplayFast.packedGroup 6 0x22b49634457859a410c22b8e17258d115ea1e8889109650f41cb82cd208609540088ab30b02297c00b80150026264c4a6803318ea3fcc41689f513fe16e44ae8977115e18b421c86ed1a0e144c68c91d884ab005400b801319fe27aca1e801115661604166904314be264c4a68dc7106227d44f98c6b174e16bc12a899d082a4a7419b8f85038202b44bb8bfb08724aec5cd868b274e4f3a12ac2cd208620c44ff88af13e62e9c4fa8ce9287a004455985811b8e005400b801319fe27ac52f839708ae10a4213818b036e095466683171c0e31c47584255a87a0044559858118d616bc4ae8a5f002e00540098993129a00cc2a282551afe22fc47588c723f23c0c21a920c8a8b50f40088ab30b02005c00a8013132625343458545279e47e4478891d114611744f24457872e005400b801319fe27ac22b943d00222acc2c082cd2086371c0c8883113ea31ac2d789f3174e33fc52f8017002a004c4c9894d0066346422e825513ca1a2c476c91d279d115e1e2943d0572220475b886484ab160463585af12ba115c289863323f202bc0de88ef11da226c5cb920d04aa0df268ccdc7032220c44fa8c6b0b5e27cc5d38993129a00cc1f38d7f065e48cc804897703fa10e444a4cffa87a00445598581059a410c00b80150026264c4a6883113ea31ac652895d1d0216bc54d8cb7109e214c165851f1afe23ac6b491f9086a4fa252fd43d00222acc1669043002e00540098993129a00cc2008cff258e20c44fa8c6b194a257452f89ed0b02195c7db8a9b1c2e56fc42785af078a0f7c828851f199635fc204840b02b2231c88785451ff9297ea1e8a5f1a1b4f3c9678c9c99ff50f452f93cf08024e9a52fd43d002a005c0098a5f13d6100c4ce8ced9102168e2d1909c98eb0b345f8904294bf297c200840908160b34821943d106227cc69089f512ba33a465280111566161c00a80170026010c4c9894d00663dd451492bb185a231c5d9905118ea0f141ef83e1199635fc0ac865b18ef18cc28a884e98eb004c00a8017059a410ca1e8011156620c44fa8ca519d22ecc8288993129a214c796865d0cb61e046bf8df70f1e3ac468c94629767264c4a68d6f065e0f745cf865d0cb60d5c1648d7e935734845d38bdb0222208c19d833922f6178248ec015002e004c02192cf0c0250fc2fa48cd985a161c6b9848f18421a347eb47a78e8e23322d1cbbd26a50bf61568eb6859b50f43d393cf002e00540098011110a2acc48e860f0c3a18644f685a3246a0bf41a6832f0e4e27ac6ad82cd1112005400b801313da037c4f287a7279e161c4cc89af08c21b948b58e05176526663ab879d21425262166c7a7059a30e43ce882923c61df217ec91d0c32279430e9235002a005c009860f13da1e9c9e780111566161c44280431eea414417e904509d228a495d42fd8f4e4f3c08880150026005c17e801f007a4a2cb1b92bb135e1b9424784611b1e25944c68991136a2fa496587e5194524764428017002a004c48e89ab133241441c488429333005c00a8013007a4b3c1a68999246a0e3479d947a93331e9c9e780111566161c00b8015002620fc3ab87610e9626bc4f292bb02221b9424785e1132226545f489411946380c6c4491d802a004c00b82fd003e2fec95d87a7279e0c640088ab30b0e22144c9894d04a624740888115022e48d46959051133248cc200840910ea21dc3db868914a245ec376821117d92946749872493331e9c9e7811704a60054009801705fa007c0088ab3110a264c4a68033127a24fc48c8be911ea09dc616821f28c633fc4f2848f1b3a1bac7eb491d97f64aec12980150026005c17e801f0f4e4f3c18c80111566161c4428993129a247447a85e10bbe1a243468973127a24ec4f0895310ee21cc20087b7085a1fd40ee90da92e70e041c1833b0672563248ec253123624fc13b8381070607d4410833b081233b2444cbfb25751e9e3018015002e004c02192cf0bea1a7ca1e46cb94a21d54a41883e85fb005400b8013008600f417e916889d33b8440f842285fb50f417e84e928c61d3c3078e8c89d300445598d0d2576004c00a801705fa3afc9e7848f0b0e220c37886e509d226ac79d9625246a4144321cd8f065e48aa274cd0d2576004c00a801705fa3afc9e7848f00222acc2c3803d04de3b846ce9235138229fc8b9897685fb005c00a8013129a00cc4f682fd135e118427487430eba4aec08290450dca2acc2c0943d0c86195c6b58c730b5e394c3c681f512fe0cec60d895917fa3674344848d091225cc3164643a87a005c00a801305fa26bc274874325761b943ae904513da11844f58ea7279e123cb07899d123a190c82844e9911e1e9c2748eaf20a113a600b801500260bf44d789ed0d964aec19784e919124f3a365c015002e1b2a3d3c017002a004c02187a7133231dc08247a7802a005c00989ed0b0241143d389eb24aa26744448c718f5a4142444c337002e005400982fd135e27b463a83c7246a40b430e8cef25751e9e00a8017002627b42c082fd135e411423086570b5e26144c48bdd126a1e9c828821f07ba493a3d3c98512d625fc60d8017002a004c17e89af208a27b42308f771a524aec91a825301323f9c3db856727b50bf62599079002a005c00980431e6a1e9c828874f007a4ffc23d852b0a6601d444782fc8f4f)) (q (ReplayFast.packedGroup 6 0x6a4908420387da218c43285351c420d0490c82d31d7a01dc69181a904064842219c3410b3620a2191c34107da3bfc937403d962a2cac8aa8ad2802f1a7c9734013a87a005400b8013008600f473d92ba8637478444c41fd808e15ba01ed43d00674b3c0088ab3059a410c00b8015002620cc4fa80330b0e4f3c2c08c9d13d900ce16690431876005c00a801303fa26bc37285d9258e25dc4da803d208a2534019891917d20c6c6288cc90dca094c6f5833b0672482467d854b0866274c3de431b802e005400982cd03fa26bc3728011156617649638977065e414419689b5007a411482b8ca518d6264c4a68033041e084c3f489ed066e37ac4ce87b706364e2c1e283e924d2214419187812bd646a23f4c6571d02564c2d7845b0df2215442b45d999d2005c00a801303fa26bc1669043007a41142ec9051065e20cc10f835713f627cc48c8ba704a648cc20f82768bb34cf4207c881241e2f1c431440d8f3a41da0fec40d002a005c00981fd19da27aa206c017002600544ce82cd208600f4aa7904483fb0b348218015002e004c0fe89ed105a27d465280111566195cadf8015002e004c0fe89ed00222acc1669043007a411441689f5194a3edc6358e810322195c42782cb129a264c2c085b90a3e230c4e58d7f1ad223ac45f896113f62fa44ae86f1072e47e421a84670f224d5427b41fd8fd24b1c0fe831b863600f41668017081a0f1420783dd041e4144995938a881f00f48228253059a410c41889fb123209dc18c88871d61103601e9045059a410c41889ff115e27cc69089f5194a00445598017002a004c4c9894d00664b3c65488510cb6197464e8887279e007c616824d0f163ebc3dd91451afd0c6e00b8013002a2674166904310620044559803d208a264c4a68033259e22744f98ba704a63e14206840f066e3484616956d0bb107f61669043106227cc5d389fb17d20044559803d208a005c00a801313262534019825303fa007c6868587049a1edc3dd8875080241541c1882106720cecafe95f6849b27cc5d3825313f62fa4390882107020df40df86eb0e4a093469089191c66044408a917b112a430c17441fd8022005c3ca87c30ef21ddc2868523286900f600a80170026010c7ba831b28c64fc495d82cd208620c401e8015002e004c0fe89ed1a1a50f244ecc9d279d00f64f98ba7007a297c919825b1a4227d46748ca5287a005c00a80130636518c0fe89ed00222acc4c980330d9e30b44638bb313d61fa64408f6a89d733ac610403d802a005c009831b28c6414411d81fd13da00f44f584eb24e220a201ecf75002a005c00980430636518c9f892bb20a208ec0fe89ed059a410c4c9894d109620c44fd89f317d22e9c690803d0ea61d6400f87e913ca4cac8a592351e46115e43f8828807b27fc45789f3174e0c6ca3190510476005400b801303fa27b452f943d132600f44a692cf1eea0a6c14c8387061a48d421681e1193a4f3c08889ab04b60e0a18dc31b287a2fec37292ba863750f40088ab3259e005400b801303fa27b422b92c7059a410c41889f5194a0c6c64e93cf0b0e253479683df14be24b44c9884f0cb622fc48289b504de222650089768637297c166904308ae4b1c418943d00222acc4968013002a005c44489ff115e27cc5d389fb17d227d41378043132625340198f750f1a4a6c3c188bf1afe22644948a2925761b9418d884d113a0ce4afa489d8dca273c482895d04463f2c62d89770676225421984350e461c7c316825b0a9a1ef218dc427063600bc1758720911327fc45789f519d232944c9894d00660cbc6838e1707ba2e7c496865b06ae48ec45f854584323f2c4bb4457802a005c00981fd13da50f422b9212864f0b641934457a87a005c00a80130a8a0cbc166904308ae007c41689ff115e27cc69089f519d207f44f68a5f00222acc0218993129a4b3c7ba83c506b2109c2148357019e0c4410c8889246a447c09681e1193a4f3c51485870bc245ec95d488983ba005c00a801303fa27b401e92cf0c22053a2a2c54520a24e1ca1e4545802a004c00b81fd0cf627b222bc015002e004c0fe89ed0cf6255ca1e41fda87a005400b801300222acc0fe865713d6220432984572662414222bc2cd208620c44ff88af13e62e9c4fa8ce918d650f40088ab303fa196432a858114be09bc00b80150026264c4a68033065e48cc6c48d07117e241422b835b0b6607c4112919508c2045447689e488af50f40088ab303fa196400b8015002625344c9865514be0b34821883113ea33a44ff88af065e341c44c88f913e62e9c6c4865713d6220432980df2b9a229a0fec0170026005422b899d066e50f40088ab3059a410c12a858114be264c4a68033106227d44f98c6b194a25744bb8ba70b5e4e0c318862d17f610e47c284f30a264aec0fe86e51f3a518c15c879d2675115e166904304aa50f40088ab30b0209bc00b801500262534019839708ae0cbc19d83391b8e20c406789f513fa31ac652895d19c216bc2a286310c5a26bc0c2843508c2483444e889511de2374459816501c601340f081b90271115e00b845726564144166904304aa50f40088ab30b0200540098dc71062033c4fa89f318d6329469085af0a8a26bc23089e5111227ac1f694a5246a373c47648898b02470a2a2c0172656414411d8e7706e6) (q (ReplayFast.packedGroup 6 0x195432c9043234240b437f5043a7761e1c869502d83f60cbca9e5009a6622f1c44e4fe7a1d619fc9984f8395a6052c7c18b1480d30d240344fc187820eec0e8841c8a4f149c4624f6799ee3d9c7bac4130822004a7b3ccf710ee4dfc7b2c6b300253d5618484131ea31f640094f3b8c1e2aec2e790331e7303c40214f35865e37b25efcdc317be010a799c10516c62b941ee8fb72332282a787c07317fe449c1de4f0396ea2bf4a668b269dff1c3c386853324c93b8e2c08e810b5e09d406e80d31ea932362cf8c8c9dc30ad4afc4ed18dd63f0275fc88725fd3a7e10683bb0492521a503d3cd0122281a749c5970b2a010c23b89e89cf7126423484e68617004c1328f8b0fae0c2a737c2651ee21cc2730c4a519ab17bc34e85ec971311f45c480428bdb17cc2f685ee95774d049e44a5f9fe22046386870b047a11e403b47a781f619f42e7479b9d6e4cc2368c73f0a6d0b7616e82408a6f0a7429b46b98e824daa190c7d314be28a2142c84f17010a0e91f8a3e85031f540b6c7d70025053639782810e71023e32b8b4a811b16842cf80428117076474f40438116023c046801280831d1c3e08b7f029a010402187990aee205a021cb7f029a22340208b810e8e49246248261050a1e040b68eb1008505b65c08abb18562d8c090ce791691010e4468b810e8e3124124804124920984142878109fa2c9c3cd8e970f821cbc1908013083a3f84251804302da0d240908282864339bc19044fd8d72489a190c31f03ce09843bf82b702d20a0a18fc16b0c9d0a163e088170da21b142b98013252a2aec6fe4283906227d46528b8116c63cb45cf884f078a2c4c32b81ad01f62d22090cb81034606641de8f57164d0106446881110160c7c19087c1050601dc020801309fa3b42020c7c10e8e1cc419087c10506514c5b18077063e0c345c08747049209841428cd50eee2c9c2928501008205cc1a4872f0082024c41889f518d639849f090dd024217c406685f9019e1e9a730c48516ae12a42c384f10c3645848fa47a79d022d22141c32117021d1c3e0807305061e9c3bc8777056a39ea404c65716911e9e1868b2719aa09247304283863e004c79c80730e8e4a5213fc6571c2d05363a387c116fe3a4c1868321063e203403b814d002610742b988130f021e5c5c0935d164e3afc41889f513fe329445788090dbe157c3d38b9f050609fc9358b12901307740f593d12b1e10bc66588089d7f2e04758cc831a9505363e08747029a1cc26a5c653109d20363cc857710250536749831f06421d1c3e08261050609fc142814d0f2e3adc3bc8777102621a480f8523272105365bf830d04921f045c08cd5164e20c44fa89f3194a33a45d38eb10f021e6474b880d03ce3afc589814d1a962d5c32990dd0dbd3afe0f383eb1ece56e479586de829b2c4c9a88aa7019e041c088814d15c93ac63e087771026148c73d4cd59efe33549134e938e8e1f045bf88151e1e206c2b9924900263a4c73082610f361f043bf8e7b9cf63512749c7470f82206c2b988150f023a5c2bc879516da1e5c924801316721e6c749873103ce2e041248261203e01040b4882f13ea27cc4da8ca5174e3ac46bb8b49268203c477181ac9d271f043a388150ee63a5c40d85730f02159c2bc879516da1e5c5c0924900262ce43cd801d056e05a441789f513f627cc4da8ca519d225ac5d38d211d2609247588d770df61bf45a48451041e4d04615844f2aea12142528b6316ae161c5cf8d8f12ee2c4c572832d22953ac64108b9f10a20df458983c51e653a4e3d384850896110c98d8b492682174c06780fb26a139ee4628abb1cdf0574462441b832a106a730c747189138ce30e8c289c0b2d246ffc65716c537ce5a2865716bd1f363e687cb0025359e24e8f649aab146474442bf928e266c505839f073a18b442b81ff087e145415f8f9c9a472c7c6d28adc9a332dbca7b8af69a1b0cdc58c4cff8c1a40ea675c3370fda1fbc2b48f03288647dc5cb4c75910e1a7c43c4c71a19e44f2631c20104cd2fee07c8bb38c2251d2559c58125b9297e80f877e94630e1c02787590476359c933947d0e1e0d142358a3094b3004452c87790eee4cd403a88c494b300443cf87a1118a4cd43bf49ed80220c0498f877f0f3e23124f5d3772b212796413847127f9274e01b8039154d27165cb87b91b7d26be3ac8d029357330c009499d843e19eca3a85cb019e11448894993929a4e9c34f92e728ba255eb05852c929b4274656868107e22192499c91912d6373463184c292531d5452c8477186e497427886d1138a1752476c79d10c21c2c2988d2e915b1f9c21748a7914e222c44e83c50b460cbc6b6893318f624ac5d3893117ba037c1a688ed162a22b46d28d551c8123b644588ec923b180c72048ad974e04ac2d288ed1b4a3554421838f0e96041445648ed88c239bc32985b310c2207c6f948ad965a2cc42c0934e914f222c30c953f02560d341c78842913b21943408f2490ab42ec578444d91161e5c672867f0d0219ac4318eb705a22ee43e2877d0a1a006c00e844d1cc11fa66728eb70f2e218c1689228831324ec46a86e5031117665a692b3163915bea2e88750ac621da0a5c88b02950b4e38485d48407172c2e785332479052e1f6886505a6080c008867102950b4e1f688651c420d0400c8f2500e2) (ReplayFast.packedGroup 6 0x2edc34e86a10026180c85d88270bce1d2c12f8f331116210c14695028bcf180c2f3888f2405179e5db869d0d424d343b3814b0bce16442cc857d1af216762cc859d21764cf49f18e0926de3bb25dbc6030bce16442cc859d0b3642ec2be934d176e0e3c421888b1af23cdc2fa8085095615846034f37824644a40ea8e08976f4d3c9a686030b3a166c3ae8f3311162edc2fa8f3702453cce2f3859116922c4c7998b80a69f179c3018591107e2114822838ea69b180c9a68845071e164441f85e720894d363a5857d0bce164439e86d683db07b497ec1cb0a5940a632b8762979340a432c8bc911c53c3e2cc859d0b3642ec41382b524da1de486d80850a1a1f841848f0f0be935e65c08b4915ca37fca1c8a0b130635e458941ed8a5a06940f64bb78956154c049946e8bcf166c5db85e7110a180c00b869f26c64b5ca2e94dea2771b9489d5203907e480c421486b8d624bf22f3d3cb0bce221443b45e7a176209c2f386b3002621ac43a883f10863dc4146838e90d71acc435933da1763e2c86952458fb248963ed8012976f22143d7486da7da1b721fecc7b1235052e99e83fd0296222c206414b87fa2474226814b001a21f441c883710da4abc85d88290bde17cc1a2924487fb247439e879d089a17f42c88f6b105221f45db925901763d2c0a583fc976f1cf42389117018a489410581230efa1de40488bb6a67b1d5c48e4c3184c230c299dc34527ee46aa7d9c44d1f654cae19888f2a61b100c86e52ff96b2160459f4d9f95e2160457641d78bde17cc6cf81d7268e17426e8c823103e161c5968af115b237445ad52ef96ae161c5b152e7927a2fa448c8939136a1b941298d9d043e435c25b8c50a58f2c4c5b68b2715fa26c45ba52bb969a2c645828aef13622d3a959cb2f16022c5457589b116614a565a685d90b0e2d62937c0cd0085499e9948b16a0fb21d40ec88729cb32c7c58a8d6b162d2f9659383311625158e5f28b4886470e241b74189a5be24bc0c48e5885f30c1c17c88148337181c3a4849f20fa158c2f640bd86820fb473b83c1017a066c191524f910a1a7c43987290be906962968073034a4bba0fdc6ed12ee07ec3915249870e55f2921c7b7177148d6445879a9fc70f1444e479b97961e6c16f889c932721f448e86030eaa264a206c40d1fc5463e43e901a853f014c1c4823b265a0a7c16c918ea433180c86f518f8476463a908c4a5285147de00e934ca3c711bc3884db38eae36ca8d4c343068a010a1fad1a907e60fd46568e20a353220461c4e219d6e483a077c34501de0dca006ce210f3a4cc461c800d03560ff28cac79d26593d9e07780428f671ecc7744f478d463d1a4abd1a7274e180c34f80171ece33dc4ab51738716187484050ff8f123e7284ad0bb1a75137e3ab947d1e921c3c26f80529fc71e7461c8861035601dc16d944721193eae3a58e7e881b1e8c4308bf70a6210327a3c6a500251c5e38b95f304160d261a480429c23490c47949e78c1e309a4e2c9c5164e0cc437889e70f023f8c3d08b8107a6416c505892f11564f0a4f3ce11069a1c2c23c89e7170245cc33890951f56418a4f3c70d041e27145938f4715ca340432985cf01ee03b44f34f47964e0f4c386820f1c222bf441f89c507fe2ce4198835712622464766c88f25062dea708c9c5164e3844385870d08f211c41078239045e01dc02180f10b9e194c3428d011701384659386f10f023f8c3d08b8120b6282c49d892f17023d1c59383d306620d341ac8f6d019e13fc9a08ea2938b2c9c2c88c2b16ae27147a3822f15ca40743868b810f020f4c87f9194938b2c9c2c98331069a3b345c083d322e61e044e2870f041e38448cac851170127167f881810f2a2dec3c083d315fa164c615833115922a44529847716722e7c5058a0d14220c6450b892f13c222bc3fb87b71a1210bc5d4856b273e06d42028899138a2dd28b9c70b0e1a413c50c9169a45a15743bc4ecd8f3a4074385904f143248b42ae8ecc8ce70d345b686731e22164c615916922e63f8c5c05173869a3c442c98c2b13ca45a615a870b21b648b493649e587ba1e043ca8ff116f62e7c50888af17521004776819d1c1119ce1a68b6d1e8e2b9433992a710520d24021860f13c919ce413859118562d5c15a822f02224074386820d17021e0412483dd0ce62a9a788d2a710523eec1a484710085039e09c813b015a039a3fec4830e6a3e9ca538f108f8f1ffc3fe86e3039a1b623e2c7c50f8e004a65fd04f0e21106e41889f519d231ac06f8787197e321c8828823083532fe06f91b50df232fc1af8195234145863dc95a90fd9451637286e904b90ed63f183b515fa1504744431b92a6282c9848a9b06352ed60498bb4a24f181c85d85f088b3225c22c8898a2270d041e050dd866e45d47c24f579eae2dfa86dc7790aba1df279ec7d51e7942fe85f8341012a0acc1dd83091052434e2cd859921871de43bf85290a1942fe1a090c306da0dbc4a583bb0782074485f8012a1870d0486182b5219f42ec41450c387760f047e081d12252004c35887d9259220ec2fa85590efd42fe05e819b01fe05f42fe86a7269142ee2ce859b008541e66648cf922ad36661ee8d98a0ef03dc0d585cea067185c1c580f902a5279e2e5903308f23fc498689e6a0a31d8485f50459076287a816c1fb0dca))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x19440cf817900ee13ec0214349868e0d2226ec4dd0025138630090d089a7207c42785a70df50c8651e832088db509ca12434593f627cc1268be9174e34849b48d9d022e207c410956b1af63c6c465401f8c3a0d144458345003e3ccc270919f1a5616721a2c46d1e66007c0828b5d16862de432b858109c22ccc5b7812b157a2a1452384d316a214b41a28821091e16044c689c121561782296c01f1686138459984d316a23ccc5b7848f16f604145ae8b790cae160455e8a85148e394c5b3875715ee13644428b0d07ba405c070852d1272270457b8b6f04a648cc70187248a5b0f742c08c6b19d225dc76882751a121bb48ec44d396f6138426c88850d3e005c2f792c119350d1663580070b61007e00f8b5d00222dea00fc61708da2dec00f80a3871a304a00fcb7b0146138479987670e062214051847108f2188c30b84e1003e4d04661922d2a5a3d1c00981e90a59007e30b88430c46028c270828f028e07ac2e780770b2e007c15590db245a3d72147c6dd0dc61a8c2bd40a38c2e028c5bc8c7901462de41a2861709c23ccc269893919d20a3a269d4af16f621f47bc962a851f028c5bc828f161a0d1457b832f0c2e182c7a585d1019e0d641ad84d3041e087c5908b671ef232b441c87128c17185c0518b7929ce0a3c58688b1065e165400f80cb0baa033c07b8359078a4e12065c5950d063af43d28f5d0556436c28640a389c20d147998b6f11620a3c58686171666182c06580cf042a17442ea8b510b2a194c247801f07ba29fc502892b10ae028c7034a7f96de2bdc1298c1b174e1c94a578d432465032e1478b0d0c2e032c2ea86531d39032e065828f161a0d1457b8f3316de094c270832f0c2e2dec421813f07ba0d64498892b17d22e9c919840110ea1edc392848528d232845a8460b9e66138430b876708db032c41f4345871a185c0658842851f185c27080f902520d1414785d1104e16545c2801e851f1384094834501f20e2c30b846d104e0d0c93b8c69008614c4147922106e90a3e11b828f17f201da236c0f90716185c8a59183170a08dc021844708da41dc03b43458c2e006400d83450b2e22c4ae29277047614c45c4412981f20e2c30b805517f2383481981c91bf6182c0948a7f068a11e48c18f7d06e1182e2c8860b1be937ee819838b0c2e38340e488b1281a04a255fd0a9157e48e43bb4c9f865e1b946fd4a7b84a6435a270d3991f56187c7998b6f15ee2dec0088b5d218e10048698b670dca29ec3298657168622142708f21161a2d441ee85871e1d29ee57b8f3316de434c5b38fab218e1024205840116f600445ae8c9f04a6384c586838b068229ec5a1915b1f6e0f14b14836ca2b72af45428a0b1386026467d854b24c5434e5bd861f21a513d627a91f8a18f3eac5bd8af71e662dbc129861f218e2c341ee9233127233a4703821f16ce434e3aa90dea18f13645bd4a7b8c3e0e2c1a0902f230603e42709269285e29ea5d6c6310c5a061421a8bac993f3ccc5bd861f09b2437c3aa8c9e9f572de47998fab1116211c5bd918f0b46327a7d5c88b0c3e34aa7a4cd1107de2ef475e88609e6f18747a44f33aa822dea787c32f043e234c8ad4ea187ba0cbc7144e1387ba0cbc709460b8716182c93b86d31c1938ce0ec8a9e9727185c5c9419b833633ca644d0c7173d30ce1a1933a970b0e245c24bb5894a1cba531c1a705b60dac1fb49578826004a2f5d3992ca914d6445894c86530c14135428d856a209c106870521b5005e146860b0652005cb1f919f019722145bd401781961c54146860b0b22005c22685ea802f032c194828d0c16166c00b8b7b0d3e22144ab8c12802f1c54146860b1912223c3a7801715fa1c5400b8b130a6a1f143ff81e9186514d638a859b0a6a12ac99e8a15823e1a842fa45358afa1c5400b90bb0d3a2ed429a8f27256514d638a80170b2216642cd8a150bea12ac2a980950ac21b8436c81eb0d0e01d429a9562942b094c0838aa725ce2db200bc59b1d7e1a7c00b84ab1327004c08f85f486530a3430583291326222c8cf4993865216443f180cb0e2a0a3430585eb9116167641f840d0ecd0ca606587e3051a182c2c8859b21760ca42f588430b3a1a7c4abc8730d3e4b2433b852d028617d22cec7150b3a2c4a2f5c8851626221485d859b0b220a3430583290e2a16763f190bb15fa2e04aad8637056a2db44f28f0f21b61a842ce4329a33e17ac4428b13048f2e0459c8baf06522db2065c28d01963eac1c68c1316e9032e50a844d048e2dec1238afd0196091e445891d089a255c4c987668197091c48e85991116032c39e8b7481970c641978b6d043e032c9d585a31ed9032e1e283c710ca2c9c0658eb6848f222c48e844d2176209c5858ae70e7a255c18c82470b46227457f83c52362298c4a982a1127608341249226942b0a343058a15161638cc7998b12942b0a3450a8af51e6e2bf250ac28d142a434c2c885990b363a8479b8b4916c62e0432b83dd0c6e35bc5b68a0b0e7a302c49794769d4316442cc8b4116e651245ba87630d3e22147504a15911e38cc50a8b74a1a72dbc5bd8f379c66182c799d0df0d3e2214609924f19ee050c2964bb7976a434a31bcba107ba4a1450545eb8eae5072123c2472c6618da2f3cb5d15be2c347e18b20851b2edc2f586a1051a247429b8f32851b) (ReplayFast.packedGroup 6 0x48643018a1f21f5080e2cf803d0eae00cc3d08ff10cfa183c27185cf0406437c0d38ee1023916869a58a0a8b3f00f43ab85970b2a010c117870f0b76437c01e87570b2e1654021822f0e1e16ec01986f1162613ee339811c87ff1d5c74983fe89bb007c56f44d7819e3a0201ec79d019a00f401987a11fe21e543c084d1103a3db45898b8113ca30ac27144d196f6135c5c084d11625135e5c08a9114a62b245ba8b1316c62bf42b18b490cae0cbc74e840b142e102496e80d90f723f62268cb6315fa40a45a443fd8b5e0ff413b44239422033c457909103cf077421741a59ae62cb20b4c1691c11066632985d482df24842ef8d7302222b4a01ec0331fe21e7c3ca8885007a290433e860f186e0e3c0f5828e807b08242658885019a3fc43cf87950ade00f40f5861d203601540d2828f0d3e3d1c352887103520c043bf814f19b6143201ec03304124b7c2658885019a3fc40c0879f0f3a1e543c092070c06137436181e710e61f6c20a4033819a1e847f8879f0f3a1e543c081990066209c1968341068622140b784d909961da402884e305ee135c0f384150fb627b443986890d861b2c01e842309a1138e33e8f3a89af22142b7818105ee137486f87550af6069434484d689bf0fe45a844d7807a135c211c4231415137617b88850ade18642bd84d7141628344c1893b131e27845128d23295e52248628efd091e35cc2f086891e16070443987b723bd135e74d84d10d12352c36f44d19d3600f442791d1024e2b4457484e91631108e49d898f144a35cc69143f996aa2d3c8018b1880670664104803285a708d4b108f27291a09aa104c8850996104c20889aa806706647f8879f0f2a00cc3aa87052afe20f441c94d5051e068c0d0837280670fe41698209033220a4b0880cd0f423fc43cf879d0f2a1e04442921921be15bc307857b23ee4a04265933508461dfc32981270fb621c418f81e70065132e442887710ea13263ed8f46884720a42be93351d361dfc3db84c909962c7c5748b1908462c52265c3cd10ae282c49d8da5144913265688adf27aa2b321fcc1990c32437a169c199110a2102158cbe11c46010a104c4d9033306641a096110f3e58540289269019a1e847f8879d0f02076c84a82091dba0ac420093b519960acc91e816900262f34384870505a63fb218fc6db10761b7a169c6190ae213c2158cb8116ea2d245b18afd15ca2d5c08882530cae387c1c1420981f619f430782d31799076e1a082b5046a3bb4a468fc083331e743ca915e82df0e2411d8f3709bd05767668ae4824f51245a041259b72137207ec16f0085033600880cd164e1e043ce801102023d5c5c040f18a7a1c92074d2f71e5900563ce801102021e0407480fd0a121dcc3b780f1002a09943988b810e0a08345bf94411e5903c607e876f0a1203c4074801d02021e848e680111fe21e7c3ce879503ce1a6c0ae8599271a08040928c0b0e1e1cbc26484cb0db5049639f857b03b503f6074879d0f2a004408087a1239a03347f882a701fa04943bf901f024e1a5c32681990e72154c0edc8910dbd049e00e938c824b03a43ea9185002903f61588d4681e303a43d091cd1fe2164c7f080f1063e134400a40f18f4247342c98fe101d200740ae87730ede005413280f10b9617e49c640f181fa1c24104820c81d31e848e680cd1fe203a42c990b91fc20494021816f01e2193c8f990c902ba03f46b241258b26142c23889ea81d304043d091cd019a03a4021859f1b86142c94886890d2a193c7a087d702b2049452d80fd0e65049606680110f3a1e542428b7f0f0220b47a68c972a862d1a074c7a1239a16847f8816f0c960404008879d0f022dfc00886950d1205bc41789f5194a2e0442883c5188a07ac07441018f4247340668ff10f3a040400c801b0b4205bc3258fe11e761a5434d81050e7a38e46b28829234e02fc36483f9035904063d091cd0202010c2cf8dc30a164a4479d81050e7a19d46a34101819a00447f8879f024e04041a1823524ca0e2c20b8125020a03ec9de4125846a0d0c414873d1cde39d42c984e3292a049426e81e703b5049e3d091cd019a3fc43cf923d02d64ef4082873d041220a432384d70faa4ec424141018f4247347f881010b261664082873d09c61934284876f095a39447d281270c32080400a870f03ce3012271c69b0d2e190426bc2cd09a33e2c6a341018f4247347f8864f0c963f840ae876f0d2a004c0938105238a04049de4127803a09944c34101819a0044080860f278e04764e28b12819b033426887f8819b047434484fb1fe205c400887a10d2a473434d869700260acc26b86410a161dbc1a487171d32515c1e28cf116fe2c4c5ab85a70086033408381271b96138c5a445a7a3da522a271c61121c5135e26b94970c9d135e70493e3180d13467f881710f42164c9bb864f0a16067e1a48828823b3fc40b8819f1c123b840d5864d0a121dbc008879d0f2a1e8494b811d0f3e22440d183c50802323427d878129921b742bd84d109ae138c4f4872f0e1e18841078f2d161e14b61978c88833f3fc40b88c8d06921e845ef819f0086495c0d485a1147113ee7f881710f421e7c934852d1dc21dcc27d8651191a168402144fb9fe205c43cf92691dc20d04af98f2b09f6004a296d6012b6d13ee1a094a11051067e5ef94a10a12)) (q (ReplayFast.packedGroup 6 0x8848a0400798d6001c74045ab903e208c2d548ff9e8e21da393d21916321134592801116363a348d6860f0c3a2c5458b8ad10e4e58947bb8ae909d22c7a393caff25be1c9a472c90f04b9116681086fd0df6086422c48b18c2221c62e7927d01d9154e2bd85530d3a2e32436c87d10e920f60798828903b565ca6d4773804a2eb23b4c1171fad1c5e1988ff48e27018c821459d889a16722c4c58914451c1606e8bc88003000480846f3904255aa0b7c5d702dd1b2e37291608d470044815468f8dca26fa0e9c01103a519060798f3a89c703cc27143218fa60c822cbc0111459125e2cd84968197165c06546358b3639820bac67b02e90ee633d83b88c431f4c3bb45978de60232081c0111f2d03ce2ca8102808703cc021417382e6010a076c0ed008503ae075804282f305e402140bf817e010a062c0c50085030606080428207165c02140c7818e010a055c0ab0085006e00d810282fb006c0be417f803605fa00cc01902f9182e57a8add16624a0c5b7406780ce3eda2cfcff121b5144e2fa85f30d661ac499e44678ace09560ee86da80d327b443d403f8f3a080c5be8b730b3e00fc32080cd16c22d1c2c087950bae2de45628a8d0f0220b44fd89e100d2195430581230b723a243fb87ed166e114457d83110f6e2e043dc875901521a7c233851304aa06bc45289ad0d25095612a933d13da17ba289c5710936139a233c82d0b0219542dc851313ea257431640a988ce2e02034c79d0f2a2de41018b7d16e600fc5a3882d13f627842cf86410f022e0405487ef00d21004233c69f1de901a63ce879516f22dcc4fd89e10f021fbc3dc87bb13fe22bc4f98ba71fe22b145468a4f030210b4213806916220f6453b8d8880d30f143db859f0f3a3fc40668b61007e2d1c2c08b7308ce34ec85d8f2705a608d4924806888cf18845b940a98f3a2df45c080a90f3a20b44f98ba7019a2d842c0869f1dea100423384850e3a17d4083838288cf1e7477a84010c4227cc5d389fb17d227d471782490e3225dc1978b111a7603beb1090ba81531e743ca8b79158a2a345278ff103021bc43c08b7d019a2d8418b88bf08ce2adc41689fb13c21fb42b3806512fa25d45c089ff115e27f467089f512ba31ac2c080a90d1206f42b6868f01de07ac36d86530b7218d431940ef8d121e743ca8b7906322bec18b831101dd02a63ce879516f22b145468a4f1fe20604378878116fa03345b08317117e119c41689fb13c21fb42b3806512fa25d45c089ff115e27f467085810ada1a7c347887b08021a8c32986db03ba07ac0548ae28d4720b44fa895d0b0216e4316863588a613da233c82d13f627843f6896113ea25742c085691e1614ec29e88bb0dda1bac31a8467113602bc64346418f3a2e04300879d0f2a2de45be8b47105a27ec4f080cd16c22b145468a4f1fe206043c08b3702461a3c34f86408d1f1edc3ed87d90fda1fbc0098569035e2ada320c79d16fa03345b0879516f22cdc091882d13fe22bc4fe8ce113f627842c08ac5151a293c7f881810f0221ec200860515c619048a987ef0ad20c5c55b81e1015310a43478b1101be02a4a9b468f949e2b1444c89f3174e27ec4f08a8d0f020d3467583e68c831e745718795080227fc4578b790d1e0784216842906321902347c79d0f2a2de43dc87bb15c610044ff88af13f624645628a8d149e3fc40c08b97156e22642138ccd250619060348afa8247160432a845d0b7101a61e289f3174e1e743d0879f0c422f8c208806902463e040218349045e3b8415a923d1d3e0dcc588462193e62e9c4fd8be9164a490494e871d0e3257da077c79d15c621ec20085d7158a2a345278ff103021e7c34781b7038210a409a83c5019e037c588823b179a0dcc0778621246d00fe2cf85f90b3e164410180cd1fe21e7c3ce87951e9611dc23886a3254a00fc0cf84ab0cee1902351c8910cfa43240d0886c8c834f2c310c0cd0f3e231452c820b0efd182e2c086550a2e16e22cfc79d16aa080c5be859f15c603345b085870f2a2de45b98ff10f0242dc4fa89fb13e631ac4f08ba71a4230b46e7811109d61a342f08b37090a2b8c0888ac5151a293c0c0860b12e62d1c38e91de8c1719f467f84771d26183457d80511dce3a222cfc79d019a2d841018b7d0f2a167c7f845db81ee19f469a459f83d62d542c38b7303021e042cf80f70cfa18442ea8477166e123c2ed810709d5176e07b86110cfa17542289479008a30fa2cfcb7916aa2dcc41689f31a4230b45d389fb17d227844fa8c6b168e161c5628a8d149e14b48ef87bb119622dc2cf85db24fe1c744b945db9a4230b42c385db1fae1bacafb459f96e620b44f98d21174e27ec48c8b4702562d545628a4f1ff2156ca7d85dd020e012c30d84852032373457d804f223a053c22895728a5b1a3408b8ff8840703343ce8781006600f4101859f0b762e043ab8b130a5a083c387845116c62d2432b8d49173d179e5b18b490cae3a822ddc7810f2a1e747f88181019a00cc01e82030b3e3b743ab879f21be221426582090c321874200945d25be15ec2dd92f710a2282c5028a1113062394497893b11aa250c45784bf24ce519c1cf839d2b5610a421385e703fe06c418883170546249c47f88c303ca09d46b68b008b772c445a38b551afa2b8a2d3c20f1c51167e01e87570406) (ReplayFast.packedGroup 6 0x183c30c861d110a00442dd802d263e2b4c6d28f4712762ff44a98b33081a36cc4cc8d4b166d10365759167166e0036006840c805b123c10480a3066e31ac1c286030996100430782f70c32187400885bb263e00b47a38cc517fa137431e90c50bc2363c9d08a951da230b43b489c71282515226ec4cb070a16ec98f8f4717fa31ac301860f091e0bdc104861d005a3314051833719d2100430c8885002226444ca896b17d225046d28a9514ba2b6426e8ed1299a39140fd8acd1b6626649928acf1f9e1c5a1c2c6030412028c30782f70c3218741c28b2f16ca2b6c2478dd91b1d0e1630182090c1e186430e888500220e145988b4115ba118451789391a4528be5a08c6b286632e4329812726622c2a1c2c6030c1e0bdc10480a30dca0cdc4bb82090146004444286030c1e187430c82f71ada0cdc0b786890dca132c200893912ce2704af08c351b6a28bc5948b2d15a61a34088899711e638441c28b0118f6124c7c18b9b01a64e3a6dacdb51c6935b63728d6c9afb11842478e35097a1f9437d4d6d931a082405186030c1e0bdcaff4d6596de18f43728337245518f631e8b509a972cb45808b291f862b4a6a4c6571dc5350e94591f72355090e442824311fd34d66ed8b0c9a2318643b090de92af255c43b4ceb8b0e1a3408785de800f195c0034cc38d3a4c4265ac72305e61c7a650d28d10a532368f88278948b31942d783390676261444a896b148931e63588f64988b4d049264c378cba3c72615c5871721309e1978cb51b59304e4438ead1e8e21ca52ac58108c229522afc55f0ab21922602c6791d452fe65c585f297c32e2c2f985ef023e14da5c5cb8b217505f60be81cf003105f606181cf02f92f7e2fc84a70bdd2f566bf808704421c025e7c0630a42146422c8ec72b912f26230881f18b635dc10f822104323f344598d7f0a42146c2db84c701be01225d6c82d194e295a5c4c32f07ca3c5c654434f8dca26d4652897719920d3c4284b8587ba3eda555c60f185129fe749932e94ef09246244a5b8cf6545a520d3410ba928f63868811047a08d42714a39881607842164a139ea6010a4cec0730a5644f2499c60f0b2249643d3913d0e4f14ac2a9423f840208fa359d1a91051185e023891912663ec494145fd8b664ad409b40a3814655045934421911623b2051c5fd01461d548be414b911e46b2051c14b0842052c051861d0bfa185c590874f111e1c9c593461795fe2ba458f82530c2e0c645938885099616742008b2525ee284a210c4d9164d052e58f8b150c2e2c5c0828b1b0b0217f45158aa114d22b4402984210c06211c59086b32c6e2ba402382531b9a24546358ca502962c9432b8fb707be3b8c376833912ed1ace2fe86b3240d10865688b150c2e2c5c0298b1f020a2c6c2c085fd1632534c24784e90bc22ba44c689952c6e33a4474894115fe4ca44cb80df084246ba441c7551a05211e3a78c268c2f211c5748617163e17f43078929162a04a456884e91632218e2c887a727ad185e5938885108e2ba458f861704a617f4590831915fe3dac59292f710fa284a30bc84715d217f458f874f164e220c9d28e8d1f8a218c58a861716322bfc5ea8ad090c717f43a78b1f108e2ba47e28c3716322c5409484e915a1211e2fe87570c1e2f3a359c885164d17f64318b270bfa220c3ae87268bfb2c9c44288630d662c744ce91650bfa211c421838915fd26763598b2710c6383c58a80a315a22c7c0088b1b1632534c2c3848f0bc226444ca8be912822aac3db887508022f6c520838925bd218e4318ad1164e2ba43598b1f145a2c644ce93a509d22c52516c8850d3e327496093a8933b2c7c5748253163a1acc59388631f662c9430790df110a28ac590876725aa12cc9b2868f09961ee420093a3127224f465289e1261d218e3598b270c1e2c7c58e8ae90dca136457f92df25b228e4592844d133a28b42be886294734bdc7098f0f18ce194c2be9114931334447b4933090fb100426546b3964e041458d8b1710fa2c9432b86b3163e2c743728aa114d21864442883f235a1d8459092d52c32211c57492890632282c5088aff08c6116c26589b7127622bc26c8401182a4d940c6922f067647c243ecb17020a2c6c58f8b1d0b021acc431c87d0dca186441f889d0ec20f145748f0f1fce2bfa359c10516362c5c58e8b1f162a1acc51e8b2510fa28e456888630ca6218492888a715fd218e43e8b1708c216046b585af0f0226244318935078a2f2c9334a3d962e160458e92d50cae396251cc6b3145b2214b2a46b3963a041458d8b17089a2c9432b8883162a11842c08b1f1ad616bc3c0897f1a4225645fe87c30d1221d431695ed09e6521435940a381462c9a38dc8210e360e022aac57b012615549904847869a2c845928b2707ba2e8431b8a0b15d224bc5168885108e383c9334a2d963e1bc459292d516422e8450589b725961144593834d14562a8458a8e71162e2214307965515a202ec9a58b188b5708642d5913294471d7c75549ed913a38844f5c2d10ef127a6865889d10c2069c5d249c58d3e17ba0c3c51d030d181e8d4837289db181c6688051200a37bc3a4849f09da4b1436293a8937f1604318862d27e6059404084f68d671ac43599338935b08e475b49aba4e208d407949878d42047c66c492181ba371a487c78707b2))) (q (q (ReplayFast.packedGroup 6 0x36c01688850d3e210c15f8385012615c42708c2f028651ba1c2c2bf0d3e48644428385224e21dca409364870b036c187d22503aa132a15fc885005a036c90c82bf0d3e0c3c3ef87dd249e0eb4009430f910a00b406d9219057e210c34f87670712005c3b242bf8d3e1f443e787ff00261b840e58f2081b7221475282bf01b6221401688430712437c26c8243001e00441879541014600443b38b5b169e2b742c3873722a90c3e05183370e2a1b943b3844d08063b1418783cd08061b9438a833704a648bc7c88939127a37444da894512322d2c5958aad14ea2b5c6d4839f0b1a163c023815f19190afe2658885048600b406d90df10860e248d6874909b20afc0078189070a1e6c5b943858dca221412180a3066e00b486f8843071246b43a484d9057e062443984010d1200441c2922f127e23d43cd8b5515c638b45b04385910a00b4421838909b20044187caf1159a2bbc2c3885a857f2214121936483130044051887d1096137c0c4961b16ba2bdc5b785870dca3e420c4c3cd1416284449d88af295e109c18c83851599036eaa0888501b606247528b4e8313550406d83ab00222d6c01690df110a090c051858703121d742f5854715ba1a248aa41898022550406d8b5b0b0e221412180a316160f1c201800f1572290c54083ab005a210c86f830f0ece0e3c57a8189089a3c3c4a38b732ae22ff415086890ef20afc4028e970ca645ba06dc00f0dca0eac442802d21be090c05180db160212343ae8ae72c1e3e44242848f0afa2714582448d875600445839541110a090c051802d2caa2b3c2a386890d3e2c142c3915481b7003c37283ab110a00b486f830f2a82090c051801109ba1d742f585470d121a7c2468edd1f6618e45a58b5115ae2cac5568a7516aa16341e387831742282c7a28c89136e036c10c8da9131518e62c38b61156228ec5ae8b2d15b216845d0448d814635943728403091a2cac42d8ad2891b1b9431c848d091e12245568a3711aa25dc986894712724c8a31cc403078e1b945e98ad7155a28dc4bb8c270c7a24e4a338fb316a9151e43c945d03d9137600783ab110a00b442190df061e550412180110ece0e3c2a38ea709b9151e00888850486028c31c802d108615f42c085870a8e1a7c63a8c9b0bde574c200813f1a2a1744b048d9f25ce2ca231ccb2d15e24b9ca664547965628949738aee89bb1b943b3844d1d8a028c95d88d5119e25dc46992b3128e2f7448c8be9127224ac24792bf1a3a36a426d959710aa308c65a82190442100c367905d02be3e7444c84550a8e11021d5c885005a210c68883ab10da41f49fc8013071e21cc34f830121be004444e89ed174a495c0f581a70dc613940a78cdb1ab61dfa1d5cd11005a437c3ad888510860c3caa082430146003c00888730d3e0e3c00f84dd0c722bd45788aef1e1a1b942c383aa8c73221412180a30c7218dc5ec8b728c73132c44288731e8e0c0476544dd96222b9c3c18d348757234c4d98a050dfa2e848e3430f910a4b7c121c87510e610447a3400f801e0c3c1218c130f9e53b2187cdf901461374007844d16d6519458489a300222d6451f8a7d005a221486f920318521d740958b6515e658ec49c893b19d225147688953255a3424ab8905d03e6057c0b08163112e226c47c892303ca0a8c1878424801f0824051801116b2238c4a384dd161237e482e816302c2057c1e38953110a00b44218b67147e29f4aa08b6507561bac376889711f218e4a9c838f001e109231cd541099622142b7802d002217ac68881ed0d121a7c94a43ab96ca137458483c70e2e2dac31c89a3110a234c7c8892b15e617ac1d548e3841224ec497871716d61374584802d110a028c1e383ab233e58ecaa08b64875713747d983aa8e2f1374a3282091bf255045b38209014613745848fcf00222d644d18a3f14fa2ad45b28f990c7218f437586ed0e2e24bc49d835906ae546c05688928e2f251c505905d21fe2e7a31ecfcf21ba25dc46a88d304b609644a88947141624ac6c3839d173e0d640c582a30f124c0231cc01116b24bfc2c38a2d16991376104840d16d600b426e8b6709962214421838915e6136456d80a328ba0f348b38f9912a62d9449d91a71b4a07b434f8b4c89bb2214016884307122bcc26c8adb185246b45b28b2f09d23a9c5a6440d910a1e6a016d54100590e1619b8bda82df35842bd402d8412028c301860f05ee186430e8011005a2cac5a58b3b15ae2d3c0b78b051f86037c5aa8279081a355a13cc6e508c231f4995416f8c0600b41048d0d169e187456b860f167600445a586191656132c20082f7110a05bc5aa83f51796355c3c0913a82df34340518b4f14ea28dc55686571ca6355c6d98aef008e094c51090dd127224f43768c6b1232352413c82c104f500b610480a309961004301860f05ee186430e888500220e1401688e3127226340b7840d066e13746d993251a46519c6d284bf1a962a5456c868b0cae5154375845318c9137617b84dd15d62b3462f8af489bb028c19b922e881b18643078885133200321aec657196d00b630786030412028c19b82f7005a0e1426586190c3a22142dd931f1a463d1c49d8bfd12a62dbc1ae8af5001a459c74d435d8b76187456e860f168233a463582090c3222146d98757133218e41ae8b0a805b0e1410480a30996) (ReplayFast.packedGroup 6 0x2c2c567882f057e27cc6908ba7161e094c54e8a2705222c14088858723ea33ac4b9429185221a7c589429193f62fa44f98ba7061e0434084810713fe22bc4fa8c6b04a62a745138a65052224b41be882106721c8c6f584850a960cac58185910bed0cae18986571d02408c096925285232a745138a6508022c4c204887b0f6e1c94778848522720a442fa430f84a60e0c1c084011626208434f8ef51bd50b4e5898acf01762c3c15f82d3061e2c44418832b160a27d4652838515fe4bdc94e8fb7020e32745814385959e02ec58782bf061e2c44169883106562c1434f89ff115e27d463583ad020e0e121d6cbab159e2b9c54e8a2714ca1f4c77b8be30802004c4fc83131e7a129c1a482670a264a940f7860116063524580438597561f4c77b8be30802004c1c182491e790cae4f98d210222161c8fa8e2d090a1a24589832b08023bda195c11118310c3e1698acf061e2c146d28aff1626220412187dd0fbe0c7e7a38956861f2c4c44087ae85a702ec6498b0e857f2c1c0088b128523180458041ed8cae3a0a05dc1ed1625007e2c880170c06007c05d82910d7619e433e8c0f2752443487285d08523007c2c8801724b24324148844308fa01cc92d9531222e4dcc9e98e49003e02ec445800f052b09b45894291802e43242c8860325d217cc350934684db2e045b680b7816e2dea05dc591002e180c05d92e90be61a840499347180902ee7e280bb0467164430190e88177180c7e28017017641a44ce90e68177180c4218fc5003e005c05d874b071d007e2c880170c06007c7e2884312660e2433c87672422024e2c8860325d217cc35093471fee11f42e8401f8c06164400b801f25d217cc35086bb268e432200fc88b0c06005c007801f18d2024c11986792ab649a485f4233a4b24db486440938c06007c31a91a92549007e3018591002e007c9fd85d10b9657ec33c88c50c0616443d39341001e20e40299349012602441198767095608dc00e826d052a1f8419389f10ef508ce2c89210803f164400b800f21ce110c03a86790a564324021801f0d3a1a84255874b065634ec20b830a803f180c2c887a7181e0a448df40178c06005c695838b1a4e007c2c89277281a03e436986bb0cf2424487393a8803f005c3018d2b1116003c00f964d22e65544aad91730c0659340078143868220a485d8235056a0b4c7b8859f0fc1007e00b8143003e349c301800f042a1f5c3ea8729142a004a10acd3b21760ad45db8f26803f050c3fc80170c0634ac445801f001e2d24104cb8116da2dd40648b630dca195c9444143802e180c695888b003e003c0518143020a2d2419b8b8116da2ce45ba8b630f0644ea0a1c0a30c06005c695888b1a4e007c007874b01b72e045b6801baaa62bf200bc01f0c06006c00b888b1086036c0a1416f9116168a0a1c603111646940078b6d16722c4c57e821f16922ebc4a38143200e26f449a8fe32599050e007832f1592294c548888b0f021e1c3c290a101463db41e388611bca19ac37486e7281e2d8a06dc88b0c06432c33d81470dc61c9c92c4017802e006c00f800f01b61d2c589832f17022db459c8b7507ba1e0c5cf86e514163d144db8baf019e1bec228821481b7003c00d8b81003e2db458980b78c6e2bf200bc00f123a2e040078603002e006c48e801f1cfe02dca35863527cd02de00f80a31eda2e0497b80b72c92474205bca11115e2ea200dc017003e180c007964d0036247441f80db19aa18d4253816f0412050c32986bb268217c408f8eeb00263a1411982650f02518472880a30f6e02dc57e8f6d0ec62e0205bcae7016e2c420a1c91d001e180c4228635002e33542538ea30286033c07b80ed0d422aec0098e8504661e04737832d16263b545c042098036180cb2680db0c6a005c6ae904b1815050e30185f102860c7a06dc603123a005c007955b01b61a54b1886670209036e78884d10f0241d200dc6032c9a015400b873d0036222c41c80db020e00f400b8209001e1cf458986031702556c1ee819f10521dd4238832d0ca6169c3884209801e1cf45c08b13001e041457e8b6316920f7432b8853211e4bca06dcd390be1006e39e86032c9a015400b800f1086036c67385f10be61a740428d1509560074104801b03d6051c35e8215057e1c445e182db10d252dcaad42bf8f0232b4268401b8e7a003c0a786e30352006c33d93412ab600f4a5b42098af614bc03a8bc281b7003c589800f003e180cb26873d020e210c09f80db0a6a04ac5c08b7515222b2459c8afd25e60f744018319127224f449d840b081233a45f4895326a24d5421788c703164a8a06dc00f0c06556c865859c805b197445f400f801e221401690df0eaa31044238209099616ec2b7931f01b507b6007802d21be1d544428c41108e082426585bb28ba4c7c7a381ec83131eeca5640db9e8e0624009400f81b6132400780db005a221443b830917fa3d440c4c09325f9003e06d84c901b6132c184830f005a221486f88431a22003c2068209082a0e3c0e590350dc21a0433d84e5029e006c56380bf018220a2007c209110a00b46888f9b235a036c2658309057e1edc00780a3082a072c3708567070a0624608801f25ee12ba1c2cb7315f61b94a9a430f81b60e1418743ab86123a2a1c2c0db005a22140498571185e51bc0a18842857f)) (q (ReplayFast.packedGroup 6 0x2f0c3888b7505b60b3c107848f2ab62dd45898b8115fa294c54881d30ef22d8c3db880317da094c20581df0e49047600d8b6d001a2e040a18b1307ba2bf418c80c716722b9408e8bc30e220b6c167820f1d9a245448c8ce9275e25541ab80a3084e0cb46ba411d95ca006c5b6800d17022c4c1ee811d00ce03cc238819e80cf2d243fc80df00ce2d8a08ec45100362db40068b8116260f7406380a317ca04745a494b101be45ac895920516ae2d8c32982a6823b1f8c00d8b6d001a047439e955a8287031c59c801b16da056c3078c4116ea050c5ab848f0fc600f40068b8115fa2b245298a9104a6060c5728129162620fc19793c716c64bbc2b286eb0dda556c18c88030802102c20481df26aa1c945cb87b7112e1ddc3bc8f2701560ab42228bc283bf0f744e089c7194a25044578d6f0de610bc32e81db91f607920c1cb5717ea060a0a1c01b16da056c30787e3001a031c00b814282b7006c5b681df0c06056c006814398821f8c903955b212a050c1f581da83bf031c59c815b15ca006c5b68afd16ae0bdc7f681110e7a375430b838f132236446a1418396ae044424782531b1e45fc4ca8821128214d20adc7e300362db400680c70c3a005c62080b796922e040828b630cae2ce45ab8b75091e0bdc57e87e31592294c548955b016e0d041c5815b030624e46358ca528da27dc42941839042094c3798bd70816102446584d90f7229420adcd9d17ce270205bcafd0fc62d245c0810516c6195c5ba82f716ae2b245298a911626134474e8d6f0f121e2c0708a0b117e24ec3799578801b222c7b5800c80371f8c0638b3915fa01545298a9100362e04445816f113a402405183c516260c6410f8a6b126224ac6748bdd12322e9c4a1895114924a0c13b8ae50c3a005c7b68b572a36092c1278425020e04540ee814f112a22840d388f7124e0fdcae682b903060a8c1cd401b816e006c05140b7818e1f8c59c815b03be2d5c0f680b710961bc4afd826d0682133c1588e2300e601c415a87b50b4509b642586f1052902de0638b3903be2d5c05b81ed96921fe46ff92f0816f1edc3f18afd016e2c4c1a082b1056a0c644ed83c5276d077e37887e31672007c5a487f90ac607b45b1415b818e2ce442586f12152056c5a487f90ac60824b16847f16c6544c3bb84470cae1f5469d92f100261b5c5ab811f26e5056e3f1884b0de2077c15a80f302b5077e06386f121521df491c859502b734ec14a414b88a21bc459c82b31e7e1edc3eb92e316e9031e0a5888f16f60ff45b6888b17021e0c57e84b314a6031c5ee89b5141a27741da930e818f031c5ba83fd0296223c445826d16262a445298ac915fa12cc5b68b8116f6056c1a087830dca186466490570df6083c22881df10a20f141b688390716497485f84b083bf2bf45bd831917021e0c5ba8ac914a62a445068a1113c222bc2b887f7076a1eec28b856d12f225ec463889903be0f84217415b86321e0c37280a3079a47449ea94ff1416283450287b9136e27844a18cc920ae1bec3fb82130a2e15b44bc897b123e231c44c82a3080e056c1d0414ba0a61d6c1fe814b16264024063828489db19e489e428597022bf45ba825316da2dec83c820f0f061a3c3db955b275a2b94276810516920c645c087830dca2b245488b630ac6195c142928925ba282c508846308b60cec4db88af229247ba276c34105620ad479383290419133e1a082b11e4e132c0e8801889970d0415882b517723b820a5d0530eb60ff40638619069a09b42bd816f0296167a1fec75520a61d540638b7515fa222c4478b8116f60c6401e870b11061c3422881051692083c5b185630cae094c1fe40dba80e2452063c0c701b6169c30c87491c8209b206dc5a716f62bf45b686190e9239045c08783162629bc2768ae501b60c6405183411a76132c26782b1056a16741e283eb2486276a267cb630afa2d5c0888b811692385432b91ab050a121487e8a0a818f2bf42d38b7b063218643a48e411702031c5898929099e1e043cf935d014649a41a081db0b3a1dc433a9200899f2d248178ae50e92323c3868451046a4644242849f16ae0bdc08885e1131a265463589410b5e369432b93b8818f18643a48e4117020f7457e85a716f60c64063832f01463db49ae8e272755031e2d386190e9239045c0834d04da1bc48408673071e2d243fc8b630bce195c1078e9d0e1a1c3c06789e51fe211ac8c881eb033e133c063814e8b4f186461445a38ef21df42ae850c8297052c0078b130b461d5423b803d0e15168e0078b6d16ea2bf4136888b0cf63d244f480a325de26c22cfc563258d16761dd93b71f820c14398457b9c9a04122b8cdbf16f5151e93d907e8a6b362c5ab451381be45e20e2d0bb0e5e1cc42539026821f043c0e245058f821de2272c3e3215a44fa270c8270b95137e246823d197617441b784dd88e246a2246c371091a0dd2002c0e5000a141226cc68b0d1a232a265c9a50ff112be1078c50895719d49768816891b50048d4440d9d7a0fcc3428ebd195a08f42068373235210562388710881b3af411e8685195a172438843ad97e20d7a1c2c7870df90cae34f9326861f01d43d892b6857f4054304811f0da217ba148c6891ded02ee589829116222b9c05d8b0f05a62c2c41989f3174e53346768afe85232b9c05d8b0f05a6) (ReplayFast.packedGroup 6 0x214c32988870b4a12ac34f85f9193a1b740e4813d219112ae65283d310a6416c2908295128a33a41988d83188641841648663117e161c53a842288ff1b945a644459512292c5cc4437a682426a211c6291f9607cca7e43a199d20f4c1988d832476151200bc00f002d0c2616493d90545005e00b83a1194a2db4006905b0f060c245bd4017802e32941e9800f16c60ff67db8b48876b1d741b3ca1f1091005e1d08ce9194a0f4c008800d07fa1d2c1b3859716920ed4624801704c202321dac3b516d9005e008800d1c921d2c00b87c11a8a157c6d6943d15ca41bc6fe861f0a1617a21b3c01719d20f4c198836687fb005c67483d3066204141b3c59306cd0ed65d08b7a853b0a7471943a199d23294b1c8757001e00321cdc07f02cd0d9e307903086131d744f34295852a0b3e56082af801e2b2214acce907a60cc44558ca506122ac4674805b00ae01ec03e805900f20abcb21829515520cc4611836712ee161c1678aac86cf1bd482d4309852a2aa465283d30b26214c32985cf23e6114441889fb12d6183488842cfa1e64322157c29515524ebc2288477105e27ec4b59110852b329414a8d6e85471bd488042958cae258a00ac4770c1a175432980150e2106660cc8d6e850b10dc80540cd8cba32a200bc66700220034082874b0b2e2d2400b8b7b019a2db4329866b0c32180c4ea8b80802f004400686530eba199c0828f770b2e18740088b13089a2e043fc8be516922b9406f8016819b00440668b7f0ca619ac1428b811c2e2c4a066c011001a473411c80cc850b473411e80cc84db46340094233a1d60dcc0678c850b6d086e4138d3f217508164168c570fed033606695f083bf1ba40e9c33d11a5066e3ce8c3911da3f4c43094470eb235620c1c8a3117e23c444d843523f1057600e85a282b70b6c0d3807682872b7c6d28b50823b40743ce8a190e1645a43be411ba03a1e74827870b245a11d423580952436168a063c7490b22066a05bc5c52351024e2558778807b16542e785cb01ee2e94667401b975e282a00bc0a307a64812006cafd018e2ce40068b7b111e005c555860f16ea006c0948ae503063f142c8884710861e9c5b686e5007a024c24282332c1e0d9c85f80a2807b15dc276401b818e2ce457e800d16f6005c5558b75089a2e0458989e70e9e2db410f801b16ae123c70c89c119d24ab200dcb13002e16440068b7b15562dd44f3874f16da1b9457e821f018e2ce4307844d17020f7464f8c67122a270453d84b71c31005e0068b7b111e005c677801b162604142b1800d16f62dd400b80c715fa211c5b680c9043e1b946f48c5080372d240068b7b089a2e040828b630cae158c5ba8017111e031c59c8afd1592294c548801b1bea211c5728b6d0192011c3728d6b0e0a29143c69082803700345bd888f169211345c0810516c6195c2b180c716722bf45ba8b570306123c5728d290e9e03246f88e18802f031c59c8afd0c061874572801703062dd200bcafd018e2ce430e8ae5008e180c17b8b57169200345bd87431eee2c4c15780df0ffa3ee422881110bf900563c08856801b031c59c8afd00362db40068b810286005c301860f0c3a20ec36086cd106e0bdc5a48ae51fda185c4c2803d002a4abc3858451296216bc32b8b63011a192201ecb5716261ff465c84511f71005e00d8b6d001a2e040638afd016e007408d8b13023a005c3c0803d0f3e1cf423d8fb9142e1edc7284017823a046c05b801d0fc6006c5b6800d018e005c3fc8347056a49b43bc85a3296215745ff939d1e021f8200bc11d00362db406380170e7a4ccc9ce401782362f943f1801b16da0034051811d16922e0458983dd15fa02dc0f780c71592294c5488b75020a2d8c2b186571f6e35e43b192051a02282c00b8405080e0364070821b1306263c5ab8c2d204504763f1801b16da003408d80b7029200f408e8a192ab6081493687790aba1f841848f0122c638220a4cb1316da1cf427d411d816e007400d8b6d2be21c4423c811d056a168a08ec01b16da1f8c386873d001a556a08dc0b7003a050c3f1801b16da00340638015046a0d0c38687110e7a20e49e0836d0236170c0cf955a82371c4400e908d296249b4a4840b78286006c5b6811d002a052405b87f92be2023408d86b2829303cc3098a3d157620e411e84df01b71c442388042816f2d8c3f1801b16da003408e8b81018e2d242b1865701b61cf405b8fed217634ecaad40b78fc6006c5b6800d018e005c05b40db969200540a187e300362db400680c716722bf4385870d08a2083c06d801722e602da06dc0db02b9005600d8b6d001a2e040638b3915fa1e0401e8ff1002a1cf48b9861316c62b945a486570c2e4a1a08ecafd0632006c5b6800d1702031c58983dd023a1e0401e8ff10f421cf42718d5d1f763b642218ef2823b050c57e831900362db40068b81023a056c0e9814903be2d8c3fc826d277905263f1801b16da00340a18afd06322c4c08e815b03a6031c00b8b8100aa05240678e9c84db1fe433383b101d905261ee83190ec635bc2008a11115e10bc0ee8157029e20e4a2581490e19074e5c08b1307ba2f940e9870d2be220e45b181df1ade108c90241df8ca6195c5a480f308e203b42e741d3841e3db49d5415b8fc6031c00d8b6d023a005c5ab812b001a2bf418c8b39273a)))) (q (q (q (ReplayFast.packedGroup 6 0x7c00690511702006c1ee8b49000a2d8c7db8a0b23323a1c572401f801a005c8288b8100360f741a6861904de294c548810116f60ffc1978b6d0f063a1c5728b9f1e8a282c06780d11276438c00f8b75018e2d5c27f81111a8210241c090211216451200fc01b001a005c8288b8102022dec1ff8b6d0f062e7c50589b7065e0f747a280cf0ec2186437292cb027a1144845401b801a005c30c8cd11625005e006801b0eae00b4447801716264b4c0199173053d005e00d802d002e00343ab9045003e2e040338ae50c3a001460e85e704063ef2033c02d0036007c5c083dd069a005c0068757208a43ec5ab8b4901be019c5938be51f86475c8b58b630f0211449ce8104805b006c0068ee5003600343ab933f15ca005c0a5860316ae044400f8b8116922ce41c48b13065e0f746ca401f801a1d5c210401b802e2d2400680c9003e1d2c00d8389071a287c5898ae50c060cbc5ab916b07ba0f1c5c0816f164d006e006801f0e96005c0648b49005a2e0400d8b7b111e0ebc757814915ca2c4c301832f23822d5a016c88b1081006e00d802d1625006e5c0801716da1e0c00d8053001a007c3f18e490e962ce492f8603279a2d5c12481ed09fa2c9a016c017048d006e006801f002e2ce430e925f1626006c5cf401f96da005c5ba81050dca158c0168b570c0605245bd801f1086005c5a48b39001a0e241c68b1315ca144c45387831701052e1b3800c8293003444783b4805b005c082856316c62db45ba86e5167203245a4800d091e00b4226888f075e1d747578b8115ca014c5898657029232e4639897f041e306c7ef829a805b2dd459c8017169204142b18b6316da2dec00f802d170205bc8049655164e2c4c57280df04f100b632b878325c1007e00b81051692222c104401782ce222c5c0810116f6183c006814b18d22c4c00b8ba109f62db200bc00d0c1e052c6348b1302ce222c5c08101005a282c49792ad041e1c340b3888b17020034307814b108a0e345728c6916260cbc505892f1e320f7488f92ad141a278449d89b7002e04045bd826f14a62a445648b6d003e1e0c110845916ae4bbc8ed890b022255e48a28aa68297059c4458b81002e04045bd800d0eae1d2c5b6801f16ea1b943c18b5702962c4c1428a0b037626dc6a08ae519920cb407c820f22610a160808b7b0f060034428961b078a2c9c9cd83411c46010c19141bb820200343ab801f16ae2ce45bd874b16ea294c56485a082cf005c080860f16720034421883f07121d5c3a58b1316da007c5ba86e516ae4bbc24781488203183c8ce800c805b040459c8017005a1bc400f8b5725de059c5898b75005a1b942478b7b0de21e04307800d14a62b240dd8337164e05bc77d8b811ac61ed429985cb0baa03cc07c939b15ca0f149a591bc8377234c86c88f31366114447a86fd1b1e083c57280f92296209c2e84167805a2dd4372848f0f02183c0a4884302971b944458b81173e282c1978d40829300341c6864315c904f69618b81173e379c5024101805a1bc400f8b570f02183c0068b930e96497c6dc92c315ca014c5898327170204441978b9f1912282c107893b25ea0a62016c60f16da3fc410186130291005e00b8b6d0202003433395f1045e08e43204017abf6164c333860f0de242a47f0951120de0a9c1668b5702961e0493686a2800b04143a585968003009c46189cb1afe08447e680d912ee000481b4003827a000c67483d306620d646928afd079e2a1c0138005052a329482d90f510a5000e137800319d232941e9906110a5000e19882951a4a009c65283d310a6416c290830912ee0b244618927128a33a41ac85a90cc6005c31480031341005e6928ca520b60b241e988530a42009c14a83a10059001667483d31d2a06ec4a28ca507a6005c09e90b110a6416c29082950cba009c461892705de058c31489071146237410781670b4a1e0c674833112ee0a8c5bf8a9116da40e41ac882f087a0a14067800513f600544b59071167106ee0b385a5194a0f4c429905b0a4242c414a8ce91a4a009ca7c416787fa04f45a48d25004e32941e98295128a33a419883d711d6247c1778359194a295c1e9885320b6251419885a901b225dc0b381bb2ae2345c1cd909287fb32941e9813d07f90e8665283d310a6197482d8521052a25141988423099d04f614a894519d232941e98331072e04f482d88530a4212ac6218c2306b2418416488a3118623c449383a105de02bc25881671f6e4af2258c07f080e4104ab843a199d20cc4652813d18860f4c4299061052a416c2908c23059201944e688bf0b4a198c2588a8507421e42177c3d306620e7ca7e82ef208112c667484ab0662310c14a935a895732941e9813d002e214c82d8521149600445af865d052a2ddc85888990962101c5448405172e14e46f9878316d2230c4938781128a33a41988c2306b24ebc82080cf08ee48b450483a309562cd431087b70c56189c5a9856916e242d42a744cf861225da258cca5027a005c008905b16ee1e0c5b48781128a55c415087790efa1f6491693ae8957194c8648df283932d0c3c18b3e827b04f465283d310a6416c29087e3052a33a4198897718864184272923b210904f665283d310a6416c2908295128a33a4198813d1b06310c1ac9061059216a433188bf14e2108a09ecca507a6) (ReplayFast.packedGroup 6 0x29d41048a6504f2004453c8581007200d401b882f13ea27cc64c8c6b174e083c2d785b107021be4067833714d239dc7058a8c8413274c0078c93151100ee1008a7514e2003c544813d150200d401d869f052a29b4104874114fa118461f420994e204f4540820114ea1a7c14a820914ca0a6c25282992176098433b8730853304f4540829f0532297214fc60500b61f7c9234299806a00dc14c429b827a2a0434f8035006e2e2c2f7860514ba0a6606f813711c22e9c4e94295893e1d345c58b9c850b1d3424f860917c108261008a75027a2a04a118a71040229d413c801114f2160401a803b14da082463685ae84f3004453c813d1502194c32b8a8d0d3e22049d3886125ca33dcad780130a5e575a104c13d150211442308c6f14f908062eb8a71001e45c4544416799260e0a09ec00f151200e401b882f13f627cc5f48ba726ce565a094c5fb2111003e0078a90820b003c00240a181f22b0c09c804f070e07a48d48cdb02a5027e4198ddd2189027607c85d10baa209c3888db72681026e39f849f19e61cd4273870f0402155c85d85ec80fb0ce4ada407b8e8a354417d8caa80f32d346c78ada80cf03cc69d405b98f2504202cc65f1f1d015e00f8023006a22f200fc2cf020a016402d807900f601f402b801f2c8620bc4ff88af13f6278404f80a102521fdc3db8783158a2b2404f809d1cd245da00fc09b02ce2af4104801f105a27ec4f090d50f6e523c3bc401f803e2a64104932d153a026c124883113e627fc5d388af1d66019c5648aa1027a2b12123d0bb093e0afa104c78102ce2af404f80a10409059e3ca801f15321d4c04d8249013e02745648209080210b44a9893b1d66059a104c88705f223fa0b3c1bb1541026e04d8105957a059c564409b906a27fc45789fb13c2026c556809f013a43543db8ac90d3e04120a5c7810409026e0a58aa50bae007c54c809b014220c44fd896b2bc2131424287350e8e2af490f8128840710342e9847908e243ac303414b9592052c0b3c167158a07b644687e882cf337c0b341bb910e304c75687cf063d059e04f809d085a3dfc2008aa11592221c75688fe8297007c54c809f01422af40a58ac5105a27ec4ff89e1115e1fdc03387810f06059c54e414b813e02840a5882d080627ec5508ac913c222043fa87b7048505be749903a82cf330455a414b905e334cad54149a722484a09ec881213904e609c813ba29608b4079413981f2452c11b93c48253454486a401f80f201ec02c807d00ae016c00f87a9013e026cacd82af187a2b02082ce6910f5019e1ee94ba806711a42e5401f803e0abc5608033156a019c55e87951fca083c0824067813e0284082882f041e27ec38689e11d9d00ce1578ac100ce2b1404f80a1105e27ec4f0803321f22af2019c09f055e2b0404d801f006504763ca8504820b20bc627901280cf019c55a801f0f3a04143d9811b1d6e343a08dd01d023a1ecc3ce870b209e046c29294b11d7a569a08ec8012a3d0416137801f00ce2ad41a8811c80cf04145609235003e019c55e86f104de027c0508a9d09b6245448c891719d225544ef8a6b29761fdc86a8aa1078a1e043db935710ce1cbc3bb8bbf0a4d04160338abd003e027c04d882f13f6278448c90d5223209ea033c44d1582007c04f809b006720bc4fd891914ee09ea016c2d11d6d007e0198ac10e862af402c805b00f201ec03e8057005a590c137801f153a136c48a891719d2277c0828ac514d605bc550401f80662b043a48aa50e862af402c805b00f201ec03e8057005a590c04f809b0142007c124827b1236245c4b689df222211845548a5b21f22b1200fc03315821d245528743157a026c050801f1236245c4b689df098a121439c87b721a9007e0198ac100b2016c03c807b00fa015c016964304de027c04d827b2026019c3a48743157a007c4b489df020a2b14445889c820b027c05090f8803f2a9404d80a1222213142308485155228a400f40678e922a941e28067104e0d041b28aa1020a444422884611552183c2e84105878a25bc457809f013a100c21240678e92083c3a18abd013e026c04e806706e20e2c41c8a95020a25bc47488af02720dec2124105954a027c04d80a122221314230848515521ce44c487b713b62b12033caa5013e026c04e80a1019e019c88884c508c21be42428aa90e7204a43db8a950fe2315409d4067819e026c04e896712de31ac474813b152a03e4554846100cd00ce41789fb123200b4415826f013e026c26d827b202609241078033106627ec4b5813d0eda05241b983c5020905268d4849914522b2209ec09b01421f043a2873920be2a92082c82f19a652ea063c4690ba100ce809802d04de136c02c805b00f201ec03e80572c86031c01991a88203129439c85ef27ca17ca019c0cf0136027441989f513fa26d46358ce102762a5407c8aa900661e0437c85b70b66194c2c083b11561031e0679013013600b413784db00b2016c03c807b00fa015cb21809d106627d44fe89b518d6338409d8a9501f22aa401986f900cf38ac2d94033813e02846e28aa50e8a081455e402d8e7a1cfc552873b157a2b0404f809b014220cc4fd89e1123225ac80984c7041e114476787108037000c6404017802e197432d88c2802f214c42783e10f1a230a006c0772682335a002c0170c32)) (q (ReplayFast.packedGroup 6 0x109c984818d085a21346df8e890a3215041eb8a33261e0a8c15389cf11f21f4403f81b30706094c3df43d7905e27ec4f089ff115e0c64213884d1b7e3a242a0851907ba10b40c6930913e62e9c4fa8ca518d6195c51d930f054e0abc47c88db0fa2078406b882306760f5c0718a1c8fa320bc4fd891913ea329418c81e50f9e0bcc7f747cf8fca150442882f907be0a8a3d9c1e5085d1ec63c58e5510a11ebe17a857084731d4423b860d0af205bc278823900a11ea63c087a920d6382c417865313ea33fc65280f310a20f1477047a98c1a11dc75885d48f3732b407b86768f2303dc7f8477b8f023ac20b7c75108ee18342bc934102de4f723b9d39120c626b480e4769a536333490a47678bf6516a3b2cb87033d1d8e056837e86531de49768818860f087c79a426984d209ac19483071e4d029e06780a68ec300a401285b48ebb03fc770475b9d5a21ac63c89568eaf02bc0c281648aab16046358ca512ba09d42d7885308a6064415782a306ca35a49f9452b98e214ac2aa43bd86ca248a0b9c17307791d5623186551b750bbe177897c8ea715b4032897c8e9f1f0498e40bf817e20f217fc0110fa61cc4397849d0932430c103c2ff040d1d2e2428cfc8e930074251942486870d0c69f45e781b203842f34671871223922bac9f513e63b445d384c687ef4c6c3f28d768557128476f414590ba19ec0d382df00ee313429786d9039a14cc2e5859527a21b640e681a700ee03e40a283f70aea090c6048f60839f19dc06785c10e22219c10783c5075905763418ebd0ce20aac0ae41c7843e31fa0aac1c7039e05520ccc3dd06be44fc06786ff08a206623a1c1051f291cf65ae8af1020a2d7c18c882f13f627fc4f088af0e7a2d8c44e83c507e638843c08e008e7b2bc40828b5f16ba20bc4fd89e113ea329463589b516b22cf451d8b610f06586c6df8e89163615041a0885121820f148038c011b8916163c183190b091cde723819e8e4f014c503471793fe22bc98387e703191c4e9988bc71e49181e4118c1b1a42181a382c0f30ba51bd644089888de71ac498846d78b22425a369c38728251b4602185ce8d7b092475946a3a94e2f42342c0f30d6517fe2ff805a8cfb532caf746778baa174475e94e901e5054e07c83870c2a013ca3f937502a504ee413813a891b03e41c3823b091919d6079867384c24de2332cf1b0ae1198e07d8ff08c8703eca6080768c833dcc079463d8ea240f231cc6150ba90a1e93495f282a306541c5414f82a2053c14383908c572dfc5b68c4716e9189e3dd954a8c3f465c7aa93a68c3b05b446946199dd617c230bcef1075e33f2309c82113e62e9c12683b51e360c7a307c9f31a4227ec5f48607abee1782301c365063d06960d28b5a8bfb348c5a745f397ae0a6a2f6cb050b0e2c1a2f5cf07168111fe23f8b4e8bd3306c5d38e248bcf0d44151407d88c2305c37d82c90ab9007e17c82a2801f003c03e4017803e005a000c00f003e0002222c01f08890c2600f83088b93007c8424183801e007c0c145c5801e007c5e444d9801e007c26c45c3801e007c5e745bb803e5162003c00f003e001a2d3c01f17a90626007801f0311116600f800f08b1168e007801f0ee50d16007801f0689168600f87128b3f007c7ad4597801e007c816441b801e007c20d4087803e021a18dc01f0635162600f800f206d160e007801f22710936007801f049915ee00f800f119915c600f800f1435159600f800f0ed1158e007801f234107f6007801f03f9157e00f934a8abb007ca9e4557803e16222a7c00f003e448a2a2c00f003e3c2229ac01f001e41b2293c00f23bd144e00f800f2179141600f8f2289fb003c6d344fb803e2072276c01f2809139e007801f156d138e007942a8217007c007810a89b7007c33244d1803e003ca9944cf803e003c99b44c7801e007c4b844b1801e3372255c00f003e3e72226c00f14cd10f6007801f2765108e00f935a8843007c9ac43ff803e003c98143e7803e0f9a1fec00f1f950f5e007920c87a7003c00f91f0879f003c89243b5801e1bca1d8c01f001e451a1d7c01f22f50e8600785828737003c7e6438d801e40821c5c01f0cc50e2600788a08017003c005437b801e225a1b3c00f003e3ed21b2c00f11350d4600788948647003c00f8b96863f003c00f88ca85f3007c00788c685df003c00f88a4859f003c00f88c08107003c00f8082859b007c45142bf803e230a032c01f00c90abe00f88be854f007c44c42a3803e35fa14fc01f1f7d0a6e00788928533007c5f74279803e2e6a0bec17d16e1082600f800f091e0d144194201a68243220becb231f222be20b6c337164504963a68124827b3cf40b640c79a322d9a04fc17d0be500e68d488270c2a03e406340378f0213cc3bd403587da484a007c00f013e00d2007c00f1512324c01c80371bc60e0204fc00f151221fc2be809e807718444408f590cf6484c5fd85cb20ee446c1fb4035952229c40078a89007200d401b801114f216041008a75007629841048a6504f204f45368833193227d44f9820f18d632945d385af0b620e042288461019e0cb419b8a7d14d21c4473b83730f023a3c546413d840229d409e8a81093e29c41048a6504f200ec0088a790b02003c544829914fa1cfc8d582351c7e1c3a14cca71001e2a2401d8a610402) (ReplayFast.packedGroup 6 0x2e9c4fa89b50dd220e437e840104322d8c58383410fa62092033c10516be20bc4f98ba713f627844fa8ca5136a28ec2118b1b0f060c342a087f7020607bc37488390dfa100420f821923762c1c033854c904b21ec74c82b31e8d040e51d810516be108c5b1882f13ea32944da8b1b0f06212c37887e3173e386c583834109d6143c28e85190dca040c8a9830d10522a3c29c928089d728ec0828b5f08462c6c41789f5194a1e0c5cf8b07068221441ef83c51c3606544fd89e113e62e9c27591db136a0a9c4858825182a20dc12e837d083e102c3f787cf0fed20de0828b5f105e27ec4f087831b7e3a242a0830c89d704145af882f13ea32944da87831042386c42886fd032a13aa186c10516be20bc51d842316360c341ee8b07068220da41ccaa306720df241bce1b105e0c341ef83e107ba0f144f98ba713f627844fa89b50f061afc41083390dfa1474412c55d041e09bc9c580228d7f1e0c8ed87bf0ae227444ec840b054e24441be87f10b172a8c12e44eb820a2d7c41789f5136a0b1c3c18a3b104207d419d8e1b0df6158c28e8150861b1afc4fa40d186322bc4188810516be20b44f98ba713f62fa41078a3b104a162c05680d501a213ac56c8b2d0c2a0c34415c6e516b21b1e3ac8a7e861b0c64578830d13e62e9c4fd8be913ea26d40828b5f14761c8438f8249092a1b1c3ac8b5904520ec427380872b4a454a412c29b0e421c7c0f886cf075d205e20183c70e8627fc4578429066227d467483590316341c6c18945073a227c82e47fb8dda0d923cdc10516be320c0828b5f0cbe1e6c70b8b068f3704145af865f196e2c6c1a0883113ea31ac427851f1c5616ba3c8c3411c55134e32f8d971062147c73942758f0604145af89b5194a134c63585a5147609d442884611b8a35dc16385af2a760d5437480230ab91a660828b5f0e8627d46358ca50d321e0c4da84d300b227cc5d389fb13c216941378a3b0b821e448c483df0fa11e4615f83ff120e280419246998cc2479c8dd45c193e634844fd89e11af63c2c75d915286e304145af85a504760dc41b680cf078a1f446e345bd802204145af8a3b084513c61e6810516be28ec18c8ca9105e008c4fa89fb13fe169465289e1115e0f543f883c18ff20e2a1dcc011020a2d7c51d83410a2620bc59e89fb13e62fa45d38d21075608ec09c8ad90a0a205c4d78b2c87570d0438a82b184d25884158438f96ea00445ad434796b200445b64325822e0dfc0e18dca85ff16cca9d80e285a70d1c9c4429d9862127c85d85f6847f1cfc3e9812528161cbc209826114b1056ea01847713c6056c3068a4082b71cfc6818e9308ee278c3878825047e4c642de815b08ee342c3fd80f727b9056e2de8e9308ee1cfc38788251432209c1078d03053a1e6c1c7906b02b60f0c1dc92df05a6033c63f8b7e853b11dc4f18e930e7e1c3c412823f26320c940678ec301e6209c681878102b60a747f8830b01ee05a496f8b811daa0b4a14ec73f05fd056e2de85c11d2611dc4f1873f0e1e209411f93191d86340c14e8a9f02b613c43c8805082b7072c0e883ab143235840ad86dd07821a6420b482588ee03cc11a870e903b08bc3a092ea8da303cc2e585cf08e63ce403b45c781e61b42105c9ab0406171c38840c5a54a21ec3bc83b30b221de43bb96050416021423880c50bed205e3c08ff11e5a03ec8c048018cb620021c7c38f14e520162e785cb01ee11e47274037904a23cc46a894912b6282c1ce862d10ae0a8401b480395e2004457e48019336282c63b47ff84b610241be47fd8ffa196c32b8a33054d1ff651d8b3d0fc3197c15347d1824e04147968b5e845327fc45789f3174e102c06b8428824f04145af802315e22cf451d884b0f0221343c182290fa22d640939217160e08ec8a687110eb252c42898423011e2c6c1a0926d219d1f46114878316b21e040828b5f00462bc43a0914d242e2c1a114cb3d0cc228ec32f878b055e24143c1810516be008c1148309044a0ccc29fd56f0b522e4229ec7e7031206d621381b5085d01be42f8721055e07c40374315967a198432f8ca5147625dc184885085d32cf46748d99020a2d7c59e80df18d616c43308a3b0cbe329485882af120a16cc174800908b6008c11242e981be31ac2d886610cbe329467490b105460f741ac911f03ea0d42047c08f1675059e129816680471f4418c882f13fe22bc3fc89fb13c21fc448c802313e6348432987e1062a26e46df82a3054e159c42688f912f610bc0ee81b503ca14fc1748e050cae1ff429e856920fe2cb45a5869f0c021b6a3fec7fd05f114fe4bd83cf0a7e1ff61788fef0ad90ba618c882f13fe22bc4fd89e10ff21f846df884d085e06d43f8891900460c5415388f903ca077415189b913e634844258e0505d23b7459d85dd0bbe14f409882f905e23732174c5670802194c34f86db1dee18040938b290ad2011c17482f88ff30f84a8447e1905e27ec4f087f106322464011840b0fc11fc63c48d548047008c013827c8fc30bd4200882f13ea32943f0854d05f20a8c3c5959e8a9b2cf4425854d0f72152c0938e05192e3bdc34f8b4a8fc320bc4f98d2113f627844fa8ca51096195c3e78e890f160a8c15382f9031215342a581271c0a3bdc34f8edd0bba2cea3e8c82f13fe22bc4f98ba713f627844fa8ca50632))) (q (q (ReplayFast.packedGroup 6 0x16f458d83410e8627fc4578a3b10524a94079823504961d04578831927160f149348ca90a1e0f02125c0f3046a0d0433a870f271611e49344067820a2d7c4188b63099e27d46528b630f5a2d84443803b14760f3465b806708023612122c10316c1084693484790e2208d41b5870483ab17e455d41cb86323b1c10f8e3d1d1100f6039861101ee175401e847c82eb0dcc1b78343047603cc958406793ea27fc0338ca5115e4a6c428406793ea24b46528fc70715013659e806716b601345ae8b63007605d45b085790c1a221c9268c450f8600ec44386e103ba194c43c840103963284a3783cd07ba2c6c583834101f20b546db8818809b04145af860d105a27cc5d38b63009a1edc0ea8b4b04222c6c40b8da5299a2c1c56c80a115e108460828b5f105a27cc5d387b703aa2d2c3dd87b913fe22bc306803b10f61004108811702220be447b919716c2040c38b8b5903ca1b1c1d593f5160d08465a589f3174e0dfc1c1882110461c7430741d580763274661887b020e075494e92cf08222c6a026c10516be20b44fd8be90c1a00ec51d804d10562bc4129824d0e4a1214108404d820a2d7c41689fb17d23bc44fe8ce113e634845d389f50c1a12cc01d8a3b117637ac390848515e2096c10885d72af612542ab8977065e0cec58383af06f6028445a8ad9009a559c6e74211820a2d7c5a5887f0bdd00ce07980330da1019e59e815b16b21c540828b5f04221d143a68b5d15e2019c4178b6113fe0914457840105f508460828b5f167a056c5ac8715042210041258b5d00ce20bc5b089ff115e0b641398af105f73ebc5b183c524250b660ad8b590e2a019c5b091090c1a00ec907841710ce46349c8841d03963bba139cb5d0e2a056c5ac806722122d8401d8bbb0c1a2d8c9098881028a0bec35485d484972cf401d857916c6221c3e48813188a0b6440d42458076464c5b1421180763bdc5b141a591022d8a03dc0f30066171a01dcb63020a2d7c41889f31a4200ec1228b60807709cc5a5807b165a0844443824b0d1232ac5ad81a52bbe00ec56c407b8422221c7a38579144601ec5788b5b04a61d0c4f98ba71d66133a122c10504222d7c7a3824b099220c412284cf83762c6a122c9ff115e27cc5d389f5128a100c122421196c63d1c0828b5f16ba09cc5a5824b0d1228ec2678b2d106a27ec4f98be9096e2d6c1088b5900ce2d84440937e842328ec0828b5f0d1209cc5a58b5d099e2cb441a89f313f62fa425b8b5b1a422e9c264821115b21d6c69b8f7a896f3484843848f2166178c3dc856484231a24264827316ba2d8c7a384cf042218440828b5f165a2d2c41a89f31a422e9c51d84b70bba15f401d8b6108462c6c12192a70d7621c225bcf4704e62d2c12584c9090a123c5ad8f6f01e61ce41248eb3163621d40cf88290d761dd2108cb2d169604145af883513e6348484389fb123227d463582e314762cf476e8e43192e372c0d284850916045c08a8419063e1ce457888db06ca092418c8dcd04ee12dc10882fe899f2d8c7a38b5d0496132451d84cf16c21d0c2108b1b09fa209c14544fd96ba133c5b0810316b22d8c264824b09fa183481d86bb10e913f62678b61020a2d7c51d8b5d16c613243a18421163627cc69089f518d609cc5a58689167a3b747218c971b962b6424281070c36090c36286c909fa2bc401185b1019e34ec35744fd8c361a640278b590eb213ba267cb63049613248bb4305840e1ce2122c337079a3acc7bf839d04920912139c69f16c5092e5b1810516be092c5ae8837060a10043448a3b0d3e21bc2088b4b163609cc57884fd16b2040c41782fb16c227cc5968ba71a4236948438ad9099e2d6c01d92fb0bb900ee2be803b1db9133e41789f3174e27ec5f48e350f72133a27ec8250b7a2d8217dc10516be2c6c40b8b071696040c4178b6113e62e9c6d28ad91e621c4a139c10516be2d7440b8b0704de13c45b08825105e27fc4578faf078a484c39e424b906e10040828b5f16c621bc2088b1b066e092c5968579144601ec578905516b5092e0828b5f099220dc5b1886f0d3e2d2c3f98b5908222c6c19b82fb05c610043448a3b096620cc4fa89fb13e626d44b58be9174e34847598da5253a421c08b811504e6092c578874716b6069471a848f098e096427e85411c39092e0828b5f163627cc5d3929d022a045c6d28eb313ea33a451d824b14d60d4458388f70f5a2d841e6892d03ca26ea139d087102a206c3c0856710720d441b288b3063e122c2ee84c5103e012413986fc906f07647a3841c899313245b1482587ea2534583881716351f4630788328eb72d2c56c93a11e2915363c682a689d70b3447e44b581e632bc2e3427588c21e0c13a8700883f2d8c443875a842f04541d74103820a2d7c51d87830a9a019c081882f17ba27845f486e50012096419c89f513e64b2c60a8ef119f632945d3821706fa102c0c4895f083e46ec3e8851d09d6169425a8464883f0f8420f82a70a2e1fda275c783020a2d7c2a689e11d122bc43fb8bdd182a07d455186e509d62c1c1078b630e8627d44f98ca5174e586c58d834107020df4083841f0fa2452c64e93a08a9b041461d8b5e89d71e0c10c8dae861b102c1914067820a2d7c3c18a3b08462c6c5ad882f13f62784033830d21ee386c28c84ea861b04145af882f13e6) (ReplayFast.packedGroup 6 0x32dc58d83410e2211442db94a9195106960828b5f00022d8441789fb13c227d465280b316b647440df8233040a0692119c035020a2d7c0008b61105e27d4652823301662d6c4fd89e1037e474458d83410f3608ec4fe8ce114761fbc2738851078a0db41b98387019e04d456c42338cc20f8442c42059636019c3db8d3b0f3e370485d41a5820a2d7c000803516c220bc4fa8ca523a22c6c4fd89e101662d6c313879b047627f46708a3b179a49ac067838715b22a6c09a84e7034906fe2b487b90fd906960828b5f000200d45b0882f13ea32943cd89fb13c228ec10287cf0fdd04d60f0810d026902ce033810516be000401a85a5007628ec14a8b2d105e27d44fd8ca513c202cc5b0879b034a2d646378741265a14cc23d8781176a0fec3db81af0fde1fb454d856909cd0696000810516be00d441789f5136a09d2059c10516be00d4033803b052a2cb48ca8b5908c202cc32986811d6e19fc2dc8713046e15f436682330267506c2f740b3834a4cc2033c1bf160e02cc5b0813316b2019c28790eb020a2d7c01a81c3169504ce0df8b0701662d84033850f21d6018c0828b5f006a2d2c6d180010f0a118c4168d9713ea27ec4f986530a3226d44f08ba71a423a243f686fb0e022bc46bd88210dd2083c1119385120249247a783b080cf04145af882d00ce2bc41258133037e2c1c0598b61034a4942033c10516be000441689ff115e019c0598b611f5e0f140d2889c848b1bf46bb8ccd0ea504ce0828b5f006a2d2c0008245105a27fc45789f31a4227ec48c89f518d62d640df80b316c2019c51d91e904e6194c75b8d971b620ae422d82a7055e23e446d824b15e20c64216903f01a604cc1e9827c849727d463580351696194c6d880cf01662d840df8b071d6e19fc4f98ba7049608dc5e68f4f253a2c6a139c0b316c2483c5b1424b8ca63adc6d883f3019e1b4a122c1bf160e02cc5b081fb87ea2d8a0e1d0630ca63adc6cb845123a506fe0828b5f006a019c0008b4b106227d463589ff115e47a44f98ba719d226d40598b61102e2c6c6c48997065e045468381bf0a1e4e440e195cd11f207ec0d28c38838704145af8001106227fc45795bd03862d8a0fdca3b16b21e1422c41c3806a04145af8001169620c44fa8c6b037e47ac4f98ba700ce362408a86cf13fe22bc8f489b501662d846d18881104a2d643c284d10b8215c48a941bf806a04145af8001169620c44fa8ce913fe22bc033832f1a0e27cc5d38d89022a265c3678c6b23d234844fd8be901662d846d1803b14760a9c47c81e5085a56f42738d7b16c622044128b590c2e2f045ad40b380ce04145af80351696368c00085a5147620c44fa89f313fe31ac5d388af23d24c240598b071b12134c17493f509d65732059c10516be00d40008a3b169620c42108b1b16c627fc45789f31a4227ec48c89f518d6040c5ac80671b460d040598af106320f5c7d78db1078a033c1b9820f04ee0924129824f16b620a451487d3089612149c685e1192e14e40e08544816704145af8035000228ec5a5883108422c6c1a089f3174e040c5ac80671b460dc41c38f4f070647d412484850a264fc45ad4067800202cc5b080670293040c5ac4067820a2d7c01a8b4b106227cc69080d10812019a068c1bf03863fe2033c06701662d840008105006a2d7c5a5883113fe22bc4f98d211b46169451d81270cbe170419182f90a8a23dc6e7866109ce1ff41ef87b280cf04140598b6116be20c44fa8ca51ba602cc5b0800100ce1f8c082889116be00d45a5883113ea32946cb84511ade2c1c01d84011dee2d6c4fd89190e22083c11d8eb515e102ce0d28067880200ec43b8b62809b0d4c643400196ba0004583810516be00d441889f3174e27d44a28ca514762d8c3d68b611536019c596804d0ace03445a5841f0f362c6c1e68403066e4a7482c839f04520a8c0598ef881a3221c0828b5f006a20c401d8a3b01a2399c5ad40d18afe27cc69089fb17d225ac4fa848f24c20d140fd8d8f097a131408a845300920dec45a404d96c61eb45b08887020a2d7c41889ff115e27d4652803b0099019e5b187ad16c2221c0828b5f106227fc45789f5194a00ec2bc804d899e0f3465b84030852194c8fe400196ba205c58d800124aa2d82000c3dd065e04145af80350b4a20c470b8f2d13ea198432f8ce91cba381c2d482c900020c5201acb63006a2c1c40b8b1b009a06ec5ae404d806a2c1c082806716c2205c58d8b5f167a20bc4fa8ce90292040c72e8b59019e01344138764809b019c5b08035160e2cf40828b5f105e27d4081832f13fe22bc4f98ba719d22d8c01d92a5169601345ad88291dee03cc20081ef253101360828b5f009a2cb401a8b0700ce2d841ee8b3d105e0cbc11489f519d2397490b89f3174e27ec5f489e1147612dc3ff85450ad21ee43fa885f01a1052659e861115b217e45a58035160e04145af804d165a20bc4f98d21174e27ec5f48b63007628ec4cb850508023bdc5ad4067806a2c1c59e8b63007619ec7c492131102205c58d814907e214bc36c86df0c22462a01acb3d16c6019c5ae8035163616f437a8b60806b092c5ac8b3d00ce2d745b180350489092e59e806716ba04145af8b6307ea2d842de8b1b0682092c5ad845707722d82125c06716ba2cf45b183f516c204145af8df7009a)) (q (ReplayFast.packedGroup 6 0x2bea0ddc205283105f65b991a316d500de65a87bc80231f0c0f68c25037604140088001006e1f0c4438ea528ba023c5a78587163e0cdc5b883db16ca2dcc5218401079a05f400981af10623cb44fa89f3125a1e3c3c68ba71a4225dc0d0c6e70dd2153a0bec0370f86221ca2e808f163e2dcc1e68105006e2dc45b9921d263d023e0088bc103b23d1c67883011452351c22490c2806f041420087c3110e3a941ed801100021c5475f8f750fd200dc2bc808f02da2d4c5918b690b0e1b944bb817d1272369415d8ae0811f1f0c1ed888708023afc7ba87e9006e15e475280110002023c5158b2516322c742c386e5105e24b44fa89fb13e632944bb8be906720cec0d0884f23121e043c682a310260d443af849315d257dc0b341a188023afc7ba808f0f86221c7528b190fd22c941ed8037002200043298657084a2c5c30681a0811f1f0c1ed888708023afc7ba87e9006e15e47528011039a2d5468683ab20aa194c0478aef249a288c7a341cd8f860f6c44384011d7e3dd43f480371d4a00440008587083a194c21281a10c1a20cc4f98ba728ce195c93c41a1820a004400085870af2100444386e30db244f40e693d10d123d1c0d08a2327d60e543c09295105e27d41fd89b51cd60dd2212c579110e186c37186d903d63d1c74b93ea883b0cdc2bc87151c962dac3728f9110b62bec57182bb8ebe013c30d9272806f3a9400880010576194c01b8425083a2c62212c3ab083b161c22b843e8757392c5aa4037820a292c0b68b53166a2c8c5be8b690b0e123c1e686e512ee234c46a8037138226cc50289470d161a3465a8da910ae0e7c17c878f02be0a8a15dc1050022000420e812b092a292c0b68b53166a2c8c5be8b690b0e0f3437290dd075625dc46988d504b6096408b811512a226cc4a38da9073a0e7c0af849711ee0a8c0f282bb0849125e48f83512082292224ac41d08ae10fc2be858705ee2d5458c9547003617b222bc715104211fc3728a3f105a27cc2ba8d21185910fe21f841f162a57fc640443f9a1a2e4220fc48f0fa110761bc81051046161c5a98b55163220cc1e689f519522514314839e86f304141bc8b69147e176458e8b4d10661a2c19b857486f30414372837913e620b40b68b5310b62b821bccba71a42234c9d18d0d066e0de46108b1487f727cc5d389f525be3e3431d43db910e1f0c3ca877707b60044a1a8573245a35343f980130826581a1facbe31b820acc00990bb18f2141c2ac8eeb0bed0f6e3ca922882e70d240b943d79e8e21ea1e0cf471ded0efe08290b6877316bc2d880dd0ac50816a068531040a452c881926926c10eb608288910a550eae19b917525390dc6008800086c71134043435391aa18cc0fb843f06c90c563b893b6813f0ab41dd83bf069252dc5d88449013d0bf6922809685f749a44f740a381462c8a002c00516fd00ce75e803285d33c047e042d9a01a15c2101c5d3040611e438495a6816302c43b14275a3520d8c8f14273903e1bdc643424b855e158c46d82fe8467041c94e420581f252920fdc4492849057638d85e0829f0cd41b2414b83160d62093cf3d04923252081c2cf135103be24b8eea80cf42ec01dc2b521b500d64f98ba713f62fa41298d9d09120d4419d81130701008e3ce815d046a569c23c8fd28003008c583881716362d8c01d80011756019c0778ad90c0a016c85d803516c222049d38cf5290100d6033800101de2b645b1810516be008c5838817163600ec5d5860500b642ec197882f13e62e9c4fa8ce9255a083c77b8d3305a500060828b5f00462c1c40b8b1b16c6019c41789f519d200ec0778ad90c0a187c5b08e5d255a033c107800110f6491408f81e90be2053c16990ba800300d40118b07020a2d7c000882f13ea33a401d8067102e2c6c4f98ba716c6187c5b08e5d01b24ab41ee832f16b627fc4578ca508024c242f9853f10a503be0118b07065e04145af881716362d8c03380350076433430f8b60817b20bc4ff88af13ea33a403083db1fe603841d6882306660cd46438dc708c2114c0c78351085e240418c8224816720bc4fd896b13ea33a463589b5121e11842e29537190e16e406c85c309b5008e5b180bd004602cc00082690682019c0938b6102062d640778828817b04145af80b315e2000441789ff115e2c6c5b184f123622d841e280bc824f0fb405ec8811139008e033803b00462d8430f8b6280470d0403380b315e2000401a85a5007604145af802302062d6441490cf0afa588415a80bd19b24194a2793de817b04145af80b315e2000401a882f13f624641248dcd0632169459691f70b721cac25d814b0ef102ce09381fb024e02cc3c0840f16c502ce5ac80bd163602cc5ad86e504de0d340828b5f006a100c41783371b5e27d44f989ff136a2e9c4578839199a12c44bb40bd81662d6c372812704de0d340828b5f000200d42d2834107da1d0c4fa89fb13e627f44ff89b513c22fa45d38ce1115e052473b80bd06da033c1c391b915b203fc09a8cc708021da41028c150d9620e48528322840b1e0417e8d0e8293083c11b86fd1d6e4a82093c00116c205240828b5f006a2d8441789f5194a08ec0938b2d0eb206948e88b1b1706114423a8bcd019e1e4464341a58f024532093c23b020a2d7c000803516c220bc4fa8ca518d616940d28781024e) (ReplayFast.packedGroup 6 0xd438a8a2706e2023c3df8b11002e275a0b9c457006a37dc0b7c08f162101fe1b8858708ae20b44f98d2113f627844fa895d194a00d438a8a27011e2c4470d8df70f06005c32d865d0b82275c03282a712ea01fc3df832321ee1a3486085df210e06e4839407f93e62e9c4fd89e113ea26d403f83fe818b0dc42c38457105a27cc5d389fb123227844fa89b5006a1c5451383191f5a455c13d808f1622031470d8783104219743f785c10d7d03162c38457105a27ec4f089f5194a26d45138b111c361e0c3f886570cba170474486fb09760312047c7d311024fe40478dde80d302c41b2403580d2115c41789f3174e27d426a803515fe4b7c94e810712ee1a1c1b8403599da01a45848011161a2c443c18457161613545138371105e386c6d789f513f6195c32d865d136a32944f08be905ce1bec42886cb07be0a9c1518323018a05bc01a855c82df01a422b8b0b161200445868b110f0613546d783711c36195c41789f5136a2c0c55181f518ba30ac2428b050d3e492a062c2af12c24c3c23280090ab901a60088068810b02142db8d0b1a9d021611c816f0f5618f2034c0c515fe0214588806908ae2c345858a2706e220b44fa89fb18d632944ae89e117d2217c778819b1606144c32b8fb7153647845828e0b078a0a8c34f87811ad21a6495382ab10f649140b9843106a2085c74042ab9eea067c3ec8b8f05551a6685d80671eea3bb20cdc45706e2066c582869f10fe12862fc85ef033e49f422486692681066e4f98d2113f62fa4513957b049a15ec5738b0101d3183436340c5961a02145888a270846115a042cb0d1616220461c83c5129a2bfc3ce8f6b1c420b6c7cc819b15cd01a63db806911021e7471089eb187101a622b882d13ea32945888069161a2c2c3dd87b908ae289c1b889ff115e0214582868d0646031470588510cb619741ef82a6818b1f9c3c58789054e0f843fc8ca8810b01a45868b0b0f761ee43db868910f610044ff88af11522c44513837108422bfc7ba80851606195c18d884f06461f9cad140858bf22e3495284a1069101a63db8371010a0314582869f0c0221ec8cb8b110d2e27d40748b030de62e3464e8f7500d24b5a34bc82f08ad03a632b8581178903160428457018a186c306882d159e2c0c4f98d211c85031604287b708ae0dc40628781007e3fc473c8b030b6e1ea407440c588ae1de40628b03105a27d463583710aa611446dd86530cae483c58845538e161c443ac8a18818b11dc3638a8a810b1edc22b8b0b06e22c0434b85530d361ddc04287790d3e03142f794b11fa242ea2a9c6971602115c58583710f0200fc3d08ff10f3e1a64582869f0aa639e45814553a68208042a993128d2f2c3458587bb0f721edc22b8a2706e21a5c3c0803f1fe220c40c089f513e63294690884f10a2195c32d83df16060a9c2fc861106462c146758ace8d2f2c0422b83710d2e1a6e58286998b0e46ca34bc7790eee1a7c2fc887b296258141d98dc1219d1a564f986eb1a42306c2bd46878b02161c5818c9d160919fe0088b0c8c27045c30946758b02466c7db451b8fde146c3fa466f83d6187c36d466d8a1219220d0c81f0341017e030805e83af16440eb40b5904602d20a2c1451f11181e4108606813b184404e4345891e0d12335c581271d043e0f0810e840726ac10140958fba0252236c41908d916f634e85bc8cd301c4b2b46238c461a1a00cc623003105fe311817e8c9f188c70a450d8c461432000c64f0001192632480008c97192c000417982f2000207ec0fd0001199e33780008c8b1914000416b82d600020b8c171000105de0bb80008c8f191c00046518d560002326c69b000118ee34b80008c571a54000461f8cda000230ec66b0001185e33480008c1f199c00045098a1200022f9c6a70001142e28580008a07140c000408d811a00022ccc5990001164e2c9800080df009c03741a1904206820c1c0250305168632b89be80bf017c2d045ed8c1258f20bec17d096114ae834852a828b051490945e7904217ca063c0c7096d116691f8458842f195c9f940bd822e085a02ec05d0179043e346810e8bc720b424a45db996610722eccd1f0961103676083fa86030c04262400d8c1a0032101c40d0405025604a87488b3700942f340a18c360282080c59b020101a63ed80688b13009c2c445638052158a2aec0270ab9171e03a8f4283b31ac40ec45c58bae1d9a2e1c5910ce90c2601383088b7b16445ef45b78c2a176a2d4c7cb1acd165630894788ae71654a3841298b2204a22b2cd3d0989155e3d08ee88197032c0794041802201022a7cd3109890b96326800083f31944000417583f20b92082c10502e91516082862a8a7f041430e4531820a54ba0b6c10502d9111608284448a5f04146454041820a0102283c1051cbd133608284cc89fb0414a6344f1820a426226dc10527150e560828394899f041444844c9820a2be2262c10514950e4e0828392872304141c844b7820a2dda258c10516f9126e0828b34892f04145a94495820a2d1222bc105161d10fe0828ae0884b04143b5441d820a2dc21fdc10516d10f6e082876c875708b4a954301805228cc6cb8a36816b18b431981bd01690aee7ba887a840b124c0f6c3af04f210241c14037892600dcabd41d9893618242f741cd820a2df45928b6b1f42))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb04a0c84b901f2008c1f983ed078a18442e686f7096a17546d090a907b61df480f93792abd078e213842903c2078a288c83513e6348459c8b570917122c3458f1288d3100c59042c18dea0244875868307da1bcc3688203906a27cc5d3817f95ca2c9c6d28b568123484c33d809102fe00e407c8373041e080c30a86f310ce17543c0845104e22db20bfc67b02fd0ade286877e82ff4e1407d809102fe174c23486b284e33164380417f904e1b8407940918cf6484c831886713121e5c37b938501f6432c3c08071030201cc379834d0dde03cc2e785d326861b5436090a9035a192469d815908a220d44f98ba713f627844fa895d136a3db4384817f01220adc79f87b716da1fbc3f6870110724e8c16086fb04e2157440f85110a3218ca37bc0f90c222fec37b85d48e13050c590470596da2fcc5ba44b981f212e237cc4b500ed1bde22392388de7262444080048ddf00748d4938501f61b861b9836f045a0e52368c5910bf23d4c25a46cd8c421f4c25646399c46284c1b945dd8be24b042f745cd82762fea105c591282d008e3ce820300460fb48758a63041612d225cc4730c7108363f1860d0cf603cc413800501962db441789f5136a08bc433878125961c047638b75041e2bf4130874d041a1dc4398422f99d20d3407988270afa0f1411780cf0baa11cc9c88b2717ca360c5358977041e2bf43728b7504c21d34106873513e21732117c005065e411a065c0050f3a032c59c860d08ee073a065c0cb20c60f143ce8005105e27fc45789f31a4227ec4b580f310fe15f425c84bd098617742f085670d121b34214842f06322bf411793951ed91b360ee8131286e1b6a25cc6f1069a001441789ff115e27ec48c89f503de1214247848b090e2dd4a138afd06323ebc0da86cd0972373413e824905e2083c169831f17ca1bbc4bb46cd800a20bc4fd89e10f5e1fd2363cafd143239b44dc41e383c6139a292c5930d8e41ac000864b0a4a4fea363c5930b9e174c36085250c91039605880e4861b102418645fb8bf61b1a16fc86110ca0b7c324864b17ee48c2364c5030ef91b1632b8ab28d7f05c435b8f6302f11ade28587768ae716642b946b1856623222ffc5c30bfd160e77885830dd60d922c1cef10e421c7c12d85828cd308bc13082d28b671814a1f90bb0b66186231ed51324da004c046864d0c911426284866924da18f2343c7d50d0d1abe35487768d571ddc16b86a98a0601da353d43f134d03b6076926e8d3b1bec38086e9058e157234dc69d094e3cf42f7826121751a5e08b81150889035626282f9088a035415144198fbe1062343c5090eed19fe03b81710c9518f6225808d0c47142431d86488be72aec07b82008b67181431a45738a0619222aac17100010aae30e82aa89df194c35b861c89ab05e432541d383a6138a252c07500e2188a232c01d094a42ec227444b8c2e187c03b443189de158493943d78c3a343a1a5c36f06e608ec1ca42ab811a1922077d0bb0be2479407742638b3220a211fc0df1fe637b48da82a30df20e6c2d941fb8ca217cc00941b99cae115a0b7c3fd055d031632b8e4a81772d542588c97168d01fe03f8011161a115c573883513f6278418c80c501761fba062c1b9162201fc5738011161a115c41a89ff115e459c57f816f018a007401a87810f0618848c681fb161102ee03f80bb03720044586845715ce20d44f98ba713f627844fa8ca5136a2c440628431006a1c5451383711c1621447448e790ca6196c32e83df0a822c0c1578573001e1afc58441b982de01fc01a80c5003a22041218ddf28120d2c0dc416f8fa600d203fc0350fa600445868035018a10c422b8a2706e201fc39c950f08da09247a38b09232e20bc0b78b1113ea27cc7058ca5174e196c32e885107ae0f7c20082af001e0df203fc011161a00d40628457144e128c11f8881162220bc03f873104c6108457f8f7507ad01fe0628035094a2c141378011161a1d0403f8b08847f090c062844b1cc506e6414844b0e71031633f8035144e0dc40628b0903721d041558b11047e2c0434b89f513e627fc6358ba7115e1f4c195846d28161004124826126120df452c8339033e03cc58186570aaa3a0211fc0350e8208fc195cdb907810aae0dc80c5161200d444082ab047e377a155c457006a1f8c0628b0903721d04440894d18723ae46979257195a20bc4f98ba703462bfc2b78eb3065609247d341b983721e0401a80c516120dc43e986210ef22864155850d0a4a1c42155c5590473081c51441b988ae20bc65380c5161206e4573831908ae289c1b8882f13f627cc4f089191a4236fc74485410ad608e4588884f10a2195c32e92f707be2c0c15f83491052241c2be887f01e607bc113827d201a12e402b868d0bb908e64ff88af13f627844408c39078a38020dcc45715ce00d41b88b0102b61cfc4178b0313ea27ec4f98581194a27846908dbf1d121edc2a090650e5e06e4582848522da465a0dcca2721822c420b9c69f1ded031622b882d13ea329401a83710fa6023c5888e1b2c36195c57f8b0302e6066c58280c500fd066e34f85bd033505ce22b882d13ea329401a808f1622586c57f87d302de09240b98a29160a1a7c253819b97c62eac009416f806a1e0c0b7417380fe05cc1b8858708ae20b44fd89e113ea32946df85c105e6) (ReplayFast.packedGroup 6 0x1f4319871506aa15542e784c70b02008c5a48e370ca654ec8a785d7105e27cc5d389f5136a294c18a840908162c4c19785a72a6e036446f8909089a046494f838103e2087c12e455586aa01f401180c916da2d2459c882f13e634844fd89e113ea31ac52982f716ae38dca9d80d10ca6156420485110aa90d5601180c916da2ce41aa85b68c672db45bd8b39105e27ec5f48a5316ea1c143728cfd01321e043c38785253e12242ee82a3041e07c41cd914f019e166c73b8b1286ab008c5a4882f13ea31ac2e784c70b02008c5a48e370ca654ec8a785d7105e27cc5d389f5136a294c05883151626362419785a72a6e237c2268119253e0d54114431587da0d0468783150429173e31584ee8b6f01f41cb802301922db45a48b39105e27ec5f489f518d6294c42582f716ae3aa471b953b1c6a194c5ba8559105e27d463584c713fe22bc4f98d21174e27ec4f085110a5a139c29384270f0e0f9c0d08355253d156617285b680fb008c0648b6d16922ce441789f31a422e9c4fd896b13ea31ac4da8a532bb601f42e785590e0a1e043c387850bba0a9c18645dd80ba54ec589858107ad173e17a8b4914a60bdc5ab953b01a215c417c8087259501f659c80230192008c5a48b6d105e27ec4b595db072e27fc45789f3174e27d463589b514a6212c03e855916ea1c1437287690f0a1f9c1fb8427031a1c7491983e68ab31edc0118b4914a61c549ab82150ab22c4c263805d065e169c78d85cd939e1efa03ecb6d169220bc4fd896b05ee2d5c71b953b00fa2dd4382848f0fca4c6a03ec82f13f625acaed87b7072e27fc45789f31a422e9c48c89f518d626d4529884b0e2a16dc263852d09ce15c42138f1b05e60cbc03e8fad07cd16de9ab8a53109613bc059840f0c9a18ec58983f102e25964009456f84de10922acceb70c561664147864b0a0605c403b42e58fae1f5429282e48aab0be404385268a4b193400945198a4e139c3c384ff8ea61fd2277c61d05ca4d5c15542e58fae1f54009817705ca140c3b7939289ab021c23944c78b023f52239c56d09ce1fda207cba50d5d0aae30e82ab0a06142c9c8807703ae05c477042ab980e0aaa1f9c79d0a1218741bc863d0a064e421f7c62b0c3a1664147864b0a0605c49c8938480fb208419783390a3a01f21e8ceb3066e0c644dc91b1049e10b42b4859f01ae0c8a1bcc61d10cd0cce34681b31b950c7632c89208583507c867428f8c56187411cc5990c9108be007831e841b3adc277823d22b9075e04684d4839f1d0471885c30901052e19883d10295072e3e987790c421b3487087410471069e2ac942483471d04339414f8666053a0a2c1612aad040e20290ec81ef07dc14d800b06f60c644e681890fde146c3c940e596a22dbc2348c2d1da2131a065d1b917d61ffa048c1030d2501ae10c83fc807b140c00080338d7e05dc3e24023807a22040198fdd004500ce2c885f90d3e1772011c03d110219ec7ac921306e2008c3068033028a175400e8473223615bc03b850d03461b7435292451745008e01e88810cf6483c90983710046125c2c3808f174a1e745de87a3083a068c051828f080618441bc40238cf600f490787811102008c03f9213011e2e943ce8bbd0f46069c0d192df105e0a3c4fa89f30c222e9c2fe831d0dca2fcc22885d30afa25da01ec67b00d6184401e8091111a15e437181eb19c62182048c005007a01ac30880230cf62c4c5bd832f01962db441789f5012208bc106938508a23e8a065c61128e611dc2db8cad039d024633d8bb3019e03dc9c283c5208d00f67ee803d000901c6854877c807b01ac30880230cf600f483183c500e24b7c5898b7b208e033c2e7867708a2032a038c79d20c6008c038939108f2073c589403d80d604ac01185a5105e27cc4ff8ba7115e2c4c197803d1eda2c9c6c483c71b0e411c0c595cd11b2039201ec6110cf600f49c28ba5078a411c06785cf0baa354c07940718b96201423c8703272501ae33d806b0c1a01c44468579227a1b8c0d1910a80e30014035860d004619ec04890cb019e01c496f82c116250246035860d004619ec41889f3174e2c4c5bd817f00e2173c2ea8451041901c68358071034e0fbc92d803280e34e147708071006501ae7ee80050cf602440358591219617e42e581cb20c61e7493e8479034e01dc168877d21b614320e5c5910b96008c0e581a70d6a11f49f38eb8839716442e588672472110c0eb406b8122008c33d883113ea27cc4fe8ce9174e348467084bf0396418c1e28b1315ca2ce45ab84ff223e0444197851107024484186806b06f5072e011883113fa338425f89f31a422e9c4fa8ce9136a02440e58b1316da2b945bd8b5702fe13fc4878ceb0a220444204939105f2364c28782a28397008c048867b270a219c0c08781106227f467084bf13e634845d389fb17d224644f089f519d226d45898b6d15ca2ce45bd8b5709fe072c487850519d6144420483ff0ae215ac8a942c19a0a2c9a048c0230cf6024441889f3174e0fcc160906287e7008c048883113e62e9c1f982c1858205fa1f9c023012220c44f98ba70cf621949c2817f0b2615540b890a927f6192a160c5930cf64e442928bf72236428c00040918b2619ec865862b20d6192a011c09121d61a0c01182c109720fcc37b840e87e7024487586830de6)) (q (ReplayFast.packedGroup 6 0x1e043c38087022a150c248812d034223ac1a88b1302ca08648da85ad0c5d07c603380231692060432c8ba51b6204b40708b1283b700145ab8b49105a27fc45789f31a4227d417b8d7b03b5034606883330859076e6908ba718d626d452981db16ea1b943dd817b9a420014529937d2392008419c860716260ebc296817a83b70e5c425871500ce14b42638571062210241798f1b084e0634919882107ce074e16383848387146c27f41c186460be4153808708c64b2a0cec51f0a4236ea0bdc3ed0c3a0f5c0bd93850ee205c4889417b87da0d0430e83d7270a1e940b882ab2be63cac31d801281871e143c3841b047e208c6b84097893e180414a8c310e9a1a84a1f863517f205ec1a480c30606025c1e1413392f2135202ec05d000904b61a083ed025904be14c8724825b343c75b8101855a0ba2059c8270265026635e873080fb0d041f68d3b042a42ec15a93b680cf187427782e50c9a18ec9ab840f00260fc40b882b32be61dfc285834880bb008c5a4882f13ea33a403e805d0132040405980671eda0f143ce8b4907e60fb49c88581162654dc572812d28ee3f4a096c605296211bc3bb95132aca49b4775943f0ac217d2033c4011eda008c5a480b30f3a0fcc8c683ed0b0250fc589953715ca181439b88272176019c1608e0900260e4402a81548203017403e879d16f62ce441789fb123227844fa8ce908a23f4c385820f020210949bd823b1d6e2c4c83183c51c0d040610784510e161d0457e8319250609dc13e8ae5049212ec30281010d8e02b68d48f73219d026602e807d0f3a1bc40118b4916f62ce441789ff115e27cc5d389fb13c227d44a28ce914a6212c04c80b3078a3ebc57e80ad16ea04bc593819d0b02321c0968b1317ca360c0a2937101b23b4468380f6825b033c1e290eb047609d494e9131085204b4572419d8f3a008c30e8599051e18ac176864b29620674a2f412f80462d2441789ff115e02cc1e2879d13e62e9c52983f30bba0fb42c08123162654dc2138429062e0b3447e95cd1b1102b65a4882f13fe22bc05983c51f5e2bf40568741293102ce3ce906306f2194c94940ad8f3a2d2441789ff115e27d463583f3231a16042dc865320c6343c1e28b131f5e441457e8ae5283e1d042d9409980fa1e745bd8b3908a23f4c385820f0132109411d937b16263adc9549062813311447e9820f00462d2422e879d0de220bc4ff88af13f624644f089f518d6294c42580991c622c9c57e83191f5e09f40c683c9097613b43fb405d80fa008c5a48b7b167220bc4ff88af13e634844fd896b13ea31ac52982f716ae02cc5ba855b24c2123c0e08e4500ba02b475485b92a7612f4261812f0ca615a483184e7078a074a056c05d00462d245ab8b3916f620bc4f98d2100fa02cc5ba89fb17d2294c2298f6d0af60fca02ecb5700462d245bd8b39105e27d463589fb12d601f40598b75091e39144f98d2124c2156c0e082f70f3a27fc4578be914a6017422894b11d5216e4a9d84bd09861ddc056812f0ca615a43db906309ce328cabd83c50dda10ac1b281da80bb2d5c0118b4916f62ce441789f518d627ec4b5807d01662dd42478e4513e63484930855b03821e744ff88af19d2294c7e9870b041e109411d937b16263adc02e8d8320c62c9c1e283f305fe109a059c0b31eda2d5c0118b49167220bc4f98d210166034417b879d13fe22bc4fa8c6b14a60fcc09181c30b7254ec32990631a1e0f145898cb90a22139c0e9c42f03ca23dc20482f883872d5c0118b49167220bc4f98d2101a21c543ce89fb123227842288fd31c62083c57e8511063209dc13e82f1097615c43fa40b396ae008c5a4882f13fe22bc0599499164e1d0457e8faf20f60f140e18b1281672d5c01182f716922ce441789ff115e27ec48c89e113ea31ac52983f3024602642dc953b0ca6418c1e289bb084e144419984e681331e740118b4908a23f4c718820f15fa0c647d7827d078a12ec831820d0d8d01f603e8f6d00fa2c9c01180c916da2d245bd8b39105e27ec5f4896b13ea26d44f98a5301662dd438286e5253e044c5ab831519fa026424481f103a61e0441789f314a60bb42718b1300ba021a18ac82f13ea26d44fd896b17d2044c5ab87810dca27fc45789f314a61f9c1fb95e509122c4c17681d38b0254ec0e9808685db187414785032b4d044e3728d7c816701f4593802301922db45a48b7b16721c540598113105e27fc45789f3174e27ec4f089f518d6294c19b8eb305da131c2c083d1229e54ec0ef8b9101621b9c2268671010e476a176c82f13e62e9c94e81071d660cdc4fd896b13ea2514529861d0b3218ac32585f70be205642428605073e0e9498d930515ca167c1768569021a0c8a089c07d164e008c5b68b4916f62ce441789f3174e27ec4b589f5136a294caed87b70e2a0cdc759929d1e3609243df85710e7227440898485071a0fda059cb27004603245b68b4916f62ce441789f518d6294c42582f716ae3aa418a80b285ff144427340b3aa7620bc4ff88af13e62e9c4fd89e113ea31ac19b8da501620c9405984c70a22139c0ef85272bca1e1c12540b3aa7620bc4fa8c6b01662e4417f844d11ad0c5659c8b6d169220bc5ab8715164e27cc5d389fb12d6576c08cc3371e360c942b8407d804603245b68b4916f62ce441789f518d6) (ReplayFast.packedGroup 6 0xb4409e408f811e20c44f98ba713f627844fa8c6b0b821994293408f833a13b41ec8f1e809b243c41889f518d6026c4da808f22662e4419a85630099032e76887fb12ed023e410883113ea33a463584c7239e44cc373808b8b3609cc1ad4023805a0dc4011808b092a16041fd84c503e201fc1978011011e33b425b841d0146032c37288d311aa100c1e389b31256251c1ac8e95073a3fcc06c904109a2247c04340e584420f64703408b847e07c4016807f11020dc40118011106627d44fd89f313fe26d4674894517d22e9c4578d1b19da4b7c07293a71d4a100417e87b7026225dc2be858101162cfc3a58b40826309145b28b1d17ae341c6c1813120b90916372824516dd039641989f5136a346c4f98d21174e0bdc07289ff115e27cc6908ba713ea25144bb847f048a2d946fc8c2d0ae9091637486e70dca2c7c1e3840303563aca11fc08f005904cea2e9409003a1432056c7d30c424cb43bc820714524c6422494b1015a4382031c6e502664b2c37f87870292157403189b88267116c2b18351062e0f240da8132842b27fc45789f31a422e9c4fd8be912d627844fa8c6b136a160429685c10a4e139c3fb820d0ae2044c0b2420d88123c6c410824483e300b4440900883570cdc08191b1073e058c33841878b0231ac4ae85b10eae443a0c2c79d10c230e40d587790eee0b445fb807682f700a4012802724ea289a0b3c565144d04b66628a3682370cc41e391071b05046622d856306ca12ac32c84d9221d026e2c086592829017602390ae805b001402e802301361eb4096811b005a2d245ba8b1316da1604197949a805b1eb43cb888d24aa30e4430802d1d72046475b413d8efa143416d9446825b01743cb87c10ef200b64468ce5005a227208dc88d0c3a166431582de8137017444687970f5a026c92a8c3910c23ae475b861d05a2046616d90db0efa511c286409b80ba1eb4011809b106227d44f989ff136a31ac6748ba71a4222bc08c8f6d25be2d245b682f716ae2dd45898d070dca0c940c381f08233495402e409b80ba1eb404d883113ea33a40208b6d164e3e7c589409b8f821e5c446918d05ae3adc43493910aee20343a38328812f563c325405f82ee1934325405d800a025c09e805f00ba3db404d811925be046c5ba905515f9046e08c805d00be1e743ac817b203a0f1410792171625046602e805f027a025c04d811b0eb2027e41789f3174e3c0a04dc79d0c02419439f849f01361f5480e863500ce11d4286904e812f04f402f805d0f3a025c096811925a20bf40b383f30f3a18040c290631dda3adc34090bb013d06169c883f108ea0c3c00c8e0882f7219c4d6870c8263058c14d40d18632018c0bd80d11b7e26e428d81c3253615b420282ee80c71eec41889f31a4230b44ff88af13f624644f089f518d60c640bd80d105f223dc4bc818500c60f24239842f0592079413e915702621c7493f4185854605240ce8e8882cf1e743ac8ed30ee505268f58752827b001402f805d027a20c44fa89f319d22e9c0a4873f0eb23c0a0a4cb27023640747fd8b12827b017c3ce86f100ba12cc011884b07e604b404b8b7516922dec5ab8b13105a0cbc4fa89fb13e631ac67489e1174e34847f983250ffe30b417c8979139204643db8527033a1e4c2b682c482331e749ab87791d6e154c22f906281870cbc8e48ed10dda0d9408a815c812f017c3ce812d00ba1cfc647901d08ea11ac9c8877306922864174405f80be0012033c5990c5617ba02fc05f164e2db40118b4900ba019c41789f3174e27ec5f489f50c020cdc94e8eb3020e092404b80c316ea1b9467e84850bea4c2c31540c399b201f43eb943e812f01740338023105e27cc5d3805f164e3acc124929d16da2d2430087b700fa2dd43728107164e0cdc4fa89770afa160431585f080fb127c39c405f96da01f45ba86e500ce0fbc0118b49105e27ec5f48b7b012e15146f58ef115fa27ec4f089f5136a017c372858114a631ac4bb8021065a0cbc2cb83b916262b941f6814923fd025e5b6805d00ce008c5bd807d16ea2d241f785d7096620bc4fd8be923721b942c08a5313fe22bc4fa897700420cb419783391626025c20580c315fa0c640b381b30859030e1f689fd19c227d44da81491cee0db40678387026a2b9204bc7b90b0227ec4f089f512ba31ac4da8189012205941bd865908b618c40c285b480fb2db40118b4914a60174033882f13f624644f089f519d231ac5bd849f00fa025c5898afd043e455c12487390f6e04f46df898701862b92033c067000a008c5b68b7b16ae2d2441689ff115e27cc6908ba713ea31ac17b8119010217043c3878503e32c9c0028a531eda47a419b81a126f904665b68067023200140118b7b16ae2d2441689ff115e27cc5d389fb13c227d4635805d09662c9c0028a531eda47a419b832503b714643c28526823300140118b7b16ae2d2441689ff115e27cc6908ba713ea31ac4da82f71af604620bdc3cb085e062c0c78dd682cb0be40e0806302650466593800514a63db48f4833702320c9478d87690381019e0118b7b16da076c0028b57169220b44f989fb17d227d417b806716ea1b948dc817a80cf0e5c002802316f62d2441689f31a422e9c4fd89e113ea25746748c6b136a294c02e84b300ce14b426381f10a321a2c2e0920b192e))) (q (q (ReplayFast.packedGroup 6 0xa9c5cf94650a7a27cc5d38ce9009a16442fc8c9d0d3e17bc08389a3090a0e0495688bb04a60c220ccc01102dd06162c9860f0c9105be0358b6c82a325dc61a8037029d00f63338799007901ae085804d0b4a0a3c1b8807f02de071c41789f5136a32946748d1b043e30dc0a89135173e1e3415782db16a217e40cc806b0309087e011804d02160a3c03f816f105e27cc5d389fb17d2087c34f85910bf232742f78107090a33f405484011b11087e011882f13ea1b941b8821f16a906160c28783069d071e008828e82df008c5b98011038d0546372882f13ea329489a89b50f06386c1a78cc910a2147410c819502de0542147c2c5021601342d282d10dca20bc4fa89b5194a33a468d82c916262e7c6b7878d051e2e241c5428f905e27d46528b9f0f1a1b944da82c919d230dc15782db16ae17e40cc8219051d0b6e41789f50dca087a168c10b16e90b263c78851058e1bf2147c3fd051d071ea188b6e819b0f84066410b8046071c5b5810b00fe5194164883100462daca3287d300fe01344fa89f3194a000c5d38851163a1e044c081250336463487083c11452100412489a306f90b26011801116ce2dac579882f003627d44ff8b1d194a22bc4288faf0f0210040e6d18d0781071e085807f038e50c40e641258e9a0494209832a851728a4a87824918f239f20e6c023038e20bc4f98ba713f62464085807f009a07343e98275051603b464e819b020e52cc6c440ed804612143e989f31a422e9c4fa894500fe0dc45aa90e10b0e1dfc78985e105421a240838ef708020b245928f750766301c1db9325094603cc07642c98662312a145c7d30e9a0cac200832f1a5909d6514950f0492521c1e041cd80461f8c03f8afb238e1f4c0e69157049228a439883db093212741a4826d9eea088614583c0838f071c08582210099097634f8bba844301fc1b8882f13ea3294674800300222c843e9819b07ba2e7c5a8923b043f161c14741c78046042c0088b788217008c589810b170250c45b641b98f12196c705410b96f60104085417b8d0e09b2085c02302f62c4c026810b16d62d9c8ac802316d61e0430781b900362c72085c02302f62c4c02685a5038e2de45238af7105e087c1ee8acb13ea32a43c7878d19d2042a0e3c17b038d073601181cc838f2c4c0e39159009a183c2d287810f1e1e340dc92f725be32a482382bf004a0e2a0e3c023009a183c2c98b1315f6471c41781cd13ea08842ec8aaf04e220841e28451038e06e40678e970baa05c40d686c30c9508860118b13039a0134307878103731f0434386b7231a370429281d68217042c1c5417b82f601045bd41938b2217e43a386350f8235146dc8e3b27a650fc97c85f082f72db40118b13009a2e0457e8acb00462e0457e882f13ea329489a8a53136a47ec61b82af19d2087c1ee819924760d5c37f814f08aa183459c410b832606541af40e190a20654ad085bb1d11032625d90a681271f042bc87450125022e0ca86fd0a3a0b1c1c5404d819201341fd808b000a12dc01184b1092a0dc432b841d0dca1e0c22b9289109e282c4db89831992042c01184b106e23a0424a408b8046013425883fb08ae032425b8783092a08841b88657109e282c0458a0512b228344f0893b125e260c4db85810e2a131489b817b1216133431b81b9065e476c07080d90d8a097422686e71d6648cc1518365061a23bc27a4221809a00120bdc3a102f6198407082c10b6a0cd422d837a82f71f84153845908c603642da408b87c608848a140598b02032a026c023019201345818b3f168e50c45a1404d809a2c240118b6b04fe0d1a026c0c900b20dc403f827f00460dc42c08b79105e27d44da8ce90099016658982c5106227d46358ce9194a44d402c89b502f609d202cc821103e1ba437380590115032600880c900090b061f2866101c24812064c0c900222d2215fc3e5209232a2064c01101910aae32b830102cd0a76329864b006705c474b8032819303245b640978b3218ac3008579012e1b6a064c0c916260b145298b750dca09d641689f50b5609d2147c32f12ed09d641689f5194a44d44da8bad2b260a8c1cd8b91066a158caf38c5a82cf0aac41640c9802200140088b49162609d409587e302ce181414e82c9106627d4147800301922c7415f82c081932c4c13a8167053a0b2441989f5051e33a463589b501922ce457e821f1d8e305c807884d227d0a3e0118ce918d626d45b58b37270216ac14742c98f821d1c6dc8e3b0b650a3e0118afb238e29347638c17201e292489f85210596166a0b3cb6d058a2c4c0b3883113ea27cc6358ca5174e348489a8a5716ae0bdc02c86cf051d0b160118b80858318ac2cc8736857f20c40b382ab800e27d214ec9870e8a40943e681c484eb004413a42998c92142c0eb42958a16119213ac00516922db45898ae500822bf413a882e851f06848e44275924a0c1a139c9f3174e27ec4f085c10cca1fba122c2450e9a127c328853683f716640fd823e848b1664618829d024a44a497c850b03f108fe336864b02ee004a0f8c38d0df502e619b858102c6042406980b8830b2c345b7832f1f1904f62c08f2882630a9c15f830d0646241c1be824f0449026e2018d87084e079418b84ea805b0fd43bc402383e200b401183711102253461c8eb90f3a06149078e210fb2) (ReplayFast.packedGroup 6 0x270c46a89e1255a39743ff86cf0dd61bb4107809b0936123c2af8049037e0c7c34b8905076a2a9c112871910bd012624d820f07f6107425b82ed0f021e243c5871101620354228890726aa15a445c80490981026e367832f0ffe131417684770e1e1c443ac87810992285c1da87b9063d01be00a80f1006a0bb404184b7083a0cbc1b88025092e161c01383fb099a13148588b9f1ade30dc3c08789055e0a8c482806f0936123c04d86eb0dda0d9408a80b11c0e24ac5d38d2107621a2c2f240b1841e08942b7870c8137235495f8953031d01be00a80f106e20bb401a80831ade12dc20e832f092e161c01383fb173e194c3c0806f08ee183467f80e91a06154c270927d01e609a4146877d1eea143419883ba80df0054078803505da020c25b841d065e0dc424b858709e2028c1378003080624e47e78bdb1b121b3c08a806f141624bc46a829b255901be0788035002a0bb40018951010612dc26684c506e22e7c61b87890135009e37290ee804b03c401283ed01e200d400a82ed0146000c49c951b020e3272012c0f1006a0054197841d010612dc17684cd098a0dc41fd8c9d0dca1e0c5d081071416283449d89c3228623544f08d890432163c2c686cb06f60c3200ac0f1006a0dc400a802505e20b4416f882d0b020cbc4fa89f3174e34843ff8027038e30b419280c3063d009e078806b004a0b4404182db06e2005416f8581006a20b401f86f1065e27d47688977004e0f1c08586b1078a1a6403781230caa0a3c6b8860105ca0764353406f804a03c401a808300d61bc416882db002a0b7c19783710b0220b44fa8ed112ee009c1e3810b07b21bb46748ff313f6278417884ed0b360abc6898905044a41546df84010571009e376882d13f6278419782f1242e08a482380d906f603dc0c486ac804b0054078803506e2009414e401580d603c401a83710106005417882d105b620b41978027038e161c1cd803f07020a3c4d7814e804f0054078803500d6009c1e383ed0215009e0788035065e411c00a82d101e200d4197882d13e62e9c3ff837113ea3b444a28ce905e201ac1f6810b070a0bcc08d80b104b20ef200ac0f1006a0094197815107ba01ac1b88083105e06e465492172ade0afc4fa8653041e033c6528b9f219200543c08b4f18561c342b78026804b0544078803507ba01ac3788371105a06e465489f513f627fc32e8ca519d227845f488af21622e7c01282a7031e23e41978ed106ae01bc18c8589085e06d488f81e480df0c24037415181e200d4041832f148e0f7403586f106e220bc65482bf13ea196c6528b9f02a217221f6c5910d3e12821f2c65b0cba0a8c255893687c71b948cd961a81e30014041806b0de20b145898b7516f6294c41683dd065e27d44fd89f313fe08a46549217057e32944f08be9174e22bc8588b9f0ffe1e240c782af054e3bc44828323044a094c07889b8831f22b429e818f054d0f5e2c98828877f3bc41df43d181e622c21e1c6170f3e140c284863c877f02f439243b7abe60d521d9c5990c56112c2b9867e875b4fa42d043a18e820a14a0f85b2848f1cfc1239065093e18246af87dd18f2264a1c0c25313ea27cc1268977174e1ee43098380873730ac34a883285871e2c3f782c310a10e3634681171f0d009e90b830910a1009601280271a250d5602f862300250ae677a803f0d6231e20b4c2591de20e04086818882a30f8c8569216810700440414085994a3edc1cd8b0281070e3404183a10082020e0028169071a0ae404282c516261bc43f18b7514a62d5c59c83dd0b0e123c4198ca91e5a27d44fd89f30cb619746528ce917d234846168d730d1a0d5418f832301060a9c4eb84e502a10d5665a84e50b9102160b4838d16260214162827f84fe2d2215cc1690bae0b1458983dd105e32a44fa86530cae33a45a485f928a2033c1aa429d85a209fc5a041fd83fa011c12890af0e49075e0b186028037006c162419f818a2d220b4c005075a067c1c68b49058a294c58983dd053a2d5c26988311c2e3cb44ff86530cc222bc3c086f10fc6142431e91cb0b92140c285801305724a6c3268077080205a40eb429d9902166431582c51626329414e8d6e875b0b14002801b1625067e002838d058a2c4c41789f500062c9c307859300be1e543e286b7033d006e00d8b268743047450c8fea87370b7c0018b16871b00440358004837b06f431640238046129205dc02301750e1601194b282fb008c0be437d80460eb21bcc0232c8d0d7e0118abe86b7008c1fc40a9804602a21acc0230cd50d560119350869f008c9c043498046536219ac02309f10cce0118cb08663008c5ff432b8046176a194c02315050c560118d62861f008c407430780460efa181c02309f90bfe011949085e7008c92042f18046293a177c023099d0bb601184b085cb008c57142df80462d1a16dc02316f10b460118b72851f008c59b41c780462d520ccc0230f6905be0118b6a829f008c57d410b80462c92065c78f0a9901ae011810b00d628fc5b58b0916ca06645b3882d13ea27ec4ff8ca519d22fa445790b102de0dc40dc8c37055e0b3415388fd28ca2e7c29e81c7169a161cabd814f17220d5c0658309223e0c6410fc1b50f65071e011810b00d62d945b5819916ce20b44ff88af161227d465290b1147e05bc1b881b9186e)) (q (ReplayFast.packedGroup 6 0x4c3c2ae40f19982000a076ce4b16410396001847701f2185484485d501e6190492b834281bf291c0b38b4281b3004400d40d5866e3e141bf810d04f1031657680c515d1027e2478c2d013d030eaa78aec816350b4001409f99d607f204dcb19162a161c20f401b858a527c001801b16ea2c9c7b6833720aa234457e409791a2000a035c0030b2217e43d38a5f010a01ac212408f8b820522042c00308f201d43cf80850c820032042c00310221c44041c23b084901fe0968a3280d7000c23b85c502521dec321401b858a006c5ba8a5316ae2c9c5b686e5105e392c4fa89fb13e626d46528be91a421474b0d91d1059201ac17b8b4903be198461a80cb0546274401b84e280d72db45ba882f13ea26d43728ca505922c9cb0d8e4b0a3a27cc69089fb17d2006c5ab8a5300d6005c2c38c2d0cba275c4bb81df006e0a8c037c33f06a101ae00189f3174e194c2c98053aa8e05fa026c0030c1a01ea00dcb6d058a3db400d8b7516922c9c37283cd066e19d441789f513e627fc49689b5194a25140108ba7115e0b241ce839f02ea3e1200dc09f00360b1201ac003046e08b49a086f8803716442fc8b2700360054137882f13ea27cc4da8ca5128a2dd45b686e505920f3465b86530cba196c2e584510dfe157419e81df03e618a41d1401b800616442fc860f0b961144aa3862b105e27d44da8b75068e4b2c3c1818516f6025c8544015869a000e041801b096e0bb42668457098a00141b8832f00060e5c01a84950b023edc32b82c1141628145088e9d1c5224ec4ac88af01be036400a84970d9e01342648319085e079447b88fb11d61d5c1a9404d80360bb40028371006a12542668457065e005433a84971f6e282c4c1865704de013421c8dba809b006c22b832f05da13340028371006a125432b8e29002a19d40fb8fb7141624ec24b86cf1d3a036406f8a11115e0b0402686f1098a0dec1a888f9120207946c68224802b006c01a849508ae020c176800506e2195c74e80df087e033c2668fb7142222bc001804d096e005434f82470c0a2eac1d084c90722015418c81e702ad00d60018015009a1bc400d8457065e00141b88083096e0bb426684c502b6126c02984970b0e01ac2648319006a2e7c7a28a1714162834508892f127623544f088af255a342436781f71d1210bc2a0856b031604c201ac01500360014026800300a6056c01a406b8036013400a815b0006115c19782ed099a1d040e785c30f0212047a28bd1086d014e2c885f90d3e1cda001c04d0de2006c00a800506e2020c25b845705da1c540518003080624e44a8907b00a6125432b8d01288a0af49194053802a013400d80a308ae0bb40018951010612dc201907b09921d0449c815b00a6125c0d18da51d66026c21f4053809a00540ad801b000a10643a08c9d0bf216f42ff863500260e4c029881d25f1013600d8457065e00540028371010612dc17684cd009a0fec3c1863717423d142648a0b1422033c497893b115e4ab410c806f014601fc24b858711aa1f4c092835f0dce090c035887b08023dd42138d890a720c4434b407f803601bc0518457010612dc17683fb0c6e13240268005002a164464e825d0bf21a7c2de819b277e17bc08f87290e5a0e4c393406f803600141b882ed010612dc1fd87830c7e058c22b8ba1141624bc50888af1b0e052c2668103140a250c0a2840301ca24ec4db832f1e8a18dc00a871508b223e448581e50b165562035c6c10d76175200dc01b00fe2c4a00dc01b010a0b7c041806f038e20c44fa8ce9065e3fcc4f98ba70d9e31ac1a482db05e201ac37880150e2a023a037c01b010a0b7c1628371065e01ac378882f13ea27ec4f98ce913c22e9c7f980b1051e048c0378d0905e20a9c4e8826f01060b6c00a871509da476c1948e890a821efa037c01b058a20bc4f98ba700d6053c037801508321f4c13a866917c64f4a037c9f3174e27d44a28ce900360cbc03586f1002a1c54085838505e60f1c03740b180360b1400a942100d5021600d8085038e01ac00a815b01060b6c41789f3174e0b141b885870d9e0cbc4fd89e10e2a072c076878104ea17043328328810b0214035801b07da0b12042c01b065e020c16d806b002a20bc4ff88af13e62e9c4fa894519d21bc438a810b070a0bcc1e391b100df461c6c1401b80de0f740358015105e27d46528b9f0f02006c1b88085004b1f4c310918d0049006e041882f13ea32945cf878119d20f74654865300de0054177801b169209fc197817b0d0e537432681e90c7a40d4ac386de80df02c400a806f00d6056c41789f5194a00d45cf40b1816201bc035801502b616941ee86f114a62d5c417832f19520afc90b89f3045237dc7968ba70f120e2c615851103ee04c2058c06f00d600540ad83dd01062dec01a8f2c813709241e893f109061a8c9a0406f8b220f742fc832f19523a44823404988462c9a01ac7810395009e1428244804b0f046e081a71ee9005604180f106e200d400a82ed098a133425b841d065e009402684950de22e1432b8675141628345088e9d1c521bac376893b13c222bc06c835106f6240401386ed00de08942f38049142d01be984885f00931ee418640278f121e2c2cd402581e200d400a832f083a020c25b84c505da0dc401284970b0e009c1fd806f14162834497893b12d2) (ReplayFast.packedGroup 6 0x9c02187c10b32014cb1682950d65014e04d80028087000c41789f3174e006c1b885930086183c029409b8d6e1aca021c0030b321f047a9868527de2ed42858747040e300a013c01b0086009c01cc00306e21cfc3e985571e5e4c64397901f093a126415b40278036010c0ad8027007204f441889f5194a20244278781191e114404d40398006006c021873f093e419439a87d7050200e405b8c631dfe261c1ca403980064194140849f0e7e31bc5c5846b29c1009e001801b00861cfc2ab8f6d004e20c405b89f513e632945d380c50f0200e2062c0030036010c39f8c8f0e1a11d4235823500ee02347b380fd24de2c9c0838daa804f000c00d8043004e28c4101402780061cfc13180271865010e06283710086006c03e80d5106227d46358ca500fe586432b92b881ab000c062801b0fa6010c05c882f13ea32944a296190ca6013400e91a901a221441e284db129608c43bc877f0a520662068c78125aa21343bc840305420cdc1ce407d8fa60dc424f8f0500fa0c84103869f0ef23bdc2948132818b010c024c40d105e27d44da8b7b0f060a0c02440b980061d343e98d811c76126434240438022006c021883113e62e9c7b68745236e29dc9d14043800602e400d8745010602dc02185790c361e0409080031d2e03d40f587950f02105c00d866f0c3e193431d86e310160c2c16e80c3a3023cb205cc01b0106024a05acc0d0005026e41889f518d632942d795c08107010400d40558cae3242021c01b0086015404987c10af21d143068e7b0f3231242d4850d27610156001860d0b261e9c74b80928087006c00185790e8a183473d91a90f8238ec026804326820b546db8e5a80734744593401b80aa00e4172801b038e0e9c085406389260ebc14f8ed680b320cc4fa89f301ee25da00dc05500720b9406c82db05a2042c178801b06e2018c147883513ea27ec4f989ff13c22e9c457811b05be048c0418385066e02e4768805901aa0abc94d81be80c7000c02a810b0036018c16f80c306061d6401f914c8107057c32c83cb032d018e64e81071b3500e606c805505b60b4408582f100360dc404d81c7007204b414740398006015404d81c701b2006c168810b05b60bc41b884b300720b7c18389f513f627cc4ff89b518d625744f08d21115e30b4031816f146203440a74063802a348461685870dca1d540ef937d067e018c03083cb2a76040c08c40398006015401c80828137000c06c801b00aa042c34f8605013602d416f882d13e62e9c0618303253a0e1c08391d50be2560491182ff2555030e1b8858102f902d600186050d3e03e464e940d04162e3410084430cf246a4775847d027236dc2128e848137000c302801b0d3e0154168810b06e22a5c19b808305be20b4181858113ea28c44bb86e502dd020e00181390605015600180d900360dc402a809b016a20bc4fa8c6b194a030c17b80830189030e00180c301b220bc4fe8ce100aa12fc00d837101da06e44fa8ca50136031432b85811f6e371c18795c3109e0f1406780dd01a60b2c10d82af1bc60162062c0d900aa006c1b892db01d9020e32b85af109e11443c0871101061c2a061c0d900360dc402a812b01be06e441789f512ba329463580c30cae16043b080151f6e195c42782cb0b022a6c6e382cd00ca23744ba821701c5030e00d837101b2015409592db01bd02d606c809b00aa006c1b880c301da031417b883113ea31ac652895d00fe043c32b8dc70b5e3edc8f0830f2b86213c06e80d308a21e0416582cd055e32fc478805909e63ff41cc80b4821f015406280d9018620c44fa8c6b00fe27fc45789f31a4227ec4f08ca500360dc407684b316822c5c59d8ad5079a043c6fb91d1196e06e4616818f0cba139c0e140c58006006c1b880d900aa03b404d869f0c022a5c062875925b6195c6418003034a213a062c00300361a7c04d805506e2031441689f513f627fc65289e1115e047c32b85811f6e0f144148dc90435047e08f801b06e206e402a8b4114662c5c8e883cd0632392c1ea818f085e194c23389b8823f015406c801b06e203b65a1865701d9030e001809b146204ac259805500360dc441689f5194a047c1ae80c31681047e06c811f105a27ec48c89f5194a015458f8a2b162e2ba454d91e11bc2094c3d880a5854e029208fcb6f164211a48338af681ef2e9c690815c8137015406c801b06e220bc4fa8ca52c32195c58b8b3f2c362d0a02ac0d90036026c07b882f13f627cc4fe8be9174e34846708055023e04342fe84bf084204a2096c337073504a65688b150a0a2c62086c0030bf2218a02ac00301b203dc41789f31a422e9c04d801b06e212342128055291252bc086835b0b0e0cac61081070b2a297a086c0030136123406c806a81ef000c04d84770c1a03dc67f85d50cc6190207bc00323a64d0204dc0d9003620bc4fa89fb13e626d46528be9174e348468d96190ca603dc206810d023e1e0cb0d801b01b2047c1b88b1f15a22c5437283350a0a026c228887f22590436001861101f2551c2ea813b08a252bc3c18bf3065503de00d837101b220bc4fa8ca52c32197432d8653136a27cc5d389fb17d22784259804d03de103408680f7023f2c840a1811b84663272086c003081a12ccb0c865302a652bc07bd61b002a346c58f8b1d25aa1b943658cc90592)))) (q (q (q (ReplayFast.packedGroup 6 0x4561b68002821f0054113410b802a088a083c3750005040e1b7800282030d0400140e3802a038a07ec3e9000503de1f5800281db0dac00140db86d2000a06cc23d0005035e1188002816b08d400140b18476000a049c22d000501f61c3800280d30b14001801b068201a405887e3025602d45298afd167220bc03e81671692030c5ab834501ae2dd203ec069003601f45ba873b012501f6001801b068201a405880b5105e2ce457e8a53068a2d5c00183c3006601f41d940d780061cec606834101f210ec934810481ab000c1a082b08187000c30280f9281a16442f984790e0d02e606180028163000c1c380b0816b01a43f1812b01ca02e405a40bb83ca06dc0d8910e815f005441789f512ba329463588a90256006c1cb85810cae1d849478fb705962a6c2e488010a3e14542da91f9015e3ea205ac01b00d21d44049c0b50003112c0004069858a02ec3f1812b0036024c41789f5136a31ac65280d514a62db457e8b3916922a6c0b395d9000201a430f8b751d2e1f0435540d58006024c00d80f90c220354001834126820fa46db810081ab551c2ea80f32152111c91c926c81a3000c30785932a8d024e3f1812b018a02e400180bb018a186c3f1801b01f2024c41789f513f6294c5b68afd16ea26d4652891917d21b9482b8deb1c32005c2a589d701a219e45e687bd041e4822068c00301f212e42ea8bcd08a212ba049c00301f202ec00d83410e8a03449a08db70125034600180f9068212e49348bcd12961672062c0030036030e01980010c2e112c03ed269055a444a000c003068200cc03e800081770b1400180890fc604ac00d8341027202e652981671691022600d8003068256c4019807d08960006046800106aa140c14340838c5608e203ec00300660ad477092690f321b22029c053148d01a623089b504a61b946288c5d004212241e9405581b6000a017c0031e5a02246d740278b22075200ec1bb0005006e00e810b0036009c1b8805500fa071c034828f005e0b6c41a89f313fe2e9c69088af09160bcc1c28da5253a092417281170106053c18c818d0a69020e0018741265a08ec20c8327052d01f602a86f1004e0dc400e810b05e201a41478337005e0b6c41a89fb13e627fc4f08ba7115e01f40a7808305be048c1798385063246c4127842d031a0f242cf80d7064615a42768e8881070074013883513e62e9c08d810a80fb000c00e80690036009c02a883513e62e9c0858337265a31bc29992ab00f901a600d80550072009a02ac02706e2007408582f100361c540b78337005e0b6c41789f513f627cc4ff894513c22e9c69088af00aa071c2c38c2b03be1b9c1798385253a09240d5811514520f2c2268365090a021c8ed84d91e25015600e8055005e20bc4f98ba70216006c013833700d20f6c3e98d2d080205ca034c01b003a009c017882f00aa0a3c4f98ba702160cdc1798385010605bc16d882f13e62e9c94e8107049227fc45789fb12d627d44a2833706e20bc438a897703be1b9c0d58a2907960f242428c9d260a0b7c1578069229d020e2be807d800648441454055803a05bc01782db105e27fc45789f3174e27d4085801b004e0cdc1b882f10e2a01540e3858712ee01f40a78385253a3ebc18c8117022a0f2c1b1827280fb1f4c3a68d81017234b42428401052202ea02ac01b00fa009a017c011004f0b1400ec01d003600bc1b88027106227d4652808300a9009e6418026816f030c001402780060314017801b003a009c05680431fe21e8407d80b6818b000c00d802f003a009c3c0932d0085015602a884e818703e41a183d0815b000c3a08c6f0476297c23880fb015902de001885126820f141a180f30ba61374082402f805e527a056d1a90185026e473869080cf000c2cc92110c0a019a041c781009302b400140438c421f4c3bc8043040e4384514402f803a006c39d80b5023a407c3a7401d8106012400d87d3005e009c00e83db0e6212b49d8401d805e006c41789f5194a251402487d32c3209bc00e80d123a10076017801b105e27d44da8ca5128a012404d8083003a586432d865d13e634845d389fb13c24b5458c8b1d1bee161c2e0838d07fd026e3e9961901a2585a041c04900361f4c0178027105e27d465296190ca600744a280d101364744041409b86be44ba024c02f009101be00185910bf2082c864837d0b9500be0178011003a009c41789f513f627cc65289451a42294c5938b6d16722d5c72583cd23a2161c3c781df00de1b9c22a8487210e1894220406f8cba196c151806f07c900be008801d004e00bc0cf8083962a2c5c52a8b1c805f006c008801d1eda064c41789f513e627fc6528945174e22bc5298b2716da2bf48e883cd0f1e005c19b8f85124e0e7401791dc80a731841414043800616447a987790d0a081c9f7401d803a0dc4a4f401d86e2006c041882f13ea27cc6528ba700a6026c3c08e9710a20f1400e817f0006209c30f81eb01ea06b41b986471296300a00ec371004e020c41789f50086006c652805301361e0442884171eda0f144f98ba7128a05fc0018e970c3e188cb1681eb01ea06b40ac80b7003a142c16e8c03089e19241b982a1090a1a2419683a50a5d02de74b816b00261f0425480fd04ca0c2c40387328137014c00d8083004e1f043bb877921c20c12029c0030036) (ReplayFast.packedGroup 6 0x22bc4f98d21174e27ec4f08ca5136a0dc4018871501d6019c0298e0b10a247841a3880316ae0bdc33083df00da3a241518d7b041a1732029c0eb002a03445198aed167e20c470589f513f632944f080e0802b00c400d810100fa06d413780d106e2000c02980eb01de0d1c5ab8a5305ee20b470589f513f627cc32f86611e5a37dc2e089b513c22e9c00a82af07fe116c007832481df03441b88b4881d70dc407740538062006c080807d036a019a018c00300a600c409f80eb01be051c5198b3b15da2d0441889f513f632944f0824d04121ee4987414781d6014c73c40eb81d604fe029801b01f2184409f8e0b0ca602dc2ea8479024104fe30880f90062014c034801b0202382c329882f0baa27d44fd8451194a246442883c503ce083c1388b6716ca54e460f8af28063014c00d810104de04e401882270036040409c80eb800604fa018c01b020200c4029c00301d6014c41889f518d6257403f8151027a037c0a387890f1632a4071815e814b2a6c052415f80d203ac0298151028e32a4001883113ea31ac03f80df043227ec48c812b16762d04104815e82a3000c029813f906227d4635807f06e203bc1c78b490a262d5a077c06916f5037e034812b01bd014e075805301aa006a075c0530f02017e00d810100fa06b4075405380ce017c0018069025620bc4fa89fb13e627fc4da891917d22e9c4578053018e1e0c3c59539169a2d945798587041237841298381009609dc19c88b51206043a063c9b500a632945b38af716de2d44063878f0f1a005c54986e504a6275c391854b09261ef400782eb05ea0634157406780d20dc4b25405f800601a400d81010272072402f83710cae0c040338783169a144c5b24067800604ac155405f80d2592a001c01b0c0a054407780670006030c034805f1c1620bc32986570cb619744fa89fb13fe28cc5a18aed194a278445783191b7e3a2442885670a820f7c1538b49061a1a7c12a842c81df006c0a8805f015f09a40b181592175017e001801b02a20404018c03103bd000e00d815101861e04001804900bd000e09f801b02a2030c3028069000610940bf90bb00be06c434f861880bf04ac00d806902a21e0402f80c301be1e2409f882f13ea2574635814719520b2c5a485810ec2038a001c01b02a2030c034878100be04fc0a38ca9078a181408084b3015e1a7c9a285ed01de09ac0cf80b500063f6c07a8a0e815f006c03481510f02017c09580c3027e051c654882f13f624640af858113ea31ac3b082cb015e1e241f082af116e012c5ba8de115f902be0a886f1015d057e1658a3316862bb45a083e10f1202960528de0828f01a409586570cb619744268a3316862bb4417878b063227fc16688af11fa087a09fc01b02a21e04061810100fa03ae05881cb034608440a5405f8c0a04041b8862b05de017c30b844b0242068c06c867d028a3f0409f82a90bea1c4422180ea80bf166431586050202020c325805f0dba1b640b885230aa204840d180770026051c06c82a502ce0b820a8c60500d2006c0a8815f044a07ac1148e0b105e195c4fa89fb14662d0c5a48aed194a2784744869f1b7e15048608bab0f6e12cc02d8be307b60712114c1eb1c16057c0a8822500fa07ac302801b0202195c41789f51692329434f885117560f1402d90bb01260452112c15f02a201a40f582291c1620bc32b822513ea27ec5198b43167e17ac5a08319136a32944f0891917d23a2437d95070d9609ec25d90c0845307ac0af815104de089e705822580d2195c32d865d14662d0c59f85e30bd62d044fa89fb13e636bc4da8ca513c22fa45d382c90d960a9c0b5830d107107ae0a8815f02ab01a40e486570b0204ac06f87830f121e2c51f882f195227d44ae80e2809f01f402780ef1b821f649228f7502aa38220afc01b02ba382c034837105de1664315801b0c0a0404329808300be1b7436c81eb0a461544090807700260a941dd944d0532035e06b82d282bb0dc4080878107660ab407e82e882a3006c08080f902721b5c100867902be05144a5815d02a2074417e8778844701f40da421b8b22058a10bc78102f5064608083d681c704ac6e3819100ca0abc4ba88db042e038a10ccaed15ea144c57742118e2252c4237926d01d501a600880688417124c0074015802a1a72001cf730005080e3208002816702cc00141fd8c72000a0fbc34b000507be1d5800283d31a1400141e798a6000a0efd2230005076600a824a83ab084400141cf896a000a0e5ca31000501ee03d8002820b041400141bb9706000a0dac6b9000506c62198002835b123400141ab8da6000a0d3c531000506961a18002813b027400141a3ac06000a050c0a1000504e609c8002833f086c001413b8276000a0cdc4cb0005065e26f80028327297c00140eb81d6000a0c5d1a9000506163d3800281cf0054073417fa3ee000a0bed113000505d6996800282e70bec001416b802a15720b3c2d50005058e69d800282bf36dc001415d8b8e000a0acd6210005055ead8800282a756040014151946a000a0a5d13100050526aa38002828b2f34001414389b6000a099d43b000504c69578002825b4d7c0014129802a0f9a090d2690005047e9358002823b3f24001411ba29a000a08ccccb0005045e637800281f703ec00140f981f2000a07ac0f50005)) (q (ReplayFast.packedGroup 6 0x24144868b7b00ce2db2016c01b0202164c71192a702f20eda012c023003a09bc044882f1c1627d432d865d136a32945ba8d1b10a20f7c5b68b57055e1b942c3890511110076001801d0f121e2c3c18adb147e2d940118b4d105a27ec4f989ff17d22e9c69088af2c920dc42c38ceb185a01e4088871b0926016419c833b09f60ebc1889148803b000c00e837100222b7c5238b6f16ce1e3c372802316a220b42c389f513f627cc4bb8ca517d22e9c6908c2d19d6005c4eb803702220ce419d81ed0c0d008e10d801a803b592c00a8003105e27d44f989b5174e348468d801d16ea2d5c5728e2d0222161c345868d00b247d419c833b0409007600d859102ae04040118073004a32a41e2801c804b01cc2c887810ca617e400681cf1aa6172a011c07701f6080200ec5f9040200d408a801b0202036c0fe40158112592a001c06900060b6c00d8101002a0094018801d038e00ec4fd89f313c2246469082c500460b441118829029e0ca47448541005a0b7c296857100923fc43cf900d01ea083c0a2402d81f203cc0d280b5024211e404e4023803a00ec4f98d2113f624644f08003038e00c4012801500d20b6c178812b0c4e008c0a78329068a37843dc802d051d00760188025002a000c03482db0036040406182df105e27ec4ff89e1123222bc0228223029e0ca43db82c520ca2f8c14790cf02461a7c05a946110f6129c20087391f5e00741248e54808b006c00a80af0047005400d810100fa04740114025802a000c00d81010f02011401d802505a220a402480f901e6080c2df81d5034900ee0018306804b000c01281c70f02008c0a78031002a01a416d82f1025627ec4f98345049a2464690828f0f761ee46f0802d81ca012c16f88b30a5a0be2012c7810046005400d80c3008a0124057402380be0056001806905b605bc41789f513f627cc4ff89b518d6278448c8d21115e00540a7802d06523a243db85410046071c1628371004a00ec02d82df0eaa14b400e821d05b1016e034800305b600540a7882f13fe22bc0b789f513f6278401683291d12150418c89b50036009401d8faf078a063448c81010b4a079c107827104fa145c064403b8812102c2b84025800601a441789f5136a27cc4ff88af002a053c01682db13f6278474483290f6e150401181c7174e2fa40b782f104a630540368a9319f6084c205833b00c5008e2b3800300d20b6c18c816f0036009416286050d3e21ec20084111eea10b40ee86db00da0b442de805b004642ec18a803a80db280c9658517003900b60018015029e01a441789ff115e27cc5d389fb17d227d40b782db05e2006c3c087850f0e007420082c50812102c0e682d10dca094c0168deb19f6071c3dc8493045e2a4a016c6e5015237aa00ec00300d20b6c18c82f100360e5c7d7818d025100560348003105e27d4635816f05b60bc400d8031005a00740e3806d0b0e0b44162801505be1d54092834f2a76085200ec02d006209bc0348003105e27fc45789fb17d227844f989f502de0b6c178801b0202007416f8581008a028416887d30c0a1a7c34d82ba814326d437286cb182a4b2c469802108b60ce41c4837b120e0c34666810a805b00c403e8003105e27d4635801b0f020114016806d05a2014c8c681250fa6188416f83c106b21de487080cf07520534083406d8062000c0e3858700d220bc4f98d2113f62fa40b782db05e21b948dc841f11a60a3c19c833b01420b7c296804f875e181a016c003008a006c3c0816f009e1b9416887d3005a1882027c78100d2000c4178031008a006c080801d05be160416d816f0f0e1e144fa895d18d627cc178812b0042234c19c81d90cb254ec2d8834f0b461824344804e808b000c1624031800600961b882c4802b006c080813880070054001812b003604040128045027a037c0188e790a9e20bc70581b913ea27ec4f989ff0cba32944f08d21115e21441e283df059a0a9c47e80b7167e077c0368aec816f005401280450062382c32e854f01be06e441789f5194a21441ef82cd11fa0abc4868905054e0a8c4ff88af13e634844fd89e1000604f4095806700db36fc18c8e890a820c3421681e503661a342ef4067905e27d4652885107be27cc5d389fb13c226d45008b9123b611348a28dbc808b009400a800300d2006c08080f9027218444178e0b13ea27ec3298ca5123205242ea885101e611441e281e7016e083c4a5827102fa0eec5b3953915e6512c0e8827d003201142ca4031804a00540018e7916750096018800300361e040338783004a01b441789f5194a2574070854f0092005400d800300621e0c01285870f161e245a4880901c63eda070c0f901a201d406c814481a30404082934103a901b600a801b00d200c43c0964b00a60552012c781169a00945ab40678f02005401880690036037c5bd805382021f4c6e0883c802b00540688371000604ac41889f513f627cc4ff8c6b194a278469088af00fe03ac0298e0b10a2065403391e110062d5c17b83df1b7e0c6416682a71af623f4186842d03ca57340db8ff880cf065457687f107be0e2a029c0eb00a6000c0688015106227d4635807f13fe22bc652801b06e200c409587810f121e2c5a4880315360c641e1817b059a04840d7817711fa04640f28e6880a7000c0688015106227d4635807f13fe) (ReplayFast.packedGroup 6 0xb3c04881c111e219640c340298dca0dc400182e518d6131c2c0801b05e20e5c0d780811ffe49140e3869f10f610043b481e300420ce409481950771008e000801505be160400182e5105a27d463589b502de0bc41a783592a76034c04381f0802b006c0038015004a007600082c4802b00040b78007058a0dc416886e505b6000c172882f13e634844fd8be905e2008c0e3858719d62e448dc83390676013a003c00100220b12000c0150006001c016800106e21c5400e882d006628cc56a8b3f168627d44fd89f31e5a0f841ef81b9136a32944f08919174e0a9c4e8802915da3a246df85410f7e017498740299e5a0f84519837103720f7c1578905054e242c151826f005204f40338b3a8053006c014826f0fa61a7c5f190bb17564f4c500828a805b006c0008007002a00961b8810100a61f4c41e83791e4e066c2098018802b0044000c025005a00540018007004a20b44fa8ca50002006c0808395005e3cb442783c5006e02343ae8102806f194c00d8101006e006c001864b047e192407f918d0a0604b40cc402f802a000c1ca8007003604043c08217231a1a1c0bb802f19520f147e08f2b1dc20ab40468299020607e40d486a8805f1e04329802f0c7a023428181211dc10056012802d0036001c014882d13ea3294080808d002a3cb442783c50ca60a6401bcf2b05020d5415995f30c8a1dfa017c65306a900a6080809304c24e22012c001000e1c54001801b02024a940078029004a20bc7058afd16da294c5728b5716f627d44fd89f30cba196c2c38ca513c224645d38d211e5a1704675803703420e540174037858e0b641614029801e006c08092a50002000c1378025106227d44fd89f31c1626d465289e1174e348432e865b10a22dec1ef8b6d15ca2d5c2c385c119d60ffa012c0012c95003e0c8801a8003003c016800700361f0416b8000801f006c00387c105ae000c0078395006e000c1ca801b02021ddc6e081a7048202fc280811e801f0104003c025001e0dc40038003005220bc4fa89fb13fa26d465289e117d2338468d80331c16214432d865d0cae2d0c56a8b3f16822bb41ef86cb25963a2417382a7055e4c3c25d832311b607840734033803a0722014c0250036003c1b88007000604042d2882d13ea27ec4f989b5194a24645d38d1b0052382c428865b0cba0f1410d802b041e252c1dd803308022b6c5798b65169a094c7af403380060f7c1578961182a3b24259860a805704040a14029800e000c41689f5136a346c4ff88af13e634844fd8be9123200940078371004600a456d8af316ca2d9c5a695391bee06e46758c2d2292590c157825704a2241408791568053001c0078023105a27d44ff88af13e62e9c4fd8be9004a0dc43c180c6804b0044007c029005a00a4001800f15ca001c41789f513f627cc4ff89b513c234844578d1b004a2d5c6758afd16da2dd4b258b7b0632415c6df81b9031245241534025801e001c00d85910bf2061413480250ca601bc02680d7001900a6001800f15ca001c0148b57105a27d44fd89b518d632944f0896b1a3600ac5a4857f2b2a2bf45b68b752c962dec82b8f93011e3a22015c00f105a27d44da8d1b194a16945b68b752c961b94428808b1c1500a600d81010b320ecc315815d01fa0ab4705865305d207ec041802b0531003e0078029018a000c0038b4915fa2db45298b7515ca2d5c32b8d971bae20bc372846308b6037406989f513f627cc1e989b512322fa469086fd24123ffc61680cb064500a60078029005b00745a44029803600cc1d980fd055a05f2007c7e30036000c0038051105e27ec4f9891912d62fa4690800f00522dd41ca80250ca600c401680378f3205ca018c00315fa2b945ab809f167100b6306857900f637043e287c7086100a60808593007a00cc090817d129607f2007c01b000e04042c885f9030a3a5c13480250ca643242e5800f05a60ad48e580ed1f810096003801b0202382c6548781078a3c047e0894b0285003e0e7807b00ee0ab40384007800e0dc4007801d8b02195c00d8397105a32a42dc89f507c20f7c0148c6b194a2574740884f0a3e0194166897511e247e421a83ac801f0074003801106e209bc0018a3315aa2d0c0e48b3f0bd62d0441681b91c3636bc4fa89fb13e619744da8ca517d22e9c16482a702d607d40b44007803a09bc0018025105a27d44f989b518d632945d38d211a36001c5728b57169215fcaca802d0cbe0444283920b2c963cb41ef82af054624141d8800f1402124c5b2402d905a27d4652802c804b00740038b49105e27d465280250cae00b6b25884e8013002427b91f8804b20bc4fa8ca5003604042cc8025109e194c0fd82b30c5607bc14c402582ba006a003c01d0fc6022441789f5136a31ac6528d1b1692195c2c08fb7109e0b2c0038e81213e2a6c069851f0b920ee419c91c2803b00941b88023003a09bc0018011106227ec4f98e0b13c2348432d865d005a2b6c5b38b65169a33ac6fb8627185a590a016c003106227d44da8d1b06e2382c32e865b13e634845d389fb17d2329401686e508fe2b745b78ceb1bee0682016c3711c16197432d8ba700061bf4164816b054e07d4469858715ae2d440b48b4e804b008c00e826f004a2d5c705882f1e5a194c0ca89f5078a26d468d802d0b0e196c1ef82af0546))) (q (q (ReplayFast.packedGroup 6 0x1e243c584c900161254205830d05f20a9c4598a9b0096282c48b8de0801b000c0008005001612543ac80f103761e04228801506e2195c00e400b8022000c000800b09e20354002400b800200440058005016206b421f80e90936043424b800d0146040400781f7022a03ec0c980851fe201dc149822b00a9003600380210002000c20e855f0281002e00080030022001400580d509e1002e00080070042000c3c4878b0f02001420e80b1035a03c420a8711087e126c0c58451002a0dc495284970b0e0444247855f1b1e25944a989910fd61f942b4896b17d228e48a484c30e4a096c02b4005800e00040018021083a0fec00287830dca0dc400684950cae1b14944884f06760ce422d846314162834502800b13862784173895912ea1b2c22284f7002f000c32b8581037a3ff2006c003004200040158101083a0fec3728783000a00b424b801709920c6434782530f6e00c4011820f0286048407e80f70cf200340a4849b09d210fa011c00300421e0c37e8cf904ed005e00080210006001c0028371005a125c2c3841d07f61b943c1826f001210fc08880230936123c2af8e1122fe254c505860706ee4c2400b89b3120e2802011c001005610741fd86e5000a00bc079809305a6092401887b70fb21c847ba89c1194a008a018c01101e60dc47938dc108260de400c819a805f18340808185001a00d407e81fc805b086c015c00100060084003800506e20fec3c1841d014605b4b0d83cd080618fc1f18a0b141a2814a7f89b7138627844a18c150d960e740f98366804f0a9c0e183cf0a7618b2011c0010042000c1fd878310a2213c1e286531dda0132010c011000212da00ecb95213d004600880148037000c1e6840702c20e7a00ac0010009002607c813b027218440a493c50316174491081aa800f0004262400385da000600a80070002006c080800910520dc4001801d0c9e007c7ba8049012a1e7c060812103ed007e3e9810104410056003800100360024009c101105203cc05a80530f3e004c7f84009803e002416d82d100060b9400a882d13e634845d389fb17d227d4003837105be16041788023038e3ffc616811124fe1c6c02c849300420ce413c837b03121c82011c001003e00fc00a8003003602bc014811b02620a240ac401f802a006c00383710002000c0808011105e27d44f989fd13fe31ac5d38ce1115e008c0fb80cf01fe3b8408c84011eea14e4014807f1d022d0456a8b431cca033401381b92612096c00f4029a176058a011c0070022000c41789ff115e27f467089fb17d227d46528001002a0dc400d83c502423edc42988510a1e1e7c5a08a3315aa2d0c32e878b055e063c01480b101e21c4459494b108de009c2c1926d0155005600380010006006c0808011001e07dc07d808503263fc403b80d9055a005417082930055003e09080f7010900260088007858a000c41789fd19c2000400384bf13ea25746528c6b00360e5c00e8ae516ae003c2c380cd00462d2432b8fb71cf23a0484f83df0f02067406984510546060c64788eb1ad214440044023803a2d5c0018ae5003604040ad802316720e5457e80470222005409b80cf03ee03443cf8120801f0004003801d16ae000c572882f13fa338425f89ff115e27cc69089f5194a006c05c800f16f62d2417b904d1bee009c54d91e102220a8c905809a804702b43c08174803b006c0018101219e4a9433483950261001e003882f13e634844fd8be90002000c00d810114a62dd45728b7b003a2d5c41481110afa00b402c85e1241633ac41083390676124c1d782790f761c8200ec82f13ea329463580010006006c080802f003a008c5a4401d800e0bbc0008003003601ac2fc801d016217ec07e87a11fd210542958132805f04041d980fd055a4edc98a402d820202340ac82b504d2097c01681211f8100b63cf86c880532bb40018ad5105e27cc5d389fb17d2541c65e8ef10e4a1bac1b281090e35001e0038003105e27d46528c6b0002006c08080230171009e001801b02020784205813508520f1406781f680473edc1e284d703ed00762c885f9030a009a00ac07501b2047a009c0fb0289001e5a4800700021e5404b87e3105e27cc69089fb17d225ac48c801b1a9e02e40188b74800f2d240008795012e000c00d839504d205642c885f9030a065c02a80d9004d0006011801d003604043e980010a7209b2000c001002a0b7c00e800705b6000c172882d13fe22bc1b8816f13ea31ac2638023003600a401689b505e20e5c00981c7005e1e1c10a402f85b60bc4151812905f2078c17184010781004e3e9801b00060b9417883970d3e2f8c5d58ef70026100409381e31042074c094402980060b941b8802d00360bc41cb8081081628e40f183170251008e0008015003a001c16d800305ca0b7c41689f505a20dc42c0816f0dca2e4401689ff115e27cc69089fb17d225ac4f08c6b136a0bc40118029038e30b408981db0f760592016c5810639008e000816f002a0b7c00e800705b620b44fa89f31a4227fc45782d106e216043728b91005227ec5f489e112ba26d417880230f720ccc62385490a86094c01085970c59008e000801d000e0b6c00a82df105a27ec01785d713ea27844da837102de0bc400d839705f20c8c016802300c212cc0b2402f97d246e40b7402d936a) (ReplayFast.packedGroup 5 0x342c283c5082610443e98371040e099c3bc817d06f20062007c005002a007c006c0030002008405183fb0012554c2644009800a00543e980090e82045c20c8f2f08da38ec1e0844314b204940f4847a8013004400180210002001400a837107f6002401284950b02195c0078005002a0494004c003004200041fd801506e200340518009092a160432b884f141624ec0078005002a1f4c3a68098801300840018001000a0fec00a8009087e586c505893b1b4a125c34f92a50bf202ca007ce83093500360108003000a00043c0878302ea0fea005c715000b000c0008021083a002c24a800d0936005c00a800506e2132432b884f141628344c1891713c2378474484bb213d00160008003000a02c400b800b092a00541b885810cae213c5058983001e040400e807d0296029c0a9401d800600840038001002a0dc40078101002e002c24a8657109e282c4c180050162003424d841d087e157c84f849708a200a40a981bb05120b4a007c0210002000c003841d001a126c00b800b092a195c4278a0d13c2189c0df8a0512861604051816d001e14fc31f801b03fe1bac0eb4017802200840018001083a00340058495000a1e0400b84c9002a109418c825306e21c343858657041e114413b891518d6427a00bc0030002001c0028781083a003424d800b092a02c43888451296200541b886570efa1ddc15087b7001e49b40148497091e427c2a3897f0d16306c6908edb2af604ba007c0010006028c0b683cd080643c465b400d802200040108003000e12cc0058495000a107400684c909e209a41298159002a0dc40148657092e003c4278a0b141a24ec4e189e11d1236fc3138541002e0c7c1da86c504161c8a00bc40b262d003e0088001000e000c010800509e209a40ac80150052125c080800b1c560dc42648319083a12543c0878b0f12003c01182a3002e00742f4897f1226253c74090011bc1005e00080210016125420e87b70f721eec3bb84f305f2005c51c88af133d008e01080010006132418c800b092a2a6c1b09148801f004400080030042001c264841d09e20054002826902b200a43c4878b092e04040058e2b06e21254007801d0bd2281448980a4803b00840008007083a094c18c8409003a24ec4e18deb0e4a0efc38d401d8002000c00380210812002c24a86571336277c50587f51536009a007c0110006000401080070f020014278826902b200a424b81011c56107426482530f6e1ee43dd877709e6003c00e893b138610f41c18821067202f4391401d8002000c0038021002a0dc40058495083a266c18d80170311003e00080070006008420e87bb0f72)) (q (ReplayFast.packedGroup 2 0x17405d400f800a0004001800b0042003400484c9014600541b880390936003c0b6916712a625444aa893b128a278400d8e891b7e15a4332400f800a003400a803900121e040218048801b00140088009002a00340078f75002e28a4241849d07b5005e0018021000a000400883fb002a0024264800f0802) (q (ReplayFast.packedGroup 1 0x1243c08ff1109e06045058a0d140a284448b89e112b222bc00f8319080210447ba8413085a0c4c29c939709363a246df856b00ca0a9c4ec88f90f7e) (ReplayFast.packedGroup 0 0xc00280010042001c005800909920034007801506e21f4c00984950cae))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471394 : (runProg 6 (evenMask 217) (s2471394,get4 s2471394 0) p2471394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  intro h27 h28 h32 h44 h48 h52 h58 h59 h61 h63 h64 h91 h112 h113 h117 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471394 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2892,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z821 65),Z3866,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,(R u112 Z2254 112)⟩,⟨⟨(R u7 Z296 7),(R u112 Z3293 112),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z981,Z3967,Z981,Z981⟩,Z1744,(R u112 Z2371 112)⟩,⟨⟨Z471,Z3488,Z471,Z471⟩,⟨(R u71 Z1150 71),Z4051,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u117 Z1884 117),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z633,Z3708,Z633,Z633⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z4167 u63 63),(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,(R u57 Z2070 57),Z2753⟩⟩,⟨⟨⟨Z35,(R u57 Z2927 57),Z35,Z35⟩,⟨Z863,Z3903,Z863,Z863⟩,(R u32 Z1590 32),Z2273⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3325,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z3987,Z1004,Z1004⟩,Z1783,(R u112 Z2415 112)⟩,⟨⟨Z513,Z3519,Z513,Z513⟩,⟨Z1202,Z4086,Z1202,Z1202⟩,(R u6 Z1925 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3746,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1452 u61 61),(R u121 Z2109 121),(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3100 u122 122) u123 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z894,Z3926,Z894,Z894⟩,Z1661,Z2313⟩,⟨⟨(R u65 Z403 65),Z3376,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1069 6),Z4009,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1822 u52 52),(R u112 Z2467 112)⟩,⟨⟨Z557,Z3579,Z557,Z557⟩,⟨(R u121 Z1249 121),Z4117,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1968 7),Z2677⟩,⟨⟨(R u7 Z704 7),Z3786,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1479 u125 125),Z2150,(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3205 u122 122) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z928,Z3945,Z928,Z928⟩,Z1707,Z2348⟩,⟨⟨Z440,Z3432,Z440,Z440⟩,⟨Z1105,Z4029,Z1105,Z1105⟩,Z1841,(R u112 Z2486 112)⟩,⟨⟨Z596,Z3635,Z596,Z596⟩,⟨Z1296,Z4138,Z1296,Z1296⟩,(R u71 Z2003 71),Z2693⟩,⟨⟨(R u32 Z745 32),Z3829,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1497 32),(R (R Z2194 u44 44) u59 59),Z2857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2899,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z832 65),Z3875,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 (R u27 Z1539 27) 32),Z2258⟩,⟨⟨(R u71 Z303 71),Z3301,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z986,Z3973,Z986,Z986⟩,Z1749,Z2382⟩,⟨⟨(R u27 Z477 27),Z3498,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1156 71),Z4056,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u117 Z1892 117),Z2586⟩,⟨⟨(R u6 Z642 6),Z3715,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1416,(R u57 Z2078 57),Z2767⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z871,Z3908,Z871,Z871⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2283⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3333,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z3993,Z1035,Z1035⟩,Z1794,Z2420⟩,⟨⟨(R Z526 u91 91),Z3546,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R Z1214 u96 96),Z4102,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u70 Z1941 70),Z2626⟩,⟨⟨(R u70 Z677 70),Z3754,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1456,Z2124,Z2791⟩⟩,⟨⟨⟨Z162,(R Z3104 u122 122),Z162,Z162⟩,⟨Z898,Z3932,Z898,Z898⟩,(R u65 Z1679 65),(R Z2323 u125 125)⟩,⟨⟨(R u65 Z411 65),Z3384,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1076 6),(R Z4013 u63 63),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1826,(R u112 Z2471 112)⟩,⟨⟨Z568,Z3596,Z568,Z568⟩,⟨(R u121 Z1261 121),(R Z4122 u63 63),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1976 7),Z2681⟩,⟨⟨(R u71 Z717 71),Z3810,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1483 32),Z2161,Z2837⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3210 u122 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z948 u91 91),Z3951,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1721,(R u112 Z2357 112)⟩,⟨⟨Z448,Z3439,Z448,Z448⟩,⟨(R u7 Z1118 7),Z4034,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1847,(R u57 Z2497 57)⟩,⟨⟨Z609,Z3654,Z609,Z609⟩,⟨Z1309,Z4150,Z1309,Z1309⟩,Z2017,Z2697⟩,⟨⟨(R u112 Z772 112),Z3837,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1512,Z2201,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2905,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3879,Z847,Z847⟩,Z1575,(R u112 Z2262 112)⟩,⟨⟨(R u71 Z311 71),(R Z3312 u96 96),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z994,(R Z3977 u63 63),Z994,Z994⟩,Z1757,(R (R Z2406 u48 48) u63 63)⟩,⟨⟨(R u27 Z484 27),Z3506,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u32 Z1172 32),Z4061,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u6 Z1909 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3721,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1423 u91 91) u96 96),(R u121 Z2093 121),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,Z3916,Z876,Z876⟩,Z1640,(R Z2299 u61 61)⟩,⟨⟨(R u1 Z376 1),Z3341,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u117 Z1043 117),Z3997,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1798,Z2425⟩,⟨⟨Z532,Z3568,Z532,Z532⟩,⟨(R u57 Z1223 57),Z4107,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1949 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3769,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1462,(R (R Z2140 u44 44) u58 58),Z2796⟩⟩,⟨⟨⟨Z188,(R (R (R Z3180 u58 58) u61 61) u64 64),Z188,Z188⟩,⟨Z905,Z3936,Z905,Z905⟩,Z1693,(R Z2328 u125 125)⟩,⟨⟨Z424,Z3390,Z424,Z424⟩,⟨(R u70 Z1091 70),Z4018,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1830,(R u112 Z2475 112)⟩,⟨⟨Z576,Z3615,Z576,Z576⟩,⟨Z1275,Z4128,Z1275,Z1275⟩,(R u71 Z1988 71),Z2685⟩,⟨⟨(R u71 Z726 71),Z3820,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,(R Z2167 u122 122),Z2841⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3257,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z952,Z3957,Z952,Z952⟩,Z1727,Z2361⟩,⟨⟨Z454,Z3446,Z454,Z454⟩,⟨(R u7 Z1127 7),Z4039,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1851,Z2541⟩,⟨⟨Z616,Z3661,Z616,Z616⟩,⟨(R Z1319 u122 122),Z4155,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u112 Z2042 112),(R u117 Z2730 117)⟩,⟨⟨(R u1 Z795 1),Z3854,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1517,(R Z2219 u123 123),(R Z2882 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2909,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,Z3898,Z854,Z854⟩,(R (R Z1583 u91 91) u96 96),(R u112 Z2266 112)⟩,⟨⟨Z315,Z3320,Z315,Z315⟩,⟨Z1000,Z3981,Z1000,Z1000⟩,Z1775,(R u112 Z2411 112)⟩,⟨⟨Z496,Z3512,Z496,Z496⟩,⟨(R u32 Z1181 32),Z4080,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u6 Z1920 6),Z2607⟩,⟨⟨(R u70 Z661 70),Z3735,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1434,(R u121 Z2102 121),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3096,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z3920,Z884,Z884⟩,(R u1 Z1650 1),Z2304⟩,⟨⟨Z391,Z3357,Z391,Z391⟩,⟨Z1057,Z4003,Z1057,Z1057⟩,Z1806,(R u112 Z2463 112)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3574,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4112 u63 63),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1958,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3780,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1471,Z2144,Z2812⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3184 u58 58) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u27 Z913 27),Z3941,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1699,Z2336⟩,⟨⟨Z431,Z3413,Z431,Z431⟩,⟨(R u70 Z1099 70),Z4023,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1837,(R u112 Z2482 112)⟩,⟨⟨Z580,Z3620,Z580,Z580⟩,⟨(R (R Z1292 u28 28) u58 58),Z4133,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u71 Z1997 71),Z2689⟩,⟨⟨(R u71 Z732 71),Z3825,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1492 32),Z2185,(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3262 u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z975 u28 28) u52 52),Z3961,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1736,(R u112 Z2366 112)⟩,⟨⟨Z463,Z3470,Z463,Z463⟩,⟨(R u71 Z1142 71),Z4045,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1876 u5 5) u53 53),Z2560⟩,⟨⟨Z625,Z3689,Z625,Z625⟩,⟨(R u27 Z1336 27),Z4163,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u112 Z2054 112),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3861,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1529 u96 96),(R u112 Z2250 112),Z2886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2896,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z3868,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 (R u27 Z1535 27) 32),(R u112 Z2255 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3295,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z982,Z3968,Z982,Z982⟩,Z1745,Z2372⟩,⟨⟨Z472,Z3489,Z472,Z472⟩,⟨(R u71 Z1152 71),Z4052,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u117 Z1886 117),Z2579⟩,⟨⟨(R u6 Z635 6),Z3710,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u57 Z2072 57),Z2764⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z866,Z3904,Z866,Z866⟩,(R u32 Z1595 32),Z2276⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3327,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3988,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1784,(R u112 Z2416 112)⟩,⟨⟨(R Z521 u91 91),Z3521,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R Z1210 u96 96),Z4087,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1935 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3749,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1453 u61 61),Z2112,(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3101 u122 122) u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z895,Z3927,Z895,Z895⟩,(R u65 Z1670 65),Z2315⟩,⟨⟨(R u65 Z405 65),Z3378,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z4010,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1823 u44 44) u52 52),(R u112 Z2468 112)⟩,⟨⟨Z559,Z3589,Z559,Z559⟩,⟨(R u121 Z1251 121),Z4119,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1971 7),Z2678⟩,⟨⟨(R u7 Z706 7),Z3787,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1480 u125 125),Z2152,(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3206 u122 122) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z931,Z3946,Z931,Z931⟩,Z1710,(R Z2351 u48 48)⟩,⟨⟨Z442,Z3433,Z442,Z442⟩,⟨Z1110,Z4030,Z1110,Z1110⟩,Z1842,(R u112 Z2487 112)⟩,⟨⟨Z599,Z3641,Z599,Z599⟩,⟨Z1300,(R Z4139 u63 63),Z1300,Z1300⟩,(R u71 Z2004 71),Z2694⟩,⟨⟨(R u32 Z751 32),Z3830,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1499,(R (R Z2195 u44 44) u59 59),Z2859⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2900,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z835 65),Z3876,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 (R u27 Z1540 27) 32),Z2259⟩,⟨⟨(R u71 Z308 71),(R u112 Z3302 112),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z988,Z3974,Z988,Z988⟩,Z1751,Z2393⟩,⟨⟨Z478,Z3500,Z478,Z478⟩,⟨Z1158,Z4057,Z1158,Z1158⟩,(R u117 Z1895 117),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3716,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,(R u57 Z2080 57),Z2768⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3052,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z872,Z3911,Z872,Z872⟩,(R (R u32 Z1611 32) u64 64),Z2285⟩,⟨⟨Z368,Z3335,Z368,Z368⟩,⟨(R u117 Z1037 117),Z3994,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1795,Z2421⟩,⟨⟨Z527,Z3563,Z527,Z527⟩,⟨(R Z1215 u96 96),Z4103,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u70 Z1944 70),Z2627⟩,⟨⟨(R u70 Z679 70),Z3756,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1457,Z2126,Z2792⟩⟩,⟨⟨⟨Z163,Z3158,Z163,Z163⟩,⟨(R u27 Z900 27),Z3933,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1681 65),(R Z2325 u125 125)⟩,⟨⟨(R u65 Z412 65),Z3385,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1077 6),(R Z4014 u63 63),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1827,(R u112 Z2472 112)⟩,⟨⟨Z570,Z3602,Z570,Z570⟩,⟨(R Z1263 u91 91),Z4123,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1977 7),Z2682⟩,⟨⟨(R u71 Z720 71),Z3816,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1484 32),(R Z2164 u122 122),Z2838⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3245,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z949 u91 91),Z3952,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1722,(R u112 Z2358 112)⟩,⟨⟨Z450,Z3441,Z450,Z450⟩,⟨(R u7 Z1120 7),Z4036,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1848,(R u57 Z2502 57)⟩,⟨⟨Z610,Z3656,Z610,Z610⟩,⟨Z1312,Z4151,Z1312,Z1312⟩,Z2023,Z2698⟩,⟨⟨(R u112 Z778 112),Z3839,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1513,Z2207,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2906,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3881,Z849,Z849⟩,Z1576,Z2263⟩,⟨⟨(R u71 Z312 71),Z3317,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z995,(R Z3978 u63 63),Z995,Z995⟩,Z1760,(R (R Z2407 u48 48) u63 63)⟩,⟨⟨(R u27 Z486 27),Z3508,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u32 Z1174 32),(R Z4062 u63 63),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1912 6),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3722,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1424 u91 91) u96 96),(R u121 Z2096 121),(R Z2778 u53 53)⟩⟩,⟨⟨⟨Z88,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z88,Z88⟩,⟨Z878,Z3917,Z878,Z878⟩,(R u1 Z1644 1),(R Z2301 u61 61)⟩,⟨⟨(R u1 Z379 1),Z3351,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u117 Z1045 117),Z3998,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1799,Z2427⟩,⟨⟨Z538,Z3569,Z538,Z538⟩,⟨(R u57 Z1225 57),Z4109,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1950 70),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z691 7),Z3775,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1465,(R (R Z2141 u44 44) u58 58),Z2797⟩⟩,⟨⟨⟨Z189,(R (R (R Z3181 u58 58) u61 61) u64 64),Z189,Z189⟩,⟨(R u27 Z907 27),(R Z3937 u63 63),(R u27 Z907 27),(R u27 Z907 27)⟩,Z1695,Z2329⟩,⟨⟨Z425,Z3403,Z425,Z425⟩,⟨(R u70 Z1093 70),Z4020,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1831,(R u112 Z2477 112)⟩,⟨⟨Z577,Z3616,Z577,Z577⟩,⟨Z1277,Z4129,Z1277,Z1277⟩,(R u71 Z1991 71),Z2686⟩,⟨⟨(R u71 Z727 71),Z3821,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,(R Z2168 u122 122),(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3258 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z954,Z3958,Z954,Z954⟩,Z1730,Z2362⟩,⟨⟨Z457,Z3458,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4041,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1852,Z2547⟩,⟨⟨Z618,Z3665,Z618,Z618⟩,⟨(R Z1320 u122 122),Z4156,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u112 Z2045 112),(R u117 Z2736 117)⟩,⟨⟨(R u1 Z798 1),Z3858,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1525,(R Z2220 u123 123),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2910,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z3900,Z856,Z856⟩,(R Z1584 u96 96),(R u112 Z2267 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3321,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z3982,Z1001,Z1001⟩,Z1777,(R u112 Z2412 112)⟩,⟨⟨Z501,Z3514,Z501,Z501⟩,⟨Z1186,Z4081,Z1186,Z1186⟩,(R u6 Z1921 6),Z2610⟩,⟨⟨(R u70 Z664 70),Z3737,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1449,(R u121 Z2104 121),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3097,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z886,Z3921,Z886,Z886⟩,(R u1 Z1653 1),Z2307⟩,⟨⟨(R u65 Z396 65),Z3372,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1060 6),Z4004,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1812,(R u112 Z2464 112)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3575,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4113,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u7 Z1962 7),Z2674⟩,⟨⟨(R u7 Z700 7),Z3782,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1476 u125 125),Z2145,Z2813⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3198,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z916 27),Z3942,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1701,Z2337⟩,⟨⟨Z433,Z3415,Z433,Z433⟩,⟨(R u70 Z1100 70),Z4025,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1838,(R u112 Z2483 112)⟩,⟨⟨Z583,Z3627,Z583,Z583⟩,⟨(R (R Z1293 u28 28) u58 58),Z4134,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u71 Z1999 71),Z2690⟩,⟨⟨Z735,Z3826,Z735,Z735⟩,(R u32 Z1493 32),Z2188,(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3263 u123 123) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z976 u28 28) u52 52),Z3962,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1741,(R u112 Z2367 112)⟩,⟨⟨Z466,Z3471,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4046,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1879,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3690,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1339 27),(R Z4164 u63 63),(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2060,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u1 Z806 1),Z3862,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1530 u96 96),Z2251,Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2897,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z826 65),Z3873,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1536 32),(R u112 Z2256 112)⟩,⟨⟨(R u71 Z301 71),(R u112 Z3296 112),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z983,Z3971,Z983,Z983⟩,Z1746,Z2374⟩,⟨⟨Z473,Z3491,Z473,Z473⟩,⟨(R u71 Z1153 71),Z4053,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1889,Z2580⟩,⟨⟨(R u6 Z638 6),Z3712,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u27 Z1348 27) u59 59),(R u57 Z2074 57),Z2765⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z868,Z3906,Z868,Z868⟩,(R u32 (R Z1608 u28 28) 32),Z2278⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3328,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z3991,Z1032,Z1032⟩,Z1786,(R u112 Z2418 112)⟩,⟨⟨(R Z524 u91 91),Z3522,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1212,Z4088,Z1212,Z1212⟩,(R u70 Z1938 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z674 70),Z3750,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1454 u61 61),Z2117,(R u117 Z2788 117)⟩⟩,⟨⟨⟨Z141,(R (R Z3102 u122 122) u123 123),Z141,Z141⟩,⟨Z896,Z3928,Z896,Z896⟩,(R u65 Z1673 65),Z2317⟩,⟨⟨(R u65 Z408 65),Z3380,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1073 6),Z4011,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1824 u44 44) u52 52),(R u112 Z2469 112)⟩,⟨⟨Z564,Z3591,Z564,Z564⟩,⟨(R u121 Z1252 121),Z4120,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1973 7),Z2679⟩,⟨⟨Z709,Z3789,Z709,Z709⟩,Z1481,Z2154,(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3207 u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z937,Z3947,Z937,Z937⟩,Z1715,(R Z2353 u48 48)⟩,⟨⟨Z443,Z3434,Z443,Z443⟩,⟨(R u7 Z1113 7),(R Z4031 u63 63),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1844,(R u57 Z2490 57)⟩,⟨⟨(R Z601 u5 5),Z3652,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1301,Z4147,Z1301,Z1301⟩,Z2005,Z2695⟩,⟨⟨(R Z761 u48 48),Z3833,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1500,(R Z2196 u59 59),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2901,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z840 u113 113),Z3877,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u27 Z1545 27),(R u112 Z2260 112)⟩,⟨⟨(R u71 Z309 71),(R u112 Z3304 112),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z992,Z3975,Z992,Z992⟩,Z1752,Z2395⟩,⟨⟨(R u27 Z480 27),Z3501,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1163,Z4059,Z1163,Z1163⟩,(R Z1900 u69 69),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3718,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1421,(R u57 Z2081 57),Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,Z3912,Z873,Z873⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2297 u61 61)⟩,⟨⟨(R u1 Z370 1),Z3337,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u117 Z1039 117),Z3995,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1796,Z2422⟩,⟨⟨Z528,Z3564,Z528,Z528⟩,⟨Z1216,Z4104,Z1216,Z1216⟩,(R u70 Z1946 70),Z2639⟩,⟨⟨Z682,Z3757,Z682,Z682⟩,Z1459,Z2135,Z2793⟩⟩,⟨⟨⟨Z164,Z3178,Z164,Z164⟩,⟨Z902,Z3934,Z902,Z902⟩,(R u65 Z1684 65),(R Z2326 u125 125)⟩,⟨⟨Z417,Z3386,Z417,Z417⟩,⟨(R u70 Z1086 70),Z4015,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1828,(R u112 Z2473 112)⟩,⟨⟨Z574,Z3613,Z574,Z574⟩,⟨Z1269,Z4125,Z1269,Z1269⟩,(R u7 Z1978 7),Z2683⟩,⟨⟨(R u71 Z721 71),Z3817,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1485 32),Z2165,Z2839⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3246,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z950 u91 91),Z3955,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1724,(R u112 Z2359 112)⟩,⟨⟨Z451,Z3443,Z451,Z451⟩,⟨(R u7 Z1122 7),Z4037,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1849,(R u57 Z2503 57)⟩,⟨⟨Z612,Z3658,Z612,Z612⟩,⟨(R Z1317 u122 122),(R Z4152 u63 63),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z2033 u48 48),Z2699⟩,⟨⟨(R Z786 u96 96),Z3840,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1514,Z2214,(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2907,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z850,Z3896,Z850,Z850⟩,(R (R Z1581 u91 91) u96 96),Z2264⟩,⟨⟨(R u71 Z313 71),Z3318,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,Z3979,Z998,Z998⟩,Z1763,(R u112 Z2409 112)⟩,⟨⟨(R u27 Z490 27),Z3509,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1176,Z4078,Z1176,Z1176⟩,(R u6 Z1915 6),Z2594⟩,⟨⟨(R u6 Z653 6),Z3724,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1426 u91 91) u96 96),(R u121 Z2098 121),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,Z3918,Z880,Z880⟩,(R u1 Z1647 1),(R Z2302 u61 61)⟩,⟨⟨(R u1 Z385 1),Z3352,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u117 Z1048 117),Z4001,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1800,Z2434⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3570,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u57 Z1226 57),Z4110,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1951 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3776,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1466,(R Z2142 u58 58),Z2805⟩⟩,⟨⟨⟨Z190,(R (R Z3182 u61 61) u64 64),Z190,Z190⟩,⟨(R u27 Z909 27),(R Z3938 u63 63),(R u27 Z909 27),(R u27 Z909 27)⟩,Z1696,Z2334⟩,⟨⟨Z427,Z3410,Z427,Z427⟩,⟨(R u70 Z1095 70),Z4021,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1833,(R u112 Z2480 112)⟩,⟨⟨Z578,Z3617,Z578,Z578⟩,⟨Z1286,Z4130,Z1286,Z1286⟩,(R u71 Z1993 71),Z2687⟩,⟨⟨(R u71 Z729 71),Z3823,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,(R Z2169 u122 122),(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3259 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z957,Z3959,Z957,Z957⟩,Z1731,Z2363⟩,⟨⟨Z459,Z3467,Z459,Z459⟩,⟨(R u7 Z1130 7),Z4042,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1854,Z2548⟩,⟨⟨Z619,Z3670,Z619,Z619⟩,⟨(R Z1321 u122 122),(R Z4157 u63 63),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u112 Z2048 112),(R u117 Z2742 117)⟩,⟨⟨(R u1 Z800 1),Z3859,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1526,(R Z2221 u123 123),(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2911,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z858,Z3901,Z858,Z858⟩,(R (R Z1585 u91 91) u96 96),(R u112 Z2268 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3323,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z3983,Z1002,Z1002⟩,Z1778,(R u112 Z2413 112)⟩,⟨⟨Z504,Z3515,Z504,Z504⟩,⟨Z1190,Z4083,Z1190,Z1190⟩,(R u6 Z1923 6),Z2613⟩,⟨⟨(R u70 Z667 70),Z3739,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1450 u61 61),(R u121 Z2106 121),(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3098,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z889,Z3922,Z889,Z889⟩,(R u1 Z1656 1),Z2309⟩,⟨⟨(R u65 Z399 65),Z3373,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1063 6),Z4007,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1820 u44 44) u52 52),(R u112 Z2465 112)⟩,⟨⟨Z554,Z3577,Z554,Z554⟩,⟨(R u57 Z1234 57),Z4114,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1965 7),Z2675⟩,⟨⟨(R u7 Z701 7),Z3783,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1477 u125 125),Z2147,(R (R Z2830 u53 53) u63 63)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3199,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z921,Z3943,Z921,Z921⟩,Z1704,Z2339⟩,⟨⟨Z434,Z3417,Z434,Z434⟩,⟨(R u70 Z1102 70),Z4026,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1839,(R u112 Z2484 112)⟩,⟨⟨Z586,Z3629,Z586,Z586⟩,⟨(R Z1294 u58 58),Z4136,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2000 71),Z2691⟩,⟨⟨Z739,Z3827,Z739,Z739⟩,(R u32 Z1494 32),(R (R Z2191 u44 44) u59 59),Z2849⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3291,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z977 u28 28) u52 52),Z3965,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1742,(R u112 Z2368 112)⟩,⟨⟨Z468,Z3472,Z468,Z468⟩,⟨(R u71 Z1146 71),(R Z4047 u63 63),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u117 Z1881 117),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z4165,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,Z2064,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z808 1),Z3863,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1531 u96 96),Z2252,Z2890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2898,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z3874,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1537 32),Z2257⟩,⟨⟨(R u71 Z302 71),(R u112 Z3298 112),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z985,Z3972,Z985,Z985⟩,Z1748,Z2380⟩,⟨⟨Z474,Z3495,Z474,Z474⟩,⟨(R u71 Z1155 71),Z4054,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u117 Z1890 117),Z2583⟩,⟨⟨(R u6 Z641 6),Z3713,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1415,(R u57 Z2076 57),Z2766⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z870,Z3907,Z870,Z870⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2280⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3331,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u117 Z1034 117),Z3992,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1789,Z2419⟩,⟨⟨(R Z525 u91 91),Z3524,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R Z1213 u96 96),(R Z4089 u63 63),(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u70 Z1940 70),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3752,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1455,Z2122,Z2790⟩⟩,⟨⟨⟨Z161,(R Z3103 u123 123),Z161,Z161⟩,⟨Z897,Z3931,Z897,Z897⟩,(R u65 Z1675 65),Z2320⟩,⟨⟨(R u65 Z409 65),Z3382,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1074 6),Z4012,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1825 u44 44) u52 52),(R u112 Z2470 112)⟩,⟨⟨Z565,Z3593,Z565,Z565⟩,⟨(R u121 Z1260 121),Z4121,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1974 7),Z2680⟩,⟨⟨(R u71 Z714 71),Z3792,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1482 32),Z2158,(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3209 u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z945 u91 91),Z3948,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1716,(R u112 Z2356 112)⟩,⟨⟨Z446,Z3437,Z446,Z446⟩,⟨(R u7 Z1116 7),Z4032,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1846,(R u57 Z2496 57)⟩,⟨⟨(R Z602 u5 5),Z3653,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1307,Z4149,Z1307,Z1307⟩,Z2011,Z2696⟩,⟨⟨(R u112 Z769 112),Z3835,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1506,Z2197,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2902,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3878,Z845,Z845⟩,(R u27 Z1546 27),(R u112 Z2261 112)⟩,⟨⟨(R u71 Z310 71),(R u112 Z3307 112),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z993,Z3976,Z993,Z993⟩,Z1754,(R Z2404 u48 48)⟩,⟨⟨Z481,Z3505,Z481,Z481⟩,⟨(R u32 Z1168 32),Z4060,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1905,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3719,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1422 u91 91) u96 96),(R u57 Z2083 57),Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z875,Z3915,Z875,Z875⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2298⟩,⟨⟨(R u1 Z373 1),Z3339,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z3996,Z1041,Z1041⟩,Z1797,Z2424⟩,⟨⟨Z529,Z3566,Z529,Z529⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4106,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1947 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z686,Z3763,Z686,Z686⟩,Z1460,(R (R Z2138 u44 44) u58 58),Z2794⟩⟩,⟨⟨⟨Z187,(R (R (R Z3179 u58 58) u61 61) u64 64),Z187,Z187⟩,⟨(R u27 Z903 27),Z3935,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1687 u113 113),(R Z2327 u125 125)⟩,⟨⟨Z421,Z3388,Z421,Z421⟩,⟨(R u70 Z1089 70),Z4016,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1829,(R u112 Z2474 112)⟩,⟨⟨Z575,Z3614,Z575,Z575⟩,⟨Z1274,Z4126,Z1274,Z1274⟩,Z1979,Z2684⟩,⟨⟨(R u71 Z723 71),Z3818,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,(R Z2166 u122 122),Z2840⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3247,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z951,Z3956,Z951,Z951⟩,Z1725,Z2360⟩,⟨⟨Z453,Z3445,Z453,Z453⟩,⟨(R u7 Z1124 7),Z4038,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1850,(R Z2511 u53 53)⟩,⟨⟨Z613,Z3660,Z613,Z613⟩,⟨(R Z1318 u122 122),Z4154,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z2035 u48 48),(R u117 Z2729 117)⟩,⟨⟨Z792,Z3841,Z792,Z792⟩,Z1516,(R Z2217 u123 123),(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2908,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z852,Z3897,Z852,Z852⟩,(R (R Z1582 u91 91) u96 96),Z2265⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3319,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z999,Z3980,Z999,Z999⟩,Z1774,(R u112 Z2410 112)⟩,⟨⟨(R u27 Z493 27),Z3510,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u32 Z1178 32),Z4079,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u6 Z1918 6),Z2606⟩,⟨⟨Z656,Z3733,Z656,Z656⟩,Z1428,(R u121 Z2100 121),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3095,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z3919,Z882,Z882⟩,(R u1 Z1649 1),Z2303⟩,⟨⟨(R u1 Z386 1),Z3353,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),Z4002,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1803,(R u112 Z2462 112)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3572,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4111,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1952,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z695 7),Z3778,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,(R (R Z2143 u44 44) u58 58),Z2806⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3183 u58 58) u61 61),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z911,Z3940,Z911,Z911⟩,Z1698,Z2335⟩,⟨⟨Z428,Z3412,Z428,Z428⟩,⟨(R u70 Z1097 70),Z4022,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1836,(R u112 Z2481 112)⟩,⟨⟨Z579,Z3619,Z579,Z579⟩,⟨(R (R Z1291 u28 28) u58 58),(R Z4131 u63 63),(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u71 Z1994 71),Z2688⟩,⟨⟨(R u71 Z730 71),Z3824,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1491,Z2170,(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3260 u123 123) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z3960,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1733,Z2365⟩,⟨⟨Z460,Z3469,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4044,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1875 u5 5) u53 53),Z2551⟩,⟨⟨Z622,Z3683,Z622,Z622⟩,⟨(R u27 Z1333 27),Z4162,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u112 Z2051 112),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3860,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1528 u96 96),(R Z2222 u123 123),(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2926 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z860,Z3902,Z860,Z860⟩,(R u32 Z1589 32),Z2269⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3324,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z3984,Z1003,Z1003⟩,Z1780,(R u112 Z2414 112)⟩,⟨⟨Z507,Z3517,Z507,Z507⟩,⟨Z1196,Z4084,Z1196,Z1196⟩,(R u6 Z1924 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3741,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1451 u61 61),(R u121 Z2107 121),(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3099 u122 122) u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,Z3925,Z892,Z892⟩,(R u1 Z1659 1),Z2311⟩,⟨⟨(R u65 Z402 65),Z3375,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1067 6),Z4008,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1821 u44 44),(R u112 Z2466 112)⟩,⟨⟨Z556,Z3578,Z556,Z556⟩,⟨(R u57 Z1235 57),Z4116,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1967 7),Z2676⟩,⟨⟨(R u7 Z703 7),Z3784,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),Z2148,(R (R Z2832 u53 53) u63 63)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3200,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z925,Z3944,Z925,Z925⟩,Z1705,Z2346⟩,⟨⟨Z437,Z3422,Z437,Z437⟩,⟨(R u70 Z1103 70),Z4028,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1840,(R u112 Z2485 112)⟩,⟨⟨Z590,Z3633,Z590,Z590⟩,⟨(R (R Z1295 u28 28) u58 58),Z4137,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u71 Z2002 71),Z2692⟩,⟨⟨(R u32 Z742 32),Z3828,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1496 32),(R (R Z2193 u44 44) u59 59),Z2850⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3292,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z978,Z3966,Z978,Z978⟩,Z1743,(R u112 Z2369 112)⟩,⟨⟨Z469,Z3473,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4049,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1883,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z632 u69 69),Z3707,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z4166 u63 63),(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,(R u57 Z2067 57),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3864,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1533 u96 96),Z2253,Z2891⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471394 ok2471394)
