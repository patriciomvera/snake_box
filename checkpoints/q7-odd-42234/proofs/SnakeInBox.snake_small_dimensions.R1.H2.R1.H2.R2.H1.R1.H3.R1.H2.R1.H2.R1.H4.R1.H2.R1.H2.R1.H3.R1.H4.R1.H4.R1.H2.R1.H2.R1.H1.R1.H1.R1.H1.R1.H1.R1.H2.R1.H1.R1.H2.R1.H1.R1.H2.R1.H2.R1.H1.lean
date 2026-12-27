import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2465292 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (node (lf 3154452519) (lf 138552693194836) (lf 3154452519) (lf 3154452519)) (lf 97926681079912863791333380) (lf 1941613)) (node (node (lf 1302663) (lf 3506547) (lf 1302663) (lf 1302663)) (lf 12684992683) (lf 15906480325) (lf 1657386792662171728)) (node (node (lf 118208171532435) (lf 1187975) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 1540278906820018198) (lf 141304359002361)) (node (node (lf 4228128799) (lf 10201137176) (lf 4228128799) (lf 4228128799)) (lf 139100906021021) (lf 1876163) (lf 3227943))) (node (node (node (lf 303109) (lf 3424599) (lf 303109) (lf 303109)) (node (lf 22542605918217) (lf 139652607492186) (lf 22542605918217) (lf 22542605918217)) (lf 56630687948871) (lf 139104127639757)) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 14966972615) (lf 9445818464106941382832)) (node (node (lf 119307280490633) (lf 14630838362) (lf 119307280490633) (lf 119307280490633)) (lf 136901614280873) (lf 119311374647448) (lf 3350935)) (node (node (lf 2214846489) (lf 119858042454056) (lf 2214846489) (lf 2214846489)) (lf 8523341871) (lf 15638241477) (lf 3260721))) (node (node (node (lf 40134926082057) (lf 3375461) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 136355548954736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 43435877294147) (lf 62129856897103)) (node (node (lf 46732801122323) (lf 10200743941) (lf 46732801122323) (lf 46732801122323)) (lf 7583703087) (lf 131955422757008) (lf 140754200232120)) (node (node (lf 102814874558611) (lf 10201735192) (lf 102814874558611) (lf 102814874558611)) (lf 11584834533905444192282) (lf 122060489179290) (lf 3293453)) (node (node (lf 10699336765825203077155) (lf 131953475846196) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 4228358177) (lf 15638257863) (lf 3440955))) (node (node (node (lf 1417349) (lf 3162479) (lf 1417349) (lf 1417349)) (lf 1053937981860438178) (lf 1679437) (lf 140203907735727)) (node (node (lf 117110136348821) (lf 15301640197) (lf 117110136348821) (lf 117110136348821)) (lf 483379) (lf 1531270608053633044) (lf 139104060407996)) (node (node (lf 4093911069) (lf 15302008932) (lf 4093911069) (lf 4093911069)) (lf 33539064504349) (lf 140202699612367) (lf 3408153)) (node (node (lf 88255274378863047984037892) (lf 14362001480) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13624713411) (lf 1117024664621465828) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 1335429) (lf 1335429)) (node (lf 56628003266595) (lf 126458199326806) (lf 56628003266595) (lf 56628003266595)) (lf 954875284410613892) (lf 68727060930637)) (node (node (lf 1695903) (lf 3408249) (lf 1695903) (lf 1695903)) (lf 15906250925) (lf 5436465227) (lf 132507192107241)) (node (node (lf 1253401) (lf 11275395112) (lf 1253401) (lf 1253401)) (lf 103366241058964) (lf 122610110881943) (lf 141304291885304)) (node (node (lf 10805829787) (lf 125354526933016) (lf 10805829787) (lf 10805829787)) (lf 1135011022429913260) (lf 1892515) (lf 3424553))) (node (node (node (lf 1351813) (lf 3359067) (lf 1351813) (lf 1351813)) (node (lf 1333091880732508168) (lf 136354743648356) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 127008023044291) (lf 132507057823917)) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (lf 11879702695) (lf 1712209) (lf 2039929)) (node (node (lf 7969822190145161576596) (lf 15436144742) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136351858458792) (lf 190221619183690) (lf 3514795)) (node (node (lf 2214830105) (lf 131952670539816) (lf 2214830105) (lf 2214830105)) (lf 8523341883) (lf 15369543845) (lf 3424565))) (node (node (node (lf 684626317392527492) (lf 3506533) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 139654620758136) (lf 1400875) (lf 1400875)) (lf 120410416455883) (lf 69826438291535)) (node (node (lf 46732801187861) (lf 12080021509) (lf 46732801187861) (lf 46732801187861)) (lf 91882494582086001678942224) (lf 5704933395) (lf 25502392428)) (node (node (lf 120407194820755) (lf 12080783412) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 139103053766861) (lf 3244303)) (node (node (lf 1368227) (lf 12482838586) (lf 1368227) (lf 1368227)) (lf 175926021685280) (lf 15503777959) (lf 3350935))) (node (node (node (lf 1679533) (lf 3342703) (lf 1679533) (lf 1679533)) (lf 3288703019) (lf 5436448837) (lf 140203773452495)) (node (node (lf 7822230220957885309060) (lf 1916933) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959840787) (lf 119311307415701) (lf 25636626494)) (node (node (lf 12684861595) (lf 1917073) (lf 12684861595) (lf 12684861595)) (lf 4094074925) (lf 1144036915530088654) (lf 3522841)) (node (node (lf 125906229436579) (lf 1917000) (lf 125906229436579) (lf 125906229436579)) (lf 1663171) (lf 1117024664621449384) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 138552827412566) (lf 96218610196643) (lf 96218610196643)) (lf 1630279) (lf 13429734148748914294828)) (node (node (lf 139273) (lf 3506553) (lf 139273) (lf 139273)) (lf 8707709976289488486564) (lf 7449731143) (lf 132507057856721)) (node (node (lf 1261025489527685140) (lf 12483354682) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3422871575) (lf 122060287959190) (lf 3162371)) (node (node (lf 10671579287) (lf 136349643374616) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 1876069) (lf 3195179))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (node (lf 128104447402121) (lf 131956831289446) (lf 128104447402121) (lf 128104447402121)) (lf 1035945575395639430) (lf 139104127590573)) (node (node (lf 5570256915) (lf 3506559) (lf 5570256915) (lf 5570256915)) (lf 12819226795) (lf 5436448841) (lf 3080313)) (node (node (lf 1269787) (lf 16107233392) (lf 1269787) (lf 1269787)) (lf 34638710399027) (lf 122610379350219) (lf 3211529)) (node (node (lf 88521290481808) (lf 102266661453876) (lf 88521290481808) (lf 88521290481808)) (lf 8523341855) (lf 1062977070777794724) (lf 3359031))) (node (node (node (lf 630801) (lf 3424615) (lf 630801) (lf 630801)) (lf 129204361732267) (lf 129207314784459) (lf 13503584176538181550126)) (node (node (lf 99516071190675) (lf 589829) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833321) (lf 6107586627) (lf 208915598770236)) (node (node (lf 981871590655615122) (lf 1187912) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366643761306) (lf 1135028616763703500) (lf 3195157)) (node (node (lf 55528088969251) (lf 125356808634426) (lf 55528088969251) (lf 55528088969251)) (lf 1597507) (lf 128108608659625) (lf 3473729))) (node (node (node (lf 647185) (lf 3457393) (lf 647185) (lf 647185)) (lf 4094042157) (lf 14027432139) (lf 8855513644349823500462)) (node (node (lf 47830836387863) (lf 16643981317) (lf 47830836387863) (lf 47830836387863)) (lf 29140480991253) (lf 120960776315028) (lf 141304358887615)) (node (node (lf 14832378013) (lf 16644186232) (lf 14832378013) (lf 14832378013)) (lf 8389107741) (lf 1144036915261587614) (lf 3277083)) (node (node (lf 125906229502117) (lf 17046683720) (lf 125906229502117) (lf 125906229502117)) (lf 46734412128323) (lf 15906726091) (lf 3424585)))) (node (node (node (node (lf 873787397950718084) (lf 3490133) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1035920284480454790) (lf 15705260122) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 56630151028807) (lf 139104396091627)) (node (node (lf 1187977) (lf 3375485) (lf 1187977) (lf 1187977)) (lf 4228259887) (lf 16040730831) (lf 9445818464107210014928)) (node (node (lf 101715094462613) (lf 14228185172) (lf 101715094462613) (lf 101715094462613)) (lf 170427658059798) (lf 119311441764505) (lf 3227907)) (node (node (lf 14966579351) (lf 102265856147496) (lf 14966579351) (lf 14966579351)) (lf 8523341883) (lf 195719848296484) (lf 3391789))) (node (node (node (lf 1237127) (lf 3473761) (lf 1237127) (lf 1237127)) (node (lf 128104447385737) (lf 16108044400) (lf 128104447385737) (lf 128104447385737)) (lf 1477220814650114056) (lf 9298226494919463764140)) (node (node (lf 84672462880915) (lf 1106053) (lf 84672462880915) (lf 84672462880915)) (lf 16040583343) (lf 101553901283135817486237712) (lf 141303956054201)) (node (node (lf 10404224882845128286226) (lf 16912539772) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834534455804051498) (lf 122060556427466) (lf 3178765)) (node (node (lf 2885984291) (lf 119858847760436) (lf 2885984291) (lf 2885984291)) (lf 139650796044462) (lf 196819964190758) (lf 3506487))) (node (node (node (lf 1286289) (lf 3178861) (lf 1286289) (lf 1286289)) (lf 102816082649251) (lf 129207314768067) (lf 140203907735783)) (node (node (lf 117110136283283) (lf 14362001413) (lf 117110136283283) (lf 117110136283283)) (lf 434227) (lf 46734814781461) (lf 139104127525053)) (node (node (lf 2214830107) (lf 14362484822) (lf 2214830107) (lf 2214830107)) (lf 4094124077) (lf 1135028616360984732) (lf 3326229)) (node (node (lf 55528357437477) (lf 136351925076026) (lf 55528357437477) (lf 55528357437477)) (lf 5033746499) (lf 136905372803301) (lf 3391811))) (node (node (node (lf 9961593105864873607174) (lf 3359091) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315365933) (lf 14027432133) (lf 1974385)) (node (node (lf 84023517438318590189256710) (lf 17046683653) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1387137825643986964) (lf 1761367) (lf 140754603065534)) (node (node (lf 8117414157133615939732) (lf 17046839422) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665325) (lf 23622975520) (lf 3195173)) (node (node (lf 8412526040113556504708) (lf 126458065109076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55530505183301) (lf 16040943787) (lf 3162443))))) (node (node (node (node (node (lf 286739) (lf 3391821) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 139652204838996) (lf 56628003282983) (lf 56628003282983)) (lf 117111747289283) (lf 68727060930661)) (node (node (lf 1433735) (lf 3539315) (lf 1433735) (lf 1433735)) (lf 15906218155) (lf 15906611405) (lf 1657386792662171696)) (node (node (lf 711652314142883974) (lf 10200743943) (lf 711652314142883974) (lf 711652314142883974)) (lf 103366442524836) (lf 188022327394326) (lf 141304359002353)) (node (node (lf 2080595991) (lf 116558433779736) (lf 2080595991) (lf 2080595991)) (lf 139100905971885) (lf 1876131) (lf 3309863))) (node (node (node (lf 565253) (lf 3473751) (lf 565253) (lf 565253)) (node (lf 26940786663433) (lf 126459138850916) (lf 26940786663433) (lf 26940786663433)) (lf 98530627489893313900199942) (lf 139104127639725)) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 16040714439) (lf 9445818463007429755056)) (node (node (lf 119309428007061) (lf 15301640199) (lf 119309428007061) (lf 119309428007061)) (lf 136901614280857) (lf 136354006220952) (lf 3416479)) (node (node (lf 2214846489) (lf 125355600674856) (lf 2214846489) (lf 2214846489)) (lf 8523341855) (lf 15638241445) (lf 3309873))) (node (node (node (lf 79790579942186610048679940) (lf 3391845) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 138554572243056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 50032947060803) (lf 62129856897071)) (node (node (lf 29139004497941) (lf 10201636888) (lf 29139004497941) (lf 29139004497941)) (lf 3288703017) (lf 5839167571) (lf 136904768684216)) (node (node (lf 120407060603027) (lf 11274616849) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559979) (lf 121510733455565) (lf 3326221)) (node (node (lf 11476967587) (lf 136351522422836) (lf 11476967587) (lf 11476967587)) (lf 4228259873) (lf 15638257831) (lf 3522875))) (node (node (node (lf 1679493) (lf 3244399) (lf 1679493) (lf 1679493)) (lf 1053944578930204834) (lf 5436448843) (lf 140203773485287)) (node (node (lf 6641530511650192507012) (lf 15301910628) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 417827) (lf 186922681532436) (lf 2089087)) (node (node (lf 4093878293) (lf 15435874321) (lf 4093878293) (lf 4093878293)) (lf 68723570860085) (lf 140202699612319) (lf 3424537)) (node (node (lf 95119098552483) (lf 14630469704) (lf 95119098552483) (lf 95119098552483)) (lf 1614019) (lf 1080992019110461608) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 6912532515) (lf 15705227350) (lf 6912532515) (lf 6912532515)) (lf 1026932878448541828) (lf 68727060930605)) (node (node (lf 1695919) (lf 3424633) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 5436465223) (lf 132507192107185)) (node (node (lf 18143619768341) (lf 12080021511) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163456660) (lf 119311441649815) (lf 141304291885296)) (node (node (lf 10805829783) (lf 126454038577176) (lf 10805829783) (lf 10805829783)) (lf 1135011022429913244) (lf 1925315) (lf 3457321))) (node (node (node (lf 1613957) (lf 3391835) (lf 1613957) (lf 1613957)) (node (lf 1333091880732491784) (lf 138553766936676) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 127008023109831) (lf 139104396091597)) (node (node (lf 1812127763) (lf 3408255) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 5436465225) (lf 3080313)) (node (node (lf 7969822186296669536392) (lf 1916935) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136351858458776) (lf 190221619183642) (lf 3547567)) (node (node (lf 270365) (lf 136350717116456) (lf 270365) (lf 270365)) (lf 69823216705583) (lf 130307766132933) (lf 3473717))) (node (node (node (lf 756683911430455428) (lf 3539301) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1342097980676988962) (lf 139654889193596) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 129206509478091) (lf 69826438291503)) (node (node (lf 83417800140907063963435012) (lf 12080685108) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97318524526761) (lf 6107619411) (lf 208915598770236)) (node (node (lf 120409073901723) (lf 12482723857) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637226) (lf 139103053766813) (lf 3293455)) (node (node (lf 1400995) (lf 116560715481146) (lf 1400995) (lf 1400995)) (lf 1441185969645944864) (lf 1071984270166769830) (lf 3375425))) (node (node (node (lf 918828892453732484) (lf 3375473) (lf 918828892453732484) (lf 918828892453732484)) (lf 3020251173) (lf 7315529805) (lf 140203773452463)) (node (node (lf 1237015) (lf 1917061) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 121510330671253) (lf 210015244632126)) (node (node (lf 14832345243) (lf 16107044881) (lf 14832345243) (lf 14832345243)) (lf 4094074909) (lf 1004422578034032798) (lf 3162395)) (node (node (lf 99517413531813) (lf 16107044936) (lf 99517413531813) (lf 99517413531813)) (lf 1613893) (lf 16040960235) (lf 3342663)))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 139652339056726) (lf 127004935774371) (lf 127004935774371)) (lf 47833655337027) (lf 13429788193594314162220)) (node (node (lf 270353) (lf 3539321) (lf 270353) (lf 270353)) (lf 1433647) (lf 14027448523) (lf 141303419347121)) (node (node (lf 1261021641035644936) (lf 589831) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228177943) (lf 118761685827734) (lf 3187075)) (node (node (lf 12819095707) (lf 138548666662936) (lf 12819095707) (lf 12819095707)) (lf 516155) (lf 59930162274341) (lf 3244331))) (node (node (node (lf 319495) (lf 3375457) (lf 319495) (lf 319495)) (node (lf 101716705222821) (lf 136354877866086) (lf 101716705222821) (lf 101716705222821)) (lf 44535120453701) (lf 9298240007368016167116)) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 62127843418185) (lf 3080313)) (node (node (lf 50031738724379) (lf 16643981319) (lf 50031738724379) (lf 50031738724379)) (lf 34638710399003) (lf 122610379350171) (lf 3227913)) (node (node (lf 88521156264080) (lf 12080185396) (lf 88521156264080) (lf 88521156264080)) (lf 140200551866543) (lf 1892455) (lf 3408183))) (node (node (node (lf 368669) (lf 3457383) (lf 368669) (lf 368669)) (lf 102815948431523) (lf 120410416439491) (lf 140203907735787)) (node (node (lf 117108257235091) (lf 1089608) (lf 117108257235091) (lf 117108257235091)) (lf 797232803100295312) (lf 6107586579) (lf 141304224653533)) (node (node (lf 981886983952629915) (lf 14227767313) (lf 981886983952629915) (lf 981886983952629915)) (lf 104466155389082) (lf 995415378645057692) (lf 3227925)) (node (node (lf 55528357404707) (lf 126456320278586) (lf 55528357404707) (lf 55528357404707)) (lf 4765294659) (lf 136905372803303) (lf 3506497))) (node (node (node (lf 385055) (lf 3482023) (lf 385055) (lf 385055)) (lf 7315267629) (lf 13758980293) (lf 9372026984762365821102)) (node (node (lf 5838675991) (lf 16644087928) (lf 5838675991) (lf 5838675991)) (lf 33538661720085) (lf 118761551593620) (lf 141304358756543)) (node (node (lf 12684861589) (lf 16912449553) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 2883664) (lf 3391779)) (node (node (lf 6641602578041397330052) (lf 117661971955796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55530505150531) (lf 15906726059) (lf 3457353)))) (node (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 131956025983066) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 56630687899719) (lf 132507057873101)) (node (node (lf 1319057) (lf 3391869) (lf 1319057) (lf 1319057)) (lf 7449485359) (lf 13893198023) (lf 9445818464107210014896)) (node (node (lf 119307280507029) (lf 14362001415) (lf 119307280507029) (lf 119307280507029)) (lf 170428463366166) (lf 136903762043033) (lf 3260675)) (node (node (lf 14966841503) (lf 11274879016) (lf 14966841503) (lf 14966841503)) (lf 516143) (lf 1603340847750348836) (lf 3178801))) (node (node (node (lf 1368199) (lf 3490145) (lf 1368199) (lf 1368199)) (node (lf 128105521225897) (lf 16644915320) (lf 128105521225897) (lf 128105521225897)) (lf 1477224663142154248) (lf 9298240007367613317292)) (node (node (lf 1220629) (lf 1187845) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 132505178595533) (lf 136904835801273)) (node (node (lf 10404368998033204142098) (lf 17046683655) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584834534455804051482) (lf 122060556427418) (lf 3195149)) (node (node (lf 3422855203) (lf 125356405981236) (lf 3422855203) (lf 3422855203)) (lf 139650796044446) (lf 196819494158374) (lf 3522871))) (node (node (node (lf 1417361) (lf 3195245) (lf 1417361) (lf 1417361)) (lf 129205167055019) (lf 981897982156300482) (lf 132507192058063)) (node (node (lf 99516339658901) (lf 14362386518) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 186922681647172) (lf 140754468831452)) (node (node (lf 1946378261) (lf 14630469649) (lf 1946378261) (lf 1946378261)) (lf 4094124061) (lf 122610245099727) (lf 3211543)) (node (node (lf 55528894308389) (lf 138550948364346) (lf 55528894308389) (lf 55528894308389)) (lf 5570617411) (lf 132506789388457) (lf 3424579))) (node (node (node (lf 1302673) (lf 3391859) (lf 1302673) (lf 1302673)) (lf 90673421238059478307651620) (lf 14832771277) (lf 62129856946257)) (node (node (lf 87421443301523) (lf 17046741118) (lf 87421443301523) (lf 87421443301523)) (lf 11363464594523139899412) (lf 47834326425623) (lf 140754602934462)) (node (node (lf 1302559) (lf 92369177608216) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 23622975520) (lf 3227941)) (node (node (lf 1368103) (lf 15705210964) (lf 1368103) (lf 1368103)) (lf 55531042054213) (lf 131407411765419) (lf 3195211))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178833) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6912548903) (lf 119861129461846) (lf 6912548903) (lf 6912548903)) (lf 125908377182403) (lf 62129722662989)) (node (node (lf 1695879) (lf 3252619) (lf 1695879) (lf 1695879)) (lf 11879686309) (lf 8707854109071898132676) (lf 1657386792661942320)) (node (node (lf 963857191877664902) (lf 10201653272) (lf 963857191877664902) (lf 963857191877664902)) (lf 103366442524820) (lf 1540278906820018198) (lf 141304358969585)) (node (node (lf 4228112411) (lf 117657945423896) (lf 4228112411) (lf 4228112411)) (lf 139100905971869) (lf 1925351) (lf 3375401))) (node (node (node (lf 1122437) (lf 3490135) (lf 1122437) (lf 1122437)) (node (lf 1333091880732508196) (lf 15705342052) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 98531217785703672605851654) (lf 139104396091621)) (node (node (lf 1812111379) (lf 3539325) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 16040845519) (lf 679987)) (node (node (lf 6789122479188201341064) (lf 15301927012) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 136354006204568) (lf 3449251)) (node (node (lf 270367) (lf 126455112319016) (lf 270367) (lf 270367)) (lf 4228341807) (lf 15906676933) (lf 3375413))) (node (node (node (lf 79791760533807327459983364) (lf 3424613) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034123400) (lf 139654083887216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1486230763086635074) (lf 69826572574799)) (node (node (lf 46731190542357) (lf 11274616837) (lf 46731190542357) (lf 46731190542357)) (lf 7583703085) (lf 6107603027) (lf 1153058409375531192)) (node (node (lf 120409073885339) (lf 11275477032) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 139103053766869) (lf 3162383)) (node (node (lf 1351843) (lf 138550545711156) (lf 1351843) (lf 1351843)) (lf 4094042145) (lf 131407277777095) (lf 3277117))) (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (lf 1053944579064422562) (lf 5167996997) (lf 140203773485263)) (node (node (lf 7822122132367603810436) (lf 15435874309) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 417811) (lf 121510599237829) (lf 25636626542)) (node (node (lf 10805813403) (lf 15436226662) (lf 10805813403) (lf 10805813403)) (lf 68723570860077) (lf 140202699579599) (lf 3473689)) (node (node (lf 99517145063587) (lf 15301640264) (lf 99517145063587) (lf 99517145063587)) (lf 13624729795) (lf 1117020816129425576) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3195219) (lf 1204359) (lf 1204359)) (node (lf 6912598055) (lf 131955757547606) (lf 6912598055) (lf 6912598055)) (lf 1026937276495052932) (lf 68726792429645)) (node (node (lf 927837191354318982) (lf 3449251) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218149) (lf 7449747535) (lf 141303419363561)) (node (node (lf 13745439023113) (lf 12080701492) (lf 13745439023113) (lf 13745439023113)) (lf 4228276263) (lf 122609976533143) (lf 141304291852528)) (node (node (lf 12819112095) (lf 15704719384) (lf 12819112095) (lf 12819112095)) (lf 1135011022429847708) (lf 1925283) (lf 3522857))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 139653278580836) (lf 128104447402149) (lf 128104447402149)) (lf 963883583311200390) (lf 139104396091565)) (node (node (lf 3422740499) (lf 3441023) (lf 3422740499) (lf 3422740499)) (lf 16040468655) (lf 62127843434569) (lf 3080313)) (node (node (lf 7969822190145161576584) (lf 1917063) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136351858360472) (lf 190221619118106) (lf 3383707)) (node (node (lf 270361) (lf 138549740404776) (lf 270361) (lf 270361)) (lf 69823216705567) (lf 128108474179749) (lf 3506485))) (node (node (node (lf 237585) (lf 3359079) (lf 237585) (lf 237585)) (lf 1342104577880981547) (lf 120410282221763) (lf 13503521126143398363182)) (node (node (lf 83418980732527781374738436) (lf 12482723845) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030849709) (lf 5839151171) (lf 25502392380)) (node (node (lf 120409073868947) (lf 12483436602) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637210) (lf 139103053717709) (lf 3326223)) (node (node (lf 1351717) (lf 117660227125306) (lf 1351717) (lf 1351717)) (lf 175926021586976) (lf 132506789404901) (lf 3408193))) (node (node (node (lf 253969) (lf 3408241) (lf 253969) (lf 253969)) (lf 7315234859) (lf 7315497029) (lf 9372026984762366017742)) (node (node (lf 1677910035) (lf 16107044869) (lf 1677910035) (lf 1677910035)) (lf 33538661834789) (lf 120960776315076) (lf 210015244632126)) (node (node (lf 10805813397) (lf 16107315312) (lf 10805813397) (lf 10805813397)) (lf 8389107765) (lf 1144036915530088606) (lf 3195163)) (node (node (lf 125905692598437) (lf 16643981384) (lf 125905692598437) (lf 125905692598437)) (lf 46734143692867) (lf 131407546245323) (lf 3375433)))) (node (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 125358956118106) (lf 127005338443943) (lf 127005338443943)) (lf 56629748359235) (lf 13429788191944442740780)) (node (node (lf 401425) (lf 3187075) (lf 401425) (lf 401425)) (lf 3288719403) (lf 14027448519) (lf 141303419314385)) (node (node (lf 1261025489527685128) (lf 1105992) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 170428463464486) (lf 122060220711062) (lf 3195139)) (node (node (lf 14966579355) (lf 139648178307096) (lf 14966579355) (lf 14966579355)) (lf 4228341807) (lf 195720318328900) (lf 3260715))) (node (node (node (lf 581639) (lf 3408225) (lf 581639) (lf 581639)) (node (lf 128104984289445) (lf 138553901154406) (lf 128104984289445) (lf 128104984289445)) (lf 40136939708425) (lf 9298240007368016167084)) (node (node (lf 10403094675) (lf 1105925) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 7583965261) (lf 141303956185305)) (node (node (lf 50031738740763) (lf 16644104312) (lf 50031738740763) (lf 50031738740763)) (lf 33539064487963) (lf 121510733373595) (lf 3260681)) (node (node (lf 1335331) (lf 116560312827956) (lf 1335331) (lf 1335331)) (lf 140200551866527) (lf 61029808136231) (lf 3424567))) (node (node (node (lf 630813) (lf 3506535) (lf 630813) (lf 630813)) (lf 129204227498147) (lf 129206509461699) (lf 132507192090831)) (node (node (lf 99516339626131) (lf 14227767301) (lf 99516339626131) (lf 99516339626131)) (lf 1080961229026328720) (lf 102157552558725185994768402) (lf 141304224653501)) (node (node (lf 981886983818403986) (lf 14228267092) (lf 981886983818403986) (lf 981886983818403986)) (lf 1548349) (lf 1135028616763703452) (lf 3277077)) (node (node (lf 55528894275619) (lf 15704997946) (lf 55528894275619) (lf 55528894275619)) (lf 5033730115) (lf 132506789404841) (lf 3522881))) (node (node (node (lf 647199) (lf 3506545) (lf 647199) (lf 647199)) (lf 4094009381) (lf 14832738507) (lf 9372026984762097385646)) (node (node (lf 5838659603) (lf 16912449541) (lf 5838659603) (lf 5838659603)) (lf 1387141674136125476) (lf 120960574849172) (lf 140203773386943)) (node (node (lf 14832345237) (lf 16912621692) (lf 14832345237) (lf 14832345237)) (lf 68723570810909) (lf 2883616) (lf 3522851)) (node (node (lf 8412490009117514285188) (lf 119860995244116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042021443) (lf 130307900137643) (lf 3490121)))) (node (node (node (node (lf 73733) (lf 3359063) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 136354072559706) (lf 1384489) (lf 1384489)) (lf 47834057990211) (lf 132507057873069)) (node (node (lf 1450129) (lf 3416479) (lf 1450129) (lf 1450129)) (lf 3154468903) (lf 14966972619) (lf 8892402629997261095088)) (node (node (lf 119307280507017) (lf 14362402902) (lf 119307280507017) (lf 119307280507017)) (lf 1396149972701069334) (lf 136903762026649) (lf 3285391)) (node (node (lf 8191210140627843104918) (lf 116559507521576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 516127) (lf 1603340847750348836) (lf 3211569))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 6789194545579406164104) (lf 16913350780) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1477224663142137864) (lf 1957999)) (node (node (lf 29138736029715) (lf 1089553) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 114912791199888) (lf 140754200363224)) (node (node (lf 102815008792731) (lf 17046757502) (lf 102815008792731) (lf 102815008792731)) (lf 11584834534455803985946) (lf 999920078253801626) (lf 3244301)) (node (node (lf 2886000675) (lf 126455917625396) (lf 2886000675) (lf 2886000675)) (lf 139650795946142) (lf 1612349146650951718) (lf 3359035))) (node (node (node (lf 1679505) (lf 3309933) (lf 1679505) (lf 1679505)) (lf 129205167022243) (lf 1053955576194228418) (lf 132507192058031)) (node (node (lf 117108525703317) (lf 14630469637) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 186922681647124) (lf 140754468831420)) (node (node (lf 4093878299) (lf 14630920282) (lf 4093878299) (lf 4093878299)) (lf 8389107771) (lf 140202699612375) (lf 3227927)) (node (node (lf 55528894341157) (lf 139650460008506) (lf 55528894341157) (lf 55528894341157)) (lf 11880072519325024026691) (lf 136904835899561) (lf 3178821))) (node (node (node (lf 1433745) (lf 3424627) (lf 1433745) (lf 1433745)) (lf 11879686315) (lf 15906513101) (lf 62129856716849)) (node (node (lf 118207768879251) (lf 1187847) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674136010772) (lf 188022327492678) (lf 1153061708313116862)) (node (node (lf 2214846491) (lf 98966247473176) (lf 2214846491) (lf 2214846491)) (lf 139100906021045) (lf 1892581) (lf 3309861)) (node (node (lf 2751782947) (lf 131955623329876) (lf 2751782947) (lf 2751782947)) (lf 55531042086981) (lf 15772246187) (lf 3244363))))) (node (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 3154436131) (lf 125358687682646) (lf 3154436131) (lf 3154436131)) (lf 125908377247941) (lf 62129722662957)) (node (node (lf 1433759) (lf 3375481) (lf 1433759) (lf 1433759)) (lf 12685025453) (lf 1695823) (lf 1657386792527724592)) (node (node (lf 963857191810515078) (lf 11274616839) (lf 963857191810515078) (lf 963857191810515078)) (lf 101167217803412) (lf 122610110881991) (lf 141304224751857)) (node (node (lf 4228112407) (lf 119856968712216) (lf 4228112407) (lf 4228112407)) (lf 851282596235411612) (lf 1892547) (lf 3408169))) (node (node (node (lf 1220741) (lf 3539287) (lf 1220741) (lf 1220741)) (node (lf 1333088032240467976) (lf 131956697071716) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 118211393151171) (lf 132507057823949)) (node (node (lf 3422724115) (lf 3359103) (lf 3422724115) (lf 3422724115)) (lf 11879702699) (lf 8781650092566125297862) (lf 24830951474)) (node (node (lf 7969714099905612644488) (lf 15435874311) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716906541208) (lf 1794139) (lf 3482023)) (node (node (lf 2214830105) (lf 15704850472) (lf 2214830105) (lf 2214830105)) (lf 4228341791) (lf 15906676901) (lf 3391797))) (node (node (node (lf 79791760605864921497911300) (lf 3457381) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034107016) (lf 138555109113976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1486237360290627659) (lf 69826572574767)) (node (node (lf 46732801155093) (lf 11275378728) (lf 46732801155093) (lf 46732801155093)) (lf 7583703081) (lf 5704933443) (lf 2072701)) (node (node (lf 102815008776339) (lf 12080021521) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 121510733455517) (lf 3211535)) (node (node (lf 11476983971) (lf 139650057355316) (lf 11476983971) (lf 11476983971)) (lf 175926021685296) (lf 16040911047) (lf 3309885))) (node (node (node (lf 1679517) (lf 3309935) (lf 1679517) (lf 1679517)) (lf 1417261) (lf 7315497035) (lf 140203773485231)) (node (node (lf 7822230220957683957892) (lf 15436128358) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840803) (lf 121510599237781) (lf 210015244632126)) (node (node (lf 10537361557) (lf 1916945) (lf 10537361557) (lf 10537361557)) (lf 68723570860061) (lf 140202699579551) (lf 3490073)) (node (node (lf 99517413499043) (lf 15435874376) (lf 99517413499043) (lf 99517413499043)) (lf 1630403) (lf 1117024664621465768) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3342675) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 136353804124246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8412670172895966150788) (lf 68726792429613)) (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 5302214727) (lf 141303419347177)) (node (node (lf 18143619768329) (lf 12482723847) (lf 18143619768329) (lf 18143619768329)) (lf 4228276247) (lf 122060287959238) (lf 141304157634800)) (node (node (lf 14966595743) (lf 131951596797976) (lf 14966595743) (lf 14966595743)) (lf 1135011022027194524) (lf 1053968771944300706) (lf 3162411))) (node (node (node (lf 73735) (lf 3490139) (lf 73735) (lf 73735)) (node (lf 101716705222823) (lf 15705358438) (lf 101716705222823) (lf 101716705222823)) (lf 1035941177349128326) (lf 139104127590605)) (node (node (lf 5570224147) (lf 3473791) (lf 5570224147) (lf 5570224147)) (lf 11745452199) (lf 7583965263) (lf 3080313)) (node (node (lf 7969822190145161560200) (lf 16107044871) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1531963) (lf 1558295504352788506) (lf 3178761)) (node (node (lf 88521290514576) (lf 139649252048936) (lf 88521290514576) (lf 88521290514576)) (lf 8523341871) (lf 130307497435301) (lf 3522869))) (node (node (node (lf 368657) (lf 3408231) (lf 368657) (lf 368657)) (lf 102816082665643) (lf 129206375243971) (lf 13503584177088541343790)) (node (node (lf 83418980840616371454885892) (lf 12483338298) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030849705) (lf 5839151123) (lf 208915598770236)) (node (node (lf 837756402579759250) (lf 589841) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844155546) (lf 139103053717661) (lf 3178773)) (node (node (lf 29139809902627) (lf 119859250413626) (lf 29139809902627) (lf 29139809902627)) (lf 175925887369248) (lf 136904835916005) (lf 3440961))) (node (node (node (lf 385041) (lf 3441009) (lf 385041) (lf 385041)) (lf 3288703013) (lf 12249124497688531386436) (lf 9372026984762366017710)) (node (node (lf 2080579607) (lf 16107217008) (lf 2080579607) (lf 2080579607)) (lf 33538661834773) (lf 990910679573102740) (lf 141304358887647)) (node (node (lf 12684894365) (lf 16643981329) (lf 12684894365) (lf 12684894365)) (lf 8389107757) (lf 1144036915530023070) (lf 3244315)) (node (node (lf 125906229469349) (lf 16912449608) (lf 125906229469349) (lf 125906229469349)) (lf 55530236715075) (lf 131407546245291) (lf 3408201)))) (node (node (node (node (lf 1597603) (lf 3473749) (lf 1597603) (lf 1597603)) (node (lf 783718705347707014) (lf 126458467762266) (lf 783718705347707014) (lf 783718705347707014)) (lf 47834058006599) (lf 132507057873125)) (node (node (lf 663569) (lf 3219847) (lf 663569) (lf 663569)) (lf 3288719399) (lf 14966989007) (lf 141303419314353)) (node (node (lf 1261025489527668744) (lf 14227767303) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 170428463464470) (lf 136903762043093) (lf 3219847)) (node (node (lf 12819095703) (lf 98967321215016) (lf 12819095703) (lf 12819095703)) (lf 4228341791) (lf 195720318328868) (lf 3309867))) (node (node (node (lf 1122439) (lf 3440993) (lf 1122439) (lf 1122439)) (node (lf 128105521160357) (lf 139653412798566) (lf 128105521160357) (lf 128105521160357)) (lf 1477224663142154308) (lf 8855504637150434525356)) (node (node (lf 10403111059) (lf 1089543) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 7583965257) (lf 141303956185273)) (node (node (lf 50031738707987) (lf 16912449543) (lf 50031738707987) (lf 50031738707987)) (lf 94902964506261946789871642) (lf 122610245001371) (lf 3293449)) (node (node (lf 2617548835) (lf 117659824472116) (lf 2617548835) (lf 2617548835)) (lf 105015844126878) (lf 196819964190790) (lf 3473719))) (node (node (node (lf 9887797121271134814212) (lf 3539303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167038635) (lf 129207314800843) (lf 132507192090799)) (node (node (lf 117108525670547) (lf 14228168788) (lf 117108525670547) (lf 117108525670547)) (lf 1080961229026295952) (lf 1744981) (lf 141304224522429)) (node (node (lf 1286173) (lf 14362001425) (lf 1286173) (lf 1286173)) (lf 4094124085) (lf 1135028616763637916) (lf 3293461)) (node (node (lf 29140078370853) (lf 131953878499386) (lf 29140078370853) (lf 29140078370853)) (lf 5570601027) (lf 136904835915945) (lf 3547567))) (node (node (node (lf 647215) (lf 3539313) (lf 647215) (lf 647215)) (lf 7315234853) (lf 15906480331) (lf 9372022478413690945710)) (node (node (lf 5838725143) (lf 16912523388) (lf 5838725143) (lf 5838725143)) (lf 1387141674136125460) (lf 990910679573102740) (lf 140754603065566)) (node (node (lf 14832607389) (lf 17046683665) (lf 14832607389) (lf 14832607389)) (lf 95509714816837451367415836) (lf 23622975520) (lf 3178789)) (node (node (lf 8412526037914533249156) (lf 125358553464916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 46734412161093) (lf 16040943819) (lf 3539273)))) (node (node (node (node (lf 172037) (lf 3408215) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 138553095848026) (lf 26940786663461) (lf 26940786663461)) (lf 56630687883331) (lf 139104127639781)) (node (node (lf 1712273) (lf 3441021) (lf 1712273) (lf 1712273)) (lf 4228243499) (lf 16040714443) (lf 9445818464107209818288)) (node (node (lf 119309428007063) (lf 14630469639) (lf 119309428007063) (lf 119309428007063)) (lf 101716973658265) (lf 136354006221012) (lf 3326211)) (node (node (lf 1318945) (lf 117659019165736) (lf 1318945) (lf 1318945)) (lf 1040447) (lf 15906709733) (lf 3244337))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 17047568510) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1663051) (lf 69826572574823)) (node (node (lf 46731190509587) (lf 1187973) (lf 46731190509587) (lf 46731190509587)) (lf 3288719401) (lf 131955422773392) (lf 140754200363192)) (node (node (lf 120407194837147) (lf 10200743953) (lf 120407194837147) (lf 120407194837147)) (lf 11584825526706189451290) (lf 120960977551514) (lf 3260685)) (node (node (lf 3422871587) (lf 15704948788) (lf 3422871587) (lf 3422871587)) (lf 4228358193) (lf 16040927463) (lf 3391803))) (node (node (node (lf 1286277) (lf 3342701) (lf 1286277) (lf 1286277)) (lf 837765199746654370) (lf 1053962173263995074) (lf 140203907735759)) (node (node (lf 117110136316053) (lf 14630821978) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 1531270608053633044) (lf 140754468700348)) (node (node (lf 2214830101) (lf 15301640209) (lf 2214830101) (lf 2214830101)) (lf 33539064504365) (lf 122610245099679) (lf 3375385)) (node (node (lf 88253503491431971867082756) (lf 14227767368) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13356277955) (lf 136905372803241) (lf 3195205))) (node (node (node (lf 1695889) (lf 3473779) (lf 1695889) (lf 1695889)) (lf 11611234469) (lf 14832738501) (lf 62129722499121)) (node (node (lf 118208171548823) (lf 1105937) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447573) (lf 188022327492630) (lf 140203706269886)) (node (node (lf 2214846487) (lf 102264782405656) (lf 2214846487) (lf 2214846487)) (lf 139100906021037) (lf 1925349) (lf 3211559)) (node (node (lf 56627600613411) (lf 136353669906516) (lf 56627600613411) (lf 56627600613411)) (lf 97926090784102505085681668) (lf 1071986469458493610) (lf 3260747))))))
set_option maxRecDepth 524288 in
private def p2465292 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x22344104bb1951613f259ec8a910392a0659e8bd111820c8c5408b8b8d7e1b0428e88d511a22d94409872317152a0659e8a810d6a2ec447c870511da2f44460832301d622ec45a8021003a006c5fc88c5058e08ac3c3872310262d9446a80df17e52fe62ee88e111a22ef45c48b8a97632cf4540839f0d6a2f44460832301d622ec45a801b0dd2229c396881110822d945fa88d511da037c5d88bf3809604aa540cbd111820c8c54088f90e0a23b4361851d11aa23445b28b77896e204c39188350ae52a065e888c106460e7c361851d11aa2d9454086e896e72dcc1134b3d91b22f4446083230a361b0c36080eb1176008400e8b3d11f21c043828bf311ea23b446a8be71026205439187250f0e227c364860311c2177446282c704552cf646c8bd111820c8c28d86c10d86008400e8b77073e1c1c4768b3d118a0b1c1158b6b0f092cf62ee85d71762238447283130c7e2cf45de4bf7958e21025fac5d917b12fce191851b01be2b0c09484f10ace05c40d74bb18bba175c47088e5177a18fc42386e70e4e22ba5bbc6e317e623143858021003a2ddc2ec8227176223825f9c6e317e3177c3854bef8b3623825f6c41b0b6d2fae06c814d01712fa6010801f05b22c9a580c023003a2c025f3c023003e138a3a6c20515c51c8603c87210e992f9633e857897c70d8c19d4be1896e15e25efc84d11521fb25eec4cb0a552f6e0a6854097b32ef44704ba39746138a5ebc813113a20d2589c023003a2c4a5c6c6a509bd2e2e3f787870046008400e8b8d044e2e2a5eac3df085d2f4e2c288e897a3007c00e81ad022e1d8c3928bcf906e15d25e6c7231026138a5e5c1ad022d2f261be86e097632ec45de4bc7829a0d4a313c62700d51e36395878c978b19243724789911a1e225e1cb0510812f065dd86cc977f2c7c5624bbd804600842cc4b878c562e1a5ddca570f512ee652b8814976f18fc2db4bb596ca23525d9c63f0b712ec65c48786975f15945d6c6690ded2eae2ba8ba98dca2e9e582883296631be459886fa974b0ad40464ba3902a2e862bd8b9f8e4a20da5cec8190d9a1ca44514a819502229a5cdc5d30d792e6620885b6972f2e443e64b958e5222443574b93891a1b925c5c8c5087a177c5c54b91913a1e9a5c7cb290dc92e36011801d16ee10f45c5c4b711d92e2644e8842970f18b40354767907a1d9a5c2cb790d592e0e3d88b8191521f2a5bfc72511152df63cd876b912a1daa5bdc35507912de6445888d0f9d2dde2e985df11ca08144624b7583360ef23b6c8970ed92dce010801d040a08ac47282c70ba623b25b8c6030b2d2dbe5b587a4960f1abc58386e896db13f424886e496d71cb45b4c8a70dd12d9e1be834c96cb008c00f8b5e96c7223c55185b896c3101c0354b5f8986137a5aec35d0d992d6e393878a96b3156c5abc4570a812d56318806a96a71cb445386e496a3196437c4b4f8d622d363668b4b91122d2644e889a968f1c8c44d86cc968b2c143d24b438a2e1b0a5a0c5170d812aa6011801f15512cfe53887a4967b210c2dc8b3b8e46213a571c021003a2b8c1134b398abe145259bc31515d72bac3d84b358f2a0bd2599c72b0f5d2cc62b3866101192cbe4098b2d8e462cae44486ae96532c1c3574b278d622224592c89d0f4e0be2591c72910312c862088512963f137c58ec84710e6205a58dc819163320f43d64b178fde2c5644e8812962712dc31f843d0dce2c143f64b1186421b0a587ca970f552c362418556961718fc584c6b30dce2c1e4438b059152229a581c60311c12c0625b843c95ff16dc57ecac7110d2bee011802115f3166457bcaab0d612bd64458af3911a21ba578c55d0a291c7638e813a95df10642db4aed8e261e3c1254781910a1e023dec72d0f792bae39688870d612ba616d8ae78042007c17c4ae584562b8e56e878a95c3173c35e4adf8c8a1b9a3fac7290fe92b763938adb911e1ac256cc61f0db92b5e410888d11591fa644287e895ab106c21c4ad389962b4621084fc9553131426f47958d622aa43d3471d8ee21c743ca824a959f1dc44328794959b0b6c1b182f495970b6410282f90b762b263d28ac791522132562c3fb0b312ace23a8ab29587145c2884ac185b2229c456872d0e4a1e943e587b505ee0f240858316957f128c15c808c957b1c1437b4abb8b12006255cc477050601aa55bc4770a7d2ad62dc8225109a22a43c24ab388ee1b6a558c3b507660232557c65f155b1c0c37b4aab90862aa644e8888954f03dc07a8a5e954b1edc551c87310a52a8605d84dc953f0ed42b386fe953b0d3454dc19b0a752a660a6853a952f1c9c4234a9581e60c5a549c3fb09b52a461028314951f03cc0638a8d89fe1374545ca8110392a262b1856101192a1e39187a705ed2a16391881309b92a0e06084dc95031cb44084a75800a077453a4a7f8a9201aa53ec38114d51d1e3a3873b80ae1c5e38b873a8e231c440024a7b8b16163400c4a79819229de0028a7580ae1c4444a873894e7221c538c8a90f6129be3a28895100929b642685b694d7188c310806a94d3115c533c5610a7129961d486e694c7180c530c36d0d95297e105820d14bb001403c8715112e1d1a52dc74700f129663648a578e4a227a52ac6a70d5a21e4454888694a703642794a5183ca0c1a527c0df09e529360a7800700d5) (ReplayFast.packedGroup 6 0x1ca603f807b00ba016439485710e021562394c7290d8132c61c886e8995f0d543664bb1976231ea656c1db0b3132ae2e785d912ca25b41028ca9858e08a2394ca8d12aa2564261807f00f6017402c85710ab21c0439489490646329e4a08ca581e606b4651c4ff1943207439688330ae91ca635e8955013602645478941024e0c9405d894518f60b6440c87290f5a0be417b81db06aa25842cf86dc951f130c5474c9d835a15d2546c95500fe01ec480805d00b215c42ac8c9d12e21c045468105129203ac4aa89590986026c04c807b1202041c16c8013016602dc0978325128a327c3dc8729104a13fa64fc07d00b60c6418b820507220e7c1c9896512f2253437c83530cc60982546c09b013201ec4808a8d193a25c40828323025d3276075895909862e5427f4a8d81d6256405d84c31519326e59e88869927324c4434c99965e31ea64bc0f309fd325616c82f6972b2e544124c9381e61cb440e84fe9903320417b4c8f80fa016c37c86f70dba1b6c64783431923072c12f4c8f80fe01742ff853107d2116a646c07d00f6322e1be83b69913027c04e86530c321a7a643c2c70d0532161aa82f49907130c26d4c81967a1e925e1cbc30b2d31fe31e86f698fb0c8435f4c7b8986137263ccaf70b2d31de0d68be098eb11742a04c738e061b72638c7030db531be45983c90e571cac3ea4c6d8a3625444a081ad14fd31ae0d6811098d30b8418b4c678d9e295e52b884498cb12dc3404c63896e1a1a630c41b0b75317e18a821f078d31761fc859498b70fbc209843898b313343884c5781e631561c9831698a70fac27a4c518c021b82627c2050b75313626384c914ed312e2e987070d7d31263d888a90ebd2bce5798762988f145c4a883fb12a93116002877f0e2b225c38a4c43835a0f3a620c1ab0e8f1d1c03c4c3f8822140261ec0f30a0130ee13a826f079d30e620d84b70d0221ac536c8a914d930de16c8316986b06941ce83cc98670c841234c31898625625afc0c716bd30be0d68578985b0d5c1e44c2b85b60d5c17a4c298e72015a613ca591115309606384dc8e270fec2ca47118e261c42611c41b09f9307e60f88909843228c60fcb2309b9307606382f698370fec60cc595163a136a207c8950ff10e2e1f08473081d0e261c580650711303636f86dd0a9e2e1a5f7c8990e5a229c5324bd39566116a580c47f08112b8e23f840e95bb00e401e8515123929fe02081168f4f284c28b8a028f17150429c8515016e152c0a7474d8a9629fa2e8cbd11182006c45a88bb15ba012c0758a81118a2b8c46c8bd311aa17443d388c901be1d34092819f00420074358888f0e4e1e2c113888b0e4a1f3c18983c90fe70d54182474d9502174456e88c511a22b8c46c87a71192008400e86b1111e1c9c3c5822b058e23b401187f30872104421e84a915aa239415e822703f622243918843110e1cb44538bd1118230342e5869f0e9a3062572c5190a251e9e0118021003e1abc572888911da1c8c3d3884305fa0d541b688f50dba18043128bee95bb2b8c46c88d10ba22a040118021003a1abc56e88871112223c472872d0e461c9c45388430fe62c0447685d50afa23842ce843d0c0212a46068698979b0e4c1e44ae397a223045e68a8101d62b8a60cc60117dd30564098723106a15d2571cae30a25301659784de95c723442088ae298072dfc3554ae3804600745714afb90e61fca56ecadd15a92b8e21c8add95ba1fca2e8ca810ba22fa4464474d8042007418f88c50456089c163820511da173447245d195c62a04359888f0e4e1fcc2e888d115aa2c0457d45d1982a2a042e888d50e9a2f4e5978b648e9b2b8c54086b311121c8c409874d11161c9441b88870e5a229c60145d195c62a043548bd1118203ac45d88b50036037c2e888d90d5a223c39387f30e9a04ac468804b15aa08e447284f10616175436b870e8e9b2a045e888c1063e2314572874d15f723b447285cd15f623822e8cbd11182037c07588bb116a006c289851109e613c425083df08fe10bc20585d10096049c0b88c0495c72b8c5408c150d5e223c39387f311a22b545e988e4982f0ea43744ad58046007456a4c1597a2230446c8bcd8a322f3446a4c1385360f325e6ca810046007c3578bcd1111304658a888895c72b8c5408bd1118203ac45d88b500361abc443888911161cb43918725114e204c44d883718062d9446a80df025604a402584f309e211fc0b8806b03d60c2c1aa83830d9a23d2601c0eb11b2304446a8aa911ba14442ae8c0298232f4446080eb01be04a4607c19f0ae92b8e5408bd111820c7c4628ae511da008c00e874d0d5e2394443888f0e5a1c9c45387f3181a234421c8ae3082207ec2e54c0d8c7a196447c8c0b873e1b9a572c021003a0b1c5724c0786461b025ffc3230d7d2ed63648b8b960a22625b9c51b0d852a064788bff17a2230454088c9180e23645c58021003e0c9446282d905f21e9c3d687230e521e1c40c8b730d7a14745da4c098ca62af2603cbd11182146c3608bd11182146c54088c90042007c19288c505b20be43d387230f0e1af45b9c021003a2dca602c18f035d300e5fd88f897ff2ffc4784c01915221025ffca811192008400f82d905f21e943d4872d0e4a229c44f8bfb11f21c0447a8bfd86da1b325fdc39f0dd12fe656b84fc97e7)) (q (ReplayFast.packedGroup 6 0x145c65389589aeb18946394d7398ee25426b5c7031aaa1bda6b2c4cb192d358e65989409aa718f434f4d3d974e15d268cc66312d12e860d68ba09a1b17ec37d4aeb95d60c5a41dc57b0e5b20f441d472380ba01642ab85fb0de20e44394872d157a25c4357896911121c8c44d89750e52240445f8a7b029a15042fe8caf06a11cb602c805d0ab225d4394890100b622fc4b6870f12d229ec2bf814d12c2150430185fd06a20d541c786d10e5a226c4a08723035a1f341e44a8d802a053463a45fb8e5217ec4b488438ca61bfa392c72501761ea417b45fb8bf61ca403e807b00b6016437f834b069a2a340a8801310852a360a68a8c99e72d2c3684c278c0616522fdc6d70e5201fc02e80590aae309c38286ff151a00540a6854106a617ec22e4a8d80fe01f448088bf151a29ec3384c278dae25d41aa8b4f12e1210e2fc82608e53309c4b68d531a32343403f807b0e521bcc2b5853312ea33cc69e88348e5b026c04c83230a3a34e2394cd0d12b235944b887291aa625d403f807b10861af428e8ca7128215ac35280f3035a14cc2ba8833106a1cb439187b111360c5c5ae86cd07222534655c3550699210e3948d0d12b2354c4ba8d6512e23464613896d00fa240402d88bf1ad625246b1835506ba25346ba8d730e46210c655895d0a660d440e582610afe29ec4b080d90c060c246bbc1cd0b2d32ae2658cab0d92180c4b04d73984e35cc4b64d75984e25b444d87231ae720d46794d6f896e25426b1cd6f128a0b1c366889b0e461f3443683c707221be431e8d630d0535ae1b682d91ade25146b58d7197820bd26b7c8fd1176023c2ee85d712c225944a8860308361b4444c872d103a213427e85030b7616dc2668641154d35ae0ed896112a2173c4b28205083635aa6b6c81d0e5a22643664d6b8d9a35a66a485ba9957329c35e8c070bba25044a88945192e0104413878d1955329e28e8ca69acf0d8c3664d65965a354c4ba8c2712da1b246b1c6031abf33044b04c279aa625d468c8d0d00fe01ec61386f30e0a15ac4b885330d5e222469ec723113634f2613cd0d12b234646a98975013e02746af89711aaa1a7c3558601184d357e6aa8d5e9ac32cf44194d5f92ea027c04e86a10d3e174c2ef860112ca25144a88205083616ec6aec84d0e5a22643644d5b8c0235666aa869e9aaf1c8c44d86c89aab194c4b44d539a1a1ca403f807b0a8a15aa6a8c63f0dc9353e3568603184d35361aa8b4e965b2cb444d4d4b97f60db469b4d49958e22626a3c6cd03b635064528b3305e934366868d199a3201fc03d856f0a6635026a2c681114e350e454886a9a8325d469fc97900fa01ec1de8bfb114e1cb444c8d3d8d9a0d541ae834d129934ee35487089a73037c0974d3797161b3269ac6c91a672e2c3724d31984e1ab2697c9690b0a2592696c1ad06da34ae2ba8d298d9a349e5a488349a331ca403f807b0a8a15ba686cd0d12da016402e855d0aae1ca468c89711a4b33ec4a84d238726253268cc07f1202016445f87010a2e1b0435e8d19128a0c942ee83210bae348c2898bd5085e13cc00a80e29a4701ec480805d117e040c00a80b31a43102c2794b2181d62c8268fc2d905e934761aa86010db9346e1c886f89a3334644b64c018176300268cc951096e0b1c647872790e21c9c41c85729a2f0e446888682991f1c0434386850c0218f464789689a2b1ec442683151a2716e41c88d118c7a1be2687c0d90611343602c805d0aba155c684c703193134161e085749a030ca406f832c98030fac2794b6983b6165a5a9cc010f611ca602e80590e522d4c2ae855296a73344394895500ba01644bc85530a6214cc680896d12d22da404e809f0c321a7c31e8d0516a63422685c5f906a534264198841110e1aac4b885df0bb225444a2896107f615d42cc81ad03b625044a48d078a36301a5b4cd050c3201f402d86d70d1a1c1c2ff897103961aac12f8887069a1cb41c88b689a0b186404f809d1a0618f43518707171e25c2681c09f013a1a84369869c9a0333e44bc4cff8c02165267ecac7102133ee6768b9f973e1aaa67cc95119ef33b467acccb106533ce676895099e3031c17c4cef840a16e2676c4b70ae533ae396887905b21a9a674c2050d4e16e459dcb3b10f5339e1cf8ce597f6338e18a8ce1915a1ed644687b499bf22b466ec88d10a1336e0ed82f519b32c3c5624cd791622c8c26d4cd58c3219da60fcc1f0d61334e30c896899a3017402c85588e5301fc03d87290ae1333e3578ccd910e332e39688a717f51ca602e80590e521562664c20b0b71331e0928520998b106c25b84fd1987207439688330ae5324e412883d0f711ca603d807f0ad614cc6498728998315fc4b44cbf8246047c05c4cbd802600542c74cb7903e227443d4c93992625c43808cb7197716144b44cb792aa25642618901117e259465b85810b0600644a88521083613f440e88230e5a1c9c408885318f602ec05c811f0d7e17742dd8cb9840a251265bc96512aa25644b08cb592a22a2e261841b07f613f454584da993332244b44c9392aa256435784c3120222fc44388890e5a1c8c40e881309fe31ec07580bb01722aee53d8968951b240445f858715751ca64aa89590e5225c454684c31932250464986ae9933026c04c812701763262659c1ad0d5e15d45cfcb9f1115) (ReplayFast.packedGroup 6 0x25d44b28951083629ec2db8851111a22b437289791aab355455e4dc78c021b2253dc63d14f625a269fcccb113129ee55e88bf1202017453d858b081613cc05a8d3e8e4732ec4b2872900fa01ec6e3863d0c7e1c8c6cc4dcd858e1a1a6e3c5fb197625944a8841b1b8e357a6e5c5fb1b932fb44a84dc792ea180c65d89651aba16da6ddc41b12a136b610285bc8e471c8c4bc4d9f876e1bfa6ccc63d0c7e1bdc4bc4d818c2e25a2391c7230dfd2056446881509b5348e3018d229ae7223440a4d2387f6136c52cca591029327e3408abb9aae21b2422cced12d91eee3648a570b2d1ec644688448bf725a4394887112b22aec2fd89711ae6145407587bb12a2146c4a0854512aa22fc4808a7b0afe163405b80b312c2311c69187b1158a073464f894905b2031c18b8d8109c5327e4ac87290bf625c46b9851501d61eec28d894115760c2418383550dae0df4190894d128a06b41e482e11706327a3d8c841108e22a443987b1102e136c35283169ae7240403f83e7197610ba3ddcabb0bf625c43dd870112b21ca403f89010dee143c35e85c5194d214e4568763911a1d8a3ddc9790e5225642fd89711576143c208851100fa01ec1de839f10a61b5c383896d0f76367c3614d639b5a22ba3ddc96d12f203ac6b183170f761f5c4598dba9ac70b641708949129a0c8c6b948538e5225642fd897115761444287839f0d821af42e0841101d601ec48089651b8e040c19183251292251416c8205062e1edc43988530b7a358c6cc4dc7920201fc00a842e9b8b076c5654abb957617ec4b8895900b2017428b85589b870e4c6db4d0d873e36da55dc8710e5225642888cd1117e240468680fd15753436288807b117e240403f805d020602cc2798511002a34342bf840a9b8317f42a04db785b2340c5fe4d3b8d4a1372584c43b113e1fc644687f08bf7256458485fa974301f402d88bf120236da2fdcba112f225d42fd896d1a761abc04f809d1112222c44e888d113622b436486010d3e18f46054dbf82c215d269dcba11a75340e44f87b5062d2c264ac85fb12da2e844bc87291a061454075839f00fa01ec45f890116121b5c1de86af110e22a43d8831712d20b844a68a7b01fa35ca584c9791ac62c22684c7d70f75340e2fd896d1a0634226dec88d115a1b9a684c90100fe25a42c5842e9a0717042e38d02974317ec4b68d09174136be20880eb0a292e862fd896d1aaa2e82686c015016e31d25d0c72912ea2e663558889113a226c37b878b96ba36ba391c723076d17ee3c585fb12a212dc28c89410d562e84445478b92d21e2c668807d00f60ef448085850b161ca403f8b99085e14525ccc8bf120229ec438872900fa01ec05b8541076e17dc2fe86f70dae0d423c5c87119a21aac445888d115a223c43988531a461ca403d8dbb12f21bfc686863d12d216142fb896517321e2a6ddcdb50dcd36e62fe83529b6b18fc6974d239a4636d26dbc1cb14f60982691c3911a1a348a6dac39f12f134363948d0c9b67005421481030a2936c633186f69b4b180c38945fb8bf634ba57fc3fb09c517ee6d280eb0bf61ca42878dab12f21ab44438aff115218f43d886ff0dee0e4418b82e11b5f1c8c4a64aff88222bfa6d6c87310a616da6d5c63f171d36a64468da7915a302a6d2c7290a2136761c886e68bf717ec4bc839f161634ba6b9c07b1202040c646c0b7069917ee39488710a8a2554355888b111a20dc44388a90f62222444e88130a1e14440758c8d01fa35cc18b839107261bec2fd894c9ae722fc48086a505b20b8426e8949129a02ec1be830907ce071400c4c8d9ae62502438c05900ba154c4388971191a3496692896c9a431c0c32c86f69a33106c67cc4fd0b6e33565518822991b323443889711b3a1c0c6678978991b21c44b88d9d191a32644bc4ca787ce10ba646cd63171d21c66ce8cc1194e1ca467c8cd512f21bdc6aa807d00fe1bdc37d86c11a3219c44b6863d072222fc02e88710c021b741aa8c8d0b1625246d187cf111a0b643d482f701763482438c6bd0d8225b44a885e3096e0c94340894110e206b443988390af535be6c787d099ab36743718cf9194e35bc4b68d631736259437288ad111a214465c809f013a01f403f8d0319aa1a8a65cc5df1971358e04f809d1ac535be6b78355073e2fec45388a90f961b046d1c3c9078e06b41638941064a25123eac7d50fae20fc2ba4d6f8dba18041cf8da312ca18fc37488af10e621c46b786809b471af42eb8951128a0b1c6318ccb10d536865db8cdf0dd133e66ce870112f21c1c67c896c9b3f1ba4456888d10a22edc2e089649b3b016402e85569b372cb45ae4821911a208427e4d998c7e25b26cbc4cb184536565ca84fc9b2722bc6c8c6851b1f21cc4384cb9997216e26c6c41b1b1712dc21b4d8980fa01fc2bf857d0ce130463558c1109b5361e2658cc49633189404f809d0e0e1764351481990322c6417b4d858c7e106c5fc86e49b0703cc64b839f19260c5a6c0ca711021347668e83c69aff0d5436e4d7d862e2a9c18a47498e9201e26b5caff0d551fe644a87f90889329e4ae872900b201742a98557194e14744a889711afa25e4358888b111a20dc6768d6b12d935f628e8d7b999e25c26b1c63d1af5329e6b189710a2e25642658ca69af7334c34f4d79906e22344108c96994f))) (q (q (ReplayFast.packedGroup 6 0x382e0e181f89c1315fc2c18e0784c20d2a702c0f31305380e5c586ca9c0309fc1a54dff8cc61bfa6fec63d0dfd29be25c8a6f00f137ee12e834a9bf30fac2cc4df78aba1bfa6fac2bd1be707ec11e4df18bba1afa6f7c6030d9537b63018de89a871a04426cd43109937ae26589f49bd31a0c6f3c6cb1bcb2d24436463580f21d1439746278c52189a319c63300d218d26f1c0790e8a1e6a3f2c8950fc9378617083a90675377603380650c6d375e2a286df170314ec29c828f02d22acc03543bb832e066c56143b98776021c1dc481d835a325c1e48b811039375620d86ab1936140a6dec89f106e36fc3664d5587621ba26a2cd4514c930666de88509663153c2a6806a95fb019c034838695bb1ab4558cafd0b752a26183830302e60392345c35d13a911f623e84bc83e707cc3458081010624345448c8b18e618644964a898d161c1437c8653125921c6170884787260c52348c5df18f91a2e6f08a890e0a2cc46f087051512211c33082ab1bae177c42382ab0cc21c145448de11bae1a4434f86010d1607cc6ea88711562239c4de8a1713ce2e1c1c28c0d13f20fec2628c1895631c145448de11562211c33082ab1bae1a4434f861913aa1c145448de103e61a2c1c888470cc20aac6eb86910d3e18641708add040a23ac4df8a19170e0e1418a8c0d0f6627ec653c89d098a21ee43d86a695bb18644d34a4d8a2e3552219c4330ae521c62ec86910d3e18645124847951237840468567032e37846ea8ca68d173784544870509f2157437d86f718122b74330808d0326065c29d85410a2a152452641f39baa37843828a8909f207cc2ae86fb0dee2b743308ddd011907ce1758dd50e0a21c44238de3001e004445c89250bb2189435f86bd0db631cc28b817716021a2c1bf85530f5e11ec0f982330d45378e6f08a890e0a2cc46ea8871108e37845448ab10d1631cc3128a249bab378454487050cb234845cd85d30df2159c28385cb174b00ec5d248719bc22a2438286190ca631cc37c8dd506862ac42ff801117a5211e6f087051512211c4388ddf8cc2226e1d986f890e324b444d48479bc21c14544868b108e1b7c63985df090612f44388dde9bc315945574ddf925a02342b386fb1bbb065c6534ddb87f627a2438c2cf0cc21a82423c8710a2e1a2c63986190c020b6442348718e0a1a2c63986250c32180454486bd0bbe1a2437b855d1aaa0b6442388709aab3034439c027005613ca423c9a71aaa076c2cb884710e6205c1ab89cb1392273c549c4c5152521c64e8835705b63742345cdd50cc2197c3298a890e0a13e434588710aba152437d8add011a064c0cb85410a2a29361f2845c90e31a2c0bb87051512375432f86610ca621c4034892d011a159c37d81971586154a438c68b02ee0bac1c347af8bb216c2345c7051512375416c8c71051e189431586890d7a146c345855d0df614ec0c9816914991a2e35486c710e2194c3d78a250cb20d541fd868b142e262c26280c71032136a6ecc6db0d4605dc14383869bab2a2438286f70df215942b38dd5076e0aac6ebc69b0d4218ac25e4dd58e0a2a2437c86f70aca159c2ec85df0d220d541db82ab0d3e180430c82d91ba328946aacd99134d345666d89e69933145c27846918d2212f423d86da95131c1464c489b811a2ac42b386fa8d171c0c63886890d1618041aa87af07f6336c2ca8841108e22a443987ab05ee0bd406381cd120a230c4bd8049048207ec68a47af98e20d5433088d3122a26045c380c702d20bdc54487af13c61f5c262881b09b921c632c865f0cc221c444d8d5518e22e646e886890d7a145c3298a0a9b33076c6cc8b689ba324d4507808d1ba213d26e9c93501193746040856717aa1bec6e5c1970a29355632989fa994f329c28a489b8ca6226c6aa89fa95132a2429d4da382d214fa6aac63d0cb2194c32f8c711aaa368c5174b3b88361a9c59d85b69b4734644f44745912a1d126cccb0f05e935565cc862b0c02132c27a83eb00562e1c65b81690a7e278c50b8cd188362fda65bc3e108b92fde2db8bf70b292e660138173170d226e3298a2491171a9c65b84fc90e31c0c3828a4690c3009c01584f48e5317ec4ba867712c21ca44b6860312ea34c44b847398e1e1bda394c9650e7225e42fd89750cee25c4394865917311ce62fd89750cee25c44b0808f11761aac444888b113a223444d8837115a1b3436485730aea1b94374816104f2180c3068b93054a015c3268739112a21822fdc9610bf621c42a28955098619dc4b88cd1182132d630382c50d0d323e16d82f4908b136c58e85989027335427e472387f610dc58b84da8cef19dc422870110e21ca437d83910e4625b42fd854512aa25a42618cb5109e214444e888d1026323c4b084db19a30fec4a84cb58e4625b433b88450e021ca465d89651b32372a647c86f0f9e1c0430f86dd06aa368c35f85dd12a2251425b82c7191d229e3038596908b1c8c65a88a7115220cc4228950996b32ec4b2872312f235444b64b198e021bda391c8710cee15144aa8b1912c217ec65d8cb512c919de391896d19a21ca433b851d128235544bc8dcf835a29ee67a85748cef1c8c4b68cd1197617ec3948a7b0bb219dc4bc8d818e0a1af233bc72312da1ca42fd8cbb19a229ec2ec809f013a01f403f86e31b021a742bf867694f7) (ReplayFast.packedGroup 6 0x3ade066871b0ea93ad62e986be9d671c643c9824a9d33132c74c89c71d630e643748eaf915a3ab617087989d5704dc53b4e9989960b6c74c8e89135d3aa674386e89d4f1d4c39e4ea5896e10ea751c097012615e2750c2d9101d1ffe3b887ff088925764ae8011001a003c4174e9f8986295274ec3571d370b1c47b47f98ff21f7274cc4cb1d093a5e3ba88109d2b0b844074e7f9cfe22aa749c4c31d0d3a460bf80ab02b204e2747c57310663a365828c169d171d743a44e89982e3a1e40788aa9d0b0b6c3538b3312093a0e01a848f084a3a0600287ea9cff2c5426d8e7d87f6278273dc4c31cf339dc4558c169cef0b6c4074e7587fa136a739c4450e321ff25b7c39916de2412738c76d14b539be40788888ff71fec222490586ae2412736c2e1062939ae12885fe9cd313cc1ef85129ccf15942b380109ccb394c1f385129cc70e4c1ae83c69cc312d425787469cbf27541c9833a9cbb13fc72dc0f31319396607985029caf06540a84e5580fe01ec2b74e53807a00e42894e5183320412727cc1713a9393624b84be9c97263c6e6897a9c9306540a74935926a28e2723c4b7008210ea721c3a9067139064d78c4f146d382e25286750adb021c2b845698ada02242b44bcd810a02042b8493d8332041a49cc1c50605012e04c804a926b180c51249318b16163400c492d89e605d4276491580262452494cd670d92180c4dd492586c6180c48c892197761b2a27dc205101e16ec27d8318923b0c8c4c781ad179924660ed8acc922b0364488c307060a0a2c0fa490d88b211442988909881613b2482c2db1203076c17a48ff87260f1a47bc2e10726081418a88df97060f1a45cc2050452325c02248b583b2165a454c2d91c8500664778018912b236c44a488d91ae2232442c8f71109220e4798882910323ec440487f91d621fa43ec8d310f921ee465887a90f3230c43c486591ce219242dc8e310b520f6463883c9063233c418482f91be20ba046c8bf011920ae45f882a905322f44144037804a00da016c8b700591f2600d87c8913b00a47054897854e3902025c025009501260128048808b024402240438122010a023c091008d01160178044808700bc0214047805e011a046c8b901190046008808c801f003c046400d801a023200cc9310031225648e8018911b246400c488592720062441c9350031220649e801890ff24b400c487d922a006243dc90d003121e6482801890cb24a400c485b924a006241ec909003120c64888018905f248400c482b92020062414c8ff0031020e04180188103020400c403d807a006201dc03b003100de01b8018805b00b400c47c9916a0062042c085003100e601c801880af1f2402b40058f9200123acc7c90eb101e641880788e6f20c439b475790621d5a38fc8650e3d1c6e432871a9013219440447ff90ca1ffa3d0c8650f411cd643287348e33221438c477b910a1dea3aec8850eb91d4e44287528e67221439944d5912e1352412c89710b51fee44b87fa8f23225c3c84779912e1de23a8c8970ea11e3e44a878e8f3322343cc4743911a1d0a407c89d10f511be44e846e87bb22741ee427b913a09ea0e0c89d0381203644e882a8f7f22743df477591521dd23ebc8a910511cfe3eb873e8f871f5c3e147698fae1da2401c83d105d1f6e41e88248d4f220c35347d991021a9a3ccc87d0d4d1dd643c86a68ee721fc35344d5901a13523a5c80f09a911be401846e87bb1f641ee47438fb60f7213dc79904f507063b981c08e7f1dd40e040798e9601e202bc74300ad1cf639e80568e3f1cfc02b40058e3e001238dc71b00091c6638c80048f77180c3dd4aa780622a9a52fc03314bd36ce0088db281f300c407c42c9812a0b22066c01f0199033e00f80ce83bf00840ef41e180420782107c033041d108e01a8422884b00d42124401804610021ffc02307fd011600e80448087007402144b9812e12e2023c01d008d032e00f80ca9c1709fc7054e41813a390223ec09f08f92f5601e8bd499131c0c6444b0180562c02571c02b15c512fe04f84be885b00f42164431807a10c2217c03d085d1036015840c809700dc02544c1813e130225ec09f0979038e01380e281cb009c07240e7804e039a169c09d05a50b5e04e82d68363026c0d841b3813606ca024c03700912afe01e8abe820700e408141058072041210bc03b042d041e01c8106881300ac20440e9804e03a216ac09d05a906be04d81ae843300ec10c421b8076086a205c02b081507e601481f883eb00a40fa41f7805207da706c0271c1932de2398cb6871700ac1c54c3f86360c5c0fd86a5187e172a722c1e503d60982721c2e303be165a720c27d05a938fe0d683c89c7b05dc2ac8e3b80d20e3a71cc4570a71126634d84990d4538de22b84a69c6b2e9c2bc4cf399e61aba719c3af0dcd38c644986ae8beb17d429f47a9911a1ea2717c195069938b626589f29c57186c30e806a9c5329ac36e4e2784ae0d2a3a2c74500f1389614182609c470dd43664da9854a0a8c18a474180ae20c43a048519b522142710c2d901e60c6464985029bcf379c3404e1f81d60c6270ec5dd0d85386e39887158e2a001238bc0570e2e1e723f0c8850fc1386614c82970629385e12d834a9c2b0d54709c0bb05ed38463528c969c1f201c3efc8970fbd383605a816701cd)) (q (ReplayFast.packedGroup 6 0x18644df4f7b958a26ca78bc51b1e2d3de64e0863f13793dde06281169bb30cbc4a488cb1ee60d5437488b111661cb439583c7058e270431285d91bb212a42b94f758afa26f27b9c6df0dba18c43a64f7187f610e27b7c3fb1ed630427b6c0a3062d3dae26384c90e293da62bf8a3c87e31d143a4871907e230a27b2c8ab0dd13c663c38224949b293478c87569e971ccc0ff8045044d3c667a582db07263c644ca8f6386ae39c278cc393135e3d945248977127623e416d852706ae3c6450984c31ed20d8477e8c8f05ee073c060835705b61e643ba87c10f9e204419d846f1ec53da61ab82db0f4a1eb45c88a710f7a2c8c3e68317062a0cec23783c9078e03d40fe815905863d8e7b1813a9e330d5c16d8e9d0a361af451689050f4a2e4453887cd062a23fc1028f189ecf130c5094819903231ea7b2c977127623e416d85270d5e22244498b1517221efc39583611dfa0d5c61582f7039e03047b1839308de04ec19d4f638ede1dc438c83f10e3d3d8614d82a304493d6e3578889162a3d6a7afc35502620cea7aec74518520ff42714f5b8e8a1d2461483f10e323d6626480c1183d0fc626383f109b53d5e5bf87c098bf221c4498a710e56317a745c3171b523a2c07c4f55972615ca7a9c2db06ae36627a5cf4b00ed3d361fd859c9e97305c7a583ad1e993d2e2938f4a9ea3031c57f4f4f8eba03e418b4f4d91661cac2374f4b915a22ac3df88b30e561ea41b082db07320d5c1e38c8f05ee0cec19c82bf0586073c060871c9ce3031c721ce3f06bf2e5c17b407787321ba4459872b11561efc45687a906ae0e6448388c51286149c647846f06be01da3d0c4c309fd11be1ab81a507910d7e1af82db04d6390a220c0f312f501de45687a906c222cc39588ab0f7e0b6c1cc83571ce20f1c19d8339191e0bdc03b80a5037204ec3b787710ef61c643d0871f03c20fd416484410c0a12d42374f4989861e621b0c2db06c23d1e06482f69ce322cc39588ab0f7e22b43d482db07320d5c19d833905ee0f1c052813b052a39c27a2c011001a00ea7a1c2f702b60cea7a0ca3d0b0a28d279fc4b11e7b010421e4f3b8c0a12d43404f3983b61e546474ecf83b61672766c5271d9929363ab8527149a292c60b8ecd91661cac45587bf115a1ea416d839906ae3b32526c32f149a25e44308a029baf03343a9874897031b7c5c086da949b0b6c293839906ae3b3c37448618a8a1b7c36d828f10c2375c526861f0c5e01ac0b481730a7e13d46d1c49d196d29362a286df0db60a3c4308dd7149a05cc0358ab30a7e02d47244a4d851e151443084f50902102c03583e11b451d5e5268757138e26d44dc8f3785c2305c2628e869d331f0c459475785b6293474c8757140628842628f3714aa292279bca03098a26bc16d8e85145a3a744ca80c7184a206c5998f069d3b146c35e85cf0bb228dc74e8a449e3328dc16385d314891d5e52687571e313bf616d8efc9e6b0be4799c4d90b311d5e3ab8c169e6318fc5324f2f8eea1e9259fcb3f12093cb62718f2b87f6278a40ac3fb10293ca625b8ef48eaf1d5c5b78f279dd22852792cced13c53c8e26384c90e211d5e459872b11561efc45687a905b60e641ab8e3f0676323c17b8339078e04cc09b81cf03ae0afc12587970eae0334790c4c50f313c7e676898e9e3b27f478dcced13bd3c664d0899d098a39e2779cced1335293674c8a4d1de6265c4e283990dd222b445788b30f6a363c3958f191d82270a78cc5171e2f39b410289bd173626cc4e082c711fe0d5436e860118c53c5626987189de7293475f8ef29e27184c02b885e9de70b6c5268ef309ae268c4d0839906ae1ba445688ab11661ea43da87bf0e560cec19c8e3f026604dc1ab82db078e323c17b826f1c3207545764f118a2e1af2787c963124e1d1a786c1db180129367798e99149a288275dc0eb18a929364e382db149626bc4bc893b11f228b41978ebb1492145c48283570f561e943d68b91152e2a8c39687cd11fe0b1c5228b9b146e27c428b86bd03b616cc6cc85e30eea1664300846d0cf2293426984d10db605dc1c382670866184c2dd885903fe1c42600cb891722166460082f89d773aec5164f0b89a2203a784c20303fe2972779cef31db53c1e1ab82f69e0b12a434f4f038a3213b2779cef3182e22b45bf86af1e0315fc51d4eff896215ca77ec35f1df7075c17a4ef39de63a6277cc2c718853bde26984d1026a2972779cef31db53bd616386849de7145c35e8c1711621cb42bf85d91de315cc771ca39096e27a274ccee31d313bbe5088e7b14953bb65eb84da9dd715fc4df4ee98afe2862771cedb1dc63b9e2bf8a0a9dcb18fc5d48cec9dc715fc4df857f1d8a2862770c1770aa536162618d8495af2b5c3724edf95821ba276ec72b11653b5660b83a9040a3b5276dc57f147d3b6625587469daf2cf44198cec9dab33847364ed3993a25f2768c2c7078d3b3e45688ab11661ea43df872b1d9b0bdc19d8e3f07920564052817d02760334765c7530edd3b261d483169d8f22ac3724ec5899639e2761c4cb14a92bb60668aed0e9d3b063578e8d110d3a6674c89a3137628b475fc2db182e22b445987a90f6a1cac1cc835718be323a75ec3ad07561d1a75dc9af0f2a241274cce991426267c5b789b69d73042c2ba4e999d3228844d08b6f1371) (ReplayFast.packedGroup 6 0x41e60ed9072a09b41342ca5077971221b283ac371034e0f3a839c7b10b2d41c623283fea0df0fec2629033a0661652836c2dd0f3129d60ea8a7486e70dcc30786caa0d70b7440750658c7e419437250698b2a419e54b88a10d9141963018bb4a0c70d8c58dc2f716361372830c1910205417e2c3905d8b1221fa82dc4cd0826140282cc0bd05be0bda82bc36d0f521ec417e82f5018602f416e85970b32183430783ef14ed2d8627884f302ee2d8282ac00f002200e2829c89f1acd4146013802b09ed413e28984a117a941361f584ec9f0f025c0488f86a097131429550498166038a823c0c70f29044e00f801d15022b9c08988c0a08b180c34046118e821842821c76b1e7d410644c87d70a511f0e3e188a4a07f04dc09980cca07b130c4ce503b851e0e1a81cc3df081540de66e8beca06b1b9431f8a2ea0672a5c3b950319b1e1a02817c097012a1a121d5c3ab0c8e1b9a5aac62f16a940b61fb8436a05700d40188500a053015c405502787fa18147674c5f920a2852039cc5f138e3dec03950258ba61b0a811c6090d9140861b386cca03f20dc6de8eff1851407630586caa037349c364500987de1c5274ec3650d951936434864c80e7317c4e3899700e62714804870713820e6416389b3096e3a746c986e69d3b1c1c4e08e9d138d36b631f86e7115a33746d64e9d8c7e3a7280cc5851379405e0d683cca02b12c42bd5013840a39b2808c6070d05403e0ff85b8a01b13b4805c3e108e6102a804cc5f13863b044e350079f8213d2800c3991c7d317e03b900118bd40166938576a0033d0c80050038bb21c2a800c9af13e23bf41b189af12ee24ec47c8d6715da228c45284b109561cb43958fed0aea23fc7ffc73b034a0afc52d4c5f80ee26bc0398a4b18be1c1c5228357058e3b6c7ff4ebb9d7614427ffca2d1ff33fe44824ffd8e661cf27fdc1ad01993fe65c887cd11fd3fde395883e9feb0a7421b4ff3896a11b43404ff1898a136a62fc077135e292416d83570d5e22245c88c2b0726317a7f7c4131d7d3fb60d585749fd7028c07c4fe98a3213c27f3c54509e13f9674688989fc703ac6db4f21896e266a5ddcbbb05ed3b36452872b1e2d358e32484191ac62f1275fc4cd09f92bb66b38d270ae5217604b8e608c232174308429d967a1fb2135c60f185101de75f826b133a0e6416d86e9115a01dc79089a084d7135c75f83990dd222b445588b30f521cac7e78ecd13420b6c1ab83990f7e0cec09b81330672339c64782f7053a06f41358aec9d9b135c7664fe1898613f27efcb6b0f953f7625b86849fb70d5c7684fd9982e22cc3958fce9faf0d5417b4fc39f8614e27eac75301993f4e25a85729fa305fc18b4fcf87323f361ab8e3e9f9704cc2954fc9808210e27e3c19501713f167e0853e9f87065429f4fc182ce02d40714fbf86ae0cea752c035005e3a944894a73840a1ab45398e6c9f7b025c04987569f770d5c6f04fb98c3e1b827dbc3a91ec70b6c7b14fb58ec620da5cfc04308751d5e5cf857a80e71d5c0398443115509b61b286cb04da0ce27d9c60f11693b261708ec89f630e6478b407380e6305c4e34b37840a2cda7d7c47109793dee1d48bf916b93c5e1ae8e3e9d7325240068011001e21ea74ec9bd123316144df444396922d720e7cac507f618340e88c4d09b501ce3ab80731e2e26bc1b18d6711321ef416d839314420cec09981371ef6228c39687d7113e2dfc3da87a9191e3bf417b8919039e28b43578a4908863ae418b444392ee24ec47c8995019a3a743a7875514261c4438f84cb088614a27d6c9f119da2912410c8ad083620827d5c9f90c7e27f27bfc4630ae501ce7bf8f17135e149c3ab839300e63d0e59988a51acd3cfe0c180ab027501ce7ce8a491e8625dc47c82db06c6323c77e82f71232073c5168d67113e22643da87f10f7a0cec19c8fab1e7e01ca7d5c0a5019a1d3c3b58317030604ea79fc0bb14063cfc3d389f1008212c421d841b0afa28da79fc4f307d63cfc4f84fa98956105c21d4fa7895610da14fc29f04951e563ca82f69f4b14743604fa3801e20f27d0c00f110501ce3a080729f031ecc3df833a9e870b6c1b18f4280e73e043cb807304953e7e35789329e87388c44f88990f521ef47a14ea79d4e03327cec6af11123e6e5a48d669f33228c7cbc72d0ae93e560dc826b04953e4e0518f91899e13fa7c7c00301993e3625585789f1712ac52d4f898a2e14744c24f87887a253a089c7ad0ece044a7c2c1cf14ed3e0e26780ab09fd3e0616d8efd05ee1c7c052877102753dfe3ab8f171ef626ba7bec1810ae93dee6b3889f16fe1ea416d83630d5e0bdc48c8a49018e28b44ca8e9d1e92284a78bc7571a3b0ea468e4f0585b63b4e3cc889e9bb31dac6144d1d9ace2fe65b58898950713245414a4d97f22f123abc32f0eae29344e38949138a347443089b49a3b27144cb8ec113860e646ec89bb0dd222b445788b111661ed46c7872d0e5634744db8f171da5347637488ad0f6222bc6c788b30e5622c439689471216232468e863d1ef6076478289c1058e191c1e383cd06b6069473085729e0b25244658f7d0dba1b6c3a68573050e3c1268ecbf3098613f46b987b1128e242c4648d1d13823dec0ec8f7d0dba0d541e483c70ae6320c0d281ab057e122c1fe87469a3b0b1c68e8c869efb)))) (q (q (q (ReplayFast.packedGroup 6 0x3ac093851b11061abc449872b1edd42ce0058009000e1ed468487cf11260f1c87f800b0012001c28d81f321da006419290b29edf0f240d283c709f229fc46182d905d622dc01380250016002400d800701d6049c092851b0a320ca444188d311ae08743578f591112221c07c8b9114e21d6c17a83150ef209bc0db8f6f03c12bae02f81af14fe230c1758061001600240038885071e4554575851b179e220a8b6c73b0eb52bae53f88c305b2009c012800b0012001c876812701d645b45758882a2db0db453f88c305b2002c0048007064a20f418b887f0f6a30243e78ed1003144263349108a2ab01840058009000e0e441c988310696455437f516b8f9a45a65a48bfca2cf0ae41de5165856602328b1c25b07660d4a8b0c7990f9d457e1b6839f05b222b445987a90f6a1cac17a831522bb087c8adc36d078d3e1616c839d01ee0c5a0ebc8bd116e006c0eb8f849e8f0dac7a34b7996f20f228acc41709f9455e0cf8126985b0e4c6165155856602343328260a2a713e416c800b0012001c075810703220c5c0cb839322a30d34418514f804e0094003812b025e452e0c58106a26b175c36150e987ea1c62871c38f06992f3e5968bfc94ff002c004800714fe32cc4414a7f85b2002c004800714fe22146518bcf1119328e1b680c722892f3e651839d0736001c004800b14fe22141b681ad226a236c4698bcf01e60b6445e88b700361ea43da8bf320b20bd418c905b036e1c5452d84171cb1328e0038009001629fc442836d035a0b6473883c9111a1f3c89a87b5152a236a53fc10905b222fc02f800b0012018c0038ca3112a44d446b914d14fe23ec3808e711ec60d5441886df0aa6157437b86fb076a2afc081851494ff001c0058009194622548a788d3229a44d446b80c7035a0b648a58e7101de03b41aa836906d629fc36e90e921c623ba874c4b722a215ea53fc00b0012001c38386b50d720064874883d058e29fc1e687670fa5453e003800b0012328c44a913511ae453416c914f1ce20dac1b4870111f61c1c00c80c7035a452c07780ed0aea454616c88bd116e006c41b8833107e35cc3d487b5160a1cac17c831515be0f340db82c107e1453e003800b0012328c44a913511ae031c0d6810905d6451c36086bd11c60c9c2ef801911a6439e1fd90e6a29b017c0058009000e0e441c9839f106223ec38086f90df615742b285671cae02341598352a297001c00580091946225489a88d7018e06b416c805f00c604443b0875f172229c417b831706aa0d5c1c8839f106223ec1a687010dbe1bec2998552994706b40058009000e03cc547888d227a20bc2658ca2a293177c19351478d821af42ee8326a28b0bdc3d49143913e2ff266cc0c719b13886102841b1c41450618c8a71106544fe30686c887630ec4077831699371abc64d8500a1fb43f401580290bb616c289ec02b004e44ee2a284f4a27304c41a647c58e3e1f1289bc41314b944d628b8872a267238c57088e6a263342418c512f8b96239a831c4c520c544b66118864a25703dc27f5129885e1452893c5630df544962b18538a0c7031c8315123995e0c22886c00b0012001c26284c322192d8e5b186ac88df0e5c23743ad875a1ba2890c3cd02c20f1a88fc2c11b521a1288ec4691905446e88c83c902be31ea88cc16318f5445e25b887ca22b2244396888f1b1e1a141e1857aa2271914372511183aa3daa887c1a50ae9443644a855d105d442e1608da90d054426335808ca20f0fec608510583ba0da417a43af875e36a43735103835a21e2880c39f062943fe3578882a1fb185c47550fb83b631e2856c18f215a06ba87cc0eb033e049287bc1ad170b2e141e450f58cc2197c04650f387f612dc5328d45115a181c3d88cdd0f32166466490f19e4643be3bb81de9aa7081473687b30f6e2e245ad8afb15461654114843d0b72180415e84a91aa543b602f8027004a43ae097812b01fe06ba66cc1db19b20be2874c061004a00a4121824705520b52873c4b7174543960ed8ac4a1c7186447550e18a36437e19286c0a1bb0b1c1028224a1b70db417b50d99b1e318a490c92105ed435e44f86caa16f176485b88e291ff0b1c47f4c818986031c6408c96a1ab076c16390730f9e0f1a869c12f0256062c0d750d189863312867cba719d943361fd90cb83b62112864c6630df1431e046866711d5431630184b70d92228c861c72d185d43061b6857b1a4e1b4285fd01b19d942f62dd80f11e1142ee0c98540a173180c00c50b78016002400385df107a336c46950b587fa0fd453b50b3858e20f2858c49d0a7d42be0c983b6a15b063437d50ab8e021b040138025000e42ac28d893d024a063e0c781aea1572c6437d82b9076e065c0c68124a153183c1b786d0a14f037c18250a580ce019431c50a386aa0c22850c50119ab33542dd4bdf97be10ea84fc20501e6106c0208c3d1046209c5ad87691a1208a408a83c30635427620f842114b9426e1c1838500d5425e1bf8381212d42661c9908d062d425e598806b09021b6a84ac8610a8a1b7c36d837f070212040355093898a3092848c1450a7d423e6418a02a11b203c3d9508b81e62652844c16b06a12a1e18b8a870f65421e1c989dca10b0d341408352a1070b641b68d98a1030d7474d507f8d0241f657a86aca0f70d341a882b11c49) (ReplayFast.packedGroup 6 0xe3c36b86faa167001c0058009110600ac46d86af110e2cf43d080070016002444186af195622443968a7f1186009c01280eb181f303c0934f9d94fe230c16c805f004e009418b80eb1f3a049a855c0eb22ad3bee1b48efa995700ac655851e988b1074622820ea02b0da417a8f9184de0f1a39fc73f06d209326f1c2150b9532ae01588db0016002400388830d5e221c5388f85167a29fc16c88d308260e6c6558de3099e3bf607a84fe9bc71abc449872b11221cb44478afb11122e4445e88b71bc61cc477e8a5a9bc7135c45e88b70ea240547c68de31f2140560d583c1019a0bda7c8c75109ae22f400d8f91019a0bdc1b490150e753e46029836b079e2f841644cab800e002c0048413073600ac46d88830d5e221c5388f8511221cb459e8a7f11860bac45e88b7004e009410e83291956296c20b8f8d21f2140a655c2eb043a0ca4003800b0012104c1c884d711061abc448872d0ea23e447f68caa9f23001c00580090056236c44186af110e2cf453882d9116e006c18c905b03fa3e4438a4cab8056236c35788891722001c005800903ae20c453f88c305b2017c013802501d603d409280cd035e062465582f68827002c004800711061abc449872b110e29c453f88c305b20bac02f8027004a0c5c07587350826087419481251f3b067c0d7818d117f06248a8473586d606ac5c244138056236c16c86af110e29c418b80f5062a135c7c288910e5a2cf445e88b70016002400d80070e6a0db41b48885227a20bc2658eff09fa1cec39e84170826296c10387188e6b00ac46d82d90d5e221c538831701ea3e14449872b111e2bec4448b9114fe22f445b82f70e6a0f1a0ebc02b11b629fc46182d9117a22dc0058009000e0e4c1ab81d7111a22fc28e888311a61abc5c28889111e221c44981ab034a2e4457d8a710e56323c17b8e6d062e0f1c051821f0e6b3864066874f0eaa1d1439a8efd80863ea245fc007001600240eb88731119075e1c9802b11b629fc46182d9004e00940058009000e130c0eb88bf110a36dc8b080eb22ae30b245fc00b0012001c53f88c30056075c8a788bf11e60c9441e82eb00c2017c197838706ae0e4c16c87010dba1af430090b700320b1c47b90d5226522fe175806100be0cbc1c38357072600ac46d8a7f1186009c01286af170a221c0cf8a7122a6049a0ebc02b11b6017c197835714fe230c16c800b0012001c45f86af11e6234c77e87b3162a2d245c88f47191e0bdc0608d67110a42ac192883d19060fdc1f681d69dfb29fc461802b11b622fc35788f311a60d5c1c9832f05b2017c0058009000e39b477e888521560c9441e8f59840a239c2be8cdb11c53bf62618e619da6359a45fc3930056236c0058009000e22244478887162a2d245c88afb14e23e1473688bf11a639846b388849cc30d5c64781b705b20bdc0608f470056236c02f832f14fe230c45e88b70016002400d800721560c9441e8efd040208847d483f0917f00ac26b851e805729fc461800b0012001c8ba851b11061abc449872b0056233c1c983571d8230b47ce88fb033e42cc442402b801600240038a7f118645d428d8883117e45bc46b86af11122c54469808701120bac030805f0056018c0148e61032606540c4814b105e154c26284db07f6238c7ac839f11f61bec37f910d071e1b5438185b10afe16fc338510d80c200241a582611f723dbe329870e9eb3002c004800714fe230c8ba851b110622fc8b788d71eb20b64357888917223d1c449872b11221cb44438a7111a605ec27c8f6f062d398645f91751cc20ed488688fa9edf3dbc1b491149cc322fc175806100be0d341aa838f223e0e7c47d85671cc21bea88fca7f11860b640058009000e45d428d88830d5e224c395888714e2454418b819f1edd398653f88c3117e03fc8b788d705b2002c004800722ea146c44186af11122e447a388930e56221c538888f1b1e234c0bd85670e06067400c819f096e45441e7911f1cc145d653f88c3117e03fc02f8027004a049c0c78510a2e3018402f800b0012001c1a6838f0e0243fa8a8c00b0012001c1e48c2d06aa45425bdc72b16f5455628c84f2a21b0e7c53f910c917f22fc47d839f14fe443445f88fb073e017c0d78a7f11860b640138025024e03ac18b87b5229b22b4374510d9186002c00480070a362bae5838882917f29fc46188bf000e002c00482d915d6146c28c888311ae1abc8868e6e95d729fc461805f035e00ac0138025024e13cc0758aeb11ad43b61a68e578e020e3a575c0070016002445f855d221a1594046805f1cae2bac418916311d52bae16c9098917f29fc4618aeb00be06bc45f90ed06aa45548a688f30a361c0458c86fb157e143a8a6c36b06d229fc461916f11ae0b641758027004a00a4354914d0d5e0af41e2888714e20c5c18a80eb03f604941949171048145ce7fe8042a2e303ac35788910e5a223c551800b0012001c28a85c1082210bc4328aaf0b6e2f9400c516f8a3221ca8a6c4f914fe0b6435788871122224c538872d0e560c5c1e681a511a63d6488ac8bd003603e43ad8eff0e7543b6575805f035e002c004800721660e448a686fb0dfe220c381863d21da0062730c6ad11221cb445e88b700360f0c1628e610af143b635688d3096e4452859ca7f11860b6401380250016002400390b3062e)) (q (ReplayFast.packedGroup 6 0x17e01588cb004e002c004800700520c1c184832106460d5441e887900be006416381ad0faa0f3a41dc1ad096e0f24030c83b0fa5017e02f88fb0056232c01380290612001c004800b00c222141be88cf073e0c1c191887906aa3f7c8004061873e002c00380090056232c0138029060e0c8c43c830906aa24f202fc05f004e00a401588cb060e1ae4030800b0012001c4738391072620c437c8ddf0df643d43298261032a0d4a473c00b000e002401588cb004e00a4183832310f20c241aa88e7112a07cc442893d835a23ce0c483c891cf002c003800911ce219401588cb004e00a41838321107a0814191887901e60c6c3da8c0e811b20c445f808c91cf017c01380290056232c18386bb0cb2239c46d800b000e0024191887901e61ae4479893d181f1f3c1848a7f86aa38fa49ec7b517e630fa479c39116a1239e0058007001200ac465802700520c1c191887906120d5402f86b903e622140d6818916a20e441e448d78e0a2e6a046c6cd1109017e0038009001600ac465805f05c220c445f808d1109234e01588cb004e00a418448bf804e00a42f7c37d06110236003800b001200ac46580270052023401588cb004e00a4891441387ea136a02fc02b1196009c0058009000e00a402f839310620c241be8885195e00ac4658007001600240138029011b0c1c44f88a316fe1cb435788f30646327443c405f8056232c013800b0012001c014805f0f6a34243e788930d5e023202fc00b0012001c02f87cf16fe43fc02f83150056232c013800b0012001c014830706120c841918355107a21e410288e711a61f4c396800b0012001c0d68189110a104c5f0801888271c1c5cd4189968e1f32046c8f3060e0c2419183551c7e21e202fc31701d600ac4658027004a002c004800700520c241aa805f0791018e26284dc80bf067c09391028057023447d839f0056017c03188b30e563e72031c08d17f623ea02fc08d065223ea015c02b11b6023447d839f14fe230c16c88bd116e009c012801b082617bc35788f30a3a235c46984c300be1ecc3dc87b5162a2e443ed872d0f9e22b488d87a122b23bfc80a86eb01d603dc39d812514b6067c609405f85b229fc4618413011a23ec031839f00be009c012831701d604940cf81af031222fc459872b22a122fe02f8413004e29fc461802505b200ac46d808d11f60e7c18b80eb024a06bc0c4819f01ea0c547c285ef0d5e23cc28e88d70986234c03188bd116e002c004801b000e305c37588311b520d348a883550f9e1ea45f982f522b213f40db91368bdf018c04688fb073e29fc46182d900be009c0128887112629c4395831701d604940cf88bf035d104e04688fb001600240038413199e220a209c4130056236c04688fb073e29fc46182d900160024003851d064a1aec46b88d3107a130c2f78315040a21cc47348eb9ae6320a439c58511d517be3dc87b50fb622b461184fd0dd6239c208863d0b95104e04688fb073e0b640fd8ce486531ed40ebc8ad17f5018e04688fb073e29fc46182d9004e00940058009000e0ca40438197031a049403181fb042e0c541928d091c62220a031c329031a29fc4618025004e065c0938125010e018403182d3064a075a031c329031a29fc4618025004e065c093812502f6022401588db011a23ec1cf82d9117a22dc00580090036001c46981d70a3a0c9435c88d7107a018c261863d0dd622b445887a90f6a2fcc3968efb1e8e0c548ac8eff04021d1a194c02b011a29fc461805f004e009400381af020e0ef48b38127024a022c15582b503ae1ae4031c06311a5075e469808d11f60e7c015832880c7023447d839f005629fc461800b00c610b425e81d7118e0c94194c4130a3d075e04688fb073e00ac46d82eb00160024003821d06521aec2e586a110ca006420d8dac811b00ac46d8a7f11860bac01380250016002400381d71062303c6558f590f6e1ee46c787db10e6235c2f784c307660ed40468107024e049419286b90d76234c41e8217127a1bdc2508c23225d24f60058009000e18f487a8f29003121ce6078a7f1186147443945efa0a20bac003800b0012075c4188c0f195629fc4618027004a24f409385ef024924f68288f591a12224c003800b0012075c418802b05d624f40c891710df517be030805f0d721be437d85ef032a438a828cf590f721f6c1758007001600240eb8831181e32ac01588db14fe230c0138025020e049c092851d0d72235c46986f9098644248964f5985d6001c005800903ae20c46078cab14fe230c16c8027004a414409381250a3a1ae419288d711a620f485990ad110a0db47ac86f90df60d341a584a5032a45927acc2d91eb142b602f8063215a1b7c1c883b3076a154c18a808d0ac2081437b866911cd42ce1758007001600240eb8831181e32ac0138a7f118600948288125024e0c9441e88d30a3a235c35c82d900c2017c1aa838f215a3d661c88f59062942b637c86fb094a431c2f7c06100be002403180870ac606542a983530db617bc1305051981e001c01588db05d6018402f8107127a065c8a98e570df532ae030805f035e06340c490ed2159303e003800b001229fc4618027004a220c35788910e5a32ac6078cab000e002c00490b3111a4144441802b11b61abc4438a7111261cac7ce839105d6018402f893d22a6) (ReplayFast.packedGroup 6 0x18f41cf8c191971463e4208ac71971334e33b8cd299171af433b805d191625b45cd85d912ca25844a8918d09da25541fd918f12ea1b6c0f9860112b216542618841167a308a8c7cd891ab7027c04e8d5a9b130fec8344c8b9982362464589750d821af48c7894906420c8c4a28941058e06b44a289610c0619e402d89510bc60104631858910de3e743b180bb022d463e4b08c8b12ea1b0433b805d23162514192894105b2328c4aa84ed231b0f8c205518b8c06420a8c2ca97114229826c4cc8b0cf21b0435e805b00b2461437c85bf1b120e3c33c83210bc546161aa89750d82016c02c8391071e0c84191894512820b1c80b87cd169237bc6af4c8b8cf21af433b807d00f6016c02e86df0db6167c31b85eb0df2322c33b86df0d821b6c02d867900ba1af42cf86370bd61be41c889610c020d5403e807b00fe3ae486a82d9128a0c944a091871ce246128c4cb89103d461e1f190e2a30b13b44aa4cd399a61b6a8c1c80f0f662a52754c4cb1d5146061a386e0a2ff296c1b7873aa2fb04b409780b3020d45ee47e808f11761aac444888711222dfc5a48b050e5a36f436486e5178a1ba4307860d0c963df43a3517981be13c28bbc37d069545d6181917186f20dec035516f8e4221a28b2c3b322c3199c37f51598bae2c4285ecac7167a29b427e85030c92133426790bca2af0bc44074af5858e1ab457a8682a2a7157c0a4853aa2a3145c276514f890605dc0354f1589a23c52537c6ab1112221c4488b8f18222034582872d07fa0fec82586e91eaa15cc0c282a514dd44f61bf86dca26f1b7c36d8381170d44ce53583850dbd44be3068c5c82c33bfc2b98575095605843a3512d908e276a88fc0230042167288cc05f05c61c6288bc0d901c20542858d0b10a7544560648fed17ae31ea886c941001e00440068878a2130b64445510385b20c5287fd013062a0c5c10280f3131543f64cb89bd13823a6c4d850139412404c4e650f58b1a086a876c09d0132090435d823ca12b0b143a34ebf87a63afa003c0072129425e0039096a137001c84d5055800e41525aac00716a938a60038e2896c3001c5b04b81800e2e027b9c0071ee53d160038f448107001c0414bcd800e2f32040c007010100e60038038810b001c042403b800e00ea729c0071ca500f6003803c9ccb001c7324b31800e2cc2313c0070c4d38ae0038e2a9513001c5444c0d800e30325c3c007170d1d36003874c9573001c55c406b800e01aa535c00714d529f60038a7ca1cb05dc0b5834ea1c7120420550d9881613d2863c47308b542de14382d4a1670af412050ad82d2053a851c27f04bd41fe0b58150966b0b6459a4f598c3200647ac88830c0241fc0038f591106186400c861f10b620ac53586010d5a224c39588910ece222458a8b89070a055c01688290f92161443285970c82073418480bb01b6038443c888d035a30ec321811101de3d7283fd11720fd3d66003882b14d60e1430f86231eb21c0436f905182ea3e761828309064207d27acc007007620ac53583850c320064311861f0c020204041803711020ef416a839f1eb20c14181816703ea2d9c12288310bae219443e863f096e35127acc01906460c8443c883d058e405c43e8f43a1b21f42799c3a30dd538c61fe83f514e938562a28dad8dc2385427a4ce5987e304c6558ce49827165c45a8c1299cb3c2452d822504e61cea655c2031ec216e261fc1d91827074453b4c0f8986137c0ed8b1f07ea0be417e82df2232165c38c82790e792c7e0ea82dd05f124f6079811091cf031c47348fb9e862b32477c7030df1239e1fd8b1f21c9238e1b481dd05f9236e26584fc91a70b0c0ec8224916f010445b48cf8ca61be2465d0650031231e1f78598917f0af41e348bd8e5e010a45bc415087121ce65186a518491f561d1874684471c0c37d410f899613fa046c4c30a0100ae33285610dfd00a60c086e8804f1bfc34686fa804b2134342401b96921f32004c2a10011002e0df81b705e9002614b83c6800f0094477801b11c6001c87e88c6800f002c003800910e6219401588cb004e00a41848355040a023200dc00b0012001c00d887c80bf0b94264880e8037002c004800700be220c35788891712043c1118c5d0035088e0058009000e017c44188d3021e1f5435788930e560f1c4448b8904de165a087c7d500160024003805f11061abc449872b11a60f1c13983c9110e29c44478afb0056232c0138029011a006c1fc846b0c1a10f44428223117e231c18388cf063e0b8443c810f062d006e0058009000e017c44188d3011a1f5435788930e560f241e3888f15f6239c00d888c811b002c004800700be220c357888714e222245a487d50056232c736808c803706ac14b81a5004e00a401588cb060e009402f88bd116e006c614873b0e8a1e74164821d04460cb48b78fa911b5239e0058009000e017c44187d50d5e224c39588d30792221c5388889162a2e2445e88b700360fec27184db02be1a9426484c71e661cf418a81b70e31234e01588cb004e00a485148c3836e0c52012c00b0012001c02f88830faa00ac4658027004a00a43578887112629c439588d306aa0f1c1e482bd058e067c0d688c711860c7c092823d01d607ec18d47d58056232c01380292146002c00380090056232c1c98831117e221402f8b4f1105))) (q (q (ReplayFast.packedGroup 6 0x16ea4a4c41b217a1fb24a2c6471c6525061b7860b19e523f659e8b0516d922ee0f4830890570e8432586e68f170d743654729873e2a522fdc4590a7117c616c8eb88bd7345c1e341cf858e0f3a02ec37d18a1016e1fd8af880b301644b88cc100b625d42fd81cf12f201743008c711a490176660896100b225c402e89550d5622245c4871312a1073e02c8d7a834709dc789409f834615d203fc3e7085d01f613983c680f72aac2cc405d80ba33048c6807b00b625d466085fb09ea13b44b4858d0b1620ac069894100b225c403f86ab11221cb405989510a4617ac72a8c8918ee25b203dc05b12ea33042fd84f512d216342c5882b01a6250402c897100fe01f403d80d91d721aac449872b11122e4405a853f0be217f470a86e105b60d544a6835301370e4471f405b80b6026c2d9857d0e51026e4b28d5f00b225c48bd86ab12f222245a4809b0d9102760a683508137016c363860312da1e2c6ad408f965e018a02dccc100b601644b8807d00f601fc4b089690b0a16342c5882b0d5602844448b151722026c75c809f12aa023c4ac809d1282031c031895d1532253416d836305ed027607e9128811f01644b886ab11122c5463d80c9098623f404788bb039e38c404e41cf9712455c2cc409f80fe01f403d809b1d7225a42c6809f00b225c435588890b1620ac02d84f5016a02cc29d895d0bd6073c4ac45eb8b16161489441cf89963a8204fc05d2319026e02c897112d21aac4448b150b161634415805d013630c42c5858d105625844aa805912e21aac4448b1501362d2404e81cd2245027602c89710d5622245c48ac512a1026e02d807d00f601fc05d80b501b214ec4aa806312b9016e02c897100b625e43558887160a1ba41c889690b1a162c4158e55182e32e44a6405b80b225c435588891692371c02d409981a6148a02dc5eb12da073c04e86f31a5e01644b885b30d5632cc444894116922d744a686cd00b2026c04c807d00b60d541b68e09069a0d2c4a485e517420c7c05a8c8d0249027604f809d1ab124260af8851a05212e233bc807097117ae6af80591a9e25c21bac60320d1073e04f809d0d3a1bbc35140599abe242433b807d00f601fc02e859100b225b465d8965039e145c618895912a202ec4b4841b0b1a162c41580d91d7217ac1ba85df1b8a25122f5c07f00fa01ec0e7805d0cee24242c88c3112d216342c5882b01b23ae405a8cbb12ca254428b8959083617c48ca853f1082257459e88da86eb027c04e869d0c7a194c2db885112f1073e4aa895112d201644b6837512121ad404f809d039e17ac34f41cf80b225b41ba85df128a242435a83fb1976259433b88fd011e22ec31e86530d1225e436d89751b12183c3728a8b231e22b44ac8d730a36138c0e780c51281214e2618d1886eb32ec4b2805912da0dd44ac84c30836214c31e8cf890a7027c04e869d0c02306a1bac05912da242404f809d0a3625044b483750d3a17ae30086191b1225d21bac05912da18f43298979035a2eaa02cc5910cee017402c8949231a0dd44aa84f512d203642c6858b10550dd61ba89750c0636244a8437580b2252433c85910cee01f403d805b00ba214c36d86df0c6e17ac1be837512f20edc37c437580b2252433b88530dbe0df44a6837512b232ec4b28db514ca22b466e8dbb176d214e1ba89591976259438089791b6a46444568cdd1b910dd64848951096e146c4a08375218621221bac9090a2e25544a88c4700b2252433b809d013216542cc8da50c0207344ba86db0dc21ae435a870106fa0c1c1238979129a02ec4a28db514ca214c63640598b22242433b809d0132016c175805912d216142c6837503f2145c623895112aa16542cc8da50c02076c4ba89450db61ae435a824686eb25644b2805905d6164448488fd011e016c45d858d0b1607e441580a112a2106c8ca8cd312ea180c8978b710b2a2da40ee81d507de251438c90ed0e7a07ec1ba85bb1a921b42669c6770db61c044bc8db519a546562c6805b05d616440fc890900fa18045b49195128901664a8805d0cee24242c880591862255442487f507f6465c4a0851b12b212dc21b841b1a5d465e02e86770b220164618895507f621243fa82eb096e3cf44a28cbb12d21644484807d00b616340fc9195843643b2618d18d09e9016642487f51646210456382eb0b22242402d89690b0a16344b281f912a2016428b851d12b2250420d84b70b7610ec0fd804121da251202cc05905d6254405d895501d20fec28d8c3109bd242602e86771212255427683e31982102a637c56f0a212426484807f19822584637896d0e0a25e44a88cbb12ca2a2c4ac89690b1a162c415842f0a2603f46e78940a32706b469e4c6f998225844848c6f12a234bc6c4907712ea18fc3808978a32336d43724c6f9982258448486770c02180c4ba89690e021b842c2858d0b1625e41aa8965105636d46378cd390a22eda65cc14d1b7214fa637c4111b76256428980fd12820e7c0d68c6f0dd5322e0a6853e9213330433b805b00ba32e466989750db618dc2c58c8b12122552645c961197225b433b8cd312ea1b6c3008c8b12f236d44a89077896e0fec34090770b29334e6458979197225b44b090651a5d32e64b08c8b12f21af433b809f013a01745cd896512a24634276895519a625d46c486010d3e) (ReplayFast.packedGroup 6 0x79418152958dbe1b6c949c62b21354a4676e8bfaa51f199c505528d87060c22945c66b0df14a261a8819302a14a1e370928587024a0e1bf806aa5031b7c36d838116a949fe3819279181a49f61bf8b30a4f7357c50652798e0644da680c3031a020c2293bc41b111501f613c807c9f2309d47c8527585c607f488052738f7e3782938c15100d6064c1bf926f84a60d2a936c349243d49ae32a86570019453e2c5858d1079016602c914ea2eb01648ba513780b244da003c059000d425e02c9096a137016484d4b5580b22d52714c0591c512d8602c8b60970301645c04f7380b23dca430c05910c1003e02c800e801b0164006401180b20042733c0591ccd2cc602c8b308c4f01643134e2b80b238aa5ccc0591731303602c8c0c970f01645c3474d80b21d3255cc0591571012602c8048957f016455f406b80b201aa535c05914d529f602c8a7ca0ff0d441a5819320fd49a626384c914bd499e0ee859704f20bd2932c0591e8a0034008800f007a172a931c6190bfd498602c85470a8601aa92fc16f214d497614581f8a4b7016484d86dd24b30a341844fa180b200447d04dd380b215842b18dd2a4af1c5439d82dd1df54956240848309e9494e1cf8a44a4a31434728524f958e313a926c39f062d45c602c9170a4970a2c924c1770719491e147828d0615491600d878a90a315cc7f68850a4870164035874d089a14e2920c05907020dfc1a2806b0e9a114429e4fa380b200447d1523f893e48f62a08af10a7248ee0b591e2a473144491bc0b3020548d61d9834b05661bfa717c19b1c5d48ce20c84ab087548c610281db0b3221044258a710f1a2ccc18a8225077e0bd2917c2c7202e264c19183c706aa44844b9893711ea081485383031402073411287870f0a2e245638a710b2e16642dd83150c0a181c1e991190e79306631f8c19176548b62a1853ea457016400680111eb140461629010a4530164007800d002220c2910d2210bfd489e1c98d7ca44b1d443ad52238ca617fc37c92218b1a487e158825ea43b01642a4854b213638a2899c05922661b6a90dc1750609354655188af1aa13f1e0cc8fc688ab005c22a8260a43319ac37f4a6f971e131431f8a6ea3c706448f152178336484290ac14506a1484e19a852aa423064c29d44b389660fe421b48a998521cf43a2877b1152442a907c65f0ded4836124829091d723ac44f520b8c0212a434c52099516130c45688ab116235cc5f98b490e5a320c63d84fd0d921b342b983fd02c610843078850a40f03ec040520580e626c2901d0651381480626184c5136e15744dc51ff834a21728fec21304853f967f2878a99a30fec66851fb85c247c28fcc2e1136147de23a845ca3eb180c8f9c4c323e33b4c36451ef93a2076c4cc51ed93620d7487e51eb832e0eda8f4c5410a7205ac0a751e780ca15628f2c9d70c0627428f1c0b7029d47864be8dc51361362e1fd8d8aa3bf27044da8da51365415602c800d20a929e626381d514f147760d68c151849476e0638c6aa3b305cc1c7473f85b2130c88486a7101e4754210841f1666207c1c9839b073a1e843a4807901ea2a9c38c879703aa1cfc17a51d78ca628f28eac4c311161a9c210841f1a1235f28e9c5650cca1bda8e8c4c31feb106c1fd84b71fea308a8e7c2b90ce1473616c80f3018e06b454a8c490221472e02c800f0022003444251c99ec6264a8e3c2ab048947165038a0d133e0db43018d98856f0adc7a251c3994626127a2c0591e89461e10e91868cdf0b64640466d80b2059c03545558cda022c33745518aa2019c2aa51878dc601ca61fc021187d38c60108e30a13b00d484e4f0980663c22831c2db20c53c3e4728f0e9d070f64741507187aa41c2597c49b165d16962d29186a147070c8515061816e418282fc58520bd470602c800f001a004443251bf81a602e25d2c05917493d160078f44a37b28043d08a10a3771da440d4bc19782347a8dccb91191d46de1d48e6ca36b02ec18251b386da347a8d8c82514b546be20d843714da1fb2620c1a5188146b6366857504f200a40b051ab962a320a8d4cbff0a41469e41b8ceca34b0d8c49051a386ba23fa8d0d169103d467e2ee9190a33b0e7c76f519b81be466618f8306986707bc619519786c61b2a8cacc9901662b0a8c8c51d231f0c94361517b873e440a898d13110ad455e2618d22a247130c60d50ed86ba1e2c84ac01b11fd3b3e0ed8ecf161e323a834c1c303e91f163e28376a0530d546794e5581be0c22719c39318d1386e5c485969c2b073463c4dc98086030470d4dc587263c5a14cc3c9079e0a641644dbb94c23ae26dac5e30d7d35ee33f857a9abf180c3644d5b85b20c626acc3fb06e935260db85968ca345bc3284d2f81761fca150c64b0dce0a842dc4d2587d6165268cc8891a2f2e242ca4cd385b22a52660c01501c532ee69b86e6997301040d682c7096e15e441b88390f121fc46c7822b1e7a164c6314c8d8a3a4092644c27304f20f3a636c46b0af509c613882c898a3181c6144c47873e08145d5cc190b712e865da8bfa96db227c5304b2f87ca10ba555c6190db525e65f981d692eb2a546498e588e2f1c5c164497186da32520c3c6e9030e13fa4b6cd57103d25a62618c1092cb0dc4366496187ee136a4acd15f17f52556160909492a307ec881494d94be)) (q (ReplayFast.packedGroup 6 0x4f0623f918ca77f276c51a8a431d3626b29dec127064d4eee00893b9801e4dda9dbc47f08154eb69b593aca76b1aac4448b490d9a43dc4c953b38112064c65b8540a75b28a4523837514814e4e4248a971646223c35589ff1906283a9acc68b0d994c7600a92db8a8205ac0c9814e871716841c552c7a2e20c221c5d35907164eb49c1939325b64c7490b93a70722402c9d8863d094a4b1c008887d15d616148e086ed115a33745f6938d25754d669d6938325b61bd49ac5393a75a4b6c15c9359a0164ec299bd33714890e2e9d692db263a0e2c9ac8c8b0a724e4c9d884a5002210329d8c5ff069214fa575c00d15d54ebe57d883919d94eb62d093ac9c7338e400653ada42e0edc96d900b27570ae47359220a75342c40a6887e95d72bac440536d95324db429c53a7801a127464553a5991621fa9d1d2bb12d222329d0c0d309e14e7e517863f14713f264f489a7145e282c7e4898ca73b1454287851b20c14e6e16c89bea027404c4cf539993b2270c16d833aa72f47244e24fc988363f225e8cbd111814b6e2d092daa72b4d0c4e68c9712fd3efe16d8fbea6af4d5c4df538f80e62772574cae911994b6e96d931d216205349b69217271e0ef49c9c3e301054e46384869f0bc14e3e1d98a67259d4e3628b8e52a6db32dc1f08084a5b74b6c36d900b26da14e28f7d1ef13614b6e96d83b8a7174dd42784edd9dba305a9c4c3df08594e169c2869f0d6a1c2296dd37f263a42c40c993830ac21bd4379855d174a4e149bc819326ea0e44155869f07c64b6a970c68b26cd4b6e098808325c213c465e851d0d76175c488938914720b6451e893525b627444cc836d21a94e264e089bb1366265c65c897ca5c304c49c484f1197a170429192e108164cb49c35389937e0b644ea8a3d25b724d496d5387863e0c129c2c47909794e0e8058538a70307dc148537f87c610329bec7b5186d4dee20d911ca6f300449bbc00d10fd4dd605a9354a6e716548198a9726864dc6450878aa6df28ec9b5c6ab26d622229b6c6f307714dae5a48a3d126a1b229b3c9350d954d7e52b878aa683276c4e2890513594cb6033806907194c762c1858d26be4c7490b800f076642c41a286e105560ae41c883eb265a4d9c9a085df147a24d451f86e9115a22ac3d88b490b2a1b2c9b4c36d13754d9e2c4801726ce4da494b85e2a6d31a7c23c840aa6cf1adc49c532da6be4c7490b800f07664cb29b2c36d19e54d7e98e9217001e160c9af5363946226a44f5898f1c4228329b0c50708593b7676e8fb0a6bf16340438017002642c40a7806708154d761d983b5001d4d6e49a8a3ca6b3066c0c9853ca6af01dc4ea535582ce053a9a9c07313b531865098a3718c227c25f1c2db17c53b3e1b18ecea6a3022c04483b6a69f26944e98fdb13794d364e989bd1f9a262a9a5c9d713823d8c4c7534993fa130c506534780e627529a2c4c314154d0e4e684c313954d0651f86e9115a1ec45128599137e4cfe0ed89a6a67b1abc5bf8a3d228626fa99dca491822280a98ace3f131940d681a8a3ca52f0c8494b5035926a28e451f931520694ce61908302a4630b649185337935e28b48c589c6a66b106c5055333883627a2998ca31083627aa98ac8ad0f624c52847d08f14254c7698e932f811602241de532d87224cae51f86e9115a2dfc994c6ab14754c9e38686daa64b328c4c453239906282a990c30306120c7c072531f8dd228fa98ec5830ac214e4224918ca6370d1437053198b12178298bc2d9166d4c562ca8a24a6270e04035531188f21022987c63f20be2192986c14502e60d42985ca5f0629232e465885aa42b45c490a5309856a0ef2983c191016e041a982c41b098610dc3fa87d8a60704bc70e804a874f076c11343a5874a0e9c52d53018afa4bfe2898511094201fa962c00f258929e65628a8309c629e426d52fd870618b436e50b1a16232dc29f52fb89ea02ec3ca52f98a8a3dcc36d861f16aa05a40b992f7a16214fc65b84f4a5eb320c26d84c5140947f60f291fca5e7052c29d52f185d21dd2977c0bb025d4bb60808514a0fb0b1c83e52eb8a324b8c06f84f108fe2cc484d92e983d60c2a973c1ab035a45ca972c51922f14b8e06f9154a3ff47fc1e6507da0fa318a970c5cb0afa17a296fc0fd0a293aae0998eaaa5bb1c0c94e485f81fa02e230ac05710be185296dc363232e4b663e1833aa5af1dac09c52d58cc223ba969c1ad06da298c14c52b189e624b40714e2583963892213c011084e4ac2968cf6313154b3e008887ea59b0db41e452c7a5864b1a965c2ab0d3d4b2660a84dca58f066c25282b9258b00340088880a58712940cd82b9001d4b067c882c304553dde0d38f76a57f1a8434c828905a54af63bd873c9bd30b1c6f452bb802200340078894a57349942e08514a56f1c3c37d418986ba062478b52b5848a090c14282d4a5672a24072806503e91fce5a487f30d994ac6733851482cb04940b281aea55f195c167869c97532ea42bb511d8986222a648cc910bfd40b688e902ca55b130c64d46d98db20c1406d8b86a5572cb436686af110e2244582872d1a0a1ba2954c6970d1e0a42953c53b0a720514228806aa54b178c5ff52a3878e2e5c17a52a18a2e143a94fc37f1c4d4a76606929325371b7436d854d21353bb61fd8eed0ae54a661639016a52f) (q (ReplayFast.packedGroup 6 0x535e51a8a43135a535631f8c46a9a741944e854d1980222aa767ca2d13ba292c52289af1d9e271aa67c9af124a271aa66ca2d14960dd452254cb8f6a3152a64c8ad0f6a3b22a63d42b216232dc0449374a98b28bc74d89a6a68b4d144fd54c3a91222caa60c2630716530c2e7900b0816103423f942b09e216fca6054c38716098ca5885a129853b3e3018ecea987402c205941700ce11fc91685630ac250ac724940b09e232f433394c18d6a1be28c2c9d123de275c8f289b1230a2dc2a5fca23134a24144de54bda102268a9b1d363138152ee39694b999da27a2a5bc39313a952d63d28a71293552ce74d899ea963168420654af933a24944da4b179392274c4e589d7162e2732a56c9fd21022672a55c30906060c8c07254a993da2924507882190421ba2a53cb5d294b227ca51c7b529355286444949f969252527becf7d02c12fbe5f78b5ca93b4f442ac549b840a21c2a4cd3e31bee128c2175497946a28445218d8d13dd5256366949386ba0db44d85491a6b228f2a47cb2d26b152365ae89d6a9170e7c71f5385945e27549c289a6a9131caca43c9d5147a3ec44c6548587322722a41c4a1085d52064eb8077138151fe05b8038a8fb0e644e95439a73e1aac4438b05287151ee58294799c9e28faa3bc1910a293d9e7b38a02a897512c37254758a32418428a538585c24e12a39cb5d13b9098e2d08262a66b1aac4478afb145e27a47719335086d51c629d853f0ac232da0c2c33f0672061409d546f88de296aa36c795086e0c540518419082a297aa35c049065608f2a34ca09192e262aa33ce5d141509ce34282730d0151960e789a4853f0cfc14f833a962f12dc20d8c83162e10daa31cd671399518657388c8a8bf2a8c627545d8836313a809c9cd0726404aa2dc35d1d360062a2cc9f913e6308c4ef545793b226ac5199081148151566cd89caa8a732dc7d385610df94af695e81de96f30b1c4d1426396f22b8c131900b1f855146106944f81ea427219ec58d2631098e19e82630bc14c66059803884c7161413145e9865a2442131c33d0bc2098c5bc8ae3067a4c9a131cb7915c64e0c19e838b0ac2157465b853f285610343708fe70db605a429186ef2816102c2f49319042a01a457e8263063e0aec11a8306a86727dca198a00a89b29944e8544ba89218fc60b89d6a893305c4e948cb801a472c8e0800f11964b12a23c5ff0116097aa22caf7184d510e3338e6aa883180c8264c27801a472c007885b184e00625bcc33d16f216142f0543f810e19d2a1ec9d71ace2702a1dc1490101506e37f8fa70a712de619e838b16f2506aa1cd4130dcd50de0f58302a86b0c1411b8308a86727f483289f896f34edc9c1940f16f21782a13d3832162507c2784fa7893e32da7abc28106112de633585c38e1e1be219ec5c31f4e2b8c638942727e2019c0348473081a505c29f942b1f861b840988e491fce0d549358c910bfe022c12485710a323d5c19e89d912fe1aac0d6839f16f10cf61d48c171d320cf27abc9dd14921aac1708f56a8633a6419c542f8a2602cc729538587522cda7d3d3b71f4e170ca1393f100ce01a4239840d282e14fca158fc31c92004c93585ff04be13c404582cf270944960a49124a84f509c2e1542d840a2d8aa15c539283e14faa13c5850bc93e9e9db8fa6a80b216c1ae8f38a24b16340404fa78b86161432983eb2016102c20694170bca17fc29f912500ce157412481311c924dd405084f10a464cb49c391f9280a23c4499896f13b227b45198a0f08360e4ca13888b0f8213343da87f11f4e35f2a02c6ab1112223c4438b7f17122e443df8afb167a3e1ca025429942228d461189eea80b47e4a02942787260d02a02d1f9119a243c4e889c9139a276c4d889d3280a499c7f794258416508e388901ea3f30b648fc5421a1623f9ca0fc19526e9507620f84fc8b87170ca0dca3f147650663558887160a393a8a5c12f122a452c09542198432098c15d5417a016102c23f8538a82b0e644ed541387322752a08c1db13892b8e2a28ae2a81f1584a06c5632775502e006814e94e7276c1c98a72a813163c0e5800f0392198437c869705753d5e7ab833e8b870e2c2e1900b08161034033847f245a449465e814ea80b27644e489cd280a274aa03c9ef146a291c508940588362b722e1c6592016102c20686f90dfe019c034922d0d2e158c2b0814f0026003413185c30575500e5a49401a7ba28f2991d32313f54ffe007887ea7df4a849f78512a7fb176420553fba7ea1bc425353f985620aac14853f793f6282c4b48a3aa7eb0ecc2b08010a7e728b45228c2714954fc62ed840aa7df156c82a53ed877a4ece0cd93b2a7d728bc98b89a6a7d3216c57c8882a78b16349e253e78aba4f8c55f86f6a7cb28444e28cd3132538de2b086651c6d4f8e2ae850ea7c3094c43f53df96924f765fe89bea7b71d341bf8f729c4301cc4cc89b11392274c4e68e2112fd4f660399228a3db47b44e253d793b2359c4e152db802a116496d53d59406271c8ee8994a7a728042618a10a7a305d40bb8308a79f26fc6b389d4a79b2734079897ea7970ae437b438b8b420e2a9e4c9db138a4f1e1ab93be8f870d8c6b387c306714f1605c808094e7276c51a8a4714e626b29e1cb5d13a14c7623f931ca5970ae4965531da0164c74205438b8716) (ReplayFast.packedGroup 6 0x3df63828dde98cf19d4131838b18ce4db493794b098cf368c9d281cb069519d603d8263071619d454c85392882319c2fb86fe98cf163423993fd0b424d9a33acf7d00f6098c2c6867507020dfc36d806b0e021ad42398c8b29bd19d6131858d0cea3df41aa807b07d64f842c2855d2656219444a8019110a502442d860318ce16529f0c2630b1a4f8233acf7d00f6098c2ec900b081a14fc1a385ff0ca61a3400386749efb098c1c586e11efa389c9534f7d9efa0e2c1318dfb00f616b49f485850aba4cac4328895003221ec01d8083006e2214a04885b0696227412b85f90df2462c35b94c1107950261f585dd107a21f425b841b040a10dc3f68ac70b754fa67be838b04c637ec9f0c5a12016322c9b3c58511953df61c582631bf601ec3708675184f1c14467467580f61764131900b1916177c2d680850106505c7e1940880f73df49b3826307160fac03d85a10b1a4fa49f08db9191614fc7e18883010602141a386ad0bfe222433a8b890dde1b6c61353e18b424fa41c582631efa01ec2c683eb1b721b8464593e0a7d3098c7be858d27d253b49f88473191614fc44183470bfe18f432994e69b7314dc6dc53e98b4201ec7be936704c616b41c583eb1bf653b49f8846108e6322c7e186e1110621ec3e488290106219443e888510b602143568889111e221c5c48b4915f62a8c5828b3d0b2a183c9f488810aba4aec20d8dd51fde2b7421b84ab154d4fa641487c9005a358c1508d550e8a388c614532b8ac605348b193a680f73df49b3826307d614e429d944108e6115c2d0807b27e22a6499593a98b1a232a995c14b22ca51147d0407b8b4216b47be826307d62a642c6888310f6216c41e86af03b601ea7bed4e90cf24d9c9f493a90b42098c1c583eb29d6368c29f8fc31efa1b1ca7693f1081a11843709097068e1a3434b94ef001e121c2ad932b14761aac444888f110e2e2457d8b0516d63e1c5128af90b2a09dc37291b1854a24ac30983a3236153c60d58298a6574cac52454ef84220aea995c6ad110e2cf44478aa313e228dc47c89770ae2284c63084871baa3fbc5534f7d84c653ac6d18fc326ce4fa49d481b50b420e2c1f594f106960964007855b147e4cac51e8a3b0d5653bc3558889111e221c4488b8915f62c143968f87144a1b942ca8af9054a183c010892b1efa27a2a78d4e929da4fc403485ad04c653ac6d1853f028a0e3aa77c889111e221c5bf8b4915f62cf43658f87144a183c4958a2f11d2282c4f48dd51fde308c80f80af0e2153b62d093670bc953ae2d09416a7d34ea42d08263071651c40a594e927d2402c533800f0cc2096410882cf05754fa613193a90b4216b41c594eb281e09649f4834aa9d70e2ca0d54e98b424d9c2f054b18a7214ec239814500d552669cf8c0aa7534ea4131544184c64a9ca08c37f0dc150269d38eb9258a472c4ac8fa2a6cf16149b353e986aa41329b3c2632162053482e533f945a26bc91889c6a29f28dc4d789f11426427c4ca504d947626fc512933f166940d611682ba9c0350444d641cf9472073c4d34bf784ba0d4a2d6c263071652c42d6847f09d64984571d1711c024b1a2d6d4b104c60e2c1f58bc90b5a168457184e90a2e1ad435d900b0816505c1838c8b1f8601a40e281f510fa020c42d8885010a22545e685d70bbe470437c8019083618f43018bf695c752c427880d929d22b8a7e4c58510fd2b8ea5884f101b245e413185ad0b420e2c805840b282e48b457190351f922f3281ac55b085e41842894fc98b5a0fac13194b1179216848bc838b282e402c571858d206a177c51f8a0b1293259c49589e9145e23a44c689a712923f22571cfc309e203648bc8bc929321584571887d10b622144328879112a163c20d8e59103e208c5c48aa32882313c00c85df229d2b8e5e4858d039650241a58a3d26b60d54512904d152e22849b345ad84c62f24a5883eb15c613a42d6900b0816505c9168c8b08f24fa4a74c58520b94fa62f294e929d607340f293e8a9d7179418391990476148c2ae9391147e18f45c78a3aa9d31634441803d0072216c57c81cd061246641a385230bfe2bc431e94e7971e22022d6c5ad29cb101c96354e38ed2212a571d4b109e22b8c2d080d920163f0c2c48083010a536e2c293ba95c752c427880d901c245e4131838b15c611cc7e1853929b6220c43c94dd29bf394c5e654dd90ca0214041887d2932537c95d54db84c652c41c5917909e2038406c85a115c611cc02485e51f86536ca6e858d14ce28fca70cccf1475536ea6d85e0a9bf03cc6ea54dd83ca003c12c8211059e0d2c17f823ca9b7101c571d17100d62b8c1a554c185aa08f29f0c8830106021404094449c170a843a34ae384ae4f82131c5a11c162b8c370826315fa102a767c9d1133248c44e9426384c6382c2d08ae30db61ad4370909b08e652c4a158fe69c171684a6082632962382c2e985d729b60fac7678073290227444cc89db23ca26c41b6839f21a9536e805840b08fe175ca6c84e90d7616244884e0b84c652c42d094c11c164ff4805806700d211fca6c85170a7214fc7e18e490ae2004c65e808b0caa536a2b6c08b0ad9382e13194b10b425304805840b00ce01a423f94d90a2e14e429f8fc31c1639242b88013288e32f2a6dc25f0bfd5366a1584f09197020c04280811195)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24cc47886e50dd2192c3ea55db9c4607546148f230eea576617884deab733bfc3094ebd9d3a3af2955ccb1255627bc50086ab11221cb44438b05145656e451a805b04ee25cc49b86791ac61b943258eff0c2621643a295d7805215d242fc0d310bd575610685b894f31ec46b98a78aba70fec5c48b1514f1574627184db01923132ad1c61d2b45573e12b809d04aa220aacfd59f0a8157361bc94369d3b183c74e55b995ee56e2990ca9900ca0de40f59320ab97021422e55c9a01613d211bc17527a208dc18255c78d5622245a493c284ab078c12a8290ab8b010c21e55c381a24662ae0cb5d13a556fe5ae89c8ab7b2d7441855bb945656e64f78713140156de5e789baa42b485403555a386f20b4412b81eb052155868b89560900f3fb42b9873b0916201cad155b585b21e62ad9c58d2b63162c44155af829a55245ac83532b5b157c12d800cab5726ac51489c303b6291ca8d8bc0ab530e843ea55a78c9210842db55a5993a2642ad1ca5b097256860d28576ab3f16340a68882a0cf18348339574ab3b1ecca4d4a579f66295c854559b99621792accd261254d565e022822aab2b024c04a83cca6ab14ec2fd957109ea44949aa559380e62742ac8c00d1f45561e24585b692131d3426e85750ae6099c4845313ab0e4a7c989558fa1361b82ac6c80509713af68108ebcab170a9c2ff5589a2e2561e1a6834b028a5602636c8910e5a22245c481ad18da15ec2348594ab0b03ac08842038406192c2dc5583812a02441028228ab03095c035557f91122d244b2557d969244faabdc035006616eaabcc74d254d55de228848499ff0fac67f807aa0d309fc83447d592ca1f52abac3fd0c1a1652ab9c1ab0af532c62bf8cb1147d55c606c84f4996315fc658556f8d5655b6447954b9b1e50e651c8ee30d014e1653289b0996332c451d51ad85c23efc62a81830156297a658d385287246b465893850c3e552a9c2c57f147646b43128cb10bb64e12ab5c57f268d37a61ae8de8aad300143a54b9f8e662e7aab3d55b24c2401aaa8c0e12aa155960a1853aaac70d8c16d83388b5716ac03d55618bea0d42818c6c9114212dc818555f873e2922aadd2610a75319e01393eb0b0616042ae9559029a4214aad953f18cd556e9308c66aab3158c2b09558a7d7160c2c085db2ab60e447d0856127d53e861da83b3001a3e829f5c085029a1504597955f14761ac49f5888f137a265c4db8aa32a6e2cdaaafcaf101d628ec35893eb110e26f44cb8a71040a0c6aaadc0270ac2158c2c0955b029a42141a6838f00ce05dcaaec45d1915556e2c185812ab3020c96753a7a74e2a62a9bc2d9136651744cb4fa187220ecc1da8fa0a62f54dc5334fa1a3823e847d193171d714f6e2b0920ea64f27bc20d8a10996315fc6584d9da7b61b6a658ca3f147632c49cf91ad264e1d341bf86ab110e2c146ce834d029a54caaabca392a733b444d34cb1947e28ec2d191ad0bb654e45e4837d0bde0c0c3598887160a555c2998cb116cd555e2c185812aae0214068832caaaf15245469532aaab0d4c15d814b001d554e5e481f10e992ed65da86e6aaa3498427a552d829a54b454c554f83da4982aa5d54b1475553629d8539028a1134035554ba73e2e3aaa4c14d153242141a6854124c205dcaa3c4750ab1551607591daa35b15fc8d65543801a3e8207fc0ff0a4955065978514a253004482a9128a35b28fc51d86ab1112221c4488b49160a1cb437486e5054a3a8c49588e9147a27a48d686c8aa7f13b427a80df0a4554f6009814d15320364a9685432a7707c496355398bb626fc1cf93eaaa6f114c042553588a600428f3c06923cd54ce2c095318b0621faa97d51f007a1452a96c54108ea45c4a95c34d06a20ac413055298e321e4aa93ca2f13d2282c4d3841b0d62517c4475525a28628f2a91ca35135a291c98b89c4aa4321ec4328883262e20f2a8fc5810b0600e2a8ec01102961502656c9ab145232b44e1551b86da270aa8cc3a9210d545e25b89dea29f3d9c8a75515a73e28faa89d17129554e8e7d0800f27455446102899ca6674ccc2de407b80f611fc2d0918caa1f07ac183550d8726276aa85c205134d54263da872d2a0f33b4a7e4d91896e0b1c6c88838aa0b27a451790d113f5540e4e489cb21a2274aa80ccb9132553fe0208d52a9fb27244cd949b13cd53ee2b0856325160042a7cc127065953de6598992a0f341e444f54f58a66421493054f384a60d4a03dc3e300f553be0a79375215a01947ce54ed93b627bc51a8a11140253ae20d82e1223952c6a5889c4a9d314748bc54e7990e26b2970cb4925c228f29f7c51727dd53062528672a96327bc50089ad145633644c9466f93fa2834337898ea88b28944f489a7141626fc4fd898d0986239aa20c5611efa0042a04c9e513ee281c9bd8a22a7fb0e4c4e853e993b23dec52353e1936a076c4ce52838dc2100c94145ad8b5a27a28edc9bf13f6476c4c653a58d96364e69f8a3e98cf28ec33ac9e9172a16b64fd8a2f14160e2e2618c2284c7125c252869e80f753ac633867500f6098c1c58da3191614fc7e183470b5a1b6c38086b50e0e537c2c481c90aaa4d9c2ad800f05760af451f8ee314724e7c6c986e4a6cf28bc51f89e9141628e49cf926f9aa22fb22d6c26318ce19d46d1853f028a16b42d08e3b0815) (ReplayFast.packedGroup 6 0x4cec3ce95db0e9a14cc97992d2a6770f745258a490d5622245a4933b28e557a605480cca6770f746588a2d0f3a566c4f88a490d5622245258a3717121c2467f8887167a223c5518b9116922dfc49d88f912ee4cec4e3836d06e657a45098c6118463fbc00584cf284557a651f855b0abe4b14167865704b657a4af6c69f1f5e17fa99dca2d13e22924355888911221cb45258b89225e4cecaf6953f24c2568c51f55ed945a27c452486ab111222443968a4b171244bc99d92e32b7332cc4ca533b96922c545248a4b11f225dc5018fed07f645a465990a90e7a4cec271875325e3132406552438ab6157caf65047954639027ddcbfd138d3e3e6148f2325e21c423cec3dd196228b43ce8f8f208e490c4ee8355149256e44e382db0d5a1e5444480bb17122e4467f926709ea3eeaadccf8f0f3a0f746588a2d208e490cadc8a3ea48729242a285490e9a426c1338fbaa08f3e3c3ce83dd07020dfc921874d153222042c68a3e9f1f1e747c790472bc31b7c34786e0a08f0f746588a2d149215143a682672bc23eee50186ab111e2bec4448b91162a277449d88f912ee271c1ab82db150624146158361208e38c40ea89f122223eecae855e19492280c355888714e2099c4ee8a2d127623e417585e513e208741fd805b1822421c87881b71cd93e3e3ce83dd1f1e28faaedcbc90d1e44da969c3dd147d3e3eaf895e10e991e761ee8a4b2bde227c657879c97b732bc525479dabde227c3e787c107ba292c6588a2d149223e44bb8bdb2be627741ae878b0c0228fc306860f2bb6135c29d8131204230a439e873b0f1e1d4c3ce95f5138e3ce416d879525a63e3c14f55f580f64d52aedccb107ba28b452595ef113e27743c5860f0c1a0d743e08a49127623e44bb852714062594614873d0ed61dec2f289f1043a0fec02d86ab1112221c58a81852bb6077a0c2c00305ce06e40c255f387ba57bc44f8bdb147e57c654c85fb0b1a22025edca4b147e2d745ed89dcabdf0f74aa3cc0314912f6e2c595470b1a57b4440845717b5551e0a59547237e556aaa3c14b069a0d440cb825d110202e42a081752a8d57b62c692c5110257ae12d809cabc3095c2c5858d013a2202aefc599161e347aae7c2b10699571616d8774a9c302ec63d5391849e0d2a97bc545181a46c655586db170e2e640b492f6a12338ac32b8e6a9e6b2e245c88f35101d1f5600980e487bb1f541ee8a3aa013151489b868f00f61b845e484ed09ea0e0428c8cbd01c50f7665887d507ba566c51294190d8e19e48488545226e1a3c03d8bc90dc213d41aa9285017611844f48a2f0d5622443968ea3110e2c144478aa311122e445c48bbd2af626fc97d8b1f11c60b7c37486e5178a0e8c1d091b114b640242ca5091843a42443558a2f13d22244396888f154622245c48bbd2af6259c4fd939100b542463a6826721214e46389860104ee2f244df8eff2ba542463558a25145e27a44fd888f154655ec4448b89177a2bec58a83fb00b63e1c2718c11039a02ec35285ef162a0fec27189bf2ba6031c8888fbb896236b639895c48fab0f7436386791962186403d8ccf145227b43ea8fbb13b242449c888ad11621ea439695b913860b6ca708dad13fd53863d883fb158a53842ca55b98c3201ecac791330d2a55daa70c277126623c416d81d50f323c8c42c95b8a7233eecaf050918a8a53844ff4fbb8c3201ec9f493910c324fa494347d5ab36333c4f68cb114520f7430c87d513fe42444ec94e12bc222ac3df853b0a7204c4228958f1f76270aa70c3fb12de23c436386790e9a099c60b88ad115622c46b98d170e5a138c77f857502be3c4a848d0912af14fa63a6853325e54e4622884850d2a1b6a979c37f237f095c1a84c0585e23012888cb89101e44442cc509185a218642c5837f2b9d2bae1ab83c68fab186403d85450a7614e437085fb09ea1144336912506fe4dd21eec3dd29c1058620d926104ce305c45688ab11622fcc66e8b490e5a2fb428186cd0aea192c0bf816087bb333c9f48ccf2b3627b45238a33196228a46b1896f126623c41ee9091115a22ac3d88bf319ba2d2467f912f0b1646fc3ea8a0f2a7e2fb46118fef1386192c2678e2306e61cf461487190e8a06d40bd8883274e15b454c47d5999e577cacd83dd199e291c84888ab1692162c8df87d50caa195caa1819b25e51f561c8959b19620f746678a47212222ac5a4858b237e1634441814d22a6322c5ac8aeb08a212f416787d52722270caf4c60114c146fe93086cd0c3a0b441aa95cea123333c1ee8cb10dd20e44ad9814d2a9256bc842856d24c24e9c8488199237e148c27655e797e633742dd8fef2bcb2a9c28155e3954e16eaaeecc171361558604b809112ae106c21d52ab88363962848c07b2016424471547d5ab464984ac4921500d60d24aa8956100f50f76658959b0a4e4aac478893312de28cc51489ed148e27fc6b187d513860f7440f88ab0dd25774af0cc1713b157761c889ff2bba27b2aefd5af2b650f761fd8b8916922b14aba83731c460754614873d081e3c8c223880f05be1c6420a83dc8fab291c4ff87d51ef627623eaca4713da1f5440f88ab0dd20e44aeed5b3071656bc50747d593da358c1fd8b89162a2d2456295750b2a073413b87d511621cb4366857509c60d5405d830b035a0c7c4c847d592de)) (q (ReplayFast.packedGroup 6 0x440c1e382a30e2d097e28f817904221abc12f888924c24a9c5c8932b0b16163443d885b107a22141b689009c7338342b084bc969b019c03492228a3f179410886530a3e2d349ed8c710e9a15241688c69897a1a7a5a6c2110ca6147c9d18c6902f21aac444888716922cf411a8b4d2729383632986f68a3f31a40bc82110e061aac444888716922cf49ca851f004e157411a8b4da92a28d41c58a008a3f163410886f302f2179463487030d2e38e42fd869500f655dc1c886ab11122d244438a71071258645a693b101160ac4217853b23f238340a191e300d606bc5788291046a147c11c812724214d5656691e0a4232a543ce4e3987221aac4438a7111122d2432991e70b1a4b6c9d8922108a214d40358175017203ac8fc831698d308443298c690e0638e437e93e918e138e63818653076616343558887167a4ed2634c1790422194c63486ab110e2cf437c8653076616349da4c698d56222463493550b1a4844a6e814506a6096c01385610ac64cac0088e39239548462c68e3d0696096c01385610ac600440069210a6ab0ecc1da86f30b1a162c9aa93a724214d5671e8dc1242338e44424dc1829a370404e4e39a2d221ea634c65304ae17fc22b822d07660ed475c91692395240616c8900836300440d84b4d8bf6009c9d892111c71097e10886530b1a095c2c585ff08ae08b41c883b3076a0034a90422d9b72009a0bcc179045a38ac2d28236845b05e403d85e50d5608b411bc0652aa108b603d8211045a01a4228854329ba5802116c06b2b4608b4a9f855d26a908b6ad186530b1a221c53888891692097c11683550502162c2ff93b10a6214d406c80b9108603ac1c88b4d18d2276a116c1eb0b1a0c2406c9616836300349d841798422097c329822d0d1e4e8c3558887167a22245a48b890c36187471586010bca147c9f18237272a56ec36583550b1a583c9d182350dee158cb0a80eb280e06c40bc81432c2f162c9d85407863e501c09556159baa1e844fc560f81aa50ac22c93b0846f08dc715540784720c2a9f1c653028a562490a916304ba4ed61da93a30dee4f6c9fa800d25764704446838b10f94e8e2ae86f6a447583c035423594222d744e6422da746488c2c582350422097c329858d14d21794355888916924ec406a81430a7614fc05c85630aba17f400682cf2bda1bcc15d822d2c2a0412911d3a3046a01ec10893b500d61144abb869524454ed6108825f2c2e1aac4448b49274608d4329858d0b16179453493b103d60b4403f852527c64ed40138563001a094415d829103f60d543669406a76b1aac4448b4927620e44b0c800d27f20d549da56198ac64842b0bd3a3046a084412f85e50d5622245a4961700d60e34228942b270d585e12f858d03d6585618f858b060e03449d8d5bd110921467518850a74708d4108825f0ca65854033815700ca0514ac4921522c60e441da93b104ba4e9c22b8459110a2234432802d0f9220a442d8039007a1aac5788889110e22549d18b4914e22cf426183fd07ea42a4568873d223235f2b0ac23504225374ad185e4a9bb01ec329806b08a255dc9d886950df108d6108823504bf1c0c90e4235842208d450085e50d5622245a48b5d139608dc12f852529b9584e1da935d2c25097e329825f0b1a162c6ef86f927b622341da800cac270044936c00d1119097e8f386530ab216342c58451111a17fc93680d1029a552405c825b0056158c82a4235842217943558889162a08d42929613046e097a9cad5bf13dd097e8f3858b0d56221c59e888916922c5432985590b1a114491085ff004e37dc12f853301064e5472880b9017631ec5ae8a10ac27537411bc177046d53768f386530ab2163422885ff04b653741da926d27b65836659910ca9bb162c2c6802b004e158c886800d29b908d618f82350b1658340ba817702e20c2c0f28239025e049428f961181fa00e2b06d1e70b160c7c3298559071a16342288303270e17fcb0690a2846b08d40ba8177270d08d618f91e70ca615642c6858b08a211ec2ff823523320c0c05d80d1068631ec6fb8894846b08d411c869f24da009c6fb8563031e147c8be560f88a2488ab06c0d10105582e1aa86cd239549b6379926d0a8158268928349076d0a5e5518d8f0c8616e414b8682ac0f19ec2b95605818238c2b01c6052ba15806a1584f49d033a0421155ff8d4a3d1aafeca6b0a9657ee53e86deabf3165c71885949cef130c73b55f784ae0272afac549250a1b720e3c2af038e086a763caa7176539de73b8ec6abe7107c55355f1829a0212658c5490db5084665882110bc157be1458287047957862289284abb729ac37045f5828a17d490a521da43a44ca42fc14d10bd566e9239260a677498427652d380be297a8d8cf470e8d40260b6816f06093cc64bf8f31131d1e764bf8b5d132511364fe906514010f765069065142108461ee89f1267632c45248a372bb61514af0835523621a3c34a807b0d56221c59e8211138e4bec35282db1846277450992852aee4022108d33b2bb61514af091b10d1e01ec27a86972b361e741ee92d3060255c4ac7953f01be0bfca15855b0abe012411e844d258a084401d51b18a8a46c2aedccb107ba28b44f88a4914064cec355888917121c4c33c86c711221cb477f805b04ee23e44bb8fed1e2551ce64e8994a5a7) (ReplayFast.packedGroup 6 0x227c3d8957511321ef46b983fb158a362426d84e30c1e1a94263833b0672056c0dc8f8e84df05e44ec82111476194c34a8e0d0df205e41088dd30ac2508c5078653148e28a4519896f126623c415582b10d2e1f3440f8835109e27b4af6841b18463fbc3008e2b1dfe16ec267937102ae082c54b87111cc6165c1378c288d2f05e481a4695842205e451d865314664aa442788430aba1bcc6e9858d0bca283c34b89ed083616ec0fd82bb04a249842c58694908708440bc8a3b108605e45238a3b0d1e4aa475d884f0f6601ec4ec8a3322ca4ed4a4d89aaa76b28ec96d92610b1a220c507807b13da106c5f685bb05464ed40f580d92332148c27953b593b2270c16d8391147624cc478926125b64f5c3e182670b1a220c44f81bd01421e6412584cd2a513aee3e6807b0422194c0bc89d91bee0e4475d89c325c63c5c4c84ebb8f9a1ecc7e682db1322146475d52a993b240d62218a468d2b1a54347807b2aee54fc1c490348b5b0b8440784cd154e3752213c9632ac2253a0bcc1790422109c2d641798422109ca009423255205e451286ab111222445c4876719fe282c2f2953f24c2150c0f595cd258e0c7c05d93b4ac3b003c008885aa803084495494012c3749e43a6862d06fe31cab0cca2527ef27ec4f483fb27ed50061088427284605e4a00542585b24beaa00d4250d55109e95481790422109c2ae94012c3219d2ae2d5c513c9586610886f30aba1a3c03d94f52a7d5096448872d1d46221c59e888f154622245a48b7f144a28bc51e89bf125623a44f48a0b08360dcc7f78c230b76133ca1256019532500e8f3952ca64313d4488830703ce4982826c9bf06da4132213c21125521a34381868f00f61a5c0bc85e528065004b0086ab264222245c48b151692109ab0bc5bb06221dd2b00c2112a7e2a6454f8df70a720ecc59795412252143c0819317023e04740e281c904795006108817928021aaaa01c2110e061a3495481792c021aac8f3888917122c545a484272805585610583149187230c878442785d6289451e8967125623a44fd89e9215255d44b283fb0d9a30a439e93231822138c1aa8f230ea62a7c26481b5019648d4a96952b10fe04248308426ac031794347807b0d1a084438192a902f249842a196010d5622443b3940103d65734963831f01765822b07ca112762264ab04d3b5141550064448b490e065002b00c54324c217941088a9f1bee0e441d9960125c607ac96384e724715806894848704ce1ab4444888711262e24538872b144a28bc51e89bf12ce24ac47489e9259a44bc881820d18814e0e482899ca55308449c192a925ee16b63558887167a05e4a1185acab8b288c4fb838b140d56ee4ef89e11366130cae2555193a627344e493431845548631e86612382003c006801125762fb443e54dd93f227cc5f689de8dfb0224045865f076e1bf263ad40b002231d2344c6f70d1231c2a50c2e10675508e2ae93a327b6009ca03c661225250162ae93e9832e064caa08540a76b26349d8c1ad12794e0e1088703255305e4911c6ab04be222271cc9db138a36ee1ab82db25f5097e5a4949082f3084412f868f1c72377c32986190c0205e4355888916921bdc2b085631b76472a7d1c58d010538e612f8e2b02ae0844329868f2746186430081790d562224443889117122e4459e872d1d462df447a89371456276c4f789c52852284463c859505b6499c26684cf03aa0fe453b4b7d91122d243c5888916922d3653089b092034e0c28f4717801a48a475c94051f45147e480853a84bf147c0bc82110ca61c5c9d192f7169a097c5be858b0dee4cac2c686ab10fa20a443d802d10b61f2444a88851112221c448836d05b22e245c88b3d0e5a0bd43ca9267225e3fbc0ea8fed1f2629da5bec65324c2150c71c82d10d3d2d3610881790e2e2df42c585630b1a15845a686532746179425e86ab0d3e2224443889116fe0b3c5a48b91167a1cb48e58ea325512df61088e0d0e2f147c03d81790422194c38186950e2e0e242f28b7d0ac2158c2ae86f30b1a1aac444888711222dfc5a48b91167a1cb475192230b1655dc81a92a9239540d6041903500d6484606b84f4a06b1a5c908825120694aa600692291d72470495d887d005a216c3e48acd1fde308c1b9901f03aa133c38852238ac615849308531288606c25bec7170a3e01ec5be91658bf6459429d4b7d8e2e05e410886ab11122e445a485e5043a1c0c1c486950a3e19e4293926104ce163491193b527d2276c4e2835705b630ac2c581cd27624aa40508249004e05ec449872b110e29c444487bf07220f1c1e483371c3206ac09d8b7d05914fa60bc871727c7528435553b58d5622245a48653036238dc22b83e70bfe1504b04802aa447147c930871702f20844355888917221c0c1c49211039a527c4ed8c2b1389484612892a8a2cb4494480d37509e91c5e10887030a3e05e412f821d0e2e1574379858d0d562224447888711222dfc5a48b9115462cf43968ea312024cac2c5887d10f62194016885b0f922254442841b18460db416c83731fde16ec26782f5036e508a480d2610a66095c1a947178e06194c33c959922ca162c133858d04ae17fc421845707220ed48e586ab1d72470489492bb001a1cd4444888f110e224c5f4836d10fa20a442d8b89154629c43958bed225e))) (q (q (ReplayFast.packedGroup 6 0x8ec2ec89db129230242ef807329da337ea0986bb071925d64a4823b18123af4b4185df0bb225d44e689991392106c66f8bfa92eb012c039914b2d1225d476e8980ad13267c4c28fb12d0f2e0ca4d49758752106ca9e897b05c225d28a5c0df064614748a5568599c20c6ab41c51728255a06600884eacff267c4db82db19b559f63ed87d8a17b0fecb3e4bbf87f60c1418180bb039a2efa75ecebd217a3decb39c9cd139659c654589c8a94b305c66fccdf189d40f681e899ea17b08ec2ec89491812177ca0986bb0a360e3403988cd1296243c4e489b123de25fca4a9057113d0e362c690bd165e150429c816b23ce0e340fa8302a82759cc28850bd8b1a14549ce858b247614ec98c84510ab205dc1824ebd847617642ef89a313a22fd6a5293c2929328bc51e9671147e08ec2ec85df2ce22fd4512941313d22754474892b12ce282c6b1816100e653a4505841b134e259c49588e9131a252485e83f9108222647d98ebd20421ba461488ad17e63374281820301e21d12a09d2a1082259e25faca2f147a08ec2ec9671147e27ec9ac889f0f6233745fa957b144a27a44ea89670d16504c34a567d80820ea46a9567b86ae336ab3cc9d52176269ab3bc015020559d61d489caace7143c597923aace308ec2ef870528461bdc31e8a2f141659bcb36889f26b159b63da8cdd2cd959be4ed89ef2a7a26b2b36cbed29f959ae4ef953d133959a62a28b80ac631bdcb3486fa996318bc658423b847658c451d5669a47e473a91dc53924761502a1dc5fb287614eab33c2c1041a0f1c2dc8ac70f9559961c98f62acc71374b30c0c92c092a1e07a80c1150d597e3e0833aa7274e4cafc565d87ea320ab24c2e123e558ce756889ea5b30b841ae878b07264b62b16cf49141d37b616086431bd94a363c98f9495d7275c6438998847708ecb1889d50d5e221c5389556852b30ac4df423b82f258c4b16823b2c6e164410e928d0a7604c49ba829503de52dc575528d82f258ccb18962d043a08ecb1b85910e9a15240f685810b3e15040989375251a0a522cfc49f08b908eeb19821102f258c4b16823b2c92167ab2dd55713a959665189657a93626a2aabca2f2936269a2cfc6af11261cac2cf4219802e0864a9a459f8dfe0e442cf95570dc15926108823b0a7658c4b1686ff0b2204c410e829503de0e4490b937515d540d65058a9513192bae8cc830906aa1acc449872b2629179e0d6898c852b27541c986ab180622244ea87c10f9e2e444df82db06ae30ac5758f91066e06e414a81e104961e3c3bb423b842205e4b1996312c5a179c3a6863103da1bdc37f86d707224fe481a82bd047658bc60189d50f9e5922b2ac5450a3d594e8e786faaca327349d8897eac9f082c878564d9bba1b82b25c089002a114c0a78540ac932bac4df5647851605a403556459d7230ac914471d814a05f61e383c9052a05f438e4acf959e04eab21c9cb1d3e2732906c2db18560d5c57581cd06720af49065641a7f20edab1fc357138158f64ea963b947258e634594c4aaaf0d54aab56378112021c3385635851e0c22892d1250a8148fe251923ea79f2d2424f80890b4615049ba86cd06aa0c249e75633a44658c62bf962cac5f168c18150358afe40d4148562d82f21782b15c421083e489ab14c4212be5489e1709226ac4f45f4b00c18d032e04b29f5c889169242e636486cd06ba4792706c3d30b6d3676006800f2172216a634ca311abe288a633d3491d29210e4ed8a0110862842116c4830a7105e61088c6718d208b40bc8c6718d208446ce8e0d0afe5802706c2111b3a3aec9f54c6998ce05e41088e0d0ac2374c33096270c4a1c0c6388c730e9a15241438c688887110c40f4e0d98ce0844706962798ce291c4ec81790bb658964d58b5d113e1ed4b11d49b146554f620d90bba9362a946274c6782f2084485d8d9d2a7a08442b185610afe319c10885831bbe4de2633c2111b3a16ac3798c669b3b18946ce553d82f242ec2bf953d2c0308442d585810b06319cab083b326f154f60bc90bb0afe4faea9e82110b02160c9f59601010955861da9549010154f610896212a7a36763818d9caa7b08442bf85ab0b064fac63395612a7a0ecc1da92ceac4318a431381452ab55586108857f0b02160c9f5953d010942ee0bc8211217615842b1855d2ac218943818c7118e61d342a48287097a1aac34f888f2c3f2a8ca9055b38d9a0d5468050bb82f20844ab086250e061a5c6388c730dfa1d342a4854b050e12f434f85810cc2009c63a845d2175567e0f892612a7d55860bc857f2ac228f2a50c9d306ba5282ab0d32b02f154a623a8540a803272ca888e6ca76b003c967532b8afe523a954c53b09ea064c9ba50358b060992137c74d0c5a44f20bcc26f02f2084481a822d9ba628ec116868f1bbd08b612d8661076608b42ff51659ba60eccad994f5265540d61088027042205e413783b3076a550c51d8ebb88ae162cacf426f82f208441378ebb1c1a4b546e94ebb82f2084413787031d76374c37a8a3b1f1f0ac4931853115553aee1088e0d94761a5e3818e0c8d1b198437c426f82f22764523835d1452084413789ff0d9a226434694231d751a3652389ff13b20d7436688990d1a1a5c6fb8ebb941e210e26182e10ee91a5e52389ff13b20d744b7893311e20e444f686958d9a) (ReplayFast.packedGroup 6 0xfbc6be4df3a3f2180c3c5889f114222643d887b519ba1e646c782970f7a447cabd84cd099e37cc5f685b70b7240bc4d984211d670e4c8d64df3913e1ec45b88603223e22643de863d0dee1bfc35b83911be6558c0ea81dd1d65350e6a18bec9be7227c3d88b71039a22846c78cdd0fe2180c4d984b718c6106c21d82bd0b7600fc6f9527382c2042c4a48a2713d6270450689d707260d8c16d852724e618f45f6884f10ae2d245c887bf101e1cac71183731a3e3efcab184cf299707540be5273938208ec50689d707260b6c4b5892f11da1bdc37f86b70d6a49cc3d987cd0fde334c616898f033e589c01f8c5b1f5235f2939cb49287905864a48161148627bc5258a1118c3106c6a88bb682c3042c4a494d314ea058451389e5145a281cb54926e82c347e40b0860320ca23e44bb89c7142627c48cb841b113e2fcc66e879917da318426686412bc9058652289c102c20d8c60b853b115604c49394161941a2914476892f12d605844f54a75929253349928a74a6e74dcc58b53c7a78e276a9b9d1f9230a5abc30194cb0f154c96b4c823a962f1a2c5134a7592925a3c4a485e3021647e411d8a75137627dc7828325264929d608589492d6e29d44e58b17139129d6add860323f223544a98917136a277c53192d9113e4dcc83991a5014a056c1f783f914e95ade50688eb13f95ad64eb934913523a144e056b3801a216ab58c9b705b64712b57c9d713522704b51c1db11f552be4fe94af13953c16b5189f713a226ec50393c309863c12b51d6891bea23ac30195bb2d3b36244e455bb8c061e2c44f88990f623694add4df59bea272aa66c949299a5a8c4a4823b2d3a533e29d8539165e4e7203bd48126a6534c03b94cf14595206a408a4480ef419403b89baa99b4d6c51e94cd14495ab615a821aad57290c31f8a4aad53289c31f8a2ca87f0224a1f56a38476042c4a491e72d3a5a84a09851b288e2cbc28a80eb2d465a9e4ed8a0114965a964c989c5282a3d8ab51d1f929a65254a65d4cb113d511e2c6923b0a2a01fc2519446a3bf477c4dd56a1890618eab4ed68f19be29145018a2d13e2455c509569b9406284c6408994acdb08ec2bf85dd12924f3aa5ed66d1415042e4a4810b047615fc2ee93cf947258e451e410b821608ec4a49697064252f492393cf09da4aa435a86faa79f25240859697297a08ec19092472a164f3c11b854324c24ccc35a8a4f009224e4a878939286e0fa4af785410436021c0a7550f810202140418c74927324e40e495eeaa1708ec2c68321279e162c040803b006e147c93095ef286d52f611d9697021625249d4968326cd4ea611d832112924ea4923d00b282e01ec29c84030c7613ac92353a984760c844a4858b27524f3eab880d92a1e4982999c6fb0dee4d448e7468ba97a2742085c10b1ed25a7408589492d361a2c11d94130d6a58c2345c23b0bba252499986b70d154cce11d89490bba1bdc31e86fb239e282c9e7884f2a164cca012c4b7058e00942de569fa95a272a345c04b13d227ec505868b0986106c3668ee3113e228c6b98bf30e5a31ec280857b017603ac0cf81250bcd5a76b4d8a3d2d3625245f7cbef147d58e6b1c89d497df4e7c5f789d497bf2f7c2db569b8afe042a8fdccdd17da27ca879c9d7141a4d244f583a91041042e8fd810b14025a5c4f7821d14562524521969b149618fc49b88f513b60bac17090f2821747ecb4d894929a6042c5138a2d0c7e5a6c5f78a2cad3708ec4a49699a8261ad4a02c6fb2c621bdca0291d3057244a2a66ca3f20ca11346c489ea821708ecb4b83211292534c8fd94130a36042c83294cd14060c761fd89f082172914476892f12d627f44f5898f07f636241d482e120ce1a5430786e906aa0d9c45688b1177e30a46b987b50e5a3c8c27185750416042c18e56979292178ab4ac285050e0c229afc60320ca280c9af89f0ad27321cb48c84d19dd534ea6989dca3f725248fd968f94562804b46ca110986290c7fa89eead174d6444f959d8f6a555a8fdc9490476567408689cb1392274458bc3fb162d043619091fb13ca289c4fb8a070836130c25b93c3113e228c6b987f117e61cb426e843b0a0215ec05d803f01d604340cf812513115876006961ca3f70c84b448df5098623ac30191faad1328344f08d5913e54d7e9af8da491d727ac1fd88eb217137d64fe89df096e180c20d878b113e22843d887f119ba363c5b8843b0b76318c0e6803f1be956764a4959d119a252c4eb89cd1332272c9a1890f13a24794163968b0f622dc40e89688ad170b1c3e7886f113e30d46438dcd1bde42a4321837110b95a26364837523e6227c45088a507ea0b945f982970e561c545688c3514b556764a4959d297a289aacec949295a5674301878b113e1ed48098ead89863ab2acec9a918ce5672a69d4d313ad337e66f89e5144e52964fb90d1140d337e1ee844d20ca25d654589ea929308ec2ec85df00962524604897513a6269451b8cdf2d0601cc8a5944907520b8445687b521fd337e4ba823b1292302466f89d30476177c0394cdf92ea252411d85df0bb2337c4fc823b13ce302451b85d914460fec5048c831022528e582944892eb08ec4a48c0912ea292c4ee85df1d7b3af444f8b5c9d7b528c4d749758476177c4ba89db13de3af4b418a11083652944d64ebd92ea)) (q (ReplayFast.packedGroup 6 0x26547b189c686c30ea49cb83a923f252541ae889f113222943d48799160a1ef439584c9075a1b9c19c833b23c24d543258f9506c22b3aaf7ca011406260c4da949500363f3a5fad5ef17ea2f7e52588f9127625dc5ef8a2c97eb2fd451589ad13de42f44c94bf5ac522fd44d1562987520d745ae889f114a1ec43da8cdd0e562ef4a7e957b2b2a1a52af7ca0114060e4c4c1940117063ec2a6ed1b11d1353747444cfd99fa292aa6ed3bd05c253745168f6713e253b61fd95e4a9bb3deca7653bd94024c967bd8a02a363274c51a8f7b146d3a26466894b139a272c4ee89db13a236b69048bfa99fb3d9cb198b5c998f59cc4e84bdfa10e27c44a8c35d0d291c8e4e5966b13e5042e241810a8477039c35f410b88f61a8a073c23b0216039c43085450d6a13c429d84ed02ce01ec53594c681cf08ec07385d91d12042c380857f266506364e689f31ec62612073d66d021608ec7448b190e021bec15c83910c7a039c2ef932523f24ccc1db91eb02f606340c9853d0a961d347148355277a1c8c51889f9144628244f391cd10320fec25b898b0176320c1928cc7102e00fc57d843c8e4733f41aa826712a20c9439189d113ee3d8c4c4472397be39c439184c313092f7e4e594dd1306215c564c72b1f9925461aa86c10a4204244a889e513ee281c20d84b7103202ec663803f17bd25461aa8267043a254439184c311b2255c48d89e107f641dc25b95df0c0a0754ae98f6b0fde36b2391cac911b2255c48d89e107f641dc25b84db0c0a1c8cb33881b08322ccc8d84ac99fea23444a78a872cce2b2484e8cf892a3277c4f9951729ba106c5ef8857007e34244a895ee99fb28344f589fd144e0fec5f68cfd19054ef64de89c1136a58a44dd534f936a26ec4db91231365039e07385e28a7b1c0458c86db0bda14f29a5d34f172f2e5ca5f4ac983aa33245648d1e967f26a44eb8a31144e270459f96568d134d2c4fe40e7acda042c11d8e8916321c0437d82b903e61a5c02586890a92152c1db91eb031a064c2cf80e7198e1aec9de4cc7998e1b022cfc0150b3e1502b36c10b04763a243809247243a4ccaab5c5490e9a426c14686dc9d13042c11d8e890bba542ca0986b5207a55aab17ca6d10d61a12a85c5d9275315fc9b350f9a07a1b5cb17503d9ee632c484d4e89a07a042c11d8e892752177ca6794130e9a1aec35a851b294a3edcb1e90f92cd94b464fc92d1137943e6b1e863f21f253ae4e589b50726260c5328357158152964fe925326954ea611d8e89207a504c28d94a49d1340f48fc823b2752177ca7589d313f228dc50484c31d1153ae8fc911d2a1627444f289f729d6281aa85cd512a15447688e89fca75340f49d489d3146e288c4d28b6f13793ede4e889bb145a27dc7db8988acdb274c4fc89bd131651f47b1563d938e27c450189952c4f0fec25b80c7035a2e8a87cc04921f24e164e491af936652147b18980a1f318fc33c83fb20ee180436e95ef03f62ecc4278aa3162a22bc2719385018e3cc273bcd730fe22fcc39684df21f210f26a8c63f1aa258a4b138e770c0e18141fd84b7235e273446c895712362994ae988aaac5326dc8e889b2ac4f354483b8e77939239dc4f04d519aa2537288eca0d26624472a52d4a52b25579674b84daa94b01cc90289cb133227248f7897f07f633643528844a75340f49d49592a7930fec42253a980e659ca81ec10b04764ea481e83212792528c4e989f9146e288c4f38a0907520fec25b84c30dd222b44588d730fe22fcc39684df087a51a487cc7a10af202ec01f90f8a947087493753a98476042c92389d7146240f49e493a8a4df528c175926f294a2792937d26f2a17284c4f88f671fea280a937c63f2a16273493789c8aa1718fc53288ad0f621fc45f98cdd084e55eca6e85b70b722ef4a8589e12c521e82a85c7b107f62b142ca8277036e0b848788798a947491c4eb93a9a75227aa9e4c23b0642042ca6785490e9a426ca1b53a9a48e27f46338a0d103e0e2a949c4c3104149ceabb958ea07b08ec08592470bc53abe4d7903d0c7e3abc5324ed59daa28b2923c70725fa1d3494a4a75a5261b7a085d66d02151c962bf8a2e821749cc11d8a75021628d44a48a3113a6288c3019247137a0b6c8cb88a11b1e279c25b86810c7a1c92923c10b145e252453a823b0bc60c84923950aa4e7042c517857f1292042c51a8a371462274c511860324e626f48cb94a3113149ce0858a752d2e4ea451751ad941237ce4f389f922ae28d253ac10b145e15fc0858949146a27e40b0ca31144631a444f87b11b4a279a085c9490476042c0b085dd279208ec0b089490bba58f42bf816091bf237c8814161847629d4b41810b129237cc4ed8a43145627bc50889c5096e0d5c0b08bed109e215466e8b910fea21bc68f94970b261a020b0c10b1be6271411d894914ea05844ed82db06ae0e4c4f78a111456290c4b9893711ea18f432086f70dfe1ad4a66931d09e602ec17b87ab0f4a2bec53891ad292d37ce08592731be627944dd84b715da27426f9d273047629d40b089490bc6135c08585270c0647e46f989cd11b2246c4db83630d96227c3d8879925b22dc42ca83d7016256ee0ea95689be747e43018df3139226c425b87250c7a350a392c36d0dee1bfc35a94cd263a37bc2798725113d533690b8900a35b) (ReplayFast.packedGroup 6 0x2bc2a6eca01139633f407386c30a36260c6e2949f0f9931662678c58a3f7277c31f91faa95f427c4d6547b83de0c842c1824704860b3c10d543d839a347a90dc3250d8930ce1c981ad01e60bec3dc87b50ece1f3c08a9299079a00fc4d682bd186533f667e8f69003532061ab82db1901470e5688d679f0a296a67ec01b1ace15fc67e4d678036359c9b951ad9b021c148d44d67a35a006c8e1943d064615fc90d8d672c764dd4a23c1ef233150f68d691c30036039c2908b110afe58ea8d6c01b26e6006c8d6857f137e3b8c57651ad98122af438286610cbe46b437d53bf8afe27ea9cbc3250d7d4dce2bf89d485e30bc45ae5345940626d47ec89829fbf3f7c7e75305a6a21bfa924d3051acf359c29d521b811258dc8ab86fea3bf1b3444f88a50f521cac8f08c1d131931a61c98c68a3871c1437d801b157a197c3308c09235b0edc8abc1931ffb14ec2a084750b021172634c9f313063c5c62bcb8305f70b8462b410d8b260bea03bc7b30f6e1ed44078aa3115a133426795a70b76355452f401b80ee006c4ed8a351402290c0868ac9138a0c8419189ad13260e4c58bd68725312b264ed83572cca264c19293be821b006c5158a0100ee2b2403b801b01ce1b0c5008a2b06c2264c08681ad1486533c4f791e7096e0fec924857b174620dc05d87b1061607345624ac9ad1a28d248ec04706b23ff21b0ca350a365a32086c9db138a5994500401b80ee006c086832106462b2458b8077003604341908361235a0c8c85c88a50e5624746ac8dc5130124761ae891c86c35a7c4fc410d803601dc07386c306c2288c51389d111d6146c086868a91d74f0c452872b13a237144c4436181ce1b0c03b83610a3631a44758a311412455c4f348ebad12130c4758ff50c0659244e44c6981ce1b0c28d807713f227cc6fa969e9593274c63482f113150d861b08077159246b68f2969c9acf15048f384752492486c2ac4ac986c201dc85c88a50e5637144c78d59130124a66e2898486c301dc4e589fd13060d7430186cb05e322943958dc4803701dc1788361159221cc49491ad00362b22494c07705e20d8428d83250a2203ac9b9401b9ace27044d891e1003624a26b3d1f91ace4166651897e9acf47e41ae8d6728f6227c3018799124213641ba436193a628c451189bd06c2249419289a490e72b244398a2713a2281c4dd835d05b632044c483250d1521ce5648873064a5ad48fc91850c0647ccb58487390e627044db860323f247ca439c36d0d9a227c6b9887312fe0b6c8e14ac9939627dc4da89fd295e298c19288a507262b244c1436193a627e44de95ef13150bc617880772826146c1b09059235b27444dd95ef13114166782889f287a3564adf4f058f6235cc8ef8873131e36944c0436185e213e403b85271396235448b89f7136a27f41ae860314c60b6ca23889f13061ec43d4879920b22dc42ca83d72b750bc603b82f1146246b451142f180ee3a24a4a889f1ae61ec41b086a51e0a275c4e889b116e20bc426e4f0585b6477a744c9f71e0a52ba1b0d495113e1e642619689140d01de03b87050df64f6c55e866101ce4d141b089db146a28045158a1109860b843b98aa31d1227ba1b0c0770e0a1bec9ed8abd0cc2039c9a286bf072218f4604836106424e5a9f4c2e1211a526a9cbca2f26b2227c44c87b519ba404ca0084c30eea0b84677899886c301dc38286fb27b62af4330934518120d849ac5345a7d244a21b0d1f906c13af69ac8361913e08ee9a2879880ef0d8411d91b11d7a276c5008a4b282a4e5c03b8fb113894e5e19094d69d7b534c75e8077064a47e4a528fb720ca4e5a75ec32106463af211dc3610e1608eaa3dd1f91382263ca1e8363018e2eeaa23c0e716e5113622689f69f633d8c19289929d7b3af45ae889f114a1ed43958fb1293625ea5c5ce4f17164d629cbca03198f53744e34361a3620d84a678cc6a60b2f7c1828307265a591a905c28b00d5331e66389db1402292c5088ecd89863ac267ed35928f62262663ccc719fa2772663cf7b198d3a262618773152e0fec5f693050b2a18f49054bdf816a059c072436186c246c21c6c51b231d0d8674494131d12479c1b092490d72146c1c689cb13b627444e48d8913aa18045ef939713612f7e2c5858d060a4c64aa09446871b3a2428d838d272e271c7bd89c4871b4ef45ef8e890a360ea41c68a2b27863b344c4438d86c23a2428d93bd05d658cc47a893712e627bc4c983fb05c257941c6821d2cae1ec43da8595158a440413b964eacaf06b41d487cf106e22b480083cd1eaa15ec1d68a6506b20d6c14d84b10e8d0e3635c838d147958ce1b091e724923a2435c83a9277a0d745ae889f113235cc3de8be715420cec09896330b1a150459784590a2a4c647ce563393d224ac4b3869495431a945508304ac53427427e4e898cf23a22af7c2db194553766518994a72f4e5c4e589db12fe5254a4ecbb910e54e5eaf793972393292ca0a91c8a72f0b6c6518f7b1329470ea4a889f0f32130c8e15355951627ba1b0c67901ce537435e851b06c22fd64e98a35146e51f44c58ecd2b810d8633c86bf29ba1af428d852706c2272c4ee89db13a227244bf8d8913aa18045fa832123f2328c4d84bf5a3ce26641938c470b1a18f40fa869908f652721b0cbf5064257bc1b08acfa10e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d3c3cd94f1019910265008bcf136908ee76994948037006c11d8cfd081248742bf94130a361ae4a6786d7118614f44e5897f139235444e8453d803608ec204857f19fa4874a0994cf0e9a1b5c461853d0a363724a0986b90a3639dc4f38a23131635461fd84b7035a354273bc63f14ca22c439688ad19ba1ed40738ced29b937264fc89832a2e18fc0d6857b174f2e9c53248c3803608eca038cfd081215fc29e94130a360bac4eb89fd144e263c4f583fb073228c44b5892f11da533c3a682e12cae579413387b10f6a2b14a4d88c28a7b006c11d8409243a501c67e857f28261ae428d858d0a7a280c5228a2d13e20fec25b8995035a37242fd85390a76220405b95409b93487436b8d51a36a2e8a204d407047633f429e94130afe146c7db8d51081237244e5897f1362589c4e44b45968a3072589c63f096e1b9c58988b1218625f2589c63f20ee181430383fb0dce2c4c45688ab0fe23e1c75295d29b93501c00d823b0a7a33f4a09851b1aa210242bf8fb7299e5464039874d043a099c96891f90c7e299445688af11661ec46b98cdd0f32363c3958bbd176655ec81794eb1b0a0fec5628595036e1814ae890f09b0b26cc7e789809aa314f467e94130a362b3e5018acf13b933f629e823b280e4d1c2bf8cfd1aa236144e989f9141251f44f38a231b9212dc26186e907f60c8c4568e7711613616a03801b047614f49a3857f19fa35446c2863f14ca22b466e8cef24dd3726a03823b0a7a4d1c6a8857f0d524d126c2c9cb139a27248e889d09aa343cc5184cfd99fa04247fa911d1aa2274c472892713f226f4a3e89e71446130c8c386e9096e0fec4568d730fe22fcc83684df087a3fbc6e44d51a23a35444fb8d8513c93fd67fa89c0a68b546462686e913f2282445684c317e651a2626c63f14ca22b445788b30f6a33746c7872b2b3a4d1446c89571236281c80082e119923cec1ac835b189a1e629a2c63f14ca22c439688ad17e6130c66e87b50c7e1e8475184fd1502108417d948899fb47e467e9519268a1ba4749818c881310244eb53478a7a08eca03857f160124760d6897711f2277484382fb01e61ecc3dc87b5162a1d9c3e78e75022a446c1e49299123908ee29e80e704764d9c5b9832506464d1a74cc39914ca3a647df5367a80e14f49b34ead83de4ce211dc23b299e14f4a039545273e275453288ad0f6a567453288ad1d5a282a800d001130956764f982fb1305551650989dd132a3d9ca43c2e1211a0bea5c0cb810dc205a41c34b8188ee18da11dd4070a7a039c11d8b8106462dcc9b34b8184762e0400d874d280e14f4073948713aa28fc9cf8a39145e2994458872d115a33743da898d035a15ec25b94dd97662edc0fd84110a1e1ae402494fd03d6090aa43c6a9147e27549cf948713f6282c53288b10e5a22b466e8bf309861e842b98ea309fa2a042578c972913262caf985b8a90f263c8c98a64a23b28246a88a069feb275c16d911c9603280c7fa8a4488130e64344423b80361d345c086d30a92501c29e80e7160208ec9a381ed0b621604204423ba68e0c945b98a3f047623344a589d31396243c4e889cd0e7e26c211dd39f23f2299411d88ac960314f45c0801b0da61d34a0380e7290e2c040f689d5271e4e7c5329485ab3a22b25c0c01b1702006c073854b0e9a52147b98b5505162c062d885811601521629e80e7290a2ffc9cb93469feb28b45098a371ece3fd44f8548580361524a03853d01ce521c63e909b0dba18044fd8a25147228fc9cf94890dce41dca425489915a22ac3da8d1707f653f276aced51345521e29e9407294a3edca43963d13aa501c9cf853d294a546453288ad11661d8c66e872b269a2edc20895450a29521e8fc8cfd268a54640c684c3101e1dd445588110dd213744ca80c7138d5056383940515554c463838f730c4a1b6c2c0874d05160a1c3d793110d45501e00d870701ce50143838b80a80b15242a5874d170e1b74892c28709331a8c24c84bc9b074d142a5874d170e0b4436e869b06aa18f46c189b712fa130c40e4d83ad361b9c45687a90f320bdc26180c7130933f64e6934313ba360c4bf453d80361c0458c86fb057233f41db81930a7a4b6c2fb9124831b06344db51b193e626d44c190599f9a2e0c6694cfd80361c04999801b0e022c6437d82b9076e064c67e4e058ed604ea686ce0513e533f69ed8697170215042a48bef87d2117200dd05919fa501c00d8a3d19fa3434a028bef003715fc00d4d0d803615fc51e80e70036343482c8cfd0afe370c4ea8321064646c49248fb1932a421c4d796871e2d343682c8cfd1a1a2b247d894078d72504a564ca01159227127d8d40719fa006c07386bd0a3615fc7d8540799fa006c686857f2c61343682c801b0afe501c35c87051a19501e073801b0afe33f435e851b1b86477c7d889db2d4a28027d8d48913f5370e37b86fb27b6501a681cd030f15343668689db140227145259353282a3ec2686d05919fa14440758dc3064a4e3c68692049b8752244e58dc31369477e8ef8a02a4930124a3d95571706521a82cd05919fa039c361851b249152268ef9495291222928efc9c714962774af78994a0b3537467e80e70d86146c82c89db138a59944c9505999fa006c07394dd0d86146c8fc857f23be41644df51dfa3f20d748ef55bb885e) (ReplayFast.packedGroup 6 0x34544d2473f9d42207a34acc9713291a3600680111d6d0886382868c8227230c34a8221022627349a189d712121cfc4ee863f1296233416c839f181622b43da8bf31f0a0c5418b84fd041a082ca27473f93b61c044e689cb0e7e27447389551139226646b3c8230836517a39fc94b119a243c39f4909939624244bf4873a96a2412089c8c3044221cc17581131ace283450993a92239359e2618e79148a27c451f91d1088f15fc51641139186088443986950ac2158c0898447141a284438083571ace39c4a594d67940e0d5c38092bb1d36267c19289e1096e0fecaef81cd1416199c37c8ba5055608f401f93af0879111e293844706ae359c3808e711dde15fca6250019d36266a777c9a9266242ea6b3ca4321a227ba547c00d0022003c43e4447831a111c86889e492eb405400e444787260d5c16d8a87222a130c8e888d1129e244c22387ab0f4a1eb45c88a97154629c459e8b230f9a4d1473d91c2888f130c4ba835705b60bdc17a966103aa077422349758c0a39d458e95f8831b25d4513411391861a542b18561044221cc54781130e020bac290914682271c041758113031a4aec1c8928f0df1044e1ab866f05b6044c6408989098624fc481910d07260a4c7778cf909fa190440f882717122c5468493451acd3bbe26182db0842107c96887b30f6a2e2458a87cf268a51ba547ca111902264a439c9fd10e6280c60b91fb115921ce34a8a0113e61c044398a8f2cd639c61928df0951f21cc084870113ee27ec54786db0c0229ac0ab8e709d6f003c4464e7193e6277c20d891711aa254c16d83931ce2516467c881f104e19045c48d090b2a0fbc9684e7186ae0b6c26684cf1b061eac3d28aa314e21ef453685bb0c823aca6c1cd1f05ee075475b4a8f8ac615842a585310e9a29aca21858d0b1649b2110c8c30d2a08844e689db13964c44b3889d092132a3c4e6422191864c9434a82eb044201cc48491b11ddd242616d82eb239201cc38383930bbe360caa286df17f60d5445688b30f321cac26190008443230c99286950ac2158c38282210bb24c4435f8a1126ce0c94b37422191861a5499282db05d6242473891b10442281c4f083572cfd088634a82db264a15842b18e7105b60d5c9bd89232b8a2794470895f1346445440f8823104e106c58a8b9115f62a8c39582f51df640b42dd846f1852002411092330e894dee38293970a92152c3a68a8b097a2e1c4cd8c73120a0a1c3d5961f0d3d39c6508937b13dd242638285630ac24d9c38282db06ae39c42908d810bbe044c48495c51312207c5c88c1c92134e4c48487a5167a0e2a738d2bb130a4b541c88e709213130c33c93930f4a1eb459e8b230e5a13f47518421272e39d448453978db62aac3008f53134d4e4e1ab82db183a24144bd536785b6264c8e583571ce2198468d53258d2a280499282eb00e6177ca0a89faa64b4c94988c5d926214c962b185610e0e27dc43991b1133a24147a987ab0c022a8c36d8c732a4214c43a6828124c627ea8d8c7070bbe4e5a439c2eb072646c234ac69510e62734a8189d69d132a0cafc48738d2a21cc9b38a0d28c6228c3968ced13c121ce34a82eb13f615fc4398e888d2b1a5475ec9cd13962754b38857f13a11a5634a932526ce1c8e7bd8a128d2b3af42b085630e461c1432986f90afe0e441ae8e610986255c46c891b140e1a544f047238e0a194c37c83b7055611f42ef872288fb1a6c23e86a0a6cf130c7305361899a107c4454ebd85b63af21cbc3971f7d4d1e13b8d1ea68b39d4975873b2617032426e52eb8c0e07742cb48c38036283c4ff84c313b2398400d8a33141e0bac4f689ff148e4bac52088c323a215fc51452eb8036276467e86971185201e01a880690a3007c428527188a649c20aac01302a949be2a2926e803b024c00e52e78b164f1296dc31f25d543ce33c90f2a5a30c5c07b80f5261522a688f88a8900f3a8c4034c0f96ca303a752c0931d49304e88f8c129173308c45c4165a6ea059295cd42709d9490e2ae92428beb17d40355271876a4fea776c4c31dd91f0e16d87c282ab49c40aa4a4d88422932878c02121e149bea10902e803b0074973525ba0aa4ae291ec06924b536760088d9c8dfb1c0c37e4ae380d22b8a915c4eb298d46d6007922aa34b157491e518785b6469262ac2d918a942460329090a1e716cca8a50c7a5b617ea861c19b27e940be2a284ec9feb12849b04455811611521f0c3e1218d016614780589f9f1cec6148a5b04121c427c3c0f70f41398616d8e60970b0e5c0d28b849ebb024c04a83ce9e7316c45aa85810b06152cab2887e9da7032440c4ea5834a58a2104c643041216e273bca4106ae0b6c4ff8a0f098628cc4b7893311e228a473b80c105ee1eac3d287ad17222a5c5518b3d16461f3456884df08de3a942cb86071cf63d72752c1dd0b260a5c7ae4e7786ae130c73b87ab0f4a1eb45c88a9715462cf459187cd2bf22b4473a846f0c0e30a43a28e7b8c8600242dc4e7786ae0b6c26182f7191e07740ea9605088e18149c9444786ae30a439d840f0e22107c22387cf08de1d0c42a85bb0b6e00246e4c64114b51d0e3ed84fc888f107c5f9874315a2111a6a8d455140133f64ff8a0f138639ec52448c3803628ea29ec4cf0d5e22245c88c2b11261cac5c4835705b63ce493381d518b2)) (q (ReplayFast.packedGroup 6 0x569c1fa91bca2e72f34368926d222a28c44b588ed148a130c10e9277106e4cc44f584fd07f63bfc40f882317122c5457d8595158a2d7c21c827722e549de4b588ed0986486e3da8bf309fa108490d526d979a1b444f989f9140627f431f895311aa302c45687b519ba2edcad3921b883e46f616c839f25a11b4636886a902261c0469995fd144a1b4435481130e0234ccafe8bcd141627ec51c91bd145d48061608682a14300d40188033214146f68e889e89a6757d436d46d1979a1aa408986d1137a26ec4e289c120ca271c4df908120da473475c46d1979a1b446998a11146a280447a893712e65aac5158a431496130c88a8cf91be6108420f8bf319ba3b1c8de46d1979a1aa408986d1147a47ee8369081239647361da8ebc8da32f3435481130da228948e4d06d228f37bc75e961d210342040a691629d7b052c5fb8f8e9bdf0ecc9ae83b500225aca368cbcd1d7a1aa408986d10c0637bc5b64f8f810e158c8e195609bdf5a245f98d730f62130c9858a83205637ba368ca0d26920db47c7889f0da228e483691472392367412d8bc7210147260438563029655245fb801923871164a8e514787660ed46ce4f8f86da24bc6b987a919063e3c26e4ebd93ee3af44fe50818b163e8a75ecebd13f141b62b0802b08ae1994533854123ce5a84808c3490bfd3e661d996129d7b0db44f9891712a623545318ded113e1ec45b881d51e0137ce2618cf9084220dc43788ad1fa620ac7998745202230a2699cf99286637cc51196a91a662ff26f9cebd141237cc5184ebd9d7a0f727ccca03127625dc7b38a2d148a0db430186d1113e1ec46b993f32cc62dc26f7c36d0c0637bcafc88a50e563d727c7c96b2cc2347a780ccdd0f6a0b647c28799099a133c84e87190b6e19043a44bcd8d52044c5e6826f8e0e09bc89b4e878b1616340424c4d8f52360a5e6cbcd0cf231344a388c9137a26dc4da89bb138a36b44e34c4d979a3a1c6264ed58f6a2fcc7c29103062e514427e4c4d989a292a743cbcd1a963a1a75ec4c317fa227c44c88a31ae62fcc8368b050e5a2f9c541882b1d4b3a942ba4eafacc20bd2743cf6719fb2ff4ada889e979b1aa40898f7d0e0a4f6c5e68563288200348e0868d001e4aec42d8a8b151d2fe65fc8a60989b284451a8a0111ea24dc4b9839f05b24752610d1cb001a47043468011001e4aec42d87c9105236b25e6c7051efa1bec604935d076a4de253ac3dd140d11362268a02831b1ecc18c4113831a27640898a0f149228cc4ff84c3073252a249ec1ef0b062472089c18d1e02044a48ec24704860aa410d48c3835a0bec624893c83a714c43a686d32885044e0c68113138627fc4ec88c3148e24745148a41146624cc4b788f1141e130c17087d90ee64d844458b230fb61cb454b8aa3084239d43d08fed01ee03d45538fcf0b72181c321859703a6427248ec70325fa1d3453a8c70918706344ff89d916ba227c170962c8e471b3405d8c208c6b0b8493b418d822606344fc8a0913a6130c31a8eb1146d18d64fc89d3141226f47308a350e024874517418d9d7a044c4618723031a33f431a89b714262fec45687b52936267c7cc94a28c6b3e3c08988c3031a18d42bf8a3f290a2fea31acf8f0226006c4618723031a18d476a8e8723a23abc840891d064616342c5891101a22f3248ec4c3189a24744ca5081947e43cc6234f8f8226230c391818d0c6a3e3c7ccc321003615b4a8581ef0b06086c11f90b706053e3e08988c3031a18d4a518cfc9d0f29145fd8c67115518d626189c723f23a1caee418d8e46006c2b0856319fa1c040c689b7243a282a0c6c635243a40f40c64e77a90e26220c6c18d21a227a231ac4c3128e242c4e08eb9052618d44cb948712fa39c44d991d1137533f63918cfc995f2c545a4880f195e2a82730c4c316ba227c4518d7317e61e643968b65190631ec8158ebf05d20b9c7f685750e2206b43a780ca8c6b0b1ca4d87b70f721ed45ad87db0f9e2b4445c8c350c6933f667e89e1141a08d468acd2719d933f626182e10eea222c44c841b27293206840899e92531cac4944c69835a3e62391cc690e46491c4e389b72bba130c68a472387261c8c5088a4b252627ba391c72305c23202634c01b0ac2158c3828c69248e3ae411086611f1e26fa634c7050036158c2b08c690d2233f43828691235a176450389a32a7a279267ec70519fa37d6b378a1099fb5a2c32986f9076e0aac15895ed0c023624b2489e098d348044e291f90475230e08989b51186280c60b88ad277a491c8fd89fc9187230c5008701243a27ea461c8c318d24efc4fb4c6993e631a4a56831f1be9230e4f987050d2259aa089c1131e02044c4ff8a0f13b2230c29382eb19fa130c7308a47228e445473b51479ba619843818a3b223b3e3c96a4eef8bbe486a75bd5b5115934564568c97a3f21e62640c4c30fb2203c3ed88ab0716305c4f84a87983a2622484cc9319a5044e4618113141227e426189d3121239e451b49099412158c2b091c113a60d5c16d89f9098639844848a310e4a258c4e988e5124e32044c591150986398451a870123820d5c16d82eb144628bc33386f907262a1c5d282ab26960c944f384b707f6577c0e681d503ba08f401f843d0fde1fb458a8b3d1cea3fbc53b4909946a27e41108391239a262c98891b11446) (ReplayFast.packedGroup 6 0x130c4558caf1479058607d86290d52044c022837d197a1a540b08145295641a48bb839113f6130c5178b01273e311c410899a8d2b03ec314858f0d52044c022837d267207340f5874d17925534300856d1c8a28fc8bb939f07221bac5b588ad10822fcc2cb95c484574e7c3754161aa560d44034806520d2544a07dc6290d52044c0b0858d01f6420411587051812194c2c593db0df2158c6f7800d23822a2c43e40fb808a058492386290d52044c610903d0ada05843548113008a18a49238805184219e407d926b207a05341de800d274e42141a6849700b20b4c1aa869f0d3a47ec35b9127122202ec5ce8c7a81f740f40a6817b01f638bc7e3835522e202ec23091fb0d2a130c5d88c7b0836204459e9468a07b05346e08ab70a8120160228161248e18a435481132b4630840a688050ada096c2a08451242920163548113008a18a40b092471842053419085df0d8620141de834d06aa47ec9a2891d207a01229a2c301017203ac26187a1103e32bc893ca3526aa28aa402c6a9022601143148161248e30840a683210bbe1b0c07d85208d2b130c8938bb118f600d42488811162a2cf441a86951d4651a43258745100a12e42b95325988e26725d8c4c31761485e51a8a4b188e26b28fdca031402472669b8bfaa24f31ec4088d73160a227c89340fb81a203ec05c51278d9a449a610c6790b163a1c4408083010230820b0c6290d52044c02281612102162c54d91fb239241b466f8f8f001a36743468d8910f9337e840800f26ba3af254dc7012439058631486a9022601142c5858d0bea1c2c465844d029a058495283611536337c6e0834d0ada38bc1de4cdf829a45c417f8451017239442a04a9b89860c1c05d8c7b10222c1459e8bfb0d290d8683481f5051602720b0c44d06421b0429083611602337c0b045f586fa17d4afb929f01062a6a2fac74d179218842fa444d889a27e21b0c361145546b6a6b8a4a956f11448b8463b8c765a8455b503d81a2047405c4a9b81020ef2314c0450c522a6c2ec91ac9cbb158cab04a9b8d52044c0228a9b0afe16042c1903d13f654cc90b9533060e02ec06884c318f6204459e8e5ca07b15fc81e89faa42f0c8c9bd806923ce322c54c849d08b940f62c180450afe54cc0f886a902260534a958301017203ac3d08bf3106e3bc2314c6a90226011454d857f207a4c949a28583275205349bd90850c5207c48f38379242e4fe49d353a98b06160443c888d272f130c652537baa5a0534728952b05fe02e29bcd17100d60514a955345a64a40f42ec85210d854c962bf89fb0afe28fc3548113008a0c8c54d84c3264a28d45fd8caf11554c96261839f17f620844558caf13dd40f62bf903ca5ab22b45f99466a07b541451c4f7397060c6a6f9c32322e245d418281f101b601aa54dd03d06fa1b442bf8a9b0da615242a5874d2aa652ac8ba814d013a1adc5b3824f27da16c254dc37d17922d543178631028a48545b3907b04b22a6c1de429ba10200ac75e92ba808b0a6c77380448537011414d8724981f42040158ebd23812f362618cea85371aa408980451ee64b5460793251ed22f346f9836d268a0a6c15282a311bd4d1616c84c30f321b8c41b910f268a4d9e2bf892aa68b3a8c2b9848d22df45bc3274bcd8b223bac320864306da450c6b987b517e62f3404b809300c23d725e6c4c320563e1464187490fc2434475f840108da2f325cfcafb173e1d22992cc0f008a130c992934519fa271a9a2cd4b1dd54c963548113008a3dcc7b492d5a6221b4496a8a450afe4e7a96ac6d10afe43ca947d08504c149de19386bea4db2ff4525525787360b041e64f73981e214c7b9521b97fa290a8b9c4b722e546f6a0291369ee73dcc022517392aa1a12893cc0b14953dce2bf89e89e671cb42b94e478836391a763c41f0b6d37ce4e08f7d0e0a4f6c75c8da78ac6349e1da86fa996354448bd4c0fa77e01125e6c4b50ae6349c53046d18e023dcc658928484573df438293db1f32449c3464045979a1b440228947121623244de89b7136a26ec4e089c709863de467c822b106e3fb46f9422b883e10844648947045501165e686d124da01145168a232d52369c50384c312be238490d8a2294f306a42ba422b97e6337476387a0808b49b45e686d1008a23644ab891b1412284c506863f0456137e25b90770c0a181c26f83c3915a21bc41b83c30af1137e1fd8a7884572784022d26d0da245cc8de88e5124e28dc88a84df134a0b1c0228f33106e21bc1158fd318c6191c3228c0e9e67076c398c7b1158901164d2911512c6249c4728045115a1cc2607c6070cf65684787473197f628da115c8ad10de0b1c79986eb0d0a321c1d0860710b9011616381db09861ec46b987890f522fcc8138c0f045613f406080c7008a1cc492b83d30b31137e51b9115124e239410e89e7096e137c41b886f115a3f4c2bc81a50786191c3228f0f16bf0b143038c6287871bac1e1868489bf0fec26187b11ae61fc45f98b5f09be10f47f780c100861cbc38881d5158946f693684c322e6428436891bd106e49dc31f911523a23a8c4688df2a4ef47444f851bd89861ec43f88bf319ba2ef42138ad1237a27c43d08bb72be62eca8dec41b1b1545ce93686d1179a45cc4d48a45146246f445692530dd146f60ed896b11da1ec43da8cdd0b32))) (q (q (ReplayFast.packedGroup 6 0x2fec45688ab0f6235cc5a493951a8a2c4c19083fb158a073418380bb09c52b263858d3d1be2477c5648b5f97f6527c45540b18e16087427c851b1ce2301c05884df93ba28dc5228a4b26be28b20d1c40d0346137c5af8a3e9b43165c2cc860107d649ca6a2ca232d52289c73c89889a7b1774190893c96bf46b472744df881a15fc0d1821d1a8a137c4ee9087146e280c47c893b12ee29144ca89f1145a06b417083fb096e15e441b883f0f621ed43f8872b0b2a0c5c6c583c9079a1814077841906b6255226fc4df13fa260ca8b89cb035a38d460b44df89be512451889e71b42262a26fc4df13ae263c8c98c1689bf0bac5af81ad09be34f460b4e7993ca51346d0c1ad096e38d25afc63f12fe3cc4481898913020e4c5af4d45959e529458989f90c7e53aa589cfb7294a4cdc26f91af07322c4a0d1c40d043a011428d83251c3a068c51f9499273e22b45178cdd1e0a104428980eb13f628e4a4c88ad0f6a3b2426f4bab986e26d20d1c6c7043a16340d18a03148a27c45168ced106e1fc46c584110a26162c07e888096bf0fec25b8bab1a8a22b410586071d621ec487885988347068c4fc8a23289228c44f388ad115e22c41fd84b70fe2363c3968579087a3bfc5af801c8347068cb3a89fd1b421044289858b01fa22320d1ce7913ae289c4b588ed13d6305c1fd88ad11621ec43968ac50b2a3bfc7f681a29cf3137c1cc8da10822144c4bac0fd0b1600e226fc63f139227441fd84b718160f0c83b88b10fe21814303872d07b74ef421e40b189be27e446a89172cea27f44da89cb183218fc73c820b1d3236841ed80b12ad1137e8fc84df14465124a3e8a3113ce26f445688b111660fec25b87a90fe21cb43958579087a3bfc4ba44dfa3f2137c4eb8a27072658fc4b5892f11da27ac4e08c1707f6358c45688ab116644443da872b220611bc0048a5a89bf47e431f84df182e22b445588af116222cc3d487b50fe233743df8d8f0e5a1cac9d489b313760fec25b8eff087a09cc9dec01d0af14ea61cc863f06ae3a6419c8c2d18aa347c66481ab01563e440be44df8c7e2334487894b139226c426f89d0a7370e8c42e537b9e8a4ad29aac3e90a7d4d164e48999197225fa99bd47d131626f47b189d2881b1034992ca3f261f338c5fd530d808a500ca67530993f628f44df93dd293a263290aca3f23f746b45fd51f78a8247dc29d4cc785b2331a8d6c8b1224f1cb4891c5e721d33b8c2bd50e7947e52644568cdd273e3c162db8a2e9de32894773ca3913d2263465c89a69c8b07b42d84dad8b02160c6c9ce5301fa4c026bbd499115a4e6c3da924c99c722c45e1c72d1de1232e79488659b1e1eda31dd0610a811036022840d0b1a15fc2c585f5119656bc0a6903d16b2157c006916704b602748b8837908a218ec2ff440d808a15fc43289f913fa1134501863f1786103499248658afe011443286c719c6162c2c688cb266e35dc6e08e3d153135de0a68b590abe472400683552bd534ce2878b2f0a71338e43286c70e1615fc022858b0b1a232c0a68b5900fe338c28d8d330abe142400680b904b64c340744d33808a533c71e8dc099c705345ac86c721be143c289855f20aa096c04e83552392271c516926d1e0a227a610c2ad04892a6e147838e90cb011454d91ad0daa21940a684bf16b20d44ad68dc090cb16342c58931107a2204432930f188d2f0e36a851b0b16163472980fd029a12fc2888b592b5a027254dc57f008a2a6c2068a2b138a290c4c980c7035a439c4f7440d881a1b56afe8d32897f1b5c942845119151036022857f0b1a162c024840d17861ae4729814d16b212fc03f86d50a26143c04e819904b641525e1c58d0b162f0c0a68b59097e1b5404e8dc1069a227444b855f261208f236ac6d7250a1b54abb4bc39ca600ec04186b525692a6e28d858b0b1a394c07e814d0a262d64217422b99c61b9a0b0ca2d2d521b9207dc1450ab101163548113008a03ec0b0822b14160f748408a9b20da2e7666f8f8f25750f767be870527b6369c95d422b81f63b9a0b0c0fb141603ec5098a0913e6246c4ab88d9008a1aa40898161142215fc50383dd0b1a08ac4cf8a57040a419c5fd88ad11561ed45a4910112ca1a94580873c8457282450389f31236255c46c95a304562e82580cd730f32136c17282e321d108ae306860f17f622b44558d731692017c366896506aa1cf47ce80bb045613843cc83f5223108ae3da86a5098e1c64105910082c316342c585f481f703ec4fd816101f61aa4089822b1efa1c149ed86299b4e4eea115c629008a0584923867901f628bc51e822b06462c0451f88e912ce36b2580d3971311201e3828690845728941158a3d0d92227c3d88d7318f602ec6bb8306845728942618a3d147e183430788e912ce32bc5459209103e20d4415880709f905860b080fb13f505863548113008a03ec314816104564d6c512912313d11a56172871884570df438086dd0dbe37743a6956b05060274a55416181f618a4022869502c203ec3548113008a0df494b8b01179208ac3008a37148a26bc87996929603004c2a5874d03ce52aa115c62902c20114354811306fa03ec5128013179218046ee94ab039a070c8bb8391178608aa0b0c0fb0c5201140b08695a6b61a548d68d930d911a562268695100b2fec51f46958642) (ReplayFast.packedGroup 6 0x4d74008961d001a47048e595910032180cb495243878e0af4a1e8290a42f15040a691aea3bf0ed41d983911d724d74008800d2382472cac891df0031480e20d9108a0af415c4c951ef850602728efc36d058e081446f4bb58c7a2ed28e1c5810b06020a8decbc7010546be2c08583010946b650389e5144651744d14e039c061ba28c9c28d03f1444654c8259049e553404150f993a2274c4ee89d720ca276a848c5e30d7941b63d28d1e94eb29d45044c1d85b2307282bc98b131e41944c44f31960a52626e1c2d922891b465088a3513de52bc4c9440d810e02248e14045864a387200dc045003a157400d87051b85006e2068045003a157400d86d11e6241b47d8ca2526b627ec51e8d8913d13cc6022801d0aba006c3688bf5299e103489483b3210237dc9ad863d056628bc872855908ea43e420885b719ba21bca1c4bf581122a7c1da8ebd2c6d1b462ae870116321b5437d8da7239e2afc24f90f8881b160c2bf8045003a157400d86d1299e479c5fa82612a66103471e809c97eb1b442ae83b321025524a994bef948a180c5164b7b937a271c4e2920313752546474892b12ce1d1a3cec8e11246257c3a3444d807a00e428a412d911a20f443e885b10f2328c43d401d825a00740228b7b248e2fbc22685d90afe0ee45fa89d5147a3ec42ec9248889b012c4a88bfb115a22ac3da8b4929fa3c143ce851b06461132782d5c1146911365fd88b10e5a22ac5a488ad0f6a35cc66c844d278615d41fd819f25de138a74ccfb113b91e765fd88b10e5a22ac5a48c9d0f3933664ed949b13592fbe00e8b7b248e0114096801b0abe156c2ef8e350642012449e895117f62fbc12fc25f115525464ee9087140623e449d897713e2292c4a88a2c97df2fec459872b17de260c5008dc513952fbe024893d17f622ac5a49395115a1ec42c6891d039a3cc45628a2a96f70114096801b0ab6007466c870716f62fbc2a4854b0e9a501425e8b870bbe1b74143869f0c7a4e3c03984df13a52fbe36f86db15fa2e1c0b48bef0a7d336666c8e3526a64e3c039920512b2266271ac5df071933668ef8b5f2d4d2dee022812d0036157c2ad801d0e0e505455585df0e9a14c484893d8956f163401e814d207a157c928800d01720bfc4bad5cf06a104b60968a3f025a25d444046a38d461a6415682d291032fec45881a38e5a068a206c5830b020114986952e825b25d4022812d081a0074137857f0b1a162c782855b0abe33645bd8a0313e222045168ab725892dee71a89830d1a22340d6839f17f6096c4598b7b013938d666d8e35073e262c8c986e89c6b38d45fd8205115a22c46b987b519ba1cb48808c4f0d4a10cc26d4ab79b1249ac12d8601013a2adc2ff4e359b9e25ea66dcdcf1301336690b8885239618f412d809d22e2186c22885fe92eb0114096840d003a09bc28d83230d8617644ba8a3d147e27ec51789a7040a2fec45688ab0f6a32bc352910092eb16342c58f0512220344a6f440d803a09bc096840d135e271c525836d13e2280c16c8cdb0a133b6c516440d803a09bc71a812d003a15fc206850911ce25d446a8953122e27dc4c189df136a4f8482b914292eb15fc206897511cd328e16c8cd891cf28044c994b1138a28ac4d689ef0d4a239a284c0450b1a14242ad851b0b1a162c03f8e53151303f42894975873e2fec5d088ad115622cc3d88cdd16921cac5fe89652b2a242c4de8997137626cc306805f189e2b1420a8c3e8a13011428d89750a21103638386d4825b00742ef8045025a28fc2068b11064216341c68f050b1614240248881248624740a683010171103600e85df194604b45258a03008a0e345b9412d803a177c651812d008a1034190838d1d3232f454481eb03ca4de403380e5060a0d548e48a3ca1f34e742a04e99809216342c58e991e0a156c2af8f3197f622ac4588b490e5a1b242b985750c0212a40d692af22193c162c5858d207a3a1c041808122513a6644295af029a40f45ac855f174a472c1678244881b103400e4e79968e3d9271aca3d1a8b2fec9ef88aa881b01142ef838d19461032663c1f91239328e38391bc9017202c25c4b73998e271a206cbfb11621cb44558b49081a15d2096c045003a177c1c6804928f615fc0964ac98a1e1444597863a881b06b44be8bfd132504b600e9311261102c616c8ca2803b1034058812d003a27748438a37148a26bc58b8994803b02c46a2812d081a512c45688af116222cc3d887b50fe2363c396872b16262dcc31f8ac909be0ea42aa8c1929fa3cec25b8fdd07f62b14139843d0af2087c00e4d459db61034058944b115a1ed42bf965a96e751f44d2929913152c4eb2c89d6959359d4a888c188aab526c4d144df988e2662096c0450a3602c4206812d271e28fc19186c3043315fc2f1412d81621034022812d0bc608641dcc32316e50866a2588ad0f6a53f43d884df2b260fec03991ef0b3104b620680b10036512c45687b529fa22bc6c7804b1c9a011428d83b90abe2b2460383230e161b0c2d585830afe43e451c8555273e12dc34086850c020af4370958f070a0e0c24281af043204bc98c812c95931034058944b115a1ed4a7e88b10e5a33b4a4044df93f21136b3a9400834732744c640b1881a011429381a30162012456484df0346149c022840d01620124564844d043a)) (q (ReplayFast.packedGroup 6 0x15842b18df50df218f433391cb2382003400892bb151e367461c8018853708dc31492431b4e1b54840858d1ee61bec37c802b181e157431e800d2b22004414d8019058e2a3c20d84b72c5d3dce7b9862924861b5411b92490dee19948ef52498ac2477a7b9c6292486163484086d51b4e08dc2c5857f254a3dcc37c802b181e18f48e5800d2b223674b4980189ee742046d392491ee61bda924c63d0cca49227b9c3910aba158488692bb23820034ac881ad01e6006416382051ee60f32921d243046e18a49d1851d0433086435e53a3864e086435f524390c208dc314858d24864e8a9f7c55d2d054e8e37d86f90056158c33391cb23820034ac8801128b648a2921c6290afe08dc31485e30d7a37d437b90c70cce505c1db91eb2552064c27392e69beb16342b186f5076e0ac46fa9243262b402c2d285fea487162cab880829beb498429884e70bfe0a34b1a42378c524bdc9ed93a30ca6302437c8563072208dc40385df1b0211f428e82cf221a472c95d8eb9035a03cc1eec2d9287908de31486530df20e44604856327464f6c02582371efa0f7454791c12b22106c1028b4d1d72440c3db8aa30b752d36ac8857f229650cc88642378c5215fc32986f907224e8c9ed92f7262a0ac415595ed0c02187471592610b4a08dc27684f5017614746fa944d289e2d343c58f53939a26644e4943312fd2d3644f94410f6225ec5b4897c92931e2c5a646298c520224045856127b61bec37b966907222afc31e849f27de14e42a092611292485c1a2834926b618cc7a993332485503628e90dea48728f44df836d14c2227c45287a90e56490a999c3212b993d4eb348a2f26b6282c7a98c3914713d4e4f5969313352526314856127b64cca426c84d1e5118a67a986290ce2503437b46299ea64e8c314851d1b0217644a48da7197a4ed24a4d3a30c5214746c085d9180e437c97b8f53262a25246fa863d0ac650848a18eb8a747508c78846299ea618a49d1543d862e2e0c9665433a2621a9484f53a3a5ee3d4c98a93a3100e47e4a1386fb0ac644348e592bb24520e4c54a8b831e2d509e1db86f5032615041f491f6a7473d4c98a863d25ee37d4a199358a62b2af437c8563076d3d4e98a92f71bbe198411093a3055611f42ec85df1bea509c28e8c072572150c25e92cb0c0250f44d289d314463d4c4de543da92a227c3da943d2025509e98a8ddf0cc24e8c11082ab08fa177ca13544f931227444618a06a89b262c50488c313a5510644f88a50ec61cac78b9650a84f4bdc6fa9359113e22943da872b2026509ca1ed4fd083659e2a19c89f114a52f43959427931637144e94df59bea28d2a10c7a9297a5016a5f89d2a807169403d5315810e500c37b86f907662e9443093150a3a437c603940523f247b405d93c726ab0db48a2531587220ecc155931510c24d549e7531590c232f451e89d5279e01242ee8d3d048226fc1ae81cd159a2e443e69314a807500c28e940501a61af486f91c30bc5501635e8fe709e650149fc541586da0bd2a01c63d0572500a9aad1c30092021ca0a8321047a07140f5808329de49849aa54158aba47e44ea8a3d292a227c3da83932069501ea3884f4a8071bec2ae9402a80b1af42d584f2a807282c51789e9224640dc41b53fb8ac22eb276bc41b1dae39629fcc63300f52d5e2b08b56a263106c10280f32262313a71ec5d31c794ace9598910a7eb11648f44673807a00ec04185cb0b0a19ca9ecce6d13ad37fe2a0853902d6592a1b0c01b04de0d842b183b51bfe16249a9c14b25df0ed49e2436184de006c1b085d30e0a3df49ed8e3d8cb249921b0c26f00364bbc2b093530bae173c2c493d9002a0534006836112ea0ecc840928b0e021adc71e830701a23bc29f9c9ad2a0227ba9ecc26f25de006c2b0930927b14fb64ce89df13ee32e44c153d980223f229a9c26f25de15842ae801b26a60054006866b07662f1c157939d885a172a984c5870105402680481aea5df006c82f801b04de46f4009814d153200342a0866908ae112458c9308a37b0ecc90c4ab395f649aa137c01b25de16242c2826f0296066c9e2450d80b21a72137cab304de006c2e985850b12161c977905f029a4d7c045865d0ada25d471e850d0b962e949ec450d8a1a141c05c82ff0d8538f671d8e3d2ab92ace00d91bd20be05342c2858925de4d7c2b6897506aa006c2be905f0b82175c2c2939d06fa4a141bf93a519162acc35a851301fa3bc29d2c74d1c794e769ad939ca37b006c2be8585274a006c2c285890b0e4bbc8de808b010a05349afc3bd251d46f68de8ba526be172a8ded1bd24ca172c04193d9855e2f1a8ded4c1056646f29e2c087251d34de69b86e4a78741a41a853a9903e13f29d2c411147e2fec45687f124d749ac4fd5349941a4d2427e539da74a28f2947d28f06a54e3e5038cd313114de650989c719a62652546c14d151a2a6271dc0671c754c268f3855904c205dc04e52efa6124cbc977425384a60d42977c01b0b0a4d4c977814d151b54a4546535f857219ca935ca3924d628929a9d05f00354cde008800f08994c462c3858908994c2600d93090b0e1624042814d2a922a64842874ca61b0b644dd530980364c24aa4905ea613006c2c292ef0a922a3482f52ef803649ce54c905ea4d7362c4f452518afa006a924c3b50766) (q (ReplayFast.packedGroup 6 0x420472e887b1d7205345ab4b4da102263c50689c1035a03cc16c943d072200ac75e8af3801a004400c4acda6660c8493092b50d6a500c27646298c5228ba4a4c4b7106a15ea161c9e9131a0b0c505468b9852075462c4629846e27a4505898d0e0a0b0e20d91231ac239620f6c025046e1c1438081ed058618a43458939931628244de8c0f035a03cc16c871d872250f2345c2370e0a1c04345959900d21304345871d12f6267c4d1899b132e06b4079860305b250f461c83911bf91c762c690810b1639742188e3725764434a198a8e8d1742042b085632576443454794332b2118a61188a2e8587012401282370e020b0c840858d0b163974345862923811a2e2b0903d010918a695d8b4d151d0b0e11b870503da1c049ad82311316269450489e7035a0b1c02080f318c62bcc08a4231931a282c4f49433134d07b6518898f141a27aca1989a8804b08c4b4181ed0462039c28e86c3064a08dc38287011dae47b49e3836d058627344e989d71392266420d82c7040a237c1c886ff0c7a0092161c1ed0462039c28e86c3064a08dc38287011dae47b49e384d702121a2c8fc8527058615fcb1c42c386da28c41c989a9162623dc3d987b505862e443df87cf05ea18a417b41ed84625a0c0f6462986da4b34ab18be303560aee0dc871c83db08c407382370e0a1c040f689db146a290c4c98a11072606b417d80f320b21ee43da8c330ece1f3c5158115245e00fc4d682bb1a050ade1c9922885374d4401541ed809208c407382370e0a18a414d89490dfe07b42bf963683db08c411b80e7009218a414d89490dfe24e4382857f0092039c4df836d056e022c24f853923d249840098bfd03da086c45282410e560af4621898c856f039c57382b70ce23ff435c82ad26ea0904aa784f092934d444a4857f22ad25269a883b7174a094415586b9048207b4aad926127150a6e11b8705053524e611b8705009234f414dc57f053518a611b870518ae012411880e71c9618a449c86ff0c7a340c4a480872c6e162ca0b8acd139a274c61c89c8959b47e41ae878b113e22943d4872b23c2248456680bb039a13cc35c92b5039224724a4c2370e0a08c40248d030dfe039c62686b918421bfc4a482b700923dcc6fa80bb039a13cc1209417055a0042681c6ff01ce0c8462680872c6e43d495a4c4d8dfe039c5738c218056127c65e91e895cf4dec15b8c209273392c62b8391057647e44a4889f114222943d487b50e5647849a6836d1c7e0bd4573938f1eba261448181d5052e3c0215dc0e7064209440438193256a556c49c821a84a34d441db8ba5238d08c611b87050e0215742b085630de61bbc68a8d9d1dae14744e291cb278e0c9402286c3147a2434a6c854724c2063c128823122f9094612882cb05751a2e8fc8b3f230a0d741c9934b0d163a6c3018a63118a241c96c8d03113e02ac3d88799189a0f5c2ca4d9d9ea615fc6ce89d71392479485f4d9d8a3a24347cb90430c023674301858d1cd6162c42d92612741410e486878b25b2228c098872d245a33b42c6858b231a21f4800c0d309e53e5e76b91f90a3a042426b8a31125e23b45069331167e2704513832522124d8436184cf189a18046ce807b1cd64cea626c35d232e248496c889f02b631327a9c51d14723d4c02296389ea73d4c4ea4ed78a3a45e406f83232b363b5a7a9c2e106ba042426b852726b618cc76b89bf0f164b64490889f014a056c3da80cd18aa410c3a74ed78a3a0c8c527807b0d85345611b87050aba1c04921857f1a2a276c4c98a11035a0bec7cb87b89a2b315c68a8e4b98ae479430189891096281a68acd15139a274c4e48ed712fd345672589811a2a1e2a725d2451b8918a662b86290d16180c7a9878b06ba227c45090010f6a363c25b901305f6392a921c2370e0228f411b87050aba1c0492191f913aa26fc1c9898d1416179c079943ca487490c9e79249809234f2921d35b147a27543c588a50e5637144c64c57931e28344eb884b98ae371214dd639053518a64c589a51412274c62b91a28537263c4eb8b131706371211bc84b0536503411b86291b4e1b54840858d24861bec37c802b181e157431e800d221a2a3c00881ad2576006425b9037106e15e2921c6290b1a42046d3829b281a08dc1c892430dee566431e866526664704006910d151e00448948eb9112a334c3db8aa317d9490e2ae856121864704006910d25762a3c76b8018a1b735842bc484b8c52212c37d86f70cce0edc0c985f70a8137d68fc889f114a1ea4395941523c1212e9f788610536503431485610ac6212c37c863d0cce48a48e591c1221a4aec5478dc5206e1f3a425c29b281a18a42bf839110c237d49f7884b20b3276c4c989c520b22842425c6290dea158c1db93ef1ca24d445d282b1055616346fa823721b6490c425860123ca162c2ff80830a6e02e405d944f0c06263c4618a0c909701246fa91f927de0a6c92486bf047a07340fc828d00f613d405d944f0b2e212c599872b05f24782924c0491bea4fbc14d86290d7609040e681f900d2162c20584f501763dcca27878b0b2e538cb2852438a66139c2c580b90105436e430890d0bfe18042d284f30176436c8efc9db1326230c50850db92923dce8fc889f114a1ea439590db23c137d69f78861053608dc314858d064231f43608df101ce) (ReplayFast.packedGroup 6 0x1e35b807b000e18ca01dc6bd0dde161c01d85ca8e3b150c8c64237804a07b480584e51916417a0f6c025046e07b4161c7050ba619641328d8083db08dc0b88025058640bc279935b01761c7476b832501a616242c3888503da21ea38ec2c309da150c279892d046e009438e8c5710c24ac47e0801523ed218606c8d028e3b0b0c817823702e200942b08563181e175c19086bd25621bbc00a800d085a378a161c23702e2009428e86b90d7621849ad8beb10ca099637b86f90ac60edc15a871c846f009411b870527b6174c32c8da7042508de0128589046e099481784f326b602ec1618ed701a628f4118858710f50b0e11b826509e602ec817935b02e200945668321256255241c882c31422264c4e28cd31892583a5a6c1ab07912b36193889b81b2417a132c02502e21ae449c4237804a16240b88237205e13b4279935b0176099476b80d3169a2454861889b11092456a7d887e9137430c118887a84cb13b4299926109e600942c482650bae2d3435e4265864e03641bc897504c908de2b18561004a162428e86b90d76084c33586f5001a0994a7a928f0642401a109c89b24c907de963837904fe0d420b8c0250afa05c40128c212016084c28e84e521623f0c09881f70a72158411b86bf10c24fe211bcc2100922b34380935b17d62eec96c934513a107de0b8900b004a308410984e51f861474024858926da299c56681f684271b04361870127f107de0128589201613946458b5682e300942be8213004a30840b881f718ae08dc2eb91350d7e3134380935b17d63454432c63d122a28444f789db132612dc17d88650d0124569ac88a1114a363c3958c651229350e0d68988922b26046e289c8846f009461081f702e2084c11b902f09da24b4279935b0a8602ec8ef9359114a1cac01281ed23c224546814d158dfe064c2c391f69a0716242c3950e846f05c4109823709ea02ec50589d51186263211bc213004a30840fb8c4d010e05c42a284e7046d31d6aa588a0846f4c8411b42d78d02321c79042378c660b5c2c48236989b009462b851f0a8e150c6264c578cd24c12626cc750cd6486437b82b50d6a30ce2e58587085930863828eb483ef00940b880490ac2158c566821303ee40bc607d35b17d62eec9ac88a1114622946c7872d0e563bcc1638c63234627220fbc02502e201242b08563159a162410981f7122a0994041858700492eee9f98a2a83ef00942b085630b1207dc5ab8015001a10b4607886125160e2431996411775303e012866b0e021ad41c486330b960abc15482911777498427a80bb17752fae62b8a4297773b9ca274213804a15f401282130ac2158c5dd8f7d1c792eee0b88213004a01242b08563159a16245dd891516ad2eee72885630ac200945dd814d001a02e44ba866b0766035c37c90851cad2eee012858916af4c24132c5630ac2073cb0e910d2b2209945474b4d8de653d2566c5d7226a1afc38286ef26f6085438ec5cb0b0e3fd2109c0250426086e32c8abc842705c4024871d0426009442f80250b122d3438086b5159a086a0b8c0250a3a05c489a892d0ac6012c0c7917c84371c048de821b076a1bc493285870109086e9ad821a969b009449cd1bd27f6369c37d935d151a4b3a109c025237a175c35f87010e0a4ad41098939159b00540a69561020a2a6427380b89273161c01d471d804a409489a871d10bf245482f471d89e602ec817935b058628f20b8c0250a3a3b5c8129135205e4d6c02581712c02086e37f863d147a50e44368b49043505c60b8917c84cb32e400c42378712559c132938083db461c53089d120f226620e7c5610ac60042012c2370e0200940e781ed2102163438e87ef239507b611b8701147a073e01281cf0aba2b0c11b87010e0a2fd4566851715923b5c42f951f254207b48aa80bb12712b36840858d0fde415249cd35b058518a61b68dc2858726fc118c36d14c20b645dd41ed87be505a0e7c1ed0afe28bc11b870503da073c8cf82c2839f08dc38281ed0c5226fc1b6804b0462147450589e9134e106c1028c4f05b2213c42b8b911a121cac17b8319039e02ec8554629804a160c11b87011dae160472e9533020a2faa10dca61137d07b601282370e0a1c040f6851d043642042c6871d02e218a4192917d12421fbe2b084570a82162caf84629846e1c0401281ed1dae1c1410d858d16ae0db449c851d021218a45118c0f134a180c1c890d48c530b641b687010e0a47143f786030c5236644cd47efa28e2de44d1802b040a0e4446f4629896e106c30186291872241c4a187ee927308dc28e8701004a163438e817121023b5c3828a31141a4cc451389c10c5226a4192917d1242158422b8541029a24c2490c00d002200da0b8c1af02da05c4278471d81123e3a314c2d9189e076cb40421b9dae26fc16c836d0c664d6c28e821b064a1b0c03d84f30176248210dd35b1ba107b601282370e0a1c0402481ed043a18a4840858d04362b345a6893921021c744c089e1136606b407982d9287a0e440158ebd151d1c7625b871d127e240c4be89851312106c3018d430fdf190432190c10c0612dc0d281ab0e921ccc021843b0fde1fb43f88b8914e221bc975912f11511c7625b81ad0e3a281c4db860321811c760d680f31842180c8a389bb261a1c740154c21835a12dc8608b578b16))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c34781ed0ac6009c003826507d642c42e293ac8e2f377481d45c5997a42b4b268e4884cb07b42ae8007046f54fc51d89d51b7626fa0f6c0070d1e001c11b83eb275a001c0138265051e08dc1f1858f04b20d2c1aa81c9231a11842ae856109ae45dc84b86ef1476555435582bd111e221c4498afb167a1cac4df8a0b084e0b645f48b35079e1e5405d8f9302be13c42918109019a1d5438f81dd03da289a11bc027000e09942ae953f09ea13b405d85230246048411b8a3b147a26fc22ec2d9058508de11b8a3a851f158c2b081cf001e163a11bd53f0bc21aac4448b91137e0b6417b82f906aa0734370834b0c02072c48e823684cb158c2b090c307664d749bb40278b0a15f4013855d04ca196462680270aba171413286591bee218498e854324c21d1c003886524b62e9425e845d0556161c988869d23ee02d4146828f22aa343ca35871690cb157462b445d8a86161c2e0845d2349218613285c5004e19646fb855d2999171613280270cb237dc1c880070e8e15748de8a9f24b610ac28a850f01d614646d99061246e040c29d955b0026150c43281f70baa28ec357888714e2413461b89c4885328ac4e290fb13590aa60a491f684cb09942a280070551099613280270aba14e4805851f22a64c42132c02704ca15742148669151a4c42214c55d237a001c54f873924ca15144304265800e09942a282a9804e15749ad8b570e710996013855d0a7214ec805826505521714a3b89008553157415442658aba14ec29c8007237a2a640a59535089a245400786690e71009e2c2857d004d026637d86590e1d009e00382650a8a009c31e8659147600ee9ad8428804f026401d8027189a340e2c38d028e2f28ec38b8b2a9a071bfc1db8c57056a4e72626c0891a29312637b80070e1d2e065208a290f76291a132c0070076009c29c900b2a7e2e0495486ff0c7a19641324c0f8b0e16240404b818a72402c29d8d212caa2e0404480691777161c22e40998afa02625abca3b0c7a55ba57ad4e714850266013800701321d1c2dfd223147510a63558889111e2d246c786c9148631944f74099800e1a3c04c42a9a5521bfa132d35b2ada1aac4f68a41148e27644e184b706c6379a04cc03b0a72402c01392a90b7e1bfa01dc57d01321d1c32c80070ac61584013803b24ca0994930826715e9099604c85630ac2196401d9265000e16242c3842d0b960aa4214840b21c611e434e403b81321d1c00385610ac61624013803b24c2099c1328af585264ca4566c88911222d24396939526b23a8c47a89370aea15cc88781ab096312c476c471797222d249ac814fa68228aa01dc0990baa1d1c2b085630b12009c003803b1ba6073c00691cb029e54fc38b403b8b0e00ec871807a807716242c38083000e009c01d92b8829f01ec85890a5029d1d1e38192f68133001c2be80990d1f15149b745cd8cd6085610a8c328133026400385610ac616242c3842d0d1e19ac2e685cb174a170a347c5630ac24dda2e6c007004e49bc29185610b0e10b404c85890cd6020c2e580d303f6085489d90e30dc20d5451d89d50d66221c448889314e21cb439585cd07264f622e6cced0a6b23fc4cd4099800e02642a2857d26dd084e5218cfb13dd02662b085630b1209942c48027000e161c2be94032572020c01dc09909e9009e2c280070076084c2e685d50d1e009c690839124e649842a182670b0e1624566853508ba572c24387470e6a28ea3a3c0d903ed1cd6355888714e222245c4904d11ea25cc49b8a1113de28ac4e289ad220638042cc87351f0a08041fc8746959b15040a6905e8d1f15842b185890d1e161c490d377076653d2347c5630ac2162401d82130b0e4ddc93c80071bbe020c347814d191601ec4ba845d2a7e38ea109c0070426161c49085450e7219a4546905c9243084c54c905c922b16242df95cb0dfe11dc98d48d7839e21fa38ecc59203d084e01d94030ac615842c48265000e16241d9928b0426161c041814d280e18ce04c84ec84271514387403b807615f4319803b1b4616242c3857d0e3a322caac403b807646f410986590dfe0ed4932858711ae218654c886091af4994930858910cb02140a685410926126c2e5821705a21a7414791ee842700ec8de82130a8a14ec29c8a99029654d482e48618b124c5a109c03b000e1ce43348a8d237a1c3c6d38589259d00ee00385610ac616242be803b0cb2084c93286f3049e10a2286c4bd0d3910a627a84ed0a46034c98442c386da1e52127d2610a8614cc12782cd097a14341a7403b800e0b0c817913b0a46048c01d42c3800e15842b185890e1e084c3358265839e4dda01dc0070a4600ec2a285610ac6162427a80d304ca084c37a891484cb1bbc9849264846f28e451d89e920fa269a0f6ca2919f6279201dc5610ac61624387935b042618f43358dd3039e0034490937b00322bd441e4025872625fa003c025000e157456192a1085610a401d858502e348ec22e91f700ce478a01dc0250aba4a84214842b0a2e162401d8a8d1ca5001e0128585000d00ee2c28024800f00942be802500760b0c0f680250c6605c40f680070076402c01285610ac61c748c690b129b2019c35c940b0cd6099201dc025046e235c0f68025007618ce2c39416807705c40f68007046e00942c4900b0ac24e2438e8c8b0075) (ReplayFast.packedGroup 6 0x3454791c125763ae48e582d910521f24016841b0d5e0db4444888f110e2dfc5c88aa3167a0bd46118cf30b7609dc0db871c8427001c2ae80270246084c478896f13da374c5198a0f14824204333841b096e2764147843707d6162c12c8a4728ae127ca9f92610a6239ac0f5858d00b2343c441449f948e2bb44e1428f88361fb45638b3d14da3fbc28186412bc5096689d902f0b16148c0698fa284270964147849f04261aac4448b4919f6523229ec0df270e466499681ef08150a3e2b18561051e048a24fc9ef1b362722249c86113a50a3e8408cdf039e00345478cfb00310966091854504b24be436d86df14d605a40b9853f201644ea12cc5451c9a001c2ae802702460964249953f07d615fc805828f2856536429186ab1112221c5c48a71093e27946d081cd233253f224fc6ab11221cb424f853399da283224fc6ab111e2bec2138ad508b9124e09182590ac615842ae8027000e124c24f85230afe243224fc123000e009c2ae85610ac609642498459093e13962bf900a893f151489d80d30b1a14f2249c54529b2148c26b8109051e124c4f58913129e27844d989c9151e1aac1ab82db0526221c4488b850f2a2cf43968fed1f2603343a787450c82108453644938a8a50ac89d83eb051e1aac4478afb084e224c395888714e222245c891f928c2117450689cd136e315425b846f07260d5ca36445d8d56221c59e888f15462bec20d8dd51fde308c21b8a6d015e03dc246894c851f279c67d8a3084b31bbc3798545262636e431085ff230214fa11bc41b01e630f482d8bed0d4a133c32085bb152a07b61ce8a5e8247001c51d845d046e0a3c091854322e2151493081ed004e001c249817904b246349718ac909ce4b1c18281eb06590966b10858304b216042264493800e1c3c39c8bf50df6473c55f93e7093e145428c863a846f08dc22ec1230a8a488a224c2d103d6091a11bc1230a8649842a38007046e1394275828f22e22b8c0fb92c7060a0ed498381eb035e012ca7c428f8246151499e4259829a2a342cf854109261a7413e8287013908de00381230a8a150c9308027046e05e499e91710d5e223c5518a2f141627a420d826515ba07ec168943703d6090418f8048846f001c09185450a86009c26b870f04b20e441d983b5046e4dacacf92c70176037c2994237846e1abc0198889110e224c5c88a710e5628f44df9595145e0db496682d9186e4eec10682f71c7e057c0d280a3090e375a12cc1ed0df5048e0f680270a7214ec59786270245078e02581248247078c09181ed0a7232dc9a8941a8247001c09187472a7e078c27a80bb051e38e20f1c1ed0a72078c805858326d9078e0f6853904b214ec0a595351532001c09187472a7e078c27a80bb0b0611720f1c00702461d1ca9f81ed0a72096429d814b2a6a051454c802702f22194347839127fe121c224931700d6099c39a82d103c613d42768fc10392048412048658cbe4ffa347c1ed0dfd048e01381ed0a722cbc29d862704b207b429c800702461c3c432868f28a64ecc1db468f83da219409180070a7604c4a9f868e90cb048c003825903da14e429d8a99029654d443f800f093e1ce2299c6af11221d9cb0442378d5e221c5389103137d048e003825903da14e409182370b7e3e9c65b80891b3d08de8058236824707b400382590a7614e40138a99028a052ca9a886511ae0d1437085a516aa54fc89d902f0bc2163c7e086ab0392048c090888f256a14ca46bd53506964a1422493fe90cb0d1c55c86e08c4f51d4699425984b207b429c808b196e021c28f8661059b0ecc37f42c3859a143212cc08b03da009c00382590e1e594c37b4259811607b429c8cb7010e14ec0138007227640bc28f8167016a0ecc888917701c61464091812123860ecc043808b0bc21aac4478aa30dfe2b9c132424f834a25520f6c007147607b4013800702f2096493082670e8e503c149824f159a1aaa127c5610cc20ecc1274259800e28ec0f68027000e05e412c87470aba0b0c2df922b2162101420385630ac24ee42b084bd10ca180431385af11ae05a418448d7947a21ee5be86ae90cb198434e82cd00d6050c8e145bfaa7e13d4276852301a616042c1853d906236ec43d42c384b207b43a38679000e157401382c307d628bc474892b12ce282c4f489d50d56106c447888715f629c459e8a6d086e3fbc246922689df346435542c389ae54fc51e828f003e02ec2778523021228bc4958a0b13d2275451289bf083614f416d888a851f27544df82db058509660038a3b04b2368c645828f080a54c2147c1ed004e001c0bc855d051e46342d2866108f21a7416795268a672a8c132425983da001c3a3855d2a7e09642c184f509da02ec29180d30b021176442845d10f509662ae80072a7e07b401381790e8e158c2b084f509da148c06e8123024228f412c806b04b212f4357888f1546548413282d1048e0a3434e425980d238ec12c8cc7209909965178a0b13d251744d34259801e09649ae834a83db001c13285450b7e099429992610ac207b49ae94f283db15840f682650b02158c4904265800e15740138a3b04ca0fac99a48619b3628d2347c9d50d5e22243df8a3d137e0e4c5f145c5937a0d8c51a426583da13d42ae800709da148c069858311ae13d42ae800709da148c06991c283db)) (q (ReplayFast.packedGroup 6 0x28cc22e89d912de24cc4788a29021a49842a28267148e180c1ba8b810d92327c1fc88991146190432187bd0e5a296c3c8873b0af60b847ca836702b20cfa086c027000e06a45198a2904ee02244f68a41096e11744ec8185024617ec29c8191282e283ca9f841b13860b6c2d6863d0bda30e45f68603109e21545238b910fea44ec370843701760d5408645ad830a16b429d4277824615fc00381a9145227b4520845d030a048c13b8a470b3f180c85f445d8352061409180072b324204313845d093f4734aa141b193922fb44e641a9830a048c01380070352194c0bc849f051e15fc0d8428f811214c42a392610a8638ac2c684bd0d3a0a1c142858b1a1e02020d8c49f03520a3c0918653030a147c2a392611c5606c4286c58d0116115c6ff80850bfe03648518f56893f06a41478027000e05e40918653030a15fc24f8df7218e167c217850d032e2bc22cfc65314d2115c2a39261234a38ac24a85be8a1b048c0c286531bee009c2869128893f127c0d4828f27c506c60d486ab11122d241478027000e05e409181850d2e16340d881230ca6061428686fe8a3f17eca0b851e8a1b431c15594172552151c2a18e2b0a19127e091818503521a5c0138a3513de284420d86ab111e2a8c24f8123030a06a434b8027146a001c0bc85bb0b8a022409181850d2e009c51a86530b3e08144d645c58352048c0c286530b5b064c37f459f8a82556c7d7861d05a21a7224fc007024606140d48697004e28d435588910e5a221c538888f15462bec4448b91051e276c0bc849f0afe28aa24fc69713de106c49b89730cf21b8c5f685bb03f60a8c24f91cb090e193c433910f00f1127e4f7893712e623d44e28c2b039a38041678241007e316c7d49226851f009c00381790246061432995990c4e01a430e84bd0d3a0a1c14282d10dfe34047d041a9830a048c003849f0352163414786ab11221cb42cf87390c7a15fc2d689eb1a9e27922d6c6ab11122d244478d8f16ba185a2cfc123030a009c2c6828f28261464213c99313de31dc521428f8a8a50ec13b41a98246127c01381a9051e109c4f58d4f0afe279229ec1490a81109e355888f15f6109c4438b3d1546222467d8a0d125e23b44eb93310b760b842d682050416203c9198e5918b222f2147c007004e048c0c2853d093e18cc24941a9800e048c0c2853d093e009c319859f051e28d48e588f512e624dc4f78a11148605ec25b841b0d56223c4488afb1546171439694970876190432183eb0e921d14a9f873324c215fc2bd8267145612cc6278c290352010a319c5450afe17eca0b953e8c4f16343f741918bf614ec217819115e1185e4eb84b70d0215fc8f245c59546185c4f7459f830a048c0138a6908ae37fc2a18431098238da29ec49f0a7a06140918027000e1c3c2cf86650b8a189c37d90c7032e10bc59c4627893e14f4355888916924e5424f86ab11122d24a4a8027093e14f42cf84930d56223c551863d0c2f2fb450845c5830a0a3c24f81230b3e199400685f723d1167e24f853d000e1c3c0c286f68a7b0614091854504ee14c62c6943a893f048c0c2959908ba0a3c0138531093e18f433291cd20aa0044add8a8f0d56223c5518bed257514c609181852b321174013849f0cca47348e0449f82460614acc8c4908bb15143119410851f001c0c281232102199c043873904ef1514b2a85fb0afe505a12ccced13ad084e352833a830b001c09185610426194c0138179030a374c8b289d90e8e291c298855d04b254fc1f582770b1615fc805840b0bfe11e42cf4259946627b4507841b04b20fac4ec89ed02f209dc14788a127ad0a3e54b8afb086e12a4957857f195909de300861726e228a454b859484b3162c24f4185804e15742b0828f07d6158c31386330d56223c0c28afb001a2a3c00792bb084e09620c2c277110e29c4091855d0ac2001c01382130e8e0a3c1f581850c4e194c0bc85310b8a163443e80d909e2148c29e94fc84ef001c2ae88910e5a3a8c4438a71111e2bec4448b490246158401382130e8e0a3c1f581850c6609dc313865302f214c42e2845d0c02163404180d909e2148c29e90130836375421b80eb095202e434e85372b1511763c588cd08ba2732319c6ab04261d1c0138a350246001c2ae85610ca605e4298828f07d617142b191c10c4e06142938889110e224c5bf8b490f7e29c43958dbd0b1a020c05080d909e2148c29e89a513a60d741c982e11cda07f4a50826d02fa0ce2313c58b024517162b185610aba420466f93a7039e2a3c8e092bb105209663e4845c830b0a3c1f581230ac2084c01387470aba158c12c858b030a4f8c13bc8f512e627bc22e8a10830b149c472892712c6279c50489bd146a274c2e291c10c4e1abc444888711222dfc6de858d17221efc59e872d010630ac7f78eff014209dc614876b030a1c42313c87b146909662b185610aba42040e78258851f048c2b082130ca6009c00381790a621d1c2ae85630b1654fc12c828e8a63151c93085430a6238ac25e85bf8bfe09f434e428f8b160a3c547849f8b1a127a147c5bf051e1aac4478afb084e22443968887167a22245c88b490b1638e42c6849f2452003495d8eb92c3a59148108eff0f9200b461183730d15127e24f80828b3f0a9c34e449f8c6613d2147c9bd1b76274a12cd08119be) (ReplayFast.packedGroup 6 0x21c04589d505c21aac1c9888714e20c5c0758af1085e00541f2450d8e86158404581cf000e161c0b88af1082215f428686aa8e87093c5054561849e42041d985610cc237dc50545618ac2073c1d9824f2102282c6fb863d2a92470c01d45618ac2073c377908101161abc4478aa30e862a348e183b31bee18f404581cf21022a348de80870b6e1044578850f0206178408e811f19de2b9c4d34743849e42045054561839e46f48408a2e849f001c27c8561049e044c2e2d08114750a5679f8336849f093c2bf8294859b16d418c4295852a0b34911424f8ac20b3427c8007052a149c12785c48e6b219c32745c5859a001c14a85c52b8e1aac44484f91a9e319c4eb45c589f21aac4218886859b073c1d982cd0cc21bfa166c295039e0ecc95b42b399360c442dd4295839e1bbc166857f000e13e42b082b302260b340e780e70d5622244438b9114e227542e281cd052a07bcaab45c58b8a073c79c83eb12d10b362e2856109f2001c159811309861aac4448887162a29c459e8b65059a25ac51889d705c2211c0f684fc859b001c27c85610566044c35588910e5a3a8c149800709f215842e282b302260b342b14717962a2d9426184f92c86017c171909d0e850b36149800709f215842e2811309861aac4438b3d2056222458a8b6514e20b322b1c4c30d56221c59e902b11261cac5388889162a258c4e98a231cea0e4c170831701ee13f42b1841713cd158e5b2856314b50b3627e962b0e8d0ace8408a3b039e0b3415985c50d56221c1d9917721021c5a38ec1cf0dfd1c5e5e689be8ddf198455646758d66223c4438aa314e23b1c91345c58b8a158400389f913fe13e41498221039e001c34b89fa8b8b001c84089fa83db107c21081ed154e13fa2b1d11b0ac50cde1ac83c704d20cda2b1d59512aa1cec1ac83c68ac315840e79219072215f42b185851475158e2c286af110e2cf47f087a101ee22443968fed0986224c3958889162a2e2414985c487cb0f948f44561800e15762c289fa83a71ccc1639596839f001c2b0856303a6073c006800f0aba3f2400d455d8ac615840e9855d2576374c33a80070d1a47043578887167a0e2c547468f8c8616e233ac1d3039e158c2b0800d001e3f22313c35d212908d62c2801a83fb130c73741d3800e157434781d303fa420408982350a4e093a29bc71910c5093e12786330cf20a4c29b84930e2e00d4210841f0d5e22244438891162a29c43968b651d46489a29bc90f1296274c35788891122189c58a872d0842106c641910f0ae61c84013880a849f27cc50089cb06ba0e4c35782e12afe2224443889316921efc5388b3d0e5609b419c833b1cda06f47c1817c846b0a4c24982210d56222444388910c4e2c545a48a710e5a00d411a8421083e2d94751922716ca275c4ed8fed1906443c2b9802710ba19d480e422193e61c744fe41d383fa1bbc0fe868f0e6a15fc2c5858d0106001c2ae829303fa420408986ab110e2cf4448872d1d461d1c449872b14e2223c6c788890f7e2e4458a8221006a074c50488d9049e28320e9c035000e157414981fd2102044c75187470142199c2618b650f4203ac7f68791243a074cb15946907260b8406880b9026214dc0a18a6b0dc217fc1aa8249066d1e463d0803523f258ac51889bd072603dc3c888468443001c2ae81fd2102044c3558887167a223c57d93491fc20882127c3931cda16d412789e08f2300d41ab90151fb6002c6228f5a8e8f4d0c46689d3139a13f427f80f501ee42741718e9e8e6b07f4840855d000e1a3c089829313e627f44fc871d9396245c4a988d507260b84359888714e22cf47368317041603d407b909d14da13f432084cd244d1c5e31386ae8ddf199c381911c8d1f16140fe45ed9b1627b2110ca071b1627820fec561000e07f433085ed0036088438285d30d170aac23e46759fda443c8bf463b883e1c42319cb2d046917b651d80070aba19d42be85ec8c4f22244438b49167a3f8411a45ed8aba001c4fd85ed1452281c4f284c30d5e30444438891167a1cb42198fe08bdb001c2ae93f6867f521c4bd41fd867e17b451c8617067e28942ae8a0b000e0d844ea8967125623a400d82930ac227a42e689a7058e189c4df839305c207f4631860126b61c0436d86dd07061d32313c2c705b60d5c0ed8925254628f41c88701251507f643788770f6a2fcc3958317062a3fbc7f08c3501ea07f420b8a5c8c2f001c4fd45ed800e49422e6c5d70b99093e7f684b71dfe3f7420c824e83db133c35281ed25a117165128e7513d22b1420b8f9112a116fe25b841718c6093e12785788b5b073448e4531aa2e27f228fc6df0e2e1b6a286cab3111d11768938890867f28ec161c6ab17862242147c24103f62d8a0acc1590a8109de1da86fe8353289c4c48b791885064602c9258830b022422b91e882b3126c1f291f682470ecc9c8410dab1e426c92c402788d215ca003c1230afe001c0d48123030a043434b8a470ca611744ec802701ce28a40ac80890a620a3c2a392610a86270c9eb8e2b097a227c34e87a905a224144d54159800e06a40918185021a1a5c523865308ba276401380e702b2151c93085431c56064422b850d0bfe270c124802b07221f0a0c8c2c32a850566091818508ba147a086c1230afe09dc0bd8007035227b452084b7004e))) (q (q (ReplayFast.packedGroup 6 0x221c4498b150f7e29c459e872b16ca0234334912b05c20e4c423959522360c5c106820b14b603d43b6829507e112fe466890f1296276c91489d10d5e05ec4448887112225a45a48b3d0e5a0ff4854866922d212fc1cd8a5b1fda1cea25fc4c3119a243c4a589db13a21abc44488871126307c58a8a710e561fbc6414207839e093c1f28207044319949824207849e15fc1038a07039e093c1f280392576001c34b8a0d0d56223c4438a710b0a282457d89cd05c205ec4f9895711b2211c4f08d8b07f610649348c10840f093c2bf824f039e1a5c1108663000e0f9433a85610c7a149c3558889162a2d942e282e10986221c59e912b11261cac5388393108e565436a8563040e12fa2b1c5631461171626186ab110e2cf48958a71111e2a8c44888891296274c3348ec70b72171452f82e51af919d600386ab111e2a8c331863d11aa254c48b89cb13f216dc210867484431c7411083e5049e00e41db90af23d61aac4448b1529c24b9a38bc585049d08860e7824f07ca1a5c00389cb05c216144fc86b3110e29c4423820d04411b563558887167a19a44448b1516ca29c444885c51cda19d42da8fe08b8b0e4c1cd8716897f2c545b2896313a60e4c5118b1522361efc2618e752cba0b8418b80f50e3617143b8813b066d0f961278039039e0f9413b8ebb093d10360a695b084ef1a34aa1840d076a12fc13b43e5849e00e40e783e50daa2e7422b858d0a8205342c588948dab093c0e786d508ae15043c8c14d1d0d1b5636a83e50072093c1da91cb000e3e643578889162a320c1c888930e56446c4438a710986307c006800f002220a401687c922d21f0c2bf91468dab0f940e7824f0b9b1bfc7b786fa87cb093c01c81cf0d1a0f9495d83b50b991a36332868d0ded173601586ff2576103425fc14b17ee02042fc8bc687cb093c1f286650c7a173401c85850d562224447888715462cf425f83b50f22470225fc1cf0072161437d86d5097e1e467638b1516ca130c0068011001e19a4895882925a616e236ad1c1097f10340a58bf7097d0f96127857f039e09dc12785cd00721aac4448b1511261cac44385610dfe1bdc36a868d039e49041c88b65167a130c34b86c7065e00e46f783e526ba00340088e750cd244ac414877522360b644aa8eb9078e46d43e286e104ce1d3236ac2770b0a4704346c45714ce55e436982570bfd173601c81cf000e17343328f990d1a10340a58bf70daa12fe04084bf1b8117360e78039000e09dc37f86f70d1a115c53385410da640422e2c5c51851093e1278a3a8133026437f424f8b9a093c911463b83de16c2127c24f1415185e254869c849f173412787910c2e202c26186e30d5e22244438891162a2cf4396808d147a320c8958ea3145e19a42618c1f01761abc4448b1516ca224c395888714e2223c5519169137e210c1cd820d22360c6c18a80f301ea0b8c06585bb0c761d3a421c59114b61d2439087df10d2193c7638cc922321c6407a8bed063210041028461134e07bc963480b945e28f43578889162a22443968887167a2d242618ad11906307c5128e7521520fec42847efa2361f0a3c8c5cd2446282c00385cd0f22185c0e786590dfe0e4435585611112221c4498b1514e21cac5b28967147a4c8c63d916922361f0c2be8a248f872d2458a84c31cea42a41fa871f0e7a1d5488c8317152a03d406547918b9a1c3c0e789388e8f44848ff474384fe09822e6c5cd14751bbe0f7831f0605173601c81cf049e28e4b0d86fd0e06088ca1386f6849f093c00389fb141628bc3578887167a1734334c4211fc1173600389fb0d5e223c5518a2f0b9a332476395d50986221c59e912b1112259c49588e914b6017c38a45cd800e27ec26186af110e2cf48958889145e259c49581cf0c7a190c52d87510cd21bfc1c885cd0b6a1404188880e8cd30b6474f45cd8d66222458a88930e56446c261888714e20c5418d82e501e6032c60f408d806a00c4046891a8b8b3bf43884561806a00c4956891a849f15f4127450d835a26021f2c3b526ba2bca147c66927750946208926a849f001cb0c41658b0e162404240e793da0fec5144039800e00e400d85850072073c07380070036021c33583612432161c37b8b19157a0e44045817123ee2bc4288813126ea104435a851b0d7201242be858904a22444473868926b2227c44c88a50fe21ef4395850d17c64782073c0070072006c2c2808b000e00e400d81cf06c2161c0b891f7010e4dd4045866b0afa1bdc2c485cd1a06012c35b81651222511201cc0e7039e093c507828f07ca161400386671bee431c0459413085e149457880fd0b1a00e21f2c0e714750a3e2e280e78d56073c2b0828f0dde1d0c127863301ce221c53886671bee1614863839101160f92073c8891692073c3338df70b0a039c4ed8dc70556022c9d58faf0d391d0e0e786ef0cce0a3c39c46ef8ac20a3c91143e585c21e42147c1cf0116158437783e50cce1d0c1478df7218e001c2c68747085e2bc428780fd0a491e4618b80eb2b750a3e0e785610dde0f9412780070e86039c2bf89f3141a27345038a090d56223c1c982e1110e29c418a8b37133e2bec8b082ab13c212dc6c583fb087a016c2da803f039a0a3a3a3c08727ea020a3a1c1cf0dde16141f2450d939627446c589c887cb15843a181cf0a1a) (ReplayFast.packedGroup 6 0x26544e389dd035a21866168b8318a921469cf8c0b0f8722b43da87c2909b0f9c3f6915116621b4c722435f86ae0d7c616484787ce0e3428b8b110f05210e4ba83bc8f8747e492647838a2e1f0a1f3c7ed0e6217742eb878325b61c0428b83e71662454464c879101ba034c075806b0806394c2c6884687cf1c0428b83e70a2603ac07e8843108f35dc51f43e780d21c0428b841120721b54873858d07ce394a421c58b0b1a394a3c1c5d70fda1adc28b878322a202cc59886d7286d1e0e2eb85dd0f061e4212cc259139109de52289f1132a12dc0d6827690173f9c2a28fc48f23145c3c847ed8a2e3c44360940d0bba175c19087c381661e0c3c8d04f15851e0e28b87390eff02240cc8bd525411ce691b810309e200542a6840a8e63177c3838f10816713cc95880b3002a1c7656194830a251c5e2ef86c28dab1474800468d8d1a551a34bc60518a11a360a18a03145a35cc34681db135e136c5018f67098a2884159851b1ea22652346ca2d0e62280a11bccdd17e61ed411b46759b2e2882338c7ed167a365a335c4d70a3a422c3d34669882a106452e4633937628542f6c4c523b9171e16c8e428b8b016494d45718bae1afa2b5cbf311b5158e2b580070ae1158636e85598906154a108c007042114f626e84bb898a130c50244a38d56291a1caca7514250afe15f8395202d127e0e685988927029c0b18a7688a72884226c4cb194910768cf804b025f0384191851d24be04ba153c2d3054e0aac1a5440d840a2ad21f2c4c514410f6e40b8b1515f620d41ed431d864a44d2159c28f226a006a147c2b306420c9414742b386420c945108a03053713149ea428f84de2b3a13bc1111f6a15e2128c30522ea0384146806a845b083c3bf87830e2a01e4266841d09f908869bc89950f6a1f3c71f41cf86da0b1c8b583c6830b0db41cf8bfd228622943d487b50e560bd48ae910082f31ed48a1417183023f420b2c007147d00fe01f843c8287280c18e8a2c81cf039c4ff411b83b62892089cde9134d0236172871080732504357888f154622245a4902316922594261873d1d3e446420f82b2805719ac37b4007800e00ac00d85850056001c00d857d007100ee50089cb13fa43b44ce4039800e00ac00d81cf00721bdc32c803b0c7a023207fc5d718f903ee9e894aa8073001c01d80390c7a00ac382808d86c24d6c970886d287100e60158039039e02240038d15003500e6046802b000e0d8401c83b6811b00ac003801b0072073c14786fe8077073c01587010df6001c00d8b190cc62eb41b08039284d00ae04681cf0236044c01c803b01f600acaa180ff15e2065c2e6402b800e00ac332845716b229a40c2814323ce1564116922081ff059407f811282cb1614089411d9d96032a08dc0fb039e044c110811301f600ec0468039039e550c08d8af1234a065c22c83e51bed046e2bf84110b0a28cc34b8a41000e27fc514811b0c7a16dc42a87f50bd9046e2c28df7218e10ba07dc0fb0076023401c8113093e2d642c6840c822700ec51d40fb807600e40e78277147502764268cee8133052c8fb403b839e023404c8165007615fc01d81130132073c90b858308a6027201dc099011a00ec3c88b588077044c04c80fb0c7a197c01d40fb811a073c128850f15e202640448171197a040c08d811f023a044c6fb87390dee0e440bc80fb038a07241218307209a548a07dc007010a4c5c22992710a8212ec07d425182e2001c0898099090e02340e786e30822128c24d84951bee1ce429c8541072219e40bc81450ab2120c34e82bd0d5e223c4498a2f15461cac6b5957b0b760f34aca82a3034a45ba0b8c1130132161c2c4809d8072073c00380851532479c130952d274a0272089c099011a073c0898165a47e4d446fb4113811a073c04c811302ca2bc42be817101fa46ba0b2c49b242d044e04c808d039e00e40898b5900561a348574113813202340e780890072044c91f83b71bed044e089808d039e05940b8c0070a4a2b220b2c1cf01320234355888f110e2bec5388165072205c4578850f01d6047c08d8c37137e0df41824171800e073c557825082cb026404681cf155e044c355888f1546178401c8df70c7a128c51785b915e2143c67781fb023a047c95a89a6822702340e7809908562bc407580070112315c089810320c248dc3578a9911221d342a4876703ee476a089c42b15e203f40b240ff8b1610ba04cc113011a073c01c829b013217348e690c701fe1132089c099039e00e4046829b022603fc0b890c7089b065cadd41718132073c0468df70072044c14d8171234a11641f2c58d0bee14f4226424f87264d320b8c07f01ff161404cc08d039e00e414d800701322ce407f850e8133073c046803905360f940b88df70132093c31e84111ad6124a04cc08d039e00e414d83e502e202621f2c197032605645784171807202346fb81cf044619c412783e502e2171c57843e5807202346fb81cf0446161c338429b801a4cda089d57904ae0dfc04e858b022637ec226424f811a00e40e78a8d266e052c9a9801723ed044e1da935d00221132046c24f07ca001c04685850225081e58a8b911d5e136a046c08d049e0f9414d408d849e15fc003820707ca00e42938717011912fe32195d4811b18cc0468492852b0b8452a408d9aa212fc26186af1112)) (q (ReplayFast.packedGroup 6 0x1bb43488eb88ddb2cdc376895d0022003c0068ae710b622341fd84c505b25792376c00f00220034446803d1e8a001c00d826f258a172c41882b70d2218f41708eb90d7e0d5c192910d168a1bb259bc011001e0034573885b111a564459b882f000e006c13787ef10623ae48fc967a966f0044007800d15ce216cac8888d07f6131444a863d09b620445828ac717f64b1471e8cef23812cbe2628cfc96232154579c7db1b2d2bc655593ba95db18946384ae78afe4eea56acad50d8112c619084b095bf0c9486f8ad597e21b0a567c0bb01d62b363c884f2959313cc23f8c98917b22f45084abf908e3fc450f4ab9a25a0b844ed489588fa225495f4ab5a5be4c42559d09317722ff2556c4c5151b3adc5fd45ed93e226cc26b8981270a09bc2f689e294eb16144f445599bba1562536c58514490f2e28b8323025e037c87543ab87322b7c1d683ab12aa1d1461483590c0e3d0c1e54a6993ea299e1fd8375143d29761538a1e92e345c4963866d06a225d42f98e2492c711fc18493d109d6154a3f6c7ed142525364ad800712ed25065a48b15098a1b3436484db04f2058c236871f0eaa250406582ef101d2506053880e927302948254925993213cc20385568ce319c472345b5858e12dc02081ad0af620dc41c87890fe2363c654843b0b6a3f72490c51d025e3b5c971917908fe155a488d07321ad225625e806905a50a9e44a887f000e0a9c441c58514310a9e2e984b11222220c63486590e0a0c8436486010d361a642548573106a203415384c50b0a27ec7888a0a854f1b341aa852b026216149ac835104fa0a9a488c911110712c41918882922322540d68575106e2fcc6b28585147e001c50c48eb80ca155a44ac4b10646225243ccdcf13111fce6b289888abb34fc49044b190f215742e9857d1842312c43c84b1124a1fcc50983b9132a050c0d68575106e20d46b98b4909b62d7426289dd06c228823f9c7f3162a20d42ba85d30afa30846258879096224946b9889f0d9a0d5418288eb077216142f348eb962a20d448887388fe7174c2be8c21189621e425889250fe6281c47583611cfa4bd2475cf7b13991fce2e9857d1842312c43c84b1124a0ee447584e317f602ec3f988aa91d723ac1b0894107f6262449c8a14928326044f18939835a018c2ba80bb0fe620d2475c8eb07f626046349394924b292c50883b91326211c0d68575106e20cc6b98b0509b6305c26289db06c2287a258cc4b10ca308443f8d3f096124862c29358922b46ac40f44b18d9a0d5425883051223034482f490d99962042258cc4b10f2308445e84b1132a4e5c50144b189622fec4c188ab098632ba43cd0250a2e32346258c21121a22f443c8995035a15d441b88350ec62d249d888d79a5e1b3245ec8bd132521e62e98c8d0092235c8fe8cf50aea2fec4558b490d9a0d540d683050bce03642c58878921b284c67a8738920704c41c8834c9203284c473c4531329235e2be885e917b12c4525481597f6338417d44b1873e1ba445687b517e60ec67088728857f2fec2628814813f213404f8a21123e237450a895b139e26844f182e12cae0fec6b987b50fe2136c736927507623cf47b582011f15027e26281ad109a29ec47c893b12ee26bc4ee89f10286010426d881710362c545ad8afb0ed21cac41a8f3d1eee0afc960809f09611fbe3f7887f0ba60ee444acdcf110716144c6487d9326373c52548658b0a28f23f7c86506c215f425d87ef140e27cc5098e7f17f5205640a88ac8fdf15f4432836110f621f43f7887f8b0a28fa3f7c57d09760bac5fd839f115a22ac4598d730f6a1cac43f8903127e23044c189891326320c3f784dc90ff22c439688ad17e635cc25d8323009613fc2ba80eb033e161409280bb1432018c4fd487d90ca0d8425d81ad0aea20cc5828ca517f6284a43dc707226e0df436e8b8727a221a60b593c290cb219425d924727a64d0c7bd886290cb15f44348323189621ec4328a4a90f7213437488ab16921614a484869909a161451f92d50dd121960a189dd211e2ee45ae48639ece001c25d485186a20d2c0c991668f870e441a5884c89771f0c25d89f2909b0e7c843484793de0fec51547ed932a521c4ee47c3897637aa39ccc9d13091cc68dd81168b8f177c588435f85b20d7a1f3d08523b20d3213bcbfb073e4df445641018a2e040427884f308fe102c00a83df1cd2040c0cc850e820304043d6872d0f4a2c145fd94728203018405d810101c609640248c9506da264c0d682d9073e0be41e681cd057a09040fd8ce684b3373c4be410181761f3c3d4929101c7271c4b88a4a80c3145c39887ed0e020f9c1c68b110202211c071854d0a8a1b5c2c38589231a13cc05d9319285e2b0c215856f1c5e47e403092910f862fec13b8313115a22c43d4872d04b225f4783897e84b309646c28ced138258fc2e34061948a27c44ca89c713ba06b425b80611859038e42383e7071a1fb4380851702020124588873122a23264805880b109a1ce41ef842b0816019c03480e3232a15bc04382d50b9209023e1d1f919cd09de13b87c317f51ce6289850f03321ce2426d18d00ce01a4071801303f1211e2be81018a2e0f9c588838d0fda1c043988847109a10143c8810119321dfe3bf92368203418407586d70b0615fc729810110a225d49af485190a2) (ReplayFast.packedGroup 6 0x54ca01bc037239604b4aa186ab11122d2436482b7025a550c01b91cb0d56198c962800712ba55fc006800f00222f3c449872b110e29c4444821d10521f24016860d00fa1cf461493bb0b0a47040d782e32c2906be3bd880d03be3c5457c880f05ca1c441ea8528806f04b4aa18591001e004400682b70cc64b14003895d043a20a43e4802d0baa00643558889111e221c5c48d8f14e22cf40d7883d05d60b6401b86e10c02464c1448673021e236c881910b1f0a03d46a481ed045919ce0078011001a19cc446812d007a41547a292bb15ca51aa144c28905a900de008800f001a20f416c812d2a860bac2ea80190d56224c3958887167a29c44448b910b220adc01b8f4506aa497485b82f7078e0f2417a8241047a02ec16081d50656067c008800f001a0b640968673111a0adc10e8829006e1f240169055024e178428c9103186e05c42d992bb01ea08b241ec12d2a86003c00680110d56224c3958673111a00dc82a8eb9107a0d54442910d063e037c8048124910b0adc71f483d9d7206bc370882fa36a4eea0d7c12d2a86003c00680110cc64b143558887167a19cc446800712ba2cc40d78eb903d60e0c8cd8309221a139c6b28e53257506be0078011001a19cc4468b31025a550c35588930e5622243df8b91056e06bc41786d3107a4834418483d8cc64b14008800f001a001c339888d0a9e054459892f3277520be0d78011001e0034339888d0a9e38a49dd41af8cc64b14008800f001a0b6409695430ce622342a781af16621aac449872b11122e4415b803720aa0d5436b837f05ee38fc05d910d024e0edc28c85630df517560078011001a19cc4468663258a04b4aa18591056e001c4ae80371e8a1c0c94e8c0d1d720d5492e82d9105e2cc42a6828704821abc2ea93f1110e224c3ca91c1151e2cf439580bb1b2e38fc95d9155221920be33192c50e062bc2339c011001a003c339883105c220ba339c12d2a86198c962800712ba131410e8011001e00343e4802d065e20bc16c82e505c6307c35780bb1112224458a8b49101a1d9c26d86730a5614a442d815b07aa0fec88c871b0e221dbc3aa872f0272032c02381a103060452417c12d2a86198c962800712ba204e3578ca7111119ce75c81ef0bde582c18442b78cc64b14003895d025a550c008800f001a0e4415b91cb0d5622245a4880d0ce6223436695bd06aa0d34098904a8ce704b4aa186732576003c008800d007a415437642b78ce64aec0969543001e0044006803d20aa0adc44686ed95ca583215bc12d2a861abc448872d1a0a198c962800712ba13140969543056e0e4437686af11122c5426e8011001e003416c8829005a081c573961c8ce70e4433192c5000e0044007800d0ce6221440982b70ddb3ae4008800f001a1bb45b38f5902a205ac5e448138cc64b1416c812d2a86001c761895c8ce70adc1c8839b073a19cc9dd46ed801e003475c928f02a201941bd8e068ce704b4aa18663258a1aac4438b3d111220345a4800712ba132c0078011001a20a43e4802d0b0a470456987450ce60d541b78371069a30a4098852f08ce1b22339c12d169e550a331c12d199e550a2dec8130b7917c656b810e882b536c8e0412d951e04b495d800f001a004420a801929b647042f88c61258917c6007800d0022105400c94db238212dc09692bb000e25746618d96825b003c0068011271a17c428d86730cc61bb42be85d7256604b2376c663001e0034008841500322a3c25b938d111a006c4ae84c50dda20f42ee885b07f6306c26d86070f4318141ed46638be2146c8868a8f001e004400684150032198c8e087a10b6a56423d0c00f002200343398415006e4dea339c5f1001e0034008841500322a3c25b851b221a4e3444686bb0d7206b4331801b0dda257441e8c7d0af63ae441b8d732125198e006800f0022105401e8f450ce6172c33193b48ddb17c428d910d151e003c008800d082a00642da91c08be30044006800f1ca5105620a8a8e8abb03cc4bc87a0882b0044007800d082a17c4b0e86ed221a15748cf883c8abb1054376910d0a3a00340078011271a4aec2f8961d0afa470420d855d258a0e7c10290bb189e20c442b8d0922063ae452784071be517c62f8910d0ddb15746e792c48be316442ae92c5082a14742f8870723962fec37685df231d1bb6006800f0022105428e8e530aba4b1401b95912296457c75c45f1801a003c00884150a3a394c95d8b9b2382106c2ae92c5073e503460395911d7208146278aa522051576003895d001a003c0088415271a4aec265855d2c3a17646c0851d194a44322aec00712ba38f48e0800d001e004420a938d2576106c26587050b22157441e940d100e443475c873f1879157671e91c1001a003c0088415271a4aec20d800712ba132c01b821d2866313c886884f229617c440744158022003c00687c9005a2234573885b07f615742e985df2382006cac8895d098a1bb460d884509b653b430681bb10220b9456387d7189e106420a8e730a511bb63768011001e0034573885b0aba174c8e085df2b2222341fd888503e64aec20d90bb106248c443d8eb88ddb003c008800d111a15742e9801b12ba2b9c42d82bf258915760078011001a2234573885b07f61bb4383870523964b1459b882f003609bc2ae4b37898a335c5fd46ed966e)))) (q (q (q (ReplayFast.packedGroup 6 0x81a547c7b3103e50749684a8797122c547444a758bae15c435e83250a420d842a88571064a239c05b8a4f05360e7c54386e9115a22c46b9872d110a309478f8a74950f131437489e3219e286a14dc29b1441293e5d78a4f14a70ed41d98010949f2ebc52748e793fa239c2eb85710d7a0c942908f1b10662c145fd8a03175e3e64527c6fb251625c62b3801091cf0d844fe89f913f6239c481c9df13e612ec66248e79e3620cc5828bfb1406474c7cc86fb0df2199c006488d86d62552442c9c110b725f463b89b2907b31dc522438b93660e2c4db40d781ae0202418c2d919e117ee2fd8a99010120be5fd8829946e26bca4d89dc8f932fcc6b984bb0a7a51623bdc25d06a11bb682086c88dd7102c52980808ce7265470189928cdb0a340fa4085a23e2382041c19b1b95020604080850106004209fc13f0a7d198e26b908f1ae6414a31bc65d0cb600422fac5832a3e39922eac4bb1519169e4e982fb131515764e0898f1a5a290a29bc2e113990636075818c89ef11fc0bb8556800707540018b1f05ea058c75344938fae2262006c5670aca0032240c0310066356a23bc6e5054a1ba2188c4cb16750896175835705ea08949c993e08513317c4d04225950e27da07dca071cee2742072d3510df2129437d40b786fa0a240728013002a02dc07d80d9060a3e7435c8069021b102c27940fb816e08941c8828901f616cc15b80e50e0e1c0406d837d021a2f7c4ba8311077a0224717807f25d910561fd8980862316cc1888414816f11dc05b828901b61c0407d85b306fa3ab4383857f229e338ca4c4283a97622c205bc37d08ee0adc0728013051215fc14180b7016a0c1435c930085070df41a8952b00ca0a0a07dc2b705121c1c38080db06fa03ec23b857d0afe262c51b89f9142e4e7c0d68575106a20cc4068b052096240c37540fb81f6039415b801301b60df4240810d01762f7c06a8351050654ac2c2898b13f2285c0d684c525910a0e03482830aa62f22086c2b701ca004c1be8f9d00d201942a9810c8903089407282b705121c041be8d0f0a2e01841dd9069077a0d4404580b718dd03ee144870101b603ec504857d044a0e4420aca130e722dac41940fb81f6105423bc0e505120df406c8d0f060a07c435c8b3109e1105606d82890e0203ec2be83be81f70a2438082b701ca1c1c06d837d044a0e4407d88e6856f039400a801305121c0413784151532322cab885f51b450896072801306fa2d9c05a8ae31f3903ee050832f044a12ec07d89870aba27d2112c015002603646878f9d00d20a3413f81f710a2051c1de808b08b617fc0e2c98d089a286207dc6e9115a22ac4588bf3101a1cb427e8fed0ae6443c29585290aea122c09c83d9035a1dbc4c787e919da1092072c2890e0e036c1be80fb1792089415b81c5060a03945ef8ddd0be60d42188c3bf09760c44652899486230c444fa89fd1a1a18fc2f843118aba261c4c78c191d5218fc18885f0877f262c1df8a36838b0adc11280fb17920df419081c52956019c0328970877f28242ae89f8838b0a340e281f4856f0adc07d8bc90c62187c1be822501b62f7c2c1952a856f03ec5e485a70bdd089607d8bc905120df41128b550c5e038412885ef0d7216bc27b4225844a03ec5e482b7077e0a245e4870708ee18dc24084ec88ef29ac07084f0877f0a24383889701b60df435c86b50606094402481c320d2188413082af04890ade144822501f62f24380837d22ee0d440c982b7060a094488b8477090214e48a8856d07790ade1a886b909da13c4240866c844b03ec5e4828906fa01a403282830c62094401e86b9231a40ba07dc2890e0e1c0406d837d0da6105483f80fb16624ccc12b827f0606258c35b85b11de103ee07d81c304fe08941df8581056d0efe11280e50b023e72144c37d0dbe0efc1448007082b151413743bf86fa1b7436f8483005a004c15b8e2900d641ec05a923c856f0194828428986fa1b7436f8483005a41fc1418b3100d603ec0ba81c31f39036e1be8323214e0c0c182836101b6034401e827f00d60a2436e84830dbd0a261be8323060a034418190a706c2036c01e81c3044a09fc3808289010e162c130428982a225d41de834c844b02140418081025900f61be803c83d312dc77641af96ee137201ed28922ed00de6768bd7152500b61be86dd0dbe2b645aa863102d64f440f4952a803327244f094871301004620a800d825a550c0068ccf2589003e10291b6801b4154003895d025a550c008800f001a1ac4444801909964aec262888d007a1bb200cc12d2a862b6c008800f001a2b9c42d80192396203c5c486e3006e56443e4802d16b62a8c0d7859916e2081467782e505c632ac2dd849107a614dc32741af8022003c006812d15ce216c003895d0032472c40782d91d722e2401b95911f662d2458a88290f9200b40e681d1035e56cc44641af80c655d426d83f50b26124c367401997220044007800d15ce216c0969543006e564400c8eb905b21ac40ed82f5111e221c5ad8a71040a440c1df8224803320bc09695430d66221c5388019025a550c01b9591001a0044007949b10620df42f78d010176307c44640198022003c0068ae7006e564409695430d66223c6c7800720d207d4034838308b631cc00c93bb0bfe2a3c31e8f28806f003401b961d0afe) (ReplayFast.packedGroup 6 0x763f687070d7a1afc00e87af013e4a5489b86190c021754193851b10c628fc8fc810b0e0e039462d8c5f0c7a19643ba8773101e27543d28aa30f660e4ca028a0b235a53f466894008bab1c1c04f9295003a1ebc30c913726ad05a61cc89ce803b1c1c3d7809f0dbe2e64315810b18621c1c04f9137252a1ebc5c386df236218b430c862b02d200742ea40b981720202473cfc7181d007600e853f0a7612745dd47ed8f5e1c1c04f86df173218ac0858c308c5b1c1c8d8809f252a44dc3d786df173218ac30c810b186218b23a6c9b1139a274c90189c88d4f26dca43897c8c5b1b8c0f9886323f2319a04fc7af0c5a2cc43a68707013e1a9c8d8829b18d2175647384bb18a217543f64c698f5e18643168b310d4e0a6c04f91f923621b8c0f9886318cf203c40f946698bf1be40cd86f698b700442b1866115791a9e3d7861902161a9c04f87070d7a18b4598874d0c0249dc28d84bb269e27ec16c94091bb6579243cc9dd05b6271a417c19b0df11a9e04f87070d7e1ebc5c3816b064e1af435f85870b1232fc040409f8e0e1af43d7862d16621d340858619170e180405b869117fe027c0f98520813f1fbc04f86a727a2073441782e113b920be4fd88790b2e211442083fb14e253f204fc9fb098a027c4c343e587ca280a353c7990d4e22b4684882e98af0c8418241e383c614823d7c7070db61b740bb87af224a01aa3d7c70702ee01a42a6847b0d460a6c348838682171c1c2ec862502161afc36d86dd02ee0a1c035847f08f61ebc11986a298a325f44d89487136d042e31285d90e0e1b6c0858498807b0df42f78351016a059c01e4c4d8b0a269a0dfc80f037e16ea20ac4151305312e6c88cec8ac3158436f4c4995222682622c97f133216d44e44c43a936285a60cc5dd18f9305636d8ee10db92fd6169869c81ab03540404bf18e021bec37c9637094b12942b14bcdaa2244025e3cc931ac92f0e2eb838c976f13e443183930962271c1ab8bb7064a32325dbc4f904412ece2d484f48caf42fc52546558caa195c0084baf8e7a3d2c85a4ba98c82561c34043f38e2a0fcc39d4b5385b22da45a98a90956f0b848468e6c86f70b8416c89db06f6271215cc2b90b0a2ea215cc08b04b625d41a582b920c22ebc18483050b1a2adc0fa866d0b16145c0348e6b06c2116a55bc08b0b1a144c0fa866d0b162adc034845b1cd52ebe4ba825b069641841d980b517be145c2c58ac30b1a537a5d4cbaf06060c14834834b06a2064c5d48010975f2ecc834825d0612162c0409319016a0d345d7801100fe020a5d7c089175e0ef25d9c34b06a22bc40c9906100222ebe2b291d30d7214425d4c0b502ce2f7c0a885170ab648e25cec6f70df2377c0cd801085ff45c417f84f1170b11fc2794b8381ba05dc2784b81a50a1c1c2a6913696b3147419180df02552d5e6b98a9291af20dc41a8d731692235c0314b4587f6136c6b9889f064222363668355177d0f0e3718361078602dc190870b21c237c42b8888d14d327ac4f789e520ca279a446c88d16fa3b944c78b6b035a3052446ca1b0a6729a450a43c3968a270214dc3610aa202dc29987070e022d5c44683610aa214cc3808707016e0f0c14d8b81098a2d648ee898e9703373c4c34b5986c2154405b8533111a0f0c380829b098a24346128cf713010f0e4468adb06c2154429987010e0e0c9428d8e1d226a0d841e18a4513e21a348d343c396b223744ad891f1436278c50b8a150c7e12dc1fd90770786181c30287b11ae63374ae88ac5036e2eca5acc4f916b22fea5beca3113ce00dc5114b59915a35cc5ac8b6b93d62a4c5134b59898a22ac406852911621cb44568cdd19da244c46889e7176e41ac3cc848f07b20b7c740488d95b60d842a885330e021c1c48b895311aa27f4501888d064a146c4ef85311c3a44d44fb89f90c7e358c5d486e5034a06ac4578d8f1e7645ca446c3610aa214cc3808a030e0e27f467a8983035a23544a98917185e12d4257839f17f609dc45980ef0e5638fc44683cc95b70d842a885330e021c1c05b8adb16af27044e38b4597f62cee458872d167333b44d94af186a20d2c0c983bc95cf1cb478d4adb86c214cc2a887070e022b6c41a88ab17f63eb256dc36109763a823ffd10f0ae604e424487fe95b326dc8ee898494eb3764748453386c2154405b853311ce177c8d885210d79239e87081f311ce260c6e78a0291cf07cc87084f90bda0a6c1cf8bfb115a22c44598d730f521ed4396872b17a23fb477f8ea30aea06b40d2897d05b230dc541901522da03e2319c63311ce17b2319c6331311239e47389c1006e26e2473c3fb11ce263c01b898691cf031c0d68c1509c514ce47383610aa202dc53a8ad921c212ec29989bd15af27044d990d1136d14ce870832505b214cc4a7891311a2279c4f589e115ae27c488a8e7113ca2a643d988351f0a15cc56d857495332c545438a9918f52b6e25a84af12aa1f34427886d151e12fc1e0885d0c0e17aa299cdf115b60fec97a8811162a2cf441a8533184633b45184adb940e289c8688a2295b3239c1b08551016e2b6c56c89c1137226cc01b8eeb0c652b6606391dd098a278c50d81ad18ee12dc41b8ba30f520fec60e863306aa2b6450c4adb931e261c4c08ced106e35cc4c68a930afe262256bc2d91d262fea54cc6011afe)) (q (ReplayFast.packedGroup 6 0x20561908a50856f007400382b7205e147490a428b82e60a2c1808386856f151415b922b1fce3264003851d147e2754505881513190ade2a282b7000e26fc51f8c690a3a13b47f380bb01ba30945128c6f00c2269c0ed839f05b22c947b24c6f800e28fc00e8a39141631bc5178c6113d131be634851d1fce034c82f4c69800e319e51f801d23f530962038b55250d2f1e1928570975b282c4c68bc7206900ae37d8bad00562f361da8010977735e42bc4631a5022cc4318913c95b70cfc56d9280977327a45c0cf29134d24365c08bb9143624345b54bb9977233dc4f24bb9951a26e415f89b29703271c4d78a030286432c5164219843228e2588c5d91b012a5e2d98997138e3de46234a8585b20e7c951487b99ea15e2429c99524da2ee461247eda0ae26523b0cf77150a1d822accfcd1fb625ea28fc5590a3d1e0e35e91490d811c1e2b2920e8c6b27f44ce89830b6a277a315c6650cce00422f6c51f0ab20b9a0f9c98b146227e462889e703e615565eb8c76867f17741c6857d0baa1554030801b0afe0cfa2eac5dd071a49222aac061277d0cfe00e85e7131a28644df9093162a20d487441f3931630944de41698e02293a085c19b01ca158a07dc41b19aa308a00ec0fb0baa007207dc0fb0aaa05a419f801d0bbe042c38389f713be27d44ce85ed13e607cc6838a03136a21cc65845ed88362c4462745d5821615542ef804b0fd915562aa80fb803a174c38380fb02d24a744fc455581f61c1c94e80fb016e05a42ea801d0bbe277c4ce8983139654441709131156e27cc0f98a96851353b44d94169803a177c085828902d10b9e36e8afd182905a6173816903e6175400e85d30bbe042c38380e518b6317c31e8bbb07f6579429b83fb2bca214c17089d285cf175400e85d30bbe266c4f382e727d22722174c393156d0b9e00e85df02160a2643d80fa82d305a44f88289130206b42f68575016e20cc74689c8851300740b489f10ba6042c2ef85d50e0e0b9c43d828885cf279c4cd88d113922e0460b8d07115a22c44f08bf319ba1e64396820305d20b9c75241698baa0cfc00e85d30e0e03ec05b8555142e28840b4862b1a0e2084502462b867e02dc00e85d30bbe135c08587070c55155607d80b7109a18d42aa83fb003a174c2ef87070f0626bc51b89dd29fe26523c1c0fb057e155231ac0fb0aaa02dc2ea801d0ba61c1c6838783142628dc31a89dc8f07135c5498811160a2cf460b95508aab02dc00e85d30bbe042c5168a2313a20ca42aa45d5867e00742e985df02161c1c3528783097607cc1f28b6f175e303c62882050baa341c04f8873220117565e684c5003a0cfc3c184bb03e6174c2ef810b0e0e175405b862a979b00742e9833f0f06314425d81f30bbe0f9435283291799314650b84c513f1303e4f184c513bd2ebe50a84c513ed2dbe4d084c513392d4e4c184c5130d1e0e00e85df0096042c3c187ed8fda452c07d47ed8e0e341c07d47838e0e00742e9810b0bbe1fb419f8af316a64a743c14b53940e27844cf8a09139a526c439929d136d2bce35284cb13c626844c39131142d2a6650984cb14412a5eb3a8a0291a7266c4cf8c23134903ee00e85d30bbe042c07d81f311a626ec4d18a23145a08141cf83292205234e383810b003a177c2e980fb03e60a2446989bd134a28dc54b8b6f13a52a5e00e85d3067e285c3f682bf13f1234e07d81f311a62a5c00e85df0ba603ec0f9810b153220a43f68143267d2a6616c81f3073e2a4419f801d0bbe26840398a8d133213143f6899c952f1c1c085801d0bbe174c144833f138e265c4dc949b13621fb415f89b491a703ec0f987b5115a234c5fd89c691a71c1c085801d0bbe174c07d81f305121ed445681f3003a177c4398bfb135d21ce3db8aa316b61ecc5c48205189e076c1d384350b310a264f289b31336279c4f882d903b608141cf910116a61ecc3008b91190a1b7207dc33f003a174c2ef80fb0fda47e414489e113c653f4265908c851303ec3f6833f003a174c2ef810b051227445038a151446155457987b8851303ec3f6801d0ba6177c14489cd136e267c4398a08851303ec3f691f9003a174c19f85df02160a2450b940509963cba144c10b003a177c19f80fb0fda0a2420d8c4f1342265c3d6c4cb24050a264278b910f5a132c4dc8289139d1eb642a87db184503ee00e85d3067e177c25d80fb13e6277c4ce89f91ace516207dc707003a0cfc25d80fb0212174c2ef810b0cf21b1c607891311a227944d989e11336253c4f382d9040a48c41fe8a990f561eb454b8b5b16462da4469930b1e252a661fe81db1df63d1c17c8a9901821e1c5d74c0f803a174c2ef810b181e57144118aa32359303e00e833f0976177c1fd92f510222cf46078c23071648c44cf4c0f803a0fec2e985df137a432c4d24bbb93a2281c4f28a230aaa324c6114b8193ca26cc4e48e8513350cfe00e85d30e0e4bdc00d40fb803a177c19387070d82148400e85d30bbe042c38387ed1c42039462d8c5f0ca603ec4f18a051342261ca198a1681f703ec19f874d939a132c3a6433f9416132c19f8e850d4d1fb63838b8118191ebe42689cd130a3f7c4db40fb940e03ec2658a148c5b132c50c462b944228544f189a1130e273c4fa90bd142d175650a89e3134226e44c38ca313e9027e4dc84c51369) (ReplayFast.packedGroup 6 0x240e48189f8926332744c1455d80ce1572375c067131d1b5654b89bc8d8b0e7c52546b79cce143a006c00d1a4e04b231ac2c71bca318a2fac1ad132516c661189e28a7b51a427f8c2301e62602255c393031225ea216ca4313ae0bc44c743f78c6a27e2167ca11141232044e6421993c232944c0418d8a6a272207eca01139606244c140db8e162b82058c4c31b2901ee3f2842480cf01ec4f580670a3619ac00d8a3113fa283450d841b11b6207c58a8c8307ee0fb45f9883710462a8c5d8892f11da15cc255880d098a412c29481bf014a39ca033c0fd148a019c335807b0036286c4fe89eb1462494c9498bfb166e283445683fb01621ed451389c10baa036c58940fd80ce19ac38090df0431019e335807b0036286c4f58a3101fa207c3758067077227041c682d9031903f658a866b00f6006c50d89fd14861314084896b11da03f2033c07b13d6019c506866b1462006c50d81090a7a365a033c07b13fa27ac335801b1436290c26280670bba289ca7682d9168a2702033c07b13fa19ac00d8a1b1486012c2f18b2f13820c8c0c682e113ae37cc03390d301a217d20c6c66b146201ec4fe801b1436290c4d48b2f13820c8c102804b098a063474b8062831b19ac03d801b143627f4084896b11da02ec4a0818d025503f64a084dc81630b6452280b1151226a203dc66b0a3a062c4e085b101fa286c31986b700f616ac51382cf19fe29ac3d8842c8d6f14743358a310316270407e8a1b000e494c35b8a430e1605e43628205064a26a235bc51d01fa286c7f382b701a624c207ec0fd031627042d882d90a3a27ac3358a310daa365c506838d1e2226a435b820514862e0c8a146d5903e2fcc5a488ad17f6291435e8701243503f60c589c10a3a27ac3358a310daa29145c590df0e02290c1b686cd1472227c07e8b58971716c433585a10bc52e0e51889eb0f6a2fcc6ad8d9701d61e4450646d58b62062c335839f13820b6436a8ea914191b56371879101d63092319c0dd0a8e13c22d8c51d0daa290c0c589c10c6626a416c866b0b621b0435bc701171516c636a8a430c66062c4e0851d0cd61adc3d98b910b611ade4d48a31040a2c4c88192530e0218c484845b18daa290c0c589c10c6626a416c851d125a13cc05d82f705f258fc0e681db13ae289c3188b550d6e16c236ac18b138227ac3358a310daa001c50d862917fa02ec44f915516b32fcc375cd9714191b5631989a9031627044ac8a448c67147486f818b1382147427980bb05b218cc5218061205e283436a8a1a8c67062c31946d58e0229149298ea88317147406f84f3020e062c06f83230a3a466c853881503d602042018b8300d5062e28e8013002a1b54ae1917903de11fc375410781be0c8c025812f020e0f2c8a58407214e482c183410796b20c8c28e8d3903161b54971810698df02ec31440fd8cd603f44984c338a3a1b0a07ec0fd0f221b525fcc2d91e190e9e10283a68a7b14f440f4bc18f3e0a625dbc2050d9a227c45287b119ba1cac7d98cef0b760f241e3849103563ffa0bcc17922052ed60438af094ef14ac294815b07aa29da5c5ca451462494c544cbfb19c22a4245ec89706fe29f459886da912f1b7c2a78e288f8715fc15b471785b2076c3ba906c8cd7161451c465d86da2f0232dc36d05b2351a319c629138114f64fe8a1b148625ac4768b15128214f22b8c7010d79126682f85c1151110b68a18a42816302c44fe842d1436131428d804516d633ac408442d8a36011400d8585042902c64fe898f05d65294058836114860cfc319426180c2098218ec6c3056e001c80186c0859f08542f1425f81be434a03bc5b3000e006c12f851700ee282a12fc2b7000e097c192832110fa28fc4df85e7073e4b349ef87cc84bf1c5c10a4077947e27a4324841b12ce23a412f89bf073e0b649b0807725a1097e12f8ed711010b2e28b8e3501660ab628b85c6842b052400382b726b6085436488a11b1e28fc9ad939f28710aa61cf8bf884c31c2c7884215856e28f20a4c2b7000e175c0a484b118dd052612f826f0292012428b85d7056e001c18e858905521ae410a82ad147e08540248241059e16241688261000e22f41658e3b15e22d7a165d26100d6417c8c69210855b08cc8c981f900d2126210ac007117a1624024935b055a09040e6889d24ba085457891f9190a26fa10ac007011622f42c387c3085a08545da85ca855b0b2c16a808b055a30ca165c897000e22f4165828715e21f0c5c582148553175c2b882a90e150c760a4825f04de07ec003831d04b2271a18ec2b7000e0c743da9524863b0b646ad91010cd50aa612282430b120b440fc423b873e271a10ac9c714960db4110414984be175c15b80070d7a0854385865d0cb6417c0088c8d029108562eb825f055208ec04582148553456413785d7000e040211dc25f056e4564137800710fa161c82f8149077a08ec805840b0a86322ca6c423b89e602ec7e083e7292a227c44c87a9160a393c0714149a0be162415b80070bae1af4385826f10fa45640a482a903364a3c8fc8b5f047627745db8a1284df147418e425f800e09bc15b8a3f04be2fea646c55f0553005404482a8990b29841b68d4098df1c2c63e4c69931a27ec7b189be984b291413b89c0856f001c00e82b704de28fc4ea8b259dc63a3a528d4c917f5))) (q (q (ReplayFast.packedGroup 6 0x22da15fc335143201dc5058935144a146c16589bf0b8e301c083870513f60afc51f42cb956a046c51280771416146c49a880507d60fec2c989fb23660b2c27987ab134e02ec5ad8acb086a0e9a402c36d144a01dc50589352bbe076c71a89a6866b001c51f8bfb115a046c00d800700ee282c49a8101000e28fc1cf8cdd0f6a2ad403b8a0b0236006c28b89a7040a313c590831a8203177c1568e35020101de55a841b066a286440288ad19ba313c4d3807717d920160038804866b2ad420d893511b62dc44118bf3137e2a8c4568c4f17f6269c4038a3e815b2224443889116922cf439686cd04f202b20bfc56512e102b640684cb09fe36fc2ba8ea3101e14ac0bf80ad18520cd496b4ab5823628ba1e0ca931449046e49a811b0cb228fc31e839f0dce22ac5a493dd126a0f041538a3a8237046c51f8ab511012e960a680b8956b0f0451d8ab5126a046c51f839f0ba609bc61989a7064626fc8af86e8956b0f0451d8935023628fc06c8d448d3314745cd411b926a0f0451d85d30c021c1434c8a750216046c4df8bff05e2263253ac7050056125c5ce45d185920f321e0c6af110e2c14402948f065e1abc448872d110e2cf4444880d169231040038a190d9a3a8c13c83710782282c265810f0aea14ac2e88a7489132ad44c643c1a91e001c50c86af11122d24366837106aa3114448872d110e2c1440685730aea32cc0d283c1131a12240088ba508562ad2244cc41052625d43978131091214b2622cc4514161abc4438b05126a201432c8a9e988b1abc4438b05111220345a48bfb147e001c50c84cb26b21b3429583b506aa44e2620c60d14492e960088565263d18de31b8ba50b952dc626591a109f90ec62af855b0021046e1d889a706c60b6c08d8d7087630ec47bd8a3e8763001c50c836305b60ec4505800714321b3444f84cb0f310ec649a85df065e2dc44c6906313f6145c6c083b1147d2dc671a893496971c140394731818e1cc2575c07302151cbe512860f12a110f62b9857508d63102054c0a91ff5010e1fd8af90e26076c0ee81d51e461cbc614846b09c610f40638042959f1aac5a58e2295431924577494b97122d244078b7105da1b2a085c10b0b0a27523a6c26f020d17161ce81a1079907a62c6808082df12dc0d68bba8257137405d83232606434c095819f02de03ac2bd8aa12281042e9b9810a83af160404041159ac2365a085c11503ae001c4e78c8102161c1440385df1e221d32085c11503ae27444eb81e912fe042c38089db1abe228c39681b198ee2722085c11503ae001c64089d10216018428b8aeb0d820c844d8410b83ae04544e481e913a6001c4e789cd279a132c20d850110462a8c0d8863d0dee042c37c41159332075c64089d10b8a007438289db022a1474603865b136104560eb8007139e32044e4899913a625fc0d680410ce2273428b8575106e1d8c08a8acf022d19c66508d968b8b26640eb8007139e32044e989d71392178c2e2870113b646140838c448b8b1af4788851d139a19c44bf44df912e17148994203840a03ea0ebc9c9040627344ee89d3119a252c20d8d632bce075c4ee43b18a2e0ec2101cc81040627744e984df1332081428b884d16ae16ec208851301d62d7eb428bfa96af2a8c4578bfa89bf145c00e89db13ba0ec62e38b5e840727744e989d70c7e1b944568bf30f6a534c4ed8c8113a2137c4bf820300c20ec44e644df93ae274ca6989db13ba18fc5ab84de9903006c64089dd1396273c4e88bfb115a35cc54989c89903006c4e789d1139232044eb8c8b12fe272c2aac3fb098a155426d4c8b9902275c4e489cb13a2274c8e889cd139632044e889c907f607a42f183b91d9e26c2640c9d10036273c4e5870513920fec2628c1b09b6180440889d5167a1f5c60486530df214a4aa8843f275632020f4c32513ae322c5ab870121c23e946f889c9139a272c0f489d09917276c645889f1935322e64589cf13b6274c3d88d7317e632344e891e515d626c42ca89c907d6365c54989cd25c6272a646c5dd071a323264dd3590afe42e25abc9dd1916273c4e9801d289622b45f98b57067e32364e68d9713912d5e4e989dd1916273c00e944b115a33744eb863f13a2323403089c916ae272a646c1b113a5322e19280070036147456a84e58a3a0adc2a2902f09ca53625c5ced700352bae4e9859113b647944eb8a63113e1ec42ca83eb11461cb45f989c91b4a272c4ed89cf1b2e31dc4e6897f18de455253cc1d5171641aa487c3fb0c0e0b1468b886d18c5080e4eb863f13320b1c466890f0dca22b445788b1116633746c7872d0e56080c575868514f24a64303939a80eb103c3b5852907aa01d2642c4011c1e12e203ac4c50a5614a449c813900ea1112640c5650ace48a2612d57d1c152fc612681c092832c544a0806297171a9479a4747858e30d489087470e8a1a5c6e64b838e021be2398c73109b92d6625b8a42968b55ec7e74a77803e29da3d7c6e30f5d1d860628760849f093c4e94a97a0ca482229ec4f90a791fbe00e8bf088a7373c22942b3800e0aca0a8c1472789036625887ee810303640404141828202020a3c1470101034e069808081a30344040414d829a020205ac0b5010102860508080802b00540a8401380260542081c01302052a26b5586c50dcd170eb55863d0b85) (ReplayFast.packedGroup 6 0x2c844f442b5856a263203aca39261e097c31e8b6100ea28f43808b830d7e0e4451782ff09323c443c2810b14da0c846344499941628e417f930f09122d8217fca2f261e28e45b0807504be28f438086bd0a36147417f4075945e28e412f8075137e12644c685c918660c943db45c9a61e28e45b0800700ea20144df40759472097c03a898d06460ee461982ff8c6a27a203ac109193a20fc395898d00ea371408540759472097c9878b61000e20dc41a8b491432357c5128bfd137e1b243058609101a35cc4b388e9065e122450582ff13f613144b2806309b601d46144489800e0712215c49913190abe4df8bfd0c8e18f412f85870856172c0e482af02fe1222157c8a30e5a22643eb84f907660abc1a9813128fe412c2898f891e3910ae31e825f153e26fc5fe88a30e5a22846c78647147210ac00891bd0a0e15f42e486c326b62a145e18ced074d2a164c4898100920c9c3dd8c63039a42ca323ca39093326fc5fe88a3114a1cb4395836d035a2f941e742ff9686145c17f851703ae13cc2d48308856b1f4c3968ee3185d097e15a8a390c8a191c9cf85d7134e097c24c85cf144a012c773812f137e076c163896711d224ac5fd839f115e22cc5428d8f0e560da43a3425f84be0adc15a8a19273e173c51285d700961a9426284cb13f6269c50585171dce04bc4df8bfb03b6534224cc499137e097c05b810b164a0ad2486cddd0ac1126615a939f0bae173c4fd86e305d6097c15b890c856b12645178a3f0c7a097c3808c5f16320ad42b1849917060e4415b9351016e26fc5b88a1905b22eb45d98a91134e50345af4bb384be0ad415b8a0b1432132c3dc87db184627a25b8c6eb1436242450642b58932097c31e8a3f17060e44380878502160ad419f8bb3147229b65b88a6c9767126451742b5893228fc12f863d0e021e1408582b500ce43845b8cd07162f26fc1ab94c494db269c58b898c856b097c31e8a3f17062c640bf82ab056a1c043c284990092178c0308bb3064208f40e689fb13d2289456291271091126612f8a3f16e212642e785d70e02341c7738a6c8933097c31e8a3f16e21c043c285d70b9e2ecc28b86c109320c9a5d9c701056e17b25b8c25f0c7a28fc5c183910e02317c58c82b70ac62ecc4f48b7117731bac50d8a0d138224264848d6496e328fc31e825f0e02317c58c856316e2097c15b8a191416132c4df95b5234d2a564dc897d1aca324c54a4bb38e022dc605b80e496bf27a4517863593f610768688a0a84bf10742e7935b0bae28e451e8a2513d2269c31a8d5e825f0c8c28e812f04bd10769cf8a3d147227a45af85dd16c2001c51784b70096269c50c85b5131a1edc4df841d13f613148688a0b0a3608140958817162a363c41a96071b991ede4d382c717fa0db445088a51b1e1cac1e781ab034a1eda20ec51d0646107412f4b61a1e628da5afca39147a27a49ad90be964343145124acb907a27c254eca9d12ea14ec29f849d00212a760a58a9c83e30c1c0f88b6106092ad6ac4858d08a2150c4b8c53f0b16053249ac9350fa32cc41c187d0926b24d45aa80e1070a13d42d78308926b075c27a84072b1d18be31787d1966207c418481d78b06075a317cbc916aa18bc0708bb3258d1e1637b86f9076605fa11dc23b12fa32cc4e145c5999e271a11dc919136625f44cb89bd04760c9c0d685b51382176435f870514f6271a11dc23b0036027c4dc89b5132e26f4102897d137626cca1983fb136e2cdc26d85b5138e204440d89c1001a29c4395801d23c22ae211dc997064e17144de820512fa26cca1989b70a2e02cc3c886c30d8203ac2f18705138e08ec5af45c5937a08144be89471192242c4d98041286626dc28b80b316861e442ec80eb13820b1c654878516b629c492787d106360c642e2839b05ca0b8c33446d58dc61b5245bca1b0dd6424c4e0480593f60db450c86cd1132131467547b7934e0b1c4f48bb918c6190432186090c162542086d2372cee04323d5c6431b911cbe301878a8b27197c21acbcd0df50e9e4f2899b210626ca078c4cb01e213fa15ec3cf057a1a7a113c22713d10cd646d8a0a857f0dc45a74227844e28fc03b8a3b0d56221c5828d55156a089c51f8887160a20ac4478aa3154222245a48c4112ca1cba113c007143201dc51d88e918821aac5e78889112202b44df872d14163a8c113898d128227ec151d2e527824b8a113c077196628ea0d3c5bb054616da03bc93500ee282c19a8a19057e069c4df836d044e13144fd85170f0647243828a3e844f33f44df41a7866a286403b8a0b126a069c28b89fb074e13141908807195e28fc4558bfa834f0cd450c807714162ad449a85c7134e069c352822706e2472451f800d0216526c1c981331f01069e03b8a0b057e2ad44d38205131a24d42c98371034e10d40068a3f073e23ca113c2bf131a269c0208335143201dc5058ab5126a1a9426884d3044e28fc00682f10215089e55a89a7040a310451291010f6e24ac4b38b5b187e089a2c9cab5134e081415f898d00ee282c6208935144a183c21a800d147e311c1cf864b0c9225440778b5e886b042ca5b8ab6801b1c147be870700190e9e15f898d134e010455a8335143223a462089fb098a1d841d38a2485970b2caf243a78c1e0feca76892b12ce30a4165c4db05c60b9440b871115f6)) (q (ReplayFast.packedGroup 6 0x6b451b89f109ae1e9c47c897702ca291411b88370871059652582350bbe09ac28e80490642112426b87a713e226540d68a370ce22884061851702ca212c4ee92a7156a15b45ba426b940608d417989c704d60c8441b88351ae62d2416585210796292c5ae89dd06c2235c51043cb846a0cfc0a18a0310fe136c00d83e485970bcc135883717e635cc4f88a030a36284c16583cb25ea15f40a142f385e6146c3af889f24da284c4f88a03003a19d23afc9f11db61a32179c9f1046a14841798837106a1a345a4833f24d909ae4e389f10ebe042428d8ced0dd60364135475f938e27c44ca80490ebe006c06c8aca8ebf08d44e38321140628841f2883d003a177c06c893d145a2a4c6b98bbf113e2f6a179c99514060bac5b98a4b003a2b2a110ca37132a135c28b87a713e22d7c41987cb0f4a1d7c11081ad2366292c00e8438844326541758235043a24ec4bb81ad276230ec7c682f304420f3c1cd839d00f21e8c63b82c896bf2cf49554b09a8fe1452454c60313ed198e70984f087bb02ec1af43d78f260a7a123c3d7101d08c63558889162a2a0c608930b2169030e0038b09145a091c52286630a8a292c30180c31dae14744e383dd0f6216541f584f3017608c21eec007161228b41238a450cc6030c76b89c70a8a292c3018b6c8187001c1238b090cc6151493085430a4e25345af8a2d148a265452584d7046a030c3d38a13021a2b5481c83210165030e0d6860304ce08d410e893b01e6212c4ee9333138e298411890c107ba227c45080c3095e12d41ce87b10f6a363c4544b5f800e26541238a45161228b433185451496180c11a85d70e1606b463e89c713e212dc8604663800e0b2e43f801a848f001c11a8b09003a292c1238a03003603641b082b3138e2774165851b0286198a165c007138e0074525836110f2280c4ca80c705952c6693094f5210a4184561465d8bbe3b5c0248448848f001c11a8b090202284c930801d1496091c1928321132a271c42580f3035a0f744ee8391147e16342c58b18848f001c11a82d1003a292c2ef8c330092112432e82469643162c0404b19829a4212584c0071db50bbe1778d3a953b12bc2b94a8593e2292467d8a4492cf13cc484c58b0815223658a96031a2d20a6afd86da83a7074c39e413f82ee05cc09f845901711fde06984f28ec3053429f95e115390d8e4c782fb141908d651f89f1135e0d8c4ca82350b0a2422284c585146d0d8e4d78363020e271c3b0801d1496196c284476186c6041c4e389af0a3a1d823b4c4f109da03743b2ca6b25050d8e5018235021227c450983630ceb291451f857f02862ddc6414363846a27c400e826b01b2292c4e3836322850f2e51b801b0ce90d8e4e389f10afa1a32135c01d1496280c509897711f228dc00d8a211b2e250440f41f181be07c211ac04b04d608d450183cb138e146c4d78363149600743b0ca45147e0b1c43f8a37088e08140ed8bf91e310d8e43f804b04d608d450183cb135e28dc1028363138d18d608c879086c70b643148bfd0176227c8aa87b50c6908d613584d7046a292c1b1876106c20f9467e89c71a0e400c1dc465d938e073432e4761846a0d8c525810b16ba227c3da857d10510d8e4d78a2d09ae08d452589f104d621fc00d8a2107ca433454989c71ae60c8c44f888c846b28fc2bf8a3f09ae050c1b184db046a0f921b1c01d148a2ddc4f842cb82160d8c8a2426b859626bc3b2801d1496265450189f100822dcc06c8a3700360f943b08edb140627c44bb88f9127628b40a1826b1b111d964ca89f1148a28fc2bf8cb9145910e65f08a4485973b6c28b82cb08724a842898199246e2b2221cc2cb135e28b44ca851713e20104208843922a213cc2a680bb14961da452281ad0cb6045c4e38765054e411a3b4c4b71612357a21cc41113e226541f5847f087232643fb80bb0ed22f2a165c2cb021b145c950851303320432165c9af132a27c402084110596291425b93af08750b2e165832712cd29b65fc884e92cf145c812903901650b2e00e8a4b054e28dc74c9171057228fa135c2cb0c1a09aa484c909146d245606984f09213284c48486a52261242684f8a1290eb0a042ff46a38326004a323c06909061a8a31ace1f0f2118b61908e1c8913172443a42af8116021c2b191bc84bf24547f041c993c228444f98d23140d01d61578a0b0c7a097c51c8075055e4c9431a8a3d13d218f451c8075264a001c12f862d091228646768837106a2fcc5a4880d09fe13f45fe8d5f0a5603ac20881310b9615f42c381c91376034405c448989124c92316c2af264a001c3168a0a8c6b001c58c8b830e020e440cd85630116128407285cb0b1202dc0fd8217178e18d435283150f721cb4323880589961ede4f08c771309191e4f18c77130d18d650586470c6a05bc4f1464792fa0b6484691028c6b24240b789b28b931cb463b449994262a645dd42af80ea15f4157442b91461cb44f48c7713190abe12f82af16861afc99287011f610bfe58a8d73106a227c3648426856b145c64c93c109e50abe03a8a39261e097c51f800714320ad419283230a36269c4df8571147a0abca5b81ce856b28e49878a3f00ea18f44c682ff137e10ac51e8b8302d20ad41c88fcd02150bfe4c68a39261e28fc03a863d0642269c16382b5202e0e445c1857d147a) (q (ReplayFast.packedGroup 6 0xe0268002922701345474669805e01343344651809a00bc32843ab809a00bc1d5490b805e013485a422d805e01341164237809a08da483c04d257907b602681ec840f013401782068b7f013401785be8073013401780389203013496848c3805e316242ec04d1da9214e017804d22e520f60178d82901701345a247fb809a3c4a30ac04d0c291fd60178b008fdb00bc02689548f8b013401796608f4f013401795f88f4301347594765805e43c23afc02f009a56a23a4c04d005e57421d2c04d005e0e923a2c02f009a3aaa3a0c04d005e475239ec04d152d1cee02687c48e6301340178a6e8e4300bc78a471f805e013461f471b805e01347184719809a00bc6724715809a00bc6094711809a427234ac02f1ed51a360178f228ceb00bc0268f5a87e300bc02683f08cbb00bc42e4657805e01347454005805e0012319c02f0e3517ee01787148adb00bc0268ef689fb00bc38c44e5805e1c4224cc02f009a296a240c02f009a1d22227c04d005e1d12224c02f009a1c8203cc02f009a01e2223c04d0e3d10e6026874080af013402b43e5809a1cf21e5c04d0e750e260268c2886bf013478442fb809a2a9a179c04d14bd0b4e6e787ec8597106c5d842b38f621662147d2c304d71a7c96582d284c31baca438a0c84ab1be41a98195094908061be90890ac1059617089d8828b512451b412981a25844094413dac22144201ac201041a2692019c3390682057479f402f805e249c2c2892a8063161415b402f805e0954abd402faaf609ac49188550fea04f448d8165028a00bc01a890b00620c844898b411ee2245a018d57b10ae241c09e891b02ca34243c68033005e00c4130426b90ae34243c6813d123605940a28033005e00c412a890b1832241c130c31906360b840858ca9073e24bc006893a84ab215c684848082cb24cc3558033006a2ac20a2c033006a2ac47cf8145006600d42dd8b57127505169b38923006600d43808705126e24bc6b48d5e827b04f448f84cb2141050e02686c90d9a14a4295827908ce0574308413d800e24ec4bc8031006a140a04bc5830b021fda04ac2e30d29024e1ea87fa8123281c61e898880e30ed41a68dfb0b16051a037c25d04ae051c09e844f00d501b650d801d1439018e400844480a313f440f8bf3169220dc6768d5f13c9013e63b89e0809b02544a68dcf127e018c4ab806d00de013c038804d00a2050c7878093012219c44a7409182863ef44b7895b1716251c4a682551f7a25bc048809512b60adc2a28097127e14742728fe70ed204562c680d2812f02546e7894c812b018c4ab806d00de013c038804d00a2050c787894f022a3a8a048cfbd12de050c4a9801d12d601b4037804f00e201340288f0f00c6255c868894e80c7050c7de896f028a250c0318321064a251c49f809512e6018400d809112b502560a289431f7a25bc0b280639f7a25bc0a28943012a01c4037806d00a201340278063168601842ee85df12e6253c3ce896b0c062aec631406382863ef44b781451286254c00d895b129e025c751895f106e20d419f8d73169225cc03186cd17fa02ec1aa8c57128d025e1fd804f00a2051404b83db152509564b98093073e0db447941658642251c8b58164846b1f4427a840721360c22110c14100d505167518145106d0246048809312a61314398416586da3d720a2c78900da01bc0278071009a01440a195831e1d050e038806f00da0144026804f0b0a2542071c0eb0171030e0468a8481371b3436483710c1a1d02046c23502ca026c5228a3f0286023413785d722b2111c35e899504c2164438581ad13e212dc24c902f2016202a046ca3f088e038c51b8143013628fc0b28235043a164404689f10442030c817900b0a7e53640a2858d0eca0532110ca130836291425b893b12ee288454c82f31b2e33e40d281ad1046190c3208b9e811b026c52280e30286135c47c893b1496180c1108a211532195c3dd86ed23e20dd41ea9071037602343ee4221813629145258603146e038c509814302ca030c27683eb0b2a21243fa8d8d13e1038e04d8a45046a050c13089f10bba28b40308a4b0c0605946ab883518ee038a0a1c09b148a059411a821d14060acc510822107ca011451689f1028612dc5498c1b121e1e82110c9950442059411a828f0d850886110809b046a17744f8868d106e2b2a110ca030136059411a89c722b218b400d814307ca136c58a88351595026e0b28235003a026c50182b307ca095442985c7138d026e51f8235003a292c33c821d11f224ec04d8a2104aa265411081ad138e0db45fe88f3113222941cd82d90e5635c41e78c3b0592111c3cf81d51e2a33aa12ac01d046a059456f4221846a0ab4480409b846a059406184f10176026c4ee94d908a211641108995035a0d7c4e380e100d60c8432e4221803a3b5c31980d3071238ac03582d104a9026e0b28235003a026c071cadf1329026e061816509e208d40b281090176030c00e8a4b0b8e16344e38fc10bf60db429f80e317221f3404d8db882cb21fc135851d02ca08844e3416584d614744ca81ad146e27c426b87a702ca007416582f39442365c6b08438859709ac0b28a3f09be1ad428e804909ae1e9c2c68a3f016e15fc51680c313ba08d41908995123a230c17d81cd01761ecc27a8b891bf10596135851d132a) (ReplayFast.packedGroup 6 0x8dc2d8808c8a6708dc04686a90a6601b42d8c883165914ce2998a1f011a08dc4d085b112b226e22d8c5b1140a135c0468a1f1dd2285446e80d9142e1cf45fd45b1811a287c26b8ee9142a08dc4d088dd073e25644dc853301b2285c52b9067123e28645fd835506ba0dc445688ab02160f946b987b500be0ae43a98a9124ea242c08480cb171914ce50f8ee9142a286c289cd5913c50cf68a88c990f220f8c19e43ab8e661202156d1510efe326211bc3ab13ea16c4a06898713c608dc2eb8a171292286c1568ee918ee06b441b87630a26281463085330119144e2eb940d0a2e02cc55a85128a67286c63b883f0e5620dc66e8bed0a6618f403a8a1f1706225c1c88a7e846f0eac4fa85b113c6252450d940d130e0ab44dc88dd1e2228146e78c77011a20dc3da823719a6285c1c890c9143125261d589f50b6250344c382ad137200746968a1e8b630ab44dc83ab13ea16c400e85df0e0a287c046836d17fa229439591912916261a2d8c3ab13ea286c2d88a1f00c21c04502808d1b9e261c13789e318c2285a2d8c74914363ba450a8603055a26e41d589f514c2227c4518b490f62337439692eb0b2a0fac4f18a1b1dd2285446e8c770b6228644c38f89103716343afc58b0fed16c64a4912f17da06940d583cb0f55167e28b9151125a155a156c3ab13ea3ba450a832113c6167c03082ad1686287c50d85b118ee261c09792e301be53a411c847f0aae05dc18545b18c06406a2cfc5b1075627d41908a050b3e177c3828c3308a6261a2cfca051436167c3a4c883142d167e4f185b11dd22854630808d0e02167c50f45b1875627d44f186910a66287c26f8a188a673ba450a859f14350eae1d589870a66278c3af8a1f1dd228542d8851b1dde2cca2d8cee9142a278c1fd84d7140a12ec97a8811167a28642c285b08a671d7c50f853314361c140468749142e12c46a589b88e9314cc50d85df0ebe287c1d589871dd2285446e89e31b12183c306874913720ee45458a048e930fec5fe889f0f6235cc56281d50e9114ce4f1875f09ae3ba4299475f8756261c7748a150d5201b44f183fb0ebe1c040468ee5142e2f0c5bb92f48ebf0eac4c389e30d5201b47748a15178e438450b91d114090eae40d89b90ebe287c05b810b0d5201b47748a1511ba253407f8701011a278c062c1ad07f612dc63b8ba3106a20cc0628d17160a18141d5494d942e253441b875f143e1aa4792806c929b1aa43af8a1f00da3ba450a881b137202dc085832111ba1ec46b987f113c60fec5628aff1b1616540e680bb018a1064302860706160f2c1aa83a510751d7e4f1881b13723ba450a88dd14ce286c40384b1011a285c6c490670c1e327441a883316922c145e2894d0ebe3554373864b089d299e7748a150d8e299a599cd591435206e0638ee9142a1aa44f18aff162a20d440d8a1f18ee01b240dc81b16660db460e41218b0607bc3168b01009204848cc4b2d942e18fc62389a0960307bc2ee83210afa24722c9c10b1efa164c37b4adf940a0814a1980fb130e147425d4acba1b6308a563ce091f39021e04580870ac514065638b3d0a012aee4c0884b13c1036e28b80da8eff1dfc3c84ab588fe043681c810c8a2732648a880bb2b0a1e42081c517021a00342898069265a040c91b8f9c912b1c1455e8895092e4afa558c58d22e23e72553c205152244041c88c27011907c628e832303e12a6631e863f1706023243ac87524412a5e3f78701003a25cc8e78c5e951f153459886d722492a1e2b2851094ef037c59886d714b529be045865f17e923ae03488ea94bf279447f8d6f1e51296e18f92e892f30204278497780c20c9c5a14727896e1c9c63247f38fe628524b9c56300224f2c37d496f93820e4c5b8496b81be511a285c50b017125962be8d3c92bf263c506844d1435256e4c5844d142d255e6d4865092ab57744e3469b834a1fb22fbc9b922ee273a1d8c075147502662c0858301a1005e043814b0132005c2fb928f03360fa42a04211969208420acc3b102b24a822fbc58b0131047e59681508233047c08c84f2842328f40a8c2270d9104fe5248b63146d02660a5813f0a761514aad9085000e0544384809904ae2ed41438059032e15044aa858d017216142fb80d304221a6c1698a8482a3052c09f853b0a8a556c00390850132095c5da8355032e02342c680b901a6472443e413f8132066c0cc94f5027e3f0a04cc0890132066c0a58353039605424aac9550b02255a09fc14b069a42142288bf7027e01aa4abc5830afe05424aac19b011215fc2c0809892a7190c900495182ca1dd24a7c1ab034a38141c4494da15225941c449479992250e38885b69283221c59e888f15461406b0b8500927f20345a486c90d9a14ac294860b0c1205741ec848f00ae018a49ec08d17f622b425d87988b6316c450b45a78b4e282249dc36b169924de4db84cb137124ce10e94d526c524be5638cee925713941c445f1889e0e2204dc4cb151902565048a17131603cc2f8402f805e0252026c04d013518460268610846300bc0268230911b0134017888c83a701340e94043805e0134021443d805e013421e47ab805e01343d54747809a00bc3a34927809a00bc6124923805e013453b491f809a00bc5db491b809a250234bc04d0d2d245e017804d150d0fce026802f07e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ac7f680a50d7b11943ff456380ce066c08593510ac6146c2c28d0715c2089c03a885e8a67089c16b44019a5233b20a1cc9d0dd5015e26b86bf00ae494429940578d7a22ac5a486c9098a203429484670d9a09e4295815d11621cb435f85910e7a008c1ea80570fc6050c200473d8d7a22b46b98ff08da302940ad8138828733b40a146bf8d7a22ac5a486d10d7e059a368c4d70d9a006c1b0949301b242e235fc4d7011a22ac5a486cd0d9209e4458872d101a22b46b984c50a5214ac233815d0da22a4c6af89eb06da3dec4d9810b01b21afa368c9e511c233b430846bf8d8e135c04688ab1692149c366835511621cb44568d731526234453489e706da327439e89b31302278471a80138646004a35ecbfb01190fb62628b15169220344b084db0d9a0fb40b183e5127213f21f8c67900ea31dc41c8d8f17010c5e1c98049031201b400e83f1062e11347b18583067e2c044db43f187260624036801d05c213144f58261067e53b4513431789ae0e4c0c4806d035a3d8c35e86bf062e279c07f870114f6023218bc8d1035a0e4c17084c51d2a1f6417487b30f9a20d4591820d04160c5c1e4910f153a03b41ac835b07e11afe17084c518ee0efe39687d8803302dc08584c50a42098400c915906421b04380808d077e3b9466d401982160e4c00c898513c2267c63b8ff72531006608582e1098a00646768f49106d046e2c2811a8d7b27044be89b3136a15544dd40c7865e47e406389b3136a027ca7689ba818f0cbc8fc80c70c6f26044c1898916a653b2063c357065e47e406389df13fa0e4c41d40c7898a031c58d416d82da06ca2cfc58500e9159e1fe8c8287b722ac40688ad1ae613740ad852a8207355423b849880db219408183db003601b47b48a01108e2cdc52545079726113cac643db87b6040c43e44d994da33ba1edc3db020646442ef870b28190f6e4328107135a28d4102810314963da451589c522f621cc4f743b1814a14aa1d5c6a914ca16141d842cb88b617fa101c85510ae1f6c3c6872b117230d41d541298b1604a2081c1031422001c0b384cb07b61c1410182cb100e219451a9429264e1afc4138cf9064a342431e8d1b27c90b2e10181031422001c0b384cb07b611f451a9429103e208c57d8aa30da22e4458a810314220f6c38286bd13de26b4993800702ce132c47a8bff138a14745009537037e3bec78582cb205a20c223ec6590436021c44a420393de040c508800702ce132c1ed85df0ba626b41018a3482070f6c8eb83db091228d438289ef157a1c1c37c87850ace05fc1c8810b055611f42ef85d9135a336451587b910e61d9c4e290bb1a0e10444c985f50206010408b93e9140213646a944898e0a174c32c8b9b084e2af438385670a0e18da213c70516a10f6e7a089ef07b62d6400381670bea109c50884cb10ed109e00383db1ed2109c7a085b3148627bc4c98b590b3e0cf42448680867b0cf49ad44279402109c5eb8abe8b3f01d419ec517067a167c23f80b309e624362c68b208b3f001c8c6859e9203001c1d9825b21ca17fc23a855690ef2b2c50843db948627bc003816710ee280426283db1ed228ac55f8c1b102f2c5441a960687b727bc521800702ce21dc50084c516b23da44f78a2b157e211c60d890f102e18146c78f2907b521de51e88770afe23de15a858b022921de4f78a4310ca28d400381671b0e284242fc85f1bd2265a42fcf9b10da0b5a418c0c1019224aa3d1c6fb0dee0ed432f89728eff173c2eb83612806226c42f86bb09e5144e44488871e1629c4480440d8a9e2e1a142c54f0fee05562a68b310a8a4a140aa8252848b10e43d14243942249ec503423783b62c9a0e9c243050a09120bac1670d5628720b3ca1902ce286c11b89a1058e01b42898a1f0e023ba450a817509be22f444b89b902160d547fc417582ce286c11b89a1058e01b42898a1f0e02103436f856102ea074c4dc80b7060a042c1918393130e405c3e787b50b0a310a0e9c513143e01b4380840d0ac2055c36e860113ea059c50d823713420b1c7748a1511ba076c3bf836910ee1ec43c487a9204e3d3441881d290ef144c50f806d0e0210342b08ee9142a059c50d823713420b1c36e860103b61dfc1b4815711ba1f3c4378c35190e373432e86430b0a285a3bfd0730f9e21bc2f5440d86aa059c50d823713420b1c2898a1f0b0a285c20689b9016e23dc085440d9dd228542898a1f0b0a285c1aa8167143608dc4d081db058e0b6420692a307222a622c9c90d0db9144e0b38a1b1dd228542c9851313e9164e11b89a11dd228540b38a1b231626e4083823713423ba450a81671436462c4dc82c71432180c4c3859318c6278a2c9c2c70c0621b443b8b490e561cbc365901702160d541c8858d0696162c040825704b62b1a0b3ca19046e26840b389b91dd228540ed801d143e01b4382865318125a8c0858ddf173a125c95f82d92366174c3d28a1714e22a9a0b3c5930216278c0b38a17003a287c0368705046e26842d890bb130e106c6838a048b27278c0b38a1700da1c1411b89a1065e377c2c9817f140a50cc56f8c07130d16c6b438dc482cf007452e4013860a0c0c8348351176a2f7c0b38013002a0342036c6a90b6201b450f877f13723ba450a82370cb626823bfc53313ea08dc3bf8107130d1dfe6e7808c8b63) (ReplayFast.packedGroup 6 0xfa60728a9686674a641998ef887b3177c8c843a7874e233c51d426384c61bf21d3c40d074e001c9a88a3b0ca621d41f48bd2874f49f493c4379876a0ecc008865f0c322abc24e85ff06861b72147c76d0da1080654989ec805b4a54003802d06fa31cc2b086d904024f4418f906884d708341cd831484ab224c395888714e20e740b883c883030f1c0c083ce81330264183425383e2279c4fc800d146a02dc00e89d31462086625b8e8e83970b644448b9105ee224c395888714e2405461b8e3f07ca028c7ea41c98e4a001c50b8b7d13f106fe333817e836b288c00689f91f4a503419189a50cb626f20d4c8910e5a221c58295d6831b01f47c88c7882f306ac6954151a33a260a095c0110ade144491b906109e213cc27b89748253352c0464113873e05e2028c9b7140e462c4cf400d82a2044c006857f14710036089815113d6019c028800d00ae001c0b384c5144e2daca768c1b07f635cc1708227108a227c08581cd0d9a0d5499c82b882270144006811300ae001c0b381a90baa06d425b805100ae001c0b38113001a06a42ea83210256063428d84c511ae15ec0cf8129252e20541aa8722831b063446b8c77036b27944f388d107b106a60288057025605440068113000e059c2bf85e3077206340d682f102160ae41aa86cd036a229439581a8825701440a8800d0226015c0038167098a01d44f48ee3145e356451285d50096269c1028f290b6a21bc4c68d730a3604aa0dac6cd098a227c6b981b5114a1cac1ec9464836b008c00f84e082432d7408540518d8e015c0038167022600340a88051036a042c17581bf0242398416741bf898a135c3638e61039106d60338bea80a3054402b800700a20296033895e80a3003402b8113000e135c0288a0913ce256c6768401064620dc1aa830501761f22028c11309ae015c0038167098a01442008ced21a20dbc41b883511b233743e4893f037e0fb2028c1b5001a015c197800702ce13144f088d113360864163832300a237cc23081cb0c161b24052856b113d072e2628caf0f0e207c41a88b91fda1ccc1f2405180ae0cbc0038167098a01444f28603014906d626b81510d8e003402b8113000e059c26283210242235c5be814319da2a7488781c900a223444f2841f1abe180c8fa802f11420a5c240419b8e0a03944178c5a82a3015c382800d09ae0e9c0a88b110bb246a20a8c3a700ae0034403800702ce10ac21a819b02a2042a0cdc227098a282c170888b26c21dd43ec841b108220443ed880313ca266caba8c7b1f263f2c38a4151886a0e9c02b87050f46377c0a882550df212940ca81cb251d05461d380570e0a1e8c0068807000e10d4113811309ae059c26286c70dea2e7424b8151036a072c0cd828f0c72429423086a306a20d54367889f11321ec46b98bf30f921e643eb84db2b8a234c1728fb31245066e03283790d46094a0a8c3a700ae1c143d186f5173a125c0068435100e044c003819b00d2054405d92c72d2a19b434f415189ae1f2444f815083370e9c02b87050f461bd45ce84970336003421a8227100e044c00384d70d8e09ac852847d01761f2444f858f0d9e00541aa952a88fb07d400682271f3a0c1c1aa83230d9e068c4514435874e015c00687051812194c37c819b18b610d430e8e2b0c3616342c580d515624d4221acc09092e127438286530df2201c2ff826304fa09aa215c11300ae00341d38705000e059c2628a091446279c5498811145e2cf43eb8c090ca614f429486f9064610fc0cd8c5b085618042ff82630b1a09f490f8343177d10ae51189e714b22a4a1d3c05705fe042c382800d1a0e044c1d3842785e2262a1d3c057001a201c3828d0705fe042c0038167098a1c1417084ab0ee608145518d13156d00361d38eeb074e003217fc7050513377c383817f0869003617f811300ae001c0b384c5137a23244dd83d9138200348fc828887b313146af86030f76227c45091f106ea06ec66e8d8f05ca0fd41fe80051752200422286ec85ff015c0038167098a0bfc67e89b685ff0bfc1d3c057000e2cbc0b342ff85fe04240898057000e059c4de88c91366365c48d881e85ff0bfc1d39397136d0e9e17f8057000e2acc0b342ff80ae001c0b384c519fa25f20c6c9811ab22622089c57d00ae1614089818d000e0b5e0a888a30e5a071439c418d8226015c2c2857d044e001c0b386c709120bfc0a8842b16d5044e0c680570226109c03341138cf20f642c28057000e059c089838d0b1214ca089c67900ea044c1dc857d074d044e2be867900ea015c0038167098a089c02881130149063602b818d0e0a019c003816708fa0b5c1c685890b0a14ca028c4d70d8e01440e4453389ae16cc26286c70b0e15f40508151044e072444f88a30dda47cc6b9872d00a20b8c5f38ced1d050b5e02b818d0e0a019c2c280750afa05446f282d6874f089c81883a688fb015c0c6870500ce0f662c283d885af0b5c30189e51e52268a1ecc5d70b9e01d40a88de508f9063602b8bc707b2086c0338c7f0056326c45088a3114a363c396872b1b6211f45ff949319da063223ec5cf0a650f665e3805707b2174c6c0851b08f90f660338bc700ae001c0b384c509ae1b1c2b1832f149e15f40e480510236029602b800702ce131436486ed113e226445183d91ae61f5c39684dd09b6)) (q (ReplayFast.packedGroup 6 0x16e0538f6c804f009c1cf8220808f075c2d494e4805b584457240279e4e059c50e804702ce2874013815f1372288402e805b0d5633cc444888f1126287c6c7872b02ea273c1be81b7063e26840c08a1b0e0600b20c0c8dd058e321c6e68ed1079e06041528391035617dc32e824903b209ea0dbc167143a3854181417580ba059c50e805b0d56224c395888714e222243df8b8905c20e4c71983c9078e0cec19c82bb035602ac134817c8277317c04383b680b728840af89b900b61804230860d0c0a287c50d909b18e5016e510802713ea01740b38a1d0d56224439688930e5604ec7f684c709861324352888714e204240af89b911ba016c1e4807d034a3d3c1f2405b910e29c40848167143a237412a8393139e05d41f2875d09fa03e418c81b700b6278a09dc02702ce28744fa86ab11221cb4444815f1372288446e880f05c2017c17189cf02ea3fb409d41758c02183c3038a1f14360df4639413b9216304202ec02713ea059c50e86af11122e240af805d143e0d5451081750276278c38986010c0a31cc50d417591122c544fa81631e5904ee01389f502ce2874357888902be042446e8f2b022f2c545c484db09c613240658755088e09d413c859a80bb04240b38a1d13ea2374357836f06e2222458a8b490d9218341f287531e56136c97884e2804f059c50e859102be26e401384ad00ba1ab44448b89022e037c09d8355061207340fa859911d6314a09dc167143a009c5a78a1e822f261c0b38cb3143901760138a1f02ce28740af89b902ea22245a486cd06aa00f4023ccb3130d00f606f9386804f059c50e8a2102be26e435688910ece009c17182e105ca273c01e8391061e011c2f78ae3039a2cc402e8c78808f02ec06f8c6b130d00f64dc837d02ce287435688930e5622443b388891712237401e8c790b2a07347c885ef1a0202ec06f821d130e077c0d681170eee1df4272873707de011a01ec37d02ce287496e8a1b0d5a224c395888f1546363c46e86010c0e220c5e48a19142e2cc403884bf04ae048c01e895d03d6121c3a389a0804f059c50e8a2102be26e496e8a1b0d5a221c53888dd004e180450c858d0276273c4418bc9142e2cc412b929f007a0e440f58c4882771ab4444880f11261cac448872d110e29c43df8b89072621c471980af0276166412381fd1af60f320fec6050c0e06ac4a78697068206f4272413b8d5a221c5388e33015e03ac438839311261cac448872d11121efc26b81cd036e0bb41e884e503fa1a5c09d81ab24ad0bb604083091ebe02e20fec0050e9504ee05784cd118603dc2fd8697093212bcab9402782ce2874510815f13724b7450d86ad1112203c449872b11221cb44438a71111e363c5c484d711ba442c63c8595039a091c09d89cf072638cc7c882bb015e13943bb87dd03be41f401383fe8277059c50e92dd14361ab44488767111e2a8c6c784d70bde02ec06f8987035a04ec9d88111015e135444d84991752285a0afc15f0e910786370835525f5057e0b38a1d11ba28641e286ad1112221c4488893172229c4396872b02be0e4449d82d9186e40540f081fd0afe28520fecb890b2a091c2da41e18d5a221c057877482bf28840b38a1d02be273c2b58a1f14320f1435688910e5a22245c488dd03c237ec2b181fd06d20dac177861f142a16542cb82ed048e16d42c580a08b6b165c0ea859509ca009c1c441fd85b2158c0b38a1d0d5a22245c485b503fa27d22dac167143a057c4e7856f1f724bec6928a148b1f1b842b7c34b04ae2cc22b1c15f139e01c431541e19442059c50e815f139e15ac50f8a1906f2286c1e286ad111e363c4a98aa311122e445c488dd06aa4a1423085630c7a18ac6438c650d021a0c0bd84af058a1fb424c87790fbe2cd416c8cc903c23d1c2ca824707fd158e0b38a1d0b1a0d5451086ad11221cb44448b890df21b5c2bf858b142a02842ca83eb0ac650944fa45639fda1e9a1e2c56b078a278a0fec15f139e07f41a542ef86aa059c50e815f139e1b843568889162a0d2c12b8b3113ea0bbc0fec167143a057c4e7825b0d5a1bfc0bf81fd14090f163008a1f02ce287451086af111e22446c7872d0ac60d546398a1b096e15ec1e296071fb9158e0b38a1d0d5e22443968a19143e28842b78eff0ac515be0b38a1d0d5e224c39588910e5a24ec0d583910ade2f8450d456f8ca623ba2b1c167143a286450f815f139e288446e856f0ac6286c1bcc6530e060de437c45638d5e22245c88563268e18522b7c167143a286450f815f139e28844fa88bd0e0633ec50d456b82ce2f3c50e456387f61aac02d888903ba075444645618b1a162c2fe849d09362c241a845338f0a1bcc0bf825b1202439458644ad8b1a28620aac54f02a906860ca92ee830712b4320868082770684077811080170e4c1ab82d91112221c5c887bf14e23d1c62a887105ee002c19d80c1030604ec407876f098e13f2288c4490c9911563b480d28443059c5838a1c80df096c12b806f0022112c22a822089ef25043584301860213c2270cbc5124d122607a871088fb1c3c86442bb9a920b8c18a420f9a92083a0afc39306ae05d4449872b07920b6c4448b9105ee057c80a8c2b0f7e0ce415d8fbe886b28540038a2c88570034036440d913e22643da8b050dd24de2200c5450b161d821f6c1d70469) (ReplayFast.packedGroup 6 0x12ec45688b11ae61cb41768a8d167104ae00e80510256051c2c281c8828f051c028836109762a340464147825602dc80c412b80a20d8402c80b7003a04ac56b89b482570b6449e87010dba30541aa846105b212ec49e87010afe04ac4fb8717133904ae00e82d90976009c2bf893d028e0b6409588e1140e268c5bc82051032237c0608391073a0e6c68885bd08421c44101900e825704ac16c8717133e3b4c40c82070f661f3440f886d04d63e14569844f0fda1a5c2f5414780ce19ba095c0230042577a06bc3d50d790256332812a80b3163453e82d114d50146028863d00b216340cc858b028205340a385f90c560d2c04a8355011a035c2a68d3700d9035e9428556812b01442c681990b16051c315808d0caa16142bf83ef012a02dc16940958b1a162c1f78199016a13c402480d7029a01440a3862b09ea0fac013808d00b217e41a585850caa15fc31e925d036622f435c86b51816025448e88ad12664d8c3f8899f1b1a266a0d9c08d073e08d20ccc05100b2342a096cced13c9035e02880590b1a035c2c581411a15035e2c6805100b2035c03584c31a16162c05a40d78b1a016412b80d70552326206bc0591c4e0dfc12b80690b1a0d0c2ab4089899625b429e405180b216342c5857f00a20d34044819912f213b48c68e3b00b216342c280890b160fbc1468199055a10c4278931901ae15fc276918d08f201442fe834504b62e0c2b481b3094e0674096419980b216342c5808907de01441a6828d0b0a071c2bf8345004e096c28b80490332007405b8b83117a42dc44e808d0d7208f45fd93630daa22b445882d90f321cb4402419980b216342c5805103320e3c05c41998a2e01642c6828d068a009c2c5808907de03ac08281990dfe023417e8bfa81130164028834d06aa16342c5828d068a009c12d825702ee2cc4035806d011204b416a80b9098603ac903830f0d990f86265967d09fd0b56146805904ae2cc4028858b071d022602c858d051a095c5988051069a05dc035858b01120b541c7c1e907cd0b5626a80b880a30a3402c858d0b0a071c2fe857f0b160d14013825b04ae050405a8347028e01ac7ce80110986227416a8b3108fe11ec03684f30a3a014216ac0590b1a16142c580b5051a095c0a0806b098615fc1a38f9d113a096c0a38011038e17f42f98345004e0fbc27886e109ea01b423c8051809210c425385690df21c1435c82d50aba08f4028823b09961cfc29e434584b6095c00b959924c2004424e8970851b01642c6828d0687162c0a68352851b01642c6828d0553162c05a8352851b0aa414682cb890611d42ff428d80b20aa4872828c855313d42bf9314851b0164035857f253e155c154405980b20d240c9858b0b1a053405a81410afe12b4154828d071e29ac2a6932f05950a3602c83490b1a162c05a857f032612b41548141029a0a342ab844b24aa17fa154d31509e90a3602c83490b1616340a680b50282064c256834300da16142bf8345025602341ca85ff0c024954035828d06120aa45bd43439c5617fc1a1839588b60f8423a84f486874cbc24e8abc846b02345bd8235072901662c68058832f26cc794899680b3162c02c412b876a0ecc096405988aa10041c8857f00b217f41a88197025638ec1da845b093a30241a1419786aa22f41c792850dae023423983ef0dd213d445680bb04b21ea464a40598afe11542008391032e0ed41c780590e0a1bcc1a1c06d068602ec98c80d30c522b0c4db8937077732944be434380da02e407582b50aba041428e87f707d6103202cc401032e0e3c1da83b30022158c2c2857f08aa1e1437b849700b20d4412b85f306860eec05c84d5020a14748c687f6881b0dd46db89ba877701b401380bb01a6139c3c1855d0c5226f44db8d8713650d0e03683ef020a02e405d80d700d612141f584e90f0615741ba930d26d245144dd4059832e0e3c1da856308aa0d0c2ff8a9b00b2035c1f7810501710e3e38088bc832f158c997812b25e62cc41c78011032e4b9c06b8a6b2bb60d0c2ff438f856225d453e85fe82574cbc22a8401072201b41c7840d0a2e0eec095440d811a10345fe8258871f034c1f780b911d6065c1c788428ac716141c8863d0bf212b41a883b5287e0d54046801d197601b226ac4c3020a14745c283ee8987145c56444558b1616342bf81e90172065c22a84ad0986095c1a18f9c89870d442ff925522e112b6315916688ab17f41a8917108ea11cc27a4401802e001c1c883bd000e02342c6840100da25d41aa8e78871f05dc1c743ef8a3a24521e2c99f13c23ca450643b79e5227a21a0c4a7002109468b8825085fb22b417e88b0861f227c45182fd97e61cb4087873885df01b400689fa806f283450389f3006e2782176c8b713f90b462c585f302820d4215dc4bb28b10a4616d81350f32597a13dc1a507460f2212ac01f00420bf211ac2d91d5108863f683cf24ae0da42f841fd821627620edc08d1491075e3578887160a008433c81dd03aa076c0eb884d0dd221fa0ebc8870eea224c3958887160a22245c884c50e421344269879f0bf618cc3aa81d713ba0d5c14c82f7035a06ac06641d78dd21b94a3e8649020506de1bf825702e9060622a84f082eb0b4414841679ec219420afc4f5046a101c2d7958e815f0f2c33b40a788da1fea02ec0af0cad))) (q (q (ReplayFast.packedGroup 6 0x2e82032c01d05dd015e094801300ea015c06d806d016e005c0328517145e269c26c89be825300ac0098a2481b7004c01582271aae21b406d406580260bbc00989fb00ae005c00980b706c2009c262807500ca07244df810785b233a44d3406586c2009c262801700ae02dc0468a8d0da9015e02b806100da00ac00982270d9222846c7802b00ae0184032801300da036e03a82272871019603280570026145c2e389be80cb015c030806d00ca0bfc09440658056004c03a805700c201b411380da80af03e41b08027002600ac262800d00da02dc51289bf05b21f645918a9313d100ae08380650056004c095801d05fe01b402b89fa82570d8400b801300ea04ac05b81f3147203a44d3412b80da00341fb41078056004c19f82ee81d35a441db40b5801a03e2032c51b1b5900ae2c085830056145c00980b5263213c4074806502ee54aa074c0b52632130c035953b016a4c64261806b01d2145c27996110b42041a093c013137d041e28b8977124903a605a96112632012428b84f109e6130c0158017002616ac18e8b1902b207dcb5682ab0b52090419340b58a2e005c38e402b8a2e005c2c180b528fe2b3200bc57d01d2041c30080170026089c03682b70dba26fc0138701011a00ac04d8a0a805700ac0098107044e01b415a802b0b12145c07481070c021b8400b84eb0b0e0a144bb85c1285d03a600981070afa089c036860100564a142a686db0e02023400e807501d2005c37288b30e5622b43d489bf06aa04ac0938067073e54e2095c2d90a2e198a083c10702560234083801d00da1b24451872d11322c1433c85b31a6a355423b8f550a21041e009807513d21c9c51c410585b220f206dcc750d91005e05b806d01d200ac083812d054e1c2c06d8027002e1dfc2c48f111136161c0828ba481b7149c01580b7025a01b4153808d01d2041c009814917f6036c45582271aad04b6074802b020e001c096814980260714505412d8afa226c08640e98056004c13780e9016e45642be84b100da145c11381490203355c4af883502d103a6074812d02de00ac2eb8f110e1615f4080416f805604b4074806d04de004c095857d044e1b24451872d110a31bc086c5170986043427941698ae615d425b850c825b004c096857d029104b62be802b04de03a4096415b8026282a096c01305ae01b2079cbf301e5049e380808d0026007403a82b7181622b45f98027141603ce6b2898c81d3004c15b8027003a00ac030826f1416132c07489c1136605bc4be40e9805609bc16c8013056e009c4c680f307c100ae07c800d00da056c0b4870100562f1c006806d016e0d840098027098a071456c402b82b603e4006806d0e0200ac0b48589055e004c00e8075016e0d8401382170afa164c1c0818f01d2019c02589e9033202ec0cb8127024a1aec505812d0822172c47384a4825b097c7f083fb17e620dc0964197898a03ac0cb89b7140e43344cf419789fe0f8441182d91b1e065a0ccc4c5035d03a60c783271ca203a40f186c082b703e4006806d011a004c05b8361004e131454689be8257174c32c821b0e0a3df45ce8a75257e308435084a1045e172a07cc01313f50166818806c80a316144fc401381f20d540ad805100b201b4006801302560bfc4fe857f13ee1eec0e6830326720c8c15c40f980b201b40068051002604ac2c2857f13ee27e436688a11b1e0bfc4fe889f19ba180c5d487b10b2a1eec25f88d501f20b8c1728199073a0c3424085bb07a600ba0ccc6cd114a1cac4798f91034a06ac0a3c3f3093103e60288361004e0164036800d0d9a228c39688a11b1e227c66e87b5002604ac17f89fd09f22354135857f028e27dc301879917521344269848105e61d743f485bb0632108c63b80f882b7014402c806d001a004c09582ff13fa23541b08027136a0b645fe836d0c52227c44c88a3114a1ed466e87d70e5a1cac2c289f904d6051c0ad84d30761056e0ad8199185e06b425a84af044106660cc80cc82b706ac0ad8577079e14ac257867d09a20bcc2dc41998e9e2a742274171936a2eac49d805b1c7e03340a8d22501f1051e0b8839d11e504ae02c806d001a01441b084bb025633f44da412b80a20d8425d805900da04ac1aa86cd113e2fcc006858528b104ae028805900da00341b084bb13e632944c183230b1a0c1404ac58b01a1004e02c806d001a014446a8361004e0cbc0468ba117f622b44558bf3169220343668bfd06aa0dbc1b889b5002612ec2c689f30a5614a4229813108ce260c1a6897507120c8c1de876b081e0c140bd80d102720f4407a8445091e1412009c05900da0034028808d17f622ac5a48bfd136a1b341aa88b10e5a02542bf80131c6a24c2009c05106c2004c15c409580da00345fe89b50e1627f4683898318ee277a02cc05106c204ac04a808d00b202dc00e81470dc20a6c5fd88ad0f6a009c2c286d505b21e642628cb118a1051e028812b012a02342c680b7003a0d541c081470b1616140cc815117f50666b0881b282a322ac40688ad06c2009c0cc8131209605444da41b38a364bfa0ccc7b501d202e4075839f04ee0f0c5d5414786aa01440958095011a02dc00e8bfb06c222b44598d730e560bb41cf83c7058e265c5b78a8c812b1c043c28095037e1bea095c051016e0074095829b10521c040468bfb06c2) (ReplayFast.packedGroup 6 0xee428d81010bbe18b4033853113ee4114301912f0c82318c2bb803b83561a6a002c57f0026042c046803100762e2c0138bfb115a22ac4578bf319ba20346c780ff003a019c0968eb109a2134c2628c0f175e314446a863f097e33246b18f3b0ada0014031852c825b503453b94e881ff00c45c5832300da2b54006851b0a3a0aea01dc0130216023401d8f7b00d900ee009884d0062023400e80670dd222b4a8488b0806300ec00e859f0076007433580310076004c08580ff1a0e1c040468a65116204ae3968585297103fe2c280ff13d20fc44c640ff8076004c08580ff0e0202345d38168806300c42c28a0a807700c4009810b00da003401d89f30e9a04b450687b7106a2d24397857d140d00ee0ac85d70096173c095806d001a004c0a4812f00ce27dc301803a829305642eb814882b301b4006801302160ee40ac83211686056e178898282b30ee40a4c12b01fb01b4009810b085a12ac3138b5c81b301b4006801302160e4c07e40318026042c0a4803100da003415389fd16ba2b9c451403189f2052406c80310b9e14840ac403189f2052400e80310976004c085815b04c10566361857102b1056e27c814901b2004c0858031004e14848ac93ed02d220dc41a883f1ae62fcc406872b25ea412c3f9841507f60ccc4cd40d981b215f45e3801d00ce05242c2807513f627a425b8c4b1dda268a06cc14909f200c425d801302161c04758808c8063052400380d902b6019c04680130216305c4558b49006201b400686c90afa22a20adc007011a004c0858c17115a1ed427c8149000e0234009810b1d9a56720acc08d09f2004c085832314a23b346864149825a0524003808d00261d3427c810b182e22b445887b50e5a0d8c6768cda829316143a68e5b004e043c4138d09002638cc085412d803a04ae153806c8253018428b8ad4824f004c5754121800e009c2658013021600740368f9b275102d665c80b4820f004c17340f993ce02cc51889a50026042c1c987250bc6288c07c87cf0f5252fc1dc8cb9131503e6163801302163f6c80b89bd0772262a059c04b0026042c00e806d001a02cc07c89f9134a145c588808d05c24a440c28dc5137a24844c540f9803a01b407c8101801a004c08594a7133902ce00e806d001a004c08580b3133a529c4fc40b3803a01b40258013021602cc490842701f313e40158064816713e400980b3137a00ac90240b38026042c0598b4b168102ce009810b003a01b47cd88ab09f21aa41938c1703b600ac38281b4814b004c08582e121fe3b24220901280cb0234009810b07523d945a4801d00da004c0904059930a004c76e810a8057029402b80a50afe02940328a0d13c200ac4cf88d90026042c0038027140e02cca06870100da090c301837511424b6402c83f91b1e04d409986410fda318a059ca07141a004c085839313c2001c4c280b300da1c0444b80e986aa20ea059c6030201019628b806501d20ab42bf810d09d6243405940e9a33e23da052c02b141602944f440b78a2e2d0478890e1064202dc2ee8ab5016502960528061134d02de28b84f122a218d415640a5814a01b403a89a7016e004c085839300da145c9ad85d5233e02cc4df8fe30f2102de009810b0f1622844528d8f0e5631946e286ea814b145c6c085df134d0226009870107d100ae10e8013021600ac02b8065141a3a6c16783550e02225a032c57f00ae178c5a188f7021a243419340578026302438286530336474c2bf86f90a2e05fc15882ab262a57b44968e2a805700ac036801d1472007410e80750026042caab88cb13d100ae505802b0a2e004c085949b06ba1ecc74d8d570dd62c44113402b802616c4085401783861d0a009c02b0026005c1b080e90112003403680b70536019402b8601137e1b6c16c87011279015e0098089001a01b400e807500ae00ac5058cd113d1022607c8017824e004c02b8591014a0074036822700ca03a41ec801708360224440808c811300740368007004e132c36485011131005e05280e907b20074036801300ae164411380170d52041c0ed80070112009a083c0a507b2336a074c02b014a0074036801300ae164411380171aba0992052c0130056282c02b8591002603a410a80a5020e01d40328c3913d1029601580a4820f015c2c8801326b602dc4df82d901d20854013807500ca00ac505831113d103a6009807500ca015c2c8802b01d24d6c15b80b7004e282c4df84cb020d03a60098075147201940099693134d019600b8013145d015e00b80b50d52015c0ed8007004e00ac00980e9003a01b40328a07044e27946ab881f1b2d0196074801d00da1aa402b81db00ca001c0138017162214740248127099614f440f8b49025234f45fe83ba82531c142ec8f7d00561e8c0098895094a160c0d041278056056a074c02b0026282c354805703b6001c013844d0dd6361c00989e880cb1aa402b81db0056005c00980b500ca03e4006806d016e1fbc1c880e911c2281c986874081d3003403680b70056001c00980170fde0e445dc870100ea2b6c0748013134d01960098064816b1c9451140578056004c505805700da02d400982b70136009a05ac0b7024d015e5fd88ab1692015c5fe812680af015c05a40db92b6282202bc0131b9e28940f8898c8057004c02b82ff011a00ac00e806d044e)) (q (ReplayFast.packedGroup 6 0x373c4c14061811a004c085884d003a13e400291f9001a524c4da8f9b26aa1ecc3e688ab1aaa05c202bc01d0b0a015c5e180d880af001c00e8019000a004c19f801f8e0217b200ec4f90032007c2d9802b003a018438580b6803b004c085801f09f216cc015801c803f004c08583930a2e007c05280f9008a015a052c57d003f001400f89bd0b0a00144df401f814a007c62680f8803f004c08583570726145c26b800523f21aa4030806d1f361f347b28f171276076c00380270d9a18a444f8899003e02ec3d487bd098613cc0868be3081609bc09b83d1107a288a052c0190026042c10e80f9014a019c375810d035a0f72052c01302160d5c1c980191fb61f3c3d489050b3e297a03bc357072630dc43087b303562e444078f0b09a620f2039c00700ca01b40028701020e1804009810b23f2006459f81c900e6265c04f93e880e70d5c74d88c5133a268c5b790330f32203c17483f50f8221bc3d9884f17521e82032c01302160e4c00c8005001a27f44da81cf1339015e00289bd0026042c9a687cd1f3601b403080f88097001400c89b7000e0294013403187323b7a00ec00500e5006600c806518420074036800d000a004c0858031136a3e6c47d87b30f9a03644388e63064a087c4ce4031803a01b400c85d300ca1c1478886990b0a001c01380050026524c0858abb0afa01dc367889f114a03cc4944019803a01b400c8031011a012c1ec80050026042c68e8258809700c401bc005024d00c600c801d00da0014009810b000e009c01885170a3a2aec01b802b0996106c09086a6806300740368007004e0064002801329262c446c085df0166015c11386cf113e1ed464b84cb2025006600e806d001a0014009810b0d5226d45ae889f0f523dec0ed80d90026042c00e806d1f36207c00d800d0032146c15d40198e0a0074036800d0026042c5888eef270627da002c013021600c400c8005003a01b4025800d003627e44ef8b5d004e227c5f98d9713e638d405940058062012c00d80050032019c009810b01b60ee45ff8903001a01b43808b250119036e025800505de00144f4803101b6178c025801900ce03fc07e8d070e023b9404640ff803200c40e48253011903f60258031003600640338903000a107206dc5dd0032019c06d8005009602d403a8013021603f4046828314c903f6018804b0036006403380050e020724683841d1205036e00289e8816b01d4036935b001a40c44ef404b8316006600280310026042c00c83210096036c03a80b501fa03fc030806d067a31d43c540ff800a036c05a8019042a27ec01389e901fe050c5eb8b6a81ff33b441b8d73078103f6094806281b70064009810b003a201c0368f7b011902d600c804912c9012e0028031016a01b400e8089009502d60188019009234f40028013021600341138037016a27cc0158fe5011902d6009810b006200dc0028019009234f41138abb08361b1c170839306ba212c4458673099601660038026806f262c4258a08803300c401b80b3016a001c06d8031003201b4009810b016a001c02c802b15e6110c29e40b580320014009808d2986393a01bc01900da0014009810b00ea00dc04680b5109a0b841159291040a37144bd40b5800a00c45174037806202d400c806d0062003400289fb00da001c0138013021600ac27c8abb1b0e2faa00cc0050062006404480f9003a01d401b892f10d627a47948a38806f00744bd899b07e226a200ccc67000b15fc0188005006e006c009810b004e0b8431b80fd01b2007400c801302160e4c262801d05c20c5c07c87990f9e20dc07f93e9135103fe94c8c77133503f601b80050062006c06c801d0026042c17080270d5227e446a898313fa277ca8b8393035a21ec0ed8701107631dc2bf835506b20d6c41b8839106627dc36e87b10f6a363c3ba86011c6639b413584d3030635242ca80ef028d018e00d8027011a004c0858063289622b44588d730e5a05a45b5406393fa545c7474059801a004c0ad810a806f001401b857f0b1a2c840864037806e137c380801d000a012e009810b011a00c44268cdb0dd222b445887b50e5a0d8c2d3863f206e1eda01bc059009600140318057006e01b400380270062004c08580b515762fac6c3802a816b26944f38a31016a262a052cd870ce206b4375403780da001c013801300623064403803680c701640258005006202340318c190d220b4a02cc04b000a00c45a08321016603f2025c0050062012c38580a500b204a4059405980960234036800500b2004c085806d00960234018800517f622c439688ab0f7e2d2445687b507322aec17087291dfe408413688c10796169c5f9841b206e140c324864b01ee1262031c031000a02340098062814b02340098031064202cc031c84d06520292025c705000a15fc0368013021642e41ae88a31a561cb40d681690dd500de85c889f11462fcc39681690e7228c46cb89ea800b004c1918005006e04bc619851d01be07c47d28701009608e4185932d12cd00de00280630e02341c00384bb0afe00c400e80670026042c01381c9006e361c46880ff19f2108420f8e9505c2213c1f082fb0b7103fe0028701003a341c03380130c7a2a6409d8c7e80c7004c0858007004e00c4036800d13f223544ef8b5d113e228445187b117e6363c3968d9713e6) (q (ReplayFast.packedGroup 6 0x34c424386af11ea284451a837b0a2501d65088b9511b501b60028e2b0c361804032857f0cf2291c51486c9113e22943d4872b00ea055c0038027011201b203bc00509a2134c26286a511e2546c03b4089800a134426984c50d4a23c41aa917100ef270c32d91b3107a07540ee81ad0e422f0203ac00500ca291c300861b1c5647c416c89c322e201b2039c20113fd01b62c682d080cf05fc3798e1680cb186463987031556019430c83790ca6001c0bb8387050e0a04131858b17a6498a032c6190e060de432992fd0dba44cc84d86f908ea4882031c43f0a59018600992e480af1834056404f8f1e13947ca88c68097106c27b4045800a283c4f687ad138500fe601882c806f00140038027141e132c2944031800e009c8258a008057001423e401f800a128a00dc005148e36545084019800a28ea009d2e308fe00f48cd92db22e2492a006ca4b001a29144ca81db002628b400c89c705b200744448b91003602ec06e823705f20bdc5c389af039a0d543708b31036e28fa00ec6af03b5006e4ca915507c6292c4ca8fe922aa1534009840a8033004c97292e306fa00f406f85450a9a2cc42a7896320d207dc5da80150815004e009837d0c5d004e0ed8519138e0b6435788891722006405d8fd70025006628c8fe922aa10140aa8d92802703745aa86e109d6025a006c0050cf22a12004c2e12131001600e801b0d5200240ed8031000a042400f806d001a27cc137802b141100160188019000a006c009810b0d5200240ed800712de00dc1ab8393130a38fc3e9872d009d00c600980310d5200240ed8007004e132c0028c968063004c08586a90012076c01b8357003a1f3c44f8c2d0d9a01b438080310b0a2f1c2f340318d5200240ed8013006e042c1ab8007004e0064002801b12de227c366806d0e0203944b98c5f0c7a0e4c3e78fcd003e132c1e382c10f823efc09b846f23f200c4460824f101e213c4a340318d5200240ed8013006e042c1ab8007004e001400d889f0d9a01b438080e512e6317c31e83930f9e3f3400f84cb003a47e4a06804519f2203c1f084211502244a00fc01b130a001400d8013000e009c00e91f90e025034738810713c227cc503860120dd0026009810b0726453400d80190062283401b8005002647e43da910102163b24075801f06ae1ea464781d503ba0e4c17b805b017609543f8801d182e1ebc4598ac1064a1cac237893b185a00247f5865d033e1d6c09289e107e600fa018c0370026042c1c9801906ae305c459872b0f52095400f8c8f03ba1ed47c2800523f2440400480310dd624ec32e8e8e803f007c00c80370026042c1ab8393003a087400d800523f2281c51388e1182e294467388ad115622cc07b80f517e61efc3958339001206f44f2822d0c7e40da00fc0130216305c4568037000a004c8fc87b5220207ec3d4801f02160d5c1c9801d0036305c3d788b300961cac45f401f806e004c08583570726007410e800523f21aa460b8a51115a22ac4598a8101ee03d467387bf1f361cac004833900da06f43e1802709962fcc00f404b8bba004c0858325047e07346474037800a006c009810b0726007401b89bb009602344aa8259115a467c5f989b507163dd2025c005003626dc00e801323f2001c54a919f1ce226d4380842a806f001400c89c1003626dc009810b072600748fc86a9006e076c0038a95136612dc77689b504de012c4de4037800a00644e080131676577200ec01d006d007e42e822c803b007400289190032001400d80130216001c4b78357003e23fc626801c803f0074009810b000e0064002801b12de04ac3e9401d803a0064002801b0026042c003896f137a0e4c4d28fdb0e4a2e5a00ec019000a006c009810b000e25bc01385b3003a01b48f682cf29263e6c6c387cd0a6900762d980130216001c0138019000a006c4b7801f09ae47e4380801d0112039444b897306aa05ec62f90fd0c7a0e4c74d899f13462314265881d00ee203c17480f5109e082c01a8942803f015c00f803680af0194036857d006e001c00c800500261c0408385850a3d011600c81c8803f0294039801d803615fc044401b8036011400e85dd067e0e3406c401b808a007400f85b3003600140098019021615fc03a805713fa26a445b892f1021015e2d98b16808b007c2d98019000a0114030870100ae36d42f183270a3615c202bc061008a015c00280130216007400f85b30036009c00c80c680c3004c085801d09f20014036800d29261b341c989b5113e229431487b50e5611bc0b840578e024382022c0130216007400f85b30036009c00291f900320234031806717f618fc45688ab0f621ed466e87bf1e1616e43cc85b7181e2ebc04f8419177a1e8200fc01d0032001400f801b13f203e40f980270a3601145be401f803a006402b80610a36019c01b801f0b9e15c4052401f8b0a007a052c06500d9007e003801d00320014009801f0169018600280570476007400991f90032042c1c986890ab21f3c3d4857d0449015e009810b000a007402b808d00c201b45e18019294a029419f8fb7016623244d980c512f902ce009810b000a47e400e8057011a2134030806d1786029419f8fb706ae3d8c20a8b37016622b445588b30f521efc53c872b05ee3d1c80a8fbf067203040be40b38026042c00c83aa814b) (ReplayFast.packedGroup 6 0xf44f683551ada365a026c005000e009c01f84d7009a291c5148a0f1356001447880770b1a028203bc4cb00fa295c03f83890ed601dc20f88db103e2fcc5a4880d106e2d74295910f027101de1f287e109961c7c27e81ff01f60ffc03b859923122b4a03fc37102f101f63068d570dda20d47bf40778e3e0f9405787e10ae60ffc1598836809b1aac4448b8917b222443968887167a223c5518b5b101a001c013803f009a28ac50889ad0aea132c46d8ad1021e443c2b981ab0a5214ac20f80ab08c61c62026c005000e2d3c1aa804d0b1a02042f4404d81be395483485ff0b1a0e540fa844b11d6436201fc0051466239451a8a2314121acc02b8d308063353401e40138b0a01b4032865300fe004c044803100ee01342c581e9131628d435781ad169e22441aa872d286a0c14184857b0466185a018c65300da01f4144801300ca00c42c5809680632a7c52980110dfe458c098808b007e00c204bc0050b1a159404b84950a1e1454b088524812f001c032855100fe01f404495a30ca601b42c6857f012e01ac06a9171258e0c14a1a82330d39025e225937f0909013603e80890ca6163454f857f0b1607a404b804d09ea102c805931508f2096c0bf8011016e1bfa026c07d0afe194c036858d0112162c0f48065012e004c03b86ad11122e245ec807f2b462a7c00386e30a66240437f80110722121c026847508f60b2c05bc4a70692142a026c6ad11261cac448872d110e29c44478aa311122d245c480a10cf245c403592c7060a50d40ab8141039a08cc05c869d01d612a418d820b041a02d42cc804d031a029c63c404d8d9a1b241b7860d009a0f9443384fd0c9e383205acd430af5025e4bc93b709e5022603e832f002601fc10e858500ca15fc00380270cf202245958b49012e2ff44de409796921b243668b491712001c01386e306da4da41b8836f1192183402683e510ce025c171802f120e231c4d940978d5a221c538888f1546203c1358721011b082c6648add0922193a044c8f5145628d44e282d90d5a2224443889317122e44406880f1e1629c4395926709a609ac044836b012e1fec233846d0b320754390876f0f3e0b24046408989a6131416c8b3503aa1c843cf8299035606b441e407d80261614032857f000e009c03e91f927c623d44ed8a2b146a54344e283570d5a2cd4444888703aa1efc4078a710e420ce4135928c80fb02d42bf80650b0a01fc0098679000e009c357888917122d247828bd911261cac4438a71043a276ca8682e1062a203c135820b098a1c84500879f00ee02242fa807d0ba102d62bf8013000e009c357888917122d245ec88910e5a2d7405a89cb193a246a05ac0130d5e22245a48b5d00ee32cc4bf40778afe0a8a009c00500fe0874032857f000e009c33c8a471452004c039d51b168e1f34002951b0d9a227c3d489c311e20b6468f879903aa077403b872103562f02009c005000e0194523857f1452194c013801313b22d741ae889f113222946b987bd0e5627b454989ff02ca0e4c6e28339016e2642009c0050ca601942bf806d148e001c144808b0b1a1bfc529839105d628a4478807f043a009c33c80130d9a1b24854835506e218341f2875300e6135c2c581e9007a02d42b080a1132220dc2ff80cf035a1d8c1a480e3022101ce00288f107ca121c4ff84c500e602bc2b987f5106d01cea7693c905c6241a009c005000e009c44f88a31ae61cb4009835500e602d6002803d2b49004e002889f1ae623cc0d68991063e27b454989ff2336004c85385190601022e003802702fe019c12d916306aa17fc09886cd087e124c296407f800a01b40328653000e009c03f808b016a096c1a585ff06aa10fc8b181310a5a20b44018b7f11461ab43668a46816b01fc2c280650afe00141498a73016a366c3568d31119a27444e989991122183c102872d15ba2d8c248843c816b0014b1289d88117001403f808b00da194c2c2857f000e0ecc15593ab0b16116c23885e50d3901fe05a80c70b0a01fa063c0050b0a01b42bf8653093612542f285ff0d3a09f453740b5800a194c0bf86ff07221614032857f0b1a1454075858b263258442f4823b1b6e548a052cb91293e053a036c58500da18040328007004e029405a8d3113b62844062c4cb052902d60028a47141e059426591f0814b00140368e2b02ae1804032857f0ca6001c0138679014a02d45238a2913b21b241ae889f113222943d487bd0e5605944a88393098a01dc19c89ff016f4b8c1249314816b04240ab8007004e34c447a89db145602d414a86ab09de135c26984d111120fac1708b9125c627141ab883c816b276c50080b3898a0a52052c06d0c0201942bf8089800a001c0138089004a54346ab8cb30f9a37144ec408981121abc444888711262d24538872b0d922f444ed8a2b146a17d455c818d04160b84616809f18f102260028a4713b206244c8406d8c0201b46988088813f203c7858a9109a6139487740978d5a22245c485950b2e224c395888714e2203416c90fb03aa0774407826b09a61c843b7879f07ca0b24232808d986a04e42964089800a022414486931c5601b430d860100ca15fc2c6858b0b0a17cc168814106a645c40b9925d2d5a10a405c961128d502260368e2b0c02019400380270b1a162c2c285f305a205041a9839114a6))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac2c581e9061103ee038812304ae18ac00885610bfd03a6031801901f607f41c9807701aa02b4074817dabb61b8407085a509e903ee1be8bc92bb6188412880e101c64b1c0f282d080c7006426f92dd0c32076c07c820301be05f40a78b310dae29dc5fd80dd115a22ac3da880d00c607f42c280fa80c7095c03488510262018c931417d81be2f243708fe9020207f41aa80a1182e294445688ab116222cc07a87b517e61efc396872b062a378419c83c9078e06f40d58269036a05f2101d2dd0403076c0ffcdcf00ed07ee3e880191f7204be097837d05160fb20fbc65524c507d636f81f3970e03620f8c38314b507b63208aee83c7016c06641df967a29c40f6417380d62cc427881730dc1050e0a1812482df11d40b741cf8bb618ea0a6c58b0b1a05320e4c58b029a0d420e3ccc90b7216dc1068668838b401471141c3800e00620ddc0c7015a42fc06a41b780060492020c041045106d605680db01423fbc77f87448367053401341af81be011c8aa41a7960a23f4009401786a225d400b4141828e050400841178752045c5fd41a1832a054a0cfc125283e009a0cdcc950111000606d8089151a000449d872107c906660d581a50be1065e40687bf1f9604cc109418f88ba1aca0c5c1ad131d01be4df858500dd055e21280cb0eb21faa037c197031e1a944df800713823bac4dd80890d5a224c395888f1b1e22244068b151712062c36389bd119201640cc819b18f20a5c2ca868707d612a42348093079a0f3c61d839106620d544d8873b253e0d2c1a6815702c601ac0378a6b1a7612142a689b4812711a40d28499012614a20cdc199031e26fc00389c11dd626ec04486ad11261cac4478aa3111220340c586c7137a232402c86050c0e066c0d583cb08721f1c0d281ab0d4a126473d921306ed066e4df800713823bac4dd86070c0a18040c780890d5a224c3958889162a062c36388c9079a0f3c1c8833106aa26c439d929f02c61b8469d8b31136906660c789bf000e270477589bb11920664302867f00761d5c0444199858e0b0416280890d5a22443968c790376077c3bb910f089d02fe35688910e5a223c551808f18220fd4887842303321fac3f280bf08921a5c14b4197937e001c4e080890d5a22443968a9c831f26fc00389c101121ab4448872d110e29c44478afb1b1e26f40c78197033626ca0ccc1990845066e46482cd030906663f387eb0bf608242244197937e001c4e08eeb1376022435688910e5a223c5518afb1b1e26f446485b7034e19044d98be1096606940d587ed089e1a5c631418f80b23bac04489bf000e27044dd86ad1112203c26589b7098a26d44de88910e5a223c55188c901d6063c20885bb0626027a0c7cae510b5027e3568889101e134c2628f0b11261cac448872d110e29c45c48315041613943ee809f0b2e1664302869707fe06ac5f0409f862a082c7c8809e83173bac04489bb137e001c0c4c9c11a9e27120c2c4b70d0a062420c8184831312dc1398ef5087610dc7f993bc830b12dc2bc8eff0075060e903801082f3001c4df400185ba00020bbc5270aad05c62938552802b149c00a416f8a4e117a0b4c52708b5054e293815282cb149c2b440278a7e009a0afc53b004d05360a6802682b7150c01341598a8e009a0aac54b004d052e0a58026829f151401341498a92009a0a3c55f004d050e22b80268283156c013413f88b2009a001c451004d000600080028277081c58d407580ea031a09cc4c507b503de07b8488825f1f440af412d88d23212095c47b0c8d04a6011890a80430084483406980d207da037c25d00dd049e5f480da824b14e401341218a82009a055d1f903fa022460b835704ee339c45588b30f7e1cac072833912760f1c0558269037a05f208bc3572861001600283a6821b001409f410b800a2542083c0050bd10406002816481ff00142e140fd800a173207dc0052c4503e6002955e81e70014a8d40e7800a54fa072c0052731038e002832c81bb00144d540db800a23c206cc0050e19035e002832a81ab001452040cf800a1c22063c005148d02de002870e815b00144f640a5800a148a050c005141d022e00289fe811300144e14077800a2642039c005146501b600285e080cb0014514404d800a179201fc005148e001c0ed8bfb000a27fc03f88f10cf222ac4588b490e5a2ff436486cd193a15cc1b7846b0c22045c2c880e68027355423b844e800f15fc0328585002600fc02686e310c6001c013807300da02b451a4073804623544b488d880db01b44f9808913ed01b6659805792362caa026c005145228cc50789ff151627b201fc58b000a004c032857f009a00fcad58007004e1aac444889117122034052872d17b20cbc2c680a100ae28ac5088e010aea132c294852b0b3206ac06b405791122d2436486cd17fa4da402b89b6807f001410e804d000e009c2bf80650cf200fc5238073145100fe3558887167a013400380270afe01942c28013007e02b45e789b71b2e26ca026c007004e15fc0328585002600fc03686530cf2013403b808b007a0d545a780ada64e01d2045c007004e194c032857f00da004c2c2803f0cf2013403b808b29ed025e222852e8117022c65989848117132c65988c113120226355807d010322240568d5680ef00145238a0f00ee11344c84077800a) (ReplayFast.packedGroup 6 0x22245c48bd911221cb44478aa315f6363c51c92eb013612dc517818503da190c08ac1990af50296000927f002a1ab44448b89004a2f64448872d111e2a8c037811513d6279c97584bf01490456356888917122f6408a86ad11122e2497588910e5a223c551812503da12fc04d819917c1049635688910e5a31dc4c541158d5a2244396818b0ae902d64f28a27096e02d2069c6af11122e2497588910e5a221c53882d904d602962ba8573153a12d40cc40a385b201ba022c001002a01bc02280ad00b2028426582d9077e49fc67680d48137181462e4045800249fc022804f93ca33ec5134045802a000493f86ad11122e24037802517b21ab4448872d110e29c44478aa311122e2402289e1141a282477f8be125d60b640f6826b0331011602c84cb05b22952012c00124fe16141614001802a01140008025138e076c43c89dd145a030c00e888911222e443968c2b03ae013ca394025800201140128ccf09ae005427c81fd073202241ab8bfb02a63f6445688ab116609dc3da81970e56028c0f1846f02a1013e0a78fe91e06402c0cf4025802a01140a7800123f22134667808903fa0d5c60b8ac1115a01dc3d48e131fd1000602286c70002003465981da8003011400a802501a6333c03281ff0a32042404488bd01b2186407c8bfb05b222ac0008461250a05cc12b8f0d180203740e68174800302245fd88b30e560b6445687a9202a135c0004025808a00540a78025028e05040278a3f008a00540a78025028e0504069804f829e22f412d80d903ee18640019286804b00940af81250a323f04ae44045802a013c022809b014a271c0ed887913ba28b435783571112075c8dc40a58136011400a80a50112028476281fc814b01140b7409b814a026c51f40a5829e011402780150c321b8457e918d09ea13b40cf80a5027e045204dc01928320116022814f01f6026c0ed89f114261abc4438b3d025d026e0a7801502ca022404d80a082cb2cc41bf8b290dd20e442b740d3999e0062022c04f002a03ec30c86e1250a0e0401380d30b0a011403941538336332c3d240d3804e05943578887167a034c4f88a13025f365c28440d38d5e221c58286e90dca0e4431e858d0b16034c27884f5014a402c23c93150b0a096c1a384310172129c0c140d38b1a034c052816d1f82330482484ed033a402c23c93150b0a096c2188340804f000c0a6802681f700646678a3e809f03ec061804f02de030a07dc0d9117a4c92062c6af010f221c582806397f6030a027c0ad01aa08640fe403b89ea402c0134025a01a049200ac063002a00ec96e837d004a0e4c062402580c600541aa837d21361534097802500764b7497286b311261cac4438a7111121efc5c4805908c20f1c1e4808711b227845038a0d139a14dc0d58e6d1c320b1419d8339071204dc0274087802a0d54031909b0a9a04bc012803b25ba1acc449872b07920f1c1be8087110e2cf402c84610356069446d80fb1da20b0416281530f3a105c4f2415380b24b943598887167a132c4448b8901be039c1f5849f0b0a466446940fb8b0a4cc2062c9d719f62722043d2e51416275406280588077005484d854d004a018c972838306fa213401d84df01b205a4310854d000604940138087032a1954648403b802a0df442680fb00c5009600a837d02a64b740318355213605f401d818f004a1acc448872d072606c201dc46103261acc5e888930e56223c55183c7079206b401d898103da16144c5404f837a013a0c9d0f7131d063e1c989d682df2134583415380c600541be83550d5e221c582884d17f643dc4ca4123821e03ac05c813117b9027e1c9809e82332bdc2ce40fb960e28fa070c6e9018500d60fa8bc8802b018c070801525ba046459880fb0d662244396888714e2037c0f8858502a6038459880fb1caa09fc0e680150232161403187d10c4615340da86b311221cb44438a71111e2a8c444880d01be07c4133814f00e24a7c09180690c5600441c881310bfe121c21f91ad18f22be4011816f062a00d421e416f8d4a14ba00ac0e11662046426f87d10a9a153c0a7806301b203ec06f801502de2424971416f909a05a63598887160a1ba450980c513b9005694f825700d22ed4997801502d207da07dc0e102de1f4407d8b3082df243408cc0e10fa215340c78119231a4b8a08cc0e10fa2068c96e818f01be2cc40f8854d0982153c0a780630d6622244478887112220346c78a71167a1cb40b781530b12037c96e8119214d054ea838b12823346342c38119017204c40d0815303261bfc31e8bdd078905be0348ae3247a294c1da86f10de600540b784a708220cd20c7c1a325ba063c03141a381c22cc4031817d01be1acc4438b0528f22b8c1c8931e81f70c240f380fa82fb018c083c6af0346224207dc30903d6041a070c17d01c103a64f28a071b2e288a070c0e125ba018c07492e5031d03a637085a501cd038603189350dbe1b8430080e107d6333c2778a2c81c313d407081f280c7018c00c84df03f6036407480fb16621534369805901aa02b40da80a11b0e07a62c28072836b4b8c28c900b08160f7ca2186b681f7037c06a8fe9014202b402c84f50b0a0fac0398d97053a3632074c0630032137c06c80e916621b5c369805900ee035422680a101f607f41c980ad18ee20fc395929901ba)) (q (ReplayFast.packedGroup 6 0x1cb42958c9d02622d9c4ba83bd02f622b43da8d731156131409c84dd014a016c08e40218042213458389dc8043002c00280fb0c3200041be8bc9199e280c2628cb3183e265405d85ef270e41a41a8885102d60b2c0b8400b81f615fc00580650002022c0ed80f90066022416c802103fa0d5c3748117115a22ac45987a90f7e1cac68f8f47202a378402f94ca804303ec06b80fb000a18640a692850ef6026c0108b7504b60722010d285069e095c01086e08137053494291bf013500ce00581db000a03ec06881fd019a01cc08080f90002022c06d86e91d6222b445588b11166131c26487b50f7e1cb439588711d9209ac7f6820b09fa1dbc3c980331e7e0cdc12540d78292009a04dc09b02be00860aa806a801703ec002867900021b1c66788f9140628b43578889110e224c58a8a710e56033451b80d7109a27740c688712936082c072800b01b239d401040e583560d6c1e44021804203863fd8c7881b31a343b2885918f22be41fe861281af1abc448872d11122e4458a8b8911f219e436380d1138e0b6405a926700be1e9c3fd846b0ae500be3528413005d034630c814d06fa2f241a8815502925602066c58501f502962628b15014902ae40484b8814b203426e86d12095026e0a481b6800b00142bf809b00ca029403188ad01f235cc04d8001011602f404d800501b2030c06680aa814b001404d80c300ca000404580d9014a2fec4568d73017b2a4c056409b800a15fc04d40b5abfe4c2a04dc0c3171e000406180bd016a1ab44448b8917b2221c5828fab1ef2034431f809b1445034606180bd00023eac00286ad110e2c1406c8a2714621cc460b89d7019b20a40aa8149250a38a205ac0bd000a03640618001016a3eac5c740b58d56221c4488b050e5a3d5405a40bd8b0a001205ac6ab111220340528d55182e023c825828f020502c609388c881532d9446c40a5a26605540a4909b1c5100160028018806b3fb47e98388800b1aac06180051e62221a002cb29000a393c06140058afa03640618001000a020c4fd89bf144a1abc4438b05111228e4474809a800b00043008ddd014a0df401a848300d606442c480050b0e0342052c9fb0d5e289406189bf110e2c144448b891472447c04dcb8925d62c544a28d55222629e424c86750d2a4c2a041c37d0db900d61be803480f300044fd4045879a09c41e4402d891602c2012c499089e0f2c34b83fd0b2900560018484801b2e2458a880f2bb22b12004c4c51ce900163ea8bdf20f50006000857f003200042bf800d002a0024037805909ae009401689d513d20d5c16d87950d5a22243df800517222ba4448872d111e2bec6c78a2f030a1eac63b8e5f0ea240fa016c009004a0004016804514721c0c5768d750e0e2cc42a68287097a160434f842f0cc205fc0088083044501160008625147100b600a800900de0034357888917222ba4448872d110e2cf4538802500b2000426b8a3915da35d43128355151e176ca7e90131b2e3fb477f89d30726072a006c0010afe27a40048cfb24fe28e2004c0010d5e3b6c0048001110e2c142bf8e4e8013011401680090cf2009400086c701361abc447888711222a8c53887670e5a333c47c89f1146e00340d68f8d05b209ac0528079073a03bc61b407980f21cd40e340a5817a03b4088409b8afe1abc4438b3d145e282c6cb89e8808b00b400080090c4a053c3709285080e0b640f0402d802a1712012c57d0001002600080c301b215fc31889d507322ca40704005826a0e5a000c02d01360054000806f004a07f41ab806500b2135c1c9800501aa006400480a10b1601143d987cd1c6638fc075807715ca1464543842e808b07f41c9835705b6036c5c48b910f7e203c97582f501ca0754022400980e607f416d804907260d5c06d84cb2306042c55b880f00120a443e587a50416213c07b80f512760bdc2db80cd0ea21eaa002c0150e0630340028afd18e22e64618409b805a01b62c28018808b04cc09b839306ae13443a28105096a3f347fb8c2e805b009400a800100de016426b802d0d5a22244e888e127fa0d5c16d8b910f7e3c2c4078c2b05ee3efc19c84d3026606e465986330eaa57a2020c1850c86026a016c025002a47e4016800100de016426b806d000e1ab4444888f110e22445c48b910f7e2a8c538872d17b2441440784d309a2010402289d304d6272404dc4b7013607b408a406d804a00548fc800100de2954357888917222ba45c8805909a2134c26b88930e5627541ab8c2b05ee07543198755185a06ac054402d8b0a00b2022c35718561e540ea872109ca1e4c3a7829f196640fa016c015004a0004512806f00b2135c35791f914aa1344269888917222ba4449872b13aa52dc1ab802c808322245c88ae911261cac4eb818f2c7e00b649d8e3f020900960008045014a16342c280250a3201040168bd507be159409e402d87c600b2024c4bf154a09aa020c51910350096000927f014a161403680250b1a0354056801500de012403b80d700821724424404180ca01cc05a860118ee20dc3c4812501ba08141638040824b247492e81f903a65ab42c740b596d2165c2d680dc814b0064012c025000249fc35688910e5a0114512812f016900960128015008a000493f806f014a04bc09289e8825f14642c681810a9a46343af41258d5a) (ReplayFast.packedGroup 6 0x271401a801d9aaa010a00dc0010d5a221c582888f15460a845e28b3d11122e445c48679003a355424c8051009e284400d84cd099e00cc2fd40518d5a221c582888f15460a845e28d55089e1e6c24c882511261cac4448b8900a601541b581ab0532184c5b4404f8d5a221c582888f15460a845e28d5509321d44449872b11122e445c484d7009e077493388e31c360b7c7fd8c88809f1ab44438b05111e2a8c1508bc51aaa12641e58c6d09f21ab44438b05178a29c44448ea10d4a0e7c373805d186d01266d4820d021901163068d30804f056c013401d8d5a223c5518887160a22245c48b49006a2b3c00e401b901e41ac16f8001149623d4508801b030e1c42004c0090c06252a014c6ad110e2c144478aa305422224abe8b89169200d4449872b008600a41d1957f048a0112021c2bf09c100d630786cb04ea165a019c00111ea0b740ea8b1f220a0bd42cb859902c6029a010c021005e046c9b2402f80022192016c6af0002221c58286c50dd1008600089c5002f046c698400d8002005c03280c7001a03540458d590159007e0ee9072802f000400b8a0113ee00346a789fc802f005c4dd80010041005e00f800d002e00b200fc001001a007c4448a4311ea00b40198059005d00ce53c8b89098a023c60882310f8a229a017c001001a00b400f888914f2221c5828a4311ea030c88982d91aaa251424c8695101d00b60008188801b0004006803f00310036000840900020034012d5b714550036012801700021abc4478afb11122e4458a8b8911ea27bc42380b50086003200bc6af11122e245de8016804b00040bc89c51192271c4d986af1a620fec8838889110e22440d4860f0c1a2d3c3528b15160a29c439684e31eaa058c1e583af093100865e78a2a803b2f146aa8926802f1ac44448a790d5622245a4837317122b3caba83890d1a295416f8129180a2be2008c0011479002e0a0814302be052c00840099d422702002c4c51c590006000857f0011000600c8005001601644098001277e0022005c00b01460012004c01d000a070c00e80650042001402c8001001601bc06a80730116131406d82d9009200bc0168835221e2a7422780170712009458e8008802f4bac5878016805b022c26282d9005e012406d8b89162a04ec48b92eb1506136c1ab869702521c6c3c7820b17e10086002801d0002002c0378021000a00740e14021811600843d9883510da016404584c505b200b4017c0c906d62c6a016c0d5153a443c16c85b300ca036c37189571e76214c056402180b2019458a80bc803b002c00280010042001c03780590162161400e89f713f2034c4fe4021800a016403c800b00de007616c8812802f07741b48d1e8017008400280590002002c0458065098a005c08094ed0159005e0168005002e001c00580d500ca01cc02c80010116007406e80ad098a2a4c60d8817013900760028017000e002c06a806500b20004045801d00ee1554056402d8b0a005a010c57f002d007618f837d270e0c0c0f28094802f0064005c00b0afe1aac010801d000a005c02c8079098a002c444888711222c54538872d09b613741f580bb0b0600b43818d7515da189438381cf070a426c09585a30b0210bc18380e32c2202e40d08514805b131458a84dd09b62aa451c89d5296e28bc8878a9d10e20b8402d824705e5005e010801d000a016403c84c50016164417586af1112221c4488b1514e22cf439684db07d6005c33c8625039e404c46d857308663afc016812c802f22443968889162a2aa44438b3d14e2005c50589d5066a077c4384021803a01e4005800500b20df46ba808f0d5e02ec44785ef16b607340f78a2f147243744d3401d8afa002a00bc4c5162a137426d8e95139a275c54e8ced1d7e00ca005c00500b2000400b8021002e00140058001003a001402c84c5000e1abc44488910e5a443c017829513ad00be54e84c5162a136c1fa84dd15520024406880f05c200bc3b787fd0da2025a019cd6511b6043c7f680f502ad007600382eb00b223544fe89cb05c2027c0284017800a002c003804f002e00140058059098a441c1be80710c5600743c280670b0a48d437f801107221aac6088889111e221c448802307ea2c545518a710e5a137488784870f0a019c02d89e705e616ec6d7831a803b005c002800b000e016426282eb0d5e2224443889117122c5439684dd017617bc0e68585098a136c1fa84dd1552002459e91070b2e00740198a0d153a02fcb038d6a80672cf42628d6511b615cc7f68ad11f26077c0658b630eaa19ec055401d898a441c5188a09153a181c46d807b0069005e002800b0002001c35588910e5a3c72005c00500b200040058703002e0074010c9d1016627da00ec00500b200044fd84c5220e27a200bd29506fa020c5c393d102d6005a005ca25000a0164355888900f2131474a800500b228e43558889162a01e45548009098a2244396880d13aa023c1be80bb18222a742f783f5002e04c429784450ffa00bc407400581f615fc005800500021b1c00e80210066076c79b808a80670e4c5838a03145a131488389f0803b00740ed808b155a022200ec679199e23e45018a2d138e0074262808f05b2222406480c10276304438d836907fa0382010c00b00020bac01081db011603e40fe84c517f60df445588b1101a))) (q (q (ReplayFast.packedGroup 6 0xc0228005002a1abc698888911222c545a4880d00521cb400e86cd0c12182c01080310212307c0b183e50ea624e4035403193f2581ca164021933a269401c899e802b00cc00d4003804600b400186af110e005400d86af110e2cf4444880d169201c436683550b02029c091802d0d5e22245a486c911221cb44478d8f141a581c1e2401b805a008c3578887002a22443968b3d111220345a48b89008600b4007832f01361b245ee801b0d9a132c0ae877104f214a42338446802b2c1402c8062800701c4011802d001e02a401e80a3014a015c3008079011a0084030800302b6005420181b2804700b40338109001e00c40228ccf0186020c0114045805a016406240339a9a02aa018c031001e01c40239154806300b4033800f1a6201e43568083010d00b60168007002200cc2be8033005a001c01880452a4d00269728008815b39540044047808e0022055c6ef001102a64b58008814f22ec00440a5a3360022034c0690011028e9c38008813b4b1c0044099a5c6002204ac0a30e7502368b88008810b429c004407181be0022035c0a30195015e0f28008809b0c7c0044045801200b402c800f006606bc00381090047008c4fd4033805a001c0088033005900f60049029007900b66678edb005900c6004831f008900b6018802c8093014c04786e88063042403580311a62008c1138057140500c63558889169201240048031009a01c40078b4f06aa3954834834b15e22144997868a806300b40048085063e04240188b4f00460d548538a02806302140188109023e008c02bc58500ad00c6018800880471314011408580d600b6016805280d7047c007814d1a9a0d444ba834d16ea17f409040578d5622245c48bd9110e2c144478aa3169227dc4ef89f921522a846aa807f124d010e04288ec80473044011805680431aac4438b3d01d2010c01086aa80c3002423d847901cd00be0308008801f01ac017800e80d7003c2be806a810b2c0c042406b802e003a024c11b0d91010620f871106be1a3a014cb15003a246c4fe400f8052004c0148055001e016c03b80350d5a222444788911712363c57d8aa30e5a014404a8cb5008100a6995800f27d61ab2010c889169200a4010404583de0262010c02113c900a64438b3d11122d246cb809a8043357c4f5400f801e001c008800f000e523a007c0210026003a010d32b001d007605488d4801f008401486ad1112223c4438b7f17122a8c5828bd9001e01244e989dd133227445e28fb31aaa36f4493400f8d5a22245c48bd9110e29c44478aa3169200740078a37086a26bc72082e1008a40847d98cef15220f2c24883a4801f1ab44448b8917b2221c5388b05111e2a8c0358a23001e268a035c145169201aa00ec6ad11122e245ec8887160a223c55189d313ba26644e88fb3003900860108ec100a500a610e8d9b005101263568887160a012460b8a2c80931ab44448b8917b2221c538888f15462d3c1b283671d8228dc06182e10cf20114024880f07ca10e43908867011900a604e89d3119a27744e88679005101ae74e806a81470bac004408980ce020a035cb4920420eb4270401f807e0062004c009003e15fc00c403782b201aa00fc0091dd600245e780138afe0042006c15902b601aa004c00900ca004c03780a301aa357c44f86030112003426b801f01e641cc0ea801900ce03540f4805900de357c451872d11321f5c3de88a11b1e227c66e87b10c06036c6f68595175202940fe8083006e33b423283d50ff241c2041d1d30f0a294c0df8082814b0b6c8f887210ada0f5a051c0090386004e0048065002601bc079808901aa01bc0ed860314c6227c44c8b05128a2294395827b1142363c3d8918b20ca02b4632864509021e04107811280270024038806d00120194006807300de03cc04480db09ae004c45688ab11661ea43da8b490e560dcc89f8e23088e1d5407c819b1c7e078a009c67903b601bc5e28d550026420c5308911113e22940ee8cdd0e560a84227879b059203e48ad401383b601bc06d860d0c1e18046aa8bc510561b940098199093218f41c480a3038a2294254872b0579028e1b9913f1c460f2a000c0010375027e0008176813b000487c403f800200fa03ac00100e900ae000802a813700041214097800203fa04ac00116b1023e00086c4811700044234083800203f203dc00115e901e6000935a80ef000447a40718002033a037c001018d019e00080b680bf00044c9405d8002280202dc001148501560008a3480a700045254051800227ba027c001142100d60008a2a804b00044d640218002276a00dc10f0aea3a445ee40098002009400080210036002451a8d4f146200ce003811e8013000400d806f00661ab4444888f11222e246c78afb15461cb45ec800914864bac02089ee801300cc356888917122f6400d806f00b21ab44448b491c462e2401a8f9b110e29c44478aa3008a0f9421c879700121a9439081d50416332418a81c1054a0932019c0010036001c35682111111006e0008021003600cc51a80439a9e28c2019c0010042006c356888917122f644438b05111e2a8c5bd80c3178a35545448b4906e6388c493401b8042006c4de8b2b000245a451a401b80020034356888917122d245ec801b1f76292a00dc0010d5a221c582888f154622245a48b890036) (ReplayFast.packedGroup 4 0x89c00a8dab17dd0036113800d00b2001c4768a270c1a005450680810d5500560078013800e0222006c6ad00063334adc40038006004c001802d00b600d43568889111e221c4498b151b1e2d6c5828b3d0e560034012801b00f6373431e848d0042013c02486e3003a008c014805d0ace3e1c00a81d902cd00a6016800300b6003401286ad11261cac01a8887111220344478d8f003601ec6e6848d160a0b1c31e8021009e012402c84cb003a008c7688355079a2d6c05681cd02323d8404940238dc60e6c1ce8650803b000c01686ad11122e244438b0511261cac00680250036016c4478d8f1b9a01ec31e848d0042013c5388aa3006a01dc1028597003a13ec2dd81d1073a0b940204021800600b4007804900ce1e1200ec8b50b2a11a400a401b80060034012802d0d5a224c395888f154600d402d80790c0a181c00a8391011e00ac02a809719dd0056001802d00b60b1c03b800f065e3b448908094801b000c3568889162a00d4022800d00ba2a4c028400d800600340278015008a013401686ad11221cb44478d8f00b601dc0078085011a01d402884611fda16fa00ac02d000601e400680150b0a015200ac0450006013c265804b00a100360018045005e0174262808b1821000e00d857d00050016034800d0075000e01681090046)) (q (ReplayFast.packedGroup 3 0x2404c802f08fe023404f88690139002e0018011003e000c00580188023000c00381fd1ef6076a007c0030031003600180da800f01bc001c0070006041a003c57f001a00442c2800d000e005c3568887167a003c0068010801f0164001805f001e004c00a401780aa016c029808f161500566b2804e800f0034008800d0d5a221c58280070091003600b800c8017009c0a6808d12ea0d440058257006d00366988003001a18243058603131223845118015140e1aac447888711262a8c5828b3d0e56006c02c84cb01e22b4c048841f14aa0b8c172880b0e220b0483a401b8c06288c33c8160802b00343018a230cf2) (q (ReplayFast.packedGroup 2 0xc0ed86790006001c00680a1099601f4526807f00160e84325882b19762084458836f015e3cca005c0070996293403e800b1aae207c41a88ab1b2e443c28385728017001c006860f087a0e240d38832800b000c00f800303b600440ff800300e200140a680188013000c10080030022002c007803f00e2) (ReplayFast.packedGroup 1 0xc00c857f00120014003800300ca180c0004009800a000c06a4005800601b400181c3000600642bf800300120014039800300ca))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465292 : (runProg 6 (evenMask 217) (s2465292,get4 s2465292 0) p2465292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h27 h28 h32 h44 h46 h47 h48 h52 h53 h58 h59 h61 h64 h91 h96 h100 h112 h113 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465292 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z903 27),Z4121,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1716,Z2753⟩,⟨⟨(R u71 Z308 71),Z3840,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1091 70),(R u70 Z1950 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z513,Z3942,Z513,Z513⟩,Z1312,(R (R Z2194 u44 44) u59 59),Z3291⟩,⟨⟨(R u7 Z694 7),(R Z4020 u100 100),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1517,(R u121 (R u113 Z2522 113) 121),Z3501⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3719,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z954,Z4139,Z954,Z954⟩,Z1763,Z2787⟩,⟨⟨Z368,Z3877,Z368,Z368⟩,(R u7 Z1127 7),(R u71 Z2002 71),Z2910⟩,⟨⟨Z568,Z3962,Z568,Z568⟩,Z1416,(R (R Z2271 u100 100) u112 112),Z3328⟩,⟨⟨(R u32 Z745 32),Z4039,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1543 32),(R u113 Z2570 113),Z3548⟩⟩,⟨⟨⟨Z161,Z3775,Z161,Z161⟩,⟨Z1000,Z4162,Z1000,Z1000⟩,Z1853,Z2812⟩,⟨⟨Z431,Z3903,Z431,Z431⟩,(R u32 Z1172 32),(R (R Z2063 u100 100) u112 112),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z612,Z3980,Z612,Z612⟩,(R Z1454 u61 61),(R (R Z2328 u105 105) u125 125),Z3378⟩,⟨⟨(R Z814 u49 49),Z4059,(R Z814 u49 49),(R Z814 u49 49)⟩,(R u32 Z1590 32),(R u113 Z2623 113),Z3593⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3818,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1053 u69 69),Z1905,Z2841⟩,⟨⟨Z466,Z3925,Z466,Z466⟩,(R u57 (R u27 Z1229 27) 57),(R (R Z2142 u46 46) u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4002,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1487,Z2422,Z3433⟩,⟨⟨Z868,(R Z4103 u100 100),Z868,Z868⟩,(R u65 Z1673 65),(R Z2694 u100 100),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,Z4126,Z911,Z911⟩,(R Z1741 u100 100),Z2767⟩,⟨⟨(R u71 Z312 71),Z3859,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1099 70),(R u7 Z1962 7),Z2886⟩,⟨⟨Z527,Z3946,Z527,Z527⟩,(R (R Z1320 u89 89) u122 122),Z2203,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u71 Z714 71),Z4025,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1529 u96 96),(R u121 (R u113 Z2529 113) 121),Z3510⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3733,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z976 u28 28) u52 52),Z4150,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1786,Z2792⟩,⟨⟨(R u1 Z377 1),Z3881,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1142 71),Z2011,Z3052⟩,⟨⟨Z576,Z3968,Z576,Z576⟩,(R (R Z1423 u91 91) u96 96),(R (R (R Z2297 u46 46) u47 47) u61 61),Z3337⟩,⟨⟨(R u48 Z752 48),Z4044,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u27 Z1547 27),(R u113 Z2577 113),Z3566⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3782,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1004,Z4166,Z1004,Z1004⟩,Z1880,Z2823⟩,⟨⟨Z440,Z3907,Z440,Z440⟩,Z1186,(R u57 Z2074 57),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z619,Z3984,Z619,Z619⟩,Z1468,Z2363,Z3385⟩,⟨⟨(R u113 (R u65 Z834 65) 113),(R Z4078 u100 100),(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u113 Z2636 113),Z3613⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3825,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1060 6),(R u6 Z1918 6),Z2849⟩,⟨⟨Z473,(R Z3929 u53 53),Z473,Z473⟩,(R u57 Z1235 57),Z2158,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z667 70),(R Z4006 u53 53),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1492 32),(R Z2429 u112 112),Z3439⟩,⟨⟨Z880,(R (R Z4108 u53 53) u100 100),Z880,Z880⟩,(R u113 (R u65 Z1685 65) 113),(R Z2699 u100 100),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z4130,Z925,Z925⟩,Z1746,(R Z2776 u53 53)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3863,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1105,(R u7 Z1977 7),Z2897⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3952,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u27 Z1336 27),(R (R Z2219 u105 105) u123 123),Z3317⟩,⟨⟨(R u71 Z723 71),Z4029,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,Z2541,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z987,Z4154,Z987,Z987⟩,(R Z1796 u100 100),Z2797⟩,⟨⟨(R u1 Z386 1),Z3885,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1150 71),(R u48 Z2022 48),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z580,Z3972,Z580,Z580⟩,Z1429,Z2304,Z3352⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4049,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u27 Z1553 27),(R Z2593 u122 122),Z3572⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3787,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1034,Z1886,(R Z2832 u53 53)⟩,⟨⟨Z450,(R Z3915 u100 100),Z450,Z450⟩,Z1202,(R u57 Z2081 57),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z628 u69 69),(R Z3992 u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1479 u89 89) u125 125),(R Z2376 u112 112),Z3413⟩,⟨⟨Z849,Z4083,Z849,Z849⟩,Z1640,Z2677,Z3617⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3829,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1071 6),(R u70 Z1935 70),Z2855⟩,⟨⟨Z481,Z3933,Z481,Z481⟩,Z1277,(R (R Z2166 u105 105) u122 122),Z3246⟩,⟨⟨(R u70 Z674 70),Z4010,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1497 32),(R Z2433 u112 112),Z3446⟩,⟨⟨Z889,(R Z4112 u100 100),Z889,Z889⟩,Z1698,(R u113 Z2732 113),Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3713,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z948 u91 91),(R Z4135 u53 53),(R Z948 u91 91),(R Z948 u91 91)⟩,Z1752,Z2781⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3873,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1118 7),(R u71 Z1994 71),Z2906⟩,⟨⟨Z556,Z3958,Z556,Z556⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2253,Z3321⟩,⟨⟨(R u71 Z730 71),Z4034,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1538 32),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3761,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z993,(R Z4158 u53 53),Z993,Z993⟩,(R (R Z1823 u44 44) u52 52),Z2804⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3898,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1156 71),Z2034,Z3097⟩,⟨⟨(R Z601 u5 5),Z3976,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1450 u61 61),(R (R Z2323 u105 105) u125 125),Z3372⟩,⟨⟨(R u1 Z798 1),Z4054,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1582 u91 91) u96 96),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3578⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3810,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1041,Z1895,Z2837⟩,⟨⟨Z457,Z3919,Z457,Z457⟩,(R u57 (R u27 Z1220 27) 57),Z2126,Z3204⟩,⟨⟨(R u6 Z635 6),Z3996,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1483 32),(R Z2381 u112 112),Z3420⟩,⟨⟨Z858,Z4087,Z858,Z858⟩,(R u1 Z1653 1),Z2684,Z3623⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3833,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1077 6),(R u70 Z1944 70),Z2859⟩,⟨⟨Z496,Z3937,Z496,Z496⟩,(R (R Z1293 u28 28) u58 58),Z2170,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z682,Z4014,Z682,Z682⟩,Z1512,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3489⟩,⟨⟨Z896,Z4117,Z896,Z896⟩,Z1705,(R u113 Z2739 113),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3672,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,Z4122,Z905,Z905⟩,Z1724,Z2764⟩,⟨⟨(R u71 Z309 71),Z3841,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1093 70),(R u70 Z1951 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z521 u91 91),Z3943,(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R Z1317 u89 89) u122 122),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3292⟩,⟨⟨(R u7 Z697 7),Z4021,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1525,(R u121 (R u113 Z2523 113) 121),Z3505⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3721,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z957,Z4147,Z957,Z957⟩,Z1768,Z2788⟩,⟨⟨(R u1 Z370 1),Z3878,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1129 7),(R u71 Z2003 71),Z2911⟩,⟨⟨Z569,Z3965,Z569,Z569⟩,Z1417,(R (R Z2274 u100 100) u112 112),Z3331⟩,⟨⟨(R u48 Z746 48),Z4041,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1544 32),(R u113 Z2571 113),Z3550⟩⟩,⟨⟨⟨Z162,Z3776,Z162,Z162⟩,⟨Z1001,Z4163,Z1001,Z1001⟩,Z1857,Z2813⟩,⟨⟨Z433,Z3904,Z433,Z433⟩,(R u32 Z1174 32),(R u57 Z2067 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z613,Z3981,Z613,Z613⟩,Z1456,Z2360,Z3380⟩,⟨⟨(R u65 Z824 65),Z4060,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1595 32),(R u113 Z2624 113),Z3596⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3821,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1055 u69 69),(R u6 Z1909 6),Z2843⟩,⟨⟨Z468,Z3926,Z468,Z468⟩,(R u57 (R u27 Z1231 27) 57),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3211⟩,⟨⟨(R u6 Z650 6),Z4003,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1488,Z2424,Z3434⟩,⟨⟨Z872,(R Z4104 u100 100),Z872,Z872⟩,(R u113 (R u65 Z1676 65) 113),(R Z2696 u100 100),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z913 27),(R Z4127 u53 53),(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1742 u100 100),Z2768⟩,⟨⟨(R u71 Z313 71),Z3860,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),(R u7 Z1965 7),Z2889⟩,⟨⟨Z528,Z3947,Z528,Z528⟩,(R Z1321 u122 122),Z2205,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u71 Z717 71),Z4026,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1530 u96 96),(R u121 (R u113 Z2531 113) 121),Z3512⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3735,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z4151,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1789,Z2793⟩,⟨⟨(R u1 Z379 1),Z3882,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1144 71),(R u48 Z2016 48),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z577,(R Z3969 u53 53),Z577,Z577⟩,(R (R Z1424 u91 91) u96 96),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3339⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4045,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1549,Z2579,Z3568⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3783,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4167,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1881,Z2824⟩,⟨⟨Z442,Z3908,Z442,Z442⟩,Z1190,(R u57 Z2076 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z622,Z3987,Z622,Z622⟩,(R (R Z1476 u89 89) u125 125),Z2365,Z3388⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z4079,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,(R (R u32 Z1611 32) u64 64),(R Z2645 u123 123),Z3614⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3826,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1063 6),(R u6 Z1921 6),Z2850⟩,⟨⟨Z474,(R Z3930 u53 53),Z474,Z474⟩,Z1269,Z2161,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4007,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1493 32),(R Z2430 u112 112),Z3441⟩,⟨⟨Z882,(R Z4109 u100 100),Z882,Z882⟩,Z1693,(R u113 Z2727 113),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z4131,Z928,Z928⟩,Z1748,(R Z2777 u53 53)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3864,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1110,(R u71 Z1988 71),Z2900⟩,⟨⟨(R (R Z551 u28 28) u44 44),(R Z3955 u100 100),(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u27 Z1339 27),(R (R Z2220 u105 105) u123 123),Z3318⟩,⟨⟨(R u71 Z726 71),Z4030,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 (R u27 Z1535 27) 32),Z2560,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3758,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z988,Z4155,Z988,Z988⟩,Z1800,Z2800⟩,⟨⟨(R u65 Z396 65),Z3886,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1152 71),Z2023,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z590,Z3973,Z590,Z590⟩,Z1431,Z2306,Z3353⟩,⟨⟨(R (R Z791 u96 96) u112 112),(R Z4051 u100 100),(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1575,Z2594,Z3574⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3789,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1035,Z1889,Z2834⟩,⟨⟨Z451,(R Z3916 u100 100),Z451,Z451⟩,(R Z1210 u96 96),(R u57 Z2083 57),Z3198⟩,⟨⟨(R Z630 u69 69),Z3993,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1480 u89 89) u125 125),(R Z2377 u112 112),Z3415⟩,⟨⟨Z852,Z4084,Z852,Z852⟩,(R u1 Z1644 1),Z2678,Z3618⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3830,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1073 6),(R u70 Z1938 70),Z2856⟩,⟨⟨(R u27 Z484 27),Z3934,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1286,(R (R Z2167 u105 105) u122 122),Z3247⟩,⟨⟨(R u70 Z676 70),Z4011,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3479⟩,⟨⟨Z892,Z4113,Z892,Z892⟩,Z1699,(R u113 Z2733 113),Z3656⟩⟩⟩,⟨⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨(R Z950 u91 91),Z4136,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1754,Z2782⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3874,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1120 7),(R u71 Z1997 71),Z2907⟩,⟨⟨Z557,Z3959,Z557,Z557⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2259,Z3323⟩,⟨⟨(R u71 Z732 71),(R Z4036 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 (R u27 Z1539 27) 32),(R (R Z2566 u49 49) u58 58),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z995,(R Z4159 u53 53),Z995,Z995⟩,(R (R Z1824 u44 44) u52 52),Z2805⟩,⟨⟨Z421,Z3900,Z421,Z421⟩,Z1158,Z2040,Z3098⟩,⟨⟨(R Z602 u5 5),Z3977,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1451 u61 61),(R (R Z2325 u105 105) u125 125),Z3373⟩,⟨⟨(R u1 Z800 1),Z4056,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1583 u91 91) u96 96),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3579⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3811,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1045,(R Z1900 u69 69),Z2838⟩,⟨⟨Z459,Z3920,Z459,Z459⟩,(R u57 Z1223 57),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3997,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1484 32),Z2419,Z3424⟩,⟨⟨Z860,Z4088,Z860,Z860⟩,(R u1 Z1655 1),Z2686,Z3625⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3835,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1079,(R u70 Z1946 70),Z2862⟩,⟨⟨Z501,Z3938,Z501,Z501⟩,(R Z1294 u58 58),Z2185,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z686,Z4015,Z686,Z686⟩,Z1513,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3491⟩,⟨⟨Z898,(R Z4118 u53 53),Z898,Z898⟩,Z1707,Z2742,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3689,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z907 27),Z4123,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1727,Z2765⟩,⟨⟨(R u71 Z310 71),Z3854,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1095 70),Z1952,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z525 u91 91),Z3944,(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2196 u47 47) u59 59),Z3295⟩,⟨⟨(R u7 Z700 7),Z4022,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1526,(R u121 (R u113 Z2525 113) 121),Z3508⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3722,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z973 u28 28) u52 52),(R Z4148 u53 53),(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1769,Z2790⟩,⟨⟨(R u1 Z373 1),Z3879,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1130 7),(R u71 Z2004 71),(R u57 Z2928 57)⟩,⟨⟨Z574,Z3966,Z574,Z574⟩,Z1421,(R (R Z2275 u100 100) u112 112),Z3333⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4042,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u27 Z1545 27),(R u113 Z2573 113),Z3563⟩⟩,⟨⟨⟨Z163,Z3778,Z163,Z163⟩,⟨Z1002,Z4164,Z1002,Z1002⟩,(R (R Z1875 u5 5) u53 53),Z2814⟩,⟨⟨Z434,Z3905,Z434,Z434⟩,(R u32 Z1178 32),(R u57 Z2070 57),(R Z3104 u122 122)⟩,⟨⟨Z616,Z3982,Z616,Z616⟩,Z1457,Z2361,Z3382⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z4061,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,(R u32 Z1601 32),Z2626,Z3602⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3823,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1056 u69 69),(R u6 Z1912 6),Z2846⟩,⟨⟨Z469,Z3927,Z469,Z469⟩,(R u57 (R u27 Z1232 27) 57),Z2154,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4004,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1490,Z2425,Z3436⟩,⟨⟨Z873,(R Z4106 u100 100),Z873,Z873⟩,(R u65 Z1679 65),(R Z2697 u100 100),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3699,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z916 27),Z4128,(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1743 u100 100),Z2770⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3861,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1102 70),(R u7 Z1968 7),Z2890⟩,⟨⟨Z529,Z3948,Z529,Z529⟩,(R u27 Z1333 27),Z2214,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u71 Z720 71),(R Z4027 u53 53),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1531 u96 96),(R u121 (R u113 Z2532 113) 121),Z3515⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,⟨Z981,Z4152,Z981,Z981⟩,(R Z1794 u100 100),Z2794⟩,⟨⟨(R u1 Z382 1),Z3883,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1146 71),Z2017,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z578,(R Z3970 u53 53),Z578,Z578⟩,(R (R Z1426 u91 91) u96 96),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3341⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4046,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1550,Z2583,Z3569⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3784,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1028 u5 5) u53 53),Z1883,(R Z2829 u53 53)⟩,⟨⟨Z443,Z3911,Z443,Z443⟩,Z1193,(R u57 Z2078 57),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z625,Z3988,Z625,Z625⟩,(R (R Z1477 u89 89) u125 125),Z2372,Z3390⟩,⟨⟨Z845,Z4080,Z845,Z845⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2674,Z3615⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3827,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1067 6),(R u6 Z1924 6),Z2853⟩,⟨⟨(R u27 Z477 27),Z3931,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1274,(R (R Z2164 u105 105) u122 122),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨⟨(R u70 Z670 70),Z4008,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1494 32),(R Z2431 u112 112),Z3443⟩,⟨⟨Z884,(R Z4110 u100 100),Z884,Z884⟩,Z1695,Z2729,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,Z4133,Z931,Z931⟩,Z1749,(R Z2778 u53 53)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3866,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1113 7),(R u71 Z1991 71),Z2902⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R Z3956 u100 100),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2222 u105 105) u123 123),Z3319⟩,⟨⟨(R u71 Z727 71),Z4031,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1536 32),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3759,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z990,Z4156,Z990,Z990⟩,Z1803,Z2801⟩,⟨⟨(R u65 Z399 65),Z3896,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1153 71),(R u48 Z2025 48),Z3095⟩,⟨⟨Z596,Z3974,Z596,Z596⟩,Z1434,Z2311,Z3355⟩,⟨⟨Z792,Z4052,Z792,Z792⟩,Z1576,Z2613,Z3575⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3791,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1037,Z1890,Z2835⟩,⟨⟨Z453,Z3917,Z453,Z453⟩,(R Z1213 u96 96),Z2086,Z3199⟩,⟨⟨(R Z631 u69 69),Z3994,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1481,(R Z2378 u112 112),Z3417⟩,⟨⟨Z854,(R Z4085 u53 53),Z854,Z854⟩,(R u1 Z1647 1),Z2680,Z3619⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3831,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1074 6),(R u70 Z1940 70),Z2857⟩,⟨⟨(R u27 Z490 27),Z3935,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1291 u28 28) u58 58),(R (R Z2168 u105 105) u122 122),Z3257⟩,⟨⟨(R u70 Z677 70),Z4012,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1500,(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3486⟩,⟨⟨Z894,Z4114,Z894,Z894⟩,Z1701,Z2736,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3716,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z4137,Z951,Z951⟩,Z1757,Z2783⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3875,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1122 7),(R u71 Z1999 71),Z2908⟩,⟨⟨Z562,Z3960,Z562,Z562⟩,(R (R u27 Z1348 27) u59 59),Z2265,Z3324⟩,⟨⟨Z735,Z4037,Z735,Z735⟩,(R u32 (R u27 Z1540 27) 32),(R (R Z2567 u52 52) u58 58),Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z998,(R Z4160 u53 53),Z998,Z998⟩,(R (R Z1825 u44 44) u52 52),Z2806⟩,⟨⟨Z424,Z3901,Z424,Z424⟩,Z1163,(R (R Z2059 u100 100) u112 112),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z609,Z3978,Z609,Z609⟩,(R Z1452 u61 61),(R Z2326 u125 125),Z3375⟩,⟨⟨(R u1 Z804 1),Z4057,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1585 u91 91) u96 96),(R (R Z2619 u52 52) u59 59),Z3589⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3816,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1048,(R Z1901 u69 69),Z2839⟩,⟨⟨Z460,Z3921,Z460,Z460⟩,(R u57 Z1225 57),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u6 Z641 6),Z3998,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1485 32),Z2420,Z3425⟩,⟨⟨Z863,Z4089,Z863,Z863⟩,(R Z1661 u49 49),Z2688,Z3632⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3837,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1086 70),(R u70 Z1947 70),Z2869⟩,⟨⟨Z504,Z3940,Z504,Z504⟩,(R (R Z1295 u28 28) u58 58),(R (R (R Z2191 u44 44) u47 47) u59 59),(R Z3261 u125 125)⟩,⟨⟨(R u7 Z688 7),Z4016,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1514,(R u121 (R u113 Z2516 113) 121),Z3495⟩,⟨⟨(R u27 Z900 27),Z4119,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1710,(R u113 Z2745 113),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z909 27),Z4125,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1736,Z2766⟩,⟨⟨(R u71 Z311 71),Z3858,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1097 70),Z1958,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z526 u91 91),Z3945,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1319 u89 89) u122 122),Z2201,Z3301⟩,⟨⟨(R u7 Z703 7),Z4023,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1528 u96 96),(R u121 (R u113 Z2528 113) 121),Z3509⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3724,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z4149,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1783,Z2791⟩,⟨⟨(R u1 Z376 1),Z3880,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1139 71),Z2005,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z575,Z3967,Z575,Z575⟩,(R (R Z1422 u91 91) u96 96),Z2276,Z3335⟩,⟨⟨(R u32 Z751 32),(R Z4043 u53 53),(R u32 Z751 32),(R u32 Z751 32)⟩,(R u27 Z1546 27),(R u113 Z2574 113),Z3564⟩⟩,⟨⟨⟨Z164,Z3780,Z164,Z164⟩,⟨Z1003,Z4165,Z1003,Z1003⟩,(R (R Z1876 u5 5) u53 53),Z2815⟩,⟨⟨Z437,Z3906,Z437,Z437⟩,(R u32 Z1181 32),(R u57 Z2072 57),Z3158⟩,⟨⟨Z618,Z3983,Z618,Z618⟩,Z1462,Z2362,Z3384⟩,⟨⟨(R u65 Z830 65),Z4062,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u113 Z2632 113),Z3603⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3824,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1057,(R u6 Z1915 6),Z2847⟩,⟨⟨Z472,Z3928,Z472,Z472⟩,(R u57 Z1234 57),Z2156,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z664 70),(R Z4005 u53 53),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1491,Z2427,Z3437⟩,⟨⟨Z876,(R Z4107 u100 100),Z876,Z876⟩,(R u113 (R u65 Z1682 65) 113),(R Z2698 u100 100),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3706,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,Z4129,Z921,Z921⟩,Z1744,Z2771⟩,⟨⟨Z315,Z3862,Z315,Z315⟩,(R u70 Z1103 70),(R u7 Z1971 7),Z2896⟩,⟨⟨Z532,Z3951,Z532,Z532⟩,(R u27 Z1334 27),(R (R Z2217 u105 105) u123 123),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u71 Z721 71),Z4028,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1533 u96 96),(R u113 Z2537 113),Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R Z4153 u53 53),Z982,Z982⟩,(R Z1795 u100 100),Z2796⟩,⟨⟨(R u1 Z383 1),Z3884,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1148 71),(R u48 Z2019 48),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z579,Z3971,Z579,Z579⟩,Z1428,(R (R Z2301 u46 46) u61 61),Z3351⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4047,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u27 Z1552 27),Z2586,Z3570⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3786,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1032,Z1884,(R Z2830 u53 53)⟩,⟨⟨Z446,Z3912,Z446,Z446⟩,Z1196,(R u57 Z2080 57),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R Z627 u69 69),(R Z3991 u100 100),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1478 u125 125),Z2374,Z3412⟩,⟨⟨Z847,Z4081,Z847,Z847⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2675,Z3616⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3828,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1069 6),(R Z1926 u46 46),Z2854⟩,⟨⟨(R u27 Z480 27),Z3932,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1275,(R Z2165 u105 105),Z3245⟩,⟨⟨(R u70 Z673 70),Z4009,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1496 32),(R Z2432 u112 112),Z3445⟩,⟨⟨Z886,(R Z4111 u100 100),Z886,Z886⟩,Z1696,Z2730,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3712,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z945 u91 91),Z4134,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1751,Z2780⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3868,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1116 7),(R u71 Z1993 71),Z2903⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3957,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2252,Z3320⟩,⟨⟨(R u71 Z729 71),Z4032,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1537 32),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z992,Z4157,Z992,Z992⟩,(R (R Z1820 u44 44) u52 52),Z2802⟩,⟨⟨(R u65 Z405 65),Z3897,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1155 71),(R u48 Z2028 48),Z3096⟩,⟨⟨Z599,Z3975,Z599,Z599⟩,Z1449,Z2317,Z3357⟩,⟨⟨(R u1 Z795 1),Z4053,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1581 u91 91) u96 96),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3577⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3792,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1039,Z1892,Z2836⟩,⟨⟨Z454,Z3918,Z454,Z454⟩,(R Z1214 u96 96),Z2117,Z3200⟩,⟨⟨Z633,Z3995,Z633,Z633⟩,(R u32 Z1482 32),(R Z2379 u112 112),Z3418⟩,⟨⟨Z856,Z4086,Z856,Z856⟩,(R u1 Z1649 1),Z2682,Z3620⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3832,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1076 6),(R u70 Z1941 70),Z2858⟩,⟨⟨(R u27 Z493 27),Z3936,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1292 u28 28) u58 58),(R Z2169 u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4013,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1506,(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3488⟩,⟨⟨Z895,Z4116,Z895,Z895⟩,Z1704,(R u113 Z2738 113),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3718,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z4138,Z952,Z952⟩,Z1760,Z2784⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3876,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1124 7),(R u71 Z2000 71),Z2909⟩,⟨⟨Z563,Z3961,Z563,Z563⟩,Z1415,(R (R Z2270 u100 100) u112 112),Z3327⟩,⟨⟨Z739,Z4038,Z739,Z739⟩,(R u32 (R u27 Z1541 27) 32),(R u113 Z2568 113),Z3547⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨Z999,(R Z4161 u53 53),Z999,Z999⟩,Z1852,Z2811⟩,⟨⟨Z428,Z3902,Z428,Z428⟩,(R u32 Z1168 32),(R (R Z2062 u100 100) u112 112),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z610,Z3979,Z610,Z610⟩,(R Z1453 u61 61),(R (R Z2327 u105 105) u125 125),Z3376⟩,⟨⟨(R u1 Z806 1),(R Z4058 u53 53),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1589 32),(R u113 Z2621 113),Z3591⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3817,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1051 u69 69),(R Z1903 u69 69),Z2840⟩,⟨⟨Z463,Z3922,Z463,Z463⟩,(R u57 Z1226 57),(R (R Z2141 u44 44) u58 58),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u6 Z644 6),Z4001,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1486,Z2421,Z3432⟩,⟨⟨Z866,(R Z4102 u100 100),Z866,Z866⟩,(R u65 Z1670 65),Z2691,Z3633⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3839,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1089 70),(R u70 Z1949 70),Z2875⟩,⟨⟨Z507,Z3941,Z507,Z507⟩,Z1307,(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4018,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1516,(R u121 (R u113 Z2519 113) 121),Z3500⟩,⟨⟨Z902,Z4120,Z902,Z902⟩,Z1715,(R Z2750 u125 125),Z3666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465292 ok2465292)
