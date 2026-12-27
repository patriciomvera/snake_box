import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 9445818464107210014928) (lf 286739) (lf 286739)) (node (lf 95668787273890) (lf 138551351017536) (lf 95668787273890) (lf 95668787273890)) (lf 105015911309471) (lf 9150593986187708924056)) (node (node (lf 117110136283283) (lf 9482770506747171700928) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218149) (lf 139654083887216) (lf 15906218149) (lf 15906218149)) (lf 125907840344261) (lf 122610245099727)) (node (node (lf 1269787) (lf 3162431) (lf 1269787) (lf 1269787)) (lf 30789882642452) (lf 129207314800843) (lf 62129454227497)) (node (node (lf 53328528777241) (lf 109962437656616) (lf 53328528777241) (lf 53328528777241)) (lf 34638576050203) (lf 1080978823360118984) (lf 139104396091627))) (node (node (node (lf 13423149193) (lf 139654621479094) (lf 13423149193) (lf 13423149193)) (node (lf 128104984289445) (lf 125358553464916) (lf 128104984289445) (lf 128104984289445)) (lf 35737886392352) (lf 122060489179290)) (node (node (lf 47832446984211) (lf 3178765) (lf 47832446984211) (lf 47832446984211)) (lf 11745452199) (lf 118210990497987) (lf 53332622934048)) (node (node (lf 120409073901723) (lf 3178833) (lf 120409073901723) (lf 120409073901723)) (lf 855785096552431766) (lf 14027432133) (lf 132506789159081)) (node (node (lf 1008911880453079196) (lf 116560312827956) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 12550840493) (lf 51132995510293) (lf 9298240007368016167084))) (node (node (node (lf 13825851550) (lf 69826438225983) (lf 13825851550) (lf 13825851550)) (node (lf 58827831861283) (lf 123159932829786) (lf 58827831861283) (lf 58827831861283)) (lf 5570601027) (lf 68725987057693)) (node (node (lf 963870386017198226) (lf 3326229) (lf 963870386017198226) (lf 963870386017198226)) (lf 11216124826914795126824) (lf 128107668906183) (lf 1153045214564843680)) (node (node (lf 1286299) (lf 3342691) (lf 1286299) (lf 1286299)) (lf 66524279119913) (lf 14027448519) (lf 495455339820105770)) (node (node (lf 29139809902627) (lf 119858981978166) (lf 29139809902627) (lf 29139809902627)) (lf 1135009372759752860) (lf 52232641372183) (lf 132507192090831))) (node (node (node (lf 29138736029715) (lf 141304359002337) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 128658162139236) (lf 1417261) (lf 1417261)) (lf 55530505150531) (lf 69825364451415)) (node (node (lf 119307817394327) (lf 3309861) (lf 119307817394327) (lf 119307817394327)) (lf 3691421747) (lf 1663051) (lf 486445941139456068)) (node (node (lf 10805829787) (lf 109961363914776) (lf 10805829787) (lf 10805829787)) (lf 106115288703129) (lf 53331750395977) (lf 62129722712109)) (node (node (lf 125906229469349) (lf 1523770) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705567) (lf 123709622509721) (lf 508967238281003056)))) (node (node (node (node (lf 1335443) (lf 9445818464106941382832) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 119860189937736) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 51133398278171)) (node (node (lf 117110136348821) (lf 3162371) (lf 117110136348821) (lf 117110136348821)) (lf 3288719399) (lf 1026932878649893058) (lf 140202699612319)) (node (node (lf 50031738707987) (lf 3178821) (lf 50031738707987) (lf 50031738707987)) (lf 101167217803412) (lf 1053962173398212802) (lf 66528037642313)) (node (node (lf 10625756950164884652056) (lf 123156577386536) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 34088820228122) (lf 5704933443) (lf 130307900350669))) (node (node (node (lf 147339658756124) (lf 16712016089) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104984289417) (lf 136353669906516) (lf 128104984289417) (lf 128104984289417)) (lf 106115691389105) (lf 53332555817037)) (node (node (lf 10256777044239291965458) (lf 3293453) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 16040452263) (lf 117661570236615) (lf 141302345490649)) (node (node (lf 981886983952629915) (lf 3277139) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339772813337) (lf 1695823) (lf 1080992018976014504)) (node (node (lf 2885984291) (lf 125356405981236) (lf 2885984291) (lf 2885984291)) (lf 16980074653) (lf 414377900465750036) (lf 9298240007367613317292))) (node (node (node (lf 3422724115) (lf 69826371108926) (lf 3422724115) (lf 3422724115)) (node (lf 129204361732267) (lf 131956025983066) (lf 129204361732267) (lf 129204361732267)) (lf 6644359235) (lf 105181121531399715726917660)) (node (node (lf 18143619768341) (lf 3277079) (lf 18143619768341) (lf 18143619768341)) (lf 132503030849709) (lf 128107132035269) (lf 6778806339)) (node (node (lf 1302559) (lf 3211631) (lf 1302559) (lf 1302559)) (lf 66524816023577) (lf 14966972619) (lf 131407546245323)) (node (node (lf 55528894308389) (lf 128655075131446) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244527) (lf 51682885550102) (lf 140203773485263))) (node (node (node (lf 29139004497941) (lf 141304358772929) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703013) (lf 139653278580836) (lf 3288703013) (lf 3288703013)) (lf 55531042054213) (lf 69825364418639)) (node (node (lf 119307817394325) (lf 3162411) (lf 119307817394325) (lf 119307817394325)) (lf 3959873587) (lf 58829979607107) (lf 130307766132933)) (node (node (lf 12819095707) (lf 123155503644696) (lf 12819095707) (lf 12819095707)) (lf 136901614280857) (lf 12396644407632502292552) (lf 68726792478797)) (node (node (lf 1026919682631049378) (lf 138550948364346) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 96114251527134608856825886) (lf 123709622493337) (lf 141303419363565)))) (node (node (node (node (lf 1122313) (lf 679987) (lf 1122313) (lf 1122313)) (node (lf 3837174991453258285064) (lf 128656283091016) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 9371810785588751483038) (lf 423388948615282714)) (node (node (lf 954862087519273109) (lf 3227907) (lf 954862087519273109) (lf 954862087519273109)) (lf 7449468971) (lf 1630279) (lf 9371954918371161129118)) (node (node (lf 87421711769747) (lf 3342661) (lf 87421711769747) (lf 87421711769747)) (lf 34638307680279) (lf 6241787981) (lf 136905372803301)) (node (node (lf 123705863954585) (lf 131952670539816) (lf 123705863954585) (lf 123705863954585)) (lf 12819325083) (lf 5839151123) (lf 139104396091621))) (node (node (node (lf 13691617436) (lf 2072701) (lf 13691617436) (lf 13691617436)) (node (lf 8560118005452542083208) (lf 123159664394326) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 17248559289) (lf 68725718605909)) (node (node (lf 100615985504407) (lf 3244303) (lf 100615985504407) (lf 100615985504407)) (lf 35737416622125) (lf 44535120453641) (lf 141302345490593)) (node (node (lf 1946378261) (lf 3342685) (lf 1946378261) (lf 1946378261)) (lf 66524816023607) (lf 5302214727) (lf 61030211084387)) (node (node (lf 3422871587) (lf 136351522422836) (lf 3422871587) (lf 3422871587)) (lf 16980123821) (lf 118761551593620) (lf 62129856929839))) (node (node (node (lf 5570224147) (lf 17249067199) (lf 5570224147) (lf 5570224147)) (node (lf 102816082649251) (lf 125359358771296) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 69825498701915)) (node (node (lf 31338296188937) (lf 3277083) (lf 31338296188937) (lf 31338296188937)) (lf 106114751766697) (lf 128106595131529) (lf 13060772240729089523746)) (node (node (lf 6375612447) (lf 3252619) (lf 6375612447) (lf 6375612447)) (lf 106115288719541) (lf 16040845519) (lf 130857723322538)) (node (node (lf 95119098552483) (lf 139650191573046) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211743) (lf 14430036119) (lf 1080995317913600174))) (node (node (node (lf 10182836931263069331474) (lf 141304224686305) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11879686315) (lf 2064508) (lf 11879686315) (lf 11879686315)) (lf 11953940565911115702338) (lf 123710025195727)) (node (node (lf 101715631349897) (lf 3309867) (lf 101715631349897) (lf 101715631349897)) (lf 3959840787) (lf 113813212455107) (lf 129757943210180)) (node (node (lf 14966841503) (lf 131951596797976) (lf 14966841503) (lf 14966841503)) (lf 136901614182553) (lf 123709085573321) (lf 62129722662957)) (node (node (lf 30239724216359) (lf 117660629778496) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405471) (lf 136904298930377) (lf 132507192074449)))) (node (node (node (node (lf 145140367032329) (lf 2039991) (lf 145140367032329) (lf 145140367032329)) (node (lf 92919941079177) (lf 139651399532616) (lf 92919941079177) (lf 92919941079177)) (lf 35738356162593) (lf 122610245001371)) (node (node (lf 30238650343447) (lf 3350935) (lf 30238650343447) (lf 30238650343447)) (lf 11879702699) (lf 1468216364308684866) (lf 53332690051153)) (node (node (lf 120407060603027) (lf 3342663) (lf 120407060603027) (lf 120407060603027)) (lf 279253966913847318) (lf 7315628109) (lf 136904835899561)) (node (node (lf 123708011454621) (lf 100067638165556) (lf 123708011454621) (lf 123708011454621)) (lf 12953542837) (lf 1744981) (lf 139104396091565))) (node (node (node (lf 148439304618014) (lf 8389492828) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827026571307) (lf 131955757547606) (lf 58827026571307) (lf 58827026571307)) (lf 9445602264933327044768) (lf 53332555767885)) (node (node (lf 118208171532435) (lf 3178773) (lf 118208171532435) (lf 118208171532435)) (lf 35737416605737) (lf 468418346611146760) (lf 141302345375905)) (node (node (lf 6241361941) (lf 3342687) (lf 6241361941) (lf 6241361941)) (lf 35737953542185) (lf 7449731143) (lf 59930564976683)) (node (node (lf 11476967587) (lf 105565330604086) (lf 11476967587) (lf 11476967587)) (lf 864793395117523100) (lf 118761551593620) (lf 69826438324271))) (node (node (node (lf 10403094675) (lf 17114718399) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 136354475212896) (lf 837765199746654370) (lf 837765199746654370)) (lf 1613893) (lf 53332690001951)) (node (node (lf 252219172996677640) (lf 3293473) (lf 252219172996677640) (lf 252219172996677640)) (lf 864788446912544936) (lf 8560226109437932765320) (lf 55531981545509)) (node (node (lf 4228112407) (lf 98966247473176) (lf 4228112407) (lf 4228112407)) (lf 106115288719513) (lf 62127843434573) (lf 1941613)) (node (node (lf 125905692565667) (lf 117660227125306) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148527) (lf 136903762043093) (lf 62129856946257))) (node (node (node (lf 99516071190675) (lf 141303956250817) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 138554169589866) (lf 11879686309) (lf 11879686309)) (lf 117111747289283) (lf 140202833862871)) (node (node (lf 7969822190145161576596) (lf 3211577) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 30789882757156) (lf 129206375243971) (lf 129757741613220)) (node (node (lf 35736342749209) (lf 98967321215016) (lf 35736342749209) (lf 35736342749209)) (lf 9150449853405433495704) (lf 132505178579145) (lf 68726792429613)) (node (node (lf 96218610196643) (lf 1572928) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117047) (lf 9150593986187843240136) (lf 141303419347153))))) (node (node (node (node (node (lf 548883) (lf 9445818464107210014896) (lf 548883) (lf 548883)) (node (lf 100066833784994) (lf 139650862661696) (lf 100066833784994) (lf 100066833784994)) (lf 140200551866543) (lf 1794139)) (node (node (lf 99516339658901) (lf 9482770506747171569856) (lf 99516339658901) (lf 99516339658901)) (node (lf 1941677) (lf 138555109113976) (lf 1941677) (lf 1941677)) (lf 125908377215173) (lf 140202699612375)) (node (node (lf 50031738724379) (lf 3211583) (lf 50031738724379) (lf 50031738724379)) (lf 12416622757) (lf 129207314768067) (lf 66527500738633)) (node (node (lf 53330676293661) (lf 116559507521576) (lf 53330676293661) (lf 53330676293661)) (lf 279255615845777434) (lf 1080987069898670284) (lf 132507057873101))) (node (node (node (lf 368669) (lf 2039929) (lf 368669) (lf 368669)) (node (lf 128104447385737) (lf 1736788) (lf 128104447385737) (lf 128104447385737)) (lf 12953575601) (lf 14698496154)) (node (node (lf 47832447049751) (lf 3195149) (lf 47832447049751) (lf 47832447049751)) (lf 12819226795) (lf 118211393167559) (lf 53332622835744)) (node (node (lf 120409073868947) (lf 3211601) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 15906513101) (lf 136904835670185)) (node (node (lf 1008911880453062808) (lf 117659824472116) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 12550840477) (lf 50583239802948) (lf 8855504637150434525356))) (node (node (node (lf 1204243) (lf 8523726942) (lf 1204243) (lf 1204243)) (node (lf 10994520702001000833058) (lf 125358956118106) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644342851) (lf 68725718556749)) (node (node (lf 963870386419859607) (lf 3162391) (lf 963870386419859607) (lf 963870386419859607)) (lf 11216124835161333678124) (lf 119310502125705) (lf 9445746397715736690848)) (node (node (lf 10805813397) (lf 3309933) (lf 10805813397) (lf 10805813397)) (lf 66524279119897) (lf 14966989007) (lf 495455339819909162)) (node (node (lf 55528894275619) (lf 123157516910646) (lf 55528894275619) (lf 55528894275619)) (lf 1135012671294636188) (lf 51682885648454) (lf 132507192090799))) (node (node (node (lf 46730922074131) (lf 141304359002305) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703019) (lf 131956697071716) (lf 3288703019) (lf 3288703019)) (lf 55531042021443) (lf 52232909938719)) (node (node (lf 119307280507017) (lf 3211559) (lf 119307280507017) (lf 119307280507017)) (lf 3959857203) (lf 58829979623499) (lf 486445941139456036)) (node (node (lf 10805829783) (lf 116558433779736) (lf 10805829783) (lf 10805829783)) (lf 136902151184565) (lf 62127843418185) (lf 68726792478821)) (node (node (lf 125906229502117) (lf 128655343566906) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672815) (lf 119311441666201) (lf 508967238012370992)))) (node (node (node (node (lf 1597587) (lf 9445818463007429755056) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 123158724870216) (lf 26940786647049) (lf 26940786647049)) (lf 7084410014100092207262) (lf 52232909905995)) (node (node (lf 810733705035423890) (lf 3187075) (lf 810733705035423890) (lf 810733705035423890)) (lf 4228259887) (lf 1026937276696404162) (lf 9371954918371161194702)) (node (node (lf 10404224882845128286226) (lf 3195205) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 1679437) (lf 66528037642281)) (node (node (lf 10625756967207516225564) (lf 125355600674856) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 32438948806682) (lf 5704933395) (lf 130307900350637))) (node (node (node (lf 1417373) (lf 16711884985) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 138552693194836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744825) (lf 68725987057755)) (node (node (lf 87421443301523) (lf 3326221) (lf 87421443301523) (lf 87421443301523)) (lf 16040583343) (lf 117661570228418) (lf 123710025179297)) (node (node (lf 981886983818403986) (lf 3178845) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279136309) (lf 5436465223) (lf 1117020815994978472)) (node (node (lf 3422855203) (lf 1474612) (lf 3422855203) (lf 3422855203)) (lf 12953493677) (lf 50583239688212) (lf 1957999))) (node (node (node (lf 5570207763) (lf 69826371108926) (lf 5570207763) (lf 5570207763)) (node (lf 102815948431523) (lf 136354072559706) (lf 102815948431523) (lf 102815948431523)) (lf 5570650179) (lf 1826911)) (node (node (lf 13745439023113) (lf 3162395) (lf 13745439023113) (lf 13745439023113)) (lf 106114751783081) (lf 114912455598217) (lf 6778806307)) (node (node (lf 2214846491) (lf 3285391) (lf 2214846491) (lf 2214846491)) (lf 66524279021593) (lf 16040714443) (lf 130307900137643)) (node (node (lf 55528894341157) (lf 131953610063926) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244511) (lf 14967054551) (lf 140203773485231))) (node (node (node (lf 46731190542357) (lf 141304224751857) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315267629) (lf 1917034) (lf 7315267629) (lf 7315267629)) (lf 55531042086981) (lf 69825364418591)) (node (node (lf 101715094446217) (lf 3195179) (lf 101715094446217) (lf 101715094446217)) (lf 3691405347) (lf 12175256455500821782594) (lf 130307766132901)) (node (node (lf 14966579355) (lf 125354526933016) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 12396716465226540220488) (lf 68726792478765)) (node (node (lf 1026919682631073957) (lf 139650460008506) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 96114251522628260181950494) (lf 136903762026697) (lf 132507192107217)))) (node (node (node (node (lf 40134926082057) (lf 6577340466) (lf 40134926082057) (lf 40134926082057)) (node (lf 3837174995301750325256) (lf 131954818023496) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 9371810785588483047582) (lf 423388948615217178)) (node (node (lf 1237015) (lf 3260675) (lf 1237015) (lf 1237015)) (lf 4228243495) (lf 47833655337027) (lf 9371954918370892693662)) (node (node (lf 102815008792731) (lf 3162439) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913945638) (lf 7315529805) (lf 132506789388489)) (node (node (lf 123708011454623) (lf 136350717116456) (lf 123708011454623) (lf 123708011454623)) (lf 12550758555) (lf 6107586627) (lf 132507057823949))) (node (node (node (lf 385055) (lf 8389492828) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 125358687682646) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12953460897) (lf 51133398294557)) (node (node (lf 118208171548823) (lf 3260687) (lf 118208171548823) (lf 118208171548823)) (lf 35737416622121) (lf 468418346611163204) (lf 141302345441489)) (node (node (lf 6241361947) (lf 3211615) (lf 6241361947) (lf 6241361947)) (lf 31339772715033) (lf 6375989323) (lf 61030211084363)) (node (node (lf 6644097059) (lf 138550545711156) (lf 6644097059) (lf 6644097059)) (lf 16980123805) (lf 14497259668) (lf 69826572574799))) (node (node (node (lf 5570256915) (lf 141304358887647) (lf 5570256915) (lf 5570256915)) (node (lf 129204361715875) (lf 1835104) (lf 129204361715875) (lf 129204361715875)) (lf 13624713411) (lf 53332690034719)) (node (node (lf 252219172996694036) (lf 3178785) (lf 252219172996694036) (lf 252219172996694036)) (lf 132503030833321) (lf 128107668971721) (lf 1876069)) (node (node (lf 2080595991) (lf 3187075) (lf 2080595991) (lf 2080595991)) (lf 101717107974313) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (node (lf 99517145063587) (lf 105565599039546) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956087) (lf 999917878962077846) (lf 1144046262788145326))) (node (node (node (lf 10182981046451145187346) (lf 141304224686273) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11611234469) (lf 2080894) (lf 11611234469) (lf 11611234469)) (lf 112713432342723) (lf 140202833862875)) (node (node (lf 119309428072601) (lf 3178801) (lf 119309428072601) (lf 119309428072601)) (lf 1482805) (lf 120410416455883) (lf 129757943210148)) (node (node (lf 8191210140627843104918) (lf 136349643374616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084382990303170461848) (lf 132505178595529) (lf 68727060930637)) (node (node (lf 30239724199971) (lf 119859653066816) (lf 30239724199971) (lf 30239724199971)) (lf 140200686117051) (lf 123709622395033) (lf 132507192074417)))) (node (node (node (node (lf 110512261243017) (lf 2089175) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 117661971955796) (lf 128104447402149) (lf 128104447402149)) (lf 35738289111088) (lf 14899962058)) (node (node (lf 47830836387863) (lf 3178761) (lf 47830836387863) (lf 47830836387863)) (lf 11879702695) (lf 1468220762757857351) (lf 53332690051105)) (node (node (lf 120409073885339) (lf 3162443) (lf 120409073885339) (lf 120409073885339)) (lf 12819308727) (lf 14027432139) (lf 128108474212521)) (node (node (lf 123708011454617) (lf 102266661453876) (lf 123708011454617) (lf 123708011454617)) (lf 12953542829) (lf 51132995625029) (lf 139104127590605))) (node (node (node (lf 1433759) (lf 17249050861) (lf 1433759) (lf 1433759)) (node (lf 32438613270563) (lf 136353804124246) (lf 32438613270563) (lf 32438613270563)) (lf 1597507) (lf 68725987057749)) (node (node (lf 118209782145171) (lf 3195157) (lf 118209782145171) (lf 118209782145171)) (lf 62126769446957) (lf 128106595147973) (lf 1153045214564909264)) (node (node (lf 414348759850500116) (lf 3195235) (lf 414348759850500116) (lf 414348759850500116)) (lf 35737953542169) (lf 7449862223) (lf 61030076801099)) (node (node (lf 11476983971) (lf 109963377180726) (lf 11476983971) (lf 11476983971)) (lf 1135012671697354924) (lf 1761367) (lf 13503521126143666798638))) (node (node (node (lf 10403111059) (lf 17114587327) (lf 10403111059) (lf 10403111059)) (node (lf 1053937981860438178) (lf 138553498501216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734143692867) (lf 69825498701903)) (node (node (lf 88520954929301) (lf 3178789) (lf 88520954929301) (lf 88520954929301)) (lf 1080961229026328744) (lf 8560262138234951729288) (lf 59930430971941)) (node (node (lf 6375596055) (lf 100065759117336) (lf 6375596055) (lf 6375596055)) (lf 136902151184567) (lf 53331750412361) (lf 62129722712165)) (node (node (lf 125906229436579) (lf 119859250413626) (lf 125906229436579) (lf 125906229436579)) (lf 34638576148511) (lf 119311441764505) (lf 62129856946225))) (node (node (node (lf 117108257235091) (lf 141303956119745) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450157) (lf 139653681234026) (lf 1450157) (lf 1450157)) (lf 125907840311491) (lf 123710025162911)) (node (node (lf 7969822186296669536392) (lf 3227961) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 30789882757140) (lf 129207314784459) (lf 1908841)) (node (node (lf 53328528793625) (lf 100066832859176) (lf 53328528793625) (lf 53328528793625)) (lf 9150449853405299277976) (lf 132506252353741) (lf 110016382146554406048989228)) (node (node (lf 100616656707747) (lf 128655746220096) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117039) (lf 9150593986187843240088) (lf 141303419314385))))) (node (node (node (node (node (lf 548899) (lf 8892402629997261095088) (lf 548899) (lf 548899)) (node (lf 100067236446375) (lf 116561655005256) (lf 100067236446375) (lf 100067236446375)) (lf 140200551866527) (lf 52233044189259)) (node (node (lf 117108525703317) (lf 9482770504547611443392) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 139654620758136) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 122610245099679)) (node (node (lf 50029859659795) (lf 3277119) (lf 50029859659795) (lf 50029859659795)) (lf 12416622741) (lf 981897982156300482) (lf 66527500738601)) (node (node (lf 53330676293657) (lf 117659019165736) (lf 53330676293657) (lf 53330676293657)) (lf 34088820293674) (lf 5839167571) (lf 132507057873069))) (node (node (node (lf 630813) (lf 17249018089) (lf 630813) (lf 630813)) (node (lf 101716705222793) (lf 128657088397396) (lf 101716705222793) (lf 101716705222793)) (lf 12953575585) (lf 122060489179290)) (node (node (lf 10256632915856673923090) (lf 3244301) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 16040452267) (lf 113263121064130) (lf 53332488618016)) (node (node (lf 837756402579759250) (lf 3244369) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558581) (lf 15906480325) (lf 1117024664621449416)) (node (node (lf 1335331) (lf 119858847760436) (lf 1335331) (lf 1335331)) (lf 16980074677) (lf 50583239802900) (lf 9298240007368015970476))) (node (node (node (lf 1543675923) (lf 8523726910) (lf 1543675923) (lf 1543675923)) (node (lf 10994736874783114616866) (lf 1785946) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033746499) (lf 68725718556701)) (node (node (lf 963870386419851410) (lf 3211543) (lf 963870386419851410) (lf 963870386419851410)) (lf 11216124835161333661736) (lf 128106595147913) (lf 1153045214162190496)) (node (node (lf 1319069) (lf 3342701) (lf 1319069) (lf 1319069)) (lf 35737953443865) (lf 16040730831) (lf 486447590205374506)) (node (node (lf 29140078370853) (lf 125356540198966) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 51682885648406) (lf 140203907735759))) (node (node (node (lf 46731190509587) (lf 141304358904033) (lf 46731190509587) (lf 46731190509587)) (node (lf 3020251173) (lf 136354743648356) (lf 3020251173) (lf 3020251173)) (lf 46734412161093) (lf 69825364451407)) (node (node (lf 119309428007063) (lf 3227943) (lf 119309428007063) (lf 119309428007063)) (lf 3557187619) (lf 50033081278531) (lf 468429893160960036)) (node (node (lf 14966595743) (lf 117657945423896) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 62128917192781) (lf 59930565189709)) (node (node (lf 810742502202319010) (lf 131953878499386) (lf 810742502202319010) (lf 810742502202319010)) (lf 69823216672799) (lf 123709622493385) (lf 508966138500743216)))) (node (node (node (node (lf 1597603) (lf 811091) (lf 1597603) (lf 1597603)) (node (lf 2066251531580122365960) (lf 125357748158536) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 9371810785588751548590) (lf 52232909905947)) (node (node (lf 954848893111279762) (lf 3195139) (lf 954848893111279762) (lf 954848893111279762)) (lf 7449485359) (lf 1026937276964839618) (lf 8265145767599913156766)) (node (node (lf 10404368998033204142098) (lf 3227973) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772796951) (lf 5167996997) (lf 62129453998121)) (node (node (lf 123705863954589) (lf 1376296) (lf 123705863954589) (lf 123705863954589)) (lf 279255615845777434) (lf 6107619411) (lf 139104127639757))) (node (node (node (lf 1679517) (lf 136904835801273) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 139652204838996) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691323553) (lf 53332555816989)) (node (node (lf 100615582834835) (lf 3162383) (lf 100615582834835) (lf 100615582834835)) (lf 8781505959783715651750) (lf 1646665) (lf 141302345490641)) (node (node (lf 1286173) (lf 3195229) (lf 1286173) (lf 1286173)) (lf 35737953558569) (lf 6376005711) (lf 1117024664621220008)) (node (node (lf 6644080675) (lf 128654940913716) (lf 6644080675) (lf 6644080675)) (lf 12953493661) (lf 119311307415701) (lf 69826572574827))) (node (node (node (lf 1812127763) (lf 17249067247) (lf 1812127763) (lf 1812127763)) (node (lf 129204227498147) (lf 138553095848026) (lf 129204227498147) (lf 129204227498147)) (lf 6644392003) (lf 53332690034775)) (node (node (lf 18143619768329) (lf 3195163) (lf 18143619768329) (lf 18143619768329)) (lf 132503030849705) (lf 128107668906181) (lf 7181459523)) (node (node (lf 2214846487) (lf 3309935) (lf 2214846487) (lf 2214846487)) (lf 94298575369917379513745432) (lf 14966972615) (lf 131407411765419)) (node (node (lf 10773132750418941878306) (lf 136351656640566) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 69823350956091) (lf 14564384919) (lf 1144046262788374734))) (node (node (node (lf 46732801155093) (lf 141304224751841) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234853) (lf 1966192) (lf 7315234853) (lf 7315234853)) (lf 11953868503918762827842) (lf 105784551419033653416149022)) (node (node (lf 119307280490633) (lf 3244331) (lf 119307280490633) (lf 119307280490633)) (lf 3691405331) (lf 12175328513094859710530) (lf 128108474179749)) (node (node (lf 12819095703) (lf 1245208) (lf 12819095703) (lf 12819095703)) (lf 136902151184553) (lf 12396716473473078771788) (lf 68727060930661)) (node (node (lf 1368103) (lf 109964048269376) (lf 1368103) (lf 1368103)) (lf 106115691405495) (lf 119311307448473) (lf 132507192107185)))) (node (node (node (node (lf 145138219417609) (lf 2089209) (lf 145138219417609) (lf 145138219417609)) (node (lf 3837174995301750308872) (lf 136352864600136) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 9371806279240076607646) (lf 414381199000682522)) (node (node (lf 30238247673875) (lf 3293443) (lf 30238247673875) (lf 30238247673875)) (lf 7449468967) (lf 47834058006599) (lf 9371950412022486253726)) (node (node (lf 120407194837147) (lf 3211591) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913945622) (lf 6241755205) (lf 132506789388457)) (node (node (lf 106113677893785) (lf 138549740404776) (lf 106113677893785) (lf 106113677893785)) (lf 105015911211163) (lf 6107586579) (lf 132507057823917))) (node (node (node (lf 647199) (lf 1024108) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 1753174) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 17248559281) (lf 68725718605901)) (node (node (lf 118209782161559) (lf 3293455) (lf 118209782161559) (lf 118209782161559)) (lf 62125695688745) (lf 468414498119122952) (lf 123709622460577)) (node (node (lf 2214830101) (lf 3277151) (lf 2214830101) (lf 2214830101)) (lf 66524279136297) (lf 7449731147) (lf 61030211084331)) (node (node (lf 6644129827) (lf 139650057355316) (lf 6644129827) (lf 6644129827)) (lf 16980025517) (lf 118761551593620) (lf 69826572574767))) (node (node (node (lf 3025491222364862709779) (lf 141304358756543) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129205167055019) (lf 128657893703776) (lf 129205167055019) (lf 129205167055019)) (lf 13624729795) (lf 53332690001999)) (node (node (lf 252215324504653832) (lf 3211553) (lf 252215324504653832) (lf 252215324504653832)) (lf 132504104607917) (lf 8560262142083443769540) (lf 59930162520133)) (node (node (lf 4228112411) (lf 3219847) (lf 4228112411) (lf 4228112411)) (lf 101717107974297) (lf 1712209) (lf 129758144315562)) (node (node (lf 125905424130211) (lf 109963645616186) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956079) (lf 123709622509781) (lf 1144045712696787118))) (node (node (node (lf 10182981059645553156114) (lf 141304224555201) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1417387) (lf 131957099724906) (lf 1417387) (lf 1417387)) (lf 117111478853827) (lf 123710025195679)) (node (node (lf 6789122479188201341064) (lf 3211569) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 29140480991253) (lf 129206509478091) (lf 1062977070777794724)) (node (node (lf 1318945) (lf 138548666662936) (lf 1318945) (lf 1318945)) (lf 9150449853405433594024) (lf 132506252353743) (lf 68727060930605)) (node (node (lf 1324083581899038754) (lf 123158187999296) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 106115691372719) (lf 136904298930329) (lf 141303419347177)))) (node (node (node (node (lf 11275534473) (lf 2089143) (lf 11275534473) (lf 11275534473)) (node (lf 128104984289447) (lf 119860995244116) (lf 128104984289447) (lf 128104984289447)) (lf 35738289111072) (lf 122060489179290)) (node (node (lf 47832447000599) (lf 3211529) (lf 47832447000599) (lf 47832447000599)) (lf 12819243183) (lf 1468220762757849154) (lf 53332689952801)) (node (node (lf 102815008776339) (lf 3195211) (lf 102815008776339) (lf 102815008776339)) (lf 12416639143) (lf 13758980293) (lf 136905372803273)) (node (node (lf 864779649745649816) (lf 105565196386356) (lf 864779649745649816) (lf 864779649745649816)) (lf 12953542813) (lf 51132995624981) (lf 139104127590573))) (node (node (node (lf 1695903) (lf 17181941996) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 138552827412566) (lf 58827831877675) (lf 58827831877675)) (lf 4765294659) (lf 53332555767837)) (node (node (lf 819742003801809042) (lf 3227925) (lf 819742003801809042) (lf 819742003801809042)) (lf 62126769446953) (lf 119311039013063) (lf 1013431976446263456)) (node (node (lf 10805813403) (lf 3228003) (lf 10805813403) (lf 10805813403)) (lf 66524816023605) (lf 4058707078566841499718) (lf 61030076801067)) (node (node (lf 93469629776035) (lf 116560447045686) (lf 93469629776035) (lf 93469629776035)) (lf 1135012671697354908) (lf 52232641470487) (lf 13503584176538449985582))) (node (node (node (lf 84672462880915) (lf 1153061708313116862) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944579064430763) (lf 139653010145376) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530236715075) (lf 69825498701855)) (node (node (lf 84122774184073) (lf 3195173) (lf 84122774184073) (lf 84122774184073)) (lf 1080969475564880044) (lf 8560262142083443769480) (lf 57731139018789)) (node (node (lf 6375858207) (lf 102264782405656) (lf 6375858207) (lf 6375858207)) (lf 101717107875993) (lf 62127843434569) (lf 68727060930667)) (node (node (lf 99517413531813) (lf 123157785346106) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705591) (lf 123709622509769) (lf 62129856716849))) (node (node (node (lf 99516339626131) (lf 141303419248833) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906250925) (lf 136355548954736) (lf 15906250925) (lf 15906250925)) (lf 125908377182403) (lf 140202833862863)) (node (node (lf 7969822190145161576584) (lf 3277113) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 252230719546621972) (lf 120410416439491) (lf 66528037642341)) (node (node (lf 53330676293663) (lf 102265856147496) (lf 53330676293663) (lf 53330676293663)) (lf 1531963) (lf 132506252353737) (lf 110016824881924623630434348)) (node (node (lf 100617059377319) (lf 131954281152576) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117023) (lf 9150562459341049888920) (lf 141303419314353))))) (node (node (node (node (node (lf 141841429446674) (lf 9445818464107209818288) (lf 141841429446674) (lf 141841429446674)) (node (lf 100067236438178) (lf 117661166649416) (lf 100067236438178) (lf 100067236438178)) (lf 140200551833775) (lf 52233044189211)) (node (node (lf 117110136316053) (lf 9482761497348356702400) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 139654889193596) (lf 3288719403) (lf 3288719403)) (lf 954875284611965122) (lf 140202699612367)) (node (node (lf 50031738740763) (lf 3350935) (lf 50031738740763) (lf 50031738740763)) (lf 12148056213) (lf 1053955576194228418) (lf 57731139051561)) (node (node (lf 10625612834976808796184) (lf 119858042454056) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 34088820293658) (lf 6107603027) (lf 139104127639781))) (node (node (node (lf 630829) (lf 17249018073) (lf 630829) (lf 630829)) (node (lf 128105521225897) (lf 131955623329876) (lf 128105521225897) (lf 128105521225897)) (lf 17248559295) (lf 53332555817045)) (node (node (lf 10256777031044749778962) (lf 3260685) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12819226791) (lf 117661167575234) (lf 123710025179345)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813353) (lf 1062963875027697860) (lf 1117024664621449384)) (node (node (lf 2617548835) (lf 123157382692916) (lf 2617548835) (lf 2617548835)) (lf 16980074669) (lf 46734747664404) (lf 9298226494919463764140))) (node (node (node (lf 1812111379) (lf 8523595838) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 128657491050586) (lf 102816082665643) (lf 102816082665643)) (lf 5570617411) (lf 105180088500219139439820828)) (node (node (lf 1253401) (lf 3227927) (lf 1253401) (lf 1253401)) (lf 97318524526761) (lf 119311039013061) (lf 7181475939)) (node (node (lf 1286293) (lf 3162479) (lf 1286293) (lf 1286293)) (lf 66524816023593) (lf 13893198023) (lf 495454789460115498)) (node (node (lf 55528357437477) (lf 1490998) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244535) (lf 47834259308566) (lf 140203907735727))) (node (node (node (lf 46732801122323) (lf 141304358904001) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234859) (lf 138553766936676) (lf 7315234859) (lf 7315234859)) (lf 55530505183301) (lf 69825364451359)) (node (node (lf 88520954912905) (lf 3309863) (lf 88520954912905) (lf 88520954912905)) (lf 3557187603) (lf 58829979639883) (lf 486445941139210276)) (node (node (lf 10671579287) (lf 119856968712216) (lf 10671579287) (lf 10671579287)) (lf 136901614280873) (lf 62128917192777) (lf 59930565189677)) (node (node (lf 1026915284316102818) (lf 136351925076026) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 96111964126363120197550110) (lf 136904298930389) (lf 132507192107241)))) (node (node (node (node (lf 13020446866) (lf 811059) (lf 13020446866) (lf 13020446866)) (node (lf 3837174995301750325284) (lf 1638472) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9371810785588751548574) (lf 423388948615282762)) (node (node (lf 954862087519248530) (lf 3219847) (lf 954862087519248530) (lf 954862087519248530)) (lf 4228243499) (lf 1026937276964864197) (lf 9371954918371161194654)) (node (node (lf 10404369013426501156891) (lf 3260741) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638441930775) (lf 5436448837) (lf 66527500509225)) (node (node (lf 106113677910169) (lf 128654135607336) (lf 106113677910169) (lf 106113677910169)) (lf 12819325099) (lf 5839151171) (lf 139104127639725))) (node (node (node (lf 1679533) (lf 1153058409375531192) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 119861129461846) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744801) (lf 51133398294605)) (node (node (lf 118207768879251) (lf 3211535) (lf 118207768879251) (lf 118207768879251)) (lf 1450033) (lf 44535120453701) (lf 123710025113761)) (node (node (lf 2214830107) (lf 3277149) (lf 2214830107) (lf 2214830107)) (lf 35737953558553) (lf 7449747535) (lf 1925227)) (node (node (lf 2886000675) (lf 131953475846196) (lf 2886000675) (lf 2886000675)) (lf 16980123829) (lf 14497259716) (lf 62129856929871))) (node (node (node (lf 3422740499) (lf 17249067231) (lf 3422740499) (lf 3422740499)) (node (lf 129205167038635) (lf 139652607492186) (lf 129205167038635) (lf 129205167038635)) (lf 3615931174303144902723) (lf 53332690034767)) (node (node (lf 18143619751945) (lf 3244315) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607919) (lf 119310502109321) (lf 7181459491)) (node (node (lf 4228128799) (lf 3342703) (lf 4228128799) (lf 4228128799)) (lf 94300641436780481776779288) (lf 16040714439) (lf 130857723322570)) (node (node (lf 10773348923201055662114) (lf 138550679928886) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738356211759) (lf 14967038103) (lf 1144046262788374702))) (node (node (node (lf 46732801187861) (lf 141304224751809) (lf 46732801187861) (lf 46732801187861)) (node (lf 486415151055323172) (lf 2031736) (lf 486415151055323172) (lf 486415151055323172)) (lf 11953940561512800755778) (lf 123710025195735)) (node (node (lf 119309428007061) (lf 3260715) (lf 119309428007061) (lf 119309428007061)) (lf 3959840803) (lf 12175328519692063703115) (lf 130307497435301)) (node (node (lf 14966579351) (lf 128653061865496) (lf 14966579351) (lf 14966579351)) (lf 136902151184537) (lf 114912858317001) (lf 62129722662989)) (node (node (lf 30239321546787) (lf 116561118134336) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405487) (lf 136903762026649) (lf 141303419363561)))) (node (node (node (node (lf 145140366901257) (lf 2040023) (lf 145140366901257) (lf 145140366901257)) (node (lf 97318121824421) (lf 138551887888456) (lf 97318121824421) (lf 97318121824421)) (lf 1581121) (lf 423388398255423514)) (node (node (lf 47830433718291) (lf 3326211) (lf 47830433718291) (lf 47830433718291)) (lf 7449600047) (lf 47834057990211) (lf 1843297)) (node (node (lf 102814874558611) (lf 3227975) (lf 102814874558611) (lf 102814874558611)) (lf 252231819058266134) (lf 7315497029) (lf 136904835899593)) (node (node (lf 123705863938201) (lf 139649252048936) (lf 123705863938201) (lf 123705863938201)) (lf 104466155389082) (lf 102157552558725185994768402) (lf 139104396091597))) (node (node (node (lf 647215) (lf 1024092) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 128657222615126) (lf 1400875) (lf 1400875)) (lf 17248559265) (lf 68725718605853)) (node (node (lf 100615985488019) (lf 3326223) (lf 100615985488019) (lf 100615985488019)) (lf 62126769446959) (lf 468418346611163144) (lf 141302345441441)) (node (node (lf 6241394717) (lf 3318163) (lf 6241394717) (lf 6241394717)) (lf 66524279136281) (lf 6375989319) (lf 59930565173291)) (node (node (lf 11208532131) (lf 102266795671606) (lf 11208532131) (lf 11208532131)) (lf 16980025501) (lf 14295793812) (lf 69826438324303))) (node (node (node (lf 10134659219) (lf 17114718431) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 131956428636256) (lf 129205167022243) (lf 129205167022243)) (lf 111063963566275) (lf 69825498701911)) (node (node (lf 252219172996694024) (lf 3277089) (lf 252219172996694024) (lf 252219172996694024)) (lf 132504104607913) (lf 7969930299079227113608) (lf 59930162520101)) (node (node (lf 6375596059) (lf 92369177608216) (lf 6375596059) (lf 6375596059)) (lf 106115288719529) (lf 53331750412365) (lf 130857655943338)) (node (node (lf 99517413499043) (lf 116560715481146) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956063) (lf 119311441764553) (lf 1974385))) (node (node (node (lf 86321931657363) (lf 141303956250849) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218155) (lf 136355146301546) (lf 15906218155) (lf 15906218155)) (lf 125907571876035) (lf 123710025162959)) (node (node (lf 7969714099905612644488) (lf 3309873) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638464533) (lf 120410282221763) (lf 127558718357668)) (node (node (lf 35736342749213) (lf 139648178307096) (lf 35736342749213) (lf 35736342749213)) (lf 9150449853405433594008) (lf 123709085556937) (lf 68726792429645)) (node (node (lf 1324087980348203042) (lf 125357211287616) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 106115691372703) (lf 136903761928345) (lf 132507057856721)))) (node (node (node (node (lf 13423018121) (lf 1761463) (lf 13423018121) (lf 13423018121)) (node (lf 128105521160359) (lf 123159530176596) (lf 128105521160359) (lf 128105521160359)) (lf 292768064398032928) (lf 14899962010)) (node (node (lf 47830836371475) (lf 3227913) (lf 47830836371475) (lf 47830836371475)) (lf 16040468655) (lf 113812943986883) (lf 53332622934096)) (node (node (lf 120407194820755) (lf 3342667) (lf 120407194820755) (lf 120407194820755)) (lf 12282290327) (lf 15906480331) (lf 136905372803241)) (node (node (lf 1008894837821505688) (lf 109963242962996) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 16980123835) (lf 46734814781461) (lf 9298240007368016167116))) (node (node (node (lf 1695919) (lf 2089087) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 139652339056726) (lf 58827831894059) (lf 58827831894059)) (lf 5033730115) (lf 68725987057741)) (node (node (lf 963857191877664914) (lf 3277077) (lf 963857191877664914) (lf 963857191877664914)) (lf 11215908654132681343016) (lf 128107132035271) (lf 1153045214564909216)) (node (node (lf 10537361557) (lf 3309923) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 14027448523) (lf 495455339820105802)) (node (node (lf 1351717) (lf 117659958689846) (lf 1351717) (lf 1351717)) (lf 1135012671697289372) (lf 47834326425623) (lf 140203907735787))) (node (node (node (lf 1220629) (lf 141304359002353) (lf 1220629) (lf 1220629)) (node (lf 1053944578930204834) (lf 1867876) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 46734412128323) (lf 52232909938767)) (node (node (lf 101715094462613) (lf 3227941) (lf 101715094462613) (lf 101715094462613)) (lf 1080969475564863656) (lf 8560262142083443753096) (lf 59930162274341)) (node (node (lf 3468267126628559306774) (lf 105563317338136) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 106115288703145) (lf 62128917192783) (lf 62129722712141)) (node (node (lf 125905692598437) (lf 125356808634426) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705583) (lf 136904298930391) (lf 508967238281003088))) (node (node (node (lf 117108525670547) (lf 9482770506747171700960) (lf 117108525670547) (lf 117108525670547)) (node (lf 1417381) (lf 138554572243056) (lf 1417381) (lf 1417381)) (lf 117111747322053) (lf 140202833862815)) (node (node (lf 7969822190145161560200) (lf 3309881) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 29140413874196) (lf 129206509461699) (lf 62129454227529)) (node (node (lf 35736342732825) (lf 105564391079976) (lf 35736342732825) (lf 35736342732825)) (lf 34638576115739) (lf 1008921229322191048) (lf 132507057873125)) (node (node (lf 100617059360931) (lf 136352327729216) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309487) (lf 9150593986187843141784) (lf 132506789224625))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x324609c82fa915300a449b88a8991f1984646c58d0b85322e40686e099131d7441a4c878c562872642c8030a462022446c88d000d320e3158b8a95870afc0148ac311e924364a8890c99030a2c144831298ff017c17d48e592a223940fa4c7d9246242e4aa890a98f71c8c2fb882e98f31d6c5124c7780b204fc0474c75803603d2639c01b0bee03f2638c62b106531be24086f498db15dc35e4ab5956a00e2635c64b108531a623b86f098cf205c50d4c6582c204f40cf4c63832604840b94c6188b2155426b4c5f8b1a287262ec87d0afa202262dc4810de12d0604983208f430e5c0a08acc8f2b1e545a0479f8f3e00bc3d0491392a6244a62cc2e907ba0e1a62bcaad108a31561e689b898a700b401587a298a3187c30d8283081f05045708030881b103c01d840c989f190441b4c4d87ca312e33588469893262452b8a5d13ba311e15e83cd08353116152825a988714ac2e14c41805a00bc1dc4c3f82e2104261ec309028e023261dc5230afd30e61748c37878e0c4a61ac1d50de530ce4eb89d513b6161c56a4c3184f60ee2617c2e305c226da2ecc5d90b6530b63638a6a9857050431148ad92a622b2614c4530a0d309e0a38b2e928f254c4a34c2580720294459894b1191308e23484b298431d8c4194c1f857a1f9260ec7ab0ea1306e1e2884498331eac4224c178b1a19342e14c158cc22f3a609c64d17c130463898b38981f19444214c0d879a2112605c2e305f5302636386e2916322c401c4c078b1a1712602c0930b89300e2c6864d0b8930063b686e097ff16345ea4bfd8eb21bca5fdc8570e9d2fe6049805c97ef1db44194bf58fa61d3a5f9c08701fd2fc617082f897df017c5f6c4590b692fae5f3880697d307243724be78f56210a5f2c7590dc12c0e581803897c701b417e4be18ace1a7a5efc1c905f12f761e2884697b702d41ac80fc81cb03bc072805c97b306143504bd78b0a17125eac09d0b892f4e3d5880497a316142d14bcf8f5a210a5e6c6c70eb61b8a5e5c4690b4d2f263818afa978f16142d24bc58b0a204a5e1c5070c352f0642f883c977f195c4214bbd85d20c525ddc5670fc9119e23386e09773163c4444bb78c96186a5dac3c706292ece3ac8afe8417082c2104bb185e2204a5d7c63b10652eb631e8bab8b12162c55d4ba98d8e1d9423586e0974f21ac41e4ba585d2204a5d1c3d306252e86363875b0dfa1b825cfc17f00d2034a569c00711c622364aa888c911f223c2318ad2958f2b1c01c4b9d8922171a5cdc26908412e662b387de972f0b8418a4b9580d20bea5c9c06d16312e4619e8afc971f192c30f48a1914200a25c6c64b0d811b7636e85a697171d744194b898b0a2e1e03685a491171c0c5c14889911622225c2c06d05f52e0e23486e0970300e43dd88b5126e253248dc95312350ef6229851d09190eee1de802b07752dde4398b76966f15ec59b4b0d87662c325bfc5230a421bc25bdcb7b16fb1e6c41e4b7b962620f25bcc1990d7d2dce52885df14652dbe5b78b7313021c045064b738e1a1bfc4c54b6f96de298a3cec83d0f361e745b94b77907a2dd63cc879716e70ecc0184b71867e004c06c4b6f94261c1c4c84b6d941e1c1c4c64b6b8a9614fc4044b698f8a15cc4044b6786d6066c07e4b658be61b0a5b1c64b108d2d8633b86ba96bf192c5a64b5d90162d6e14f880096b307e41184b578eb21bc25aac64d0d4116e624185b896a70f745934b5187a621125a7c657169b0f4c4234b4b80720f9c459894b12092d260f087150efe1bca598c52d166124e61af8b20916f24e444cc039113222da5a3c5670d452d1640885a69687048c1cb4b418f2600c259fc65b10912cf637c8b3b8eb220d259cc4830de12cde3c9880a965f1e5c5974b35854e0102599c65b0d462cc62978842965f1e640184b2d88fe16ba465c95311952cae423853b10892ca601c810d115e23364aa88cc964f195c4234b258b8614e44214b238f66210a590c2d708712c7e24285b7163b0c1c37c4b1b8f8a15d44034b198b0a169a58bc6810a02189258ac4790b5d2c4e3ce803096230b8417e4b0f8ca2211a586c3b100612c2e24185ae961318ac41b4b0792a22392582c79110792c0e458891792a2245a580c79115ff21c441e48ef91a2252c4774afd85c60be257dc4690dc92be61d683ab00612bde2c3881295eb10fc28684eb08de246c4a9890895e71bdc37985250f2a00c2578c2570ead2bbe363875b0e812bb636387630e7d2bae3b1883495d313cc0204ae78a3e188a572c54b0c352b8e30d8ae18a3e20f256fc96900da269a552caa5000d2b761ca862495b706fc37c4ad98246187a56bc09d06292b5623485a295a722340034ab9800e072c55c4ad188060e5a567c3a915652b363a8875705062b2e28f803095930a9c0de4ac7915e2b160148ac3911e228a560c88b00ce22264448006957f140c3aa4abd80de2aee0038ab9805222244a988a0956f1bf43714ab5915a254c4904ab38f1e1e340184ab18a022abe343861a955b0f744224aab8eda20d2554c49f154f13f422b4aa5807222344aa88ae954722bc01c4aa188a61d3a54fc35d01f92a760e983089537021c2da4a9989062a5e0f086f6952b0cf44dc4a9393722a461a3897a951f2a344dc833d13312a36195833113392a2e5378a5f0dfa29b2544c13f0061) (q (ReplayFast.packedGroup 6 0x296c4d98a3d132a2a1c2c68d7086ff0dfc51d89851a82268a69fc6e315461d94562437f9a5234fc4da89a7134a16346c48c0f10260bbc17885c30b8a211c29c815907be0dfc4588617088a224269fc2e31ad635f44c38d3f149536361f08d8b87be2b1a6bec2e31ae716344094d6b9ad634a43638d7d1ae6261c5238d69129627ca6becd7d132d35ce3638d73131e35a46c2897e9ae307244a58d709af735a453b4d739296072440685991ae3211c2e18d790b8935ae17189891482252c2c68d709a9734a46a58a3f19da20644df4d4b9ad6352c5274d6b8b1a35cc6bd89b5164e0f746b54d898d8e26b46b48d87933a36161e68b269b07042455d4d7b9af626326c0cbcf132135ee6bd8d81164e2a1a6c0c2e30b1a204c3638b271afb252c6be4d7b85c616346bd88129aff22f44524d7982b20f7c4218539114e22fc46b8d7f0c221a840818d789aff0b8c31682ff15fa011419f80729af729c4363894b1af635f653d8d69140535ee40c83dd19f635a44e44d79830e0cfc57e4d77809a185a6bac3df108614e458184989ae7296c4c489a712960b8c6b8c9f51ad229546b2c6c71025357e519864d148535361718d5e895f112429585a3095e143c6b24d4385c6204a619cd43102a34a46a689dd13ae277c4cd89db13b2189c2c38c330b462f1c308860f095a118c03780671ae134ce699810a9ae3170c2e28d6d02a6204c08582e51adf22444674d4f88c612626a6cd291a9a26844d389a9134a268c31385870b461844307846908c604242e18d6d10260bbc6a74d6d8d96353a6b5c819133135366948d4d145a206467689bc9ad320f41d98ab29a9b0b8c6948d4d14a228cc5218d5f8c4e163440985a30c1e110c28685c31abe359e2988d6588de24246b1c913093135861ef83cd1a69357e2e18d5d895e1a7a6adc3df1849356646388b09aa320644e24d4d9aa235326abc81912f535466948a351aa2294a6aac8191385354e0c3889711ad3546313858705c6204c2d18bc70c1e1b24365846900ce170c6a7c5310932001c48c4d4d930e2dec1938d489a9733b46a4c8191381351e31c8d4588d6168a6a1ca6f13c226ac52f898d1a830b8c69fc34117bd34f64d2864d134534ee3268a529a7323540c34d3791a6061a69ac5870c4e1a7c3508b31114e235c0c3812f0c2134ce4668aa29a631a845998639158d34be6978347067a25e2697c97f06822672696cd2d066a0d044cc4d2d92f20cac4bd4d299a5234ac5208661146134ae3288657145d34a652e8a3f0c9a293a693c2e90625349612487529a4729643158a4a9a43150c2a684dc9a3f0f1c20d4d1d92fe1c044fe4d1b84ae1e820c0ca5914fa25cc350869f030205ec68cc5650abe2b1a68bc9e313f634561e383869a27131c26688049a2334444bd834b12b5344619b833512ad343e4e48763138934361a580130429342e52e862b149d34263ca8031090a1be2683c2a5055206f2682c9cd13ce33b45424d0399461d3a680c03f0a921d5c13b825899ff15342a4845699fb05bc0614cf18a9a12aa62acc5519e133ee1e683dd137131564238ced18a933d667a8a7b0ec629a267ccced13962f3c4e44cf782d6049267aca7b19de29a2679cc2d0ec61b82678c9d3169a26da677c6c70dc133866708a750ec6298a676c3dd108d33ae4f089c705d20f741c24ce98aa21f4c347c03b0d251a2e347803d0d15339e3f787f50e9d3396380870b14c9338e0f78316868b0d144bd832f12ad0d161a2832d12b533863ae876d14c1337e04285b299bb11f428185b70e9e09dc31187891511336e150804085b70b6c13e8cd984e21d4266bc45308f2334a4aac00912a93356016812499a71d3c13b87a899a31be449dc1b912752dee0e48afc92ab02044a9c30904fe079a4a8c50309f612242d7494b85c60ce45ef4941878e0cb420d493f8a06115a13bc74f04ee1d5a49ec185068a108249dc27303c924de1708cd2925b21d45bd490785323342014c9070051001e48380069183241c4604039926e00e244ac9371129236649b88d8914f252c45348979296225a449c94b1125243e4a5890e91672544459489192a2224247dc95111f5237e4a888de918f254446348bd92a222f244fc951113d1b464aa86d092532554496491d92aa2472475c95511d523764aa88dc9177255445d490192a62402474c95311d1230e4a988c28da324ec36848b592821b42459c93d0da122ae49f86d08b2f24a42cb4039916a00e2453c8b3007100a64558028914b22940144897914e00a2003c897000d225644a80069127224c00348919122001a5cfc33b173d31ee1b88c7a98e70dc46394b7990ea2de2614c51d1851334e40782eb039a1b8a668c27105b9333e0c2833b0839333601783c299972c3c50f4cc9803603f2663c7ad10893316280861a99871b0435d819b0bf93306280874e997f15442a18808997b200c2a2880a9977006c26e4cb98a02154a65bc32915ad32d61f188449967046c30f4cad8a3e1882457c01b01fd228e62787b7007222bc4aa88a3195a20d2658c53f195f146c2bf4cad8ed61da40144cab848e0ab2654c7890e9e14743784ca78b1a286a652c06101a5328e3c187850061328609c8836915b22b401c4c9f8f7e1e0c64ec4fb0e9d326e25b84b9087a11c264cc297052a0c4a64bc3e5192b19744234c93906e) (ReplayFast.packedGroup 6 0x1f7c421859b0b3e37e41c0869d02763462713cd951b020c9c1a0833913fe273471b884307662ddc41e8a7d15661eb453b4e0b913222c448c88c7014a019c5e584989b2b360417186031b2a105c7138e2f1c6637d46e482fd00da2dec00b83e107ba0f7c10686570f3a34c66d78a32841b382c0c38d30802f0b8c17e806d00ce37246fa8845108e197432d8e3d1c1a22b4551889b11a623cc45088cd1b9a061c08686a5071a15842b281af002e0b0c1064e3d851a0a4414a820d071a083c086870f119e227c00b4e3b9c2a273211dc23b071538e64e68e378cae385271ac28d052a083a719cb7b1c5138c61488ac69c5f105c1718603039207040e28df51c42389442083e107be34c4705818700da383459887b70d3e18e45d588a91157204c2d3844311553896423865b0cba21146fa81c105c638940e282e31b9a2a8c716c291070938966f68e250b12168c715c44310253896449889111a222c40868e249c531e745324e2795fa1e744c58df9038637dc7104e2585220e32711c8ad154622846e6846b0b5538866fa8843108a197432d83df1c1b22b44588aa31142373422f88911bdb162c03385a488bf162422f85a29b2b36546f68e0c9c3f0b8c17d80671ab30c5464c8d59014d385640f8a3a9c1b0b8c42383e107be0f346fa8dc91a62382c5c281869c17234c46a88ad1b9a3816598869e9b2b0b8c301897f079a2114423865d0cb637d417d8387070a019c6f54d819b02383419383391c163604193883d1c0a07246b8c759076635c437186c715663652706ce0d1c2a387c32b883d07662ddc5598e170f5a205c51b4e1f96ee35a470ec81919f1385670682e31c2a192c4208e1b870e040430f4e1988d21b9a477c10d11de091270bc817147138561be881918a9384e53187ad14c138464fd87ad13f938367068afc9c1f1b1c51b4e0d9b0207245568e051032315a705c8191371381640c8e049c13206467d4e07902e27c26b8c7011ae138163ce89c49c071f843ef82b51a3136066c08e018cae37fe40b89849bfb09343a84df796ee26443d68df69bf705f420e4df985c6072c132898b070a1e741e6897e9bef35a44c74df585c6319e03782fa98a30dfc6338c5114e137ce46688eb048a0e2c023810c9bc31e2c37c4ddd802612e2628c37d18a2265c5168a85068220f46f2828316f629a43ce87871bba0ee2628cc511bc137c63b785650fbd34fe36387b91a7d37864c18de11bdb192c6f24de985c60f346f44c519bda31441a0833913fe35ec3ce8b7714ca29f40e48ce51799314641e8d1d0c96314268ecded06fa211c1e68d1d16f61e746b48b7714c22f3c5314d1d907a0a0c3ac83b91bca05040a386230b6e152422c8c290f0e1e044fb8d1d1bdf07243734dd987662c3457085250c4637642db4ded9bca192c6c0c847079a25fc6b48b771b02263a633c37f18ce2a1c6efcd890cae205c51e4c6786fa319c6eb8a2c98cf377c63389829bd70a445944de985f60e1c20d8ccf083a011c09782b31bcf01cc45e88b098cf378432b8c669bcb314441e4de3981228926f0cde114421e746c389ee9bc307244a589ef16ee289c3808bcd1ad228926efc37d1baf20f41418c511bae1e1c3cd80311bbb05040a386230b6e376e2a48c289baf20f41418c511bae051c0188ae10c46376602c8cf69baf0a0c2d985b70bd61494244803108a630aa6eac6c909d9374e3d58c6a9b17161c2d186110c1e211c42181070a1a14d46c54dd18f7221126e7c7ad1559373631e86391589372e1a08dc985c6365a6e3c2fd1b8b20342cf86e4975707040e28baa9b87189c2c38b869b8316242c588889b7f18e46d24dbd816a03e26ddcd87133936e62ca88909b6f1df401489449b6b361c4bf4db3902e264a6d8c70f141936be40f89c497df1b945f782fc86ff294c1bf8a730ca229126d6c6cd0b26204a6d5c1870d490dfe1bf8a729b53060c35048b38bb616ba1bfc37f116633b440f89ce9b4f18a46d2c5610d3d22ce6c388b29b4706fc3794da18dee1bc414081e496ff2dfc2bf48b393f22ddc4594d9f932635f453e4d9d857a106a6cdc5af1b3312145864d97838a0be26b0c2150426069c0fb493d857a24f26a6ca750ace28426a5c91b114122ce42383cd1a962f3c536437f86fe22cc3698d291ac2297451f8a2d149e35344da4d619a52365c50d8a2f134628c42c386270b4a1844423806d020e35826cbcd2913562914529884707c20f7c1e6858d144634d63138b871a69365640c89c89b271e1c41e4d918c4e16926c7c62717c1362640c8ced139d361e1e688469afb0af419c841a9af30dbc4174d7787ba0c526b8cb7714d9352e4fc8d6914d530ce38886f2916716641bf86d31a5230cc5268a5b136628f44ca8a870b1a0b8c4598812986730cc4da89a7134a268c6c38d69135a2ddc4d787ad181d30ce5398a35131a34a46a58c329ad71d845624d4b8da6291442383cd07be0f84421880d0b3222cc4fa8d6914aa1b34367873b0f6e185c4588109112122ce42383cd07be0f84421880d0b86171422485391af222c40e08d4b116530ce17188130b1a29121bfcd2906fa30cc1bf8a67135229a45218a330b1a0b8c528898b0b32204c2e185c5108e210c29c844902b20f7c1e688b113ee35e46b481c114c2352e448873b1aed0dfe1be8c330b3234a46a5837f149a))) (q (ReplayFast.packedGroup 6 0x196c1ef8e3d1c6d08ee1718b870c3e37e4080823a9c7b01b419f82e31b960bf40e08e3c86ff26341bf8eb394463ab45374eb1846e1d42756c847079a0f7c1f08dcb1d5e08321bfc65706fe2ca640f8a1a86ff04ec75686571d62196c32e82e306fe0ce420d83870566180c6f68b2886ff195c301881f1476005e1a0837f002d3ab675686571d633854757c3411be93ab632b8ead004e207c51d83411cd53ab61e683df0cae196c32e881f147a27c443988ad147234644698daa9d5720d413383849d530f841ef8aa28ab7156c24a84b69d4b2cc429c84b69aef0ba46bb413b827626aa74cc38507120bc40864db38bda2c2a685c1850839111e29c8d5a827704ec2238db31a1620da6d9c44702763a946d98341064e3a646d98327088e04ec7548b091a913aa66d983410276111c7534c878c76321a753cd23106d36ce223813b1b663a964c48ea39612261a6d9c447027636cc733ce6714823a4e17188371ceb0e1c30388469ccf2bf40e082e305f637245bd8a4107be0f8441a88370a3218dc56288a9154623c44a186651d3639cc6d68b230ef5393631888369b6704ec39cc7391d2534de70286a1115a04d469b4739961239d2223cdb3132e111c193834113a2206454244479c9a36cc4cb8a5d0c0604ec223873882a7054c026810c8e7320dc17182fb00be37245168b7b14d2313c31f85b7114a120c45e83871432399c0238153029601cc00980d6888f39346d98a5d027628b44cb8447150a180c41b8c4f106a18fc39c4ea182b2053c06b473985c62bf46e482fb038222a402f88f10bb216cc2db8a3f0bde17ac22c897714320184739858f09261ce41c58e9f82aa399a39cc28f048a39f439c844e888f20dc62788350c7e28b45bd8a6905c62bf46e482fb03822294454805f117a23c42db8459090628643878e9b00e639cc00984b50892111c4094e9b808e012c1c58813051e39f26d9ce4d0c0604ec6d989891d363a7419383411d333a644e14e9d85c620dc41a85191b923a5409983869d370f744e18e8506823a6640c8a589d2f0b8c41b88350a3237245ca8e958c8e225c4974e8585c620dc41a8c911cab146432389311b9200a26d9c13b1d0a3a5471888470cae261472a8db29c63211c32d865d189e20dc41a863f05c62bf41c2884504da38c274ace8f064e0d0442386571c9e38e2749c8471c5b313c7164e8f8c063a3a716c65b0cba20dc31f8dc9158a38b45514e919afe01ca747c2e3106e313c1c388470c7e19747334e859d0a26326d2c63f1b493a362e485c300a20292464c3cd07be0f841718e8d106e313c41a8afd05f618fc136806111922b1444b88a11152210c55188d111d2250c45187b3021a1dec1c581c304893a3641b8c4f106a2bf431f826d1cfd3a167428e8b87ba37da744c0731d0f01142c885c49cff2b1473f8aa29d0b04ec7268e771cc30c8c1a0833f1cc228a2741c1c505fd398e2ad86a299bb28a45328e7919ba021403d85af0ea2003c242824d006139861ee89cd12e638dc1e683df07c20f1430182e3189e398441b88351086398c31f87590f56228c5628a7704ce1de41c58a650202043466e861f0c46010c3a88549001e06ec129832101620102740c3dd0cae393a73fc65b1c0a2cc431f8d530d4539f639b82449bef20644e34ca589f615fa464c3df07ba0f84171865b0cae1a6c4538aa311a223245628267071604346fb8ca49cf7120c37a4e798b6628a273bc6031ceb20dc31f8c4f07be0f841718afd1b92399c0e08ac511520e2c55188f10cb6091445188429ce72bf46e48e7183822aea737cdc9158939b62c8804d0b8939ae1e683df07c237245628aa30cb63982734c47d0b5d399e1718dc905f6225c0238e6591a2043263fcc7f0b65165e00080050b2d398646a8e611545398e46888cb114e234c32d8e619662061c3514e4d8276393472fce4714b939760a786a09c9b04ec7268e471cb138b642282e31c5935561938d549cb722b441b86430c8a37244504e5985c620d41c288450eb21cd411b87ab0ea2295272bc06f05fd39561c08d2c9c9b04ec1ee8e4d1c8e3552592c6691649394e29c85c29aaf0f746ab4e519032256a727c819102e26fa726ce4d1c8e2622726c3df07c2180c7238a591c970d041718837106a372c57e8df505f614640e080670b3a228445288911026232c47486cd021a3926122838a9c8f18ec41b4e058cb6381222fc8ad08be2a8a09dc13b1355376641e8dd91bc9391668c869e9c8726b43d689ae9c8322b45518dcd1bf216942d1846b08c62284032888c9c7f37e42d14e3d915a2a8c6e68e3d1bf2169271ec06b00c6117e450845f1119223e71988130dca0bbc4474e338d961b244464c498cae2f5a09dc13b1892296a717c5150b4d31264c48e2f13ea0ce45bd8a5106fa20f43c88c489c5f1e7452881c916ee20f46b48a570eb229543808c089c4f295c3d68a54827704ec5384e219b9a2e1c6fcc5890b1622326fbc04d015136564568aa3116222444508dcd08bd36060dd82589ab70f846ad4c519c4a2e421bfcdc91bea07047128e2107c20f7c420820c827731441bf813b14e5167e2c28a3e8b37280c1e389d0827736046ca8e27132634b4697813b108e0e0632b881f130904ee1ef83e10f3a262c17183b31bee2ddc41e89910eb22acc37e898f0d8e204c5d086e315de) (q (ReplayFast.packedGroup 6 0x38046ef813b002e26544378db49bbf005c09d8e071bbd3a8e0498bd69d1f16142e14e0790de21ac7034e1788921262703ce171d06195c7038e85879a35f2741c847079a27e270bc9fd079a2c9c70b4e6f867e38dc7374e7799da26e20bdc17b158d38e6023838c8e730b8c741423b8476186a00bc0170e7238e45148e4714b138e639c80171c723a9a733c77f0de1398645e80729cb309d43a84e398e72005c4c98e59064e296471c88470b32398272cca59132639dc5848a4a9c6322347544739802e1ce44c483411cce180c7188a1f1cb20f841ef8e4a9c6316641a086031d091ce639c88c98682263239cc0170e723a8c30188c91c611ce639c80169cef39dc7474ebf8df23af649d87549d7718f40378bc69d7323a41224d5b8c5a356a29ecac511422a8c44487b309ca14f2759ca770d8e2992756c3cd199d39ae2b38be1026e1a8a00bc01714a538f62b1875f0fbd02a60098b7101ae01840544d5b8206184200bca6f002e29c21bfc0130969005e00b898c847705ac3114017802e04ec6ad837f0276005c6ad823a9c4b061c1c0c8a711ad08ee42383cd06820f7c1f08ced047639ac1c088a711ae061c69ac6a30a221a821c0cd35108614e4599818711a6230c74683809ab7211c1e68d5b14da21cc4fc4e1f8e1e004c7524e038a2a1a7a6adc3411b96210c42387d70f66221471b8d5a9bd7025c446858f102611242e1437f86820dfa6f4c81f137534de40f89c68703207c1c04935827e0164045438193e221cc51c437f9b96210c3d98847079a0f7c1f0837e8477211c1e683df07c20b8c628823a86ff0dfc4538c5111ae0e0200bca6f14e224d41a186570ca2192c00b82e3027634dc4c3898518fe187c2eb810113020e1c32d865d07be0f34420803912fe23dc43989910ace1c243ef87e304d60afa69bc9350ca2005c69b8a450c960b8c70d4dab8232003a69bcdcb02760d0c71b82e318fe0f3432b865b1a6e27c46adce1f1d5134de42083df07ba196c32e85d71a6e1c2c7548d191c06207c56285171bba26ea69bc3cd07ba207c69ac9b910e6272a49ac935002d31461718c90926b195c32d865d0ca21664171813b126a34a44c38a4d103e0d044e08de907ba2ab44f98d59062a32644398001000601140288aa318a2292249aca710c96187c30d81010cae24d44c2881f18b225ea49ac3410cb619742cc82e31bd20e1c32b83dd126a26e45d5c81f13e124d617182fb00be16dc28e8b0c9157207c51c4017802e294a106c2e305f60e1c1c2806702ae37aa0c0cea91d5a1444562400587be0f741f08ea91ab6117c45888a7158a001448b89350cda16142e385a308ca126200bc13b041a005c42383e107be0f340c089871306161c69a4181908e0f341ef83e110863acc19f8181145628a450e89ef10e6372c51387b31c6e3aa45628d190c521a7a0c0cdc30302292c31e863911550dfe42383df07c20f34171823b9a6e0bea00bc6510cba196c4c38a4d143a292c6d58dcb1d5e005c1ef83cd1d52229c4f98dcd11ae21cc0c38a491a321a92106c13b04760dfc4c68847079a0f7c1f08843041a0cfc5d58a2b145227bc6e58873144e1ecc71b8aa31c3f2b142858b0c97570cfc42383cd07be0f84421863d0c7222ac54189ff10e629f43d98e1e915701b419f884707be0f8442182e31b960bf40e481c11c7a22a43db8bab115508361068a228703061c68c86a2841b18f45378847079a0f7c1f08dcb04190dfe171864b06fe187c080838707ba0e044bd437f8d32196c32e864b05c60dfc19f8e25145628a46e58de90c3e27bc0808e3710e6289c3858ead108a0e343d587ad0f6a08dc5128aa311d62b143a882450a2a1e1c0e081b50dca2882756c8411d521f7c722c5191589389619f865b0cba180c6d58a831c4a211466789ff10e629f43da8e1f9c3e2a8a712c33f0cb63aa470fcdc91b990dfe32b865b0cba192c171837f145628a450d83411b9637a430f89ef020221cc513881f137a0f745568d2719320e343d681ef16532a8c475824486ff180c59486570cb619741bf89cd07ba0c9c70f8aac86ff196c1bf4b298cae385432d860306ff372c6e68ea9002d08ee09d837d06fe08ec6768d0512f626f47228eac84770b8c32e865b0cae08ec4c9898312f634b41ee8aad1bda35646938c9900da2e1c55182fd034e37e211dc65b0cba180c1718b29067e08ec5158a29137a372c1ee8aad1bd227bc71b83151a4e3264439809503de2a8c51388cd11d61eb40868245071908ee3018dab150627341ee823b155936ae32d865d1c7a0f7c7124b298cae196c32e82e3165228ac51489bd06820f745568de913de356418a8c9910e60004001804500a22a8c5138c5185fa204c3d681c90da12ca63018a6f1d5e2ca400bc34118a2005a594c3410cb619741ee83df079a33ec4e78873115a39ac4e588d30aca36aa1bfc2e302760dfc5948eb91c8b211c1e683df07c20cfc0c08a2b145227bc6e58873144e38dc7224181867e211c1e683df07c23aec54189ff10e6372406381809d77381471e4b2985c62ca475cc99313063ade1a18b849c431e1c37c4b298cae38845944e3785c62e52710c6031c6e389211dcccf13fe21cc53e87b50c96197432d8aa30476388275aceb10709388619f806d15460b8c17e81c11c413896036833f05c6389417e4e378cba) (ReplayFast.packedGroup 6 0x34c245bc8b70cd934c6325883d0d76148c58645bf800a16fc7878e85103239da2dfc0051cfa36242df8e1c965307245e645bf90f635a2054cbcf14d500161718005132a264c4c880a912fe0f344238c47108a2cac3d587ad131e16fc4c587871d6916fe1718b91070a0e1c0e181cb02ae2ca210ac0671c6502a600289951cfa21d44c88697015208542df8984962724842b445bf90ea35a44c787ad155a207c4bd4215932a0b8c1be866b0cd219844c3879d1bb2262c4c185851026311c55189291c66019c6f685a708d61b6472b86488153264473e88751ad22f3c4c740059cfa08542df82151b3e29b45388e7d06fa02a43258005142a1c346988a3b162628a43ce8a65039235a453b86c715f52de65518ea91de92c4e2ea8b1316f21afc35d85b30b5e066c045852100161222698c64b0b7619845258e291bb2330c2aa8d6914ee1eb468ec75b0fbd0016002879d1a3a1eb45568d411a61311e1ef8ef4962717546cd4a098f362c4a002c3411b961c2c34b837d0cc21e745048d1d0f5a21146ba8dd9188e00142348ba09aeb0d045bd8a429a3b0d043ce8f0a800b37d43348e2f0009311e1a08ef8941319841a082e306fa28245068dd90392281417e806d1dfd2f6e0cd85e90d7d2b060a186c4815339f45378021158235a405442db88ca12ca054c8430f66211c1ef83e1179e33b420b8697142228dc67c82db154622b4458896f11a6231c0544ac190861ecc5e78f091582210c3d9884707be0f84676870b05c6288c2c28d7517ae170c2498a5f1dee382a560c84707be0f841a082e31a3a3bec6b481c9148e0bf42c68aa31d0e243e719881285b7066c2f08bda842b39f410a8f031e02311a10acd9f05c639f41be82db0c9629b410a8a83158228ec4878a651bca292c6bd8a290b0e35a46b28a76921f243c51d4ac18c9619845258dd91c5228a40e48dc50be62b026e2c1c90d7e066c560c973125b0cfc5f1421594e20d04171870b1cfa0854496879d14be072478882fd1b8a2b04409492d86822dec52f864b1dfa286c487c5dd16f224b210ac34105c61c2c32584ad0d2e08542c28813121e07247888ac18d921b2c560490f86820b8c2c288131bea19844878eff8cc219a41a08dcb0e16001477f8844921f16140368b890b4e110c28a846f0c92243c497421586821e7410a8ef996f62882447c50f1b1908562f286bb0aee2c32108c21504220a2416142db9b3e3be45388e7d06fa3c1c447897303360b6a78ec66f0d7d0b6e4238843179e34141e287ab14ee0d6421c83b3159a0a6416d4f1b8ad200a44934e5785c6395a560c2e31b9237d417e8ac111413c46235876f1bdd223e17183410e16211c4218bcf0f663c445118f0914be072417e8dc500ce223c7544f09876624b26bac84707c216146ba4f079e0e39f26bdcf091d9235ec5328ce508b21b1c78ac75b0dc13c1e19f82e3179e3c447834ef7867e38dc1718dc91d523bdc6c64e2f944201b45c485851c5e363245ac00711693c462f28b0b1e172dec77dcd6914c13be653f8847095a3be451c83dd1d853be61f082e306fa3be46bac5c3102611246ba4ef98b0a16345138dd91491367e73e8efb1df216fe7818c471e2216fc6cf870b1b923c547854f1988ca3c5e31785a29e2b0f3467d8bab079a257c1718697000a27bc789c5e918fd16fe7888f030b7e367e4ff83cd1b3d16fe6e48e371e161c2c1e689ed00263c142df4f119e060b8c53e89fd079a37245c882fb070e0e1459588450382055c0238131052200e44538aa3111a23c446882451b5a0432623cf031e1e311c4fc4f0f9b0e27f2786c5e90c361af428084fb0b013c165988537096d16fe4208d8d0ac61f7c28b8ddc81531c2c1a082e3002638dc737818b0ac6035c05484b71bd616fc0e088130366084277dce7d1df63be47808f0386820ce44ff4f019e023c0c7828f0b9b3a27e2782c3cd19f627fc1a0870b1b962eac1e682e30d2e00147824f098bba2c2a781c33f05c63c0c783ce8114453c164f78f038bca31fa780c2e30d2e29f44fe8341079a3c0417d8387070a2cac422841d026a055c14883809e0329f41a08b7b14c60b8c17d8e8100be289c2dcc5e50b713bfe1a08df50419060603685a6800b19843348df5030237b40024efd8bca2c2a77dcefb108d367e6cf89fe9df70f344fc8ef990ea29c277bc1c90ede0bf437180611c653bd63da88449de73bb462788a11de318fc3b9883282f7159c5f08da50d4619040bd4eef989e36944504eed8eea20d2775c26d10693ba61ef83e1113236344a787bb1dcf1dac41a4e7d9cfa26aa772c5af1dc7114c28e84889dc3187c76fc9350b6d3b7636788129db71b344094ed990263b5e36688909dab0b8c63f4ed3892638b2768c18302721a82767c8c31112124c7464ecd89063b22765c05f0b6d3b262eb85ae9d8f01140534ec58bb616ca760c5ed0b6939f600b8a7287030e040c44017802e294a6ffc2e31d0106d60da8e7c9bbf0b8c6abc607070d04ee45488f105c6377a00bc13b002e355c5938dfe9aaf005c09d8d569d3f1bcc37c8717090d3a0619f8b849bbf2bf474f8dde9c5b163c2e1413b802e04ec7608e811bee0c9c7164ec3903e272a6dac3dd1b693b0670080169d4f1ed412288a911e1381e1938db49c0333b46fb4ddf871607041224db59032272a09dc0171bbe)))) (q (q (ReplayFast.packedGroup 6 0x29945068a330a7a35c474b4e0b867e0f7c1f08dcb106e20d471b8519141e004c3878e0b10863c1441b88350a32372c6c64e0b9c3e2b1a6f9c33f1daa3be25b0c57516c137ae43e857d0e261374362880b1002153c0c98dbd859e01026cdce7d19ba0cfc25b82e30d2e2bf46e482fb037e017c6de85b3067e28a4502853d108620dc74b8e1f1b3536f63898b3b0de512de74584b69aaf11642d744b7879a0f7466e87d705c639f46ab8dbd139e2804541834105f20bec0e0805f096e28ac5c2806712ea17cc2f0819b06b2008450b8a3d01ea16140498bd70b8e19a42498e30896f372c1a085e912ea38dc25b4dbd879a37ac43883cd07ba0f8417183411b962dec17c82fb038236f4757806d00ce2c044fb896b161a17cc2f0819b0a1615ec5068a330d8222843258ece9b7b0d0417182f903822dec43883cd06fa2c044fb8a210baa17a46ec8a3312d6290c6f98dbd1085223e3328842896f0f341ef83dd07c217942ea8a17147a1c3c00984b7092a22c401c8b0711ee0b0c6b044b7896e12d4598888e9bc71d643c08de29be7288452185d50cc228ca6abc3cd19ba0b8c73e8d571c162a0c4ff8871161a15ec362819b1be538760e482fc9c170f341ee83c505c60df41a08b851c16273c500897510fa38560cd8359087209ec1e081470d8a03fc2be80209c170b8c1a08b8516f60f34580887113ee25ac586819b1c1315ec3624e078b0e18426abc3cd19ba355c5418deb96ee27fa6efc0570115355e1a083cd19ba39f45bd8d751aad371616a88069b7b16342e285c31bd614e47544db58cde37926abca2b13de2884438879c99bb00144c64b29870a09960d48265048924b624c85c6888f1bf44c5413b835a073a002c0051cfa04ec7008b29125a111c1938df6888f36f42234bfd837e2ff2496cb291c020b8c34b892d0bea179c2ef8d57067e33744b14d5785c6355c66eccdd0cd23a044b24d5792c6286c3308e96925b38045948d571259362e03388909aaf0f7466e86691c9d24b67008d5707ba0cfc728864b1c1221ec4964d579c022ca434b8837106a3bb43b98c51180b3a543328d8c965338046da8b291c0e20dc41a86430c8a37244548943180a2dec3bd4c0585c61ce2594ce07088f1a5c41b8ddf1d3904ee0028e7d088e362c09d8c051652371419f89730bc217a451d8a290cd619a45bcc8371dda19143218b78965304ec5948d569b8b04ec70a8b299652371419f89730bc217a451d8a290cd23372594c3cd07be0f8434b86650cc222b451d88d30bba17842ea8a1512e62ca45144dc585c6371466e86691c1537ce74089729b8b1a5c51485e91d2e25ca602cd8b0276301419389cd1b8a362c09d8327139a192c40f8a3b0cd619a45258f03106e20d477687730eda1d745328a771be619145bccac516f130166028e1d1aaf0b8c6ab88369c3b362c70ac6971d3a36f61718387188e2cac0ab8e5a980b362c09d8837106a3bb43b6875d14ee36f46028a649b7b292c3328d9a980b0f344ff83dd139a192c6f98dbd180937ce5148e790c3e2c2c49a819b1e1937163308e149b7b19a470a413b85c60d0441b88351dda0be46238c510ee61d740e0813b070a3a9c422413b98a20b8c450813b11d2181c7244d8b85c61a5c53e834116f6372c41b883518a2146445489430ef614f439cc3850e6a211229ec837106a14641a08c5107c20f7c6c686651c963952223c0051cfa362c2238dc5108e1ce429e833f12e617a46de453d8e7214f45918df31d5114f61718a290a7a382e7408a3b0bc225ca6f9c5e912e639bc3b988348e730d0439c4dc594fa0d045bd8dcb106e20d4423884318a214646c688a90f6e250c3bd4d8b9e063c3c39cc739108d1b461ef83e11b963abc72586311b15111e0028e7d088e1b4442383dd0e720d0471d473990861ecc6e48837106a31443b98d8c8da339f400284470da20d0419f89730336211c36883410e7236f651488430f66337641b8eed180b19143218d8c8e731b441a0833f12e60c8c1718cdd1496163442187b30e72017c60280f88e731ce46cfc8371b3718d431b8d8c99bb16641a0833f12e616cc02f80850b5e0bfc0e48a65090a00c45328843179e1eac53b878b19b91b46423853d9b36163457e81c11b922dec42187b31d5223ac5e783df07c20b8c17d8813106e20d4368844918a218d43ec8e9b0a79366e42187b3179e0f7c1f08afd0382372475482e305f620dc6288df29b1304240818072888f29f42238a391aea289c1a082e305f63a0402f89710336362467689ca9b130d646de444786820b8c6ba8a270b0a0bec7408bd71d0e170c4238ced088e210a6bac3411da935c62c688370b86210c09c8635092a3ba2002c005131934c615b841a925b066c35f45bf86762e12002c0051cfa16fc4968d3114fe3a145004d318c960df44368d711a62177c2f88d891aea3a144f84d89907a310414183b90282051431086c11af714fc2c04d758cc23a144f94d7185c634c42fa85e712e23a045134d3190da192c1be86bf107a05145b9c283077124b64968a7096df243c5514b2980da0cfc6fa818b16e124b6171869714da34c42fa85e70bbe17c47848b6f16522dcc4b28a1b039224b2594cf091a6217c42fa887b0cd619a4594833f064e25ac0e48d7110792ca678587ad188e2ca44b58a0d154638f47374d3190f6) (q (ReplayFast.packedGroup 6 0x17a45f9503f85c20bea81ececb05f540ee31b86351589335e23e8cd6a0731f4c3a850378012049281ac847206705642e250318c8a20da817c83504d61082816c64308ca168a7e6c2b71f9940ae3da8cb4a053026c33585c49ca714ec7294b5788b22d5a813c76d20214096296853b0fbd408e3d68c0ca0433c345f1501f8a06186a80ec2bd0841406e270861aa0331eb45a84b4586862e140368b449b23161c6c8501784d6106a80ac7db083532866508300a02718c45c550118c6220ca807c63b171536e637f8db8a01b048c311500b840e08ba424c3e30f6a2122804c05f0601401e07f80fd00ae0312802c45916ae20ca801c34b00260352800c0870b653ffe26e8e6f09bd3ff616b88029ff71d6c39f4ff984ae1d527f8c309028e3fc27fbc3a1074600c27fac3090de61bdc0a38ff38a4a3fc614180309c171bec70586f2929f22644a74fef8cae210c2e1853909312b263a4828115921e8277ac28b1de93fb61b38369003936e63ad8b828b27164c6dc4feb85de204a699c6170c1e05540998d329fd320f41d48b2e9fcf0edc5594fe58afa179435d44678eee119a561cc4f0c7e3bb45614fe3906e3f8634d841c9fbf21145958f7d051a2a8a7eec57d10fa1b127edc029128a1dea7ecc6d71c3d3b5676a861e9faf0b8419283129fab159431c8fb49fa7060c31e86a09fa3051c0454fcf946a0c5404e896c9f9b0aec5634e2d887a38b27e5c52509113f2633088429f8f17b40454fc58bda03da7e1c51d0a093f0613d82dc9f7f05040924fbd84e609627ddc32b17e135d62968d749f7306bc0fa4fb78cd60f5c4244fb58cae1a7a7d9c86110792ae62358463157114de2e385370b893ec643a8d689f5f070c17282fc9f5b0d5c1904fab813a034a383c06d0e0d3ea62f88f429f4f1c7c4174fa58cc2361a7ccc0131bba3dcc25a47eb8fd61b02383c7071f313e8e0e583009f430bc41c2415f820e0f2c0af4f9f8c6e20da7abcf5704013e760c984389f3709643a84f5785523d5a7c9c58d1f253e660e48e1d101e2bea7cbc45d0d921b927cac64d1d0d3e4e33085c49f232cc42b64f8d8c763e327c7c2b71a313e365c28811170d3e2e1eb8ac69f1319844234f878a9e21727c2c63b17a13e0e2c285c69f03186c7bfc5510e9d3df60a78151108d3dee0368f689ef3064c35e4f7786a60c22144c293051106c60d881a705f10a26144841a9eeb0bb42c588129ee714ac2b64f718d4a14b42b54f6f88b62aea7b6c469111620342d34f6b88c6168a7b4c5870c6216927b3c5670fc53d9624b8ad395a607d27b1c2f91ec309a420d4f5f80ce01527aec18308393d6e12a83969eb3237c0e74f5785421d427aac2550ead3d4e155841295a309545684f5183e20c4a7a7c2e1064a0f4405183149ce307147384f4d8cd212542e14f4b864a0f1c20e4f49908e2cac45b4f47854a0e5a7a2c58d0c9a2f527a1c8790e3a20ba7a0c7b711593cfe598856887cb0f9418a815b108d3cf63bb8def0a2a20ca04cc09906293cee32188329e73083474a4e498bea392221fc43f09d53cde05185c49e6b1a2430d4f338242187a798c3cb1bf53cbe1f08c94967f1ecc59f4f2d8f6619a44244f2b8a1e14445e84f29883a04dc09a8bc69e4f0adc64c87e09e4b19a45914f2383fa0fd41904f2183960be278fc3e319322112788c2550ea13c1e78388329e1f204c786c6d90b4d3c2e2d082fc9e0f204c36a85a29e0b1c140e486e29e071b2436588889e030af44a0416381fe03ec0b181a09dff1e043a74efb8b0a2b5277cc06f1def11ac2318aba9dd316145ea4ed58a92188a0b2c16503413b3e2ea85b29813072c6044eaf8f161e240184ea7805a00ac3d34e9d8e3a137a74dc3b5076e00c274bc52510793a2e6eb8e85907a0e9c1d4852500613a0608d86229cef15f426e4e6f88a212aa72dc57d0d89395e3d588029cab0e5c13a83c29c9f09d41cb4e4b82c21af271dc1e10de538be15e870b0fc51c063808cee9c531b8c70fc80f05f125462d9893512a2188a70ac1650339382e0f08dff8f161e241848df3828e00c255cc1c3157137ae3bc88349b971b2c1728812817b059c05e4d9b8a6e35d60ae8aa29ae30c541498316980b163c24985c696f701844b0c2e705f51b4637586ed0a4d14f623f8ec8896f12dc66e87d71cfa35d46028a6f0d2e372c29e86d116f62582602c37d10620eec43e8a6f07be0f843eb8d9b1c5225861a0883718a20b8c17d88351b961a5c6f589610bc217a450d8a051caa14f46b849619bd620dc41a85190682314417182fb1b961a5c4b189610baa301472a8d7112c937ae2f985e512c5366e41a87591b961a5c705857d0e2620043d5853d108535d666e8e7d06fa12dc41883bb10fa0f741e28d751bd635046cd89cc9bd735d466e8e7d06fa12dc41883bb10fa0f741e289c51b37366c70a8e1e9b3735d46ff8df29aeb337473e837d096e20c41dd887d07ba0f146cd8d75139a38544b94d75896e38bc6cd8cdd1cfa0df425b8831077621f41ee83c51bd600846ba8e3a9c93066c07f4e3b877626f44b18359033610e407f827b028e0f026f5c37d106237ac1dd4d9b85c63a046cd4e318e6e0e2a717c3df07c238a67268e4a9bd739f466e887d0afa20d43ac86c5033600746f54e1f92e635044b54b7b85c61a5c19f8ef90bca17545bd8dc905f6) (ReplayFast.packedGroup 6 0x297a8e9c8650d7547468e48a70a39f1b945344be9931a2fa452f51cd85b2472e4418806a393294c8e3ce471445471638c91b4a3871bec8e0ca71235229b28ded1bd237f29b40548a72a37b46ec53951a3a34628ca8ddca530cae28d28dcca811472195c52b51b7a0ee29aa8dac819040a06f278aca7f14f23c5453351b3985a297a8d8d1b1147d46be8d78a7ca32b465453f8a87147a29e483b8a5aa32b46548d88b2714a546c652e8f85145946be53b8a29201e29628d6c63b0b45467e51c8a570cae467a8d5ca3b0cae29628d4c0a919e9469e53c8bcd14cd469641e839f1109468e32b8a50a34318ec528519f908e2a028cec6c70dc9466e5108a25144e2e8451451999476465e5198a39174228da8caca31143628e48078a36a3270e4476a5191a31a2a0a8c7c63b13e9462e8c589b0a31b29fc53c8ba114cd462e4d789ad174226a28c4c4c70a42121a8c3cc6b0c35461601884fb1a05460e3a887831fed46061538412a2ff059c02d80c4a2fb29c43188a44a2f700b401783c0a2f30f641ed8aa29c1321f47045177859645d61fa8438a13b2bec6f685ab213a168a8b9ced51852188a8b8c83d0f0e28240a0814722df3b543118c290b6d45b64038801053209c438a82d8a2d72f442d18587145d45a623984d922cf146c22b4b658afa2d928b2c71521e12d5e3ef8b570965458e2ed90009b07040c6c14d9d868e36728b0c3bd09b1457e42f903aa2bb0484020515b86b20c828acc01f0455455e47b82c0a2ab061455582c0a2a7070c444515183fa0c828a7c6a90b5d4536165822aa297061452e5149853a201a8a3c2d104b94516404880104fa0b628a1c8df1149450628190e0a27f05140ce513d8e1626327b9c4b51ee612e289dc233046209e416e5139806212142d751378bd216ca89ac1db061144ce25185d2a263008407d80f50d6e17e286cc67521b144be16688049e831ee47a042db9e560b6a896c61f0c36046c27d80309c8b106c20e8835106e09ac7ef81371c8944ae1a48d0aa25344a44af833112b544a61a483371371449e4b7834913f538563628e150d7542ae31390aaa24b064420480b102e5448e0ea86f6a07720f43cb8e9a9b3f40ec6cf91218f66223a6cfceed1b3d40ee6238eed108e2cac3338aa3207620da88fc01d09ad3ae61e38eb8a23b094c020511b879a0e1288cc1fb0e59445e3fd86bea22b0e741cd8030a2270ea4888c3a70061443e41e910d87522822885c4e3158d442642f8fe8a20f21c47f45105930a0d1c4f85103908a2cac5c051019356288c4c6896d20ba283a5d1c32d05d607bc5d150ff8f8243f63e18040a1f701ec83150f994be1c144c650f784fe07a287ac06105f543ce3438689008143c60f08e3b0dee14947f850ef95020f4c4fe4eb986623ae2876c3c71d7143ae5598750a1d300c43f5c4f70c351fa63f487eaa1cf0f4c1ee8a0121cb0e644f450e38b6616dc2f28488a1c31d543a782a504b1437e42c874ea1bb0a8c12c4fe79fce20f286dc86f1ad13e9e1b688791f4d13fe00684ff04b5436627d90d78062435608a861ea1a7075468350a182ce42823fcc6bf0ff21af2868c1430339433e3ae89aca19b05c48654c238e06308a865c1690c3d43261278750a11b1c8484650c7866e2662862c1712165430e15d841a926f228445288ad11be24dc7934eb985d220dc41a8eed1a4e0e1c1c2851902661d744508289035e3ae22fdc01b0bf54306390880aa17f0ff484840b98172003a85ec371115d42ee055800ea17309c416c50b78d5e06646518806984318ec61050b58a9a2cd2859c671008142c642388430c1e0a5c29a8b80a15f15f42f886baa15b1c742f884d4a157193434f50a9864a2ed2853c9df039225f2852c325067225ea851c9e50eda277a850c05b0249427e19783c71a153e3651189ab14a627e47c6896c990f321c50f8631148142762c481c31579426e29f851b0b0542661de861aa12f0c941708ad6a12b12ac849c4db09ba1484246509187f60102847c01b0469423600d8232a1170aa40204cf3990e20ca257c80d095d12de17984b6800b082400247018eb61c0266ec83f19b9005e179801698131cbc67947cf8ece30223e6c7cd007e1f3a25bc209096d001641f800499bb0bcc66e4017907e005a844c2e317093fee3638ffa9b2f0ce46cb4d6d889a35b2680c5511a0134363878d0c9b731b1c6dc4f2386ae3c8a6c0c81514e506d613381b485430a846c050458a8e41127dec1b91f7902f602d80bc8a83136c2a084dea10f079437c5085890616da841c3dd1a4d42060c28faaa0ff00240ed8c3c97e30c945f8507d90de20f283dc06105f941e6614861aa0ef195c5e7408b8012022a591c65b164541d62f184dea0e701b419482faa0e3021c837c365061141b6326860ea0d70f4c7eb506990f235e20f3c1b903cd419e04385b6a0cb095c3a850638bda16ca830c009011d417e02d861e977b0f1c5de505d86ca17b404388ae85831074210828b0581416e171903c9917322c2d1494f85c20c5a3dec94f0f792f3637e8bcca0b3157c3d987dea0af0b8465b50558016022a829c5190a261a92731c65b1cc5414602282fa9f1b0cec7c6504f8c563082826c7711141412e41485aea09308d411981b703d1411e3288b4ca08b115425250438f0220f256dc75915b5410609b841c97e7))) (q (ReplayFast.packedGroup 6 0x12228f3d1e714714aa65d08a24a54f466c5e89198a54b1c5439084889c1f383c51952a38f722b1a950c0bd0ba54a7e34387c919714a76127929b8f7e1d4294cd1db14bd4a5e3a887550a021f4a94ac83714794a4e4e4875d13953e367c68a70a47b48f451f5291977e2762947c81f13b14a362e98820a51721bc3ce52899cfa27aa943c2e31d6d4a165158bd11479105601e8414a507276404e895ca50320dc538527fa3ae29ca93ed24b14e549ee0de800ea4f3275c5168cdd134149de431879ca4eb0d54184527396a62a1a938ce7d14e6276459389dca4db05b40b4926980ba003a8a4c2ab2291497643c8dc4882b00fc20a50cba40e432a92ac81d08151c064c6870114bd464e9038832a19720cc78a431ba3260c6c934925d240a432c23e90cd24aa49ba560cac10b65498628e8754a1970c6c92e920524d2464c865817124524984935c477001d4986865817106364814924874f0aa2010292ed26d219a49a4865925d24520c6c8c992611dc649aa937cad9001d49b6934831b077a49ae3aa83950c4549a618d92052326432c0b88d010081499e0b88040a1970c6c90290cb24cb33140205259a49249642435263a03e003a930c475001d497e30d861f1dc648648fa525da40a0c6a92dc9eb181626d292cc02f21c1495e8b991df8246003a18dd1930636495c8fe91f1245221cc8ef5257807e30a48ef5255801e48a60208549201946c68d88a86a443403400751f195b221cc30d431ba452488418d440d94ee491c541431b881a48a418d91f1090a2be41e2925394e626ac5358a7124a32784171924f8e7220d291dd1e90b0a48ea926c8370c7628946448a26a49726ac66e89e0863747c48fe831b082a00fc61483c5232a186a91fd241150d43168628a86a32b192c91f50c594f628b4540900f14b910be071822a863747c491491fd081a1bb41e2845907ea207c18d842f232a1c4c8625195a492188c08092190612192c42389eb23e626d2217c61b24921c4c21750c5878a43148ca520993ce2a149048992885f0f1422c8c290a7e4924266842e9c87390c4da52498a3a114c2435247991229f2922c9e9150e265400289b2a48329ec6448a80a3e348a420683c507f24904242917302022be48f89243985e26aa920c3f9078a116440d885b10a2186c30f8c290a3a114c29f8101090e133435d8a7115f2294c51a8f8513ae26846178386a46b279c8f989b0a45348a43259235078a48fe4238a72a47b276466e89a2a4771d7451b5229a3fa48d49148410a47329ec3ae8a80a46b216c91a5237a3ca27645ea895ca3fb00f461491fca46b207430f861b02d230a490fc03f08151036206839122e541f644188070e4921ce229800e881b21cc866907d22e620f490c84270b661334771861b10aa1aa4208921f081948ce853899aa463273c907c9b3147a415c4ba520193a20cac4da507da41e21cc1e2845920fa480290fc03f243d48be90c9172a45b45cc90c85b2a4571a9c3548806a45300fc83c522580b602fa907c85b241d486e26485210afd483e4399201a2e605a490c861b0a3a114c8fa848890e721cc1de91df8722188a54aca95139a0c944ff4a95951a2a5283ec64b240121ce1de91fd242a116490d91df244a1044020861b0c961544439907d078a483a913c9e313be279c5d089e490e7108c4395225877a47f491251df877a47f41e284590df6477c1de9225955e010290ec2e31789486e90d921d2443109c41e487390e6201a90ec3bd0c36486c90e840d103200ec1de921b0c364874206864b053a0aac01f9215078a1164910920ea44705048505221900e21c490fc81f0d25487642a883ca4370ef430d864b078a116437d885b23b9486602c91faa35f46bc5414ce199c220d266ac48b091e002c66a52158992148424752038a42201a8f1c02d005e0efa8c9d193219a01048f19215240a480a90ac6ed2429485e38e88070a421222901d1e3232643340209215080630a430d864b08b2480a907c8472419480637d91dca3c7464c866804105462cd48f186ed0379478e902803b23c6002490084cd0b6647ec8b95201a32630a400692010911481e670920f14cd480e0df83c50df6480a8f1d193001a478c90386ed24224854020812102e2187461484fb04ae121c3a887130fa54856153921384a206f2908c403080a0102903d1e323260f1422c83bd1ff2186c0b88041166a100c903520f94f21d6c53f520d950a482e5348a7b17422a02903c2510c961bec0de81bf2407211c534919d14f51c06536870114d5478e8c992030dda478c6149205008205c490290cb0081481615582a30ea1478e8f1920702e24812904c0051361481e30e8115240b010459a82a30379480e006848d077a480601691e2a3ff21f440351e3a3c647f60b881690c39478e00491e2a3f704fc09251f99cfa27828a3c72d22320d5c0de9147045547de0e981bca327464c01e80091f7e3b528fac4cd0b6547ce1718386a3e30e1c4f051ef837a2074102442fa32a1aec21786bca3db26344fc8d7d135547ae07d80fd0286023a8f4ca270b0a28e28f3ca27135e2e4c4b851e593b216144eb51a1a34228828f1c1250c4547863438620a3bf186c32591dd908e33d28edd1b30dca30244d681c9131d10ae2158429100d47663b18f04a3af46ec4234cf599ea2a1a8ead1b30dca) (q (ReplayFast.packedGroup 6 0x2f5c7238a30a6a3289c4de89ef21da275a9a7ca310c76286a9a6cab1063621749a5c7cb00812fee5fd861aa69349249a3d33100814bc697892f2a68330a401f802b023209740de8872a67f30a4980868710b94bce538924d14a54bc60e387132492121c30d85210d0e01043e3884f100e0b3c8f1525ba286073285cc9fd078e272a84cd34113793e6e2d381390b45392e17489cc838f3e6c0e39099007a08ec61484fb1dc62c3426684c9107a42e444286751c96187a85ccf9b213208ec1de8ee3099a16cc41e803d185213ec344884d25e142667cd81c7267e4bcc84c90b9107a497c354864b0ce216cc02f92f5028e13ec77180311d36134413d827f04ea1c9c87587ab211608ac191884324b542e699f848d077a00b401786232172049299dca3b14524cec4e65345947e28b44e88ee912ed48de91b89b6a5e74cfc7cd81c70e4a4bcc23f883d24be2c344278884a687015c0075341878e27ba8a8c35322a14cfe7cd92c50c96071c22c9339241a4cf69578842a6773ba44b952a9a552288299cc84f10794cde31d8a52a5ef0d7c18450cb824a44742a886209f373e6c86586752596187c26684c91c95432e0e390cb1f36426497b864b0ce21c94266804126620ef402085b325c64cca99ac32110414cce99884fb261a1d4412492faa6631d3c1528754a5ef186c92f83bca53f0cac1a1895aa35f277c55689c4a13319cc965861b0c3e133426483bd0d7a058492f4f9ba196071c18d92f721324a7c8d7803d00761a140b787d32662396401d8f9aa663192c6fe8751054229c44108fad14e627e46c390a3106946be0e390cb21324a7c8d78ce919821a4a8d7c1c721961c9484c929f235d4cbe67689e4a65b278467689c6a35f13348d7847f0b661a040208df30c9609249718750a6570924993800ea63f0bf44d5529f838e432c39284cd0976132494f90990d1246bc23f85b3263e4ca69928030a64f07e40de5325a5da0102990c9c5264226a2991c9cb135e4c8619582faa63f01fc98ec0410f964ae6986800ea35f12341de802d005e4ae284cc1c7219646bc392909908fe133498a531b83a206f298cc9e918ae2a1a7e2cfc501f60dac0d0531780761f4c97753158c3614042d9925f25e24c4e01d87d2a5db1f2c96ec2490ea14a9e020928d823e003a8d7d0cb0c3e186c97b81c70e4a133484c847f063616cc92f92f1151201640b0874d001e074440e884d037a087c10e843914de29c441a90a3235a27145318eb913ed46b63b68a6c9e2b481c78a518da40e20d48c651a9a40e11641de861b0ce646bc953918d23421b84677880d144a46b452a50cb838e0c6c97b90cb26264b0a8cdd2dd13c5464644086c102c20672865d28d08b21bec246848b242a0ef401684cd0c36188c11d90a1219619c4337804110423c8c0fe88811c2a0d7419050cb8c96466c8c891b3219618ec8d48a56a51b4bb49469313899a1c92976d20708b21bec1de861b236619cc78ad0cb1e2a1b848d052c3a5da4b0a980c54b185142ce33a90b2a5ef071c393528da58645cc2d98689243149c673e92711b7b274c1e989b6838f4a346de81c725ee08ec27d8ee3254a1334980931195f247e2980c1931fb94bde0e392f726014c3e1c589eaa5ff16cc97a850125fe4c3688e8750a61705bc02e528d838e4a3497bd2a50e4200b4017851d25724b2a977c115023e4bba946cdbd0e5612ec26692f7260208ec1de85b3251a4c263428820a51b187c09f90a125194bde6de81c70e561334979847f0b66207c98092f70f561fbc984867526054c269689303a60e4c0c4f0530794064c164f88bbf13e94c0e6068a72a5ef4bc433a92f723f14c060e3872b099a4bcc2d992f50a0211fc87e8751223a4bfe97d92fd8492010297dc03125f301fc00752f781120204977d2ef00614bd630d92eb0c454bce24683bd005a00bc30d92b98c4633dc85cc00921c136f60e387bf06362ac495c84c92172219c42e88070d1236f285cd2b90e42132426681c70f7e1d3c3a884fb077a16cc978884f100e0a6485c52f18c3e2a2402c92ef9bfa003a974ca3714aa4b1c59341c7a5be2bfc0e352c187ba26f2916c1c912f5071e96f92c525d21334976848d005e0ef4311802d19ee002412f922d0e420c6c37d81c7040620840b58681008220f43f792c0838f4bb40e38a72a5db45cc2d992eb82d648620e3c64b08b212341de850b0c4605ac40f86930a52211c5bb92c7259e4674511898d13c2294c4fc81c71fa63632974d2df258a192c916831b1dc61224311802d16ee040467b90a1188201649738c5513d627445018d1585d23452973c72b06a63ddc10d8320a5cb21f41678beaa5c71eac970c84314e54b7e22c92d78df64b5a96ec3dd13914b6e6048a70a5b32a3454a8998a5af297c53892d5981229aa969c9e907ba273a968c4cd09921aea967c9df079a27da966c98d13c212dc4d552cb9dc6186a964c9e9079a2802963c9e3079a27ea916cbc12572133426491d3103648b295fc2cf100d474e33991d2a45b1bec9628689245a29c422c92bea58b4264961c61b24be00f461452c18ffa0ab295fd2bb18124af65108a3323422f4295dca251c8e295295ccee309121cac2908aaf1e6a186c02087c7059a4ade4278806a56b0f1c4fb52b394e64ac642292af94da1eb453552ad8ce2154a955c7110e3a) (ReplayFast.packedGroup 6 0x14047c04f7f8a023dfa8acc3cd21eb277432b89d8a197475c682c9f919b70f344f04c1da62e4862561c33d1c8912ee440861f0d8204f48c844a584f60f02034cc1d19b603940e386ed0df612ec3968d9b090a1294561864b1a0a192c57c8603244616cc0348751046e09d4018812d265a480492189eb15022a1c4da89d1261e4d0402382fa80d3192c921872f0c061eac674855122b2176c3e9908b003e0a14165822b0646210c86589eb15022a1c52e89b513a225dc779806915fa43d447482652681488e921805f028e0f0413a87510f56432c4219200a197210c751c2fb13692b0e57c8209082e186c30f850102024c5c0a0804107820a1413082750ea21eac92190cb106e3a8c4218a8114ba28645618f66a19727a454392d3070d3a8e41a88370a323a8c422815d219619048d8c65b158d432e4ee8c5913853a8e5408a5d15861a643f144a59ef2129475188209fc7314474a4ea38cde17548d84d9ba492121c92c874f0eaa4cc40168009219600f43e944bb983a039466d81c7099a12ec99588210cde46c260ed1e319b603940e386ed0da6116437d8c1d0e5a121c75182090776478c397882122b2488c04083090b660c8c2e5861f24ca050414283bf04c209d43a887ab1b36279c62b8a849b374c649aa8835106e146432088a9158a23dc4a1877b1b3631544f58a031d7227426cdc6990fc60afc7f18d9b02ba12cc5518b231431488e7df8ed520713a8e1dd91e31ef24bc481c882101023b3a60ed1e301ca220466d81c70dda116426684bb09061c6c5388ea320f245648d88a6f0d02192c1dd90390b9e0104998861900ba051c03c83bf244609d460e52239a224d444218e5ea363187c91185d2a2b300f498b86850c3d3a8e07292d10cde208266dccdb01ca071c376831b1d464cac3968357236245ec9a4881f22b214043a78ce90c354d2601e803b262e1f4c30f875102de09d41508320a657120c38d848115f249e473e92451c8e2772751ccdb01ca071c3768ea30e5a46c48bd8f7925e2456681c8357008207f479182cb015a4562978cf790cea4c5c30f51b195f23ddc28e92f49d47039466d81c709061c6c2408af924f2207c38d848115f2116491e8f790b0a169c02f8ea29ef31404338861a9d47161426684c91ef2120457c871b0dda40e400480411eae4cc48d881190c3e01743258ea2a3630c6c1e082750ea21eac8d8861921424b442188320a363187c02e864b0126210c2e28a3ea07340e488e800ea0731d44845927a9ef319d47bc4cdb8776478c07281c70dda336c8d884870e5a3ddc97a8147010214041df8275265640e28d8c4590906207c83cd1b123ae41e41e689e913ba391c4eb507993de28044fa8f8513e1336e1dd91e301ca22040e386ed19b6121c3968f770b5a4bd40a380870a02160470a4cdb87761bb418d84cd09924b4436286750ce205141df8e1504ea49d41aa875101b6422c19040e5838e039493b883d20f2336c40e931d1036213c30d851d18523a6c29492431f7e010c08093492486271c4f088131a2e1b34978531d8c3e188c3438c28a0f3039441e884f20f143b61c28155021941e6072883d0c3e186c0a0851d006209d442690eaa03b28d479acbd512d909ae3f1826b0fbd3a4650f8a31134e2e4c4b44d7f93f240744c64d1587160e1c147824481cb0c6c0728689038e241c66d872f007600f437686d31e6a187c28e811502c2047c9778031001e1d34130881d109a06f48f7821f043a1c6c21c84870b020eec3608309010e29bc538912926aa27846278835106e146401489450ef6271c87689f899b71a2401e9078920f1a2401e8f350c3e147461487bf25dd03960e3831b1afe121407286730c3e241c558931d17f7010408c92ed0061241e339861b120e040499f881d10d229c44e3883517f61d744f182e91a2d2fee4f282e921720e1a483c67310ca4cfc217c7bf10b903960e38d7f09061214376831b1a2a2ac4748881b17f61cb4217890700821f2c976933305961d4401885b319b6046407249079a2a2ac47df861f10ae4ae2217cab1110e4c7402087cb25da4ccc3a8885d054216cc483861901cb17fc072842f00b94d067768835106e0e2c1c2851907b6399644b8e649d2335fc68a8ab12436071c37687bf261a1d44748861f109e201c8b682d5059e0962748c7bf261a36ac9928d089a2b071c6bf8483090a16643769173243216cc68a881d10361cb42ff80c720de490c20689ab14e2271c1958141006204941308043106a20dc17d851902723a4268ac1c71afe45cc376831b1a2a1a1c90d884f10ae201c0a08d0905920102718c37501e9345638a917302021bb430d8c29267e207440d803f0a52219c1029341024a010c71889e9140234544e74e31906a38c44089349946a163c4e38d1713c24bc61c3838b07b20f6c1208aa49c63271c4f082e91a2e38c44094d7fa5e219cc0e384591036186c30f851d2492486426684d109921c6c38992d10d7a21a409e819d0062049485080c701f609840218323103a4d34538837505e620d49a888370c86191491d85a71afe01c2978c1c710364bc4558934909022fec9a6864b10ae1864986800f00824bb4018814700ba024c9a98a2b17ae28f29a9c64b01264d4c511534d95624d24240861f269a2134994d30d1b564ca29aaca5713ba27d487689c2a6a7))))) (q (q (q (ReplayFast.packedGroup 6 0x451c3ea8d07001d451e441916d239a201c8a3800ea6e340349b5536f80d2307443f900d0dda0e649ab92250c3619c433a800f26d3010412881bd03fe20829abc9070e26121c29086ed00d2403430d88570d0e213c007880722da01048a3c29b037943163df918490ff01a41d286ed183a403422c93570e5a121c1cc802d0a424da443f936b2612431243fc881228e1aec70a864b0ce241bc02f887f267a4db63a793310fa54da60348c1d201a0e9422c881b26d24dac91ed341247a29c29b5cff9001d4da660e93658ce6186a9abc4811fed307628e8ff680d301a49af8c1ca62b312451a40bfa4b202fa60ec06926ca30749ab93148d1f00fc34753578e3a4d5a98ac06926ca307498a93579dc620a49a8d2f50b654c56034872326ae4d448fc84cd26ca16cc9ac936508fe01a426685b3011200c40409351183a4d5c98a8817001e33a46fe535180d24d942f385b3183a4d4438e9368a6a301a49b285e70b6630749a893699dc64bd29a8c069183a4d5c22c86fb0e464da49258a69150e2a044cb935113694da69b2847f15f201a49b285e70b66022480084c926cf209470a536580d23074245871d26ae0ef45fa9363a40e4d8641a8a70983b3074034935f904a20f262bd2af18ad307660e80690e321c449ab927ca6bb33744d55359a5ea45cc6148e9f807a486260ece9f090a2be474f80690e224d5c60e8bf504764d625fad3311f022fd260ec06926ae1c4438b8e9f090a3074614803d26b345cc90c88290b65307628085811052205c41285b32002022460e83bf1c2a187c13a8ce90ea13a7e03486ed26ae4d6474f535b87ba271a9acc7190e22478c93e871724921bb41b192f506114d5e40a8068a6a31db46f7531194be26344fc894b13554c3e4fc83c7138d4b966ee8a22a5474d3c51e522f94fe18ec52b4ddda66e29c2673c81d1399071e51a8bd1144503964f48a87147a28046c28a5a80d3039467381c700d220f49178ddd090a3a6c58688850e2a47e26eecddd24924c3c5bb8a732196186c325881f265948be0728ce700d220f4438887523db29cc88dd2af1b3734144224ce7838e03940348ddd19ce1c546cd848514e627845868e9b135627e468282e32236447611b8c190ea1339e41e8ddd0e5a21c4673851d1d3647e26eec71b09021c4c74d8b0d14e649e468291ec8ac33374071cc0d133901a607281c70df601a488e80e30e261c549a892e514de1164410922f14e647e48b18d1113c229c453589c7141e2634529896d07ba0ba46278eab1bba2ab41f28b2b0ac24a8a972d351038e038c38980e525ca4c449248bb726594c46924922526214d4640f92e4a6232a1c72fce5f14594b9607281c701c61c5403492e5090a4d449889355a19629ca9a8c7150c0612149a89253a4a629ca966c7ff0871494e9669252a6a31a5c2cc8af914e629bc9a6935114d54d4e4ea83cd13d94d464c689f91a0a25b41a38a71106a20dc20e90170ed205fc74a534d8bd24002972c45925ca4d265388a3514463e14529534194f228dc52a8f8514494cae7238a52a5cb071c0718713090e1484072911d265621f4661864b0ce229cc9728040a6672f9c8ff532b94e6492430d93198c964c5e682884690ff28b42cf85a681c701a407280e310fd48be9178ecea5234abc8c8523da49a322452b52258cde186a8c8cc571b7a21128a3c8810cde187435d85e1232143f62888ddc99f333e487e89e2a0f3492430d4d7ba142187a43fd2ff14e512ee55689c681c7207c072911d00d2071c3769079247a4c5c24284bb06ae35ec91785b3244a21fc2ff80e1015a038c8bb9147001d48962f4922522e535ee0e3831b01ca01a488e9079247a4c5c24284bb15f229cc95786031f5a45cc88c800f243204642d9803104c2103442191bb0b321a5c2f48a71135620dc41a851913c23f8c1a189710eba25ba25dca73255e4a44421864b097635ec30d5317a4924c3e5399309a55e461a93cc9e519ba26ba920c9e319ba26b291ed0790e59433e86789aea0f3039403481c708b2133426484830e36120483c8af924f2491491e8bd10c76490495788430c964c2473e89dca613132426692d1247f10dc35e5079910241e435d864b267a48fa2cdc59b13d54c1e6ee896ca60727a44ee863b13ad4476034911ca5ff4abc97ec9c725a72ab44f0525982de496293dc3d313a546ae8d58a84a4b3059c30e459f8b3e28b288ec03d185208ea87ecbcf13c901a607281c70dda01a488e84851f02496493d90fd0ea24c3497e861f261e3e0434990fd0ea2172c97f527ba4b2071c88e8f8101ca01a4376930724364c0a92cd259038e447424280e500d21c54376927b25de4c2293dc03b040a08ec3d5874d24f64b4a984d3090c3d49ee08f927aa4b3071c88e8f8101ca01a43769259260e43f40208751261a4ccc00792fd0c3e01742e78692a60743f44419302a61f09d412c92fb059e48ac2d953079f0243f498352fd9b564bf468453079f024c343a88041001e4ccc14c82490b6648ac68492e18232187a92cc1c7223a3e0424280e500d21c5440f925924364c4492c888325c24c0e8b68750a5c31eac98152d38c3e192c9705291a60e303494889dca4b319d430f92ef02c21fbc911c7f10d8144760e380690e26492492c874f0eaa1f0411d911ca403021489b44bb910212ec2f486ba9f03) (q (ReplayFast.packedGroup 6 0x4d5c614839304fe00fc8e292cb0e4646d205fc20b26be082c40a84d1245e134403480bf0416470c6ed86230726046c11d87110e3e4aac0178521078607ac81c803f236940e643c92bc89a301a42688ad90c36187c896812104fe140481c44d184164d7c03484d126160c6c03480bf0a3a18641de8ee3222a133490b5365828e3952985c31b00d2082c05f871709a2492428e8619222a20a490bce550497051c2d9420b841601a418d824b09a21474877c4d10c3208741cb824f04aa00c40a3800f261648a2268c62309930e4c3aa424b841601a4896861f0242186c280831b15b209fc0078d1b1a0e0102105c4c90fae092c90b820b00d202fc18d84590df643bc3258ddb0c4608ec9b284d104124a942858b771d0a0e4c88387ef0ffa4da4020852911e729cc53791b3108e297c37286e104da210c4d582970583294c4fc833d07ae22b456388f303060b029b4c1f90559134610580bf0df61164268536584164cea9a4cbe705594cee53892f7906a4a6652f876314d543be2648069041602fc22c86fb25964d5c39083a717d13a4653b8a8315d629925f4d29914e113468d98be91355132618d80690416485c1258e911bb608ec31184c90f9a1c9c1c991a50ce219bc020882103f243bc90944c988b220b2125d217041601a418d931d0242134412587211dc62abc02087c704a207e416682ac849713440349217041602fc39584c904962f0498e811b21e61f1c8f383c325530b2495b51e78f8e219c95f424b80d24d5c13f824a89a301a498e811b0242485c004820b017e116437d87270e4a1334268881b1d22192c33992f7074e0e7c01881a108fe023c40e917f231603dc99d91e725522d144b78ba112d54bde98e81211d221a1c02081f9023646a423f803103a24622748c45926ae0e9c416d18d0819082e03480bf08b21bb490b80091d221c5438980210496082c5bb9107074e0ea4684935702ca4924047862304760e4c0de882d007e1a0410285f9063a0c7c8f58a6f1446089c4d5482d8c96484c3498375105a03fc4b091cb8916211a4b0c9611509082e37692171d221c54125871300d202fc37d820b1bb6188c11d92f704f60e6c9a488212426150c2a8867123954d2691286812436220c95e52f78236376c22c8d092442207c9a49212a443208491291d092c326d44e88a2d12ee241e1708eb684171f5c0d284590c364d5c614930104c2462401f85290a7e081413d839b103e201c441869714de34bc539820b108626ac423829714d6211c5388a35141e27e441b88351da60f5c3b488b1158e224409c8960841729cc5358d2f131a26ac51a8a71141e27e43358837106a39141ea8769115a2b1c4908ca1026e082c7b9424b80d2241c12586870ce6213c90d92bc8497186c9ab8c29049600fc8f74e9180d2485c3768e91244246941d393570ce219bc33a9368a4431bb422c92210e364bdc9ab8ddb0c4608ec08d8031090a4d9443f93678d024d263389348a6cb44640fc88210d0201029abc61b0c3e147408d8030a5ef462488c839b25cf29cc957925789162112926c9c907a627ea910c72d09061204910922f8c9646fa910c72d0c3e046c018839b11024b448e84e9180d2485c37680bf08b24c7440e881b0242046c910861b0d0e19cc427887f008220f40fc872d099a1344241848118ee29c4018839b03420dd407f924d1d21488698e811b103a069437686d30a3a30a4018803f0a520984125918923de07b410483a70736271c20692d91356253c1708fbb0626073c0ac88db115a0f3c4fc5217a4ae01a28e1cddb2441462612581bca1df08841564f159e2a4732873d0ef139541f643e8cc2891727e41e989c6890f48bc5134227968a25b210ec257072d02fe05f8829090e16cc04080bf102e003c05f845900d2121c1d2848b043a30f4965864b1dc620547fc91c3091200bc11d8693007e154438f8825242e0e6416c421d890e02fc2f385b301124d34034848b187a1224290839926cd02fe03483a5090e116410e84cd0b5a122c77184892596403429080bf0e564dac11381d3001d089e395864b0df60c2497b906f044e17fc341907d17ce33d205fc31b090e01a410e84cd0b5a122c2ea934d1dc6403405f92e726ca208210ec4870b6602040078069090e1bec22c831b074a40042d9808126ae122c7fb851d0c36192c23f801f0e5608ec29090e723123fe455786810aa233d405f8a710e560e64182907d043a0c8441a8a5f0ec6343c5a689faa6af121c03485b30916020480090e7187a3b8c395801f259608ec338800f2313074c02081f9059a0c1411550e789161c9461ec47f1fed122e2428ff6890f01a460e8487099a20b424588290bf120b62e5861a8917121c266848b0dda01a460e900d21ce20b42fa8c3ca1cf01a460e900d090e133424586ed2312439c00791470c3619c435492bca1cf4894253900d0e5a4dac007914726ca439a96bc63b14493c5678a86c726814af6020887f1a0e0a6c4035213808207fc43f51cda57a299a243c45900d230741d2900d090e4dac96b50e78f9a4ab48735147824219d430e50e790fe07e4020448780d230742438711073240341d2881526d6206453992af14d6271c42290ef1912439a43fd2130081121e3768069183a40341d2845910fe1c4c38a8487005e14841cc935726de4dc49a4861b0d02) (ReplayFast.packedGroup 6 0x27487e52d98c964744338867514e2283c5358a23146a01042c28285164a40b442392d917ad4b7e72e92850e261c5453780690df6192c96f8a71131a283c53589ab146a210c423829725c6294c451814907ae1a4c4fc85430a92149c88a52e38c96210c3d588470682166430186970ce219d42d785b7008217a4915805f12da0b3c801801316e2027475090fca5bf210c4238a6b14e2283c5118a35052e1edc2c28bd7205a4b660ac88370c8a4b5e7738ac6a587172c2d74e5d80d21c5438992850c9619bc340868514de3974538898d141e29ac5298041050a210c451884702b216bc2db85db00be400c4b64e5d9086211c14b92c314e2288c52988a31bba3972961d2bb14f14a1653992d7250a1c4c38a806925864b6496dc5af0b6e021c2ff52d994de29c44c68a6b135646ec51a8a530682211c42187b9114605642e2881120794b0e942806925b22b6430f861b258616da96cd28500d2187c45980691dbd4b5e94280690c3e2b6430d85af0b6e17a449a92c38df2078c0ed923d151143f6009834b14d627e40bf883725863d0449586470a2a43f2961c84510860f5420c866911622c1c6b052bd94464ade6ee8836a50b4a148e844fd89fa003a954c4fd00813116622916ca50b1c4c94292a920fa4ab62bd9114a5534a1456c871500d2489430f811b256e4aa440f86f9037e4ab45148993136227344b9832705c22f8a95bc5e10336445a95acdc500614ab60df921ba43626aa942c06925094aae5928ac6a50b2b6437c861b0c3e046c9429220a5531be4942c1e303b600c491ec4f7001d488613f83c2a4373eec4e352178082048431252038eee20ca8eec7c710b9425e1e39096a39f27841c38cfb99f6166a718c0211c6147364e58c89139147162ba92ac980346cc5388a6d1802297a67bc27b055933d62538553008133563df8aa099571f140204be983f24c6a113d33d1501082e942822717164d02034c06908a6082c30d4b198bce445a18dc6810d0a0102105c20b102a01a4229831b03d648ba268c9c30c7626f2247d2d714a90c6e03484530636082c38e87110016123c1058829041601a422981eb06361c44961448f891e00b467b86228637082c5d3820b0e221c7458c848f005e01a4229823b102a0c6c5f488170e3e1a4c01f882509a12fa6105871100d2114c0f5871f08b21bec1cc8be8963301a422984790416206440a81eb0e22116437d911519ea1c4432586fb14be4b6c4b0431b841621dc41e806904160c6c22986750e3a1c4458c8cd50c452c662f39350863701a433a86710082082c229862302360c6c40a87110cde1c7c38e864b001a116465586af239a123c01791c5033a0f0c1b4895300be288c58c8a34a38b21dc16791c4a39b21dc23c80310592471697188069957114c311811b0cea19c402088770e2232ac90a88290d8932ae43b871f001a179c23c88190d8a00c410187ff0fe232aa105c06908a6082c30d5117a22e1af28e1c335137947066448a709a2f1d8c68b5131a56a277a888d2071069082e034820b0016114c311823b1f7d23ce32582c7a62e29ca105c06908a6188c08d820b058e23cc884872508e64442479c20b00d2114c898862302360b1c23988f30e4946a64d081c91305362e23c911091e71f5c03484530c46046c10582c7074a07ac11d843b08b21bec898850b08e611e43958209073e23cc883869314de207c8d9864b25b2472c53d8a2d14d226d45018a5d239e27447e987cf03860b844528d8b05f523ce32585290ce223ca898c06908a6188c08d911104150b1e23d9110841701a422981eb0c46046c11d86fb04161a1c34186730082486c89882c7235211d439242c780d2114c311811b03d6082c341867304761a1c020921b058d253e04e894e858f44c422c86fb058e29c496a91cc858f44c43e3847508f21cac01882c7256d44c622c847d08f600c491e87c7255140e64238961179e439a113ca27090e2f4451c420b841601a422981eb0c96116437d91c100d2114c0f5820b0f9a188c08d823b0636116423b847d08f61cb49b3803100820b1c12382ad03fa4882105c06908a607ac11d86230416089a5f5c9cd07a627fa18ec9f7169a2712105c11b06360e4c96f87fd0fde0034005845908ee11f438a847b26ce3fdc88a8041011e220c156866f04060c744d5831f2262082a549ca9306620cd44bf44d180820b648da422780d2114c311823b03d6089c08d84d117d611cc7fb4beb8c96116437d872b238a01041668ff719ea14845f544d180d2114c311823b03d6089c22c86fb2072134403484530c4608ec0f582270236192c22c86fb0e5633d48e280412436470a8e2c45926ce46d423c82d30061470e1668beaa36b150c2a8880689a301a42298623047607ac113864b08b21bec338804109a240e63908be889a301a422981eb0c46046c18d84590df61cac16684d119ea46d481c93330a4244528dac2cd03fa4d2281cccf5091647724b0c9fb169a2722268c247054a480c01842278236192c005831b08b211dc23e871508f6008401893670082091c1648ff70736023c113921b0d260594403881f0b96173c07b87ab10862582113c66f104229cc010864b10861eac4d58807055a48ac357831d063e03f4105ca23044e29ba0f5c23b1f024d1a05fc2cb26d101a6105806909a202fc30d861f23e2))) (q (ReplayFast.packedGroup 6 0x2ad498b8bf9903e46ea5d5c65717552ad64f089c713f20ba46c3864b0c3e04048e7405b80b629ca54dc6450c86228227ec66f0bba174a02dc05b14dd08862f68a9a80b7016c11081e10dd22cf453842218442016c6ff91e117f213f439646eb815a003a27ec4ad1e7e29c437484fd0f562cec3a784fb0dd62be474146eb8df2078c3d5874f09f600c40ed93470c961baa27ec6e90df621146068843078a0f7c1f0864b09fa2ad43ac93470df2078c0ed90e109f6417e01886eba5c2003a27ec64b0dd227f41a886eb268e13f437c832103b6417c0074f3fa56229c499e83e107be4abc25686fb14da2ad43ae8a6a956b20cc3ef90250a221a6455a8f3e9bff016c8f08bf90dd2473438d924513c11bae3758dfea48b4bfc53884bb265a14ec42089c705d23aac92287591d5e20cc096911d14da1ed44c68a23066a190c1f28ac6a48b0ba479c5211a55e12ea8e6c05b17f21ba43968a7103c22cf26e4caf913f1016e8f08bf900b61c6c92544fd9eae49440ff929680b7478402d89e109fa372453844fd89fa0b8c4d54dc98dd247845fc805b0e5a47344f0881f078a372474189ab06ae0b8c41a8adb0eb20d0c9a386f9037e075410d82ff001e0c8402f80ad012616dc4b28bd712c53726325901f106a1d6437c861b0c3e07540ef84fb1b92003a8e6c05b23c20884921935b09f9372608c803089fb29c441a87591e7108868f089e082cf2a242db405ba3c22fe43e68dc9239a27849578845078a0f344d58a71267a27e417188350c961d64374861b0c3e04041c582370df2075410d82211f5a0ab40b3805b09fa010256dc83515b62bf28e6c9e1255e29c455691cc9f23268419589bc9b9348449224bf994e629bc3748dc91f221dfc37c81e323c2076c87084fb0062447428187130e2a2fe440f8a35001e288c08c807d00ba024c0568c4917ae17f4529864b028a445a5fcc82121c2140c27d803113c22fe44bd800f05d20f7408c807d00ba024c0578d1106292fe687084fb17f20cd41a38af913712fe687084fb0062140c4f089c7001e35dc08c807d17f1447604485b69b9347847c8877f0e2a37244d889e705c6264c25b8f39a23a0e126e4d1e10e2a180c4f08e7d0d2e29c44c689ab106e20d425b83411b92146442288471656314479c525183763d5a927c2e3070948a61a0834b12b13e465398a71245247849278715131a1bec38989e10fae1b4c5078a6b103e28d492887b70f7220dc41a85190ed61cd47c88847071219ac0998ac69f231edc1f088411d5236347a08ed3121619143208921144611c45298f91269a4c1a928ca350fae1b4c4228843177e0f7c1f091bb0cd222644888927106e20d428c876b158e3e443228c9b1446004c9a6896ca49f278453589c705d20f7492746e98dd201a2914d1e10e2a494a908c9e11356263453584b724a147866e98f7f967629c2622c51f0c352fae325903914e52abe5f58a848ff7046c1e146d19ba601a437c8f7f03b61b4420184050ff648a456c47fb955e0102368c0690df23dfc0ed81e31ba63fdc1cc8c450ff6149c368884f0c3d1b467fb84f303b6048c09083930da131166e991e1072e311428d8622a3c3048c0908393155e1b4640e8715040601043e3800f055a13dc3ff86d09eff01a437c87151ba624ec13f8f7f10ce488408d8851072d3dfe0f2893b1efe100c1f9839124220b648f087c50a7e201a7bfc1b7072e046c090922125be01043438f7ea5bf1f1c16782ac955f13f455750ef8f8a201a7bfc7c510b932ae090885d0f8e32aa6e9c0691ba63dfc37c83a5107a43bc9a3827f075200c427d9370a1df1c543f7893b0ea13dfe5398dd300d21be487792af1efe07540ef883d234a0ea401892df001e31ac56c52dfa66613dc35686d09eff374c03486f9074a43bc95787cd0e5a24ec7bf81d9036e20f48d2887507520b7c01885770a4e13cc60d9266a1df29cc38a80691ba61be41d2893b21de07640db883d0ff61fbc3fe83a90062149c2799267078a0e445b1861ea4cf0e5c156915ca1df1c546e980691eff1be41d28e5c9ba74b7c6e993491efe43bc9029266a1df3dfc9b6850309f643ba9a4c0691ba64b7c37c8ad926920764896534980d2003c9a3c50308ae1d3c2a7936ca6173fe412b81bd0a021d4415487d2a5bf29cc6e9930b25be01a437c81db15b2078c3f553418942115a96fcdd326164b7a999c61f0c36046c27b8030a5bf4b7c99992e303aa4cd656c87eb8c3e046c01887eb001d4cce96f806903be1be296fcdd325be4c2e325933ca5bf374c985806925be048437c893b072d4c2e9578c1aa5bf4b8c0348dd30e5a09fc0f2800912760e5c0a0922100623f1c0f281b712761cb43e692df00820ab421a843325b24bca7e3c5b71f8e16ba96fc06925bd2aa6554800ea5c701a437c523fa47e1aea96fc56f09e6149a96cc6c109a61afa6e9cdd314e5397613f81e49ba74b6472e8f110e2a01a46e986f903b6080496f817102de1a141819334a5bf3c4487e80409ba733446e98750a5b33974942cf1121fa456e79980409e231f0c78850fd8a021f043a75003926a0e5a72ece5d14e53a861f6915a9cbb4a14389871500d21bec72e92df14de4b64538898d141e28d496d864b10861eac42385990c061a5c3388675269a16bc2db804112da48ac02f834b00260b3c8018ea101b2) (q (ReplayFast.packedGroup 6 0x4e061d0912ca6371fdc0e88ca2a13b11a484e416780b6297c538816724e14b860c89218a4e32bac535416782ce328c3fb87f50eb2192c02d80570e4249c430f861b027e4b7677185b6a4e3192c0e88f8b94e24b7441941d18d8204f430f416783a201a432581671f1629c20b3c61f0c3613ec0b34f8ba4e207447c591c8a5bb450452950d59bd622827c5c93300d2192c7c5803125c2192c86a800ea28318ec51150d5a1aa087e87e821e926700348a0421f80821f0c98641d18c9649c4499806900ae187c96e81d100b216da0e8c61f203e0b4c015802f024a003c977816902c2074412687ef077610e410f81bca5bb00bc8fd87ab15f2366a499d2710c9624cc5388057203e4c6c007861f023e43fc96e9264a63709346fe87ab106e4c0c55684d103f64c6a499d271270a192c9c0864b203e0eec43e800f1bfa43f43f88932a70b4e140178af8a70b192c80f9381001e37f49c1c7ab1b354e0630f8f79023e010487f92dca6ff005425c52718c9649c49b9c78522594d060a286c0a50b13ec7fc52718c964a12922c50321fa3c4490b50cd805a46127c5c57b26e52c5e0918ad9162e0e5c342825500813906722837b87aa3e2a02bca6f00b6015c52f41c78a064d0202bc05b0e5639040e3937d248a2ddc3c0904300d23a6c2d78ec90b6e21c42f68935028e0dec7e8861f1daa00c400480570d261a3c1d390cd04020c8493852459efe49128fad11d011247d2922d24500b61cac72081c726fa01a44c6937f135607241a09008a6ff211c7fb8af91a094d2688e8030a48b016c3958e41038e4df432593492376175c92287850c3e2a242d9524580b61cac72081c700d2192c9a49244a6fb1e0c27d937b8af211fc2935377903e34428fdc61f203e15842db92ef23f54d262f2861f1fca445c7bc901f0fea1fbc43e813d02c201a40ce930d0b62353e03d800e838f390402d872b038e263452f8d4f0f0201a49bb9367108e3eb473e92bfa22627826a7cd4f0f0613ec2bc80690a4d353e5388a23095a1f5c37d937b13f2353c5298ddd189e2ebc42188471c0a1ddc3bc82972691353e59d887d0afa353c33a8671108601043d592bea6f70d1c6c389e11fee20d441b89ab1fb207242d0c5a10dc94dde3c0936f89f615e429352b5860201b40c44bab8d4624842b542b399464ad20e3ce410fae071c9b3898d14a62eac15992b796ee27e2159c64b0e5e105c1598e351a090ace32e91030566106a94bd0170dc52eae1a3833516ee2eaa71ac3a72259071e9b7805b1c821cac4c68a2314e2071c95b42939c6a21141458293041d071e3258d4f13f20d1c0e34d4f8afa084c43e93770f8224ce3e180410cdb064c36042138f0601a49b941c78d2e288c39784ad0fae1bec3018417206237ac0e385bb103e271c24588451656353c0198c990cda203c10989329a9f22dc3dd83e51292203c109d1cd1589071e6f58a23206228d4334866b0b0a071c562929711aa245415983d5083e21140c482950426033c06685a71a9e3e0a0e3ca2308d6190c0e34bab93ea2eac4dc53798cb619745518c4f15894dde2be887d26ee1e146e253778062066496c5375849e00c29b9c78326bd41068208836a6e3207c4de536f80b6297a9b3c87120854d7e27d852685730ae420d535b8a2e20ca901c63f24054d260148ac5124e2a8c2b58f7d0d454d1e2f285ae97cb1bec22c8be500d137ee5628dfb1545079e13981e69f1740c47c54e419c8229aa983c81f146d4a5e3358aa320622b128e6c46b0eee1b82720ce4100b61cac4c68a5f239a2bac5388fad108d473652f86fb15d629c494b92ff239a46ea97fc871207547368d98a5f16ee27e47d68a231a6e2e8c8e65297a0761fd44388069248b3b248dd51cd908a1ee4595834717523dd49228767239a4a3c7948ac6a48b2cac677846311224a3c45851cd908a1ee459586030ece4a3c8e64fad96ee0e9468245338a6610fa5b2c87d03362d92720ca6b00b63eb48d9872b0df626344d58a5f1e0a07241a087590ece1d94034900914462ddc4d5898d0682297c0e493111c822782804d0090b6d39064fc92450f6e390442383d71a7e01bc1804e418f6e1ee43018841251e34fc7948e40a51f3df420e524593f2210c422815d07aa491488391baa4a70584928c13d0339491632586030b76390432d8a5310e247862be85dd0d75390645b8ac71c820b9463351d985c2204a8e7c5af0b6e17b449a4fad94e2016c7d68a6aa39b390445b4fada36626344d591d914bd16862d083009d072bac52f4b8f8942003a3cec3470692255a2b0c0810b6d016e5398a6f0dd2016c3ce87870df206fc5c7856103c207540ef90e109f62c344d589f9156b2e444f045618dd2016c3ce87870df22ad45c78561075e3ec48fc45618f0e35ec49d87510f5615844f04d7b84fe1e1c0ed8e9b09f643823cec05b0f3a0ebc8e7479d9d062ad45c7805b239a473c3ce88750e364abc37d92b1267a0f143258d7b0eb2283c5368b9914a5353653a8a551a9a1f7a6bdc6e9076635ec10d86f89af735ec7d640e381c6266a8e7cb8f156a446a8e6ce83156a2e3c02d911b0f3a21d492092791cfa277483b928e9e7f279455689ca9d072ad45c792fe9ba719d430f4b8f80b6374c504811b156a1e1c9578b8f108537fe98b8c0d14a6195c4f84ab580b61e446e98b0116ee) (ReplayFast.packedGroup 6 0x26ac4b68a6d097e1d6452990591b6a288c559812d0f6a2f9440686c91c0628d42eb824a9c073fbc8148b0297cb26ac37d8a5320b22adc5f286e103963b242db91bb126a187c76a8693029234647018ac69b6b4a1c56789e0897f2acc09689ab12da1d6441886030d2e12fc51185e5049512fe1a1806d097e20344079020897f2adc37081cb097d2ede49a85b289fb24d48b944bf88d62ae401492b71bd9071e02b8bb700d23c746ff911f00b6015c39289ab12da0d0c0e38a351b6a13f458684be9b6b4e3c9a38a231726161488989e105c6350c36c8be2838f016c02b8725223e3c746ff89ab12da01a47648a23038e4a1c8d289e0897f294c4fc8ead257d071e25f81c689fb13ec9ce935e897f21d46da41c780d2071c9c7866f0bba4bc430f92510d7a12fc27e4f1d80b6015c3938725223e4e6c78e8bb794d64abc5368ffb179e13845db4f1d9e3a294c536836b095a4e8426985ed099a178c51191bb146a16142e2809327462acc0ca8c7500be169c2318b2323ae210c7f7815920354e8e9af8b0ca7430dac00d839f161a0ecc27d862325ea428407d539d8ade4db278ec36b003621d40cd85f325b23c743388675200e45dc020539b94de015c9cd92af1bfe1bec536939d13f2294c4d58a6b067a1d6c3ef884323761a7440f848b08394e7e2f685aea73b1bec02b805b0e4a12b49cd91b314da4abc301869714d61d6c5d087df1086143c29685690e7e248448d843ea73729bc6ff911f00b6015c3928603273a2acc567814720c64e6a9cec057273a221441e911ea73b37fc88f805b00ae1c9430185f3273a2acc5678cdf27354e7602d80570e4a37fc88f860300d24e3c8899347273727e44d58a231a0a278419e82e305f601bc6068847165608329cac9f9067a26aa912cc0d13c13ce61e682e31e7137fe88f83af1bfd406e3da8b029bff447c02b9225203622147f392af14da0e940548dff21e9406e88f8057272a4abc53683a5108a4c5c963864b20363fea9cac05b00ae1c9488f83b727294e660169112a72f13cc27b84aaa72b2acc0348fe71d3620ec9c7c57726bd489688f8057244a447c02b88851fce4abc6358de489fb13f440f80bca44b48945369395103e4e3a9cad225272713ec74d539183ba00c29c7d2af09c23fec92692b0a71b09dc896538b85ea1b929c4ce7f15f14dfe5389341955629b28a6c1f922994b0e01492b7926219228b7c32b172d455e12b81bca2ab18fc4194ddd94da297c5388a231bba2fda88fc05700b643365368a5f155629c285bc81f146942762bb86ba975b2bec0e58bac9f5b309c41e4f55809601ca657c807195e1d4a752c5ed20012ec66e08bb11111015e02b8a729d1b000417781a9070a0e2c1e5810c8fef1fdc9a08b2e9cff11fc9a34e3589e638d42934e3f859e1f0c85b4e358fce154a6e3d043107a2cbc613814122dd251e355819b223d156e2c289bc8583050430f40d19b8e204a046c009011903361af81dd0455015e537805b01a2033402b894714be192c2ad864b04121f5c37d8b77220e0e94889850b14d626ac4fc87cf108e210c1ea87b70581251e066894713c22ddc30f8de5020221c498b8c591a6e46ea5d6c2e3038642745d68812928f015c0668ad90c3e186c6f281210fde1ff41d3911307260e4499984f3001e4da40204699913a4dfa068c0d1019a156c42187ab22260e9c866455b93c2361c95b40d194de016c066805701a2297a18dc10123e50346390878100d203449b391ba8567276417189a2842b277417189a682cf058402040d18c96034430f861b0b5e16dc27d85db1d3624d2068c64b0b76283c511846901a2294c32d8167101a1b242d385a30d32186c61184fb093a3a6c48a82151355059e32e865b08d2192c71a89e10f021f5c5e4888b04da059c4228fad1d5226ac6e681c31c7d059e325872f0f5621048818285203e187c30d84fb0a024bbc02040d190e23792066c0cd00b64cea066ca6f00b6297c18d938902ce1bec4218847052e0acc0688a7113c228d45298d871e5e313c6f58da5158e39fc29c855b166603342e440d185660c6c0b38843108e0a5c9c489470df63a0420b8a7113c2294c7978c4f1bd636945638e7f0a5e14e45998ea50966034406784591d1a302c4d54e8d8b6e4bd427d8af89d03207c62a42b38636059c42388430f56015c1e2932d056634126ddcdbb13352c5e2d785b70112328c01891fb05a648aa18dca7122ae3a049c4816700ae08243eb8843108e1eac14b831b162e26ac51a8a53091627e46f58da5189e3bbc185833d07ae2b1446182c111ea14e48aa8e8c962f4b0c88a431b90861eac42383c51a362c5c0078503203e3d5418d52c38f0613ec31183930ea53a064a380570e42016c9c08e8125864b6a8abc94702ce016c02b82131fee29c43908e8104261a5c2cc82090fae180c4218847052e16bc2ea85e9222a26ac51a896d13f237ac1a18837106a146474a9157172a20445924e8180d23b8c7408ca2a713015c3908a0e928f251c53742b386ae0b5c390821310fa10e40cc8193033600c4159801f04fe15d411581fd0081251e397816700b6015c39087d70df6283c52f8a2314e237ac8188843108e0a5c9c388a1128e1eec29c852f18454e1e233880d2059455e41b83d71d2a00e409b9156a70b0bd42d342138af6084a604c4691811)))) (q (q (ReplayFast.packedGroup 6 0x5a442e4adb9f1a1ba456d83950dd22c2c30f861b0b6e17b408a811f126a2cf4018851f09ee1be40ed800e967b078c59e4adb80ae206c7c6881d0dd24b6c4e389ab06562b6c4f050599d5e41627c6ca7100fa3c765368d2d9556297a659cacd04ea0efa5e0d1e9174a272a03ec07d14dd1fd640e80568fcf217c6e346d18f8e0fec42e407d80fa1c54389802100ae1f9c3f88bc10d0e1a2434186730fea17e465986d10f261e5440e8ff7222a05140a38f8d06ea03fa659cf1d00811fd602b86730d061fc438987150dd21fd436887950b5e16dc04285fe9783015c03e87e719662f043684cb38f7e1dfc922875104ae49ba5e0ccb30f291f9e03e80570fe2015c3f3867300fa1c4c38a86e91a5a474433986830d121a1c5e092db212216dc2d785ff01de03a4042843905aa0f025e0c6730d064b6c40e8bc08feb19cc34187bf0efe1fd43a84d2d80ae213c3f34bc19a5e490c81e89aa8feb4b6c66847e780fa015c3f387f18f222f023f3c07d0e261c5437480572352207440d87f510ba1f9c3f887f30df2437c538885d0f8a1f1c40e8d2d2133187c0b386c09a5b06fc84c8d2d060610e40b3861e9a5b490c6968a53106e0be431d89a0a1bf463c86f86f8a31f187c2db86c1223f058490c50df837e4b6c9218d2d0b6e017c98f47f580ae207443288670fea29c484cd0df106e4c0c2689099078e463a3fac057103a01f438a86e90e26206c43287f50df24b6c6969243037e219c88f85b700be0bf44cd8999078e267288fd11f00ad46a602b83c5223f207486fc61f020232964f08ca5138d43162798030a17f1efc3bf905882d3187c2db81692431416690290298ea2406e7de86f89e3b3c44651811b15a13b2e22c8eca9d0714049c64e5989e6186a655c781178101f603e8a6e929705a41ca407d94be252c5bb807c96370fcc655407d94e22bac03e8a6a9297015c4a591091635378e170903c891f123c53c4caf93ee294451989c5210225aa5d6ca0114b6273c51e908112e928166578a369297015c4a58b1b140a19cc6f24a0580ae252c58d8dc700fa46cc37d8a050e423964341881d22be2f049218a35178a28848d48de2940b015c4a58b1b1b8e1bec03e91b31036396432589e122be281452f8bad103a490c5e28a22940b2814503921d133d2eb650d8a31134636fc5d64e599296379458d4db5807a00fc3e2840b10b932961748386963729c403e92f69297015c427807d00ae217c43291b3129632944f48a2b163649442c2881305d22c5a4a5c94b00ae217c3fa806910ca01f42db85af00be021c40d85ff0e4220745388d111a2f28d47418caf93f629544b7908113912c6e40d80569297015c42f87f500d2219403e91b30df62c6c6528a67140227a44d98a5b14f228ac4a58ba9175a26543908a16994b20dc8d088350ec64aea58dcb1b193f28044f489b318570cf482d4b1b8c3e04042db805f103a20d49218d0f1a2e4c8258bc81d139d216e0cc86c089a72ac402043bb8806346c007407d80fa1e047bf41d1a4be0e5203ec07d10b6015c3df807d10ce37fc0e88069193e2ac41ca8673077601048f384d30b5d0eee02b88670f7e1cac58d82d7100d0e561ca861e80fb074402b87bf1856371c58b807d077530ae03e805710be30ac1dd4395a43216da109c1eb001d074602b87bf03a21c84109886705ae201c64f839516372c6c343857e96371efc42e90df21fa32921cac7bf10ce19cc58d90bf10b9084e02b87bf1cb207443908213072a1a1c3448041059a201c657857f049200b486243958f7e217486f8751240a13ec1ca421380ae1efc72c8673042636d21cac5030729396602b884f1cb107ae28181ea9cb31efc87e874f09f6140c30f92ef17f6087c0074c2b80ae1efc58bd29d0ea20954879912c83a3015c39581d110b62ddc58b8867218a24cc3df8dff043e206c3a890dd1b562174007864b0ce6051c8144b178f7e219c6ff8dc50ae64c9242dc057162e0e7486241d180ae2f0403e8c2b10b61cac034805726de00c472c867310ca15f40e84e59a5024c44981485b80fa30ac02b90c5023643f4788885a9857015c615802b0f7e09d48754c2b87762c5e94e805680fb01f458b8ca3223a47d47718c2a962f01f40348e59223a1c840348057162e00bc8624b178f7e00c41d08b1725b61a0c8fd4e5980fa1cac9be8e5923ea00c272cce5900ad3ab61fd92de80fb015c7568f7f00f937fe1fe868910b901f66ff80571d5a1efc78e901b005a00ac499911f001e01f482c5251a04228f288fc21f0d124bbc30f50599b56003c30f864b0d0640a602e809314e240845eb8a22a0434a8c41b501b80ae431472cc7bf1cb1216e02086890c3d0e5642d881d07293c7678e802d1fed3c7602b87bf218a093c8c14ead90be3f9a701c0af001d37fe02b867310ca084c98d8af910ca1efc3398db5903a217486f92050ea2140c1cac61f25de0e542054d75873e0bec17189ea80af015c5394be5810a418a25fc0671571071e41e83a51d36149428f805ba5ea16da02bc05b14be29bc02b805b0df6180c0e3875914da12fc8d992af14d61b843ef87e11ff62f3c422850f16623bd421f891d1ae912fe37d8dff13563c744b6805714da016c392911f038e12fc6da8a2317ca210c32591bb0c3e175c5db4be5a23e015c0e386fb00b61c942568dff1e3a) (q (ReplayFast.packedGroup 6 0x4e8620b93a08da3219c3684fc38ce6497a299c50d0a652a561798a9489ff00fc27f443f8a1a10fa229c4531f852e6e1b5908e8d3b09a41368b9b0d3a1f929d1c7870de54e6e0be86a0a1fb1dfc87e4ae3808e3452072c0e52736205c57152d98f0e1bc496c86f295c703945718d81102a436c40c89e119f6475a65bc7871af61bca571c81915c5315e8d9881295c7278465b881515c603944378c5714e54e7680e89c6a72728fc4f5897714061b0c4e8529d8a3e1e8a85ed0bd13c949ce0f186f2a17b30344fe4ae381ca42f49ce883d05062b8c94e50bd996e205440b91bca043202c65e857e996f03944358de481cb205c07243459fea078411a82310596081a072c0e503a20d1465b8363204221ec41785f115f2186c924851f0de1408651a881921792ee62c88bb89feb076c7fa4cb790320d1481081d115ae490c65b8a1b137e268c8398964996f27840e88ad7102a29cc92189ab138e25b41ee8cb6a04340844f48a5b147a273c40a9272a043408485ec81514a629cc32b932c9caf17dc85e4345868a29c25c2c5f527450d1640c89e113f2074407291d1170a0d149c989c714da3c044c64345902a074443b836913c227e440c939314e60d141e6841b106a211415787591cad0da62fa8369105d2e1640c881513f226ac53989c71a0a2e129d3cb8512b54e961e98b849d7b1dfc37886f324923af29d1c371105d4e865be832f12b116fe17185bea7270d9c878531183c241ba96cd249259b4cc47de875481cb03945384d798be247d25c2c3251c892b5e43d85f51af1177e58c8af881cb297c072934086b7186c30f83bd22fe17c400d8c730d72137a072c0e510ee177c1918a2315ae0d6c857836306da0dbc92192cd13522e144b552cd935626344b68707141d2b5e40b881913c2177c19189f9138e28d41e382e915ae25b41b4837126214a9e9218812a3eb21dc2be86ba8bbf177c4f04707867e1c1a2efd1f51032177a35ac2d7046608d40db90f68bbf03940e88877105e177c40a85f50be2007c35a898d138e29cc1ee92cc8d6b0b5c1198235036e081c15482a710121ad421c51f5903203940e88877105e177c2fa89f912da271c51a86c3878e1b0a5bec3250652257a361c2e9065e2b5a072c81501ca3772310c33b1c89039607289dd14ba206430f89c302023162072c8170c42039431088372546206431d84d1145a2d3c4f74621902e18844f08a711446297c97289ab146a0b8c2c28f068c4321e40e8861b15f213ec28f851b09e62004405829f0fa90b064d4875b135907460e8881503a21b0c310939310da20f41608a088fef2df474d462183a21b0c8fa939310da20f43fb828315c631041dc87a30282051431086c10a024b642c04ae395c62c3293fca53138e2d4c51a51f5a3ea0744361939d13c229cc4e383dd254e49fa9cec86d107a311474d539b90da3792361c1d1102a1b0a9c6c81d138d1b0e36181d127264e3436190cca727278453991f5138e0f740e8881723ad0c9e193833f12b54c4e01e9312a35f46bc534538f8bce16ba9c6c717104a20a430d936f8d7614fe29f851b0b014d7e2348a18a3eb20640e84b1989f6186a361c1d1102a29cc3618b1923e91b0e0e888150d86205c4f089ab03a21c4452f871d141e288c234871f146a39f45c9896d26be4c4698889e08d87074438e881514e61c7c4c689e100421b0c43b88171032271c1ee92cd06d217d430f86bf22fe064490c80faa59b2784174896d06663f3a361ca7103a2205c51181d10e3a283c529871114be11a47c28a3482db21dc38e871f00420dbc0cd85f501fa1b0c803816d25994d7e0cd85f5222d4c7e0db800ea5832d4c4c252a7902e0742922c18501b147d640b91bb23532064996511f88d2476a58cc61f0bce2c6488f85b2a1234b044eb4ce78af62be23e8c7d11bfd07460e88a6e957f407c84844bf80de12fa3fac9ff078e339a12fc0a10629074655f8057248a2afc02b807d2352497c0e892770dd2379430f861b23ea1fd498f8851107605041da8e9b0df20b7c87484f303b6080c12f82ad254d4c962db911d14122c7298fc61f24ee1ba40a08a090df209fc1dc51f580ae2afc30f810124be07446f292770dd220748fa81e110761be296fca3715ae25ba8fbc3c723ed4b160f08f76a3ef47dc4f041d180fa1c9c8d48725157e015c96f83af103620740e892c4a63727ec19889c8a58b27848d98a3514462f14880c2e9138d074630f92c505e612b4104859903a216dc752816100be44a4840ca3514a6271c4fc908122014bc64ee89d3136e2764840895ca5bf2afc02b8de50c3e218c08092bf903a47d64f0924323e9487e01e921ea57b187c13f92bb828200c295bcb9113554a7616083b8a4bf21846f25245909a37928fad1f5070d23be20d841d050e052c47751a9957e015c8d491fb90c635a264ecc9d1d3546a655f91a90fea27848fa861f020247de8f989aaa3eb4c3c4f051a9a726186a814c1f923ed2afe538807d157e3e365368adb991229aa3e8c03d00761f4255fc05720521f2c56d8f8d198a1ba40208b3d21be1be413981d9157e4242814cadb1f1a46a4374803b20521e2c86f51a980ae3e3466291a905823aba8d4c74f09f6140c8c7d3290c3d33063e48cc0a1bf436430d5091801e047c30f4b3d9d5e1d2408a861c95b729c456d92bc82d3) (ReplayFast.packedGroup 6 0x3e2c43b871f170a007c40c8229220e4eac7a99181276a32141178281225a1e9a9d5c0bf1d7a3e2c43b871f170a007c88382cd0e3e3d1c9da861f26df046ca034f47807600fc152908b072e08bc08d92209d7b3e2c05f88770e3e2e1475e80410aea41e275ed4191f152e0e4e78e4513712d6e4228d808c4327c44d1862112c9063656c80c102e6063472a42299f1602fc43b871110322e0c338867504523af40208f4716b60a7459b8ff696b74dbc08d8795275600c42bd8b5b166d4dbe1cb8ff705322cda7a3c6750e2221dc1b986a71e8e3d4c918c29d10113af61148f8b170619d43388819017e1c4443b83691d7a01047a38f53053a2cdc40187950236188c9248507001a36827a3d1071e8e046c9108af29e8f0e5c128862324923682114c0bf1f16441c40c8b830cea19c443b8711170a007c9e780410c964d141148f5324624ed2114c0bf1f16441c40c8b830c9621dc3888b85003e4f3c33a867100824d141668b370452046c7a392318eb220d450089cf07a648c27a3c8771e8e4ed283cc6c124a6187a5c1cb83017d3cd656c8251048e1faa5c1c7110c3e046c3ca90790de108a616687110f2a00c49da81df211608ba05fcf8b01ca3e2c05f86710cea2e0c40c864b26de010451189c707de28d42c28f3510f62b5c1b7819b0bea401c394822908714dbe05f864b26de46fa9ecc36f03364f629b7d4011707206405f864b1705498e43694049707472c5394ac9a0ae25da0f4c86d221d02fe7c5914726de288c56492630c3e186c0909421017e1c345c140bf90320db41cc801f14461f345c186fb222a00bc27981e900820fbc12880bea84321ec0cd85f50d7d2e0e8d9920714be2e0c507536f9f16498c43d936ea7ff007c11a536f8c3e186c08d9249159620a49b74acba83a2b2c378536b86de066c2fa80f88ab7156c4df4ac99f16187c0908ac8a0e70b84839530ba03e2b649b593ff0c39498e7c58f3310324b9c564cad90c363de4896926300822b2413f930aa83f1e2c896541d8dee0a04378541ba55e2d42a0cc1211ba54f8e9f1812115b2087400753e3807600f49f1514790da20f41cf83a92226148c57086c10d76451c2fa819ca82f2a043b68a68a82b01b417f541386522f8a7c5c8171f155046166940f83fa08ca14fc80b10020a7c16c540d8ec626b20f4c1e90535160e26e84db0a42160a93dc3151aee49ea9e7c71906ce4f3a386ca6d131a1c345074979864a0cb44bc540b8a4e444a160c2c1135d2e5e1928b96a81327144e4875b139502460a38090a80f0a0c1e15405959e20f27c5ca35280e3e2a945ca5314be29ac6108a709f174a2c9f28f8b16ee50127c5cf8b280f4f94411839923514b9651192e5178d3e2e94594072812481c7c55409a7ca208c1cf91a8a80f4a2c9f290db280b294c5118a71103218ec2c289ab14be271c1708f06a8071404311528ba7ca500c9458a2314a629c43889004a8072054a018a53236f29b48db8a72a80720549f28823235250069f89114a7ff046c75753fd85da22428c1c7c304aa460a573cae70f514fee3c98c5aa7f300b401587a4a7ef076c8ab53f58056078c57953f3a55e2efa9f8c78909f62fd29f7c7891fed4fb637c80690de5096e727825aa7d70f3c15b841ea7d3159c7e687e2a7cf046c1cb53e5946a20545298a730cae29cc40c91caa4df0adc3f04ad1880a49ba1ddc3bb02462b42937c121043a00ec344926f27c7140c90b43bb8f9609541dd85030ead4f864238843078a1eac68d53df85c22f129eec5f10e2e20ba9edd32d14e54f662fa900681cb03944f04fed90ee17c42be882f1fda3ffa700c3670e3243c2072c0e50ce6192c7008a72a35346a453750058c7640147c253d786be43c29eac71b21e14f3e0f092e39fea0a6a6bdc7871af64b8c65b429b846a08c414d8206a79b1b0c4b953c3830a060c03851a981ca192c40a91a914e54efe4fa8b4d138536ee6dd89b491e723cc53753bb90fa0b3c3bf87c310054ece7fd8ba909d523ce9d993bb277e278433986710cea23cc9e18a7314e24f349e78a6d19ba20d464487590eda29ac9b68a5f24921c6437853cf946a288c32582f3279d4f36539887b05e617c49e68cdd27a70db4391882e91e719cc47953d196ba01029e7c08f12da3ba46fb4373905e20641b94e5b8be2396a9e6c08f0e3a4f2e2f8857d1f4e4f2600e8ffe811f2b5c0cd836f0bea3d0c38f8021200e03fc07e80ad028e023a35ac36d0d692d7643b871d0afa2d729dac2cd27694eee9d9864b277e27848e893c327754f1e3c393a3278b3ef43a853c3a516436c8d953c1901230ec40153bf944628d49ded21d13c14eee4fc88151b0e29ca7a1c36f0bee3d0a9dcc77f24094ede62a9392a76b1c7c40153b381ca29ba9d8c2d103be2e6a9d7c481006132ee2f9857d197518f6037863d0b49476e03785a491471ee44514cc1803633025fdc11f17f540e634b80169ebf0b9c7af420d8a76083269fc7b71a7d3f1641f9038998317b47e24bfb99822fea705c6d323b5251e0f08e0a896f20fc25b46af8d5e251a0b6c16d15ad4eb63848bbaa15f21e48574ac984ae2b22002c2f3000938fe3588e3ea75700bc7fb523b8b3248ea854c2e121513d7e2c58f5e87771f2c1dd40cd85a203329d4c2e30715449633f9124a2ef0d5c8bb50ad8afa42b267dc37d19f5))) (q (q (ReplayFast.packedGroup 6 0x39640a80e4831b21dc38f8b8481cb205c0474091a4ce0e5c13d87fa811f3e2c0728f8b011e02440c68f430e3a4f2c33890ae831b02441cc8f8b012221ec04785f1031a0fc41f78041042719c42b886ba831b3e2c048887b011e17c49e9839f044a08a43cf818d0ce2084c14e8069222a149c36293970d5d0a7643d85f127a62b5c9e4422981223e2c5118819138e1ac40c6864b0ce2010412a8b43018a0e5c63b936b146a3ba44b6418d9f16023c0c68090844b3e2c048887b011e17c49e9871715ae00740c686711ffe084e2bb9114831b17c443d909d222902467c5808f0be2024438e818d1fda19c48fa418d831a3e2c04785f101221c7443b882f220e15f41148d790ce23ffc109871d044a24fc405422990ee35e4338867527a21e540a28e5a831b3e2c04780910e3a21dc40c857d031a35e433a8f532462104a0c6cf8b011e17c4048871d10ee20bc2be86b11af219c47ff818d04270dcc0788e5a831b1c7411280410f862022048c091031a0e947fb8a7119c229c459d84fb201a4a14109418d8122023c0c68a73255e1c5c7fb802d09022b2c8c341e9950e2804a0d89ce831b4fc47fb409181220f149598f8b012220649318a7114e6472c0c688350eb248120c6c64b1d7902fe51f89d1159226d2048c8190122288c4e380bf136a41cc4bb40bf8122206451a89c712da122c82b89aa8123024401d803f1032023c7c580bf031a29cc24591cb0c964ac456c901f001e08a46838d1a831b17c4391801b170a0dc47ff86b9200d02fe40c8f8b10da451ca028bea81233e2c0478091103217c405f80410ce215c489f86bc817f02fc0c64091903202440478f8b03d20a741028a7309164ac435880410ce22b641ad8257045206f21adc5710ce2003c24f8c1919710a767c58723170a42cc1ad41e9a166451a05fc5f110da0ea488985771c2902467c5808f0be21c5c0f480bf012200741b9829d007e3ffc3568ad90ffd0a7604880bf1f1607a404787170952206410286b5008219c456c829c895312a47c54091817e023c38b881912f200ec0618a170246024402e4a17807600fc50b800f03f2075443f4a1788ee5074999864b23964d124bcc08f1f16206405f81e90e2e12a435a80410ce22b644bc8707986a1c1a4bcd3f9280d1c1e9358aa88d6b07a40c6c67502420632254c6b1008219c425446b18cea4f8a05fcf8b03d2023c38b80bf28321ac401f87070ffe002c0918e4f072e0f0c01685070d691ffe3ff8251072e08a408d94070de51c1e01f825517060aa43838b430fff49ac6d04707845221fa358c717103207a4a0c8205008219c456c829d1ef20102254c50126150a7614e86f70de24fe4910429d88ee120400782290de646243d2422992764f9c91040bf90321c5c7c585f100362e141b880bf0076401c3588ad9018a47aa05fd13b040e07547e08234811f3e2c0728229073208a405f8f8b220e21dc04783f107de0a742548a71008242cc51189790f824dcc3ff8280853b3e2c43b8711008219c457282818aea19c440480c1885a1b02047c0bf1f16441c11480c10076023c14084a90e0e288c14e87c312f32db450b429d817e08a406082811f1612a401d808f220e288c383829d0df625e450b4b37846e0ab250bd11f141d1ad61c98622853b0b3c43b8c8522290a061678f8b10ee1c440b6cb37222903067c580c121660a045728040818302fc7c58229053a12a4010881902da42cc56c80c118c6010488a802f0d691ffe2ba887724ba01a499986c1094e066471a803082db05b433a93d88d6b4ccc2798a16895321dc38f86b5170a007a14ecf8b10ee1c449568801045f1e4c88a4229817e3e2c8838229045e460414e87c317850a767c580bf09520a742bd8ff6853b02fc7c59107230212a4114822f10ee20643ff829d1e8e460c37d914914e232b43258c08995b3fdc1c88cac9e8f32147fb47ff9f163fdc2bd8f470c961ffc37d897914e230268e58a2d143229a46048a7a8fff3e2c7fb857b1f1621dc404880105321ffc5e1ca71141e288c5e18b6d96da297a5e1ca5f08d24b52254c22f045212a43d5881924ae41e25c1c2550f4112a6254864b045e08a440c91cb20f125e612a87ff0ea124fe75394068fff4f9c65144a9a30208bc05f8f8b220e08a425483c507fe29c483c8b831446297c41a89f90ef21ddc4bc8b2b1c8112a68e29181007e12a411780bf1f1608a456c8f470ffe15ec90a893f103200fc79a82ad040600345e151c5a302471405f536f853a483e59d8802970726e44cc90a5170547167c58f470af6441c43b861f023600c41649407100524fe68d893f001d46067c580bf21663d1c2ba941900813d1e43b8f46a23f447c52f5079940629a44e889b5132e25e41708bde9e8f41e42fa86ba942f129c8e247079456299c50b89b3132a1c1c4ba4ebd9e66104a310c27b05b10a0601e93e30fa908be05f8f8b10ee1c7c5c2801f045e19c433a8041059a0a041b3882f04661a9c1548808850302fc7c5910710ee206438f8b85045e192c338867500820b3400f822905020f147a99181276a08cc3ac8323268a188441a8a2a8c432e0c907862113f23ba49d389588503441c43b82cd0e3e3d1c9da936f1caa0e5c12a8ea6845f3e2c05f88770e3e2e1400f8ebd059a08bc1b38233046a07e40ee9334845f02fc75e82cd0076) (ReplayFast.packedGroup 6 0x1a0c33986890d0e192c0b38599141e28d45298a6d00822f843848567050a0eec3e58dd913c229c4627863f1dda3b4c3518b1b25b611642598495158e053c0a6814b0b8a2dae4088386963722944868a7113560b8c41a87590eda11c42598751092a08dc563814f0709097640a825d14dd252e77184890ea614845b5425d84ba1f9c5388167102a1a0c3398bd312961a2452989f9187630ac3978603189e20d43ac821f001e010c04085b30bfe2c6c4c68347271a27e44f0830b078e0ba469381ef194a3aac47783849877059c40a867304ba1a1c3df807d0a0607ac879875718760a6442788089857059c339825d0fce1a0c344864b129630ac64f4de7903a26e264fc60313f2283c51a8a53135629c44f093610eb2313c10f800f17223b4c6d2804304da22844658e8d111130ae7bf81ea97a7059c3438673102a1a0c34492db105a384a5b5c2991009097640a825d14dd2c6e043906f23c60784244425d84ba059c4a58aed94da278475e938c92971a24343882d8776010212ec167109e45c441e8ab30282051c96e862282d316644fc89ab13c205a422c8c2a82d327e45078a3514a629b44d589e1272a0104384856705c60a145f08f3105f604e42598e87092a379a0b3c81514de09740b38869105a186c30f8815129601f43688aed02d21f149809099072a15ec08a83fd00620eac713416990d2186c0b4885d050230a2576c8691635252e12e882d02ce2074434861b24be1a5c2cc86030fa2252c57683950a3a2be2576ca7113c2271c5e98a75135a0cac7dd883504da1dcc7f18836929721a430d861f07e6048c99f85af0b6e17a41cc8fd082cf2054537882d04ba186c270925f16d607440b38c9f10ca252c2bd8575185244740b480310f564fd45388a5f15da29aa64fca7113c22f4c53a89fb1d724e320b3cb6b105a097430d861f193e21944a58575185205a43e381670d7e17a476f4c9f905a097492f8b6b0d2e16643018c9f0bd22f4c4f08a7114ea26b48938eed106a4a043b98fe2993f16cc9ac85ae96d729ac416825d24be2dac5e9c87314e12dae30f81210c3621944a5857b0aea141c954840323b9252e432861f23a61b042f4925290e73224536425d902a0974537455585a6077411a44298aaa2f4a12ec81b102a097403e8e35105a187c30d8873193e219c40e917f12964d64614933f16d616cc21482d7085a17fc01080f4929720b430f881525b6252c713c8670fce187c42e87c502ce0e542db85af022a24d40778e4e993f21cc40a825d00fa20b430f861b193e3b8c614851d007a389c9fa80311d1304647df4e27902a21cc64f9359105a16cc2ff80c704ba1f9c30f81010b3220747138bb69c632ff457e4e27906e27e45358a53135627844e38e890d363d2a5dbca01139e26cc4f483c7176d327e40a825d0fce4b6c03e8873215e16dc02f8c9f103a490c84e883490e7205412e807d105a187c30d811b10e63b8c8f893570f2a2ba60ec86f290e720b430d861f0236205412e807d15963d1c12ec81b105a097483c8e8a87230454565425d9c6a20b430d881504ba221c1c88873267e47f492a4873905a0e4440a861f02024b6c95f439184ba20544438e35105a186c30f81210082152c1c8885c84bb205471a882d0c3e186c57481d11c4e42bc9ac85b30bfe147440e917f216600ac08c813d04ba21cc4fc8e9b151e490c71881d5037a07b44e38c3713c142ce504803104fe1bca713cee31c4d2ba64168e350c3e186c0908ae9222538d6416861b007e30a401d8395105a186c01f8c29102a38d41fd86d10c3e2b6408d8f3521662b2c39682cb07364ccc00790d326d142ce4168e350da24d8c83cc8631bc938d640d8815105a186c01f8c2925b6207471a89c69ff705f47e64feda0f20102416c82d102a01f47fd87e70d0619cc7f690af090a1a2434380410ce61a1c2bf8f7f0f8e213c4004e8993f228d452989ab13c20b8c19e88350ed61da4627889705f622fc74450af8b6e16bc97a85ff010a2b2a84fc33d05f54276547932105f6503283cc7c710ce0b3c9e04ffb905a205403e8fed10ae213c41686730d0e2dfc400879502361ffe0a387fe9fdb20b47a3c7e7267520b64168e8b9d1629b2774c36521e13af64fc8eb914e13a2e8e08a6a9c9f129421c4e35951e378c4d5482d905a36864279170905b368440a8e3508b220b46ec884f107a071c5b9cc5316e538d69b18da10ce61a0c40a8dd91c4f4b6c5378e1393c226ac61589f89bb3218c6ec4da1902a2a2c8d986830ce6213c40e8da108b23a149038cb89b434b6c53789c713560b84195903c9af3100c0204ccda36632e63708a5e995b1c2450646ff8dfe2992631cd2f05f5306630d803f007630a41ca4c09a34e29fa5f5c9ed13763c044c04bc3938630e44fa4bb7a3e627a25c2ca7714ca1d8c5414b6d8e061c144c04ae595ca27f25a1cbb70c3d2b964b889cb14ae427c4f24ac99dc61d5a554c96b138a277c3618a32942f25b451a89e10d86271a4bcce8b0b5d24fe0e38e8b1fa216da3ffd31d0b6d1fee570900c84b7096c1cb46b99466271482b896a8d6b03c400e435b86b6289a358c24f0f0a1d42357ca130f5a2842356ce1314d112a60168ccc88271eb47fd43f1940e282c509907714210fbe4d482e113890d6e3d68a248453389c52e4225944228cc53491a31d1d)) (q (ReplayFast.packedGroup 6 0x2ac430d861f09f615c4752911d0ac23b24386915d103a2be474d8c9f038d1c3601d83bb024915c60b38cb884932a5454789b082cf15c434180e7023e059c752911d0ac216dc97a850309f6426c53380310e1a1a2434380e7023e20543938041001e09245f444d3805a00ac66987a90a064ae20b3d0f30ae216dc97a80e709f6047c2698b3d00fe059c018479f8e36448a269c0e70f9615c42db92f509f6140c08f84d30d121a1c3cf807f00620a0c97647f5a53e431c4ac479f8b5e17b42db89351f8e003c0158ae7261915c63448687105a039a269c68301ce047c40a85af0b6e17b409192f509f63a6c8fd881d1c26071e4f389ff139a4f3451d4123909e5012073c11f024619cc2f2861f1dfa497c30d879f038e30a4034803d0ae2151c35d86bd09ba21a409e819d01ce16ca0e3c123268e047a091c81514de205408f81230906071c3fa41238fea134c091894f223a0744565861a929f4d8c08f87f504420bcc2698123095a20542cc861f20f23b242db861b0ac23064632805f09c2207499291b322522a2c65792f1140a28d44a786e30e8a06fc11b9081041247bc91e8e9a95532aa44fb47f5902a3324206881509a633244f381230c3e41e408087f52469332668b811f1992120c22c918c9a2f047c664848309a64d6422c8123102a41e42d990630bae20748c586b914da2e845354cc9824632e63f5811e98030dac66447eba73e3b82269c1231802134c08f848315b2186c30f85b707422a2428f87eb185b076c37c4c0189a6047c61e812309a60e8430f81210c36426c2db811f1d9215841108815151213cc9cb87270fd601040fc81d31e6a06f2269c123023e134c241861f15b2046c7e344d38246187c08d8ad9023e20547e384591516300408f8ad909a6444a091c12310ad251e0c2832f1f55048e09189471d16047c2419324928f048c08f84830b6e2c2c2f68c2d00be20744a389ad197227224a3c947135e272c65cd29f1bc5251e4a38c89253e40fc4e74c2d9b42048e0918857902a29ba298c33b05f5048e42b8122899b14c421f41238d121a1c020811f102a13340918561038f46cc22c847f1d36481c5458cb8824720740918689194a071c40a8683023e133475281230d1216dc88e92f5033e426c64f83fb14ce1c9c1af82cb109e10e20e3c1c70999299e22a8cf0929f50243ad89710d8627f242ac5150a1e1a7a266c123023e345c87d8a6708b211fc9ac91730b66046426684cf0062463434188151bb2207489483772316489c8cc86b910aa30b46f048558eb2502441e827b04fe09d442a8d41055a08d40f6894f12ad378654586e08d73271489886b894cf047c021800b0d0e12b42db92f50a0e142c6f091b3103a1664921918d10261104236890919c230245339153136537866ec8c409a2f048c3448bd3194b3efc8b94bd3823e2cf62db81471f8d1c9e3938aed803a1362269c02d08fe3f1a091c6890d0e01040918ff70d06047c75284d308fe16dc02f8399103a1ffe8948d171759048e2698123103a445408f802d08fe3f1c2db90fb00be1ffc4a3c9ad135e32244d947ffa53e0bec1708ce1139d01ee03d8ec08247205426992070806047c09187ff1ca9048e545812302363f1c22c8ccc89a74ce43cf84d3038f213c0e348879386256c92289b889a7047c889847f0a3e473c31144b38de6201412ec2991f7905a61fd87cb10b9047e40a811f14dd059e75792ec823f09740b3861f1562407c30d84fb023e1efc5ab8887167a1dfc994411f82ce09740b4901f0c3e251c2598aed03a2047c576816704ba186c27d901f1562187c26987cb17a5134e269816697a74ca47448eae95db059c12e9380823f437c08f878b15d2003a259c16904ba2bb40e8925f09652bb612e81671562187c1dd915c928f059c0b48ab104ba186c27d858124be251c01d8ad1213221a4576494784ba2cf40b38ab1105905a612e8167102a05a43df807d16ae251c3bf90fd1cce32a466a918e96af407c30d861f09f6045465192ee928f05a44a3825d167b4b2c1ca494782ce09743df88878d6244b2386c1e31bc105a640d825d110e07445e98167102a3a0c40e81690e1a2a2c4a3835f193d05a640a816704ba05a45e98887194a3a34020814903a23a0c5078a5314da28d42b38c4f1dda38d475e8b3d0f5638ec3ef87e316ae26343b98495056a2b1a75ec81d193e32a457c4e8d902a059c12e8bd3110e07445388e83996e38d696592da97a7221c5e9825d03a212ce40e84b29c4f2ee44094ca59562059a259ca6d096626aa64fca6d13c23af44e34bd384ba07440b38de50c3e407c30d8bd309f62c6e08a8ab3109a4bba443c25d02ce44b41cd816704ba44b41d38169102a221c0b38b1b0f9230ee56880409637059c12e885d080a3a0c0204169903605a461d825d02ce1f2c1dd803b007e407c30d861f072a13ec58d93289877059c12e803b077607445e98aec985722b47794bd3872a4b2c24292bd274505a612e81670776074453689ab02d241e440e84b394e2271c41a8fbb0eb21db40df86f314bd05a65368167077627844d58a53146a09740e88285007600fc9ca89f91e622e440df81690caa22b47798a71072a4e8c965416993f2283c5368a530ace1a8c0c2816884bb2054537825d102a19cc3448687096601f47f64b1b8a4a2be2259c25d102a) (ReplayFast.packedGroup 6 0x28f2128c1c70d06029403d864b04a2288c2c28a6d0df61c243858a0f131a20740f0939d06ca006c971425194d629b440e8683033e192c0e380a5050a09444e384ad0b0a0bcc52989f9273a3f4c13d855f0f5e38bc3f1898d055e078438d8365211d09ee2c285c50142028c5ea8e8f154622c445d891700e2126471685a684a3161474785c513f2294c4e380a31fa6283c6df849502ca1d845634221909e1fda0e3c683146a29ac52f807b144616148d981c7103a07e64f091011025071e0528aeb074a29c20b2c567092a2eec7fd86a282a72f0c4ee40a594de29b43418a3502ca01ec5118a530c963a3c4d58ebb14d6192c5eb86030b0a27e49ca89e11e620b8c6a185bf05f611243678067111a224446288cf014a054c8fb416594d601ec34186030c9605946448a71109e443a0cfc07b1445059e1578b3682cb2a2c0928a6d135629ac8d98a2302ca28cc90e89de82cb2f345d093bd13b227c425f82e3213d04961428a6d023326ac5358a2314be28d404fcbcd03861d6c5d487cf17420df47478bd7097e294c75d8ab91142027c474891b1c46090c3d7811882471ebc717411f96e620f208cc743099a33ba073ca0f0e1229b203dc11f01ce01ec33988651fc901ee08c812301ce01ec3df8ab116ae010208cc11f024a039c3f381230c3e01ec80f87bf077600ec90c937d0b66059408c800f1efe087a092c07b077600ec1ca812380f61a1c344812301ce205403e804101ce219c08f937d0f7e0b3c0928809028e16dc26385b282cb328c01882c91a25048e87980e7023e205403e807b26fa1efc427812517ca207409186830e4d049665180310592200a091c6890d0e20b403dc0e70fce047c40a807d00f60494091848308fe059a091c07b01ce0494433811f0246088440d881500fa186c57c85790a3e4e5c40584d905ae0072092c12300f6205408f80e700fa186c30f8ea502ca067c9ac85b3099e30a401e811f08fe120c0738815103a04941bc89551f7d0496614803f007a3a24018812503ba0b4c004900a833f048c08f8c3d02cb048c08f8ea500f6187c30d881501ce01f43f3911d0b6e3b2402f81650f8e1f148ae819e82cb048c2db805f023e3b2488e807b0c363a9440a80e700fa1f9c0b2819f903a2b2c0e3416580f6048c30d881501ce01f40b284f31fed059630f81211af2187c090811f1d921584752861b01ce01040b28ff7003a15e49cb84d882cb3cd41669369247a3fda091c07b102a047c073807d0fce0594241847f0246059e30d8867260230a42b98b6910020b543d34123903a047c03d81650c3e0404091848301ce1f9c1e1412382ca01ec073812326021f1c3e29216824701ec40e811f02ca120c22c881501ce1f9c03e861b0c3e30a42a38121023615cc40d917f024624d49ab80e7023e0a0c13d81f8824717b40b384dd00be006c5388e9121f2382c0914167834217b40b34165997201ee08f80e70d0e1a240b280410f8e01ec6ed847f22e640349a8811900620b241418d1280f705942b0816500f61a1c344804101ce047c38987c7001600240cf85b700fe4bd43ca85070dea00bc2bc912f03c901ee0b2856101ce1a1c344816500821f1c0058815033e01ec43382cf00fa3214283805a80f71a1c0b286890082067c40a8683023e059403d80e70fce16dc02f8250833f002c07387e7023e403428385790a3e479c2544165833e0594344811f08fe3fdc652419fa1e6059488e80e7023e067c3ca8c10833f059488e8689023e08840cf80e70b6e132c43382cf07f60c1421c44cb82ca16dc08f82210d06205407387e70995094640e81c79552071c89482508997017c40e87ff14b228ec4ff89cd128e25ca128ca0515d62eb20b2c6890d0e010407387c717a6376c08f847f09061f9c40a816510ce0b3c03e88091006131c3d3839b26a105965e991730202047c07384830fce0594128881d07874bdc5db4251a2e624d407387c7023e1f9c08d940707860b240fccd130b6505965e99173023e11d40078ddb0bda4d4408f85ed01ce1f1c34486870d061f9c40a840302360944a0383c302ca024403482c903fe07e440283750996401a0b3ccc106ea03e2091c3ef2641039e0918673023e187c2f280e700b216ca073c0e7024619cc30d84fb023e3bf492f861f203e2ac42f2816702c21afc4268f7f25dd059e020803b0f96134c3864123823e059c241847f0ae2285c07381231d361ea44a74a17902a047c0b38483024615c423f847501ce331474d8a1714ce2b4400790d7103a09340eb91ef15f241c45728c9f14ca2aac5414a678246285c93280e6942f039c01d83bb1f7e187a091c571023e059c23f80e70d061a1c3448123010201043e5881d21f633f402e8619023200c41418d248f530a0c3d4494f97f6187a2b8c11f02ce120c866894f0ae2047c0b3847f01ce187c08c8ab317f526a63828990929f059c08f8483219a039c34385710d1201041dd8683023e47ec87d894e8ae3047c0b38483219a047c0b3812308fe11d40738de50c3e2c6c09190790c3e059c08f847f0ae2046c5f28b430bae253e40e8a3512da26ac4e389f9212e278235cc6b9135115c601883a70249048e0b3811f0906433434180e702ce47ec091857110a72074393ca1713f115c608f80e708ea1a243438be5156620f442992b882cf059c073811f102a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x219c2174007814a001c6628a35103a001c052854700f60744092878727464b6437884812579049600391fb000e029465581251516151c0cf81d10f561cbc30189c713f2294c4f082e90b0a0a1419883c7186e3ca45368a5f1a8e07e401b81f3092e0e0a0fcc1f914d9125e0e384ef0ee2352a092c007014a47ec655854700f60494301861b03a213840208149157e069451193c70707294c4fc89e114da271c9878a5f06623ca42c28d4707061b24231844f0836125c7e6438385d20c5405088930592234408683828a8f001c05285fb10b2151c2808add0ead151e2fd84050a8d17ee0038ab1014a001c9f18547824a0102254c1b7040d0f0e36393de8593229445088910caa02846b84123821a0e2a04fc35321e1001e51a8007013e29b403e819f05924a2a04fc07b000e1f5c979400780f6027c93b881d073e001c5bb91b30951001e51a807b024a027c93b88630fae1f44545839f2352010429486031446294c00389e0813f207404f400794d6161452f8c57174236e417882ef08c622340038891122a247c24c93b31d1e1ec432c88b0813f29bc51a809f0246067c2c28a6d10be457c1e14123813e4424536409f94d601ec301809f146a288c2c28a5313c227e44e3930f05d20cc45e286cd0d9e048c019823f1ae23ca41c680a11ade043204fc09f1469133e15d87610fc1027e1d2809e8233251c4b6409f93f2029404f812502321c243858a0f131a151c8ad4119951e02940cf8a53024a456c2948119099e14a44e38f290b0a0a140e3875f04f5133e2c289c7099e18f44d544cf8b0a0a141e78aa3038e1d7c6b541c78fc21f7c7958fcc82330294092809f033e294c8ad85290f6226ac4e382e11e9e3aec55184cf038e263408c8547141d046675d8f4f275a04647e6916f1b7e170416d41c79b2e071a2a3c71b15b2187c383811b1411046625681192759133e3988bc482330aec20c8dcd0a8d027e03d87d71516288c4fc807b151e180c5298125014a456c29485fb013e297c3ad87e1056e133c08c409f852e027a2fdca5f1e522f345d485fb1ec200cc6fd4683837e4fb232ac8ad1112028429b45fb979a3d8437e8ba90b0a3ca42fd8ac50c731ec47298aa28bf71d6c68e8f8f0fc116fe4f183c7139115c689889c48ac31c243858980888f111c53e89a914c5111e6728447132513362668a7d14c61c0c50944cd899a1bfc50a4547951a1a949f585671a32281c75d899e824b2054092453993ae27744f489e3201e279222fc3bd2136117c2fd84d489a727744e183c713e9133637e8cac824b0494265c81b1469049603d812523a10f6e57981df00610a1632c8f3684bf0cc45484125814a1334092825f24ee27e212fc19f04be0294266812509a647ec4fc425f814a1334092839f13f1027e5358a5f1356133c04f4125814a04940e8825f07b60a1453643db807600fc3e5878719524bb4499918e850b01ec0cf81252352294c4f08a6b0b0a0a149c6812386620f1c1748c37062a204c05080a30d9a1b3c44688e3154607d42af812284bf29b4301828500f6067c09280a503a246a4545881d14a607e612f858513c2297c4e38d4706620f1c17486c3186e0c544b681ed014602840fc85c307b6157c24a85391c5e1f8c507898d055e006c1b2823284bf105c54792430b0a294c4f089c713560f1c61b8f4f1bea097c0fc84cb0b85134e2c289e118ae0ba49c6412594de0494052841709a6213488745079c7a4fa2269d10f080600fc56c83a910760e9c79a935721d21be400781b724ce075416f4125833e2a2c09244cf94d6297c5d484ce824b0eec142807b0c06444c1d2850b024a133e5358a5314be26ac32c86550f9e3aec56341258b760492266c85f1bc9117e84d916087b73ca413d41f98caa19642c283311e52229c55188ad11a204340fc82e91a4e0e0c36183db11410e0e20d826307050f6e45388bf004e18e42d2845f00e2069c5c8427b9f9a106a0fcc9e513be1bf46a38e33158a1a743b886e2814b43cc40a881d014a0eec341807b03f247ec3e582850c96133451889d9254628f44df83db04f628e21edc2e9189e20cc776869f0d421d6468c875107b6052c11b838c899b067c05281f923f6192c5298417050a29c4128c63b189e2f1c7478bd70d3e1a84295825084f7219c167807d241d07e60fc807b23a107e60528cab014a07e45458787267107e60cf881d13f207e45368683146a01ec05283bb23522784529864b1fa62f5c2c287cb07760a144e38331078e0ba469380a10146132c4d58d7b14be32746a3875902ca09ec2af85390fbd132e7b18d7d03623d9470641f98c961a0c7478a34814b01ec0728683146a02940fc8b770f8e219c167807d1efe200a1e0c439222a2be41418145078107e60cf81f914da29ac529900f14e112a65e089e483f3067c2c280a5103a0e7c93b91b303f1029640a8683146a01ec05291d084a305340648e24814b01ec052825110be457c5118585078726ac4f082e3160a315a1caca0f06f31c0c52f425180f60294884868324a20294128807b2212288c03e82c994a640145384251814a442499d42219aba3a3a0e3cd19183d029640a807b038e46a45148a5914fa29dc0528221109e443c8078a82844301ec5148a77235229645328c21074a2a0a0e3c683014a01ec0e38251146e28e411092a31716) (q (ReplayFast.packedGroup 6 0x453402084a309ae15bc57c40b5863e02cc05a80af06d6006c0fc80db032a03340208af908e6003c0e9914c819b00fc105800d08e6081c066803084172a7400741f9863e3a94105871b08b21c8c05984230e420a041b5801b115e017c57c8473268606940e9914d0082288c1c18a530732169c0fc880d0b0e16245268a4917623bca1c1c67718d90c7e105872308463a941c1805f063e102c1de845914460eec2d3440b8aee2be21dec01b05023a94049840b09ad0c7e18f8ea504161c8c2118093103a10921c1cea504161c8c21187210e360a04049836b00360e0c457431f9d4a082c39184230e421c6c140809306d6006c18f9007070705d40cd83af06cb0e441de839106ca0e0c21b8a3d0eda33ca21bcf83180612445268c871f0a31843524425944628d46948bd68847001c02b431f84160a04049836b0036063c457831f081712445118f8314690c7e02f8af902de1c6c3908093075e31b418f84d7213649641c88217077b286c6018a1c842f0eec10b85a4863f0ebc04983bd24b20c7a1ddc5870b0a28ba1c8ca5714b629446438bf684170a041b5801b041600f405980b1031e0d1482e8391001a42521c8c28106d6082c0c788af0162006c183829a841702ac140836b0036021c03c820b26860e4426d849f0942010406282cb281d082e00681d31fea2d64020820b0946424a1c8d34308e62be21c1ca4914ae300c51c4365948629446018a3285030a0400385e30bda17cc04983af063f0c7c51e8a5b1806293218fcc87106d0abe962871b06890a062f185ed0be6024c51a8a2314a631245394217990e189c526420b801e0314056c1d303f608c2055c36b003643c41d7830915f2074c10b8233055e0b5c1658423086a10cc63d905d01ea22bc2f180ab0082082c41080ad001e127c8b4420b80360dac10b8233086603d416590f1075e2be418481d3055e0b5c211843518f6417445780ab0082178c40e80c50016082c6788f86815717cc2f18093016202ac0b78821001e001c42e916908a211543d58491097a149c3ac8a711516321c3f083831f0628e210bc36b21e2085c00d836b01ea0c7c18481d3050200ec103421786d60c2410b81d3037e0eb41d5839915f20ebc878801b0336063c212843718f60d9407d8cc10bc60e4401f81fd05522084003868d10b90e4615080410ade0e4426c854f159a32145378a531446302431d9192872311641de852521c2202c5458f1486cb006c070831f040e00fc1548c850b061744255800b01890a061b583ab07320a841d683af0036395c82e80f5115e173418f85f31042081c003803f05521a3456686d114e2321c8c9420b86d60a041d58399075e43c400d82d7059610d4219804118f6417407a88af0ade173405685f309b2117c41084590a4a001c870820b065f321c53842818156063c63a424786860b9c83d42278bd62c2a0e8c6f1197a202c2638b7e833f21b441e414f829e053418a414b8c96001c113864b015204ba09ec2e91ac904be0038a7280fb0d949ea407b945a4d7c5344007902a001c339807d198a04f40a580070ce601f440d807b025e23cc2ef89b0827b052c4ff812f13ce207409e89cc82d30cbc4b9412f825e01f20a5c07d000e19cc662807d033e052c003867303a205a453687bf0501074603e819f029620740038673025e07441238a6d0f7e21740d790df08160e067bf9204835f1e1466c8802829701f412380070ce6207409781d10c06125c0a58b19035e2be43eb89c713560cac9b089ab1c623c72140cdff008106be09789e0833f01f40038673198a2074003886500fa29b4003886910c204bc301814b8e5e29c44e389f902960ba44f0414b866227841e38eed186e2ed48208385070e06bc02688ee825f0eec61d4091829604bc1c0407d94de29ac03e80070ce613bc04881d1033e0e443e2828110b90e464398496833f01f4003867309de024424b881d106236d464f4091903628d403e8091033d09f64ae90731335067e40e819f0082001c4f089c705d219cc0e88bc52366186c30f8c29072104f617483c7000e19cc70d407d94d6024424b84ef191217ec0208a6d000e19cc03e85750f8a2004404827d0d82186c30f813d21891a263b4876b11491a1e4bf834b12bd19668128c430fbd13be2778a6a8cab1dcc79d44ef89de001c4328a6c8bf7001c3398f3288070af40f88381083d024600386730122125c20181d10bf629b43e3936f10b917ee53584ef9912125a201c497000e19cc048840310ba1f1c277924714ed13be04880070ce6100c42e87c7103a206c24b807b09de44541cc861b0a3648fc66185f30bf6322451389cb135e241c4b845fb944a151e4e489ad120e25ba277c091092e001c339840310ba0a941cb81410f8e20c441a8759240e4fb413f922103b64cd224bca71048f3f0c0034091903a29bc003886110d2219464f884d092e001c339886115b22194048824727da0a0c62287a4848f001c339931f04fe4cca048c403000e19cc4308ad910d200fc123827f2666003c79a81db0121125e24b800710ca3382123c403000e19cc01d803f10fe003c999824719ed125e003886114e110be389857e800f205440d8006870728ac5138bf7144107e64f289df13d24c0c5fb400780f6151c00391a883e704340d4838a824b3bb454d8836800f01ec00391d0814b) (ReplayFast.packedGroup 6 0x41c5634b7d94722a048738f8889fb0cb47224035806600d43dd43718ff61c7c07285e710ee20bc072837106ce13f25acc71f06da3e9c43c82d70bd612a401f93c092b7060c35144fd88aa13f49c747fb81ba29c406e91108e0325a419489c28d232d644ad8999067626e224bc99d07a626d20d0c9c3092e26fa06ec0dd01c904be66392e881bf051c13f83070771037606e8dd701be4d6441385b281bf03743488dd681bb1fec413812f0ff621b41cf83a510d616bc2d9845922e6046c0908935034224fc06e870118e63b8c98440dd8b660e942d79173126a037406f87fb10da04841cf811b0342206440b9006927f121488947fb81ca25e42f791130ff624fa153c2a704092dce3da826a96d31f249a54b6794a229543ad8a5696b34e845be899c89cf139c8854b57a486315a070c0e106412d0e8488a2c96373eb42d9497f9f12268a435cba7165e21ac61383b320763fa43c08b1b102a2d0c6e385b30bce25fc5394b439032490c8d98815102e023c5a1427d936e09f44eb4b43863e204a59ec9eb05c626d205bc0b7001d25fe4fc8df712fe294a59bd2cd06112c8651a866114892c6e3c88ba696331c4c9fd4b05903a3442573c2cf07f610e2572c98f0ec6262a56ec2cf22e92b660cd85f30d892b464c8897d2046263a55fc54b08a52ae64d18d3d0cae001c4da4ab18de211ec0184aa982e2033254ec19f15370edc5044a91876e28247d9467f8cfa19fa546c5510199299e3bf8c328cff19fc020475388a6152c3a8407581ae0364022807484bb2004401857508a609743a94a43a1b208ea517c6df0601285e36581f4942b3e2451c4461911a11845624a058ea2152c3aa49a987fe3d6a4c0c03d007e10422d4c2f50b5125fe8238a4492ab11a48b5494f8bce44e42d98e6925f1251e0728a2317120e7c8be493385c2504a48fc65d185501ae2c38f690b4640b403580631edd23ce0438af908fe16d2477c9c319da277242dc87d10b522ee241879e915f1bcc37881e3090a00c2439c9770f5a25ba431c6bb1fce20f429187a290b33cfc540416f82de401a427c7ad14f9213604e8f92905b234c0c5480b947a28fc4ec8a391b3e28ba3ffc66119d91fde29285b68fcf146c3a747d1822a188a254c71f0bde206400f84a904651f2e5148631149517f636086bf0afa17f23d3c6611499129621c8141094915764ec82e9137d026617487df0fc21574640917901322a8a2bcc5f3003615e23a1c1c305f11cc6501800713e510f64468df9087a169a391c843052e211a386c36b16411c1e38d8b388dff27447e489be8d3b0d8c43d882e8813102402046938a4a16ba348c8270b5d1a362d785b30a4a2a22339c0890b6517ee3288d868bef31e451045df8c8617463b488328b9b1e1c75f45c38b1a198c79b459f8386164c409459b8b1a198469985c3088a13b22c4c8a3108a210c1f1865b1159160e7028e250d4115e62be872109b915ce16b872118b9150e2f885428aab19845a645438e3a39da277c2831f65136e56b887b126a0d8c41744d98056093c87544d78f164322268c6691085131e2c78eda895312a411a44c58a421b0225ec5e91cd112ae03585a4894720441a182fa89433ffc69086ba893f21ec2f893d2892f195c32689d1000e2702248c525161911ce374938e88bf05bc07e44558bce16ca21bc23f070910965188a3d0c5628ba1dec4d1139d0eee4ba8a5b139e29347a28a3c8723167c003831f863e0eec50d43838b3633ec6de43659a1e273a1a2c9c107a627ca18fc3bb18bd0b46500863113dd05860a2816103410abe3b7904c8503131401042179b960b9476e877a841705bc0664207913224642c28bd70b8630940018498836f4ec49d740af8062282462d4057875e015a055c4f90e9d01e61fb832080af015c2fb85e30bda17cc057836b003601e402f82af18ea05d4055872108460e440db8a2b147a29343138b54836f321c3508d5f148a19345fb8a38816b1db4638407980ae178c2f685f325ca28d202bc0af06d6006c07d8b67016a300402f808700f205d40c783af00ae06dc1058281040e085c7c5842305a1085e10b82d19ffe136c2c185210aaa00c2103c0af00360dac07d807900ae30040c781b704160a041d78175010e017c5b3800f08aa186c10b80af1802006c1b580fb00f22d9c05a8087075e015c0db818f04160a0400784550c360104791817500be3ffc14d834503ba00c42bc820685032e3c2e941b780ae02bc8998057016a0a040db82d11cb200c20dbc0af00362d9c1b580fb010e3e2c2118079016a08cc5cd81b7001e077424f916900610a061d780af180205d400d836b01f601e4043805f16ce085c1408ee9040d0a061b5801b05ae15cc1198b9b09ba06dc24f800e842f1c6c390820786ca0e441408217143628742e08c1680af02bc00d836b01f6021c02f80571a4215342a187230846135c22c82068503085c3508c871455081e51185a70b0e291202bc0af1802063c00d836b01f601e45b380cd04162e3c00d836b015e30040c7820b16ce02d402b82068417074c8a68040840f006c1b580af01f607e603c800e80af033400680411e46206c40b869100ae0a6c8b49390819b1a340038692815f0ebc05740b586d6020c059c195115d02be18f80b3015e0a041b5801b016a033425084d722ce2be2066c00f03a6))) (q (ReplayFast.packedGroup 6 0x1e1c96686f108a6120423b803f1f7a067a3e9c5b30b5e02146c5471d88b2388235ac6f908fa003a246cd4f0b65067e3a887550a961412078c0f1033e17c440c882f102a12340728455138e29cc4fc8a71060a4e944d544a19a0e1f4a246c81514e6205c1b9c819148a122c60c43699f9228d2078c0eb06e60da43ac80f10aee36049b09113249511464bc80e486e71d6407885770be203ac1b98e9b0f52089c072887e81e317c441786bb0d8a1ad469085f1102e3ffa075c71d10ee15f464180eb005e149414f40eb990603ac25085f10e3a21dc417857d1cb61aec0788191032e34842a1804108a22d743ca848c990721dc2be85f10e3a20bc2508e9d01e21b12075c4a10be21c7443b882f0afa320c2da80eb1d39320e43b871d102e12842f8882f0afa320c2a180eb226d320e737803f0a9e4512250c57d10ee1c742f8801d102e12820f4cc8303d229cc6ff85990e2e2b5c0728817148234ac99e4dff90324b9a641c717190637fc56b8a73044e37ec40c89bd16a227ba6ffc227143d320e536822701ca28ac50e8c83144907a65398bb714e637fc53688190e2e404c52d8ad703d137fe6fd88190e2e295456b924d1089026e04d80971549057e04d815e9bf74abc6c044fd93f2271c24584fc9bdf270c52e8229155937967758e1e9ba30f546e8488f999222b47a0888e9bb324d49b247318c9a195c39840cb85c61c242cc8837106a322477687590eda1dcc4fb80cb027218dc17f868313e5032e4fb82e31142229447488bd11be37645718de50b1e032c4094dd993ee0b8c17d82ff068206fc6ec81ce95c701cc0008ae29bcb0b8c1a18b7b05f222240df8dd9835a4fb46b989f28197124c2218c05019612d258ec65f0cc622c2547d001103e2a3a54dca9b1bc2376458e4de18b6e37662428e9a8aaf193c31485570d3d3736017879b210d371e31b88a492b300c435d85210b5d0cce4d58a23211225b2193c32712b20ccc4cc406b8c6201aa6dfccdd133936f643b85e7105d32ee2c686630136171264ac3d7192903ee00d80ad0afa17cc65d84df08a207e437580fa9b6b0b940e74da1903e472a6cbc3d7251d35ee034938e9af3353c07d4d6b90fa0b5c2be90c09ac7479c3e3857d0e56200a6afc5751a79352e95686c09a8f04dc5b84d3d90ce43ba3eac803197a1f52692c2eb1db934766e28d1990b600c268bd29914e1343e2f98fdc99fb19ac81a4ae58bea117a1fac3f507ee01021b2c36515ca33f4199834b1a1e20645c24cfd92de1d8c4b54365932a25d41a58333170a20641b24cf78cfe217234cc65119d9144601385190a2211846f7869899e711a4381880d0dca222c0e481cb0386370444d88a10a32144c2d584b900da0052678cf7d0315339619582e107c933661e98ac29993199c1eb8846998b066c43e870c99871b647854cc1978e168c6f68ef899731bcc0f181db129d32be2f79068995b179c7d38f430042117a652c9b713b24a0c7c9449190da179c2d78491107931f663e89e881a3070c0688dca993b066c1ac8438990f13e40214c7d8c4e20da2b5c46f18fa15aa255c64509553216321935b17a131ee81885df11420dec7a0884498f31dc40e58e1f156d312e1eb8c4a98eb1ed41ea884498e719747be86a08dc70b9c03382fc81a3203440880d088c338cc37186e103861182632ceaf115d055e0ab815d2469318e4348ad8886f0ba4448888d116245e421b4111816e04449344c618bd216cc7348d4e88070cb4201420d9bea083262fc5bb27392fd61798c6292971f0c4a5412b800e2fd2093c823096d023e37e8d1c8103001c047400f8102003a08bc117001d0446088800e823b047400740bb8176003a03bc077001d016602c800e8087010c007400b801604aa004c009024d031600480c498bb258c4b38e4d12e931264c3863113050b4616889f2988b25c44af8d7d12ad310e4d58a6f144625b494389e0987b189c9cd4c3b8b0e3c6261bc5870c5e143c2d14a9f80362a7a619c6631857028c5eb4c21949a296c3268a3c98333e2451a4c09865e4a02600c7892229125e24b899897f7271c4c689f91e0227825f5c54908a52fa65f589d497cb19845e9c9bf07a627c259fd17d10652a0e3e88a8090ff29c44198849a2fa288a3e8ca1514911d263c38f7e81870754993407f8a0611f402d405d80ba1e2c3c48a8908aa039202ec61f0c96206402e800727b5017675793ef00ba0394424920108aa01fc7e8405da83e192c9f78eaf0236001c3e8866f0cea19c402082550c46140c3a487a11352051c59a8a83150a26d451f89d110fe003c02e809301862f5c89b8a2c90ff21fc0df8fba9507507c757811b0c46192c54147d196761f42541c74b17ba0e5a424d41f1d5e046c42447d1a7de1e1c3bf941f1d5e046c53f8a5b15061f4451588498c463b543a58397028e05c42d985cb01991f464d9864b023621244e794030fa121260038a87025a21241ce8a008fa3046c4d4804108020e5c3a587d090930cf41e982e117e221247eb8b3f083a3d8c0d3817d1c192f0e2c28b249783066c2f986bc976f194499e4bb5902216925cdc5bb0d2e19345cd91b8975b3a3c5e886a10d3e38b40c3852b1ac6234a128c72304a12e9e35f86c50cfa160222fc81706de066c9ec845f28412e6e0038a48971f021c93a4b8b9dc6335c7e5874e96ff) (q (ReplayFast.packedGroup 6 0x261c10b82e3091a28742ce80671db1085e3b58519042e12342ce8a1c930f1a4441a87590b3e0304397929912ae261c523c86506460d044c682d70e2a357c40187c700820ff47ce4987906a16643b588370a321a5c57e8c511d2a25ee344848d8a320b8c24687011025167e2cf895780d229ba2cfc9f90b3e20dc41a85190fae0b8c19e8b9110260bec6288de51fb206b44528fdb0d9a1cdc1c5804711211236367876b0919167e003859f13e616344a5c81b13e1167e41b88350a321a4434b800700d20b8c2cf87cb067a2e4417d8c5104da16744a5459f8b32206c3488697000e01a42cf8837106a146419e8b9118a209b44a5ce950e0222922cfca4b0b1a28ea1e0d17b07810cce40d839081831a44003806905c603041999299148e29844ab883915fa18d431b81cb114a1c0462b43338d222194003806905e61efc3a7859f014a33dc4a5867d23ce0b3c19184530d4e358c2d7836b0665252e3df8865014a33dc71f8ae681831a44432806905e603040df8afd1296255e4328a7712ae0d0c0cd896e92af29dc1a0832b068626344e4896f07f21c32060c69110ca255c1fe83fb008219fc6af85750181255e348886512ae1b4442e87c500821bcc43281932445255e348867d0cfe1f1c37c800708a61d3c535494b8f7e1d4449d89318e2a3ff243cd24f23e608fc0818b7e8e23152422986f8891b36b439b848c8e0318242c981a927511a462ec868f9612294a2ecc0071489167e1e28eb1249d12366c1838a877b0b8c19e8b911fb2167a193c26d228604ea034cd8105c624c403485e718fe01a41de887b126220642ec85e7064620bc19389c707ba493c11b883519c21d643aa8751271e35ec55f43278bce21ec191882f1032089c38c802108be0c9a1dec5d9126201a42f383bd05e627f441a876d0eb227dc734868f19ba1c6440c86f30d220754246468f85e62bf40df86f30e3236fa2ecc3bd13f201a449885e705c620647d38cad064e0bec02f8454864f0bcc193897b0652255a034c931077a1a3c03489f50bb229443888afd1aaa262438f8819195e1c02388c1bf03922a0c4c445d98d1e0ef403489f512621c4440c8caf102e270c4b48a3107ba415a034c68f106a1d6403487111b461a3c03488350eb224c41718afd05fe017c11382f30b6e16cc24285ef0bb2206434845d98e2221e481082d7002d01a641b88350a32313c34787d705c64a6439780691fb63aac1ee8d5080d320d494c872f106e14646278b090d1e24c41de8deb00d227cc454889711e222fc2ec81bf03922a0c4c345d98b320b8c57e82ff15c60ca46a44069906a4a643ac868f12620b8c1be81eb17ca0bfc02f85b70bb216cc03485eb09123b8c4a592cb005a00bc4bc86230476154481b825915912f9641a8837126237ac3978519189e0ef417181bf0392070c45488f11a2a040430f864b19da20644dc8a8312f51a3e9a0868e96bb00cc086468f94a620fc41a875912620b8c1be8b0914be005c38c8817148a1a0c2db848508fa2d740f486f319d21a3c9e24b5d92622c2440c8a4505c620d43ac86830b6e4a4c62c810122e524c60728a450be3393451143bd906a0ef436992990eb23ce21dec83710620ef42cc80e510910ef641a85f10fae0b8c1e68eab106e14648f98133077a22a44a1877b15fa493c39b88e10352073c104802912622aae41b83cd23e604cc41a851905c6005c40986970c12191a1decaab106e20d43ac85f1077a0cec19282e31ca2063440c89bd138a270c2f78b0913822cfe34185b2877b0cec19288310b322aac728818d10320ef2555c819214917c641b83cd23e604cc41a8519249e0b8c75585f1008e22a445288a111c223c445e88cb14da2aac59f8afd067601cc726859d021a00cc0da8812967f06a40e783cd05e60df41048d7d24f12a760e7813b0eda389c51c45f185f60bfc19c81a914da22a455585f095073e9c38f836d05ae17bc2f593fe8d07017c34182fe82771b5c09d4441888238aa286c4430c1e3a3c2868d6d1acd29fe6f685a30c7a3bda53cc9d1066a265a2afc55f0c9e1a7a4d2d33109f644520f4c1e927d925e611d80cd0c351e96378941d0f49251e3298c3c90ff1b2c7f547178abe1ebc04745f191c2073a1a2c27f1be507a60ea81df20bd03c61a280f101ca17c45118a7103d2297a2f8c81701ca20644bc434594e6205c40c80e50732278459089c719da29ca0f4c76d167d04be1cc932c81e329cc38b8345025e03c440b80e503d234a499e41e98be21a72078c0e501e204bc0f48a73068a205c43f8947134226948679010928f33744f0896d128e28d2097c0e5068a04bc38b87490de2120457c412f8e2e04ba43fca4d14fe28f460a8a78868b20641a2871701ca4b9c097c749025d0d1607283448fa325c44fe89cb0d8628e21a2c817103229cc3e892af10fe21145f2834492f3439c541487f8fa221fc53949418aee120426f47d18e921c5c37884811fee03c44f080e5103229c44fc8a6d0fa2312441b47d1857a25044e347539f7a00fc229412f8de61bc449d848108ee067a078c81701ca03c46948a730e2e04bc3a987d110fd1d4e9d1878712761bc43a9875490ff20647e247d1873e03c409791f881e31c5c4368f0901e104be38b83a5025e32dc06e412f875e206454e8717074a21fc40b8a73070604bc3e8487fa746) (ReplayFast.packedGroup 6 0x200416b87c10aa24a640da93ed00fe20d413688370a3220c41718c5d18920d0c75b8127172a3a4c74a41b58aea21f40da8cbd0dea0b542428d18836b216c3ca413b8c123a52091c2d707ea10e41e081931ad6010400f9410816f15d465e8809197e1fa203fc2e305fe2bf40678835106e146409c813b0da601fc05b88971fb6234445f89570686204c39b83850716055402381b5021902ee41a806905c6204c25b8737249d02de17182ff106e04e441a8afd018201a41338eab0716055402380b70c62505408688cf11f6048c54283dd079a02ea091c2e3106e20d475580b7282a18ec2cc83c50ed6098409d812315fa030441883411722263438a8329059625a44b78c5d12be43f49dd8a4300810b2e1e2837d266e0b2c6828a0286530d044c6832b065102de17182ff106a099c1c5804702023aac0aa83c50ed604ec41b81390eb2048c02f8afd1062255c1a08b9106560d0c4c680731172232c0868603161202dc194c9c31372331494f40b7816e258c4f7832f05970b5c12ec87d193902de38a837d0de61bc40ea847d24d21bac05b896912de257c87f887d04b902ee25b834e80ff04ec17182ff106e04e441a85190eb2048c02f8afd019e0304034837d0b3a012c05d876b04ce3aac1c581550202182408688cf119622f449580730c8e031c1a1833f0d2e29dc5148a4b132601fc2118e7927da2ce430f81d50bfe173c93440bb8096167436981390a321d6402f8323112e3f6c45f872f00e6031c1a1832906760cfc51489cd13fe264c16b87150b6e16cc23e84850906007ca0882350faa077c0ea887d0062348c2ff8dab017649a209dc2e305fe20dc09c8afd00d204ec2ce804b059601cc1a18a6e843f225c46881010c123a540868a4b0d2e05240f5861f1daa087c066804101763c8a165c837106a146406082e3117222fc46588971bd6099c7558a6907160f84304810c82770b8c17f8837027220d428c8afd00d2204c09d834300c2299478190d482770b8c41a92990e5e0bfc09d8a5e836b3934039413b906e04e441a851905c637ac6e588971152234445f88f115c6345431882ca824729b4067c0c100d20b8c41a883719123bb428c80cf0b32048c301863702762bf417f805f158a225c45488bf11e22b8c1a18a851a46129451d8f251d523e2209dc12301821f5c6448eed106e20d428c8637115223c41bf860911c20b8c409813b000a29ca091c0cf0b32030441b88350a323bb41798123036a08241a08e7d18a20b4634b8e94836b048c0da88350eda20dc7768c890891048e1be82f3106201a406087d7106a1d643b68837019e166428c8eed19120b8c525840d14ca48240f5870708461bcc3788683037e121473c82ff03d204e444b88a91d2a22fc478869715c6031c2e585fe819f01a41ef80c10fae28a409288e9119640c454280cf106e20d4171800505a20bfc2ce80670596204c091838687bf033c06087d7106a1db47768c89106e06d41ef8a2d000a1126168813327520dfc0d48f5911d90b4641a876d106e14647768c8905c6225c454832711a223844788813039e0dfc02982d087bf06d441a876d106e14647768c8905c640c409288a9119623a4470837f05960bec1a081cf00020b460d490ec859740c441b883505c616740338813021a055416541b5818220dc41a85191dda32241718afd05fe0d0c09c88971152234445f88f115c616740338813059629cc091c3df07c206d409142cba49e47cc5ae81b4819f01a406087d7106e20d428c8eed19120b8c3018e4d0c6e1f2c51688971152229445f88f1000a032c57e82ff06862b8a065c8370c6e20d428c82e30e02167a060c06910620b8c179837d000e1a4406082cb106a20dc28c895701962bf417d8c5104da225c45488d1117e23c406782d1089232241bf8047128a04347268d89018e310a4a2c0330796181e132924e889329241dece4d144d033e003869101820b2c4ab80cb106e314441a851915fa09b40148945114a1a5c2cc8e95019e27f410b83bd0ef5033e06082cb106e001c34889570196314441a851915fa09b445488f11912033c1bfc2e3070e4ea41478264819f03041658835000e1a444ab80cb15fa09b441b8c5105c614642cc86971d2a182440981ad1b06001c34880c10596255c065883515fa09b441b8c5105c6146444b88bf115223c417d859919122b8c5bd844911c204ec385876d158a238c02f844106fe181c75c82bd1afa10841e480cf1ac1181e4fb85b913d9112606082cb106a001c348895701962bf4136883718a2146445488e10276112473940cb906e20d43ac883105e60cf4697834313fa0b444af876d0bd227dc547870713e2032c4f6459f864e204a252cecf0f950b2e4ab869101821294165881d103629b40038a451dda20dc62882e3106a146444b88bf05f622a44788e4d15c6031c4528afd0e02204c0d68d150c0e4e72165c86906460d044c6859f0cfe0fec16584390336207494f459f865621a400382f3103a4a7c4e08bdb1c9a3e42252c69110d2030441882f306fa32242cf832306820cac1a18991139625c41fc819b094a45dc892867f008233dc2a286c08b3f001c0608c891492085c57e448d903628e210bc835106e18dc4bd40c18d22001c17187d7106a20dc3ac85190b3e0304397876b2532255c5238afd05f631443448029128a)))) (q (q (ReplayFast.packedGroup 6 0x28e2165c80b0892108c04980f900be0b2c5a18f8914390b2e5e182cb13b63da44f442cb989a0ba46768f1f0cc20b2c4568125149111265278a871c9a28b2211cd771f26276a0a5c5f30336052c6368af8881b15741f2414b938e192c1a7840d02963ec45438ced21c910361a7864b138e208c5398ced10861eac57c8399106a428c67c84231951102e67e8b4a86ff0dfc19a89c687bf2be42bb8c628783102c56c438b8cee19ec020437f80ae26321a7c19b1a1d0cfe2f688f286771c245cc43298bd22184277934d0b5e337c74283b8853b2c6457c40e581ca179c4368450842721dc07284550bce15f472d821302860a7470a42ff85d64ff217bcbd701422f0c423872306222dba16acdab24d10b464eb89e91c9a276a08ecab9134d044e12b824f023a044c27c803085971e9c51e42678eda294212ec6431a89087e2ba8040836b0b5c0da42178e362a620f9c71527ad06d61b5908c8353045c018415795c2444a0aac5e9226e021489c413b86a64f52099cb630d81049e0368b70824711d42d7410da7461e1c37892cd0a3a3a6a067cef5057d032e9468dd281833dc435040bb906e18dc31a88a880ff2cb401840698de607540ef894e80a750146eb404ba4021e52000c0c1000229ca002c5e51fb90006002820900a640c400040058096001441b82f3207234bc00b80bb0275014e0258069000a20dc41a875900fe0b8c1be8209000219040998c510c6e0e1c9d48343152a0cf44f981a912be27bc4fa85e9103e27c40ab8b3f259d000641a88370a3201fc13682e3112e0c9c4688000809701a40028835106e146403f826d019e0b8c4ff83cd249e47cc0d481331152225c4508943125e012c40986091b82014c1048aaa809709b436b87370ef500160678005009601fc41a883704da14640868123249e06a4065820903923f6c39b807f106a20dc28c826d1142030417182f3042e204c73e8dc105a1032e41a88370a3201fc13688a505c60c9c06580531025048e03f8835106e1464136804b000a043444b88fd117e01a4063841705c60f7425b8327069e0bec409859d1ea9043603480cf14fa20c417182f306fa04b4320813318a229641c3832310fa066c1e28e4e800b012c20b82e3106e001408686410266314405d8387131a0f1416b832904ba294a086c835106e146403f826d05c6225c4688123002e0824193800190260b2c029800103520e141c583e10219014e03f883504da20dc28c88a911e2229446f889711a20b8c0e78aeb1a2a014c086803302aa181a091c07f106a20dc28c826d1142001402582e30d2e21f40cd80bb064e204c4c6870d078a493c8f981a90c12370474a4005906a20dc28c804b00fe033c17182f3000a0b2c0918a57036a16648188127064e0bdc4099323103e47a20dac0cf14ae29241798835106e146403f826d0eb20b8c5138e950bd204e40999323275222ac0d48157167e298a0abc26d15d61b5c68a881311e216442c788948247033c00282cb00d20bcc41a88370a3201fc136804b018e0b8c7238c4f112e229445488a1117e237c478812303862bac54e8ae3103e4c8a091ca490eb206fc53184230de5012e03f80cf00d20b8c0258a7d12e2001441a883705960d0c75b8b9516f609b428c8897114a06d474a404b8246055c00b820900960b2c4188837065e166400b8209106a146403f826d05c6259c5208343172a2dec44b88a5036b06d446888df15d607ca025c069106a1d6403f81bf08461bcc02541f3839e3cbc0f9404b8c06055c0918837106a01fc94c872f0096468436f821f0c762d144b4421f92c60d0c5bd81b48097048c41a92990e5e180c0ab8017041220dc28c807f04da0b8c2cc821f253e0bec628889711520c9c45f88f110262b8c02581b4843f16640348123106a1d6441b929903d61cbc0ab80170846180c16b851900fe09b40df82e306ae08b40fd8043036a25a44b58c4f03861b5c45288911026163c40f8964836b20d441b851900fe09b406782e306862e5444b88a91d2a3f6c46888f103863454797810c82af01a44188123106a20dc28c807f04da1d640df80c105c6348c52c86030846391c6278a29115223c40da8993064e0b5c4098157139a0d5c11a822d003e07ec73d8a65170a070c57581eb1a2a010c10f415780fe20d441b851904da225c468806905e60df462c8053021a055c67641b585e6082473e412380d229bc13381b50d2e20c41be88370176048c09dcc51024d048e43e82f306464a7c091898c824f0b8c03f8837106a1464193881304da1a5c17d859d05963a5205dc07f106a09b441b8519019e0b8c6a08127068247cc17d8c511fb602ec2ce813a84cf1a5c03f80cf05c6255c41a88370a3209b41338d41024e0d0462887391fb5099e03482670596108c4b342cb80fe20d413688370a32032c6e3426780fe20d413688370a320b8c1a18eb7172a3a5406588a4836b21f42ba81b50d2e099c0348529007a01fc0678835106e1d6428c826d0846292c31b8d8d10f229dc7ed90ff0392201c16b899284cf14a403f80cf00d220d441b851904da108c165859904ce259c10b86371fb622940e480ca84cf01fc41a826d106e14641718343172a099c74a42cb80fe20d413688370a3220c41718c5d06863adc5ca8a1d04cf363473a41b58aea21f434b807f037e255c41a8759197a) (q (ReplayFast.packedGroup 6 0x32b41bf4069902a014c6fb8a73102e01a2075c58d23b103960298a4481971a4c018405d902e28d402e881500a629cc40c848b1f12291202ec0531bee2054539881700ba0dbc034408180c2224202ec817102a29cc0298b21267a017410485e710f620bc04087291cfe205c40a8053092221ec2f380cb19a64c4c1ef92d10b5d032e2d78beb25a1020602e8209102a014c2f38df714e6205c40c82270042117c034ca35148a21344b6405d931a179c43d882f102a014c2488a73102e4f4c38c8b2117ce2e2c9c74053902e0204029938f0bce01748b9806905061a32034c8170102014c9c7805d22e6179c22a881514e620646bd84db01960dc403480eb1dc6186c32591ca819704fc734913915d20162034c7fb00bb205c0408053271e2054539806900ba04bc0e889ab01ca04ac0658ee313c2127c79c89f881cb01740298069102e02049c780e50a4a1ea20e8c8170102179c9c7867306ce074429293911fe1074640b80810bce19cc0348f7908aa039440a8d7b03d604ac34e800f09f6074c7fb84a1196504be0298069102e3de404085e7271e115440a812f0ce63fcc0f5812b001e13ec01881d7094237f2097c05300d2205c040938f08aa205453989ab19ba27840a38ff30197205c7bc80812832010412a806908aa039440a81eb025648144d2875109f64d941a284a100b10176029881701024e3c22a805d090a0d149f64069902e02042f3938f025e01742398e69090a299c0348cb91276032a097c8170102179c097818d0e3e36f4109836712a104be0978443078104be40b8081271e3de473785e7003a150c4a88ee30ce608ec044d0ff1a05014e16a88170102014c2f58b2d102a04bc0e8881514e6205c040808906da28d452986571032123c996412f902e28d4529881514e6195c40c812e85ab205c9f24271a376472a0f4d2991065074673e911513c1022640b808100a6089c97b808881bb27d439889f081130374538405b94a64fcc51a405383d20a0c0f4805327da076413c81e303be016c40b8081102a29cc04486e922e611f402c91df0b66278441381d126b907a602d8053102e02040f48271011107a6029805b102e02040f48271a2e6121495d41e980a6016c0f48817010216dc2d788290bde1bdc49a86230a3e0d120f4c817010207a4138862322e6147c9a44271902e0204346882910563fd4138911d0b6e2b2c02c897919fe186a138c4850dde3fc20f4c81701024fb40ed80890dd245cc23e8dab115d022682586f080b7014c40b80810e924fb402d81eb1f0225e427d803103d202240ed82d51b56082c30f41e9902e0204029874900b63e044bc84fb03d64fb40f48031102a07948fc912d02362aa410e405b80a61d2413f93ec80a7205c254805300b61f044bc84a900a6016c87f87ab102a29cc3a682710242306c1cb427180b61eac6fb881525a629ca02dc0530952205c04084fd04e225e430d874f00b61124680427180a612a41389185102e02046fb881514e613f44f083dd1dc6114488e808516c63b82138c78504ee1d446588271100e209440244fd902e020435891850236188c0a38450896f205c51a405380a64cea254c815102e28d452991b7102a294c40b8a3514e637dc5a789f9091e2d4c4f0448f902e020440a9115005e13ec311912d025625e4674854d0a4a2bc42db8aa700b1014e40b808110d6037402988270b5e3b8c09586230f1e1a321b6cb591f4e0db416b87c30bd612a2228c5b70b6617ac7714449801a3f2a0f4c1e903be0754105861900624be493440cb833e1d4487f80cb15d2290a1e0c8190781110e0c68f4301d50f7e2a88694878317d4010845f10d62054539837f931a13f4538431196da36c44c542eb8be62bb2168ce4b13cd052e1cc814b05d616ec4e3837f018e0f0443482d085d73a941d782eb18110bde4338ae681f307e470180f885d70e64003814b0b76271c1bf80c705a329cc4f0822585d22ab467683dd1aee0f9429d8d59009a31620a5c3af138e052c19f80c7095a0f7c11242cb83e22632112c007082e08941cc8450844b0df419782d1106e3084197831f149a28f4515844914b5052e75282cb0296271c1bf8057018e105c2568a73075e145c17b92a3091e31341128f1f098e0bac50f8a2b20ee195c5df86410c7e1edc7a08e2517550bae78f8c4d178a2f0c2c286cf113222c448c84431121089624792a310222c941758a1f044a296a175c8110cae2c9c18885c4844b0bb41758811189a031c1798645044a0f8c18888ad1546171c45c8071087908961768811018e0bcc42284b70f723d0445c829d00e208942d342f7882e163c17b82e9073220dc4f44517882e12b457c839909f6145c2c7883705ee0ba44f44517a6060ba41ee8ced070e192c080861c844b0bb417588b115460bfc21e84630449110e050892c85ef0bdc41b8a5a85ef3c7c1f28e05115a22c45518909118e0bdc4c28a3d175e110c2c58df9014e338a221c5a31e0e110428b846e85ef3c7c1f28e05115a24245e28fb50b0a2f4432b84431e560bdc237458f9436287c5158c4d0cae12922c1c919093112de663919e894b1c8c627858288a3276c4eb8c7d13b90b2e0a589c7067e34a41d782ca8893356c1428bac859729cc676839905a1052e4e3837f033617cc0a583af078221f49a6836107320b2a211c9850e16) (ReplayFast.packedGroup 6 0x1c7e9c585a68a2b2f1c7d185a70a2a118c450889105ce319a38ccb1f1fed18762ea91388b6300b42f480850b621f4c2444045972e0b8420e82fb0b960324022818908c22352091c1230c391c36091836682cf0f1c0b3435d9f6617941ae85b28e031f4c6a7416785d230e468f838503da059a0cfd375033d1bbe43a883c89ff0b8478f41a98e9e044e12a824f0226010427a84ff03511ba629187e68dbf1ddc56240cb805e032c93085ae8db304dc74a46d1962a0d9a228c3070b65110e0cd85e90467382457c418f8bda1144119818f08850f461e88aa28d3b2394458426d8fc61f84136851315891a3623186d905fe204a32cce530cb11a1e2ec8a72862b028c18a815d17ad1a0e2d38f9b00e119ee5928c85158d19de1b5807701e9191e32587eb1a5119163aa87512626152c845461d8b5e16cc23f92fa8c3331cc7028b4a894b31cc25246119bc216b437c42ef90260bc417746098f622a8a303c6c71ae517d637c85ef837e40222f5c5b30b5e021424290b28bcf121483345d182ae3bfa2e7c79d0d0d172e1e8814f08390ff61fe80a48b430cc417082fb1ec645bc66788a5008a39822cfc33107a63f845a643398b22082487c8a5f03920ce42cf8a231c3e16822cfce1f06023b2c372459180a629ba1fccb75033216443e38a710b960fe46518b830b3d172e5388795073a167e1d6859d8b3a27822c8c8650cfe1fa467b43fb90ca0b3c3f68cf687f321940038a5f1d4e0fe44b6819b050600c42bd8e0915b217a42f08a0f144621244aa43f983321a5c2c88007148a207440d89c717fe28d20ccc3f307f60ff41fc859f13c201044e38199085a15d41748d3d0f2a328c8d98007148a171e40d85568b3f0fec1fe80410aea19fc43286c08b23192c3688a5310ca33dc3e280410326352c529864b0da221942c889e08b3b00044d5459194a633dc3e280410326192c360857b15f226ac5298591000229c22c8c007148a4d9c883881d0fe230bc40d8565a366155e6b98a34857f009c2ab8df10ede159431487e50d3e1a941468653030a0afc2c7c03911ed15be5848a448a8729c42a0cc7114a5145e4068a230b461694220846508621b3c53545078f6e29aa27ecdd90b65137e31f85d089b7011418a4191832202c407e42a78cc22c942478611119a042a102c203040a0a9c1548d1a896f01c444988be895f3a3c25790aa808f011c098810a895326ec82389ec893f41547e544918286068a177c8130e7e1d0417784e909c608f455d448f99921c8c551447383f6455a22fcf030dc911564758aa2868b0d1452b443180ce2af210dc9fd0662272a0eac3af073e26ac86d8a6f03aa3ec46b491fb21b62ddc10d89e11cfa007c392843088930d0c4b64431876210d42189048884f303c529421ba3f62ddc5368a7316ee06ec0638fb1082e294c50791bb146a2f845a381371e4a210c3da8f7d1c4907566b490db16ee1e1c224872d0766109c2188b0d090a38840df92cd03aa086c27c85b700be353c6ef83210fea0c020ddc5db08aa0d8c8fd8fb121b646948fc836b1ad2436c2d785b3086a2c3423c84850a3a353c3aa92cd03761c9411644558a7a2c32228c085016511263c38d990de10d760a3828301950d061a08e1c81670dac05942798602387c02f8bed0dc908ce00d835d04f201040fe823300fd110e0588a9e84f3006c1ae84430062150423a823303f61bac6bc4233846209e4119444388fe15bc26f40fb8e4203ea208cb8319ed102695691fe880f1ecc55143df807e00ec06640d781aa035c456813510590f064b3864d12d10dfe325861d1a510dce0b890b485030dcc3e4828086e74c4c20843718eb627da1b7c18302fa141a1b6c1d31eed0d9e00785b286c7337c5594345973628e218fc79726f50c16043931083af12140eb40f79c0603da16ac715013d0a06203840884774b3437c4227915a2c4a109c0df0df107ae3848b471ff62eea0c6cdfb031907460e8804083af1e4c37a41c5838a3eea0e8c40104b506364278a76827f4a7c17c40b9817249a2078c76b0ed22282072ca59147646ac3268007149501a630b86130b2618b4452405d830605f47324053902a29cc6fb805d01e2039425b805314b62d3c5004053902a205c029805d1a5203945398df700d22d344fa406980a603940c689f300d2031c25b805d102a205c6948df7027e29ca0c6c4b7102a37dc5a78a7281cb205c51a80f114e203942c6881500a6205c02e8d291bee2f5440a8a7300ba294c072841700a6205c6948df7027f18ac2c68285094903c640a881700a601746948a73103203c48e5412b860e0c1411a40f181e221bc4358b5b1ad237ea078cdf7102a29cc1ee839f13c1017609580f11e123ec440b805300ba0c7c40c839f075e2d5a097c631170d03c607880530256017440b8a35144629c442489ab171225b456b812f131a063438c8a6d17ee297a097ca23146a21245c4896d04122b5c1b7884914e2288c522887b063e3da42d1805f08b239241408021215a4f74536902714bd03c640a8053102e29cc5908817146a205c40a8053025e017409580f1004204fc18f881918bd04fe095881915c904be097881500ba04ac078881700a6380451a8a0f10923bec52f412f80ba288a078c363093e3ea4078412b902e014c40a837314e5017640a805d10d629cc40c8069031a))) (q (q (ReplayFast.packedGroup 6 0x5e40af41a9a0ca06a2301c6030d29002e301800a8013180c00445058c061412284c6030a1104a630181288d17180c34546238c46291230fc61f148920868ef8a448d0b36ac5224115822a291208dc11b148904860908a4489ef13dc52246818d0a291233ac675148919c63388a448cdf19bc52245018a022912331c681148913ce2798a448a07140c52244fb89f62912089c80f022512be31384ae89ff0cac27f43e387c63d42155c0c5110d057e331815e85030aac1404819867a31e240bc871163515ae64f859080ff179403f43db8e2a0f6a26ac50f0ad50bae17584d481f70d5407d41b78e3606da192c325207d02b61a980ac8f8f1c6c9d8421b84361092211c42307f91e2e3c592728f7f4e542c84753a63610b23a5d1270859186e30d8a448c4b1894522472da25a2912124c33712d9014e0298248888f014c22340e580a60392168c05305a11cae0298eb28bfb014c2fe44cd80a61332392c053155d1c4602992da8d4f014c83e467d80a64832309c053244d180602991988bff014c8d245f980a6462a2e8c053223115fe02988808adf014c4c944fd80a62962259c05313fd114e0298884885b014c53b437780a60dda1bac05306e910ae02989cc884b014c53e441180a6220a202c0530bfd0ff60298a3a87f3014c30043c180a628a21ddc05313610e3e02989728703014c410432f80a61cb2181c0530e490b260298a648547014c395420380a62a2a0cfcc950e4622b20b4c5b71d4a12220a4c14914a5059e085861280ef32ac03b4149961229c203bc0770292294a0b1c58d146905260038a70826f193451a4007800e15ba052cd7313e101de3df881d014a04dc03b841100a6219467b8a6f138e27e44f0833102cd04de432904280ef4d843df80770eb20e3c3a84077814a27e40298007148a206c052881d243e28d42c689e1138e0ba4537807714be29c41e28331070201040a4883520821de43bb881302271b2436582c8818b014c89489cd02d227fa052c19910ca1efc0528cf71c7e03141fc874e818b21943df8cf7014a38fc17b867d0c9601dc40d881d000e20fc229811319461e0c3a581470a0a3ab42db800d018a080a089c053059e192c432883f23ce200c915857d0e5616bc062c36b07224e7203bc7bf000e1dfc40c874f00ee219406289310226029467b854923ce114c6738cd0822701dc0cc80c580ee21943df877f0e9e2064003916d0aea114c06293b90082101485f40c580ee21943df877f103245b42ba874f000e15ec282881b09c22174821864b0d4e1fec41f8391000e2914424860e80ef014c06282a3026e1efc3bf9065103601dc73386f90e261c540108e5d06060e8c18381630f8e17e203bc0c5054604dc2e888190f7e1dfc832874f0226206c0038a4519aa14740cf807724d2024c1978837102e296a197c0c50ba2206c0038a45084a34ec60342a38f7e1dfc832874f000e0fcc43389310732029472e8710826f03142e8881b0f7e1dfc3a784e1000e291441f813707220cbc3078837184104de02987bf0efe03143a785d1103630443e285ff10a216bc60e84fc818b0314411881b0f7e1dfc3a78819000e29141fe8713196204dc7de86f90a3a0a8c0528867103a37141e28031075a28d42c68c5f0782068482b811c8547031440d8852826f014c3df877f0e9e001c40c83fd0e26031440d85ff007e0a8c40e829908a615fc1dd8137106d0ff63bf83fc818b1efc3bf874f1032001c062871307fb1bcc3a98e66818b1efc3bf874f103232c425987bf0efe1d3c65888231036206438a8021104a0294433881d23ce0ff46e2842b100e3ef412c842d0df2031407e92490b5a03d2412c7bf0efe1d3c40d8cb109c220648b6885f104e001c52288250c1e163494a4825800e29144128a70904f001c522868f184120963158a529047206c3df877f0e9e2064003854907be114c80d48198efe4a6a0d4c1a90ea1205e6018a3c8823219420848159c521f3c5bd8e3703862aea405c65b123d01a66c180688c53060c7fd406980d218a4309445588aa090a226c44d112120264f7862713e915162a885450d791fee55085ae8fdb2da47a947eba7c24cf20e8c03d0076074234dca53262a288a271c4e909c62aea30ac6170d3618523f4ca730fcf341458747018e0216ca3eac1bf1c411f2e19e8f208efb36dc3be8f5d0306250c1eb83d51cc600e23d8c7b124dd1f2669a86a1192222823e3c77f0e3118fe19e8837106a190431f876b1c8a2b1464a83d50ef51f163bf875118221d3c658916c8f830cf47698703111a1f3c7d781c31da234fa26dc8ad09b6313c69a88a089b74de418cd05322a90a5614a88b900923d7403840498092136a14ac8c3115a3b1c14a83188b1716945da858b1ab11ea61e68fdf119a2b141318e988f4f1b2424e405d879a3f846c3404d85d20f1c5de8385070e107420d8263009a01723cec80d1e191e3e4528ef7117a1a0a236c85508d917463df885f0ba115fe3df885f10ba201c8da86e90afd1e1617388908ef71d3432d8aa28ed3197401a88428e9b228c42147499f720e1239cc7230c3104de2d7832e80470cf40118c6700de0c0440882e505ce169c2d2846908b604dc444842111b60af40e74511867a31e42348cf30302169c2d180670a224b0a39bc8b105e22242398cf9b00de28ba394cee718f5) (ReplayFast.packedGroup 6 0x2d4440986670cca18343dc838d116209042c9431f87062c3a188c65123950c36325884885bb021c22342d18b6e3b8c96642139d360e943cd8485042616da0d1c6d10061067627d882e814717542d786d11dc61d3c2509313033a1512005c0a3103a028c1d2881f001504a64b48b0f12ed002e19180a30b2204a42e7830d1d360b44188847f0b5e00b40d1802f0ffa0f1428e832122a207ec007800b063e115c16e84c1098604aa005c02d09ee13c4005868b02e6010228ec02d0126428428e882f09e6082c30f47fd8ffa0d2406e884714051ff64b48977164e259228ec51d0692179e4ae89651f4a25da28ec0dd180e27c2188c01f080a1c443688693090a07ec0e980ad04560c0c3fe883c85a30b44187c4050b6504a674d830d005a028c1918b8f010e0e948b1830f03a616dc28e84790dd649a40b080f504320c8440e926d130204a4066861a861f3a6c04384470b220c348b180a3171e06fc2f383a506220c3c8af87970b6e116428e86110e9627dc8ce92cd13f51d2e1a38989130a36144be461194060d1c4cb444788fe3b02187ce9b0bce111c0518b8f010e0c340df85b7103a11642298fe723a90c369a683a525fe3a6c2c885cf061a06fc06f81e112da16dc1a4851d0a4a0c3c966874a861b3a6c016802f0646028c2c885cf00fe4bfc186879b0c2244e2186c01f06060c3411881fd1f810c3e4fe8bcd13ed0c3600f830304690b462db847f1d35040627b800e8147028c4a88a728147028c08080c522c60ff49a6894505a1028e062934d22c625141d280a3129e255450189f105a3301c2ec4101818a097c04385b71d3611e404983230612074c9348101074a10ac16889e1061e0e1a051c951018a458c9a68945074a3a940638a9b12aa27dc50189f113ea26e44f689d30bb2457c05180a1061a02942c6821b1c66356c69c8b4692ab0cc44e34951818a458c9a683a5129f20fc1c18847128b039406e83310341097e12f8a930965250e9a68ea508a61c4441e85251d3524c60cd85e91c1124be0ae903282ff05fc7e6492d925624d4311861f0a3a453a495c5b30b6e1aa428e861a8ddf1d643778b77107e1d642ff892b161a278c530848520b524ae52a8a750e821dbc3b8883f0eb217fc4f18afd16460b8c6058ea90386363447581311a291df650889fb107e295422987d70ef9247e3298aa287a30f3c1e8491992e22e844b7490994aa29445d08a5691fb27dc1b886e091f7092c01848f385660e1c4ec4741961e1d045868847108a192c30d84fb255d1d0641f845316c6103e41e82830c36103c30f44eb8e8a1d043db84ea845b08ac1168721003d23b627d875491cb140c3a748df89f64db234cc9e10d32271a463c87b1182230e27d911491834cc402086750c35101e3da8406915722ac3a748bb8e9e1ac4455c4fb0061228e42a8c3501e506a609090ff035110a642184290d3d14362868812913b050430f488f80361c6c83a48878a02186a195c9c70b220cac4d548858c3613ec58648838236187a440c773158921ee28086710c35163e89c80851d9d0e6e1cd839d2271033e32e865b10821f8c1358ef50b1e033a35fc6510c5612920b7c4fb0c3503f607e816f0d7d1e961d980ae88773f5432b87090ace39ac5a38f2517ae05346a98b731c490aae2c68fc90e4633f47f78e531605085e77e91bc80331e9445d8217210a1c1c50492f90876120c38d86f7037e2a5c02f8ecd1b663bf41048881135612b417e82e105ca0b9c446889d00320aac40e887a9103085c241871b152e3b3477e927710f7220453947a59b661c6c2418a970b22147e22489aa842f3b346d98217210a24d443d8efd14e61c6c24187070f4a147c1bf933c9103191c99e487b8bb229c45358a6d0eba3bf42a1479f87fa0d0c4b242df85c22c5a0ffc4810aee149c27b856f072e048441080410f3e07fc16f82ac859b1c54166880281e7208430f40e18d821aec89f80f301c121e67f58bb090ef1c8c44744dd89ba153c7ff486f800227822a5c87d0aea152c68e42a9859e0aa440342a5859e0a94403486d824219d430f486b8aea19c436048638bc21afa0b6c71510fa0b5c0b6484b8c96187a39ac387070a041c0818735047e2284425866511591c965398725198d19de23b80af032a19da42fc71518691156147845490ab11f437848539042188a427caf9090a16bc608884e90a3120c427c81f08092126270861a8d031edc32d88428cc71a043318040905f186c9758622905b376c6148e9f0c3d20ae6ed851d1dc64c0430f8e9b1a26050461848298bda2cb2413c25b07be187a304cd5b02062daa046c08d06d90dc64fe837113f50f2e1e58a388ac3219467b44998ac226443878a12879728dc3ae8a3c80d31934363858d102621fc1788d5b1da6138c0344389946e1d6c519433b8bee289a0f5c56712b607ac3d7833a86df1d843af818306de2b1430441778e122d1c0be856712b617646d3883f182e12540b293e90f7a0a5c80a4071893201c4460891882a30f2c0838389070e106c20e826304822044178817702a2138c30b456f8de21be438d893a865b42ec020425f84be10ac196856e904b14b47958c37116d144e3f085130fc512be2f488168227203408942c58c9a12ba067c0cf05891d0e172874290474bfc43146418c8236a2128c65704a11a564078cc282bf)) (q (ReplayFast.packedGroup 6 0x490c19580bf108e2cac325840f1f1205fc33389a313e226fc51b84ff22de41ac6d688b1012a06c44484089811216420bec2c9084a10b43958413179e182c8ec4089811205f41688ecf0baa16bc14d87871cd212140a3803104ea1d5450285048537017c00f800b06ee0cac0a3808b21ee0c0c14d89ab17ea0c04170922d07dd0b460be808900160cac16e82d1136a280c4bb8a191502274451f80bf16f602741708241062e30141e881b111190b463c3800b05a2490c1c191911f121eac75a89d885a30cac16842dd801605f4044869705ba26d45018a6912ee2a044e88a3f272602fc40c8cbb048202741e79113115a2e7c28588a085bb133419582d107061ae42608f890512268c4f889bf004e00943b7804485a3444c567850b0512439c1208bd30a160df4397858d1f92198467e87ab052e101c9f0891d0b36321c3a7428982fe3e2411f8b2b02f227c20bec08900160cac0be82891d9e175402f85af090a444c921838305f64ac44da4289888e29ca0bec08900160cac266817d1d9e175402f85af08b217e417d82e107de2724a048cee84d7314c24f417d888e26d45348a7b13a228fc36380ea8113002c0be808904d61e1c0f5939318aa464432587ab0c3e1d440a08275077109ae005817d03d64e4c62a864b0c3e098e30d823d926a4b7210cc1470282257c2db42138c3e257c8a74089801605f40f58383272613046638089146d07ae889892d15c23a1476f862282fb3b3c337816b926a187a089c45515dd02264d6896f139229ec04e924d22dd01362158a73071e21341fe400b809a20740058e9b0426022416e804d22be13348b1934d0bb2031c28583a50226274c4f889ed13fa27d406e89b90b1a305c2b38d5b168e0ba40a784951c4a354c64c826a822716440058e9b0426022416e804d22be458c9a683a502261cbc0b584d302a605f44df83c713b105f62ec864d02520f1c0bb89ba82d7002c2c88e9b0426022416e804d22be4d341d281130f1a29b46ce9163010e1c4477192cd20de2632094c5d90c9a27940bb89d482270b748b181130ae204a40a94113a2c6142c20d841d022628dc5198a3114721c5c314411385ba10742ec850b0b1a01a432681130bb216344e382e918ad044e0be84cd13ca278c4ef89d50e2e0dbc0f5406994a227744e1813d14a901364fc8e9b01120b740438213074a01345c780690f1a0b42034c00b0b223a6c109808905ba458c11e804d171e06fc28583a5022601a43f4816194ba0f344ee4069871a29a44f58a19147e29ec52e80690e061b1c94b4113811201341aa8b8f047a3a6c8b182dd010e084c1db83a5128606742db87971056257c30d816121420f7c61f80f506420864010404d9d3602248b1823d0426142c1d2800b070601347f3845302d60e3420d8a6913a227ac51f8a5d05d2172c1c2858d0ffa18244098263022505ae3c684fb0c36188c0b590ff0e9d01361d283830112458c11e821312ae3a6c0449163047a021c109850b074a002c4a1819d0b6e1e5c415861b0c960e0c4248c5513a201344f5423da69a0226044881d08ba08f474d8289074a14f42508a7288bb08f474d82890a7a0e9400589f908ba1a1c1e685e7a1ea4c5a22ec41d21961172144c089103e0a2222ed14b12ed0a2611e8e9b074a002c20286d1033a0a242508a028513069414485e7094227ac50c8a3f14ba0f243268c1718063b4c24a809a8513179c1c6914b083906764bc819d0b6508f61db83b500fe4bfc144845d04791cfe04b859a89cf2a041e689e488bb0e944fc831f99b629ca144c81f011108f674d850b001608f411f817f048205e45018f8913e105e620d8179083905fe4b28f8912ed05e60bc817e8483448450c8a3f092a197c646423f942a2a0211ec31f25650226044881b074a1c9a11bca6313ca29d44e5894f1471054e85c89e4825316fc3e88ba082070f1c4fc40a385d20e141c392df048208f411f81070206360c27388a10d9a22b43d7873e811304a47f380a308a61f5c39783a507061644005808902a6260452e415387062c3c62a815313ea199c14491028113028c0948fe708a63a6c1db84fb0c36188c0b5808881470edc1da807f02520c7c9b38e9b0f1a084c1db83a5046e3b3c06f80a2846f0e0c9c988451f121eac4ec855d159a08dc1c2431f9d360e9427d882f08b904a64b983a50706084c2c8897b063e04a4587912b140525ee0058591074a3a6c4b9850b0706294c4bd8981940644ac4bb497ba39627e432e89e1083610740c187a892f320b42d94973a5fe0e941c192b288bb16dc4958e9682bf13342788a19140625dc4f58a3f02be117249ec9f914da294c4c6893d12d9259e7e488430ca228c24afc6231bb6187a213d2af084d1f9e3f38a5289434c5c1c6915901b9111e250844713e1256e3a08a72905b20bc41685ae92af0e344a8ca7b14d2274451f89eb129f163409e4945903e1ff2424c84714b90c7e52e831f13e91ff63268651147d1f4622c87108f3727741148c0c8e6f361c708884288bb16345408a7b14d2482c3ad8d6510fe196422e87b10e6d13c627889fb13e230544fe44f189e228dc51c851da0462762278c6611f12361c9638c1513c90da6957836889831f444f244a18cc23f12223ca37137e406451c438d961e3e24518431f87060c7c5288a5513ba270c36382e919da) (ReplayFast.packedGroup 6 0x101449a895f0b5d013608d895f0b6e16bc0428404808b011401d8453009a20f45598147028216dc771837f058d02666c389e0809b002c08f40458076114ca028a73008a4abc4b340458076114ca02922f081d00fe25989e101ca361a01dc045103a00fc2ea8817007500fe01d84af00760134580803e809b21c42f28122807f002c01d9107009a12cc53983bb07fa278417183cd007e3e242db8ee301310136005803b220e4d9c02684591dc6026409f8a3f14d22cf43038a7a827f002c01d910726ce0384081884726a64b3c9638703176633ba081c66113e2276470783cd1a86183447940e1934619846dd4099a20e002c3118aff02821e641dc404d807616dc6138afe8077011440f803a807f0eec02f8531071d00ee01d803f0bca16bc23a85b314e601340428d4f00fe0264559824d01be19140de40998076179401f825714e501362d9805f0016057c2d9800b126a4c6430f403f8bca16bc23f91128077164401d8045007e17a425e91370bd616bc6a780850dda174489c8275037900fe01f804d14e602460b5931710823062026c6870076013401f8d93001624b43c393170c96187c0a0803104ea4e0c3a8404da3da00fe01d803f0bd20b4201fc0450076002c0f5803f0f0e0e9c88983a9090a44e404c85b6807f0da4539403b807617a400591370b5e021422c8ee3007e20bc0268ab3077209d422a404d89e2482a01fc03b0bd216bc7718459226e00fc02683630fa60902026ca73255e3f248cb403f807617a42d78e85076e192c889883b08f20b748df403b8122013400580450206310409f85b721c600ec3d5816b14e500ee0068ee315922a8413b82a121ba096441d803f0076160430180e0827f002c0488c41028e4154244813e82d73f2442289f1079a27620afc15f0566268c3cf82fa827f29cc0058091027e0134081815f9a0a3e2209fc2b313461e7c81e4103801602fc1dc8ab304ea20f422a85b7229e05aa05fc147028216dc7718622814720bc30d86a90b650246005804d008a02440518935135202642d78ee3017e434402085450e9d02fe01e936c8133501435b86b30d520262051c00b009a07ac0488a73075216dc6c58ee31ff2028c93480931f2628d2051cee3099102661d49113126a16b46ef89a9281613d4020840102e50246567804d8016013405f80991aae028a026c04d02be002c08f86a904c6084a026c00b012220f435981eb0132028c22c85b7272a0132051c67d0c0219847e48f93191e163439186ad0d5e394c2498dcb01362462026d1130a160ea400589350b5a4154045940b0a1200fc294825b078a013204cc9a3136a26b460a89ae8123314c022800b03d620ec8898e850a16148c2db89350116074486886c10c0600fc294825b078a4e54026c23f02fe0a240bc8a02808b01141948045103601348838726809b01141ae804510ae01147d98861009a2acc567878d028a2e9c2f48726809b0114194800b008a26ac7d9875910c217641958377009a443c92189e109820bec4e3810325be0c4c0248387014636b40d88107012210dc37d87af0ab21f7a048c31303da0bec024813f037e007c048823109310246260801f25be0c4c1c38dad03da06c40838231111a10dc6228be90f5e0262026c045001626ac7d984ef06561e8c2928de3138d011602285e9009a0244438857d0d8a065c5978afe8123013402285e90016024429e8ec91d9a11641e785f90cfa444c14d897902fa10aa1e7cec51d9211d46a780850a7a00c40658ab3049a1d543a88a050a0a19bc30f931324310a6e048829b00990246022800b06560fbc026804500160cac04880cb24863c4a048c045009a031c005832b0d2e26744d7849713463cb44149113083a27849218c7501220e1a12bc4f112f1032e4149112809b01342578044809b002c0268045065610ac1e783ba809b01142f4800b009a3b14459808504ae2acc0658c41077209d422a84bd0eaa281428285810cde1af4970861e88ab3b8c3aa4257808a0134762805f00160cac12b92431d46095c1c192b084af011402688b308b217a41688a73099a46cc95888fd249a439c1e98ba11389013602285e900160cac12b82d12486013463f89b4809b01142f4804d04ae0b440058c410f0e12f42f4913711f6353c1268751088f1eac8c84257808a002c195825707df26d44e883cf85c23c4a12bc00b0656013402285e9018e095c1c18c550c960edc7c489bf044a27621dbcee50c35095e2d880cba22617a4380825701950d5624b897e85bb13ec49582419ff2353a026c0450bd2002c02682dd136a280c5408a7b13a228fc1708f4f05a20e0c4bc89eb1ae6131c5cb82410d9e028421b42dd85a2111c4bc42d1927e16ba026c0450bd201346ab867c809b01142f484470b5e3b8c30d864b1f89011602685e5008a21c4091c57d15823852022c591009a179400580451d9e017c091924306560bec4d5429b9d9a3b2422c853d2416444c9484045809a3bf402685e5001601141689392808b002c14d804d0bca0cac34b82d10706130435c919102fe3e2437e89a313e226fc4ec8819202a38dc02242d18b66048e0a383a70116048a14dc04d0bca002c2d989350c3e192c0f593b6817f16bc044c5b3126a257a026c08926ce21c4883829b017e12cc2158a73009a2d7c207429b8baa205a05fc3830016))))) (q (q (q (ReplayFast.packedGroup 6 0x5c53d89fb142228940618a6100f6161c61d8cc918ea0e944d693950046448445388b11f9a235c210818903023adc22d814c8187002c00b8a2514da284438489fb14f61a5c41883a5135a008c40c8511187633248908ac518ea2a8a00bc01714e501ee33780c2802f039c5368017074a044c0058115141e002c5e7864b018627e45e786650f5a38f403d89aa8187186c30f911307520e4c924812109e613dc02080f301860cbc56541158f5a045208cc5f7144226843638ab70396070c01f403b857a448442186670a2638bc63a8226802f002c01d8a6d02261eb408c801713da2d446f440179b72207c00b41198f5a002c08ac9ef16a24dc2089c59114e6039c00583a5135627e451a8a2314da444c2858a6b1e4a01ec5074089a55e3f2203dcbcf198e05743d68c750046133c563403f979e331c3d6902502ba044a01dc07b2415005e4fb8a6114d2298c80c89c4801716444fc800b135600fc04481150906005c71081bf1569005e01f800b00764e5400b89ab011204543f880190906278417182fb00be16d42f6893c822b005c40d8017103a002c00b89ab0076022452985d90b32283c51a864d01c2271c6d389e1261e1682044c15f007e005c0448ecd09062c2c2db85ed00be20744e3811914690226507800b272a005c0af91090996176407080e70bb219346018c17011229b206ec7870251005e4fc803f022a1e446088137002e29cc01d87e6813306fc9d1401794e6002c01d8137007e045400b80992632310430f861b0282411485085d3103e176c1ed83831cfa44ac4ae409981ba026200bc00b026e00fc08a8c41023e00ec9ca8a5d042a277481e801708fa4a946c390b30c962272069c061012a034a0a6c2e50f0904de08f803f022a1e4400593950253444c24285f4823f002c4d54115807600fc53984531b26443c08a83cd12b61e6a08ac9dd13c627943d68c0f1086032e325840e807f00fc2c84059879234c201fca5f007e20744fc803f10360164005924300764e5401f89ab0bb2045403b8a5314da058c17d85d901963e5451a4115801600fc02c92430aca1762065c8130d92372c37e87cb0e5e17642cc8f03112a22e447880cb1a82345417d8d83057e3622065c8130d92372c44988d11e061f2c03b872f0bb227644db81290c9a305c0708f4f095a1f246b6810b0c29016601f881b146a00fc08a8059103a17642c689c70196407208ec2e12719045601f885713f2002c01d9395007e4424266805914a604545068a33023a298a08ac00b007600fc884939500b2294c4d5881d022904762ec80e11806022460b4115946a17642c689c714da0b846b28177141d03860c1862d16a902262ec8da7168e05dc24a8165029a0dba02cc03f0bb204dc0af403f94e600ec04487e7007e0384044864b1d0100fe01f80e11d9211d42eb85b3011225e429e861f243201645448115103e093422390ea81c3002c01d8089007e12b408e80e1071a259c0768297023e274c4f882e307c2305c2c68e53102622c448b8e16823f0a5c4208d8713b2305c2c68e5301160aaa08ec0890076002c98b80dd8c96047406e90f50c3e0f3418d408994e602240af86511b42047a0afc03b14a5047e044803b007e12b41c6896714a60df451a829710821634647892f164a22c448b8fef0117000c2228d32811300fc01d800b02be032c04585d701123b22045c03b007e047c5ee815f0016444c1d4847f105216dc49a808b104d057ea028453027f1e040729112824720841ef825a823f002c889847f0c8d0296771882e807f29cc01f881f239600ec05280ef8ca2294a052ca73007e002c022864b1b4101161db861f0c36176c11e403f8076029401f80450fd22972076c16113e901160528091007f011401f8a72808b0294022803b0016410c3c080bf077230c413a827f08aa16dc2d7840501da03bc56687ef046a47e201fc0a5007600fc052811f0b6e3b8c98c861a823f002c01d939512f216b498b811d20b643d2052c0450076002c052878122260ea4072868b14e603941c68967078a1eac68d80ab023e16cc2db84051dc6148456482550726129c93485530659047e68d8d4f080a124449a90551bbe16bc0b98ee30a422b2412a8cf481cb13ec0d48622814b1644539800b0076048c4b3838d108204fc2d985b7080a116406380a50616297c8d989ab0a0e283c07283790dca0bd42ab40a58076002c9ca838d12ce21041aa8961063a1b1c0af87030dca047c17a8d73014a2d344df415f8952282a09fc03b00164e54091838d12ce210402f813f018e047c185850701c904fe02f803b00164e54091838d078a259c42082970f5601147f4837d1062101449a85af08b20e5c88983a91076142c23c85210116096c0218299100a1bec52f91b31356141c37286e103961df417d8733102234ca091c03b008a01345979113024616dc22c8ee312be362c290861b07260484410864b07be2a348e5815f027e06fc1ca91d482bf18841518804827f07ec0de41238076002c02f8085018e048c771895f0c36048432583df008214a409f830b01cb4e5439189ab05f620441738a3519fa039209fd395023d048e9ca8a532376297c51a89f910861c8c2838c4b141e26ac551903d14d60b9c3e0411f92c2211c42187230f6e125c17d881105c20b9c4dc89bf07ae039661285c4810b) (q (ReplayFast.packedGroup 6 0x28d20f5c58710260534231844f0dca18142d4415f802e12b434b815e831b15dc0c1c4fb0a4d057e7db85850dfa2f0c63a88ad116224840c180251f3615a423187df0daa204c0a689aa822729b41d2817f0226297a08cc8990116160a089c7b50f6628d44d587bf0b0a312c0cb88ad0e620aba037c06f0232044a08fc18d14e5046653981191c22045208cc119023e057a089c11314e507363f28c1f05760732089c06f002e4abc08992af217a27e40f692af03d630344f141eb84064abc85e84ad0d2e1d6c0f5418d8966063491241ed94c24b3c66341eb8f5a210c5d087df0a5a143c2b48921082613c448d853280df01bc53941c7903e0caa0b0c7df17422cc4235822680df01bc0b081c714d5074640f924c838f331c40f848a83731b1c55b416193fa01bc08cd2af16a23b0a037c0170d2e002c1d2811902c201bc53d8a810eb629a20b0c389147101be1d2883100161a5c00b81190b220b049ca833b06e212b40b081b90b22298435687610ebe3edc5e18c75158e2a8c4568c6700de2374490830105ca15a471781ce837316143b8876f0e622f0c63a8c4b158d05862c28a7514c61d9c3b28dcb19821cc445092c30cc221da08cc37d095a16445398a3514da297c08c89f8807f372c3e7803e82331bf40dc81190b0a1f843ef8fb7056e3cac0b041ab8dfa2f346b281ab007d046608c8a2483730d6c7219395032f1bf440c85850f6a1ecc0688c4b080e22c4456851500de019c23041819f9228e20b0c659044d05064908140802f005c2c840ab965631d4664869d20d5009e409938515f5005e00b8a7280470cc461c401793f2009c0558017103e0e0a00bc0ab002e05840138a6d001605ac0c0881f07a60f541eb8697001626f44dd88430cca229c55188d7074a1c2461d832b0046125a0c0c7870f561d3c9248e21037e0602055c01702c2009c1e68a6d015627820b2c209065d02ae00583d5079a0f5c34b816b01563f244218a07143619943848c3b114e2a8c46b83a513464e54011c0231f9a09b495a8420815705ac3c383c50e5e1eac3d984071a362474889850b015628d4021859a82c3009c1e68a6d002e065c4f083d707aa0f4c0b281c7099a1a5c1d28163108605843328a0d133e22c444c88ad037204dc9ca892708c605040a68c6682c313340b08dae838f002c9b84197804e0f344f0800b002e29b401383d707a605943d9840726e221046d78a0f123a23341ea83d7115a0f34397846902c6161c09b8bcb1f36011c15786171baa222a0b2c4cd07a60f541e683d7001605940bf8a0f14be28d42348585032d06f64d4804082c311a40dc8c6b02c106e62c3813710863e6c33288ad1f9a0abc3f041979e4a3e6c4568183855e071a0bfc00b144505de33a804082cb1eac3d98841080e22b4466891d144605fc0bb89df13b227548f2816482ef1cbc0bb8183141a281c09b82070e7e2f5a0c1c587159e1d3c270861714be011c5e5417f938a26fc4dd855b02cb11a45e58f9b1d0e0abc0bf4027802e002c01388450f0e1eac3a792491c421bc40df81650302278419781e1256d06061d2881f243505963c387ab0ea21d3c9248e2104e606e4423864b18321e1c472817d0d0a187a013c0271089019678d87e280c70104090861e804f29b400580171446009c52f84cd00ca207c0b28cc900f613ec62a815b0302018c4ea8d771375060674d832a80c73df42dd87b3083e060448a891300c506063ee87db18461e9c44540639136018c7be841e80c711a43ee87db057a12e44458f6d002a018c7194065903e019209ac587026e09ec20e8633026a16920a0c2af025104de2c3846b1e2d04a62b48fcd0fc901964aa87b30f6a22b420385bb099a1a5c50784691e92161c61d8f9b158a0abc7b08e18804f297c00b8a6d099a002c5118027189628d2013c1370f6a1ecc3d5872f0d2e20c420388b11252227c48b8181004e0d1c1a48015141e11a425c84b50fb2158c4458f6d19161b2471980650c923e2424e4027828223ac45685851f123ca4157818313aa21fc13d802708d609142d381290dc1060e49488dd15aa14444458e190c921b2c7b08563183e07320c0cc1902ed05060c18a06826f1ecc3978697032e060409b89df141a28cc4e282e91b0e0cc40a0927a830306f41988180837b312c4df41818362103209bc7b50f66101c4588b07026e275450389bb05d21b0c1988c39178a3ca42018a16826f06041988137137d06064568183030204de09b89b6832f1eac0cb8a331f1206f20cbc7ab032e33240dec4d9075205f20d8c66b1855065e3da87b30d2e101c0cb8a071f122d8c0b04197832e0e94195419788d224a4456883103063ca45e88f890302144432489990a163fda0c1c4691e92161c61d8f9b04f506062c28f2917960abc024817f9c66222a0becab3115505de0b086750ce2010412a83ff0f4105860b0861a82e70784197416b8f0e21ec0b088c082cb33240b1c07b02c313ec88940c3862a32645c04017802e030c53d815fa58e4ac20a0cf290b820b6c13d413788d22cac63a87090b0a312c7cd85a700722a8c45682af11e2386444582650253203c71c8e328187030c539411f8f5a045640f91908227489425940c3802e030c4fc831f198d030e4fe84e725622a0200bc113002e10b4212881f0e4901ee337861a802f044c34b800b14da) (ReplayFast.packedGroup 6 0x1c5494485cd015e1fbc0ab4115945a29744da85870c4e168c6c880671406251c53484bf1722045408cc5870b46118c6e58d6f008d04564a28a5c82272c646548715015d040e027800b001200ec0448a530fae1cbc0818a22821b17ec4f040ed94e6022401d804f0e5e1f5c004800b01da044a081c627021903b6044803b009e1cbc3eb80090016332408a858702060024044809b074a03b440f838c822b287c2fd83a513ad044e4f789f5101204362c386510229040e32886272161026e044803b009e002400581130206026c25984fd0bf629ca04dccfb14e6026c0868b0f13e9043619885fb1385026e39787d7013619444fa89c305d20432089ca730e5e1f5c089809b81364efc2c38627022b31cc858411386561cbc3eb865113ea270c4d382e1021b0f4c04a4103811200241d2838313d62c3c4ee40898b2227e4539803b009e022409f800913c22fe46c3408994e6013c397803b0fae0024081838313f202245294103809e00ec2458781108a211c3d5864b11ca419407940f790223dac17f4089938e278419882e919da1974044404f809e1642023c587008d038e40f89668137287c4f790471379013e53580e3103e013c0049354809f038c40f8a73009e038c00489f9146a0c2c36686cf101e05fc8dd83a5272a26ac5eb8bc318961c8c04d90511849038e53980e3009e464439e8cea81c729cc004817f009e0e949ca86cf101e294c8e589c713f226ac2458c950cb63c7c7ae8f631c19013e53980e3103e038c185817f0012002c07b89f92376294c3918843192a28d434d89ab0f6e2f14747804f184a2a8c172806d087903de1d280092195038e53989f90012294c07193952396197432d817f04e216ec4e383d31eea21144d587b905c23f5c7ae8f631ab236540d3893281c727e48e5800914a605fc13885bb138e197432d83d306623dd442280e31022342c6ac40e390260ba41d289e0819707e418440ab97c601b436e409981321f3c36380d11b82204c1738ef70b4e0bd48ce40478b4a011c70340999752026201dc591007600242298d9313f2002c0048a7301964e545298a23135629b40558a5e819700ec00484531fcd02be3c387510e9e24ec9248e2080771644065800914e64abc22980af0076443c08a40af8196002453992af08a6443c8c8881f015d032e4fc800914e64abc53680e314a6303c06581d12561032e64a8c7516462a8c48e8a5f01962e82071c0092379037e8dd8842819710fc20940af94e61e6c97480af20ee1472057c3450e6e2792055c6fd103231d464a8b2301a22a8c7068df90c7900ee5398e112609005e1718b2917210026539803b0012005c048c81f012102663e788a080df161c31991da801300ec004887101964c5a00bca7313f2002400b809900de4bfc195872f0fae441c1c19243138e025666480899e3e440a037ca73138e27e4004806f002e026401d85bb00160e0c044880f19922cac93d83131e3e278411281b3116229ac04a8ed6813321c4337840e8113288c2c38ba513c1005e00b9367001101be97f832a802f00245808017001601bc5168a69147e274453d83c3136901be00b803b00123154037864b10e2103a037c10306a900ee8838008802f4bfc004c5910012207c01d40098012022493e80890012490c00b806f00764b9c3c385dd00161c6c61a93a30de2310406f84772166051404c8a2313563adc4b64099803603da044c01700de0024973810d0e362fec5364009807601bc00b8099074a04649898009103e1fb2004c08902d6444c1d484811b9a002410e40998076207c973403b8b22005c03780ab013200ec05793950f0e0c8c09d85cf1d3600b42bb8481185a149c7ab84f90dd60c841409058815f047c9ca813b0c2227e41a38ad0813300ec1d287be8077164401d8a7281131e1c38d8c5b222500ee01d8091007601bc0448787002e057c74d817f262e02bc071922513a636fc57e871b013102be42089ab041a278201dc06f0112005c256869702d60e9408c87ab03023f244f8803b074e1c6c9cc80ae8113446c055806f002e02244fd89fd13e230540b14089802e05fc0448183095a0df4089403b884600ec4c241638f9a058c8874089947202240c1c06f221e02ac00b87cd02c74ac41e2883b074a0e9c8898577090207fc279852682bf15dc2408182815729cc055838300de4b9c8c88c550f56192c60c87870ea21d3c27d8275113a00c2055c0ab14e504663c38751023215ba055c9f925ce01bc0b5837d002e12b400580ab16fa044e0898a348233120488941138b0e19847478bc31896211c63a8118815705ac50d8555137901be2c889f90226207c4aa89f914e601bc089800b14da207c1c18a5f165631d42dd869713c2288c4e382e907ca04d47a4406f94e601bc0898163002e080c53684ad0d2e207c2dd8a5f0016472c92b912118ea332445889171546288c420849b138e0e944d582e101a207ac6338b9720d602ac7198095080504a6295852d1d1d044e53985910226366c52f89f9022601bc00b8203146a002c5118585095a1a5c62593170cc219a453687b5080e23740af833d0f7e04a40968f9b1d362acc22c818c82bf101c46e86690f6a22b44208f29055e065c094c8ad12420abc094846b104a1b9c37086cb039901962898064822716444fc8a5f074a05fc0898a6d02be))) (q (ReplayFast.packedGroup 6 0xc34209403f8eb600fa044c587194d013e62383e507ba33b45568d771e92101c05085bd121d00ee1cf8008804708dc011803b19f2198451b401780123c24027881f002e00247d8839f00de46cc4d589e105c6155a034ccdd2482277c8538bcc809f002402785d50b5e366402785d50b5e1164004839f1f6229b43098a7300d24abc55689c8809f013c7848008809f005c004839f1f6201bc92180890136013c53d89c90ffe28da027d243009e026e4ef89e30c0e2762044d24314c629d43038a3880df0ebc0044069a4162e843d691ae809f254401dc7ad1b9e1bfa011cca513d5005e0048875073e3ec441e8f0905064a74586882f0fed002e56288a907a22a8c470831303e2073a004c591001200ec6f3800b004600244d58017007627bc02785d90da6252c17082c5178900ee004881d004600244d59395002e17640bf85870c4e168c22c8069009e1b4c01d8e21037e0be201dcd9100ce29ac01d89c680d3008c004811d1355005e4fc8009103a294c0bf80090bb2161c0278861221e008c92189ab272a3adc409806f05f6019c027800910c2008c887924313564e5417c81ad0bb227844e383c7002d011e329814f0d4100ee17089470c4e370c2c38dad1a4a204c4468891058a231446780a7215235c401d8046802f0e1c0838385083a106c0c4828711a623a44448dad002d013e2c88009103a013a02cc81305ce3bdc38f404f80460164004800b009e01dc9ca89ab0bb2297c51189f90b0e01a2038cc990f7901a66e5806910260b844e189cb0c4e206453f4069901e04dc3e58dcb0d9210c43ce82fc80b3002442b8009103a008c00493950bb220fc005804f00ee01a4921881b072229b44098a5f0d961b244fc89c713c20f1c02c8c3880d32184a02404f8012206c0118009135620fc00583912366204c024c2e1138d00ee327891e80471644004881d0012206c00485d902fe161c011803b0f0e2a441d28a530c4e168c22c823b09c241b451a403b811227e41d280690012176402785870076008c54886d305e6168c02487d7146a193460b90ab1aba38b409484d48093271c198804880d300240118a9114a501262c385a50b4601c41e382e918720124409809b088206cc03488b481370d1451c8221015d01c64ec89e50c9a157c6098e2d00e1013e01d800900462a442ec883f0016289450f89ef137a0224027406985d236b46928058809f0cc41c88a1b1a4a19341428c171806038434f860f014214ac27484e3111a2a8c1e890171ec208e4158826e807700240118a910bb205fc3138a52804701a401d8009009e1cbc2ec800b074a008c4fb8a51144227142b889df0b0e189c19882e91b22204c02485a31a4e11040d988b480470e9401d804f05e6002c04d8a2313f2002403b85d90b0e008c2d185a508c603044db887f103606844df8bd91fa63a1c25b40c18012176403b802310360cc42c385a308c6251c2d28ad5015e157c03889d9078e04d2038cf45182e300c07080a100e102be2c389e5068a28e41748e870a19008e2c38a5713862774269833105d2168c40984630d96008a04dc3a50076002402780770bb2002c4048a230b0e189c52b89c313ba134c19882e910261b2c36480228113206c004404f801220740274069903a0022027c04f22be0022027c0090bb2002c02789f714c6288453089c50b0e0cc469283a50ae2277c69382e91b5a0162027c00b007600242ec82f3009e05fc2c3809b06fa21fc03486270abe02244fd87530b7e251c09a40898dfa161c31385a308c6157c3ad8d6505d20bc44dc88910111026e04d83a513c5026e00580090bb200ec179804f0dfa05fc2c38bcd0eb62e841d28069136e1c5c34689d301131ec44a388b0809f295c4fe8a2714ea272c2c386270d8e364456a8d251eea204c09b85a301ee118c4928893018222fc9e1403b801221847f38009103a002497f83a513c2176401d8587009e27dc5318a61138a15c419882e91a4a36b4011c02300b30ba402c8f01070e0424569404f8012176401d8587074a278402789fb027a26e2027c0090bb200ec97f83a513c23ecc3ac8697015e013c2c38ad50b4a022443f85a3026e381c37e8463026204240838d8311120aec0a087e50a5e1f82027c0090bb200ec2c392ff074a27847d987590d2e0bcc319862f009e19e4062821b0ea61b1c17787af1b722e84231809a818b161c04486fd018a27242df8a371e02106c6198659057624da062c58710fe1b1c6b2815117420bbc178855d08c6223431c40af8012176401d858725fe21841d289e11f661d6434b82f30c96013c56a80af018a0cc44dd85f3076a208a057c58715aa169443f85a3026e118c04486fd204a026c4e485bf05d22ef40248f2702b62a9204dc6fd10fe1b1c5e6887911b624842b481cc811329d409e89ca809f00242ec803b0b0e4bfc43083a513c23ecc17986330c5e3a6c017852310461b040ba804f04361d4c12f80c5179a03a40df906e809f21fc20e842102a616fc15e82bb24b62f3201dc009107e002c51289bd14420e944f082e906663592004c00b001200ec027808901da026c25984fd078229cc05782c90ca217ec4f088430f56044c88940af94e60eec27e810d06fa189c3288cc91bda046204dc0ed0012026c044803b009e1e040058103145a29742c386270b46116408a86f10e26) (q (ReplayFast.packedGroup 6 0x426c05981b7111d01a64df8a371b9e2762033c045041200440048417007633e40738a0f019e4ac202ac4650b5501160088003002e031488685fe80230cac01180c7002e00ec00889e5008a04a44e540118006012401d9243065601340118017002239f44cd805500122c3417c84810fa9015601d832f25b10046004836b010a00ec3c3883d25b2283c529856700ce1bec00882230e3a12e2026ca6d0046000c0248db300de207c00b8069009a015473e924121ea2f3a02ac003009201a401180170012105c1048019009a25e42ed8055255e294c3a08843019e0fc2037c049000601a400b802301d201362ff82d11412176c026406980120264586848509f61732024ca6d009200ec925404980d201bc01180030f0e012404781090ca2288c6c78a0e811f00243e3871b003630d4378867708ee1baa024c0030012008c04281090ca2000c3c3806f10861eac3a792491c4206fc02489aa810b1f1c38d87a480ab026400c80e6804700241d7802300a9019e0048b0d076210d447684fb05424b34115402380062a6c03380230006005c042803b12f24abc635861f126a21442db4085810a1944033933c810b019c01180170452038a033c00300121e1c04c8a9b010a24ec03388ed1619019e001878701322a6c042893b0ea21eac6078066810b00246cc8e2080cf000c54d8099015e005c4d38cdd01ba2772011ca6d00120ebc01140619cfa0182011c02300ce005c73e803b04f9008e0018a9b0006008c0478217011e008c00b8405013602142d9409b92ce08a43d6887313923d1451b408f8046019c6888003002e4abc7668499011e294c01d89e1207202a2037c02300d3005c21340238006005c004878700460754241856f0ea21eac67489671109008e011800280cf01bc00b8067013602f406080690cae068455c896520e6286a060c9c312d2269c8398a1e817b026c00b8067065608240018009082e00641f88709255e475c0478a53019e2f3a04dc01700ce000c04c803b020502663c380090e0e0752033c067255e00ec97e408f801226b43778d4c80d3041c5114067821226ac03381bf00930cac02482f880cf000c0118787002e38849d1871b07f249249b6874f0f5615442a78c0f017a174a011c0091d9a0752001ca6d00120ebc0018023002e013e40f805a8007013c0118017001204240018061018e0c2c20b8c471e5e2c8c40f8a23237628d421d82068007008c02781090076031c185800903762c8c0308c471e5e075425685ed0006067458640038ca228d460182ab00063092030c03b13c1013e02780558076278451189ab250e25b2027ca5f002e00ec027805500464cf45db865701364c1a02ac6fd14aa25a41148b6713ba269c10a83431212023c220850f1029013e28f8109002e1d0401d8599004600240ea84ad103e27844b68c4716463cbc4568ea90dfa037c4858841135628d41718e37055e013c220846c809f1b84070880d00c239b402a403f905e16da011ca6d14be01bc37e803b0046031c00b832b2486013c0868cf90ca203a4060803f00d2082403389c9136e37d404c40e981d2176c4bc410d802e008c063803b0656490c37e804f023a04344db8999137a37d46238f2f1646034470681cb15f9043600b803b021a39f49198fbb1335043600b803b0656008c0639243009e047410480678dfa2c8c81583e5154622c4583810d1336019c4eb404f9386277402781298b76089208ec32b002e00ec9218023001206ec0278009002e06ec3a0811d07ba047e0d0932c823b002400b81bb21ea4cb2027c8ef14621984027411983862fba067c567019d019e17080d11bf2204c0338e328227198c0314109802e294a02ac09700a9008e0118017007601bc68892431cfa277c4cd8bdf12f9008e5368017004604241048113022b09244e3411394a6196c32e89e1188e22c458389c7021b420c17483dd0e9104269968023874a008a060c0c1144d041e5e785468047005c011803b020e0424511832b13c226ac25d88410419042601d932c820f1a6450f8587020d018e4438062820f0cac52889c312d2269c56f82e11e1e2f8a081d27f21ea48da027ca5114ae270c02789dc817b02f431240ed8c36187c82292a081d3005c67c80c5034203a487a4023820600ec0118017020e0cac92180ed02124cb48d181a121ea03a402741098bae16cc99689351095041e1c080090a7a2be2081c03b002e03be077932c81ef28d42c6939c804700240ea802281db272c52b89e501d30f743a040e19c661b82052c0a50b6501164e58345265d008e022806f002e10142d980e1004620b2070c5ff0b5e09ac2d94045802e01bc01d8cf9018a192c3288044818b37bc4ee40afa4522632054cdcf1331005e0048f09002d00fe4d689991b9e266a00bc0091f62005c40f80ae802f00fc5348a8114f61d6c00b8a2d001201bc19589b50cfa06e425f8d74807f297c00b8a6d0d2e01bc195803f102202a4958815d007603042c380c5009e026c4e4403f80de46cc953820314da01bc1be80e1007e29aa033c06705f5038637e89ad1c860b045e687e104d206aa062c6fd13c626dc3d6875b1b7240ac0b040c1944a2d0c66340af80123ec4539801700de29b44d591b30406297c95780af0182022404d8a3681833f242c2809b144902be0048d43007e0e7c4f1409b979e) (ReplayFast.packedGroup 6 0x1bd20a9c3830075053e4d580670282053c242911510dd046e08d895e829f050438a814f02821bdc0df85b700be2c444e3414f828221bc0a78151963244520a7c14d103e10141cd414d8e2a08bc61a88550dd6353c93486f1022e12141ed414990da006c43d81bc828300142c8413f9e8232d4456413d992e1622001c003079504de0018148826b000c6ec41318006150a096c0031a2d04a60018364823b000c9b24119800614e2086c0030ad504260018ddc820f000c243410380064c0a07fc003240d03ae00192c881d3000c8f140e58006335a071c0030afd0386001841081bb000c4e740db80062802069c003136503460018974819f000c52d40c980062a1a05dc0031479029e00183be811f000c4ca4073800627a2037c7790dbd00160028a5e8087230c30d403590fa01ca002c003000a00d42ec8a7114a618ac5fb8a6d00ee07a201ac00326fe000c002803514e2294c4d58a7313f202ec0018a71000220dc41a89e10c56167c94c8043138d01463c180e48087044c00d89a8806b019c5398005135602ec0218811006a207c78f89c6806b00242cc80050fae26ac05d85bb1bd6294c9018c4f112e010c01a86fb21f20b5c037859700021c14450891b11d22b144a488e3082e07d4121808f0ed20142047c80d0ec61d1422584ea80a32b1448188c510221f5c3bd9103158e0f9c18b8051014e2ccc06484a280df194404740358b76105c3eb803509fe34da01acdeb2406313c5628949006a2bac3b440359bd6480c627889700022b144a488a1119600d42cb88e311ea01bc0fa8903118a20443bd9103158e0f9c18b8051014e2ccc06482fa806b1944607904f0b2a18ac39187bb0a6a00d40b34043800a26ac05d8a530fae00049018c4f1bd6278456288a11292033c068881323663c0c00d80430c96230c312404390864f843d580430a061d5c31282550cc503461708d36819f1944827862b0ed242c205dca53237628d462792031bd61c8c45080830e862ee2041ccfd2555001600289ab000629c49a080772366176440d881d146a03ac4e3400580ce4d04002806714e626ac34b80090b3200045758deb106a20dc4f08a6b0eb21ddc0418e9510da04b487f88ba810726ac4fc88350fae00240628a350baa020c36d881f17e2271a041cdeb106a1ddc7cf889711a202ec4a688a5158a3f64575800104f2070c56185931b2e0f544098ac705ce05343328082818b2bac0424083908600d4085848f09ca185a002c08300ce26ac000800513c2018600d804f9186188a002c06714e626ac041800500120184027839480c300044f080c112da3e7c6f5872f082e1f5c34b804f141e016451a85d5019e031406888330c6a225c45088d71e0633c412380d3037e01844e340d18eee1b5c45082471e05031600089e108ce031445240cf873a328a062c0c1018a204c08c8592818b0b840a689c71f2e06fc03040c192624452041d27100cd01ce2ea866f17b63f9440f80ec800b29cc03389ab01824d04004800513f2263419c8836800b43e420b87d71bd600042cc898d13c2072479e8293010621b400290ff141e3e5c6508835158a22943ac88f5117a053483288e505860d040218d0d00e5020e0418834800b21f44368fe5000a19c471f80408183019c4d5929923663c14575898e817b1dcc059c635106502be3308f9f1dda20d47928881091d026604c88008077000401d40ab93ea270c1e98e4481531d440d7880305320b6204dc0db222d0266658874e811f31c43158759085102162c686611f922c9467e8723170101b62c6806d125e3e22041c7791f3e1ddc45488f711ce01be0e48fbb03920a4c161820f0e8607da036c0591e823f22034c87d06b2066c2f48add10d6064402040598b1a3e247e48cfd1e9a0a5c5c0400994be00249a08066809b1c8c205400994460024011d32b00cd00262c88a230012008c013ce4d0bb1008e001800900ee46cc2ec858713560b7c40940098012297a00dc11b194606a200ac66f0bba15f48f086bd0c3e21f492940098fae1a5c4d58009072a019c5078469002a203436586c917964e1c6f58430802b2f240e481c3004e20446798dc1004a226c4908f731d6e0052004c9ab0012006c0338a730b7642dc4e38cd9069e27e200dc9ab0012008c00d806680474e544648b650af206d41b98cc4803729cc6f5804d0be615f44c68a350e42006c6428bc309ba39042b989f8801326ac004881f12da241c4e3400980ce008c4b68a35068616140558b931bd60022011c4491bd640c40688059101a203c12e8f07004625b202ccdeb206247344508dc100b1019e0018a7080c321f416b8357002e08b487f81fd043e47fa027cb3b1ad5013638281c901a237ac8188f3d0dc6228477b845e809333f433d40458c36140c0794023914201b47d78dc10b4e1a54011403b9586274a011c813001312ac17282e71ded000e0048b770005005e0c983f70871000e2c88009075e000c00b92770011005e001881d0006176400491fb23660e7c92185c68007000c539401186c2065404180fe800700241d7801700060044024804f00121e1c40f8b0d07620ecc27d817d26da4c4c54688868023008c06380170656004452b803b139627945a982248023005c0308011009a01240118003002e00240228067007633e4325865700d2178c30f861b18ee)))) (q (q (ReplayFast.packedGroup 6 0x271c4c682e107c6324c0e28c9700d32c8c004cef1158d001e0338a53000e019c529800914e6031c20b804f189e3bb459189c72056325c7128319158d013e0058a6c801320744d58a5300ce21bc40f837d0012002c539830b018e105c35f80df0f564abc8eb802b052e288c31d86188013002c539830b082e002452980670002046c4f0881f146a195c5df933d0fd61eac02781211042140c07284570c36153406640618236294a015d1150f12121427d86e90a4d00a608e8a528017002c195881d0b2226ac014800b068623249ca896d10fa0b5c005832b198a066c1fa80b70aea1c5400485e90d8900a62c889ab00160d0c4b68029001623249ca832b0056008a02cc07313b900ae0a680988053002c464834300524e54195800900b200ac4b6405994e6019c97b872f0fae00044f08a35141e0164030402b8e42063a014c1c70017019c01485d90be200a42ec89ab010201b40a0802b00ee207453586d31f3e27e441b88350c6a1dac51a89c701ee16347a782e117e2197c692800a8057020c0a08efd00da00a44328081135601dc2ec883f00d216741be815504c200bc01583db14d617a401083751f3e02cc48089f9106a1a2463085b301fa069402f81750b260c9420e8421137e24bc14583ea813718ac50f40938f2a31bc018408180ce020c0368069005226ac2ec80810112024c511812f12d9024e2ec807714d6288c4e3863105c20d3c5078af70a2e1dac8084081810601b40348029135601dc2ec81411dfa024c535809b146a271c507896d131a0b8404e80131ae61b3c3668d7101ee03540408b1c8137020c4d580c110dd024e091808380ce1a44014406d903600a2034c81d005300a4041806900ce29cc3eb8a35141e20dc41a8637010a01b4078408394e6207c041806713f2122c722408394e626ac0888029010601a40498067013617c403381411f3e1f5c076816d032621f405c92ad1719026e01480670be200a4034809300ce0444041814102da05043eb8f9f013603b651a8a0f14d601b477380b281371dfc87f80b901da1d3c32584f50a95024e03381110052020c049809b12da3dec51140eda1fe0104167839d0f2a102204dc5e10336382488a4093810605042ea839a80d3019c04181410052012e77e85f08077146474a403597863902014c59114e626ac01a80290076012c0338a6b13f2288c51a8c85106a1dac5e1837b1585012e01489f900ce336469b403b8222020c0a0877f10f63c444368040805304441be803501061a5c0a086d3082e026c0b6806714d62634511803b146a16146428bc320623b9c67e8ac5114200a433d88d511963d0409f89110316043c42289c7051e012c0108a0f0e1e049c149896d038203b40498c051ebe2222025c4ad069e25b45c98af508de1b343a3403b80ce288c04d8a6b082e1a5c01d804b141e25b481885df1dce01a2076c87d03360d647508add01ea08040a3906081371dfc08b886d21fd01a60938ac511aa33c2025c66f10fa066c431403b90fa19bc8f040358b2229cc01a8083028200ec0348067070226ac04d8efd009601a443685990d2e03b45078a6b12da26347738837106a146474a81391a8d03b61858efd018e17a463085b3034a017c0aa81d9242614a417d881105ce28d467e8a0f14d627e46e88aa3184a3014446409b81da01a677e881f0baa3b3c33780d300d2186c09e858f208a2ba404d85d28097012c0a482190f29052638a886d1146217c42a864b0ce22084421804104261eac166404b9dfa012c06980ed82920e02069c81f0baa19bc076403b806a00ec04c80d3133a266c4d18837106a312c1e6841d0a3241040a1c7a90835012e025885f18c100ee01a881f070626ac01d8066827b1e540a187f880d317543378c6101d900d60338083028204f42ce8efd004200d41c0814f10da01041ce806907da21f43ca91150af6121415290030b6d053e2ba867110b6186c3ca84f30a9504f60418123828205b42ce40b381e202cc450411d84a228d2041c0830047008c5114117873a22ea039c9d700e609444ec4111935602664f0800100cd020e2c88a730106026473e81410222294c03189f900ce26ac31f8a6a80c703843e287ab0f86210c325865100c5044603989d313ba20dc2cf89b7103e179a041ca7300ce026473e8117023a294c0a0841713c21f5c08891d71356313c8dd8a0f146a29ac4c687231b4a3b9c3a6870f11422b140418f7d02b22ee447a86a30b920704258821082230444030411d8282026473e815113c1045e53980991cfa019c52989e1103e045c6278a6b138e3b9c26f813d1141046e328862b0e722c3a08bc06114a60504088c6510173210c9f087ab0d6207941ce8d08813326ac05c814f02821c5404c80c914ba000441b883513d618ac3ac88a3186a215441086230a9203341058171023a49a204cc067022e02e40a781410002179c1c080e10e2a02648eb8a53078a20dc41a862b0eb2228c61a88550245026638a877f1cce1bcc04c8c3510aa12140ef90ff00624be408841178282019c41a8759182102e64d5806714e605040a780e1103e054c0ab80ab1d9a121423e80b9022e1d643ca8c710235045e766848508fa02e438a902105a600c4188811a81731c543bf809907b630d487f811725f202e20abc7150156472c325865102ae220c3ca41578bde) (q (ReplayFast.packedGroup 6 0x154080933d25620f8441a80030cd229b46448b79144904060008efd018a2be42428b3b01fb000445781730df103be03789e123ae0f7408f868f000201bc014801506a2031457c805b1d5e030427d874f226a4c4c67492190c4900a601485f1002a03b600083ad0f2a2c7c57c40419612270a014c06f070200040378015005221f467380ed018a1e5407286a70c9619c433a884307ea01043d582cf05520a9415640ed8002339c1d6879515f212146168527020216da014c01500de105c06a80291445039614e800081ab00041d6879515f212146088710819b2de453640b9941e1c3c4c6406f817201bc2f840b98b7602e434b881f00e102e64f080150172207c059c00124220eb40508eaf016503161d68000818300bc75784fb21c102e603789e10fae207c5298a2327b6271c6278f2f175e196c1748aad1e3e22b40788b80816f2be4059c4fb2662198c30d40a195f20002037c01500de02ac05040af9b3e29b2055c0010baa19cc1d591388143207c077406f802a00d44f08ecd01a625b45078a5300de29b47768c471646202c0bd406f93c2005401a8ecd01a6294c7978c4f0fae01bc9ed89c70cb60ba41ee8aad1e3e3aac5c084df158d01be0008035075a1e54427401580ce29cc52f801513c227e4682841d106a020c0378fdf0835020e1e69040802b019c0418014813346ec9ed4015802a0e02041ca5f002a27845398083146a367c062408395d629ac9a0808180020d44027c3ad19462be400084fb105e2cda00ac06714e6013c34b881f002a16ec5118e4d00e327844e383dd05d24f6c78f8b2b00e101b6000887d05ae339c336806c809f297c539881f002a278452989c7144637ac31d8c4f192e480c70282e9009d01c61f288b6802f0004673887d06a2005c036c759253243fc4034015802a019a032c00103ba074c0d1405d80020b5c221835f0baa2be449c857b0d2611440c98b6123fe422c116401594e6207c02e89e1002a367c52f89c700ca0ba41ee8aeb0129019600085d50ce627e49ed8a6d10fa192c1d58958802b000402e934d13c2019410180150729019653985d50b5e116434b85bb00da01946c38d97181a0f3420d853b051a22da036d29919990196000866f02de372202ec81f00ce27845398a5f1bd6294c4e393db2406313c79782e91e3e46c2029ca5300ba20da027cf1f158d00d68b1800080170bcc000c59100ce000401a80058be21762000c067006a26ac03289c705c2013c036800100a600142ec800b017a20dc7dd909f192618ac0df805f14a620d476785b90eb228d46b986f302ca01c2032c81d006b1644539803500ce26ac0368cd9138d00d6539806700021efc032881f009e000477689f9144628d432a803480cb019c4d5859900ca1a5c0009395103e0204036804f1dda20dc41a8519146a35fc05786d88103207c0009395000a1b4c005820900da20dc41a8d970a3239141ea8a6d1dda28d47928aa3158e23746498db5194101b600089f880cb1644033800b14e600049ca806514da3bb48e580ab189e1974034902b18ea26e2032ca73103e019c03280830101019640f8a7300ce01b4529806500024e5400291d7078a195c98b8135210a0c3a036c81f00ce01b48e4408380024e5403288351dda471c792877313ea390450f406d80da00049ca8db3000902060058a571c8e289a032c00b00ca28e2036ca7300ce013c0008eed00ca3c9450789f914a646ec0cf8eee80cb00047768a3113e2313c63a8c9500d101863c484fb10f6230202ac78902bd0136337872c800300042c840438c86015201bcc71106618c450f402b937e09444de4007a24202f4563400180ce00dc1958001103a29ca000c007006e0cac4d5881f146a0c2c02784170086000479289e1005619842c6804d1f1100ae0158ada808734b40274037935616741be8005009e001c34b84170016018451a80430b1a01b4539886907e620744e382e10102263438581c5102602f46498ac50106170c01b865f158e019416582b5095a083c3f0832f17f900de2e18897120a2344452898d05c2163404c803707d245bc18980a103de042c226861681332b144c6870b05c22b1c03282cb056a35c4769820f014239c2041c8a10f56326467b885d1706192c53587af0d9e1b3439d8ac71112041430b408180da29cc40e89c700860184027820905c228d42c680bd1026324c038cfbb064e20d2036c04300c228d43308843009e0184021859d06fa01c403689c680e31ecc3da8a350b1a105c185840b1831010e03085d90702002c003859d0d0e0fb4038804f1086192c644804314d501c63d592af1706011a032caa3056a0192030c04f00c2207c4e3881b14e601b617080bd2242324c776902b19ca2b1a030c59d000a001c005802b1f19011e436887b008100ae60088c6801319ac1f08846800f019c52989ab0012001c01580470bb2271c4b68f450995011e02787f500da29ca004ca5300c200242ec862b135620fc003802b0fea001400589c712da04c417087590eea1d743b98dc3189e157c0238a2300e22b1c3838c8101ce3d9c507406180121764003802b0016272c4b88f45091900265298a730056313c0278eed1646271c8158c97001100ae40e89ab000e1124539881f14a6002c20b8001061601840028a35237627845df8251267a1eac0158a2280db) (ReplayFast.packedGroup 6 0xc140114057903e29cc529805700cd00a60618a79010200a419a92c081131b440504081811e0cd406e400f811e0d2c068400d801e003400a806d92aa27e2006c00f001a0054027c98d068e27e2006c067001e00540328001103e013c006800f002a0c8c06380fb01120e5400589e114e6297c5078a23146a27e46828c0d1bd64e1c2c28bc32062312c563887f0f1e0a447d0404f800200340078015269a0192006c00f002a013c00680db068e023a006c015001e013c308881f001a01b2039c74f0ea202a427d8501085e45b2036c015220a1d2c4fa825113dd003600080150b9e0c8c0438b8f04fe029c0a2800d1b6644d4010809101e9003600080150b9e03a4043832312a600340b4404f801e013c06480cf01d6207c59380ba809f1a3c02791c880cb27e41a4896c809f0004007801505aa207c01689f9069225dc4ae89691b0a2592016c0011d4a2e3c07481dd017e00c2007c00f00cd005e19f8000801f005c2f8800f009e00b400a8055002e1f5c07680a515d6021451a400f8002003c00b84430be1005e000804f005a003c43e80150646005c6888a790296066c032843915f20f142bd813280cb000422182cf00ba339c35340178002013c016800f002a0c8c67380c500ca0154036808100e6005c3ca91ff0f5631ac3534081802a03b41918065010204a441a406d802a0c8c007802d01ca01b40398016814b262c1a5896a80e7019443e82cf00ba10cc2fe406da7120002032c00119ce21f40cd8add0d8201763388176809f005402781150002013c016800f0296110c66283c515f215ec8ca86a6809f003c00081f305ae005e00b8834805b00040078015005a207c0278d1080ab265c1a58976805b003c00a8323103e00b4036805d015e015202ec00100da0b5c43e85d50ce6019402e822d082a2cd40c9823280db0004027c5e1033608ca016c00103e6003c337806d1069003e02783810d1e29cc007804f082e005401680d50162026c03980a48163013c01680d5082e031c52980a5814a195c9a78836814b4504252402d801e0054016807992da01ce1a5898c805b294c007808d002a0c8c03980a1005a00bc3c184fb1a0623b487f82a1016201e2046c001171e2be40f388350eb223b4096400f94a629cc00081f3009e00541918057001e01cc050802d005e1e0c27d808d21c101ce94c8baf1445003e000800f080a0294388400f80022be416b872108fe16dc2d78307025608b426181fb001e13dc22b4057801608241858417002a031c1a688f911fe236402b80731e5e313c0c38319158a37ac52f40578002015c5c783ab03a620d4388875925323b8c870404f802a207c02780b50187262419a89c2816b013c40f80151a2200d48e3404f903e005408a804f1c9a00d45398b43199502be19b89c6809f00040f9801506464bdc027800081571c4c634409b93120d2c4b4402b9c9a00aa041c631013501c63b68106805728b401589d680d729cc58489dd1b3e295a015cd9f144d00a64e8802b1385005603380ab00e200a400a85d9103a014c53680bd13c23bb440d896d138e28d407b82e91976027432f8d711f3e2b1a025ce4d13ad01261338a568067297c53680b514a500a6033803300d602bc041804b017200a40248726815f01ac0198083009202bc0148726815f020c024804b002a01dc038869700661b4c3eb85d901561664535898d12da28d450788371dce004c31a8637158a2294491890d1f32326c238856d0cbe3b4a055c0050029027e00087151dd1020e00080150106176404ad34d0be102462db847d0dd502268b28000809700cc00a85d90096020a038c015026e1762035c001006607cc20b801500ee17644f08a6b131a01c44b680830d2e20744e382e90112283c009806b144602ac51a8fcf01ee027465d83d90cbe035a035c6310b0e3494035876b10710226000881d138e01c44b681f30bb21c4c77e857d1446206c0448631146a02745e88459173a0baa041c691002901c6000886706c21a440cd819905ee10e457c867f0ac20fec26287f30de101be726803514450156726896280a74d34000404990360052019c01500ee29ac52f89e10bb220744e382e91036181c51a4015802a019a014c71500a90056539802900de0052014ca73002a00a4019838313c227e44e382e9009229ac41b88351dce18d439a40498fae1cbc04a4033802a00a4048401594e60054014810d002a00a44f089f91a0a29b40298eed103e28d40388a230b0a4104592804900662de2038c6971dda166441b883520821dcc74a403ba4a61b0200aca73002a00a404f89e113f2288c4e380af14d600ec51a9257190a06c43db87b901064b5a01dc09f00761a5c2dd8070815f278404f89c705d200545118029070600ec34b87d70e5e01c48c88b2b0185027e00a802913c227e46828a23103e28d4642841d010600240a14055813e000201dc01500aa397a00aca73000200a4057934d002a3bf4069859900760b54393403b80521a5c4f089f91a0a263441b883501060ae401d40af94e60156014805393c2014c4fc402980ce29cc02a802900df02bc4f0403d805a00f202ac001075a000400a89e100de00a4077810115f2142c02a8105007b030427d803d1d5e4db201ec03d0ce240dc312410581ce29b4511933d25623bb48188d8d1786000e001902480ab))) (q (q (ReplayFast.packedGroup 6 0x1dc536402380464a643978029006b28d40428a7280534a6400180230eb2007c40f89f9138e29cc1e99047108a294c3d585d520ca1fec0444023a53229b400ac01b0005001e0338835006a17c40018015005a00a400380230bb201840209238806b00d400a8007004636cc19780370eba29ac03c8154806f008c5364035802a1d64014802300060204021807d005a016c37c805f08b211ec924806d1ff2288c91d85a6802b008c00a402980de008c00385d9003e038c33780030bc201ec35d851b0059009e07f80570099002e03891a0800f4724003800b0d1e17641c0400b8016000c0168059004e16dc24280288017000c016807300b2008c021883500fe03fc02488370c5616dc27d847910a5001e01a800b1036020c011801f14e6294c4fc8651108e19041de8c73006e0f543ba8006801700d42dd801f0bb229cc5118a5313f218ec6398e051a6e031c19883d3108a002c2c5402380ce008c01e805300090006814800081232d24000400b80160a52047c6d1000101f603e8000811b1c34000408986ce0002043ca9700010206182800080ff0db400040798f16000203acc65000101ce5c7800080db07e4000406b801601d202ed3f70001016e837800080b3021c00040578742000202ac3a3000101461838000809f078c000404b83b60002021c1e1000100ae1a980008047019c539802b004600040018ff70f261c642f8402b804600ac01e80418002014c00f80031fee01844fc8a23007f28d401f858519f900fe51a8a2314d616145928728807b000400180231fee1e4c8e480338e320002017c01f13f100ae00580030056008c04f801f018e207c549802f00a6122c59588450f5600cc51189f9131a283c81882b9138e29ac5d185df18f6229445083e5117a370417682ff08b61a0a019c6b1009900be005801f0046027c40f8a930b7600ac36987d7018e038401a848b165621143d5802f144627e4529898d141e40c45d78c95057231ec7ed89c9052a010a017c77f00e500b67fb80008057008c001800116323fda014c001010e2e3c0f388350eb24a6422a85b6804f3a94000402380ce008c01380950001009e34780238046019a00dc0010036188c27d8ff6804700040018ff700a24bda010c00103a611ca00fc0010732000a00aca6d00231db452f400f87320002006c6b50001002603b92f6800700540068009160a000a004c00d000600540088015001a003c0048021004e000a00bd13d14d9004640e8080801f014c0068003103a00542ec8b0901850036033800d000a000a006c001001200540068305022900360048015022a003400185d900a600cc033400d8012005408a8067000601dc94c80530a821762004c81d00070054001804f002a000c0328015000601b4007800d00122782007c00100060c149a680670d1e00b2001c015001a007c008802f227a004400b802b002a007c020803f0052008c006802f001e015477690310caa367c050803d25624cf46c68f25000501064c1834b12c500fe00a895d069625f2015c0150022007c9bb4029802a003400f8011005e34440078055002e105c04d881f00b2313c7768f2f188e01a2010d1c313050046000801f001a00ac0a58021002a020453c8023002e0c8c03f832f0052015c000819b0f163fd42f0801101f23abc5584029803e00340158015010229e44f08023002e105c0618029007e02ca015c06714e6008c0508041002e207c015800d00ba016c6cf804a80b715dc02d405d804602840208017103e00ac2bb800d144e393402dc03d255e31ac5e040418002008c00b8417001a29cc0628af90a16207c020805d00b2016c7578d9f11bd01762948a73002e475c41a88370eea040c1f08d8d16f2313c50f4041944e295c1288a38805f25c41a589908047005c00f800d002a27840208a35103e3c740404017803e005403c80670002003400f80150646005c010802f00460cbc0628b3b115d00be000819b17e5008e0338035001a007c0358a7314a6278451a808d16a6271a00fc015003e019c08a801f005e008c5398057801a27845368a351446271c0928c47189a3c944564023802a008c00f805706460174539807f801a4abc95888591912466a02ec0010bc207840cd80a10f121be4290847b0d7a032c1c582532051015e0068f1d00cd00be00f8023002a014c08a401f80ce000440f802f003e2be4011813b0057142c006802b007a29cc08289e0805f000400f8af9075a008c0068efd090a03f43ac883500cd007e00689e1003e0026511881f001228d200fc06714e600040068af900460eb4017807f0606278402b801f015a1b442ea8a3519c21cbc02e8d9f010901760008af909f6186c051805d0d5645da02bc001103e4d3451a804194460026539806717860024066403f8d7e0cdc0204023802a008c08a8001004600345398015064600fc02b80c515f2207c202808920fe037c03392af00d60302044c4850d2603f202bc001004600fc006801f14e6105c5298303015a207c51a840500ce09440448a22807f00040068a73082e294c02b881f146a195c99e806704a2288c57c847f09f600fa02bcb0900cd008e0118057013229ca02bc001004600345398057060a023c04883ad1d5d0246000800d0046015c1828a7300ce01ac05b808fa422046202bc00d006a0422011c00100ae) (ReplayFast.packedGroup 5 0x40018043000a1bec02a8af28017001437d800300ae0154049400980020014004800b01ce006400b40098002001437d800300aa01d2002c067001200140018001106a1d64019400b800600040168793006500260338009000e007c032400994e60034004800b2562007c245400b94e600241c08009001a002c00f91cb0cce199400780110779003e005800d0012007c8e586650cce1944000800f002302f44fc8f9f18ea122c8618ac6801f000c8738a57108a00943d584d680170004001800b04aa00b43c488ec8017044c0014009801a207c0048a73003e28d44fc8a6d20622f0c6428c4b18ea3bb4563400994e6003440f800b146a288c000800700064cf4957864b1f92003c8dd8efd0c3e186c29f8008801729cc000881f003e1cbc0068007000627e44b68a3514da002c6258c751dda00445298c4f00d10046030802c801b004c0068011003e29cc2cc803f13f1004e39780230023003400f8001002629cc2dd8e4d103e27e40088a6b1ba2122c59580151ba22ebc64a81850ed6136a00acd971e91004e0018e4d0efe3c44089400d944600841c08a730616000c000801b0042003400f8007004e3bf44fc896d131a29ac51a8a0f1ba2312c00980150f6e134200ac039114e22b447388bf1ac200a482080148053106441b80d9027201aa013c9f9002229ac52986811ba2137c64a8185189e40bc5634021801a007c0008003103e288c02b8025004229ca012c5d504961872010c0030002006c00391cb13f2294c64a865b12da122c4c68a6b030a0ae46e884da8037010c38a81d700590036013802f144600043bf8091003e000c40f820500ba003400d8a72801b1754125800d0b65006e00180e100c61f144e187ab16a10036006804f0c39005607888348023001c4b640018002019a004c0e30075000641a8a5f235a002400092f6801732ec2c6800306fa30647c98661191e2c941ea8097091e022c699891d09da009431a82a680033c7400a87d700061cbc00580030002006c2ea824b1946207c1028ecf0b5e004402891568037000c347801a8023023c0468031049e1152000c0010bb239340088a2280034bdc00f8011000e0004014896d146a01945118585106e18c43218021138e027429b89f9106a001c4b6941707a605e4536402180060084015863b008a294c325804717ae0ffc0fe8b4080530004013c72f0045002e01a801a800300445118e4d103e007c01480111446000c00588330c76044c52982550cde0004022400b938e001c4b68003282e009c4fc83d314a6002c422818514da1f643524029802200562f8801480471f5c01a8014802320d400892990046)) (q (ReplayFast.packedGroup 1 0x21a003c0091446393400f800d001220dc0028a230172000431d8a530afa001c00e80050df6000c016805700161e4c4a0804b01560a7c35480f2801b) (ReplayFast.packedGroup 0 0x164403380070002001400b80e7000600b400286fb0902)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h44 h51 h58 h61 h64 h94 h110 h115 h123 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u30 := (R u94 Z1481 94)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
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
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2906,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z947 u67 67) u115 115),Z4100,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1572,Z2275⟩,⟨⟨Z457,Z3312,Z457,Z457⟩,⟨(R u70 Z1102 70),Z4164,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1731,Z2419⟩,⟨⟨Z580,Z3606,Z580,Z580⟩,(R (R (R Z1295 u30 30) u58 58) u154 154),Z1892,Z2660⟩,⟨⟨Z752,Z4036,Z752,Z752⟩,Z1442,(R Z2060 u72 72),Z2781⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u123 (R Z3050 u115 115) 123),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z990,Z4116,Z990,Z990⟩,(R (R (R Z1613 u30 30) u64 64) u160 160),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z490,Z3372,Z490,Z490⟩,(R u71 Z1148 71),Z1774,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z622,Z3689,Z622,Z622⟩,(R Z1369 u89 89),(R u70 Z1944 70),Z2692⟩,⟨⟨(R Z789 u72 72),Z4052,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u94 Z1512 94),Z2135,Z2801⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3231,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1022,Z4132,Z1022,Z1022⟩,(R u1 Z1649 1),Z2345⟩,⟨⟨(R Z524 u67 67),Z3420,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1186 u8 8),Z1833,(R Z2485 u110 110)⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3774,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1390,(R u71 Z1991 71),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z847,Z4068,Z847,Z847⟩,(R u94 Z1532 94),Z2188,Z2835⟩⟩,⟨⟨⟨Z424,Z3293,Z424,Z424⟩,⟨Z1057,Z4148,Z1057,Z1057⟩,Z1699,Z2394⟩,⟨⟨Z560,Z3495,Z560,Z560⟩,(R u57 Z1220 57),Z1852,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z714 71),Z4020,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1413,Z2022,Z2757⟩,⟨⟨Z886,(R (R Z4084 u51 51) u115 115),Z886,Z886⟩,Z1550,Z2256,(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2910,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z4104,Z951,Z951⟩,Z1579,Z2283⟩,⟨⟨Z466,Z3317,Z466,Z466⟩,(R u7 Z1116 7),(R Z1742 u66 66),Z2424⟩,⟨⟨Z599,Z3632,Z599,Z599⟩,(R (R Z1319 u89 89) u122 122),(R Z1904 u69 69),Z2664⟩,⟨⟨(R Z761 u8 8),Z4040,(R Z761 u8 8),(R Z761 u8 8)⟩,(R (R (R Z1452 u30 30) u61 61) u157 157),(R u57 Z2072 57),Z2785⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u123 Z3086 123),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z996,Z4120,Z996,Z996⟩,Z1618,Z2331⟩,⟨⟨(R Z500 u3 3),Z3378,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u71 Z1155 71),(R (R Z1797 u67 67) u115 115),Z2467⟩,⟨⟨(R Z630 u69 69),Z3703,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1378,Z1958,(R Z2696 u115 115)⟩,⟨⟨(R u1 Z798 1),Z4056,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u94 Z1517 94),(R (R Z2142 u58 58) u170 170),Z2805⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1034,Z4136,Z1034,Z1034⟩,(R u1 Z1656 1),Z2353⟩,⟨⟨Z528,Z3427,Z528,Z528⟩,Z1193,Z1837,(R u57 Z2496 57)⟩,⟨⟨Z686,Z3820,Z686,Z686⟩,Z1394,(R u71 Z1999 71),Z2729⟩,⟨⟨Z860,Z4072,Z860,Z860⟩,Z1536,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2846⟩⟩,⟨⟨⟨Z433,Z3300,Z433,Z433⟩,⟨(R u6 Z1069 6),Z4152,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1707,Z2399⟩,⟨⟨Z566,Z3517,Z566,Z566⟩,(R u57 Z1229 57),Z1869,Z2579⟩,⟨⟨(R u71 Z726 71),Z4024,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1417,(R Z2033 u8 8),Z2761⟩,⟨⟨(R Z896 u66 66),Z4088,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1558,Z2262,Z2887⟩⟩⟩,⟨⟨⟨⟨Z141,(R u57 Z2928 57),Z141,Z141⟩,⟨(R Z975 u148 148),Z4108,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1584,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R Z473 u66 66),Z3321,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u7 Z1126 7),Z1746,Z2432⟩,⟨⟨Z607,Z3641,Z607,Z607⟩,Z1334,(R u6 Z1920 6),Z2684⟩,⟨⟨Z772,Z4044,Z772,Z772⟩,(R u94 Z1457 94),(R u57 Z2080 57),Z2790⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3158,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1001,Z4124,Z1001,Z1001⟩,(R u94 Z1626 94),Z2335⟩,⟨⟨Z506,Z3385,Z506,Z506⟩,Z1165,Z1806,Z2471⟩,⟨⟨(R u6 Z638 6),Z3749,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1382,(R u7 Z1971 7),Z2701⟩,⟨⟨(R u1 Z806 1),Z4060,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u94 Z1522 94),(R (R Z2165 u105 105) u110 110),Z2810⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u123 Z3244 123),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1041,Z4140,Z1041,Z1041⟩,(R u65 Z1670 65),Z2385⟩,⟨⟨Z544,Z3446,Z544,Z544⟩,Z1200,Z1841,(R Z2511 u51 51)⟩,⟨⟨(R u7 Z695 7),Z3854,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1402,(R u71 Z2004 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z872,Z4076,Z872,Z872⟩,Z1540,(R u123 Z2216 123),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3304,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1086 70),(R (R Z4156 u51 51) u115 115),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1718 u2 2),Z2410⟩,⟨⟨Z570,Z3524,Z570,Z570⟩,(R u57 Z1235 57),Z1879,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z732 71),Z4028,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1421,Z2042,Z2766⟩,⟨⟨Z903,Z4092,Z903,Z903⟩,Z1563,Z2266,Z2891⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u123 (R u121 Z3029 121) 123),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z980,Z4112,Z980,Z980⟩,Z1595,Z2317⟩,⟨⟨Z480,Z3328,Z480,Z480⟩,(R u71 Z1139 71),(R (R Z1769 u3 3) u51 51),Z2437⟩,⟨⟨Z613,Z3651,Z613,Z613⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1925 6),Z2688⟩,⟨⟨Z781,Z4048,Z781,Z781⟩,(R u94 Z1508 94),Z2117,Z2794⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R (R (R Z3183 u30 30) u58 58) u61 61) u190 190),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1008,Z4128,Z1008,Z1008⟩,Z1638,Z2340⟩,⟨⟨Z513,Z3412,Z513,Z513⟩,Z1174,(R (R Z1825 u44 44) u164 164),Z2481⟩,⟨⟨(R u6 Z651 6),Z3757,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1386,(R u7 Z1977 7),Z2710⟩,⟨⟨(R u65 Z824 65),Z4064,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u94 Z1528 94),(R (R Z2169 u110 110) u122 122),Z2821⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u123 Z3255 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z4144,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1693,Z2389⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3473,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R Z1210 u72 72),Z1848,Z2551⟩,⟨⟨(R u7 Z703 7),Z4016,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1407,Z2014,Z2753⟩,⟨⟨Z878,Z4080,Z878,Z878⟩,Z1545,Z2252,Z2862⟩⟩,⟨⟨⟨Z450,Z3308,Z450,Z450⟩,⟨(R u70 Z1095 70),Z4160,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1724,Z2414⟩,⟨⟨Z576,Z3582,Z576,Z576⟩,(R (R (R Z1291 u30 30) u58 58) u154 154),Z1884,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z745,Z4032,Z745,Z745⟩,Z1426,Z2049,Z2771⟩,⟨⟨Z925,(R (R Z4096 u51 51) u115 115),Z925,Z925⟩,Z1567,Z2270,Z2899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2907,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z948 u67 67) u115 115),Z4101,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1575,Z2276⟩,⟨⟨Z459,Z3313,Z459,Z459⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4165,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,Z1733,Z2420⟩,⟨⟨Z590,Z3608,Z590,Z590⟩,(R u94 Z1306 94),Z1895,Z2661⟩,⟨⟨Z755,Z4037,Z755,Z755⟩,(R (R Z1449 u30 30) u157 157),(R Z2061 u72 72),Z2782⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3052,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z993,(R (R Z4117 u51 51) u115 115),Z993,Z993⟩,(R u94 Z1615 94),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z493,Z3373,Z493,Z493⟩,(R u71 Z1150 71),Z1777,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z625,Z3690,Z625,Z625⟩,Z1375,(R u70 Z1947 70),Z2693⟩,⟨⟨(R Z791 u72 72),Z4053,(R Z791 u72 72),(R Z791 u72 72)⟩,(R u94 Z1513 94),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2802⟩⟩,⟨⟨⟨Z368,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z368,Z368⟩,⟨(R Z1025 u5 5),Z4133,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1650 1),Z2346⟩,⟨⟨(R Z525 u67 67),Z3422,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1187 u8 8),Z1834,Z2486⟩,⟨⟨(R u70 Z670 70),Z3816,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1391,(R u71 Z1993 71),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z854,Z4069,Z854,Z854⟩,(R u94 Z1533 94),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2836⟩⟩,⟨⟨⟨Z425,Z3294,Z425,Z425⟩,⟨(R u6 Z1060 6),Z4149,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1701,Z2395⟩,⟨⟨Z562,Z3500,Z562,Z562⟩,(R u57 Z1223 57),Z1860,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z717 71),Z4021,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1414,Z2023,Z2758⟩,⟨⟨Z889,Z4085,Z889,Z889⟩,Z1552,Z2258,(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2911,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z963,Z4105,Z963,Z963⟩,Z1581,Z2287⟩,⟨⟨(R Z468 u66 66),Z3318,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u7 Z1118 7),(R Z1743 u66 66),Z2429⟩,⟨⟨(R Z601 u5 5),Z3633,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,Z1905,Z2665⟩,⟨⟨(R Z763 u8 8),Z4041,(R Z763 u8 8),(R Z763 u8 8)⟩,(R (R (R Z1453 u30 30) u61 61) u157 157),(R u57 Z2074 57),Z2786⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u123 Z3088 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4121,Z998,Z998⟩,Z1620,Z2332⟩,⟨⟨Z501,Z3380,Z501,Z501⟩,(R u71 Z1156 71),(R (R Z1798 u67 67) u115 115),Z2468⟩,⟨⟨(R Z631 u69 69),Z3742,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1379,(R u7 Z1965 7),(R Z2697 u115 115)⟩,⟨⟨(R u1 Z800 1),(R (R Z4057 u51 51) u115 115),(R u1 Z800 1),(R u1 Z800 1)⟩,(R u94 Z1518 94),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2806⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1035,Z4137,Z1035,Z1035⟩,(R u1 Z1658 1),Z2382⟩,⟨⟨Z529,Z3441,Z529,Z529⟩,Z1194,Z1838,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z688 7),Z3823,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1395,(R u71 Z2000 71),Z2736⟩,⟨⟨Z863,Z4073,Z863,Z863⟩,Z1537,(R u123 Z2202 123),Z2847⟩⟩,⟨⟨⟨Z434,Z3301,Z434,Z434⟩,⟨(R u6 Z1073 6),(R (R Z4153 u51 51) u115 115),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1710,Z2401⟩,⟨⟨Z567,Z3519,Z567,Z567⟩,(R u57 Z1231 57),(R Z1874 u5 5),Z2580⟩,⟨⟨(R u71 Z727 71),Z4025,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,(R Z2034 u8 8),Z2762⟩,⟨⟨(R Z897 u66 66),Z4089,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1560,Z2263,Z2888⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z161,Z161⟩,⟨(R Z976 u148 148),Z4109,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1585,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z474,Z3323,Z474,Z474⟩,(R u7 Z1127 7),Z1748,Z2433⟩,⟨⟨Z609,Z3642,Z609,Z609⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1921 6),Z2685⟩,⟨⟨Z775,Z4045,Z775,Z775⟩,(R u94 Z1462 94),(R u57 Z2081 57),Z2791⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z4125,Z1002,Z1002⟩,(R u94 Z1627 94),Z2336⟩,⟨⟨Z507,Z3386,Z507,Z507⟩,Z1168,(R (R Z1820 u44 44) u164 164),Z2478⟩,⟨⟨(R u6 Z642 6),Z3752,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1383,(R u7 Z1973 7),Z2703⟩,⟨⟨(R u1 Z808 1),Z4061,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u94 Z1523 94),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2814⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3245,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1043,(R (R Z4141 u51 51) u115 115),Z1043,Z1043⟩,(R u65 Z1673 65),Z2386⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3469,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1202,Z1842,Z2541⟩,⟨⟨(R u7 Z697 7),Z3866,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1403,Z2005,(R Z2750 u125 125)⟩,⟨⟨Z873,Z4077,Z873,Z873⟩,Z1541,(R Z2218 u105 105),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3305,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1089 70),(R (R Z4157 u51 51) u115 115),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1720,Z2411⟩,⟨⟨Z572,Z3545,Z572,Z572⟩,Z1269,Z1880,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z735,Z4029,Z735,Z735⟩,Z1422,Z2043,Z2767⟩,⟨⟨Z909,Z4093,Z909,Z909⟩,Z1564,Z2267,Z2892⟩⟩⟩,⟨⟨⟨⟨Z187,(R u123 (R u121 Z3037 121) 123),Z187,Z187⟩,⟨Z981,Z4113,Z981,Z981⟩,(R (R (R Z1609 u30 30) u64 64) u160 160),(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z481,Z3351,Z481,Z481⟩,(R u71 Z1142 71),(R (R Z1771 u3 3) u51 51),Z2439⟩,⟨⟨Z616,Z3661,Z616,Z616⟩,(R u123 Z1355 123),(R u70 Z1935 70),Z2689⟩,⟨⟨Z784,Z4049,Z784,Z784⟩,(R u94 Z1509 94),Z2122,Z2796⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u94 Z3199 94),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1009,Z4129,Z1009,Z1009⟩,Z1640,Z2341⟩,⟨⟨Z516,Z3413,Z516,Z516⟩,Z1178,Z1828,(R Z2482 u110 110)⟩,⟨⟨(R (R Z656 u30 30) u142 142),Z3767,(R (R Z656 u30 30) u142 142),(R (R Z656 u30 30) u142 142)⟩,Z1387,(R u7 Z1978 7),Z2712⟩,⟨⟨(R u65 Z830 65),Z4065,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u94 Z1529 94),Z2170,(R Z2829 u51 51)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u123 Z3256 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1053 u69 69),Z4145,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1695,Z2390⟩,⟨⟨Z554,Z3488,Z554,Z554⟩,(R Z1212 u72 72),Z1849,Z2554⟩,⟨⟨(R u7 Z704 7),Z4017,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1408,Z2016,Z2754⟩,⟨⟨Z880,Z4081,Z880,Z880⟩,Z1546,Z2253,Z2863⟩⟩,⟨⟨⟨Z451,Z3309,Z451,Z451⟩,⟨(R u94 (R u70 Z1097 70) 94),Z4161,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,Z1725,Z2415⟩,⟨⟨Z577,Z3583,Z577,Z577⟩,(R (R (R Z1292 u30 30) u58 58) u154 154),Z1886,Z2647⟩,⟨⟨Z746,Z4033,Z746,Z746⟩,Z1427,Z2051,Z2776⟩,⟨⟨Z926,Z4097,Z926,Z926⟩,Z1569,Z2272,Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2908,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z949 u67 67) u115 115),Z4102,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1576,Z2278⟩,⟨⟨Z460,Z3315,Z460,Z460⟩,⟨Z1110,Z4166,Z1110,Z1110⟩,Z1736,Z2421⟩,⟨⟨Z593,Z3610,Z593,Z593⟩,(R u94 Z1307 94),(R Z1900 u69 69),Z2662⟩,⟨⟨Z758,Z4038,Z758,Z758⟩,(R (R (R Z1450 u30 30) u61 61) u157 157),(R u57 Z2067 57),Z2783⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u123 Z3083 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z994,Z4118,Z994,Z994⟩,(R u94 Z1616 94),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z495 u3 3),Z3375,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u71 Z1152 71),(R (R Z1795 u67 67) u115 115),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z627 u69 69),Z3691,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1376,(R u70 Z1950 70),(R Z2694 u115 115)⟩,⟨⟨Z792,Z4054,Z792,Z792⟩,(R u94 Z1514 94),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2803⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1027 u5 5),(R (R Z4134 u51 51) u115 115),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1653 1),Z2348⟩,⟨⟨(R Z526 u67 67),Z3424,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1189 u8 8),Z1835,(R Z2487 u110 110)⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3817,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1392,(R u71 Z1994 71),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z856,Z4070,Z856,Z856⟩,Z1534,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2840⟩⟩,⟨⟨⟨Z428,Z3298,Z428,Z428⟩,⟨(R u6 Z1063 6),Z4150,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1704,Z2396⟩,⟨⟨Z563,Z3501,Z563,Z563⟩,(R u57 Z1225 57),Z1863,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z721 71),Z4022,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,Z2025,Z2759⟩,⟨⟨(R Z892 u66 66),Z4086,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1553,Z2260,(R (R Z2885 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2926 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z972 u148 148),Z4106,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1582,Z2289⟩,⟨⟨(R Z469 u66 66),Z3319,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u7 Z1120 7),(R Z1744 u66 66),Z2430⟩,⟨⟨(R Z602 u5 5),Z3635,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1325,(R u6 Z1912 6),Z2666⟩,⟨⟨Z769,(R (R Z4042 u51 51) u115 115),Z769,Z769⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2076 57),Z2787⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3098,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z4122,Z999,Z999⟩,Z1621,Z2333⟩,⟨⟨Z503,Z3382,Z503,Z503⟩,Z1158,Z1799,Z2469⟩,⟨⟨Z633,Z3743,Z633,Z633⟩,Z1380,(R u7 Z1967 7),(R Z2698 u115 115)⟩,⟨⟨(R u1 Z802 1),Z4058,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u94 Z1519 94),Z2158,Z2808⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u123 Z3242 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1037,Z4138,Z1037,Z1037⟩,(R u1 Z1659 1),Z2383⟩,⟨⟨Z532,Z3443,Z532,Z532⟩,Z1196,Z1839,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z691 7),Z3824,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1396,(R u71 Z2002 71),Z2742⟩,⟨⟨(R Z866 u2 2),Z4074,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1538,(R u123 Z2206 123),(R Z2853 u115 115)⟩⟩,⟨⟨⟨Z437,Z3302,Z437,Z437⟩,⟨(R u6 Z1076 6),(R (R Z4154 u51 51) u115 115),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1715 u2 2),Z2404⟩,⟨⟨Z568,Z3521,Z568,Z568⟩,(R u57 Z1232 57),(R Z1875 u5 5),Z2583⟩,⟨⟨(R u71 Z729 71),(R (R Z4026 u51 51) u115 115),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1419,(R Z2035 u8 8),Z2764⟩,⟨⟨Z898,Z4090,Z898,Z898⟩,Z1561,Z2264,Z2889⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u123 (R u121 Z3026 121) 123),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z977 u148 148),Z4110,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1586,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z477,Z3325,Z477,Z477⟩,(R u7 Z1129 7),Z1751,Z2434⟩,⟨⟨Z610,Z3644,Z610,Z610⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1923 6),Z2686⟩,⟨⟨Z777,Z4046,Z777,Z777⟩,Z1468,(R u57 Z2083 57),Z2792⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,(R (R Z4126 u51 51) u115 115),Z1003,Z1003⟩,(R u94 Z1628 94),Z2337⟩,⟨⟨Z510,Z3388,Z510,Z510⟩,Z1170,(R (R Z1823 u44 44) u164 164),Z2479⟩,⟨⟨(R u6 Z644 6),Z3754,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1384,(R u7 Z1974 7),Z2704⟩,⟨⟨(R u1 Z811 1),Z4062,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u94 Z1525 94),(R (R Z2167 u105 105) u122 122),Z2815⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3247,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1045,Z4142,Z1045,Z1045⟩,(R u65 Z1679 65),Z2387⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3470,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1204,Z1846,Z2547⟩,⟨⟨(R u7 Z700 7),Z3868,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1404,Z2011,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z875,Z4078,Z875,Z875⟩,Z1543,Z2250,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3306,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z4158,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,Z1721,Z2412⟩,⟨⟨Z574,Z3546,Z574,Z574⟩,Z1277,Z1881,(R Z2590 u113 113)⟩,⟨⟨Z739,Z4030,Z739,Z739⟩,Z1423,Z2045,Z2768⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z4094,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1565,Z2268,Z2896⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u123 (R u121 Z3038 121) 123),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z984,Z4114,Z984,Z984⟩,(R (R (R Z1610 u30 30) u64 64) u160 160),(R (R Z2324 u105 105) u110 110)⟩,⟨⟨Z484,Z3352,Z484,Z484⟩,(R u71 Z1144 71),(R (R Z1772 u3 3) u51 51),Z2444⟩,⟨⟨Z618,Z3663,Z618,Z618⟩,(R u123 Z1357 123),(R u70 Z1938 70),Z2690⟩,⟨⟨(R Z786 u72 72),Z4050,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u94 Z1510 94),Z2124,Z2797⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,Z4130,Z1013,Z1013⟩,(R u1 Z1644 1),Z2342⟩,⟨⟨(R Z521 u67 67),Z3415,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1181,Z1830,(R Z2483 u110 110)⟩,⟨⟨(R u70 Z661 70),Z3769,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1388,(R Z1979 u167 167),Z2713⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4066,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u94 Z1530 94),Z2183,(R Z2832 u51 51)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R Z3261 u125 125),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1054 u69 69),Z4146,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1696,Z2392⟩,⟨⟨Z555,Z3489,Z555,Z555⟩,(R Z1213 u72 72),Z1850,Z2557⟩,⟨⟨(R u7 Z706 7),Z4018,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1409,Z2017,Z2755⟩,⟨⟨Z882,Z4082,Z882,Z882⟩,Z1547,Z2254,Z2869⟩⟩,⟨⟨⟨Z453,Z3310,Z453,Z453⟩,⟨(R u70 Z1099 70),Z4162,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1727,Z2416⟩,⟨⟨Z578,Z3585,Z578,Z578⟩,(R (R Z1293 u58 58) u154 154),Z1889,Z2658⟩,⟨⟨Z749,Z4034,Z749,Z749⟩,Z1428,Z2054,Z2777⟩,⟨⟨Z929,Z4098,Z929,Z929⟩,Z1570,Z2273,Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2909,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R (R Z950 u67 67) u115 115),Z4103,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1578,Z2280⟩,⟨⟨Z463,Z3316,Z463,Z463⟩,⟨(R u7 Z1113 7),Z4167,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1741 u66 66),Z2422⟩,⟨⟨Z596,Z3613,Z596,Z596⟩,(R u94 Z1312 94),(R Z1901 u69 69),Z2663⟩,⟨⟨(R Z760 u8 8),Z4039,(R Z760 u8 8),(R Z760 u8 8)⟩,(R (R (R Z1451 u30 30) u61 61) u157 157),(R u57 Z2070 57),Z2784⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u123 Z3084 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z995,Z4119,Z995,Z995⟩,(R u94 Z1617 94),Z2330⟩,⟨⟨(R Z496 u3 3),Z3376,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u71 Z1153 71),(R (R Z1796 u67 67) u115 115),Z2466⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1377,(R Z1952 u110 110),(R Z2695 u115 115)⟩,⟨⟨(R u1 Z795 1),Z4055,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u94 Z1516 94),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2804⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,Z4135,Z1032,Z1032⟩,(R u1 Z1655 1),Z2351⟩,⟨⟨Z527,Z3425,Z527,Z527⟩,Z1190,Z1836,(R u57 Z2493 57)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3818,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,Z1393,(R u71 Z1997 71),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z858,(R (R Z4071 u51 51) u115 115),Z858,Z858⟩,Z1535,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2841⟩⟩,⟨⟨⟨Z431,Z3299,Z431,Z431⟩,⟨(R u6 Z1067 6),Z4151,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1705,Z2398⟩,⟨⟨Z564,Z3505,Z564,Z564⟩,(R u57 Z1226 57),Z1866,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z723 71),Z4023,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1416,Z2028,Z2760⟩,⟨⟨(R Z894 u66 66),Z4087,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1555,Z2261,Z2886⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z2927 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z973 u148 148),(R (R Z4107 u51 51) u115 115),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1583,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R Z472 u66 66),Z3320,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u7 Z1124 7),(R Z1745 u66 66),Z2431⟩,⟨⟨(R Z604 u5 5),Z3637,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1328,(R u6 Z1918 6),Z2667⟩,⟨⟨Z771,Z4043,Z771,Z771⟩,(R u94 Z1456 94),(R u57 Z2078 57),Z2788⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3104 u122 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z4123,Z1000,Z1000⟩,Z1623,Z2334⟩,⟨⟨Z504,Z3384,Z504,Z504⟩,Z1163,Z1800,Z2470⟩,⟨⟨(R u6 Z635 6),Z3746,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1381,(R u7 Z1968 7),Z2700⟩,⟨⟨(R u1 Z804 1),Z4059,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u94 Z1520 94),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2809⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u123 Z3243 123),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1039,Z4139,Z1039,Z1039⟩,(R Z1661 u161 161),Z2384⟩,⟨⟨Z538,Z3445,Z538,Z538⟩,Z1198,Z1840,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z694 7),Z3825,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1400,(R u71 Z2003 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z868 u2 2),Z4075,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1539,(R u123 Z2215 123),(R Z2854 u115 115)⟩⟩,⟨⟨⟨Z440,Z3303,Z440,Z440⟩,⟨(R (R Z1079 u30 30) u150 150),(R (R Z4155 u51 51) u115 115),(R (R Z1079 u30 30) u150 150),(R (R Z1079 u30 30) u150 150)⟩,(R Z1716 u2 2),Z2409⟩,⟨⟨Z569,Z3522,Z569,Z569⟩,(R u57 Z1234 57),(R Z1876 u5 5),Z2586⟩,⟨⟨(R u71 Z730 71),Z4027,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1420,Z2038,Z2765⟩,⟨⟨Z900,Z4091,Z900,Z900⟩,Z1562,Z2265,Z2890⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u123 (R u121 Z3028 121) 123),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z978,Z4111,Z978,Z978⟩,Z1587,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z478,Z3327,Z478,Z478⟩,(R u7 Z1130 7),Z1757,Z2435⟩,⟨⟨Z612,Z3645,Z612,Z612⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1924 6),Z2687⟩,⟨⟨Z778,Z4047,Z778,Z778⟩,(R (R Z1480 u89 89) u125 125),Z2086,Z2793⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z4127,Z1004,Z1004⟩,(R u94 Z1629 94),Z2339⟩,⟨⟨Z512,Z3390,Z512,Z512⟩,Z1172,(R (R Z1824 u44 44) u164 164),Z2480⟩,⟨⟨(R u6 Z648 6),Z3756,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1385,(R u7 Z1976 7),Z2707⟩,⟨⟨(R u65 Z821 65),Z4063,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u94 Z1526 94),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2820⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u123 Z3254 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z4143,Z1048,Z1048⟩,(R (R Z1687 u105 105) u113 113),Z2388⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3472,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1207,Z1847,Z2548⟩,⟨⟨(R u7 Z701 7),Z4015,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1406,Z2013,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z876,Z4079,Z876,Z876⟩,Z1544,Z2251,Z2859⟩⟩,⟨⟨⟨Z448,Z3307,Z448,Z448⟩,⟨(R u70 Z1093 70),Z4159,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1722,Z2413⟩,⟨⟨Z575,Z3550,Z575,Z575⟩,Z1283,Z1883,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z742,Z4031,Z742,Z742⟩,Z1424,Z2048,Z2770⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z4095,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1566,Z2269,Z2897⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u123 (R u121 Z3041 121) 123),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z986,Z4115,Z986,Z986⟩,(R (R Z1612 u64 64) u160 160),(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z487,Z3353,Z487,Z487⟩,(R u71 Z1146 71),Z1773,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z619,Z3670,Z619,Z619⟩,(R u123 Z1368 123),(R u70 Z1941 70),Z2691⟩,⟨⟨(R Z787 u72 72),Z4051,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u94 Z1511 94),Z2126,Z2800⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3211,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z4131,Z1019,Z1019⟩,(R u1 Z1647 1),Z2343⟩,⟨⟨(R Z522 u67 67),Z3417,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1184 u8 8),Z1831,(R Z2484 u110 110)⟩,⟨⟨(R u70 Z664 70),Z3773,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,(R u71 Z1988 71),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z845,Z4067,Z845,Z845⟩,(R u94 Z1531 94),Z2185,Z2834⟩⟩,⟨⟨⟨Z421,Z3292,Z421,Z421⟩,⟨(R Z1055 u69 69),(R (R Z4147 u51 51) u115 115),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1698,Z2393⟩,⟨⟨Z556,Z3491,Z556,Z556⟩,(R Z1215 u72 72),Z1851,Z2560⟩,⟨⟨(R Z709 u143 143),Z4019,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1412,Z2019,Z2756⟩,⟨⟨Z884,Z4083,Z884,Z884⟩,Z1549,Z2255,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨Z454,Z3311,Z454,Z454⟩,⟨(R u94 (R u70 Z1100 70) 94),Z4163,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,Z1730,Z2418⟩,⟨⟨Z579,Z3586,Z579,Z579⟩,(R (R (R Z1294 u30 30) u58 58) u154 154),Z1890,Z2659⟩,⟨⟨Z751,Z4035,Z751,Z751⟩,Z1440,(R Z2059 u72 72),Z2780⟩,⟨⟨Z935,Z4099,Z935,Z935⟩,Z1571,Z2274,Z2904⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
