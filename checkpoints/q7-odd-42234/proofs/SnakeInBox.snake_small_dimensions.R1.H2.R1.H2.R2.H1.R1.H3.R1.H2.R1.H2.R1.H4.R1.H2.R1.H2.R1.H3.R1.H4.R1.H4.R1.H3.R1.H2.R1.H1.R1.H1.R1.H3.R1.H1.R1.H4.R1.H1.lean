import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2477650 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 140203907735759) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 3375473) (lf 55528357437477) (lf 55528357437477)) (node (lf 11584834534455804051498) (lf 138553766936676) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 122609976533143)) (node (node (lf 1302673) (lf 2089151) (lf 1302673) (lf 1302673)) (node (lf 101716168335525) (lf 16107217008) (lf 101716168335525) (lf 101716168335525)) (lf 96114251522628260181950494) (lf 1135028616763637916)) (node (node (lf 100615985504407) (lf 3522845) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702699) (lf 15704662122) (lf 11879702699) (lf 11879702699)) (lf 125907840311491) (lf 13208364209916567371814)) (node (node (lf 12684894365) (lf 3178821) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579116744491030) (lf 136351656640566) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906480331) (lf 13355938164155175485482))) (node (node (node (lf 1597603) (lf 16175194349) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 3449251) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570860061) (lf 139654889193596) (lf 68723570860061) (lf 68723570860061)) (lf 8120868937)) (node (node (lf 1319057) (lf 139654890127552) (lf 1319057) (lf 1319057)) (node (lf 58827831877675) (lf 12482723847) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588483047582) (lf 140202699579599)) (node (node (lf 84626873552489231146975240) (lf 3424553) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 62126769446959) (lf 117657945423896) (lf 62126769446959) (lf 62126769446959)) (lf 98531217821732469624815622) (lf 57731273498697)) (node (node (lf 6375858207) (lf 3178833) (lf 6375858207) (lf 6375858207)) (node (lf 35737953558553) (lf 116561118134336) (lf 35737953558553) (lf 35737953558553)) (lf 7449731143) (lf 68727060930637))) (node (node (node (lf 1368199) (lf 2072795) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 3441023) (lf 127004935774371) (lf 127004935774371)) (lf 139100906021021) (lf 50033349713947)) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 3020251173) (lf 16107233392) (lf 3020251173) (lf 3020251173)) (lf 12953559225) (lf 6913040483)) (node (node (lf 50031738740763) (lf 3391797) (lf 50031738740763) (lf 50031738740763)) (node (lf 8855301943827497320592) (lf 119858042454056) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 99135754491495030974873608) (lf 62129453998121)) (node (node (lf 2214846489) (lf 3375457) (lf 2214846489) (lf 2214846489)) (node (lf 94300641436780481642561560) (lf 16107044936) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 62127843418185) (lf 139104396091597))) (node (node (node (lf 9887797121271134814212) (lf 1711436585126035516) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 12885426181) (lf 22542605918217) (lf 22542605918217)) (lf 69823350956091) (lf 68725718605853)) (node (node (lf 99516339658901) (lf 3522835) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906250925) (lf 12483436602) (lf 15906250925) (lf 15906250925)) (lf 13624729795) (lf 13134550210374361710628)) (node (node (lf 2214830107) (lf 3309885) (lf 2214830107) (lf 2214830107)) (node (lf 11363464594523139899412) (lf 126455917625396) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 981897982156300482) (lf 1117024664621465768)) (node (node (lf 2886000675) (lf 3457383) (lf 2886000675) (lf 2886000675)) (node (lf 136901614280857) (lf 128657222615126) (lf 136901614280857) (lf 136901614280857)) (lf 5704933397) (lf 69826572574799)))) (node (node (node (node (lf 286739) (lf 140203773452495) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 3482023) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11584834533905444192282) (lf 136354877866086) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 122060220711062)) (node (node (lf 1433735) (lf 17114833145) (lf 1433735) (lf 1433735)) (node (lf 128104447402121) (lf 16912523388) (lf 128104447402121) (lf 128104447402121)) (lf 106115691372719) (lf 6376087631)) (node (node (lf 118208171532435) (lf 3359011) (lf 118208171532435) (lf 118208171532435)) (node (lf 11745452199) (lf 16644186232) (lf 11745452199) (lf 11745452199)) (lf 1026932878448541828) (lf 131407277777095)) (node (node (lf 14832607389) (lf 3211591) (lf 14832607389) (lf 14832607389)) (node (lf 105015642742935) (lf 12482838586) (lf 105015642742935) (lf 105015642742935)) (lf 14832738501) (lf 62129722712165))) (node (node (node (lf 303109) (lf 16175145137) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 3187075) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 68723839311917) (lf 991257)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 10994736874783114616866) (lf 14227767303) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356162593) (lf 1144036915530088606)) (node (node (lf 6789122479188201341064) (lf 3195179) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62126769446953) (lf 128653061865496) (lf 62126769446953) (lf 62126769446953)) (lf 127008023109831) (lf 62129454243881)) (node (node (lf 14966595743) (lf 3277139) (lf 14966595743) (lf 14966595743)) (node (lf 66524279136281) (lf 126456722931776) (lf 66524279136281) (lf 66524279136281)) (lf 14027448519) (lf 110016382146554406048989228))) (node (node (node (lf 79791760533807327459983364) (lf 2089147) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059360931) (lf 57349) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472877) (lf 12765561280206010400794)) (node (node (lf 46731190509587) (lf 3178765) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094042157) (lf 16912539772) (lf 4094042157) (lf 4094042157)) (lf 1597507) (lf 7181492323)) (node (node (lf 87421711769747) (lf 3359031) (lf 87421711769747) (lf 87421711769747)) (node (lf 3557187603) (lf 131952670539816) (lf 3557187603) (lf 3557187603)) (lf 58829040083011) (lf 132506789404901)) (node (node (lf 4362346525) (lf 3514795) (lf 4362346525) (lf 4362346525)) (node (lf 136901614297269) (lf 117661971955796) (lf 136901614297269) (lf 136901614297269)) (lf 114912791199888) (lf 9298240007368016167116))) (node (node (node (lf 1417373) (lf 16980484317) (lf 1417373) (lf 1417373)) (node (lf 57728185999399) (lf 14227767301) (lf 57728185999399) (lf 57728185999399)) (lf 69823350956079) (lf 8389369933)) (node (node (lf 6641530511650192507012) (lf 3277077) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8707709976289488486564) (lf 1187912) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530236715075) (lf 130307766132901)) (node (node (lf 2214830101) (lf 3326271) (lf 2214830101) (lf 2214830101)) (node (lf 103366442524836) (lf 138550545711156) (lf 103366442524836) (lf 103366442524836)) (lf 5436448843) (lf 61030211084331)) (node (node (lf 87650737709102135901454371) (lf 3228009) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 136901614182553) (lf 139652339056726) (lf 136901614182553) (lf 136901614182553)) (lf 12544200348022960848916) (lf 61030076833839)))) (node (node (node (node (lf 1204357) (lf 62129856946225) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 3391859) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738222026805) (lf 136355146301546) (lf 35738222026805) (lf 35738222026805)) (lf 712777)) (node (node (lf 1695919) (lf 17114800321) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 1187847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117023) (lf 8523604047)) (node (node (lf 7895918115861830975622) (lf 3309861) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452263) (lf 17046839422) (lf 16040452263) (lf 16040452263)) (lf 1630279) (lf 130857454854342)) (node (node (lf 2214846487) (lf 3162443) (lf 2214846487) (lf 2214846487)) (node (lf 855785096552431766) (lf 125356808634426) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436465227) (lf 68726792478821))) (node (node (node (lf 1351813) (lf 679987) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 3416479) (lf 56628003282983) (lf 56628003282983)) (lf 95507501207548606221221916) (lf 52233044189259)) (node (node (lf 1812127763) (lf 3260675) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 14630469639) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238511067168) (lf 6376104017)) (node (node (lf 828750302635278472) (lf 3457325) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751783085) (lf 139648178307096) (lf 106114751783085) (lf 106114751783085)) (lf 44535120453701) (lf 66528037642341)) (node (node (lf 12819095703) (lf 3178841) (lf 12819095703) (lf 12819095703)) (node (lf 31339638497305) (lf 138551351017536) (lf 31339638497305) (lf 31339638497305)) (lf 16040714443) (lf 132507057873101))) (node (node (node (lf 237585) (lf 1144052859522465978) (lf 237585) (lf 237585)) (node (lf 6715398561535624495238) (lf 10200743941) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7084401006900703232156) (lf 999920078253801626)) (node (node (lf 46732801187861) (lf 3293453) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315365933) (lf 10201735192) (lf 7315365933) (lf 7315365933)) (lf 6644342851) (lf 7181459491)) (node (node (lf 120407060603027) (lf 3522871) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840803) (lf 100067638165556) (lf 3959840803) (lf 3959840803)) (lf 12175256455500821782594) (lf 132506789404841)) (node (node (lf 106113677893785) (lf 3375461) (lf 106113677893785) (lf 106113677893785)) (node (lf 101717107875993) (lf 128657088397396) (lf 101717107875993) (lf 101717107875993)) (lf 5704933395) (lf 1957999))) (node (node (node (lf 253969) (lf 210015244632158) (lf 253969) (lf 253969)) (node (lf 57728185999397) (lf 14630469637) (lf 57728185999397) (lf 57728185999397)) (lf 69823216705591) (lf 105181121517887267174711324)) (node (node (lf 30238247673875) (lf 3227927) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228259887) (lf 14362484822) (lf 4228259887) (lf 4228259887)) (lf 55530505183301) (lf 127558718357668)) (node (node (lf 6241361941) (lf 3440961) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163456660) (lf 12214403126) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315529805) (lf 61030076801099)) (node (node (lf 93469629776035) (lf 3195245) (lf 93469629776035) (lf 93469629776035)) (node (lf 1531963) (lf 131956025983066) (lf 1531963) (lf 1531963)) (lf 14295793812) (lf 69826438291503)))) (node (node (node (node (lf 1335431) (lf 111225344864161882050265136) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 3252619) (lf 99517413531813) (lf 99517413531813)) (node (lf 33539064504365) (lf 138554572243056) (lf 33539064504365) (lf 33539064504365)) (lf 5839069209)) (node (node (lf 270353) (lf 16980517057) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 11275395112) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833759) (lf 69825364451359)) (node (node (lf 18143619768341) (lf 3309863) (lf 18143619768341) (lf 18143619768341)) (node (lf 26941189365801) (lf 102264782405656) (lf 26941189365801) (lf 26941189365801)) (lf 56630687899719) (lf 130857387475110)) (node (node (lf 4228112411) (lf 3391821) (lf 4228112411) (lf 4228112411)) (node (lf 31339772813353) (lf 136351925076026) (lf 31339772813353) (lf 31339772813353)) (lf 5302214727) (lf 68726792478765))) (node (node (node (lf 319495) (lf 16712016057) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 3539325) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557187741) (lf 51133398212635)) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 1053944578930204834) (lf 15435874311) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12953575613) (lf 761937)) (node (node (lf 50029859676187) (lf 3244337) (lf 50029859676187) (lf 50029859676187)) (node (lf 106114751766697) (lf 105564391079976) (lf 106114751766697) (lf 106114751766697)) (lf 7047028807) (lf 66527500738601)) (node (node (lf 1318945) (lf 3440987) (lf 1318945) (lf 1318945)) (node (lf 66524816023593) (lf 14630469704) (lf 66524816023593) (lf 66524816023593)) (lf 1712209) (lf 130307900350637))) (node (node (node (lf 368645) (lf 208915598770236) (lf 368645) (lf 368645)) (node (lf 8486322024707295297670) (lf 12080685108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1564735) (lf 8389369947)) (node (node (lf 117108257235091) (lf 3244303) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992683) (lf 12080783412) (lf 12684992683) (lf 12684992683)) (lf 6644392003) (lf 59930162520101)) (node (node (lf 120409073901723) (lf 3391803) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339638464533) (lf 116560312827956) (lf 31339638464533) (lf 31339638464533)) (lf 129206509478091) (lf 136904835899561)) (node (node (lf 2617548835) (lf 3539301) (lf 2617548835) (lf 2617548835)) (node (lf 106115288703129) (lf 139652204838996) (lf 106115288703129) (lf 106115288703129)) (lf 6107586627) (lf 62129856929839))) (node (node (node (lf 385055) (lf 1720444884026638398) (lf 385055) (lf 385055)) (node (lf 89464347826474012186542088) (lf 15435874309) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823216672799) (lf 139103053766861)) (node (node (lf 84023517438318590189256710) (lf 3195163) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449468971) (lf 15302008932) (lf 7449468971) (lf 7449468971)) (lf 97926681079912863791333380) (lf 61029942616103)) (node (node (lf 10537361557) (lf 3547567) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835947558) (lf 125356540198966) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 100344827939109294114947140) (lf 13355938164705535475786)) (node (node (lf 55528088969251) (lf 3211631) (lf 55528088969251) (lf 55528088969251)) (node (lf 33539064422427) (lf 126459138850916) (lf 33539064422427) (lf 33539064422427)) (lf 6376054855) (lf 132507192090831))))) (node (node (node (node (node (lf 155655) (lf 140203907735727) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 3408241) (lf 55528894308389) (lf 55528894308389)) (node (lf 11584834534455804051482) (lf 139653278580836) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14899929286)) (node (node (lf 1433745) (lf 17114587327) (lf 1433745) (lf 1433745)) (node (lf 128104447402149) (lf 16643981317) (lf 128104447402149) (lf 128104447402149)) (lf 106115691405495) (lf 1135028616360984732)) (node (node (lf 118208171548823) (lf 3178785) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702695) (lf 16107044881) (lf 11879702695) (lf 11879702695)) (lf 125908377182403) (lf 13208337187768711561254)) (node (node (lf 14832378013) (lf 3195205) (lf 14832378013) (lf 14832378013)) (node (lf 105015777091751) (lf 138550679928886) (lf 105015777091751) (lf 105015777091751)) (lf 14027432133) (lf 15906726059))) (node (node (node (lf 873787397950718084) (lf 16175194289) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 3473785) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738221977645) (lf 5704851481)) (node (node (lf 1450129) (lf 139654621692096) (lf 1450129) (lf 1450129)) (node (lf 58827831894059) (lf 12885426183) (lf 58827831894059) (lf 58827831894059)) (lf 9371806279240076607646) (lf 140202699579551)) (node (node (lf 88520954929301) (lf 3457321) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416605737) (lf 119856968712216) (lf 35737416605737) (lf 35737416605737)) (lf 118211393151171) (lf 57731273498665)) (node (node (lf 10805829787) (lf 3211601) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023607) (lf 117660629778496) (lf 66524816023607) (lf 66524816023607)) (lf 7449862223) (lf 68727060930605))) (node (node (node (lf 1630343) (lf 2072763) (lf 1630343) (lf 1630343)) (node (lf 100617059377319) (lf 3473791) (lf 100617059377319) (lf 100617059377319)) (lf 106115557138605) (lf 12765570287955625001034)) (node (node (lf 15944596496403) (lf 3211529) (lf 15944596496403) (lf 15944596496403)) (node (lf 4094009387) (lf 16643981319) (lf 4094009387) (lf 4094009387)) (lf 12953559217) (lf 7181475939)) (node (node (lf 50031738707987) (lf 3424565) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691421747) (lf 125355600674856) (lf 3691421747) (lf 3691421747)) (lf 1663051) (lf 66527500509225)) (node (node (lf 4362346527) (lf 3408225) (lf 4362346527) (lf 4362346527)) (node (lf 106115288719541) (lf 16643981384) (lf 106115288719541) (lf 106115288719541)) (lf 7583965261) (lf 139104396091565))) (node (node (node (lf 1286289) (lf 2072813) (lf 1286289) (lf 1286289)) (node (lf 57727112241189) (lf 12885991488) (lf 57727112241189) (lf 57727112241189)) (lf 35738356211759) (lf 6241820749)) (node (node (lf 117108525703317) (lf 3178773) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992677) (lf 12885426193) (lf 12684992677) (lf 12684992677)) (lf 111063963566275) (lf 13134568224772871192612)) (node (node (lf 1946378261) (lf 3162431) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608667668) (lf 128654940913716) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053955576194228418) (lf 1117024664621449384)) (node (node (lf 3422871587) (lf 3539303) (lf 3422871587) (lf 3422871587)) (node (lf 106115288604825) (lf 131955757547606) (lf 106115288604825) (lf 106115288604825)) (lf 51132995624981) (lf 69826572574767)))) (node (node (node (node (lf 548883) (lf 140203773452463) (lf 548883) (lf 548883)) (node (lf 88255274414891845003001860) (lf 3506545) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685107371) (lf 138553901154406) (lf 12685107371) (lf 12685107371)) (lf 712789)) (node (node (lf 1695879) (lf 17114833137) (lf 1695879) (lf 1695879)) (node (lf 128105521160357) (lf 17046683653) (lf 128105521160357) (lf 128105521160357)) (lf 106115691372703) (lf 8523604059)) (node (node (lf 118209782145171) (lf 3457315) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226795) (lf 16912449553) (lf 12819226795) (lf 12819226795)) (lf 1026937276495052932) (lf 131407277777063)) (node (node (lf 8117414157133615939732) (lf 3227975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 104465954168998) (lf 116560715481146) (lf 104465954168998) (lf 104465954168998)) (lf 15906480325) (lf 68727060930667))) (node (node (node (lf 565253) (lf 8892402629997261095088) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 3219847) (lf 1368103) (lf 1368103)) (lf 68723839311901) (lf 8120770585)) (node (node (lf 1812111379) (lf 3195139) (lf 1812111379) (lf 1812111379)) (node (lf 10994736881380318609451) (lf 14228185172) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11806208975238779568176) (lf 1144036915530023070)) (node (node (lf 720660063086346376) (lf 3244331) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 91880723694654925561987088) (lf 131951596797976) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 963883583311200390) (lf 66527500755017)) (node (node (lf 10671579287) (lf 3342675) (lf 10671579287) (lf 10671579287)) (node (lf 35737953542185) (lf 128655746220096) (lf 35737953542185) (lf 35737953542185)) (lf 14966989007) (lf 110016824881924623630434348))) (node (node (node (lf 6198790635083801870468) (lf 1925339) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427555) (lf 139269) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472861) (lf 12765570287405265141786)) (node (node (lf 46732801122323) (lf 3195149) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315267629) (lf 17046683655) (lf 7315267629) (lf 7315267629)) (lf 4765294659) (lf 6913024067)) (node (node (lf 102815008792731) (lf 3408183) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959873587) (lf 136350717116456) (lf 3959873587) (lf 3959873587)) (lf 58829979623499) (lf 136904835916005)) (node (node (lf 4362346521) (lf 3228003) (lf 4362346521) (lf 4362346521)) (node (lf 106115288719529) (lf 119860995244116) (lf 106115288719529) (lf 106115288719529)) (lf 5839167571) (lf 9298240007368016167084))) (node (node (node (lf 1679517) (lf 16980353213) (lf 1679517) (lf 1679517)) (node (lf 31339370061861) (lf 14228168788) (lf 31339370061861) (lf 31339370061861)) (lf 69823350956063) (lf 8389369885)) (node (node (lf 7822122132367603810436) (lf 3293461) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433647) (lf 14227767313) (lf 1433647) (lf 1433647)) (lf 46734412128323) (lf 128108474179749)) (node (node (lf 4093911069) (lf 3350935) (lf 4093911069) (lf 4093911069)) (node (lf 103366442524820) (lf 139650057355316) (lf 103366442524820) (lf 103366442524820)) (lf 5167996997) (lf 59930565173323)) (node (node (lf 11208532131) (lf 3359083) (lf 11208532131) (lf 11208532131)) (node (lf 7084382990303170461848) (lf 125358956118106) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 121510330671253) (lf 69826438324303)))) (node (node (node (node (lf 1335429) (lf 62129856913489) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 3424627) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738222026797) (lf 138554169589866) (lf 35738222026797) (lf 35738222026797)) (lf 991319)) (node (node (lf 927837191354318982) (lf 17114734785) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123428) (lf 1187975) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 105015911309487) (lf 8523603999)) (node (node (lf 7896026205551489900678) (lf 3162407) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040583343) (lf 92369177608216) (lf 16040583343) (lf 16040583343)) (lf 43435608825923) (lf 130857454854310)) (node (node (lf 4228128799) (lf 3195211) (lf 4228128799) (lf 4228128799)) (node (lf 104465886920854) (lf 126456320278586) (lf 104465886920854) (lf 104465886920854)) (lf 5436465223) (lf 59930565189709))) (node (node (node (lf 1613957) (lf 203416228479026) (lf 1613957) (lf 1613957)) (node (lf 56628540153895) (lf 3441021) (lf 56628540153895) (lf 56628540153895)) (lf 95509714830349899919622172) (lf 52233044189211)) (node (node (lf 5570224147) (lf 3293443) (lf 5570224147) (lf 5570224147)) (node (lf 837765199746654370) (lf 14630838362) (lf 837765199746654370) (lf 837765199746654370)) (lf 11806208974138999439392) (lf 6376103969)) (node (node (lf 828750302635262088) (lf 3522861) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106114751783081) (lf 98967321215016) (lf 106114751783081) (lf 106114751783081)) (lf 4899528773) (lf 62129454227529)) (node (node (lf 14966579351) (lf 3277145) (lf 14966579351) (lf 14966579351)) (node (lf 66524279119913) (lf 139650862661696) (lf 66524279119913) (lf 66524279119913)) (lf 14966972615) (lf 132507057873069))) (node (node (node (lf 368657) (lf 2072701) (lf 368657) (lf 368657)) (node (lf 8486285992611741450374) (lf 11274616837) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298023808194401632412) (lf 1810525)) (node (node (lf 83418980732527781374738436) (lf 3326221) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 90673421238059478307651620) (lf 11274616849) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5033746499) (lf 106993846205060452603936802)) (node (node (lf 120409073885339) (lf 3178809) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959840787) (lf 102266661453876) (lf 3959840787) (lf 3959840787)) (lf 12175328513094859710530) (lf 136904835915945)) (node (node (lf 725166411895472272) (lf 3391845) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 136901614297257) (lf 131955623329876) (lf 136901614297257) (lf 136901614297257)) (lf 6107619411) (lf 62129856929895))) (node (node (node (lf 385041) (lf 210015244632126) (lf 385041) (lf 385041)) (node (lf 89462576903014139050622984) (lf 14630821978) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823216705583) (lf 121510733455565)) (node (node (lf 30238650343447) (lf 3424537) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449485359) (lf 14630469649) (lf 7449485359) (lf 7449485359)) (lf 55531042054213) (lf 129757741613220)) (node (node (lf 6241624093) (lf 3473729) (lf 6241624093) (lf 6241624093)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (lf 6241755205) (lf 61030076801067)) (node (node (lf 1351717) (lf 3244397) (lf 1351717) (lf 1351717)) (node (lf 34638710399019) (lf 136354072559706) (lf 34638710399019) (lf 34638710399019)) (lf 120960574849172) (lf 110620845065368920025317422)))) (node (node (node (node (lf 1597575) (lf 13577312605488510795824) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 3375481) (lf 125905692598437) (lf 125905692598437)) (node (lf 33539064504349) (lf 139654083887216) (lf 33539064504349) (lf 33539064504349)) (lf 696393)) (node (node (lf 401425) (lf 16712081601) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 12080021511) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588751548590) (lf 69825364418591)) (node (node (lf 1677910037) (lf 3326247) (lf 1677910037) (lf 1677910037)) (node (lf 62125695688749) (lf 105563317338136) (lf 62125695688749) (lf 62125695688749)) (lf 56630687883331) (lf 1908841)) (node (node (lf 6375596059) (lf 3457357) (lf 6375596059) (lf 6375596059)) (node (lf 31339772813337) (lf 138550948364346) (lf 31339772813337) (lf 31339772813337)) (lf 6375989323) (lf 68727060930661))) (node (node (node (lf 581639) (lf 16712007864) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 3359103) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 103916399665325) (lf 52232909905995)) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064422562) (lf 15436144742) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12953575609) (lf 761889)) (node (node (lf 50029725442067) (lf 3260721) (lf 50029725442067) (lf 50029725442067)) (node (lf 132504104607913) (lf 11274879016) (lf 132504104607913) (lf 132504104607913)) (lf 5436416069) (lf 57731139051561)) (node (node (lf 35736342749213) (lf 3490139) (lf 35736342749213) (lf 35736342749213)) (node (lf 66524816023577) (lf 15301640264) (lf 66524816023577) (lf 66524816023577)) (lf 5436465229) (lf 139104396091621))) (node (node (node (lf 368669) (lf 208915598639164) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 12214255621) (lf 1384489) (lf 1384489)) (lf 35738356244535) (lf 6241869853)) (node (node (lf 99516339626131) (lf 3260687) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218155) (lf 12214255633) (lf 15906218155) (lf 15906218155)) (lf 97322144410151951708749891) (lf 59930162274341)) (node (node (lf 837756402579759250) (lf 3440955) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782372) (lf 117659824472116) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410282221763) (lf 136905372803241)) (node (node (lf 2885984291) (lf 3359079) (lf 2885984291) (lf 2885984291)) (node (lf 136902151184565) (lf 119861129461846) (lf 136902151184565) (lf 136902151184565)) (lf 6107586579) (lf 69826572574823))) (node (node (node (lf 647199) (lf 1720444884026638398) (lf 647199) (lf 647199)) (node (lf 89464347826477860678582280) (lf 15436128358) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96111964126363120197550110) (lf 139103053766813)) (node (node (lf 84023517546408279781031942) (lf 3244315) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228243495) (lf 15435874321) (lf 4228243495) (lf 4228243495)) (lf 97926681115941660810297348) (lf 61029808365607)) (node (node (lf 12684861595) (lf 3424579) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835947542) (lf 126456051843126) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027432139) (lf 13355938164705535475754)) (node (node (lf 29140078338083) (lf 3285391) (lf 29140078338083) (lf 29140078338083)) (node (lf 34638576115755) (lf 128658162139236) (lf 34638576115755) (lf 34638576115755)) (lf 5839052823) (lf 140203907735783))))) (node (node (node (node (node (lf 286727) (lf 131407411994831) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 3441009) (lf 55528894341157) (lf 55528894341157)) (node (lf 11584834534455803985946) (lf 128658296356966) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14899929238)) (node (node (lf 1695889) (lf 17114718431) (lf 1695889) (lf 1695889)) (node (lf 101716705222823) (lf 16644087928) (lf 101716705222823) (lf 101716705222823)) (lf 106115691405487) (lf 1826911)) (node (node (lf 118209782161559) (lf 3211553) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819243183) (lf 16107315312) (lf 12819243183) (lf 12819243183)) (lf 125908377247941) (lf 13208364209916567142438)) (node (node (lf 12684861589) (lf 3227973) (lf 12684861589) (lf 12684861589)) (node (lf 105015777091735) (lf 139650191573046) (lf 105015777091735) (lf 105015777091735)) (lf 14832771277) (lf 1071986469458493610))) (node (node (node (lf 73733) (lf 16175177961) (lf 73733) (lf 73733)) (node (lf 8412526037914533249156) (lf 3506553) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738221977629) (lf 991305)) (node (node (lf 1712273) (lf 138555110064320) (lf 1712273) (lf 1712273)) (node (lf 58827831861283) (lf 589831) (lf 58827831861283) (lf 58827831861283)) (lf 1581121) (lf 1144036915530088654)) (node (node (lf 84122774184073) (lf 3522857) (lf 84122774184073) (lf 84122774184073)) (node (lf 62125695672361) (lf 125354526933016) (lf 62125695672361) (lf 62125695672361)) (lf 127007486173379) (lf 66528037642343)) (node (node (lf 10805829783) (lf 3342673) (lf 10805829783) (lf 10805829783)) (node (lf 31339772715033) (lf 119859653066816) (lf 31339772715033) (lf 31339772715033)) (lf 100949364644900102929465414) (lf 68726792429645))) (node (node (node (lf 1122313) (lf 2089195) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 3506559) (lf 127005338443943) (lf 127005338443943)) (lf 106115557138589) (lf 12765570287955625000986)) (node (node (lf 29138736029715) (lf 3227913) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234859) (lf 16644104312) (lf 7315234859) (lf 7315234859)) (lf 12953559201) (lf 6778806339)) (node (node (lf 10404224882845128286226) (lf 3473717) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959857203) (lf 126455112319016) (lf 3959857203) (lf 3959857203)) (lf 43435877294147) (lf 108807751456828358694338600)) (node (node (lf 35736342732825) (lf 3473761) (lf 35736342732825) (lf 35736342732825)) (node (lf 101717107974313) (lf 16912449608) (lf 101717107974313) (lf 101717107974313)) (lf 7583965257) (lf 139104127590605))) (node (node (node (lf 1417361) (lf 2072797) (lf 1417361) (lf 1417361)) (node (lf 31339370061863) (lf 589829) (lf 31339370061863) (lf 31339370061863)) (lf 35738356211743) (lf 8389369941)) (node (node (lf 117110136316053) (lf 3195157) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218149) (lf 12886089792) (lf 15906218149) (lf 15906218149)) (lf 1613893) (lf 13134568226422339960868)) (node (node (lf 4093878299) (lf 3277119) (lf 4093878299) (lf 4093878299)) (node (lf 101716973625493) (lf 131953475846196) (lf 101716973625493) (lf 101716973625493)) (lf 1053962173398221003) (lf 1925227)) (node (node (lf 6644097059) (lf 3178857) (lf 6644097059) (lf 6644097059)) (node (lf 136902151184553) (lf 136353804124246) (lf 136902151184553) (lf 136902151184553)) (lf 6241820741) (lf 69826438324327)))) (node (node (node (node (lf 548899) (lf 9372026984762365821102) (lf 548899) (lf 548899)) (node (lf 88255274414894044026257412) (lf 3539313) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 855787295844155546) (lf 139653412798566) (lf 855787295844155546) (lf 855787295844155546)) (lf 5839167561)) (node (node (lf 1433759) (lf 17114833089) (lf 1433759) (lf 1433759)) (node (lf 128104447385737) (lf 17046741118) (lf 128104447385737) (lf 128104447385737)) (lf 140200686117047) (lf 6376087583)) (node (node (lf 118209782210711) (lf 3178789) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452267) (lf 16912621692) (lf 16040452267) (lf 16040452267)) (lf 8412670172895966150788) (lf 128108608413863)) (node (node (lf 1302559) (lf 3342663) (lf 1302559) (lf 1302559)) (node (lf 104465954168982) (lf 117660227125306) (lf 104465954168982) (lf 104465954168982)) (lf 15906611405) (lf 62129722712141))) (node (node (node (lf 1122437) (lf 811091) (lf 1122437) (lf 1122437)) (node (lf 30239321546787) (lf 3375485) (lf 30239321546787) (lf 30239321546787)) (lf 68723570810925) (lf 12691900401952093700120)) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 96218878664867) (lf 14362001415) (lf 96218878664867) (lf 96218878664867)) (lf 11806208975238779568160) (lf 1144036915261587614)) (node (node (lf 828750302635278484) (lf 3260715) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 91882494582086001678942224) (lf 136349643374616) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1035941177349128326) (lf 66527500754985)) (node (node (lf 12819095707) (lf 3424597) (lf 12819095707) (lf 12819095707)) (node (lf 35737953542169) (lf 131954281152576) (lf 35737953542169) (lf 35737953542169)) (lf 13893198023) (lf 110016824868412175078228012))) (node (node (node (lf 684626317392527492) (lf 1925307) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875298467) (lf 1187845) (lf 127005875298467) (lf 127005875298467)) (lf 139100905971885) (lf 14967087323)) (node (node (lf 29139004497941) (lf 3244301) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009381) (lf 17046757502) (lf 4094009381) (lf 4094009381)) (lf 5033730115) (lf 6913024035)) (node (node (lf 120407194837147) (lf 3424567) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691405347) (lf 138549740404776) (lf 3691405347) (lf 3691405347)) (lf 58829979639883) (lf 128108608659625)) (node (node (lf 87045020344130017658339344) (lf 3309923) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288719513) (lf 125358553464916) (lf 106115288719513) (lf 106115288719513)) (lf 6107603027) (lf 9298240007368015970476))) (node (node (node (lf 1679533) (lf 2089087) (lf 1679533) (lf 1679533)) (node (lf 26940786647049) (lf 14362001413) (lf 26940786647049) (lf 26940786647049)) (lf 34638576148527) (lf 68725718556749)) (node (node (lf 7822230220957683957892) (lf 3162391) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719403) (lf 14228267092) (lf 3288719403) (lf 3288719403)) (lf 55530505150531) (lf 129757943210180)) (node (node (lf 6241394717) (lf 3375425) (lf 6241394717) (lf 6241394717)) (node (lf 101167217803412) (lf 102266795671606) (lf 101167217803412) (lf 101167217803412)) (lf 6241755211) (lf 59930565173291)) (node (node (lf 11476967587) (lf 3391851) (lf 11476967587) (lf 11476967587)) (node (lf 9150449853405433594024) (lf 126458467762266) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14765695172) (lf 69826438324271)))) (node (node (node (node (lf 1597573) (lf 13577312605488510992464) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 3473779) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738222026781) (lf 139653681234026) (lf 35738222026781) (lf 35738222026781)) (lf 712729)) (node (node (lf 1187857) (lf 16980582641) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 10200743943) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 105015911309471) (lf 69825364451415)) (node (node (lf 7896026205551422750854) (lf 3211559) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8781505959783715651750) (lf 98966247473176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56629748359235) (lf 127558852591782)) (node (node (lf 6375612447) (lf 3293515) (lf 6375612447) (lf 6375612447)) (node (lf 1515577) (lf 128655343566906) (lf 1515577) (lf 1515577)) (lf 6376005711) (lf 59930565189677))) (node (node (node (lf 73735) (lf 2039929) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 3473789) (lf 56628540137507) (lf 56628540137507)) (lf 106115557187765) (lf 51133398278219)) (node (node (lf 5570256915) (lf 3326211) (lf 5570256915) (lf 5570256915)) (node (lf 1053937981860438178) (lf 15301640199) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421881) (lf 778321)) (node (node (lf 1269787) (lf 3178801) (lf 1269787) (lf 1269787)) (node (lf 132503030849705) (lf 100066832859176) (lf 132503030849705) (lf 132503030849705)) (lf 40136939708425) (lf 62129454227497)) (node (node (lf 14966841503) (lf 3359067) (lf 14966841503) (lf 14966841503)) (node (lf 66524279119897) (lf 14227767368) (lf 66524279119897) (lf 66524279119897)) (lf 16040714439) (lf 139104127639781))) (node (node (node (lf 630801) (lf 68726792364093) (lf 630801) (lf 630801)) (node (lf 8486322021408760414342) (lf 11275378728) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9298010295745849426076) (lf 6241869909)) (node (node (lf 86321931657363) (lf 3162383) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 11275477032) (lf 11879686315) (lf 11879686315)) (lf 5570617411) (lf 1876069)) (node (node (lf 102815008776339) (lf 3211577) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (lf 113813212455107) (lf 136905372803301)) (node (node (lf 864779649745649808) (lf 3424613) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 136901614297241) (lf 136353669906516) (lf 136901614297241) (lf 136901614297241)) (lf 5839151171) (lf 69826572574827))) (node (node (node (lf 647185) (lf 210015244501054) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582308) (lf 15301640197) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823216705567) (lf 139103053766869)) (node (node (lf 47832447000599) (lf 3490073) (lf 47832447000599) (lf 47832447000599)) (node (lf 3154468903) (lf 14630920282) (lf 3154468903) (lf 3154468903)) (lf 55531042086981) (lf 1062977070777794724)) (node (node (lf 85837127663781805736280084) (lf 3506497) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638441930791) (lf 117659958689846) (lf 34638441930791) (lf 34638441930791)) (lf 7315497029) (lf 61030076604459)) (node (node (lf 24741763391523) (lf 3309933) (lf 24741763391523) (lf 24741763391523)) (node (lf 33539064487979) (lf 138553095848026) (lf 33539064487979) (lf 33539064487979)) (lf 120960574849172) (lf 110621361578709332567638062)))) (node (node (node (node (lf 1335443) (lf 13577312605488242360368) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 3408249) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570860085) (lf 138555109113976) (lf 68723570860085) (lf 68723570860085)) (lf 991317)) (node (node (lf 663569) (lf 139654890193136) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 12080701492) (lf 1400875) (lf 1400875)) (lf 9371810785588751548574) (lf 122610245099727)) (node (node (lf 3825410071) (lf 3375401) (lf 3825410071) (lf 3825410071)) (node (lf 35737416622121) (lf 10201137176) (lf 35737416622121) (lf 35737416622121)) (lf 98530627489893313900199942) (lf 62129454243941)) (node (node (lf 4228112407) (lf 3490125) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136309) (lf 139650460008506) (lf 66524279136309) (lf 66524279136309)) (lf 7449731147) (lf 62129722662989))) (node (node (node (lf 1122439) (lf 2089213) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 3383707) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 103916399665309) (lf 52232909905947)) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 15704342535) (lf 1417261) (lf 1417261)) (lf 12953575601) (lf 663585)) (node (node (lf 50031738724379) (lf 3309873) (lf 50031738724379) (lf 50031738724379)) (node (lf 7084346957107568115856) (lf 116559507521576) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7047028805) (lf 66528037642313)) (node (node (lf 2214846493) (lf 3342685) (lf 2214846493) (lf 2214846493)) (node (lf 66524279021593) (lf 15435874376) (lf 66524279021593) (lf 66524279021593)) (lf 62127843434569) (lf 132507057823949))) (node (node (node (lf 630813) (lf 1711436585126035516) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 12214902838) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244527) (lf 68725718605909)) (node (node (lf 117108525670547) (lf 3293455) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686309) (lf 12215001142) (lf 11879686309) (lf 11879686309)) (lf 13356277955) (lf 13134568226422340206660)) (node (node (lf 981871590655615122) (lf 3522875) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608782356) (lf 119858847760436) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206375243971) (lf 1080992019110461608)) (node (node (lf 3422855203) (lf 3408231) (lf 3422855203) (lf 3422855203)) (node (lf 101716973658265) (lf 125358687682646) (lf 101716973658265) (lf 101716973658265)) (lf 102157552558725185994768402) (lf 62129856897103))) (node (node (node (lf 647215) (lf 2089199) (lf 647215) (lf 647215)) (node (lf 89464347826477860678565896) (lf 15704342533) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 96114251527134608856825886) (lf 139103053717709)) (node (node (lf 100615582834835) (lf 3277083) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449468967) (lf 15436226662) (lf 7449468967) (lf 7449468967)) (lf 97926681115943859833552900) (lf 56631493189671)) (node (node (lf 14832345243) (lf 3457347) (lf 14832345243) (lf 14832345243)) (node (lf 11437233557518980268054) (lf 128655075131446) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 13758980293) (lf 13355938164705535279146)) (node (node (lf 55528894275619) (lf 3309935) (lf 55528894275619) (lf 55528894275619)) (node (lf 34638576115739) (lf 131956697071716) (lf 34638576115739) (lf 34638576115739)) (lf 52232641470487) (lf 132507192058063))))) (node (node (node (node (node (lf 548871) (lf 131407411994799) (lf 548871) (lf 548871)) (node (lf 88253503491431971867082756) (lf 3457393) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11584825526706189451290) (lf 131956831289446) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14430027926)) (node (node (lf 1302663) (lf 17114718399) (lf 1302663) (lf 1302663)) (node (lf 128105521160359) (lf 16912449541) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405471) (lf 6376087639)) (node (node (lf 100615985488019) (lf 3277089) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040468655) (lf 16643981329) (lf 16040468655) (lf 16040468655)) (lf 954875284410613892) (lf 13208364209366475784230)) (node (node (lf 14832345237) (lf 3342661) (lf 14832345237) (lf 14832345237)) (node (lf 101717107859607) (lf 105565599039546) (lf 101717107859607) (lf 101717107859607)) (lf 15906513101) (lf 1941613))) (node (node (node (lf 172037) (lf 16175177905) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 3539321) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723839311925) (lf 598041)) (node (node (lf 1204243) (lf 3162371) (lf 1204243) (lf 1204243)) (node (lf 10994520702001000833058) (lf 1105992) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738356260897) (lf 1004422578034032798)) (node (node (lf 101715094462613) (lf 3162411) (lf 101715094462613) (lf 101715094462613)) (node (lf 62126769446957) (lf 126454038577176) (lf 62126769446957) (lf 62126769446957)) (lf 127008023044291) (lf 62129454243913)) (node (node (lf 12819112095) (lf 3227987) (lf 12819112095) (lf 12819112095)) (node (lf 66524279136297) (lf 125357211287616) (lf 66524279136297) (lf 66524279136297)) (lf 14027448523) (lf 68726792429613))) (node (node (node (lf 40134926082057) (lf 2089179) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875314855) (lf 3539327) (lf 127005875314855) (lf 127005875314855)) (lf 139101174472885) (lf 12765570287955624935450)) (node (node (lf 29139004465171) (lf 3293449) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288703013) (lf 16912449543) (lf 3288703013) (lf 3288703013)) (lf 7121298999747529801888) (lf 6778806307)) (node (node (lf 10404368998033204142098) (lf 3522869) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3557187619) (lf 128654135607336) (lf 3557187619) (lf 3557187619)) (lf 50033081294923) (lf 108807751488355205353373736)) (node (node (lf 2214830105) (lf 3490145) (lf 2214830105) (lf 2214830105)) (node (lf 101717107974297) (lf 17046683720) (lf 101717107974297) (lf 101717107974297)) (lf 101553901283135817486237712) (lf 139104127590573))) (node (node (node (lf 1679505) (lf 2072765) (lf 1679505) (lf 1679505)) (node (lf 57727649128487) (lf 1089608) (lf 57727649128487) (lf 57727649128487)) (lf 69823350956087) (lf 6241820701)) (node (node (lf 117110136348821) (lf 3227925) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906349229) (lf 589841) (lf 15906349229) (lf 15906349229)) (lf 42336097181763) (lf 130307766132933)) (node (node (lf 6241361947) (lf 3309887) (lf 6241361947) (lf 6241361947)) (node (lf 103915996881045) (lf 136351522422836) (lf 103915996881045) (lf 103915996881045)) (lf 1679437) (lf 61030211084363)) (node (node (lf 6644129827) (lf 3211625) (lf 6644129827) (lf 6644129827)) (node (lf 136902151184537) (lf 138552827412566) (lf 136902151184537) (lf 136902151184537)) (lf 6241820693) (lf 61030076833871)))) (node (node (node (node (lf 9518817198302440767492) (lf 1974385) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 3359091) (lf 99517145063587) (lf 99517145063587)) (node (lf 1548349) (lf 131957099724906) (lf 1548349) (lf 1548349)) (lf 8120885333)) (node (node (lf 1695903) (lf 17114800369) (lf 1695903) (lf 1695903)) (node (lf 128104984289417) (lf 139271) (lf 128104984289417) (lf 128104984289417)) (lf 140200686117039) (lf 8523604055)) (node (node (lf 6715326495144419672198) (lf 3227941) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226791) (lf 17046683665) (lf 12819226791) (lf 12819226791)) (lf 1026937276964839556) (lf 131407143297191)) (node (node (lf 2214846491) (lf 3424585) (lf 2214846491) (lf 2214846491)) (node (lf 101167352037526) (lf 119859250413626) (lf 101167352037526) (lf 101167352037526)) (lf 1695823) (lf 62129722712109))) (node (node (node (lf 1220741) (lf 811059) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 3391869) (lf 56627600613411) (lf 56627600613411)) (lf 68723570810909) (lf 1794139)) (node (node (lf 5570207763) (lf 3227907) (lf 5570207763) (lf 5570207763)) (node (lf 102815948431523) (lf 14362402902) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238779502624) (lf 778333)) (node (node (lf 828746454143238280) (lf 3309867) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 91882494649641645491191824) (lf 138548666662936) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1035945575865442438) (lf 57731273269289)) (node (node (lf 14966579355) (lf 3424599) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023605) (lf 136352327729216) (lf 66524816023605) (lf 66524816023605)) (lf 14966972619) (lf 132507057873125))) (node (node (node (lf 756683911430455428) (lf 1794235) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005875364007) (lf 1187973) (lf 127005875364007) (lf 127005875364007)) (lf 139100905971869) (lf 14967070923)) (node (node (lf 46732801155093) (lf 3260685) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234853) (lf 10200743953) (lf 7315234853) (lf 7315234853)) (lf 5570601027) (lf 7181459523)) (node (node (lf 102814874558611) (lf 3473719) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691405331) (lf 139649252048936) (lf 3691405331) (lf 3691405331)) (lf 58829979607107) (lf 136905372803303)) (node (node (lf 106113677910169) (lf 3342691) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184567) (lf 126458065109076) (lf 136902151184567) (lf 136902151184567)) (lf 5704933443) (lf 9298226494919463764140))) (node (node (node (lf 918828892453732484) (lf 69826438225983) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727649128485) (lf 14362386518) (lf 57727649128485) (lf 57727649128485)) (lf 34638576148511) (lf 68725718556701)) (node (node (lf 1237015) (lf 3211543) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 14362001425) (lf 3288719399) (lf 3288719399)) (lf 55531042021443) (lf 129757943210148)) (node (node (lf 4093878293) (lf 3408193) (lf 4093878293) (lf 4093878293)) (node (lf 103366241058964) (lf 105565330604086) (lf 103366241058964) (lf 103366241058964)) (lf 7315497035) (lf 59930564976683)) (node (node (lf 11476983971) (lf 3457387) (lf 11476983971) (lf 11476983971)) (node (lf 9150449853405433495704) (lf 128657491050586) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 14765695124) (lf 69826438291535)))) (node (node (node (node (lf 1204359) (lf 13577312605488510992432) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 3506547) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723839311931) (lf 136355548954736) (lf 68723839311931) (lf 68723839311931)) (lf 8120885321)) (node (node (lf 139273) (lf 16980582593) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 11274616839) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833775) (lf 69825364451407)) (node (node (lf 1253401) (lf 3227943) (lf 1253401) (lf 1253401)) (node (lf 1450033) (lf 100065759117336) (lf 1450033) (lf 1450033)) (lf 56630151028807) (lf 1071984270166769830)) (node (node (lf 2080595991) (lf 3342667) (lf 2080595991) (lf 2080595991)) (node (lf 35737953558581) (lf 131953878499386) (lf 35737953558581) (lf 35737953558581)) (lf 7449747535) (lf 68726792478797))) (node (node (node (lf 188423) (lf 206716307046456) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 3506557) (lf 56628540203047) (lf 56628540203047)) (lf 106115557187757) (lf 51133398278171)) (node (node (lf 82814444134824463330082835) (lf 3350935) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944579064430763) (lf 15301927012) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691421857) (lf 778273)) (node (node (lf 17044376608787) (lf 3211569) (lf 17044376608787) (lf 17044376608787)) (node (lf 132504104607919) (lf 102265856147496) (lf 132504104607919) (lf 132504104607919)) (lf 5436416071) (lf 66527500738633)) (node (node (lf 8191210140627843104918) (lf 3391835) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35737953443865) (lf 14362001480) (lf 35737953443865) (lf 35737953443865)) (lf 16040845519) (lf 130307900350669))) (node (node (node (lf 237573) (lf 208915598770268) (lf 237573) (lf 237573)) (node (lf 8486322024707362447494) (lf 12080021509) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9298023808193998979228) (lf 6241869901)) (node (node (lf 99516071190675) (lf 3211535) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 12080021521) (lf 11611234469) (lf 11611234469)) (lf 5570650179) (lf 59930430972003)) (node (node (lf 120407194820755) (lf 3359035) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538930286629) (lf 12080185396) (lf 33538930286629) (lf 33538930286629)) (lf 120410416455883) (lf 132506789388457)) (node (node (lf 1335331) (lf 3457381) (lf 1335331) (lf 1335331)) (node (lf 106115288703145) (lf 138552693194836) (lf 106115288703145) (lf 106115288703145)) (lf 5839151123) (lf 62129856929871))) (node (node (node (lf 253959) (lf 1720444884026638398) (lf 253959) (lf 253959)) (node (lf 89464347790445215167578120) (lf 15301910628) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823216672815) (lf 121510733455517)) (node (node (lf 47832446984211) (lf 3162395) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243499) (lf 15301640209) (lf 4228243499) (lf 4228243499)) (lf 97926090784102505085681668) (lf 1892455)) (node (node (lf 10805813403) (lf 3522881) (lf 10805813403) (lf 10805813403)) (node (lf 93694038668630720082395158) (lf 119858981978166) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7315628109) (lf 58830516477995)) (node (node (lf 29139809902627) (lf 3342701) (lf 29139809902627) (lf 29139809902627)) (node (lf 33539064487963) (lf 139652607492186) (lf 33539064487963) (lf 33539064487963)) (lf 1761367) (lf 132507192090855)))) (node (node (node (node (lf 1597587) (lf 13577312604388730732592) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 3424633) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570860077) (lf 139654620758136) (lf 68723570860077) (lf 68723570860077)) (lf 696345)) (node (node (lf 1187977) (lf 139654890193088) (lf 1187977) (lf 1187977)) (node (lf 32438613270563) (lf 12214255623) (lf 32438613270563) (lf 32438613270563)) (lf 9371810785588751483038) (lf 122610245099679)) (node (node (lf 3825410069) (lf 3408169) (lf 3825410069) (lf 3825410069)) (node (lf 62125695688745) (lf 116558433779736) (lf 62125695688745) (lf 62125695688745)) (lf 98531217785703672605851654) (lf 66527500755045)) (node (node (lf 6375596055) (lf 3490127) (lf 6375596055) (lf 6375596055)) (node (lf 35737953558569) (lf 12885491776) (lf 35737953558569) (lf 35737953558569)) (lf 6375989319) (lf 62129722662957))) (node (node (node (lf 1237127) (lf 2072811) (lf 1237127) (lf 1237127)) (node (lf 100616656707747) (lf 3408255) (lf 100616656707747) (lf 100616656707747)) (lf 139100906021037) (lf 52232909840411)) (node (node (lf 84672462880915) (lf 3547567) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288703019) (lf 16107044871) (lf 3288703019) (lf 3288703019)) (lf 12953575585) (lf 1585318752055590944)) (node (node (lf 32437673615379) (lf 3375413) (lf 32437673615379) (lf 32437673615379)) (node (lf 8855234388183685070992) (lf 117659019165736) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7047028745) (lf 66528037642281)) (node (node (lf 35736342749209) (lf 3318163) (lf 35736342749209) (lf 35736342749209)) (node (lf 94300641436780481776779288) (lf 15704342600) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 7583965263) (lf 132507057823917))) (node (node (node (lf 630829) (lf 1711436585126035516) (lf 630829) (lf 630829)) (node (lf 31338833174565) (lf 12482723845) (lf 31338833174565) (lf 31338833174565)) (lf 35738356244511) (lf 68725718605901)) (node (node (lf 117110136283283) (lf 3326223) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685025453) (lf 12482723857) (lf 12685025453) (lf 12685025453)) (lf 13624713411) (lf 13134568226422340206628)) (node (node (lf 1286173) (lf 3277117) (lf 1286173) (lf 1286173)) (node (lf 11363446580124630417428) (lf 125356405981236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206509461699) (lf 1117020816129425576)) (node (node (lf 6644080675) (lf 3424615) (lf 6644080675) (lf 6644080675)) (node (lf 136901614280873) (lf 126458199326806) (lf 136901614280873) (lf 136901614280873)) (lf 1744981) (lf 62129856897071))) (node (node (node (lf 9961593105864873607174) (lf 2089183) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121824421) (lf 16107044869) (lf 97318121824421) (lf 97318121824421)) (lf 96114251527134608588390430) (lf 139103053717661)) (node (node (lf 118207768879251) (lf 3490077) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449600047) (lf 15704342545) (lf 7449600047) (lf 7449600047)) (lf 117111747289283) (lf 13208364209916567371846)) (node (node (lf 10805813397) (lf 3490115) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579666835849238) (lf 131953610063926) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832738507) (lf 13355929156955920744490)) (node (node (lf 29140078370853) (lf 3342703) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576050203) (lf 136354743648356) (lf 34638576050203) (lf 34638576050203)) (lf 12617996332616565440534) (lf 132507192058031))))))
set_option maxRecDepth 524288 in
private def p2477650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ba26fac085010219343554df3879e22826f8c0a1013e37be08283d5026137b63e98deb8d921bfa6f4c62915a1379e0778caa9bcb0d0c1ad4c71818231c26f1c0df06dd37861018c9e9bbf097440b4ddd8f0e1b726edc61d1611376630d8ae89baf033c1af4dd584661c0245cc23310661c0445c8a109ba7119c69d8dd186f2373e520894d944225326e6ca411b9728844ef4dc9820a0f340984dc78142027c1ca83b515a2371608281309b87019c03186829b8308cc56a4dbf846636f6194827a9b770ca440b4db9911e2c126dbc7d510e136d622c88749b67321436f4db1849a1c626d7c24d0e2936b6421884115c22bd46d5c46119a536a6051809f0e361ce414d8ad492ef12b445fc8bf12ed369e3f286fe9b4b1a3c4384da391362c12622cc4513a936861e483689b3f171440a4d9d8b8a207a6cdc5190e0536663f287009b2f13c436e4d9581ea364e22d837a9b231e4442c4d8f84661c0a6c6c6c30f121cc436e48ab945622aa6c5c1cb096531be637807e9b130b3416384b298ab14642e28815140228f462a4d8786860dea6c2c7810ef615bc2a84d838fca35226c0c1c308ca12c26bfc0cd06b935f620884ac9af70ebc1a2841106b523264648060943f311c50f4d798e6e31a627986dc915322a46344d77884e216a6bac0cf06b935ce03f87f311ba26fc4fe4d7185420a943228643027a050c2a7854b18cd35be66286de9adb118443b499194522642286c4df0afa14326b5c85b145a230451d8c529ad30f2c6b3c2470531112622584488b0f161c2c186ec9acb1ffc12587129ac70f2c1c54d6197fe1ccc5e14d4f8a52353a6afc14d0ca135762c485069ab7008429387110e2a1ffc1284d559aaa356c59d87351775356e3a08733168535665e3873b180535566aa8bfc9aaf0d0c1a28b6d10922e126aacbc10e762d226a9cd53177a1cec5a24d538e421c8c59d4d2b907a210460f89eb8d162fca33cc67b0cf118ee42f8a2d118227ac50787790c7620ca4a3c9471a5620da6a8c23f071d353e3fe87109a9b11c46844d4b94fa1e4453a4d4988ce21ca6a3cd4310ad35161ca883a9a8732f45164d418dda21a42f64d3f8d1e34ea69ec427196d34ee2338874935f28844d74d3987c220ea69bcca113a134ce6998a789a6b1d6c4504d338f8629d223dc07f08f6259646d89fb12c934c610e87570ddd34be28c86fe9a5b08743ab87af0ddd165e2ca85969a5722fc51348df886a0da245bc07f116e237a694c41d0805349e2e986870c89349626e852c9a471fbc4384d21879220ea68fc7bd00dd249645f8924924328844904d1d90ea346e65e89d09967345c42d47c3805600a465947c18f821f0a68cc48d19a1345e62289429a2b1f6c689c6c10dfd344636087029a1f1b043ed871d0e013436241838c9a17091c3894d098d1e21d2683c9d3123d27064388cbd1381341618780929a0725044b745978b2e21c24a0ca311281274e51889d28f871f0c0374d0187ca20ea47ac9c911e933fe62087db198133f63f287069293252451e896c99f722ec50f48f7945223da67cca1f144225c267bc8750b4621ca67ac07f028e235c47cca2b11f133ce3cd871d193d15562aa84e299e321c417f847a99df14140374ced87920e32491c41710b522f645e892299d720cc49f8a3d141d33a63e3806e99cf230451d887099cb07b415a4ce391f228ac4774ce190b6337e50e8cdd946228ba66dccbd127d33660f58cd789720da248ec91d1475335662f893e917322e44ee4cd38d1621d2668c3c3071932c66588922999f1a7c3044ccd8fa21c4a665c8bf128d1126224806e99932874518894106bd331e1ef883a998b275c4a24cc38fa61eb2660c873197f286c65eca3d147532ee6508a1a9973287c5108a04996f196442d4cb58a2e1bfa659c6c10dc132c65048a22922f286448b4caf8802255e4608956995b00a4013835e99571444303498b9432262a641cc83128132a61e4838e994f23f4496c9fb125932961a2841d06b5328e1a1839904660d7c381893f194328f44ed4c9f8d821b7a64ec44300dd04661a18a3b1482230445d893f12da25341ae84ad02320dea64dc2ed054d32664c88a291301325e37886ef0b161efc0374c958de21bbc2c58506991316d46444c93901616d40494c918d861e243bd4c8f8d861e443bc4c8d945a322e51e89ea99130c4c0494c8793b6247651e891c990b274c641ca31143932061bc870118ff253c4f0ca0913c131f60f986f298f703041af49d7917a275a63cc0f506f531de119837898eb180c6124c738de61bb43ac82208cf319e40374c7189ca17c2637c8d718db0184456c8ad119531ae3e9870098d3229c0074c67801e01844538a291191319651488a698c70de4630ca1b18bf28f44a44c5d8e621b7a62ccc5911a9316e4c88c599452268262bc4ff0bd931564ed86fe98a711c44394c518f36313e2138858989b08d411b8c4b801e01fc4558a2b11ad312646b807e988f215c622c8bb1465310e082860698831c9441b4c3f848e1c5261ec731106d30ee06f85f09873083c1b64c3781ca17c261ac3af16dd30ce5b78c3187722cd2617c6130c4a2eda616cc2b16de0ebc5a84c2b873a0e8c5aa4c2998522ffc604871d182d30a66148bf90e4a2ff2614c71f0e62301a612cc25184f18743098bc8984b2f54611c60b17c9) (q (ReplayFast.packedGroup 6 0x142a01ec03d009d03a605285c8805f00bc07440eb805e03aa076c02f01d90cfe051833e867b028c19e404b807a012a026c03d0099322615f8c9a83a702840e9450780863222087c03f021d044601f8110822700fc08942578082095a128c04104a1045601f8114868300cc283422981460d02018c0310451075605081d484ab010412a425980820962129c04104a5142601985088a1f00cc28742278062089a111c031044508960188224844300c41104ebd81423af273cc57d1cf13a2e7468e8a8a1b00cc28648a78d821b2c366800f0412229c514890c85ab0b541a04f0f83960eb42564f0d80da115a785c5290e313c2670488728a6314c440a4f0786f2373c4394f058ea620ea781c4dd0e29277e5da89df0c4a2f524f7ca0913dd3c0635788709dff086c14d4ef986b6250e510894293db1a545e548d7946227b2465cefd0fd601fc46b8a2b11963be43cc879700c1340638d883a93bf277c38d8d008f671ec43d9806e91ab235403f42db85b60ad26f5c5191bd53bf63358efb885e216a77cc85910ae10bc216866900c13bde17f82fd06f13bd623c8ef38d2621d2778c0cd085e0d72468c061137e2342777ccfb106d277e4ef8eed9dd22f52775c78b10b13ba63128bb49c1719645e54a078b8a382c6d249c5940e28244e249df93be3b8675d8bc893bf3b841f28bb51122226c44b8bd917a62f5c2e289df10761d4c5e74ee78d161964772cdb71a86387a771c0ef06f9277e4ef8bcd14771d6441d49df8f3620545028a01144228f44ef8a3b1a2a3b1e2888ec69dc3224444d8bd917a61f544268bd09dbf1b045e648ab9156003a76ec6591c3d3b6e19588ad80c222b449b49859432261276cc2f105de0de276bc0c106b9260e51589829d7f07cc75f4ed58f122f42769ce09102d3b4632c88569d9f08d4366870092cb1f743ef807f12ca11f2766c7e510e131662e38c5900fd3b2e3c58bd09d93087446f4ec790e23b1634286029d8707440994ec190a6227275fc22b05213af60d1817703a5381e40a89db9c0e276a75dc6111769157e2af84e29d73205c42c8eb799ba280a68fc787103d1f2e3df8d1e8f931f2403687ca9d6b1b7c37286c509ed3ace123838a9d6328844ef87009d5f1cd46dd4ead869611c42014eab98a621cc754c46116dd3a9e1268392893b06c40da860489371274046849a8d3711e434d88749d4b382c6294ea3905e37d44394ea193be288474fca4110e53a7629585a90b6a20aa74dcc8306b53a6633f867d00dd130626084b907153a5e0da849e9d2b17143e987270f162052749c71f106e32ec3814e9186da0da40c280ea9d1f122c080838c9d1b211c4278b9c9d172fdc4248b8e9d132e5420b8baa992b325401986f09d0f0e7c1a5845b06f128465088832990308cc3648c809d0b08443774d0580823412741c02f006617c2740c34506862db273dc2031cf6378273fcac5012539f636086c31809235651488d49cf733141ad4e7989be158a69bc6ff1a6e1b7273bc34506b539d663f83789ce70d0c63c4e718f22215a737c22b0e0539ae2e28787188f0ca440f49d58dba311c4ea4e658e3a1b7272eca2109ca275436e49ad944226b272ccae90c2222ea72bc73310ae311436f4e0394422752479ca2111e522ee7018841117537d672e8a429ad7119c72f48bb8ca6380c50f8b09161a39ac56e8df515e2181407788bb15b2212c4278b0115c2396420e8d6b08e21f5472f8b0511362b926e1c3eb107522ee7018dc3143e2c246fa8af10c0a39ac3298e171c422b442f88e5915ba399430280ef0c062b7458688bb11362b7457281cb0742213c5708417069612b44a4837a91772c342888b051cae21cc51d8a3d12da22ec1ca83db07be2b9456a81cb065212c245dc83b06da22ec3758af89caf2c143ea8e569cbf0d0c6bb83971cbd39ae5788a1f1cd62c22736c755107539ae6f88e699bee2b42733c79b1a2a384442b498f9442263a732c4711cc7213c5704e618d921f946ea4e5f946625341bd495192f2254272ec9e10dfd396e360879b18d139664238b109caf212c5804e5587c6131a517ca31145d394e51089df0dfe394628886029c9f080c1af4e4d997e21c270dce1b0c09392e71a89729b831c6c3ad8dc09c9337344384e47814a028c3c3879110561fdc5804e4584821c4a701c06300ce21943404cdf9246337c41b4dc79c06371c56e4e4388b20e2a720c74b0e2528be51788569c7f32fc41b4e3d817a181271dc625161138e63ea8e0b1b6d38de521881d1c6b28245034e338c0638c63088af09b8337043804e2f8c222ba2716c21d0e9a1bc2715c46110e538a63c48e278d861b7a712c82f06f1236646c807e9c471d2437649c79392271a710c0811526039406f810e9c3f1e2c42b4e1d991a1dea70dc0ef06f5386628186ed0e12138a6fac87f1be9385e050809f07c2380270acad101ca0f640994e13883a216a632c23306f9240e0078c651205287e3128ae8918330f43cd8a1e91771c6c51d8a41118222ec51689df10ae1e6c582875b0e9e2b5457e8d8f8d82363a708cca11459383e0408a93024e02e40874e0d90b6080c51c8ccb06b5382e40a8e099476381e51e8a009c0b116420784c69c07028404f8395073a0ea456c8ad11c0303940994dff9a86216a6fecd4310e137ee50f88369bf3120c5704df78c4e) (ReplayFast.packedGroup 6 0x291a7c9cacd08e20e641198f919b9e3d1a7c7c7550ddd3e3619483ab09553e2e3a58bbc9f130d742018f0f095a0584055818f1f0f051c06988e711f53e16238837a9f071b243f2899f1f0328fc4384f7f8b6a14aa7bec74b0e213dee1948d9c9ef3140c2714f778b5203a27bac31f10393dce23a847318dd3dc606988b111d13dbe0a18c669edb239c4664f6b8162192a7b4cbdd0d0e2faa16acaf50036005c00c82d4941f0ca45074f67868a267a7b2c979191635c43bd4f6391e223627b0cacd1ebf267c51f4f5d839a22d44834f5b8d82267a7accb5d0d0e2d6a7abc90503993d562308a1719b621d27a9c8f918913d464c985529e9f3d3c1dc83af16653d3e59c83b316a93d367a683a707662d427a6cb33073a2cd250bc411142d3d267a48f4b8d161a3c5ed4f4997d21a1c5fb4f4786960de27a2c5f109ba181a7a1c65917e53d0635086a300353cfe22d841709553cf62e185bf18dd3cee5f08be317be1f4c3bd4f3981ce11141b54f379e6e2cd41de8b169e6f0ea41d38b129e6b2df43c88b789e67189459d4f31877a011c13e4f2f96e22b345c44f2d8cb22fda795cc030e722d3a794c7cb00de14143794f27861a0c440f84f2584961c622d7c5b30b5e138a791c043007e181a790cb2b164e3a5458e4f1f83961afa6ccc6c91b313c7632c8bee9d1f3aa47474f1b88c211c45b74ea990ea2b347544f119e223c6660a879118053c5e5668f1596fe36dc5be4f138fa61de2788cc151cf6300a764ce7d1d3b1e4436e4e93982a300c5d984171b213a3e5c38d3b16d939ee36186dc95032a04607879117f9363e58b8d158c4e2dc2566c47110e92b265c48ac58c4e2c62560cb311577189c5e34ab798062d3c6068d8f17091aa604686ac8d4b1aa404786a494ef29dc559c6250c522c7253bcb2d0c4e2f0a537ca7714dd00b604f802c955f17c42f785890d02060c555c02d02652a9e5538b3507422c4a553c3b7073e2c5a540c78b0f362fea539ca7315021e6c54ec65917d529ee32c8bda9413282453d885695332a4c34085ec952717c40c385ec9513042c1c64a8194e629ee42c841d0cb22d7253bc6130c522c82514c01d145129ce70988570f362d7a537cbe50c2a2cb2535c41d0f3628c468b885894cf01ac0ad4a558086010438c4a1183da2842527c73f106d28f658a83d516a128c61018ca494571c745a24a2981be28861b6836b05c6088a50cc5090bd928265048856942f0d141d5820306b5285622d839f0955284e0e583b70965284616b8220941f0d2c22d839f04660de44a484aa941319645c749fb8402327a4e2c6bf138a207a4f8c7231cf527a638e8d1480472a0401149cf94de27c24e6ca6b13d1272e54489ce93932a144e649bf951a272a4ddca67139126de52c89be936b29ec4dd49ab94ee26da4b5ca5513690b5653989aa8127293c4b5403d86020b52016c02d0079012e016804a809b00b40264025812e00d4012401b8036024a00cc0190125005e00b809280472b0401149f1955e008a4f4caab0045273e5648022939b2b1401149cb959a008a4e4caa7004526fe54e802293772aec01149b7956e008a4daca99004526ae559802292d72a4c01140898112008a043c0870045010e021802280830104011408b8116008a01fc03f004501864b58060801f25ac007496992d625a248dc96b123501fe4df807e916726fc4594995937e2652463c9bf118d23ae4df88ea919f27ec46748b593f622d2458c9fb116124ee4fd893a92f728644bd490b9432242a457ca19115d26a650c89e8921f286448748f1943223c2473ca1911cd231650c88c4934f28ac4f849939456264a494ca2b1251239651588e492c728a44b149279452249a489ca29122523b651488ec933328844cc48ff944223fa4cfca31142124265188908933b28c44db4959946225624bfca3d12fd236e51e88da92f328f44da42d392f20b4a0bac97902e902de4bc80b692bb25e44ae45a593921692480c9c9120123864e488e091a72724469499b939226ea2bcca090af1136e50484da91bb282446e41e9941207a2419ca1710652666509883292ff283c419497d942a20ca369c9cf0da525ee4e586d29267273436945dd93521772498c9ab0bb9242e4d385dc8b4b267c2d24579933615e2484c9990af124064ce857889b725f426d48ff92f6136a470c97f09b50b4e49982d291bb24c416941e9921607a246dc90903d105d6480817491a723fc0ba40b791c202da03fc8dd00fd233e46d807e80c3234c03048cd919a018245ac8cf00c1003e45a800e916722cc00748b19162003a457c8af001d399e38e8e6682330e6c08c49658fb6259272bc79b1cad34de3608d369ab7006c6ad4c4d8072313272dc0431d3937863938e5a914f00a44534d5d8d823a4a67ec6c919f934961e68e8e99271c8c6f045218086324a07cc03701f10cbe04d832e865b026c19641cd81320732069c02701a50cae04d832a841b00a410642078052081a105c02904150826014820881f700dc07d423b807208ea11cc039047108f601c823c8a3b00ec28e451f8076148227ec03b0a3d13e601584f889ef00ac27b44fb805613f2024c02b09f5009601280488b8f02742e34c9b87b6237a16ac0a305a917261eb8ec88a5f010c692403380663572295c0430a5514b6021852e8a17010c296404f8066))) (q (q (ReplayFast.packedGroup 6 0xd141ae8fa7195a11cc23a8e131dfa2164334903b116a233446488e9124e2354069800b015e266452e840712ba291c4388d23119625ea2a4c47308ea0d1420e869110de236462488af18da3fcc2a487970d9e1de252ec76d0551147e5b98b1f1f722f22024d03f083a0d1428f8a3312860d740608e7703e628c451b89c7145a32f467d846108e611c423a862f126620dc31280490e7e01740af866b02d22a943128a5d0d7e165c62c4a5d99f620dc38d868514ba30bc7dc8ab294bb2b7452e8b79192e2dfa499cb81175e00b45e18a770c220f345f28105025d01263128aa5083a28cc4a18e7703ee28c41a2835d1f4e32b451b89c7145a32f44ab8a3508e611d402486690d5e40ec63688c910e2101c62489270fd60aa2024c62908c211cc23a804918da241462481cd0d2214fe2cb86be809318a4230847308ea0d1420e804910e214fc2dd87eb0d7e3fcc7ab453f919e31244748ff301a602bc05589990ee6101a024c6250c5211cc23a8345083a1a4435a88cf116e312447489871fe6034c3cb800b015e02ac0248999080e1ddc2bc451f88e611d41a2841d1c263bf442c86530cd240fc29f894319f632b473b8fa706ba28c40fb8c6d11a222d4060898911d21abc35c876b0c52034c00580af1332000c28f8c488ed717bc5ea451f906e184c312872d0a3e24cc465876b10e21694522503f960e40f63128ae68a7f14fc81cc11714ed14fe81c853f15662cb281cc613123718445e146d79cee3e9c0fb8c668a7f14fc6178be48a7f118423884590dae14fc55188c79f562a7a36bca611f56296a369c5030bd914fe520895b1c2619a420e88591dfa11cc23a862f068a40e43578871119614fc20382c518da2344624892f13ea1f8415487a903ce33ac518453f90e21184239847108ea0d1420e903b128a24fc45e897f0dae07fc3d382cb207a051c004800b207e348c49986d3118e246c11e853ea07f01fc46c8933118a1bec29f503d91f623f44628917119e348c29f81e504791b5e63688d1116a245449b8c4913ea23f469187e1028e0cbc3d4800904061b5c11e8274a0770d147d3835d116a02ac47e8146a07329044ad8e130cd2107442c8efd08e611d41a286af10e2232c81c8407058a234445a892f05521776004800d0bb940e6239847108ea02d40a388fb11fa231448b890b119e22d40068d2303fe3e9c165823d128a22f429fc27504e614fc0125037868a28cc51689431332255c201840103ce1dcc154805b03fe051c0658360995f3e9c1628caf127d40d63b982a8a06703441b050118d221a4c34290110c3a2d2a808c6651c2628cc4a185df0c5e1074612861d0c3e2b0c5838b2d189223e48198399202140ce1a28ffd06ba032c0a3503193c225f280bc6651c2628cc4a1846108e211641a2841d06ba033c30e8b81165a2ebc1e69016a05f1b0c5b1502d96ca1f6c5b0502b96c61f545b250298d8e1b1445550278b9e174445540fb816203ea812cf7d0a4e32527c8c7550e96306460587db04663e44439502383de0aca810c93f128232f4684887517ce1a14302901f020a2e0a80fc94b147e0dec7e788749fff10447ff501d8b962fa280dcbb308b62e1280cc24d0a523fea80bc5df1f52309280ac097013609f2809c2f305fa09d27b1c37b1dee3d8c07c50119f722e02807c4e50de537c656e8ad11be22bc2806c7db1751402e5fe87d517f540265d587d51759401e3618be0a00b0f9c1e78b16a007205c40a831f1e7940062e786cf13313ffe0678f0f1ea7340c1ae454588c2151443a49098822070c256466381ea2c4a2a2ca4112863ff452388bf147e25641a2846108223d4c2558403080239dc1ae807d0156076c0a388fb11fa243c457893b116a0824277832d0cc615143ce85c312113ff61a2841b01a20d727a9ca47117e28fc4ac8a4112860d142308411080610041ae84ab0156051c1768f529ff7006c00b80409ff30d740b184029fef011c13d4ff58ef615bc3c04ff391f224a415484070156051a7f8c7af1fdf1d243774fed906e1d0c5e24feb8f3a170c40a4fe9839a1afa7f0c34508c210447f0494784061ce44a38e769fcf080c3724fe592863f8e1ae8f89818217ba4deca47117e28fc4ac8a4112860d1423084111f1119c603089bd0ce133d617c8cf49fc30d7420184ab1e1e12b40558161063a034c47388d89f0f02ac7c34fdf8fee1c427eec7d518a53f6e4ae8a469fb3137430446678cce198c6364fa7868a3e9a7ebc8370e862ed2268c4d109f10c66662835e85a7136451f899d148e35c4368854b0a9a1dac45588a91192312420c81ff06320b4a7eac5cf0ba222a2481c90303993f4e5d3874b17513f4630d8b9e9f9f1a1407786049f9b176c4574fcb8f5601844fb4fc984ba3d1a7e3c2a9125a23a271cc7890b8a38e27e2c5c50faa20527e1cafb157231ba7e0c2031f753efe3a18bba9f7b284c50a8b3107aa2e127ddc9d312821b84638835e9f7304143024fb78c4a2f1a7dac6cf1f6717644cf4fb188220d72726ce4d106d3ebe37886ed05ca08827d6c58701d13eae1e68fa9820a0e327d3c41903fe0d6a7d2c32914253e8e2ed85d90282312a7d0cb9f079e2dc27cfcc0f0b8a2efa7cec9990c8619147c186cb0ad2164409e85531f3726444644f998e961d547c585c5180d3aee3058eba9f2f34247878f95917e) (ReplayFast.packedGroup 6 0xec45c08baf1132426460b8bd5160e2b0c5418b4b148638d451f899d068a0b4c60487290fb621045f985cd0caa267c7c186430c8a240c36686cb0286017c192800f103a265c2df855285a72f545838ac315062d2c51f899d068a2a145f985cd0caa267c85582d2950b2cb45d78c25161239fc54244fd92361a947ce8bd5160e2b0c5418c1d169628fc4ce8a4112860d147fe90cd214a2fcc2e68655133e0b4e32186450286050416984fc950b04141e68b09150a3ea43048d25071e122480c4fc78c3a2f5a7ceca4119f6426c1d9861d1fad246e48d90b50d4a290467d8f9d1fda2d327cec91b0d16425c856491b8d4a0d1486690d1169630745f99039123630247c98b811f8e0eac5d788991f393f1e7c98b81160e2b0c60e85df148e22fc51f89591482372c4a183451f4e3e7444c8baf08c210444848fe1080610042558e7706ba01f409e814303ee09bc12e80d31b323f1a7cecb2d183a29046e58c170e521f6c7ce8f8309f93e7641685d30dfe2f947aac5111885240e52289c7147e2674520899f215619147ce86cd0d96050c0a089030d7d246e5a58a411286246c44c8baf08220eac7aa8e7717fe07cc807c7490f761bba48dd039165a2d2c5218e351482263c4a68943068a228c60b90d912362f9486f802d178617148708b8108e20de41bd80ef0c0a181c28885b30d5606a409580c106be07cc101825d04c22ffc40f85410f0e403a870c3cd21bb041486e8fa8a1bf2d2c1ca8399170204147d4802d21bb12fc09850ab8cb642aa86dcc110d862ffa86cc741178532ae65586fe9c9f030472750d788c243562088f0ea1a34344869c6251789434684b8f32a19f16cc35548eb91d624f284bc6a5148233ec1d988370c4a1cfc39c871b12862f045dd87bb0dde07cc6bd9096a19b1a945208cfb10822d3460e8fed87663fb2865c3ab137919c62bb8670a19317043c68814a18b42e42f750ab827a1912352d0ab10ea11843528c1d175e226460b8db709fb20fc608400b81a6002c05484fd0bfd1a968558acd0d4a227c5c18629165e0f3486250c78c262f9a862cb2f159a2e0c43a84590c263ea45f350bf835e02fa797c83f168d1a9685590bf10821a942fb862510ea118422c83f11e5d3fa679e8fe8918f231c54a50c3907e2eaa860c1cd119e241a85fd0ab159a189453b8c2f217b3ee45b850bb84920e2a85cc179017600ba85bc61315dd42ae85590b59a563072859c34508223c3c201895912dd42c64a0901ea15f080c60050ab8c4a42ac5e24c618e5a08cc41b8c611e8d42ae312868b215542b64208b40a15721045dc50a996de2c6c7dc8ba2a14f2dfc7dc8be299eb0d141ae84030802032c0cd8cf4a13f427c77650a58d162f2c30e8bf2a14715dc63650a18c3a2dca84fc61d0c362f0a84ec1f706bd35fe1a2841b1afd3ffe1a28ffea137187459e50998d0a18746128fb91659425e5cf88991781425620f8859058a10027bac7e31ee9424e23a8473189127ee3d389fa9f0b0d2c7c2509188c24232847c57b01d1423620b908b839612b2844cfb916a20d2c80f508795b2005c00d8019136d42163098be8a10733747094e0b8cca382a840c35d018241fe8358e12a0fb287450d8959197a100c3198874a0f718945dc50798bde17c42c48681005a060c09950778c261894797ca77176e3cbc7d58b9ea0eb1c6c37750738cb21a2c70990719a8621d24f5c6651c2628b465e861d13d621d2837ceed08e611d41a2841d0cca384c30e8a33145a2fcc5418ac3160e250c4bc8cbd0d16173473b835d10e2190c4cc81f70196167426c8c4aa0db065c0588146a0d7194c2f7506986fa2e12833c2330e09419636087230dc1418e0cc903aa0c3059c201496b872a2b547a78f4d076a2c4c3098b3f1f723ea434f869d0912006c00b801912d5417e03c82a8a0bb410c5848fb91cff3ea434f869d091239fa82dc01913912ace5c08ab3165941361a2841d1c26194c82b88751fcb3f945204caf8d26107442c8caf1c2619a44998345209a22d40018037153e23f41bd814712963fe64ac840292670d1420e8ff8921718bc1a2841d1266242c3178345083a384c42c8669195e40fc82b8875148228fc4a1894d12b232b41ae8403119a02ac81d88e7032e034c1bd8629170124ce3178345083a24cc485ca33145a250c4ab8cbd195a39dc7d3835d08061004684887310ea07dc05582f90d26051c47d88fd11ce24b406982a90ee626644858007209e41663148b0692670dcc3178345083a384c42c8669195e40fc82b8875148228fc4de894312b232b41ae8403116a030405588e901a618a449950578d5e384a7fccefd146628b44a189571ff141565758a690c5e0d1420e905510ea290451f8943129a33744ac837b1c26100c0cb8669207541565548aeb14d218bc1a2868f209a2f24829ccdd203d414677e8d171de1413e3488693068a10748268a33145a250c4ab8cbd06ba100c2008873018a33d2826c6910d260d1420e8e1310b219a46578c6d11a231244fa904d10e6290451f894312b240ec201504d868a10743f682f90fc610043d4895b128628c2657c345195d3db67b680d2a0971a143478fb9167d41263098fa9167d411e3cd8eb4a08b3ea4821c91b17c941067c483609eaf1f946044c5983fe0d82559c6850d1e3ee45f2497b883a250c73b81f71462)) (q (ReplayFast.packedGroup 6 0x18447c58bbb0406411a852c61115cd426641d871b08e611d42ef841d068a424c45b88e5131a18447c58bbb04061e6c1b086df105a002a84bc8710fb61f8443a847308ea10745198e131dfa216433487a30f3620ec84b8a750e9629e284bcfc30e9642063088bbaa0f321d422c8acd16fe2cac83bd06f1f522f8a837c6111781418641686e0a0bb10747098efd10b219a43d388c89fff0b4c20e834507623ffc822ca41147e250c66e9080a04303048354fff80920b4c44d8fff10963c5a7ffc8710a8a1f6c1d88a6b079e33d2776c74b107533d6313883b1f162eea2a2c62717810b4e024834505a62d345698a97112e2ce423084111dda2cf42a286850d161a443478b3f1e5e2c4c7dc8605166a03bc1cb901f06f625044ac89511ffa33d452388729e5f0eb47ff4545912e2ce42088461152e294c569834510ea28fc4ac899d080215145a085cd0caa35c479745459672118443a8a47117e435c5898a9714a62b4c317860b167e15141ca8397166a3ee4082869f005a04bc0988fed82fe07522a2c3450822118443a8a3f12b2100452388bf1482250c73b890905821512776c2d3169a3bb434590ac9ddb177c1698049169a225c59c8461152e294c43a8a41147e291c4a188bf21ae2c4c4208b411dda2cd41ea8b3b0c222cfc7dc8fa9020a181c24e90ce9ddb0d14208846112b2100c0a1813d08020e5c6e98e7706ba0bd40f082c11fd90b4e02482d31dda3f867f08bd6a0230f5441d4ff38c162f9a7f4c5c50fb620527f0c61b17893bb61a28897112a21047768f9108c210441d58329095625c44b7896d1286256465e835d1cee3e9c201887510e633dc0b181f703361a2c3f187d515622bcc7f98c489f233f445d04eed868a2f4c5f88abf14fe2c0c5d68eed0d16173432a8461082228fc4ac899d080235c441f8c0e9cff0e641bd467193121472333cc49119e199c4838fe885a70d142ef82d30ce22b1c5438bf50d1639fc5d8846108220eac43a8a41147e291c4a18959117e39dc1ae8fa70802100c86b84ab03ee04f40a1831d1fd939fe169867117ea1a2c02485df113630644858b2f07ce39fc5208a45128625344e3802d178a17143088be721c220ec5c1847107323e448578b2f150e2c2c1a28fa706be4084060837b025e2e0c0828fd38c222f9a73fc04905a619c45fa890b165e0f9c3458acd1cfe21d248dc3b11afe3e9c63646718bbe012444b88950ce23f845208a3f148e250c45f901112363e4e2308f8d88223e3248dc5df112e225451f8a411286291c45f9011148a271c5218e35129a0d145d28a6115c62c6c345891b1e362dbc1cc837b06f23e4c7d3822b175200b45cf85c50e824084101825d1fa6333440e502181de0d141af8e77018202a420d812b01a606e447486bf0cae22d248dcdcb1286225c1ea883b0e36246c0168b9f0b8a207440a9021018241141af8265107e2eac6cc87891fa5411638d820304ba3f4c38285190a22310c5d15021825e041480bc611174540464ac834517e22afc53f8bad08c210441d584ad09560d7473b840308023e9c0e4831d015607dc7f6c0d311c6249c4548fb505513f863388049112a225c1a28eed1fc2118420883ab065221d425586850d163d244b88b230c0a25347dc80ef06f62dda7f0c049112e19c41f88ba516361a2c43a8e8f08b20f547d48fd7974618445cf4eed97e236ac5d64e4f88c221d2338c049112e19c452388bf21ae3e724b5c6151745246e3ea90c28ce30ec444a88970ce20d1443a887319ee1a2c3498ab115e62e945f8841121ae42cc3f18971119e250c47e8d7f06ba03140a34671912a225c2308ba5175a1a2c48d42d38092177c1a2862f05a621047eb8a41147e290c52290cb1286253471a89c71762226c4858b2f07ce19c45c1839906f603bc41d802d1f2204bc7278c008ce330644ac8a87161618bc2ef83451a0225ac7f08eed005a2f142e28fed102a19c420d90609fdb171430886bf17ce06e46e24fe198321f5427e4fd7950e2c2c56385df068a21d4684887319ee1a143498be70c0a03bc4858b2f1f722e0c1cc837b203e408462f89591f4e25b47f08bb111360f9c60c8d0110761f8c3ea8f911892300449482031f760d7c3639029055202ac2044f9d8c4e2e7a4b5c6850d1e25aa776c3251f3a207262cc34508323162169c04908c211c44208bb105a6242c7764f9d8b8a2f12776cb2f08e239fe5c184591f522a165f389eb8c222f124b5cfb917cd246e6db90c29217189c5e246a58bde17b485c802f09ba1944035884b0b5a158a27ec84b18250b4e1e788971705012627e8b4b05a6214c44f804907322e041d88b2d072a1a945f9907308b24112481c7af0dd91a9627e8b4b05a6214c44f804907320ec45c08b2d072a4172024cb4b083a0d14352804917aa27ac3328e13145a255c65e8403080221cc48188748d4b2d2c20e8853068a1a945f98f4320e6384c2388a331702250c1ae80c120722cb41e6907892070be480844fd89fa0ed41d98b131e9a0e54169890b1682240c839490b876625aa481c459209113f6799861d1dda0b4c27e8a3f19ba384c32c890289fb3ccc30e84fd1dd901268379017009113f61698853113e129427e868b120741ec352c5df009224cc2ef8049121513f61f8887508b241da169c6a512363e745a58c1d17aa13f41ca83990756) (ReplayFast.packedGroup 6 0x2f024bdc6690cca3dcc3f08bd284cb11cc23a841d1c263bf442c86690cca19645348aeb15522f4c3d1879b1e7a3dcc5e687e110e229045218dcb12f638d4680883b103a1d2c5da8265179e145c38246a588e210741a283b10d4a28cc5168943197a28c41ae8871019e2dcc5e98bcd079e1f6c7768bce8d4b0d141d8905108e6107470988590cd2199432c8a6915d62aa45e9878b0f463dcc46887e1125e21c45208a3f1286256465290632165001e169841d10a601241a285df000e228435286850d161a4c34789f51492298c499904d146628b44a1895706ba3e1c2014a6387560e648544a49876241341a283b120a21a2c20e8a331472250c45f9047211a2b8c551904e93eb118478d8a6315ca2e945d18fb90c062c6c02b83b10ca619dc7098a33128628c46528ba703e61d5464b46a58bbe10741a286a513ea41cc43a8a41147e432c4a18cdd1c26194c82685ef072a03041b0820310761d545d349f5883a0d1423a847308c23c6c5308ae315462c6c1ea883b0e361d543a78ba717522e7c10186c11236235482e8a331c06250c3708c7106c126ce06085f092371fbc28b8df51a451a961d886a510ea28fc66e904c8d4b11847ce400780920b4c20e8853068a226c00386850d161a947a48af517e2246c4fa8b231f722abc5bb80c108e20e64858835c92371a2c5798ab114e21a44349834507624144827847110de29248498b77146628d41e789431c6a340448d8fa70f42400a352c68f0d261a2c44d841d068a1a944d98caf21320e6482b8933146628b44a1894d12ae0d741bd8403015603e4671906ca1331a3c34886930d161a1420e83451cfe41143578e13146628b44a18957197a100c20088730fc61f5403f88cf125e23f484c814700b6058c15481f706c1426600480ab18b20aa2657c68f0d161a141a28a7f16062cac5f1892d1f720e648298cae93671a3c342847110de401449690451366384c51a8e3521321e2c85390ad10962df2856c605020a212c59450a790962f8284cc68f1a021a1440a85c5163a42f45db5079864a1e8c40b5047804e00a41b05045952a2a7c7dc8aac936711c422c868f208e1ac433586690d0a39fc437869121263dcc4d990989cff2b3c56d8fb915dd24b68538b2a8d4b1a4c345889b083a0d141d890510a8a1a9482b8a33145a250c4ab835d194a3e9c2018401018a07dc0a388fd125a32f443987e30faa0aa2352c3b1068a414420e86a50d5e384c5198a35145a250c71a89ef12ae32b41ae8ca51f4e03140fb8e7f1fff189c5524e7f90de11cc349868b1e7a152404d8d01103933d68498f73123626ce19287a3128a38d440d49b180ae180a352c471068a0ec482881170d1e1a2c342841d079e3a0c54f8a5b15b62b745ba860300ae194c33986771c2601bc5198a35145a0af44a189ef12ae0d74652862d818a07dc2a440578c0a17bc05c86a4800f0b4c20e8049068a0fc40038057136227d43168a41147e253466e89591c263bf450486690cb21e8c5388af31646232447b89b3080641b467a8e7f16ed33d632c802d1772438467a49b38cb22c8c22c84711ffd231e3088bb88c5b0124169800700ae21d456684590c5a00ec01b8ab1118e19645568e130ba628cc4d785fe8c5b26c443887e110ea11cc23a8db7159a0124169800700ae27d425285df083a20d41a28a49146628b451b894312ae25e44e3904520f2425c0b0c8cf212626cc49489930c5a0584860462d8d7e17142e1862d0ba6266432184d90aa5425e04e80990d7d41e622c8b2316ee3ea483bcbb90c222f6a822c4590cb22c8c7ffcb771f522ee467ac61114f529261f88e131dfa282433486590f4629c45798f7293eb40141f3847120e62c8a4d8c04905a6001c02b889b16562fc41f3907308b211c483b8b7e80af226c20e83450762151402b9045076229ac43887db19e913ee32c8e1280af129420e8345208a2b343138fa0800f012444d85df05a610747ff89b1148228fc5218e031286263c4d78dcb19ba256471a8e131dfa2164329866913ea1e8c3cd907900ae00ec5248a8f000e00d44668985154a13ec2e287410a81015e20e88590f461e2c70986690ca63bf41a28057209a10042f780c106c209c413586530bde03041b081f70052425c35c881ca12f1f8c154892f11a2212c57f4057883a21643d18e130ca63bf41a2845908ea11c42398057208e17bc79e80c106ba0d84138826b103a1f843ed909680af11cc23a841d068a17bc060835d06c200a41358f3d04e220743f087db00ad3cf604e8f3ca0f30e548028471209927d61a28a7f16062cac1f385ef018231641ae836111a209c412f820313ea2ff43d48d9910761d2c60349b190ea2b3422c900513622a5454f8fa9154a3e2e3088aac93632b34802887508e611d422c88711136129441a90791b6e1f843ed8f8b212e28cc5168a371286255c4e389b1159e2b6c7d48aee936311cc23a84590bbe107484988d5125226c4857866b215a058602d834502d205841b090b3880e07dc15450af91aa26c42ef90c1213242b635f85c50c59426632986690bde411c0608c5918d9425e41d841d1c263bf442c86690f461e6c8238fc30e962c945bc8fa917b9411e52d8a6d1f5229427c5cacd200a226c83c887510e21f843ed9097135e250c70180578bbe20ec38d90a5212642644c1805700ba)))) (q (q (ReplayFast.packedGroup 6 0x10741a2835d018232945a78bc702c21a1435a86af0c4e18442f88e1316622fa42728a331f7218144a6898f0c062e14077851106fa098c130854082c32d3c7db8c1f194a10741a2835d01822f1c016885302c22ecc45087550c4e41ac5988e13107628cc51c83d5129a22fc5c286d708b63f220b0cfb7183e10741a2835d01822f1c44d8c1b0b8a189c8358b311c260f9c0998a370372031e4e386be808b001c61081e7008a2d3c44b8bb3112a306c19483ab0822031c4a0896f0d6e12ca063c045169e225c5d9889518360ca41d58411068a0d7473b80c10d6a1b5c4b8894d131e24b43428b4f02c217c47a484e50c0618145e3851101de1d042a08ac104c23ee48344045969e225c5d9889518360ca41d58411161e2a2c0638c030406285c39a8945128238d445e896f04fa285450984b31f7a01145c28b31037207246e28be90d7a184440f80250f3a1e7c46288cc818f031c496cbd909b3186c5e340c7969e225c5d9889518360ca41d58411018e25044b78a15142612cc7de8b85166206e40168bc7026218440828be8818f2d3c44b8bb3112a306c19483ab08222c3c5658a8b068a0d7473b80c103ee05845fb85ef0ca621a436b896f12da25d44ac899d138e13640e4813d018e42ac35f84030bb216fc22e845f189513661d584111cee07dc1a2835d0bbe2c3c5658a8b125a136236bcb4f1622284c2598fbd166206e455544d98756104473b81f703e60d141ae832912f225fc32286430286136437786d711621c6c2e1856f11d22714499c1cb01a524b62ef8acb1516176c2ec88b111d22f1c31380d2902718745ec46a58b8615d440a46678d9e22ba316cfb7183d178605480f883cf001c0f38c1e85a707cc63d41e7800e3eda0b0c6750bdd03460f38a5c8093250c1ae400b8f422052003c00700162cf430d8b3a8017001c169841d00920d140689073168205845a4889b1672002c43a8d090d0a2cfc30280ef0bc22c4c8258b35072e0dec72f8c5f0d6625b425645e18c06045c1d6908d00ae25bc32990828017226c59c8b410bbe107451f89bd19ba0e5441d8755168636440054161a0e62d040b088730faa002a2a4ccdd129505865a0841d02c103460248007152e2b4c169841d106a11d4238847308c22cd459c83cf11362d242a48b13209620ec068871b1c2628cc51a8a2d128638d465e88710fc21f6c46a8b45126a254c3a583bf16762d0c65285c50f360814195881e8a93001c135c627167503465a48659168203440b0ca3f19ba21643c5800a81a32d246db800b90962d1a003c2d3083a01241a28007001641cc0b0889b01a209ac3328e13146628b451c894d12ae32f445f840310ea342467b887303361a14333862d01362b8c50a8e7e84d703448398ba117960eac4de893310ea342482a86850a3d034620e834501a20ec48398ba104d626f443a4161a0e610741a281610a921a1434986910d1e17843328e13146628b466e894d197a21cc333862d15de39fc1cc901e8ccf00dc01c8a95155a0e047dc8a9e8c5b0d14516895708020be42018a331286411c03f88cf189224bc47e90370ba2409c0a381f7206517860b085490d1e1a148398bcb0a3e0e6449990548a93107443a8a3f19ba384c42c86651c162f4c3c5884b17a113461a086f282c341cc20e834502c221d413580d18cca0344138cd171c2509ae1d88265068a41448398a691552413a0b0c3b104ca0d14828841d148228fc4a18cdd12b2411c0688ca51f4e384c42c840308022f4c0fb86690f16234481d892f20bd002e230800b1f2103461d88d74801711c444d800b0d0a1a3c0b084d10a3e39fc82284710d0a1a3c4968345083a384c5198943145a255c51a89ef1c6a21bc316826b01a21e8c19286b5103503461a28e13145a255c20e847501a21a4484988f90d16032c0a384071466250c8238a3513de15240f385e1133109ae1b0827104d61ad430d881d178118b61a2841d208e1a2c652835d1f4e3ff40fb80cb0a911346332851e82c310741a283b104ca05845548665019e384c14fcd1706b9099630f8aea82c30d141d890510d1610740b08e13146628d4516894313de255c8238ca506ba3e9c3164161868a0ec4828886f0d2219a433286b114d233d45e9400b88e21074352900504ca28dc4e38a49001619645318a2d197a21c41a28a331286411c51b89c712f2255c230847308ea20d40b085cd0c3642ac4cc86430cce27d426c877100be3d44849416190e2250c230847308ea0d145e98db70fc20582005ca6304ca28dc4e38a49145a32f44388957146626bc4a1892108c211cc2388475083a0d14268805b00be07fc62c897b0016032c30d89f5212622dc46c90c111f2269446289170d7e051c01285c7080e1f6c1928813053e08f413b400b88c211cc238847508b22dcc5e98b1f0fc21f6c84988b7218223944c686bf1f52034c2e28bc90bae002a4bdc47308e211d422c866516e62f4c58f87e10fb6424c45b88e5131a3ea40698bc90bae184400544d184ca28dc4e38a49145a32f44388345083a28cc4a1904712f62abc57a805d01a20d840fb82030c3613444fa909289a326b44c19027133213442f44af590e20d1420e8943208e118423984750c36199e4fa866717812abe238845916e62c7c7d48ee092f719ac4bd4a639552186c5524a4995d6199484b49f58fc2) (q (ReplayFast.packedGroup 6 0x443e00a80110026186c4dd510d853e2162885c2510e3144263f588d4833f11e41bd819f10e9441e2b98856a20b02ac0a24aab885a2aaa881c47901e60dea4afc433116a257a25ac36d096a0dba880c4cd0aa143fe4a8837ca1fb22d44af843091731f4c36488b89213117c48450fb88ea3bca87cc4b102d612aa87bc7e10d2221c287ac7d110f143ce1228333062943c61218489072143be102842306b53a0e23b8ef710e5273674189cca1db119c1bc50eb8e72080c6d9cdb3106d43a638890e78e2a1ffc12850e582060752871c6c50d8e22a2870c29705360c0c1144a158652285286fc5191bd94376099812f21a306940ea50cf92fe28b2866c1a903a9389e1028e268f731ee43db806ea1970f84861c0e506d5113e226844f00dd42f61a1871d0d82324c4f8823313a2109c6508c5f0e020df485ac379033a2592859c417141d32e640a8cb9106d42c617a81e1054d42be10e86eea15b109c1d582031ccd42a675790a793a6280a84cc42b038a12ca845c37b20be119446a4e679c06250c721c6df1bc320bc1ad4ddf8ad613da546cddf0db92626439822b1c8517e621687a710b117963638347133d14c63cd86c10e3a1f6c54688710a621bfc7338dcb140a1ac440a45318fb62a34438871d0d821e6c298859f1bc228145018e0319ba1b7442b84cb0bca26242fc851c8bcb15cc4c185e509ed42261e4838aa0eb00ec8444de18fb62a34438859f0a6200ec439907503421c74360879b19d2205445b898d1bc21b744eb8a350d62215a6f0c59f09961a3c28e4a8d8fb61c74360879b148228fc5218e031b96337471a8c9f0dba1f0c6878a8d10ae21646748817059a07642b982ef02e631b4468893712220cac62782068a631f6c38e86c10f3637844388a411486380c71a85310db937863ed8de10fb61c743cd908b212f14dc40a508b80761f6c38e86c10f3628145018a011c06337465e8c9f0dba1f0c42b885910e60b34278817320ea422663690629bc31c74360879b19d228145018e0319ba1b746f0885709ca2bac841c6530bd941d63ed871d0f360bec1788d0f13b6205a834c1ab021d418e2cf81a11891417e1bd82fb06f94176062834906b9415e21383ad1286380c1b1835b019a031441783470dbe1b843d287a709d2319a677c5ef0be206246774c9d9e723272635c6c918d5415639c8836a0a3006400d803ea09f1a5c69149478766251a826c7f70e25412e3a18836a08f181c2d9852ea08b13942f64e238a0a388a81dc69710e140de34a8bdca06717343224c8399060d72802c1db05820aa20efc1df04113e460f9907492b7256c5208f909f931e6c40f4fbd8d9626627d3c79b10293e46200876910e53e1e51689790c8525764ae8a389ea3050c09e80d29aeb0eb46ba4e7f89ba1422714c735040638a271bc8711b6e1f6c6024df59b1a346c6db4ddf93ae25f26e2c03500722ad467ac20304f133a604e809b1039338e2398ccb8fc621ca3e2c7c519d132be80a820315ed2bd670186de94b310243bb864a936f280c40a495384fa09e4177832e918b1b244cf44bf8f121b7212fc3b307562eba02bc3f1008a2dac5998953118a12fc44d8b5508c2097c342868b0d1e2d745ad8057124628e466e88bf14ba2c547dc89b680af194c3328b590bde18142f686030172015c08180e3024e056c63d86510b5a14ba4dbd089073e2d4212fc89b16aa118420b8b3310ea290451f8a471c06372c66e88bf1246216432986650cb21e1c5ac8b5d16ae297458a85ed0bde139406c80e3195e26dc57a8c7b16c220ec3aa825f16bd26de56c8a590e361cec5af86ef0a0614144db821500dd32be2308af518f62d843f28cae98f71d3c41d4af5872a1aec2564a5d876e424212fc6c120ca1c0412e825f095512fe4a9804516d62b5c54d8a5716662d9425f868b0d261a445ae8b570e82171463d8a5d11aa2bd45168cbd10e61f54657c84b16c529763f1831f14b931ee3478b5b0d0a11c45a88fb918b12bd65578a73119219a43d0885694e719ac210885a897f254c42988a1008a2d944628b6b16662d5c3a085c5005a2bd443a8a41148625346e58e3514e620543cd8b5f0c4e2c541f3861116b620ec3a58b61097e1c143808511105e181c077810507022d4225fc3e7045608cc5a881051b8a12fc1c84a7396ca21d451f8cdd16ae1f543ed8b6316c2189c58a83e710761d2c4258a7295eb01145b5847116a211644a988c510a622845ab861116b62bd462cc62716292bd61e78fa8955f107c555c7a310b12a36687879b1bbe327a4d2c27b04f20b1c1974953808a2dac5b488c5112e22545b289531349297671b8872934b2d542308875148638d4599832916ae1d042e289a5103929263a586ee93eb0edc0e584b0938b08cc7a349bd8d9a08bc38049a58faa20fc5b1497b8bda25d626f857d0a11254e345884116b9231602286d796ce1af63128b5682c311848454045800e058402242638c222fa20b0cb4f02c200b41d58bb307622cc41cc8b85072a2f1c30890dd17d1098625f8fa882c32d3c7db8c1f02c2300c5358a311836332c44d8a391c263a4c4258f2c82c33edc60f841d16222a340b08ccb1472384c42c86531e5a19943c38bd9178e17bc31385ed1662140c28280d901c626fc03782150dde1d5460d878b109630520b0c1611259079e44d8c1a82c3) (ReplayFast.packedGroup 6 0x38bc1b98df71be1478e16582d109654786164832ca3a3474411351d58d821c028e1c3c918f5391e3cd8b050e9e391a8bdc7910d86364436f8e63881e07cc1b44dad8cb239c2526c1eb04450b4e1dc9054812b2b741698ad5073e02545268b0920aa286c65e8dac9b831e7c4644a9188ce1b0439182331d421c02526ca4d012a0b4c56a8add08ce2254582883f23c61e245804a4d812a2b741698ad5073e29345208cfb20aa2c2444a8b050faa4752526cdad012b2b741698ad5073e119c252886d014a028c0418081010a2c348e18e630f361e445828b0122f620ac38d889f0e9e20e457e8ae90d8208cc6e087ef0fe2025452091df23c102562338a910142027c04a8a4d129a372c876837f0e060d341a780ef0a2a04c44578ad101e623626e0c74f1b822bf2731d1c3161a0b4c56a8add08ce020c04084a5010a476c16a91e51602479c58291e910e628fc66e8859082e398a8f4c86d014a028c3e887e510562bf43a7889ea3cf1f548f151e58102020c04291e515b9478e7848eaea3872c3436a806500ce1f3c56e8081010602143c391e2a2f71f443fb887315fa290436087231d6308cc75842d395ba1b5405280a301060204032808500ce470c58282d30fa245ec584875b105622543c387cf23cb2c348f1d1db23c3212c16a51db8cb2351c8ef51d18146027c14d81eb053145ee56e91c3160a0b4c3e883a323b6286c65e8a1d13a620d42338a91012a29348e88afd0d821c7c3f787f115d236b45868d971dea34ec46a917b085210ac46451df8d1634ea8eec4e10a154746252886d014a028c3a8882b10c6227a169cadd05a62c241d191d1148233ec8edc8370e6e2ba28e8cd4915b90b4e56e846710e6470c582875b15ba119c52082d3198e2b62169c94d12863964051809f072e0d0c8b991d104562bb414a82d30bdd47663ad8cc6a3af199449151d38c362bb28e8c94d1286028c04f8397068645cc1158295053207cc1f48dd715a1470e40784a510da228c40784a510da1b548e88aed23a62b441f491c3198e228438d875315d22bf43ed86c1233e1e248eac83f1601474e36a91d10c3e2bb28e8cae91c62388672c80a3013e020c03280670bda17bc284802109ba181c7078e211076089c3a982590521473e0b684aca39b03041ae80e515b1472e21391c986860d728e3c42b238b19bc42d51c38142027c0318133026202e407651c187460dfa64ec321193946fe3d18327102d46f63f191bb88ee21ca8dcc3cb1d6546de20b88588b2b16542d1881498f3119c63c4c3f8e9a30fa8dac329096546ce1b680b91d2146c616584aa850f0e4c143838ca35f1e4436f51ad9346171a8d5ca1f161127563cd89d4a35327845218da4a34f44c425651a58cca387a634c73318d1468e74a86652343280c66e8e1ea33f17142798815214e1b726e0cea11b8137e61a183451bf22b727afc5d31ebe451a84ec347213946760998131017204528cdc0e50bdd3396370882f06bd0c0624183c300d246640bc817f081a131c426830119ca0da28ccc3c306d5465e20b8b6c9adf1cec1018d6f142d46563c48778a3272db45ce8e61172946461c7913d0719463e00f80eaa3170db41b48185231510ee21d843d00dd46361b683690dde1bc40c2858b23170b9c0374ccb85e2332a8c4c753198d461e42b885b0f421084464518587be0f8402551838626128c047880c98d31e2463451818b1a06240374fcd8bb23f320d1c651109e068c0bb815a9bc3380c4a18de10dc145fe3a8917d848a1c4a6cbc7a51b2d45ee8bd86af10b545ee51c88bf0d6e12b28bcc87319ee450c1798c48a2ef00ac01486e48f5301844fb87a8a2eb1b646f04c85987a32146c6517386860e5c1bc51718fa62d8a8b7c9c506f20dec11980f5164d45b65998b6116a22d945aa8a0f16a527165ef89c5171932761938c6e8023004464e444f8022113a828c01120a11f1600887c48f7300443dc4cef802233ba80cc01120313fee0088ffa9e530044794408980220222043c011010d00fe008803e81170044045404180220102791c0111e45010e008804294ab004452a4e9980223a623e5c0110f951ece00887b29d23004474847c180221f02224c011089119e60088678992f004464b4c73802231ca037c01100dd42f61cc90bca2d7162c284516985be08a28b3c17b02b50ace16b82b29d370e741a18e9b106d45962e28ea4a2c7109c43051618462404c380515f83fa0d1c1af515d87960e42138c2711949456e0d58110a2b31cd485651578ea2342a8aac423040a0d8a8a9c69f0c094546208834513e1453e34c8874a29b04341c940238a62008a414c4c7105222728a5c7e510e5452618b84aaa28f1a5443a51458d961b3445751438326065443a5141879a44fe0828d0ca27b0c3c129513b8622094a89cc329084e3ae289bc839071544d6255913390b244c666e896ea25b0bec896512f83c607641ad512d85de12aa895c65d10b534fe5208d3ea2530ca4893c5c5103935f60778d7ca24b108c1ad9123858e12aa890c6651c25447e09590cd0c0944763a88712a237243c10451198b3e1bfa88bc96f19ba35da88ac42708ce0d0c1cb8a41148e250c4a688bf06b60de4889c25d221f109c2554d7d837204aa4e6c39708b635f200ac7d510e5004e0d281148023004c0088015221e2732888c2031cad))) (q (q (ReplayFast.packedGroup 6 0xe6c7394e278f2a389a718c04502f201ba717c25b00ad388e399919e9c2f21b402b4de58f363ae26d4c7331b51377e1aa8056800f21b40034da7876643aa682c099218131a653c8fc296231b0c8ca4b0d87564542584c7bd1c452c163a18f3096031b246d349fb8e4627ea57cc72721bd2bc63618c6895db1ffc8bf4ae98076418a572c3cb21e12b862668dde81f7065c07d40d1858a034256ec30920452b662d691dc856707b41594ad1817a41a24dac0450032005c00d89b4917702f48ad4319808a005c00d801914a90b565a582471811028e06c80be81270114682408580323fea041cff317ad01160228ae881030d2c1be4067878612341c5406588e23d1a031c01d042e3a42022c04515f201943128b090eaa028c56e80631a422b62031c625161201940228af90eaa3514049806315ca019c58684270c4a2c2403291b3008a2be43aa86ef03e6020c0408085148228fc4a18cdd1cee2b446bb40a38c4a2c2403291b3008a2be43aa86ef03e6019c586806315ca020c0408085012629044a180a3210e0296213809e8147474c3128b091c2e39a204fc3971bc9024e3128b0900ca46cc4478b11014602940228af90eaa20ac3e8806315ca020c04080851c5621c4570868b0631019e03288951c75019645d8081010a019c3128b0900ca14bc0498b0d10821aac719409380ce2c443128b09160a474c0318ae501060204042809f1602212c42682d515c2118483991f315b101960228af91176474c281806700ca018c0418081010a39643a586ef114220fc420880d0d563df4389852b03d609a40494067a3a22c1404f8b0d111238ea032c06500ce2bb443187cc80c701940338e3b00c646cc57688970f99018e71d889b1c762c140318b0123d6027e3c5809e80c722ec8fb808500c614bc3088e2f15e1018e45d806723f20d040228af91c761d2c3778e31008a2be43a58e5900c6024c10b85ef10760f9c0174e31a3ee22ec03391f906823964040808510961aac1348e30a3f3011457c88bb0a06474a8fbc8911c7547d6062835e9c0f171439387d31c0e437a45dc8bb1c6147c63478db695db011457c87870f6a2bb28e6c105078e0e3a8d9c04515f21e1c3dd8aec917717dc45d85ed23a546ae74891b3003a4642576cb0d013f027c5764fc58e823f128acc41d221943fe067839b06b9287e20b8a14813f287c5848ae9013e47c40228af91c1f1d64133411988ce046469d4df78d22348a6f8c0e51bb30f741b64c65883a216257ec21d15ab0f5c1b442698bde02e4302426787d220ea04fcad5013e099c584874315d1099e56a809f18ca2bf40228af904ce2b7477683d51cd1099e56a809f18ca2bf40228af915d21d04582888f16221c6c1b98df11bb208ac38987d110e2291c45f826704d2020c04080851dda39a444d83e115ca421c233910e9bb3027c38d8ad515d21d04582888f16220dcc6f8889b15ca376469d4df19cb21a143478af10bde20ec70786049bb329044a68ad5013e319457e804515f22ba43a08b05111e2c440418081010a3bb4734889b07c22b948438db988ce45ca632c72f15d12b4632c8ae10633213c16a409fa3562b54574809f23e10286382834321fe278a04fce59008a2be40418081010a385c843809f160a1d5444d8ae5189e109c1d58a33128620ec1ea8add0bde0d0c8e6409f810a020c0408e17210e045c0228af915d2028404f85c515a22b9444883e7162204c4077883b0e962bf43ed8815140e28145788df1129a0c641cc8c6495a3311c5018cdd189d01160418081010a01145888df715a246ac6dc8889111e22445868b0515ca2bb470b90871bb228cc8ac8dd91466380c8d58aed1b7239646fb8ad107d220ec38d875315fa1b0482286dc9bb3021404180811bee2b448d58aed1c2e421c0228b1111222b944448b0d1b72313a576cdd915d928be5178a02a3a321145805159a2b22b526dcd1ab008a2c444448b0d0f3636e2856d1311429391e1cc82031fce331473b4e4383da088a710c427215a385651988589c0b275c6fcca23106d37a611f838a9bb7274c4a08e429b9312b425982f10659371e1a1837c9b5313cc33289d49b471b1c0ec86de812b12346b14045808a2c2404a8de894331fc443982fb23a90c666fc83431f562b7204aca191436317c50e8941010a020c0408319210e0114584809515ca028404f861d0c2639645768af11b92371c56e83431b460f8c56a82031f120d7a6d1c0a30142027c098813301de4734702837a9433021404180810632421c0228b090c522b4450c861d106e184c5768dc715e1286618c80451612025457286d500ca1c6c39c8ad507c647446d44319808a2c2404a8ae506322bb4050809f0c52385218ccddb008b2ba46ec8aed1cb2025457286d500c6019c6d18a190bde225c44d91f5161a2c140178e470e660c6450387d5160202140418081210e21b41f3883b0ea601144268ae0863302140418081210e019c36a8e591432028404f806315e217bc2f680c1005e139408b8dc91be238841a18ad504063f9c1cc8318a3eb2ba46ec8aed23e7385c8f8c62715a1368e6d18afc9cdf372c7374a19803e28628f7c01f005d47b66e688789b4702545728da323d7225c5864da3812a2b942988da2a3d3199442b4e2f81020214301884b0d55025604a8e2f2355479608891909c5f) (ReplayFast.packedGroup 6 0x2ca2984cc070a322f02983cbfb1c922fe28f8cc1918422f9c6098c010f121b7468d91f0a60b39f45fd86c917f14c0e5f4860b17b14c063478be4a5ff1b0c6d352fd86720ba297dd085183d4be668d86dca5ef1f5450352f58d3a3092798cf310c16185458f4f319e622f22979cb7116fe2df474a8b7a9357313c42b86651741008e01189aaa5e319dc2f752ef981619745f6445580d601b422a52ed826628ec01652eb84060eac13c52e98e3e475465d8836a5cf11b42378c48a5cb08c4971c7e90e01448e00c9122a0631b2481852e186761d4414c529180de4a2c94852df8b124a2a96ec353115d4b6e0848608a5b3084464a52d7986e03942f785891d32113c96ac21906e14b4e30186050a52040c828447f80fe259c23f52d1986e2dca902d20509614b3e3a687129edf04f47b752cd9c521e2485452cba2623e32964c04709ed4aae12783932556180479252c7883a3194962c95d08054b0e41086eea58304141e68390a57f107477552bd8396109c6288dc8a577090c1c952b98be22a4c0174f419e824ade1218390a5630f4495b4887a5624aac24b888725361c6295bc499256b04041c8511d8ff64472959c52700854aae9588393244a4a4c955803ea56312648a652af884e12b2956c3d1005a04aa952c5290916122495252ab8a4e1c62891c017003626fa13ed123064609f2954c339056d4a9e245809307861224828838ea54b006494d52a3900e201482852a1921e233294fc7cb10554a761948eb8a537149c294801700853c2e126801910123c2a4e7c01b002e00644e75299882e423493e896ea52f14142f64e919d2203ac0348222a52b337476852939012202c8284913843e462c37941d983b20bd416089129383270435f51098fda4422948c0e106d54a3e123838ea51b1974324528b888a110c03752898bde17b40c2858b00dd443e213912d09560d6c892825d122708ec4898208a147109c4b88a331482443c2568c4f1aee0b2c8bc816d21454a1e2558d0306b54a161e2918a87530ea458d83a3162d0ea61dd83a916dd4a0e11f8040812b091c04a528185b20ada93fc409080a0d441a98421083e319a93bcbdf17ba14c493b4e498fca39246cc527d99ba32da93dc32913e949e610783689eff1c4c7bf8714a4ef225c5f35275842e1bca1faca41147e235c4cc83f50ef50ac61588018a4e7287441b5271849a08fc3b0526f8fca2f7a220c439086e01ba21fc441087e01ba936c54b18dd38763618d910f223872935c483071546c616891b0a2470b348915269873e0d3411690eca4cf499c5a1872d17f1499e38f8739168946066008739169901160229180a30b01148c2518b808a462a8c6c045231900460228010889f011422747c5808a1f123dcc0450f7133be0228ceea033011480c4f29808a3ca200cc0450031005e02280168037011400d4f41808a3d0274cc0451d311f2e02287ca8f6701143d947c1808a1f02224c045089119e602286788a4301142904c97808a325a025c04500950136022804c8a0f0114283406f808a01ba932c2d121f9318e396823318c620da931c71f040a327c168835aa4c31b0438f86dca4bf011433b867300dd49760c090c2a4b70ebc6205259878e49160729244a35f1b0c8d7525785c6089a92ac3d11f51494e1d6905ca4a30b941b7505b808a006c82d524f8b6616dc6d8524d808a493435186a1002d493602286a30d4200647a089c8a497011474c87cca493011410e90af0de2162c8c552479836119c5d64ca19942317c915882f06f910ee022843aa48b0114861836d0022490e171818908a5490617382e506e148fe89891b6a47b03841ec836aa47719947384ffb808a0e3c38a8ffb0e2548e610e836ca46f3adc40a508fa11e423291ac605246702e4087431186220942918c879245f37348ea4db38e6236ca916c8e511dd486e1f28f0516c222445b5889b16ca28ec44b921aa45708cc3978702a45316b42708560a44f1d4c389522582160e4a793c2111e4d488e00f8110a1e306ac87852218f162d8a90fc7490e2548763f28b62a4372d7c2988b68a4330ea45a85217882e44aa489c91312194856214832709554416324864303364412909c109010d423e89889228b4f169c8475211947e314a907c47106960e02906cdfd10ad482e02b8b52a413090c6b152078c162d62902c1c31e79480e7158d43236d474e27991d2a403186c5ab51ff849e1c4a43dc99f147e21ea8fecdfd1ce147ee2d98092a3f31f9469b51f7a36e47ce6a18e4e9ae732f44bc887510e2190c17f859d1ae547ae12791dd879e0e2a74ec6c31d39474e3908d36a3a32d4c1a58b50a367223c5b24d93872e364a8cfd0cf10ad46565cb8b91166e2e4c56f8b6d154239ca8bfcb9104062cda8b8c39707562cd28b6cb5516a6105c8b6515b972e1e6c5c851518c3e2c52878c0bd02b543ae5aa8b51162a2d4c86fc3a108b64232828c045002e4142732c6c11cc943065b2917116c142f65e990878c362f02834c61b1779418e0818604a06340c46f650258c3e2cba811c2430715272e02280190036005c4e54ffb8362141a042c31101093fce08686049f87187c58b4f318c3e2c82042c04501093b2670588569ce71e6c85e4e6986aa38ba45cc7291171385e12d8e16800f0d540034c79874231e272cc74b204938ee3b28ec89c67)) (q (ReplayFast.packedGroup 6 0x2d4c3c892fea713304c3f28c0aa6cb2eec5ee8619164932165ca8b91173232145cb535d87ba0daa286c84f0a19089611282e8a2171d4c885535b846631aa61acc3517020e5c5d74c35985630d299dcbd9264b187460f52f58c1e18845db51f1a6ba4dec43a8a4119f620dc992450d908214340d68a668a1b4d6c423850d0ca206d424f84a300624bd4272804f0a1e006c036889b0e36211c328869d23e20f3c22c933b0ea612e4111836926ca4e1e02b8b8aa3e3300460986c323e14d9602b8b9517222e249b28b96a6ff300c5ec8c15178e308460d93658d8636a297ac847036a127c25192f50126414425d838e896f02ec25b535b861e0c4c046935b08b2211c420871926ca139438d937f0d0a4ce6982892d10ea290451f8e0319ba12fc5409338a70b4c148f8930f0a624c4225fcc01182612fc60c5383950221629c0c841108e3a346108bb31e324dec62291b6a6cb4d94420830f108e0234048850d00621d6c2878a67113620e4036935f0ca2126c1c782230d5a0da408280571716187c58c536590824d6c18783130e32211c046845909ca1c6c990937f0d0a4e0443a8a411c063f1c9be8e3b26c94e064238812a6ff14345338650a6fb2efc3108bd0a6f73c446104a67809e143c00f8a66a6e7211c44f53658c3a2f329afc06b00da114a9adc4dd009d00c64278030856f2e9c2138b5e80630adc79280190616024c01893578dd607c2792c1b5035a4d943284031909600c2650c329174d0a2e3148b3082b7116460186e10c523a4c598848901ca4dca018c28b056e39e4423808d26b6008400e84e50a12142c035806d02b619449ab8f2508b21c6c65081f30d0a2104982871b0bde00c43ad820f1142486c43a8a41147e380c66e86e117222ff45fd92bf180100c60f988410e361d7401880e511364dd49af8b9117f24de65d38bfb16862c948a593779f2a29729bacbc526e3189c597535fa60a4d7a650c1f31082023400e8e8d1806305461091af0f22275c51a8d91236e31942078bb316d6432c244820f021e181c6504f2583e61a14420930508b21c6c3af820f2642227c244937310ea290470186e117222de4600937116bd0a2e15b8e79108e0c3c189808d26b6008400e845909ca1c6c284806b00da4d5c0ad81f30ca221043428f250a5618042f7828b0e9e1d4c0188ca901ca2b0468e936b95024dac6004d1d9a3a1b945c88bfd16f22fec5dd936f8faa45926fac62716610a2e42081f3061e116438d936f0ec6083c145838f26e621d45208a3f1c0633749ba8c1d1802304c6fa8c18a6eb2a043728859172210745af537390823a3460f8b8518422dac9b8c41d1d354dbe3a88031113e12e49b6d32314ed4dae609878918314da65a18bf917f62de48a593679b9a39829b2c84b1cf14d8e02b932717314d869b08875148233ec9938b4b1c2e2e629b0cb4f183e2dac1d98b4f181a307c6318b84a6b70adc9ad535f9d261b82990d321183d3a4e42089d113ae32f451a88751d1a3a4c610535d93a2275c65e8a2310ea20dc60f535b8042013c1a086eb0afa4d5e9ab9359836a06b432853578032024c9a7c30b03e14c6624c8497003149c699e90c580ae2e745c88b930a622e5a25bc17902b50ade047884f0122211c251849f096e4c643758505268e0adc34e935526510ade425808f0122128c15b849f218a4d3c93893558eb2015c9a9cb890c222e329a8cb5b255318445ab52718ec249c495483cb071e013409285eea69f1d54994533d80ae2e6a994cc2f20854aa63b09271079607c49548290a18b023c04890c50ca216b430150c589463ee4862524f80ae2e6215bc091011e0074425824d03e2493c15b806902b619442d685b11b614c66047884f0122211c251849f0042007422c84e50e361424035857d02b6194442588410d0a1a749278e4711364c626cdcbe9181a366c5e34e478e364ca497d4d29868a34a22abc41d1c8d12de010933d0dd612dc2ab84d081db04bc098817f01d94d363648700a6972e4c5d48b6121aa2c9a9a1cb97175a2d947978b2aa66b2f443648bce896f4cf4375884f0122023c01088470946127c99a84d1079e01b49a1869d10960adc0f88389112e01ac3ac802d003a12dc1b480ed025e015c9a4cb89171a186458c5347a5164d161e18368a687023c9a0c021003a19440ad806b06814cd642780210682023c00e9334a67f30846098e49181512de22a84b70262018a99ec021009d4cee423884b1082194498286850d3a47c4540930310ea290451f8e0319ba4ce636e8857266f19945e6533580d6056c97a865099432f1c5a78c151842300c5f48c0d170a2cc428c8e3b046603d41d28ca113a14cce7018dcb26624c14996533197f62f745fc8bbb265f1464580532d8dc238ec5b18203168d4cae1318bc6a65330bc99053279e9a20da992cc1117fe3a7460e532387b2430a990cc1117fe302460e914b1a3638ea98fd31d10e53d5e7ab8c10a63b2fec3f28bf8a6371c6c98cca8515f34c1454091f9261238dc5208e031b961b745fd8bdd17f22be45dd5309978e30546068f11214e3a528fcca811836301c6078bfd17c64c248fc531798421a3c5f35315a62214c4989c68f17b94c463478bde9ce72c3c5658b4f180630345b58e7317094c3e60d868f17c54c363828bbf0a322f82985cc1b180e39246074f219e42) (ReplayFast.packedGroup 6 0x126a9edc459197e16249ea93da997f015c5ca8b9317322cdc5ce8b5317121f941d98873197e412a9edc675113d4f666088c1d1786302460b92bf27533adc74a53a1971a03d458c5399806600c245cc34b11714dce1e3836c844b212c11251e592ba1002897c41d082e2d52630cb9b1706302c60e8c611699391e5c88923174d12f673f8602844b00c43268224870b4a2c1b842bba5160daa112d373070a00c42c48e7f225e211c301867524be17ac329845909ca1c6c2848021273222848f282bb0ea608948c1910a844b391c25e84b904494e6638d875b0e9e44f444d8459093e126c0d88ca9221f015c5ca8b9117361e44887539198064e646105373806216249b0ce7f23250e1601885891cfe44bc33b88470c0619d42f5865308b2139438d808d06260c3c9b0801f00421c649948385113647969b5910f15090e1624d81d511421d6c0168839070a47929b0c031263f162428444a38122128a897c0310b12143a887d30510ae28cc5168e03197a4dec36e931e8063212c0184de3874620da307c759000d00c64278030861737348a540a3a25e443a018c84126e64e4405186eb0062211c30785030a0a0c2c3a58de3094602440448e790a164e343568f258bde02e43034de389124f549aa93a727410c2e051860f0a0a140c423937327221bac01884590e364d849d484a3061e0c140448de306161a14792936327b221d451f8cdd257e20dc1ca85ef0522036402652bf9732304460e8c17257e2d9a9eccc1f279f4bfc41b430b81461bac9b9860f0a0a00c4281884727224ea42518089012239e4182830b0ca205449e7806ea7534e449d4848927224e84994538f8faa4f229b0c0a30c1e1414281884726e64e44375803108b21c6c3ab874927b2128c044938f0d0a4d846f1d28b1bc54e3e9c884a301224e3a9ecd373272200c466b93a9a7524ca29eac3c300220da29e7c4b905d1335e9e793288c1f211c9b980a30dd6183c3aa874b0eb24c241ed8cd6a79b4edc43a8a41147e372c66e93bf278f304c5c18c0b1cc22d329dfc85b0cca2f447758bd2a76f30546108bd9178e306c8d18c0ca58f0d149634f25943a286c66e8cbd10ea1b5e5ce93c71841183e4238f2526e6028c01884590c1e1a149df93cd27aa1c6c36b862d10ea29045218cfb1c6a4f645ea8c11276e30729eccfc7106e0e7497953d58d0a1c6c3a6924f264e286c02b8cbd10ea2e729e6c6850e361d5c3a49361a6c2015c7408b52a77f4dcc05186eb097212ec1b4460fa722128c0488e79061e0c4c37584590ca212dc25a860f184a4e7e2978602a327180c9944e3d9726464c59b460f8c1e1c6471e92b29e4b4dcc24488472722028c3758031277e1d543a5875927ae4e7c7929355079e335a792c4890d3a272c9538f24a73f1d2c1e786eb0ca212dc1b6939f26a94efe9b9939100624efc9d48c24a797203418c53bfa7963092307c7490e9a4f5c32881352606183c9df8b9a8c1f4f549de86170c1e2ed2815d02b16d54f2e9c89373006212249e5939fa73e4f329ebc57d09be0d029cfc605273e180a9eacb991822305c5b383450f164b1a9e9cb930fb62e5a9e8c10b007e137430153cf9f7229da9e6d0510a5e18229e5d3912536180a9e4ca1d1436337465e8873173a4f1e60a8c1b257e2daa4e2cb75138a2cfa9e2d28b06dd4dce4209372a7873d3c41b5373908e028c9b993c18eaa22829dfc00716d14ef65c6800716b54eee3068be0a7732f1c3068be8a76f2f0c60491a3182d4ed606d80bea767307c6088bc317ca30248a585192763373458053af972a1e2c5cb539d982a1e2c60d5391811e39e49ac531b868a1044201438582560e140995309a67a3c962868f25000e2e2c5ca8b891726468c5cb4f2596ca2d845ab8b6323462d62286c0571739056e5d5914b1751028e42788410a1a3c940188847273a056c98d84a327223c9498d889d0946024435685ef0d0a0c14187918326d61164272871b01461d7429783e50c0e48cc09284b921960a4490d81f31a3a21d45208a3f1c0633743728b9118ca300268ecc212612306a051c5ef096e1a149b5871b0ea61c649d186012566028c56093af1a394e8e8cd85ef2466037c9598606a6374e8c79293a90d0a139499483cf09724c6c9b584590e361d4c99588751482290c7018e35275607cc1b493af80ae4eb68bf8b52a7571b945dd8bfb16863f145fe53a989124e9a90ed21d16c14bfe5c2839d16d5391e1e18a2082b74e74423850d1e4a00c472384a3272212ec44d86851e4a128c04886ad061e0c4c22c84e50e364bfc99085ef260a0c14187809108b2139438d852f0ebe181c9198125052207cc0ad88751482380c37093a58c4a2eea97fc7510bde1c6426e804301be4bfa723d39d108e1434792803108b2139424493a3274a4e9c44d8e46a74f1a7400d80171e454e963a793290d3a4a6c8288606a7473c942f784b712ea19429d0c6050c0641449cfc10b0a46010a9cec84711423c94423849f2722024424d8459272d4e6e5d587e517514e667468bb316d62f1c78c8d6f169d4e5e34284e50e361ab444f875b0e9e14bc303810526ea3a4e9c98e931c764e565df862716514e4e5c88ba718062d0c5929377a6ee393a792c08f1e494e462868091011a4e3e73c938d8ca212dc2f7538b89ba14aa97fc057172a2e445cd8b99166e))))) (q (q (q (ReplayFast.packedGroup 6 0x32ee4208cbaa8df3e5471553419c9e40344384cbb908e20a438d884b28261d243ab934128e218b465d944ca64f4f1c6e693f8997751bc02b8cbb264d51ce07a8f84a8e34d0441494130eae1d2442588470e364cec774944d973230445a58c0917021f94a04ce611b9a314a774c61d1dd140765ca8b4728122df26cdcb9d182a30345a78b85203a0d2c11986c91b3625f29a0c8471052504c3ab93fd108e212c41494130e921d5c99480310dd651349a0946fa33629da9f1cb9518262eac5a38a5d16514d0638d834126821a1434e850b27c6015c2868b99172a2cdc5c98b5307661f9472653e380d651b41e1935f0c0e042c9f1546d9f5246aa9a0c34100d64f5c9a0865121e218241c9850b0122094aa35c38b024e0e4aa34cb8908c22e7aa33c61d179d519643a9463a7d21f94a2554618c0a517e2d9850aa8bb2e4c6328b60a8b719448788604a80f1e2c40b4f179e2e501c5ca5459973230445a58c1d183e305c5d78b810faa38ac7ca8a1ea8af2e546cc8b92a8ab2e5c0038b64a8a72e540038b62817b02f401f5221a4422d92a26c82928261d244259452997732ec71e501ba0362e72a01cb951726500c5c653b3973251349d94d9b93c2366aa29c08f1cf251142859451999e4ca2a27cb9b0cca2e2aa26c461175d512e5c98461175151160d99444a893119c5c35301a602307aa23cb9d18422ecc9ce91b6a7ff2e649ff93b2a88b06ac328501da03a2f624e5c9cb10e1501e6db8b96a307501c7159182a887001c6298b50a8130d2c1d39408a2bb00fc020915ca8831a3c5c6543f96d60ebc5d9500da01a2eb2a1ec3c506d150ee1a58406a8731004a1bc199028d50d640e82cb102950ce5d491b5168950c6203840305ee0aa2a17c427170d0fb66568a5682530fb4094542d8a3248aa4e2cb8d16ea2e8c22d89c4a85707440955429a542081aa13cbad08b62dfaa10d42116e532866508b42a84b0d2c5c04829908220a2641cc83106d508e05c803ea843116c5d05123873a0ed458b49cb936a1f6c5bf8acd172d26d65c98acd16f5008e00b89cb136a00640119122a83f2e5c7098b64a83b1e6c63248299052504aa0dc21906d150665bc853116fd4a0e1438d6301724a0aa0bc5311759505668d8a28a827211c44e5411850e0f141c58283047e010405c9362a81f084c0f882d906dd20a64258828a81b2e1c2338b6ca8171074203540988e2318aa03cbb31b4a2e8a8e8c4b706dd3a0674091d0a80b08cc5c054038d1e3922a00cbe127d23422124c38d071600fc1249050a7eb11c45b94829908220a2990cb9917fe304460e8b810f222b3468d8e7aa3e347c441b93f3143a274c51450bb8d3a1a7c3038a8920a242ec7914829908e4fd4018864d0d0a139438d8509009e18b4a00875126521a7428594032642501441b8a77072a17bc8cd8607024611544148c2b985630d45a85405943a286c4e98cbd27f228a443a5403a652495453b5401809e193453b919b27f94ffe2388b80a7fb015c5cc93fb8c4a2e229f9cb9b08e22e0a514d3f108e24fca009c1331452004c097537b98063054610937b188a39c29fad31f27e929be8cd8a6ea7eb25d49fa8508a7f32e6c6058c1317064fde3f28c52a7eb194403590f127e94fce9f98b90a7e34fc45bc53f58c0a4ca29f9ce9d17294fc65be8f351cf54fbe5c88b95275a1b0c37053ed972211845d353eb973611845d853e9972a11845d5532197322e042389320a7cf080c5b44c61973630745a68b8317620e9c22d8c60a7cb391c42d8e711d114f865cd8bb116d243545974031909e00c29e8d3d10fb61f5460253d1980e1f9460752f58c064bd430353af8eaa14229ccc69d26514d3e3128b70a6072de41ce8b5ea5eb1a748285007a00e2f72937d14b0f2e1fb4634520796fa1e2c5bf51e58fa644e2018c84b0061460e6d28b8ca2db44bc8f28e12a10b45b45b44ea39732384c5b34083874e318a018c0310c9a020a65fc627163d126e5ec861f1661089684293af10ad020e11286eb00621624272871b269e007c01084dd0a06211c4208cbf01061d2c3ac849b0c064e1c98193bd0c1a2e240038b568937194c22c938f27c2126c1e493e323560db42078fb90182460c42d8c1317ae2f145f38c0b183230843f285190b963a8c8185183946628b44d68cbd094617a498185cb10e649bc5f044a397a24e645ec40839082211c37585890ca6116438d93e50946180c9d992f527be020c842ce1316ca387c5b144a38e9a421430481b127a2460c25180930e314216927908527be4ef40039206a7a34ca49e88608a7cb4e3c34153e386de0da41e380ea997f4d3c0188841108e089428186eb0b1211643ab87490eaa32fa9f0c4b5251603ac1ec8368a7bf2e2c9eecb890c1a2e329edc60d17cd4bd65168cbd26064df497a9399a2962f3a65fc683197e4e3e0c3818906dd4d3e11286eb0062162432993990bd619d442393db269e1d2c9c7849b094612d4285860326a94e3e375938f27531d643a58057172a2e6c5c98b9717124ea470f538fa7aa22829a7d34f19ae128c28591928947023c2515363878a0db29a7c6750bd61bac22c871b0e9a4d3c24d84b500ae4d8c5ca8b9b172e4e3c5ce534f8dd64ca430186050a521c340d8810b007e4d3c82853db908e00c49cc85eb044a1bac22c87570e921d5465f93db096a) (q (ReplayFast.packedGroup 6 0x2ce2a48cbab1a762df2840d08117b952065ef8611177951fe5df861117c151ae982940327a221c45208a3f1c0633749c184bea8232d143f28b46a807300c60a81a318414fc69e88870a7cf304460e81a317fd4f2e5be846717554eae6db87d51da54e4e1258018855f0abc0f85391a7a237f29b7d3e71699199e33388d8a6d330643ea8c20a62b491c5bf52839752119c5bd4a5594aa2f4a93bc8d70ef546d62138eea9e4b303c5d591b5168d398e4278022931f2de45d3846726d11aa621a9322867f2e9c3c88baa85b319945e841a39c7631146c840239082008a027d3ed26d1008e156884705b200c4272871b009e008c3a7875312ea1424035806d0b120cfc2f7884b26d6228435485571cc60f9c06c81a3131e516a0d1c55726d6015ca4281a31735398e9b590b90ca2263e34294848d530f3c1c6838b049a508a2a0c05728a651545c88b3716a62e1c3ea92cc867f25d4284806b0b1201b43a7875309ca1c6c2f7919b01be212c9b58e6328b61a7c34e8f230d0a4f2c1259089021e181c28886a907b62b0478b8a41067e263c5e28c19169a2cbc2e280470a811aa6425936b19761aa47924e638bde212c9b580df23364cac45083db217633b47318b9b178a30645c1936f1825398e0d18a299e2e0cfe5208a3f1486380c66e8e352706398c9d541a38d0a4c3c328938d034604d4046833f098e103c42c8a33145a380c65e895727e228a44398ead0faa2e5285dd44502213c966008c19169a2ec49f991e718251aa69b58f17272629045238e03117e39ec9f1402385b2013c15688470062139438d80230eb64ebc4ba806b0b1242ec44d85ef10964c149c886a928b61a74342850b0c0e3c9401781051d1e015c5208dcb1c791aa6425930527221aa469fd32700ae4ccc5c38b6d1a7e2e32354c84b0d5251ac115805728051aa601790b9003a02e4328839304a6024435450bba75e1d6c44d858900da01ac4ba84e526be432c2f780df24ee516c34f869d0a16181c08783c9217549de42590cb0e3620e465d8369149a42248fcc3852306500474787e52621008e16c804f055a211c01884e512ea1424035858924ee1154450875d07ca1c6c2f7884b25062be4a3f945b0d3e1a74011850b0666181c68ec123098d2be668e8a8523f24c5457c527792ea1424035858909ca22843ae871b0bde466c425941129023474982936b150a47e493b868f1e2e4be49b2548f908e2282a46cc0b180230645a68bb117061f6c548548b8a622e421c2d3271482291c7018dcb117e38f49f18e3b0709521e8ce8c20a90b3c5ca298a411c064fbc73d93a9800e2d7a9c0c24f071532ee42593808aaf300c5ce8c2118362d3c5b58557170913465a78b6b19762eca027c2ad009d0e165bc847126d10ab642082d90eaa1bac42384d10a0a0ab42f58385275151c67088e1e9ba33a045cd8c0b18322d345b48b8327e608cc3ed8c53073237429e0c00716ca2d845998b1516a208cc3ed83a508e2374462953a98eaa194c42593a8870b22841ed838486634f447558a411486253471a8f8525e50ba6542919d27a2460c51f8cdd28e10ab6268850505b21d643a587550dd6211c01894852782212c2f780c1291a4d54a43947f01c60364037945b1e461a1434e869f00320cc415682e9081e14349e8948aa8ff42e4a3f8650a91b1d2c1e79355071a2a247d49487021a42e4328869d0491522e740850d10e229044a18057166e2d4c5b6839906b952269938c20a90f2b643278602a90b134428282d90dd64f04a41c3db25160da2a40d45b28ff1a7c34e92330a16181a9ebcbab16fa30145078b46a7830b6442393c0a33b2e746068c1b169e2ecc8598b8489a30b64375884700621344425919d0eaa4d263ac874b2611467603593d700661d643a587550dd61c6ca3f83db06d20db4a40840f276e4c9c8ce945b0d0a3c5c9e68a411486372c71a8e3d08e24bca8ced3b7264e103c016919d01d602ec32886851e2e4f349a48a4308e238d4979548187b651b4630547fa6be20e41b4519d87b613148ce9445026146568ca8b528aaf1e6c2ab547997f22d145d48a1716c1516674394138a92248aa07cbc10c222f8a9e2cbbf26b62cea92ccba908b62dea65dc79b1619318675d8bb70c362f22615c829179d29563328c189053199460542df86de0da41f080ea85b3210465d858910521bac61587490e9a00cc2f5925f108e0b7c5cc82d9278a015a16ccc17183e2e645a58c1d0ca62ebc230932905b23a8c9658b6685b30dbc1b682d9109651fca2c42df908e20a46158cbb006617ac3a685890dd600c4630874d0ca61c6ca3c925f26520dbc16f82d90c9a1814301870d0e1214a418a940f14aa042418c4c2b908e32ec2c4865310521bac38d94130eae00cc2f58c2b17324964604547f8c9a1814085838703e2272292ccb4b183e307402b93c5175e248c8f98a331472253445f8e8714ba2aca8f9d1f3124530ae9948677185631869e2805727f530ae3298c6100ae30ac5cd8a1d19ba51da630c65306de0db42078395106e28745138cdd117e216c5cd8c2118c22ec492c8161165d51f64918d431c5551ee3ed8e2a985720dc53b8395185604147dc90cd025951e67a78837143a3374a3b933c9d0f08cc743547790b644bc5a98d77170d51d6897942f16a551c642d88571d121e2c5cb89231759) (ReplayFast.packedGroup 6 0x2c047268deb0a221a149d1c60317194e661d98f329cd32d145b08e69172539d67408c0918222d2c5b38b8117320e64730823308e239d29cbca231c6a287466e885918162d345d88c1906521f6c40b538590ea21c498a87db25054db69e88872a5eb1a1460b8c1f182236dc5218e3525e94d2671a8e948b9f1b243e98e1f241a467c5198a35145a173c2e88dcb1c6a32f46cc859510e611e46265339943a288c66e89e110ae4f1a999c66517694cb61a18b57285a2cca990c49509260062985c2331cc20d0c63f90ec8a6f1c6c4ee8a030dfe205429b8bc69a8f351c43952f7a4be17ca97acc091786305c60e8e9518214a462888deca4df497c2f651f999ba3baa8f6c3d92521416e00b905aa3d7497c77451d1885a216a8c9c6251779459e46a8935065d333e0fb8347045e236a287d14b26f90e168a1926e809f0b8c22b403198122c0460840238e3600c42c4804f055a008c3a5874f0ea6333c73f85090bd619d43018021108e212c427948f25ee0f6c5104023809e213c01184dd23250ab61c280310b120ab42874a67975e109c5b342ad9082211c15680310b120e14533884f0dd6212c341938f2691443e78d901a98eb2e545ce8b93170e360c5b64129805a04a2156c84f055a13741c2804f18e9398e59f8bdf17c22dd4119934c9a3b17145da4af9967a08cc5b944bda69a1c1428c8bbe870b211c0188675009e1624272871b070a347473f860310962be21c2c4bd006219d42f5804f0b12194c272871b0eaa1d6c9d78e7f0042180c425884f113632ec1c28a2107c20f248fc43859cc60e14437910ea2171b046974e63a67a1434a3b8d43230537ce3648702897b00c402785892652347425e4d9b8c4a2efa69fc791174d34762818e62999f1d2c2874a678eaa143a514ccbf176919365a48c0716fe08cc985455787c23cc22a0c3e90259137e41c84c685bf2e2459d8bbd16e23a1c5cf4223978218845e9412396ce30745cc841d27cd013e32680318062398c01084df09ba048c4258841009e1944427884704460b7c2a0884709ca1c6c533937f011e0234a22880d199e28a43a982870aae4e149894a298e361d7497b8ced2215150626e84df003e1bac9a49167288a333c6304501a3462e2a16fc22309be211c010884f09ba139438d85030c0647443ae938d011e0234a22880d221637cc1c6422389be211c010884f0ca2007c26e84e50e361d543ad874f0a02299c287808d029a51140368253199e088c1c98d9b11364d7c16f8d3e8a031d3c3ad875509be211c010884f09ba139438d8603113632ec9c6808d288a094c1c991f9233634fa027c847109e013c3428e631096048c010801f00624bd4048808d1a3a1ab428084e50e36143c2a0875323da155e9bf91d7267250549f84541a6fe01b4035871b0eba088c2ab935f05be15022abd37f23ae4dac8f5855707b628a28ebd36b23ae3062280c71b0dd61d2c3ac85012692520c99083c928d94c869db93271e2e29045218dcb1c6a38f478d93cd1d12105c5d68ba91d3b3a545cf4e9387b60da268ed2f5011a024434284dd0042007c272871b0a061ab42f786071d3a1d4c4508e93011a0f9490483331a3a043a74ec607011a1c6c3ae9321020a093c9c08ac10e3242241e787d11d3a21c2990d3a30aaf4daca428556a5eb4bd4630869d0d3e006a97ac4dd09be008400f84e50a06228497a871b23a24bd492b871b0eba442c1e7838d2176466c97bd36b0a1a015c9de945328aa4bdc5c452f58d3e4bd292bc5b7101940968128bd6a3db0f4c81151d798262f145eb949b180147463a98af89d3b4dac5208a3f1c06337468d8c011d3a2ff268dcd1b1cf62d8a74ecbfb16be46d45d34e93881e51aa68dce7b1fce2d1a027c123112a398c425884f02461d6c3a787550d0a008400f84e50e36226c027850f00d601b49af8223108e24b416f8385a8ca015c5208e0327dd013e09180311cc6008426f884b109e226c3a7875b0eaa1a1426e84e50e36211ca01804f070a466c8448ced04a6511404893971a364faa1c2c3850c0e4cf40828d1ba8063a4ca3293e91a363a721c2d40323a24ccc5209464809f500c982804f1d1e4c9c52083851c06466c99651d198262f146058be727d61f948f68dea8247048c42388411139048e731812309be213c26e91d70ca2474425b85ef14cd47c619d83cb098d475e26f8847109e194426e801f0dd61d5c9fe916723a35114a285167a2ce474274ed3ed1d3a4faa091c841108e2274731884f108e212c8eb8031113e1c6c272884b108e18b434284dd0246495c3a893290d3a1a7c00d87ff0e32093c99091f10c3a3ccc1d38b72a4af1c6c42588470c5a1a143af932927321a7c00d92091dd24c82091c84709fe048c3a893fd25164db2091c71b09ca212c423862d0d0a1374010875f06764ca434e869f0036482499091f1072a29dc2f7860723360494091949f081e495ca498291073a08ac5be8e4916f5475e342871b0dd6140c28087490eae4ceca029465147e33747748b99183a2f548eb8baea80b3ba45cc8c1118122d2c02b8e49268e5012a01cb9d1842500c20b8bb2a93f1c6c3af833b098e0e541e5862d23e24c82a32d46510e152763c4949b8d861f54711549996b2080c59e549790ea52446db9314a92b2e9c69d8b78a9272d7c5b481a316c530ce61983a3074e))) (q (q (ReplayFast.packedGroup 6 0x323e11887f123a92ba62bb86dc95ab289c45f8a1d19ba10ac8e7885a939333744e987a5220e49824c4c03b00721c0a3b0c42f23891d7e38d84e51bba0ab236bc2d71c8519be61b8b268b83166c880458190e228fc46b8cdd1482380c8fe91af1c7636446478573059a05cc2cc8f9b2201156e50e8a231436274c66e89e1197a46bc71d8e711b222c0450c914b059a15cc0b990748a6f274c66e917a896f008c2f644a3816e1d7a1fac98709ed0e163f289dd147e3b1c58042878a223b1213ec203235d07d641282ac816f1c6c425884f108202dc6068c21182a07d460d939d0a6e09f410e8bc7050e3baca23840f15a90a1e3e9866e84fb1d840fac0b7178e1d5c5a7880f109621046108c1f0c5e3a2c9f7871b03ea09f45b5828717660f0c25e926f016e4cea143cb4f077220dc50e8cdd1246194c31085ed17b109f61d986d7106d06fe3f28a33145a372c65e8989269904fe51f83f523f102de4208385183a212c60880b7182e1e2c42793ef0e3618bc3b093d925ea0874379813f078a50f49b18e3f250a12f422280450b02194487884b709160a1a09fcbc3181230443f286c917322b0c54193ff1702314c7528a41147e16f42e08dcb11ae00c49a68ecf0ef61de4288851504560a742a185510c1207c42718997007e029c00740b7909e0e145cc884110964fbc36a871b101e1d5c5a58ae900ae06fc1e184bd016e3ce492f942d0be601bc79480e5042e46444e490f10ab63de43288601217502de38d93ef109621041c2884f17321d5c36a880f15d2015c5a581bf07862f0c6048c110fca1b2460e8b0715862a0c5ea866504fa290451f8a471b9633744de92e500624d3442d91e914e6145428b822b081e107c3cb88cd071e0dac63688c9115e03bc0608c491faa0d4c09f80b684fb1f94364887110e61a4422c84a313ba337446b933910b506fe5e18c09109630443f286c9109e2e644208c1d160e2b0c5418baf2766105c2308e2b148228fc52389211b96337445f92e500624d3428b822b239a2cb402383b704fa12b40df81c5189231b43cb885895d3307479b8e7492b745945c1438590822274425884f0e364fbc1c28757275e1b54420880f12b60f0c25e901c8a1f4a9c1c644bd80da244a251c38b04561a144258d990e0a12f4288860317c10e16420884f10964fbc38d8cb9070a128c10e86f30f0e38fc9e89403148638d42878ae917622ea474e8baa9c7f4a149af943c95d3500c5208cfb1bc63fda287cc19172e480c5d644a3a7de1c6c427884110964f44251862f15d230dc2878b8716722ec45d48bab16361e2c36483bd1c7e20da287c50f106e0eee1dc83bb16252ba657493c89c7f4f4450e8a1b272e235c65e877b07e64db2574c841109e212c317850f106e0ee484d450fa7a2128c50e8a231436337446b89e1197a38dc9b68e2b27d62ba459b44a3972e2eb45a48e2b077238fa1c2ccb927de1c6c3ab84a30de61efc3e592f70709128e10f926f070b212c84b939b1082213c42591eb2746518c50e8a1b144e337465e88bf094633dc2878c0b168a301420b91b7238e0ee43cc838509594e8e5c987e51729425e84b93a327932e843108b9ea74738ac5208cfb23d720dc1dc8f32a12f213c4258b93172a2e1c59b8b890772412c7268a230d0a27845808deb0a224e8a4adc95b264d32e6420884f10964fbc38d93af0eae4f449fd91eb0f0e32e49e4944516aa2ec45d48bab173e31945198a351b9638d484b8b00a88b38ac5208a3f19f6337441b91b7075e2da29e4cc19175a420ca3e4cb9a7a2088c65c8621177a2f145ab8b9f28d24f2492d4cb9a7a22d645eb8bd1176a2e841d78cb8a3d74fbc379821b203b47ac80e53af909e212c38d93aea85b037c2f954158cea17b2626cc0f1f3e20520cbc34b2636364c0cb80b1189950165cb8c5316fd500e7558c74a7fb3c6c63a4c7d93de290a36bcc7d143919be5198a351b9638d484b8dec8a6f30543648c1b0fa630849ce86d719ba14da336c66f0cda232294ec417253903f607e803e95d32e4c3ed8adf28ae2e5411886c90f162c0470f877915d24f9c269856d132615428c5c6e90f6e462a9fbc6cb0dfd4f9e2ca859f140a372c580501d8bda3ba27fbcb71203a3fda63ec94119ba3194652878718f932e63c585c519714f36312934f96ae0e745b852fb96b20e745b952f781ce4bda7fbc62b162d318e20e83450801236e1d983bd162907d66068c150d922f1c5a78c1f15962a2c58792fb170a17dc1a583a70466318c41b846f08da116c50e8a231436231445e89e118be4d34915837d0fce145405992e700fe2364455893d11e20a9446d81f501f20cbc7fb5339883e10841f98ff51ee54b464c990929e6f51344adc95b106e3cdc80e83a71e6540765b8862125a1256e1aa8a1d1446286c67d8cdd12b2278465e8c5f1c7a4f9c80e8afb15722ef46028b7b06960e9c238819f18a60de484a9109045a2434106933912b6216299ccc05143632f45bd8c5315722bec1a593e7074e317c0cf9109126a1fb450e895919ba11c484a8a79144622f420b8421065e4f344648b05267219b4593865323362f3a80ed01d1cc24d3a9f7c6e705594f9e5a28b4727ee2cd29e6cafb157229e46028b7b0f2e0d2c0cf8c53221223229d7d20b275e4e6441b53af80ae288c4f08b8917262cdc5ca83b30fca) (ReplayFast.packedGroup 6 0x497c10f84bd0de60e541ed8787233a0ba49e886050c0651ec07785110b9e0cc46f689db27b10046423803127fe0f7c07582d910961f2401185ed0ce6497c00888a0a4df4f443e98c148a0303ac01883c90a024fbc25e926e8a0303ac16c88470a014c9e12990888a03212c3e480230eba17b4339925f114208649ea40eb908e00c48e987590e36212c0758c21264e03ac5e28bd718c23ee43118b2e81d7212c01891d30eb20b6438d80eb0a024eda2e7d397172914069e8947b0a0229945738bb517122efc9998b710f160d2c2e74501a7a251eca3685010f164f448d18b731a3a3a92a3dcc0f16922dfc9b3940481d7212c16c93b705b2212c01883c90e3642f40758bbf266606fc70f40eb8e360b6401891d30eb2212c1e48c61217a3ee40319191021651b43c581bf10b2215c207865306d603ac0bc865115b2180aa36c61b17a151766548ced045611641858c6aa3a70b64630884728ba308460c8c0117ae1f6c5e2884b26d6474aa2ec84705b251745fe8bcd1776212ca35d1a317f5518ea118a20a8bb0b644259401a76e14c4843909ea7ff0b643ae4d6fa46e215a63fcb3d253a2e82586cb9d29162e5a16cc84b05b120964a48e86802703941f080128cdf373c1bf4249a54e092216cc0310eb61d5438d930527fe226c412802305b22e4c5a28bf9181a30145de8c0b17521e4420b8d6f236e068c5b08a3909e622fc5e78a5d0cdd0b66018889b27fe1d54982871b05b22e6c6108c13178a4e245d88e2b1482372c5808d2f0a22180c5f342d9904a008c018889b27fe1d54982875b0e360b642f6865318fe2d3c5e38b9d18063c645d98b0d16d6460e61b8df498ff31fc9f28a2d197a50043f2918298ff180c28893e5146628e46e588bf16024f8c5df8fb918fd515e29b89dd147e36648a5822b08b2422216cc0310eaa4ffc496945105b228b465e861b177e51a48a551d39ca2474aa28cbd717422e2c5e88bcd17b2500c3c8920298ff2e545a38b7d18fe2eaaa26c01f021d4fd69fa8b8aa88f2fa43f28be0a88b48745b5542d977e1f945e3531da63a300aa01cbd10fca2f629ffc88f00610046008941aa0b70e645b34c8b874a0df2248cc8b1401123e247849120b54b161a58417236e116c9624de586421f7c6f253fd8cf221a410f86f2a7b32e4c5cb8b950fa64f5e5cb8b371b762e1a9d9cc07175a2dfc7438b48a763072c5944ca797be1f4c5f1417b82f601ba574cca7028d15ce2b98ae8a75f2d7c3608b60a73b0864a1e539b975a10445b253979d124f5a789c6c91e254d8670891d4a6bf069c0d881309c8f391c99dc85710b6456c3cd841717590aee1eb82baa6730ce4263523ba476302263fce8718fe48aa414cbcf1052404a97bcb8b15f23d1c5b9523b9d0e2e0216cd3e5289e4cdc16c8791236e48ec5d052f5a25e216296fcca521d549061ee9240a5a32f9c5c6908d174549069208370a50b03fc01f5241851a04ca018c847006147e64f08e350fbe475417788168063210401851eb8c522caa761cdcd13d103860708ec2a39f3ee48e68fa90d3a1a7c04951c7a482497a018c0311139471661b919b25be4c8a8bdc39d1b0d459660c8bb128f62e6a8aec17f03020daa878cb191636248c597509f97a614c45eb509797c614c45f35075815e034a018c0310c593cde8cd828a9ceb14446884cd7804649ba662c6e1198a027a0fac34512fd00c6018909f0cea07d42f64c75879637a4544915c8f9f10441d784aa8b3f2e341a28b5a8b031a3c5db40b78dc215d43d54031816e1c6c3178031109616045ff90751839160605b93a521a6464c317871b0062212c2c0859f1482380c6e58d9b1c7614cc580416d82da37222c0ca6515ce2efc3f288710b024ec22cfc8710fca366a251d3291f5229da156c1fd2861048e8838e74806302dc251871b0c5e0ab45618b0718122ffc5e18c1d0d82212c60887910fca1f3c5b3884f1732048c63284f109d228cc51a8a2d1b9627bc65e80310ef221cc2cf92d10aa131167138c450bf11f3e60487e5183a1e444278b9924062ebc1eb853713ba28fc6cc887318a608ac22c838b1701156e33487a510ad0fce1a1901e855b02dc9d290d31dd2212c34280b709460fcc63a855b055a162c3e74c75816e1a1403693610d0a156e38d909719ad0fce9828a1d19ba1c6c4278c751e6e1e44a2e8a1d13a61e448bb8cdd1b22286c65e88d70fca156c8a5877b07e62b7a79bca1d19ba2e548838f3698eb286c65e8a1d19ba274c38d90f10f2246bc6c881f3081e50f48bd83d718e943c650e8cdd172a43c4883c7a7083e2162878c71b21e13cde50d8cbd1446278450e8cdd0e363cda63ad3fd18ea46dc0ad50f1943632f451189e1143a337457f8abd14fa30145ca89c914321a443498a7318dd3cde57f8abd14fa30145b189c914321a443498f36a17717e4464509b8c362e2a66bc83719ae4f3284bcc3714ed404e5c989231751268e4d19012a0eb302460887e5160e2a0c2c088711b9a00c280ec3c30715404e62485c703861afa7fbc9fb188a390a7eac0e70bdd3e6e3148b269e6f3bf46374f298c522c6a763c629159d3b163148b189d3b026404d84b08b27164c37f4e7594e63dca4d0c9a10b8d0bc6809887305e20bec13a4e438f4e10a442c4e3f894a227a6eec61d15d532e63488693189231b4335842b10b5)) (q (ReplayFast.packedGroup 6 0x42762c6924aa0330ecc84e424f849e4062887c3f1221d44be25291d6a203122490445c18ad6170261ac35518693f6e2b59100808b0b9c0224f1b8132026c2594e698fba3122728c68f1d9938f619684ae9c4702aca184deda19e51da050c84101412ba66038c0502b62ef24dbc4611c563f6c98d44d197562e7c0adc7891c450286728912f072a056c1e783db07ca224473486050c06226c0778511241637b428680570fb62db459b82330e5202820add48f225e2ba41e484d10022223c425815b17362ec461093f91b9e49c20adce51225e212c447860501de2ba41ef83e107920e540ad89b7225d056e9a1815b170e2e745ca8b6d166e119c119866f2295056e71e815b0cca42449cb415b9e362dbc0ad92df9b9e3e12848c9232262424271ecbb31662406c5c28b4f104a4232574d48f225e223c4258ae917362f5c5d88b6918424cf49f592de95d344bc7288ae90c0a03bc71e8fb907a6126c905800727ba2e2a71ece3d07d214349058057289e2e1c6b58b6c9c7b126c71e93dd8cca187c9cb8b189c7b2e2c5348aeb15522e845ac8b7327ea38f29ecc21d287a130c14d53d5a7aa1cbc3938b48a7ab2f043948b3aa4e3302c93893a997063a1c5a6539796362ca43f2947ca70f0f6c41d5367842e46329a4c5890dd94cde3f288c5147e21ca712c72904660e7c7128dd4a4e308741ef918ca3af30ac1d08b14a13f24945065013963618645cf4e518022394469c8f309ca34f7c423801100ae099c7984d959636116c58b49499292365271ec34b072e4cda6cac34b07423652615c39707362c6a52eca39117e437a268c84709a1155e1a58b6f211a2c5a268c557225e30ac26889b795d2475a268cc2b136e2e6c5eb8c2117624fac52e84d125be2da252ec3c907be52324dbcc2b161a297426883d307d238f44db8531093529761ca83c907be0f849a48a5c98570f6c1f292708ba3427c5e64557913644bc2ab85d115d30e546058c0d1856512c8098ae919ba3ee41f08e81203e2dea2e8c557225e226c2e88b9b17ae30046108bb127d639445b4933d25bf3cbc1f48b2e9ca31b045cd83c907be2e0c5a687231d0e08cc4a789e11ca21c0a2e8c557225e226c9b392df0ba2143430f83e9166117463329477147222fc519894d072a181407785d116aa2d4c8488f8514794d9e1ca83c907be0f849a19349173a2e445c38b6d166e2a4442593a2a69319949a48bb3170a51645a753498cca4d244918a331472253445f9091162e3a1c58953498c3e2c6a9a1ca5d1715155e897889b0aae475a7fec9992145155e2ab8b9b17ae30046108be7262e2ec436085cb1c9e290451f89991ece0d2c5b483c91705155e2ab92df0cca4d0c02b8ffca6870fa47985337a14625346c940498092428a999c397203d397e0778e5ea3af30ac8eb52df90965142954c2e300dd45fe39191ae9ffb4f747fe512f802220ea2e8c3950c5e44bc2e88b9b170e51dc2138a331286187c58c8fb907d23a048bf835a8ba344bc1ca805707d20f4c4db86c10ba230845d98b852036397a897cb8b270e0fa49994ffda5522e2a574cb93181630345d4944b164e404c898908c8ba33c6c2e88b2f17623cbc5b445d19e363a04a3b912f146628b451c8943133232f44ab88bf0ba2452c87d88730802100c87592df0fe240147fe8ae8a6672f5c5ec8b1f17422d64a3b913121ad29765eb8bd928422cf458f8ba125ee252452e52a997ae2f645e48ba10d1e47ca8ebcb931816303498891f31751474e3978b4280232104008519d9a0651e2765cb5f0f122d8a75fc10b232138f65e99315268526de5d38b9116be300c5e68b2508c23cba489cf9521ad0046423803100222e4c60689b70eb2244c0038b60922726dc01880111c7a4fbc7cc82d9181630345c98c070e36212c60293d10f163a945bd85ed079219cc489925e936f0b640088c0b181a301c5c9871b17f21e6c4db8b6118ca28d45de8e350b8a205442593d0936f004460582d9180e2fe43cd8c0d00621c6c9ff83df10962ef460293d10b8a14dc4db4e3d802231fe8348bce92b70e641d88b16824b3b2c63f4011908e00c4092875927de004416c871b12b63afc30285ed0be2194c42580b925723ee4a44850d27a2467400382251c2238f28cecb5316d62ccc5a88b6326ce510a75fc011006204943ac82d910964c224adc031024a00449aa4125908e00c48e9919d0c061444302801105b21c6c3ae884b0f924c149b580230bda17c4329925f018202e495c8fb907d2049474088a124360ce475f8b9b18322f14610833112b53afe5868857083a28cc4a18dcb06c23afc381419788b6065a8cec847233926263cd86c104b64bd45198a35145a380c6e591f912ae45dc679898925520d140fe8205133217542eb88af115624ac48a82390e061c0463585190b420aa45738b9f11b2117c631519d950a004416c871b161a212c9b5908128fe4d446328a331b964674298926f17d2442c5e3519d97c6306c5e093d11bd5140649b832a897b12f49db8a5523ae14c499b44d19bda4cf4586850109a2300a6f6d4551835140629893a8897b4dac9db91d710ae500451a8bfd17764d245fd433198321f6c61042e997fa1f6c60140eb97362f5c6108b2f17622da49f58f2e8023211c075801127de17b438d8501006200443ac82d901d64fbc42594890ca6) (ReplayFast.packedGroup 6 0x2c543138b56aa670eac58955318b8a54b2a97c42701d50a7e213916306860e5c14f49bb8c2226eaa96cc07278a311c5a2552b8c2a2c72a94cb2b0c2a2f8aa93ce0319e554965898615167d05fe0ea817f030617baa91c6270c222c82a90cb270c4e2ef2a8fcb1d0c2a2eda30ccb2717be18645de551d8e6a2752a8dc0d90be1471e8cd80e507c2471c1f08c37004620eaa8ccb712a2f18445ba55158c222c72a89c6151631544602694d29293252486f549f975a527c5d549db93b644a2a3cd4791725527e5d4949f1745543e2e28e292a1b429c40a517d900e45f2a85c52b0b610d0664a8faf044201b41a05509848e0f4c7fd8eb2aa0f2e245cb8741166d3a467488a20aa0b45740ea415b8d86056aa81c8090a4a1c42a80c94d1b0d53fe6b280189bff37fc43854fd9762119c5c145b78b6616dc38854fb9836300c3998bc6860f0c1c1818712861b0c241868712a9f32fa45b58b851c662cc2a63d4c717a553de5e087d5177d53d68058c029e1b01ac78654f38b62024c2838712a9e30c4c4064c7d8ef231f443940418082010c38a54c996be0d0c5bc54c78faa2f42268cba717561b0c26845b18e2a021438845ad8b6216b4388542d8e2616d438a5417a85a2ef2327c64f165d12f625e9416a95f1b243bd546b8e5236eaa2bc2331e0d505ea0b8ba8a3a71f6c7834d539aa62eec8e98bf8a83321d46a188589a7f3cd49e584671a7d4c2607a8b1aa1ff00847d7509797222e4c5ce8b970a622e6a6a4d09717bd2ba61a190fe8c9f2c9c595853116490b9637882e50dd912f69e88d4884932e14a0c8b7a81d70d0c1cb94aa8143211c075889b109603ac050889709790286427884b01421a14075889704920b7c574424981d6225c4258c61109e028434f869d079e515c75f93090492531c300883b0c9e4fbc27140cf819e0d82a2bc3cf1475510e9c88856a807302c5a68b8304664cfa9dbd403179d2ba69e293b727e229045218dcb1c6a4f1c9798ae9179e515c5e852f794fa2af457f8c6e9baf29d455a8af718dd0cd61cd8dd685bf0f9451d4299820a0f54a578fa884870cd4121829881d7213c050868528862254a6480eb05bd20a66e78e8e85bf24b47478a41147e253466e82df25ee20a460552f79d1e29044a6861b27ea2e8459e8b73073e4bda9d4cb9b27522ec2075d44323b2213c05086852886532444a80eb29ae4cf42868057241651ac59b8b6d222a3a3aa6bc75b04cd03ae24d80eb1d1e28fc5238cdd117e51dc33294d6a993510ca748c61005a5324a7154ef9e4603fc30354ed8f222d8a828c10d20a153ae2338343072e414a9eec343084e119c1cb901f19ba25044cf93dd10b553a61e994a4a9cf28cc6bb54e5a9be4a0c43a54e3a9c22ed430f8b1ca9c3186c65f54df9d9a5242a6ec7cb0dd94ece9d98b96a9b72e1c59b8b9115222db2a6cc37b1f0a5122a6bd3f517422c7c5ac90d5171553565d08b1f07422dcaa69c75907be51faa68cba11b0e2d62a67c61b1775531ea638ca8a99b1d7441d54cb971244a459b54c9a39e04141ea8ebf01d9531e0498ceca8d7015c5c353c5a7aa301c5a2874117792ba69e2864c897b1744982937f28d612f49e88ae8a98b11648a554c3975239245d553978d3a1a7c00c9396a047124c811430b86162c02a60c61b177d52fe6028a91168d52f61cb839f166513465d684d1174d3b2e7658b649b0f0e5c6c354bb96f22df43c48b7e8deb086c37a54a7a94e4a0ca538ecd27954f1630d93c5177952e64ed935aa96f2ea459c8bab04663922a5ac61b16e119ee33d86790f8a52ce10d86eea963214c4504d51820a3542a57c093071d52b601f8041071d52ae14f885aa8af2be472451dd890647724bbc4671dea34ec6248cb918da28e40e4842b12ed4ec639194569e4b2eac9d88f24a8d72ff45fc8c0128d62eeaa54cbf917fa300c5a18729131d529e9e88878a94b1d6c41d54a3892a041c67645d18ba22f3aa50c06b00d21f32a4fce07173d526e034821f192d525e37980230ddd449e3939126a927109c7d253f78b8a327440e451b8a364fdaa46c3d31475522e1a18998a913203c45054858f42170c33488151d6e458a854d0a91925520e1908816935728cc4d54ffd8686119c1cb8ffca12f425c5ee5419a8322e0a2e8c5d117b13d861a58f60a8ff08749b3825985360a5c1818258a8f72774915545987be28eaa28c84728872104450543d96724d6c5b7540ba1be2c82a00c71d1d5e276c6ea52b787a24ada9ffcc030f6a30529fcc88918154efe42593bea7bf22245cd53dd8bc60d724ddc017003600644dd4f71872e027c1ae81fd1ee14f663e98bd0a74f1e7c1028c9e91971fb4465413f8f1604fa8c3caaf230d479e3c491e6a2db0d548b64ebf803a3afa9cbc69f274d4aae24b92aaa47b111491e510b8e42442a9adc72926b54d0e40591fea5af0f7496b528d8b9a4a32925c80f2495475e02291d6860310f418052bd875a4af2801cce920054cb64369496a2f3026c8bc4eb5a2ee3ad2985c3c327b14b96417932ca2db0d148b64de58e3a3792124c3c3049147e638e91f8a2cf026c8b352ad87564c2a955c80b25554a2638f8a189c2f0d5470b4c8f8e46323a938c6c925c949be956812ca2b30d148ac4d938686364a8e7c3c7239d492e37b926e999f1b346675209868a502a8ebc2e72511)))) (q (q (q (ReplayFast.packedGroup 6 0x2dfa74bce971b3d4eae5ab8b9f16e24c1e2338d869d2f3b2c3c494bb2796361c5d54e7f9836300c5e38c0d0d82171460a924b0f1220545028e031b9639ec29986fe90ef01b473f8876895321c443984a90d162e92254c467262a4f2c5bb8b7129761a2c2e293ab09522702021c04310ef21942f640438ea620e43ac9047279e21dc0218e9910d6506a021c889112e20e43a990470216043402186030bde039c74b844f2463506c0374e978b1613fc0118843295a1aac6f480911d2d010e26e852f008602446f48843093d21de3a990470eb24f3c08588770c0639fc035867d005e17ba43bc75910821d4c82393cf021a20e438d88971112225434286ab012221dc43285ee90ef042c026802f00d601a428482290042210c1138291045620fc560930727a2530c9188877164d48c672493e9246121dea258b61172621dca7dcf9521a9411e8238604a79f234c517c08f03664e7a469d233021e17bc00f867d0a1121862f892b90172007c1acc60528be181a0f3cc1b0f121b0c36a8e0329f61b720dec61517d104de1b98355180633ec09b8c1f0e6e4f3a09bc343180630844a195e1026e0e5c213835b040652945a741379766079c61095e12bba300c70187330f3604dc2f684e51fce39945a78f05181904de6108c030f361ccc1a195e12bba372c4a18e03161e2a2c32981372bbe30343608c93274e39948ea8d9709ca17142f880c106ba10bc76d8a2f103d04de3298c2118061e6c39995e11b96380c1cc8b4f1e0a30343608cf3274e39948ea8d9703fa0d641ab84e9161e2b2c5458861146a28dc2e28e35102a207c3ee832b1db624d445488d5026e06f446955e19286300c1f48b4f07ce2ecc50b8b9d04060f545c2809f084e210c61055dfabba300c7018c7b1e0a306ca7d8b4f1c523054aef883f18414346099812f0bea060c86855df9c06080c4a1879b1fce1b7c272882f13660d7a6e0c79d1b81577630d8bd884c309846f750b5981a1ca45c2823307320d0c5878acb10ae35bc519894d216a57724dfce0f169e214c5d988a10eaa20ec01683d52bbe194c2f785ed01b2038c2828503137e1f2caad806eabbf2e141d5842701d635dc0608a330bde250c4a6809f03e61bbc64b8821030604ac07795dd0e2608ac6e355dd970a30341198dc6abb7087c03755d98042575e0f58f7eabab080c39a879b1ccd573e28a851718953d0664f88171b460b1c12e94289107382c5fa865517ad13064418f408093109c024428387aa432c0728df110760a0c146838b0982573c09955d3908a2282ae8c7532a11573e9af95049abf36ec7048eaa863319446af81510632092c02045638b5a158a356cd0b187e122c28346a78d4e211c3564c6b982e30246358c10857703942f8919b0b120aeaae6ce0b10b5572e94592d500dd35266a48be89ff73acc1238ffa863b0c7422e89f4a3eb0ed41a491f4ab932f1cae28df4ab8f0f6c79c55c59c1e00b492ec0e707c2497409955c3ab823c1405055c187d2126aadfcbd90bda20ec77693eeab7b3a3c6a19476ab77109c19491170955444e21384671aee428c51c8943129a22fc1ad911321d956e61d6846718f256de4a690a2ab6b2db46328b50ab672e648ac8b669bc71a2c5c74cc188ce33046f14191832606441bd55b18c4a2f02ad7cfdb054e1dfaac0d58117a94be6361878925f236da092c12517a556b61d08b2cab57087c37755a9828e50c2ad3c74d215d5696a5086eeab47280c40f55a18436325aacfc7970f322332acecb39077a2c6aacdcbd717162dcc5e98b3d2b33105c50f913110b944de11583809d5f3abc5c84125824a2f5a6d7c24d226e36baacbc0ef0701565622d839706ed3abe7578b3693b7276c6ea559391ae1df2ac8c7bf1055563e3a48710a9a32ea45de912916894ac6a688b72a23b090488e5187a5623122336caaf0cda461a8eac7df23a956360f78250ab1708cc13d5589828e101a902d0f924090b5e16b82b4aafb0c9c3c78816a3ab08dc8ea52b1a1f255f2290cc3f048e561c9588520ab0f091c9675585972a116c5be473d8e7a1cfc59d5583aa9e305c5fe87371781553eaa78d60ab032f0c2798bfeaa9f1cc4aa74c31992e086c03743a3874630c2abfd0c927ed55f674e8c9d18da104c255557b882631b2abcc74b0b6142b620b90acaaef1994a3b55758822251a853d0a71b39347668e8bd2aabf557c5de873d180d55ce9338836995f2b5c6578ad2aae31e6c5b2556f969a1e6c5a44d8b9632362c5c352bb980241945a65251808a4942708cc011a26302a61ace111a2130b661a8c2d16cd486624b92baa247448c90c8b14aadb304c60c8f13181533266648836991b1de4646938299332b8464c8fdaaad7304c3618c00aad32d943988b5eaacf2e245c8910b171950dea1b8406aacb20c420155639f5a20aaab0caaf22624852aafc7250e562f0277fc5c50fa6205219cc3391dfd5576aac9192aab7085437755598e3e1cac5dd555781ca0dc2aaac3dd24914ade24b92b6aaa74a6c388555198022da46d38b4caa9f1cf45dd554d98321cc4600554b8dce008aaa4cd911729551e60c8c1316223002aa2cb9f16e2285459d554389e231baaa0cb651b3a2d5a72ac1cf1ca954fe6088bff0f223072a9ec7370e722ceaa9dc245259d404e8098ba2aa7307242565537840610441a29286aa6b) (ReplayFast.packedGroup 6 0x3a5c78c8b1b16462c5c7488b289e33345474b8f191e6b189c5dc4f199e32477c7ce4f19947e33747388e9f8c4e2efa74bcb250c4e2eea748c79123b5155e63d83c907c20e5444d8e911d2e155c5644e978a9201ac44d884b27c9155e436843d145a28e466e8cbd117e34242ab8e971642407c58b4e9790da10f4429908d25a2407c5b74e9198f6226c1f083950a923a4458d8b2316321a2c8f94e918c4e2e7c8488b889cb30a8c2004d5b882a55ea6accc210d162fd22a4c74f1a42152265dcf2d184129ee53d8be68173288405c8e908a931d3c663888f112a31ec1f0854926e925d665e91de8a93194c2b0865912ea31ec1f0874f1ab617bc2f6854901be158c020454998f60f841ca889500d61d3c44d80211aca3dfc11593650bda13948b5850900da160c19e882b0fa21fdc427843d0a922d3c6ac8cba8a933a5c5208a3f148e253466e88bf02ae39642a48d909ab72f6c30a8b2292eb194c2b086590e9e226c44a806b1ab617bc2f680df01ce13947918d6522d625d42848d4f00da160ca7f833d10561f443fb8f1917d62d045dc81131e3a1cec73d8e0317ee021474f4f19909e1a7ca2d4e59a7c6213c5f7456389ba43a22b0c74f1a72538a2a4cb6f232e2e0a21ed01b221e50321b2cb912a922e6a18ccf351705055e7a393a106fd054678c8c2082272fac5fa879117dd02165bb8467174901ae03582171fde1d3c9b383e1192e4e3c41080851faa3962042d38f1faa3cc2035c74f1a4201ac042852702263182042c74f2b1e3d4c042411380d61d3ca4d8b090a062a4c0374085a1ce563a035c0850e9e0104a2c806b011e02340899159020e09442958714822701ac046808f111e2254042874f00825164a4d87cb00de1bb42be852b1fbe1c5412894a302ae2142035c0850e9e0104a2c949b11360424089806b0f961bb49c58e5b01220cf2089c713285a1ffc00b4109ab1e1ff4abc406b8e9e010406d806b111e225404294590e1e3bb41e483e104a2044c048830d017e053c0a8856110a21ebc3c240858e9e01046a78365021216c400b94f3010a0c1c18695630f0e1eec3e587af0f7a158c447874f01b60214127822b1a72226c63d8395217e03bc5688601087a214497883190ca648cc847902517622e1c5d08f850a9247a2812c46706fe252c66e9025171647a45cd5025a04a4b6e20b885ca11f30845d98e8d1662406c84752bd9d2e29044a6837f241e5122919cb6f170a2e0c58b909116d910f621e840ca17f02fc30281510d5504263a78d4f28b2526c44d808d02120cf485f91591f5a4a7a1b2c74f00821c4c38a87ff253604248ac87cb06c945660a493b486cb1d3c1b28c7aa17f0424387825125b606d46764157820e055c67680bf26b2036c2c4806e9ea7208485743659fde353c10b836500823d4c00b87ff1f630c1cab14f53821242fc302452fa08e14bc04792329e070d0c7a94e7f98420cc44384cd5a2b250bc88646f590ae216c2b7816524c909a669d84672a022902114ce8104d21a1430280ef0dea51dc32985ef136203041148227115b1a2c5bb42299cfe335411446f594664eac51c426984d203042f786532b7900be01784a98bde17c42c48509003e13747a2810f0366180a017c4a90d0a180c30280b9257200bc26e806b0a1112a641d83e5072a079c25488ad18422cbc5c18b691762072c23386f5095922b67818943146624fc65e81e710760e541f284a9158220ec1f2825b2a6a525446985f91a76313c6bb8a5b15b62c5c3d2866b115a4af2781c83b07ca3c0c58d883b07ca3e72781c1e710760e5406095350dea3ec41ae44a9818225c44b68943197a12a47818b551a762d42781cf031f630d0c6c74f03818225c44a1835d0dea234e7ce8b1a8deb109c9ba44a997662dac5c291cb184109a6740826912e2089c4a18b5116de3ec45b642699d1e29044a1822927d64f82114ce8121d60d74213841d170d079e43281e6844f25b465e8971129a3a3c7e794d883cf1bd40218267111220ec1e984a9009a0e546638897112a17b42f784e51082089c46984dd0a521424035806d005e09a434286ab011a08a414a822b108620fc7818bb318062cc45b58b85182a2e740e589cd03ce25c2781ce81265a2904523894d117e21dc876837908e22e1a469c6070c0606cc46942278502089c7818508844f01ac036802f003a089a37ac0430dea141428193cf0bde4fa410d821100de037479153e990c61bba9e7ce9910d252ca254c04310760f4c13384a90dea411c43285ef145e48ca9d5c94d117e39fa37ac0430bda3a6443486f49ea710447a989cc8953010c1338cc710760f4c2545307972e2e444f48b929cff3a0473f4eab836648ca74bceab281a21ca73fd4d910ef2d4458b8b6f21ae2db2254c861279e411a021c897111222543ac88390ea6010c96b84a9020a3ee462190470b662a4ca0a90cd0d5637bc24e8289072112a638d8897111221dc74c85ed0bde139482380e301de01bc2c58023107e12a460d8c03178e303460a85c524961e24a868e6489534c1473f84a91b0d39fe9e8894f129a278452094a70d0a180c28886ff250621ca254d3d127563a5c5008cbd294e1abc254487791121c6c44b88770c0e180c0778685107e39fc9e894a71482290c4a68e352756361c74bce97174e2d7c9838b789b0f4c545d68b651b0e)) (q (ReplayFast.packedGroup 6 0x1e1c8b58e81271a17c432980c128ee33545168b6b205e17f45ad51538206454ab22d4e32c020282b21c13f18a5570e42395c2a93b2edc5ee8be1293a2f8ab20cc1b16fe09a45b2563f972a2e5c5c38b3717121f5400a8e09225130e61ef8c38ac7b149c3884e07978e381c6064451830a0b8c1b38450a14f1d041948789214e38a2b1dcbbf22522d1a816c61b2c09006e37b8b5516662dac8168467003558e61a191138756444ab1bc34308ce4a1aaeac3ab18a2109caea8a32ac6b11c48395165a2ca302a327c64f166154ceb1a8b1b2a662c52b1ad63507620eb459c563596aa0edc59956339646187c5e5563197e21a2c326562f8eb2099ca71562d8eb2099c897c1e729c530ae8978c2b16a954463ac82672a2158ae3458eccaaef2ec4abb8ba0a4db1534936562980ae2cdab13c68b179558965f685cd179d588e5dc85cd176958865f585cd1799587e5ef8e4917c12fa65f485d317ed4fd69fa8bd8ac3b253c4f088bd1296274c36082332456080c975853520c953ee21e8b8d16422d6c5d18b7529f634eaaa0cb5d0b9a2d62997cba508c22e3a96ed14716b540de5a38b3b265e2cfa05fc0bf010d40be8178b5e820f2e741a28b6a807f041c01f4d5b96fa2eac8ef8bee90ef40dc5f5415782ae21da4cac329101e2d5c3a0954088bb11742028409082610541a8835318cd117622f845d11b231246ad840706a24b722e0c59b054e24bc4ca807f0d32170257acaf51409586e66e899d10b6191420781350819130e261882aa0932d1c3c88b429e9f2ccc1da8b131e9e3d341ca8b33209212342418b4f000e2cdab0cc7d51d490c461888710ac2f11846d58f9513e9376606b8dd8a30f116c4a7894d1c6a25c46ce8d810f1a461a7accb5b1eb21a3c4238b6aa1c30f7c10e95a705360b8410e90e0ac271d04b095615867a20aa06dc0db010d56ae3e395aaa2531d048944f8f8f5e3e3ab09d1291c1238aa9ffc5ed1cf2194295ac3d1256944c689884b2937f2e746ef8b9d0bbe52345c293ff0dda1bbc282850303e6086c108806f010e03742f786530cfe308413889bf2c294ffe5ce86d50eca1e1c9ff8c2118ca28e445f9612ac2b0e6c59856139842383c51d8b31173a0f4c1f28b8521be2eca85ac5c5216943fea1687151efe4e2c87f45938e3a1f742c98814ac231b04363823aa837023ca0d44ed915613b4636560f8b1217c2b06c0e3031217bab05c5290b6e180a4dfcbd9137e57261f3883a937f57244df8b6aab7f194cadf8f2cac13023c048849eac0f06f45984f418e3a4e9c3cf8f40ac0b2f045e28bbb0a622ef2b01c61b177158061f48f04a41b1a2c90655ff8cee0282afec17d00dd57ee06e8086866b0d0c19a4e7f9cfe302a993c3c9232202340d89326a2bb45740e955f9881e0da2afbc6591f0f3e1c7684fb3909648a43c248078d963eca01ec20f246207c401e82948563005c12582b1100e0c5261dc5091876021a919c6072466180a928c5ef24a24272afac6ef0dda087c282806eabe72cc43ea8b288b6316dc2d855f18e9a4922a02d405183557be3458accabdb1d4c1eb883aabd71a2c5e355e998061a2c5f555e7a2ee29d2af2c24103e1578e2438016abc31c4ca16880cabbf1f5460b55dd8ea20cec14955bda46256e62c5858d0bd948c61eb8f39251648c22bdc7f700da1ec4415857b109a1e1456e904caaf7091c3a8904caaf32f5432e8bf2aac71ffc3fe80168bfb2d445a98e810bfa25faaa4c84717b5543638d8d0b0e261bdca868b3911221cf416a550d8e821cfc5e1950591222e7aa80cbe714f62c845ad8b3f292735dc8989492a9b32fac39a8b40a9870f1c7d440ff9a9e180c30280ff020653fc95954bb8c4a2e7aa56d4ad159917f665e8c5f159a17f47c254ad9f9e3e1295cc01f257134c63dd8d30a94f07ac12854a38b9a467a922d19b186e16249224f6d83fa00248af835b02de3db2351cbb3108e2e92283d5870082091c61f850703620e3a350c6a30d42005aa4ac0370072371c54f42ff90e20bfc43a545b8ea6001aa24c5c50cb235baa17c8110965126624c8016a7b34f645e9541b81221282045c3c906d5022674c85ee810f022c0448087002d50363cd8ed0a7d734e40d391cd051200b29f2cbbb0f122efa76aced517994f8639c827ca79f1e642168858a76b1e5c42b495f86be0d6c0b782d112bd4eae1d3823300c93c8e66880569d631f4ca3549cf8e9a1c524ddc1c51b91006e11988731e0e29044178eb080330d0cadc4017802e006400d8f231376273a9d0c467072e0d0c0245359909a304a996c3e91a6b34d441d44fd89fa2fd2978c5f10b1217ba968c89b07d548fe08180ff29fe00fa919c601036616c2912c5b70b6206cc30340b987b64224668824d017143961f0925d01ca3f540978133112e43920d3c3e11bde3ea40d39504a35348fc79f51979efa0c461888714808330fc29382470e9a50b4ac3922500823a9c7939050a2b315343f3877899c3338441b510f95e6211c58750e98d1e1a1c5c2884716ed439e2f785f10a0a1a0285fc1c902ca12ca847cb7b170a1f6c812c68b10e1406e8d48d2e9fab49748e38c3723363c662c486809c2b16bc3554abb9cce38522abc5571e32223c55d4f53909a305278ccc7b07c2155c4478b309d2301a43404557913601ac2a48c7b0792155c42783e1109a) (ReplayFast.packedGroup 6 0x2eb26ecc28916ca010c5bf8b03157e29fc2fa80c110764e841f38bac98730a245b2804316fe027c6038b4904664f545e08bfd051e2eb4b0e80eb22e64cec923460f85122d942f68e0f17fa027c60386c10be20304329804316fe0d0c61c8c1903ce50545f1860f17e130ee4238bf098730a245b2804316fe0a3ca978bac8c1f225c4448c1b262a3d7a144c0e50be2010c009828901ca0f846f890c31872086404384ff2c1a01ba144c01d003e546c6ec919b043a162461d401381ca0f84016925d186e4394009850521864aa41b64043a482010c61b8b64808749041ea809f20de2f8c0828fb918862a4c2d9850b0086224426090cd005a37ba021d24120de2f8c5498fb907aa20ec14490cd114237bc021802c8513306c8378be3020a0f5441d83731a1a0a243078b96a6ab03949b95241813e503c851c105208d41ceae9828f97fa027c60383e71122306c44b8c192b921d749aa80e303a217bc09986530cee06241478bf12482137c3458b6508b221d48398a3f161a337473890a2a6ab027c3ae83e726aa0394ae5960f23354d561448c191122306c04f935f26aa4e164258bf0a6ab2d944488c1b013e301cb1a9354a6bf306485c936b27a22fc4906c65924190a265bf809f0eba0f9c8378be3020a0984144838e9f830d0c36083990e463f0267ac23307321c8c67a5355909a2c3266cc105239a3ea466c9190a677211c32c8bf081d70e7c0755317ab6e45ca706c39f06863832633c6450c86058c2668c66a5f3306c6038b7f262a4e146e78c769df304141ea802d1df14ae64208bf0a2eb01e403d87f29df30e34098812f26be038c0ea4e0d84063be2075c4270686383204fd40f013e211c5f880eb0e961d4c5fe8b49005a45d460c8891175a19644248b97267628cc4a19087142e2f4c8728b64a2eb222404f40eb813e22241338d3916ca18045bf83431832027c4238bf111222eb41cb8659084e32cc0f980eb01822d241018bfd232e1bbc64a90e7108a528204fc09f231200b487290bc813f2d9404f960116920f9c7768d55005a225c60d9455217a213c7768bfd040618045bf839918320d0c8ba835f018217bc2f881330b12060c3405175928a275c13e90a3909a303a659ccb306b5027e3008b7f16ca0d0c60d8b03157e29fc5d69247072e027c7768bfd257230648518427203e250c66e92b310b22f4c8ba93dca573306cb00884328a9027e1f48601013d3be685184271df1027e60d8839013e2fc44279454a1d3149c919409f96922dfc5b28bad072e491c1a18c1b203e33744a090e917fa080c04f9455084e210c60c50e9983618bc5bf8b65072e0d0c5818abf14fe465c874960b2566306441f868b23be590452080ef129a181487686ab04560234af052b39aee40849d050e996ca306c8749454a32f00842939196a1d332540f9884321d2027a300c3d51f72310c9598a890c014ace62185291f7206d414c52278e1a4222874c4271831180695986011d4d32260da94f2920f212c4f4464d83ce326223cc981130e249c46a88a900c2322434685db21550896050883b0e36210442387552a9617b43298225182a30846068bc718361e2c2e2924b1add0896050883b2a9617b43298841108e1d544508a3b21d21c6c23c884f00224d54342939710c21224960822b0c9a089499f464d8eaa4e4223cc75527a20284aa585ed24be0af42f880c10ca6129438d88410c9a303c57f8a7d182630145a38f9f16fa2efc5b18611073208cc1a18be129563c1c6b78861085e11e423b87a1022e4bdc45a8691120e07344e0464d8eaa4f4432988410c9a1d5438d8c0b180e3e643c58d6e8c9b1d5438d864d13c2290c9f8868522d7213c008464d908e4f4442093c7160214448b5864d0f16510a8b5c6850d1e180c73150e9814220ecaa585ed24be210442387551142110c10f8368a17327a43ae4eff81ca4372703d1c71be90fce4238157263a21049c487910fca27a43ad889b1752381c5ef91d9107648741ca83d3189e2dec9418cdd07e5381e0ab88470c22505a66ad4d723b221824f4c1572c8a21043e48e070e36008c423884126d627a45038d490bda194c42b8a33146a28b46e58e35197a335460a8c1b181a3bfc5e34cd5a6d64f44b028c4d1b3e301c143cecd050e2c02503d36b260a33549e896052036281c6034e079082211c64c49e990824dac98289e899ab30547038c1a993320ec615c3e5114127a66008841108e30842ef862f185627a498b4c2b9832302c38e9389182638dc97c8a41147e290c6e588d71c6a164c61549e990823064605871d108e30849c48c130bbe18bc34293e70c0614444f48d3713ba372c46b8a05185755b440a85c519311c5eab187168bfb30ac58b8b51075a2dba292cb5508ce2daa142d0e916e9055e14287d12c8a1d4c78283d307ca0e548c496011082211c9ba88a10ffa14940ab87150bfa3dfa0abc8470456055c3428cd5109e10f474090b91e0e0c64ada50b997662dac0a88c4e99ab28b465e88712c0d055e115884719aa194c427815728ed33562f790b927fd055e21e8a331472253445f815729f10a16b228525050a091491345259e0a0f4c8c496010ea6211c0174285ac8a1d4c78283d307ca21048c49601108e4dd445083950e261c441428525011e14ac2fed38b2571149642380170b6e16b42928e5b109e))) (q (q (ReplayFast.packedGroup 6 0x2f54436871b1dce0fc45418ac325b2308c2fb85270b6a32540538b8103e608741a5847118a62d9c5208a3f128625348008cdd12b2267419a92bf10822fcc2e68f670da222ac477891514b203e4907822b04760bacaf04a598d32050452c47838f064ca2406d55b01b11e0e60b8bc30e822d2c3938c092b0621b438d8ee70f0616d45c0880d1e4f4894301480d982e30443ea8ee718a628fc66e8a41129a11c443685290a4e2034967953b0456090400b8f4724260e543029249035e2d9c05f839b01b22cb2406c80d1e4e45f4857808724a145f64068f27011a3b9c1a583f116ce4afc420917d0d5618128bec0ef250a0dec1cd8b2c8b6b305c5e1874116961c9c60495830e36342c9ea80410b6a53c23c1c71b0e4e30243a08b4b0f06212c5f9883f183a45f495186070c0a149c94d81af036a02fc9e3808717024fd6b1a8b66a54743a49519552a1d3023c87492128f07084412086ef0f0607c29f3c03f0293052405f53dd87a23fea9eacc090e361d0416a8714a7a71e2c3ea94489dcf2e644248c1f109e2fcc4268c111086305c7738c1ca78f1c9c3a08c0900822d2a9d9cbf9177a302c6d48bce9e83171460c4c67804e319a02fc05f1e81089e1b98226813f180404f5317872e4c5a9d4c86d29f532363b28c8ca57b0dcc95e53a7872e58da2c9c6c10b2531563938c54a7231b04a00538d8e76587279bcf37183d4dce1d595ba9e070e5c78145638042158a8f2c72923c942e685c8030a5b3008496c51598d9245628eac3452b29057638e93a681bf1c748ea408781be021a0a7c14f010d05260a4808682ab0554043410b8216021a06ac0d5010d036606c808681af035c04340bb8176021a053c0a7010d007e00f815c803b00740ae410f803a043a088c01d0221045600e8114824b2f3c5c593d902492cae5958b1b16263e3458c535f809a0a4298acc41106e1cb45a4530f9c12367a97cc0432a5139fe6ac8e7e83474be4b1781a2a5f3068c3ac87af25f2211432652f98346383c977d0b525732edc94cc627164142d630a9514a0072ee47f4c6271645272e3138b168dcf2d740038b8e851321c49a093d283474a643dc89cb03460f3c54986e71075068e3da88450512068c426933c941332f481241a38346212c3d78787278a28245e98bcf17962ed43ed944894131ebc01689cb0f6a211450487b89bc7010c5954a099412045ca714a0994122a2630d8b1c941322840e88def18c1068e4228289125a1ee40d186e71525068e42681a29397272c42287b505121ebc5048c2116d2302c5c18b4d06624ae2504c8450f6a1ebc9e289cb2532129442582890f0e015c5048a8910ea28fc5218cdd1c6a3b445f88bed1fd22ee2544c84b109a378a504d0b51841272e42287b510960a243dc815f0f5e1e1c9e2884d0a1a37445048a35145a38d465e89cb115a06844378a8908e2501483c8a5f1542400a85acc1b16d62d3c5e38cbb21694ae61a1839928ad4aa6a7e8c208a4b14945a852998f5e1ed4ae95241974a17345d04f9996c22ea47cc91631d6e54b28e9cbdf0e522cfa7bdcb351ef62dc28c5c32922cb3adc6ce50d1946624846de50bd9b3e36ec5cf50b38c2a2c52839c0e3025541beacd8ba0a01b116c94c4aa7954e2c6c59c83a516dd3d6e60c8b9716562eb4a13929917e13b4e5ba8be717be2e3459f90b317450a2642282889d7f55145c44d5f842e07c261dcbd717962e2c58f929917411a5634a8b7508ce2e8a4dfc729188d0a2642687b90512571c4df4c2b980e2e4c5f68b45164e2ea4194961695131a2c5a042898f6a212c3d7878728b20a248c5883a85130e541ed83c9087a521c5448c2b18760a2432e8bf116821ca46af428995f20a226afcbf116822e3c5d287db1abd30ee9778bce9857215c6a38a33147240344a688bf27661f6c5c98b7b143e2d12544cc0b2752373c8b249bf8f6a1ebc45040dd810e03742f749b380ae2db2307cc2b1e090c7e5448de9010d0a3e671831f1da5036e9b380db06d50a265c58bd317b24fd45b98bcf0696474a0d1c9bf16d503b62fb868718764c3a04fc10507aa00b475f81a701d9010e85e828f00862fc442388a12572010e0d1828916ca010c5bf828f175a0e5c30783431782027c603861117c6411c41d8267024e2d2483785ef0466306432990d129cd068e1478bad0c1e13941448b65013e1c6c4d98c1b1eb61d645fe88891832109c0d19073181d3d6e4d98c1b051e183c1448b650086027c7ad8845181d43465e0894d1b8e1844077904717c53d6e5a48bad16fe3d6c4448c189eb7301c119839706862f0421386591eb6216c5f18a33208e25340778dc69eb714642e986c9118a51ea4d9c28f0c1e0a24021809f175a2dfc233886d16ca0e5c1a18c0713662f8c2e98695228e4be451f8b490eb23d6c5fe49b390da411c077868b2c810a3e30780430512027c1f38891183620ec38d828f0eb24fbca2a884d2c61183e4d98c19112e26cc60c941517e20a245b2804316fe183c5a483990686027c837c88918361a2c97c49b38c1e30e4144809f180e4f5402189b3107241bc60d9455109a0894b18506f936620e41448b650c1e00b40218b7f11224cec8688bad1bb30304a9749b385122d940218b7f1bb2224499d8bad136654ba6ecc60f16920a245b2804316fe2c0c55f8a7f1836376432996392b92) (ReplayFast.packedGroup 6 0xeac6598a33145a1e944188349068e250c6f0897918ce0d8a3e6cb910b6a22545cd8b9d10fa2e4c1148b370e461f32114c89529ae08a23e6c777171e2e743458b9316da08cc2da8b9d17221f3407786070a2234444f08a4311363a3a3e6c5b511362e4c5b68233173a2e1c21e8e8f073e19ba3bbc87d172216d444a8b9d17261ddc5b687cd166e1c8c119880d05b21a14724884b1729203641d8395113610f44068d110a22180c303868501de19bc747480d93c627844a88a4306fe3f3c74747cd912a2e6c5ce87cd0453476444d85fd04511dde2da94e910fa2e442da889517362e4c5ce86c1166e1c8c4258b9527461e443bb85ed09ca1b7469b89d1197a144430186851d991dde3c886c10ca6215c8fe8a330d0a394a2dacb93161a2e6c2da86b990822e3a2dacb93161a2e6c44b8b9d17262c345cd868b172e1f6c5c8871d10fa297c56f8aa1170e16d45208a3f1486372c4ce8e35260e3fac2888777101a2cdca6d93d70652323c621879f0f1220745c685bf0d72174c28d86430c8a154c4cb8061027222da3bbcb9d161a2e6c5cb87db17221c7458c8615171a079c9eb8789107e2e520e6c89b10fa2e5c1f381171726129452f8adf11221ddc5ce8b372a0e2e2401693530fb6171444b90e517362d4c4ae8b8f0d161964a248871138237fc3d087a3148206e40b58c6d129a37bc4828b6d1d0207341cc819092bb212c1124777972622443bb48dd912e2e6a442c88f1a6916962d28889101916963e68b8f173619642d28a33110916965cd8b97170e2e4c7018e0f1722456c2d28b531cca2e24272861b186e2e2a442d47710ae391c10e87870eb21bba406c80d2c5a4d4a406cb93173a1f345c788950b6a29046e58b970fb620340f3887da1362e22406d56717251f361f48b93108e1f344208d348f9b211c3bbc89711362e6c7078b0c8d6f471c05046ad905e1bf41be4667908218fe5c78b93172e2cdc39487db094a16d431f8a428c7b0eac1a1846728ad16d634582888b4b2e4c36a8b9b172e314451a8e35161a2e245cd8e950b4908c65c88b970e3a096c19485b50cce2d4c1188b9b22b63abc75c8a05081e380c67d8cf305a607cc6d08b9884632d4c5cb832904b6129438e8a5f154222245cc82d307724ba45118a27045608c471a88bf27ae20743cf920508b218f41c54667972e096c5c8871d2152456c5cd888917320b4c511863f9c6a532a2dac5b5172d18f61e38ec48b6b1f4c2d2c845172914e64e4928918dd1486234887289d7456c42b44db8e9a1ab48dc447f923208ea236d0290dbe1b740fe84ec866b1cd41948d8121f2481446a8dc1188d07a607187c50dda1414281880d00dd032637795f5043e039c2f7867f24be214201ecc170e360cd460f90430b6a560c5e18741169600f414e80c903d2181492688852a7507a687492930e2254ec94d40c98422579201ecee707e20cd460f883d108a1c6c06490430b6a305cac18bc30e822d2c01e92bf145a255c51a89ef16ce3074608878b108e2fcc0f4845d03424824319863f08da168c3be403d9c5a140c01e446d982e3074608878b07e22a0c5618b0716ce4afc22e8a35145a11644f78957278e48245c0863d0c7e1ddc3bf403da15e55547169251009a14140438241007907a619a8c1f107a30744238f4303d11176632831b92ba318a0f4cc170e362f0c3a08b4b0b6a0cd460f883d183a2114608884717e63b9c1f88ac30b8a14e43138a770a4255545c08b67257e28b451b8957138e482463186bf028204f422d846d1a0a1f5c2d240c9a086305c19a8c1f107a30744228c110f16211c5f98ee715062b0c5838bd52af2173442b8a35145a27bc4bc80c91ae207a460487d3295d07a66088bd50b9a25e4321854d0a96153c322814302822c1c5618a831ae227bc60b8c1d0f161c6c0f488af1ede236415e841f06361f6446e8c9103e62ffc37886ef0b161f320f4cb0715862a0c5ea85cd12f235c438d83510da23d943e887132c7a35841158c9503e607a2064cc17066a307c41e8c1d108a30443c588472af2215c516897912ae28d44f78a3917aa410c5f98ee715062b0c58385b513ca03241a886d1054a1dec3bf87d90c7e11fa064c68513de307c4238bf30b9a305c41e8c1d108a30443c58a8315862c1c064928d028604f422e82a105461a2462488ab18da180c36784eb0a22136a22ec77d0efe1f643eb86668193307c41e8c1d108a30444238bf315062b0c60b8b070a9e152c2a6863f0192117493f86b717020d2c236847f880e107c23f46b790fa543223fc54f0a9649fc2a6845d24da11fc210943a819318fc2a6854f05420a8c624926d1156108406486b702e9279619a8c1f108e1a345f945b58b6a305a3bbc6d10d9e255c20e877702861d123c1d5bd215d16962a685a48eef25e44ab92090eee19223a2c34b115e22ac46c92e71cb10cd6ac18c17066a43645a54335982e0cd42dacc090e4e2f0a19ac25b0daa1e0c5ea886d0e363b9c1f88a8315861bdc19a87150e2230fc11582450fa22e04629834b08e2290451f8f07129a33741ca920f249203bc2da8c1124ae4afc800860910822f945f98f5f01ee1b4445489e50c1a1d122dac83f10963074abc8ea2866b3b9c19a871b0b6a2e0441f8c1d10962fcc81c8b2d2aaa4fd22dacffb07a229da19acc1718221f5437b825b0f06)) (q (ReplayFast.packedGroup 6 0x6d47f940eb8926325454088530c4a54fc8e180eb19b22c321c4c3890e3136c67008db1192a2a044298607020a042c21a963d0e9e3966315953e9c03214c700953f1ca7189464a4e019502558c6f08d37021a470c5868cd9039a12541c9870f0c0d37863088c949ac305542064cd1809a4b822aad23122020f2c6688de9021a042c00b852309fe155266ccd6119b1362e5fc8791180933666ef8c9519b235f6313843499b3535c5404c71911e015a611d4731b9e353243bc83515ee29d455a8a8110a64c1443b831919b2226c3ad83e9174e31c444780a12c4205447fe8d39161921de540885307aa31c469180a1022619746b08d7d10ee0adc8ec8c229afb226c540487790a6054498e8dff0d0a3ee443b4cd9a092214ca9f8bf915020c6466c823307ce0f845868d01174e214c18c8af714ea2ad469f9316931f263c6804d61911e2a0266cc8532a7e2a0466c8d01911e054266cc8532a7e2a0444d88532a7e34044c74c71950231ec5fc930510a620ec447889b0e361d6c64a8151263a263c80d8ef917b931be02b81cc971b149c294810d29fe042a2d8c6070c06040c2d84b198a4e14a491f4ac98f321e446eb44b9959231bc8248c71163254fc1d383190972530c69b8617192912e65c68b1918e22b241ca84b9218630946378ac920922c64a9f83a706322e3466c8105254a181a66ccc7118de412458c953f074e0c645c68ac9072a33646378d371632184ca9f4d3797c21e445ee4b1996322e32638cc6f20922e349b58c711619348e5e88791179932565df8791177531be5c6936b169a31bc5b48c7187662b12637cb4d171a4dac6378319074e2b12637cb8d15920e549b5889b2a7e31bc25c90c31f8d31bea6190c698cf12242458016971b2b241ca8b8d169a2ec41dc839f075654fc18c8b69005a2f145c78bd7034e4f6a5c6cac9072a4dac8248b8d174e0ee41cf83ab2a7e0c645868c7b184700b46a98bbb17f24c149b5888f02a24c740d3901b17b92e368248ac9072a1e445d583b9073e0eaca9f8319161a00b45df8b8d17a22e3e072925d21b92e363c881a727752b265649049086a0edc19f8ac9086a41241de953f1633226c9b54b0da9da2d7a564d36b169a2cbc1db83bd17622b1644d953e886b2ca43c88b24860310d418083c3090634341c581ab081a0c240f782d711bd06ae56281ab00392b1605e81ab003d296605789329363348c3f7911891bb1d340184667873a0d0c0cf463f8fde32d22d3c7510676169c41545b58d3211ac43a4549884e44aa0eac1f3196507360ea887c81d715240e68a5f15be2a8444a8b9b11362e1c075806b16a6223c2da8b9d163218fc7079639166d03ae44a8b9b039a03ac2ab8b5281d7226c0e685b5163218fc5c88b87112a2e6c2a480eb2c022cda31fc1cd0e9e40445b645b583aa187c5c544eb87ca3c120eacac9039a0754300935283ab2e240e69601166e07545a98b6d07323a042a48a5f15be2a842da889107ce2e7444d88971dda2e5ca838b9b17224eb48ad85c51ade13ac65987e10fc628cc516842d085e380c4a68cbd1fce067caa145b597120734b008b3703aa2d4c5b683991d02152452f8adf15422e1c2da8b9b01d651d4b1c8cb31aee2e445ce81f3146a1d2c44786ef1c6a2e5ca838e6a8b6b199c44a8b8716da0734b008467107e58fa0eac1cd03aa2b24262d601002507560e68ac902030f24b0080e5219600b4097925d1c02040426281d48b4b06c408845498c7e2db42da8b97112a2e6c32c8b8f108e2e742d28b8b039a15245a9865314be2b7c55085ef113603049d08b868c7f16d45cb8895173619645c781cd0a921d3c2d28b8b0ca618fc30089b10d3e4e5cab191fe8c7f07342da8b970e9e2e3441d83d52a2516d62da863f173916d642385b5171d1f363a08c468c7f18fc5c388dd0c7e2e1c40785a51716194c0e688530cb22e3c56483e70bda3bb441d802310961f2231fcb89094a16945c581cd158a580401686110c7e2e3430090e516da3a04a5e82268d7307ac110463f894a21b42d28b8b039a2b2435d86112c022e3459b802d0c0243941948b6d087a52f425845a58bbe195435c944e84631ccc2e28c9d27ee207c3f188d51b8107365c4909b039a2e1c118863f0b4a00b47ea8ac88c7f169444a88410c7e199e4448b9c846316945c3802d0f9a2cdc5a983ab04622e5c19493530cce211c5c793df170e51d465b8a39117e362c259880d837237ba333cb870b4a08c45ce8667114108c611887550f9a20ec1ea8ac88f9b16944068b930b4a2cdc5b687cd172e2d4c52c8b9d0c7a2e1c0e6cac9039a08c231ec7db0c7929662d28b3716da2d4c1cc87cd172e2e4c1198847171e22244488b9b170e51d41948659196e54bc5198a390182253445f8dc71b1612cc0168d7c8f9b223c2d287cd101a2d4a3e6c89517362e4c2d28b3716da08cc44d8b9d16da297c56f8aa1170e10f498b45a58b4a0fa456445b58cb24f7a2d2ca3b046316d444787cd0462169456442318b6a223c11849e5a08e17c2118c7cd170e2cdc2da887d172622241188b9b232a20360098ac88f9b22442dac5b526a51dde63883628b6b16d444a8b930eee2e3c3e6889b101a2cdc482c3d31a6920365cd8b9d0d162e1c5c887231fee20349f58ac8901b096c5cd8659170e2e4456f8aa116a64eb4a3a94771c42) (ReplayFast.packedGroup 6 0x38d445f84b30392070c66a4ef987c2571477f4ef3a4963032758c54527a23ac2773c61b179d35462a293d10e361d7485c8d511d633ac4448924a9d6322446064d51a60a3abc75586271d621f4c9258bfb17562ca41f48f1d1b5227549ec84e50c222f842f88c3701824304a978d5116f93ac69e88eab1d5e4dac3139305181a2fe45f68ba9164e0fa49d98ed10cb228d44ea8e3509ca18445ef85f1186e0304860952f25e635466a881051f72130406c4eaf977a1f4c5df4eab981630643e98c129d470c044284e079c0e21043e480230bda3a8a703c84718362f1ca7a8c150d8627a45a788411842194c7518e570406381c8154ea3908e21049bf4e0d87924ec2198c33118152bee5d48ab915f629e45bd92831c1939ae3a5919695d310745744e698e961bb272cc7d51621394e2da88d5221240ea2a2c5451bc538961b6821f19de0daa179c815103e0b1c1798eda8d471a1c34786a29c47034c0048e229b631f8434b8e4c9b173ebc37886ed03d620847204d7d9afa34fe74c844d1a7d35f62f685ef01ca2c6c0738505089e01bc5cf821f2b560da441c862b175d34fe74c821f1a7e0dba6a5c5030de534fe74c821f0cfe1f142f586f29a6f19648e84d23966a2dc48948b6e9a1734040819285252639047be824b0a52005a680c87f0c09006e5b08b3310da2d94394801a99d7187c6f14cd5968e1ca41948bbf2c7636743ee87df0f421e8c97b4cb984360a52651cc211766300c60d95d5169d3256101835f06863c5225ec4bd0cde28fa586cb0d16de2cd45bd8b7d240e46847584b0d961a4a0c23393cb28e250f2586d3d126da351c520878b129a372c5d58c051c4a2d1a540c34308ce414c627401b96aa2d845a894bd003528f633088cc931f1e2c8f249778fbe39a24adc79b236d251696591b490ef256c58a83a516a11dde1158e408ee31d4c685431b8636384a38cca3314823bd446546db8cb2174cafb8771233d19be4e98cdd0dba215c272908289e728cc70189430eee1b8a25cc4b916f2045c0758b7109e60f9c1f483e116de2cd451e873b1c4113ce25c8b7116f203ac63d8b7b0e42226c5b794d700262cd47108b50897303ac1ea889b18f620ec44793050e361d6c0168b8f086a13cc25c8ba917562ecc3f2901b1df22e8a279c3d510761c6ca228b6116d6406c77c8b5a89730f5441d871b01d6313c5198dcb09722fec5fc8c0326623d5458044b9989e28cc6e583d510761c6c7108b45169e3be481b443597762cec5cf8e2116ad0e4e942911e81d703ac64a436588d63bca19fc42b0cd63382075c85301d60d920e2c70305fa1bfa098c3c7218503ae562833f1502214c3088d370972044c098831909e610d41d081c5161a109c1a180eb0b9a348c337839281d7214c18c8b0d06862b1419f8427086a03ac98287191332348c519866f1aed071654091d903890e4e680885306322b1469f905310b507163088d3710a604c427986db0cde0c64562833f086a0e8454083930856071444781511a7e1a668d3885a8cdf03ac329852f8bde17b429790471d56180a1c9c85302620c645c6904904662b1419f84f3086a0e8425c811307262a0443b8bfb0f4e223c0a88a911a7e1fc43f792f70d3203cc3378d3a90ef03ac6a9885302622b145408791131d1b6e2798cb9086913ce0988a8109e62c348ec801312ed13ce5c680eb10ee1c843088d3710a604c418c8ac5067e4c145408ceb09ca13cc36d8d23014a33542f889452092030445e8ca30a6a33d2675cac5067e109c5c680eb10ee1c84429813106324c145408cc50406535c82449778c36348a098c6111a6e03ac6d886111a6e2b14540897729ae04be7dc83d5020a00b4098812f03523fb24bbc9770c2234dc075843510c232e63118d2292ef184469b8ac51502476401681a71af912e63088d3701d602844bb84b919d603ac5408cd5158a3be443044b981d602844bb85ed24be0af46c58ac5067e214c4238151171a352c1c98d3f0972537c8a5887314662af457f87f1197125de3c38853108e0544562833f171a362c6fb8d4b0726008c41d83951ca60c6469f84b9229621cc4b88abd15fe1fc48d889769ca71e1c0118853108e2b144828d211c03015c6f0c84f0399362e52084b90c2234dc0758d8b1b63428c6be4d8b958a184469b80eb0142290425c8a3f19ba0cfc2f686531aee2c34675d1cf1af912e607580a1108e184469b8a81005e2b14429884702a234fc18c8dcb129a2e343088d3701d64c1482484b9046648ac6f3837e805f1d6c8ec94d7005d2b1654088531ca62b1266cc6611df52e360758d8a8e330d0c6758ae881d7214c729953f01d60c64540871902a2226c19f8b8d022619648ef8a3f19ba35dc2ab8b0c971b2a044298e532a7e1d3c44d80eb171a20ec0ab855707d52e364298e532a7e2a0438c815101d6226c19f83190e9e580441d904907c22c3402b9115039a477c42781128e332a044298e53111e54fa075c0eb1bc234da1c9c7a50f2e2fea075cc951502214c0758151111e0d96312953e81d736c429380eb0e3204341c9824720923a9c64a83650c0235f21b2c10d071a0e54429953f2096287466e862b086a530c6928b0d067e109c70b836502aa02fc42780d9022644ac691471981d636c464a8a8110a6093c1c98b8d020a1d3c72c843481d736c429480eb002e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225c5d98c0d0e52096c5e3802d13b62e148518fb91bde2a4c86645cf97b2225c60d85cf178e1d2c6018753005a2d3c60a8bb3214e2dac6a88df48b9f210460a8201112e173c32696012c0d173e2e790111581173e60d932b0b9e34e456045cf90762d3c5d98b6b07d64b34601802d1cd6582c2e79285024e17bc434955b1d31173e30286ab035207a40954579909e1432273c891175510d642181cc866b2104610426b91122fd2100c26b0a8a173c0c783351112211c21a8335111227ac85a85450b9e063c19a8201108e18445df8b7117721e2c34386db06863184b00801316ad10d65f08bb717ce29ec5d185c50f16387c51a8e350f9a189c59f9601164108060c782012022547c1009011031e548a19ac18f066a4caa140c6f103d63eba135c2012b920a020c7c335031e3a7c1f3826a85030cd4135c8911581063e74f826b031e538a135c4351a0210d42e782010fa258f442481cd0e2608ac0c78545143e1f5c3ec839501de0e1c14094230482139c7ce826b1a2a0dde22d834b06ee25344b8927a89cf2b3c58d8a51152a2c7458b8b131b2a0d2c1948741230e0dda140c4350b9e08043e8963d1092073438984e7108e063c50f85450bde17c432985890d021424a5086ef050215e45978b1b162e2c4c3c595988af33e74485878b082e4b6c51c88bf0c4e3afa273c889086b0cd4560818f943e173c10087d12c7a151419a860107d20f840c7884111122dac5d98bc7169e429c6018f7d0e2614a421a808d294e4fa221ac6ab002e092e302824b2509063e45087d10b9e0fa41f08a1f040258f42a28847031e2ec45cf8b390f161d042738434831f1f442e783e907c2287c100963d0a8a063c5e28b69169a429c60084e79efa1c4c2948d0102064e4c942418f943e15143c5884707c20fa42e786010fae0e5442481cd28ea36a44a28a5315a62a5c5a08b3b166a2ccc32c85c5236a45b49638699235228d45168775054a063c0a1813d193a255c3a284e70af125163c58329128a12ac72589949b53073422d8b352b6a3ac45b84a1f8b9e151419a8c151756211c9ca860107d20f845a38b631112304c78e88492b0a4dca2e7c545066a3bcc2e788891d55173e2a283351de6173c4488a1e8b9f37642a287d304020cd47798da9107622441f483d50b9d37662a2833510923bca6d4c5450fa64e5250fcc05143e37646d483e91d3d37661008d39218136a62a28c050f16376419a8ef3108e395c6bb8a351c6a54c46d44a1f9bb20cd42a28ef3108e1f4c3c58e57164e3abc5a2949321823a7c1e48a1f25b63b9a50fcb7b0a8a0cd47798a39117e287c773c84917253abe2a287d30402099ca904e9f840220ea72bcf1d0cb21f4c5f64e079aee46d478e4335866a1512489c9131b55325613e8b488c4721b4a58433590da080419a86230eef20ec1f388a08c4721b4af987d51d3d0c963a083250f46367219ac33510da395caf943359082381c43693d104021a2c44b90090fc21f8c3ea87d1107658041ca83d507c22d1c5be902b066a0d0c80587771ba5080664a82011d5e325431187d51cae378a311cc9527a21d4c2528623040200b49ca8d511086514a19ac3ab04060ca457f8a7d157a12946ad8b7d2796290c52393a71c6a22fc21183349d5f225c8044e578c4e53da703cbf10faa2fba311cc95298e381c72b8bbf0c462ca272bcc95298e1f546754e07992a010c3ea94c09bb32eb45d587d3175136a67578bc099ab05fc06c812a992b32544448200992b305460d8ef30e9653d45e38753169e00b4100861b17b237d444b8bb31aa2429c5b5420199aa1d2c1008e071bb2080466a8753177e303c4238c950c4e57ca64ac61b17a2211c60a91c7109e514a100ccd50e964dac3a982011b52304c74f8b2911220f9c5fd8bef168e2efc0168c151e3a3e7c42b868b146628b451b8943197a271c30d86110d7e2f445f081b90c0243940998b7d16c603041cc8c949b5308046d4889126d136a610088911b5237663ea85449b5333543a594f50d861d4c38d8c1b169e2f1c796937f26f6395c2728203230640aa100ccd50e964dac3a9871b0402303c6098bfb177e2d1c5f78bab23165032100ccd50e964dac3a9871b0a8a080421a8b4d16822cec5a18b391666196476886c31b52275451a8b3d09ca38d4313861116262cfc30085f11bb23dea21acee71df63be421a865917d6429c5ae4efb974a19645d84ee79dce2e9c5d88b9f16aa1b0c8884ee786523b9c77ccc01178a429c5b44ee7886a459470f420199aa1d2c3a9871b0fb200b41008b4d16762d0c3618da9167a3544592c627162508069b5802d04022f1430d8bd71aa24dd2100c02d0402382c32c8d51200508060168201173e186c5d08d510d6b189c58d420186521ad459283b70c4e2a945dc8a65177650345198a351472380c71a88bf235e311c93d8a13213207cc100840f1e7a36842328f7a964b2c945918b1d281a3ac62e28eb70f991ad6194802d1aa23b245198a35145a28e47018e3512f222fcaf38d9d17722eecb1191af04020ca46ce8aa5188e318435a86010c8a3dec1cf8d81217e3cf26a8c3e1171d33569e88eab0a8a3abc6a88759005a3bcc4238eb119aa30145f6878b0cb2189c7cc8ee71df22c9a66ac02d0fa62eac78e8627165233545b18ef928d933565a383291aee109c1d58a351472) (q (ReplayFast.packedGroup 6 0x86c19e867b179e0284360849b179519ee33c8941142e21b41aa83f12c5233741a28d770ca618cc4a0841d0eb6138641d85ef072a3b5a19ec4a510a60fc43a787f7209a3f7c3c2884b09c23ecc2d6806d0af60c0c19e957b110608a4295467999ba313c1a2895908c242546bb8577051634a40b389410cf232b44688ca518c624440ed8e17041119e63198395075619e47368b428cf318cc1ca94a48c6733746bb895908c234a40b38c4f0aee318c1a290950516250420e8679004e02ac46888cd1192244449788e711ee19ec3418c510c6639dc1d680d3242e178c0a3807901a2267a319c1db0c660822341cbd31aea378a319cd7702ce11841aa83f104b651548da8f8d200a25b403c87e3197a051c3198d6c8cf733746278d770aee25642308d2902ce0d1484a828b083a250463190210cf30d741b083ab075a00a40ed8de311a2314472543398a6228ec57b428b928210741a2833901820154028807300ea014c038828b1bae0d840fe8a8f1496256466e8c6510b6364407586d9133e212c57986371f9a18b649594308af33bbc4b8449b8c6e267a19cc21b15d6337483f4335a0d6216a145c21b15d6250466e841d068a0a2c5798c6510b61e1c32985ef05cb03041b081f3292d0a2e66e84fa84c7185c577421b99ba44820efc6d903bd041e3308ce0808b473489e8fa88067211c0198107008907564258156820f211c44a8c21020e04dc329889b176607541ca83e907be2cc45b581cb084e213c21e869883ab211ca528136820f211c09b94e90066211c022c907026d00ce4238033008a523409b40cf87a64922022c8470c5900ce42380330062033c19a4031908e00c40228136819f033c4238263108e3b02067c8470066075460f80cf020e2daa067c847006607540678c1e83ab211c09b82e50141033e1aa88470c3a2f6417285788067211c5c280330ca6033c5d9828b183e228c3a48ea11842086c5b5861d0686109c5ec867703aa325a145c847026e1d6414595c305cb497c33b95a08517211c09b87590cf62282067c847019e0a2c10d81370eb21e0c496428b9d5e4ff210dc847183e22743a48107a936041a067c8470436226c60f80cf0515086e42380cf043619d492f889d026e1d641f2804d0671086e423849b019f033c4238578819f211c3a680cf0cea497c33b96010d05033e423892c808b1d640184033908e01145b58e9f019e212c0198c1f0b9e1f2caff889b10422ecc3b88397170900ce4238033020f497c4094033908e01145b58e9f106a237433d803305c9033e423804516d63a7c3299497043619e492f8c21019e307c46e80330dd9033e4238bd9292e07cc5b580a1109e0734083841d1b5228cc4a180cf2c022cc274fc137169e0ecc60f4045872a211c77c8ef3043e087433c8137113a3a7c7588ee3008a4d22779cef306e13be64238ef9183e516409b4ef9830e211c41a8ef9043e19e4037858d0b12227474f86ec9df30e541b48ef3808a525a771ceb1087601149459243292d3ac61ca836a8067552c41a8395108e0d541da83b3287e4bfc5988b4f00662f6492f86770d07086c64b889c806720d42ef8589108e2274341833b0312060c2638c672772041434e8fd900653abeaa58ea1908e19d45ec867b026e4c9274fc749006139ce20d94309caf1b1c1a8897e9c9724441044df5848e0a4a6ecccbb10b630826d4cda9173933d6171818500dd151e36281431ede40a42a38c488d2b21c434a887288d3323c3f884691d4115ae322879b10ae28b465e8a33135a21c443a82ff0fc20664624899319ea15ac277855299eb54742f480ab2051328eaf48ca30d1635642988bec998b116405c4ca38d162fc261cc84d18dd2b0674093c08d2b1a5404249ed93da2f220a4d213029114d6a0695271465098e42585ce826f2f1c09b82628a1b03947124137805a2b0409b84d9988637bc7dc81a9053316cc14c4137826e308444a883f0b9d04de0168ac109b22f648728b6b169e2e141cc8535026e2ecc1f3889b1dda306c2e78c0314d621340e64137805a2b0426c8bd921ca1434252853510a62e140168ac109b22f648728b6b178e04dc3a588a12c16213c9198cbb01fe2c64a9786ab121703040d4812a826f109c2528853170a300c6518137146636447a94535805a2b0426c8bd921ca2dac5a78b85178e303439780571216300c7398c3904061b047e0889b123e27745d98cf5156e109c29a8cc4921700b456084d917b243942868b4f181a08cc5b583991bb22ecc48586532b7e17b42f78127824e411a6ecc89b109a173a485c3432a5e35dc0608a330be225344854da99c262daa6cac3db11413456776806b25a1287e10981f093d7119c8da8d4310e5265604f8c608eeb474c73145cf8b9e305460d8c210f161dd451a8e3504022f1c4ca8e950e8230343078b4e932b367c60d49458f16367a2e7c4d90b9d242e77190468eeb2b0460a8c1b09b2173c610878b17b208043ba8b4f178e1d046cf8a051c06242c6018e711c52194c8cd8b6a9217080460d84d90b9e308460a878b0eea2d3c5e3874112160f9c1f08bb322722daa485c4d9182a306c2e78c211dda089476e8bf68eeb13642e78c2117b23054b008c0d0d92306c3c58bc71d2a1c9c501866f1c1e300a2e7cbd90b9e2b043ba8b4f03ce4caa3bacc1504024cac60686c91836) (ReplayFast.packedGroup 6 0x3194167841d10b615dc014828b0f0628f201fc941068a10741b080271cee077c145895919ba319442d857702e2034436a811f007e22d43d488fd11d2090c1da899f0eda10042038199015619b40a342438516077c66e841d10b631942bb8941068a0d8401380d10daa05c401f87a9023e13ec0188959183e090c5c0899f08e20b12121c3450062047c14581df19ba107442d8c650aee25041b0802701a21b540b8803f0f52237437b82e51cee0e541df8baf04862cb41d88b4b05aa33421dfc4fb0062307c561828b03be337420e885b18ca15dc4a0834506c2009c06886d502e200fc3d488c9023e0b9473b839512b211841d58c631a524cdc5a582a50156302416a87571152141c2648f7e8487045c1b984fb0062307c66e841d10b631942bb8941068a0d840138171051600fc6368955048639da162c76d18c500fe4a08345083a0d8466e885b0bce25041a2841d06c2256466e8c65058a101c05590950332216c0b88e77007e0ed406988e311ee32dc0a3403f92820d1420e836112b2337463282c5080e02ac84a885b02e239dc27d8031183e2f542388461007e034c47289550487385c1df403f85ca3374632878701a200c43cc8c11068a256484a84fb183e11845d78471170211cc4a0841d06c20b1420380ab026a066408f80c11cee0e541458117076201345a588770eae55ec10886ed04863024281899f0d9a1b2c52580bf0b1e00fc00b411f92820d1420e836119ba216c0b8865318ca030473b8031051625642f180af0bca0b1484a8407033218dc0a388fb11ce047a2f2c0af0bc605c432985770182009c45a88e9023f034c1da876a81a325041a2841d06c2337442d8171004e39dc06885e3015e179408f80d28bcb337420e885b18ca15dc27d828b12b20d1447188e911ee22d42fc82c5212a300c20384750c6e051a068c941068a10741b08cdd10b605c46328577004e39dc018828b133e03441da80c515862ffc87190ba81a30d144cf8cdd18ca03ac3b28941083a0d8442d81710aee0b940138e7703be13ec018828b12b20d542f28bff156a300c3d483b326060b1484a8f4f2af6101c5fc80ab0d9a1b2c45888b311fa23a449780d10cdb44ac06945e599ba107442d817118ca15dc013828b12b20d142fc85e5116a234447e88e9125e388ca18865d0cf10b960ef841d12820d141b08cdd10a6216c32980c10bde29520efc28b12b2250466e841d068a319442d8eeb155615dc33685df05ca19840ef8e7706c2009c45a88d111d224bc08f8e2283bf0b944ac8cdd083a13ec7758aab10b631942bb828b0cc200a4468892f191218dc488866d0ca625041a2899f03be096c70b8e9f1fc50b9627d83551c5e0b947258cdd18ca1e6c20e885b15563bac4ac8eae85cb33740188c650f0e1e6c20e885b0ca619b42ef8941068a2fcc5ff82e50ed519b666e828b00622f6454184fb17aa19b449388f70ec2307c625841d10b631944ac8941068a385c73683610bc6032c33c899f01a2100a5eccc4b19ba13ec632879b15561074775885b12b2392c7508bd91c2e3abe7368167241232240ed911b125539b60148cdd18ca1e6c20e885b0aee2aac775828b12b20d1445a88d1102623f4488892f133e082464480b51cd93a86725802919ba31943cd841d10b615dc5558eeb051625644a083450ec219b446888f7124e2444644867906ba0ecc10480091cdb076ca1c467999ba1d8420e885b18ca25641a285e30196267c0a381990cf1392e66e841d09f6216c632857715563bac145895912820d141aa8e7706c20e541d983b5004e05c47a788b511a2233447e88e9125e388c2f180cb133e19e422c80d115964bfc759914518190346239847501a2562233ccc631a5219e40684c4b99ba107401884fb10b631942bb8aab1dd60a2c4ac8941068a18bc89586612af22f645348aa9116a234446688e9125e385c3c18e7706c20ed4711478399ba107442d866118ca15dc1458959068a1e0c6254da9a00a318a644c41d068a100c90482f72009312e409899e951f1b045ee4a4b95862a0c62548dd918a302243bc75706760f2c14d47838c6e3f340ed920889f7337420e8cb710a6211c66e841d10b600c47a184fb072a0e741d783b516ee3bec591848d1f52184c53d44fb908e13ea319c84517dd13ee66e841d10b625041a2835d0182214c835888280631e0c3af803119ba319444786330f3613ec5f54813859e4a840ef47838ebe086c66e841d10a637623afc21b108e04dcae1821b108e04dc3af87530066250420e834509c11d7e018821b108e300c019894113a610741a28c0d01421b042f6875f09c11b662db8c888c6713ec5f8403192823374018883b072a319465287870d0500c610d8cdd083a1d543ac874b026e00c442d933b1dd6211478e449b86aa21dc59a839b1625086e3198cdd18ca1e1c10d875509361a0e0f986ee8937337420e885b0ca6126c4a083452081086e66e841d196e18cc10d868311362e92341ccdd18ca212c075467b87364b7c566463399ba107431986d5283a4e0c65b93848cf301e40a346338c66214c43680070eb23262319ccdd083a32dc5f5884b2705126e319849b19ba107444d93be8c67086c66e885306aa0fc4abb449b99ba1074ae6433d91362fc210dc95919ba0d1462784611aee1e1c6318d29053a18cc33c86d501d6))) (q (q (ReplayFast.packedGroup 6 0x8043c488188437014c03a805500e6014403881bd25ee035c6eb86c3048607cc04d809d1a8a1c6c3a78b0304021e2457a881881af090c0f981bd15ce035c583874b04362c0c10087410afa351480a421b81ae2c1c2c3824303e6223c0358ad70436098a2c3c06b15ae0eac261c89b15c5098e4478b0f0136025c139822b1c821f440358ad7112a2c2c44d8ae3084e3c6c4b7896d19ba32f47808d7684372c3c44a8b0b123e337410d8adf109e226c5798d3d15c5035e5738743048607cc23a80d7161e2b9c1d983a707720ef456b8adb15c62b3c68c810504c5035e5738743048607cc029807500aa01cc0288071037a4bdc04d809701ae2c0c3ea8ce9140a28044908cbd202a09dc00a8395074e08ac22c838b15b5035e5738743048607cc23a874904860e541d983a707720ef456b8adb15c62b3c10f82171a4a47b4ab185870f7a1c4426186ed06d6137406b457da13e33a21dfc89315c50a2e1d982030e724f846839014848740fc1458b0b112a2c0c0de824315ae014c03a805500e6014403892f70afa28147018e2915ee1d2c9f442f391122c3a145c1bd04862b5c029807500aa01cc028807125ee0bcc1da8ae3113606f4029807500aa01cc028807125ee026c04e8b030402206c5018cdd05163b742f143b5884e0eac8998f1a85e701d4039807100aa01443c38a491591090e0de8243160e0bcc1b6836f072a0f6c1f0840f15c62b3c78d83b512e62c2c71a85570afa2c0a179c243160e096c1df8acf00960ed41798ae6876b090c58381bd112a210c2e78b0315be2b8c2be83b7141a22fc74e82e50769173e2238e928afb014c03a805500e6014403892f7101e080404d809d103633a43c387890e361bbc57b43bf837a090c583805300ea0154039805100e24bdc04d809d07c2039463d8ae715d62c0c1008741103a28147018af115ee1d2c8c642e5881e111c78d8ae28487090c1dc82d385ca2b8a121c243077e06f41698b0b06de15e6207844715c615e478d42d380a601d402a807300a201c497b8837143a33741b7840f1b2221647758af70f0e3fbc58141bd837a15f41699387160e0b9630e862915d6471456742d3837a2b8c2e78b0707720b4c57b82e516061ebc7f781f308ea0efe3a18ae685cb026c04e873f077e293c0f98a230dde38d468f42d38b9e2c1c571883f1616026c04e82d30e72288c71a82e51f922c0a172c09b15c6173c58383b9012e1ce40de82e505a5178e56f884f15e5173e41f857d0b77096c573802d05e515f656b825b108a21342be8b0e8b1f213456f44fb8f5e13ec481457d800e2b7a27dc7f710961e142be92291fbd0efe39f83bf149d11d641b83bf996240521dac45b07690b9651188bd04f60b16115904c837b20fc162805300aa01c4039807500a206f46eb871b01362c2c1678b070e9e2c0c573879b1b3a280c66e940d10962bca167c3b9077a0ecc5718acf15ae18748e28aea858b096c1628b0715ce00b416782e505e50ed66d08ada85e7186c3138aeb1faa2b3a172c8970c36189c5758d51159d0b3e12d82c5160e1d3c581805300aa01c4039807500a206f46eb871b195e248450282cf107e2c2a167c09b013a3f22162c1bd0e36096c04d8097059e288c45e8caf04f60b141158adb15ce185c3158aef239a2b3a167c05300aa01c4039807500a206f482a8dd6858b06f438d825b195e40540f982c50e360dbc20782ce85ab30f467c8f1a859f21344228adf109620fc587834b15e62c2c238883720fa3382162c71b037a096c65782439bba039476341bd8e9640fa0a3cc212712384209cc005076649ca09bc0870bdd01e603c86610cbe234203cc85b10ae10ac3d288d0806704dc019892d00f258043a98b310c9a06f203cd32b181a00cc2e7884b0066306c09b892d0c9a2f1c2e2875918061b040f38c210f361c6c2e7876504b62a2c5658b0f17ee32eca068535289227543378a2d0fbe1f7427884e9140625e46ce8139094a189c03c4139858e0bcc1958935132223542a981390d1a191a019c033026e1d6cae0883a806704dc44d8895265a00ca068c3e901ca430c8cd91c70be2583478c4033828e226c5d98b3103962dac12180330bde03040688e8c848704dc59894e9170a0d0c44a8c2111362ecc21383ad03960b3c60a880f04b62a2c5658b0f17ee32ec16282431bb21a6465980cd146e28e42318465117e12cc6c485f1065a49b42728935126e235463685bb0f2e2402167c13711362ecc44a8c21109632ec1678b31028e072c5b583ad29d2109c34c884d08790b3e44a813711364cb2162c0c10487225465d813711362ecc610814716d653a4a978b84828f476409b40d1826e53a47818b8480f34cb459840778eb2492201fc561114100161aa84fb00ae01e412d803f00520a2c4ac8cdd083a0d1465b8c6510b60b3c2bb88b5102623f44cf8077000a00240ed943680f33374539407799ba107442d803f12b2318c69481db0c6e0012001ccdd083a216c3358cdd18ca107442d8577007e0b3c014828b12b20d1445a88cd11a223f4487892f000e096c409899f00060344002800903b610042038475028d001601f8cdd18ca0b3c20e885b0aee0a2c01488d1125e233448788b511fa25641a282091b2250c405a814700f206646d44003800601dc0028209196e3644ad4411f879637d2068c03f19ba) (ReplayFast.packedGroup 6 0x2c1c396809d161620dc51388bf041a1f9457f809715c63c6c20b858e812f0114038807300a601d4028805501ae31a410687e515fe026c04b801f160e1cb404e8b0b106e288c45e827b04662b6c10d83c315ae04e42c7421b84362b3c038807300a601d4028805501ae31a404d8097003e2c1c396809d161620dc51188bd04f608cc56d822b144a23d423a81f3013249ac56f813915ae0e2c1c780ef0242030425a421b80e201cc029807500a2015406b8c690136025c00f8b070e5a02745858837144622f413d823315b608ac51388bf0132086c2588ae3079a08bc57791cd227e2b5c09c8ade845f011400f8b0700e201cc029807500a2015406b8c690e5a20dc50d8cbd1a12086e038807300a601d4028805501ae31a404d8097003e2c1c396809d161620dc51188bd04f608cc56d822b144e22fc22c821b216d083600f8b070c26083210dd1cd2582086c56b420d80e201cc029807500a2015406b8c690136025c00f8b070e5a011441b8a23117a09ec1198adb15de39343428fb9159e007c82c409d80e201cc029807500a2015406b8c69003e2c1c396809d117a37e204ec01f160e027456b807100e6014c03a805100aa035c634872d0af201c4039805300ea014402a80d718d2026c04b801f160e1cb413d823315b640540f98262813b011412d800710862b7a033c72d106d011658780451606019c4458b0a80cf007c583804516062c3c038807300a601d4028805501ae31a43968067013a20da033c04516062c3c00f8b0700ce02761dc83be80cf027456b8a27117e288c45e8b0f00e201cc029807500a2015406b8c69003e2c1c396809b012e026413d822b04662b6c0338ae309621164121838a813b289c45f804516062c3c00f8b070766022c1df4045961e01c4039805300ea014402a80d718d2007c583872d008a2c2c04e8ad70272212456f409d803e2c1c1aa82d3003e2c1c0228b0b00e201cc029807500a2015406b8c690e5a026c04b8099013a0ee462084751446289c71a88bd117e311c13d8f1b09621e6c1178233082e08342408963121901165878045111a2b8a022c01f160e214c038807300a601d4028805501ae31a4396809b012e0ee402282e504f60b5413b42e5803e2c1c1dc880f00e201cc029807500a2015406b8c6904b622f4511931485ab2b5c00f8b070772214c038807300a601d4028805501ae31a4396809b012e027413d9015045e07cc16a820d121e27cc17982e512e638d440e8cc3188d0bce00f8263160d0b5600f8b0707720b54207826386d2090e1e38ec6808b007c58383b900e201cc029807500a2015406b8c690e5a026c04c809d24b6288c51384751c6a22f445f8203103a311c0228f1b09621f4c20887ad090225a44fb401f803e2c2c179801f1616225458180d704860284579807100e6014c03a805100aa31a439487db19d22824500424395ce007c585825b04c6090c145c02d112e3542131cad704c6096c0168ae700e201cc029807500a2015406b8c69003e2c2c44a8b030c222bbc44b8ae305160e9e7dc8def035205fa145cadb0c7a0bca00fc01f15ae214c2dd427784662b6a139c8450401007e00f8b0300e201cc029807500a2015406b8c690e52026c04e8273140a28cc40e87db161e443c32c8d7711222b8a139cae704e61844577427380e201cc029807500a2015406b8c69003e2c0c3948921008a2b6c131825b005a1362131cae70487189c567421b95c6022e2138f1a803f007c261404580e201cc029807500a2015406b8c690136025c1cc958a803f035c12d809b0132129410d8ad7003e0e541db839f159e2b6c573802d171e2bac0508af3008a44ac51c88bf095e1164a618242808b0e7c56d83b7159e0e5406b825b081e36843068aef008a07ac8e6401f84362b5c06b825b04c63c6c74e840f082e116456f801f15b6119c4478b0e803f3684045908919da07ac129932728460c24206884f02f2007a131c21b15ae01c4039805300ea014402a80d718d2026c04b897112da248465e82630e361c8c57b888f161e09dc69081f315b608cc139427780e201cc029807500a2015406b8c691f1e4bdc6908d8315b5098e49088f315ae01c4039805300ea014402a80d718d2026c04b8099202a09ec0f9822b04662b6c1e48ca906da03bc0608121159e03948e68ae715d6090e3068aee843701c4039805300ea014402a80d718d2096c1aa83ab084e3c6c4b889210436375c3918cae8437086c57f842707563c6c4b8892100e201cc029807500a2015406b8c691f1e07cc80a872f15cd086e21383ab1e3625c4490807100e6014c03a805100aa035c63483b50f0e2b243aa8ae70e5e1a0c80a41bd91222c3a06bc05300ea0154039805100e206f497b809b013a090c0f980d71bae1b0c10d8b070e72098c581878918ba274cad1426384c62c2c06b821b160e090c0f9805300aa01c4039807500a2375c39c847507722264571426380a60154038807300ea014406b8dd704362c1c39c824303e606f497b809b012e0a2c8d78ad713b2249480a8277074e0ef41158adb159e473485b421b837a014c02a807100e601d402880d71bae090c0f992f70436098c39a8b03112a2c2c56488951616226c2ab8ae3076a2b5a131c05300ea0154039805100e24bdc04d809d202a247c49089d3140a46bc58588951606)) (q (ReplayFast.packedGroup 6 0xd4845458f806a409a2c3c035205115f601a801f212515e600f80351ee515ae01a8d048a9300d479e44e1806a007c7b144d9806a22ca007c035001d130e01a88aa898300d400f8fa2896b00d445744af806a22a2240c035003e312223ac035003e2362222c01f006a23521dfc035003e22da1dec035003e233a03fc035003e01fa1dac01f11690e2e00f88d080c3007c0304377803e233219cc01f18d90cd600f88c885e700d445342e5806a007c4b242d9803e00d446542d5806a007c6b842d38d462e8a167cdcd22150b0e3aa87cb2be909de3978d2e84cb007c01a8b57178a299459d8b9f2c722dc2131c01f006a2d7c5bc94c914ea2e9c5a191131801090e5b08b4515f6302a117ca6f1849086ea9e8fbf168508361c785a507150756a128b98837b4c641c5415b936a303206bcc1f173230245ff8b810d823d82058cb731716589c566409d839e040c0964099a50a04b204bc01f006a25641a58c53159a11c47c28e83033e168c7b1807f016602c4497899f1d5a10241619034811706d4831403b97e219745e94039880210240b2906c806f007c01a865d0b9a1e6c7c38857145a32f44bc8db70ad500d655280350c4a2b0a01acaa51f1600dc01a8841156100d65528037112e2a8c4448acb112a2afc0458ab500762ae401c80350e66189c54a86012c022a7c54b839f23be24746de403781162b1c01d8ab9012e2afc447889b0aae2b2c5518a9b006e2ac404c81d5152d02660458ab50132223c565889b1546022c55a803b1572155c54d8037156238844258b8c806f022c55a803b157200e401a80370cb21a2c6bb826914662a7c49095d1152e4bac04cc73b1549025e01d8ab9101e025c54b809915622a94563803b15721d4c0458ab50f36203c3999449031e211464c4099908e183a04bcac704b6025c551889115962a940168fff152a0264558884b01162ad439a879b101e2af40c78fc50d86056c501866f1551026601d8ab90c022a7c0458ab50e6a1e6c768861b14662aa449090e515360e646e2409781162ad439a8ac70f36203c25283291142211c5588ed1146a38d46ce8aa48117025c01d8ab90c02022a04bc097158e02645588a9f006e222444b8acb1546027434582691535025e04c8ab1153e025c1ca80d7153652544a58cdd128206f455183e7011506f66bb85492396194c7c48aa881af025c1ca803b157200e401b806b07c20f6c1ef8abf152a2a8c54b809d159621241bb8aa0813b025c1ef8a9700762ae40358abf07b62a8c19483e1152a0e5401c803708ce0dfc4a6897113e9026654f8097072a00ec55c8039006e211c565809d07b6026442792bc813b21045638097072a2a6ca4a894b0062378204cc06b1096063a04bc03b1dda2ae203ac3d7012e1d5c10e8445192d00ee01d8ac30c4a2a9201dc075155a00e401a8099156a027456580d700762afc298871d1a1e2b1c4f18897124a2a8c9758a9703ce298a01dc0d7013a026455a889511362a8c5658039006a00ec10d8d1113c624944a892eb1b722a5c4828a9e81af02745658099156a00e401d8a9b037a2afc44d8aa301ae1f9455e820d1a22086e3908aa4841b225456586f7007200dc4f189e112a2290c4268aa11c9e36ac907868515622a7c16c8d2081af1b0401c803b0e0e27845218e2b10e2035c0e641bd813a2b2c04c8ab5007214c43ed8d0f158e278444b884314862a8c7158aa0813b026455a80390076211c444888f15622b1c55f871d186a503204dc5b30982142a04cc039006a026454b809b1536027456588471112223c4488ab1158e2afc55186590e520eac8688d76813b026c04c8a97007200ec436809d037a226c02b8abf039a1f6c394870513c2290c43880d78d16035a0dec86d007200ec02b81cd037a33f44268abc837b2a6c5518ac713ba33746bb865901af213c558409d81362a6c04c8a97007200d401d8895112e2afc55187db0e520eac3828c871b79026e045809900ea2ab4552802d21ca186c55440998eb2099c045cfff152901d63088aa480e72fc444a8bf280e3314c142887080ab265c2a94053a81a2eea028c6a125a5007e00f90a515dd007e81e8b07003e2b4c02883e9159e014c58581e704c9014e00f8ad3207a2c1c02883df15ae0f4c56d834307d22b3c1ca809915c6109c045897112de250c66e835d1aea030419a8aea80a3026481e8b07003e2b4c04d807500e601c402a805100a6027441d81e70e361d643ad8b0b1a6a2b9c6eb8b0310da1e6c8878d9d1d6e3b4204ec09d15d5026681e8b07037a035c585801f15a640f458383e50132226c5814099a07a2c1c038807300a601d40288055013231a400f833915a5035e81e8897160d026681e8b07003e2b4c04c84eb15c5027630d8ae68133027406b8b0b003e2b4c81e8b070ea60264ae88cc715b62b5c1a18467072e022c21389710d32250c329866509c22baa06bc01f15a640f45838f05013a007c569903d160e026c04c839507be0fa41f283d315ae2b3c5718adb08ce0d0c2588971129a31e48978aee813b40f45838b0f013a2224585409d813a2b8c887865901ae40f4583801f15a60e541ef8ad7222e022a06bd03d160e007c7828ad2813b2c3c81e8891160d025e10e8368808b041492a86071f7216cc633401f803e2c1c167804500e201cc029807500a2015406b8c69003e) (ReplayFast.packedGroup 6 0x24140424371ac062f2c1b88bf503ce41da1b8c37117da5804801437197e200645f5879b05362d74298803311222e948b18a351c6a2ee45f8801917d614c40198e950c650a6eb018bcb00322fac1ef8bb920ee079c8ec883b17ea2fc47828bed0a6200cc44886271646354461b80e523360a342c4868103120dc214bd22f10e5006600c8ada850f0f6c3ac8267009a4c2caf6947e84433dd47048ce2803300645d28891006608843ac8287109a073414b800716b90a1e00c8ba51136225c4488bf504421d2c83b8bed0eb22d0438d8bb900662fbc1438944852f2a94801422180322e945dc95c91fd100665dc801916ba2b5c5528fe880330064019888f17e23cd45918e0f16820ca41108b77072e22245fa829726e6116c7454297884e1aec89888451c0d08864638bdb094a400c097d48d025d00662528a71086a2fd400c8b41200608845f8875505360a5c0358b5d060640445bb4303a22a2324439822b0fa2487a14bc22117e21d548018019168210d45fa8bed1a72404414b8b5c853740440424221886a21b4252948882131d540358fef142213ec428810915920934b0589d926424532084c06b1fde284411082e305ba042424a8d6082131d5408489d91cb50a5e2528a7116ee021411988c884b308743ac83df052e0a6c18190e122d2368412c40199c1e58cca468e0f009a10d45fa801916ba4624a69401996462ddc1d084a5010a29c41a1801917b6414c45a4435886a516442181cd106a01cc5a08bb915ce584a21ac83500e62d74571962d16822b9c5dc9129141a22fc7c9843495cf22545734ae3912a2b8c573c83f04012b8e5ed8ae310da3d2441a8073168221c45218e3522522ee2571c6151c1e2c8a56fc84d17dd25165f78bf104021d044a24adb97722b5e30d8bca95a71d043c4950e8d4f024404686a6959f11d448b823895974d349864ac9abae1bba27dc74909f52b1e1d28c768e172b743c2870b2275112622492fc958704f40a08ac185460a84465494996e22c745db8949173d2afe6ca8eec957b18146548ced0c0e06d48fd4287940a28046e58cbd050d2ae60859190956b021c9939222945f28bc8234ab196c22d8c86094b9280d2ab6021820113b52aa66398aa587c21432551c89b154300b46a84a9f93220cd254dc6ab273d2a5e6918b7e952b07240e188ca951f4c3cb15486b81ca3a6443583dc951708cc411480181222004b0a4a7d80da3a421eec3dd25a929be7bf88211c31298e048808d2a150fae0f383eb107503b60768be287d7225c1f54a558cc21912527d0b316b5292e0e6846121ae2caa51eca3d167128ae52587351455292e5a48723180d19e62938f788b2303941ee92388ad33c7c2b485910c4e0ce433c4a49976e1d045f14a3d973e1d045d64823a3be373c87642e185c232e23b8c8230ee10e1e1c380be941301a4ac882dd192d0f1e07283c71c4927ce3ab83c524911266aed9346892f125c24c49d99a9e558c8ff80169383038c0c5476183861d824b2c20112c926e63e8958727a126d65458a790fca29f24d1cc1116c60e745be497781d6215a4b4cc1f18064ba46064965abbe30424b1c105256e49323efc7df2905257e0ea897e926f4f9c127492d8f321e5c19a491f97ca4c04343884717e51eb6496883d183e210c5cc8d2b17e6203c01e8a8312b2267446b877b1fea1e045e1878f0a9e153448f887106a2290c5228e35138e1eb432d86390af210223d6c5c50c4e1afc49b8141027a1eb42a34937880e10240b58578925b20f460f8d2b0d9e1b446db8a3f133a2f0c48fcbf3101e00f42e2892d183a20f460f8937123e43243c6854b2b26280a49bd43519ce2802496c78b1e8635ba48fca83108620f45cc8c1f0cc224742a6891f0cb642ac41885db1b6e27042618a3f02d615f47fc491f866a15e4257887906a628fc4ac8408923b192c32385e30cb60dda488cf4d1696416c5c044d3933a33744418e1f10ae216c32286430f461e840b284d30b32018402a4903884a54e2480cedf179d23de5478bde91eb2b040e648dd8eb2581237ac9b9146629043228643159a1bd246cc4af0669235622283348487090c5fc46ad8d823d7a2fdcb450a622d0a03cc23310e229044a68dcb0e023b3c382882f00f229b45db8b21074a3c1c88186ad08ee03c445740798466146458e85fb1915007e00f807891a3007c52547a9803e1ea22a3c01f1eb900d601a801f0a8d233e01a801f1ca5233601a801f12ed1c6601a801f0e3111e601a801f08f11d1601a801f0e89232e00f803524d908c601a801f046111b600f803508d911ee01a801f08f514e600f80350a71232601a801f262d22de01a801f2c7122d601a801f2565170601a801f0b81017e00f805e9167007c6e044ed803e00d427648b1803e3db2457c035003e573a455c035003e4e82024c035003e0122454c035003e444a37ac01f0de9229e00f895e8033007c01a801890ef007ca144819806a4812409c01f2b3d1eb601a801f2afd1e0e01a8f708edb007c76d476b803e3f2a3b0c035003e3272091c01f006a048a383c01f21f91a8e01a9166832f007c0cb4679806a007c4d1466d803e00d49734661806a007c7b7463d806a438a30bc035003e4422306c01f24c9179e01a801f1ae5179601a801f1ec9178e01a8fcc8b9f00d48bc45bb806a007c82b45a5803e)))) (q (q (ReplayFast.packedGroup 6 0x29c07688911e9103b67ac813f0d1e029c423803302ae0f9444d80ed0f16160442781cd0006319451f8fdd050a57449888727037d055e4238e0080e301c4989413f814e22444258f4880e321b47a48de101da14c4988886d1e92055c26c87350d1e1b0c100879b014e015c09f83db030a14dc18b8a03147e16547d38071002a15f422c8993211233b41269463041634742e5949c827f03b4298931110da3d240ab84d90e6a1a3c36182010f36029c02b828f040e04fc1ed81850a6e0a1400a8317140611640d08595211233b41df824d132e518c630820b899203b42ca80a707b621b47a4862f238e488c2c081a52192131c2a8840f1919081e076868f04021b0cb21418581da029c1ed868f0402205c29b8a02814f029c7a488450309068e4948480830b029c7a4888f01da029c00c86590d1e0b4c06784d90652029c7a4888f0402387c51a8e35280e18cc52440cf814e006434380cf014e06147b4875905a6214c53d82070416068c8578f591aee28cc4a180a5291a0a12105c0a700323d244478be3019e1aec347878b04163b42103c0a71e92223c5f181851ed21d6406781f3040e1a3c3c580a71e92033c0c28f690eb207cc103868f111e214c53d8be30d76215c105ca351c6a3a545db420783461bba0c2c0cf0d76096c05380191e92223c16986c1030a4be47ac879b0e3a31442138a33146a28b46f28e031b9638d47328cf30f8616540fe868d08ea12042f1820729161aec5678702840f132c261834912fd061606786bb014e00647a4888f030a07cc343853517c5061605380190d0e0d5406786bb0d821b5412d80a700323d2444782d310a62f8c346868905361e6c38e8535146a38d44f787df08ea243c10582851b424d8c0c2830b040e076c4228f3a8617214c15e884908a5082e05380190d121a347a4888f17c61e6c06786bb05a61c7436a8853053628d471a87df08ea243c5198dcb0a6a096c10588450d1d082e6538ecf0415033e8c480ce8417081c105842905823872067c0a71e92574414288450d1e223c10087530dee096c16992f91eb21e2c2138e07146628d44a1894d13de0e5c05291cb068632b40678b110ef21df40ec86cf0da20b041be8209015212bc48640cf83e61a3c0538f49111e080400c82d310a61534318854f0c761b0c3688f690de21bbca50858b00de0af4104890d095e02a42d240a785a6214c42388a10066213c0e680a7050a033c3ad830b0aae3d64018894b147e36e4038822b0fa2413496783f30d1d0c2e42988471142033c3ad80a7050a213c0e682d304ce0c2c7ac803112de18cca05430b819e214c42388a10eb6099c053884f039a0b4c02694d31096211c019868f01d60fcc90140cf909e073405382850696211c169803308c2214c45084d9073e015c2ab80a12622471c1198e871e0e25344b8884b0fca4f8a053c0a710961a3a053c0cf09b20b4c4238033109e073423084170d0a1b9c008931120221b243f2914b148228fc6e58cdd000a36447ac931307924d9c2c09191264e1cbc13b9223061626f49388a6d014e1a4c45746e7819e211c019884f039a214c45091c3000e3d62067c853108e22841698033109e0734230841710961d6c133804d108e00cc34786e72622452c51f8cdd000a364406746e787a61d6c3b88d66819f3d6406793128d7718cc5ef44d98c662cfa23fc4d908fd1a3e5f086338d1e1a1c01988470031157e91b92da8a4742f46cf8b3a89e70f64aab44698a46157a1fac82f068e0d24370800f07e90ece33f87c084d70ecc135433d871624f214dcbe717ba2f8c6a4940d2a9109ae39c8203199102163e98f13295e3fac40b847915c10066039826b00e6211414d8bf100322fac3cd833d010a2d045f782010d8611a45d28dbb140633743378ec888d322440394435904a437a19ec019010a53645f8829b911e01ca147c7e3051d0a2e3cd83292269044e11591dc80e7021408981cd00ae0a2c5f89603179602140398aa3164501ce019801917d620d4145807317ea2fc42ab8bed022607340428b4114e20a6c5d293771fee11a41db90910d221a4c334866b11a9044e1458bf11136044a14dc28b0679044e41a828b00e62fd400c8beb2c062f2c0428b41174a0a6c5ae82030756109c4268bef02261b0c2798d9085372e940198835051601cc5fa8bf10aae2fb456f8085168200645f587e51c1a2a445bb428b8066021421a86e705162fd4b018bcb1772213414d443597720214019801917d60a2c5fa853117da580c5e58fe90202004a1b8c7e109010a6e00c8beb0f360214a6c880f16822fbc4a286c30cde280a145c8972c062f2c5d2828b10860a6a145c08516820edc1d58b2305162d7214dc033265e073414d8b77010a2d045d28329003253645f58a7106e22fb43ed84691c56290c5238e35117e51ac40e879f10310dc6019932f039a02145a08ba5065200645f583712a6e2d721b8d60317960404801429b810a00cc5a08ba500322fac23391e7107e2fba042cbb915ae3cd459182670eb62fc4b008bed177200645f58085006618442988bdb03ce2fd2042cf351646099c3ad8bf100322facb008bed0d821c6c5dc80850ca622245fa879b0536367c5028e5d0bd90a6e79a8b2304ce1d6c139408585362d741b888950eb6226c4478bf5174a00cc2138d77147222fc1338b231e1e) (q (ReplayFast.packedGroup 6 0x310c04d8fb889a31e2ca244053911e00de029889b006e214c2ef861b0c3e24144ca8b1c886321c4426921c84c332f44bc887504c221c2168c68b197a25e443a82ff1bee19140cc847a84c30bfc32186450332167423d421f85be015a029c0530173177c6304053806e00cc42985df05a2014c03194592059018e05083c910a600b4690875d1142098403191ab043e1ba43758ea307922ae49938d21109a11a463386ab2112180c56c870a80a700dc168803310a6177cae8860109a2134c00c843100a622846da80b889a700dc0198665109610c42e544d1806e180416895d100661a2cb01884f1096073421880eb040200dc01986650bbe51f42688cc51a8d0b46168803710a60d04450914118dd10c6429845311410b4601b885300660d043008e0f205900de2ef803705a2580c050874b109e0734a718e0f1a72015a168c03710a6177c168874b0b021ddca7142d18cca00cc27c8a3f19ba215c34585cd133a190c2b7885b05a219140b280370daa10c42c084f91482372c4d68a3f00661a2c2e6862f006e214c2ef86650bd2186ca7180271c1e2dc45de8bc116764f143ed84d320cd160601b80330cca177c42987550c36538c70795c91a720992218c02b099a01844c3843089f300cc34584f910e2186c3038bbd0fb6226c5e044f9806e00cc2ef874b0c36538cae486068863186c27c403f8156058c0a24037807e160400c8037296a00cc34585cd094a19943188a41147e33744ce885710b6190c322856f02ca0b44a67861b14ca2ef41c586c112c226647b08343086118c6019868b10e2226c83487db210d00de2c08019007e226c019868b0bbe421c30d8a65177600dca718b3b07ce3c12029ca3f19ba421c30d80528b9708046fe89768b0300cc2ef80a1109e07342c085cb0ac2212c1008c532969172e01f85df0142213c0e692010066516ca5a91211466250c57495c9151116063328a3f19ba212c4bb403f8066177c33285810c62580c42785cb087a3374684861b109e10f40e680a10066214c5b88b9f176e0d2c80f8397007e2d5a318c5810066186c303cb7123be2e7a2c0c665147e33742e585810031172e2ef885b0142213ca3a85611c8d160633280330d16186c5cf91f30b0207322d7c2dd0d7d16965a88d7716dd165642680ea8b03199451f8cdd09fb21344bb44dfa91e0062229c3cf1dd90d062ef94e2866316d417f848083bf377c0e6406b978a01ac0ef42dd8b2e11144d0420b879e2af4086915d0416180c16e848907124a9c402925685bb043410586032b8e0f3c41d93811b5e005c08585af09fe4d1c945806f05ba137a105d2a5049e42220dfc6030c0e06cc105406b80d64dd2089c4f70dc101ae03581bf0226096c1339601178a1c6c3ad83411706228425280d116d2241c1a1806b1802302c36081bf0662306454380731cfe29045218e031b96266471a815d01be3b3c2f1912712720caa214cfb918861a142888ec310e10d0608982670eb606fc4508a85053334947dc82991885044e08983d5150a3ee462181051f520b162d9838f012706d40494113969a01ac60081bf18422e0c0898c0b04660b1444d8c191a1e27744f08a431cfe471c7e08b68858b044c0098bb1169a2e0c6058233037e30840358c0116d236e49c68bc482272e0c0098b6906862d341cc806b18024dbc089871b037e015c5cd82c51f762134ab542c5802606fc61080571736044c3a78835147e213c6ac8871109a2592089cb83169a01ac60081bf1842572441d8bb125520e541f08b6926de0d0c0898be7178a1cec80f89411f76285c142956a822720ec1f081bf18422e0c03595c9072a044c60c805717362d345d892a916d20d0c162884f17e90b165458f5f1046302c162956a822706fca44406b950a4dd4089845300d62da4214802d0eaa06fc61086011076226c5c1839517620d0c1a080731ab2477c4118269148208ac0778943243e558c4108fef03e60d7c485860486831804735889b0eaa353c035802d22a648cca7f8b1919aa0d02229c429169a044c3aa8bc5037e3084605872f26ea34e441d889b16d20e541ea8bb117060d0c9568a8b09f910a60898bc529ae4dc2089cbc503be30645e2842905be2d343a0802d08a6044c9b881bf18423f541f382611ba1044e0df884d109e3564a018113267d114e5e284290e9657249b84429837e22821f9c84917350c2e38e89dd1406344c7678593098619c2175c71d0d82267c4be903110662a344ee8a0313de47e4265899b1d9e164cabe8084851f0c24ac64285909a2e6a0f5c1eb04a506fe44781be8417043ca269462840f21149b541bf978a4dc41058bc503be2f147e982071816211460986c904022f1460c8727094a3d0414281bf025e2d344ed8b82850b304c36482011832211c00c8a8718024dac40a8a051406282c7018dcb11ae271caa38c91097e327c27282c10bda194c14286850d421afc1758a94850b4a443014207983212945e28fe12c02081c5a6802d180235445b490a7108a304a103cbc5040e3f4a105c8911761081e3a5960b2466149c685937483bf186c5eb41bf978a1d641339370830f061c599929d16a9061e0ef8a030a45055e037928b030e0daa076c84f000e0732038c0a7113603b4053868502ae3d240198071030b0f6c41d813f8e9645aa038c13f00e1055e44880a681db) (ReplayFast.packedGroup 6 0xc362d6856484930c3415a41c587ae49220c9c7f7105501ce3608d11038a2b3a01fcb71139600fc41c831916a2064c5b788971122226c03987591e0a0922039c31916a2064c5b7889100e621340ef4073807e01cc3a58b7906322d440c98b6f16e22cd444d8b7f16fa0804569407386322d440c98b6f11222e1400381cd109a00fc41c831916a2064c5b788911136225c1248b7116fe2e145c1871b16fa08949e980728633169400985a5154a2de4072803f10721c6c3ad8f0516fe2dec360919b0be2194c43584e513aa2e0a0c9c4a5007e16940c987590eb62de45bf8b7109be2e0c0f395168327129401f88390b4a0c643aa8eed16fe2dec0c98889170a1f6c6918a01197a423c00c93ef2829064e5bf8b710b8a45c459a84a514b62e0c4508427108e2ddc32c8d77146a28e471a88bf152e0c944df942f03261e840e4833886332cd41aa803f0e362de43438b831c42575418c8b7f111e30e201fc5a5007e20ea343cb35112a2de441f8b7f16fa080496645a5a96a2dca01fc5a507d20f845a883e716de1a1c5c1803f16ee109c450865910b628d471a8b7f04e6348a343c687106a0f845a883e716de0fa459a889511122e145bc883f16fe2df44b292cc8d0f21940f4c1e90bdd169642383e907c2213c4d9459d9aee345c2ce403f912a2e0ca6b8b3516ee296c44d883b111e2dbc1ca83e1170a2d4445686590b4a28cc5168943197a25e42ce803f04062de201fc1f703e622545c18b6f14b63e3c5be94e51fde325c3c3815f084e47dc6ff87eb007d16762138cb304e20d8c41883470c8a190c6ff81630b3a00fa338c2732891137e5b8880f10a6137c2e287330f36203c5b78853281a512451a82011c6a1f343138b35162e0fa44228d348c773c4c8ac854f0109188e5198a2d12ae25e432286430282050c2a7854d13321b443a2461f95062d9c20e885f146628b44cc89570bb2176c2018c6302820a943a243bb877656722f4cb41108e2d3a2ddc23708c60de20c9c811119a12ac0c984b28ad32a9463f453b8a762f3c01293f88a7754844448ba9154a2d847078b45180e211c5f68c0b0cb235dc51a8e35177a09cc89444f9904e131a0fdc0ed06aa046402b81cd2a66006442680331aee28e445f8a37138e28cc70188710fa221d423582ff084e00949f88e37136a13e42228935028a016c02e815f0392372435f84b30b720b7429d831703f61d5494f41fba63a03ac98282030dc5051619888e511f235dc51b89c7145a25e4519894310ea11ac17f8427007e00241a3814506ba0d6c32380d303f615a227ccdf70fd6301201fcd77145a25e443a846b05fe109c198847511f2178c322803f29560d240a241198066214c076842706aa009469a8905072a04642dd868500e2180c30288610a5e137407785890ca635ac28488ad0eb213e464c45bb804a03b42138033023216ec5208a3f128633746bb86530a5e17bc06091cb2a3116ee07680331a76363a08cc0a1163e2dccb1381188b0319a49da40ed831e223c2c08033000e07345cf802d01da0064426868b17522ce4397802517422eaca5b86c90fca2dbc80d8ba3074e1ad2076c58101da00ca2c0cb9f031e1d6c13386b489f300cc4278228831f3f5c3118bb3108e00645d68ba9173e1c9c4228bab031e134227acf89115513be2138a331286494c1d68e0319261b0451c88bf0e421b742dd8d9709d208140fe84af126a26ec19a44d381520dea185c73b1cf502e65ad8bdd167e57545d140538686119c999402580a60094675403784024d844bb4025806e2114a6080530b02134c8d28a351c6a4bcc8348665006e211c00c85cd234a28cc4d683ed1b9602e42fb80250b02134c8d1935b06162eeca888b3a87db00ac01385e886171b04185434f96e22ef459d88b9177d012e02591852471032e589900d1671009601b888f0b0200942698b51069e00dc5b280cb1122383c3388b5481974544012c037112200dc44784f5069e160401b884700320d0408b80431c1e4f142778025072e0e6459c40258cca00946bb8fd0804b0d0c2e68a331242250c4cc83ed0d961b347e886652a5e032c26188c30c362cec0128dbe89eb160483444ef89a60d3c01b8fc316de223c7078b7f166a263c4228b7c869f16048348037108e006426985810c7617dc1a78053112213bc2e6866517f229d45bc94c9174e13e41cb952f0c3e28cc5168a39019625344cc8979117e1b2c36684c3096a23bc47d84f50c8a1a1c0c88465255d1a1e07c8d93007d13d647786890d1a120407c905e89df1b042778a33281a421a277c5cd13320d0ca5a434f8c7617dc2c084d3006e211c00c8b5116c2295c9d78b5f23660c2e2e68665281a186c3cd871d0a6a28cc51a8cdd233e27540ee8dcb1c6a47e41a784ef09ea003c26185930616265c24087d30d1a154cafb463b8c162d6c2698b75068616045ef8037108e00642e686650c762e8c6bb8a3313321b244228be08ce32d8459988450e520ca4558463b912200da318cb9f147a13445d54581868200dc2c080370cca177c630824b908a203c44880510c62202c389963d10fe092a318c7530e9608044bb8eb70e361d2c075852289a7134c1a086010171181e95586a0871314a41c486088b03223c02144d389a602e227cced110b635dcab882b689a70d0401b8891020a0f542ef809f0137))) (q (q (ReplayFast.packedGroup 6 0x1d2cafa411b908601ac4248557114100be8c4802e814b2e9c5cf8bad0e665122017c4eb05ea029442480150ea603f4450802f1612353c4278aed1532005c2818c31014e090410892c3259d029eafd8148814b213cb00830d149e03f401f960105ea01ac426801901d63b4414f822b146626bc0538753014a174c38a8511023617fa052c84d2c0203f401f82f500d600640758ed11466250c2fe8343195a28e445f829f146e271c4a680a714f62f745d1900716423c7c8cf8427014a476c7788be9225a0644102888f0a9254a214fc84d01fa00fc035801901d63b4451985fd149e25346e3811b868603ac00c865926ca0e1c5d18b2102360a7a0fdca33129a03f42fe803f00660c640fd83430a490c3600c80152c0203f401f8753109a102c584888f061a00cc218822b0bfa547c52783431046405a218ca6f243d102e41382f5802a580407e85fd0ea6213401f88951082079c100888900661a54520894d149e0d0c0fd822b05ea273ca16938b1a810bd607e803f0bfa2224019884d112a0804420869514822534527834303f6291c45f8a3f11ae250c00c936505ea0e1e2e9861513321b0c59442f5868632b45f08be317462c846488e5908ce4494481910305ea232a00ac015060700940a24015802a05120fbc88900d500564268bd1109e006400a81f7111e08045e9878b03ff51245da41f790a60e1c5d0884d17a2213c00c80fd007e00cc441962723be3b9451f8bd319ba15846bb8b58802b07fc00a8b5910a60e1c5d0884f003203f401f8835110635dc5168cbd23be07da0ffc0fd007e00545ac8387174221345e8883504022f4c4f5803b90921f7a00ac01523122cf200ac01516b2155c5e987411769005612d8387174221345e880fd007e0d5400a8791293202944a189aa802b0e1c5d0842701fa00fc1a1839f0e36214c4268bd114d2213c41a8bcd002a1f7c4418d77196628d451c81f303fe09bc71a88bf0dde360425984ab0f0e0724231888f04022f4c2a4881a802b119c45b91150606005401d4387913622441c1c033176a277c59e8bd30e8221345e8884f00324f4c198c89700d50c2644b944900d50c065d08b59072e4ac448180ad1e1e034c07cd22d01f106460c884650d31094e44487de83f743b41be9309174507be2c6857f0f09074ea9780ec81fb213c42480fc834b062422b40fd81fa0516421806a82132cfc5db912917c503f600c8145021207ec1e7848324d63434180822b0662226c4268a3b278a03f40f781d3034a043443085050882103400e817982f205f42f741a5834a00ca0e9c3cf24d608ac24180332282069603893f12c3e28fc2e986592c3503f60fd83cf028a0cc40848d0d24d6213451d83010906214c0d28253012202340e9914101fa14b428186d309c615fc54c41d383a62a6c43041d39176488c2069423086e33ba0d2c30908160ad412980692672383c0d281d2866307ec44d810910a600640198ca30cb200cc42685ca83f7214c45081fb0066042400c814506e6213425c868b003200cc0759295147e21c498e83311652189ca0b4331803219640198e71145a32f4766952084c31c8c19841fb90a6228400c86590eaa40440848d2103f628fc66e95351aee03b20fdc7551a4200cc00c868b0cb2404408481fb08610426429814504c21d2ca8484532962470c1c190ff049a0a0428181090f9657ec0a7838718f50e0e0a2874b109a2c2418695090706276433c914d021209343df91d702aa0922130c01904c2226c42684938066196434585ca84c3213400c80330b2a20cc4298ed1145a28cc4a1814529621d3c80895d10bbe0dcc1f88493014e25e465e95330cb212545d185d304c112565278659084e20442ce849516862f745fd85d302751256101952489271d3c1c1887f2ac61ff48a6870f24650e0e3a7883b092a124c1c186f1002d21fe3a7963d13b21c4c1268155110a1424036887e910b05142f68a9914fa21fe78682489067214c8e183011141013e508804f08190cc6337838483ef223c3ef4145906605140fb84a510d507de421806b028a00945d09141004a28a20a2c84300d60094770413b9dca35dc21383ab145a37fc65e89790fd6051432286430b3a0cc409d854f03ee130a435c09f29c520ce421806b004a277c41983d3110920ce035802513be209e42488a0904b10a45dd481994ea1c743e14811804e00a41b1480581a60d823fbca431c6a148a3f0c1cd17311f7e0198c1e8a97153c2a588d88fbb0ebc877477d924e26441538fdb0ef91f3619c91ac89a702cc27042a9847207840068d84815b02b4269409799ee0d2c04b800909c100e615480388f8303949ae479f801e24c23bbc34909691dc6349917510e11db610182f08eb7287450d8cdd197a0b64438416982d20d7239ac7010e0a1b2c28e400b8b86002a381c2171abe0da446f92808de314a438b46af8d5e215a2dec5bd0fba2052051c42711920d0c05146e986863a0a373c72d24e21b244d88e6122963b340d0847a8b3721cc17b877b0efa1b3c2b6859b153e1542242c4852bc51b460a782488d771e9419c4301909a0c0235acc57026d1a968e68c2e8d1f1b044d8853886af1b7c1ab88588d0f368c1a683788b5b205c352876c8033006483d8bf28b4b2fac4238c0289bf1b4426142498492103218cca33145a253465e887529f1) (ReplayFast.packedGroup 6 0x35dc1cb8cad0ca613d20c0c84d01d603f401f8467003600545b08b5b149e383c59994bd25ca31da025c4a501fa04cc520814902f221340758aa51b96005400d804d29a6012c10093c51cc61844a8f404b81fa21340a480eb002a05e4552804d29a6006ca8f84a50266290400a814902f221340758aa5003618646e5884d154a21b400d81810c22511c02541818e5e54920bcc02500363b820a4c4a5026602ee0a48a3e8097005407e801b109a2a9405d804b29a6398c30a952b017a37ac5934149a52a0a7a099c01501fa006c426807129c902f65fd8aa5165102ee07382c28037005442680fd007e006c05e8895111e01ac01980eb026602ec5d3931d08ce351c4278a9c817704cc426801b017a225403580eb111e00cc00a80fd007e02ec5d4811ba3b60a7a05dc0bb109a02f44478033002a0524a0881330236006c44a806b01d603f4982803f0fca08cc3918bab279619bc1cf894b147e0dfc7e79490829304cc08d884d003602f444a806b01d6223c01980bb002a4c140a481791756098459c4179829202f444a806b0236213400d80eb002a03f4447803301764c1401f8467152252fc6a3887318fa294c3298a41147e15b42f684f51c06337446b84e510b2390c3bd86e302e6076c43b4149817a225403581330236213400d80eb002a03f4447803301764c145d48243168a4a0c6a388730ca6290451f8a470bda466c701866f117e139459386e304de27d2099c89b0179046e426801b017a225403580eb004a00544478033109e4edc9068bca817b0514424884d003603ac08d80bd0176005498280fd007e00cca548a2b0979046e05e884d040202ec00d801501fa00fc1818bd3179e2cf45e68ba11daa4e4205ec8970036224418640bb803602f40f380bb109a27a400c8849022b21340c840bb803602f442681e700d603ac07e889b29ae476444785fd01760a7a05ec30313be2e8400d884f003202f4087c84d17a63b541008bcd002a2f3c4278019176a1c84a248144817b006c42680fd007e2254447806b006603ac8ed408f8c364f92027c0250661007676e8bd28037007400d94e2803b00740a2402f979e4cd459e8ba113b62ed200ece0f004a03f400d8015179e2be459e8bb5003a572444887550705007600a8025179e1cbc426933517a2213c07e803f17422ab444780332c4e392200dc01d0042140c3698a930be203040178aa51c1e3ebc3aa804f1086006a027c06d2b722aa200dce0f154a194c00a884d00d61a044238033044a0f9c00d402f803a140c2f880fd1092213c0178e15246900be00e8503152617c48f7884f10861b4c010884d011a12740278605035e00ba027c08d109e2a4c42185f1109a03f4568802f8d0229f4adc82b50de60d9c206401d802a03f4017801d2a22004c1ac810f011e06cc2858602803b00bc00a80fd003a21848238a2f021d0076017801d042a0abc4278849002a03f470782570122023428586ab0c05007600e802f109e0064421806b002a03f44248033109a00fc037850525e256e4379886101821bb40f982110eaa0804021804f068648343c58b4707321a2c1af8cdb27e1013e910804e8037005407e803f03a6006a00ec02f109e0064421806b002a03f44248033003a21345499047145e043c707960d01c600b42f7865303062a6c099839507ce506c20681ed01761e1c3778755161a010a05dc01501fa00cc426803f009e2a04076404fa88a4832017c01d002a213407e802f01de4a14a1192130be217bc02780690cee19fc0c4801900d6212454d8091056a103422c84a12b8e0b7c05d84bb107502ee07e8033109a00fc3aa820110e629044a6920d24420d0c24d837a809f00bca11884f1086439a017c01506b1007600a801d017602f44f2401d82f2213c0d5801d035e181200ac0fd002a00bc08d804f0f0e04540a4874b1cd21bbc2828503142205dc0d2840d0302556c71895fd0bdd060608a802f0236013c3c38149002a1d2c3778a1101fa39a42818177034a1034421884f029e06020d2d60b093a53ca0c0c0bb21cd05de56490ff14c609420a4c04f109a052208ac04f109a04540a4c0eb028904560278787023600543a58e690dde141467a82e3088210fc0d285ee809f21344278019009e08044218849063201aa027c88f112a00bc00a8149005a1d2c08d80fd11360454b058d1524662c6407f86d90d5606a40d79073009e325a08ac01502921d2c017811b01fa226c6c5850300322254035888f005a43fc531822b051e0944a538ac9192e20847be852b011e506c08a81fb20e605dc0c0840c83f701c40fd8ed082930a7c0a4889b01fa046c0a482630e9e00bc6e14263909a046c0a4889500d60e1c42b8a2d197a28cc701862f0e9e00bc07e803f2b92223c0198d5b04c6477c59c8b5504fa1cec13243878292225432c806a86334834019430d80d62134427849300310bd625b95c88293052414fc84f003105264268201023600bc0a48889112201ac7688a33146a380c71a8d550a4631345b28c9517f9052642681490323124c035414981fa00fc019884d0402046c0178d55112e1a2c4388a41148e1fdc701894d117e303c53f8de3175a491c5b28bfd16922f0468d8e271b0e49a41d0890309d213c41bb80f10969046e421806b002a213408d95c7112200cc44d8201109e00649068787158a)) (q (ReplayFast.packedGroup 6 0xb40d380bd007600540e68835021e2c7408a87df023622240358273106a00540e681150fbe211c00c8329224e49f4501411b802a073420b81f6822b1f6cb09410f865200540e6883524f6284c230841702f102f601d802d180e2ef405e81150236043c5b0411b968a2ea400a81cd08220eac7d29433101a2c9a08ac03b180e4f1400a81cd12de25cc71a94d1040204545b08005107e01aa08ac0bd177a00b4087c1a701fb189c59340bd8076301c5a28ba9002a073441a9259017a1f7c29d875d17f203f44b78cdd12b607da07ec329002a07347c689f516c234e459340bd968a2ea401f839f002a073492c803b180e0ca405e8f9313ea2d8459385690eba34e205ec015039a0d2c113403b805a00540e6889500d6009407e875500762ea45e78b4514f220ec44783950066512c087803f017a0d2c32982271152437c5b08fd5164d043e00a81cd025e34845b0934b000a25ba01dc89500d6043c07e8755002a0734447883b00ae0f2401d410f804a00540e68ba1167a0284705892314662534743886b007d03f644a806b004a00b400a81cd01fa2e8459e80a1179e2ed45e68e0b124628cc4a1894d142e3a1c5ac803f034e32fa07ec895005a03f47ea9521112a00b407e8fd51aa600544478033021e25bc51f838527c6212c00c8033002a07346d588d2821f00cc6a98015039a01ac4e98cdd021e4fb4a3486c10f86365c09186911235043e66e8033005a3f546a98015039a01ac087884b003219644918f9d21e1043e00a81cd01d64c143379378807700ec01f40fd802a31c40e640f5802a073401f834b22de3e1433189c480f31f6ca37403b86e600540e6803b00f22a9a01dc015039a00cc1b9803b00f3004c02b403b912a00540e6834b08e2407c66e83730a5e194c8788f9d112a01ac00a8923039900de4228037002a07344238019069601e4447820100762cec5df8a651782079c03586590f1622445cf845b082e4b6c51a8a2d13de255c78994af1586100a01dc891111200ea05ec5ef0bda049c297403b911e211c00c806b010a01ac32c803a810b0804423801917562eb40768b390f162d54a2c80a4807701ac1008015039a00ec07a92db017a28e439388bf010903d600a81cd08b601ac1b9936b2a22383c43092211cbe411a05ec015039a4b6c51a8a391c6a22fc6cf8085a1be378a01dcb47278a2d242e2803a80f32edc4478be1108e00540e6820117c61c9c2e28891174622240358a7b00771e2c2af4037908a07dc00a81cd006e01e421a803b0e5e541203cc079010a223c07588470032080444880a4810b01e442380190daa223c6f1808513ba4d6c27340859bc600540e68005252a48843c580bc80f300540e68417141e223c6f1403b802a073408b83a5086a541402384e70076223c100403b90a6211c1b9852f14fa08cc12d8019002a07341a5934d13c624944a8827b04f20df463b831703e603bc22c860506b2411c35080211532095415c88910b1a0c546a5880301d6029201bc25b06e62edc01b8b5b00264a6201bc25b002a07341b980050732252c44889c4803b011c4d2401580f2226c00a401b94821c646d24015803600dc035807100f2021400a80fd109a0804448803327e229046e581810eea00dc03580791122213400d8015006601c49f88a3f19ba00ec77e8a431c6a043c32986690cb2006400e86151e420f9c112401d806e01ac426801b002a01e4448803300e24fc451f8cdd00762aac00e8a41129a250c04280fd007e0d0c98287c90bf6266417a83990bae17543278cad01ea0ddc1be822d0969043e01b806b109a006c03c8891006601c43088ee5177d02160428144806f21344208019006e006c44b8ba30ba600545d48bab05a603f401f803b068622247c18032810b00ec01b801b002a213442980ed07ca0b7c44d88911076352438d8a06807700ec44d8079806e006c7eb403b806e006c00a884d00762eb45d5884300d61e2ca4f403b912e2244426803b193601e410e811513d2006203cc06b109a006c00a8071112200cc9f88a3f19ba01e400ec025109a213c5e8801d179501e600d806b00e2224401986a9109a080400d801501fa00fca928619278a01e2025c1ed05ad00ee00d9350806f0c0c421801b006e2f24025884d007601ac01b801517a2213c00d888f00664edc4f6888323f9012e01b803b0daa182c0874037806e2254035884d00761b5407580fd007e223c08d8032806f210c00d808514da21345f0803b00961b5409989e903021c740a480190402177c00a8e7d00d60a6c53d9295146628d45169449006e27545018e0313de47e44bc8da3237e18ea042c03b00961b54426813313d206040a480190402177c00a8e7d01fa00fc421806b010a034485a40858ba61c747688a33146a28b47018dcb0c22266471a89ef23f225e43e18e650a363b3c1a191bf0b2602145b1418383460a9a0c0c01b25f105e6129806a829300ec36a884d029104ce426803b0daa04cc0a4c84326d504ce00a803b14562134100801b25f2012c2ef884d002a00ec73e80fd003600fc9c884d9167e2d1c5298c55108601ac29885e90ba6503494a95f70cb20bac51a8a2d140615342a789d5069a27bc8fc8979237e0212025c0150036520201dc8350076051407e803f094a04cc5208a3f128625346e58cdd029205e402581810686) (ReplayFast.packedGroup 6 0x2d6c59f80b906520eac25994ab0372030497640cf8cb200540e68923145a25e451a8e3514661c6c2e986112156191453281410286033c1a289990d961b3425a84c3119a52148df8376819f00bc5ab40c98cc2098204fc02f013d01e602a802f00f2027e5aa80ed00d6023e444803a80f301e401790b300f218cc02a808f00a600540e6803326823e54525408f805e062203cc05500a600bc00a81cd106a2f7c5ad8ba3167e2f8c03c81890fbd015602a803a810b00bc02b405580aa1d2c422871b1112014c1008015039a00bc03592f926d6061a02ac84700a600bc808888925f2234c85a950080a7223c00a81cd005e015c019889500d6009400a81cd005e01545ac8ba1000a11844b78a3f21ae393c6848685019e014c28f405580aa574402a96010066005444a806b0452021202ac015112a01ac017888f00660154a6b8905007e3a042fe8085044e04648754085805e00540e68071149e068c7544055911e00ee0c8802f81920214017889500d603440128bb50c222f24a6b803a805f021469c80c9011e03440508055010a010c00a81cd005e588c4ca834e805f0324047871b01a201541008085008603d404f803f0c3600ba07ac0d118c1023e38d8759010a010c08a85c500aa034406480a1003203d41008015039a22240198263007e023c752411580aa021402180d10192028400c80f51112032406880a12c4601549828019010a00540e6803304c657ac7b0803e81eb0804035936b004a07fa068c0851aa200b496b80d0810b01540648015039a03d412d83df25de046c1008115260a27a400c812529c6177c0f3883b00d6081c38d80850cb24b6c5198a35145a380c71a89ef12f2579c7908c4d0ef60a8415282a30c4e2ef45e08bbb0c7639920d9c49104ad06ae9f28bc0824b069ca71411ba3b203d208ac0f507be01343ac936704b104460678f4b021f21040354109908e006207ac10f111e042403580c9021e00ec0388055002a00cc07a94650366290451f8a471b9622fc9f18d210e361d5429b9330821f042445080c92a42042403580c9002a009402a93c5024a043c2a2810900d603249e28055040242d495c811512e638d4291878b2729043e0358015039a00fc01b85f7042904264448015039a042401f834b154e015442080c9112a0804019843d1e0e30ac119811a8213210444a80c9002a22240198c2b00aa210400c888900661a2ca7180c9112a4f141008015039a04446be93411482290c5238dcb1c6a22fc08a9037021218442a2810f1639044602a8201079218bc0649305002a00cc34582891482372c38086ff0456144465490892c1206c43558603022206aa108c06b04aa0094a6a405584220154a7140f580e203d2108c83f00d601540648845114206cc10881a7007508464228033002a073402a884b003208446d59012842301ac00c8659002a073451f8cdd124625ac87840f58066005421e8aa701e906ce019801501920e541ef83c9007610f403880f5905203d202ac84500a9037e0e4876080ab00540e6803300aa2a9442580190d1620fc1084055802a07340198765019206cc35b80190d16098c01f8e8f148228fc5218dcb133a38d4132889500864b5c69c871b04de3d842ec85db0b9a588cb10962514d234743ed80df1d9e246ca1a8feb0982003c02a826084df240430d90690d822eea132c3e11a69098e9f5828318c10846108806a836700cc0d9884b1e9220fc00a81cd00d62a84108c883004a47cc5d041b3819200ec0d940cb802a073401f834b053a1b5cafc84008193032c57380cb04221d2c69c80c929c5098648e86570c8d03263a58015107e20f443180c88423032c44a85450422032c00a81cd04c2098c69c96010c021c6c444803f0066314c5208a3f148626b44ce8e350a46023c425801904de1954132426f97422ed4b098b3c84cb1a2c2e6861b20663d841f690ab1776050c31e88b2811f023c76a4263a9c60986065883f002a07340658889006608440f388950202210400c868b04c2280465e8d6d11a509866aa852327ca171440e8ca10f124e52108c0cb106a084412942578ef62b043bc42118422032c8c48b3f04ae2c840808c6084af2e8c44a8be3002a0734194961703a7210400c40cb842201ac01280cb176e2f2408092988197095c06581d30c0e180c440922683a7074c45040cb83a6228412b8753005a1d2c0e9806b004a005442380190cb2032c6a88043179a1e6c83740cb908e095c3a9801903a6032c03542579a42331c69c81d300d6228442380190197032c099c84502662eb2065c06b0cb22a9c01f8015039a3d6c06590ad124509560358025002a0734a108c3a8487211c80680188423084475d42158c222522108d0b50203040426241fb8696105c3c586590c4621720e9c55700d506ce41f88a08357288455a9190834f079c69a41a3800a28fa0c8c01518dd01e603c8f928313211c85a888f17c62224a804181aa66049c2fb80bd006e00fc01d80310a89052600281f6828b00ec1ca9533025e5332018c02d10d60e9c4449535002a0734035841700764f14018896f108a00540e68201030e1e2c792412796aa03b40fb4115807615141e4803b022a049c4238019111201ac4228133840218c2093cb9f0076049c41d875d1afa2282093c61b1741045601681a7022a046e5928b3a822b))))) (q (q (q (ReplayFast.packedGroup 6 0x55bc32c8ded258a3e1c3638034817b00540e680a5829225ba04dc08f00a600bc0428015039a00c497c8b61175249645a28f8d0a764672047c053005e021400a81cd00624be437b888900d642147699475000a18444b7954480ab015401d4085805e00540e680850136015a042c0a5010a023c37b80a100621d64b168267042102960528889002a0734042808f0dee0284018803f0bee00bc0358883004a51d4ae6942116b22e845198a39072e54bc4a688bf12120c02052c015039a021404786f701420064018803f005e3a04029803329c6015c34580431d1e1f6c5208a3f04ce380c4a68dcb12b2201c38d826f0e02266437f96232c424904aa085170f86065a047c08518fe023c01d808f0137021402ac84700322224035802500aa2e82047c0852c02538a042c02f002a00c47408053010a2d545d6808f1752026c0f387532c0201ac32685fd28ea211c00c88451df608049ca94ab19661e2c06081f3014a5694873409b810a014c04d8847003202f4099806a817b222404dc02f010a2d5400a81de811f02140178b550bee00c401f8015039a1bdc01b80ed00d6079c02b40858bee00c401f8053011e1bdc01b808503ce2282042c015039a00c401f808f0bee1bdc01b8084811f00c401f8015039a116c047809b017a383c067409b8136023c36a85f7006200bc3a5960b2466149c068801901be01ac0f383eb1a8207a401685eb1d3219fc434955b0725037e00a81cd006200fc1cb841108b600bc7408053000a19648068699129625bca978cb30636378c0e18a15242a076c0ec820923aa243447685e081a3014ca28409b811e014c0178b6516ae2d8404d8b3301be2284068810881bf014c00a81cd107e2224100961300650346017874b01362ccc01895352c1648cc29381a500a62d9401f8015039a01ac450865900a23404acc808d060e4a141589220813700bc5ab960118b1023e018803f00a600bc00a81cd01362d8404781e70ea65804035864d0bfa090c58a408f805e2d7c5ab805316ca00c401f8015039a116ca5e8b33065202e4035808f1b0243e44208019107e00540e6802f00a62d9452b820116c63b2c81781b32251023e018803f002a073441a897112da253465e808e817300c401f8015039a116c01794750515026e017801500623a0401f81cd08220e5c04d80b901a202f45a180f506ba030406f84a881eb00c401f8015039a20d449f8943197a317c51994ad12b605e206fc031007e20d42f792f10be2194c28485271e8a180c077868504d21f7c41e824b00d50346018803f072e00540e6841108b6177c0178e81106a079c035800512de407c84689030fbe211c00c8659196e54bc5198a2d004e03044a1895725e217c42548d290a1258040a184c90f062fe205cc031007e014c00a80b90399026e018803f00a600540e6809b0173010c6f184a903960304781409b806200fc1cb8015039a116c41a8f8d12e225bc4b6894d000a32f4035808fa95a094a02ac031007e00540e6845b00a600bc012865917a62d649b98b3c806300c42ef805510d60154018808f004a01ac029962d0172010c04d803320d21f6c30d8824817300c4012806b00aa0f4c4448124811f0154300834100630154018808f179e1804a71408f80aa02e404786070c0618142948527021a042c785824f037a20e49a1408f8172023c0188053005e00540e68b61175214ec20880df164e072c1d680f507a620ec5de871b01a103d6a198d0328f1037e02a80532022026c3ae40b9806201540298015006602e4a2580cf202204bc1ea81a70eb9033e0178b61002a07349a5896f000a01ac0f380bc8173014c450805500a61804ae8802f108220fc10095350066006434588d30066014c00a81cd14963e546b6408f80a61512018c05500a600bc00a81cd011e00c405c88470032033c5d68de316ca4e6c53f8bd303ce5234035820717fa13bc65b40cf817200c40478727019e034602a88470032014c0f3948d00d6081c33840cf811e015437b8031017232fc04dc3d3020a026a05cc03107a6015401786f700a600540e68033034e2f4c5ac8ba101421f6c00c8913163e04bc2148bcc806300bc00a81cd00ae1bdc02a802f028a014c0938031008606045e9408f8dee014c0178015039a2ed4047806b28ea02e406783d31a6a20ec5ab8b9f178229945dd884700321c6c1a2800518a21b046f285350f3619646f689dd140628d451689d503fa08142c985e313de255c4bc84c10c7618b2067c02f011e1bdc05c801500d6014c862805500a600bc5cf8bc1028a00c205cc055005e00540e6948d025e060402b408f80aa079c0474055805e4d44029805525f1027e2308f9680ab00540e68345013e0154ae8805325de099c707871b017200cc450884100323d2c9a08a411486380c6e58e351032033c30894690d5a2eea067c7db17462edc47b8bdd136e18fc7f58141027a08c205cc05525de099c38d8e0f013e57441b98053005e00540e688470032222403580710cb2063c0028e131386280c51990811c061b044c487c30f3627545db8d9d0b7a13c42e280df0d7d027e02a92ef00f35804a40405580a600bc00a81cd00aa01e48088043013e00ec4238019111201ac05c8b61168a14ec1d58a6b17f102e6035865900e200bc00a9475039a014c02183d5124628e445f80cf0b3e) (q (ReplayFast.packedGroup 6 0x84c03795b919ad00460478025005e00d41ed8015039a1a1401b883b0c061814448889700661a2c01d8019238e00448c485270e1a082c4259463007e08043e4847118a6008c51f85ed12b2497c0658a1e806f00dc038806a8063004c313802f006a0f6c01b883b011e004c021825b0dee1d7401880331bc6018c52887db0e5e01ac04d803b003221c402a920c80c7010c12d86f7011e009401a802f2b922a943ae40438dee00bc01a802507b6018c0188079112e20ec021809f01ca4394978802d051a4a2c279409f811e00d40178b13050e193a04dc08f004a00d48e380530c9d01e6308801280c7189c0094043811e00d40178b3f050e3522012c02f113600bc44b8c610136010c0358063004a2f343cd80130e6634740178015039a224401980790c0200fc752820110963b246a180b080c7026c0218035002600bc00a803700d6009453488910066318469c82870e361d2c59e80a1179e018c00c96270fb602c41848055948228fc3d08dcb137a015204dd4e10025023e44d802e809f2bd46cf4035805e0cc4017889110a600d400a81cd00ae00bc44d860e806b00bc44d8035109600bc01a889700d6211c0198015039a023c02793f126a21d7c51f404f806a0284017804f21720894aa583e710c1013e01a8847006600bc0508015009d023e01a8847006600bc44b806b0142005434280710022013eae4883b0c9a0f3c47a4035805e20d401a804f002600bc44b889b0c2221b401780151a920b7c9de404f805e013c44b889b006200540e6808f043e004c313864e811f0a640174085820a310c7dc85b318ce0e32027c031006600640178015039a00fc44b806b2c6a486c9054013805e004c0278bb480f301ac01285d080ef212c00c4037912e00ba009c02f112229940178033006e226c1ed8897178220ec035871b00262ef4b0287db05be2cec01d8871148228fc5218dcb1c6a26f400580530032015632c899d19ba00540e68aaf14e60ddc65b85e30c8a0fdc403866080a700bc1ed895c80771a14345813f0031004e0098bb7005e00cc01b83db10761c6c44d889700d62f0400a81cd157e1d4c01d8bbb1676082c58e879b007e0e941a5847100a6407a01bc02f16ae225c44d8037107600540e6800728b6237201bc015039a2d5c017889700d6001451f894b00262edc2528395295a3e82009c02f112e004c01b95d1006e00ec85a4053a52a14dc00c884b177d00ee0178015039a22440808056806f00bc00a81cd007600dc44880331136001cb028aa516ad00de0178053113600da029c02f112201ac017801311362f0401d93c5167617dc5de8a65079e00540e680330fb6001c6d28b57148228fc5218dcb133a38d479c851b137a002c83c849900da1414029801924be212c2f98185177e2b2c353945d04561c0c55a40538c6600540e685d30cb2295201dcbbd00d600bc00983cf002a073444d8bc1006e224403b803316ae1f6c0028a3f1b4900de01788352c0a00d2009c633005e00540e6803f216a224444b803300d6226c2388875147e00145ab810100261644b02403591221f7a018c891005f00bc5cf8085202e00be01a8085006200fc41a80550fbe00bc01d888900d600945e49601006e2f7a01dc02f010a00540e68031106a01543ef803b082200fc22d8b21014a3c3a017c031007e00ec1cb8015039a023c4a68053005e021441a80550fbe211c97c801908b600d412d8e811c66174c1bd80f7013601e4593888900d61964ab0827105e6266203cc09b002a0734018803f08b600ec1cb808f129a3d1c41a80550fbe211c00c85d3005e021401a8e81013e266437e8078813f00c46e58035005e005474086111c1e2664133871b177a2eec37d8d12813700d4b00883500aa1f7c4228015039a00c401f845b00760e5c047894d108e00642e98e330c6610444a1881100a6021497c8b2903f607da047c015039a20d402a87df108e006401d8411146632dc0fb4055806200fc01d8015039a104402a8971146629044e68dab1c9e1acc42d810f0031015604280350222021402a8031007e00ec1cb802f002a3a044a681cd1f0a03bc208894306ba030401a8acd2752291c1f488bf139a06e4096405580760154018803f072e00540e684111286116c4a6802f1d020d740568811010a027c6a68a3f148e22fc481808f1e62177c3c185d50d8a3d9a047c031007e00ec1cb8015039a10446a68a47117e27340dc8943129a00bc7408f8501de0d7406085410069015602a808521010156018803f002a07340478acd00aa2902047c085022200d202ac031007e00ec1cb802f002a3a044a690ed0456250c04781cd0822116c01a8085159a4ea45238055117e4522047c031007e00ec1cb8015039a104422d8035005e3a043198d4d1482291c6e98943117e08ac2558317216a01563ac8015039a0fa414981f31ced00ee017808526a100d601d8055010a00c4029802f002a211c00c92f9011e026c01a86d50e9643fc444828100d6140ca3a81770f0e4a544b78ebf0c222d6c06f8ba2806b00540e68053005e021401892f9007e00d45aa8b39174e0e6453581f6806b014c017808500624be401f94bd006a2d7c59980b903ed00d6029802f010a00540e68031108e4be401f94bd08b600647408411017a242450a84ab167e13645a18a53064e0c842e9888900d6) (ReplayFast.packedGroup 6 0x2124080438590a604021c1c8490fc10dfe3c7878d066905e61878037002a032c0bc87e1037a0d141e6850d01bd05e601b86a901be0d0c08883cd090605e21acc71b0e920d621b3c3c31e724a5c24c435f8da6463a1acce61019d0d3e7dc8c60869b0ac43024331854a06ca158c2b1055e005a00ac18500290c361d880d0830b186c07b40158daa0c340c2889900290c9e4ce88d7064e190431b8336864f26744ac84070ede0a9413040158daa061400a81d28643037c08881ef23910b3e08a80cf00220b3c72840158daa061407680150633210c3f0401586321f7c08d832106321f7c08d8461022a1e543c98125002a26744ac868b0fd61fb43b487670662196c19c84810282192c4188408802b1b540c2886511ae267418c87df023611841f8868b022a1e543c987890d86049443c8a47117e00543c0833705460a9432d826107160fe449e8327233603440b081cb076e38f200ac99d12b20c643ef811b08c21a2c08a87950d8604943b783412156005431c840906a60d442a540158fbe1a2c08d846112b20d044ce83f10c8a005443d43419062190420443378f02190c15285d901910cc63f587ed0ece191c0a0813d11a90ca64ce8959215604f4ab243278fbe046c3f084610f2a1e4c361812501be0d14193832912b2100498d87690c6e21ea194c7df02360c843f0432788c20b54190ca3f1b550b561a28959133a100498d82d5054a176433043198daa0c344458184802b1f841a88014862b0bcc18c8315298600da18cc83d108a0bcc18c832125de0f1c613430990120c24ac7432181d6431a18dc73d16921d0c5e043198f0e03f40c282bf0ff6563c3a486ed09ba14ac184c5a911260c2218ac4971012181c1c4430f81ee186c076430d822a043c3c480ca8613569c3a4949b10010afe08a878b021d06ee31284f6832b117c0a08405080612ac25682bf054a20c41a981bb032a152c32543078d9244b497143038d921f9c65a42f5813e37ea179cb570c4a037a175c5cd219e44aa14ac3a302220e7c0934289a39a0c3ca61405f85da017a02cc05b00b100061a38000849b093414a425384a60a2216fc62f0d010b5e317885085a718bc35542c38c5e159200cc67300310ae633b8018829b053400c415382a600620acc15900310ad633a801885631a7c00c42af8d3a0062153c727101e214c3e984d102120432010c0210a4e0c4202fc2bf08f1016602c805e83ab21040ea429b8fa62a3a000c00111610a661ce86e8852b149c49b428d80422b22145d17708d9048e2ad8122851355ac25f4287aaa203f2141c225156d0a063ab8c3084f31c9c2de427380da1122137c02b09d9099e014887684cb0e5c8e542638786143a12fc3d72b9508461e8821084b31fec90f4255aad2037a129d54d01f9093e9a780f684974c0c0654243a5f603b2118cd9b022908be97f87de84534fec3f04227a30203f2112cf2b0fbd087e7998126842b558c8ab4211820a4a3a100c6bd075e52ea049d25501260802105c83f28c9081e3288018840304141e8838e83ff1c9438041fb90560cdc080402fa50a00ba001cacd000628fa008c0111ead07de008861e83e300444d141ef802230b20f3c0111221077e008896883b3004448f41d580221eb20e6c01112bd070e0088962837f004411741bd802207520d9c01111a1035e00880d6834f004486d403d802200f20d2c0112b05068e0088f3683230044635418f802256ca0c4c0112b01061e008954e830b0044a9f4181802248ea0bcc011094505de008848e8253004409441578022299a0a4c01119090516008924e827f004412f413780222aca099c0111a5504be00883ee824f00445a5412580222a0a08dc011175d046600888a2822b0044608411180222e02087c011182d0436008889c8203004444f40fd8022307207bc011178503d60088be481db00445ea40df80222d9a068c0111659033e0088c08819700445ff40bd80221d8a05cc011185102c614a83e30099029657284891e45028600888451c7d027e32c8b6881370044994408f810e04dc98f85f080f334f45a84071846a3b3c6ae85a10fe901ae2ed85cd06863a6c0fe85e3127237240e481cb0f05018e0088c1d17363004aba8b4c80ab00445cc8b4b282648ea029c941094a010c5cd8c01169a285c5b4404399ba211c00c9475196d00fe2e9919e8027004c8cd403b80220ea45c095ad175d00de0088a76806b004482140338022211c00c8be50ba6247c60e8f430c8500c60758ed0805f035405f402580222292011c3bf13fd00560088a83173230440a1813d0a95004e61b85890f8237c496b843b2485004601a8025002a04040089523002500560188013002218445ef4011811e00bc01a83db1076004400a8053109642e200ac031002200d401280130046005461b80fc804700440178035004a225c1ed883b011e01b4034844314fa466c2978499273a1d7200ac02f006a0f6c00a858902ad005601a802500620044009919b01f900460178035004a224401983db112e20ec008808f002a07340808eed2312082c01f84a9037e11c456680e70e12149c3868a3f010e256406581f1042601bcadc802310a207bc4bd87848047009401a802f07b63bb400a81011122023c8c4820b0952039c0df8527010e20ec3868033039a00fc2388011159a28fc4ac80cb03e2))) (q (q (ReplayFast.packedGroup 6 0x54c12887b5021909460a993cd043a037c1a1822f12ca04340878787049221cc5208a43129a38d46cf871b0e4e033c04d8529285a16dc11595970c110926238831882a71e1c0f787bb0f961ef43d78893045e07c40f3875703de0cec10e93cd072a037c07e8343073603440e8824904e609441578d4f019e00448a586c91a8e28fc63e8653000a150c10381530fc109ce22c8471098e11043f0425183b203d443a9419147e103c20e8cdd0c161f8442b80ed02a6194c4e042498d16483400886db1a9e03d210ed3cd0221085e7a8836083f7450c2b541d5911a07ba0e1c7290e4a049a0bec0370da607b209dc74913b1042e02383a504f503263ab8359024d01561cd80d0802b0054064401b83863ee200ac0150036224c3ef4015822a075406786c900361f7c084813b0236222c07e8659002a03d42e9897f145a248c1c1401580361f7c00a830f027607543c38054805f30dc2818c372336162416f938f02fa085c01740558212032c44580fd0cb2046c0858273109201543ab82211d0a4a14a3094ee83af0dac1b7821d025d042e08480cb111621240eb875704423a1408592190d4218120ebc0fd0cb2046c3f08417024e075c06f813f196607cc6a580f7032e07b6621945f1f71075e1e3803683ab0054065801b0fbe1e1c0ea80c90e923fbc12c87fb2b1e075c2d48fac83af2824415827f0d71075600a80cb00361f7c3c38355062a03240aad5a70e923fbc12c87fb042e09441848fb08193006c1c387de81631d242b186ec814f091caf0408b867602c4aee404b913203f200dc30f10da04ec00a80cb022a1e1c04580c901fa0afc3cc879700361f8402580cf0022055407b871b0eae029c093805701ea502408883c707860b5c79c84990a0a006493a85f306be2ae20aac86d019e03f437680f70a0a055409380570e5e57d479c839503aa0f0c08841d588e232020aac0cf024a01d414080df02be001419c8a3f229637dc2be40a7819e1b24728901b147e1cbc002812700ea037a025c7e101fa2c243a48221009648c419d82811d0a037cafd8005147e029c07a8e5b1a9a30fc08840a78e923a146a78aed1f5a005c41593e70fa2314c088404b9fde1f84436804b042e015a025c74904422c243f0886d009603d402b95f52936021c9458f3923da46641ca80d118460442025c7490442012c3a48d4f1f5a0884188805703ae029cafa404b8e922764085808d05ae0d3200dc0c901fa0afc0458015019621b409d878703aa2c243a48fef0882088400d8d4f090a3eb405f81ed02aa012c4ec41ed9fde1d24aad81ed29fe01bc0a5840c82ab0c440eb804b811a0554025840c83af558c0fd929a817f1d2415e82811d0a1b4200dc74904422c242208115024a03d40eb8111051a172415e833b05023a1406f8e5b029e57ec00d8249017e253422c848701de44dc38b428d96121d2411081d70e921bb47f7828d27165764188428d81221ff4a53871283af11047f787490906298c146804b081a05540a795632a1601bcac785a91411075606480fd057e022c00a813b022a00440ea829e83070bdc0c141d5819e1b2407e962b148228fc6e588c5100e174c2ed80f503aa049c07b872f1baa04448a0803683ab033cb158a3f19ba29046e586c90f16032c092878700ea1d5c06f8efd125a204c25789a903ae075411082d5064e189c06886ed01b214142f795fd017d0c9e12d874719550b56942827381a2189c07b42218a061bb20eac06d00d20a020cbc62701a10326421808b022a1f8444c810f12ca074c34581971f021e343c781d50ede03220cbc01501961e1c08a808b032e09cc067889912ca043c3c785ed0a0a13943f081d3007a1a2c07b8125001a1764367854f0442049c26d82bd1e2e01bc5208a3f02be23fc4ce81d506fe144c13082a302821112110c0f7024a153c36785d9001a1a2c2e2878f10e208845208a3f11fe2674289826121560504222837e819304944ce80c903a909ce0e981970fc2022c00a80cb022a1e1c01b87e510da58ac51f85ef0bda07a48cd80e30a0a1bac02b806f050209cc087829d03a9065e3f0808b002a032c08a813b1d3234fc06f8787032e033c15e8e17024d0af63a694b2832f0ad43458e99057a34fc06f8653024a1b243f28899021e1e346db8a3f12b2267446b8337133e1dbc2a683270682106c2bc408b802a032c08a812502360e1407e838d01a2022c0678011072e290451f894d1b96256409981d310861f8423081970ca634fc74c867d0cfe037c15e800708220b54140878d021d065e07b86c9024a184407a81e923361c6c06f86ff1b320c0c2888515032e310c088408b871a03441c280fd002a032c09d884310ca21b40e9839f0116026a064c2a50191022e2f78c431f72041436980d90a523a9c04582d2873f074c099811b0fc20e6406f841108c204440f78ea9104628fc115895908020a742f786d30bda07a49ab80d88733039469f85ee870b21b41c24397a2963b3423381368727045c08d803b076e27cc093438d822e00da1c4c7e1037a0d144f980de827704ec01b4387857e20f407e413b802a032c0c280ed070e04ec1e380df02f30d141c1413b870e0dcc00a80cb030a03b408b8179023620c408a81250fbe04dc01a8c43078e3ee42d980df01260d1409387e1053e210c07e865902750e1e0bc81bd1086) (ReplayFast.packedGroup 6 0x46c04480e501a201341db8127041e3a6442181b0841f11349ce41b1823600ec04480e501a20edc09380e7072a06c41b4939d041e1ad403741b1823600ec04480e501a20edc0938395089e11442f684ff0d6a0c7c11f838f052206c4182849e81130e541b6836b05c60222117c5f7013500ee01d92d7045d090e22683dc848352ec08d422f852a30cc08d421d82a2313c61042178d163932104c0ad01a507c6346848083df2ef45dd81ab24c1075641883fd0c8906e634581d2836f1c9c14d41ad826638e20cdc447264506464368118810f039cad3874d1c5a1414281806f010e090417041858efe1dec3f5855082b349e404341358cba528a081c00300ab0a7c3f0404b813607bc0c28893279a07bc0c2804b045e015410e40d588ee1fc411b829681331d5c04c4055913203f406f884d0fc258d403b404f9fbe15ec7bb8192809708bc0c293cd009e01540f381ef002a012c09a889901fa064406a87d12ac61ffc9068103090e0ac40ac40d583de079c027818500964f343a880f7067620ac0cd80e90b0a160c2f680d4833714a438841918ea20cec0e79563105606442d582d3053d06463a880fe826b07bc0f3804f030a012c9e68015045e08743f084710ea20cec06f889901fa062420e92c72c6a50643e881350d0a20ac2d38711040e16147bb404b845e4f3410e80df002206443f08189030a07bc9e6804a83234f340c281ef009608bc9e68011002a062e906829e831300149084185831608bc9e68189030a03b40c888430fc2043c07b85c5043a015441f81f1002a586438d81e9034906460c493cd030a03b408780f7031608bc0c8804f03ce3a6415a82bd0d16092c0c38e39107e04520c2d3cd030906460c5822f03124f340878319279a03dc2e280cf0fb61c9c10e8ea5107e00520c5c1d50313043442493cd021a0624065818b03ce054c9e680f700aa184402880f483174f34086818b108a00520c5d3cd021e03dc067872701fa037c3f08005140610740868109043a0d0c0928055022e319413c8a3303221174963818b05f20bb475c418b828605044a1841d090211d4472818b0d9a076c175821683234f3406f87e101fa043c00280f7019e1c9c4ee810d043a0dd442281908317178c7de84b483134f3407e810f0f3603dc399810d021251249e680df0fc203f4087879b18ca28b44ab8a331c0603dc39986d5083a04340848125043a21140f881a7235e39ec62287d71b2e07f42748661258e11bc0fa85db0e8905660ac81b682ef1f8c1b8409984423a1406c809881230af43a68e9903d1013e9e6804f0122224c0f7409181ee024406ac61b048502460f781e700aa013c44c822f01fa037c1ca833b0f0e087404887b10f66074413980b52832107406a40b58d1601da048c1ef03ce01540278899045e02d407e839501220cec07b80df024a092c3c3821d03e2069c04d817713a2275c7018cbd146a1c64357887082ef39ec371871b0e4207cc06782930b62090412285272536027606c809c807f00fc07a40b580aa013c2728091072a079c0f7833b031205dc07e8787043a02d442287b10f6608bc0e880e304e617d432982b902f7215c3459070816b1394027809103de03dc0c4809b0a7a14cc4498055009e05dc07e8091034e07c406f824b0f0e079c0f78395045e02d44ee8a3f1602033c3a885b11a9e2bb42938b19002e181404e868501b221c41208ccc82ef0ecc2f64055843a448c02a80de809f02441258787043a4f3406f810f01ee06940bb822f031607c44b281a702f61714027418b82ee20fc086404fac32367c0278a05140628040fe82051c06235c65e86dd0ef639642e08db682f71e1c3f1930f237905de04881ef111a21143e440d5909a1f8205ac9d319ba0d5a02fca41147e290c701899d11ae38d46c68c5d0c3a39646488817102a3fac26682c715c20bb40ed85bf1302017c3be4091849e189404886d5043a079c0f7839501be0d0c1cd80d102ee08bc06a833b0f761f2c3de87af01fa074413981f102be0344092878704b605ec24287e1000a107463292c708ba28fca0c8a3303360a8415282a310e633dc4a1844509021dcc471890d133208242c780b5100905ee0e8833b0f0e131c207843910422164a0c87e1145a1a140ec845d197a05ec14e8873002e43cc00840d582ee04343da8177012206e4a788459045e07bc10e80df073603443e281d112ca112c087878703ce21cc5218e3501ee367c38d8727019e21a404d963d29e64b3c0d6824101aa062a0dcc177045e1ed40f7821d01be0e6c06887c503a22594225810f072a131c18b81b90b8a03da124cfdd063106e63c3881b04923c220bbc1ef111a07bc44980fd03de02440bb8109043a037c1cd80d10f0e079c1ca810f0cb23b4451b89c7006a094434286a10666054c06780f70b8a0a9c30d86bf022a03b40dc87b92c1a131a128c787021e03f40848ed1146a38d4128831701ee00f46ce4251821e07bc0f38091043a037c1cd80d102ee00d407e825102f6005c0a980cf108a07c413fc2a701ed05ee0e78e5502060b9c0bd81b684a3043c0f781e70122087406f839b01a205dc07e87b703e203dc15380cf02a6005c72a884908a9054e405953a812307bc0a98251111a0874179839d01fa0e6c068810f012203dc30880f500a2033c13dc2a7108a0452128d3cd01ee)) (q (ReplayFast.packedGroup 6 0x129c29f41d396ca2d7c0788b330e72001c41b8a1d19ba2da490581d303cb3b4414f41d3800e16545b44145853e05120dfc1a702f225fa0dbc42d040a399a0bbc48102ee165c7d341ada24e1cd20d5c0070219066e774830e81e303c40268247042a122c95a419190922e42079c2990eda2cd2078c33b0ea235a2070c73b01ed008634887eb1c99001e0038899004102462ec85db098613042a5819104c1017e31481e116610106a71834f188604141e682c51f5500860108041021e049c07087df107e005408a81d30d1636dc5218e351f8a03da02cc6c100b216b436e40218136001c44c8021037e010441f8115000e22340d587de8043001c446805f008206b441f8021019e1f7c08a80150335017e020830f008204443ef883f12ca045400a810f01ee017c06787271b3e280465e824880bf06b441f874d01e2017c04840f18082012c3ef883f01be074c02080d10dee043c07b85c502220d0c12d8965022a0054092868b108636dc3f08a41147e290c238867b1286253446b8fb51c6a3d1c07880f31afe206c177825703ca11fa0d6c0410fbe20fc08a80410357032c08780f7034a06b20cdc10f01ee06dc0e94041800e223402040e1911a001a022c3d901c101067db803700823ba40cd80068083074cad88037008207a441f800700ae01149cc81ab16a507a6020804b107e011618d8045042d010601b8041107e07a44dc81eb204a29046e58625177e08346178bbd2522310a0f5c71b27ba557a0f4c83f0096210c0f88a41129a33ec61782290c4a2dc47c28065106e03bc115871b2abe1814a1695e1011a0b4a02fc7c7213a07a2022c7d504610106003804100be07ac02284470262088a022c00700be01040f5804503565152022c007008201140f5d1eb00bf001c02f8447008200dc0988ee883730a240f591cc80bf0104003803700be06ac0dc8b9080bf00dc020800700be06e602b8045808a30ba02fc83f006e0104003805f0356514c5a993ad0d861e249cc8db280bf1cc441f8041006e08349e8930503722e5452f87890c4a017c43886851f725102106c211185d06e601b8041000e06ae8a08c2e831b063423d4041ab624e94774883f000e00dc1068447108613cc0f981b91482380c312823103560102106c843009630f450d8cbd107e06e60dc8f1684171aa4774420997222e2c6bc8b8883e31a2c78b41ef8bae130a0f0c3cd010906fe003844715f9064634481f082d30f14af8402b98b6171a003c00700560c3a06dc0df0fbe118402b8f2f01b500a60148289056100ae0038ee880534734082822b1cea1822013c02b004e00a46728a5680cf0ee403340dd8d2e166432140a78962478425640418d863172011c0230fe500863a6958700820c4c0534007907a20fc06e87df0042037c08d8015022a210c3f0834508c2001c06780111c561b244db8c7d1482266432081d2800f037442187e10fbe008406f811b000e026c0e98169072a012c1d58507024d05a6345846101be104407b816903222c24807874903e6353c074846108220d141ad9287127e0c5c65e90f51055064600a810f12ca21e45208a43128638d473b8f911b3d05a6345846108220d143e387bb1d3225947f2887881bb20f406e4119868a106c0b440dda976210c0c8811901ba074c7db80070f76008410081bf127e286c41b82290e361a0c6bd41bf8d1632f410541a9868e1dda06ec021000e04643dd8b090e920884421822900ae0af474282811d3203720c8c02105e5061e1a285e30cc224ac739837682c3189428e40f983922962064c1fd0c75001e41e80071f6e1f7a003c843013600840e98007023603dc06f80cb0fc203241ca804b07560eb409380d10422310c0828fb9019e14442d982d31b561c8436081b5148239bc1c840c98042037c3f08345023610442fb85df019200dc62181051f7216cc16981a924de03041ae893f197a36aa06dc21101a10326345811b0fc2118406f84111d1e04440648913148228fc5238269129a0ca445f80a90412242407c40078482177c010884303a6036c100809b0c4a2d5c5c48007122636ac58e8a41042233ec099d193025f556441b40db84021a2c740843d1d1e290451f8a471286253467d8959117e09043148837045218940c3821b16ae2eec5b8825b0fba104498d87cf06ba3d4476c88eb0659032608d8321022225d449f40bda0562d545a882551981022629292dc80430084227867d016100ee70286e4804320fc0588d3f0cfa3a64044803b0192222c01b80e50262090c05e809b186e139428480212ae628744e9862503dd03260588d3f1d320ad4044803b006e039409882430436210c41b843d143632f46698fb6811302240588e99089a04c401b40b1a33600da044c83f011220f43ef408990ca06fc04481110236119c01d8843026606f47478a41129a386a044c1150222046c2338089034e0054092803b0d0a21d45208a3f148e25344ce88d7117e210c0e981bd0fc2208c8cd80d10396440c0b084b10826105476c88cb0efe07841fc8260811320f43ef883f022a0644088811b0076222c3dd87df108606f40e98d3123be208c0938a410466372c06780c9073202c4afa812f10ce036a01dc037007619f48cd403b811200ec1ca844f02620dac1b480e700de08641dd4089907a02220d8c23f0419022611780f50076) (ReplayFast.packedGroup 6 0x7d42f1893911262f145d884f108220ddc08c8dc880d7001c031800700d60fca05ec5e30c520002035c007106e289c45f8a1d1282286c60c8893176221146098795223a096c5438109068a07d42088fb50ba601ac5f38b83048e221a029c007001a0bcc5a6805307e6106c4a340539092001c5438845182655ac14387930f2a0ddc4c283b511d20e2c49e822705e64dbc5a69055143a274c3708a23117a286c084819b0bbe014c5cd8953068a07d41358fb5259241d2006c00d000e076a055c7a10cbe37ea051c22b0166371a04ec4670145007e0038100801b001c080809d001a007c01d80ab017a069441b40bd943a001414f8b9681571d44617803701fe2bb4158409d801a027402b809f853e2e42010c007180220dc50e8cdd10b210b450d8cbd11ae37ec335866914ea00843ad82d90b36375a04ec19b001a007c617809d03d2086c2ef8837143a274c66e91770bf221642ad842f043e0ddc1018625130a3ad204ec00700ae003400f822726de027414380772ad502760038837143a25045cd8a87094a01dc6098793114e0d0c044c0891705011e0038a87094a0d0c0d48b83127245045978047160a0b2c4a9400da74a3edc006801f0076027c41b8737013a30bc5cf80370cb208446bb94eb16e1027604f88370e3600ec006819b185e069419d804f006e48341f180ff0b621f442d985271c8a0274169409f800e040401d800d2b620cec3a88a1d19ba3b44027c787009e03aa031c737178900ee00390d2801b007c006803b0436001c0138c008077086c0038c0101d62d0c09c884d1721003600f800d044a001c6108b4f20aa28744e9827d182a04e4011c84d1739003600680230436009e32c8dfa8047001c006801f044e2d349b78287106e00ec417956b143a09ac6ed809f00462ec442680628047001c5a684a5004e008a04fc00709e22f12013c00708320a12011c00702de2a1c1c589611c2e10ca006c01f0336177c04f802304361bdc41b8a1d13a633744a080271a7a1e9c3d28837143a337466c8377130a0e2c49e89191436317c65e8a23117a25044e98b39001a0a640894023800e027c00f8a87044e4dbc5d8883700c6287450d8a2507e2274c4a0899d197a271c2da80ab01e602f40e480230d1607aa055c05d0aea15dc2b786e119ca20b436386c5220a192447d80ab096903ce003879526b102f600385b5150e1dac19a86170a42233a04fc01f0dee066c2ef84a5043620dc04f8a1d1446286c51289d319ba250445e8cbd18be271c01380bd0f4e1e9466c80f30672044c59a86670902165c34b86590d7e18a42a341138f4e20dc50e8cdd19b21e941c5893d065e0ddc4c2891906721e4450d8c5f197a288c45e894113a6080c00682751d36199c11688550902178c34b85e6817b001c41b8a1d13a625040138a1b18be32f425286f726de2e0c1a1866700ae229c34587930aea15dc83085e6813f0dcc252801f0dee20dc50e8a1b13a633744a08cbd004e027c66c87910f4e1e94002838b12ce27f43458cd30ee233c2006c20305e20cbc13a823d001a00043638b050225027e003805717362a14044d14126e9008e0b8817306c5007e00386f70336177c5b48a5716be2dac0c28b510046096c00f880f0112027c25280770179027e460879b187a287466e885902e6286c65e91bd144638d44e987310c4a19a477a819302ee0b344c18eb4811323043cd8c3d143a337442c8173143632f48de8a231c6a1cc46d8865f01120ce40c985b502ed0226460865f187a286c65e91bd18be288c71a8a1d133a274c3cd8731059a0b248d78db3102e20b441786c5033e05dc23a89930b0e245c2a9961106f20df44378f6a803f008c0c28b6b16be007c04481d3000e2da441b8a1d19ba07a497a820c81132d7c12d81d3000e12945a88b5f14ae2da437b8837143a33740f8885710b205cc3348193220e083200fcb650046096c0c28b5f013e007c0e98b5e803f001c2928b5516a22dac52b8b690dee20dc50e8a1b19ba32f462f8e43011234ec439801f0d0a246430280ef23820dec17e81e30475027e5af809f03a6001c17a8b68832720dc50d8c5f197a28744e983390e0e24541a5847100ca3a0c343823a813f001c011833b094a1d440c28b5116d62d7c52b8b690f0e03ac3d281930b72027c34581d3106e338450d8a25197a271c56686bf02d61832011c007030a2d445b58b5f16d2066c2ef8b330e7241545118a1b1c6a32f4011879b1182083c62386b11a75083e0038b6911822ccc82a8a1d19ba1e6c42c817314ae2dac50d8cbd237a288c71a89d30e7219a487b8ef500ae11d43838985059a0c9475a40238046015c106c29f16a507c60038b6903d301dc075402396be2ccc39c8b6b0dee07a40118b5483d3001c5af8b330e722da417a8007094a2d7c5999055144a271c50d8cbd0e7206145a88b6b14ae2da43d281e919c2015c306868b1dea05ac0f5c2ff0c4a16ba0f4c007013d0616003818503b7203c086418596be06140e9c73716ad061600381d316aa2d945b58b5f14ae2da441b8a1d1436274c66e88d71c8607a412d957b16c640bc0758977235e36442b98173066a099c4c8800d03ba076c4bf81850c6a1dfa0f4c1d316aa2dac5af86f724160a7c011c007106e286c65e8365144a271c50e8cdd16d2027c345821719a636b467082ff0046)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0068009021200046058659108a03acaae8dfa8003001c0118025004600c4006800905e6066c00385df0212011c3b2871f106e28744e98c1902ba34cc4ac89410d8200e402e884917360d146bf899f100e00040c34047800e1c7c41b8a1d13a630640ae8d33144638d446b899d0d824dac1298c1323f236cc31280c88073001c252871f106e28744e98c1902ba34cc5118e350d8204242ef80590eca011c1a2899f0bb6016c2e1879d23f200e202dc71f106e28741a288070d82267c4e9815d12b20ddc0c3898503fa06ec3704059800e306438f8d3313c238d4360936b1d5647e46d3805903fd011e00383f28073369c1458501103d00c6011800902121c7c41b8a1d19ba1964a068849283d008e0038009108a203c360871f05e604240068837143a288c51389d31282278445f8d330046304c0318e27106200c45d88039084a0724183835b0966080c0fe80f3065900e600381090e3e20dc360884500c628744e98c131c4e289c45f8a2313c2235c4ce894107e61c7c2088d7b060e07f404885e322b21e4c1bb403191260022011ccdd00610026003810d001a464c0038039001a066c38f8837143a274c66e8d33001230845b58bb3000a008c10e4009800e1c7c41b8a1b197a288c4f08a1d19ba274c360800916d22d540838365067e1a3a004c007101e011c5d8805b001230ba02dc71f106e286c65e8a2313c2286436089b106ca111449a8481134e11d451388bf143a25044e9805b00ba10940e48dc90406324c832835b0f5606a42658b0080131c7c41b8a1b197a288c4f08a190d8226c41b2848111ca289c45f8a1d1282274c2ef80090846081493191551bb60d2449991e280131c7c41b8a1b197a288c4f08a190d8226c41b2848111ca28744a085df0c5201cc00480d322bd01ce0038b2f0bee1c7c41b8a1b197a288c4f08a190d8226c424088e508ea317c5128a1d0bbe0224418907504d601cc233887309a645ea039c00717063d540394089800e0ce44e9899f06860d240d48b83051609bc621856f0a222382023c0470e3e20dc50e8cdd1df9011e38f8837143a337436089d3020e286c65e8a2313c21a3c002869306ca3b345d5884d170d00e6006819b0072011c04480b726561c7c41b8a1d000a2e744e98d331436317c51189e1117a044c0998147169e05445c28483109a358c60a822b0fd24ba20a8cef7046e077a0a3c6c104064582099c0070d821c7c41b8a1d133e274c66e81071dfa02f40308997071624bc1bb8985000a288c4f088d70bbe008c0a88c151e221b7c76884cf09ee07f418195ae82270d0c5c2862922822cc205ec7a50cd237ea05bc71f106e287400286c113a63374083800d1a66286c65e8a2313c226744a0819b0bbe27244d892891dfa1a3c1bb838b00c20ed419a86931dea239c48b898b125e265c43a8ecd0556066461785f7017a02dc08985dd0472357426a81608227176432c85530c8d02de418826b016e41d205ec71f106e003450e89d31a661b0466e8107000a286c65e8a2313c23bf434786931dea30bc252899f022621d422c829f0179044e32c82d0817b3a047d58ec4816f080c667906523ea133c257402b8cd61a2c2ec86470d7e154c312802a8113011c38f800d106e28744e98d3319ba00e40448a730cd613f45a9408996d61c7c3608837143a274c66e8107143632f451189e10d1e1a4c87d8e4d16a62134a224047807200346068047143a04ca023c19b0bbe00345b08cdd0bf229e42ad8efd008e25041bb80bd000a0a7c5c94047801a2d84aae8a79101e20dc50e8a1b19ba00142ad8efd0bf22e4c19c89f9053e32f43458dad0cb21dc42f34039800e203c006819b16d2302c6108047185e044c01c829f000e1c7c41b8a1d1446278450d8cbd14321b044d8962b016e3bd40444039800e302c38f8837143a274c4a081131062498c51189e1143632f450c86c11362317c4ac8b9b21f60ef403f88fd125e051c5c193f300ca3e148a58cd3046a00e20a3c00718161c7c41b8a1b197a1b0451189e11362286487d83bd143a044c2fb825b11ae203c2ef837302321d9405b85dd00e614446219374816f176405b4119800e302c4d88475122e0efc4cb8c13271258ac1548d988227001c605871f106e28743608f67133e2e6c1a18b83079649ac11592e9109a4e22023c007001a302c38f883714461b0450e894113a62da454384a5101e066c2ef8b4d26de0a1c02b933d257615d44538c2f109a011a053c71f106e286c65e8a2313c2286450e89c90d82274c66e8107144e22fc089914308d62b5419e80a682271c7c36089b114321a3c03f842b127a05b467041078f4e216416686de82031c7c41b8a1b197a288c4f08a1d02021084083410199ba441c38f86c11362272429c8579229d02de003894113a61b0438f8a87077e11d44fb81a9133e498c2f181fd016e327a079c5e31271011e0038c131816324c3c99065150e22f44f081470996011c1fa40538456022a006d3a5001a04240298c3d143a3374a06803a80d7001c0124063800e03ca029c06300a606940068c2f006e2bb402840638436014e029800d106e287466e8109108a00c2029c007001a0bcc422956b00a6018c03540f3943607d41f9406b800e01ac4228c13106e287450d8a2713a6250445f86dd0dbe389c0fe83f3000e096c60c8a870212) (ReplayFast.packedGroup 6 0x49406485df0bee0094088884d0686045400a80110d92483404c8a41147e25344cc8cdd11ae3bf42c093cf00ca1dec3bc8061124e135c858893101660df204cd20d0d920d0c6fb8ef52296028c23b83bd00ca28cc51a8943133227bc2ee877b03060b04216835a80cb3bf42c08064809f026c3f080c9000a28fc87d80cf1bee10741c485df0bee013c08a801500221b24766962b229631940c4845908e628cc0888137077e250c4cc8c7520ba1324498404f8eae1ebc11080b5009d000e00f8fb70006015c2528229109a022c50d8cbd144627841188625043e1b9c5de408b906e189410f872d1779000e001801e80f700dc62181ed09ba00ba001c6bd000600ea024c629016d000e6178001000601ec0248505088200dc1f1828101c6074404585ef013230345e386530f0e1cac6fd408b87c6038c0e885ef013213e432982b90f0e11640bd40498092000203dd3fb000a287441b8625178e2ef403d8b7080cb4f3c19a40038002000c0128c2e80931d5c017ca9329b9009624183cb0eae450418f90231bd2213411082db0f9610e48f88ebd0819000e012800f000500961a2841d185e00dc0be810503da194c7a280c12955003e5c9872b1711000e41b8a1d000a08a2000c001001e00f4007806b0002032406580df001e043c3cd80030212503451981b7146a38d47018a2d024a12940128115037e38a48d785db0bb207f4257893501ee367c6ce87d9065500964228002801f000406480030212196406f80cb024a066c2ef880f108a00540d3817912ee467c51c85db0bb222fc449811b02ae44346598203040a07f42f184af1272238c07c8dc88007000c00f400986ca03240928345000a38ac2308e4f129625bc2d190d5009204dc05684e080070004004803d0012000400781d90192019400187e1004a02ec000819b01921f7c00781d901ea037c004806500061f8442681a7022a032c09285df10ea0bfc43887eb005e28cc516894312f2022c08883430d36266405184750baa175c47184b503fa457c1ad842f0c2a41d2045c7e101ea1294064837308f6066414f86591a4d00be0ec80c9000600bc3f040658196022c06740098356000400780f503b21f7c06f80cb019204940cd800900061f844268115034e01945198a2d1c0632f48d7827d05fe21c40fe81270fd603c408883430d3625fc24085d503dd0196064802f804a0792001c7df01be0324001805701e20442004c0c90bbe033c0048025109a00440c54025909a0052004c0df01921f8400487910fca0092007c1ab0002032c007802f01c2049a017c0010196003c04580cf0fbe1c6c01780650fc221340d3811501be03240788111068603dc14f86591da248348cf929514661fb43f585db0bb2252c51f8e03033e06cc0fe853d0dc5028e30b91bb0889019600080df01960324002894b18ca28cc4a18ca5146207cc09380f100a704440298064805f032c06480e1005e049a045c72101ed01ee002894b03121be4032404f8192001451f88750006116463a8110804301ec0e087cd0d7d003e2fb80010fbe032c0cd8021019e013c00a8115034e003c00080df01960324092819b015e28cc5168e03129a32f413e91af1cf6049c0f981fd01e204441a1819f12fe133c045868b241a176c17f87eb0365022e3a885f70bbe1e7c051808a815f00040f280c8801f00043ef80df01960324092819b0bbe1f840c78345083a319455d8a3303fa380c4cc80571cf602bc26780f1001e24c4b1a8110809f2134000819b0196008406787df01be03243f080051296015c3a880f1209a04441158064805f0cec3a8804e800f001c0174133800e0b5a097c00705bd044e00390968143001c0504033800e00ca086c007248903f600394a081e7001c9f940d3800e304a066c0071705032600380fc818b001c5d840b9800e2da205bc007165d027e0038bd68113001c60c4073800e302a02ec0071841016e0038be680b3001c6004047800e2d3201cc0071735008600387df01be03f437b8021002a0454008920d004a0152018cecd1c9228fc8589276804b1b041a28005083a06244f889dd147e2aec4d88d99143243ec0fe8ace80431f7c2ef8765109a002600386c101be03f409287e1068a001420e89dd147e26c450c90fb08ea01fc24088e7125e00240108859031e2aec5198a2d200a26644ab920902c641d2010c41d068a1e9c0058efd0cd628b4a558cb312ae058c1564009800e03f406f87e1083a0494004800b10b2063c55d8a33018a0814701828a80171e9c35d4009883a0d1433580cd295500060038001180200245fe800d00162d7c5fc8c41143a00140c8400b80022d7c0068bf900122ff405c8c0305d2001c67f8c011882286c65e88710342287466e8aab1446278471a8a751bee184c77e800b1bae0ddc66582fb131606b2004c007001a00045fc8b5f1802002442280eb00422e9c6278a3319f604ba011c0071da23002010c8930013001c0008c01001a2fe401082b700121964aac8ce0801300040068b5f17f2556403b8008804300040068bf92ab2001c25280011802300c407800d17f22d7c53a8837143a286c5128cdd197a271c77e8df70042085c34586591da234dcb1587f10f5215c435f862903f500860038001180220dc5af8a1d000a027a004c0071802300c98e8bfb01d6393434980208003)) (q (ReplayFast.packedGroup 6 0x20dc50e89d31a66286c65e8a2313c233741e280290452005c207813106d63ca40ac802f01d64c140188022805f000491884ff08d2319c2aa4029800200bc01e8f29175200a45d3403d8002274c6998cdd078a48c42b3807701d64c14018885917f2300c5fd8421083e26c40044031800233744e98537180a3054083800e805f00041e28b910a6e006e03b8b94802f1964670400d906e287466e81e9236d00160898b9314be2e745c8880f014d000e1aa8001800601ac017801701360004025800d0062001404a8126800300341878043001a0004017804f0222005c08480030192011c15f809b01ee3b4451a8e351466253406f8659021e1f840c78271018200dc2f885ef00a2141401e8153025e3674093802d2856097400d404f802e026c0188036808f211400b40439092005a017c00d0192000c00b80cf021e09ec07b401b81de0202006c03b006e30bc00d80430096003400b82f3000601440a9831b043e04e44248228803700dc01780b9009e0334001801b273201cc98a8017008e288c4f0808926b62114069404f805e005c2468fab0c26016a017c01b002e0bcc017804f168a1cfc09c8ee6809f30bc00d804303ce129400b82f30212196401781c319c210742178dfb0f4602ac43685f71092000c0f393151436317c51189e11c6a28740e18e8116da297c59b880707160184119808312ce26341be819d05ca11f4382807d1db2449c28e402f802e000c424802e8087005c6178031891a3eaa017cc07172e2d243968138803700ec00b8849002e006c02581090cb20bcc00186252abe2e2420e8ce08037005c617848d07c63ea200bc0030355001646d830d01bd000e001804b000a0bcc00b8201027e046c09383ad01a203dc308801b01e9005e44980058136001406f8003009600dc1ca8fb9188616cc00b82d3036a3ea200bcfb9188616cc1588017027e024c0934017820a450405287e0801f337453990fb0d1d001601b80030402012c1ca80848007026c01b8117000200bc00185f704b208ac00280c9009e055c08d8845002a04541798179024a0424627910d146625340078111002e45cc1be80ed033a02a42f081352002137c477402f800a032402781570006211400a811505e605e408480cf0d9200bc07a85d312fe28b442c402f806e000c4228005022a033c36480c9009e055c00a82f302f2042400082eb221a196407680c10be2140c0f68849006100166178037000a013c001800f1dd2005e00080030ff6563c3a48b192c7a014404681531aca05fc06c8128801f181c7dc4005985e00dc001804f05e62114029800f000a031406680d300e6011c1a1872d0466019c5118a1b13c2317c00b8df2800b003c029804f00060bcc4228109000a4df485093c90686109ca3386c905d62cf432c872d19c100160078053022e013c00182f3108a04242ef8231232600149e18a1d19ba25047688cd9005e0d0c6568813118a239c2f1907504ca406459c402f80f22dba007c03b2326014c2fb804f00060bcc422800f26fa1b240178849000500be8508343021251d4021887d05d6252c4b794211742242432c83012955003e000875704b6014c08b8003009e0bcc422880f0bbe00bc282828102be038c2f7865304621b2402a884928ea010c6f68ce1295632cc4a5896f001e1cac83a8b9f16e223a479f85bb12760b1c196405590da355a029c003009e0bcc4228109109204140298057018a034c0398039008e104436483450e5a019c0318c830b9a030402a809e80af014c001884900862874045405380a6000202acf4503d9014e3ab807b1dd1013e44980028063032442f8a2d12ae28d44f787e10222049406786c922b207340fb85db0bb219b42618025854a101c320877e802f379c1be40058e5a1cac59d4003804a0c3c01280050002000c00f8b090fbe1a2c06484a5002e015c02787e1022a0054220920d252a1f443f587ed147e21d404d845916121d246a7963d243e03a4504806f00620a3c206814f029653fa018c373031a04ea00bc68b01be032407881112c6a0d0c3f0803101ea213408a80150db64832002c0250fbe037c09280c900061bdc00086d5000a03b43328017023635dc5198a39128622fc04e811118c2036c02a4017804a00143ef8003028a0324076866500ee00548f48a33129a0a7c19d80df019200043a487e104e207cc08f8052800b00943ef80df002e046c0028054802f00943ef8003028a037c06480f100ee044400a801703b2040a00bc00116120a0415c80c90e92353c57682b1002e05341038e79053e17cc060818e804b009400f4031961211043a48d4f109a0b0c24286790062208405f403196120a0403487492c7a213472286d0804b3ba40128057000200c4001404f89f628447f84031805a2c243a48c2f006e08a46a784411e4e121458c829f0c0a0b4c0d781cf081a04ac50880e3192d0096774800100061d245848281185e00dc79383e303a2038c58c812c8007000c18780031dd100262bc914a8007000c00080df0012015c3ef87e1109a005400887e103160322004c025003d0016064800508c228fc6848008804b096c06787df024a032436a880f009e0fc401280f503b2213408a8015002239443648a41147e372c66e88d71dfa16049e780650ef60ce449389e7216200c467e85190e8d009602783f1019e) (ReplayFast.packedGroup 6 0x290451f894d19ba4a542ad8a73220e002c19a8955095e08d47a38381023a00f200cc0190135006e00280570fbe045400891fc803301143d8806d005e0cec01c9101005a1fe42ac8785056600ea001c29f0336001400c81bd02221f843ef80cf0006049c020801b01a10106002805700d6032c39180d5046611c41d28ac71e0e252c4a687ef13a6337452089fb0ab629cc87d88d48007006404d800500ae01ac12d85df0fbe1f840888471019e032c36085f701ee1c8403b8115002a00448a58d47000628fa00cc01918c2010400cc0050fbe033c00c80f7006e0014065802901ea01dc1674019800a015c02480cb01ee1c8401c801900ee04540298a3f298a016a035c0050249015e00280c8808f011c3e5805680d307e42f1897e80cf002c240400399ba21640b989d30dbe041c2b98003076a17740ee899e800b001401b400187260002003c00700010196696800080c727cc0004061878e000202fc075000101769a2800080b7155400040598262000202bd5f50001000e001826680ab471400040538a6e0002028d19b0001013e61b8000809b48f4000404987860002023c0e7000100f600183c0805f0f5c0004005805e2124002402f803e00041058005806e00bc0028049007a00040028047005e0014024804d007b00f431093c907722cea026c001009200140178c33072a03949aa8a2104262934352404980923ba2025c7fb22ad01260178012808f0e54286403d807a2e82022d2310001010e000963d011d00f61dc8b3c8027004c000403b95ba4d7a00cc001246200640d886b480730aec000402d800241441314005800a00ea013c0012b4e56f401340059dd200040168005021100c600180010f0e0c540aa402d805e007a013c00102d2569c716859101fa162c026806f010e0b9c0eb4005800a00dc0038c2e8047009c0168022804f00043a481c4804700040228036800b000401880eb007a00140d28837143a33746fd86530072008c8db8b9f0c56466c58d4023a08a0522002c02300620424002821b004d00160028ee8807300f4018883700722872002c001000a008c88e87510ff6023cb1e95030e224bbc9c58c36807b00f40d28023021200c4013403d9126008e0d580231dd100e607589d319ba21647448039082e2e7c5d38ba10d8635e201ccb910d860822011cc2f000200c40758023043600f2011c023006203ac00280430072011c8db8a2d197a1d4401b862501fe08445e386851d1d011e5cf8737174d010e000803101d600f601e8dfa80473ba401180310265008e0218a3319f620dc10d8023006d010e000803112ee00f632980b080732e2439b8b90806300bc422801e805f3ba400d80368057526c0004005807600dc0158c2f0002001408480071dd100ae0028845000a0424aae802781d6009a00dc00107b20432002c005003d003e00083c3001d00160028ee8802f000403a83c31e7212643e5806d0a0a49d455c822102661574234870b18ce4072002c005001a00da007cf39093200641b3400d80020f6428640098aee1ea2002cc2f1dd2000c2fb800900360014ab99267143a288c50d8a2519f6274c66e899d13c232f44e38d33001e005c0898b9316da2e7459b8b91101e413c4e48e6113f63bd465b91df0cb21a2c29c816b02ca0032007d2672ae628744e98d331436317c51189e119ba00ac0078c0d170a16945a782830d820d2c05e8a7313f6375463b83390b4219b2007d2672ae628744e98d331436317c65e8a2313c2003c5fc8b4327562de2007ccdd220e003c5bd815b017a29cc87d834b1d061a4446a400f99ba441c007402b8002499cab98a1d13a634cc50d8cbd144627845c98b6d173a2cdc5c889fb1dea37dc29c866b19c2103c2158b8726463b1200dc0730072017402c80cd01e61c7c41b8a1d143632f462f887321f618a404b400584b6006c002955d0002105c00484a5087a20dc66f8a1d1436289c56a865313a6337465e88bf1a6646dc25584ad236215dc19c85cf0345006e004801b005600bcaae8017906e286c65e8017180657bc5bc4017906e28744e98d331436317c65e8a2313c2337400b841f084200c46068b8503561b041a5880f017a36b40a8899f06ee0e2c2f189fd00e100c6080868b02b500ae5d48ba71766298438f802a805f5574000802307ae20dc50e8a231436278403b89d31a664c1474b8cbd006100ae41b8a1d19ba441c50d8cbd144627840074023800203948cd82b90032097a00dc00302262e4c52f8b6d173a2e4440786c10e3e20dc05e8a1d1446286c5128cfb13a633744ce89e1197a271c08389b11dea14e43358ce112ee39c40b5816500ee1a2c006c02b0de90026004807300ba0164360871f106e288c50d89e1197a286400680290091003602e8039106e286c65e90fb1446278450e88d706e6096c08c800d00ee36ac062400d800220dc50d8cbd00ba01dc66984590aa900260119267005200247628417002e00240119267005200347624009804600a49339573143a274c6998a1b197a288c4f08f2900123b1474b802900be04047cd40098012006a014c00103724d52004c00124ce274c6998cdd078601dc075930512ee00c442c8bf918062fec210841f136219a4004401b97262e7459b86e70035008e12d955d106e287466e8023000a46dc20b80eb002e01da011c0012aba))) (q (q (ReplayFast.packedGroup 5 0x25e406586c910921f8400580f503b200cc2e98d270bca153c72b814102861fa40d9400b800a015c03580090236000c42288490fc2105c1b985df002a042406781150cb2215c51a89ef22b228e445f8a2d12f2255c51988f31c06032c2fb800b024e0064391917f01a238ec0fc83b703960c7450984e5032a11d413688f1130a178c31385f115c2030432480fb0241002e0048013006d0026449800380ae001400787df001221340014009802a00449064003800a0c3c00287e100061f7c067801d002e046c2308e2b148228fc6e58cdd12b2002c00480f5000a046c00780030fbe019400d8126803b00143f0800f00061f7c0088065024e005c08d8461003a03d48a38a4125de25340308180803b00143ef8011002e046c0018065024e1f84007801b80ae0014003868b26ee034200bc09b000a1f840078003002e003408881bd00360342004c00500ae01ac20b86d5101e1d94032812701ee09dc4178923236e425420181670011003e00f829f000a003c3ef80cf0fc201dc08a80150022001403580570d9203b433291e91a8e28d451689ef197a1dec6fb82a507f615f42c7919e801f0014001800d001e034200dc0050006017c09383a5019e08cc25287df101e11c47a38f07129e25343f787f1117a290487d807f01ee24f4397801c801f000c007829f00ae0014001805f024e04441d280cf046612943ef880f0fc206f42388f471e0e252c4a7894d0fde1fc466e8959117a290484a90fb0d4603dc397810a8007015c00280030236032c3ef80210cb21a2c050801a80430a7c002800302361f84050800a8033001402b8127005201440c086532825002e00280570fbe005400892028007015c002800301961f7c32c868b0036213400280030fbe1a2c00580ed0b9a035ca7181e118c1002e00287e10fbe000c067880f0016049c00c8111037a0104068804f00a201342c4812e8033001402b81270fc21f7c3458659019e032c360801901a200a402c80f5081e174c65b8a33145a266465e897903aa342200cc00500ae01ac06587230fc21a2c32c86c1004248344388dff0f4e1e945208a3f081e10847018dcb133a01741bb8c8f137a1bfc0f985e301ba419429980188043001402b87e10d1619643f787f10042189c00c4021800a015c03587f10fde032c391868b0cb21b047689295146628b451f8e0312f243ec43a8c9f03aa01a423a4019800a015c03580cb0f4e1e9400c8a3f148a33744e38a730042019a00cc05700d61e943d390fb10ea0b740918579146e071c063400b80ae01ac00287e10196000c32c87df0d16006c25280cf04b6006408881bd01ae11c456685db0bb2) (ReplayFast.packedGroup 4 0x2c118400f8016015c0008005057d003602b8003000a002c08a827f019d002e4228006801300340cb4007800206aa001c001000a043a000c005061e015c0028009023600040018b090e9200ac0378047001604243fd803104b21964ac780110222026c003884901a2003c3f04011849a026a005c01f001300040018b090e9200ac011806e800700dc001884900ae00140018845002a045408480cb1da228cc7018009024e013c07b84e50615002600280570006042432c8845034e005400087fb0ea2012c88e81bd008600fa001c055003d00060028035000a0c3c00280570006002c08486590012046c4228015000e034400081110706003e02b8a5d25b50006002805700d6002408d81cb0016000400181090cb2033c42281150d92005442480630fc2049c96d8417146a28b451c89ef12ae25e445f9159211a0c74509819508ea0c8c0078831004a178a007c06b000a003c008854f119604f40ba840701860cc2008c64907fe1dfa007c00506a60d441fe81b30a9e1922005c005061e0014004800b0006211408a801502360424424800500ae01ac08880cf0cb2215c51a89ef22b228b44bc89570d921f840de81cd082e116c9628401027a0a8415282a30121002e02b806b000a000c42280150212033c08a865910ae28d44f79159145a)) (q (ReplayFast.packedGroup 2 0x15c00980f70022009c093801502225664004811a802b001400880f700c2065a009c0570cb2004a008c0110006015c00580050026032c00a80ed0cba25dc5198e0315e203da00ac0150002069200ac0050022003c00a8a331c06032c73d84e5009e00da00ac0050006015c009940d0195004e08480068023) (ReplayFast.packedGroup 0 0x38849000a1f840cd800b001e003400080050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477650 : (runProg 6 (evenMask 217) (s2477650,get4 s2477650 0) p2477650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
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
  intro h44 h48 h58 h59 h100 h112 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477650 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2840,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,Z3826,Z858,Z858⟩,⟨(R Z1450 u61 61),Z4151,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2214⟩,⟨⟨(R u71 Z301 71),(R u128 (R u125 Z3241 125) 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z979,Z3932,Z979,Z979⟩,Z1560,(R Z2379 u112 112)⟩,⟨⟨Z506,Z3458,Z506,Z506⟩,⟨(R u71 Z1139 71),Z4006,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1725,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3632,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1348 u59 59),Z4074,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1941 70),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 Z2887 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z3861,Z892,Z892⟩,⟨Z1491,Z4167,Z1491,Z1491⟩,(R u44 Z2237 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 (R Z3314 u112 112) 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1013,Z3951,Z1013,Z1013⟩,Z1585,Z2425⟩,⟨⟨Z548,Z3510,Z548,Z548⟩,⟨Z1172,Z4022,Z1172,Z1172⟩,Z1770,Z2650⟩,⟨⟨(R u7 Z706 7),Z3689,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1381,Z4091,Z1381,Z1381⟩,(R u7 Z1977 7),Z2767⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 (R u121 Z3137 121) 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z3883,Z928,Z928⟩,Z1517,Z2294⟩,⟨⟨Z421,Z3341,Z421,Z421⟩,⟨(R u6 Z1063 6),Z3972,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u128 Z1626 128),(R u57 Z2490 57)⟩,⟨⟨Z596,Z3564,Z596,Z596⟩,⟨Z1213,Z4039,Z1213,Z1213⟩,Z1822,Z2666⟩,⟨⟨(R u48 Z746 48),Z3758,(R u48 Z746 48),(R u48 Z746 48)⟩,⟨Z1401,(R Z4109 u100 100),Z1401,Z1401⟩,Z2023,Z2793⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3184 u58 58) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,Z3913,Z954,Z954⟩,Z1538,Z2339⟩,⟨⟨Z459,Z3410,Z459,Z459⟩,⟨(R u70 Z1099 70),Z3988,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1679 65),(R Z2565 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3603,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1294 u58 58),Z4057,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1900 u69 69),(R Z2698 u100 100)⟩,⟨⟨(R u1 Z804 1),Z3789,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1417,Z4127,Z1417,Z1417⟩,(R u44 Z2121 44),Z2814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2849,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z3830,Z868,Z868⟩,⟨(R Z1454 u61 61),Z4155,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 Z309 71),(R u128 Z3291 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z987,Z3936,Z987,Z987⟩,Z1565,(R u48 Z2384 48)⟩,⟨⟨Z513,Z3477,Z513,Z513⟩,⟨(R u71 Z1148 71),Z4010,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1742 u100 100),Z2626⟩,⟨⟨(R u70 Z679 70),Z3644,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1365,(R Z4078 u100 100),Z1365,Z1365⟩,(R u70 Z1949 70),Z2754⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 Z2903 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z897,Z3866,Z897,Z897⟩,Z1496,(R u48 (R u44 Z2242 44) 48)⟩,⟨⟨(R u1 Z370 1),Z3318,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1027 u5 5),Z3957,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1595,(R Z2431 u112 112)⟩,⟨⟨Z574,Z3519,Z574,Z574⟩,⟨Z1181,Z4027,Z1181,Z1181⟩,Z1789,Z2654⟩,⟨⟨(R u71 Z721 71),Z3703,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1385,Z4096,Z1385,Z1385⟩,(R u71 Z1991 71),Z2776⟩⟩,⟨⟨⟨Z163,(R u125 (R u121 Z3144 121) 125),Z163,Z163⟩,⟨Z935,Z3895,Z935,Z935⟩,Z1522,(R Z2301 u61 61)⟩,⟨⟨Z428,Z3372,Z428,Z428⟩,⟨(R u6 Z1071 6),Z3976,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1640,(R u57 Z2499 57)⟩,⟨⟨Z607,Z3572,Z607,Z607⟩,⟨(R u57 Z1226 57),Z4044,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1858,Z2674⟩,⟨⟨(R u48 Z755 48),Z3763,(R u48 Z755 48),(R u48 Z755 48)⟩,⟨Z1405,Z4113,Z1405,Z1405⟩,(R (R Z2059 u100 100) u112 112),Z2800⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z3198 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z960,Z3917,Z960,Z960⟩,Z1543,(R u48 Z2343 48)⟩,⟨⟨Z468,Z3417,Z468,Z468⟩,⟨Z1105,(R Z3992 u100 100),Z1105,Z1105⟩,Z1696,Z2580⟩,⟨⟨(R u6 Z644 6),Z3612,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4061,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1909 6),Z2704⟩,⟨⟨Z814,Z3795,Z814,Z814⟩,⟨Z1421,Z4131,Z1421,Z1421⟩,(R Z2142 u58 58),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z3835,Z875,Z875⟩,⟨Z1482,Z4159,Z1482,Z1482⟩,(R u48 (R u44 Z2228 44) 48)⟩,⟨⟨(R u71 Z313 71),(R u128 Z3297 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,Z3940,Z998,Z998⟩,Z1570,(R u48 Z2390 48)⟩,⟨⟨Z522,Z3495,Z522,Z522⟩,⟨(R u71 Z1155 71),Z4014,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1746,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3661,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1373 u123 123),Z4083,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1962 7),Z2758⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z3875,Z905,Z905⟩,Z1502,Z2278⟩,⟨⟨(R u1 Z379 1),Z3323,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z3961,Z1043,Z1043⟩,(R Z1612 u64 64),(R u48 Z2437 48)⟩,⟨⟨(R Z578 u108 108),Z3531,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1191,Z4031,Z1191,Z1191⟩,Z1800,Z2658⟩,⟨⟨(R u71 Z729 71),Z3725,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1389,Z4100,Z1389,Z1389⟩,(R u71 Z2000 71),Z2782⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u125 Z3155 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z945,Z3903,Z945,Z945⟩,Z1528,(R Z2324 u105 105)⟩,⟨⟨Z440,Z3378,Z440,Z440⟩,⟨(R u6 Z1077 6),Z3980,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1650 1),(R u57 Z2506 57)⟩,⟨⟨Z613,Z3579,Z613,Z613⟩,⟨(R u57 Z1234 57),Z4048,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1874 u5 5),Z2680⟩,⟨⟨Z777,Z3775,Z777,Z777⟩,⟨Z1409,Z4118,Z1409,Z1409⟩,(R u57 Z2074 57),Z2806⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z966,Z3921,Z966,Z966⟩,Z1547,Z2354⟩,⟨⟨Z477,Z3425,Z477,Z477⟩,⟨(R u7 Z1118 7),Z3996,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1705,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3616,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1321 u122 122),(R Z4065 u100 100),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1921 6),Z2712⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3811,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1428,Z4136,Z1428,Z1428⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3854,Z882,Z882⟩,⟨Z1486,Z4163,Z1486,Z1486⟩,(R u44 Z2232 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u128 Z3305 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z3946,Z1002,Z1002⟩,Z1579,Z2398⟩,⟨⟨Z528,Z3505,Z528,Z528⟩,⟨Z1164,Z4018,Z1164,Z1164⟩,Z1754,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z700 7),Z3672,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1377,Z4087,Z1377,Z1377⟩,(R u7 Z1971 7),Z2762⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 Z3096 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z919,Z3879,Z919,Z919⟩,Z1510,Z2285⟩,⟨⟨(R u65 Z396 65),Z3331,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1055 u69 69),Z3967,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u128 Z1617 128),(R u48 (R u44 Z2446 44) 48)⟩,⟨⟨Z584,Z3547,Z584,Z584⟩,⟨Z1200,Z4035,Z1200,Z1200⟩,(R u44 Z1807 44),Z2662⟩,⟨⟨Z739,Z3737,Z739,Z739⟩,⟨Z1393,(R Z4104 u100 100),Z1393,Z1393⟩,Z2011,Z2786⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z950,Z3908,Z950,Z950⟩,Z1534,(R u48 Z2332 48)⟩,⟨⟨Z451,Z3385,Z451,Z451⟩,⟨(R u70 Z1091 70),Z3984,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1659 1),Z2548⟩,⟨⟨Z622,Z3591,Z622,Z622⟩,⟨Z1283,Z4052,Z1283,Z1283⟩,Z1881,Z2688⟩,⟨⟨(R u1 Z795 1),Z3783,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1413,Z4122,Z1413,Z1413⟩,(R u57 Z2081 57),Z2810⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3236 u59 59) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z975,Z3927,Z975,Z975⟩,Z1553,Z2363⟩,⟨⟨Z496,Z3443,Z496,Z496⟩,⟨(R u7 Z1126 7),Z4002,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1716,Z2601⟩,⟨⟨(R u70 Z664 70),Z3620,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1344 u59 59),Z4070,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1926,(R Z2721 u61 61)⟩,⟨⟨Z849,Z3820,Z849,Z849⟩,⟨Z1436,Z4147,Z1436,Z1436⟩,(R u44 Z2175 44),Z2835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2841,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z860,Z3827,Z860,Z860⟩,⟨(R Z1451 u61 61),Z4152,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R (R Z2217 u105 105) u108 108) u123 123)⟩,⟨⟨(R u71 Z302 71),(R u128 Z3247 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z981,Z3933,Z981,Z981⟩,Z1561,(R Z2381 u112 112)⟩,⟨⟨Z507,Z3469,Z507,Z507⟩,⟨(R u71 Z1142 71),Z4007,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1727,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3633,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1353,Z4075,Z1353,Z1353⟩,(R u70 Z1944 70),(R u125 Z2735 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z2894 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3862,Z894,Z894⟩,Z1492,(R u44 Z2238 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 (R Z3315 u112 112) 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1019,Z3953,Z1019,Z1019⟩,Z1586,Z2427⟩,⟨⟨Z554,Z3512,Z554,Z554⟩,⟨Z1174,Z4023,Z1174,Z1174⟩,Z1783,Z2651⟩,⟨⟨(R u71 Z714 71),Z3690,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1382,Z4092,Z1382,Z1382⟩,(R u7 Z1978 7),Z2768⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 (R u121 Z3138 121) 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z929,Z3884,Z929,Z929⟩,Z1518,(R Z2297 u61 61)⟩,⟨⟨Z422,Z3352,Z422,Z422⟩,⟨(R u6 Z1065 6),Z3973,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u128 Z1628 128),(R u57 Z2493 57)⟩,⟨⟨Z599,Z3566,Z599,Z599⟩,⟨(R u57 Z1220 57),Z4041,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1852,Z2667⟩,⟨⟨(R u48 Z749 48),Z3759,(R u48 Z749 48),(R u48 Z749 48)⟩,⟨Z1402,(R Z4110 u100 100),Z1402,Z1402⟩,(R u48 Z2025 48),Z2794⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 (R u125 Z3186 125) 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z955,Z3914,Z955,Z955⟩,Z1539,(R u48 Z2340 48)⟩,⟨⟨Z460,Z3412,Z460,Z460⟩,⟨(R u70 Z1100 70),Z3989,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1687 u105 105) u113 113),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z638 6),Z3606,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1295 u58 58),Z4058,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1901 u69 69),(R Z2699 u100 100)⟩,⟨⟨(R u1 Z806 1),Z3792,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1418,Z4128,Z1418,Z1418⟩,Z2124,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2850,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z869,Z3831,Z869,Z869⟩,⟨(R u125 Z1463 125),Z4156,(R u125 Z1463 125),(R u125 Z1463 125)⟩,(R u48 (R u44 Z2224 44) 48)⟩,⟨⟨(R u71 Z310 71),(R u128 Z3292 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z992,Z3937,Z992,Z992⟩,Z1566,(R u48 Z2385 48)⟩,⟨⟨Z516,Z3483,Z516,Z516⟩,⟨(R u71 Z1150 71),Z4011,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1743 u100 100),Z2627⟩,⟨⟨Z682,Z3645,Z682,Z682⟩,⟨(R (R Z1370 u89 89) u123 123),Z4079,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1950 70),Z2755⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2908,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3868,Z898,Z898⟩,Z1497,(R u44 Z2243 44)⟩,⟨⟨(R u1 Z373 1),Z3319,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1028 u5 5),Z3958,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1609 u64 64),(R Z2432 u112 112)⟩,⟨⟨(R Z575 u108 108),Z3521,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1184,Z4028,Z1184,Z1184⟩,(R Z1794 u100 100),Z2655⟩,⟨⟨(R u71 Z723 71),Z3706,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1386,Z4097,Z1386,Z1386⟩,(R u71 Z1993 71),Z2777⟩⟩,⟨⟨⟨Z188,(R u125 (R u121 Z3148 121) 125),Z188,Z188⟩,⟨Z937,Z3899,Z937,Z937⟩,Z1523,(R Z2302 u61 61)⟩,⟨⟨Z431,Z3373,Z431,Z431⟩,⟨(R u6 Z1073 6),Z3977,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1644 1),(R u57 Z2502 57)⟩,⟨⟨Z609,Z3574,Z609,Z609⟩,⟨(R u57 Z1229 57),Z4045,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1860,Z2675⟩,⟨⟨(R u48 Z758 48),Z3769,(R u48 Z758 48),(R u48 Z758 48)⟩,⟨Z1406,Z4114,Z1406,Z1406⟩,(R u57 Z2067 57),Z2801⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3200 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z962,Z3918,Z962,Z962⟩,Z1544,(R u48 Z2345 48)⟩,⟨⟨Z469,Z3418,Z469,Z469⟩,⟨Z1110,Z3993,Z1110,Z1110⟩,Z1698,Z2583⟩,⟨⟨(R u6 Z647 6),Z3613,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4062,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1912 6),Z2706⟩,⟨⟨(R u65 Z821 65),Z3801,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1422,Z4133,Z1422,Z1422⟩,Z2161,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2865,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z3837,Z876,Z876⟩,⟨Z1483,Z4160,Z1483,Z1483⟩,(R u48 (R u44 Z2229 44) 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 Z3299 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z999,Z3942,Z999,Z999⟩,Z1571,(R u48 Z2392 48)⟩,⟨⟨Z525,Z3498,Z525,Z525⟩,⟨(R u71 Z1156 71),Z4015,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1747,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3663,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4084,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1965 7),Z2759⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z907,Z3876,Z907,Z907⟩,Z1505,Z2280⟩,⟨⟨(R u1 Z383 1),Z3325,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1051 u69 69),Z3962,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1613 u64 64),(R u48 Z2439 48)⟩,⟨⟨(R Z579 u108 108),Z3534,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1194,Z4032,Z1194,Z1194⟩,(R u44 Z1801 44),Z2659⟩,⟨⟨(R u71 Z730 71),Z3729,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1390,Z4101,Z1390,Z1390⟩,(R u71 Z2002 71),Z2783⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3158,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z947,Z3905,Z947,Z947⟩,Z1531,Z2329⟩,⟨⟨Z443,Z3380,Z443,Z443⟩,⟨Z1079,Z3981,Z1079,Z1079⟩,(R u1 Z1653 1),Z2511⟩,⟨⟨Z616,Z3581,Z616,Z616⟩,⟨(R u57 Z1235 57),Z4049,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1875 u5 5),Z2682⟩,⟨⟨(R Z787 u112 112),Z3776,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1410,Z4119,Z1410,Z1410⟩,(R u57 Z2076 57),Z2807⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z972,Z3922,Z972,Z972⟩,Z1549,Z2360⟩,⟨⟨Z480,Z3434,Z480,Z480⟩,⟨(R u7 Z1120 7),Z3997,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1707,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3617,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1322,Z4066,Z1322,Z1322⟩,(R u6 Z1923 6),Z2713⟩,⟨⟨Z845,Z3813,Z845,Z845⟩,⟨Z1430,Z4137,Z1430,Z1430⟩,(R (R Z2168 u105 105) u122 122),Z2829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2883 u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3858,Z884,Z884⟩,⟨Z1487,Z4164,Z1487,Z1487⟩,(R u48 (R u44 Z2234 44) 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 Z3308 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z3947,Z1003,Z1003⟩,Z1582,Z2401⟩,⟨⟨(R u44 Z531 44),Z3506,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1167,Z4019,Z1167,Z1167⟩,Z1760,Z2647⟩,⟨⟨(R u7 Z701 7),Z3675,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1378,Z4088,Z1378,Z1378⟩,(R u7 Z1973 7),Z2764⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z921,Z3880,Z921,Z921⟩,Z1512,Z2287⟩,⟨⟨(R u65 Z399 65),Z3333,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1056 u69 69),Z3968,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u128 Z1620 128),(R u48 (R u44 Z2448 44) 48)⟩,⟨⟨Z587,Z3548,Z587,Z587⟩,⟨Z1207,(R Z4036 u100 100),Z1207,Z1207⟩,(R u44 Z1810 44),Z2663⟩,⟨⟨Z742,Z3739,Z742,Z742⟩,⟨Z1394,(R Z4106 u100 100),Z1394,Z1394⟩,(R u48 Z2013 48),Z2790⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z3909,Z951,Z951⟩,Z1535,(R u48 Z2333 48)⟩,⟨⟨Z453,Z3386,Z453,Z453⟩,⟨(R u70 Z1093 70),Z3985,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1661,Z2560⟩,⟨⟨(R Z627 u69 69),Z3593,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1291 u58 58),Z4053,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1883,Z2691⟩,⟨⟨(R u1 Z798 1),Z3784,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1414,Z4123,Z1414,Z1414⟩,(R u57 Z2083 57),Z2811⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3237 u59 59) u61 61),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z976,Z3928,Z976,Z976⟩,Z1555,Z2365⟩,⟨⟨Z500,Z3445,Z500,Z500⟩,⟨(R u7 Z1127 7),Z4003,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1717,Z2607⟩,⟨⟨(R u70 Z667 70),Z3625,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1345 u59 59),Z4071,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1935 70),(R Z2722 u61 61)⟩,⟨⟨Z850,Z3823,Z850,Z850⟩,⟨Z1439,Z4148,Z1439,Z1439⟩,(R u44 Z2179 44),Z2837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2844,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z863,Z3828,Z863,Z863⟩,⟨(R Z1452 u61 61),Z4153,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R (R Z2219 u105 105) u108 108) u123 123)⟩,⟨⟨(R u71 Z303 71),(R u125 Z3251 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z982,Z3934,Z982,Z982⟩,Z1562,Z2382⟩,⟨⟨Z510,Z3470,Z510,Z510⟩,⟨(R u71 Z1144 71),Z4008,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1736,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3635,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1354,Z4076,Z1354,Z1354⟩,(R u70 Z1946 70),(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 Z2896 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z895,Z3863,Z895,Z895⟩,Z1493,(R u48 (R u44 Z2240 44) 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 (R Z3316 u112 112) 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1022,(R Z3955 u100 100),Z1022,Z1022⟩,Z1587,(R Z2429 u112 112)⟩,⟨⟨Z555,Z3515,Z555,Z555⟩,⟨Z1176,Z4025,Z1176,Z1176⟩,Z1784,Z2652⟩,⟨⟨(R u71 Z717 71),Z3696,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1383,Z4093,Z1383,Z1383⟩,Z1979,Z2770⟩⟩,⟨⟨⟨Z141,(R u125 (R u121 Z3142 121) 125),Z141,Z141⟩,⟨Z931,Z3885,Z931,Z931⟩,Z1519,(R Z2299 u61 61)⟩,⟨⟨Z424,Z3353,Z424,Z424⟩,⟨(R u6 Z1067 6),Z3974,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u128 Z1629 128),(R u57 Z2496 57)⟩,⟨⟨(R Z601 u5 5),Z3568,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1223 57),Z4042,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1853,Z2671⟩,⟨⟨Z751,Z3761,Z751,Z751⟩,⟨Z1403,(R Z4111 u100 100),Z1403,Z1403⟩,(R u48 Z2028 48),Z2796⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 (R u125 Z3187 125) 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z956,(R Z3915 u100 100),Z956,Z956⟩,Z1540,(R u48 Z2341 48)⟩,⟨⟨Z463,Z3413,Z463,Z463⟩,⟨(R u70 Z1102 70),Z3990,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1693,(R Z2567 u58 58)⟩,⟨⟨(R u6 Z641 6),Z3610,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1309,Z4059,Z1309,Z1309⟩,(R Z1902 u69 69),Z2700⟩,⟨⟨(R u1 Z808 1),Z3793,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1419,Z4129,Z1419,Z1419⟩,(R u44 Z2128 44),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2856,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z870,Z3832,Z870,Z870⟩,⟨(R Z1475 u89 89),Z4157,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R u44 Z2225 44)⟩,⟨⟨(R u71 Z311 71),(R u128 Z3294 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z993,Z3938,Z993,Z993⟩,Z1567,(R u48 Z2386 48)⟩,⟨⟨Z519,Z3488,Z519,Z519⟩,⟨(R u71 Z1152 71),Z4012,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1744,Z2630⟩,⟨⟨Z686,Z3651,Z686,Z686⟩,⟨(R (R Z1371 u89 89) u123 123),Z4080,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1951 70),Z2756⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z900,Z3873,Z900,Z900⟩,Z1499,(R u44 Z2247 44)⟩,⟨⟨(R u1 Z376 1),Z3320,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1031,Z3959,Z1031,Z1031⟩,(R Z1610 u64 64),(R Z2433 u112 112)⟩,⟨⟨(R Z576 u108 108),Z3522,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1186,Z4029,Z1186,Z1186⟩,(R Z1795 u100 100),Z2656⟩,⟨⟨(R u71 Z726 71),Z3710,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1387,Z4098,Z1387,Z1387⟩,(R u71 Z1997 71),Z2778⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u125 (R u121 Z3149 121) 125),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z939,Z3900,Z939,Z939⟩,Z1525,(R u125 Z2305 125)⟩,⟨⟨Z433,Z3375,Z433,Z433⟩,⟨(R u6 Z1074 6),Z3978,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1647 1),(R u57 Z2503 57)⟩,⟨⟨Z610,Z3575,Z610,Z610⟩,⟨(R u57 Z1231 57),Z4046,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1866,Z2677⟩,⟨⟨Z760,Z3773,Z760,Z760⟩,⟨Z1407,Z4116,Z1407,Z1407⟩,(R u57 Z2070 57),Z2803⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3211,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z963,Z3919,Z963,Z963⟩,Z1545,Z2346⟩,⟨⟨Z472,Z3422,Z472,Z472⟩,⟨(R u7 Z1113 7),Z3994,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1699,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3614,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4063,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1914 6),Z2707⟩,⟨⟨(R u65 Z824 65),Z3803,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1423,Z4134,Z1423,Z1423⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2880 u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z3839,Z878,Z878⟩,⟨Z1484,Z4161,Z1484,Z1484⟩,(R u48 (R u44 Z2230 44) 48)⟩,⟨⟨Z315,(R u128 Z3301 128),Z315,Z315⟩,⟨Z1000,Z3943,Z1000,Z1000⟩,Z1572,Z2394⟩,⟨⟨Z526,Z3500,Z526,Z526⟩,⟨Z1158,Z4016,Z1158,Z1158⟩,Z1749,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3668,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1375,Z4085,Z1375,Z1375⟩,(R u7 Z1967 7),Z2760⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3052,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,Z3877,Z913,Z913⟩,Z1508,Z2281⟩,⟨⟨(R u1 Z386 1),Z3327,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1053 u69 69),Z3965,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1614,(R u48 (R u44 Z2440 44) 48)⟩,⟨⟨Z580,Z3545,Z580,Z580⟩,⟨Z1196,Z4033,Z1196,Z1196⟩,Z1803,Z2660⟩,⟨⟨(R u71 Z732 71),Z3733,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1391,(R Z4102 u100 100),Z1391,Z1391⟩,(R u71 Z2003 71),Z2784⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3178,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z948,Z3906,Z948,Z948⟩,Z1532,(R u48 Z2330 48)⟩,⟨⟨Z448,Z3382,Z448,Z448⟩,⟨(R u70 Z1086 70),Z3982,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1655 1),Z2541⟩,⟨⟨Z618,Z3582,Z618,Z618⟩,⟨Z1269,Z4050,Z1269,Z1269⟩,Z1879,Z2684⟩,⟨⟨(R Z789 u112 112),Z3778,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1411,Z4120,Z1411,Z1411⟩,(R u57 Z2078 57),Z2808⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z973,Z3925,Z973,Z973⟩,Z1550,Z2361⟩,⟨⟨Z484,Z3437,Z484,Z484⟩,⟨(R u7 Z1122 7),Z3998,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1710,(R Z2593 u122 122)⟩,⟨⟨Z656,Z3618,Z656,Z656⟩,⟨Z1327,Z4067,Z1327,Z1327⟩,(R u6 Z1924 6),Z2716⟩,⟨⟨Z846,Z3816,Z846,Z846⟩,⟨Z1433,Z4138,Z1433,Z1433⟩,(R (R Z2169 u108 108) u122 122),Z2830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2884 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z3859,Z886,Z886⟩,⟨Z1488,Z4165,Z1488,Z1488⟩,(R u48 (R u44 Z2235 44) 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u128 (R Z3311 u112 112) 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z3948,Z1004,Z1004⟩,Z1583,Z2419⟩,⟨⟨(R u44 Z537 44),Z3508,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1168,(R Z4020 u100 100),Z1168,Z1168⟩,Z1768,Z2648⟩,⟨⟨(R u7 Z703 7),Z3677,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1379,Z4089,Z1379,Z1379⟩,(R u7 Z1974 7),Z2765⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u125 (R u121 Z3132 121) 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,Z3881,Z924,Z924⟩,Z1513,Z2289⟩,⟨⟨(R u65 Z405 65),Z3335,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z3969,Z1057,Z1057⟩,(R u128 Z1622 128),(R u48 (R u44 Z2453 44) 48)⟩,⟨⟨Z590,Z3550,Z590,Z590⟩,⟨Z1210,Z4037,Z1210,Z1210⟩,(R u44 Z1813 44),Z2664⟩,⟨⟨(R u48 Z743 48),Z3749,(R u48 Z743 48),(R u48 Z743 48)⟩,⟨Z1395,(R Z4107 u100 100),Z1395,Z1395⟩,Z2017,Z2791⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3182 u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,Z3910,Z952,Z952⟩,Z1536,Z2335⟩,⟨⟨Z454,Z3388,Z454,Z454⟩,⟨(R u70 Z1095 70),Z3986,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1670 65),(R Z2562 u58 58)⟩,⟨⟨(R Z628 u69 69),Z3596,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1292 u58 58),Z4054,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1884,(R Z2696 u100 100)⟩,⟨⟨(R u1 Z800 1),Z3786,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1415,Z4125,Z1415,Z1415⟩,Z2086,Z2812⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u128 (R u125 Z3239 125) 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z977,Z3929,Z977,Z977⟩,Z1558,Z2372⟩,⟨⟨Z503,Z3446,Z503,Z503⟩,⟨(R u7 Z1129 7),Z4004,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1718,Z2610⟩,⟨⟨(R u70 Z668 70),Z3627,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1346 u59 59),Z4072,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1938 70),(R Z2724 u61 61)⟩,⟨⟨Z854,Z3824,Z854,Z854⟩,⟨Z1440,Z4149,Z1440,Z1440⟩,Z2183,Z2838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2845,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z866,Z3829,Z866,Z866⟩,⟨(R Z1453 u61 61),Z4154,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R (R Z2220 u105 105) u108 108) u123 123)⟩,⟨⟨(R u71 Z308 71),(R u125 Z3252 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z986,Z3935,Z986,Z986⟩,Z1563,(R u48 Z2383 48)⟩,⟨⟨Z512,Z3472,Z512,Z512⟩,⟨(R u71 Z1146 71),Z4009,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1741 u100 100),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3641,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1356,Z4077,Z1356,Z1356⟩,(R u70 Z1947 70),Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u128 Z2900 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3864,Z896,Z896⟩,Z1494,(R u48 (R u44 Z2241 44) 48)⟩,⟨⟨Z368,Z3317,Z368,Z368⟩,⟨(R Z1025 u5 5),(R Z3956 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1590,(R Z2430 u112 112)⟩,⟨⟨Z556,Z3517,Z556,Z556⟩,⟨Z1178,Z4026,Z1178,Z1178⟩,Z1786,Z2653⟩,⟨⟨(R u71 Z720 71),Z3701,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1384,Z4095,Z1384,Z1384⟩,(R u71 Z1988 71),Z2771⟩⟩,⟨⟨⟨Z161,(R u125 (R u121 Z3143 121) 125),Z161,Z161⟩,⟨Z933,Z3886,Z933,Z933⟩,Z1520,(R Z2300 u61 61)⟩,⟨⟨Z427,Z3357,Z427,Z427⟩,⟨(R u6 Z1069 6),Z3975,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1634,(R u57 Z2497 57)⟩,⟨⟨(R Z602 u5 5),Z3570,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1225 57),Z4043,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1854,Z2673⟩,⟨⟨(R u48 Z752 48),Z3762,(R u48 Z752 48),(R u48 Z752 48)⟩,⟨Z1404,(R Z4112 u100 100),Z1404,Z1404⟩,Z2034,Z2797⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 (R u125 Z3188 125) 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z958,(R Z3916 u100 100),Z958,Z958⟩,Z1541,(R u48 Z2342 48)⟩,⟨⟨Z466,Z3415,Z466,Z466⟩,⟨(R u70 Z1103 70),(R Z3991 u100 100),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1694,Z2579⟩,⟨⟨(R u6 Z642 6),Z3611,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1312,Z4060,Z1312,Z1312⟩,Z1905,Z2703⟩,⟨⟨(R u1 Z811 1),Z3794,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1420,Z4130,Z1420,Z1420⟩,(R u44 Z2130 44),Z2818⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2859,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z3833,Z873,Z873⟩,⟨Z1481,Z4158,Z1481,Z1481⟩,(R u44 Z2226 44)⟩,⟨⟨(R u71 Z312 71),(R u128 Z3295 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z996,Z3939,Z996,Z996⟩,Z1569,(R u48 Z2388 48)⟩,⟨⟨Z521,Z3491,Z521,Z521⟩,⟨(R u71 Z1153 71),Z4013,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1745 u100 100),Z2639⟩,⟨⟨(R u7 Z688 7),Z3654,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4081,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1958,Z2757⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z3874,Z902,Z902⟩,Z1500,Z2276⟩,⟨⟨(R u1 Z377 1),Z3321,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1035,Z3960,Z1035,Z1035⟩,(R Z1611 u64 64),(R u48 (R u44 Z2436 44) 48)⟩,⟨⟨(R Z577 u108 108),Z3524,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1187,Z4030,Z1187,Z1187⟩,(R Z1797 u100 100),Z2657⟩,⟨⟨(R u71 Z727 71),Z3719,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1388,Z4099,Z1388,Z1388⟩,(R u71 Z1999 71),Z2780⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u125 (R u121 Z3150 121) 125),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z942,Z3902,Z942,Z942⟩,Z1526,(R u125 Z2316 125)⟩,⟨⟨Z437,Z3376,Z437,Z437⟩,⟨(R u6 Z1076 6),Z3979,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1649 1),(R u57 Z2505 57)⟩,⟨⟨Z612,Z3577,Z612,Z612⟩,⟨(R u57 Z1232 57),Z4047,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1869,Z2678⟩,⟨⟨Z771,Z3774,Z771,Z771⟩,⟨Z1408,Z4117,Z1408,Z1408⟩,(R u57 Z2072 57),Z2804⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3231,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z964,Z3920,Z964,Z964⟩,Z1546,Z2348⟩,⟨⟨Z474,Z3424,Z474,Z474⟩,⟨(R u7 Z1116 7),Z3995,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1701,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3615,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4064,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1915 6),Z2710⟩,⟨⟨(R u65 Z830 65),Z3806,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1426,Z4135,Z1426,Z1426⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2881 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3840,Z880,Z880⟩,⟨Z1485,Z4162,Z1485,Z1485⟩,(R u44 Z2231 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 Z3303 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z3945,Z1001,Z1001⟩,Z1578,Z2396⟩,⟨⟨Z527,Z3501,Z527,Z527⟩,⟨Z1163,Z4017,Z1163,Z1163⟩,Z1752,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3670,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1376,Z4086,Z1376,Z1376⟩,(R u7 Z1968 7),Z2761⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z3878,Z916,Z916⟩,Z1509,Z2283⟩,⟨⟨Z391,Z3328,Z391,Z391⟩,⟨(R Z1054 u69 69),Z3966,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1616,(R u48 (R u44 Z2442 44) 48)⟩,⟨⟨Z581,Z3546,Z581,Z581⟩,⟨Z1198,Z4034,Z1198,Z1198⟩,(R u44 Z1804 44),Z2661⟩,⟨⟨Z735,Z3735,Z735,Z735⟩,⟨Z1392,(R Z4103 u100 100),Z1392,Z1392⟩,(R u71 Z2004 71),Z2785⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z949,Z3907,Z949,Z949⟩,Z1533,(R u48 Z2331 48)⟩,⟨⟨Z450,Z3384,Z450,Z450⟩,⟨(R u70 Z1089 70),Z3983,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1658 1),Z2542⟩,⟨⟨Z619,Z3589,Z619,Z619⟩,⟨Z1280,(R Z4051 u100 100),Z1280,Z1280⟩,Z1880,Z2686⟩,⟨⟨Z792,Z3780,Z792,Z792⟩,⟨Z1412,Z4121,Z1412,Z1412⟩,(R u57 Z2080 57),Z2809⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3235 u61 61) u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z974,Z3926,Z974,Z974⟩,Z1552,Z2362⟩,⟨⟨Z490,Z3441,Z490,Z490⟩,⟨(R u7 Z1124 7),Z4001,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1715,Z2594⟩,⟨⟨(R u70 Z661 70),Z3619,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1343,Z4068,Z1343,Z1343⟩,(R u6 Z1925 6),Z2719⟩,⟨⟨Z847,Z3817,Z847,Z847⟩,⟨Z1434,Z4139,Z1434,Z1434⟩,Z2170,Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2885 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z3860,Z889,Z889⟩,⟨Z1490,Z4166,Z1490,Z1490⟩,(R u48 (R u44 Z2236 44) 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 (R Z3313 u112 112) 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1009,Z3949,Z1009,Z1009⟩,Z1584,Z2421⟩,⟨⟨(R u44 Z543 44),Z3509,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1170,Z4021,Z1170,Z1170⟩,Z1769,Z2649⟩,⟨⟨(R u7 Z704 7),Z3686,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1380,(R Z4090 u100 100),Z1380,Z1380⟩,(R u7 Z1976 7),Z2766⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 (R u121 Z3136 121) 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,Z3882,Z926,Z926⟩,Z1516,Z2291⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3339,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1060 6),Z3971,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u128 Z1623 128),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z592,Z3563,Z592,Z592⟩,⟨Z1212,Z4038,Z1212,Z1212⟩,(R u44 Z1819 44),Z2665⟩,⟨⟨Z745,Z3756,Z745,Z745⟩,⟨Z1400,(R Z4108 u100 100),Z1400,Z1400⟩,(R u48 Z2019 48),Z2792⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3183 u58 58) u61 61),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z953,Z3911,Z953,Z953⟩,Z1537,Z2337⟩,⟨⟨Z457,Z3390,Z457,Z457⟩,⟨(R u70 Z1097 70),Z3987,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1673 65),(R Z2563 u58 58)⟩,⟨⟨Z633,Z3602,Z633,Z633⟩,⟨(R Z1293 u58 58),Z4056,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1890,(R Z2697 u100 100)⟩,⟨⟨(R u1 Z802 1),Z3787,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1416,Z4126,Z1416,Z1416⟩,Z2117,Z2813⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 (R u125 Z3240 125) 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z978,Z3931,Z978,Z978⟩,Z1559,Z2374⟩,⟨⟨Z504,Z3456,Z504,Z504⟩,⟨(R u7 Z1130 7),Z4005,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1724,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3629,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1347 u59 59),Z4073,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1940 70),(R Z2725 u61 61)⟩,⟨⟨Z856,Z3825,Z856,Z856⟩,⟨Z1442,Z4150,Z1442,Z1442⟩,(R Z2196 u59 59),Z2839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477650 ok2477650)
