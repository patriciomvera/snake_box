import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (lf 1044936279761125512) (lf 972891882010476680) (lf 1062977070778040484)) (node (node (lf 10403094675) (lf 3473791) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 1712209) (lf 132507057873101)) (node (node (lf 7969714099905612644488) (lf 15033909306) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711622809) (lf 136904298930389) (lf 811091)) (node (lf 725166411895472272) (lf 1144019320927797406) (lf 123710025162959) (lf 3326221))) (node (node (node (lf 565253) (lf 3359063) (lf 565253) (lf 565253)) (lf 129205167055019) (lf 129206375243971) (lf 1908841)) (node (node (lf 99516339626131) (lf 2031751) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 51133264076869) (lf 8855504637150434525356)) (node (node (lf 120407060603027) (lf 16913170516) (lf 120407060603027) (lf 120407060603027)) (lf 855787295844221082) (lf 104576584816600607743361050) (lf 8255266907)) (node (lf 11476983971) (lf 13624713411) (lf 15101321377) (lf 3490079))) (node (node (node (lf 368669) (lf 3539301) (lf 368669) (lf 368669)) (lf 15906250925) (lf 6241787981) (lf 16712081641)) (node (node (lf 30238650343447) (lf 125354526933016) (lf 30238650343447) (lf 30238650343447)) (lf 828761849185206420) (lf 1761367) (lf 132507192058063)) (node (node (lf 10805813403) (lf 15302656100) (lf 10805813403) (lf 10805813403)) (lf 139100906021021) (lf 123709890977997) (lf 140203706269886)) (node (lf 12148121765) (lf 14295867589) (lf 7181459491) (lf 3244331))) (node (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 5436465223) (lf 129207851638955)) (node (node (lf 118209782210711) (lf 16912908340) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552431766) (lf 118761685827734) (lf 62129722695729)) (node (node (lf 10805829787) (lf 16913317990) (lf 10805829787) (lf 10805829787)) (lf 8523341855) (lf 8265136760400524181660) (lf 3219847)) (node (lf 15503646887) (lf 15503909063) (lf 59930162274341) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (lf 58827831877675) (lf 1044953874766004360) (lf 1892455)) (node (node (lf 12013756563) (lf 14362001413) (lf 12013756563) (lf 12013756563)) (lf 3959840787) (lf 15101206733) (lf 130307900350637)) (node (node (lf 7969822190145161560200) (lf 131953878499386) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 94905178124558541550665754) (lf 136903762026649) (lf 1859763)) (node (lf 1335331) (lf 1441185969646010416) (lf 122610245099679) (lf 3260687))) (node (node (node (lf 1613957) (lf 3490135) (lf 1613957) (lf 1613957)) (lf 1417261) (lf 129207314800843) (lf 15638257893)) (node (node (lf 117108525703317) (lf 1835025) (lf 117108525703317) (lf 117108525703317)) (lf 29140480991253) (lf 102762974726248130400632900) (lf 62129856929895)) (node (node (lf 120409073901723) (lf 125358687682646) (lf 120409073901723) (lf 120409073901723)) (lf 1548349) (lf 121510733373595) (lf 16980484285)) (node (lf 8338730055520019054755) (lf 15235375299) (lf 15101272273) (lf 3277089))) (node (node (node (lf 1417373) (lf 3457383) (lf 1417373) (lf 1417373)) (lf 8707709976289488486564) (lf 13758980293) (lf 109412288176133265261609034)) (node (node (lf 47832446984211) (lf 16912678936) (lf 47832446984211) (lf 47832446984211)) (lf 31339772796967) (lf 52232641470487) (lf 131407411994799)) (node (node (lf 10805813397) (lf 2031840) (lf 10805813397) (lf 10805813397)) (lf 1135011022429913260) (lf 139103053766869) (lf 17114800353)) (node (lf 8412526040113556504708) (lf 8412670172895966150788) (lf 15369789603) (lf 3277107))) (node (node (node (lf 401425) (lf 3473779) (lf 401425) (lf 401425)) (lf 16040452263) (lf 6375989319) (lf 1062978719843958954)) (node (node (lf 7896026205551489900678) (lf 117659958689846) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 31339772813337) (lf 48934106603545) (lf 13577312605488242360368)) (node (node (lf 12819095707) (lf 16913350762) (lf 12819095707) (lf 12819095707)) (lf 69823216672815) (lf 1826911) (lf 3326211)) (node (lf 8486322024707295297670) (lf 8486466157489704943750) (lf 107598678058756990325784612) (lf 3277117)))) (node (node (node (node (lf 1597575) (lf 3244369) (lf 1597575) (lf 1597575)) (lf 10994736874783114616866) (lf 58829979639883) (lf 13208364209366475784230)) (node (node (lf 46730922074131) (lf 2031749) (lf 46730922074131) (lf 46730922074131)) (lf 12148170915) (lf 5704933443) (lf 132507057823949)) (node (node (lf 32437539397651) (lf 117661971955796) (lf 32437539397651) (lf 32437539397651)) (lf 103916399648939) (lf 16711884953) (lf 7852433461)) (node (lf 2886000675) (lf 1597507) (lf 140202699579551) (lf 3211543))) (node (node (node (lf 581639) (lf 3342685) (lf 581639) (lf 581639)) (lf 4094009381) (lf 1053962173263995074) (lf 16712016103)) (node (node (lf 7822122132367603810436) (lf 2064401) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 93091568007182266614972436) (lf 102762974726246480931749908) (lf 69826572574799)) (node (node (lf 981886983818403986) (lf 16644751446) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064504349) (lf 999920078253801626) (lf 69827243532351)) (node (lf 10773132750418740527108) (lf 55531042086981) (lf 6913040483) (lf 3309861))) (node (node (node (lf 385055) (lf 3457387) (lf 385055) (lf 385055)) (lf 4228259887) (lf 14832771277) (lf 109412288176132714901618730)) (node (node (lf 100615582834835) (lf 116560312827956) (lf 100615582834835) (lf 100615582834835)) (lf 11437233557518980268054) (lf 12617996333166656897046) (lf 140203773452463)) (node (node (lf 14832345237) (lf 128658162139236) (lf 14832345237) (lf 14832345237)) (lf 1564735) (lf 123709890928845) (lf 16712081633)) (node (lf 56628540203047) (lf 56630687948871) (lf 15772442819) (lf 3473717))) (node (node (node (lf 1712273) (lf 3449251) (lf 1712273) (lf 1712273)) (lf 7583703087) (lf 14966989007) (lf 62129722712141)) (node (node (lf 31337759301653) (lf 126456051843126) (lf 31337759301653) (lf 31337759301653)) (lf 101717107974297) (lf 119311441764505) (lf 8892402629997261095088)) (node (node (lf 14966841503) (lf 139654083887216) (lf 14966841503) (lf 14966841503)) (lf 140200551866551) (lf 69825364451359) (lf 3547567)) (node (lf 12416491657) (lf 15638077639) (lf 130307497681093) (lf 3522881)))) (node (node (node (node (lf 873787397950718084) (lf 3424597) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204227498147) (lf 12175328519692063703115) (lf 1071984270166999206)) (node (node (lf 46732801187861) (lf 14362001415) (lf 46732801187861) (lf 46732801187861)) (lf 12282388627) (lf 5839151123) (lf 139104127590605)) (node (node (lf 10404224882845128286226) (lf 126458065109076) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911276699) (lf 50033349713947) (lf 136904768684216)) (node (lf 11208532131) (lf 5570617411) (lf 9371954918370892693662) (lf 3162395))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (lf 12684992683) (lf 5167996997) (lf 16712016101)) (node (node (lf 1237015) (lf 102264782405656) (lf 1237015) (lf 1237015)) (lf 103916265447573) (lf 120960776315076) (lf 69826438291535)) (node (node (lf 4093911069) (lf 128657491050586) (lf 4093911069) (lf 4093911069)) (lf 103916399665325) (lf 51133398294605) (lf 1720444884026638398)) (node (lf 15369281699) (lf 15369543875) (lf 7181492323) (lf 3227943))) (node (node (node (lf 1433735) (lf 3375473) (lf 1433735) (lf 1433735)) (lf 11879702699) (lf 15906611405) (lf 130307900137643)) (node (node (lf 118209782161559) (lf 126455917625396) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091751) (lf 122610110881943) (lf 9372026984762365821102)) (node (node (lf 2214846487) (lf 139653278580836) (lf 2214846487) (lf 2214846487)) (lf 4228309039) (lf 139103322218653) (lf 139654621692128)) (node (lf 12282290339) (lf 14430036163) (lf 57731139264581) (lf 3408183))) (node (node (node (lf 3422773267) (lf 3359103) (lf 3422773267) (lf 3422773267)) (lf 3691421747) (lf 14966972615) (lf 62129722662989)) (node (node (lf 101715094462613) (lf 16912924726) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297241) (lf 16711885015) (lf 958515)) (node (lf 2214830105) (lf 140200551833759) (lf 123710025195735) (lf 3178765)) (node (lf 15637881009) (lf 14564237449) (lf 130307766132901) (lf 3342661))))) (node (node (node (node (node (lf 548899) (lf 3162443) (lf 548899) (lf 548899)) (lf 1044936280432230536) (lf 1044949476048404616) (lf 1044961022799544484)) (node (node (lf 12013707411) (lf 3506559) (lf 12013707411) (lf 12013707411)) (lf 3691405347) (lf 1513254010252525584) (lf 132507057873069)) (node (node (lf 7969822190145161576596) (lf 125356808634426) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1531963) (lf 123709622493337) (lf 811059)) (node (lf 1008894837821505680) (lf 4228358193) (lf 123710025162911) (lf 3162383))) (node (node (node (lf 1122437) (lf 3408215) (lf 1122437) (lf 1122437)) (lf 129205167022243) (lf 129207314784459) (lf 62129454243941)) (node (node (lf 117108525670547) (lf 2064391) (lf 117108525670547) (lf 117108525670547)) (lf 31339638579237) (lf 51133264076821) (lf 9298240007368015970476)) (node (node (lf 120409073885339) (lf 139652204838996) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844155546) (lf 104576584825607806998102042) (lf 8255266875)) (node (lf 12013854883) (lf 15235326147) (lf 15101305049) (lf 3522847))) (node (node (node (lf 630813) (lf 3359079) (lf 630813) (lf 630813)) (lf 12684992677) (lf 7315529805) (lf 1974505)) (node (node (lf 47830836387863) (lf 126454038577176) (lf 47830836387863) (lf 47830836387863)) (lf 846776247694688404) (lf 52232775721031) (lf 132507192058031)) (node (node (lf 10537361557) (lf 15436873830) (lf 10537361557) (lf 10537361557)) (lf 139100905971885) (lf 139103322218715) (lf 17114833145)) (node (lf 15369347237) (lf 15369609413) (lf 15504023779) (lf 3309867))) (node (node (node (lf 927837191354318982) (lf 3359091) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 6376005711) (lf 1071986469458690250)) (node (node (lf 6715326495144419672198) (lf 139650057355316) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855784546461073558) (lf 999917878962077846) (lf 13577312605488510992464)) (node (node (lf 12819112095) (lf 139653412798566) (lf 12819112095) (lf 12819112095)) (lf 69823216705591) (lf 9298167940976811344028) (lf 3227907)) (node (lf 127005338427555) (lf 127007486173379) (lf 107598678076773038304280644) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (lf 58827831894059) (lf 1663051) (lf 13208364209916567371846)) (node (node (lf 801725406134829203) (lf 1835013) (lf 801725406134829203) (lf 801725406134829203)) (lf 92484965266054652776169490) (lf 8855446076609906966672) (lf 139104127639757)) (node (node (lf 1269787) (lf 16644522042) (lf 1269787) (lf 1269787)) (lf 105016045559987) (lf 16711950553) (lf 1851570)) (node (lf 2617548835) (lf 1441185969646010400) (lf 140202699612367) (lf 3293455))) (node (node (node (lf 73735) (lf 3391835) (lf 73735) (lf 73735)) (lf 3288703019) (lf 129207314768067) (lf 15638257893)) (node (node (lf 117110136316053) (lf 1835153) (lf 117110136316053) (lf 117110136316053)) (lf 93089501971846011145191444) (lf 102762089264516544363790356) (lf 69826572574827)) (node (node (lf 120409073868947) (lf 126458199326806) (lf 120409073868947) (lf 120409073868947)) (lf 4094124085) (lf 122610245001371) (lf 16980353213)) (node (lf 1351717) (lf 1017924579749298371) (lf 15101206689) (lf 3178789))) (node (node (node (lf 1679517) (lf 3506535) (lf 1679517) (lf 1679517)) (lf 1433647) (lf 14832738507) (lf 109412288176133265261609002)) (node (node (lf 47832447049751) (lf 139648178307096) (lf 47832447049751) (lf 47832447049751)) (lf 31339772796951) (lf 47834326425623) (lf 140203773485263)) (node (node (lf 12684894365) (lf 2064608) (lf 12684894365) (lf 12684894365)) (lf 1135011022429913244) (lf 121510733455517) (lf 16980582641)) (node (lf 1368103) (lf 1630279) (lf 15772475619) (lf 3375413))) (node (node (node (lf 663569) (lf 3506547) (lf 663569) (lf 663569)) (lf 16040583343) (lf 7449862223) (lf 1071985919098699946)) (node (node (lf 7896026205551422750854) (lf 119858981978166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3825655833) (lf 123709622509781) (lf 13577312604388730732592)) (node (node (lf 14966579355) (lf 139653681234026) (lf 14966579355) (lf 14966579355)) (lf 69823216672799) (lf 69825364451415) (lf 3350935)) (node (lf 11208532105) (lf 14027382981) (lf 107598678076771388835266596) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 58829979607107) (lf 131407143526599)) (node (node (lf 46732801122323) (lf 2064389) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 5704933395) (lf 132507057823917)) (node (node (lf 50031738724379) (lf 119860995244116) (lf 50031738724379) (lf 50031738724379)) (lf 103916399648923) (lf 1794139) (lf 16712016089)) (node (lf 3422871587) (lf 4765294659) (lf 9371954918371161194702) (lf 3277079))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (lf 7315234853) (lf 1053962173398212802) (lf 1908967)) (node (node (lf 7822230218758660702340) (lf 2064529) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 93091568025196665124454420) (lf 102762974726248130400518164) (lf 69826572574767)) (node (node (lf 1286173) (lf 16913186902) (lf 1286173) (lf 1286173)) (lf 4094074925) (lf 120960977551514) (lf 1720444884832075870)) (node (lf 10773348923200854310916) (lf 11953940561512599404548) (lf 7181475939) (lf 3326245))) (node (node (node (lf 647215) (lf 3506539) (lf 647215) (lf 647215)) (lf 3154468903) (lf 15906513101) (lf 131407546245323)) (node (node (lf 118207768879251) (lf 117659824472116) (lf 118207768879251) (lf 118207768879251)) (lf 11437260579666835849238) (lf 12617969311018801217558) (lf 9372026984762366017742)) (node (node (lf 14832607389) (lf 131956697071716) (lf 14832607389) (lf 14832607389)) (lf 4228341815) (lf 139103322218709) (lf 139654890193136)) (node (lf 10846928735012479320070) (lf 12027664488512300269574) (lf 15772442787) (lf 3506485))) (node (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (lf 7583703085) (lf 13893198023) (lf 62129722712109)) (node (node (lf 84626873552489231146975240) (lf 128655075131446) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136901614297269) (lf 15101272279) (lf 1007733)) (node (node (lf 8191210140627843104918) (lf 2064632) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866543) (lf 69825364418639) (lf 3383707)) (node (lf 15637880997) (lf 14564253833) (lf 130307497681061) (lf 3547567)))) (node (node (node (node (lf 73733) (lf 3473749) (lf 73733) (lf 73733)) (lf 129205167038635) (lf 120410416455883) (lf 1044962122311188646)) (node (node (lf 86321931657363) (lf 1835015) (lf 86321931657363) (lf 86321931657363)) (lf 12550824099) (lf 6107586627) (lf 139104127590573)) (node (node (lf 102815008792731) (lf 128657088397396) (lf 102815008792731) (lf 102815008792731)) (lf 105015911211163) (lf 104576584825608357357961290) (lf 8523833451)) (node (lf 11476967587) (lf 6644392003) (lf 15101321437) (lf 3195163))) (node (node (node (lf 1188959098322862084) (lf 3391845) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 15906218155) (lf 6241755211) (lf 16712016101)) (node (node (lf 17044108140563) (lf 116558433779736) (lf 17044108140563) (lf 17044108140563)) (lf 103915996881045) (lf 120960776315028) (lf 69826438291503)) (node (node (lf 6241394717) (lf 16644784218) (lf 6241394717) (lf 6241394717)) (lf 103916399665309) (lf 51133398294557) (lf 14093884496544365527102)) (node (lf 99517413499043) (lf 117111747289283) (lf 6913024067) (lf 3309863))) (node (node (node (lf 1695879) (lf 3408241) (lf 1695879) (lf 1695879)) (lf 11879702695) (lf 8707854109071898132676) (lf 131407411962059)) (node (node (lf 100615985488019) (lf 128654940913716) (lf 100615985488019) (lf 100615985488019)) (lf 855785096552530086) (lf 122609976533143) (lf 9372026984762097385646)) (node (node (lf 2080595991) (lf 128658296356966) (lf 2080595991) (lf 2080595991)) (lf 4228309023) (lf 139103053717709) (lf 3162371)) (node (lf 15503515811) (lf 15503777987) (lf 57731139264549) (lf 3424567))) (node (node (node (lf 5570256915) (lf 3383707) (lf 5570256915) (lf 5570256915)) (lf 3959857203) (lf 16040714439) (lf 62129722662957)) (node (node (lf 101715094462601) (lf 139650191573046) (lf 101715094462601) (lf 101715094462601)) (lf 12416622745) (lf 14564384921) (lf 1007715)) (node (lf 10625473221738958618640) (lf 1144019321196298414) (lf 123710025195727) (lf 3195149)) (node (lf 828759099600830600) (lf 15637979273) (lf 128108474179749) (lf 3162439))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044936280432214152) (lf 1044953874094915720) (lf 1062975421309026468)) (node (node (lf 10403111059) (lf 3539327) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 14027448525) (lf 139104127639781)) (node (node (lf 7969822186296669536392) (lf 126456320278586) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064487979) (lf 16711885013) (lf 679987)) (node (lf 1008894837821472912) (lf 4228325425) (lf 122610245099727) (lf 3211535))) (node (node (node (lf 1220741) (lf 3424599) (lf 1220741) (lf 1220741)) (lf 837765199746654370) (lf 120410416439491) (lf 132506789404901)) (node (node (lf 117110136283283) (lf 2064519) (lf 117110136283283) (lf 117110136283283)) (lf 33538661834789) (lf 64327403610181) (lf 9298240007367613317292)) (node (node (lf 102815008776339) (lf 119861129461846) (lf 102815008776339) (lf 102815008776339)) (lf 846779546229620890) (lf 122610379350219) (lf 8255135803)) (node (lf 15235080355) (lf 13624729795) (lf 15101305041) (lf 3178785))) (node (node (node (lf 630829) (lf 3408231) (lf 630829) (lf 630829)) (lf 15906218149) (lf 6241755205) (lf 2040041)) (node (node (lf 47832447000599) (lf 131951596797976) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163456660) (lf 52232775720983) (lf 140203773485287)) (node (node (lf 12684861595) (lf 15705309290) (lf 12684861595) (lf 12684861595)) (lf 139100905971869) (lf 123709890977949) (lf 17114833121)) (node (lf 15369412773) (lf 15369674949) (lf 15772459235) (lf 3326251))) (node (node (node (lf 139273) (lf 3391859) (lf 139273) (lf 139273)) (lf 16040452267) (lf 5302214727) (lf 1071986469458690218)) (node (node (lf 7895918115861830975622) (lf 102266795671606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1515577) (lf 122060220711062) (lf 13577312605488510992432)) (node (node (lf 14966595743) (lf 131957099724906) (lf 14966595743) (lf 14966595743)) (lf 69823216705583) (lf 9298167940976811278492) (lf 3260675)) (node (lf 127005875298467) (lf 127008023044291) (lf 107598678076773038304280612) (lf 3440955)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (lf 58827831861283) (lf 58829174317131) (lf 13208364209916567371814)) (node (node (lf 1220629) (lf 1835141) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 5839167571) (lf 139104127639725)) (node (node (lf 32437673631771) (lf 16912957498) (lf 32437673631771) (lf 32437673631771)) (lf 105016045559979) (lf 15101272217) (lf 7852564565)) (node (lf 2885984291) (lf 1441185969377509408) (lf 140202699612319) (lf 3326223))) (node (node (node (lf 188423) (lf 3440987) (lf 188423) (lf 188423)) (lf 3020251173) (lf 981897982156300482) (lf 136905372803303)) (node (node (lf 117110136348821) (lf 2031633) (lf 117110136348821) (lf 117110136348821)) (lf 93091568025198314593337380) (lf 102762974726248130400632852) (lf 69826572574823)) (node (node (lf 837756402579759250) (lf 128657222615126) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124077) (lf 122060556427466) (lf 139104060407996)) (node (lf 55528894275619) (lf 1613893) (lf 8302034753247350751392) (lf 3195173))) (node (node (node (lf 1679533) (lf 3391851) (lf 1679533) (lf 1679533)) (lf 3288719403) (lf 15906480331) (lf 109411845445267746617638954)) (node (node (lf 84022336846697872777953286) (lf 100067638165556) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11437260579666835947558) (lf 52232641372183) (lf 140203773485231)) (node (node (lf 14832378013) (lf 17047486590) (lf 14832378013) (lf 14832378013)) (lf 1135011022429847708) (lf 139103053766861) (lf 16980582625)) (node (lf 56628003266595) (lf 56630151012419) (lf 15504007363) (lf 3391797))) (node (node (node (lf 1319057) (lf 3539315) (lf 1319057) (lf 1319057)) (lf 8781505959783715651750) (lf 14027448523) (lf 1941613)) (node (node (lf 1253401) (lf 15033876534) (lf 1253401) (lf 1253401)) (lf 3825639449) (lf 14564384981) (lf 16175194349)) (node (node (lf 12819095703) (lf 16644964464) (lf 12819095703) (lf 12819095703)) (lf 105015911309487) (lf 52232909938719) (lf 3449251)) (node (lf 12416508041) (lf 15637995717) (lf 107598678076773038304034852) (lf 3375425)))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 12175256455500821782594) (lf 131407143297191)) (node (node (lf 29139004497941) (lf 2064517) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 6107619411) (lf 139104396091597)) (node (node (lf 50031738740763) (lf 15034122324) (lf 50031738740763) (lf 50031738740763)) (lf 103916399583387) (lf 52232909905995) (lf 16712016057)) (node (lf 6644097059) (lf 5033730115) (lf 9371954918371161194654) (lf 3424537))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (lf 11879686315) (lf 1679437) (lf 136905372803301)) (node (node (lf 7822230220957683957892) (lf 98966247473176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 93091568025198314593222676) (lf 121510599237829) (lf 69826438324327)) (node (node (lf 1946378261) (lf 139652339056726) (lf 1946378261) (lf 1946378261)) (lf 4094074909) (lf 122060489179290) (lf 1720444884832075838)) (node (lf 11611185315) (lf 13758931139) (lf 6778806339) (lf 3162407))) (node (node (node (lf 9961593105864873607174) (lf 3539307) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 14832738501) (lf 131407546245291)) (node (node (lf 100615985504407) (lf 15033860148) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579116744491030) (lf 12617996332616565440534) (lf 9372026984762366017710)) (node (node (lf 8117414157133615939732) (lf 16644866148) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228341807) (lf 123709890928797) (lf 139654890193120)) (node (lf 10847144907794593103878) (lf 12027736546106338197510) (lf 8634112179769926238370) (lf 3522869))) (node (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (lf 1080961229026328720) (lf 14966972619) (lf 59930565189709)) (node (node (lf 84628054252200188107210772) (lf 131953610063926) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416639129) (lf 136904298930391) (lf 958563)) (node (node (lf 1318945) (lf 17047683198) (lf 1318945) (lf 1318945)) (lf 140200551866527) (lf 69825364418591) (lf 3178761)) (node (lf 15637717129) (lf 15638077637) (lf 125909316706469) (lf 3391811)))) (node (node (node (node (lf 172037) (lf 3490133) (lf 172037) (lf 172037)) (lf 102816082649251) (lf 129206509478091) (lf 1071984270166769830)) (node (node (lf 99516071190675) (lf 1835143) (lf 99516071190675) (lf 99516071190675)) (lf 12550824083) (lf 1744981) (lf 9298240007368016167116)) (node (node (lf 120407194837147) (lf 131955623329876) (lf 120407194837147) (lf 120407194837147)) (lf 102816351084699) (lf 104576584825608357357961242) (lf 8523833435)) (node (lf 12013838499) (lf 97322144410151951708749891) (lf 15101321433) (lf 3244315))) (node (node (node (lf 1253513) (lf 3424613) (lf 1253513) (lf 1253513)) (lf 11879686309) (lf 7315497035) (lf 1908965)) (node (node (lf 30238247673875) (lf 117657945423896) (lf 30238247673875) (lf 30238247673875)) (lf 846777897163571364) (lf 118761551593620) (lf 132507192090855)) (node (node (lf 4093878293) (lf 16913219674) (lf 4093878293) (lf 4093878293)) (lf 139100906021045) (lf 1567303803656044572) (lf 17114718431)) (node (lf 125905692565667) (lf 125907840311491) (lf 6913024035) (lf 3162411))) (node (node (node (lf 1433759) (lf 3441009) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 1695823) (lf 131407411962027)) (node (node (lf 118208171532435) (lf 131953475846196) (lf 118208171532435) (lf 118208171532435)) (lf 855785096552530070) (lf 122060287959238) (lf 1974385)) (node (node (lf 6375596059) (lf 131956831289446) (lf 6375596059) (lf 6375596059)) (lf 8523341879) (lf 139103053717661) (lf 3187075)) (node (lf 12282355879) (lf 14430101703) (lf 59930162520101) (lf 3506487))) (node (node (node (lf 82814444134824463330082835) (lf 3408255) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187619) (lf 16040845519) (lf 132507057873125)) (node (node (lf 88520954912905) (lf 116560715481146) (lf 88520954912905) (lf 88520954912905)) (lf 16711622837) (lf 136903762043033) (lf 1007699)) (node (lf 123705863954585) (lf 1144019321196298398) (lf 140202833862875) (lf 3244301)) (node (lf 1044936280432230564) (lf 14564335753) (lf 130307497435301) (lf 3211591))))) (node (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 1044953874766020744) (lf 1062977070777794724)) (node (node (lf 12013723795) (lf 12080685108) (lf 12013723795) (lf 12013723795)) (lf 3959840803) (lf 15101206735) (lf 130307900350669)) (node (node (lf 7969822190145161576584) (lf 128655343566906) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94905178124558541550665770) (lf 14564368537) (lf 13651140117477859147826)) (node (lf 1008894837687255184) (lf 4228259873) (lf 140202699612375) (lf 3244303))) (node (node (node (lf 1351813) (lf 3473751) (lf 1351813) (lf 1351813)) (lf 1053937981860438178) (lf 129206509461699) (lf 136904835916005)) (node (node (lf 99516339658901) (lf 14362001425) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834773) (lf 64327672045589) (lf 1957999)) (node (node (lf 120407194820755) (lf 15034138710) (lf 120407194820755) (lf 120407194820755)) (lf 855786745484361882) (lf 122610379350171) (lf 16980484317)) (node (lf 15235113123) (lf 15235342531) (lf 15101304993) (lf 3211553))) (node (node (node (lf 9887797121271134814212) (lf 3424615) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 14027432139) (lf 1925227)) (node (node (lf 30238650327059) (lf 16644243480) (lf 30238650327059) (lf 30238650327059)) (lf 1499191) (lf 52232641470535) (lf 131407411994831)) (node (node (lf 14832345243) (lf 16107962480) (lf 14832345243) (lf 14832345243)) (lf 851282596235411612) (lf 121510733455565) (lf 17114800369)) (node (lf 125906229502117) (lf 125908377247941) (lf 15369789635) (lf 3457327))) (node (node (node (lf 270353) (lf 3424627) (lf 270353) (lf 270353)) (lf 12819226791) (lf 6375989323) (lf 1071986469458493610)) (node (node (lf 7896026202252887867526) (lf 116560447045686) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3825655861) (lf 1777753) (lf 13577312605488510795824)) (node (node (lf 10671579287) (lf 16644915306) (lf 10671579287) (lf 10671579287)) (lf 69823216705567) (lf 9298167940976408625308) (lf 3293443)) (node (lf 127005875364007) (lf 127008023109831) (lf 107598382910851810972958756) (lf 3522875)))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (lf 10994520702001000833058) (lf 58829979623499) (lf 13208337187768711561254)) (node (node (lf 29138736029715) (lf 2031621) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 6107603027) (lf 139104396091621)) (node (node (lf 50029859676187) (lf 139650460008506) (lf 50029859676187) (lf 50029859676187)) (lf 105016045559963) (lf 136904298930329) (lf 7852564533)) (node (lf 6644080675) (lf 1441184869865881632) (lf 140202699579599) (lf 3391763))) (node (node (node (lf 319495) (lf 3490139) (lf 319495) (lf 319495)) (lf 3288703013) (lf 1053955576194228418) (lf 16712016103)) (node (node (lf 6641530511650192507012) (lf 2031761) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 93091568025198314593337364) (lf 102762974708232082422267924) (lf 62129856897071)) (node (node (lf 981871590655615122) (lf 131955757547606) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124061) (lf 122060556427418) (lf 2089087)) (node (lf 55528894341157) (lf 55531042021443) (lf 1859683) (lf 3227941))) (node (node (node (lf 918828892453732484) (lf 3441003) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719399) (lf 14027432133) (lf 109412288176133265261412394)) (node (node (lf 84023517546408279781031942) (lf 102266661453876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11437260579666835947542) (lf 12617996333166656897094) (lf 140203773452495)) (node (node (lf 12684861589) (lf 126459138850916) (lf 12684861589) (lf 12684861589)) (lf 1135011022027194524) (lf 139103053766813) (lf 16980517089)) (node (lf 56628540137507) (lf 56630687883331) (lf 15504007331) (lf 3424565))) (node (node (node (lf 1450129) (lf 3252619) (lf 1450129) (lf 1450129)) (lf 1450033) (lf 14027448519) (lf 62129722712165)) (node (node (lf 18143619768341) (lf 125356540198966) (lf 18143619768341) (lf 18143619768341)) (lf 12416639157) (lf 136903762043093) (lf 16175177937)) (node (node (lf 14966579351) (lf 16913399920) (lf 14966579351) (lf 14966579351)) (lf 105015911309471) (lf 69825364451407) (lf 3482023)) (node (lf 15637880999) (lf 13356277897) (lf 128108474425541) (lf 3408193)))) (node (node (node (node (lf 1597603) (lf 3391829) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 12175328513094859710530) (lf 1071984270166999238)) (node (node (lf 46732801155093) (lf 12080701492) (lf 46732801155093) (lf 46732801155093)) (lf 12282388643) (lf 5839151171) (lf 139104396091565)) (node (node (lf 50031738707987) (lf 125358553464916) (lf 50031738707987) (lf 50031738707987)) (lf 105015911276715) (lf 52232909905947) (lf 16711884985)) (node (lf 3422904355) (lf 5033746499) (lf 9371954918371161129118) (lf 3522841))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (lf 11611234469) (lf 5436448843) (lf 16175145189)) (node (node (lf 7822230220957885309060) (lf 100065759117336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103915996995733) (lf 121510330671253) (lf 61030076833871)) (node (node (lf 2214830101) (lf 15034171482) (lf 2214830101) (lf 2214830101)) (lf 11658617006051033448476) (lf 1810525) (lf 1720444884831944766)) (node (lf 12148056227) (lf 14295802051) (lf 6778806307) (lf 3211559))) (node (node (node (lf 1302663) (lf 3285391) (lf 1302663) (lf 1302663)) (lf 91277957943850287122169894) (lf 15906480325) (lf 130307900334251)) (node (node (lf 118208171548823) (lf 125356405981236) (lf 118208171548823) (lf 118208171548823)) (lf 101717107957911) (lf 122610110881991) (lf 8855513644349823500462)) (node (node (lf 1302559) (lf 16913301604) (lf 1302559) (lf 1302559)) (lf 8523341883) (lf 139103322218701) (lf 139654890127584)) (node (lf 11745419427) (lf 13893165251) (lf 1876069) (lf 3359031))) (node (node (node (lf 3422740499) (lf 3416479) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 16040714443) (lf 59930565189677)) (node (node (lf 84628054252196339615170568) (lf 16644489270) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 16711622839) (lf 123709622509721) (lf 958547)) (node (node (lf 2214846489) (lf 17047715966) (lf 2214846489) (lf 2214846489)) (lf 140200551833775) (lf 12913148743045081579550) (lf 3227913)) (node (lf 12416589961) (lf 15638143173) (lf 130307766132933) (lf 3178821)))) (node (node (node (node (lf 303109) (lf 3539285) (lf 303109) (lf 303109)) (lf 129204361715875) (lf 120410282221763) (lf 1071983720075411622)) (node (node (lf 117108257235091) (lf 2031623) (lf 117108257235091) (lf 117108257235091)) (lf 6863008549520194945170) (lf 46734814781461) (lf 9298240007368016167084)) (node (node (lf 102814874558611) (lf 16644735060) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844221098) (lf 104576584825608357357895706) (lf 8523833403)) (node (lf 15235063971) (lf 13356277955) (lf 15101321425) (lf 3277083))) (node (node (node (lf 368645) (lf 3457381) (lf 368645) (lf 368645)) (lf 12685025453) (lf 5436448837) (lf 16712081641)) (node (node (lf 47830433718291) (lf 15033630744) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163571348) (lf 120960574849172) (lf 132507192090831)) (node (node (lf 6241624093) (lf 139652607492186) (lf 6241624093) (lf 6241624093)) (lf 139100906021037) (lf 123709890978005) (lf 17114587327)) (node (lf 125906229436579) (lf 125908377182403) (lf 7181459523) (lf 3195179))) (node (node (node (lf 1695903) (lf 3457393) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 5436465227) (lf 131407411765419)) (node (node (lf 118209782145171) (lf 16644472884) (lf 118209782145171) (lf 118209782145171)) (lf 828762948696850582) (lf 122060287959190) (lf 62129856913457)) (node (node (lf 86441664369572614550798358) (lf 16644882534) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8523341871) (lf 9298167940976811344076) (lf 3195139)) (node (lf 15503581351) (lf 15503843527) (lf 57731139018789) (lf 3522871))) (node (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 8781650092566125297862) (lf 139104396091627)) (node (node (lf 101715631349909) (lf 117660227125306) (lf 101715631349909) (lf 101715631349909)) (lf 136901614280857) (lf 15101272277) (lf 1007667)) (node (lf 123705863938201) (lf 1144019321196232862) (lf 123710025195679) (lf 3260685)) (node (lf 1044931881714614408) (lf 1044953874766020804) (lf 1062977070778040516) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2162551c6db0cc52a86147832093cf02e44f34a9f84f20ab254eca850e152a6e32e832694ff1c6c53f4a9989f228aa54bc2f70e312a5633685e2952719142034a91812e0ac2547c35d147a2a361668a8b90fe1f6e43887da951321fc423c871108d2a1e41488370fb92a1600980150ba9268638889a095070314268482190420aba540c48d0951208641087ca94ff1aac3994a7d85ee0b7a53dc3290e5929e624684ac8fe310bc29a47718ee21fc253bc42f0a6529d635a860a94e70a041674a718d6a1832537c0c50ceb0d4c16740f58b6619d41d885e2812b05e404a80f494db00143db875f90ea1d7a3bdc77b00a929ae13c82ce94d31944325843d0829282604b8a0894cf0cac1c547798ef2011a4d0c48d012e12b241fc83f0bc51d763ae89a094cb025c1574a638412083428e851b0226045c209840f13350d2e1d0844907910d261a580490691298604380e294bf07841014a5d8d86078c30c4a5b8dba0f844bc4a4d87ce293252cc4f90a16249a52bc4550791295649486231255294e2e186029377153c4dd4a5187be185a527c3b90c052936360861694970d7439a4a498b96185a523c5110e31291627e871894871424520c301147f18e438c4a3d86ba1cda51dc9dd099d20964388824904321ec4104a39908620e2514c4fd145120d62e2870a8f1b20d43b5c0550ed61e3251bc7090cc928d635c8732946704ac1934a318d22013a517c9e1107128b6133837e94570bdc514c6450e311f86010801f0fc128661e285fe8d2b1a5450c4a278d5a17b62d8860a8bcf179c37a85ec944b16c435686230c19288e0f0861894430f8430b4a1f84ce018a50ec3cb0c151f3643b87cc943715e426f483b90ee20ea50cc697009d285e35a8610942b0f0425c479990e61e62509c171070112ce39b846b0e6912ae25586f709651e6e43a879a942310ac2994a0f8d621cca506c33d0641282e010801d141312342574a07851a0bcc16e4a058b0a10a429a4a038d36013a500c3d909c127fe2e186270c2d27f64f087ca93f70f8427149f987c213824fbc7d70f9527d632289e493e719144f149f18ad2137a4f7c58909c927b6215853493d70f6c4c949e98a7e14ba3eac7710fa9279e1e584e0907f12bc40ec83f10c2206a3e9c81d106e1f4a40bc877102d279627c871893c70bf438c49e190f621e23f0c5b10bd11ee6447888b0e9a224a15ac86f0f710aae15586f905691dce3b987e093bf0f844ec49dd904a21c443f49db87c2186a3ffc86f0ffd276627684e093af0a3417982de93ab0f8427c84e0908721ec42149d38b621792401c4ef09bd1db613c887910fe1dcc3b687cb0fda1f6c157838b01de0b3a126c24d041d1fde1ca8439082a0ecc40188730fed2746301860108ae1a4c02749c988f627224e7c6d108f6018a4e6c5b30cde192a4e5c1db0c62186a4e4c26b00c5271e189852e938b084c19149c38b9e1c2a4d8c5c90e1526ae06580c91351212643088489353073c0e88989931200123c2c785128a252c38d89aa8f0b1e144d8499d86ea16443a04785929626743c282210446086c455889d111a1c744d48937085610a4211801900c6013c095829d0a9e270619089bd82e214ba4d9c12b0a5d26be1e5847e8edf1dbc41f49a5818a0b3a4cec7850442086c455889d111a26944cc894d0e3a252c49b81290256048c031899d132e013c331854d08fa14b24d2c785043626944d749a78e4e198a4d2c8ab111a14cc4a589a50a9e013a4d2c54d0a651e16455888d134a269c384832513661e144a6871d129624dc1a0833f0a6626ee2a6804e8f0b26cc4d289a70e120c9419388ab113a22341ba87851382199a4d9c9a5134e1c2419283271156227444689a9129a0dd41b98063083a26ea4d3c9a51156227444689a7129a26f43c2866b13860c94191829b053a26cc00c49c3913a22ac4d3894d137a1e14332888d138126f64d3894d134a22ac44e888d06ea0c8c193829b053a00644de86691383252c4dfc341132d26f6455888d084226ee4a58341067e013a4d3c9a511562274446871d129624dc4d3842b13520c9414d829d003126a64a583411351269e33489970a9e14ca4d2c8ab113a22344d28145135e04a4095899d13721e144a689a91296265c4d349b98cca19ac123844d009d26964d2812b135d26c64a689999332252a4d2c949111a22744d8829b003226e4455888d024626944cf49b1911a22744ce88ab063e05a44d886650cd611344d980191372048c214804f00c6091413381a8937324dc38e89b7929a26d63a1894a936722ac44e842b084e24dc031871d06e625324d8c16911562274446826b00c61b2c23b894d134e1c744a589370246265a4d7c937135b252c38e89ab933225324d4c8ab111a1c744a58937067e108c02749a79156227444686690cce17442e980190256049449b871d129a1e1636686cb00c51dee3c28761808e1d843bd49a5932e252a4d1c6a90c1926863ad8004933f17442158668933b17442e9801893370014023875b10e61de23ebc87b0fad26663a18948932f1a34345804e932b162c29649938e1225fa4c8c3630e69263e1f084dc931b0f5c4c5c4250755262602a875f10ea1e124c3c78500a926161d183a10cc5260e17a810693030364270497f83c2186a4bec1b7058125ee0e2860292f325544af862312d9) (q (ReplayFast.packedGroup 6 0x2d5e3e4830896ab15245a9c50509751f263e4888496a3250c3568946893f0ac4380849f0bd12d3e356848a969b036426f449b8b7e126c3f94b4b81b20b725a4c96d0d56259a5a3c9dd0e652d161b182ce968716e435a8b418fe621f439947f9877e0eaa1d9c117133500161d980050ff12cfe13d87f2962f1d8c3ce4b1390de2bf63f9887c953b00c423283d5000a2002538c9fd0e6d298e38f887294c3253449b856b124d297614082cc842b0854333447188e211e420349b9844626e234fc69f009e0f1c3024a2784ca09a40d448a583c6187a450c06108ea19ac3f58224913b00e401a84e0912f05bc074489588f202ba448c5b914e121ce439888786ae1cda43dc86f11ea29fc47948778d52192243ac16b025921ce51e88e490e316cc2f1486f86c61cda2cac05d0b31164e2ca805f0b2521b602d80570b3121ae2e8870a90d3173430b48678e16067c15e4865897a054425c486381be0b72430c3a1077620ca42bc04b025920de01c80370c3d20ce33187eb0d4920be45a82f9119920ae2828aba905310ac1d548098a0a28fa3f5c663047619aa11ac27914b901be3118a268033225400c4065911a20a2031c891101100ce44387ea8047008c0194027804e08d2015c25900dd006e032802b003500460088062801f003c031400d801a018a00cc8a5003120a644e80189013228400c47eb912e006202cc0590031015e02b8018807300e400c4037806e0062019c0330031016e02d8018806b00d400c40478fd6011a002c7eb00091f163f587c48f671fac3d94055906601523b3c8330ecd201641988088eff215c3bf476990ae1da23b2c8570ec91d8e43787628f5f21bc3d7477790de1dda3fac87510091efe43a87be8f5b21d43d647bd90e61ef23dac8730f691e3e438878e8fe721dc432439d90ee0e7203ec87700f91f9e43b882a8fc721dc3f1478b90f61e2a0afc7f302bd1f263f987e68f2f1fcc3cb4781906e1e023e3c837105d1e8e41b882884af218412b470790da1c1a3d0c86b0e0d1e3e43387068f17218c383478990d21c1a1cec7f507390a2e3e4828a84af1f1c12b415f8f46057a3c0c7a102bd01f63c7807c80ab1e2c02a477f8f120152023c781008d1df63be80468ed31dfc02340058ed200123b3c76700091d963b280048ec71d8c0024a5d8df22cfa51cc72314c51db6174876c935716c451c402d805a26aa4d4c02f1351295e0448a9c8eb7007c3ad409585da025250bc5b9142d283614b8afc939f0c0458949cb851e28324c8c5cf14b903d638680f48fef00e44e7417b80ce05ea245c71f132106c600f81b08367007c0d940cf805a033a066c02d0199075601781d483a700bc0e943d380620f4a1eac03107a90ece01083b2890700843fb43e980d6120a01dc5cf1395006e00d803a849b18e44f24235846e2c5a037c06f046900a60148a56830300d453040af80720fa2038c0710915009601280ae8167009405940b1804a02c205ac025016901b60368180830b01b40c2418780da061a115c22b0499272601c89c881c700d407140e5806a0392074c03501d1039e01a80e681d700d407540b7804a02da13ac06f04e9060e036818283d300dc0f443c980520f220e4c02703912c660128b1895bf112456f434b80520d2a3adc5b10b7616f400281b30eb621cc3d54b3f8e060a0c0d885e4846b08d413a4b3d852a2c0259dc1530ace2ce6026834e966f10a42964b358852172c363866290a321844284b3387c213cc1ff4b31807a0422597c6590a652cb615687cf90e21f3a426c87710992cae1e18606965305ac19046818d021a0c0274b2784360c7a3c1c78300a92c9611d8226964715ac24a84ce96431c042f1475f8ebe001251bca37063d2c7e110831e963b02341574b1b8e0a2a0a58cc081028602d258bc19b03912c560d181a1063d216642c86e4962700f42888106962327745414b0f846e0c7a586c1cf0b7a1832585c6b50e652c26111831e960f0ee42ff4ac3853a2b0a582c3d909b92c0e2f286e50c1a06ac13781cb03f5244e24a891294630f0c2ff49b9864e0c7c0a289b88d3f1a4c518469d8d3a013434f47fb90e61fea580c1e105b52bfe140836306112bf60f282e295f7012c02486a095f30f7c30d437d82da05c4401437b86fa01741bd4af78aea1cda57ac55d0ab6013a2acc5570ab2013a0f9c1f303e21022579c04b009a0d1a578c17106fd2bbe16082bd029e02c2576c28106a60b32432c8650e0d2bae0dc8600943f00dc50f4ae98c6a181a573c27b04f22392572c7110e1e245a571c4ef09752b0600a801715812b862d885b312b51e0e439878295bf0e842174a398c1628e42f14add84f60ab256dc0b909a52b6613c89a495af188c2f1481990e2206256ac2950e1520f6438883c8f2b21c43ca4ad38cc214d2568c4ed131d1f7e3f987de8fe3005404287f0959f1c6c39a4acd8cc20c9a565c08902592b262e18ac7851a1c2a562c6a70cc92b0e0428320904f133c3058849104d2b0614f870a957f188c5138a890e6d2af65448732957718bc38c485f90c2217a55cc28f0e152ade149870a956b170c0e2862b0c052ace1ab8734956303141758a8306ba2a1c1674aaf8fae2052556c5b30bc91e1e3c38054955718942ff4aa9802a04ac3f84aa78856267c18e8534954b0c4433448798d5a1cca42cc87910f6) (ReplayFast.packedGroup 6 0xcf4396433788820cda50eca1d0801329e28384ba8953205c41d84a89643076416d4a7386a629ca254cb21095132962db818b0bc929b653681d2994700540124ca195121ce238bc71705b9327e2d8860c993b14144f94be3851a2f8a64dc67b0ef13266102820303320722430c3bf10c1325e36d8664992b0be438c4c9385fe2e925ffc27117fd32464eb838088d7030c2ba84d088c7118c23586e2991f0d744d2497f885614b2457c62b12fd22ae45588ae991b0b0403f8aee874f0e9c0574c8b85c607bc16e4c898cde26aa643c12b0649321619482aa91670e8c1e448ab915622ca641c12b0a6522ae3a688aa99031fcc3ec89a498ff125457e8c368ecb021c385428b8eca0a2a084c109020e01fc0754c7d815612ea5fcc40717f2102263dc7bb03a531e619e828f063d31de337864898eb088c3344c6b85820af40a78c6a98e70a3c15e8c7186720cec0274c6f85221724636c2c1057a1804301814f08ae31ae123804e97970dcc366874084a309445e54c698c62278a633c12302a9268627489a098cb1f1c4414c6389de12e2630c45902a6013a62fc1df0c31317656889df02de038a62dc021003e179a603cc070a5d313e13c82e70599307e0a7802497ff09cc3bd4007800e2ffa5eec00717b9280e0038a029807001c6014b5b800e2d6a34fc0070d3d26e600389b880b3001c02c486d800e21b202bc00700ad00d6003803480b7001c02d4037800e00da44ec007113900e60038038906f001c41b4af5800e2bd22acc0070ab11a06003868095df001c5774695800e1a524ddc0071375274600389d0809f001c0274997800e265a4dfc007137d1bbe0a9814706450ade15b850500c50ade00382b7189e12e422b803900461bbc203864500c51bbe00382b700b61bbc60f807098b31c742b5873298a711342174c4f8e4e0ade15b80629527001c62942b7800e0adc2a9855b00b6313c03880390046141454942b78e5a018c3a6800700ae00d428284bb029e0adc0c189cf0049315e224842c98ab08fc13a4c5389de2272628c1450259313e3a58062989b08dc1124c499892018a625c2fd057d312600380370cfe1a3402c802304ea0bf43228202988f15d41b08738988b122422d4c43835a09f41584c178b961b2460b4c4182ce039261fc56b14fd30f619981af055530ee4c3853b0ec115b6061856d16c130e624a856b09a130de38e856b0e6d30d6296847d0cc530ce365858b0e8130c612e8274985f036427b8a1a985b095461642ad8326062c1564c2d849e0e22615c28509261fca614c33d0585309e2748a82984b0ccc1568c23845e0e22610c4690c15307e3a68062983b09ac1c04c1b84420dcc193435b84f20b9c1ad80cb059d2d76388833516b9299e173835314cd29e63558ace89671cdc2598576911b0984113436b86d6030416747e98a9212fa220c7690fd10b46167813f93ee0aba005c395082900263eb82d0800f002c0048007111a018a09ec6b10ae61ce209cc38d02720e2209dc43f08822a0209bc13d071604ec09b8a78827b04fc09e8a78983319b453d4c178442199260ac35d05992ace38f8ab2982705c40b58322982316d42db875c981f0804102825b04e922360058009000e00643a6888c90431c4424684e9012e20845414c0d89d22ac2605c71d151d3026317861893370ec41d7899a980f11d42994c0589d612ea556c1af1559300e3448687009d30061e783d113112ffe1a18345009d1f7e3ef870697fb1c3c3888959078a248a5dfc48d09d22efa5fdc1230a652fe61cf80ae97ef08ec1924bf5864208e41934bf382c216b25f8c2530322083a5f7caa1064a098c5924bed838a18025e6cbcd0bc52fae3c2890097d322ac007800d00c92f9e2db827d0f1d2f962db827d0fe52f8e17982da97c3059c071408f811e09fc1574bdf8c7a00f420249a38b72268a5eec00f002200d25edc56f14692aae1e38aaa97b3123c28e4bd780fe00925eac5530a7e24f2108c18d045a08425e9c18f03652f46138838894cb0bb4532478d8a7e12ea2bbc78d0aed2f3e57e8734979b1dbc3c4406b80d601a437443658e3e0d945e5c6b30e69280e34c8a029793154c25d4bc78b721fca5e2c5230a36045c089853913352f0e33785e2978314e42544bbf812e12ba5dec4ff0a7e2dfa4c7c4f3131d2eee5c484be9773152425c4bb7878a12fa5dac4ed097113c627884ba9767152425d4bb18f9e0aba5d7c511147d2eb62248532975718e430044cf891a133a5d4c5cb0c5e28825d3c2f9174b144455d4ba389f2263a5d0c8750a652e7e2828b7e973b2b8c5c4852e971b2e342964b9b8cfa17fa5ccc2990e152e5e4b385b312a92e5614b8b938ba61c2a5c8c51d0876148a5c7cb890a652e360b585329717079c30f4b89828602040124b87828612fa5c2c6850e59221e38f8886968b0a045a24b83801e018a5c0c3c50c0d2dfe1e284b896fb0efc25c4b7b8926024c2564a3b8ae628ec51a4b798b96187a5bbc5b70b6a1d7a5bac9470d562512248c49109261d7a5b9c4f909bd2dc62e2860096df068411249f18fb221f41678737017227c25b6c48d12692dae1a988fa93f313ec4fc4b698652042c1844b6789f210225b2c4910b7e1e3a5b1c5d3043219925b0c48d09a12d7e246878e866309ec1988b5d81320aba5adc011001a00da5acc47515bd))) (q (ReplayFast.packedGroup 6 0x18dc0098d471ade35b231bcae11742360c2e485fb1b0a3624007812902e214c456f82230cca18a431b86da9b130a6c1338d87843a06a26c2c37306ea003a6c1cba11af30d2c3228d789b0325a4337896e9af325cc6acc72d061e14ca5d0c017002635642f783c90696012c5d0852c9ab32b846bc86391ab22b7c6ae800f02e23574676800e9aff1c7c4864d7d96a21cd26bdc6ad1285357613582630cc935666ac8d5d0a6535e600b83c90696012c6ac4d779aa225da6bac73f0a6135ce4ab870d124135666ac8d7182e205a42984d59802604b42994ae195c235641fb805f0026301c25d8d6f828604b26b6c3f709753566570806100be35642e485fb17560dfc4a48d6b8e8a25ca6b4c105020e052405a4d67923a12344974d6591fe123447e4d5d828a35726b1c3ed09b93566570806100be005c00983c90696012c096837f0b1614c2570cae10c7e35626a8c71b12d12b863228d5090cf0bf4433495185fa0af24a7cae112a216e44a74d599abe301a517ca2f0bc535466ac8d511ac315ec3ac4d519aa225ca6afc30f1abb1cb44b94d5b888225ca6acc58b1aa2355e32289729aab0d2c2964d53924e245427488be9aa3354420d882e9aa314c4187872c93530d0402742cd93520b326a7c00d170533ae6388cea9a9b05b40b383269a97059c04280ea9a930a741934c29851e30a241fc70d107d351e6038adf0a65336e0db8cda8e8313fc6a146c58d8a1d026a2c7090581349e0e082c499df170c67743b382260eca2c8c3e11a4d163e56889df0b22163c6664d438b8618a467f4cf982d60a541938b290472089a0f3c299001a079c67c4d4189da33a269fc4bd10ca0092170c1dd05c134f62ce8d3c93d718cc4f54d3d8b3612e269dc3e5007134e6647861a915f170c4574d378d921b1c6664d358f5e1df266eccdd063d34ce14682ef160134c614682ef1a4534be0a880b09a5b080c100823d04e934ae02783c7097134a62e785cd0069349e319861c99f715fc67d47b58316094c11687b49a4b068c0ce81fe9a47078416f4d2195c6318c0a78457009d329e297852d0246108c02747b583aa1ed40d94c6b89de1372593c33f164d31863228505152d308e177828d18d52af60dc8602919f1ad455e8890843f087c0074875864a05a4097482f8e5a20ae1a0877b867e013a118c40f0ef504c61188c228067141c25c83c109761b4c63083b7006602a4076810b119e04c4096887500be01742968adf0ba6265c10c872d0cca0ca435388df0e961d0c36d88e310562acc417887d0fc62bfa630c09f194d22ae4558c6098d722ac6354c73915631ca637c8ab18dd001e455800697bb22ac5ee4a039156280a601c8ab18051a7e455869e937322ac4dc400f9156003a006c8ab00190046455801095eb22ac57a455991561562340c8ab0d011a564558694937722ac4dd47f791561fda4e8c8ab13a1272645589c8809f22ac02749979156265a4dfc8ab137d347e49e8c3712ed152e455881f001a004400780390c39151e455854b0a8e013a68ec14d0975346e17a8b4a811f0bb40474d198b8e17240314d17848a0b0a5c1c8ab00222e0a68ac8ab15ea1a8a636c8ab038a31b2689c35d12e134461ae82ce98e322ac6384d0f9156265c3324cbf91560b7c30d8cbf0c31051e0a38cce9a1b01fc0714b2982e22ca22aac4ff0975154645585510aaa013a685c7391a132a2464f4ca18d5a32845124d0786ba1ce2682c9770e3a24f2681c8ab001a004462442258cd2198c13282249a03198c33385d304c6089267fc8ab078a2dfc2ff860310ca1164122804e99fb11cc1d2842c99f722ac211804f0a8a047429749db8c66276a67cc0df05c533de0dc8a2699eb1b443a04ccf82ce333a679c14900d933c60b88cec99df18a430c4ced82d214ba675c123064933a61ee84dc99cf00f408447b58f6a1eaa672c7670f61338e0b6808a93e31fcc4f84ce186c60a0416a4cdf80f2046266ec2070c95336e0ed820099b313d426e4cd78fe621f439d4cd5919e0a044664cd3889610ba33ac2e70ce933460248566999f02140964ccd915600345ee4ccb8b622b5a223c46d088e01c2664c34b0a6a14b40a384550acd331e0ee82da998b053c1a7413f827e2692661c8ab001e00440068018889f1014203844f0791330612e8202997f05b44e44c8f84d2207a5e2c0e109bd207e455881e95b31c945e24aad85d6323a410c2791041218e1748ad88cef19dc55646d58532218a369c8ab0286013a2b1c6d300c21b522afc55f0096158a5e2c48f178930060188c0096871c6c5a1487b8e3e21ea254c70d09512086174882090c30e8c4304a638606298a63bc5b318ed2a463888a908adb13a42b64be78e1e2f9a555c69115552ab63878aac97cb1c3c5f24a9d872e2a7224dc7210935228623e88a094eb16e453a4cbd8d6a2b3a621c70f18852f6e38e8bda96f71c445bd43318e220cc2452c5cf114921be38f886e95ff1c7c57f4c758ba631d265dc6c516f132e62758bc88ff3171c3fc4b6f84c22dba626c19b18992f860428be094a329445ad4c41810a31025adc8ab001a00440078836943f22ac50f481f801e2d6a3cbc797103d32de17c8bae996b06ac1d68606953f0b9c54f4cb385361c2a658c29506e20b6a657c013004932b604b82e9055d32ae571807f100532a61ae8c4e8883) (q (ReplayFast.packedGroup 6 0x30d24b2c28d05de0af2459c145159522962bc852f1ade138a450c4290af614b23e8c665191e2cdc36d46758a5e14cc2c58ade806718f4019465b922a249c46a8a09117d0fd6498891f09d2231a1e4cd3503610e8e14088f6824f2d6c4528836806725cc6dc864307460fdc1fa80330eb215fc5f9852e806725cc6dc83a3171a0d2c1fb8bb3011a017c56f84230e5a0ca41fd800707da055c0dd86210b1a32ec6d2852f19aa05840b3812717121a9c32d80570066041c385818905ca0bd413b888f115a242c4aa895f126223dc38785b1055e1f443e588490fae1834305867503a2032460043a392e636e40dd83a3129225941e4872d11660ca42ce85690af61e340468dc7029e108c027800707f608fc12182391142087c6878dc10e12322c573890b12aa25d446f8a630e1e355c43648a1991e22840fd43c9929225944b98db903760f241a5804b07ee0fec29685331b8e2b2c66785690af615e45ee85a10202377e48589751262247c47b88c7091a0a046064dc180fe00d21d1c9731b72370431983f71b8a0f241a5804b074614ca6eec821118d376e32187589bb3198c132866892cb25942be852d0a5e0fdc1fa834b0b5a05844594dd79bae1ab447a886f1211375e482886f11e13756499892111c228244644dd380ba1b6a6c5c12700ad32ee36285cb166a163439e8cbb0cca09845ad4bdd97ba077416d82e305ea362a6e8c1c10579373e6ab88de92bb25746a38dc3097537364aa870f11bd372e1ae88e49b93138403f889c843f174c10f866496c7174c10c86688eab2e342118b630a5e15fc3aa4b63823a049c5b1804e9b8f14b46e1853299ab14bc45986d301022d8e5b1805695cf2b9c66a4dc59a8e2ecc6e1c16b0c6d3706296895d069536fe544873a97bb00345ee881f05c536f6486836311f136ee1ab890c9b73152401449658a7e00a24aec52d1166017c56f495b92ba1ab4355895a92bb257435a89649b6f15ec23f4db586de0db466141bb8c8a06ea6d9c26304ba09220ddc1bb1b6325cc6d7c543129136b610d86689b570e04187c171061d36a602c83808bdf1c242e985ee9b4f24cc47088f910c623226d2c58709b91d4e14787529b47357410d86650cd210a436d4da1842e018a6cfcd7f12ed35e614980629ab315140274d55924212344994d0185220a4c44e4ced85860af417880b0976305440a982c2975b0bbc6c84b37835201624c2c2f11b2117be04580568747295c096430f80be05a456f853484cf01841bf41bb8746099c18785ef0376215e5c2833f06820c3402784490cd106ee1d1830f0bde357413381bb10ae05c46cc83b90031215e13383a3037625fc4d980188ea731c4161430f84ce1d4c396833f06820c3c5d6804e8ea72cdc678826719da1d4c6cc81bb17611d4e59b8267074606ec135837304c6357442b89850e1204ac211832507ee12ec051804f067e1914321875299db33c413383a3037625fc4d9852f00b2016c187872d19852cde6bc8266930b199c18d853290af09ac4c2805884cf0e8c13385ef1aba215c0b88d0090af0e8c13385ef1aba06ec4bf863919da018c59b800c84cf0e8c0dd885719e2099c4598d018e7e0dfa5d8c3b7003122ce6aa852e84cf06ec1d1885719e209ac6ae89850e1201641fb84bb0c6e14bc2b4873f0c8a12ec03f80a5011a099c4b9872d06520dec16f88a185ca2554485897511be221c387827b10db2ec443f4857869635c443688570a5a228423e88b3009a340242bc34b10ae14ca436c26b042a34021d1c3a310da35643968d9d867e0d041e1804e9b372a2465e4d939366364c2964d99801a11d46414d979906018a6cac9210e2223826c7c4e509ba13f45f04c518db22d6a436cc51074617bc436837b06fe018456f8d590e5a14cc0a28b990259360e48588df04f60c226acc3a30c7225ca436c73f10d9314602f8adf1ae12b8613d832b06112a4e57e8cbc90db0e8c2f781bb0e1614bc29680891b250e8e5708d590376351c0958d930a5a0c3c396831919e20e8c4368c51070121b61b98d8287470db41b88d8f12e61c2c1d18a9310d9364e56f83a100b5364614682c0951725a447c88e11266258446486b510c62a2c39d4d8f8af6330a6c6c9570e1e23826c5c08501c936264b486b512c135d617d82be9ab32b846a381691aab18dc6b64ae195c20d2c6ac8d7515c20d2c6b881bb1b120e044b98d55069635c46c580110af6252a6c5c62f0baa2b526c4c34b1ae2360e4ca8cc29aeb2b841a581bb0a6604ac18c8c5198a201626abc2e711ed31461d1870a95c30d2c6b88ae106fe0d2c6b889951aea215e008800d10ae0f22570c34b0a66355c02e8ae10c5e295c5e1cc510e592b8602e834b0a66355c296873f17420fdc2b4806107da0d441d6862115c2247c319894f1abe25d439b887f107a25544b38bc312d935be0a28cce9abf1c344aa4ba197421c7c38d89069743243c391896a95c31d3c2cc84e1199e05143964637810235ba0ddcae119e2003c5d086371b0606ea31bc5c90bf636220ddcba115c218dc678800f06e6351c187872d15be14b42b48123053609741318351075a357c4e181bb129e35dc310864112ae25dc4b4896f11c21cdc337870f145d06ee1e0804f037609226afcba11abe351a5d0cae119e22e840074d819b02255a5d0cba11b07174c6ae4ba180ba) (ReplayFast.packedGroup 6 0x1cb43ac8afb1c1e143448f8b05126212344218965057a1d5413b8a929087257c2d881ab0382179402788390912115c4218e2308012c165f98579089a2c146e886a0965f25cc2a18dda8cb31d6471e8e3a83df048c5978cea8353012c70d834512ca377c2b4897f03520a4c1488c48835325fc0258e1b068a0af416181ef0142050c62485310ba619640d449a98a86012c70d8049051e26a46758ca704c6088c2bd857f1a0502be20d841f015d38ee2a18997006638ec3964e3d8a1a0bec053817f166138ee2a180070e52385e2448e169c731cb46ba80a7132d358e27985791ac637da562c4f30af22c142a1852f17e62b1421180071c361a344cb86d302420b0c0db8bdc90631204371453d808e20c429e4d01844606a2645c96f19162432582cb051a0131f62838c7c9bd70a6c6f54e3785360c9271ac263064138ce109831e97d300445f4449f90761f3424f87f29c63004c0584e2f950a37d2585c71b161514964dd85250a4e38b619f821b1b5a1c241924e2b920209ec46a4b21852e2c82714c339038225943aa4e278672070414782bc9abb06d410c824899c70a746ae8ce300193896091853499d70a3c675804e82c31ccc4fe81609c470f2c6af4e2182560a746ae8a05064e1624110800c9373174c14d89b89c3f0a746ae4e1d8d720f443054dfd86de0db46a74d6d8a8e329a562c5d1085637f2034c547158a02b46b6406780ce01a41c649a98c1e2c9c4d44e1b800e1cb2307c321063e048c3074beb8e3e2faa414c5d11051183e10d804e805f00c4017860e9c3326ec6534e178846116a6fbc4ff1bed2a5631083ad152a00ca642c467001505862a484bf0e5a0234642414182c205040364e1581be0f6401c4e13814a12fa112c225038e26ec5c2422584861a142e281bf000e108c1124e1193761cb2704c57f0a5d3806428888081a3034401a44698b76182a231c46308d221744238a74977738242a38bba958b02b470047e58fca21fc1838735040e2b12707c53f120d17de2fb80329c1b25bc4b088f90d5a341a705c7370e66344c3568d5a8eab1d544ba4e098a8e14ba703c42f1905368e091834e9b3336644d944258632109429a4b0f8b8a090c6d18b0f170909b614d832704da04a40074c87853a321a702c441038e26ea701c42b0756198c23d8da09c03151c25f4de7851e04ac6f389b29bfb0f641d54df98a5e14b4091841f009d357609589b317ea0c8429a85471ab2054c2258566931b263402d4b1f9aba2c7a6acc5411ab11afe21486bf0cc537de29f84b89be72fd42a34df1884a0042668c04d19a133b65d88cec9bcf14d42258c711bbb2a841928263044d36c6121834e9b2f171c2e480349abf257c53a8966992f0044094853497870d5c5b547d18ea60a3c11b87d0961f36b410d852908522f0c5fa8b0f06452f7601c803509c500ce322803295cb2b94468870d11ad187e13282610c3d00ce6d88032938b0cfc4e24bcb9abe247a5e1c29b042e0c9a5c1c47d0db12cde2bd857f002100ce3228032959b16cc4b4403380660e8400a8acd12e614cc5c68bc2959b00cc1da8acc8ef71cb41dd877a959b00cc1d08533024625cc3bd872c8fa331c418f452b8e6e14ac53f8d128eab0d7447b452b947a23ca1fbcb8d166e376400840338c8a00ca1f6c1a70e1507e618e86688377320c00c40338fa206ec01981f907da0fdc63a852b0bf50fde1fb8d970e1214ac56643f7862a112441583f7062a14ac6f983270442197c03187551b311f460fc803303761f44584c29b16111f461f6803303761f42587c29d0622016464b43f787ee018a3e8cd970a5637cc19043158a660c5433445fb85362c3a1fbc58d053a04ac60d8d9887db07e46f88033037626cc296852f194e37e4214821b0c860fb410d81291366271c12183f70fa2174c00c43f782522f2c5c143ed9bce0c7a0fcc64312e61cb401981bb0bf637c46fb83ed1bfa2d642998123171a25cc19f804f07820c5419483fb07ee158c14d8759002602d42b4857b0af2003c5ee81d71a9609b40fc8d6900da377233ac95b0e650fb60198675024604a46fb829b002617ec0dd83f707f60fb46d28dfd0ad2162c2be800f043a0c7c1948973067e013c0c183c1016a2f746eecd4b11be040448f88f71bba24c26fec29b1bfa14b429784490246013a6ffc35d11e537f610b831f067e25ca6fbc0331b262d646cb4df1806606ec6f88b35182e37dc14d8223001e37ee09483269bf300cc653833f0e5937de6f880330b96018c6fac29d0e1537ce14e80629be300cc6a3812b1bde018a42cca7f0d5621626f7c5cf196537b614d85cf1b0e078c0074deb842e06a26f4c29b1bc9379e14d80629bcb016402d805718a1344e68988f49ab70d744784b0f84460c9a2fdc03303760a3c2fd8d5b08aa12dc2a38c71161e1d4a2fdc0330376356c22a802918e218e4550812b0bf5356e3228d5a9b0f361c0074de398ea016c6d0c6631bb21b6a6adcd5b006517ee2fd828f078631c43a9831f15423684369459580c216526f0cdc7097535be6e38d4715be335602f86369547376459b8aa2806719140194cbb85860af417f80b0959714cc5c68aca99171ab45594009801220525f9c5790a59241e2818c7c90f721ec5f98906986b021401a4b6b96d6243a5b6cb6d12452fce53f890896b702a425d4b378852)))) (q (q (ReplayFast.packedGroup 6 0x1c6417e82d1143a252c27a871905ee0b444a584f5143a1d4438c874906023654486896111c225dc6dd88c911f22c146454d7f828e1ec456f842f1b2e11342ff4c95838a2592637c1bf18dd143e222853c827f025c174813e85a328744a5890d12c224cc168874912ee1d4454a8ab310fe1f6c28788f905e60a3464a8719069b0d342d1852e8a1f29bc464850f13c50b464b08933124224344a58a1d1b2a238413d832b1ba60b4464a88c914ca1f2c4f08749191625da168c90d11c20cac13d8d95124212344b088a311f21d241a982e705a225dc6bf8c8b10fe22143e7878f0ee22b74612875a9ba71d444a54c958a1e325245ac2e705d622d26d7cdd9189a19a25d7c2ff175d360e53788be9ac70c045d74d5f8e92252a537c28105d629ba5afcb5f10fd340e27c8be109bd312614087f30fb22ab2617c48d1847221c108887c869b1c2c59f8d45057e07041a64b3f8102050c0584b2f86021c620e4c01703912c16195876c960713e426e4ad38e9a251a255c81909552b161ee83d9085e051a54ac96f0d5a25da081c50f0b4e040a549c05f1ba50fee1fd88c894db11643524a1d8c8a21b24d4c95b0d5225aa4aec53f0a0212e2452c5c5158d06660cc8036828f14b40a3853485a3032404982d090ef06dc161486d92e601ec42ac7451291210e5af893090631a6c0de8604904711dc21745f98e5a280c2fc8143058520865c2852f0486051402747f191ae16c446c47eb93761cac3f2c1c112c91b5e02f805d0dad1ec604287f10a6a112c29746bf8b7221da321c4290fd5149e0b1816d020d05666b3815911e9133617282de87f7248449989a111c10fde1ba8e1f00ad0d360a2834c84ab112c29a424f8d021afa0acc2810fe504c62938df2815f0dcc4dc8058812b174421583f6811f04ac5698c8680f7002c4ba406d9092217c3578c9f049e1b92031c15902f5002e31e89550c861d64005863d1796190c4b985490e1e237c63e88c712be1be427f878d1bee02b401984571c761a844b3895d038238a46b18c23197a24c447b887f0fb62ab2005c63d12aa190c3ac8063015e002c4b985430f6202bc463800b11be247c04b89730a86190c31e8063012a2bec4b689670cde257c35685b1115a227c44786210a2601b449883f5091a208c41f8335075e01ec047406d8e362fcc036840b121631dc7008ab2812b18843218973015e25b400588df00c600cc3ac88c71bee247c04b895f0d5a0bb404a890b04f60cac4368ab2812b150c4b3871b12be1ab404a857900da048c2974095918e37dc48f80970a86259c337871b12be1ab42d888ad113e223c289893107ea1234411883f066a0ebc047872d1056122422d840b18ee213c3ca8847012a13346af408f891a1c6c467885916862084127827d04fe29b203dc335091a0bb44b3871b12be1ab4456888f0ad215d4296840b18ee213c42a88190f9e211c5f38771026e023c6af8255144901b63378bf30af213cc205852f18ee04a4426806d10b620c42d640639bb6257c321896d0d5a002c46f80af12e61f9433689970d1a01ec42184ff0f1a37dc5c480a307f60edc4f48063026215a4559873912160d442fd48439262265c099866d118e22b444f888f0c42144c48f83f51047025c2d8848d107e0ec435688431046211442d846b144a1b9412782730ef238743c1484385da025c40b87cd134230f429e407b8c8e237c2bc8e1912160cac03d47e592e6150c4af864312da002c0198e170c8e1cb4194882b00f51ec627f878d1bee19665c48d4684ab095460044818436321a230c261034207a221fc12b00b5084638f8b3e815f2524321896d0422259c337895f12b618f401e800b12e618842a1850d02622acc65e890b06a21d5461782f5052a10fc18f882b09121ca4019845b015e100221fc71b040e00ac01389cd03f6213c0e58847112104c63108130873307640fd4211801625cc321895f12da237c21f84610eb101ee35685b111be227c447890b0e3e0d5c13d8ab310fe21f43e788470f1e1f8c512806f0732360c183807b0322094c3b387bb0f86074c1088a9e88c3143439485430d5a16c40198e171bee20ac48f890b0e3e09ec559887f108e1e3c037848d07962294498443f8c861d64321896d12be1ab401e89730c42150c286843f0cda265c346846112162acc098c87f110220f4423885f026111860bf8123194e05542bd857f0136353c1108325053614cc2158058887f25cc2a1872c83eb108c41541a981521e32098c6e3090218842d886ad152a2872034c71f06ae0cac13d87e48017190c3ac86430a261884150896d0cb2231c034800b05de25cc6d789670cde1c6c4af86ad0b6204c419e890b156621fc43e883d109a179432481ab0816371c6c8413183522592005c9670cde1c6c4af86ad0b6223dc3aa82eb197a21fc43e8881110a20f4423884d10be1dc42f185e51abe2c3432486e3087e04c423081b1001620143d841a98c8618f44b9872d15f625b44b3866f0c4207040fa8843009e1674226852c80d319644af864312da1ab42d889730c421d642a18e3b009601244d48e1b00d2242c3368ab310fe20f454a85e5158a06ac0d446598c7a190c01e82fb12be25b435685b112e6188432c89670cde2cbc549833d12162acc43f8881107a211c42f8b02952725b44b3866f0e3600f417d895f0b62) (q (ReplayFast.packedGroup 6 0x3043f08943136a24642dc85b112960594150894d128218ec032894492331d2c4a547e181821f844958919091a1c444828569143a308c4b14a1d8e8625823f0c901143a24544da87e082cb144401e864508e216640b78165139d1f86388894d128e1ab43f04bc385da22da5dfc7431241287650e874b121928760608a1d0ad21d1c3a58bab8e2224cc6178976943b1d2c490445388a601c2410c711012e2a1465a82b281f71c4465640c181f600c44af8a1d054203042a18bab0b6216e44aa896703ee2e145798820975703ec0608031121624c448f848d0e22257c3a7896d0e8a25d410886ad16e321f45594b678a8a300a5afc7110ef21df43ae87af012606cc15941af8cf606bc4e94a8b9aa22a2a595c71f1891215e342885695c31c7463f413f84f204fa522c29d148926a62a489a8925b05c449648cf8e36233a555c68d1c5917be2e885ee950b1c445df48ab8dba22aa418c29f10610b3616780cb01920b3224fc70f093d07be0f7804e8a571cbc2954a658256338a32dcd530cb5295e6ca8dd494770f4451d423598b608d2096c71f025904fe388813e80db188c0364a55851a33b2522c7091bd128261478ddc935337145dc4953891a3032496c05d19f124a61478bee839b16f40e648e78e2229923e8c04d0fa122f625b8d6e91670a6c6c341a98a0606a2057c6cd015d22ae30489a890cf0a444334831848e3482357c4591a2918362e48cf689530c0c5e144398b9220c21cac43919090c4e2e18aaa85af0c4c45942d18742315a14fc247115509263b08779130e07343ae41f78d0a2dc20e6c6af039a18320e7c6af185a18320a3c35f0d761ce207dc031129103064b98031943a0b443a680c1039e28741688ddb00621d34060874d09f2137c26e8719028e0f64223829f06962d9c17b80fb17c207dc0f9852f13761cac3938d5d04922f743308764853f17143428bab0e16021c16b819d053d030650e80c1072a03042548ddb128e22f448088bb9176250a45ec2d100620bcc14687eb0a5e14b459f8423000e0afa45dc9270d5a2d7a060c4a905a200c46ed8a1d11760304032c947120235ec34285c50bfe18040d583b9075a22f45cc870b052e019245ec9151aa62acc43f892710321f3c46a8711141222dc1958a9e917712a46ed8943128e250457289010d5a16c448a88d50fc31c7c70747c98b8a1a141128600895336ec4a640c18602291a018ca1d00620304160c301148903060188a1d1c460302096c35715661f2457040c1943a00c41ca82d10e9a2404168874d006236ec6ed894d1ac637da018c0c1006204b42978d0316e602146cb870b05ae0932096c03101820b443a6812d05822404168874d124e376c168874d0952251c6dd891501821f844a185b912891f865d083571afa21f443f87e11285229e43e88898e2208423f0c84d0fc62e843f086f90e22236c297852d0216102c1848c190d7d1f862468ba11c561e3a254cdbb158a0b42160c2f30a5e2cfc0e28d90825b0b443a6890105a21d344938dbb1bb60b443a680310182287409681c505fa0b041d4c7291656001a160c2c5167e14ba096cba1178625346be887f0fb622644ad894311aa1c4425488bf0b72218c4794031818204b4018852f0a5a2cfc68182f3051a364438581b707521752018c12d018200c4179828d0a5e14b43858b3f075217540cf82c080630b443a68031120105664a9870d02b100c66ed8dbb17420b444a7888912b61d346a98ab310fe22043ed89471132249c4a0894310be188c035884700de00c4311870d107a1f84412848d07a20f3c3c78281050e0a2445b88f30ebe11ac337806d130d226648888bb14de239a444c959126a248c48788cb16da23ec38682810fbe29ba096c0c105a2376c096852f0a5a22240248ccf16e504b66dd82d10e9a2b944a780c11742376c4a6895b09520bdc297852d14ae22240248ccf025a05a416e8277120237cc4a64889837a1cb40a28346895325345738df3120106f622686a0818328740de80c1072b0bfc52340c1837a0b44393872b1376287406081c70c021c244a840c1837a0b446ed8dbb143a03040e7c4f913c50306395854f0a6e1d3456281cf1202256c6a98947018224520e7c2f3051a1c2c15f8a85016103065d08bc3156621fc43e87db108e21345af892b1112229c44c8a55125a23a445e8929193e01bc3378c7705020bac0e782cf018202f40e884a908ca0e544c44b5f956621fc3ed8d8311d92b163a6894c837b385c56282d10e4e26ec3a68ddb1b7628745af8d7f037a385627c84df1c2a13725afcba1129a256c480894d11aa2454388827b038618042d78b5e9c470be45234e179b760b443a68ac51bb6287417b871909f224045d08915129a256c46a8ae5129e383e13d8b5f95662d7c4934ac585a21d346ed8dbb143a2b146b18301148a25344808df792b62b944a78ae7174237ce559887f0f1e377e48a848d124d2b166dd82d10e4e26ec29b874d1742376c50e8ac51bbe070c6bfc6010b8e13e426f84dd07ba35fa6efc915038618042d78ddf0e222352562c2d10a9a14dc3a68dbb1742376c4a78ae51bbe37cc26f8ac509b937ce6dd8ddb17420b443a6894f15ca13e46efcae71aa6240448a8bc3124e12343f9878b10fa20546be84ad1196025c4714ddb8e960b426ddc74305a32874168894b09ea) (ReplayFast.packedGroup 6 0xce45858dfe8fa3233447988f1116e2c2c4fe8a908e7f137426f87b108e614d2351c1650e2a13e435146d58a9e26ec50181c30c011a8e31d870b053a0a6c56a8a3f113a0c0405986930b12061407184e1073e17fc50187290e4e319a349c4dd09be0e945f085348d23097c1014635848e0d3a047c75702ca18d434887090ba2174c27c889d02561a4c643808f064208842c483808d271cac415842319051a4638584f9088918d614a8ad505ee21ac2e986350daa04ac06f836f140a287c16f4635806a00dc16f4525860228a2222c29b053a22742158445132e1c9c5fd4445812a1494553433b8b8a2a8c0fe853285b711146d6421d951a1cd20fec123180506ee0e2895082cb24644da875702ca01940fe82da82cb1d5c10e81bb0c6a175403282db067a0a3c17e8951057e07044dd8a091bf2059459f433992b61ce210ec9190376019410e8743122d087603282db0c6a17442e9875703df0a3c19e81ef09022c9c01b805900ae00d464841fd867a219a0f7c9bb08821a2c0f741bb8376019416d8b0f0c6a087431c85c900ca0b6c38a833b02560a3c4a882fd0672379c2c5858d0e7e0034193825904c207f210ec6350b92087403282db03762c3c38a833b038e0194147812b1bce28242c682bb01162ebc074463580ca2ae416d437180960124351421d80ca0b6c0dd8b0f051e0bcc1b88cb1140e08742e385c91b2e370409587d1111a0c9a10ecad500c906ee03282db0e2a0a3c5978b610c6a2e6c5d586910376172419d812b043a2fd434981c719a20ce46788db31b310cee2e485c7003108761478de70256225c50482b9011506ee1478bbf0376005c0df89d100962ec419d812319d62a8410e838100be10bc6b841bb977e06ec5744bbf8092071c4e84ae998e2013c0918a088d230b6c5b08ae900c906ee34881ba97572ebc16d41bb8bfe11240dd4b9b80ca0bcc574c1c518e61a441e18ae896c3019416d87150ead06ee1de845503752cbe16d8065161f0a3c41a4a6d8c760bf46364715851e0cf43a18a4114da26f4393854d0a9e26ec7028cbb18e604ac64387151396084c6d58606937b0cf42208a030d321a6c0918ceb139624a410e89bd070129b6520833d051e0bcc31d8c6f057a38145018123125129062e286851c0a26de30280330c011116294832285b7249c4a18a6d00ca0b6c4a5874b0e8626dc4b8844512b526de3a1874b1156111634285c50e8618e40fb85ff07720f0c587882b1c210b6e222887f14da26dc03287850e6a0d7447683511ac60bdc16d81dd052a0b745908ad5188220d46cb8d490c232fd4113435986b209c41c642db852a0b6a222c8d5136a211c4128915091a29b403287110f0a11141e785bb0c221e3c0e5827911da2a1c5208ada888b253403287db088a23b413c8aad1627291c45f44459136222c3c28711103212342eb8cb715aa22fc32d85af13421e3c222827d04fe0012234c3cf08d129062738a411aa529b646a8941124e250c5368915123226d44a58ae500ca253435687850c8a2c4c43f87331afa15a41a8835d11da0a5417b871905ba144462083210e5614ba589c6451136222c3c285b1091a1e54423878f17ce01bc512827f04f20f3c0e5875d11da1dd417b8a8700361c6405c84e70a2222fc04b82ed01ed2a1e14a8a7c94db24644a342cd84f20d7417382cc922f245c0578cc306ea0fda057c0af053a04ac60d43f7825217ec02e858d12560fda523c511132b1914597492b8856325a057c6cd044202bc2e8891d885619aa48bc58b186610a436589950a6a3344536831b0ccd236e6688a6c8c7f18fc523424f8852389412748d380ba04a4297853508962cec6688567064a054453288d3085e005c11348d38856088c02b48d18a1628fa3f8c7f11177142c4f948958dd219e41f447f18e9a23823e4c71f05022c4a2bec1c50c7a180c6378c6d077235e2060c1c518de03020acc5f30e150306102820104b607a2032c065129101a62e28b9a80cb250c06085b90b6201a40ac89b500ca1d5c4a086390f922512032c03111c623843f888db0c720594032415982b21d2c2be47eb851a31b22bec5b112ae18d42dc85af17ba2fb20acc74b11c103064a18901006201a42be8919136a165457880c10fd6234c50381590ead1fae48c89b50062165457889470ad20bdc46a8be3140e072c05c894d06ae221c650887f1282209451f84e716c105660b78595199a11d40b287eb188214ca060c069006215f448c89b511aa15a444a81590182253244ac2fd0062165431c81c518de07a40fe8c5504ea0af4120870917d905664b8871f1c16056443e482195062a1c537457d806215a403488d1177e1654491888710fe24843a58af10afa245c41082f3051a32dc50381c5191920863ed8baf113115f62ca8af1123a248c1ab8569194215f40e58be28afb248c48e80c182ca22ea034c7e1018224ac2be89750016242c13d891f12621234388895f0ad20cac5d585af0b6216e44aa896712e6150c3428095112a16742cf8069080e20643e7803d1042231a5d5cc2312e90b8617a82e0925725243f0c0c10fc224ac50e874d12c215a42be89210e0615fc2858977110e21fc3e785a117560cac47388c9196e0c046734bdd8cfa25a25d5c5b112ad24ae3f0892b143b1d34486492b8fc21d3406087e10afa15a45d589208fc3))) (q (q (ReplayFast.packedGroup 6 0x379469d83ab0896159c377861f044d1c56018800900761c541f38b028e2b153438a85cb1552161a38ac54d05b61c2c554829b1a7618c4134403b936614bc01d85878b9a173c574403b8e162b5414d8d3b1b1d0026018833b00121c242e685cf00b604ac70f89b317ea26ea004c33b02ca00c41ef80091c3e00ec664898c8013161c29b80310676018402f862f14a21b1c3538af9039608fc1ef81650a9e060c287803b0e1614d46a58277053a0a3c4e7898d15ca354c1d68715124624d447d88cb150222d406280088e2b251438d88ed0b5722d42d54587867600c4317823f0a59049e70f8587182e00440078039024d0cee19d875684d3186c30b82690db11b5e31881df0c35049e69c81268dab1b24661469396ea25322d5c35d0439149e30c81e3034237ec2a5433b82ca00c4318833b0b9a173c2e583fb0a9a36e4223c071155200e4011840287f726cc2968d930072008c2238402867700c4318833b0e160b6c52283db07f6186c0ef8c9685b7153441589bb0a9e265c10d82da867700c43188527067514a638c83f304050cee385852d0a5e0cec52245278e1638644e3868d0e59143e17b8b3c87f726ec1d285290c2e271436c43d7932e2a9a19dc3a5025209b630d8c8f0c2d05960b28756847f11dc239861682cb00c4313816483fb291438541658b861b540b2852f0246280c2ff8a8d1b2505963428b851b3a17fa018c0310e9205920dcc8b51785069617b891681d301342a08ca68063059407484f50ea227cc0b280e90af200c43a684f509be33640dc892111c20f741ec81fd0ac638bc01c829b0e16069c0d28d4d199a08fc1b686d6847f0a6c136831f064e08fc6d141fd817222dc5b080191b8223e4710829d0256034c53282e704f20d4453a82cf06521f643e680fb119106e62bc8cd909ea2a3450283d91c2a1a4c495803881d3059407487e10fe103a60b2875101d105062dc864a81d303a445d816481d305943a681b901d20d44289814103d324cc490889312ee22c447c88e111920cec43184e9066a0ccc3ec881707f6143c52b41418a1600f41808527070201840f440e9837203a40b2874d11f224845728977126612340a0894f1aa2238452581d784f22bf20a0c1b903ae05943a6892111f225dc499848d028215a4706887f104a309c464414182ca075c3a68e1f028208840dc88f912660f5c1948b09063e006413b897f0a6e23241fd8aaf155907a62858645007a0c045fc85ab021105060b281d70e9a06e428581e90ac6308c661857b090e387c0fe801905361c54190831f0282085c6ac85ac8e2b0ca44bb83d791f20cee1ae8bee83fb121c1eb8df11b6d07a60b281d70e9a306c661857b0852387c0f48019161217ec60c8c7483d310a40b2857b0e9a03a41eb85d112fe20a429b8d59075a36b43368ae512c2255c4b783fb0b62207456b41d782ca142c4ca41b982ca142c51540e983d205943a686390a1628ac0fe805d01d20cec0dc829d0256022c38a8a74837306e42e385c900b106e602e8061162a01640eb81b911652c561dc8b0f1ab237e42b48bbf12ed0dc62468c26867708841b8833b0c1b28cc02c433b8b8a10ac1dc8e0316ce0cea1b8c29b0c1a26e20fec1650a1628ac0f4874d0c7207f46118cc30af6387c6248c2f186606e41b886350c062c541e18deb009d31262e385c900b530ce5758c2e8c6b0dc431a4c2f931a0ee402d4c238e9a15fc0948e1f01ce05cc2d38e0883fb306c661857b03f9306e2bf858694670a7451941fd885207f42a28bab1ab107a665b863902ca142c01e83010e9a07a402e81090b42387c0758d6883d334b40f481b9162a31541024c19824618d2606c05d00c209946478327063e07fc0918db097df24cc49088e117bb04fc4644bbf91f20d745454bab8b8a086c601866897372c3c2ff844d009d03ee13c80fa83fb25fc4d985c51bc607f42984b939ab2329a5b0c29510d622dc00c812b1c3e14d42148db4965f256c39a4b0f8c0609142ff4a4b92b6292a4cec1291c1124ae14e88348b0f0fdc0948e1f0bf6015a1fbc05d00be24aa0b2c165011e161c01884f91b4a137c1ee87430e8e0fdc66683731c3e2a6436bc52501c50fde02f899d06ea0fdc36b4ae9807200d42724aa391c223e413c88e111f22324550c2e915212a362e48cb294eb38d41924a0589be137406983d91b2e32cc44e4a01913a038c50048b785362e4a047c919011d1a4e26e84df0d260f7445b408f940a023c018856902ca13e44f98ae70a4a25345148a6b90fe1f3c531c901122a22fc46a832b11cd28a66eb8a631b961ce240fc81f1a59281654c816493fb089c19148b797c21a8e29a8cd30a5d023e3ab808f02ca1a8c71784f9011e1a8c0b288b7145627f42b4858901c613841e5894d067221fc4238941128601bc4a349fd89be1a4c5f080e30a6a14bc02f8cd293a319b43948cdc922f0a541b68cc691e7366c53a48b78a4a059244bc72d08b620aa3e8c2e714d51a8e3e886a312291f4627c81648e7f070c3034715829e02da351c165011e1a8c2e385c9113a04ac39f85850b1200342b487090e2a18ec51f82e505ee0c0444b8c8318a61f4244bc9bb0e56084c64347d18256320c3968adf0682181c05b81ab011602e44a6833910fe1f44476888d84f223523e8c8970fa10ce619c888d1ab5225e3ed8d10911b) (ReplayFast.packedGroup 6 0x23fc47e8d6511ca309c45c40298d9219aa008c031001200442c683750d8a1d243a18def02520dd42c6805d03420a3c297830f19a227f2008c0090e8e00c431780090022162c0198031007200a400a829d0256003453a86d106e602bc519874304b20984127861d05fa14a201cc5cf0536003c6c286d10a4d00a600480110b1600c4014873d0a9500a6368805900470f6c4344011806600240188023005218bc0084029806200240118013025626cc00685350852106c3a1856680470dcc67a4011806200442e78009001e1b3c52840118066002401880110b9a172c2e180390046016c1fd8029080611440384011806e05942238cf50021059636783e30c2d00ce3a480098062002401985cd0b9e172c0b2812902e207a20b2c2a903fa05943a580310c5a00cc004825f0b0a0bfc006836d03cd097e2cc847908fa1c520fec2a902ca1d2c018862d0066172c2e785cd0e12002417f812b03fa0184361859514ea093c15c861d143e097a15cc4db09ae022c15c8718849f093c59d8e0685531d440b2c0310c5e059212ac7db0fa107f61c081a082cb00c400481fd04aa11e40b24255806200cc2e585cf0b9a1c24004825500c211f402d812b03421c541c0425584aa287c2a7861c84ab09542a5861d00b2097e1308a3284ab2e0c132860c83fb00c400480330b3e166c2bd85c30b96173c2e687090a161c643a681fd0c2600e42a5812b190629d421782fd049d07f620383ff00460d2c64141e980ba015c14e81a082cb0f842cc4033801200c4019862d0e96040c0b2801705362644007857f025205c459485fb15722cec1278a7683cb0d7447c41658062002401981650e9615fc4a541658c5a040c2238165006e00340938a3282cb18b408180150ea20792081c47908fa185a019c0311bde00c40818df5006600240f4812902e2015c0fe862f02c907f616d8a1082cb040c01981e9006237d40b2805683d300c40048df50b0e1d340f24103806237bc018862f020507962cc8d3b04d9040e081894a834318441934103806200cc004857f04da111c0d081030d9208843358a33085600e20d0c57f166e003401b4103806200242bf803318a20694081412784c2099430c410380122ae42bc85130b3a1c6418081e480670024018847908fa00663188616801300c401985cb00121d342e785cd0206068400c410380121d3401880330b9e173402f806100b604ac70f89b30a6a0e0423b84730c62187416c85a30e3100ce00487510de200ca01dc3e719b100ce018803b001207a43a681030c4e1a74019833b03f9040e004874d006200ec55c805f0a262be411f852d0a6a04ac58c812703c203ac08142138a16101c0f6871883e320f42f582a90f1d07a621486c70c863564296403b80761d4400440b584361a0c332403b806218bc0188009016a00ec28587190e9a0bf414d81db18121b6412f8a270a9e07c460641279a76336205ac0310c6200ec004803104d22ae40d08d3b00721af41d28545192e14d405a805d088e00243a68d5904262ae42898127063e0a546a58103820607964bb88f906ba07a2081c3010205049e02e82d70e1503a61f585ac80771bc401881270c4e00243a680e9172600ec0f289b30902003414f8c1683cb1b5441b842b1065049e004874d006203a45c9803b088e387c09380370d1210ac00886c9106500ee1fb8df500ad0026018803b0e9600242e785cb05fe04ac4d981a10a6a3344030841b03c90686095825513650026018803b0c5a06844c8800900be0d3a004c031007618b40d0829b0e96002431f8446861f2cec297424f80962ce20d0c031007618b40d086c1047e185c29a83e3087d068601d874b001200c4316844702da04a40d08d7706a22ae431f830f0a6a09dc14e8057074a185c4f786a71242093c4bb8d950e6a24cc4a0887f091a2b343c7424f8c5a1bb42ff41a18e9600c4316824f00620684223456799a207962b3822702a6321a01dc03b03ca00c42e785cd00b604ac29a847308ee018402f8009070218bc38ac1e10c391bc614d861f938600c2212c5b30d56096a0f2c009084a00c401d806100be0e040f2861e8d03085c1924425801200ec6fa870b084a016a12ac255155100ee01d87568c7f2ae446945878c5e00c20d0c1290341111e1368a1f139218620d0c031157214bc29a8b3b089610ac2b3803702a20a7453a8a64807700c431780310342170c2e585cf0b9a00ec2a68029088d068600480311bde06822a7c26b0db1096e38d825a87af1aac38d866f0b66096e3248e01159d06866fa8631006e1c2c35e83190a9e14d41eb83a504d1002601880090c5a1d2c70f81a10b0e29346f7825a834300243a58e1f006218b417f81a100be01841a7c6c114a10bfe2e685cf003106863a58e1f006218b412d829b1322003c0948bf506420c9c0cd81a105fe054c29742ff869e2f8c31f82ff01ce061c0b9463f8c7e2bba12dc74b1c3e00c43168681006e1af438a83a5192e14d436181230c32159c12d845908a21bc201bc0370072186a35ec52d0a5e04a413683a500711a0670f81270d7a1a0441b812313d91c563a58cd1006218b430d86170d86323c113812915722cec191461f8c5e2be219dc3e3131505961ed8268807700c42e685cf0b9618c41fd400980620594004803b0e2a387c46d8cc90b0e0cec59a8cb319a2)) (q (ReplayFast.packedGroup 6 0x9e4688400d89de1d0c3a686450e320b0417b81ed001a0f143228c6315ea1c9c39f400d89de191438c82f713c60b043a687430e96003463184bd177234fc2ad8af5011a2e24009801500fe020c6e488030e160f2c67e85690baa2aac06e400d8c8a0b0427789e30e320bdc3a1874d0e960edc1e0800d13b2200c1e583dd0ad200942cb837d02d604344a782b717420854439895b10fe211c4a1860b128e188c4a04215875a25c44ac896311c625ac5fe862311563222086c9d907ba1d0c401874d079600942cb805d0db605ac1be83c119fa0edc277810d011a085415bc82b056e0c8210ac8030ad227641e580dc821b12ec2f789a6804b15a41e0874d0e8613bc5d984710b1202345c48b59004a03764a68a2910fe211c086871f0952250c06e88d7157e2372086c909120601bc48240dd8d3a28a443f87cf15ce1a42012c4451056183c53a8380801b13bc322871905ee278c160800d176615245ce816f1a19003632282c109de278c38c82f7076e0b943a586d518d60fbc00680490aba2b8c6558c1f1b82343402e82751a4a0092043cab31b961cd2012c55d0e5a1c2c2e98afa801b0f0436a8c6b19fa0f2c6a08be1076e1d0c027802519560374043800d042a1cac53a837a804b2f8405c87430e9a13bc44e802509761cac3938b630d02253c4a6895b0219085663583cb1a8202e43a1874d002632ac06e8087001a1c9c5fa870b129a16bc2ea82150d4e043635187db10fe0432351cae70d86344447888ef0c461a8a36ac0b90e861d34277856902de3434071859709760184395838115862534514887f0d8b1f6c360c8d50d8223b2361cd1311ba1f4447a46c186ba1f4235ec71b0e3a24e2340c29b0d011a8e086887f0fb6211c3058d5b11b21f44478410d9566043234ec8cb1186230446288b909522afa348c2ed065625042c8c70f055d11c65d98549171d07b662e89df15a201fc06e8bb30b2e11c423e81ed0b211a0e33c8c9a856f0a7415b422f93a61b94652822f0791193e4a38943126e26b443c894c8b8317043f945f78b9618c40b2423f847e10ba2d9c16f0829167e21289728b330f6c1dc8402884b013c5018a3087571c241d5441585ae1662206c96d12be268c4b34339891e123449242d58b8618a42ff42cf806215e44c74235929a077e3a6897683470a3c15f8c73015a0914027400f83461c2457c86190d92194c5c6800e821b154c480407b8ad20b5c0ef807b021a25d447b833910fe209432185790af62ef4498891f091a309c463850d007a167c5fc410d83be15a416b851312f2223c44f88ad12ce25d447b896d0eaa25544af86a90e3619bc19c88f31a162164212887d110207441398465072e1f8c426885f139a1b8c21b841510161f143b5804717e204341978afe83bf25b44b981df05aa0b5c5d085c3046a18242b4888f113e247c4b3897511ee1d54485887b050221fc3ed87590b4216742bc857b0afe24c46a78aad0496231c20682cf0e22237c2bec2fb0af90b3e24687db05021f245b285c1059d10361728ce6859f305416780c90ece0c3e3dd81d485ab077c2e182350ad20b5c18187590b3615e42bd857f137a223c44f88ad123e259c4ba88f70eaa24c46a788df14fe1c6c355848d04961c446ab827910fe21f4442878f043a2d943e787db109a1dc42e08c2516ba1f441ad80c90ece1d7c3b187c3130e1df45f88671081a0c3a11ac2d70a921d642ce8d3d13520f1c6a385f702460d3a0efc96d12e6193c5e5856905ae190c2bc857b0afe255411a81df05a90bae1f481b10f66204a0efc621123e259c4ba88f71262353c2d9866f14fe1c6c355848d03be21fc43e87f3104a213413c8c270c96237c463820705f600f46608c78846b255432786430af22f2c2b482d7111e227c48f896712ea23dc49885b30cde29fc38d864d091a216443f887d18561fcc1d78273107a08d216acba10c12223c44f891f12ce25d447b8755121616cc337887b0d560a043e4887f10fa12343ed884d1262192c105820d09221edc0ea8a5d05aa0bac05c89f9118d193e327897305ae26a42ce87588c9f190c4b9857f0af614fc16b8d3d0b3a2d646a3878d19060edc1e08a4510561b4c396823b048a0c7c6f68da88c9b16cc3378a2f14fd190e16b87588c7f0bac463462d838e180230bc62b17d9184e13d88e68c230fa43714235846a0a0c672460d924e23b44a288bf12820a043918a6f0e1a16cc3ef45eb8f46134a2c6c1290d45162e0e283a912c908de11b82268b0b09cc33986e4827701ac50586e50dc604ec5ff456783c233ba294c5cf03b62be2293c1c50c0d135e0e082c2865b24041a988ec80cf019c5ff8761065a0e22240c32d0ec10b6616c890088f318cc15c4447853e345a21fc63d15790b5e16b8998880f18a42e18b0e87ff170c385430f861e193a1fdce1b000e345a1f5c9690b66255a1f3c3db07550f8e579872c87bf17342e7805885af1d1416b434f9406013c39682430c010cee17d8c6c861f1bec32642ff8b9a173c02b42db92de25a463b895685b32bb447642d7842625ca15bc29b056d0ae60ef861c85530e9443442618b9a1c2a0a4c1830292347212fc5c519fd096640f8c8f0d21093e284899484271d244da41fd85fa389a0f3c6c918bd05960f082f7015f32fc580407195f20f7c2438212807308fc1d2826c8067) (ReplayFast.packedGroup 6 0x2fcc4988bcb0e22237c3a289750df2259447b8aad0afa231a477c55f049a1c4446f8973179618b42ac88eb8786386a316c3ad0c5a12ae2af8711049a237c4b983431796071c34d804d11b61d144ba88e512ce1aac38485c90b8e346470d82c31b82027429b85a30b36023455984df10fe0fd4255462d8abe1c4412688df12e618b45e548e78ab218b631e862c91cb157c126871111be25cc5e585c50d0a18f45f6424d849a35cc3a6855f0e1a2504126c24d1b2a157c388874d11a9238e1808ba4849b093417e88d1129517ae2e182fd038a185c1028241038a303a126c5eb05fa09322f5c63b0b162ebc46e874d00fe236c6a988e30e5e095436e86f30a9624042f587db079621fc6be8ab30d4e27fa471c74d124d17ae37b88bf0a9623b43ee80c50bd523763a687431299236e46b88d992da2b4c4b748d79196374c4b948d385220a4c02b48cb8e96230e3a78948918314dc28e48b98dea1bcc33982090c950bc605382f1057d1906320872c81430a4c05082c28c5b1a6c316455f8abe247a060c63b018228fc1fc86028abf157c49048b38c4e2e6a455c6f504b50a7614e80568f4317ac3d045f58bea12fa12fc50504bd0aae3868c3d0562310c155827f066a266a433c63305ee1c64285875690b316c42db81d48347017c0d14807851e0c921e4c66508ee19a20ebc1d71479099e02f8266854b264c691406b8b620ebc1d88021108e123c38e8a250d5a01bc3c7802f0e66064c43e88810fce213442f8bd90a3601ac03c84650ec61f0440384170cde21644e68a3904550a8e0c986230b621c3429c853b045e1df44cd82b50bd20f2415282a2845f188c0d7867b045d193e13f828911aa01fc48042a383260f2413c82a3039e074a2afc74d122902f617e89f4804b00442af807f11aa193c008855f0e8614dc48a8711113624dc4d6894d091e149445f82ed012e22ac43f888510321f3c3ed8771095a139c51588ed004a09e41ae8867182a02f43c78c250eb6072c2d789db128522ae008855f0e961d0c327887b929a251c49b89ad0982296451588ed06ba1cd435386930d5a2ea44a1464f8022157c3a1874b00fe14dc0f68a47129a235448a8a61060624dc493887b117e0a544d0881513c2193c62c85f70d250e06192831f02d20e0244ec6ad18b121ee3888a611136222c49b89ad11da251c493894d01ba09e417386d510f20d745708a3d019603240ca87cb10fa2d743f38bd90a3604641cd8b1690f309e41ae89e10fae1e2c39a8c4f0b5e1a9c35681cb1812250a43ac9f514c121a6280882109762df4051c0a300ad219e13c8aa08447088c71b42599a5a017412c4837878a10fa419c5cd07ca20a626e858109b7138426d84dc90431544695481f8c0217fc0e383c7009d16962d2872c903b040c136405b8c322be436c40598e120a441498de480af015c02d80590df5202e4ba88c7127623dc48589310ad61254588886e823b047429948098ad624f23f8c2f116951f86056804e8e8f072c10e4561815612462818bc8872730dc4ee8c3886771d7c2488393095d00de17d803d0c7a071419d8c6f0182294c14983b9006d0de647d8c5911d107f617e880883770de437d415988ae12e203fc33d051e05643a3807e834701841c0407f83761fc41a881a303de05643a587430e9a291c147833d10162cfc03f8a7503fa15841c08b2916e51586523874d0e861d2c0ac81ef034606ec3f88351101601fc0fe82f313e907f6304892703fa275c0e587e08347068c14781590e1607bc009874d148e0cf4006880b167e028419285611412172c4a14561809a08ec2b0844090170a3c19e8c4a83471d34493874d0e8607bc0ac8a47067a1fc41a881a3129907be0ac801500261d0c004878d1366320c70981ef16b11fc60ac828f067a272c0408c4a834729840d1828f0e8f029462541a39aa607b449b88bf128630dc43f882509a22a0c05c8d3111d905663a58a47051e0cf43a384410346056417e82bf01622cfc57d83250cae1c2a3f0ca61129a251c650894083fb29840f68d53117e23b4588864e82b305643a384410d361a1419e828f0346291c59f89b11411056614787470882056461441a383fa1d1c220828f067a14140d1804f015a312a0d1c4571772068a3e2c0ad132d1ede2828bb88f6712e425d84570da51d1e523828f067a1d1c0fe8af48e8f1d1c0588c4a8f1b1524004474782a2312a39fc28f067a1cfa0ddc28f067a06ea39fc87518f1068e147833d05fa219c6e882bf03460294056868b125204bc02e8169044e31e239ec721178d1c8e31585c30c351c564cb872c8df71b0c6a746f18f461342361c6c317d11b6e61c856b168d1b562b58c0a8d871d3466146b789fe154c5bf45bf8092086c6874497892e16fc3f946a39ba61d5a22ac4bd08aa2b8a34ec0b90ad20372348c4f313f5009e013802b03f5136e26d816f04d9190622a82c3176212dc2b0460f91f624d449188cb121e13a441045d585ee28fa2c4c4110d6e1922240c5010f190cbe19784808a9723b445f8a6f12010bfe2e782ff07be016c2a544d99a4614bc29984d908ea16ca254c751123111c658d8aac888b123448a43398ad6133a15bc2d716d907b60f68339122109565b584a91b9508561ae88ea83db0ce4489416b8c82278a086cbf5198a0c8206eca3d06ba095443f402591da))))) (q (q (q (ReplayFast.packedGroup 6 0x31c0478089002a01640428255158a0bf44fa8ab70b5e08fc130887f104a1f6c2978569006622646ef860c8553098443e87e312022bfc476426194f22512042c2d700120bcc13080850c6213644f1426185ae281c4eb8cf1145902263a680c701d600c416b8009056e14cc2968089010a1c2c154826085b30bdc55d42a985ae18bc4ea82a915e21c5c54b42618b5e15a43a580eb00620b5c004818313aa2b9c0058261124e14ac43f84450f1d0ade3a682d701d60024063801500620adc411842f08e618c430e81e101d600c416b80090c6218740e582d8856f11341f1408f8e9a031c075803105ae00242e18b99156e1c2c04485330a5e023c5ac804b1165098615b860e847f002c4b88909125e231447a8d671655031e0758031047e098417f80eb0062189c0638b8d0a5a040c3a6841484c31d2c11f826115f61cb40a2853285ff17342e7805684c308fc075803105ae002456582ff04c2015a17fc23f05ae03ac0048acb0c3d0aa616b85950a59090e17e897c847f1d2c16b80eb0062090c01c841f00ae08fc396800915e601644e1424381d6161a11fc74b01d600c416b844d0c5e00e601c82a905fe08fa01cc4770db2208c02e83df007107be0a7824305760d1a075c0eb0f6e22f45aa40eb8a0a2ecc0f785490972351c5c4874d025604a409180ea83070ce416b8ba10022141419c82d71aee2e843c6807f0e9a004425c8bb31a8e048c0958129171203ae0c1800d139e28ac0754339879a1d0c19c8968879b1af44b58721127d0e566458960837322d40dc88cc86731c8449e424d8d961b3437d40bd8c760b0405e8199802e00544fa84f907b20bdc26e84e102de280205ec4c1017a29642ea40bd8c761d34006874b018e00c449b89ad049a072c16080bd11da235413c82d9067237d43a18199129a07dc4ad85aa85b323b446a8279116a298c4fb82d8849b00343a580c7006218ec160874d0016093454c80bd15ce251c4808a6311aa245449b88ed0f96123c392887911b9093612685c900ae0e5419cc00d0e9a1d0c06385af00fe00c400588d50f0a245449b894d11da0ce424781d6872b037c54343398e9a2534063800d0e9600c42e4856910f62dcc70a887f01721b12126cdf5151a015a118c1db13b5031e2e183e1018e27fa106c4110461036e1b189a48117022c02b408f811e14cc2978475085e1734560403581b600d2063c4f90c5e0f845d1847d09b5029e147833d18520c9404081430e7d0286233820f0f86201402a85710729002e46d86dd049a002c321407d8dba1d62005c55f0e22093446f89731796002c485807d0142071c2f985590881028646d86dd0abe1c4412688df12e62f2c3a288e500fa170c2b18d190b8e1724005890b051e0cf44b389750df21bdc05082c31406370404e80810882169446389cb0a86155c2d1859b014e24ec21884df14f224c41fa887f0ad62ac441288f7067226bc6fe407d849a157c4b9871111be2f2c005890b00fa239c22040a7851e0cf416183510eaa272c0408a5480fb09344b9855f0e22237c5e5800b12160a3c19e88db0e8a25d447289670d561bd4379866d0d321a6c03e85fd05861b4c4e5880706a2081c53c8e010c9501f612689730016242c47289670e8a25d446d807d10a2220453c8ad50ea901f612689731796157c38888df0016242c393866d051e0cf446d874512ea23944b386ab0dea1bcc3258207100e17e44bd400b814e157c126871111be2f2c106800b038a1812005c00b0abe093438888df038a2f2a005c24d17960834053855f0e22237c3018ab5049a25cc063874512ea257c005893b049a25cc5e58a030cda236c3a2897511ca259c35586f5197a096c03e887c841b157c388824d11be25cc5e58d19041a1a6450185f3000e0282106c55f049a1c4446f897317961d144ba83571a32170c4af85c70b921c24053830311ca259c05d88f3079608342a18559038e0d0c25582c3057a12942d1809d1b920bbc405420d8abe093438888df12e62f2c3a2897506ae23944b388db0b86257c05380bb11e61aac559887d109a22e43f1889f111e22b437c86f31c361cb421a832906120c1c106820b038a181c005893b022a044c1d98779079a1e0a05dc6210a4d029e2af824d0e22237c4b98bcb0c5a156405385f111d5029e1268973018e029c126857d12760eb446d855f049a25cc3a2897511ca259c355889f111e22b437b86f50de62acc12d887d0ce619c43f3884d0ca2082c05d85230a4215c42b78c3a8177093447289670de61bd446d897317961d144ba86ab109a1944105820d113e223c45686dd0dee045408983b30ef20e743c183cb08ba0f344af862904d1029e126857d1276029c4728967081e104c4b9862d0ab2236c3a289750d56227c44788ad0df21bcc0638a7910fa1f8c42688b9017608341d98a7b0611031e3a2835712e902ee12689730df21bcc53d8306814f0934472896711b625cc5e5874512ea1aac3368a030bfa2dc403ec133049a157c4728967081e104420988db0e22237c4b9874512ea1aac44f888f115a1be437b86f50de61f9c42688b90c961de4106820b0eba0ecc3c185710a3a129c03e80bb018e231c47b80a7130915f612689730c5a156446d8bcb0e8a25d447289670d561bd43798ab310fe21f43ed884d11de19b439485fd0c92102c2af824d12e6) (q (ReplayFast.packedGroup 6 0x170621580c68b67227c44789888b4b028c25f4233846634d42d245ab8e3212ec1728b1c8b4b17745e945a19b262d64299454d8c4a21b2071cad113be05bc07143158b6e0a1c3c5415388461a2c2a68314823b054c0a7811d0856022a2cac53f133916262a4872c83eb04ac29981f50949030639980c10e6910c610a8921119203ac47c89330e6a0314274887f0db61f6c49e8a6f0861161e326806b10fd085668280111b3d030606082148a5312241e1840885a317140fb86851b5e17fc16883c30772018462685288afb172c563455d897612e405489970ef514d604f84ba8a53199433484770859149e404893289ef0c7c263c36f06da1bea25bc2fd147d077e25b84c70e92077a263c4c7129513d6063870a89b714146a144d9993a2382255c92711da24dc4a088d5095622fa263c8dd096f1cbc26384b712dd131e35584c712d10a4614889dd08d5131e39784b78e9a1a4a255c70f092a0ba413c8c80894f2a544b044a5894a29d4297853308ea1bea252c1291381127e38d86ab18ed11ce3198a5e88cf22745448a24889b18cc511443995ea0d0c21c42c18b920b0221cc55d15ea280c0e3843905861c2446983bf0c0910e657a81c70aba280c25b8438888b0a3c2228af50a921c9c0e38641058610e6302843905811116147844114061a6405687530bea1c2a218c011056d105e68280dc882b053c19143f3840e0c921f1c5831789035e14185c080b3138426e80d700b220720b3c3e302ce004a1f1cc3502ce049a1efca350d7230821e6c62b10d90e5615b890a869b13dc4c043498ae20d8439b4347814a1c2a19cc56915a1020e2e5808285ff142465142f3816617da07bc49d001603da048c49d001602fc04880f7895e1e5c07b42f18ae6283a162c0b909a90b062e38056856f287448042a9814a20d2121c1ad04862f9214ec90d0e9a242a14cc1e101660b8a14bc8d305850a4e0e1855885230d8457b42698d660d7c39a425f85ae2e82124c27f01260ac2121c6fd0e021c1424f423f8b9a173c6e0422f8ad213720f8c4f7169900be017824883d3011411741e797d621e20f2c70f03e1078e3978e0a835f38ac53141a98016196a06dc28101b506662dc8588824b04940f4417f8c4606ba0b2c28d05e104be14687f0816727ac052c2970165015e0528056823f047c02b4125824a015a06fc0df00ad026e04d8056813f027c02b409d813a015a095c12b00ad0206040805681670a6402b4015802a02ca093c015025d004e009812e81c7004c07141219a0a25dc54a80eb0e69003e342800f12e502c601e8982801f003c60186850162039c090894b024e3414470893d126625dc2b5850b0baa03ac47c80dd020602e40bf89ce824f1a146af41218d0a252c31d874909ea175407386850cfa08d4160800b016206640698255121a0e5447088f9160a2322081c1ed127a23e44908da7119224cc3ee80c509d215ac37840eb83ca25da073c63904bd03963b280e6818315ac1ae88e881631714058828d05fa071406040b18b8a29b2041cb99172a015a007c6850cfa003c038402983ce02c2007c0eb0d1235640728c030d0a171400781210a5e2adc38580830b420d240aa400f8d1235642e2800f00ae25fc2158b3710d200c431381270051003e0078103052220d2007c6891ab21a1c2e286d3090200c4313800f0e15040e3448d59180614cc4508cfb0ca61bec0b280310352040c240416583c633ba081c6891ab22e7c05940e581d6004460181230d120392075c68512e503962a385330856034e41a80c785360a72058c6fb0d8e2942047c5690ce902262918b91082d021638e81d680b3034c694403b8c5e0f84510861b0d4e1d1a011c6450066002401182d70306016417e82f71b1a238447c8279010a257401c83ad007624ca042c03300e30b5c3ab4059810a00242808718807736044a7897712d2255c4b78d8912c2188c32689ab098e2f3201cc53f0a0215e416089e31739008e0048505001200cc6348023129612044ae853f0cb1008e28483011575002601888e30066374c01882d7001200cc0118867046a232400583eb121a35544998b2b11f1008e0118031010a13d42bc8a1b00761ec2011c031007218c401180310072021417f805907b61b5a02cc0310c620bfc16b80710db100e601882ff006600e431882d70306015c29481db0c321b642a7805d0062015c0ed82ff13b600c431882ff00ae076c30c86a705ae00240728a0d046a095439a887f0fb6369a01cc0310c620b5c2548c6905fa022417f8039020609a41f983db19b6015a01cc0890072031c29a4039806212a431882d70072023c02580b100b1031e0448031095218c416b8b3f00b2023c16b803101122cfc02c80c705fe00cc66483e680b312a402c824300ad031e018850b18d1023e16b841f0071022617e803118d20b5c0048033052602142ce834c810b00cc16b86a2806703ac01989bb148e02141a181c105fa254416282931a5d0216019854301d600c416b80090c622374042827715ce059417b82ff1602348c54c82670b661ec2042c0330a860b5c0758009120200cc2a18a4705ae1d2c0758009128e0d5c53582608067291c3a580eb00620b5c00480c7002a1d340448ab700b216bc042825505fa2b144fa823f0066042c04082a90652312a019c2d701d600243a6874b0062) (ReplayFast.packedGroup 6 0x25542b482d712ea05ac4af80e712ce2c2c43f883d0bce06ac16183b711a501a6205800b0a922edc2a485331b8e050c0348a030b1112de17d8d26877b156c1de416b8c6605aa1f8c0570975067600585491bc105ae0b5819d18d216340b5419d833a36342a6816a833b05ac3a6819d07e205ba228c72716b6265a1f8c16b037f3274005416f82de25020cec00b078a05ac00585c3161e2bd45cf416b82d625cc6e685c3037e102c38583e7033906fe0b581bf1b99067600585ff161e180c5018af5033a16920b5c45112e605ac005897307e2173c2e68057175a189c0e0800715ea0f0425f416b82d624c2228c3f10b9e002c2e6805712e6114427684ba88a3002c2e785cd00ae1c242ad8af5000e135a1f8c70b11a6102c005845107e224c2228c70b051a25cc0b5c00b1292154c483874502d6231a1f8c3e5076e0eaa1e6c3c1000d05ae47b897508161be43798755155a1f6c43f8a3d186e15a4296893a81cf0b5c1e6816b01ce0fc4347800b0d6e1d621f8c16b01ce18840058641079a05ac073840b00161144396882b078e0fc425c85a9129111460b5800b01ce1cb43108451097e07bc303445182d606fe1e2800a824b002c21c8125037d0f360b580e70c42002c2828b7f06ef1c9c32042b99b6638ca11fc8bf124e23b406286c082d7039c0b58dcd047e1d344a0423f8e9a05be38788d482d7039c0b5816f10aa25d20b7c0e702d6102c005816f000e156c4a483c109121ca422d416f81ce05ac0b78931047e230c073423f82d61cbc310800b0df225b44bc862711ee1d5411f88c7155a25243ed855309fe21fc3968a79186e259c2aa893a847f002c05583cc82df039c0b5816f01ce07ce461896c82df002c0b586210dba296c15c897909da2b444ef816f103a08fc5e4875882d718842c689e281cf25cc1bb858f0c421c644b0816b001612dc52185d511f2374c038c3c501ce12f425c886519fe2e245eb870903e6013c0e18b810c6a08ec192890d06a601c43a48bbd1a7a25dc5b98527151507ce1e2845908a207cc5c0458f8b1a25ca0b5c00b1b1a255c311896f0a0a05aa1bbc97300160ddc2828c691b190dde005837712e51636282800a8a9b002c1bbc5051a86002a0ddc3770375049600584390249118e1e28bb487ef07bc30241259406002c056812487e30f1c34c845a87db02a40aa42b98c4225e42c783e10da20ae21e6c5f31ae90ef61e08bb4844f0d5c5ab41bf8016386c1e3800b087212fc05682c1103e18140e381bf009e015c22d83f10ff1049609285fd097d06862dc871b0d5a118c399887f10fa211c426860b08ca1afa0cfc1df169105862e385c9013904960568296823b01740948595023a005c0cf8125051e06840b8852f0a92252a092c19f023a005c09481250a9200cc5c6852f0b42107c496807b02c220ac34b872c833f04741fb842b0ba22e342a3821b1b5a091c60941318a0a25ca08ec129023a14bc2a481258b2a252a08ec125018e05c40b78131023a2e32092c0c700be16340b88129064e0fb4092411d82520c845fa84230bf604740274161802e01742a38227171a12fc609841f105633120a9c2df05ba072c2d9406986520c0c19e882b0e8e067c395872911be0f340a98161001601a439f41538e521cac41581530bfe16841de812a833f242c3a3819f06820cfc1e68424862704ac299416183560b5c4ba85af0e1217142e185c7033e259c4af812b0e361ad4299852f0816106c2b4873310fe21f43e7884d153e194447b82071bfa0c9a034c54d0e521cac41581ab05ae25d41e383130fd217fc034895f0b8e067c4b386b50256027c38d852f118e15a417681608e8f1cac39489b70b8a170c2e385c910da04ac2d086068e7f0b5c00589730e7e1d641a0882b067e20841e3859d0a062eea39fc00b0b1225ca2d9c3510b6518b636286868b6736fc64f42d185a216ca119c2d1046512ce31682d109650836168862d0419028631682d1014107a616881e8867718b419d432f85a20cba151c62d05a20a8a341c2d10d050aae168862d05551c9631682d11335019e3168066827718b409d47178c5a0b445af402f85a200ba002c62d00090b3616882cc8e0318b41688bfe8a7b0b4429e457785a218b42bb43b38c5a0b441d946fd8c5a304219bc2d1066d1bde31682d115b11bc61688c008db318b45bb46d78c5a1d9a366c62d0ebd1b2e31687628d8b18b43ae46bd8c5a0b444c346b98c5a0b443c346ab85a218b43c146a38c5a0b443b5469b8c5a0b443bf40558c5a0b4402a469385a21da2023c2d1008d1a2e168877c8d130b443b0468785a21de233ec62d0eb5196e31682d1147100b6168802c8aab1f145d9428b8c5a0a2a2a8c5510fc2155232cc56919ad0e8e1d1890a805318cc2e5802882cf059c27045f391a6141c05585f289f716042c186fa80b318cc1f084fb00b1190e2c081f08c832e040e18af48c5b227c44d874d1145189e14681e11a660bbc6988cbf047e0afa312c6b511e60e5c12d461580ba017c27b838084b3185412c45f7852a17da168c8b105a222b214bc439097e0f1c1df8007052d187e31e81c5057a1c2452788d28c3b08ec3d9460f836217a2306c5f5014917e61ae8cbc8beb0edc25c42d18e9a22a2112c1f705a2290411240e181c234da2f9c3b7097917c649e8b231265177602785511429))) (q (ReplayFast.packedGroup 6 0x2f6c35540d582fa0354083407380e604d408c40c385d2036c1b1836b06ca12ca01dc701071100c6005827b0e3e2acc096887f10fa1e3c426848f0a32127c48d40098e9a00066e98d5f0eae000427c8a2b0011008e31185b10fe61e2c422887d0f960f7c51282690692310c03e4009800213e44f988e10c8a008c4908d5f059e049424782150016040c4ab897711f203ac13c82e7001225841f0803b131e03bc2d78658801316c457e8120800306cc01180011266040c00480230022357c4bb8dbd11f2142c15b892113e6291c470832b17b900066af89770a4e0494499896f004624840818957018621fc000884709ce13a4464803112c2119c03781cb079619144f9803d0602080410481c9089d00c66af89770a4e24cc061887f0fb6008c490800109d2232407184e7024a355400581031926238416c803111f20fac04240e39abe25dc35384a703be18bc64985cb0c3223840e58ca905e623e2061cd5f024a25dc0118215147a316447c84a705e6077a000c93312de357c0118215020625dc43f887d104a21342f880010d620f44232896105b600c60118d5f12ee0bcc52384308003040c4ab8023001624844998d5f024a21fc40c80c3042a35544bb8527007220942f883cb1102217c41e896f112600c4344867b04e6038c4b0862f00020f543fd880d01de0fa437340ef8d4e29240ef40019abe25dc41285f11032008c6aa82151242002c08189571126000400183af0b6a03bc19d40318206255c011800b124224cc6af812510fe206406182151aaa25dc2938039104a17c4440885f107a25bc3fe80310cf6038c1ea83af0b6a12bc077c1e5129622ec47040e392de25dc4498a9503d2119a061c3b10a722a0201cc87d0fce21fc40c853b095a04d428e40319266357c092897710fe209461c80b9110a1dc44408527004635544b782151242002c081895711261a1c01c88c9006223e407580c901961bf438087c90f1e021419b82cb071100e63438819052202fc38086bd0dfa1acc1af878f01861c9425780f101de0e32018cd5f0046355410a800b0206255c17c851100620b644b0403192de25dc2d88a950c461e3c13b8152801300c417980088047374c5238d5f0072008c277863105b21d5c41980e315a2277c6e0859b0975008e0d98501126600e452388c90206357c4bb863118d20b644708d8d11f203ac13c88630fb21f6c3e6887f186e347c5ea80230b56063c204404787d2011c40940399abe00e4092810312ae25bc4b086230b62129c4bb8505193a318426c8d8d11f203ac090827915c221fc49987db108e1f444f385ec807300e40d9cd5f0ead00e66af84a70902291c6af8977193a31843228b8901d623e401c89e91b4e15a43ed887f1a0d05c60b88a1e831f172c4ae853f023a228427a839f04d9040e6af8639020613e46e98757031e0f1467f84bd1a7a171c2e48dc11005063e6af810309f2374c3ab863913ca0b942eb89771126002c49082151ac60bdc17e88f901d6238413c82cf024a0c3c247853b0a7207f43f687cb184a2a8c34587af0366063c4f8430f8c72040c4f28dd31abe0bdc47c82fd11c209e44bb89211ac6232404b84f901d6085400582e5024a123c0fe88150f9612c455183ad0356180c2d789f083fb25dc07589e10f16048439a85af12c21a9c51041039ba60eac1d481fd1ac6232449088f91abe25dc49980eb061e2384081813f0022102619582b68757136c0fec1fd0753252c17b88d083fb291c47c8933119203146af897712961d44253843103fa2ef44708527082d0e9e216866686ef171c1d085fe861f071431889e30bd60fe4529425781260264316405780ae22aa127c6d7061d08f62a4871502462fec2e084a4847706ac2f4422785ea034416f4209840208f410141f385ea2cc20dfc6b10d7906763a18a6082d7342439a4125824a24f20acc1c50752187a092c74d126d039e1d580c68187064c0cb825680fb1ae415a81d280e3082c104820c80af01c403e80570016318447c40ab878a1014204846f074e33fa038c0ab00fa015c0b5800b058e030c0738d8d0c7614140388a3e81cf06fc02b40c380ae01f46e940ab80ae093c005407d80ae06fc02b874d02de015c005807d0e4e2e7a03ec0ab001601f439640ab80ae002c3958b9e814f304c2cb405780ae37344b9800b0d6e252203ec63d06ed015e4b981f300ae252203dcc7d01562bd439584b680d3211c20640579ad601ec4b9807d0016154c0b5895f12ea1ab44aa80691276223c073840b0de613fc63e88c7024a19b40ac8007033a0edc06189311972154402b822903821f94346823b031223dc3aa8967014e1cd447984130822103c485887d07a60ecc3f187fd065e2bfa061c6ad0ad6316443f88811106211c061806e833b12e400541598016154c27f8158824b154c70d83c11889030e1cb846510be1ab4372806d0dc609cc21b83e9101a203c3fd86ab0d120f4c087817706c2030c3c0407b881604944b9406992e60b5c4ba800b02d6102c37a86f30a9214b42b480691b9a0674147844117f6265c34a896712b601ec33a887d109a27446b08dfc833b002c20585490a5a15a4299810b05ae25d437c86f3121606743968329044e221a0cec00b0a92102c296819d0b3a0b5c26b867f0eb1135e00580691b9a1ca433685490816371c25f83ad0a5a) (q (ReplayFast.packedGroup 6 0xc8a02fc27700be11f423d86c7012a00b2051c8b7137e265c385800f8e12003a00cc685010213d43a1807f0e96004400280a30e1609dc05a83e5003102d609282350e3a04840058b51122a25044a1848f06ba16c45e740a387220484051888d0059028e1ed8018805b29840f68125046a1c740908a4703c6354c0dc887f0fb620944a187b9124e30542688a3b005900560b18155148e005204ac4dd09ca13f40c040818146025445b80d3016a031c27a811f0256197418f80810012039c2ad800081cf20ac2b24081916e034c05a808116a502d6069809510d6174418e80e70cd20e8405a86ef170d02d6069886b063a174407386690742108420588b7016a0a3c0858009059e04940a480a30d4e14dc2b28743046a298438e851f18ca1cca073c0d310d60c7404a80e70dde0432073c86b051e034c1db84bf0972050c17f40d3814602540d4886b051e034c32a8323048e0a7c4df80e707760efc37686a481cf12fc25c814f05fd034e04a80a3035221ac069811d02a212fc073800082a30eec0b4804e823b025405181a901a621ac1478ca30a12047400040b5816a267a08ec55d01cf1cac57a821b0645034e073814f02a2034a073c095014606a407383a10cbe1bbc25f40e7842605240028095014606a42e8811d0a12039428088b70cd202d443583111bb2164c06984b5029a039c0b9847b0d850476024811d097505260518095116e054c0a4811f03510526277814882a7054c45b80a3012a059c0278275030a06940d4c0c7153613d20d2c167009e0eec08e8c62830b020443585d1084207e20b4c709018e0e846d64167812a13bc0a98167067e00020b3c21b063e0c8c38480c71b5a267c1d2816682a713bc05180950caa20c4191810d00921bbc3d94149876e2192051c0951372028c10d81490a0a054a0a4c0a30436047657a800081a71cb400040b58442086c08e8d6d0a8e1bec23a8c0706260c7443540a3812a26e405180b50e12247406340b590d604ac19340a3812a26e405180b510d6020419340b5816a028c04a8709051e031c33583a1097214246518b89082902d605180950dde02d4069810d932e0002069c9b9146e1994638882b0e121744040810c81472d4c05180b588b2112c33340a3812a2d4c377804f014613d468780b510c212fc25e85010ac9028e04a804f0e122c9c0004095800a025418c831b02d221ac45b812b0102047c0d48b5300021d0c4cb855b03460e9a04ac8b7012a0014051886b0ba20c5c0a4837d035219ac1d083a5084e318c63580d30b36165a0a4c0a310d60c5c18585d1049a0254092835100021d343a18a61046a1c7439b887d0fce05240c285370e4e19a4205851b092a249a0c2c74d0e8608d4002871d0e6e21fc3ed871507da08fa0a4c163029214240c240d386ea0dcc36140a3849a02541a880c709ea028c330832505b6000427a85af01a60494002874d0e861cac11a81a50e3a12aa16dc0c709ea028c3308325000220ac395844918c5028e10982db09ea031c00281a300022aac57a82dd0df605b42f780a3132e1c54186866685bb098c53a89bf0ccd0b6e27a85cb000a06a41ba84a9152509d62778454849b01fc00041a9849a307204ac8b7012a00020d2c5090a6900166308004831f174c0c740e381c630da007c5d10cae047c192400585ee27d400081a900221d0c0028295106a0004523800f188202e40048025035200443a1800514561c4c273807f0e96069417b8125052a0b741a88b21164e0c8413a8c99105626fc1fc83fd05b6225c361842100690b7611a8393124d003e0008009004a06a43a18011000a28ac3898125046a1c743a582f7052a29f416e81cb06a235f443f88471286003c4a08a25128d0b6e396833f1056315464c8485083a0fe444b400f801e171442b85fe83530bdc0088125052a17dc54c82d903c2143c69184e719620d4405c823507260b6c4884005824a08d403f800905d2175c2ea80bd09ce29840f6871d0e9619d443e87e710fe209440c8009001623544a18945122a222c493873d01d6291c267864f04fa06a41e7800485d31d2c0ef800905ee002c09282351282250c4a2891510ea123c3a58009128e188c4458b0b119e19345a1887f11022214035864f107a211c42f877105450b6e000874b03be0a540048125093a1c745d38a991aa60bdc69180b90db6249a167c4b905fe12fa160c2c104290b2e11a89748537104c207862c852f2bd40a9426d963e19a4332838108ee13da11ec335055d085625f8297078e17f470d41c98de209fc0e4400383a606440018a68840302e453941fd84fe1b2a092c125127507d610d85588207040c03141538bea054a0f5c33d0c4d07962fa83f0839312643f941b395a2277c60285831a19040e34987a8806f18f40e281030fd600da0c7c29b1a0105f60008972826318a42e18a1902fa1a14098417d82fa0f1431485c319fe14142038a19031e1abc5db81b30146167a0d9c629078a063c52983db036607ac3914131826233fa0d9c741078a18a42e18a190b320f9c2368452831f18a42e18a190d1e136c4b9417d8b9220da0a9c4b909760f04051804e812b152404a80c703e904d647b8121801223b204ac549047a1ca404a41078016247c247873c820705846a240f190562e1414981f681d7103c29c851a81c7277459140db8692) (ReplayFast.packedGroup 6 0x123c0be88d7035223643a282cb011629e443f8819003e01a4220828f067a14dc2d185590aae166c0e38753057202341c084ad0962085c1d686050b8e05846e084df0101007e53c848f0e4221f406b887f0f9e19c43398279010a1fcc24d8b5d003a007c15842338ad205c2073c0b5072a097c10a855f001604d401480750f720d4c0738069017a0cac46b81a911b2175c0be86730ce21d14165819f14f2087443f87cf16ca0cc4118c2ad0e2d039e0148227005208c409a839506a602d412f82150abe002c01480750cda23640be8745059629e443f887d0fc6039c01285b9000202540ad81630e5a2da40b842318e9e05f210ac029042a089e0be874f0351085601486b702f9084e19583948377071416140358b8618ac0f6856703c222bc2ff86cf073e1fdc0dd80a5006a0b8a104c72f00fd016e0f0805a83f30ca41958c9500d1079e19481e683db172457541e98ce619c434341e78e5a05f2007c80714ea003a0f1c33d13962cfc17782be83bf05cc6e1812483b72d6456f8cd502e107360348135017a09e42c841b98a0e28520d7c7210fce06bc209851a835f1f9c3f98bd9050e0eca0d4c07511b219bc02f41a587a61ff440086cd039a1a8a0cec63d0bfd066e37284430dd1066627984fb19d21bea0c3c4fb03e101ae286803d08022f7c2448487004e20ac08640418e1a01aa01fc041007d00ce3828032812313a40484185809a0fea075c72101d5060e0248baa8027144c00941278a26049a0c0c513085905fe2898432824b14cc09241738a5a04920b8c52f024904ae09581248247048c0924129825204920b7c41f024905a62bf812482cf15ec09241638af204920aec5450249056e2a1812482b315040924155885204920a9c41b024905462158124829b108c092406b8c4601aa01fc03f03d10016390800480671bfc019402180420aaa01cc48f0071036e38e80da8123124c048414989fe17720a1c439042903ae24780ea803b007412b4121814a089a08fc71d0691047619e844482370084392401f803e08ca086c29509ed041e388824882071c840cc40fb8b9210fa077c70f02fd00de17d803681db173c11840e78b86185a072c6d718f5036601e863301b1030e68d81710185038e298812481b307840598473041230c458040d381b207c41a684fb03ba0b84061826304d61c2405283a50cd5030e06c82f505bd03062e385c901bd00060008106817b00046e740b78002373205ac001074502ae00082d0814f00045cb40a38002103204ac0011085022e0008754810b00046ab408180020fd203fc0010eb101d6000896680e3000449840698002237a032c001118d017e0008954807700044bc40338a3614840ae8cde805300044a440258002257a00cc0010c7e23da00ac00100d100462448402801b141c055400985021f7c53940058c9601c43244001802a27d40008743002203b417e800500120054000800d035e1f2c3b987d713c21d2c4a382b711aa0cac00c816f1c560bdc09082350e3e21bc06181e70a2e2bfa00cc05f002b12a41098009129600540028009003200940928c6100c9009600a8005056e08d438f800906ae35f443f88470f9e006417b89471286249c00880ed0c8a31840d78d53072602e44eb81cb144a05644a04019802a0024493801101da001415b832d0a961f6c43f8213046a1c7c6be4015842600040048927046a001415b83570c620044076874b128e00540198261024a21fc3ed854b05ee0b64273839301c602e41e582a4802b1d2c0048927046a001415b83570c62004407685cb05e600a41bd854b01ca1f6c43f8c371566221c09286a701de15a430c83db03b6362c0b9852f029a061a008c0091625003e0cd8236800b00240008a4700fe009401d8009122a003c0048945001200544a1800100be1d0c0028121001e0044092848f001600544a78183046a006413c87f310fa17e200cc0010012006202fc0bd000100ee0068000804b00143a18235001e1d2c0ef80330306030443f87db047d00560008743046a00040028121001e1d2c0ef807f0012060c1ae873510fe1f6c3608a470172275411f400f80120004040800f004a00ec0408011024a00543a182350e3a001402f88b7001e01fc3a5834100ea13d42e5852503c621f43f3887f0022049438e808502162f6448a40858fb6031c00280b7011602e43604075905617442108aa50e1500ee46e800f010200ec012c0250e5900ee002812101020044092835d00fe23541738279111615c42b7874b128e245438e8329105610d403a873510fe22143e7877116ba00ea03ac3410e9601d202fc00f00fe1d2c0408011024a001409085370e5a0ca41a0882b0e8610d411a871d06ba017c39a80758d4e2d442e5870b0622343a02fc35d001621fc44287cf0fb61dc448a88d511161b0407d853b04f20b9c61281030715005603f80810022001400a8743046a049438e8121147a21fc3ed8a47047d00b638e827905ce28f406e8085151e21fc43e87b9032a1f3c3f3851d0a3601d40ad839b0d961e74039823d0231006603f88d4802b0204008819c801f22dc4df8997001e006405180c7072209dc04080110e86001434289bf00fe1d2c32a805f014e00545d180b4802b001404080110e9601fc3a180a3018e0e4402f865504ee1c9c4df8997005a1b24361811b002a)))) (q (q (ReplayFast.packedGroup 6 0x27c0af80690596015c12a807f026a04c4093415f8aa613c45da83b7013e02a41de804f0a0605ac4cb85d3043219a433283c90302058c5688171152618da02bc04f018e20ac10b8013063e058c0d1842f02e500360a7800d00ae017c02580690596053c2818553092212e40b5808d01520edc1ca87150292027c38f832b0472174c0e68d0f02be1f2a02bc04b00d204d413c807111b20b2c045814f0a0602f42a98075033e1c6c53c821d10fe1f6c3e880c916fe01d400f80570e3629e443e8497109a21fc3dc805f014e27343c782530322132c2648abf049d05ae0dc8451105d057e4f086a7010d053e3a784ff009602f42a9813501160b2c03288d900d2057c0388cb908c604745c480b70e3a053c024839506561db44398b4f0ad22b44012414f8096118c05b8bb5076e0ef40a1814f160a0e520afc06904f2019427f8553155a1f643ed87cd10fe29e403a86b7179202dc046804904260aba0a7c52b06722cba0a1c82b018e05745fb872c80932e24024814f067e32bc14b40498e2a088c0248296824f017c38e88d900ea007c0cf80a707ae193428a80a0823b154c65c8163171205c2085c389071602b60bb816a80ff01fc25d4013842e1a0430a801280ff077c0ed84b880f71bfc382852080bb005c494812700ba2c9430a404b809601ec0d48af480f700a402580ad09fe07940db89648097012c03d855309fe079403f80ad86860d140a4407f802e234c38a80ad10ed01ee46582d700fd012e02582150595012e00f80750096017c09a807b06ba1c6c46588d9033e29e41eb805710fe21f4442883d0fb6209442689cd023a15842a98207081604d41ae8065028601c455680c50e0a02d4142828305a60cf440382530216057c2b4856b02e5057e03880c50f72135454e86f102ee057a0a1c8d9003e017c27584b9075a332c0d98024823b232c104404b823a012c165411d88721d140a182c1023a02b45018e1b0e5a0f1c1fb404b80961adc104404b8d1e10e470d814305821cb4025804d05761a7a03dc2e500f606a457a828d037e02b40a48028837f0afc1e684be83530d0c3f2418383b22c8416f81fb02da09741bf407b80f600620bfc6d70f7505ae0bc870082bb1a840278af50976053c39640058abe123c00587210c8e007c3dc87890f1e335c428882d06ce192c002853b0cb505560aa817282a70da435d81d102d504c602c803a8233376437d816902e501860aa818300c1039e35981be8197198c0a6804e8163032c06480aa814309e43f9878b0f122f3442d887d107221443728a7f0916179433b864b093e09440d680a0811f16c43568b4080c3039c0aa816702e501463628682806b048c092400d8c7a04c401e800c803f00a446b81a902fa007c35b855e803f19b4014801f11ae06a40be807511b219cc0e38071006a01443a282cb004a1aa42dc849d00160b1c3dc8061098e0e5411380b10e5901863368029003e235c0d4817d00ea23640e380510e8a0b2c01286a90b720b1c030815b0e5a02c41ca882b0e360f0c244845b081605bc05d8207033a19442e48851035e220404740bb852a0c9c07d812a81631c6c01286a90b7201c4246849d00161ee4559887f10fa211c04a884d04220a241438069000e0f0c24480bb08b62244234840b0dae19443dd820b03a50186336802911ae06a40be807511b219cc0e38071091a00d402887450596009435485b9093a002c3dc856b18b22d0c43f887d04ee211c3f380610e5a02c41ca821102ba0a2414380690a76001c0f483c30d8a02ec23440b190560f0c244845b02fe18f41bb40618e36127400587b90a6e155c0ae8bd9072a042c415832080a319b400f88d70352170c16a83b9068d00d646b81a9003e19b4030803511ae0b5c165819f00ea071c46c81a902fa007c01480250ac608c438d848700e2123424e80510a6e056c2cd85a70b4615ac62c887f10fa20943f3851b081611fc1e58b2309aa020405c80b080a30e542dc871b091a127400586730f7219b43968441105601a41e188970816054c2b58c59168621f413e827f0fce213428d85230ca214ec0f487990f7a0464028820e846301d401285b911ae0b5c165819f0e36071c014848700e2123424e800b11b219cc0be81a90f7219b41188ab310fe21f442380950fce222414380691c360f0c05d845b08d2102c0a9856b0ded08c603a80250b72235c16b82cb033e071c038849d00162364339817d00521ee4113c53702b615ac0ae42158e8a00a202dc15b02e500d62e180350c56016a0e3c029038e0f742c084f309b9071e46b81a9003e00a40e3821509e60f64052834701820f8c17181dd0df507e60fc8612838f235c014801f02fa01d40d481c7042b235c0d4801f005219b40f3c4f30c7a07b427080c1160e037a0e3c745098e0e541a882cb11b219b41e583e107b2009405288f3197a1884370887f110a211c3b881ed03f2285c06f8389039613320d7c12b02e10576247871b06ae1cec43e87e701d606ba0acc48f0f721f9c0d78bd9072a042c19240e782b20574027401f8052089c09a80e700d209e405e801f05ae022c03a82cb0e3608542af800b00521ee433685d702fa056c3a781e711b2067c53c86730ce2087443f87cf16ca2d7411840e7803e039c014866d02fa05860ad8440803f039c10a855f001604d401480750cda) (q (ReplayFast.packedGroup 6 0x942e58c37089a022a011c14d08b5003e002871d051e1cd41a8835d164e0de42ac8190800b0cf4147815b02c21c543468123023229d459481670df5000e0068003001e01d416588d9033e017c0538395000a01a41ab83d7006204c2002c00d0006003c165839506ae029c02f819f0abe236403a801f04be002c15083d70046102c01d898f013a04742b480b500090276699809d04ce153a011c35715660f5c43f887d110220f4426885f01ea008c2f2409d87c211e4036c4fb131d008e4e686e30b0a117c0c682ea801f000c006800f0596157c0cf80a700e201a41ca8ab3091a229a007c2cb0006097c006800b001e253c01d895b0f72007c03a88d90abe017c012839506ae2acc312887f1102211c04a806d01460a0400ac28705120392007c00304be003400586090f7201d446c855f033e017c0538071072a12341ab8ab307ae21fc412878f016a0a1c144809f1a622a740408ada80070b2c00f8003001e028401d894f11b2017c034801505ca0bb40938084802b01d438d8025001a157c3dc800b004621fc43e8881107a0054000824300da178c13c827f03a60ebc0bf402380ea00940d0871b0f72256c2608acf14fe09a4045836106ba15a42bb86b903e2123c032809d012e211401180a304fa01f2050c3e109e6263c07686330b0613ec41984e108f2031c61a80df04ca3074193400f803e0034001800f12b600ec4a788d909820c0c03a80250e3606840508a7911e6189443f887d11020f4c423884d10be1ff4051864b0b0a1efc5f840a1801a0d44009808a801f0cf4147800f15f6028461482bd01b203e44fc40a1801e2bec122804f0912115c3198b3280270a3c086400f8882166c4c74003801e003400f800b0026253c01d87b900ea0b2c46c855f033e017c038802500d21c6c0d0848d000621fc43e8881107a027442f80f510221842001c075091a23640cf871b014200940d087b918b2311c13486bd00aa1ae43fa87bb013a2114051807d00062f9c427409d90761fcc43883af015101761c182ac80270c0c0058075059623642af819f00be029c03880690e360174010887f14f2004c045809f0101008624688190f9e1e3c13c8135013e019404b82ed150a177c0104013891a0b2c38d88d90f7229e413482f1188e0d4404586ab167a0a6404f80130eea0b9405c8065075e006c04b80f680bb01c42af848d0e3623643dc800b014204d404f808100ca0a4404b883f075e004c43f887d11021e3c5f3884d10be02a44e686e50f8208aa009c71b0c1229e413482f106a21ae414c87ff015202e41ea87a0801f0034005800f0076007c03a82cb11b2157c0cf805f00e2009438d80130882058429b856b0b0e3162009cafb00262bec01d800b00ba06f404e81ab13a620e44f0867518b204ba04ec33d051e027202ec33d051e091402e8184813b30a402ec2bd05f60362007c33d051e0034005800f0882058429b8559045201d416588d90abe067c02f80a700e21c6c61f856b10fa1f9c42680eb139a081c0ac400f801a0b2c46c819f00be029c00783511a66022a007c0710abe123403a871b0f72182419e800b14f20f5c43f887d104a1e3c4268633001e27340f5808100ca065c09a80c518562a742694013867a0a3c2ac815b088e004c02e809d01b10046406814e801f18cc14782fb1aea00f415e8cdb001e091404e86d307b60ed40084173851e0cf422081f504d904a60ad811d0352058c0b8815502a20cfc10d81290df604ac063831f04d6087a00ec5b50b6e123c40a87ed0f9612bc0ae8c25003905ae2da85b7072a057c4f087d7029209a435c80b1056a216467041698b96056c0b9816b02d2059c2df80cb0df60d04091822114ea19ac0a880c6836b056c08e814d1c3506ce08e8151055106a62ac8163023a05c40a68123009d064614a833d03c6059438a416b8d921b1c0c8816a82771a0c09d419182d21bea0c1cab30e6a1c74030829c82ef04ec380867b008f011c374417382b6172c0b585bf023105ae36486c70df604a4071814d0ca620ba0afc71f0539053e341814e82bb123c1d88bc0829f0fa438086ea829315d4443829c8197265c0654111865e019c08883088233056c02d814d02a220ac02781af0246088a030c5c50d0a01840ad814302320534415414382b61cb2000c84d00021afc098c40b023904be2b4805a824f245c0c38064823b058c02d410d825e078a07fca03024605c207ec46b00c903a603f816081b338c459f8928818706ac0fb40a984fa07f202bc35517a1012e04f8064809316d4127400d80521d143a7800d00ae01242a984eb097226041cf80a50c86030c5a640498d6e015c65c800d09d60f8c679804b023a154c25c808d009202a42b482cb00d2017c03283950e3a0bb413d832b06ae29c42c840a981d2137204fc2f501b1015e2a9800d09fe183402586b7179212e41db8049072a0b2c034807100be09ec38f832b06ae015c054809f007a0bd40a481b50305015e034808d00ca2e2417685910f96278461b82330e6d01262a984ff09720edc1e08bc90d6e1834415872d009205ac054809f0286057402b8013048a090424381670b5a03fc07e8398809312e41db83c100922e240a140b78b862b5203fc1231405015e396861d021900363a2874f029e140c2a9804b001a13c41de8bb508c602a41d683b7016e) (ReplayFast.packedGroup 6 0x1e9c127800f84e20d6409c8062801301c402f88d9000a057c00186a70d5a1ac435980250b96002443f800f014e01a42be85cb014e01a417287db001a157c246839502be002c05a8135003200bc3c7803d0c66343c2db85b5005602c410181cb19c1003e2e58071001a157c246805f001611343ed80b5026a1e3c68885b70039002600188d90d5a00942e586a7072a0d5c61b815b0012029c034800f089a00be71e80188013236435986b102921aac3d286b90eee0e5407383570d5a1a9c006855f091a017c3dc815f001600c409a802f00121fb436f838d0272019c00d817b0762024436c8b2a8063000c01285cb0899002646c86b30d620524355839501ce221c006855f00160022017c135016a0e543eb83150f16344400ec5b50161002609a80b50f4a1eb41ca8357091a1ee40af801d107220543f6802709d213145a280090fb216dc36c87e30222011402183b10cf205ec2f38a670361009e3d6848d026e1a0c03380450762178c25785e70b6e1b6404981b0803b04d405a815f02d61e2a007c9970196013470d400580061ee446c805f00e200c40028069001e21fc43e8881110a20f43ed884710be1dc400e803b004a16c42f68a2508d238741e581cb059a04d4017806900be003400582e505da019401e806b004e0eb41a585e90bc606ac336818f0cd21744090402f8f7201c4423802508d201a43ed85b11c3a0b3409a88d9144a072c2f683cb107a03bc41287cf001a157c005804f005e1bfc5ae8077008e09bc01a82f5007a01ac0fd83ad047500d62af8071091a020407e402f8f72211c03880250b62387402784690fb60b34512848d17ca025413f80e4803b01c40188005001e21fc3e789e110fa01a4006855f091a017c1818003001605a438e856b17ca00d401c802f0042027c38185db0bb2022c09a82b1003a128c016402f8abe01c4246887d0e3a2f9401a80390ad6182443f87db001600bc029809f009100e6038856b0e3a21fc41287cf1032157c005808100ca30e401c8097150a02fc61e811a809312343dc808b026a1f4462781d70192012201ac2ed00960212017c87f104a1f6c038855f005e0d6c2b6804b026900be3dc88d91102217c4428771009e01c42b5871d10fe1f6c43e855f091a002c01780350101013e1af827102721b9433d8046806b2f9430480550f76075404f8ca9026900be440885f10fe20640ae803902ed003e034800d0abe123402f88d90f72000c0058c5902d200ec01285b1005e0b94176808500ca143401e80d5001e11742b98e1d07a2131c37d884b05c21e8c162400f8006316417280850a1a00f406a804f05ce05a401d815b188e0034005800f108a17b451283cb039601f403581890696016c092803502ce04ac4cb85d11b41003e6238c590c8e20ec3e6800f0dfe0172027c15b0496013c0a3405d81de0b9c17280550d5601dc3dd880d00860cd404c83e9056606ac0d681d3144a211c42e86e904de0e140fd873903ba013e2b481550df5003e134800e805f31640b480250b62311c24687b90c8e01cc37f802f0ae604f470e83d11a0e21144258847104e20ec40b87cd0f46217427480ef09aa01e45ae86890a7a1e44066810701260abc25883830bc21b92017c6470f7231640b4802500e61bfc01787d90fde211442d85ed144a11a41668135052a013c1af8271185a04e41998046809f1bfc6238c590d56022439c8351164e013c42087d516ba1a0c372805d00f9013e2d8815b01de01dc0998997009e12240a6845b075a01f40c585e881131aac37f873109860224008813b008a206c3b7807681132d743e98136805f16c46238c591076205c3e680ef16ba01dc1388147008e217442385ed08d2130c0178079876219e42f1402f8a7a2dec01740478336011a03bc6bd0d561a2434183b1199501ce2d88c4718b21234399826905e21aac35c800f108a216c2f68469098602a43c588150f962d7409d400f8d7a1fd435c85b1091a20ec5f287f3039202a41d7839d0bc610f420c4005806200342af8071091a017c46c87b90606000c00582a1051e0cf4002800f0e3a15ac43f887d1102221441e87db104a211c3f3885f0ee201cc01d80250b622894234808f007e064c04482e505920af414581ab00ee01e42f48c3909421472044ca2500e215ac38e848d011e064c2d88e1d08d217b415087b90c8e027404481570ada019405181350516059403c88c10e29028e28682c71c720bec01e85a7021102761af8271039e04e40cd833681131bc435e80790fea0222039c071000a15ac19e828f001a172c0b987271c7218cc313809c806300342af8071091a017c46c87b90606000c00586a70d5a1acc01285cb02d21c742b5803110fe1f3c051806917ce029c0398021089a1c0c2da85db026a2a3c083824e814f1134042407380e221fc03487db11b21ab401286a700e60d6c226813480e701a4440885f10fa1f9c43f87cf103201c42b5871d11b21ab4012855f091a1ee40058073066a00e404c8081013e0732051c00300e21a9c46c86ad004a05a42e585bf0ab200c4440885f10fa1f9c43f88250fb620642b5800d0abe123402f87b90606002c147833d0e2a04cc05180730ada38e403240a3867a0a3c03886211c7207ac04ec08100ca11c409a40738e3a1acc35880e70d561e6c00883b10a722e4403984b08063))) (q (q (ReplayFast.packedGroup 6 0x21f444287cf0ee2001c4528069065609ec56e8889025a309408b867c800f1a141ca815b0286003c1948007002a01a2011c2cb072a0d5c006855f00e2123446c87b90016007c03a819f14f221fc43e8885109a1dc401180250b720504108809500d20c1401b8c9507120e2c0408065000e28ec21a80ac80470b2c1ca835711b201d453c887f0f9e00342af8ac900430e5403481f9009500660018017060600342af8071091a236416587b9000a000c005801f00ea067c38d80b7004a00642b58c59168621f444087e7109a217c00880eb0d7e050408180690826065c00ec27f0d8a1b5c40687c307d208ac373401980ea003446c819f016e00942dc871b003e0a54038855f0bae002c004887f10fa221440c8095109a1dc435f8141040e18f400880690032139c040803d0a5220ac0a1807f0649006624687b91476120c5428a81095e019421d808d01320a9c28681f30a7a05d4139838e802f1714342863d146203c200acadd0c7a030a009c68505aa0ee40414011867a3252004c0b702b619d4597856906a203fc0a1882b09120f0c22d816f035e02ec0d3819c800b000c00280bd006e0062002c0030bae003400582cb11b2157c038808b026a00141ca80b502be002403a8011186e15ac36a8ae110fe21f444289530f9e1f6c3f1877100ca29cc064803700d20cac6128add060e19f43da40118006171434282cb02be00342af815b02860ca4007800700d204fc31e806503ee0d3c286803d03de052c0a281010d3a05c2007c4890786008a004c7b914f2003c43f80690fb629bc0084005801a157c246813501160b2c3dc800300160c0c00286850b8a018400481730e3a30dc2b5802500d221fc44280dd005a075c2de85bb04f21f3c3b880c90a7614e4612862c800b04d4045800d0abe236416587b90006002c03a8a7910fe20940078069000a15ac1b88011806e0192007ca79110a1dc4246871b10fa035c43f87db04f21f446548863092e1e3c06486c50dae16e43d287bb001e0752004c0030d0a18a416a83c301e100160ad828f067a03a40b0832114ea24a434c8a130346005c21780e2800700340058003000a130427980210f720b2c46c855f00be002400a82c7004e009435685b1003a01a401a80130e3a123c1ca8ab310fe220441e88470f1e217c512803f0021007617680d300c9005600482e500be00342af88d905960014001800b017a00640178059132e00940da80150d5a16c438e848f016a2bf4043400980be00342af88d905961ee40018005004213cc260800b00720b1c01380250d5a16c4004815f072a2acc43f8881107a211c42f806f144a0f2c01f803b091e1e3c008c289091e1ab4559887f108e289403788850ee2220442f887d0fce20f415180448013017c01380250b62157c46c87b90042002c00e871d091e004c03480090f1e023c3c5885d10fe15bc2b888390f9609a45ae8010801309fc13e848f0e3a0b1c3dc80d300ca025c0048a25108a2124423883b102e220442e811f17b609a400880ab0a7600c2004c27f04fa123c356804310fe21f44408885107a206442387e710be1dc4077806f0546011c258800900fa15c402040438e3a047c5ed826900f900e602f800d0abe2364165800509e6000c005808b026a01240af8395016a00e401285b1169e21fc3ed88470f1e29cc037848f01720f2c0b184e2807302d41ca82cb02be04d401c8735043a21fc0e587db0402010a01cc3e1016a0b2c0af813509e61a9c01c81cb045e2a3a024c1350116017c006855f11b20b2c3dc8003000a0084260800b003a1c7424780490e6a21fc43e8881110a20f442387e710be1dc402680250b62054c0378a25161a1e3c61582a3007e09e4023804f0ae2146c5ec8041072e043c02885e2809f16c435581a50f560ebc307404d81420012024c2cb0d5a02840124045808e01142b8811517b1011e38e856f08ca146a022c289050e01f40d28271072e011c089807a802b0a3c19e8441002a0af201dc16309b900d60b1811d09be05445ca80de804f009c01d803480871a4401c803b8d9213ea01cc3e116f100d601380e10d21009e2e5802680630ebc258401380260dbc1b68198804f0f845c5806c804313cc310803b07c2172c414401d83521a340944005800a0b2a008c6ab00ee0114008401583821562004c271185a0cd4023400580060034005800502be157c0388395091a0024559887f002a0b9400e82c711b22acc440885f10fe211c41e887d00be1ee4010803b004a16c45128469007e38743f98211050e0a2436286d70f5620343dd81b103a6274c13888948043172c31981e1016602ba00ec2e500be003400580b5017a00643c7802f0a1a00f42d785b1132e0094319801d0cca19a41a584050792096200ec02b040608140e08b6e802b2364002839500122acc44287711102217c038800d0abe123402f87b902be000c005801d002a014c02b804f06520cac310803b0c4e01a200ac2c711b22acc442877110fe211c43e80710abe123402f87b90016008401d80250b62289423480150fe500864128819107a0d5c038855f091a23643dc800b0b9618cc0f0809f0c36020403280350796133c2698573017202fc35e86ab1a621b64013802100d100761ca8ab3110a1dc443f87db06ae1ee405a8135043a1e3c6888aad032a16c42da80c90db2) (ReplayFast.packedGroup 4 0xc006800b011604d400a80250d5a001c03480bd04f218f400086850b8a060c0fb800910fe06ac1948b2c8003007c03a871b14f2000443e40078006001c34285c502e618f41124007802a009404588d9059600142798003001a007c03a871b14f221f40008007016900560028015000500762798629106602941ff401983ee079c0048daf07b20f745798180802b13cc31483e10b8620a2009c2951a360db40c3401182c62b5406084de80131cb41498600800f0a3c19e800d0c7a00dc0e281bb167e272c4038a750346284c01584610df607fc0b684e307de03ec4948606800b000c0068005000e0b9400480110d0a171400982cb11b2157c1ca802502be0d5c356873510fe1f3c00780690c7a07e40f681f70bfe01940e183b90a1a00f421280d101360412008c00d0596157c0388075033e0e542468ab310fe21f43e7800f004201a401285b91111003e31e858a8013000c00b8303000e0014001800d00161ee416588d90abe01c400f8075033e123438d80b7004a004403482ed00ca143401e863d0a5220ac004889d0ad621f44408b430fce213442f827d01d61afc0a0810308260072004c71b052a00240a1887d1406213409183f30281001e0028003001a002c16588d90abe01c42468019072a057c1ab8023002600943568ab310fe)) (q (ReplayFast.packedGroup 3 0x3400180050596236400380010d0a171456381b30c7a005c00c4001803a0094279800f00d20004004839480030d5c13d8000801301d438d801f0d5a0b1c2af87b90982002c181801100260194004836106be008413e827f002a21f442686bf0206104c055401586be0d8438d86ad17b6036c34d86b90eea20343cf879300360052010c2ed091e16e43c78707109e1f540a086bf16ba2a44116820c802b025c176827f0152033c20986bf109e214c42687950f8e216c079838702f21b9c019853907d1002617680750b72007c35687b9000229e412d827d04fe2214208840f0ee2042c19a83330535001e46c82cb000a) (ReplayFast.packedGroup 0 0x5f416b80290e9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h32 h48 h59 h60 h62 h84 h100 h105 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u84 Z1001 84),(R u100 Z1847 100),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z399 65),Z3884,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1229 57),Z2011,Z2782⟩,⟨⟨Z575,(R Z4082 u48 48),Z575,Z575⟩,(R u84 Z1421 84),Z2261,(R u57 Z2926 57)⟩,⟨(R Z786 u96 96),(R Z1585 u96 96),Z2413,Z3380⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3716,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1045,Z1884,Z2647⟩,⟨⟨Z453,(R Z3974 u60 60),Z453,Z453⟩,Z1269,Z2128,Z2802⟩,⟨⟨Z613,(R Z4121 u62 62),Z613,Z613⟩,(R Z1477 u125 125),Z2301,(R u57 Z3122 57)⟩,⟨(R u65 Z830 65),(R u65 Z1673 65),(R u128 Z2471 128),Z3465⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3783,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1099 70),(R u6 Z1920 6),(R u84 Z2691 84)⟩,⟨⟨Z480,Z4025,Z480,Z480⟩,(R Z1319 u122 122),Z2170,Z2838⟩,⟨⟨(R u70 Z661 70),(R Z4140 u48 48),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1517,Z2357,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u84 Z882 84),(R u100 Z1730 100),(R u57 Z2506 57),Z3521⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3830,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),(R u7 Z1965 7),Z2745⟩,⟨⟨Z519,(R Z4061 u62 62),Z519,Z519⟩,(R Z1373 u123 123),(R (R Z2220 u105 105) u123 123),Z2872⟩,⟨⟨(R u71 Z714 71),(R Z4156 u62 62),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1544 32),Z2377,Z3320⟩,⟨(R u84 Z933 84),(R u100 Z1780 100),Z2560,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1013,(R u100 Z1851 100),Z2594⟩,⟨⟨(R u65 Z411 65),Z3919,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1235 57),(R u100 Z2048 100),Z2786⟩,⟨⟨Z579,Z4086,Z579,Z579⟩,Z1451,Z2265,(R u121 Z2943 121)⟩,⟨Z792,(R (R u32 Z1609 32) u64 64),Z2421,Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3722,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1057,Z1892,(R u100 Z2676 100)⟩,⟨⟨Z460,(R Z3999 u48 48),Z460,Z460⟩,Z1277,Z2138,Z2807⟩,⟨⟨Z622,Z4125,Z622,Z622⟩,Z1481,Z2311,(R u128 Z3199 128)⟩,⟨Z840,(R u65 Z1685 65),(R u128 Z2478 128),Z3472⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3789,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1105,(R u70 Z1938 70),Z2721⟩,⟨⟨Z490,(R Z4030 u62 62),Z490,Z490⟩,Z1324,Z2183,Z2845⟩,⟨⟨(R u70 Z670 70),(R (R Z4144 u48 48) u60 60),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1529 u96 96),Z2361,(R u128 Z3296 128)⟩,⟨Z896,Z1744,(R u121 Z2523 121),Z3559⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3839,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1155 71),(R u7 Z1976 7),(R Z2751 u125 125)⟩,⟨⟨Z525,Z4067,Z525,Z525⟩,Z1378,Z2227,(R Z2884 u64 64)⟩,⟨⟨(R u71 Z726 71),(R Z4160 u62 62),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1552,Z2382,Z3327⟩,⟨Z950,Z1798,Z2565,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3691,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1027 u5 5),Z1866,(R Z2620 u59 59)⟩,⟨⟨Z425,(R Z3934 u60 60),Z425,Z425⟩,(R u121 Z1251 121),(R u57 Z2072 57),Z2791⟩,⟨⟨Z586,Z4113,Z586,Z586⟩,Z1459,(R u100 Z2269 100),(R u57 Z2956 57)⟩,⟨(R u1 Z804 1),Z1640,Z2427,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3749,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1074 6),(R Z1903 u69 69),(R u84 Z2682 84)⟩,⟨⟨Z469,(R Z4011 u62 62),Z469,Z469⟩,Z1293,Z2142,Z2814⟩,⟨⟨(R Z631 u69 69),(R Z4129 u60 60),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1487,(R Z2326 u125 125),Z3227⟩,⟨(R Z866 u20 20),Z1710,(R u57 Z2490 57),Z3495⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3806,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1118 7),(R u70 Z1946 70),Z2726⟩,⟨⟨Z503,Z4052,Z503,Z503⟩,(R Z1346 u59 59),(R Z2193 u59 59),Z2850⟩,⟨⟨(R u70 Z677 70),Z4148,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1534,Z2366,(R u128 Z3307 128)⟩,⟨Z916,Z1763,(R u121 Z2531 121),Z3568⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3861,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1172 32),(R u71 Z1993 71),Z2756⟩,⟨⟨Z530,Z4071,Z530,Z530⟩,Z1404,Z2253,Z2908⟩,⟨⟨(R u71 Z732 71),Z4164,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1573,Z2398,Z3339⟩,⟨(R u84 Z991 84),(R u100 Z1831 100),Z2573,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3710,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1037,(R Z1876 u5 5),(R Z2642 u123 123)⟩,⟨⟨Z440,Z3959,Z440,Z440⟩,(R u121 Z1258 121),(R u57 Z2080 57),Z2796⟩,⟨⟨(R Z601 u5 5),Z4117,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1466,Z2294,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u65 Z821 65),(R u1 Z1655 1),Z2433,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1091 70),(R u6 Z1912 6),(R u100 Z2687 100)⟩,⟨⟨Z474,Z4018,Z474,Z474⟩,Z1307,(R (R Z2164 u105 105) u122 122),Z2823⟩,⟨⟨(R u6 Z647 6),Z4135,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1512,Z2334,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u84 Z875 84),(R u100 Z1722 100),(R u57 Z2499 57),Z3501⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3826,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1139 71),(R u70 Z1951 70),Z2736⟩,⟨⟨Z510,Z4057,Z510,Z510⟩,Z1353,Z2203,Z2856⟩,⟨⟨(R u7 Z691 7),Z4152,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1539 32),Z2371,(R u128 (R Z3315 u96 96) 128)⟩,⟨(R u84 Z926 84),(R u100 Z1774 100),Z2544,Z3574⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3880,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1220 57),(R u71 Z2002 71),Z2765⟩,⟨⟨Z556,(R Z4075 u62 62),Z556,Z556⟩,Z1411,(R u100 Z2257 100),(R u57 Z2918 57)⟩,⟨(R u32 Z751 32),Z1579,Z2409,Z3372⟩,⟨(R u84 Z995 84),(R u100 Z1840 100),Z2580,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z1002 84),(R u100 Z1848 100),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z402 65),Z3885,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1231 57),(R (R Z2033 u36 36) u48 48),Z2783⟩,⟨⟨Z576,Z4083,Z576,Z576⟩,Z1428,Z2262,(R u57 Z2927 57)⟩,⟨(R Z789 u96 96),(R u32 Z1589 32),Z2415,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3718,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1048,Z1886,Z2648⟩,⟨⟨Z454,(R Z3975 u62 62),Z454,Z454⟩,Z1271,Z2130,Z2803⟩,⟨⟨Z616,Z4122,Z616,Z616⟩,(R Z1478 u125 125),Z2302,(R u57 Z3123 57)⟩,⟨(R u65 Z832 65),(R u65 Z1676 65),(R u128 Z2473 128),Z3467⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3784,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1100 70),(R u6 Z1921 6),(R u100 (R u84 Z2692 84) 100)⟩,⟨⟨Z481,Z4026,Z481,Z481⟩,(R Z1320 u122 122),Z2175,Z2839⟩,⟨⟨(R u70 Z664 70),(R Z4141 u48 48),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1525,Z2358,(R u128 Z3291 128)⟩,⟨(R u84 Z884 84),(R u100 Z1731 100),(R u121 Z2516 121),Z3524⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3833,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1150 71),(R u7 Z1967 7),(R Z2747 u125 125)⟩,⟨⟨Z521,Z4062,Z521,Z521⟩,(R Z1374 u123 123),(R Z2221 u123 123),(R Z2880 u64 64)⟩,⟨⟨(R u71 Z720 71),Z4157,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1547,Z2378,Z3321⟩,⟨Z937,Z1784,Z2562,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1019,Z1852,(R Z2615 u59 59)⟩,⟨⟨(R Z417 u105 105),(R Z3923 u48 48),(R Z417 u105 105),(R Z417 u105 105)⟩,Z1237,Z2061,Z2787⟩,⟨⟨Z580,(R Z4087 u60 60),Z580,Z580⟩,Z1455,(R u100 Z2266 100),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u1 Z795 1),(R (R u32 Z1610 32) u64 64),Z2422,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1060 6),Z1895,(R u84 Z2677 84)⟩,⟨⟨Z463,(R Z4000 u48 48),Z463,Z463⟩,Z1290,Z2139,Z2808⟩,⟨⟨Z625,Z4126,Z625,Z625⟩,(R u32 Z1482 32),Z2317,(R u128 Z3200 128)⟩,⟨Z845,(R Z1687 u105 105),(R u128 Z2481 128),Z3488⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3791,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1110,(R u70 Z1940 70),Z2722⟩,⟨⟨Z493,Z4031,Z493,Z493⟩,Z1325,Z2185,Z2846⟩,⟨⟨(R u70 Z673 70),(R (R Z4145 u48 48) u62 62),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1530 u96 96),Z2362,(R u128 Z3301 128)⟩,⟨Z898,Z1746,(R u121 Z2525 121),Z3563⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3840,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1156 71),(R u7 Z1978 7),(R Z2752 u125 125)⟩,⟨⟨Z526,Z4068,Z526,Z526⟩,(R u32 Z1381 32),Z2250,(R Z2885 u64 64)⟩,⟨⟨(R u71 Z727 71),Z4161,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1553,Z2394,Z3328⟩,⟨(R u84 Z980 84),(R u100 Z1826 100),Z2566,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,Z1869,Z2632⟩,⟨⟨Z431,(R Z3935 u62 62),Z431,Z431⟩,(R u121 Z1252 121),(R u57 Z2074 57),Z2792⟩,⟨⟨Z590,Z4114,Z590,Z590⟩,Z1460,Z2276,(R u128 Z3095 128)⟩,⟨(R u1 Z806 1),(R u1 Z1644 1),Z2429,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1076 6),(R Z1904 u69 69),(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨Z471,(R Z4012 u62 62),Z471,Z471⟩,Z1294,Z2143,Z2815⟩,⟨⟨Z633,(R Z4130 u62 62),Z633,Z633⟩,(R u32 Z1492 32),(R (R Z2327 u105 105) u125 125),(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z868 u20 20),(R Z1716 u36 36),(R u57 Z2493 57),Z3496⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3808,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1122 7),(R u70 Z1947 70),Z2729⟩,⟨⟨Z504,Z4053,Z504,Z504⟩,(R Z1347 u59 59),(R Z2194 u59 59),Z2853⟩,⟨⟨(R u70 Z679 70),Z4149,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1535 32),Z2367,(R u128 (R Z3312 u96 96) 128)⟩,⟨(R Z919 u20 20),(R Z1768 u36 36),(R u121 Z2532 121),Z3569⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3866,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1178 32),(R u71 Z1997 71),Z2757⟩,⟨⟨Z548,Z4072,Z548,Z548⟩,Z1405,(R u100 Z2254 100),(R u57 Z2915 57)⟩,⟨⟨Z735,(R (R Z4165 u60 60) u62 62),Z735,Z735⟩,Z1575,Z2399,Z3341⟩,⟨(R u84 Z992 84),(R u100 Z1834 100),Z2574,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3712,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1039,Z1880,(R Z2644 u123 123)⟩,⟨⟨Z448,(R Z3963 u48 48),Z448,Z448⟩,(R u121 Z1260 121),(R u57 Z2081 57),Z2797⟩,⟨⟨Z609,Z4118,Z609,Z609⟩,Z1468,Z2297,(R u57 Z3116 57)⟩,⟨(R u65 Z824 65),(R u1 Z1659 1),(R u128 Z2464 128),Z3443⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3776,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u70 Z1093 70),(R u6 Z1914 6),(R u84 Z2688 84)⟩,⟨⟨Z475,Z4021,Z475,Z475⟩,Z1312,(R (R Z2166 u105 105) u122 122),Z2824⟩,⟨⟨(R u6 Z648 6),(R Z4137 u60 60),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1513,Z2336,(R Z3237 u59 59)⟩,⟨Z876,Z1724,(R u57 Z2502 57),Z3505⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3827,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1142 71),Z1952,Z2738⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,(R Z1370 u123 123),Z2214,Z2857⟩,⟨⟨(R u7 Z697 7),Z4153,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1540 32),Z2372,Z3317⟩,⟨(R u84 Z928 84),(R u100 Z1775 100),Z2545,Z3575⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3881,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1223 57),(R u71 Z2003 71),Z2766⟩,⟨⟨Z561,Z4076,Z561,Z561⟩,(R u84 Z1415 84),(R u100 Z2258 100),(R u57 Z2923 57)⟩,⟨(R Z761 u48 48),(R Z1582 u96 96),Z2410,Z3373⟩,⟨(R u84 Z998 84),(R u100 Z1841 100),Z2583,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z1003 84),(R u100 Z1849 100),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z405 65),Z3886,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1232 57),(R u100 Z2038 100),Z2784⟩,⟨⟨Z577,Z4084,Z577,Z577⟩,Z1433,(R u100 Z2263 100),(R u57 Z2928 57)⟩,⟨(R Z790 u96 96),(R u32 Z1592 32),Z2419,Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3719,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1051 u69 69),Z1889,Z2674⟩,⟨⟨Z457,(R Z3976 u62 62),Z457,Z457⟩,Z1274,Z2131,Z2805⟩,⟨⟨Z618,Z4123,Z618,Z618⟩,(R Z1479 u125 125),Z2304,(R u57 Z3124 57)⟩,⟨(R u65 Z834 65),(R u65 Z1679 65),(R u128 Z2475 128),Z3469⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3786,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1102 70),(R u6 Z1923 6),(R u100 (R u84 Z2693 84) 100)⟩,⟨⟨Z484,Z4028,Z484,Z484⟩,(R Z1321 u122 122),Z2177,Z2843⟩,⟨⟨(R u70 Z667 70),(R Z4142 u48 48),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1526,Z2359,(R u128 Z3293 128)⟩,⟨(R u84 Z886 84),(R u100 Z1733 100),(R u121 Z2519 121),Z3525⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3835,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1152 71),(R u7 Z1971 7),(R Z2748 u125 125)⟩,⟨⟨Z522,Z4063,Z522,Z522⟩,Z1375,(R (R Z2222 u105 105) u123 123),(R Z2881 u64 64)⟩,⟨⟨(R u71 Z721 71),Z4158,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1549,Z2379,Z3323⟩,⟨Z939,Z1786,Z2563,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1022,Z1855,(R Z2616 u59 59)⟩,⟨⟨Z421,(R Z3924 u48 48),Z421,Z421⟩,(R u121 Z1246 121),(R u57 Z2067 57),Z2788⟩,⟨⟨Z583,(R Z4088 u62 62),Z583,Z583⟩,Z1456,(R u100 Z2267 100),(R u57 Z2954 57)⟩,⟨(R u1 Z798 1),(R (R u32 Z1612 32) u64 64),Z2424,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1063 6),(R Z1900 u69 69),Z2678⟩,⟨⟨Z466,(R Z4009 u60 60),Z466,Z466⟩,Z1291,Z2140,Z2811⟩,⟨⟨(R Z627 u69 69),Z4127,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1483 32),(R (R Z2323 u105 105) u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨Z854,Z1693,Z2483,Z3489⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3803,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1113 7),(R u70 Z1941 70),Z2723⟩,⟨⟨Z495,Z4048,Z495,Z495⟩,(R Z1344 u59 59),Z2188,Z2847⟩,⟨⟨(R u70 Z674 70),(R Z4146 u48 48),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1531 u96 96),Z2363,(R u128 Z3302 128)⟩,⟨Z911,Z1758,(R u121 Z2528 121),Z3564⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3841,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1158,(R u71 Z1988 71),Z2753⟩,⟨⟨Z527,(R Z4069 u48 48),Z527,Z527⟩,(R u32 Z1387 32),(R u100 Z2251 100),(R u128 Z2887 128)⟩,⟨⟨(R u71 Z729 71),(R Z4162 u60 60),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1571,Z2395,Z3333⟩,⟨(R u84 Z985 84),(R u100 Z1828 100),Z2567,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1034,(R Z1874 u5 5),Z2639⟩,⟨⟨Z433,(R Z3936 u62 62),Z433,Z433⟩,(R u121 Z1255 121),(R u57 Z2076 57),Z2793⟩,⟨⟨Z596,(R Z4115 u48 48),Z596,Z596⟩,Z1462,Z2287,(R u128 Z3096 128)⟩,⟨(R u1 Z808 1),(R u1 Z1647 1),Z2431,Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1086 70),Z1905,Z2684⟩,⟨⟨Z472,Z4016,Z472,Z472⟩,Z1295,Z2154,Z2817⟩,⟨⟨(R u6 Z638 6),Z4131,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1493 32),(R (R Z2328 u105 105) u125 125),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u84 Z872 84),(R u100 Z1720 100),(R u57 Z2496 57),Z3498⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3809,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1127 7),(R u70 Z1949 70),Z2730⟩,⟨⟨Z506,(R Z4055 u48 48),Z506,Z506⟩,(R Z1348 u59 59),(R Z2196 u59 59),Z2854⟩,⟨⟨Z682,(R Z4150 u60 60),Z682,Z682⟩,(R u32 Z1536 32),Z2368,(R u128 (R Z3313 u96 96) 128)⟩,⟨(R Z921 u20 20),(R Z1769 u36 36),Z2537,Z3570⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3868,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1213 u96 96),(R u71 Z1999 71),Z2759⟩,⟨⟨Z550,Z4073,Z550,Z550⟩,(R u84 Z1409 84),Z2255,(R u57 Z2916 57)⟩,⟨⟨Z739,(R Z4166 u60 60),Z739,Z739⟩,Z1576,Z2401,Z3351⟩,⟨(R u84 Z993 84),(R u100 Z1837 100),Z2577,Z3623⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3713,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1041,Z1881,(R Z2645 u123 123)⟩,⟨⟨Z450,(R Z3964 u48 48),Z450,Z450⟩,(R u121 Z1261 121),Z2117,Z2800⟩,⟨⟨Z610,Z4119,Z610,Z610⟩,Z1471,Z2299,(R u57 Z3117 57)⟩,⟨(R u65 Z826 65),Z1661,(R u128 Z2467 128),Z3445⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3778,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u70 Z1095 70),(R u6 Z1915 6),(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨Z477,Z4022,Z477,Z477⟩,(R Z1317 u122 122),(R (R Z2167 u105 105) u122 122),Z2833⟩,⟨⟨(R u6 Z650 6),(R Z4138 u62 62),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1514,(R (R Z2353 u48 48) u62 62),(R u128 Z3245 128)⟩,⟨Z878,Z1725,(R u57 Z2503 57),Z3517⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3828,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),Z1958,Z2739⟩,⟨⟨Z513,Z4059,Z513,Z513⟩,(R Z1371 u123 123),(R (R Z2217 u105 105) u123 123),Z2859⟩,⟨⟨(R u7 Z701 7),Z4154,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1541 32),Z2374,Z3318⟩,⟨(R u84 Z929 84),(R u100 Z1777 100),Z2548,Z3578⟩⟩,⟨⟨⟨Z391,Z3882,Z391,Z391⟩,(R u57 Z1225 57),(R u71 Z2004 71),Z2780⟩,⟨⟨Z564,Z4079,Z564,Z564⟩,(R u84 Z1416 84),Z2259,(R u57 Z2924 57)⟩,⟨Z772,(R Z1583 u96 96),Z2411,Z3375⟩,⟨(R u84 Z999 84),(R u100 Z1843 100),Z2586,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1004,(R u100 Z1850 100),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z408 65),Z3908,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1234 57),(R u100 Z2042 100),Z2785⟩,⟨⟨Z578,Z4085,Z578,Z578⟩,Z1450,(R u100 Z2264 100),(R (R u57 Z2929 57) u59 59)⟩,⟨(R Z791 u96 96),(R u32 Z1595 32),Z2420,Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3721,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1053 u69 69),Z1890,Z2675⟩,⟨⟨Z459,Z3995,Z459,Z459⟩,Z1275,Z2136,Z2806⟩,⟨⟨Z619,(R Z4124 u48 48),Z619,Z619⟩,(R Z1480 u125 125),Z2306,(R u128 Z3198 128)⟩,⟨(R u65 Z837 65),(R u65 Z1682 65),(R u128 Z2477 128),Z3470⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3787,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),(R u70 Z1935 70),Z2700⟩,⟨⟨Z486,(R Z4029 u60 60),Z486,Z486⟩,Z1322,Z2181,Z2844⟩,⟨⟨(R u70 Z668 70),(R Z4143 u48 48),(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1528 u96 96),Z2360,(R u128 Z3295 128)⟩,⟨Z889,Z1736,(R u121 Z2522 121),Z3540⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3837,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1153 71),(R u7 Z1973 7),(R Z2750 u125 125)⟩,⟨⟨Z524,Z4066,Z524,Z524⟩,(R u32 Z1376 32),Z2223,(R Z2883 u64 64)⟩,⟨⟨(R u71 Z723 71),(R Z4159 u60 60),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1550,Z2381,Z3325⟩,⟨Z942,Z1789,Z2564,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1025 u5 5),Z1860,(R Z2618 u59 59)⟩,⟨⟨Z424,(R Z3933 u60 60),Z424,Z424⟩,(R u121 Z1249 121),(R u57 Z2070 57),Z2790⟩,⟨⟨Z584,Z4089,Z584,Z584⟩,Z1457,Z2268,(R u57 Z2955 57)⟩,⟨(R u1 Z802 1),(R (R u32 Z1613 32) u64 64),Z2425,Z3403⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1069 6),(R Z1901 u69 69),(R u100 Z2681 100)⟩,⟨⟨Z468,(R Z4010 u60 60),Z468,Z468⟩,Z1292,Z2141,Z2813⟩,⟨⟨(R Z628 u69 69),Z4128,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1484 32),(R (R Z2325 u105 105) u125 125),Z3211⟩,⟨Z863,Z1701,Z2488,Z3491⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3805,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1116 7),(R u70 Z1944 70),Z2724⟩,⟨⟨Z500,Z4049,Z500,Z500⟩,(R Z1345 u59 59),(R Z2191 u59 59),Z2849⟩,⟨⟨(R u70 Z676 70),Z4147,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1533 u96 96),Z2365,(R u128 Z3304 128)⟩,⟨Z913,Z1760,(R u121 Z2529 121),Z3566⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3854,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1163,(R u71 Z1991 71),Z2754⟩,⟨⟨Z528,Z4070,Z528,Z528⟩,(R u84 Z1403 84),Z2252,(R u128 Z2899 128)⟩,⟨⟨(R u71 Z730 71),(R Z4163 u62 62),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1572,Z2396,Z3335⟩,⟨(R u84 Z986 84),(R u100 Z1829 100),Z2570,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3708,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1035,(R Z1875 u5 5),(R Z2641 u123 123)⟩,⟨⟨Z437,Z3948,Z437,Z437⟩,(R u121 Z1257 121),(R u57 Z2078 57),Z2794⟩,⟨⟨Z599,Z4116,Z599,Z599⟩,Z1465,Z2289,(R u128 Z3097 128)⟩,⟨(R u1 Z809 1),(R u1 Z1653 1),Z2432,Z3439⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1089 70),(R u6 Z1909 6),(R u100 Z2685 100)⟩,⟨⟨Z473,Z4017,Z473,Z473⟩,Z1301,Z2161,Z2818⟩,⟨⟨(R u6 Z644 6),(R Z4132 u48 48),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1506 u62 62),Z2329,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u84 Z873 84),(R u100 Z1721 100),(R u57 Z2497 57),Z3500⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3823,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1132,(R u70 Z1950 70),Z2733⟩,⟨⟨Z507,Z4056,Z507,Z507⟩,Z1351,Z2201,Z2855⟩,⟨⟨Z686,(R Z4151 u62 62),Z686,Z686⟩,(R u32 Z1538 32),Z2369,(R u128 (R Z3314 u96 96) 128)⟩,⟨(R u84 Z925 84),(R u100 Z1773 100),Z2541,Z3572⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3875,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1216,(R u71 Z2000 71),Z2760⟩,⟨⟨Z551,(R Z4074 u60 60),Z551,Z551⟩,(R u84 Z1410 84),Z2256,(R u57 Z2917 57)⟩,⟨⟨(R u32 Z745 32),(R Z4167 u62 62),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1578,(R Z2404 u48 48),Z3353⟩,⟨(R u84 Z994 84),(R u100 Z1839 100),Z2579,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3715,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1043,Z1883,(R Z2646 u123 123)⟩,⟨⟨Z451,(R Z3973 u60 60),Z451,Z451⟩,Z1263,Z2126,Z2801⟩,⟨⟨Z612,(R Z4120 u60 60),Z612,Z612⟩,(R Z1476 u125 125),Z2300,(R u57 Z3118 57)⟩,⟨(R u65 Z828 65),(R u65 Z1670 65),(R u128 Z2469 128),Z3446⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3780,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1097 70),(R u6 Z1918 6),(R u100 Z2690 100)⟩,⟨⟨Z478,(R Z4024 u48 48),Z478,Z478⟩,(R Z1318 u122 122),(R (R Z2168 u105 105) u122 122),Z2835⟩,⟨⟨(R u6 Z653 6),Z4139,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1516,Z2356,(R u128 Z3247 128)⟩,⟨Z880,Z1727,(R u57 Z2505 57),Z3519⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3829,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1146 71),(R u7 Z1962 7),Z2742⟩,⟨⟨Z516,(R Z4060 u60 60),Z516,Z516⟩,(R Z1372 u123 123),(R (R Z2219 u105 105) u123 123),Z2866⟩,⟨⟨Z709,(R Z4155 u60 60),Z709,Z709⟩,(R u32 Z1543 32),Z2376,Z3319⟩,⟨(R u84 Z931 84),(R u100 Z1778 100),Z2557,Z3579⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3883,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1226 57),Z2005,Z2781⟩,⟨⟨Z565,Z4080,Z565,Z565⟩,Z1417,(R u100 Z2260 100),(R u57 Z2925 57)⟩,⟨Z778,(R Z1584 u96 96),Z2412,Z3376⟩,⟨(R u84 Z1000 84),(R u100 Z1846 100),(R Z2588 u122 122),Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
