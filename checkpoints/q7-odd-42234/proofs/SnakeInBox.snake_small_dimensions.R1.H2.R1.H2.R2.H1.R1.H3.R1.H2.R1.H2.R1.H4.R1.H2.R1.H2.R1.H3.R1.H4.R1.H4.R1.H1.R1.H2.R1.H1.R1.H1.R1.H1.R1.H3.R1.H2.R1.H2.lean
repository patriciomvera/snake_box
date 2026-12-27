import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2458784 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506485) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 12080463924) (lf 99517413531813) (lf 99517413531813)) (lf 46734412128323) (lf 141302345474209)) (node (node (lf 1302673) (lf 3375457) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 136354877866086) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8560226109437932765320) (lf 66527500509225)) (node (node (lf 47832447049751) (lf 11274616837) (lf 47832447049751) (lf 47832447049751)) (lf 11363446580124630417428) (lf 6107619411) (lf 1071986469257216176)) (node (node (lf 2214846487) (lf 11274616849) (lf 2214846487) (lf 2214846487)) (lf 33539064487963) (lf 51133398278219) (lf 3195149))) (node (node (node (lf 73733) (lf 3440961) (lf 73733) (lf 73733)) (node (lf 88859811120685952419553286) (lf 14362001466) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 125908377215173) (lf 7181459491)) (node (node (lf 1319057) (lf 3457383) (lf 1319057) (lf 1319057)) (lf 11879686309) (lf 6241787981) (lf 128108474212521)) (node (node (lf 1253401) (lf 15033171973) (lf 1253401) (lf 1253401)) (lf 11437260579666835947542) (lf 120960776315028) (lf 136904835801273)) (node (node (lf 8191210140627843104918) (lf 15033171985) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 51133398294605) (lf 3162391))) (node (node (node (lf 1630343) (lf 3408201) (lf 1630343) (lf 1630343)) (node (lf 22542605918217) (lf 13422788680) (lf 22542605918217) (lf 22542605918217)) (lf 113812943986883) (lf 129757943210180)) (node (node (lf 15944596496403) (lf 3424627) (lf 15944596496403) (lf 15944596496403)) (lf 91277957943850287122169894) (lf 5436465223) (lf 68726792478821)) (node (node (lf 119309428072601) (lf 10200743943) (lf 119309428072601) (lf 119309428072601)) (lf 66524279136309) (lf 122060287959190) (lf 2105535)) (node (node (lf 1008894837821505680) (lf 109961363914776) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228341791) (lf 123160135041180) (lf 3522847))) (node (node (node (lf 1286289) (lf 3490133) (lf 1286289) (lf 1286289)) (node (lf 128104984289447) (lf 15033172058) (lf 128104984289447) (lf 128104984289447)) (lf 44535120453701) (lf 130857454854342)) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (lf 797232803100295312) (lf 1712209) (lf 1958119)) (node (node (lf 1946378261) (lf 737287) (lf 1946378261) (lf 1946378261)) (lf 66524279021593) (lf 123709622493337) (lf 3252619)) (node (node (lf 55528088969251) (lf 11275026472) (lf 55528088969251) (lf 55528088969251)) (lf 1441185969645944864) (lf 14967038111) (lf 3522857)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 109963377180726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55530505183301) (lf 9445746397716005191840)) (node (node (lf 1433735) (lf 3514795) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 16644014200) (lf 1417261) (lf 1417261)) (lf 1663051) (lf 128108608659625)) (node (node (lf 100615582834835) (lf 12214255621) (lf 100615582834835) (lf 100615582834835)) (lf 103366442524836) (lf 6107586579) (lf 811091)) (node (node (lf 4228112411) (lf 12214255633) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051498) (lf 52232909840411) (lf 3326221))) (node (node (node (lf 1122437) (lf 3391811) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 15435874362) (lf 100617059377319) (lf 100617059377319)) (lf 8412670172895966150788) (lf 59930162520101)) (node (node (lf 1543675923) (lf 3391851) (lf 1543675923) (lf 1543675923)) (lf 15906218149) (lf 7315628109) (lf 136904835670185)) (node (node (lf 18143619751945) (lf 15435874309) (lf 18143619751945) (lf 18143619751945)) (lf 105015777091735) (lf 1761367) (lf 136904768684216)) (node (node (lf 53328528793625) (lf 15435874321) (lf 53328528793625) (lf 53328528793625)) (lf 4094074909) (lf 68725718605853) (lf 3326231))) (node (node (node (lf 79791760533807327459983364) (lf 3539273) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 125358553464916) (lf 57727649128485) (lf 57727649128485)) (lf 127007486189767) (lf 1062977070777794724)) (node (node (lf 46732801122323) (lf 3252619) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 7449731147) (lf 68726792478765)) (node (node (lf 7969822186296669536392) (lf 12080021511) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772715033) (lf 123709622509781) (lf 1958079)) (node (node (lf 2885984291) (lf 123155503644696) (lf 2885984291) (lf 2885984291)) (lf 34638576148511) (lf 53332690034767) (lf 3359011))) (node (node (node (lf 1417349) (lf 3424599) (lf 1417349) (lf 1417349)) (node (lf 101716705222793) (lf 16643981402) (lf 101716705222793) (lf 101716705222793)) (lf 57729796874249) (lf 1071984270166769830)) (node (node (lf 117110136316053) (lf 3539325) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 12396576851988690042896) (lf 1958063)) (node (node (lf 4093878293) (lf 15301640199) (lf 4093878293) (lf 4093878293)) (lf 101717107875993) (lf 136904298930377) (lf 3416479)) (node (node (lf 55528357437477) (lf 11275157544) (lf 55528357437477) (lf 55528357437477)) (lf 4765294659) (lf 53332555735073) (lf 3391789)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 123157516910646) (lf 56627600613411) (lf 56627600613411)) (lf 97926681079912863791333380) (lf 6913040483)) (node (node (lf 1695919) (lf 3391845) (lf 1695919) (lf 1695919)) (lf 3288703013) (lf 12175256455500821782594) (lf 136904835915977)) (node (node (lf 118209782161559) (lf 13422362629) (lf 118209782161559) (lf 118209782161559)) (lf 846777897163456660) (lf 46734814781461) (lf 2039929)) (node (node (lf 6375858207) (lf 13422362641) (lf 6375858207) (lf 6375858207)) (lf 11584834533905444192282) (lf 12765570287955624935450) (lf 3260687))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 116561655005256) (lf 127005338427555) (lf 127005338427555)) (lf 56629748359235) (lf 59930162274341)) (node (node (lf 1812127763) (lf 3211631) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 14027432133) (lf 59930565173323)) (node (node (lf 10330428896601853558792) (lf 16643981317) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 104465954168982) (lf 1540282755446358038) (lf 208915598770268)) (node (node (lf 6509830173) (lf 16643981329) (lf 6509830173) (lf 6509830173)) (lf 68723570810925) (lf 68725987057741) (lf 3473689))) (node (node (node (lf 7379382255801213173892) (lf 3178833) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678582280) (lf 14228095060) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 127008023044291) (lf 61029808136231)) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 100949364644900102929465414) (lf 15906676941)) (node (node (lf 50031738724379) (lf 475143) (lf 50031738724379) (lf 50031738724379)) (lf 3825639449) (lf 123709622509769) (lf 17249018081)) (node (node (lf 3422871587) (lf 136349643374616) (lf 3422871587) (lf 3422871587)) (lf 105015575691422) (lf 52232909938719) (lf 3309861))) (node (node (node (lf 1679533) (lf 3359067) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 15033253984) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12101532530700077006856) (lf 57731273498697)) (node (node (lf 7822230220957683957892) (lf 1089543) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840803) (lf 15101206735) (lf 16040960209)) (node (node (lf 14832345243) (lf 868359) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 8265118743802991411352) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 12080070708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6644359235) (lf 1585320401457250336) (lf 3178801)))) (node (node (node (node (lf 1597587) (lf 3244351) (lf 1597587) (lf 1597587)) (node (lf 56628003266595) (lf 136351656640566) (lf 56628003266595) (lf 56628003266595)) (lf 125907571876035) (lf 7181492323)) (node (node (lf 270353) (lf 3539301) (lf 270353) (lf 270353)) (lf 7315234853) (lf 5436448843) (lf 15638241481)) (node (node (lf 118209782210711) (lf 14362001413) (lf 118209782210711) (lf 118209782210711)) (lf 30239992635415) (lf 1531274456545656852) (lf 206716307046456)) (node (node (lf 14966595743) (lf 14362001425) (lf 14966595743) (lf 14966595743)) (lf 4094124061) (lf 53332555817045) (lf 3178773))) (node (node (node (lf 581639) (lf 3162439) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 125357748158536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630687883331) (lf 13134568224772871192612)) (node (node (lf 82814444134824463330082835) (lf 3342703) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468971) (lf 15906480325) (lf 13355938164705535475786)) (node (node (lf 101715094462613) (lf 139271) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 122610110881991) (lf 1711436585126035516)) (node (node (lf 123705863954589) (lf 92369177608216) (lf 123705863954589) (lf 123705863954589)) (lf 12684984476) (lf 105180088500219139439820828) (lf 3244315))) (node (node (node (lf 630801) (lf 3375445) (lf 630801) (lf 630801)) (node (lf 92919941079177) (lf 126458199326806) (lf 92919941079177) (lf 92919941079177)) (lf 8486466154191170060422) (lf 13208337187768711561254)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (lf 11215841098488869093392) (lf 14966972615) (lf 61030076833871)) (node (node (lf 10404368998033204142098) (lf 14227767303) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119897) (lf 119311441666201) (lf 3187075)) (node (node (lf 11476983971) (lf 11274764328) (lf 11476983971) (lf 11476983971)) (lf 4094042145) (lf 123710025162911) (lf 3375401))) (node (node (node (lf 647185) (lf 3178845) (lf 647185) (lf 647185)) (node (lf 25841543503907) (lf 15301689444) (lf 25841543503907) (lf 25841543503907)) (lf 119311039013063) (lf 57731273269289)) (node (node (lf 30238650343447) (lf 1089553) (lf 30238650343447) (lf 30238650343447)) (lf 33538661834773) (lf 5839167571) (lf 16040730801)) (node (node (lf 12684861589) (lf 1015815) (lf 12684861589) (lf 12684861589)) (lf 1116994424628740264) (lf 9150593986187708924056) (lf 3227913)) (node (node (lf 125905424130211) (lf 12080332852) (lf 125905424130211) (lf 125905424130211)) (lf 111063963566275) (lf 123710025179345) (lf 3375413))))) (node (node (node (node (node (lf 286739) (lf 3522869) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 136351522422836) (lf 125905692598437) (lf 125905692598437)) (lf 55530505150531) (lf 141302345441489)) (node (node (lf 1433745) (lf 3408225) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 15436054630) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8560262138234951729288) (lf 15638257893)) (node (node (lf 84022336846697872777953286) (lf 11275378728) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11363464594523139899412) (lf 5839151171) (lf 1153052362329948336)) (node (node (lf 4228128799) (lf 11275477032) (lf 4228128799) (lf 4228128799)) (lf 34638576115755) (lf 51133398278171) (lf 3244301))) (node (node (node (lf 172037) (lf 3506497) (lf 172037) (lf 172037)) (node (lf 88859811120685952352403462) (lf 737338) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125908377247941) (lf 106993846205060452603936802)) (node (node (lf 1450129) (lf 3506535) (lf 1450129) (lf 1450129)) (lf 12685025453) (lf 7315529805) (lf 16712016073)) (node (node (lf 18143619768341) (lf 15033475168) (lf 18143619768341) (lf 18143619768341)) (lf 11437233557518980268054) (lf 118761551593620) (lf 140754200363224)) (node (node (lf 1318945) (lf 15033573472) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 68725718605909) (lf 3211543))) (node (node (node (lf 1122313) (lf 3424585) (lf 1122313) (lf 1122313)) (node (lf 57727112241189) (lf 117661971955796) (lf 57727112241189) (lf 57727112241189)) (lf 118210990497987) (lf 129757943210148)) (node (node (lf 29138736029715) (lf 3473779) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 6376005711) (lf 59930565189709)) (node (node (lf 6789122479188201341064) (lf 10201653272) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825655849) (lf 118761685827734) (lf 17248936159)) (node (node (lf 1008894837821472912) (lf 116558433779736) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4228309039) (lf 121510263619740) (lf 3211553))) (node (node (node (lf 1417361) (lf 3539285) (lf 1417361) (lf 1417361)) (node (lf 101716168335497) (lf 15301640282) (lf 101716168335497) (lf 101716168335497)) (lf 40136939708425) (lf 130857454854310)) (node (node (lf 117110136283283) (lf 3441021) (lf 117110136283283) (lf 117110136283283)) (lf 3691421747) (lf 53331750412365) (lf 16040911055)) (node (node (lf 2214830101) (lf 1106010) (lf 2214830101) (lf 2214830101)) (lf 101717107974313) (lf 136903762026697) (lf 3260675)) (node (node (lf 29140078338083) (lf 123156577386536) (lf 29140078338083) (lf 29140078338083)) (lf 1441185969377509408) (lf 1008928926440472734) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 116560447045686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042054213) (lf 9445746397716005126304)) (node (node (lf 1695879) (lf 3539297) (lf 1695879) (lf 1695879)) (lf 3288703019) (lf 58829979623499) (lf 16712016103)) (node (node (lf 118207768879251) (lf 12214902838) (lf 118207768879251) (lf 118207768879251)) (lf 103366442524820) (lf 1744981) (lf 811059)) (node (node (lf 6375596059) (lf 12215001142) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051482) (lf 50033349713947) (lf 3162383))) (node (node (node (lf 1220741) (lf 3457347) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 868410) (lf 127005338443943) (lf 127005338443943)) (lf 8412670172896167501956) (lf 55531981545509)) (node (node (lf 1812111379) (lf 3457387) (lf 1812111379) (lf 1812111379)) (lf 15906349229) (lf 14027432139) (lf 9150634525732254580904)) (node (node (lf 84626873552489231146975240) (lf 15436128358) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 101717107859607) (lf 47834326425623) (lf 1153058409375531192)) (node (node (lf 6509830175) (lf 15436226662) (lf 6509830175) (lf 6509830175)) (lf 8389107765) (lf 53332555767885) (lf 3375385))) (node (node (node (lf 79791760605864921497911300) (lf 3162443) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89462576903014139050622984) (lf 126458065109076) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 127008023060679) (lf 1892455)) (node (node (lf 29139004497941) (lf 3375481) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 6375989319) (lf 68726792429645)) (node (node (lf 7969822190145161576584) (lf 12080701492) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136297) (lf 119311441764553) (lf 1827007)) (node (node (lf 3422855203) (lf 125354526933016) (lf 3422855203) (lf 3422855203)) (lf 11732412989545260630046) (lf 53332690034719) (lf 3178789))) (node (node (node (lf 1679493) (lf 3473751) (lf 1679493) (lf 1679493)) (node (lf 6789194545579406164104) (lf 1015898) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12101532530700077023300) (lf 130857387475110)) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 12396644407632502292496) (lf 16040911055)) (node (node (lf 6241361941) (lf 15301927012) (lf 6241361941) (lf 6241361941)) (lf 136901614297257) (lf 123709622395033) (lf 3449251)) (node (node (lf 55528894308389) (lf 136350717116456) (lf 55528894308389) (lf 55528894308389)) (lf 5033730115) (lf 1585320401457348688) (lf 3457325)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 125356540198966) (lf 30239724216359) (lf 30239724216359)) (lf 97926681115943859833552900) (lf 7181475939)) (node (node (lf 927837191354318982) (lf 3424613) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094042157) (lf 12175328513094859710530) (lf 136904835915945)) (node (node (lf 100615985488019) (lf 13422862408) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 1531274456545771588) (lf 25233924200)) (node (node (lf 86441664369572614550798358) (lf 13422960712) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1548349) (lf 12765561280206010400794) (lf 3293455))) (node (node (node (lf 73735) (lf 3227973) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 117661166649416) (lf 127005875298467) (lf 127005875298467)) (lf 47834058006599) (lf 13134568226422340206660)) (node (node (lf 3422740499) (lf 3244399) (lf 3422740499) (lf 3422740499)) (lf 4228259887) (lf 14832771277) (lf 59930565173291)) (node (node (lf 10330428900450345598984) (lf 16644087928) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 101167352037526) (lf 1540278906820018198) (lf 208915598770236)) (node (node (lf 6509830169) (lf 16644186232) (lf 6509830169) (lf 6509830169)) (lf 68723570810909) (lf 68725987057693) (lf 3490073))) (node (node (node (lf 7379454313395251101828) (lf 3211601) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678565896) (lf 14362034262) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 127008023109831) (lf 13208364209916567371846)) (node (node (lf 83417800140907063963435012) (lf 3473785) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1450033) (lf 14027448519) (lf 15906676909)) (node (node (lf 50031738740763) (lf 1105978) (lf 50031738740763) (lf 50031738740763)) (lf 8120639541) (lf 136904298930391) (lf 2105569)) (node (node (lf 6644097059) (lf 10201563160) (lf 6644097059) (lf 6644097059)) (lf 4228358177) (lf 12913153249393756454942) (lf 3162407))) (node (node (node (lf 918828892453732484) (lf 3391835) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123400) (lf 136354475212896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 114912455614661) (lf 57731273498665)) (node (node (lf 1237015) (lf 1106053) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 15101206733) (lf 16040927441)) (node (node (lf 10805813397) (lf 1106026) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 9150593986187843240088) (lf 3383707)) (node (node (lf 88255274414894044026257412) (lf 109963242962996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 6644392003) (lf 1585320401323032608) (lf 3211569)))) (node (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 12214829110) (lf 56628540137507) (lf 56628540137507)) (lf 125908377182403) (lf 6913024067)) (node (node (lf 401425) (lf 3359079) (lf 401425) (lf 401425)) (lf 7315365933) (lf 5167996997) (lf 15638241449)) (node (node (lf 6715326495144419672198) (lf 14362386518) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307581975) (lf 121510599237781) (lf 206716307046456)) (node (node (lf 12819095703) (lf 14362484822) (lf 12819095703) (lf 12819095703)) (lf 8389107771) (lf 53332555817037) (lf 3195157))) (node (node (node (lf 1122439) (lf 3260743) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 126457259802696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 56630687948871) (lf 13134568226422339960868)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 15906611405) (lf 13355938164705535475754)) (node (node (lf 101715631349911) (lf 1187847) (lf 101715631349911) (lf 101715631349911)) (lf 3825655861) (lf 122610110881943) (lf 1711436585126035516)) (node (node (lf 123705863954585) (lf 98966247473176) (lf 123705863954585) (lf 123705863954585)) (lf 1564735) (lf 105181121531399715726917660) (lf 3277083))) (node (node (node (lf 368669) (lf 3391829) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 14362165334) (lf 128104447402149) (lf 128104447402149)) (lf 8486466157489772093574) (lf 13208364209916567142438)) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (lf 11879702701) (lf 16040714439) (lf 61030076833839)) (node (node (lf 87421711769747) (lf 14228185172) (lf 87421711769747) (lf 87421711769747)) (lf 3825541145) (lf 136903762043033) (lf 3195139)) (node (node (lf 93469629776035) (lf 109962437656616) (lf 93469629776035) (lf 93469629776035)) (lf 11806195463340117327904) (lf 15101321423) (lf 3408169))) (node (node (node (lf 385055) (lf 3277149) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 136354743648356) (lf 58827831877675) (lf 58827831877675)) (lf 119311039013061) (lf 66527500738633)) (node (node (lf 47830836387863) (lf 1187973) (lf 47830836387863) (lf 47830836387863)) (lf 33538661720085) (lf 6107603027) (lf 17248919761)) (node (node (lf 14832345237) (lf 1106044) (lf 14832345237) (lf 14832345237)) (lf 1116994424628641944) (lf 52233044189267) (lf 3260681)) (node (node (lf 99517413499043) (lf 123157382692916) (lf 99517413499043) (lf 99517413499043)) (lf 1613893) (lf 141302345490641) (lf 3391797))))) (node (node (node (node (node (lf 548883) (lf 3359031) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 12080611380) (lf 125906229469349) (lf 125906229469349)) (lf 55531042021443) (lf 9445746397716005191888)) (node (node (lf 1695889) (lf 3440993) (lf 1695889) (lf 1695889)) (node (lf 11678351531) (lf 16643981418) (lf 11678351531) (lf 11678351531)) (lf 8560262142083443769480) (lf 136904835916005)) (node (node (lf 84023517438318590189256710) (lf 12080021509) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363464596172608667668) (lf 5839151123) (lf 1153052362061512880)) (node (node (lf 6375612447) (lf 12080021521) (lf 6375612447) (lf 6375612447)) (lf 34638576115739) (lf 51133398212635) (lf 3260685))) (node (node (node (lf 303109) (lf 3522881) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 15033172026) (lf 100616656707747) (lf 100616656707747)) (lf 7822338331541218279556) (lf 1876069)) (node (node (lf 1712273) (lf 3539303) (lf 1712273) (lf 1712273)) (lf 15906250925) (lf 6241755205) (lf 16712016041)) (node (node (lf 13745439023113) (lf 15301640197) (lf 13745439023113) (lf 13745439023113)) (lf 11437260579666835849238) (lf 120960574849172) (lf 140754200363192)) (node (node (lf 2214846493) (lf 15301640209) (lf 2214846493) (lf 2214846493)) (lf 68723570860061) (lf 51133398294557) (lf 3227927))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128487) (lf 14227816532) (lf 57727649128487) (lf 57727649128487)) (lf 127007083520195) (lf 127558718357668)) (node (node (lf 46730922074131) (lf 3506547) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 5302214727) (lf 59930565189677)) (node (node (lf 7969714099905612644488) (lf 11274616839) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825655833) (lf 999917878962077846) (lf 17248805055)) (node (node (lf 1335331) (lf 117657945423896) (lf 1335331) (lf 1335331)) (lf 4228309023) (lf 1826911) (lf 3244321))) (node (node (node (lf 1679505) (lf 3359063) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 15435874394) (lf 128105521160359) (lf 128105521160359)) (lf 44535120453641) (lf 1071984270166769830)) (node (node (lf 99516339658901) (lf 3473789) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 53331750412361) (lf 16040911023)) (node (node (lf 4093911069) (lf 15033171975) (lf 4093911069) (lf 4093911069)) (lf 101717107974297) (lf 119311307448473) (lf 3326211)) (node (node (lf 55528894275619) (lf 125355600674856) (lf 55528894275619) (lf 55528894275619)) (lf 1441184869865881632) (lf 1843297) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (lf 55531042086981) (lf 9445746397715736690848)) (node (node (lf 1433759) (lf 3342691) (lf 1433759) (lf 1433759)) (lf 3020251173) (lf 58829979639883) (lf 15638257865)) (node (node (lf 100615985504407) (lf 475141) (lf 100615985504407) (lf 100615985504407)) (lf 101167217803412) (lf 51132995625029) (lf 679987)) (node (node (lf 4228112407) (lf 475153) (lf 4228112407) (lf 4228112407)) (lf 11584834534455803985946) (lf 12765570287955625001034) (lf 3211535))) (node (node (node (lf 1351813) (lf 3490115) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 16643981370) (lf 127005875314855) (lf 127005875314855)) (lf 1630279) (lf 59930430971941)) (node (node (lf 3422724115) (lf 3342701) (lf 3422724115) (lf 3422724115)) (lf 8707709976289488486564) (lf 14832738507) (lf 61030211084363)) (node (node (lf 10330320810210796666888) (lf 868357) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105015642742935) (lf 1540282755446358086) (lf 1153058409375531192)) (node (node (lf 2214830105) (lf 868369) (lf 2214830105) (lf 2214830105)) (lf 8389107757) (lf 68725987057749) (lf 3408153))) (node (node (node (lf 110512261243017) (lf 3342667) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582308) (lf 14227947604) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 118211393151171) (lf 61029942616135)) (node (node (lf 46731190542357) (lf 3408249) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 7449731143) (lf 68726792429613)) (node (node (lf 7969822190145161560200) (lf 12214255623) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136281) (lf 136903762043093) (lf 140753462083774)) (node (node (lf 6644080675) (lf 126454038577176) (lf 6644080675) (lf 6644080675)) (lf 12819292335) (lf 53332690001999) (lf 3195173))) (node (node (node (lf 1417373) (lf 3490135) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 125359358771296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12101532526851584983048) (lf 1908841)) (node (node (lf 6641530511650192507012) (lf 57349) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3691405347) (lf 114912858317001) (lf 16040911023)) (node (node (lf 6241624093) (lf 15435874311) (lf 6241624093) (lf 6241624093)) (lf 136901614297241) (lf 136904298930329) (lf 3482023)) (node (node (lf 55528894341157) (lf 11275305000) (lf 55528894341157) (lf 55528894341157)) (lf 5570601027) (lf 1585320401457348640) (lf 3440943)))) (node (node (node (node (lf 1597575) (lf 3440955) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 126456051843126) (lf 56628003282983) (lf 56628003282983)) (lf 112713432342723) (lf 6778806339)) (node (node (lf 1187857) (lf 3457381) (lf 1187857) (lf 1187857)) (lf 7315267629) (lf 13826097355) (lf 128108608430249)) (node (node (lf 118208171532435) (lf 14227767301) (lf 118208171532435) (lf 118208171532435)) (lf 31339772796951) (lf 1531274456545771540) (lf 206716307046456)) (node (node (lf 10805829783) (lf 14227767313) (lf 10805829783) (lf 10805829783)) (lf 4094124085) (lf 12765570287405265141786) (lf 3326223))) (node (node (node (lf 188423) (lf 3260741) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 13422510152) (lf 127005875364007) (lf 127005875364007)) (lf 56630151028807) (lf 13134568226422340206628)) (node (node (lf 3422773267) (lf 3285391) (lf 3422773267) (lf 3422773267)) (lf 7449485359) (lf 15906513101) (lf 61030076801067)) (node (node (lf 10330428900450345582600) (lf 1015813) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 855785096552431766) (lf 1540282755446259734) (lf 208915598639164)) (node (node (lf 87046200935750735069642768) (lf 1015825) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12685050028) (lf 68725718556749) (lf 3522841))) (node (node (node (lf 237585) (lf 3260753) (lf 237585) (lf 237585)) (node (lf 97318121824421) (lf 123159664394326) (lf 97318121824421) (lf 97318121824421)) (lf 7896134315035445444742) (lf 13208364209916567371814)) (node (node (lf 83418980732527781374738436) (lf 3506553) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719401) (lf 16040730831) (lf 130307430383788)) (node (node (lf 50031738707987) (lf 13422362631) (lf 50031738707987) (lf 50031738707987)) (lf 31339638497305) (lf 123709622509721) (lf 17249018081)) (node (node (lf 87650737709102135901454371) (lf 98967321215016) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228259873) (lf 123710025162959) (lf 3211559))) (node (node (node (lf 253969) (lf 3440987) (lf 253969) (lf 253969)) (node (lf 8560118009301034107016) (lf 15033401440) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 119310502125765) (lf 66527500755017)) (node (node (lf 30238247673875) (lf 139269) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 15101206729) (lf 16040927409)) (node (node (lf 12684894365) (lf 16643981319) (lf 12684894365) (lf 12684894365)) (lf 136901614182553) (lf 9150562459341049888920) (lf 3178761)) (node (node (lf 88255274414894044227608580) (lf 116560312827956) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 97322144410151951708749891) (lf 123710025212113) (lf 3244337)))) (node (node (node (node (lf 873787397950718084) (lf 3375425) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540203047) (lf 13422362682) (lf 56628540203047) (lf 56628540203047)) (lf 117111747322053) (lf 6913024035)) (node (node (lf 663569) (lf 3408231) (lf 663569) (lf 663569)) (lf 90673421238059478307651620) (lf 7315497035) (lf 136904835899593)) (node (node (lf 7895918115861830975622) (lf 737285) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 93694038668630720082395158) (lf 119311307415701) (lf 141303956185273)) (node (node (lf 14966579351) (lf 737297) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 68725987057755) (lf 3227925))) (node (node (node (lf 1237127) (lf 3342663) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 13422641224) (lf 1384489) (lf 1384489)) (lf 98530627489893313900199942) (lf 130307766132901)) (node (node (lf 84672462880915) (lf 3359091) (lf 84672462880915) (lf 84672462880915)) (lf 7449468967) (lf 1695823) (lf 13355929156955920744490)) (node (node (lf 119307817394327) (lf 1105937) (lf 119307817394327) (lf 119307817394327)) (lf 31339772813353) (lf 122609976533143) (lf 2105583)) (node (node (lf 123705863938201) (lf 100065759117336) (lf 123705863938201) (lf 123705863938201)) (lf 4228341815) (lf 123709890928845) (lf 3490077))) (node (node (node (lf 630829) (lf 3424597) (lf 630829) (lf 630829)) (node (lf 101716705222823) (lf 136353804124246) (lf 101716705222823) (lf 101716705222823)) (lf 8486466157489704943750) (lf 13208364209366475784230)) (node (node (lf 117108257235091) (lf 3375485) (lf 117108257235091) (lf 117108257235091)) (lf 11879702697) (lf 16040845519) (lf 1648378493627121710)) (node (node (lf 10604478619) (lf 14362001415) (lf 10604478619) (lf 10604478619)) (lf 8120639529) (lf 123709622493385) (lf 3219847)) (node (node (lf 1351717) (lf 116559507521576) (lf 1351717) (lf 1351717)) (lf 1441185969646010416) (lf 15101321375) (lf 3424553))) (node (node (node (lf 647199) (lf 3162463) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 15301836900) (lf 58827831894059) (lf 58827831894059)) (lf 8560262142083443769540) (lf 66527500738601)) (node (node (lf 47832447000599) (lf 10200743941) (lf 47832447000599) (lf 47832447000599)) (lf 11363464596172608782372) (lf 5704933443) (lf 1153052362330144976)) (node (node (lf 14832607389) (lf 10200743953) (lf 14832607389) (lf 14832607389)) (lf 1116994424494424216) (lf 52233044189259) (lf 3326217)) (node (node (lf 125905692565667) (lf 125356405981236) (lf 125905692565667) (lf 125905692565667)) (lf 46734143692867) (lf 141302345474265) (lf 3424565))))) (node (node (node (node (node (lf 548899) (lf 3408183) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 12214288438) (lf 125906229502117) (lf 125906229502117)) (lf 46734412161093) (lf 8302034753247350751392)) (node (node (lf 1302663) (lf 3490145) (lf 1302663) (lf 1302663)) (node (lf 11678343330) (lf 1015914) (lf 11678343330) (lf 11678343330)) (lf 8560262142083443753096) (lf 128108608659657)) (node (node (lf 84023517546408279781031942) (lf 12080685108) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101716973625493) (lf 6107586627) (lf 1153051262549885104)) (node (node (lf 2080595991) (lf 12080783412) (lf 2080595991) (lf 2080595991)) (lf 34638576050203) (lf 52232909905947) (lf 3293453))) (node (node (node (lf 565253) (lf 3547567) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 15301640250) (lf 127004935774371) (lf 127004935774371)) (lf 8412634141899923931268) (lf 59930162520133)) (node (node (lf 1204243) (lf 3359083) (lf 1204243) (lf 1204243)) (lf 12684992677) (lf 7315497029) (lf 15638012073)) (node (node (lf 18143619768329) (lf 15301910628) (lf 18143619768329) (lf 18143619768329)) (lf 105015777091751) (lf 990910679573102740) (lf 140754200232120)) (node (node (lf 2214846489) (lf 15302008932) (lf 2214846489) (lf 2214846489)) (lf 4094074925) (lf 68725718605901) (lf 3277079))) (node (node (node (lf 79790579942186610048679940) (lf 3490121) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 123159530176596) (lf 26940786647049) (lf 26940786647049)) (lf 118211393167559) (lf 129757741613220)) (node (node (lf 29139004465171) (lf 3539315) (lf 29139004465171) (lf 29139004465171)) (lf 16040468655) (lf 6375989323) (lf 68726792478797)) (node (node (lf 7969822190145161576596) (lf 11275395112) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8120639543) (lf 122060220711062) (lf 1958111)) (node (node (lf 2617548835) (lf 10201284632) (lf 2617548835) (lf 2617548835)) (lf 34638576148527) (lf 53332690034775) (lf 3277089))) (node (node (node (lf 1286277) (lf 3408215) (lf 1286277) (lf 1286277)) (node (lf 128104447385737) (lf 868442) (lf 128104447385737) (lf 128104447385737)) (lf 44535120437257) (lf 127558852591782)) (node (node (lf 117108525703317) (lf 3506557) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 53331750395977) (lf 1958095)) (node (node (lf 6241394717) (lf 15033491552) (lf 6241394717) (lf 6241394717)) (lf 136901614297269) (lf 136903762026649) (lf 3350935)) (node (node (lf 29140078370853) (lf 126455112319016) (lf 29140078370853) (lf 29140078370853)) (lf 1597507) (lf 53332690051153) (lf 3309867)))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 30239321546787) (lf 12214550582) (lf 30239321546787) (lf 30239321546787)) (lf 97926090784102505085681668) (lf 9445746396616225063072)) (node (node (lf 1695903) (lf 3375461) (lf 1695903) (lf 1695903)) (lf 7315234859) (lf 58829979607107) (lf 15638257833)) (node (node (lf 118208171548823) (lf 1089594) (lf 118208171548823) (lf 118208171548823)) (lf 103366241058964) (lf 51132995624981) (lf 203416228479026)) (node (node (lf 6375596055) (lf 1187898) (lf 6375596055) (lf 6375596055)) (lf 11584825526706189451290) (lf 12765570287955625000986) (lf 3244303))) (node (node (node (lf 1613957) (lf 3178821) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 1015866) (lf 100617059360931) (lf 100617059360931)) (lf 47833655337027) (lf 57731139018789)) (node (node (lf 5570207763) (lf 3162479) (lf 5570207763) (lf 5570207763)) (lf 1433647) (lf 15906480331) (lf 61030211084331)) (node (node (lf 10330428900450345598996) (lf 1089642) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 104465954168998) (lf 12617996332616565440534) (lf 68726792364093)) (node (node (lf 53328528777241) (lf 1187946) (lf 53328528777241) (lf 53328528777241)) (lf 8389107741) (lf 53332555767837) (lf 3424537))) (node (node (node (lf 6198790635083801870468) (lf 3359055) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826474012186542088) (lf 136353669906516) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127007486173379) (lf 57731273252903)) (node (node (lf 46732801155093) (lf 3424633) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 7449862223) (lf 13429720636300764741676)) (node (node (lf 1269787) (lf 12214919222) (lf 1269787) (lf 1269787)) (lf 3825639465) (lf 119311441764505) (lf 2105593)) (node (node (lf 2886000675) (lf 10201415704) (lf 2886000675) (lf 2886000675)) (lf 12819292319) (lf 52232909938767) (lf 3227941))) (node (node (node (lf 1679517) (lf 3539287) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 126458870415456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12101532530700077023240) (lf 66527500755045)) (node (node (lf 7822122132367603810436) (lf 1105925) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405331) (lf 14027448521) (lf 16040960233)) (node (node (lf 85837127663781805736280084) (lf 15436144742) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101716973658265) (lf 136903761928345) (lf 3514795)) (node (node (lf 88253503491431971867082756) (lf 100067638165556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6644342851) (lf 12986944728738600452128) (lf 3522863)))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 12214681654) (lf 56628540153895) (lf 56628540153895)) (lf 117111478853827) (lf 6778806307)) (node (node (lf 139273) (lf 3506533) (lf 139273) (lf 139273)) (lf 4094009381) (lf 13691871426) (lf 16712016101)) (node (node (lf 118209782145171) (lf 14228168788) (lf 118209782145171) (lf 118209782145171)) (lf 31339772698647) (lf 1531270608053633044) (lf 25233924152)) (node (node (lf 12819112095) (lf 14228267092) (lf 12819112095) (lf 12819112095)) (lf 4094124077) (lf 1810525) (lf 3391763))) (node (node (node (lf 319495) (lf 3342661) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 123158724870216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630687899719) (lf 13134550210374361710628)) (node (node (lf 5570256915) (lf 3309935) (lf 5570256915) (lf 5570256915)) (lf 4228243499) (lf 14832738501) (lf 58830516477995)) (node (node (lf 88520954929301) (lf 1089660) (lf 88520954929301) (lf 88520954929301)) (lf 104465886920854) (lf 12617996332616565440534) (lf 1711436585126035516)) (node (node (lf 88521357631641) (lf 1187964) (lf 88521357631641) (lf 88521357631641)) (lf 12685050012) (lf 68725718556701) (lf 3162395))) (node (node (node (lf 368657) (lf 3342673) (lf 368657) (lf 368657)) (node (lf 101716168335525) (lf 125358687682646) (lf 101716168335525) (lf 101716168335525)) (lf 8486430125394151096454) (lf 108202919607636519910162470)) (node (node (lf 83418980840616371454885892) (lf 3539321) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3288703017) (lf 16040714443) (lf 1957999)) (node (node (lf 10404224882845128286226) (lf 13422878792) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119913) (lf 136903762043081) (lf 3162371)) (node (node (lf 11208532131) (lf 100066832859176) (lf 11208532131) (lf 11208532131)) (lf 4094107681) (lf 15101321431) (lf 3227943))) (node (node (node (lf 385041) (lf 3490139) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 126459138850916) (lf 1400875) (lf 1400875)) (lf 128106595147973) (lf 66527500754985)) (node (node (lf 47830433718291) (lf 1187845) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834789) (lf 8265082710607389065360) (lf 17248936145)) (node (node (lf 14832378013) (lf 16644104312) (lf 14832378013) (lf 14832378013)) (lf 833265998702641304) (lf 9150593986187843141784) (lf 3211529)) (node (node (lf 99517145063587) (lf 117659824472116) (lf 99517145063587) (lf 99517145063587)) (lf 13356277955) (lf 141302345490653) (lf 3309873)))) (node (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 14227767354) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 125907840344261) (lf 7181459523)) (node (node (lf 1187977) (lf 3424615) (lf 1187977) (lf 1187977)) (lf 12684992683) (lf 5436448837) (lf 136904835899561)) (node (node (lf 7896026205551422750854) (lf 1089626) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437260579666835947558) (lf 120960776315076) (lf 141303956054201)) (node (node (lf 14966841503) (lf 1187930) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 53332555816989) (lf 3277077))) (node (node (node (lf 1368199) (lf 3375433) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 136352864600136) (lf 26940786663461) (lf 26940786663461)) (lf 98531217785703672605851654) (lf 130307497435301)) (node (node (lf 1220629) (lf 3391859) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 5436465227) (lf 1941613)) (node (node (lf 119307817394325) (lf 1187975) (lf 119307817394325) (lf 119307817394325)) (lf 31339772813337) (lf 122060287959238) (lf 2105567)) (node (node (lf 725166411895472272) (lf 10201022488) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228341807) (lf 123709890928797) (lf 3522845))) (node (node (node (lf 9887797121271134814212) (lf 3473749) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824393) (lf 14362312790) (lf 97318121824393) (lf 97318121824393)) (lf 1646665) (lf 131407143297191)) (node (node (lf 99516339626131) (lf 3391869) (lf 99516339626131) (lf 99516339626131)) (lf 11879686313) (lf 8781650092566125297862) (lf 1648378493358686254)) (node (node (lf 1286173) (lf 14362402902) (lf 1286173) (lf 1286173)) (lf 8120639513) (lf 136904298930389) (lf 3227907)) (node (node (lf 29139809902627) (lf 117659019165736) (lf 29139809902627) (lf 29139809902627)) (lf 1441185969646010400) (lf 14967038159) (lf 3457321))) (node (node (node (lf 9961593105864873607174) (lf 3318163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 15435907174) (lf 58827831861283) (lf 58827831861283)) (lf 7969930299079227113608) (lf 57731139051561)) (node (node (lf 47832446984211) (lf 10201636888) (lf 47832446984211) (lf 47832446984211)) (lf 11363464596172608782356) (lf 5704933395) (lf 1153052362330144944)) (node (node (lf 1302559) (lf 10201735192) (lf 1302559) (lf 1302559)) (lf 34638710399027) (lf 52233044189211) (lf 3178765)) (node (node (lf 125906229436579) (lf 126455917625396) (lf 125906229436579) (lf 125906229436579)) (lf 55530236715075) (lf 141302345474257) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p2458784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6cc4908b1f16aa2eac4824b1f91ee23bc1e783cd121a2c7c0494b69886e194a58fc5db0e8224d41cd87350b2e2c7a5aac8f711de007c198833706c60834480804f16aa1a0433e866d122224942ae84f516292d2e012802316830b8c5a54b11800224c41af891901e6008c0108bb1026a06cc4908717119a1da442d8b1090fb236443e4795804e008c5b4476780fe1d9c3ca4b1196a22e7c48a47df8fbe21145bc4001968203f448480f300021d3c5884b7f87420e2a5bdc89b11d620fa000c0f3168203f448480fb16fe00040128023175e06cc490855f122a2dec4828b7d10c21dbc4008baa975f008c01081350f621db43ef884516f22eba576c5010b8e163a000c90900022e9c482802500460084393872306d619b44808aed04a61f6c3b487fb17572f2c1824aed8cda009401183d9060a1ffc34586970eda24a44928895164900060108023026a1ec43b688450fbe242401380250e4e1c8c5c8836b0cda24444808aed08da093c12982d5086e00025bfcb7f12122eac38f81b30042008c09a87af0ed6208419883bb07be24d41cd890c975706cc0108023026a1ec43b687df0f5e1dac410890917562ebe4828bcb175d2eae012802116e22bd41b383bb041a1ca41ef866d0726093c184825b12012d065a0874f17552f5e42d88e111052d0648c8bd716812f66386851697071f6c01280210cda2e245c14bd78aa624842a68bd912292d0607989190e9e2f5c48a8b9112221c8c3368b9f004e00845a0885a97b3009c0118021036604d43d6876910b614642d6893497af008c0108bd70eda1ec409a81b316a224825ebc7230cda150c2168027004221142368b9112212f561fb845697a70b8c1804bd186ce1ca25e7cbb716492f3636880728fc31dc43f047dd91a21f725e5c3ab12692f263528728978f2ef439a4bc5967e2b92592c027004a2c925e1c4210c812ef654b87fc96230ce4013802106a20d6c482890115ea08b439289290cda1aa44888bbd086e2c444514bc1952e21725dfc6110ca52ef6336820d045a1aa434f89291222249421b8bbb8c2219625dccb7d12292e06116866296f3009c012802115ea0d9c10687250cda2e041278b7912212dee57a820d16f52ede5cd87da976b112c3304bb3826a2ec63d9876f11aa1c5a5d7c0250046008409a830517461eb25d6c2cb01252eae19c835b173a24025d4c76b11092e9e1b38726974b2e8c40f4b81804a008433686a917012e8e47087fa974319d438c4b9f960624725cec6a50e492e6e470889097332a943ec4b9791aa2e5644487b297272b9c4404b918d461c8a5c7c41d0a3d207640288eb10392e363b588ce8f6f23643db4b8b919e23444104b898d161a94494821712012e1e3548b34970b085c34589289707093c35289009703093c4804b7f8eaa24825bec02700462dca5bdc027004a008c0108af506ce1c9c392855f0ad219b448a891109f2145c42d87690fb621041278b7988da240421b822d12512dde34b872296eb108c0394b7389f2145a5b8c36706612dbe1cd873496db1db43ef4b6b8e1e1fe447588bc96d316b428c4b678e6a2d964668b6391c2237a5b0c76911be1cd25afc54d0e512d762a68726969f154c5a74b03804e008c5814b5b8d161c8a5acc5570e452d5e3528b3496ab00940108aff95fe093a590cb210fbd2d4e102830896a315245a7c5d70a8123b64768804969b2d2417e4b4b86022d265a487fa90071dc44014b498ed22d1e4668716968b0d8c1994b438ede21825a0c769108211b42168542967f145c59ec8951176217a59dc861167322244004b3791c2216a59ac3710e512cce55e87fe9663154c5774b2f8ca62cb657388ca96572b3438c4b298b3a1cd2593c4350ca52c96308863696472114590c8bb11a52c7e278860a91db1dcc111c8cb0e2d000647a800111da01fc111878f0faf23243eb4b1d8d2e1c92408c77310212c6e1728b19804a008c1804b1788962c0257fcaff0fbd2c56210848696271a143914b1188da211e3b78846961f158c3914b0d887614b426786529617112c3334b098c321c3a583c5010b9e10ec2964b05885a199a581c4fb0a2d2c062a5854295ff1db4469871895fb1dcc57dc8cb0e312be6370870495ef1c64565cacb0ff52bb6013802115d92bd61b3833295e7154c578c68b15df1d543914aed88da13042384aeb85ca0e8417e4ae985c60cf410b83010cb21fe4573c8eb11352b96205863695c7184431a4ae18ea215b43934adf8a9a150256ec84b11b220ba56dc6450c8612e4369807295b3191432184b908492b4626d8ad095af1bb426d809295ab089c349866695a7184c36086b8914f23ac4534ad1859e024a567c89b11d61f62566c891159723844664ac9863e1954563c80b158b22ec4504ac38436087454eca9d00112b0605f8514957f07743234abd8eda225255dc0fd06412ae6205851295672acc4324ab78ed21fec17f4ab58ed2216c28a4ab38ee62162555c00903da2aaa3c6c5590a851e063c6875d80be1d743c04ab18eb20324557c75700112ab60048aab80be1d5c46c877e95530c7c553c8cb154b23ac4024aa387561cca550c44b0a7d2a7e2058a36953b01fc3ad88db0f192a6e3c6807e95331cc454bc76b11c52a5645e88eb11952a4e0888542952308b43334a8f840a1912546c35d13ad2a2e1a3835313dd) (ReplayFast.packedGroup 6 0x261c38f8761112226cc33e8c8503ba26dc4d18997190213e4309893b11ee025403088fb0d8218cc6258405132615ac4bf8c7f0a2a16dc02f877f0eb21d5c00480a701de0c3c1c987a0990b265c27c81dd18ae144c28a8631017e0c3c1c98737136d315e2d689b68ec31c7c4d98891135e184c4cd876118ca32123b0c99b190e1c7c4d9823b130607ac46f889103ba26bc3098761132e26dc3608c4b132615444d185ad0e611d864bf899b130626cc33e850b0a9615244c989a318ae233c46a876b0ede208444287b30ec20dea644c9b70f431b043994761808a0ce44c3893b11ee025418981b3026a04cc05f80a9061e0e4c1ef83e5031a0b5408387a10f4a1d643b087990f1e035c03f816b09ca17ca643c23b130607ac4c388df03ba26bc4db86c10e660e4c1844c858ab2153c4c98c4b132d320e27e84ff1559320630986c3081a18ca63ec36103661c6c46788d50ed61dbc41087b307ca091c09a471f8476260c0f58987117e224442d81dd135e184c63e871f1902266c2ab89930cfe320a640cc81132e158c4c9867f1909201640288eb0f5532164d78613190731943194c8189f2145c623c0bf06191c7e4d786130e3e1c841b3898b188e18cc33f89930ac6155c4cb899b09f23202623c0a50146311a636cc6d135532064d7861318f6263a63fc93b11ee025406280cd155931f6318823b130607ac4c388df03ba18940518c7d0e3e1c8460c4c7d86120e4c39989b698f70bac3874c798aae15344c9840b132d08ee11d89ab0c4a31de3478c6c98eb14cc231813098e706b4065812e8eb7236c3ad4c7183621e063c0807e98df03f42994c6d814a028c03280630dc21b543804c6b852e0a441f24c6985c60c8211dc9af0476237c3a989b713461b04633c7310b3a267a32bc37104e908ee42d89af0cae08ec632c6c1136d31763b988cb0e252dce06582fe8caf0774051809f0cda19bc338862f04ea26cc4c983710ac6155c2b78987132e266c4bf80cf16e508ee44881dd135e184c31983fb0476264c20589970cae26cc62e8c6506a6261a632c339061a03a4631c35f12fd31861a3898a98bb26bc30981dd07f608ec4c9840b132e195c4d9871911aa1dbc3d988cf0ed6221446587731136189405280a300ca018c62e86d70daa1c0a62fc39507bd3176329842d086e1184231899b0a92153c4d1897f036617c409985c501e6151a450c1b30265195e05280a3013e15342b386a5133625fc382826f04ea10dc36b820d06720dac1b886571316261c45082e301fa1db440583228477192c05280a3013e0214041893f0d4e1c14137848104ea1b5c106842d0672195c44d877311961c644d9836b0aae08ec00d845c98b70d4c172839505f931663bf805e98af0ce438c4c5586b21c5a629c3ab06a63146620873495332a644674c4f89f231360678514989719ec205863295f319d457c89aa955f1d645574c49886e14b2621cc4311a9311e35f8706988b028c60c4c4396861452620c8e3187f1dac4678716987b0eac39a4c3b819e0bfa61cc40b0c662a644494c37881630d63198b3d0a2530ce13d827f0b1e16340a88155091e122c556478d82221e32425cb330c690ede46c884a876b0edc03683b4986308b41394c2f896a12c43204c2d8dca08c43314beb88a62faa615c4bb0da930a62288c270cc2151c37286e30232024a613c01b08a2198433386e5046d3096536855314ad308e6108a370aa628ca610c5570ad2295260fc4b708513076372870498371b844d54c1980c6019405286d50e0d305e336802d005e244c33f8c158c8a249a609c3551823011409a4c0f981e28ec33f89e6981f19c433989da981b150423c854698171b9c2778704981315ac3064c0788921982602c6e10cc1300e2a785429803112c2a14bff8d1a198a5fec3530e2d2fee566871297f313d42424bf78e0e0b1c37e4bf5868e1c5a5f9c8cd0e252fc6112833297df08b41994bed917621125f5c6e30cc12fa635f864097cf1a3c3314be58b8e17b25f1c42d0cd52f86370866297bf24b4360892497bb2cdc4664bdb841a198a5e5c4210a452e161b98726912b0dcc39247df92621f7c5e5800111fa22545c283390e4d2f3e5be8918977308341994b858ace156c48a8b8512312d563b988650a59225619c87248ff7156c39447df92622f2c00088fd0fbe24145e789190ff61c94393889517711fee012802306da0dd4484890105c60c043fd88010ed21dbc3ed886116aa1c8c5dcc56717712f3e00088fd0ab61c9c00088fd0ab61f7c482802500460db41ba890912020b8c18087fb0ed21f6c3918b55804a00843368b5497971d3c4984baf8d461ca25d5c3ab16512e7e0128021042e19e4127486991a221a2567c659159e093a5c1cab30a592c4647588648fbf2c4400088fd06e603cc3a787250e4e159c48a8b7d10b6217c3b4876d17061f7c4844b8596fa225642f876d112a2de25aacb85049d2c4648c800111fa0dcc2ad872901e62d545884b8995ce223a588c90915ea0834336802500421a94588890096f319b43458697164b2c944944b558d4a2404336802500422e24588c68b0d2e093c4948bcf12490006000893106be2c42592cb2512492c7e102869b0c852c4658880fd1212000449880f30242009401180210e2e233446a87690ede1fec42d88df0f662df409a89150346)) (q (ReplayFast.packedGroup 6 0x203e413880e9a3b06cc2f94d1b886e346629686531a2b2b144354afd814a027c49f8085090a121c20b845c91372bf444d45fd8ee602942fe80a100c2019468a4d178d8226ba68ac5c10ea61832689cb650e29343633686751a19344634286629a1f1a7458a4d0d962a264a685c501189134261028986962b029404f8b149a0f10b42964d058e26340e5ee85129a031a645e14ceb8d2e1c1a2fec06100ca33ac2fe899b0a92170a59cc2050d121912430c86116720bfa67fc3fb0a2517f6675806500c217f44d9855f0b8517f603080650bfa170a678c6130c690c6e18d865a965f0d1c38c478f8f1e01fa2fecceb0bfa165c2ae8b2f136d2be63368af8965f264c05280a3165e33c267eca990e2533ee07e8cf9886e14ca597c6d70dc2338c4d58675086e2cbc3894cf78d061902679c0f3028533ae03080650b8133a628085c71929339636b8702919f06cc2f688cf0e35221e4448886998b0d1c628c3ab18a1328e050809f06e6159c66d4c878a02325260cc1b3192a2e4e67685ec8ee71cfc3b947698ed2237c61e4773936e33144cd8ca30b8a165c674898b183226cc5c9866d0d2e269c672873511ba1dcc44d8c8699cb328c4db83930756261c1b38ba70a360c2a5c9c0a501461c8c39287050ace158c2af836b0dae1b84671897f1326268c4c189ab036610dc33c85ed1726194a60cc9b7014a028c67586d70dc2338c4d589af19ca1c1c60c86bf0e62237c3b488cd19e6264c67ac6750e2533ce052809f0842121c2b28c630e2d33ae05280a319e133a62cb8ca3198a266c4db85c5014a028c67489b319d633c6382870319ce1afc54c4cef8ed2237c3984ceb936e1b5c3708ce3135626bc6758ce58cda339c46588cd0ee61da444d88df0ca61cc421b8ce499d726dc1a380a501461c1c35f8c410e6133a64db8ceb0dae1b8467189ab135e33a44c186a50e46159c2b1855f12fe264c4d180fd036610dc2f6853519db2c444404ce9842e33a439185670ac6157c4bf8993134606cc21b86790bda2e4c32c4ce98cda1a5c32a89a711361b046744ceb936e029405187050e0619b434586970d4a1a8c35f89ab134e260c4c982170c2210dc32c889b19d31dcc46e873099cf19b43894ce58d82264c34c89a699c71b844d58619135d338639a81eb11d2200c17e4cdf814a027c336867d090e10844d34cdd8142027c19c8341069a261c4bf854f19b703a40a64cd98e2e26ca66bc3ab19ab17b439a8cd396c6220a668c0a1013e0444667c36d0295333630c865299970b8c17e4c6d885a31b2664c0bf197d331e3ee8884998b018403285d70b81330e0888c0299830de4074837a997f0fec2914cbd83d62b8a65dc55b170932e63458704996f155c3944cb5836617b2659c6111963085c32a480991a2202244fc8d1113d32be0f582fd16662b92656c0cf18861c62655c111029532a643688891019329e43388e1117d329627c8437081614b455985129947019403085c297530d7c0d987170bda233e5d488ce99430e4c39a4b8397061daa64fc3611935327658888ca99371a0438c4c99817e033c1858986992f0d9c4c54c9581fa14c2649c85901fa1dcc43285308dab1b5417f4c878d46321c4c94c8f89f2144a636c6d70ca530c6051809f06d630c236acb110ff1090e05f81270c4a0294051806500c6209436a8c6d1366090c336874f0e0d32361b887248ed713e428a4243935e184c0938243134626dc31a888f11261dcc3b5889b11c61cc42d689970ac615344c9899b0e9e321a644c1a90be1321e03280630c4a1b544d78613014a028c60c87030d161b5c5b489aa98f3233438c4c6d935e184c3128bfb18cb19b43378c6c97f72fec31a4b05959a18d254ac70f152a1c6254bc2330cd5224611986668487154c121899a90b70d7c38b482598ca26ba3b8cb4906091d863b88824848715a42af8993132e13e42058b3f0c71049e3b089b3024e090a3d9cbc10e71090e0ee87b3130607ac4c3806300c20ee418441278ec226cc09387691082201c19c872110b6261c1b8836706e6260c4c5897f131e0ef41758321063e03f410682430482085c4cd89ab0aae31e44c98b0508d9216e390833903ba028c04f81eb13060dac137898b041a0b8c18f83bd131d211617583208f67028c04f86a504e91dfe54b88928edf0d9c1844761824e1da446681dd0ec226ac3b6c66f0e251d863b0871906720d1c1ae876d13151d86051809f0cda19f43b089828edb260c051809f045a09aa3b0c2750eb30ce438b423b8b2e1492093c9af11be049c1c98c88824f08ec4c1885b03d6261c0ee812712fe1c7e074830e824f08ec4c181eb130e0774187871f13661d8411d89830cfa321c19c871911aa1dbc3d988d30eda211442d81e103d222444d78613127623dc04a80bf191a03dc0938135036606b44d1855d13260dfc00487570eb21dfc02f86c318fb1024319437f87fe10bc23641278476260c6438761135e1c7c4d9885b0cfa0ce438c88d50ede1ecc05f8c8d01ee233c3b5882103c207a446f88bf1122184c49d88f7012a01141238127132615744d18c7d07c60dfc4db8c8f0e1e1dfc2818aae9923171c4cf437f86fe263a647c6130d820ebc3198731094a017a646c339026204bc02289930aba06cc4d14c8b81fa32161de832090b726bc42d88df0476260c0f481e103d6) (q (ReplayFast.packedGroup 6 0x236e0d9835b07c9236617583bd0686085c18f88d1903a0f72464c1e915c5231e3398d3e803b246c00e48c5922e2312461c90b1185230649b88c0917b248c45e48bb926622ea45ac92f11692236489888c9113241c444487f91fe21fa43bc92b10ed21ce493887290e3240c438486d921e21b242ac91f10a9024e47d8092909f23ec427483b91f220ea01dc029007500c647880309037007c40d40538052014a027c029009d014601480508093025c0244047812e011a025c097009501260198048808f00cc023404b8066012a049c8f30125005600a80928027004c04940118022024a00ec95f003923164ad801c9187253c00e48c192f6007245ec967003922ee4bb801c916b25cc00e488d92ae0072444c94b003921fe4a1801c90ef25bc00e487392d60072438c947003921b64a9801c90ab258c00e484f927e007241dc93d00390226044801c810f021c00e40418082007201fc03f003900ee01d801c806300c400e481b91de0072045c08b003900f601e801c80bf206c02f4009903600223d4c81b0f511df640d877c80ff21fc03f4785916a1e123b2c8b50ec91d8e45a8762906b22d442a482d916a20ea415c8b510691dee45a877a8ebf23243af47cf91921f3a3d2c8c90f491e76464879c8ef323243bc47cd91b61f323cdc8db0f351f8e46c87e28fa723643e947c991a21f22414c8e11aa91ef647087bc8f2323843c840b991c202e2413c8e110e5204e47088128f8323ac3e044d191d613420eac8eb03a9205e47588708583209c1604193904e064a0b7c82702dd1fbe41388168f6b209c3da479791121e5a3c4c8890f111fb644488768fd7222443643f591760fd214ec8bb05391c3e463870e8fd3231438747c991821c3a3e0c8bd0e1d1efe461870e8c47223431144d1909e13421fac82b07e91ef641483f48f2f20b41fa42c18fde0b023c9c7ed05810a763f5829c8f231fa414e41d58f9207520c9c7c1032505be3df816e8f131ef40b740b98f2e02e203fc79300fd1e163c8807e80bf1e2402f47838f06017a3b2c78500bd00263b280088ec71d8c004475f8ebe0022657c67f195d2e263088b88986f19c461b4c29802a30a2613c015184d2b0e01b8ac29acf01046b34cad86b232b23abc0250ead358e3088d6298e70d446394cd186ea361a65ec67319792d2e1a08b4a95af010456b4105806a041216cc09b05b106d604c81b481ab008c06a40d78046035a0f9c02503e507be01281ee83eb00940fa41f1804a07c2083c035020d040e01a8102843f00dc10f4221806e088221ec039087910fe01c843e8823009c208440f804e103a209c027082501260108048808f008402344eb813a13aa274c09d09d1012e010804a81a7008c0694cb78d3a32da25ac0a5096930c62ad8cd097ab01045ea4c1f8d2630c2568c02f183d1176020845c88ab010422a44598082116222dc04108b5115e020845680a700ec02944f7814a13da076c02b01d903be01580ee81e300ac07842e181460b820dfc0a1037d070e05081c2809f00ec0274051807601423e5c04115a1046e01e811a823b00f408e4237807e08da08fc03d023d10960178424838302840e04239807e08e2214c02f0851109e0178426885700bc215420b805a082a104c02d04111d5e308861b0c3a00240f8875711b21f2a584c1b306a20f7a45fc8e1117e2c2226ac6ff09aa1c1a6d5c04d090936a619f8aba915722ec4554da791be1c5a6d2c2590901368e62087a08ffb23443fe48a991c222a26d0c41f0c91237e46f88cc9b3f1404521478b8f1601fa6b9c4371ae5333621b8ccc9b3b11bc23883e90825366e2d98d9987661cd26cbc2bf057a0c7a6cac0cb07660bfa6c9c16b05fd1e1e02f887f0f0d3646280852c9b1f16745224d8d8e6a2d8c4334d8b8c2229223adc75b001120ce46488329b130acc158831e9063214c46d88309b0f1aa46c2c56f0e59360e2ce87309b0303f44e148df91c2237c3994d7f8ade1ca26bec667041a0c8a395c6a90aae1caa6bdc6a90e5135e62168d789ae735cc3294d7989c211fa6bbc69f0e4935d62808a449ae71c242994d71883e19025e6c6d3179920e646c88389adf08b41974d6d84660cda6b5c4490ccd35a60cd819f15bd348e47188850b66348c39a4d6788aa134c26d87009acb17342f884c10a59358e3378715165a19626b0c30d061205e40774d5f873628aa56ccad9005e191225ac4b509ed30de3088c369abb0d0c6adc2eb1ab30ef418f4d578d4a323261ac4fb1869355645f870e9aa711842f54ac98c322b226a8c1f90c852eb601f8bac9a9f0b7437487049a9b00ac0178522957313ec55c4d4b8aae2e426a4c1eb081634d26a3c6970c91351617282e3140d350e2a685209a7f07ac69f8cbc9a83066c2a34ca78c22184c53f4c7b98f6329c64a478b91b21e2a69fcb3305f934f6534856314692e263298b890c6534ee3878ca70a5934e6015802f0a4922be46c88ae98bb01fc0818791116a1e9a432cc5d10c934de17282fc9a6b144c59e86369a671a5c6964d318d821cc2687c5631a1d34be5e0851290bb234442e4d2d8e9e1c8a695c77f0c69224e46888928f5f23443d74d2987be20741904d1f85c630f419d8d1e908723444214d278a962a82692c0a501461afc3838683135e1b044d34d2382ca17b2690c30f130d347e47188090641) (ReplayFast.packedGroup 6 0x14c4747cc9d0e2d1f7e01180210fbe2c6474788fc9e4704cc3da886e9e43237440b858c9e3f1fbc4744f1d96861fa261dc351187511de23b83f7084d3c6e59d85169e3317642ea8e389e2f2af43df4f15806600dc4b48f1383d6093a788c0a1014a3c3e2fe860a9e1b395c0f589a48ee73c3405080a50ee6183a786c0a1014a1832785c039006a14ca784c77500913c1e02f8856956316542c6815502a21684556462395623162004c0090c452a862a88aa09e0b1a2c3944f038b660e9439a4f01856a0af41284eff85321cca77ec35b03660f8a77dc2171b793be630e82110ca93bde3438bc299a7334c2f94ef58ef21e0a779c1b301a93bc627d85129ddf10bc76f4eed8a96147a775c0a902093ba62a785209dcf0acc12848e18ade2382772cb63100d3b8e32186470d3a10925decbbd18793b865de82fe9dbf140c2964e5f86a2397a76ec4f90a593b6e3488bb491e715bc4794ccf8222156c6674881902e220276cc35516e60e743ae4ed78ac63a3276ac79d01a931462d68c509d9f167c7674ed3950a184c53d4ed1872a2c22767c1510b1d2f8e1068be29d9b01142364ecb8be212842f64ec9846a19aa117c22f065d3b1e33b82170e2a2a9c6de4d9385ca364a762c68717693b0e30b861509522ab26c9c39f1b253b061ca838a96e70b941cf8b729cbf0b9472f428f87461ccc14783889d7f1394219846e9d7b1b344644ebb86c21c5a75cc39b03660f7a75bc40708e13ad64c38011002a004c4444eb38e2e3ac64668eaf96c62dba641ce5508161b2c0f08c830a25363e2d68d8e9d5b05dc0a64499893217aa755c1910b9a2a6a754c6110ce618da753c5b90eca21ea752cb4905fd3a8e2b387269d43004c4384e9f802622ea5a5cb4b12113a7638b89749c1716c47054e9b815214142984e9989ca17c274bc54d0ace271274ac023004200040984e9388421922748c11102913a3e4008b9502613a36210851e9d1734dc1ce8e8983be2ab2743c505016214c2742c41b0a3d3a0e26986fc9d0313fc06485149cff2b143df4e7d8c2232ba73dc4cd0a5939ae3c58e6b153539e620687809cef184c5004e75819a04d2739c1b3137539c6205846c9cdf1a345da4e6d819a0314735cc5908021d6a734c6170c2a1d6a733c4fd09fe1d6a2f4c801172a2d0c3ff8bed157a033c022840b1caa304c2f484709ccb37cc2288ad89cc703440648c590f062abc3bc82110092093a730c4250c8d397e1ca8ba49c9315bc7244e5d8f82223c31a4e5b8ab6378a600c5591801396611984531c71395e04b809b04a53956205867f0a261c245724e53856a0af41264e518e2e233459b8c430a3238ac2068c58880313f420085129c9f0fec3234c31931625fc618899a9bb7155c6ed4e4d8c26296a725c40b0a31392634e87229c8f15bc6ed4e4589fa187c3e44ba5819e2c245d282fe9c8713e42984e41872a06ac1ef4e0f8b5e383a71fc4f90f9138f6172839f1c77034417f4e39802a004401f4e37808a0942702c6450c82075c7024e35808a11c2719c6830c8538c60f5867d15ee34da717c1eb0c751e36225878c9887310c38b439d85ca0e72288c7090a2218da3d8cbed0f6138b625f84929c5713f427f8aae9c530c844eb4e278a121d7a712c54d16b5388e2a687229c4326a44b687809c3707ac70d4e1f8d0228e270ec0451141386e5cd8ba30c6e33241804e198a9e385e08885409c2b187c709c5071051384610a82111539383e0d885ec9c1b166c705c4e70bd538260ee86429c0f19143208e0585520822617cc2f09ed380e0888330873b0e74700c1e705f937fe41c882e96ef15345bb4dfd8a12141c0a98a9c9bf70d7438b4b5596aa232a619c81510ea30cc1c44df98036075c56c4df7819e166428a4df589b611526f9c6850cc137c634186609bdf134c27b4ded86ae1c5a6f5c8ef15962ff2091c1230bd937a606a87630f3d0a760f4839705ae09ec14e4de78cda18d26f2c5671bc70db43934de182aa2ab26efc68b0e4937762b18ddb8d221c8a6ecc09d013217c26ebc68b0cc120d63dd883509d137565368a570b8e298a4cfc99f002a004400988549b9b1044004883687e30fc426085150a260324230849f1b99374e40b88a718661aea14ec6c5053937461b687249b93184430b8dc89b9f132454d4dcd882220bc41c8aaf0c3a10fa6e5c70f100623ba6e4c039098a10fc004883c8b5716ac6e3c40d0a2537164fc85c713ed370e5238a450b8e290a6e0c5010a6136fe1ae835313a923be1ca88ee9b7b0bac18f4dbb8a460fdc2a14db994e616745344db78bbe178400a4db5877a0e6c1ee4db396ca1e8229ac0fd0a6936c650b86c1142536be16482cd03b508c6118866a9b5b1a643204d878d1a19826aac67d119d34fe03580670b8234e24bdc041007a150a4bbc4d908b925ce538859d14cd090e12189a692df329c4b5c6c10c65259e1cd87a092c7184c319495f805a00ac1864053813e014a4adc95b13ae0d144dc495b86b60d0c4de495794da16745314953942624dc4f7494f938e03f4507494b8a4605ec28f4947822e0cc24a1c8550b3a22f248fc017123d24fe020803f0cd514ae41486590a560c8a49ec9bb06da27ba49bc1eb15d524be509836d1395247e07188fb861a0c2c153820a91e71a4439448ef85ca0d3c0f582fc91d7158c470c69d0e51)))) (q (q (ReplayFast.packedGroup 6 0x1ac0168821103e1ff45b182fd154607ac35f8ee3124d078e7f289171216179436a88ff05c60cec007800d001622ec7fb856b1226305438c88cd1196235c5d18aa50ec238ec7ef81e3078636241f181b50f861f143bc8eb69fbf0b8c19d83c502020c820f1c90b06763f9448b800f001a002c45d86d511fe3fdc2b58c150e32232c588891309f223e447881e3153610cc29685cf10a93a260f38e8883c7242c19d82e31fca245c007800d001622ec36a88ff1fee15ac60a8719119a2e8c71d88cb1622234c5f6891309f223e4478801f1d6e1dd43bc878b086614b429984c301fe11ac20383fd0f061d6c1d381e305f938ee1d48e3a9d6f1c644668b37001e00340058feb1d6d3056489802f005a19b433d8c149d6f1c6446688d317462fb417f82fd019223e4478801f1fbe1d6c0ef81e3008e3ada7efc8f9003e0ff42178c8f08d611b42508fdf008d0916169820d005200b4336824504de240a7fdc71717160f7a75bc75d1f723ada7fcc1a302893fde007800d00163fdc45d4ff39fe6051262fc33b077a317a7fbc90b06761c5c46b876111962a9436a88ff005600a4007800d001623041d58ff3028a068c7f883de9feb1fc416c4ff392160b8c19d800f001a002c07983211fe30ef44364ec391f223c400f8c8f0c763b0c31b4fe58daa23fc2b08d4c9f8b00ac014800b029205345d2c195023d1b564858ba50016003c006833b05c61b5445d88c1198a3f127d8c4050ebd33161d58f26974b242c005800f001a1b5445d8cc511811b5648582e30676003c006800b0daa248c4608eab174a2312755c3ab019e16b47f44ba592162e941e283c30016003400788c107561b54491833b1a9a3f3c2b1891b12263aac4718c3d1ed33ec44914e998b9a3a62755c0fd05c623e4478801f0ffa20244348f4105fa0c8c7a281c70eb63aac54d84330a692e96005800d001e23041d586d5124606cc48582e306762e941ef88c510423f3c4048abb123531d65ca88228dab242c7f2891b01fa0b8c19d800f001a002c46083ab0daa157c2b489171226033c27c8f6905fe1fe44008b11172a31d236ac00b001a003c46083ab12163f9448d82e3067600bc01586d50b2e218429188c49fdf1c9c39186a506ed21860678861189d1b561d5890b1fca246c07e82e3067600bc0158527122e033c36a82ff0b8a20045ca812f03461d443044fed801e00340058feb875623027f2c5531a9a245c007800d001623043aa8fe49fd32ef417f4fe791c630f27f2c3ab1f37242c171833b1f3517a606785e89fc704c440283229e3707ac33f8f1a9fc33b843994fdf83ce1d727eec6830c893f6e017802d0cda1912024c82f0eea0124067840e9fb302ac0ab4fd78e2e32742994fd5805e00b47e9c69b0c9118be3f4870f10522d0c40188cd0a2e0c0431787188c572cdc27d85170c5620a27e8c8c51f9f15346a64fcd8c2234ea7e5c00f001a002c2a9856d0ad2246c43f891308163da2628c34118a112461f584909f93203c1914f979f2e20327a6c4fb1e993f1e2f28c411246003c006800b18a230f47e2c8c51a73165c69c4fc3993a32527e0c04b02613d360678f4c9f7f1f044654fbd92be241a720c3c11c813eee1f1816507b93ee624f84a1191d3ede7db83df02ce058c3b54fb782da05a43b54fb58ab215027d9c3a11b4d3ec6007800d0016165c2d68d391189189e5b18731166e20a431385129f5f1c5c45d4af795ee0bf27d6c6e30cc53eae27a8486960b19f40f58b050e293ea60d181429a5300ac014814d0292068c0798d289f4f19847d2c6670dca08da672c611042e36f4403880b17362db45f68ac50c66094423886550d7e0b4c2708ce49f47019c0158029029a052408781c09f43185430b8aae8bd307ac2f483009e37102c57283010e123c6a7cfc3750e4d3a4601580291d213e761a8887e9f371c8c73ec6971cfa249a7ccc55f1a993e5e3f58c6e8dab13e406786d519293e562b48b909f2705340a4819503813e465eb85ec9f1f186469d4f8d91ce221c65a4e7d801e0034005868b0d4a1a8c43b88711cfa244a7c5c40d080a2ab27c4c7c111b92ace64a8ab318993e1e0cc81c09f0b1b341d6873a9f0715242904cf183da33c27c0c2170c360c8c07f875e9eff03a41854f7d87260c3a7bdc5331a2b345432c4f79886e19e4022865916f72dec23743d5842e03f421b8679008a31bc435886f16da1ed4407825102660f541924f778d46121a7bac43908762a727b9c3bd1ec60c827b8c5331edf20a44334df789f637da7b6c7c91ed7238c3994f6989f2033c43085169ecf14043e44f658b2e1cea7b1c829100d3d861908ab7956e201a7afc2050c853d761d5834f03d63d6e44987fd0c6a3d6638582fc9eaf06640df4f559e2e18ca45ec9a30026004445e4aab83ca2aaa7a9c3b10d9a1cca7a8c61705ce20a27a7c367065d3d361d085a31e970bfc59d85149e93064454d4f4786420aec1914f458a0610bc2994f43845a0dac1384f4181860ba417f4f3f87560d443fe8893060a0bf406580c30e160b9c31a86370d961b341ff8aac96eb1484291817d16e93cf633e87149e77004c00a803c9e730d5c7184f37805600bc2934f358a863cce26c8bd49e630fec28f4f2f96663aa2796c42319ed3cae04e809708e22642794c4fb0b1d3c9e0678c5515972b2c17f4f2589f2) (q (ReplayFast.packedGroup 6 0x398c06782fb11fe3f6c8034fcb982a242c493806b0a66358c748c0f3177139560d9812e880300ac01684011fc9024e086809288033054007800d001639f445d866d0e36234c5f68b6d119a2e8c59b8b9b1216249c7e7891711e2007c72a89030d4e1a3c4898877081618443198ae50532079473180c9019e034474884a3095210042388aaf0eea011a748c8f911e2007c3ae8c590eee2abc0238431886211b2731cba3166e23e4478801f0a2e14643868e2b095238ec62c4e558cda242c49388f911e2003c006801f001607ac311888d0d1a21dc65e8ea9081a101471782e905ce2abc3af8049060a0e9c1d487828093242c4938405081a07ac47c88f1003e033c0248e63052a094a717c90b124e07ac47c88f1003e0c0412280cf1cc5188e485892703d623e4478801f08162b9472a8e2f0e121c2c30b86150952145c71d82450c4539f6007800d0016230460a8fcf122e3a44491800d0016003c4af88890756242c4938751121e0b947e58e7d0e593a46006800b001e257c444890b124e3f3c48b85e5201e23fc748900d0ade246c489840b118240562d68c8f202721747f3500f801a002c007895f111201ac7e78917182a033c0d9900f066203cc09787ad166e404646090098b5a4022807c3bb1cbe243a806c067005600a47c950099d561c346264fd581e60eec1984fcf801e002c00690091faa21fc4af8889201623044918fcf12363da461e81b311ce221c7fc85eca017157c3a88726a013003c005800d1182003c006800b1176305438b88cd16c60034005800f12be222469c8c3c847708ec5d45001982a242c493806b0e361db433e892b1ade240a7fec59718793fae28085c70a613e7661e88c0982b003c006800b067230544628f9d1176257c1a988889f3b0ce4007800d0016257c4448f9d1fab01ac033802b005237942b3814d02923cdc0ca86010381305660a88e3171a3f5449990091fd60ce4007800d00163ff448190011fe61aa443b900712253a46748806aa0130034005800f0672257c7ce88889d23156c7484feb801a002c007833912be22240358067005600a41a789031fd600a401686a504e1401e48589270ce218440358331065e03cc088820d123613e421b8f7aa00b102c801c5ad191d3fae19681430292065c2b681c0982b0034005800f0672257c4448c15069e21c260acfeb12661a9419c8c14a0030ce47ffc74f0e493ff619c800d0016003c4af834f11113fe6007800d00163fde2e38854982b003c006800b12be1c944448755182a248a7f9c06b005200b47a1c6931e853f5619c890b124e01ac014802d0eda24ac7ea890b124e3fc633e87129fd70ce4015802d06a63f9618689069fb701ac015802907760cb47d483e09fab240c347822d04e13f1e27c85329f8b31045514fbd837e183277ac2cb0471242e77a890b12653ede3998fa396c6207a77ac00f001a002c77a88711f463f6c017802b005a191c35f88c10e2a23345b1873315460e4c18789069f470ce41ab8fbc99e733cc2994ef5801a002c0078fa311120d4c77a4fa380d600ac0168f9b86c60c3277ac00f00160034015802d1dea0e4c1878feb11113bd677a86bf1fa93e1e15d82b107b93bd6007800d0016369c4604ee3995214ca733c2ef09fe20a2700c4c109d53626483802b005a3df269fc5f3098613a268fc3fd1559317e07e8e4280d701ac034c907005600b4187806900ce0ee2266c8f911e2007c32c8655099a2a6c3ae840d1d5218cc0f084a91cce144a485c02f005a1a5c322477b8b461cd236ac4fb0b461452035c00f001a002c035886c848b0e9c70041e3874e0bf409dc29107b901ae48581e3123604ec49186d511fe0b8c19d88f911e2003c006800b077a0e5403588c518be159c2b288bb12261c5c7fd88cd11a6232c46b81b103562e8c5f68aa50ec234dc17f8dbd06420f74054823f048a362406a87990f3e1e2c3bd80471d7d317e005800f001a01ac6a688c480d7242c1de81e30276248c36a88ff05c60cec0158029001e0034005850b1a7e3f14771893306ea21c446085ad1a3e01ac0798ff918bd3b8e1ca890b077a1b5447f833b005600a438b8ffb1196068c5528ff29a7f04ec491800f001a002c7718d3f100d3b8e36a88ff03c6246c09d89231dc62ff4499856f1226242c1de82e30676003c006800b1b7a0c8407f88c109f20e5447c88f1003e16b461e88e311ba23a442e87fd0f9220443b08fb7191e34dc0e98389080e0ff41468aac9dc704ec491800f001a002c4668d3f96c6305669f88c083c704ec49186d511fe242c007800d0016305448b81e30ab622ec62888c083c71b5447f813b03c6043c033802b005205147c385409d6f153c2914d3f8b5a30f2694cef5008d30562a78d4c863b203c46b8bf483c704ec03381c112461b5447f890b05c60cec0158029001e00340058d3f1182245c1d585ad03c63f1c61e893311c623a42ad87fd10121d847d1814505fa0f741ba80f310e208fc18e413b8276078e485800f001a002c7f8413b92160b8c19d800b001a003c46083ab0daa23fc0f1801d0aaa34a42eb8c1501e604ec1908d1f101e165c46b86090ea23eba60ac3ab0aaa00ac014800f001a002c0a28b510346245c42a83df0b461f163b4881e83c7003c006800b11820eac0f187510daa23fc2b68fe51f36245a035c3ab001e) (ReplayFast.packedGroup 6 0x12449580cf003e024c17a8121047a0df412084010a2d133633f840b167e188a120c90b124e07ac007800d00161c3427c8301003a1ffc1208abd1e36244a200c90b124e007c04982f5024208f41be80491256003c006800b08162234120891b189e10042b48f69118110064858927182a007c024892b01260bd4090823d06fa003c005800d08162234348802f0052121c27a901112450906348802f0052112c2ab8482803f01244958093182a01ac007800d0016240c1b588bb00d2233446a8b95003d01a6007800d001601ac049836b1176305438b401f9206033c485892711f200bc014800f001a007c0058b37174610041808e3b03ca01a4206840b080a1d7444682410eee1a5400e804b089604d424181b30aa2248a034cb37173601ac116890b124e00bc014800f001a002c01685171cc61c2427c863318960074336888d089609bc24086f90cd101260498c151216249c035800f001a002c024823d06d60da41b188bb10fe22243b688cd11aa2cdc5d18b9500d2245c067823b08020c04005800f001a01ac049804906c622241b588bb06d221fc03489171216249c60a823d0eda233459b88d5172a2e8c067823b080238ec6628b9b0cde184447c88f1003e079472884cd1cc618ca266c90b124e23e400f840d08161d743b2877710f6012c09a81b30c5616ea200c0cf1216249c47c801f0e1a145c206840b080a10043ba8c59009606b409a424191f223c400f8c590eba2abc3bb80f71f8108ee1d381ed060904a621b81258a02171c29640698016003c006809300d60124485892706d622ec3b688cd16c60d8c4448d391f39019e22b8546809301a448d800f001a002c438890b124e00bc0148067124604a428584f9024a08ec45d876d119a234c46588d517362fb45888887009221fc2b981b30e3a2234120852d1af217c2120c00f00160034034891b00ce3fdc491423b80d2246c09484f900ce248c007800d001621c40498c1500d60d9c1b6888910fe033c0d9890f0f5a219c4418c13111a3fe4049802f005214b42f8842d09c211fc39084808253242c493800f001a002c4388673012601ac017802b118a04a41b388890a4a35340f585970ac6244c460800f00160034035809306da21fc1b388891216249c47c88f1003e3cfc7f341298016003c00688c500ce01a448d890b124e22ec3b688cb16222154007800d001622ec491802f005614042e38c49111a35342b2823b10fd019e049890b124e003c006800b10aa019c4628f9911761db44668b63025222241be856111823ff479b4129801e0034005802f005600b418785250726165c39a88c080cf242c493800f001a002c438867301263054035812500ce226455e880311a61c6c499836706da222443f81eb1f95049648589270ce6024c60a806b001e003400587db16da234c38d893306ce0db4444887f019e243a033c90b124e01a448d8501001e003400588710ce618440498c1500d6012443f806703d60784483836711761db446688d31196235446b8b37158a2c445ca8761161a25dc0928d630caa2c1448589270ce623e4478801f018a3dd416a82bf04a204a41f141259216249c0f081e911f223c400f821504822a6c3c584cd019a39b42d0875c80cf003c005800d0092242c493806910e219cc308864b01262b944468125126615a427a8066824b242c493800f001a002c4388ea9080a10343398611009221fc034891b0a02305447c88f1003e1db446688d311962cdc5628b11161a25dc71786551b120494729876b153616943ae4e2f80d2246c48589270eda232c58889770a02003c006800b10e219cc30888d3158a2c344668b3711f223c400f8e11018a2c1636a88c092ef03ec582419382a60f040c94125818a0334127824d024a25dc582c5d11c8501264858927001e003400588710ce618440498c1500d60db41b288bb11121db458281eb119a3aa45728ba30091362616b81e9049925de485892711f223c400f82d705aa091c73c8ec2899b242c49384f90a2e1014339861111f223c400f8131026a03ec07b81ad1c22093c12881e905aa133238ec673086e102c766406780ce00bc014800f090e11fc38e845d12ee023c7de4049921e129c2028049080238ba487c90b124e07ac5cd8ba3197a3aa4182830105360ea479c4069921e01a41ca8d8880d3003c006800b10e201a442a4431808a10c2034c90f1216249c3088c1500d2242c493800f001a002c47782e51c621fe43e0893309f63f427edc1ad019a05ba7e7c39505ca231a7e5c0cf1fda0c1279cc90b124e23e400f84a7080a100462c4e7d82320cda4afc3b301960c12311c1eb1e361c2c572461587fe185431b440191e2007c17482e7155d0bee27084808127243c006800b001e257c444839505ca39f445d890b124e3f3c48b8c1500d60bec446862308024004198832f119a2e8c47782ff1206033c114809311fd1006487800d0016003c4af8889072a100473e88bb1216249c60a8029005a0eec38b8f3911ae240c3b0827505a60f72311c401001e00340058e7d11763f3c48b8c15005e00a42778481085a111c224891b10ee13e438b8c9d1f950bee200800f001a002c73e88bb1f9e245c60a890b124e01ac014802d0cf6102c38d88cd11ae2e6c59b8ba30ec2188c4818271045a09d443b82d30c22312c57281e503da))) (q (ReplayFast.packedGroup 6 0x26dc05280a10bfa182c2af89b30aba264c2b0897f0b8a24ec051809511ee2be438988cd11a6232c5b18b6d162214c4624852d1dde03dc4d5842d06be1b8469287050cd61cc4399868f0d0608340b685a71306269c0228ec295f302940518af89f3313e46824f11875e16dc39a4f0f8b6a101c2894d218142027c030814d029602ec078463d86da1ca20e9c7531a423c440e987730ada26cc2b5899309f23c3c336863d13561a0c4d38f498816341231ecf0f1a42074c3b9856b132615b44d98f11136e3e6431e4d219e9226da31ec0a3014a1c0c35f866d09f230dc4d3869b0c7a26bc4c18d21119a0d7438c4d21966e2d8c45f85150e7202fc17c83931a413e660e987730ad6264c78884371e1e19b42b689b309f20294050809f0dae338c68c86530b8a22744518ac50c162cdc3f588d30b2e14cc38c851501e60ce405f81429e1f3c440e987730ada26cc2b5899309f2029405180a10e0a1b5c3708ce3135610dc33a8d190b8a3c3a65cc0a501461b8465c41d392fe40740e9885b1365074e3a9877303a613e44bf89b7014a02840418081010a17f42b4860b132617147a4899f203e219c6248c951356262c7cc88e310ba144c627840b130e269c1b390218d0a1c9280fc4f9166e2d8c28a85130ef61cc41fd840b07261afc4d386410e423262313c627082140764668b63136e3d247cc5017819e0c1273dc4cf1cf53c6e0ff830e83a7266c0e989b30eaa3c6a806cbe90a2531fe5e086d483a725fc0e989a706be266c2eb85fd133626dc05280a10106020404286070aa2264c33d840b0e36233459b899f18c7168c77841d38bfa266c05280a103a615442eb860683a7264c4bf8c63201a02040418085202e267c4db84fb0b461c5c62188cd11a6232c0678b3716c62db44c385130ef61cc41fd840707fa0a6c320864718fe19b40ee82051306011412781d303a21f02631c393136e020c040808518c61c5c4668b630ef6267a80dc1dd049d405e80b839318c61afc6d389b6a033260c38982050cda09d280bd00d0d7e26dc808cda70736263a807c39b0e6540364bf833906b20d844c38b531305401e1d683dc95231a245485001861a02ec47f4bd986b23c9c0678bd89ff3036c0a14ff7852a0f72132c33704ca0cc27f9c713159a18da22eceed08b93fb60d383de9fcb165c5b74fd19d621c4a7e6cb3717e53f2e36086349f83102c4c94faf965a1c5a630c0a1013e0ce40a1810918c13eae2d387309f3b344c3984f9996de263a783cf0709d13da642984e89e93020c04080850b46267a79dc5a30e613ce627c8d1a9e6f3e8c1ef4c398b5a30e278dc5530ee53c464cd85d71e213c66414880715753bee35f8fc49dbf028c04f822d06d209ca58ac68716293b0e1d3824e9cf30fec3204e6d829a052c05d811e97d30fec5f487309cc71afc3804e5989d217c2729c0e90a413946113826e9c770e6c503484b8cfe07ac42588ee9c730ccc77a83309c6300640774e27861a0c240bc8e269c5f0c3418486430c8a05e425c8e27855601ca6bcc54d0a3d358625d817d00e535362838e269a7313ec54a4c7d9eb218da60bc4f50aba181260ac5490a7d2f763478bcd8456198a5dec6cb18f92e766ef8a1496eb382c2f585ed09ca05943c04b3f9316004c008801511852c165178d59143518ee01380250c752bde73382ed0ebd2b6e02f88ad0d9d2aae3148f5892f703447078bd70ed521fe4bf8013002a004443f493f85c63f32499c2e306760c7a495c927063e0c8410b80fd1399249e52c8efb144116ee1fd871711aa221c5ca88cb1622234c5628b6d119a2e6c29481b30242142c2f287111276029404f80950106020447b80850a4a147c05f8577025e04d422f80fb01ee267c28085c70a5a35945d48923085a12942cf840f090220bc41b866d10721df421f85bb0095248e1f48ede8017002c78c491b80163cea48bc00b16e9244e0058e58921f002c71c408980160222043c00b010d00f6005803c8117002c045403f801600fa485c00b12f501060058040920f002c49f490380162f3247fc00b1ac123e60058ada80e7002c03948f185a609ba444cc3f104121ee1a082e315ed1cee2618f488df30c2c1878371041519a61d5873a8c5710342028aaa8b7718441d38241099a16ea311c533099614c2120cae3119209022ddce111536093414a875c899b085472986548803068c30543a783d209060f08aac84770b94436409381fa04ba035cbdd0a2d01261b58b9c805b13e4015c0cf0999007e1b5800f8d4a1cb2006cbbd15d5002e005800f001a242c493806b0126007c47f836511120da443881eb06da22ec60a867d0e3623345d18c5b10d9007e00f8907005600b47be804880d3011471a8e0108d90126007800d00162304049806b003e241c60a83671176242c493836310e219f438d88cd16c61e8445a402f8d9a0eb4399401f8016003c006801f118a2304017804911c62a8a024c049125600bc60a800f001a002c5c68faf1216249c007800d00163fcc4388f5d182e158c6a6402f9216249c007800d00161b0445a40298d1e2e0200fc0cf1216249c17a8121009224ac0498c15005e00a4007800d0016007c1d3823b1746207c466806910e20df416b824111b61334491888d0ad21a447d5401f9216249c007800d0016007c2008863100623bc4364401982a) (q (ReplayFast.packedGroup 6 0x3b457ec2050d361912422c065134e106c388842903a62bf428f8525108a081407486450d4215da422c065134e106c57e85250a3e006456a89ab0106020403080851d6a03b42b289930cea211257ec065134e106c56a8429162a1a843228afd0aca25fc6848b3518aa238a59ac5970cd12c562cb8ad51356264c33a8cfc95ab10a403289a7162a32f400c841b16722b5466e85fd03a626cc0428083010201944d38b391d6a1a2432281dd0a3e14942bb80bf1dbe2cd44c54cdd80c217f428f85250a9e03b256ac5fd1af22b5265ecb15085201944d38689010a32f422a8c04997b10a465e884f00ca269c34485fd194633744d94ca399461cfc7114cdd8852337c116898b19ba404266fc065134e1a245f04cbd80ca269c34480a3013e07e47284c55971a315232bc2050cad32e61d0873296830e6c6d34b3586822d0256ac065134e02142fe8b350a4a106c427845515a92cd603289a700c22cd42b3851d167203b259ac065134e1a240308c39166a0dd40764ca39a8602ec56f4c978ace320e1ba8728962b10a403289a7010602040428d0f162a10844d98565167225fc622ceb518aa23345b18aa28853074c4d18083010202144c18429188a26cc340899319be15944bf8ebb119a2d8c398859d133d31164c18429190601944d386770cf226cc687899291bf237c38a4429885231144d94c65919a2f4e5b1900e95f31a0c331442993062f4c641854d0852266a4c3cfc9114910a603289a70d2e343c4c98437085225fc02281d31346029405181b306b61d3c39287050dae338c329889d11462d8c5ca8aa315f2325c4c34c398d0a1ca25e9c0651a66269a57cc5fd026a04cc05f80fd1a86266a412c0bf0a4110a62fe8065134e020c04080851946159c75a869715460eac1a788e30ffa1ca41b6898b0a420b8c57c406598ca1d3c03243cb8c2230e2032c82518ca01944bf81d31346020c0408085136e32e475a83cb08521a9435189ab1306264c65e889716862f4c2b3855b132e40144cd4bd398ca0f2c4d5861108521a8c4c986a5181e26dc41281d313462f4c61c899697a720940428083010232e475a842918ca1a944c183cb135632f444c880303d617f4032897f1bca1484393898b017e0ce45e94cb9936e2094632806512fe074c4d18ca3170a265c2ad856f0b5a266c4c984f9186e320e1e589aa98cb26dc68b8c6498ef2a8c75a4c6593663194622cc450e2531964d9862518c931164668b631657403c4c7484587561f5646f87128b770eac7ae8f6a8ae70894197445d802e03c2195c3bd108901964db8d1703a6268c0328abd11ca319a093c6a51a59019603289ab0c2226dc093832b0e9e26cc3378d1717f50cae4db8d171bce10a2121c1b3075606461ef83e505660b62093c1270bfa26dc4d786c1065601944d586110c4a029404f80850486264c63b8191085219b422e8632832326dc3608065135618443a789b30cde1c4c31988cd032233ba121c9b7135e1b04312832b00ca26ac30886710c660fec121445d87f6117423f432b932e01944d58611136e0cac3a78d17085219b43518fc10c6510a63128c448657265c0e989a30b5a01944d589b30eda23345b18c8283230d7c1fd81d31346165c2d689971dda16ec4cd415d802e0572032c7d513261a34032415d83ae23fa032c3cb02ba1f544c981210c4a1b840e980a5013e01943308bb5088a15cc214848682bb1f544c985fd0106020404283cb136626bc0c88bff06be08cc11689830cfa057475a8b2b03d6184c05280a30c6a1afc370868d0e010576312808100c231dc427891f01c60cac0ae80bc98ef105c1214191879626cc3ea89930322262c1a2902d18e6232c552832305d6263a639c3450e2d206617183228487147c12185248fab18943ea8c7713051f563ea83cb13660d7c38d88d5172a234c5b688cd16c62cdc5cd81d3134606cc4db8191008a36240998135049e02a40f5881918e6320e69889ae98e7074c4d1809511ee16c42d987650f3e035a40cc1d3134624ec04a88f7019a16b464187308fab19ec4d983cb8e9e32e20c8c20d032219b45f041918322262c1a281d3134640bc4c9820d0dc219ac331842d0d1e1a2c4c189b3041e084c022871911a623545f68b9508de11b427283ff114224ec04a88f701f203d454e42218c2e071c31a41918dc206444d9820d0d16198a0c8d02f13260644022835f0cf6074c4d1820d03661c6c46a88d7172a1d8409980f3066e0eec1ef898f073626da0c8c085010602044c190311d6a0d7c81789930cf60c4c0e989a3041a192c49d88f703661c6c46688d511ae2e6c5d18b95110e1d8481a833701e604bc0998c73018640cc15d82210faa1f4c3eb8e690fe2206481b819107960e5462d83e518d60b6281bc67b03a6268c04a88f70be23b2c233878303da18da819c1d32066268a81ac1d313460eec819ced1131d40c610680a3013e0d8c3478272a05f08345ffc6e117fd40b607980fd162e266a5ccc3231732093a6d4c2e31b5140ae00c80ec9e0b159c7824295852a0a6c1f250298952128c2f9429385260b62813c6110ca940961a89008a0471b0430987a10c6a407e1c981dd061140762ce8d309d87075c1054d2582ce0f7a0e9c75303a52be605f82ff01d2261a3b9c3ab05c60bfa0e9c1d3132e1dcc2a4899b0102020c042899f0a02) (ReplayFast.packedGroup 6 0x2e2620584370ce22e22678c4f9186d33be351856908f933ae1758cdc99c727c417589ee99bf171c2f54c858676321266ecf890e61336651381eb13b1254e4a989d6999727bc4dd89f1198b0d141de8eb892370184008891a997b292c4ff8a6f204a273265bcd8f148e168c5304ca3821e1502649c1b31f223132648c229065d31de06783511ca9070e0e081c302e601340a44c71872a28ba55bcab71575315e0308013002a00444604c07858a09ca5eec19b0f952eb61668080967704642a04afd921e26f2040c06101012bde03085e11b6e004c0088b3f007e00f419b43f18e120fc21e5c671079517a61aa85e895630d6479349b786ba35524c1c685130526ce3628cf0934f13ec55849a38e162bda2f4c67f0bd10e9e01283a68c57009431543d586860f524cbc0391ee9264e01b8e10931f0b947a6498b86be33124c1cec51cc925fe4948e20919f0d7c467493b869e3f3a487c3511d5509161a78244920f1b4479648c98ce623221f9c3f31b9121de3398ebc909f1b945ee473b813a1cea32bc48309a6121a0e9c0610026004400a88768147301c042409f8892361a042c061002200540098906810701845d640818026243a032cb670e3501864c7899300ca269c34c8061136d018e3da886280c30214041808100c63ad403289a703a6268c03083ab0d7e027c321899703ba16b4051898b178e306a051c0610d7e027c4cb8065134e190c0ee80a312fe074c4d185ad010a020c04080631d6a195c62989b28caf263c4c98065134e02961b688e081470214041808100c63ad41d581d313460d44067830516764022050c3fb0c91027e4c7899300ca2f0c4d34063931e264c03289a700c607fc34c893a80c7027c4c7899300ca269c427841900c5027e32b89b3014a028c4c1836112fe0d2c4c583390142027c0848ff88147029419c898f132601944d380a3013e081435082748caf195c4c180a518ee0d0c4c549ab85d60c8a4cdc2eb117d23de1c980bf061502964db80a5136601944d3898f1326018438b86bf119a324432083fb084223dc4cb40a59946262c03289a7131e264c687869d132e02944cd84f915fa23844bf89b71356324c6384afd9336074c4d1837312fe06cc03289a7131e264c68789970d3a315a052c065134e263c4c9869d014a027c2ab84871946262c1fd8d0f132e26dc47b881f15f9328e6518065134e263c4c9842100c7018c03289a7131e36b44c94ca3936e018435f899718ee26cc03289a7192219041fd88f7168d32663708ec491ef074c4d185ad010602040428b3711ee144a648c065134e263c34c899298ef01944d3898f1326074c4d18d0f0d3a0d9c4cb8cb711c2266c4bf81b318af315c442885d136e31c603289a703a6268c03085ad0d7e39e4647493b80ca24ec4d34c67802e07fc47f4c5783a6268c4d58c570bd926ae0e98c911345263e031898f13661d3c4d54c618f5e1f740998e91049d30c61d58c1b8676332a4c7cc1b0e2623345b181d3134626dc0418081010a267c4c78c1f8b3a2dba60dc063014a028c336867518361c02595c1ab18e126ae03289a7014a028c675493b80c6190a422c8950ae110a608883650665018e35f8062812b23fc80080171c71018e4db806192762cac4718b8d19b22cac47187af10ba24ec0e989a3012a10a44cb85ad00c601844d5898b06ce307c422899a983f262c1b38657130601944d381d31346018c0308529196e30c44c981b3008a04d41dc8c98935724ec59588e90ec226ac4cd8afd83a6268c03289a7131e0ef475c897f15ab1a5c4d7c55b1a5926ae04a842903a6268c4cb85ad1656238c42e88690106020404284f90a2a02fc4d5830b06e625fc07e8feb133d26ae0318061077124ee0e989a3012a10a44cb85ad0e620ce403289a70146027c4718b8d127626cc1ae90189277238c42e833900c6018432b898306b60d0c61888458ed602fc1dc830a812b10a44cb81d3134616b4050809f010602040428eb5012a0ce4422834f067619a41a889831316238c4bf8c31183e21744348d210ade13e43b589ab132602fc21b8cf2908b021404180811d6a0d4c4d94095931e21144d980850106020475a8429132e074c4d185ad07421ce4471885d0ffa025447bc4fb133d025617283a105fe032457581dd1c7a074c4d185ad00ca269c49d809511ee144c1fd86450d3a1a7c4c989831e1e0ff47454845810a020c0408eb503a6268c21489970b5a1c5c4668b630cd117f6067833f05fd10a603289a7108a26cc2fe8afd0852350c4cd8ad51356343c4c98437010a020c0408657135e3ad2622c76910cd26be0e989a301060204042899f131e31144d74afd83a6268c03289a7108a26cc687899308522bf404280830102195c75a869f0bfa2b544d5806101da328c4cd899f131e26bc21b8c458a02171c1728f8e95fb01944d3869f192d195e03289a70d3e028c04f8656908b21144bf80850106020457e8c44908b01944d388450852319c0fc884f01ba318463b4c6798ce0ce463bcc41010a020c0408afd18ed319e2148065134e028c04f869b04e931560748b3586de0c3257ec065134e074c4d18afd15aa26ac6868713119a2d8c6334afd80ca269c214820515fa1474186830f06722c561c98da695fb01944d38afd085121162148065134e018400c841b108a17f428f85250a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x16b450f514181ce41a289fc363061106261c783890312056289eca59192a273215bc38f07160adc141513b86f2050a89cca21141a0ef449351379412312450a51359496290c6248a3095632ac44f8508ba11607ba899c3bd141501ae035816b1a0944c61758a1895972b2c38a512f817600f2896c5ad14dd44ae1a0835913790a7e0fd81db053e0c3a894c3a1071d449e52f8a8318922902671c3bd14352e966a28ce2923f053448f8ba5029144965098a171b62258a891c37b061544860f58a049d8f28bc54489ed14360d2c1de8ec6a23f0b3c39a8d311abd332e66589faa2271a5c889511d8d361a9c2134e4d9c9a295a88dca5f140a286c6d489d295530d2c554511982f605f41875117944203f44df511586ca0c32763ca2f14362a0c5448ec713d90b3e5b78a26858b0b3c16251138d46109a888c2eb1ea9443e3578388924f283449389dea21b037c05e4e95a0020cca47ece9511f93b061728ec0a217186481c4b1b96362432884c09107a1336666c89f0a20f15242a091058a7e246c08b844d0081440e1fb8454a2030dbc18550ff85c21c0a87ec3530676286287dca2f140a23bc4f650f980de01c41dc50f7875627f2558ca2d143e2ac44df50f5879e0f340094b7f85ca2dfa879c309061e0d94748406b80d61c4a078c149029605cc07850f18c321952877ca4d0c32292a7fccff913c543b651084f9143d439e8738a48a1d718dc4b78a0103d627a2874cdbf0e35329e6538a790c3229da873c5ad14d943963098ff2a1c712c421250e195860c7a86fca830b46299286ec68b1809436e21b84f908d6211c3f450d983d60d3c127489b8cde226c81350d7878e0f2454d50d586b22e820d4c1a90bda063c09950d3842a434636d86549d4b149405f8ea4a19f323c28984fb14a512ae20a848109560fe2604c4f51811433634d84b8a1970bcc3e050a987f642a2864c1150a8d07e634481f915b1431e2a78e52a18b080418850c38a7e1504229810f123534a60d881b31a5143060748eb6a17f1a243314de182a2378285ec5e1217904de09b8fbaa17b177c04050bb8d0e3d3285cc74d213a0cdc8439076a12717842ef874b0e8e0214118c235066e424c29e82309e3f3c7c1c550b7822215542a050b58f6e055a859cabd0c6d42c62a58e64a15f08a419b50ad879a0f3c00a40ed8a46252c07650ab84520cd2854c5970a3d429e1b490a0a14b1a546b550a3a136424c1e68749210219aa6dbc015089a36da585c22d161542861e7810d06692f9e3708be6a13f1144020509d82324192849d09b066e3c9c83290930079426e1e78e7ca1330ff44d3509787560f7a84ac36900a60512849c4510cd50b161628702a12304ec16b82529ceb06b473a508f822e151a846c7050dfa0a94170508b8f9e1e0a844cb650ef5421e2f081190cbe151a842c9030e01420e1b18d6ea10311442298011008141fe0ba81be803b00540088013003941f61b18beea0f7151c2298084a0f31d4c3a65077846a244c2a350758152041a839c59d19a9411e1cd8eb9208e207a700c46d1c0211c2648c3631921082e03984230a3d03be47f80ef00da082a838cb631b052e5e1b080450e362e5c098506f86c2011457f506d8cc608d4051506b89a611526b3c2e11acd41a62b08f750a41419e0ff830ca0cb1bac376891a9b6f36dc2a3506381ca0c2a830c5a30b25417e27d8599188541762a6853ea0b71aa42b1836b0e5141661b18e26a0af0d7c1a389bca0ab0d7c4e74f578c1e3d5c30250538ac641463518d2ca09f0f34826c235065d412e0dd83cf021a06821d2c391071a0bc417983a507462ab2824c1f90c89411e5b18b28a08b23bc3088b6a9beb198c6fa8666a0871a1c051504189161e02660c30919820c3a81fc35d13bd40f621b8d3a9fef0a6c7fb413b852e04ea81dd03b13ca19dc53b503b8cde19f44f34d6194fa19f44f6406180c23582713c0611c4d38be0308e2e80170184005491780c2245a489c0611225004e030801280230184008401580c200526dbc0611b6d240e0308902985301846144ad780c22b5a47cc06111f1013e030804e80a3018402847cb80c21f2a039c06100e540e627c90379f7e1c5a554c677042e2aa438a50358d1a35aa819c0610102004400a801300821992818c6110cde18ca655c369195540b60ba8f7e9f97184c7e5501986d2380a808c3511e810aa6154830e9d3f018400a8e9e9177018445d85e10bbe004245dc0610bc2177c0098db7117512e603082051ebe191425c8e26a0132b9c5528f2d200b1c2c1914ff99422085c5374fd98eaa352a7e7c2a71f9305f41dc4fa39f46403a7e0c53f0a8e156408d4ea180c200547504bdd80c20ccc3338bdd0cc53eee05d811a9f2310d4272846e9eeb01842de85bf00e53dae0308013002200544364f5d8f361e8a7a6c06108423a343208645129612ec15480729e5b085c33c865896171a545854f27822e0cda6d7c1f91b5d3b7e22a8ebd8032047275dc6090df6181a755c1371d2305cc0df4e79858a1c02732c4470a7d394616f82729c431a9c2424e1185a63eea6f3c39b0ef537261e783cd1d69268e4d188289b5b164c2c6818b1fb13556353870685b70b6c3814d218c262a5268bc115010d343e471885d191d343635f84e10df902d605a81569a13154c29f4cf3846a198a4b5c61312d5) (ReplayFast.packedGroup 6 0xe541728c3b11de26e2942c6a3250715bc69652818a0610e469d4dab8ad613d46d5527f98b21e0c55787cf01920bfc181834f03e149f61e08ec0a4f703442d78514848319cc120431b8cea0c6a55bc2e3156d489600b92249a5302646944231879a08c2837c68120dd45d63389174a0c313ec83050e18642040407f90e0991337646444b759bb22dd2672c67119c9090e1a88242848318ec120452b8cee14aa1f8c03907e1234619d88d09a53008469442318dda08c25cbc681172d2bde2ef8af6a013085c804497b8b5e25ea218c679086107e600d81f8a1a718648695095a12a051a66fc59919bd32161718c84a2fb18748be512985ca44a2825c5dd209549e6337871899df175c85b491389ea33ba248c23512250aae24d849080c30aac030527785ca49d62d692739f1230f2938c09901360f92937c1ab0bd949b63088fbf0ed949ae36d821d21e149a605582b6a4cf3e248ab5265819e310a931c39518354986653882885f710b417d513da27a285292fca431386322c505525d85fe46ec3fc525b872a46ec3fc8c3a82b31edc0ac4d819b02290a92cca1b1aba27b292bca111aba278a92ac1ff1c5d494e25b8640956f033c19f8ab6a4a315b4925524f840a0dc4717524d8ada0dcc396463d8ada18f2925c3750e5949263698640a48f0cec1a289baa48b07741885243840a2cd2920c74f247d23861ba88e0903b20746454d0d89f21844686523f86ce1c92645c2eb068a322a73fc4f900570d540154d0d9cfe343291ec7550e4948ee4748761198948e648789bea46f0bac7b18d5ca46b19c48ae5233987a18447c450db854e01ca686c4f90c221efc55e840b0ce245d486d86330dae3432918c55b190548be3398fca95831c34560830aa45b455c5e09024a45718442058f1ca45312ec2598706a44f19e44f25225822e38e278ecf1d0a2523464688932a44739fc5b451f3a3e6274a5bdcb7b0ca5488689788faa43f0a84151830ea223102c88851e38022478a623c1dd188d48764718b6ea43720746ae491f81d20dcc2b3891ea43315b46f14bc588160c2c18480bf03ba2f1290bc09503ba3f2a90ac2e5072a32ba909c85109d5484622b920f8336483600c811aa3e328bc52089ed23e2286a905c2eb130d397e1de8e5e8c5703443154f6181fe03247b04f1f85d60e6c80783bd1e3d38fe71f8a5ca413081c323520794fe285c6ae89e8a40b29c40d989cea40708147cd5109811e4422900c35f137547fe75a8c5b1ed547f650589ef189a26f28d1c4a5234547ee4fe861113fd47e61de8b3e89b70d9408e44d789b6135c1fc808aa3ef1f0c0da51f5832e066c0a551f394a2297c6278a049d5f3abc43351eda3da2a028f8c43723df35745638f2ca25b292c89691aaa2ef287c8bb8dbd141547b66ae8a18a3d70bac414452b91962a944698ac5119a0d2c10b82eb0a5547a61ab8936a3cf26a48f2d1af1321478e009801510e5232636288c8a3bb477451c51e18cb20c643e051df91de27728eeca771492458452b515f811e024437383d10e99259e88f914321ce259c8af51db93ca357450951d98bda474a8ebd00f22854756085803ca3a72dbc512462b819218aa8e8c1810369473e3088ae30c5618ca8e6c2a7054609aa8e5c35313fd47261a08c68a38f05cc0ba830aa38b26fc5b789d2a38702bc06a51c18aca394a865ce2b21962aba8dfc5970e69062600182f1039206228dec6371666306a8ddc2e50f8146e642c8c4ea36f201c18f48bd802a22f28daca2105ca27da8d9ca2505ca27ea8d8c09d013217ca8d7c09d012e266421b846e8eff26cc3bf8f52a35b1ddc42980471c0146ae5b78a28a3532dbc43651a7996a2742644c05f0eba215c54d84e91911469604c809b07c53a860088ea0a053235444388cd173606cc81485f3093e40c28d1c4a90c65349646b8761119a2d8c1d78d250e69468601c80370cb1401e16b9006a33f10343658632a0472e6c5b19022a33b13d42a88604a3370b8c414519983d63f2a8cbc0f30265465682c90f9227d464e1ae835f13710426084803c9ae703941884abf97462d8c65c8aeb0d7e2afa18dc437063635ca8c5c76710ae462a8c6c18f231946461d082e50711463e3c78f818c3a3e02773c2151dcd46360c28132a31711b4237849f09d5059e0b58167182146260d68780a30f033c1aa8130a30b290421b8a5ea307116c1fc51818dce1d3274fc0111d3d45fe27c8cf880cf005448d80668aef147c29280e90aed451e2529146a2fb077c173821103a945ee1d58a02a277014c89d51799a1e2dba8bbc9dd042e282a8bac61116d1338e6718a2ea2e7186432c5171943a276c51d8d5d14110b6e37482daa2df2d8c88f4b6796ce1c4a2f4ca05148229444f68a7d14ea17a44e9516d942216b4505515fa2be29c2016ca3d13d2296c5008a4d005a273a8b5c363061545a62548732a2cf0ef4513516593ea07ac4ee516381fa20628b0c4f918912a361a38a8ca24344844f64141a26e283209fc13f0282419a8afc5ad149945764b7877f0f41456e53b89e711de27fa797c1eb1e5e23ba772cee516dd45661de8a14a25b44b45414d5d842e35728abc735073630f44f8515587360eac4f85153821a246a8a8ce030129453e2b08e52a29b15048a5c4d908ad45265918e34a28f128471a5145817e04ba8a1ca2f144a)) (q (ReplayFast.packedGroup 6 0x1b3a7a8cf5105ce1b3c9b9c6211051099e3498724829b0db4074856718aa1ca412d8267065e4dcc0a652ed8d264bb29b9d1f525d1311e62385168a3b11d421284550a3a3e0a731d02715c61b5c731536f8c222fea20ac415002a11049b74b2d8cde1db45968bbaa6d74dc49b58514a6e313ec27c8a52a6df13b4240536d8b320bee2e382faa6d732dc2cc8a6aa6d307dc1128270895711142554d6f9ade08b45ee4efd85aa0efc77e536797363f2c0f289b316c6184c69887a123460bdc1d988290f06353475342fb919a232c46a8b371622221c64781250bd60fec17d502d815a05a4556470782661eac5528c8b144511ee07583730ace40b40a642c789aa190404882c708f61bf226ac64109aa1c1c23dc47b185d34a642f8b3717da220c2388d290be54d961a883ab0b4621829b1c18303020c82140c2810d794d0e9a18a4ea6c30d144e8533b9236020499d535f8d123d7a8dbc8bf236d193e07e83230c9e14ca9aec9bf0bfa27c29adc6c70d921e0a45ac0150022004c45a53598d660e229abc3951c7a49fa5edcbdb063d4d5633b8718a6a709fc1c45239944a48e44f84ee38d2632326c0ca43143e282c6c08ee324bd4d46369870091e3083447883e2a69f089c5f34fb5821e3ed292bd25714dd4d365ea8640a5970044965526d85d649b29a5c0db240542b61e790ad2563004495845cd8876173256bca91045a4d248538ad6a69308b485f5197821a465a7e3c039006a3f1c4ae50a5845a42922e6c5cd1db94d1e4148bf2a68b28ac1de8a16a2cf459c5095343947e102c53d4a9f948e2a7c5364fc180323f029a0ca25077a28427e0c4431f814cfe47c820300e5136e19784db066d0e5e1cb875ca67b1a1496b533b9d6a2d147505339806a317299bd00f143d4cd630c9294a66729bc33a8a36a66340c451d932f8cf629da996c5ad1751368e5278a4d1492368c5284be3901221a418f8be31db94cae1b3904e8f230a5416b8c6b0f2109de1698276a6031a54980532994de291c51b916114a94c9e523876b14a909d6337826f04ea083419c8655264b2cb493c5323826625f2990d03b0e294c7e15087009ad708b46b5531d846a2ffa98dc369009a09ca786c9851e1a260298cd1db144d0aa603082a8a2c7297c4e98a0514360d648b14a8ba1fa2a2c50150498d424122857c3cd215d49263439248a62f07fc3235315894a127c2f55313950e184c53e5311943a289c8ba8a20a503186c940519786ca0cc2232c42d08ca465a987c2df040209d245cc8b90db907f60fe8642a06319bc33a8a38959b1db45669030a61b0dbc25c530b964611c2855c3cd21554c2653a8a2f1da22812983d0570e2d43ee5d18b63223e43ec53e5305950a29ec3608a88a60719ec33e89da845708ac85f53018456199297fc1b107bd4bf63a78ddea5a70d3c4dc4ee187564b4a334cee10cd147e60e0817302ee14827b5d1f91ed5301e88483d10106301a97dc0dd0a452e1e2b18b86903b207466252f9a01e19a44f852f78ace3e7a97ac9870e1a0f528f8d1f11505456e8ad8a28961f1a7458752f3930e10dc3848c6e930f10dc10b834901fa261c79652f18d1640ca977cad91c0e08240388424a5db08b41b58bdd1add03be07788faa0671b8481952eb86e623ca974d1c703814b9e375844f0cc14b966168012a5c7219c29652e18d7e38ca26ec4d909ba198296fc2c70586198a2fdc5f90bf61c8a96ed2d701061f2c331403f807e010433352cb802a004c96552db93fa0b8c50952d986d635ba96bc667175a1982570c37315c124fe21b893ea4a31d543529250a44f15a43aa8b90981f186435d42d1981e489c51c427784ee0b42016c02d14f1489e9138a769cff297c5288a7d148228144f68e7f13a54b5600d8e068bfb0b8c2fe52d385c60cec7f452d194be2a0c52089d313da0f5450d52cf925a25c44d68780a59b24944b489a50f014b2e020803d0a8d35ee2ab8d7aa56704441b692b31c0509ce16e822904e544b68968a82a3b316b48ec91c4a4af495c51251d98366476292cd259145d4b263529230a58f1c1c37e82c705c117a652889d30bd2281453e89ed14821c3401552c58d822802961c11912354b0650989cb13fa0b8c48752bf9206190295ecc3d13dd4aee5128a47139227ec1ca8c3aa573270c1a28a0aa56f0dac6bb5197a32e151a95ac33b06862752634c33b18d13f8e0678fe297e304445f852b381060cca958c03d007e0cca7d8c85d0f92144c17782ed1f614abe3a78d56970713e45c152ad8d7e02826b8c6d11ae14aae27c85ad18314aa6036820711f14a9e34f924ea54b28f433c89e899a7334c33441af835e17b2951c039006a00dc7bd52a18ade1aa4641529f86da35fa5f4c5ad166e2d8c5f49002a53b22747964fb98c3a186c3088709073616b439a88e311ce2174434888720062df43b591611e16390c2f580a91f72373294dcac110cd4a664e58a13252f3254650cca919152b0659b8b631052328456052958b5a13e45b788e311ce217443487c9110e2df4801876b1e16248c17982f11c1e17b455781b325271e640695291998a27126bfc6a31afd47c68f88a5ea1570da48554bf78eaa1a8c27a8bf6a51f30ec4e5528d8e0a12d625a86fe97832f04398488d80220054009888ca5170dd46bb4de98676306c17f81e51bd14a265d18c3aa50f) (q (ReplayFast.packedGroup 6 0x1a2c0e9899f09f6315c2d18c3718fb1b0445a48558e9e215463e8d571d6931f64cf8015002600448428873118a102c81981d30c22372c59f84fb05c63c746868599003a2cc445e4855802a004c0088855002a004c008908510e63a8433f88c50816117c6e58b3f09f631f445e84f70b321b5c289885915ce4bc465981d298fb004c00a80111182004c00a8011118a13ec84288731d4219fc6e58b3f0686102c2d1851310be218c55e8803249a3ad40f583ab18f9493642f8bed10b22b9c00a8013002242144398ea10cfe23142058dcb167e432492681d310fe085c8138e350dae138484650858026005400888c51b962cfc02090850d2e074c4cf84fb24e63ad49278ea118ae168c45a86190e9e4eb4926887f25ea2cc400e53ad8c323a8433c845f002a004c008883b103600c427b86d71962227459b8b631cce20a42898f110e620bb4979c3fd0ebe4d6a939c013002a00444cf88c524e64ac62d188c0a4e7004c00a80111182004c00a8011118a0104842899f09f6074c9398619116949ce6e58b3f207b0b8c9394ca9842e0cf417180fd25e632a440c4dcb9236020457a8eb50026005400892b11216007481e87550abe01243918b5b1d421a5c0e988730c22005400980110476267c43685011b9540f60088013002a4ac4485801d1236020457a8eb5117a4bc411d9053116a267c0e9888d0c3214042e3903c9217153448552b18026005400892b111892fe62b48bf8a563246c0408af51d6a4ac443f8351002a004c008899f10da263c46052b186da005400992b097f31a8c5fc53ab81ce06f40a253a9802a004c008871717ea0d749d3c3532676230a241c69909054e6e281861f10514ba61b892fca58705f42e151d38ac23a12582cb05145e0bac50d44f7a51a13dc846410b821e042c972803c896b307496f86e50969418629e819d25ad3e9606685149f4708cc05d4fa186e6333c701819725d13d467d18db49e4f3e946f94c01980239bc08790649b5f1c341ac82fe807f2a44228822d0d123eb49a48f27007e35b46d792c2915b181430686cf82ee06fa313c48d0db21ae2002cb63166e13ec3bd87310a260a6c0b484a718b21d9402f879f106e22b4367800501a60be47a88fa11051001600280ad0c4d1b3e59b84fb0a26129c413840b07fa1b3c7a880d3015a02ac41486b120c13d4659b8513094e3a047a88aae898f001405590611e52131c2494f8d8b8e283a611c56708f643047298c21896e17024c1cdf308a23b14342898303ae095c977496ba5fa0dcc1b883670e0e432408a868b1f1a29b450889e31392474c3a78d2d274e238c46e88e70b8a224c443939b184e30846118e230cfe29c454f896a9f1b3e342e293a7a5fa0dc41b390c90d161d3c69686e10e9a437488492dd011a423423c928d09ef13dc03882e09f1b045438393a727523e3488f53a9a5fa0dcc38381150d16272c4e293a90e9e238c4e38d4b1c4621744e08ab913854e9e97e837306e21c1c34593a70e9e1b844e385012752238c4738869110e14b42f5842d09c2199484682c30e094ea697e8373022a272c3838d31139d4e9e97e83670e0e04540d985ed11062d8c5b78a0711062d8c442886919d24e4439853a584fa0e221cbc399072d0b3e4e58f8d059d4e8e81a891aa74308cc9cfcbdd065d4e760eb80baa73328449cc89c88e0f1c1c9cbc36725f903be52a8a5f0b3a294a05dc8fb017603ba383d2af21921a2c9cb92fd0e9e34b4829833906e6388c7918707142227245308a550a024e74437880f27314e76637842d21b94e6e552939999162892383c7110b3a34f450789c713c2294c02281b301fa1c1a791c9d313da29d450d8a6b1482297c0d98ce9008a03f47914fa780360fdc7d35397a1924dd2700c8571c014e565238a9f0a25443652a84f9148d43263458755247e3234864801b2219444652b89df141a28cc726867f222144363aa868b0dc2198c88682369c7738ec50d50c98d161d543918569191a2cc486e906b88aa41ac04890c89aeb35d49b88a42a72736c450d539194c629ac3608a66929f253c529538f8daa145c9c6ca41081629f29c5c4f3258d045608a933d8dc237c208ac74f0d1604540ff8645254e30b400d872308ea2b64711906b08aa4326371908c822b1d3c08a4d75a6e235d25f0c52500c20c2a08ac1150d1648fc6468723219211142278be10abe30bc60e86e12119309e4e28cb514a92f863458be1022a1a2c646923f2192111444a8723184e15c411b865f221b0b2c60e85fb0e99045634592a7022a1d3c91f872321924cf42b1856922194cf68358455183a08dc7d6510d8d164a9c3a7923f21921c8c44a81150ae211e460e823717fd307696f8c1ca1933e946f850859be21b8c99e41158d1600fc5f5938d022a4b5c0088bad08964b7c598874f25191cde1cd8736822b1a2c5f592a72552023408a82e121924e2c8868ec5185e42129c6c68b17c144360ad910ca71717642a98540a713018c09a50c9822a197c11b90c9033e2dc20dbc10d036e03940a153878bae18129c2cf3517aa023c7dd537fa6fe3eea9c1c19d1f754e062cb8d789e6b153479a8adea6ff023c0ce8bd520b94df629180ed0176006456f914b0a854bee2b392faa6f7114421353798abe2bba9bbc1d71be906be2cf81aea6eb32dc5358a750b3229427d0cfa10c3e) (ReplayFast.packedGroup 6 0xb02927c2e10e01037e06f8086a1c711cc87151e38bb6478a793ce070e4a0ddc7238f2725de113c881524d8d2e48fa8ffc5c7252d478e2ee801ca3530dd4782518f89b2067400e5165826604d405480d6a12f3eb43338df522064b52828c197032a0cda201c75b08061d72824cac719613d8e1758f631b7941161758a2ea02f140427d8a5f1c4629427dec3ab202d05f6073817d0a413dbe2b3837301d2052247bc885110621745b1938f11ee1dea559c9fb14aa2acc4e44f6b8bc20072354c6a916b13c8661b8c2481c303840434f0990d221746ba932926d644d275ac3671c7202340cd82391e9d347e27d86d50a263c3c06680c51a3d3a862ce8f211b05384e30d8e129d3f10848244e2188a214fc2ea8dcb8a86418429f420b9eea082a6b5c6430c82081c21180729ab303ac2df85209a83137496b4caf8d1212e231dc63b12491ece36a85a30f65022e2a38541089615e2044c19f1a81021e043808b01120072476c2eb11da3562655c5a3219d31f62d18c5298af0cf46574b758ada2bc2580ca4f0b4629a2372c6e516012cfe305860909ea15d2580c6e300392a4630989ce933f28a450a8c8b1399250e5368a7d1baa0b3a48dc5df0bc2112c980801c918b28841758a0c91870d9470148c1a70e2d442eb85bf02323ef209bc5490ea62d442eb8609032a04da45ec6e11cdd22d63a985d70e9903b62b5804d1169006622b8bd5003203b2367c4f50d9d22368e381be8d9f175c44693870c1a0234367488d89ea15442eb915f10ff15043068195003921e60eb823690e703cc5a8486d89f6337242ac3cd079e35ac00e483b902e237240dc6a12619070e0268e17022232ac0cc81c28f974d2401f822d15221f2c0cd83328eaf19ec389452b8d62163226dc2570c890f1e01a8037103225321cec50124450c6e34b8a12856f27a41b58a1684e325f44c089b119a2264211dc3cf0039021617a839505fa0214943916483a727844778a62810b4a3c524408190121f24308931880cf295c94c8a2680832f5c28a403b86ce0c2a018c5011831007600881d30dc2021200ac67d2331004e022918a8023004c00a80111182215474f803b1d4219dc0098015002200744628713119a2d8c710899e803b315c42a8e9f2752235c3b088cb162223344cf803b1d42005400980111076206c018891b010221b402088c300ce2d4400e8501160e3dac2d385a906ba0e6c11d84db077642b41ee83df200e0d9416a8c5910fe069c3c5423b802a0044009886d0736215474f803b1d420d744098ba316c6267c41d881b00623ad48ff823b10f20e740ef88bf10521f8c30d8de1056d019e42a8e9f275223345b18015002600444a191a880830054008801310da215474f93a911aa221c4658aa5119a2d8c4cf864b00763a84020883b103600c448d834b042e36f41e483c704e200745a88b0100ce22f44a1888d0b8a2ca41d18b7484e30d2c4658aa5042e36f41e383c905d62c44583918f0a5509be4658aa5042e0d2c4698ac50cee19543858323063e063430d865b1df22c445b6831b01fa03fc4cb8aaf1e123b9a01dc013002a0044020808118fa478c84281d3007621cc82280150026004411d88551d3e1c5c46b8761119a2e8c0f1881305ea267c11e803104de140443691ff072a3b0441482ff01561d5a137d04510aa3a7c01d871711ae1d84009801500223dbc46288730082246c00e8b51180622f443f81b3212e230201dc08100260054008804118fa478c84281d310aa3a7c9d4869b11ae1d844658aa520a22cfc63e91e31d6a08148228013002a00447b788c510e620ec01d881b12360204138826f06de0b4c43f83e30366069c45e8b51003a03f46e5821d064942163448666a0a308f499d5045847a215474f8015002600441a393a698fb004c00a801118ae215474f93a9119a2d8c63e900f10d931f663e8c56a06707946a6882895f746ec33d8afa9edf004c00a8011133e4ac40098015002223047b5c8551d3e00540098011275223345b191a890e7267c42a8e9f002a004c0088c57275223345b18873118a38862d191a890e7215474f8c5710e6007400980150022010448d8b51180622f44a192cb10fe17145d44873802a004c00888c1133e14041dd823d10aa3a7c00a8013002200c448d8081275223345b18ba310da3dac1cd900f066a2d1499d833906d247fc11d887f053220a47a088730eae074a43cc83b103630f411d83ab154616a42d382fd053231622dcc879095231642dc8299202d372e5888aa5157603f438682ef05da265c2994d0d8c323efa45ac4f51c4121ce0098015002201040408667116a1a243098872993b33e464e90d499670b9482248559a1a215444690531b962cfc00e8013002a0044020803b10aa22345fc88bd118a13e47b7856f10fe267c2cc8cb29edf2154828888c9a1b2154446890b8d4621c62ab8d2c87ab4bd438483d490ab005400980111182267c0088013002a2154485801d0a02372c59f887123c61a5c696855f0ace22f44a1887f1967171c60c4871933e4bc40e980110026005442a890b003a10dc2808dcb0e9e2cfc3128611196621c497b92af10fe3ad463782e31edd32ce97881d30022004c00a88551216007421b899f0a02372c59f803b047a4bd4796887f113a247c414823b1d69215600a801300222314842887310aa)))) (q (q (ReplayFast.packedGroup 6 0x3e1462c87b7076e01f44138883250a476203ec4fb0b1e1634263815700fa124a41aca1f0b4613ec47188dd11ce21744348817110e1b5428983fb0816103450e890b0b1e16340558161122628948ba85eb02ae12fc41a49139fb2244c6838a2092171a8c4858a250ad234b2485c5c7121628828a8c5b7019a310a002cb37000a1b520e1c3690ab2070a86dcb31144228bc1898a231a5a3e542af856d143a287c4df90db255e43244ec83d51451436e4f88ba526c9423e73486350c66079420150658a963d32816c2eb0ebe1d6c3c790d7274935b60478d6d1a2d406e01e8fbd823602f2742c5610a423a1406e446188c2144a7b0c6111a293c8e9c485149d5313ec02288e311ce21743d787dd110e1b5428981a9017e03141fe830d1326406a6e5c0231b9530fe172935681e3067c0784bad92b63c8a13ac61104e92ad60668ab4928f142c9b548ff8a52436a313c023205915e632592348a7b19fc75444d7a3664aea241c2e31ec1056e1a88fbc81c71864313408781c6021a08dc15b010d045e08b808681b3036404340dd81ba021a06dc0db010d029e0538086802f005c08d411d802e047220cce6118ce083426b85d70bc2177c85e80830af2413c8a88331128e013c0ee853b0a7a021c39f8ba7187e106424144d7841a398426b857911fe07748328331023200745d6904f0e9a423c3a9874f187f4dd497d934b238a238c8c98c3ea6974f949a589e720de28ea9f2c9ed20de29029a5d34b13ba4ecc4f4885b0c322b04466534b8cee0d8483780650736287297dca8113d628b44e88a3f151229cc5b781b306b619e40228c6111c5423e26b9065128e39846338087088610641fc8d71092941961e7808291ff400404a8331079e41da2bcc20504524004856833089af3984633808f012215e4223908f09ae23fc10282388af302440478e6118ce15e408b9001010e0814226823920ca37c294ec9e10b4627722bcce61011e319c2a0854720ee134c71c92031d224abc10283090af243e4961926f8ea6182a730c8c3022210a41e783cd1b6e020c85e922520ee398411c934b010d39860ff90670612039448190f91cc1489622385590a8945d62cc926ea27b13ec2d084071a0944de27d85a1093e3412896c0e70b7e108429341018ba20404721511594d629d42e38a5ea1bf29d40d989d2a1b744f489b8531189203f44e0509f877a411a7e6ca251422272494b8a5483b707fc0ed4f8194a2291450f89c3208e291a7b7d37510b2217455288e3225a1cc492c4f27a1be292a626c5ad18993b2e48a8fcd16f939668aa8da696ab13e45aa87169a0713e468187169a4319f46904d979d963962137c34b11a6232c1378ac5154a2c448048f2d02021c243858f811cf6365c3c7416582ca05b42f64cdb8dae45d262ec70b086e13ec433889d22c22c1c2998b690cb217440598319057a3172078c11106da014c9128fa101e1247e21b85010c03186445f929c823f03a41b9805308f6047c300891f08463dfc86d830c8c03180465d411f9ede0dcc2b38cdb032a4bec860811e9e2703a488a4df9842e0cf43398f1299c30d0c6704dcb8b1e16340b083eb15592c4e3428dd116264a2c3428e490ace22547938df9212d33861d582e319c118061b9855b1ca6308c3008cda978f2f1c17e4d6d88a2372a0cfc36d0ab6385c549819f128e35b20cfc55b1526114c70b819f25653eb696e8fad09ba0cb483b4d6da13e14f46b64c358b32102c33f8c349e8707747a153e381d23e4a9f0c563175d4f7e2af86a515dd4f762a692c926fa4f6e2a68b56a7b3491c4de835113dd3e365088f8d14194f5e331825d0e09315e4fd8a6d146e315c5084ced88a21982133c37504cd32562f88ced19294f5665b93d398fe30f29e8cc3d019e31fa9e7ca1f137e28744ec802b144d4ede9db8a4aa79b274c52893cb14812ad673a85a5156a1eb2969d3cd25a626ea9e6c35106b627529e5ca0513da00ac53e53c988ae134c04788aca42b292c90a8a3aa78f0eb468f53c3a78629c272fc9d31436281453a8a511cbe28ba9e2d0f508a62a5a9e1ca4d139e299c6fb8a00a4c726f44dd9263137d41062e4858c891b123482053c18f5e04ca9dfc2e50fd1345621b8d1518914ef691589f2a76f29dc9db8a3aa15b43d4856521593fe29dc4f38a29069e48529ddc3bd1ec54ee62b68b84a76f27fc4f3802b13994ed653184fb14914ece4f084fb13b9261e38687090a0228d44f089c7141e261c53253b1941a4ebe2808a0e9d53202c5628b6d100e2e6c30882171e5a07ac86c84631d514eb63f58c48a753295c51089f713be32cc52c53a7947227cc50e89db196628ea49fca210a0224fa033ca5700ce1404531533b93f213ec4fa53199bee271297ac9d905ca2752978c9d90cfe287205ec0bd010d24fe4f88a21144e28a45128a23143a171c49f52ef93ee27ec6e292971375456e503935d143d39de73b89fc822727dc49d89de807b044c01e4c7b86e20c2a040cba50ffa02048ad44d5943e290c50590ef18f50b3616682c30dfd0b1e26a82c70c85135e043801d2086106426b4d718d3235c296ac9e90d822792965c41b0c8d4ac630e882903a219626b9c36f1ae53ab60728eaca5331a7c646528f842e2db4562825119620b4c36b928d0bbe457a163c2c7250f0a841705273885a47ba160c21505aa) (q (ReplayFast.packedGroup 6 0x4445f75117a22e29b28d4d15b14f21b34967515b8d921b0496651178d8229c2876ca5b0d82295a86dcd751e3a1fa420587eb1edd402652686c114913fce51e86c114713dbe6ea91dc9e7f3cfc19c8f6f14fa27b41ae8343069e4c149c98a0525fa35fc541805314823e4c3a78fd994a232ec9dc8a5f222a4dd46524f6f9e7e0ce496a8f6f06ba0d0c1a7930527263d0c97e8d7f194e29dc0298a391f2629249c893b50b461d3c65d93b914ae375494d8c489edf4b5479f83390d820d741a1834f260a4e4c7a192fd1afe014c51e8f6f149a3e4e07485671bca11ec3aa8f929edf1b0453f93910b461d3c65d93b914b63f645384f3f9e7e4b541ad8ef29e874b144fe4f3f93da0d6c4e94ef3939e1b044e54e2ba3c61d326eec68d09de1bf26d4caf9059a21e2691c54908a614fa595c2df1aa9128e2f585ed09462caa683c0af1de51dd625b842688e3102c33d87091fe6312c0f581ed03ca38ac3ba8c590952128c28c8471019e011a664c9f100fa28b45038ba506822b2a654c55515252c3e1d5877a91e70db4479415b819e4f52049c36b0f9501f603e868b1a5a024c2b789bf0ad22c3a049c07d143a024c2b6855b1442056c513890b8e9e2c4a0adca25145e242c50f840b200621744718ca8812728bc4858a1f012601f44df8051199243242a989f1144243b462788631006341c9e7915502b63d0c8ad4d0780fa332486489f1012626fc4858a1f0aa62884627885d11c6218c4018a2f22aa056c39c8cd983ba4b82664c9bf161f2894517890b143e024c03e896b245a27c2485c07d19921a1458789bf121627c40498a2f19b228940d98c3d11ce221c696854d0bda28842e38a2299b318f403e4cc980fa18f44858a2f199227c4049807d144a30f48298a2f1a46289a664c90b19b22c3c4f88a27137e01f4486898d12a228bc65488e30e9e377450e92f11e7d32a648589f1012630f45174b0f80fa2c3c1b68f04961f01f48d489d9121627c45038567012628bc6708a270d0a34b2485c07d12d628ba2d5c367065e2bd40cd8ebc812701f40498a1f0b5618f62af8af08b572894517859d144502960eb820880c7145c0318130812728bc2d18a2280fb02945118a1f0126242c2d5807d144916ae913809287a7434c55640f18ab603c2049c093014a288c50f85ab0d2e28bc2d183d3144a1d54598863d247e28844df89f12026313a1e9c5ab0d2e024c9208a1d014a287c2f28a23145e168c2d58697012628a44f8915727aa238c0678869137e04a41b687fb1441024e0528a1f144613ec51483d3144a16640498ba5145e2c3c933409387a6289450e80a5143e288c2cc8a29140e13ec2d5890d131a254434b874f255e28bc44a89d912b626fc0498679008a32a45158619251e23943df877b05da4f1a654c74f0d2e34b47b786bf058d0f4e1e9856d0df616aa1e9c5ab0126154c37d4093940e26fc1a28a1d014a287c5148a2309f616ac5109117086e0f5429989d910ce21bc9538ba30f6a203c4f8935d1b52033c1e98092961f186451540a58b5602942af86fb8d2e2bba052c0a5143a28945148a2f0df6159c2a689bf144206cc5c98a228df734cc2d540a5995233242d580a50ac62c3c210869d009e121c37d8bc29953281c66489d90b5628a434b874f20a634b47118d07143a159c51089f1195226fa683c5ab0d2e28a466489d9140e388c5878a21143a047c1ea89be999316ac34f8d0720120dd451485ab0d3e26fc517937920a628945118cc9143940263a78d770b5533260d98b938b3a21da2d5cb930b5624fe3a780488b572e4c51185ab140e1d3c95790530d4a436c711893e9727289c2d58b93144a332451789bf20160ce43a88a2913b219cc51586c10b76414c4f88a1d06ce281c1ea8a210bae2d4482e915f01e610b45ea90091af223742cb911e999316ac5c98a250ea2157c5148a2713b219cc3088ae11bca27c466c8a07145e455467090a923792e4e4ec8a230b56289c3a78a2f0b3a2e4c2b38de5170a281c67089f09727288c517859d0b56414c50e89d9145226fc1ad81b3008a21dc510854d172617142f688850f5e04cc09a80f3017e3cd42914b9395be447c07993c111c521de2e38b9302511856339861117362ef430a8876955b10dc280884110ce14cc58380fb231521de5cd8ba310ee257c7a08aac860b3324182500d8b8a2b7a2d5d00d0b561d3c41ac6a30e4916ae80685ab244e28922d5d00d1446287c5138a29106a0dc42d589d8906b28bc5118a1f0b4620d48ab45ab944e19cc51785e50b4613ec308890d131a25441b98367137e281c10b85ab110a238c48591d88b570d6c42e87dd1f6216ac28a8d89019a1e0a806ca271446287c51785a3143a13ec5148c370d8228aa7ecc5c7194934c62b387289793159c5e44d23943a288c4718b8d0eae28b434988e7110e21742ce8ab9143e46a44df81b30bda171c683ca2112271d3c71144c78d4e353a25fc5d70a7d127621490b70452002a03eca230bca13ec517845f144a1674486898d00fa216459b885d102e220c4718d230b1a17ac39a8731093a12fc14d8f0680fb28bc27d8a250b3a144c351845f00fa131c46e88e7102e221c2c685eb262a0fac25f8831882220c427444c7944e28bc27d8a250b3a403203eca2f09f628942ce85130daa142c486898d0b56101441a8d311e22) (ReplayFast.packedGroup 6 0x3662468c2c311a12f6e2808a9496d70b8c5b585fc96eb159c5ad49af86ee377a161c9af260a1a2c3a7939116ea445c03e82c31e864bf444a8ef306720f6484f939296eb26bc982868b0e9e4e441ec863d21922cc48048f43174a43b403e85a307422dd46ef8ef3067221824d7c3d9272617ec1de89af0dc217ec1ec939305d60d1c654882110122e34597866d17b532a635f91170ea64e4465485fb068e2f7c22491a51fee1d743e18dd70cda1c5446688cb16c62a9488f872f0b460cac1ef900901e6474407e8b5121d9375e3a986bf0dfe0b4c6da85fa99530d1c69283af0b522cbc39a866d11d21bfc3b08e10935f0f649c98bf50cbf23345b18dd7272117ee51586c1144d112636586c714f10f6622486bf0dc20f341e7801d0bf64c141ec90ed097a0eec9c88501135e00a446688cb25aa3cfc5b18b110cbe447c2e8872f0a6206047fd45fb8d161d3c74190dc88931b84224845f0d7e32a470e868b0e9e437437e86ff09b217ec96f802909ed387622483d921da4c1465485c527221404370802925aa3cfc3408719119a232c5b18b110a5a10b476491e3222e375e2ce911e99534e44370874d0ea61d3c88b93050b3a35bc4d743d98dc211241ec88b52722445c2ce8ca9260a447c01488e325aa3cfc5c68c9a99531d3c849874c8cd7167466b465f91ae1d844668b63223e349439784a90cbd0f661ec845304770f3411d43d98dc20f6457b85470cd63b2485e4af7865a19aa1ecc6e115ee445c1ec85471d922a5e2ea85d900390f66370866525aa112457b91171e7e2bcc9828c9b11aa2e544698b6d119a2d8c54b8ca91de61a0402280f3023204cc3358ec9041a002c128910707b240243bd939095ef1b8457b8dd726092bde37086651e7e4b5422483130d021c5446a8b951c3a151c7648af68ccb1a3c11686649c3b03cc0888e1d1de535be8b788cc88933fcc2248bf78dc6027a224cff30892301232fc3dd05aa46a2224cff308921a3435f842d1da235bc27a8e79066e197c5fb4e7989ea1a3435f83cf0dca39e400e4d6f9ade43b461f8f3f11e63ddc88b4ed1885a3fcc6b790ed187e3cfc7798ed1222e3dbc7bbd3050e2e232c588812527213dbe6b790ed222e4e5c7a190531edd3116280859d188a14b27b7d00909f216b48098c4c9da313d434686bf0dc22fde3a986fc889335bc8768c3f1e7e1a3435f8c05085a11242228ed1009e3dbc98293971e86436c5fb856909ea1d5431e918f1eee2b465688604a1b7445c818c2c300f93dbe0798fd71e7314049c84ed1821a4b940844c058d1a30126b7c68d089622446b78119246935be225878d1de62c5c2a38543201217142a88557222e4cb49824c3f8dc200a24d7c7130e2e19b419c8d6f1e7d1ac6818932e85871ac479f92d507420b942f293910b3a2ca45e388e311ba009414c81eb03be1ff440b8a7912d226943638ed105863ce480493b5187e123c2c689af1ba93ce61618ed11db3159c69642c38bca1ac49c892d505ca0e8479f859d178e07ac59488e30ffa3b4476c82f505863bca76ccf3f05ca0bd423b80850e9e3ce471190ec9da31ac496a82e507423cfc9c8859d178e07ac53c86c7134a25a459488e30ffa0bd487d8883103e009434584771de606cc7688d1d1dfa3b6439d8cd691a329dc3608a7e8d634e443a786a507420b9446886b121d923469648f6f06a23bca358d3911652237440b88e30b3a1afc28085c70f92163465386b10dc22f9c37f8029041a0b4c9c9934511a13dbe35292c91de6263c48990089e73445c2ce8f4305ca1404653926685871d3c88b93910b3a3d0c1d082e51e7e1afc34586e10dfa1bfc33086630586134c79c90ed10c2402482984f69e731b8445e84f6999f1f0442c86d497072cdc68f472d90ba1f241768d1e88ef1c445c1872d21b611da641c74f174d1cb61b68b830e9e3e7c3964477a5aa4c1453b9393042e4a149828b8314ee04844d2892512d229e479c8ba319060ce41ba836d125e0dcc87b92d51e864b6c61882ff117e077c05f874f27224ed42808d4d14ae4d6c39185230a42057c25b8477097e1702641cf39260a2e0c53b8a79251e4ed445f8c8314ae333c95d8b5725b5333e9478b8302224b240298e39199e05240b9845d0e9e32ea79cd3051e724c145c18f6f21b71d3c7cf4f6fa60a1cb495d4f39900e29dc1ba836d23b601f2641cff3170629dc65384371e72227432c866d19060b4279ccca71e724024947836d06e64a6a79cc121134a24944b493911b0b168c0024b8394ee329c53c86c70d9226944b4856d0ab6159c2b7911721ce43b48048ff31baa13e421b93911ede436c5c1886710d602b459b8827158a400c2c68dcb0d5a074432e472d8e9e1cb43368d8505a11cb694790092722168c9da8a77194e4b5479f8a79258a0834108872d0ada156c2b78dd51ede43b47f988671e72209c356858c8e5b01f43a7928f276a29dc653900914f21b1c36489a5124a25a45c2872d1e861a8c19982e523763fcc0798111117e1fe487688671e8a30fa962c74f251e4ed453b8ca70e4e15b42ad856f1baa43b468a8ff2a5774c1494793b514ee329c96a9393042e1d3c393856d0ab615bc6ea90ed1fe60b4468a529ba5b620a2947c74f1d4548d63728ced022d48b61769372a3b30da48ec4d418a8614fc0878d4082171144229810aa3b3))) (q (ReplayFast.packedGroup 6 0x168c021856b1de635bc42d4043826e3fcc353875309ea353c8f186bf0dfa1b9c00e8b2b1b3240249c884fb0dae355446882c3194e18340d181b90376065c0ca80731de601bc1af885b090e11f446688d311aa010c12f8269085a20a45628b9502660cd432e8319272505269c883af0b521cd44718b8d02921c5a2c0c36f27c5052646885810cde04dc7f982c3075e4e442d4873511c62e342bd86a711ce221c19c834706be4e4c779931b0292445c0d885ed0b8a375480c8111244a42b22c0c3af272216a45b3457b9e7e4c820a4c1371fe60ce41a3835327263d0c06dc04d26d213d42b58dab090e0fdc06d8109029113662ea90b08333176459d4137826e117c161814d260a1ac44688ca708924e440cc91170ea613648768713086e234c465934717da2b1458891af16d22c342158cf91892342c36b91e1016617443a691a926720eec1d781ad06be3fea26cc199222e04dc22f82c3029a4c143588ca709b204841af871b268e23345b185d70ea64e442fd911f05d6165c2d19393201215245a885210c12046474844d98332445c09b845f0586053498286b11de633bc9c98b2f119a17ec268c2eb24c106669c8845f0586053498286b10b3a35bc389413788be0b0c0a693050d6223446538449033204dc38988cd11a623545b18ac5172a221c9c884fb201215242a791171de6167468e88cf0b920d7c0d987350b8a172c1d78465235210ae32c82bd0ca5066679c90ec826f06642cb842b272213ec2ce9009222e04dc290442b8856402427d93908857066439785970e1a117c161814d260a1ac4224842b0e2a233446588130bf64e442d4857b0b3a16042c191170716175c3a983bb077e0f0429f8605116a46a421684e10dae13420ccc45f0586053498286b103324e4c9c884fb201210ac032839b0bf5118e1b28f7e88570534982845f05860d7c1a98ef31e86385c54990c083330b0c0a6930508be1ac46b78b2e829b117c0a690ed27220664215846309b213ec804854d0e9e3fba26cd3931e860b8c1d58ef30586329c5b587c92012238c3968c3c88c7053487684d90a9a4abc23144d996ae136243acf370e691cb616185970b3a350c6bc9117270a3cd49c18d0889b310ac77992d5058606649c983452722053487688d1194e01f41de91ef208e10b425f911688ef0e9c127446388563bcc96a804503324e4c1a288d127220b0c6538bdf0892402427d85a3156a11dc53c8969134a1b249ad8c5908c60ff426c89a3113913669c890090b4623440cc939317be13ec2158ef308924b540228345156a11dc4d282c3194e25a453c86c90e5a21d422f82d11e5a32c486984350d5a46a42c6818b0b25118e2318f1c88ef1b04366840b245625c44d68c5908c7144c17682ef10be2abc5f6843088570534876855b08563d0c3a78b848857234416184770ce20534876855b03324e4c22f8ca708560fec2058631201230c49ee85230ffe4b5405f8b6d15d2118c6fc442b8756234416184770ce2053487681992726329c8de81eb25924b520ccc14d21da117c16184d9033210ac70b8a939e662a4a215c4d9029a43b422f819905862b0488b875500de10ac2eb8ace80df01bc27984b71ead2b3e82e83f727912b0626c8c8320623d0a26cd391029a43b422f88d105862f7c2a6855b0aa640247799117196e13ec0d9815b1e860d9c47b85ed2362172495792d51e7e0b44754896683330534876845f15824b2470b836d02222a4c029814b09b206649594ac199063d0c9c8814d21da117c1618ef326fa402406785a327a518562a6836d06ce4df20a6d391029a4e4c46884370586329c2808615222e1d5456092d51e5a0f5444e8ef310520b8c9dc8f429583185488b8501029a4e4c46884370586329c9288ef318de219c957919b1e8518560a6939311a210dc1618ca717060494622886b1e862b1479692af25a90536468843708be0b0c65386151e860d9c567911727221404092859d1726219c0d98ac11de640247c9814d00a52e0e2e39390959f18547a1836711a210dc294845f0586329c2248755277201245d38ef325aa3cfc168855f008a40246ba80952722077455a8b830b9e17448d48215159d2e0e2d182c3194e23449518bdf194a458468a8a79134a219c10886c91705185649f88d108be0b0c65392d51e7e0b446ef8037042a08446a48ef3008a18544d28e1d27221404556882905ca01f270ec8d103662e4c9c84615808a0eac46884370586329c5ef86bf0d8207ac4d686150fb6210444e825308de2da416984e10dae1d3c3814d49858614a423b8d491c231d3c6f24d498586117c16892d5194e40246ba8d490b464e426efc2c308be0b4417a88d1086e329c32c889d1736377c3a78e111de6379423b9009081643aa708c2c308be0b4479f92d511a210dc6538659114a1f8478a82f51e1a228c4238b95113a2d8c22480451ef243648c68251098629e416a915b1b36004a6efc2c308be0b4479f92d511a210dc6538659114a1f8478a82f51e1a228c3f5889d17462d8c1d58bdf08923454777870d0a0a0bf417f8e8902d630f26ebc0dd029105962e3859d119a232c46a8b631622221c39a829b02c906062ef8f6a82cb209c280853102ca17b48d888290b1e06040598c59070242d2685c5c511a2175c9c88d0b21d936667ba8c169aab13d46aa4ca98b52) (q (ReplayFast.packedGroup 6 0x28144fa89bb13e6168c8aa867907a62cdc5b188bf0e720bc43648d1e8fc7192c24286190bca1d442a9855f0ada15a418d857b047a01f46ba923d0cda1a5c396877f1e9e2dc49ce80948eff4f344fc89f513e627f403785a319e11cb630c92a3047a192c17a82e523764f34414888f107e46648f38a6313961b761e98a388af701f4242856d0aa6157c6ba87510af624fc4f689dd13724a7436e91bb23711b764ea87250cbf02547a78b710d2e4e722bdc36706d627544f692f513c227749b289b886371864325807d1aea0c6c31387c10fd21c3c2bd88590ff21eac3f5880f0fde0ce439088ff11fa17143a686e90dce00740bf86390cbe26e467d89da8cbf3c2c03e8c8d24be4eec1de8c8b0656087410d911b137625f44e3926301fe464471e85a3160e0a347354639943626f45078a0b13ae263c64689ee8c4f01f45d282eb255e275a2bdc64b0fd21fac47f85c50e9a1b5c392866d0d4a488c4ed431b8c32192c03e8d750af60c6c10b82eb0fd21efc3f58ac511fe17143a686d70e4a19b4878431b943628244de8989129a283c50586790b460f4c59b90cf08160c6c392457b80fa35d419c823d0c964b4430c839b0bf628244de8989121225345078a0b0cf201141e985a3156a2cdc5b188bf219e1ce417982f125e512162a9855f1aea15a42b687510bca28cc5298a43138a296c2428a590c3215ec2d182810d2e1c9419c807d131e27dc94c923f13be28342fdc217277515ee2a98a5e890b154c52f833580fa154c2af8a4314a615a451985e50b4612140a68c250816433c42e88e30e720e8419a448580fa15b42a989c50abe290c529875120420ce44c78335a19227da140c14d1e4109a63498b80849b284c50b8137137a01bc126826906720a041bb89d7066a28440d9896b142a1214266d053141112165088045090a1eb4441813301e6283c2ce8b930bda4034506448594222d8c6c18a0e866b0cd44eb43d3808a0f4a224c55f1a5a414c31e875516a2175c8af905d08ae48346b48195116a1bcc30643358c7a28542af87550672184c4de894d121226249bc86a3141201142248335090a1eb45a885d7141e01f48af8e3b01e64174567900f08ae457429188e5241a102405f88ab053a05fc09580e3231112165cd8b630c661cc41fd9380866b085416a8251066a1f6a224c045142a1794309894d13122834507833507a722741e9433597362d8c31990a90e610a061348339049a04dc4de894d1212262450b8a1300de08f4352837113de0a049bc8a1085030eac30981b30efe2a8c47188e511d2224c3fe8f5b11561d84319901103ca2c240c883e50fe21fcc15987e3155e423c1f58b73050109a609b89bd25fa4f841348a0d060b1534161c74f0e4d09a6134900b142109a65048a1503662e4c507424d849a19b413485630e5109a61268a13141219c43a78b9c849b284c09b89bd00de0ce4126837113de414c5048671142a18f45088a0f036616746c18cd311c6239c23487af110e04cc2f680f30b8a2b7c7c6424d86ee275c339896b142904de03781210ace38445098a170c2604dc126826906720dd41b989d7127a0eac55181eb11c6224c3fe83050c7109a67828a15254219cc4eb424d9afe04841ba837313ae16ec49e41379c22284c090806f141204dc1ba837313ae24f433f85ba826f1d3c7088a1314123c1450a86710ace01bc7cf811f13ae16ec4f7406f80864c1409b8ff300de4a14779406f826e3fcc021930500de414c804414980864c1409b8ff30ac62e42037d3910b464f4402193050e9e4e4427d85a3026e3fcc3518f43247e352c7ca939321da445c5c18c18808704dc46882c3194e2f7c22493910292010c96a8f3f207615ec46688d316c6209c5b68ac5234209a403790090b4613ec3bd8b6f1a0a310c414829b18b2017c3db88af106e36b41f586270822072c77c86c1099a132436e406f849a0b0c021857b11962c440a49391026e3fcc468844900de445c27a87530aba0cd42cb8605270e478c87682af160e0c3c8d443358586010c6b7857a861f14042e880fb0a6109360a482690586329c4688043207615ec4698ac5234223349c881371fe62f7c7798d85201215941264269889201d403b80792351093616180430af6235c3b088cd16c63cfc09b8ff30d7e09a488b84f50ea609347a183ab187a165c302860f23c6068c374833507c9093612685971ca509360748269222e1d4c09b8ff309ea0b0c021857b11a62b145b6903b1e7e4b544688ca70d7e01941c9830f08c607749c98cb1042e1b5c126833585a61c0a134c2c30086197c2bd425f830242c47da801c808709a412f93910086445c2ce8c531e8601bc779836f026e3fcc02686a7066a4c6c856911f09de238c2428869085a111c09290ec866b4e4402191170b3a314c7a1806f1de60dbc12f81371fe601348fa86a7180d09a612f93910086445c2ce8c531e8601bc77981371fe609a49c98d6f17e909a61b7804d0d4e4c6c9b49197003a0cc427781090882121212fc043222e01bc12f8ef280df4e442ce8ba90b9601ba12fd3910086445c2ce8c53026e3fcc1618ca70aca156480490ed17064a542fd406fa72216740a4813717be11241af81b317521c5c2e488d511ae46a4443876100ee17cc14a8f06808704dc7f986a727221afc27a87531a9e2cac8f18d992012) (ReplayFast.packedGroup 6 0xdac49789e5050208d453b8ca71f2a20a436e42818ea209a43a685d714ae00b44fe824500fa0b945318a7d062600ac393892f26ca292490c8aef1c56023419b8ebd023a44bc29085230b7a444a134c6d7005a27f4122807d05ca1d44531802b15de19b437486e11f2a007453b8ca7147206641ce8a56848b459c03e802d14fa43dc4fe8a1306764b6c531892512d2269401587510bca2bbc7f78af10d4a048453b89e523b6201c4048b631746204c7098821186209148c88ec1039237840a8815302aa169c3ad875f0e721f0c3f286c7036a0a0c16a83da805b00b41dd875100561c9c1b889e506722e9c5098ae113962bc47ca8a771472085c1ea8a57089201f49da82eb236e29e2016c75100561c9c1b889e515de19b45d38a13005a1d3436b807d15e229dc653904923b500b63a8802b174e2b842e285d700cd00ae14090c9050201f418d85690ada157c2a9875100560f341e7801d0dd609a4969802d20420c9c688402d9aea4f3401683d915d2268c19a84851492298c4c789fc890b184c33f884b13ea2b044fc4335938e270c4e5867f158100ae242828100fa0c6c1dd85530abe35d42b686e10d164bf43318339041a00ac4de89cb15223d8a015c28125fa0ce4345848500fa154c2af8d750ad215b43a88335141628244f786390056284a19ac31b05021a2c3708661085a4bf419c8485174a01f41dd85530abe35d42b68d810bf2197c1ca8ab70669197e1dd8c71156e297a2fcc9f71cee03f42fc448585020c6c2a985690ada1d44810910906ee0a4634286e117ce37cc12b91030c890a0603e85530abe15b42428a53148627141408a0d052227dc19f898f14bd0a462a98485050215b44e2855f1486294c2b48a3306360eec6ba87510bca297c4628a0d00fa29644ae89191332168c9158c252532277c02286790692085c4938f63100e202c30e8b3716da197c127829104a10a062a9848514b215b44e2855f1486294c2b48a3300fa0c6c1dd8d750ea2179452d8779247e297c2d1869705011de64ae8919133227dc8da80cf072a30ec3fc88011022205c5a18ec10712145428b857f0b0a09ec13f90988e5b27044f9871d85ca0e541a888608c030b9492d44d1949628c452290ef13ea0b941ce4485863613441e683cf003a478c3a8807d0aa6157c6ba85690ada179449f84f10dce423433686970e42329c3bc8601090a292c5268a31132a25645228a4913ba0f4c39687f11736485a242c601090a1c72300c60113991c760378ca7146a28ec51c89db147a168c49d87f10736025439c81dd1a5512160378ca7090a102c31988971686211c8678f270e3a4a72242ca7714c626944b4892514f2279424283d28ef3294452089d314fa4f2c5e2888d21f24b0c3054601938e27044e189cb13a6273c2d186710af5134603e831b0776154c2af8d750ad215b43a884d10c021eb4403884110ce227447f877905d61f8c94c92472236267c92f8c8b11fa268c4be89c70b9e168c870861b07fa3c723f1cd750fc6276c4dc8cfb13cd1f8e03e82eb12b624aa3bcc8ff1416282450789bd1312242450a84370ba2173c29980f70ef2275c33c804508da0ff44c986590c32285a3bcc23d25321a7c9ec86388c03154c03e855f1aea15a42b68601141628244de8a15142e283c4a689091312121450d4601902613442a9807d06360eec2af8d750ad215b43a882eb0c0228ec52589cd105229fc9cd86210ef2279c94c89ff072a2ada3bcc0fd14ca26a4494896d05d601141a48abb101a2e543f5813112ee188c062902d07362a0a300c07d0aa6157c6ba85690ada0bac41486190fc632844e744d18aa601f42af8d750ad215b42688a3914ee284c4e58437194231ba268c55300fa157c6ba85690ada179459786110c022cdc3bc84d11416283c50d840b195513462f285530abe15b42b4807d165e18046ba84d08ef347ac50446019aea201c4208867113a1f8c30089c119162822300cf0b11fe184421b86710a6610ac8f38b0d129e063c3c7918b0ef2180450588371435180621b82eb0c0231bc0234b2f80fa35d451d8a4b142a3c9c20582eb194e3c72595c9ff14ca292c4c789cc95d327544f089dd131e26e2567c3f71c0d2b062d1857b13fa263c4e549a3946a27cc518898f138122be6798e2a906f168c2bd47e3947a273c67d8a168cbf168c68f45f98e1e3dc4407842d1af915ee20586c1219e2cf44b144858b462cdc5b188bf05e2347c1d186c90e710c6e03e84850ad215b42af87510bf20c6c5438a7f14ce28f452689cf0b4615ec34b87250672263c50092af247e27a41ea8a168af729e40378cf0863717e403e84850ada157c3a8831b14ca15ec4ff92af0fc60bac50a923f06ce197a3f1c5f90ea2154c2af856d0ad2121403e8a650af627fc7938a4b14762a0c6ba839b0fc61a5c91f899f22b2201c5b1881310524d6439c47e394ee23442058d0f0e7115ee172857a8bf31d443708e2b0e9a1a2c2fc8c1c8af72a0c525936513990c6e03e84850aa6157c6ba85690ada1d442f2864b0c320c6c189857b0fc60ce41b387f105ca46ec1ca87f9107e0bfc54988370cf222bc52048378c96479c41b89a314812a4e4e380cf1489268e41b88af94624d944e048378c321efc56290d30fd21fac5868f0b105210dc62483d31ee2174405493388fe32524482898513f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x366c25490110a9a3a2c9cd80ee8e532e8c5b186970e520ce465c8aeb0d7e3822468ccff0c8118a65b18629136226740158bab134118a65d183a105ca18a405f835305fd18a61a983a116c6267459489a11746016402a807700f2015c03a88d1259a245c4ca82e515d618a4414850113323ff47c146298c5232e2468c99d16c6234465c492b9646479a468c6bf0ed2165c2ce88d11341249e4698bed1e5523461a98917132a34044c8809700f201dc03a805900aa015c5d183a105ca2bac17f8abf03ba02fc1fd84230836190c7198f83223a19b44bf899913021c5421b88d317da234248bcb63187a168c4ce48d18d0211b2252c4a7094a1ce21f6cb63117e23443af83ed086123463c1935b228e1ce244bc27f22f921fe038806d0b850fbe1f7858d1dba126c1f984c5082237fc21f483788523bd47014801873601923f8c59718a511fe1fb86608887152c8608eed0a46252c027808700e6110c23f47e5906610423f1c5cb22e9185e30b87bf85e21f023c2c7650f061eec3af83eb1b591dfe826915306611de65598a468d3b1a745ac47519a2e3ef223fc4b308fd186e07484e2827304e479a44cb86863b8461e83ab05c62f1c06888e303be079c42e87fd0f923c3c30d927e85770d6c0d980450f5a1f6c40f8841110639d43a38135035211b471a85ed0152041c26584e70f461e9c3ae87851b120aec803403b817e00ea3a3c1b306b604ca0e9c54d20ba150c0ce81d28e5b1afc39c44bb80e212ec96340fb81f603dc54e46fb90aa4b6237ac56321751bbe1b68d308dbb260c33146c19236349a018c5c70061197e5cd8b37188e18da0c9c0fb032511ee1b9856708f64f8a31ccadd092517e64098b6307362dbc2c1838e8adb0ec477f8f588ad319dc45f8c7889c70c3410389170615134606a800324d112fe2e785d10f1d12c63518bd08247171c0918fea890b17242cd84e30bd511de9838a1887eb12d427b43db93de4ad44dd81d9140627e41ed8a05260e0fd44fb88d70ec223345b189f119964554195877b01e62d444fa44498b3a2ea21facc8b13e10f6e0ec8a03101e0f6646b930683b30ddc97e81d906ee09a634b8ffe83b3076499d89f913ea27544f789ff042e0ddc4dd92b513fa09a44f983d5081627dc161855313f61664289885910c62a943b08ccb160909a61bb826913ee0a0e2ab8bae84d327fc4ea89fd0ce647ec0ec933b13f227d44f78217009e26ec07e8f7b085a2fe450289fb0b8e4aaa0ecc37727c227bc4ea837713fe26ec4f983d5060a27da0e9cfbb241a109c291402d97e21272015c02b0df60764864802c829301cc7ba86050962147a016c1d90ea200ac393837106722bbc3368ba715c2489c1418149005a1ba437991e3194e18142cb807d23e201bc1ec824d03a609a21ecc39b0e72238c44988090c6645c4205925e83b3489c14181490dae00b401587510e8e2bbc03e866d07b2329c37486e70d4a1bbc37986f5003a181430681bb0b2e3fbc1da811320a208e40ec81d7055a3dd473f921509a201bc5c4872c87b31b840a443358dd2478a18dca1b150627b430890491ab90a0e3a8802b02922cc42eb86e90dce1bcc43f414980561d440a48ae1174e489c14185d70e9a34248af854121924842141d22702921d440158aef0cda2e9c016828314360c6c1268a0a8637282450785a30af6285a141d22702921d44015872706e20ce45778ba715c200b40e990c904d10a0694b89d284d301f41758a6514b227342808c8b24c2201a0e9c07d05d619b43258611077a47c40e989e11372277c122c5011e31074e1cd83bd0c22192c1758217125617ec403880b130e2e6c4098b6d14a628cc4cc895d138a2ef41c585070a1201140a884768293091403e802d00562bbc913814913fe28ec54188d1194e1a9442589e6829300b4308922700562bbc0a4807d03a627bc4f986a513aa47bc2168437097e27da0e9c02b15de1a9401692270ea200ac393833915de0524140824500fa0ddc13481d3116a2d3c1dd80f324c2201c92c806f127638a2134c75100fa0a0c0158727067213ec28082690bae22d45a7853f22be0eec09c8bd50a4645dc9d98a0b0a7a28c2141ca35141e278429e8d5c84d328cc89c8a0d0a7a277a0e9c61123e219b403e93a90f921efc41487c1274e205455e8b6d158a201c3fc843724462de45de8f0d2342074c5758953085607940f683bd1fbe3b040a88de10eba0ffc6e783f482930a041228751005a00ac2f28aef0e4e486413483cd0e9a17142eb86a300fa0dac089866d194e0c4c14181490635044e52c8a5b14be1b0408941498a02052218dca352722212c4f04149994e01f418d93b71506279c51d814910950c6e3f493ad274d0a0e4ff8a01129226144fc893d13aa27dc4f9850110520f4a134d1e31c560f3c134801c85032e943868245005a00ac3a885e5062601f417289ff140225244c289f9140a2bbc39392190d824554336836b127a27547ca93a705020f3445a81130efe0f4c5cd8b6312de42a439c42819402281436091e31c560f3c1948dc90a8213c408986050c1a1dfc2df81be848b00ac578402d80561d44122802d079a0f3c8f1801d243209a627888ac805b1d4401680910dce38aa016c02d13fa091403e82e50ea229e41898a6312d2269401585e504d238ac3a685d714ae2bbc39385010cda) (ReplayFast.packedGroup 6 0x4ae0748c55040241a200ac9b5025626c403a807700ae01e402a8059002a25fc33b8713025626c41ae8357130a235c3b088d5172a234c5b6807500ee015c03c805500b200544bf812b136219dc04d809701320944106821713120f8c1dd832f066e0d94079932286af235c3b0812b13620d5c1f0412b825626d21f0c3ab24e1092e27d88f6825701d403b805700f2015402c801512fe08f404d809904962614095833906b60d0c4be89891afe264402986791f2626544ce86f50ef6238c47488430ec20f841dd88c3235d04ae09592710deb0e6c4c6412b849601d403b805700f2015402c801512fe20844118887025619b433c8991244e34b44d08099013a158c9ba85f28257210c3ee87af130a01d403b805700f2015402c801512fe026c04b80991cae09440ee820d042e26241b38af5061a03cc05f812b12fa35fc21491e4849726b41d5834f24e2207c5b1882110861f7403a807700ae01e402a8059002a25fc4b986bf22b630f412589910cf2395c0ee89571a8d092e2cb92271dae4dd2104c4170a3d0056104824b136200540ee805700b201d403b807900aa4b3433e835d129d092e02b805900ea01dc03c805504124b3c4da915b136a25ac4b98984841308244d8801503ba26d404d80970132027401586e125fa26744d08d1106721674106824b0be508261ae820913221a0400a81dd129d08261048c048497331c1254209888a1a1c00a823d12a626c408a86f50dc2198c70281d70c7e438c98f820892a7254c77b89030842112c4cc8445085a1a1c00a823d133a2ffc28081d71c0e037c292835d02e23f5c07980bc92a72654225899909f200546b88445085a077404d809712a6261410381ff00e6037c1ae871711a6232c5b68b11049614cc10680f3088a2be47de86e492a700540ee809b012e0d5c6f688d316da40bc125401580ae01e402c807700aa01d49678953130a25bc4d889b5002a29e44d2401586ae07ac33e8015176e395a53cc96f1362254c4c28357136a3bec719496f936a254c4c2805700f2016403b805500ea4b3c4b7897387560d3c7db927092df01e403b807500b2015435f915b0d0a190a4a9c96f12a626c24b7c05700b201d403b807900aa29e4966867d136a25cc9678ff112de233446a8393166e2e5418480bf012e026419c813512fa03a44ca86d5133929e64b980bf012e02643418e2f06721c5c46a8b9511f204d4072897c93070e4c938497386ba1c5c46b87611efa49c24b7cdb30e25255e1fd8f2a929f253c38a495392d626d24a7cb211cad18a669f85ec8adb01cc7ba8b8e82fb0dd40748f7f1ca6148c0be8c208a1f240c369914087db452464f41cd87f6149a0c4c117017903565b18cb90d7e02bc00482e501aa01bc54286c9039a06241a8850f13a21b841f6418996c60e8439a800901aa2c0465c806f150a165c35f80af17460b9457582ff03ba02fc7198f830311143e1a7835113d6274401483ed99de06220e6c0090c52204c5d183a105ca286460d83bd03ba46445bf8e3304fe0fb206ac0d516c60e8439a8cb9095202bc3a9862910262e8c172835318b620a458c82ff1b2615b455581cd0f062b6c45f861f0d6601bc1c4838f07760ef4055875f12da25343708683115d03565b183a10e6a32e425480af0bca0024314881317460b944a78b0106a6316c58c82ff1b260a642878ea70f06256406a494f96c60e8439a8597015e1d4c285894f0bae15245a88609032a3aac7c1494f815e1794004894f16c60e8439a8cb9095218a44098ba305ca0d4c62d8b191b260a6475387830a02257406a494f94d2140452e493d8c22295a497c55519451f9e037873883130624534476992ea24c454e45f98bae22d4268c3cd079e4f1483d832d21450fb6454881312ea24c45348a19150238540a981551bc240b436380e284871084292418994ba1da454040d58b0635340e49128815f2d8c1d087350486255c65c84a90d7e18a45d182e5015e2ca42d489651242035457581dd05321e0c56d8e3314de22fc2fc827f1a9903561d08b630e6a00241a98db8815f2d8c1d08735001236e41a9824316c629846cd891d07421cd465c84a90c522e8c575829918b21edc3c1879d0f0e1f4417282ff03ba25840048db926ea255c28585970d7e204c17a81891c6607c456d8a65047a19dc45f90e9015e234c75280d517da10841f68a3484870024314881317462d8c1d082e5125e29a448e8a6123d2366c65c87351ea61e8425485ad0eba1e1c3c187f30fce1e741a98c5b05fe18b426887151716090a497c0090c522d8c1d08cb90e6a3d4c59484a91b7216a44b289210f062e8c1d082e506a6316c55590328ed3140445f400980122d8c0378cb88e532d8c0159375187900265b18c3d001224bc5078729005629849ba854d0ace03bc40e89c680131ca4015892f05ca1da49ba859d0a9a158c2b389651242284452a89c9146e1404414800914de18644b940098a020b944148ba3067e2bac0e681dd07423d0407e87290ac6153431286291026192c3428645083637d41068819101a1fac311830f1e8a40b4004492f80561ca43148ba316c60e8417286970e9e24fc3928dd106722c6448b896514c2278c53889c920222dcc16386bf0e72169c70a8e8a922f2e8c1d082e505fe2c64394862916c62eac61e89e112c2271c5338a931972)) (q (ReplayFast.packedGroup 6 0x9c43a789610a0200d401c8271013214dc4338b370056259402c807512d219c43398955128a355c8298cd112f225244ac8c4d128101d64b08501006a00e413880990a6e21bc40787b50056259402c807500660d5c4a2867912aa4a141f4c74712810d5e3928339256e32341e3894884e325842808f0b00b225d433789690cee25144bc82710da2219c3f588d506ae252406a895086af25d410287591c4d09c64bc80590cde25a433b89450cea25544b0807504e22f0c4ac42718a523f1c2d18867166e2d8c64783fb0c92081461e894880b325842808037006a00e402c8975013214dc4358ac50cb2027630c89708133171c04e405992c2140402c407592c201d44ba86a312aa00e401b866d013225a45dd88a30fd604a404ec02b12c9026603a869712e901e62948fc680ef43644a2407592c21404336805990ca3c2a02bc68d183901566e289fa807719141fb8ad88043060486140158b6a371a007c00b004200cc3c0400b933a09c44da800f133201d403b805700f2015402c835712fe002c4d880151302026404e8501081e26841f48c950b3a17bc4c48885110621dc42e8b631322416c4ca87351bee251c1c9803b1309103e005802b136109c64be840f132a26d400589b106ae26742d1801500ea01dc02b807900aa01644bf800f1332026401589a110ee1d3c138440f801626c400a898107c30dd45e4400f936a00544c0800b1362003c1b8898506d62624171837512fa0ce41d583e11042207c3fe8b6305fe30ec05f8995237e350a007c00b136200544c0800f0d4a2d7a007c00f1342002c4d88015130226544ce859923622214441885d16c626d436a877b187a02fc1c98c7b1309003e007800b0eaa26c2007c00b136201d403b805700f2015402c801513021cac6bb8b5d13224b344ca899d081e26842a9800e881f102c03a807700ae01e402a805906ae25fc3388015013a16646948ab886af26d400589b1005626844ce859d25fa002c4d8801513020ce41b889850f8a0f8204dc4f10039002e26c800b13121bd404d809911ae1d841f183bd131907be06a8b46820f03cc8e440978b46323a005c00b130a1bd438b88d70ec20f844da400b802a26041b1800b06ae268437a84d90136026404e88d511ae221c3b0927107c60e4c1dd8463118626544cc8cdf1339002e00a89810dea025c04c897d12a625f417a83130dea025c03a809900aa002c4c887b10cf61f2c294871911aa2e5409a813322ca02a47ae8106801725f400a898106c60c4c37a809700f201dc03a80590132015402b845f00161e9c4bf92790cde103c46688d311aa26645cd8ac5172a04d409980a903dd1e9e4be8015130208b4841907d033640d4411440f85ea1bd400a809700ee016404c805524f219bc30888cd11a623545cd8ac5172a04d48b280bf0f321e7c18687d31056077431b840f000e10e410f8bba8017002c4d0897d0dea00544c0809700f201dc03a80590132015402b84d9119a234c46a8b9b158a2e54443813502660314079907d12fe19bc0f789991bb20fa62e3899c83df01d403b805700f2015402c8015130203cc83e897f05ea0c4c49c88f50a52041c5a287a30f4e08343e68e69105a2eec21e800707d207bc31b44d98dea1c5a005c97d00f201dc03a805900aa015c26c8995129e002c96687cb1322154449381191046175473247cb8dea025c04e840b0cf64c2c38c400b929e13644be801513020d8c37a809700f201dc03a80590132015402b82050f96480c63390011d2a25fc05f8229001604d42a08b950aa223545d08990929f25f400a89810dea025c04c894f12a7269490180bf1765253e3d8897d0dea025c04c892701e624ae5d88132924f25f400a898106c61bd404b807900ee01d402c809900aa015c83e897f24f219bc46688d311aa2e6c5628b95026a02fc493831103ba2d14106825504b613d473149278dea49e446b8761130513664be801513020d8c37a809700f201dc03a80590132015402b84d90f62157449592cd124e41f44bf92790cde184446688d517362e5409a80bf061a077465f8636924f015c02c807500ee01e402a8015130224ac96686f5012e02640798927026625fc5ca88d524f124ae1b18688924f00544c088f786c608b4841869517b91ec64be86f5002a260404b807900ee01d402c809900aa015c4c887b1210641f40cd80f31d7a0474099912f172a480c46a92cd0cf61c623d8c9910dea00544c0809700f201dc03a80590132015402b897f0cea479c4248bed0f6a234c09a9279017e480c4d244d98dea025c03c807700ea016404c8055013a015c2a481991046175426c853f0a82348c4c8842d01e625fc33a846f0f6204ca411c6f5002a260404b8099003a324411483bb168a03cc8d28c7502651bd61a38989002a260437a8c3f13511bd61a3898906a626141af897d0dea23dc4cc88c308520f3485e8e19136a4dd441148f7933a0d4c4c286f513420ce400a8981013202742e385f1110a21a45c681290eda264434489a490471bd44d08339002a26048d8888511062e345b1876d0e6a26941c98b528deb1bd41a389888deb1bd41af897c8deb0ce41ab835313091a2635084b886af00544c0802d02561bd41ab89a5097200544c0866d0d1224ac38946f5802a2604353801501b626021abc995132219ec389840b124d) (q (ReplayFast.packedGroup 6 0xfe04c803f12ca00e44a4805912da256403a89750dc219ec4b49349129a31444bc4099807e25944ac89610b3201d44ba8039129201dc4ae84fb00b225b4656894123b225341a08719154e0f1a031c0590d1e25b201fc05912da1a3c4ac807712ba00e44a4805912da175c550895500ea25d4031894106b200fa031c55500421bb45e6403f92c213ec02c896d006600d406780630262102c3d58969154a0f1c01f83cf1f5900e603b895d00b225b401c809912ca067e2eb8aa0813301644b6807712ba00e4585894d00ea25d40498941069a1e02049c695089615646a0403992b201e44b084fb00b225b403a8975006600e44aa80930a26217c5f6846d0cda19ec4b482050dc200ec6f8407992c2168c4bc407792b201d44ba8077129a0d1c03c409380b225b41fd840b167225a203cc52900ea25d47478fc680ef14a44ac807512ea3f1c3f588d50e2e256419c807512ea01644b6835d06be0d4c4a28941129201dc8418955209e429485640778a5201d44ba8fc710d62fb402c896d006600e403b8ad712d219ec738407780ea25d41ae894480eb01e44b28075162201dc0cf895c80eb1eac03a895500ee257402c896d006e00d4049894d00f2259404c894125d62524171833b064620343f5819f806a3fac4b04099806600d40d983450265024e03a8955244e1eac02c896d00ea25543488033006a2594049894925d625043a386fb1289024e04989590f5601d44aa805912da00d463b88f31281024e3d5805912da01d44aa8691006600d482d86ef128a250403c874712c901e603a922712a901d603a807712ba01644b68033006a00e431e89650e9e4bf44b08b750672140404c89410a5e21bc3da88a080eb01dc4ae80330072256403a8941012625a4205819f12ca01e44358bed08da19fc9288944833f25640498969081601dc4ae84f9006a00e44bc900310b22c44297809912c1024e03a894100ee0164485896c80eb01d419c805925fa25b203ac07712ba256402c896d012625a403a84f9006600d406781310f562c44785409380ee25744ac84f900b225b401980350816018c067894901264ba44a2409392b2102c03b895d00b225b401980390cfe11b44208b370e0e323a03bc05912da00cc01a803900ee25a43a78ddb12aa024c4a0819f128a19fc1aa8959081611b442487b50e8e2bcc4b2435580b225b43a78e24833f024c4a0805912da1d3c01b8033006a3b8c34992ed1292388c4a693d9013a2562049c05912da1d3c6ed895500ee25a401b8033006a067c2ad8cbb129a25241718355128a0cf404943558d26492a049c67f03d62e6203bc40f00ee01644b686850e9e1b8471186dc80ef258402c896d1872154c4b286850ff625045af8959006600d403b88630f6a103c4a480cf02620cfc1aa894d01262512207c059022a25b203bc05912da37dc03ac11512910166207807500b2257403b85ef12d219c433989550d5225122f7c05912ba103c03a80770cda388c4ac8037006600d434e87250e46255419c855b0cf225044a292b7253225344a4809d85c63f8a03bc09d006e00cc8d088a50fc217bc4b4865d00ee19748d085ef12d2229440788a3108e103c03a805912ba00cc01c86f516ba1cac4ac8e7112a91bd619c836b078d19768d085ef12d2228c423805912ba103c03a80330072252432e86a906e225545ae8e7112b119762078949234217bc4b4889d1736229403a805912ba192c4a2865d129a0d9c5d3809516ba155c0ee895915ca255232ec07500b225742078cbb1282203c01b803506921bd22f7c8a5101e1f8402c895d081e01d43258037006600d42f789492532251432e824f03ba02544a686f586460bac03e409599760d9c5ae80948cbb01d42078339163917be452880f11462e5420780750bde256432e894d078e0ce419e8d7712891976207807500b2257401980351cb64adc4a09187128917be207807500b22ddc4ae440f8cba25044ba805912ba103c1a3835d129a25140888cef215e070c0c0895112aa38644bc867526ea3f42207c65d128225d401b80390eb2358c4b4871711a62b14207894d0dea01644ae81c312aa19d42f7440f91962a9401b8035081e19b433b8819128a4c344a447598cba250402c895d19de25344a883bd0eb119764ba835f0f0219744b24781806600d40d9892a8cbb01644ae89750f020d7c01b8039116a1b5c4b886190cb91e064ba807506be04844b0805912ba0eec3c0894d079e0f344a88181003a25e4823839b12ca13c445685490e2e42244ac478192ea0d7c3acc03512ea00dc18e83248cbb3ebc32e44d98bbe4602207c037006a13621abc36917e101d64bc874f12ea00dc01c8b2d00ea0d5c4a4874f12ea01644ae8969081e0ce41af8347128239844a6440f92d201d44ac874f12ea103c4b085a300ca0e6c4a844d991a6232c5628aa5200a4682207c9610b4613ec3a7897506ae25243368677128a081438b88cd166e2d8c28992ad0e6101d63a78357129201644ae8035081e01d44658aa509b225343aac32b12a11d162a58bca89b31d3c4ba8039006e358c4b4807511aa2e544698ac506ae252426c86f5928a19dc2f7c09d234113660198035040a480c62a80bf02622502207c97506be0d1c4a0894d11861d1470c43578e9e25d44b0875312ca25e4138c59d18a501d63a78e9c80b3) (ReplayFast.packedGroup 6 0x28d494289c720a600ac9ba8a45155629aa2afc55f103a00ac9ba49a19af226846a1481d953a29142afc74f25ee271c352804914d6388c3918a0f14a6157c530881d14452a9e1d7840e953b1d3c54e8d5713f12a7645c8a63154e271c3a78cd1146a102c5568a6114d63e7c2ad8a9c955b2a9c92889c6954f2a9c95789f89557033c1a883ab1fce21743fe85150e1a0bfa553c0cf1172298c5538a351c96404c5354aa794d6033c8098c4f0a2a294c3868d7b06720eac7f448b98e9e22e254ed01514a51cee207873a922f25ac4fc48b98056298434b8a6b0e4a0ce445c89c70366288c1cd891714a6388c52293750e6a21d447183bd10ba283c81289a913f1245e5358a23073600ac53088b9138e06cc34b8725067234b45338711123a207450792b7135227844fc82e5121e245c52287ad103e220c69e8c1311b6390477e8e9901960b5c34283e912aa16c42738cd2917300ac53586971a5a189448e928b1c9222546e885670ab6278451a89f9141e29146ba93751626132c53247d78cce22e22f1c091011a178a10fc69d0fae087a4a0c70d15ce2c444a04a9ba6ee190a549c187091929e67378d27162e1a343719060936b06cc1ad874720ea04d24d8c27d04f612324d6c6e10e9e00ac86e8cf31bde42324d4c74f2499269e4e385c71391269650489c11466207451b49659d22065c0ca83308c730fac24d863912c926869bf8f348df3021c75a8ebc8963158c25841d38a9a074c2a1807121f2005c7dd86f8933f357403e499d8bbe42c24ccc0910dce493a4cbc2051fa525fe848897f22c926561b790c49327021c290499184fe1d9a4c6d2ef13dd26260749242852f108c14b4985939a299450a859d0061260e51b867914dd0a4697e874f0dc20a446f884d327ad26060369351054223e24bfc79d0aa5138e07483650a9e138a4beca7514be44548938979824a1b842168df092eb0d8c25c48c18a9223024b9c363219925c6075920900e525be5f586e519e600724b6c6991d2525a652f854914e9259624d8412852f1b44324416d852e05b43ad49619882447a0a3c147028a098c1bc48bb822242ac45d495da2562d324acc1091c71255e02c87c08923406c24849558d921b1c1f4495394e629742e38a6892a316542c887630b3e154a4a7ca891b723fa4501494da2aa31c24a4d1d50a81251e0d881ab02b20fa24a2c8cb1622234c5628941a3c214ca49eca65189228d249cc99f14b11eee3aa87ba92570ea497f492793ee14044fc490b9b16292a47ac93d14b123ce36e83e891431a141f4476981fa0d24192400b80161da23c2c00b15b500ce019800b0f0911c6019800b08e112fe019800b097d21de019800b1b0903ee019800b01f50aee00580330575128e019800b09450f4e019800b07a5132e019800b09952196019800b20591236005803309192106019800b18b920b6019800b1b9509be019800b04dd0016019800b000920ae005803315590e5e00583968807002c01984029047002c0198e88903300cc0058f8a8b73002c2dc47fb801600cc9b340138066002c00947d38016422a3e5c00b26b51f1600593388f6300cc6f447ab806637323d3c0331f611e3e01990ca8c57002c019862a8f17002c01991ce8f0f00cc6444783801600cc8c543a5801600cc1d24781801600cc86b47678066002c6f047658066002c6e94763806635321d3c03300160e9a39dc0330e750906005803304811d7e019800b134d1d7600589968eb7002c75347598066002c735475580661d8a395c0330eb51c1e005803318651bd6019800b1bf91bbe019875e8dbb00cc55746a98066002c54d469d8066002c3c74685801600cc3c546678066002c3b3407f8066002c03f465d80161d922f7c00b0f0d017e005805e8aa7002c3c1440f80161d721f4c00b18b10f1e005899286ab002c561434d8cf22da21a5d1d70e610d069818e1f13c90c767e58a7d14a24c4c9c6863686372a34400423181221b9c27890fe833f1ba445a411d8e060b14170409d863629f204ccc2b0c1501e65358a7d14a213ec9c68d3480ef3dd47c1407595ea3d3c1e7811c80c7283c5098a1113ae30d45044059a26228b201fd0f5065d00e6718912e806f418c03940358086360a019c033129a01d44ba831d00ea25d4019894d068e00d43aa403380b225b4019807512ea00fc4a0803706720d741a98945129208b47898b45214e413c0fb801d0212018c9734037806e25744b0850100ea00e44ba403f92c200dc4ae850100ea25d41af80399d1e3c2a01bc07512ea00dc4b2803912820d7c3c0403980b225b4019854f1c3208c4010403780b225b40198b51213a17e2019c07512ea00dc01a8039128a00cc4a6834b00ee255401f8c9a80ef01dc4ae805912da01e464c896880f301d44ba8039128a00cc4a6834b006e00d479e803f91962a9419182eb12a100ce01c894500ee257403a897500b225b403c803f12aa02644b48f3d0072251403b895d007e255446a8b9500b225b40cf8965006600d43c683e88133112c76286870dd6199c84392d6807f00e44a2803f00f301d41ae8974807f256403c8039128a258427d807512ea01644b680370066326c34088cd15fe2cdc0ee851307f6102c7ee8968807301dc4ae895900ea25d402c896d006e00cc01a8039129200fc4aa8b0b012625344a0912b0139)))) (q (q (ReplayFast.packedGroup 6 0x142c65b869713521d3c9578d3300fa495c1cd880716c61cb416345fd8a1617f453782bb196e28dc536862709f619c42858a9f12421d3c95789e3197627249ca804506b630dc42f8ab50d961b345f6805f1c01189e52a84d7194917f6285874f25fa12d45ad83730ae117a626b93288bc31de450845ab86422014098457f914e1f0435c86bb05e2123c245827b11e514f6528937515710ca62d59220845f199c42b41d38d46047a03cc9031a0100c60e98079005629d411789d30652155c2b1911514be4dd45288d750062286c649924114090ca60e98d2c845f4a1403c4031805629d401882ba83a71a8c03c409d83ae08e203cc02b14ea0aec520874f00f2445452f850100fa074c4f6822f0cda1a5c3458a7d26262a0c8938f6110de1fac10682170f6a4efc04e8a1a845f074c03e8a87005601e452f82bb0a0244543a7822f247e28141728281150646147c742818e9e00ac37090dd19e613dc124c44f20d508be3a7872506721c8c0e989ed00fa2a1c0158a4100f2297c15d8501222a24d450d82eb045e22542b38a0526ea29441ca83bd123e1c1c54186e117c508be03c81d300562eb20e9c07d057601e452f8501005644543a786a5127e1c9450d837505010276502836715ea03cc04489d31d463f62044c0450e8d01e603c86e903021b9c00e86d7096a1d3c015874900fa022433686a50d2e027472d811915be2dc42f4408980fa12d45418a870c321d3c52082bb0056022203cc4b515061d3c52082bb00562a1c03e861900f2022671190170e461c949ba8a510ab6274c86f808913da092449f938d0c4e3c72044c339008a3c8c0678a0506ce17ec50d4079896a2a0c54386190e9e00ac33686a50d2e074c3a5808922be396c11793750bd201e40ee8094845f2d741948ade83a71a944f686970cda12d45418a870c3201f43a78a4100561d340c0822f143649cc0e9422f94fa27b472d80bb140a17a489088ef16ba18543ff83fb216502ee72d836716e22d7411780ba83a717842e2869714fa1a944f684b515062a1c30c807d0e9e29040158a75143649641de834323de203429e8887140a32ec4e981d3008a4dd46a98ce481131a5c53e86a513da12d45418a870c3201f43a78a410e9608ec50d925923de14f42168a050a7e151c0448cbb0e42005c9069220896b1d3c015868b0dc24bf45f58663096a4a3412e84f68a731d3c3708b5b0e9a14e486e42498d3e15fc91889d3049229440158a7505764a9c5028df710c6200c49f8a1b00fa0e542fe457f8576092452884fb00564dd488a857f224e219c59b92af0e9e4a2c8f942498d3e1b4414882bb0da2297c280802b222a1a7c64b912710de203c3a792b72532286c124911a8da31a7c489457f8d3e0a42276c6d124a5135e3a7800882270e6c03e4009922e044c2e28aaf126e00247c6824900fa457c39284d70e9a13b44d3896b0cc60ddc1658e4709ed13b603e839b05760d0c46c8d5d05a6201c9468b6320a64a143bd8f8089af3e34175839b057624dc1a186e1134e18646ae880710260e2c2c385fa84930ef403e4009822648fc02a8113247e455403e82bb09ae1c8c5578de525a60c4c49b871100120b943ef87ad09da29542e885cf049234dc5e387f90ffa15fc2d4881111c60e2c80783bf0af31a144aa42498e46158c51b89371bca27240228a55113a207c15d923f25a61c940ee81eb1baa0a5c2bc83bb04760c9c1ee86e705aa092457c882b134d15e651b8a55126e17143a689ad0dae269c4c18ccc89db158c2bc85cb0b922ab474b8a33077e011427644d7822648fc15d8cb722ae238c42e87fd1ba2135c2bc8dc52632290a557c07d00923e3415d8d5702260ef4392833906ea2ab452a89fb273200244034aad8af2411c4e24aaba01e3c7c47185870f91269e537857914b124de4f1857913bd245e5388a5b0af3171c15d41138af20aec2e3859d0b96172403e868b0d461a9434b8a591466277c0298a57223e43b408983cb11c623a452187af10121d8423d8d5d138a22e60228efd09db13b44da457980fa1a2c537857914de1864538457985760e6c52a866d0d461a9434b8a71146e278c6ea87a1086e47bc2bc8b63153e0f4c09b89a6862f3dc444e831717752086935875c8b0301341b78ead0b01195e2f787f689db1e9434e4417809a0da427680730cae105c72882250212375a276c41d09da121a40ec3ad052a369a06dc6a701b5157e34686e100ae423215dc55f13c20aec4fc834f057627e4535881d0abe278445c8a631446299c49b8b3323310aee48b8a651172298c535874f103a00ac530855f13c2247455586a3146a01f45568a0f174e0d9c55789c71042294c2a68a4526ea102c5b78b63057520860d9835b07362af42d885b3157e208444283df07ca3bf474c83c115830b5c4504abf886e01140d9835b0c221ebc421889f18c21d1c75f837f0856078407d4abd87362dbc66a887511c617141dd889f19b61d32557c07d0abe2aac3518053146a00ac53588b914c61d3c23d8cbb148a4dd4529840b22f12ab603e8aab0d4628d445c8a63122e29943088a6b0e9e00ac530855f13c22a748f789c7086e32ec5294aab922e2994535874f005629842af89e1112a48fc4e38a0f14462a7690d8cc4922f25ac535481d8abe278445c8a630ce6299453589171172157c4f08a630cfe) (q (ReplayFast.packedGroup 6 0x25415d84fb08f216b416386bf03be0bac0ab81dd0c8a0fec2898f1d10b218640ec41df812a256c03e82bb08f216b44eb89bd141238ec80781b3208e335447188e9078217243d787611171055e4ad84fb03be093c0ab8a9d1381093e84f89b883bf0bac3ed87d9117e0766552920682af19e410b824f173e011443b88071ab9045605d8095057613ec0ab81d9022a27fc699855b174a280445f881f1995045613481d902ae025423c85ad1a6635142ad81df1fce0b8c15d84fb08f221743e48df7022909a60ec81570176025423c8a1505c6243c56a89cc83bf02540ec815708f22b5457e41d983b202ec04a8ca71a8a0aec27d927508f107660ab80bb012a0aec27d84790b5a27fc4fe874f1a962e949de415782ae09a4090809501760aec27d84790b5a0dac0ec84790176135c15d84fb0b5a30f41d58663188a238c46e88e719aa21744348817110e06ac801858d0b1e337c6a99315098a077c274927710a21edc2f4436b941a27dc47a903c84d3055c04a80bb057613ec23c85ad0c4a09a45068a59123227dc3a79285251628cc26589de84d3055c26b826906d6025405d8a1505c624a423c8121057616b4285874f250a1a5c9458a3b0e4a279c19c93d5188a0eac4bd8877019210bc5e388831c16208a1b5c26908f2055c26b82bb06d610dc622436b88f218940908095057613ec2d69285141224441718c3d10ee238c433888310ba0daa134c157024202ec15d847903b327fc482815b250a27ca0adc12910ee219a0abc09509ae11e40ab815b13de4aac4fb415b8c4e055e04a80bb057613ec23c85ad137a27344dd82e302ae48cc4e541579376271405d89cd09ae0aec23c85ad0c4a311461e843702ad045630c89ce8177025415d84790b5a142c05d8269022a25ac0ec92c102b626f467089b8822b045413480bb012a0fc61bb92fc84d302ec28581e709ae025415d84fb08f216b434982690c4a04542f0815b187a26f44e288e311ce0b8c42e8869110e0dae12587c884d34ba405d850b03ce135c04a82bb09f611e42d692c1223e238c473885d0ffa221c28a851323fa32d44dd862b1861099e6ed8557089614fc3a1891a83cf12d43a78dda8177079c05d874f0dc21a2c29c82670e9a13742f184f683cf1a4494140bb8e9e025472382670dc21a2c88483f4812b02ec1b692fd012902ee2858095017609a4976852906260aec23c836b00fa3b6c0f3436b8dd61bb400e9087213509a6995818104d208ec37584d084d30d9c9768b711e9e10647d1411388a62bdc2a340bb812a11e42d680bb12d6455a05dc4790b5a142c26b88e7110e17ac27080950e9e1a2c696893f0abe15c204ac74f012a044c28580bb0ae2117c26b82bb08f216b4134836706d618948ab815789f616b428588e311ba217443488170f2a14542898cbd278616342c780ab09360fac208861902c21eac41787c90f6e0b9c17889bb13ee25dc0ab436b86d60d9c19c80950226142c26b82bb09f611e42d6807d27522cac5b78fb9128649dc2fe4269812a044c28580bb106a15c2089c113017615bc1f88911012a28cc51d812109ae0aec27d84790b5a142c1348a3900fa18445b088671dba10e439a88e311ba3c243e488170c2e3a6c1728ecf0f1e4a4a1f8c0bb0ade025426b84790b5a142c1f8811304d236348ee43f1857611e42d68ab910ba238c5b7807c84d30db4134424b9dba2df41f88cde83bf23d476e8b7d19be3a1c1f983f0817702543a78ba722aa01f426b82bb08f224fc6968de325a61a8c0ef409586260aec23c85290d9a025449f874f1a5a1a8c5d381e700f902563a7807d0aae1b342948313057611e449f80950a761d2c5b881e6812b24fc03e85570d9a1a7c2948313057611e404a83cd0176079a04ac69f0aae24fc168806f194e01f4366852906260aec23c85ad0da212f40f38367012a077488f824b11c623a444987af0ec218d43f189cb147222e44f241e7a5a6079a368c23b003a39f408c82390a8e006c22b46cd8e9e396a34fc52906260aec23c893f0e9e26a434b8d4b0e4a396c19c807d03cf142c57489a322aa13ec2d6915711c6239c474885d0f5e221c3b081df0f2a144c78787e30b920ff445c89bb001a3a0493d882283bf16b40ef8e7319a9077e17284fb0b5a142c58783ab19264f5447188dd178e26e44e080c910ba205c0f381df1e1e20b4289466789f6238c46e88e710ba205c44385150b1e32d470780ab01a517f647188e710ba221c55c8cb513e64a7c4dd45e9815605840ab45e1937627dc4f78be910ce317a23cc5e90d4621c43a7850b08f232dc15d84d714aa17a435192850e4a272419c85e106ce27ec8d993648bc3272452a850b057644344908a11156603f462f9297255e219c43789e31ff22cdc413880f0ed24c9c647858d0b1e0c8c1e280c5019a0fac17687bb02ad11e62858cb7221a135c2f486a30e9e2d6c72390dd08f2157c37d92af0bc117a62fe89fb0bd2189c4e446638a164f5415d46278a16198a2f4c5fd13f6142c3a7869f0c4e1a5c333928b1ba229bc2f489e3142221bc407899e8c4f142c2fe89fb0d3e32dc3a783ab146e29b43138a6f0d1637441338a6d13f6278c50882e318ae184c538469f8e9e12d42ad8f9f01e2495c39488068ccf199c3a784b51625199e28584b50ae234ca331c15b057517f62fe81150bfa) (ReplayFast.packedGroup 6 0x65c0278bb500c22384545804d174a10b408d80bf0c8a077412b814b0ad6090c50189f713ea01545aa4243929a1dc44a7411b89b6050a030c661085a35d41dd80610056360408d8a0514be274c50d8c71156d046e9ec8ba522aa0cfc5588717119a2d8c06a877b13f101869ec8f8100c2027e031803080c34dd45d28e5f24720cfc629898c809f1a1c5e1804f12063d342b1842116723a7c2b286bf109e018404f844501c2046c80d8243017a2e942cb80f30dc22be40a0820d15160c8c403880f16c6235c97c84c4813f013c34384210c8a2f0c6f890850de23692030c6e52085013e34384210c8a013c0eb8bfe809f013c3438bc312063d342b285630842381c075852500c2448a027c6871786240c210804f05721b8498e8e071be2027c00e80eb088a406a15cc6871e9a15942b184210c8a07fc1be404f8d0e4e7c21092490d0e19145e1822d046602947a68565009e2f840758087095601ca15ac32d17b9099e28f8521083a03840394141828215942ae854b143628440e98a19141e3e3422489bc8283283c50b81d31432242450481410bca15842a489bd141a4ec413386d708ee229c4088b11061e286c26887c100fe1b6c15e82b5057e0ae427b8a1514264e4c33d86bd140e123c24583a50b0a16241c0852d0e7210b447186610fba1a3c23c89d680ff2c4473d8ae700fe22dc36f8675086e133432c44f78dae1d4c15786db1c56285448386831be22e949548f7500e603ac29291092205134650693b11cf61b5c484870b0c26188430f86190d6a284c50a86830cc2281c216853301f60afc71d8388899b1f040e8821f193e2c8c00942678282158413384779196074c23b4267828215242b08266899719d4666426783a6286450d8ae70ea628344de8a09142e281c71d835f260e369c46686bf1b6203544f78b1f13ae0c043408ccd142905060a08a1104ce286a264c1a90af1099e507859d03a6286498388cd16c62dbc5034141942e153c7c693b1141a284413388cb1622050450788cd16c61324509901d1435132650788cb162225e21f8c8cd104e2d8c2ce8d830a560592133ca0903a6286413389d70d021c4a133c1d3143228243ab8bfd142626244f7424d8c222eec215821e83a7286c0e9824d0995074e26584cd143600ac5088a0f0b3a1894265850b07e2285413389d703a626f402286790d2e1d3c7118a0d27623e3421b812910ce21ac4138bed0b1a3afc76686390cf210dc094886716c6186468c86ad1b050fc650d896b04ce074c1f8426783a626f426484f71422099c7c692e9143627bc1d581b309a23352133c4c904ce12d227bc4c90062018c31e8a0a89bb0ffc31944c9899613249ef8a108993132450d84d18b3a0aea264c4cb024e074c4de81b30992286c2f284cb1f1a28342f68885110621a45b188ff170e4af2264ca1b0996179426484d7024f153409344c9a75e283426581d3137a06cc50d8cd507564f6c4f741d383a613444f741d38992132c0e986a50991134626486a509921a5c4eb84c90cda284c50d93930b75132e50580631435132650d80631db2282a262ca89143631cc4e944719262280c1d0873911c623743e488110a0e14241c5919102a609fc43243b18f921c1a180c6831c661b846d442f7a09e4b9c00e421d843a0f0c18f42e985d2169c2d18915081d0ba648e8a450b6a103a155c8d70ec2232c55283c526c60f7a0c1c3dd03060f920e4ca45019e0aec5348b370392145428b83fd05561c2c4c542ab948a16dc59b8c4d17462d8c15d8a6906b2247441481cb05ee0ba436e85b90e6507264548ba3123a291415d8a69019e11c453183590e121c3427e84ff1b5e365418083b10556101c0e488230d362782155cb37098907260ee891d07f6101c324855300be1afc377884d14ce072435d86bd09920aaa262c2bb14d2291406785170e1a262a238c3590cf6102c38c88cd166e145c72585b70cf60d6438c88cd11a62e6c5f6847083b3076434282af11ae1d8429484a90d92168c48e85b70cba1f1c0318b0110fa1cbc6c793750b2e174c3a991e31e4a068c1ef82b307c9068e0d191d102422cfa0ecc1d90b4616dc48e895483b324540ec8a44882f154420b449b881e47da23cc3611c6d105e225868d1122388408b8542867f28644e88a2d149e29a4501833f131d10463368b6683c70d1c17188cd17460bfc46b876111962a940f191c91612154c0548ed4826f29dc0318a4b1d464bdc09b837313ce33844ff43f580fe1fda1f9c6990842157427a836b090e080c027436b8aba3dd474642c7882e4c6c00e40e581ca23e2134c48b0b4216320efc1b119a907662d4895482af01c49c54115803a175445640bb837604340a540958cfe258a031c02b022a1d3c0318d4b09ae4a1495782f50176025423c807d0b5a48744ad8809240e24e499a913880c71d3c08a850b02ae018c69986971089018e0ab80950176135c08a92af057611e416881d9194e01bc031807d00de13ec2d6911105d634ec94087c10fd210dc44788590fd61fb451c89db233e1dac74d8ecf0481076605d8115255e0b440ab84790b5a29dc51d857b14fd055e08a807d255e02ec04a82bb09f611e42d68157194e01bc675806282af01f43a7811519764abc05d8095057611e44ad8157139a456482341578d2e0454699874f197601f429492af0176))) (q (ReplayFast.packedGroup 6 0x39544e341d99f8247520e4c5650411068e2d886c71f3905b636483a31b4d028693c866f06722ee48784047805a089a017c2bb14d200bc11689e106ba0aec5348b47000e29ac0178235045a288c5b180af13f2001c5358b6f201e4dd435f9391009e1b844838e330d0637c41038def249d00be51186e115f229ac531802d0736089c4668b630f42299a003c2bb14d200bc285827714d600b41338a630ea6288c533839b000e294c9b881c9119a234c46588d71b4e2d8c5628b110ec21b247888b6f05d21fcc023819107be0eec1e0874d03b21b8453286190cee2c32023ca6b057600bc1338a63000e07244668b631e22142c5118a6916de1d4c533802d0736294c6d386c905d21f0c2cb88cb16224dc413b85e50346188c721818503b1001e5358047141e288c1cd8753005a0aec534827719de271c42d88cd11ae2d8c3b08b6f0b2e001c1dd823b07be13c420040078576011c5078a6b005e29a43a98cef138e216c4668b6302da28d40168a230736369c35f826714c6001c05089f9116a136458f86e10dd22784532801120de083484d4267857629a4535802d0e2e23345b18625058d0566037900e8297197c46640ff89ea15444564047857629a41a3802f0e2e232c55288cd10262d8c48e8a6b1e220bb451a826709c2011c529814b14460e6c1de82eb06560a3c1c582ab07d202c40ac40478ea60aec5348347005e1c5c466881316c609dc48e804714ca1b843a68a2307760e6c80782eb0712299c3599038808f13e44658b1111a62b145f688cd086e45fc33a826f256231bc235846f01fe0ff4023872b0eed099e5358753057629a41a3871711ae1d844668b6304ee099a176ca6b0ea60aec53483470e2e235c3b088cd16c609dc27a826794460e6c5b783bd07be165c200416d89ea1d4c2a893871fca288a017c02f13f2059e0508a22805f291401782bb14d21c5c51188d5172a23345b18a45005e0bb45318a6b02da28d42f2891d07362dbc80782670d7e12a41de8a0f163e0ad453389e1138e1b240b3875a85db0aec5348a6b148a00bc0b68a350c4a19ec38a88cd16c60b1e5119391201d00be15d8a6906a600ba02dc3ab00b606b44af8d9503220b9c3f987cd03e10ad62b083650c35099e46688d704ce2d8c3b08ff70e65099e4668d2516c645a43ad42098412099a0b6c2c714ca29142ae84f502da298c34c8421090e0ad402f89e11d1a01347ba83f30da63a4a15ac6990842299c30c84f50aba11f4216827714d600b415d8a690e2a234c56286530dae1d4c15a8221054a36620b6c5e5057629ac53482c714ca19bc30882bb14d200b438a88cd16c62e6c312891d14ce447c7e587a1234605b2163c68d148a09dc27a87530dc21bf46cc82a50e090af627a87530abd0ae6104899284ef0aec53482b9141e0d1c8f1874b066a29ac511871711ae1d844658aa5119a204c1de827685731d4c8f185d714a61d2c19a85c5057629a45358a23005a0e6c05089f91922278415c8a451aea1c5c5aa8da7119610b435f806f162237c4110893c857302844fc839b005a0aec5348a67066a179448e850b00be1c5403288cd11aa165c5b18b95229e403c4e386bf09521b2403782210eb6059c51a402f805e27e213bc2eb0736356c6da8389041a09da15ac4f50d321c12110c4f50d321bf2035c9450e31017e15d8a690d0219dc33e8a3514ca013c531402d8442017c0168a45005f0aec534835d06be278409589c6805b088419c82b5005a4334531402d857629a415c82bb14d20b1c090822100be0ad411e850b0bca0ce415d8a69123a00b45298d7501b628d4205867b0e263e6403588cd11a616d45b18bed005e103c8d642b585760ad4534405f857629a402f82b586ba278202fc2bb14d20b1c110805f14c6081415d8a69057a4dd489f839306be271c208930c80bf088419c82bb14d2017c336866f14ca0bb45079083056a41f2176c2bb068e29a202fc2bb14d2298415e8a4526ea088448e8713119a23545cd8b3716c6221c7c28cfd0d961cd419c8393075e0f5c176805f0816215c31442ed8a26146405f92450a210af615d8a69057a0b1e1a38a0e857b088415d8a69057a28d419c897314c61d5c33d88cd2046299a15ec221057629a412182b986be271a121c5650b024702110c2bb14d20d4c4fc41f58aca1a9c16341c9857629a40e48dfb13c1072615d8a6903921c5c15d8a6906a60d1c1af89f9141e271c10280e5240507ce95492c683930aec6738a68838f0884176831e81430aec53483530e2e233406a8a6a800f0aec53489c710b623345b18b370a16077400381c907562a8c51a8bd90d7e1a640504007829614a415d8a69138e216c4668b631e22234c5628bed06be001c1cd8a22800f18945b185e503ba0aec534891d0e6a369c35f82991c660fa420785ef0f0a299441c88530fa218640fa81f30cee001c0e581c71df2196441486d90a1a01a421e422785761c5c534414b857629a40a588e3171a216c38b871317ea271c19c835d06a6283c4f089f923b200b453281c30cea28d20a5c5b5028f2dbc51140618dc2018208dc6210e5501863438661088a013c0308a8f040a438c717874127ad01861159043032e066c3438661088a42fc113804f176a0184470804d0236107c8718475028e47d406c825d26a201ca08dd0bf0d0e198411590430336) (q (ReplayFast.packedGroup 6 0xcd45d289a50522019c0a6873911c623a413387612521002600f9053008e15342b380750011011e01880f1000e16743a7801f20a601d48aa8d331a5a1c9c3528339008e0124037873911c6202404085012271012603a80f11bca03ba00fc03100c601d4015807d13ea4dd45b782e511c61ff43a7809f0502270c1a880491a66007c04240498062018c015807513ea4dd403e8b6f11c61ff404f820905021d3c2ab8049008d027e03e803101aa219c031809f0ab615bc6ba8dc32269027e3a7803100c601f46998f9f23be292203ac0f1005601f4176807506e635fc018809f00c64dd45258a3116de001c47188690252290c9648046813f01d4015847b0ace05f40294075a55e027c17680f10062011c03a833f005603c4176809f0062011c03a807d03a6001c2ce820909ae02dc4c38eaf11fd01d601889a900de0bb404f82d101e2001c2ce802b008e08241b3813900ea075c3b783930e72238c449863b11ba205c5b08883061a03ac1dc8289038a135c03e8c270bda0b3c2f58501240a457424f858d0b1e0fac3b3409f813e047c2588367049d047e176802b023e0dc45c38d7b138635d46e184d4823f256c829811e850300c408f80632571093e015803126ea0a0c104c02b00c601f45b788e7110e03c44e181b309ae17b20d4c9510b361642093c6bb13621ae208fc03100c600ac03e91331f0103c6015811f0062018c52380f120a612d402340f1805600c409380f10242295426b8007035214041b38fcc835300ac0188063148e414c093811f01e204841bb8009026f1a2c1404127824e0c1497e802b14aa049c08f89e301e20484537813711d628dc1ea81d31352002209bc02b14aa29bc093807d026e03c408f89e306b6048453686730c2232cc4fd803109ae17ec0e98075041a0b0c2b18d15146d04e647d86f91c71049e015812680eb2bd403a8328826f00ac0188063148e001c3a7850116ba2952093c09f148d047e018802b023e018c0938a46823f00ac52a80070a0203c4090803109ae24fc7e640f180562724018811f01e229bc0318a470ace1a2c696411f80562724018806307c2291a078c02b139200c4325874f0056018c523856700fa37945c28400801300ac0778a5514de28dc4fd8437000e1404015807d0e9e00c400480d525c503be003802b01de269c4ff89cd036619ac01840ef81e227dc4e281b300561d3c01880ef0012335a078c0070b8e03c421b811f13763114018411f800e06cc5c9803081e3171c03e89f313820e540d990730061011e0188063008e03c408f8a4a81e300c40788047023f153469940f180c614a4015807d148e27745188d8f0cf22dbc47188e711d21ebc4048843110e1d846ae81d301e2270c1ad80451f2206a445c40478062018c029802b00fa047c52389dd149628c45248d8f16de238c3d787fd101223bc6ae89f503a63e841b38047138603cc044411f8062014c015807d0a9a047c611813714de279c4e6835b14ca1d3c84f8ba703a504de182811f0a520d9c05b81d2823f00c4294802b22aa047c4fd89ff000e02dc3a78b2903a62d74471836d0c2a1ebc79a80f30411047e18280310a5204e40e98377023e165c05b874f026d04e603e803101aa1eb4168802b06da18541fd8f3501e604e415b824f13ce27340448a3a856f27944e580891471093e189803122aa01f48ae8f2f056d04e653789e31e5e29b205bc33d016e0e8a08fc54d0a4235e409c89a0816f153403e800700560bac189850b0e9e34cc696803116ba329c037866d0d4a0ce44f489e31202276c4f283bd0736427c127859d16de21d4555915d1e3e047c1d888e303620ffc05b89d50ffa1ec21d1c33d0056001c03e8a5513be4abc1f0803113ee0cec84f89c4867b00c411e802b062601f419e8a550746272408f8401a4ae27ec1d2c0d5100d0e8e2a6807d062604844d085971aba0e6c4038d3316c61f9a19ec33d0a9a01f40038d5d100e41c4699806e867b08f403e8313067a27dc08f8a9d13890cf610b807d01aa0cf44038d5a870341c4433433f930a296219acb75135d0bb64b58030857703843a842ad83ca051a133c8690a0233a454887c8841327544dd808913e5059e6c18733075627ea0aec07d1459051e247848b11e502c630988d5110e233445488b30aa61214361848b0dbe1ae202fc2df0559011e199815d1c7100be2078f68805b152c2904007857629a40038a61123a059c4fc826714c629ac01680b1005e299402388cd11a6235446b8b63158a2e543b08a2316de3c0c80793750b621afc02f80e901d608244e38d6b01e606cc75c866d103a0eec1df83c114ce0fa419b86850c32083436c865480bf001c5308a6b057629a40b389f904ce298c058802f14ca011c4668b6314462dbc9ba85970b623c0c46b876111a62fb4016891d240614944f084210836017c51a8147138e0d948338958828f06cc75c8efd008a20741e08f91114102c65118147141e29ac016826714c6059c4fc82bb14d2001c530891d07360ba44e3898913c21c5c6d3805f016212a418d42e9911233120a3ca6b005a0aec534800726ea1c5c4668b63028d0b1e0d98ba90be61714232428fa3aa300a058c2eb077a233446588d710262a943b0832b07120e2c1ef83dd051602c44a34277918608ec08885df2449089e07491008413001c53080bf01d2) (ReplayFast.packedGroup 6 0xce458889270a6203cc5f7440b8a5233d44658b11124e3122200cdbf07aa08b4021428187aa0d4c1af89bb06724282021c35f137636fc1ea8281008642dc54b822906d10a0600383e106be26ec8e58dbf07aa0a0405788cd19ea27cc0e1840113ed0a061f0835f1376472c6df83d5000e0a0450080af10ce233420581c319ea27ca205d15711ba205c4f889fb000e186448289f7124e015409292670eca163c21c82f10d8e1b243b34401850227ec057915510ce2d9c32681248087249c4fb80072396280430c835f137636fc11e83d50626010c36d86d913e202144f9867519ea10dc9a388d311960bc45628b110cb231242e8821e808727dc1f091cb1b7e0f5400389f122aa100444e8ac516c6234c807877b19ea1afc02189f51a0227ca200c35f1376280426589f3010b1a9c98d875301090fae68084210aca252c48143e1940a0d4c16843d78a8e134c606845686d304441b4833280ff475403f4009801211c21eac00915150f0e0048952876f00244ab43b1801222ea02cc00900b1022e004808a8017002400543a380123b4a1bec009167d0dee004934286f300246d1437780124c121bac00923d90dce0048e3e86e3002489d436d801245ea1b3c0090aed0cfe00490fc867b0024763433580123302194c00906f50c96004837c863b00244f54317801229ca182c00912610bee0048a8485db00241bc42e780122862168c00915110b3e0048a3e8587002452e42b7801215d2148c009149d09d60048a0284c700244e8418b80122a02078c00914f502d600486aa800b35d49ba8007016a001453a8a7d14be2a0c528811f04ea1db4353804d05f502d601389251252245448c866f1f3100160028a4b1b86291c521890b04c62922002c00514da2954537866f0eda18445b38f99268e233446988cb07360ebc1d68405081a209c5628b1107d22c343db83b7092602d2002c18b1baa171c2e480f114b219bc3b68b671a0a233446a83af075a10340028887005e34720c5cc53175221dc44188cd0bda17ac38b83d70e6a238c46e866710ba205c3cc90cf0b1a0edc98a83eb1c5902d62c68593031602d2141c27514bd0a06502859d13f5047e8c2811e84f30d541e1832484eb001c2808a7d222a00444e9876d1f86286a131c76d04c623340b2907084cf0ebc0ef42638d9641c475088830931097604389930eea148a12bc9ef17562842127c50909f60b8c43d81e50ec61fd40c881b103661ec211fc0af168d089e5378a830b3a46aa10cc7571411082622385590a7d07d681d8ba92326274c40089be83cf00245448a2f14fa37ac4f641d5801228b44f58ee523d9053600489eb13a20d6c0a640af96c6001c8aa8b29144a02bc4fd41d380122a245168db9016e20ec5b741c592460e9a0cac50119b905f600491a6829b00245398a89145a411c4e841378272238c5c681368273403c6c18a24826f2fd4509876d1429047e53a8a5f148204943f588d50eae29f2078c67b1e91019e03390c681df2a0c50d926d14f90366308850117b610dc06c406b886e01aa06cc829062d02f6004905726c2286205dc00914ba28fc5278cf114f502de004800714ba14044a98a891b721632040c06f02cd00d66539321207623344698b63158a1954541803514dd01fe06c80bc809729d486f8d9680230024544823d13a60d7c52f8935000e14040088a7521be445438b8ba91196235446b859f0b3616645888b95110e1d8418785311aca04942f880f7085a00e45418c49087200bc2748c6b10a2214c42b86850dba1e6c3be861d043209e40ea804b05ce459201cc6e10cc90046004800715120c4c4e9835f0bca1d4c61f8a83150e01fc35384f50072020426386e7002100e63a98c3f150602341e78e2b0dae1a9c05b80090ea6023404289d315120d7c27a86a7145e1774306860b0aa215742cb887f0176297c5288fc901de281489f916b02f607dc01c40ef85ca0e5443040bb879e0cc419b81a104ba05c491485c2816f0024544819503724144198825704ba098c47c827514f9027e50d8a87148219d438c88cd11a6232c5cd8b37158a027c1e788b51cfa1b5c10690f0813f290433a8a1b150e186451785e5000e02641e6823b0dce13c404081150d36152453e8a51063a102c27d81dd0a2e46ec50280bf1f35026645a84d90dd20072042c04d0d4e0da427a856b23c602ec3068605090e05dc25b81f50b85020650d8a870c3228bc00389d306be020445a83cd079e08ec27881150dfa15242a886bf14a2290427d86750e3223344658b9b2376312c5028a7d040a4652040c9d306be286c5438619145e001c52f850100fe13d426387050dfa478c71582df079e366452880810c022812040c3630d12223404c407f94be140430c8a41230a19d438c88d311962b1458884cb085601f6187807e80eb00244988a2d150a05540a8814680cf089c7e78c5480c715947a6404986a64802023c00914e627445018a8906a2411a018c9f1145e314c0ae402b85d63dca00fc867189100363b381a88013002497e8339006203c4003859d00c601d403e801f13ea03540068807103e00ac0e982811ab636d41ba823f13b900ae00492fd006203c4003859d06da079c104401f80121d3c34590531c46007c49f8136803f00c401580090d161d3c71184d716ea414c07880070b3a01d48aa807d03a6))))) (q (q (q (ReplayFast.packedGroup 6 0x24d435f8007001e17142eb81810e7e29d41578229059a087c23b81f51e7e00d405a89d311aa167c36c845f110e1e1a007c20d15062a1c53e800700f6037c46188b513a629d486f885b06be235444d8d63172a221c36c86db085a14fc2a3854b01e62944099812f0fc6033400740df84760cb4223854680f708345418a7d00f60f343a083cf065a36dc1eb86fd0e06098405a407b94822a1c00388c3116a274c53a90df10b60d7c6b188d5113610b421a8b95110e1b6c2a38465058e03cc2f8859f0266172c007400d808600348498113210612c4461873d01be0ddc0378a7d08023cfc38a88b5117a27b452089d321be234c46a804517da2e5409980f3066e151c106842d00f618c423640df8226420c35f8ec5116a112434181a5046a4aa4617924e801b1afc02181a72106037c0c2800d034b1bac0d2400d8dd60244003806f14fa4c4c2008f3f17ee0b245438935145e297c36286c30e32290453a8501119a232c5ed85c70019061602181a701be420c003818500de29f498984011e7e1b845438a2f14be27b436286c3054629045ed871905e60bc446688d3104e2fb4165801d046a4134764833706ca3b7a165c0070a0224d4046919713a601141bf86dd07d20b2453a85c71d9d0b263a98e2a8547297c3709083000e361c216871911962c4415e8249824a29d20c2c0430d7e069c84186e11be21a0c67986412552440c239924e81bf1afc1bb86e1089237c43418cf30466190495483f7030a115400e8d7100e6037c80d41a78d7e010c11d83cd0e821d241e781a704920dda0d3c23b0e960f3c3a48741079a1afc02181a704934d7c8218df10d0609220d3c6bf000e01bc53e848b00522a1c49a8a2f14be1b143618a4113da3cfc79e88cd166e0b2453a823109e21c0c90f82a3054202fc87981a70c16183428d8a508593171c30985010eae19ec46688cb268e00364138b110c2e0bcc7678eef028e0032089c23b0dd6424c089428b97ae32d20d2cdf1030b134c9af86832552266203dc4bb13a5010e021827513e201ec61f8be707aa27bc10688ec80f701ec4fd80430dc2061400d827513aa0af44f98681034a1a0c5678df0830b010c03d89fb13e21d4c3708185057a1a3427a8c3f0dfa1c1450283d513de1afc1698f50830b01ec4fd875300861b8413a89f3030a275434081a50d0611246f884c5116a114c11d82cb07a210f41ed41a593e209d487488cd16c60564502418593e6010c03d89fb13e209d461f8a0507aa27bc5d283bd030a27f4037900f0cf6344a0c2c753187e1b842248df1045608348f18e2b063e457c1e8880f08aa10f41ec41038982140421f883d0f52040c743858e80f709d42f28492808701ec02189fc83070f040a9838d07160f741ef828b04fe1c3417981a5030a051c2ca4043940209d44ff866f140a010c8aa8d130f4101ee4ff8275120a001c3128a0113e214642f28a050086455428e89f500f227cc33a871500ca233446988cb11ae169c2d48b6317da2b145528b110ec2403c36487cb081e20cc3f9885300f626ec0da84eb1b3a0a1c0228183001d0a1e30c8f8721a106d630c86d9164d01ee3f987c30bca04841b58191036a01ec0c1c2d90305017e34d82df03fa1bfc143820300bd0a1e164828686d709d433a8619000e357486989ef19de27dc280843716d21b6429685d10d5101e61b5847b00f10dae1f9836b0da625b228eca0522aa09d44f88a010c32001c2d184ff0ef620045d288e30cee19d45c689d513e6216c04289ba8a3309d4249c055047e2812035c67500d509a638985a3153102ae310861f166e209c3b58c8f04d23ca405584928a23085c905917287e3140446683f10d8e41c2286c1810232441227fc4fb1f121dea1a1ca8d05ce0d0c18e44f785860b9c0ae83a30a023d8a274c2e524b9087e21482cb1185000e32c842b043e000c3e240338b8e00ca26dc5c7188913562a884d484cf16cc13344d98e162502248c233092109be21b826e89af33bc46041a789f64e3a0c9c1a7032506de1b281b68497175469140338b32092a011c0230065036633880d887a719e41e944d58ea61b3a08fc11f05a103be07782d08923114424844d180362a6a266c4fb156913168358458868b0d1484f41938ba2064a118c753046112ee9f282d0896b0fdc28e44b3a2c60b42258d093217112ae2ae856c89531a6c99f449f893e20c2134c4fb04d111e6340847886c30d84608449d8cde4dba1f6c68107d903ee1b288368003000407d4403896612ea06dc36501b5009e01384028933009c40c4025804a1f4a249c0270f5511de38982d08413177c104406188ee018219dc33b0ee5122e3718ddc88fb0d8c9b4435786ae127223dc565225911de34a885488eb15849d544718d4e4c6a224c6e115f111165a58304887b1764497441f88be1ac220ececb060910469998316881b472c0c5440ba0aa0bea200cd6105a10a060cb907e84e71b94014405586a636fc1ea833906be26ec200828100aa27cc02680430d2a2fbc13993a280ab102c4fb840100a9102e1af89bb1b7e0f540e1840b13e636fc1ea820d06720d7c4dd811117de472c33a840d085a33d44698ac522e62802206cdbf07aa08a408890bd0a8d102e1ea8dbf06be0da44dd40559b7e0f5429480550502102c4ff840d11961d5c4fe86e5269110362948dbf07aa) (q (ReplayFast.packedGroup 6 0x60617d86bf005a0b9c1bb82d10d8e1b24312830504ea0db41ea82e3000e1d4c0ae83b5077a0354403818118620774719818b06ea356c18e821b0d36017c0f8829700e61f440af85ee8303057418287f910220e2c1c481510d6609fc3e58763076d037e0f887cf0f9502961bb8079005901d61d88e18808f054c2bc402d85f602940c58619000e01d418b82d10b3a00b416185010f8223745b7815c805b037c01682d105f61b1c3648075014a1afc023414d8b1a22042f6407fa182106c2a790c11ca612dc2e0911902e207fc03f4047800e0c5c07882d10b3a011c0a68d010a9e075434d828b1aa247548a6828e829b0c5c16882e7000e098c02dc34502b9011e003831701e20b442ce830502ba2dbc47188e711d21ff44438761029a08f434d89730516354413a8117215e060470c8263008e06cc1a8805b077e335c39d85f2829b0c5c168859d02ba2dbc47187af0736062c18e814d04ea0d3c5e381dd12da4b2c167816104c6011c1928fd501110586661914b1c31053618e831705a216740ae8b6f11d21d8447188430f5e0c4c29484e302c2098c0a682cf008a0f0433c8f91117100b601682d082b70c5c148859909f6062c16183c306e63c7494088851a76337c21b843b093d00b618b80070522166427d82fb014a062c30c807501be0c14363802d05860f0c78e928103be099c0ad87e50f9500b635f80df00ea029411b827501e20b2c13a82fb0d8e1b2418b80070522166427d80a500ea037c07883050d7e08740ae8b6f11c6239c42e888705a6095407d8263036632d428a85f30b9200b207dc36524aa03ea169c27512ea03c210ec6c9062e0a442cc84fb0316186418286bf0fd220a427f87ed100e0ebc4aa821d040a1924166c3fb1e39087617382910b3213ec182831d0686085c8db821d078a1a14246904085970c5c00382910b321a6c34c82cf03aa0956148831d0a52001c2cc84fb062605745b788e311ce23a442e87af110e1d8428987e307f64c5c07d8263117234742618cb4846f001c14882fb031618641d584fe814b037c07886bf046e1a0c71984490dc219046f880a509a60b2a052c9810e020954052423781be03c435f82f5001a06969af86831c661124370864103fe08dc6f881a525be1c04165c473185d0b1e3418fa70c810a8e4c78262852b1a6c6a8428b88361902114cb1f0639074e09080bd06b625cc18e41358516144a03ac059000e074c18b80750b96172409a82d1000e1c3418b82fb0b3a05340ae82f305e22dbc1df83850016237424788170b2504d606f80f102ba0b944b9827480eb0a8c114807503a6037c07882fb05ea00340c589730d7e0c7409a81618a96108477693171296110c03885c0826b001c131870d062e0c1416781350b3a0b4209ac679008a0d6c0d985ed110a220c44587af113e209c3b081350112434c2c7858d052a05845494075800e0c5c0e9826303661c3406f80f1052201042cc8cb5017e033c441888b04ea209c3b092031e52163418e835b052a01d2114c1d3062e098c1e181df800e06cc168859d19aa0e6c0ae41d381be03c418b82fb060a08a41488059000e0b1c1e182d10d9216740ae81d305e60bc41cd81df028d0b1e27182a384ea0986172815c83b3385c2a08fb503b108a6114850b01be03c418b82d10546098413a42a38e1a1c2c93b815c84c301641b28e6084530b441e182c3062e057438582e5252907d613f800a808313ec2cc8041196907362d78fa4835726441c441a7996a0c5a0c2c1b103562282097c275067e0d3c014831c81bf18941bb407582ba0bc403a40b5904e037c247858c80f701bc52f806f14fa01bc653800700f602d45418a8714ea04bc5288599000e01bc53a85c7145e2a1c36286c3126a14043898f99119a101406f412f800e118c78980e9054e07747e4811f21ca15940e640df904e20a479482f10ecd01ee037807b016b19bc541407b80de1c4c4668b9b164a274c53a871311aa221c4658b1111a62b1446680071fd6049407b8a870d861b1454185c7035e0fa42808129087610e445f87870db61b740e89026806b168c400402d819a00ba007c377001a01bc5418a7d0cde003c36b86e90dce1d2400e909b02320834198902706724c92007c00d00de2a0c1bb86bf00860c4c007909b0852274c1af802d0ea622d411d83cd09e2045437e8551013e02d2016c043001a01bc1bb800f006a10a44e9835f21362a1c53e86c30d8a24d40038a7521be216c46a88d7172a221c3b0802d003a01ec2cc859f14a219742f790b10f3e1fdc5209165008a27b40c88b45072603cc8a2916a80f7003c84d806f06ee29f454386c314ea10a486f89d310b623545ca8887005a007446b876111a62b144668813119600d41af8a830cde28bc6538007119e17cc270807b20be04bc52880f321620cdc5a28741016a423203dc5cb097a1b0c3628529062602fc03d8a41117211944f68bbb0ca609348b586af0c2e07441c98587071d01ee25e893508be42c401780cd14a100b621489d306be001c15783cd19220cdc4f680f3011204bc52080bf005a26dc2f986290986172c117402d8b2e16640168a50806b10a44e9835f150629f433780070b8a175c0c0874b14ea437c648833708ee07d4079853b11aa165c2cc8b9514a22094097400f841a01bc5438a7d0d861b141bb8a830cde) (ReplayFast.packedGroup 6 0x49f211bc84b059d08d60f287630eaa1fd43cf81910362341a118c3950e2e233446588d5055604645d18813245a38545528887090a0bfc63480a910c906160c285f30be2167c207811c845706c42cf8be48453235444381b3044206bc01785f08443166c8144219883e13720e0c46908ce258a0b9c55d09ea3d5c30781730a41050e1988333079e3b0c0e082590285080e27285c90be107ce21985cf1b21078e4df8ce91441076e2e585c9117106fe257849683430ac44658aa5119a2e6c0588763038e083c361865705b106561af89c082e30f0c1a38f8c82af0d1c10c8a12827f128c08ec5cb0d5104661a988d70ec224ac0f140df852230dc16740c7895a125a052c26b04da1a9c0284097902638542d385090b06154c377827f072102462d1886c80e3471c481402d8aaa2a5c016894880c706541614047860a1a1400580c707d100f6376822a805b1554710401f8d42018a00dc0a5005a1afc01e807106ee007c2eb90b70ea6011c2a8808f0476026408c801b0a8d023e3a9808f012213c4373926f0e061bf40df869b00da0b8200dc23b17aa115c0cf83370c8e190400d825b0471011e3a98199270e0264278823a803f1afc01680a500e20ddc16882fb0316186418282c3012e171400f829100f20b3c21b80070ea6176c8f1850102ba08ec15786e901be0c7433c811d0d5a1b6409f8659041a0cdc079853710ce209c2c685950b52011a09fc2c3027e228a08ec2cf0cf2346c16140df8d360b7437f401f8a16025c03882c3005a0b440c580070ea6168c00f4097805a1d4c03882c305f61afc01680a5007a0ddc168818b0c3204740ae839b000e140406f805f0d362c7c320864304ea0fec0ee82e5237621643fc830305fa02fc1a8826320d2025c14840df805a029435f803d00e20ddc16882fb023a057416180070a020e6c0c58619063a037c13a82e5069e46ec38787f90fde0bf40ee86430cda1a64167839d0dae1abc83c83bb2321037e18e80070586062c2f282fb01be029c14882cf08c6098c0c08157011e13c411881710c1506061ad80450cf210dc2808619069a346c45188a5113e17442e788470fc2004c13e8ee705aa08543c9417180da06fa08ec11d02b904fe3f58d90823b0b0c17d818b0c3217941da811d052201e44b9914f059e0c7413184370cf2074c02280070a0204f43a686d7069a346445188a50ba2173c42387e10f0609f477382c0827b08ec14084f124dd04761da80df858613e428582fb0316186458f831d014e0b3c21b867901be13842788157069a2dec4518045108e1fac131846b0a660d941fd80f3262e38e206fc60b0c0a0adc1b2813f027a38e2053cb1f09ea1a640f9407186ee029c06f82030d0601c435f802d014a02d401e811d011e33dc25a83f703320af422a411da67a0dda06fc6bf005a02941bb80a70dc21a0c05a808d011e00a417086ff0e0213d4301819901bd02d6372802919e6007427892870e01029e970837681471a0c37280291be233cc0519103089e359a01ec02d007a13c404880a50d7e1d4c8f186e706ee38ac38186fd04421a0c34d811d00e221fc15084d72596116424b84de807b00b435f803d0bee17d40538f7505b6478a053c02d007a175c01e80a5005a029c8f186e106ee08d457c40a7805a00f42fb8597000e062c161801f85f6186414884f90b8a00b418286bf23c60ddc168815d0dd21b243638221016a007c167403d814a00b435f818103420ddc11d90790dc21ba400e887f050a029c25b84ad09da35c4323869b08b602741fc8337065e00f408681db0649029e0c081a106ee00b4052887f1f920bec11d90790dc2062c30c86e9003a05741688291058613e42cb83050d7e01cc24a815f02e205ec4aa904b04c61c7413a8f1b20360f9c10e8859191e029c1fd8699230508763df878e834306841bb41f188a20fe20d0c0a5005a06840cf801c837317fc37f41a1805a1afc0528181011a04640f881a10b8612dc11d86470c8239f4132809c834306e40b883cf034107c60528119030200b40f881b902e2044c0d041f18d0613b42e14181814a00b435f80070b7e16f47ba837700f2060470c8549182a06640ea81df8d0625ba0eac45717aa4b2c29182072055067e11d819e830301e416782d105f60b0c0ab8181056a09d43a9823b02ba0ed483c80d500be1b8444e831d031619e4666418185860b3c16882630bca08ec0ae90790dc212a40c5831d0c3210dc02283d3069a19e406a88a304ea211c1038e4f08d9055e36b823b20f1037e67b91031be103460688f4a814f234414840a5814e0f5413a815d014a0a4417d837705a2001c27d80d5100e1b24312839505ce0ef41828933041a11240c583750c32086c8dd84e90ff2034406f8c3081af186491b40a786ee0574052829105f61afc0538e3301ae08a2053c205063a0574052829105f6029c06bc2e70316186491b84fb000d029e102802d014e0af416740a7814a081401680a70d7e33dc341845f084a1d4c0ab40a78d7e0b1a052c2e7005a0bec18286bf0a160294167837705a2060417a81d50d0638cc9af828b1ad64aa40ff831d0686021c0af80a700ee41a43e582c304c61e7407e815d00b2011406b83bd0b55075602c82fb03021afc1bb82d1014a0b3c0ae839b163e0b9c1de818b063a0d0c1ba8679042e201c5648813221d))) (q (ReplayFast.packedGroup 6 0x10dc1668f5509d21c3c72e842b11ba12941ff87ef03da079411c8046849f1d4c2a485d709ae305470c84d3003108d61bb8753000e0b4435384f50aba353c26b91e3058618142808597059a237439c422384c20b4446383a102b907ae39c866911c6239406180cb0ffa22ac17e82ad15a5045637b86068137026c08a41b182c60c5c16880070b3a09d4078830501a2142c00d83a304c2447c66e88e90a12141c3b0836d1fc22f1c0f581ed0469058e111816304b6001c0d88a8314de16744b041b18c2219bc021800704b6058c068850b0e2a233446988d717362e8c5628761164a0be453a8a87063e26cc3868303075206c414382fd07ca07ac0f2824f05b10c0e003866f0e2a184418f88cd17362a1c4d988d70ec2234c56288a9104e2e8c517866f072a316c14381e5028e1d8c07186c30aa50be65b1806f1b061fec53842d585ca28ba12dc1630086096c33782d500de455446f42db847613c426b42d58ea603440b1804304b619bc54382db05aa175c2a48b510a7e03cc517842d05ca0e5417c8807113a0cac5dd8a1b041a06641b480ff013d0be62a48b9b17460bfc05f8f830a4601dc2de83fb07ee0b7c4b184270d7e355216ac611000e297c28082d485b72a1c49a86110cde010c00385e513da0b6c38685010a0e297c4b485d70a7e28bc2168e1b11de0e5449d889d0ff21b0c3628bbf1022225c3b386af071d0b6e308804305ab0c7c93c425b85b62a0a12ac65704b5093e3b187f482c7058c111ca7d008601bc53e8fb3144d079e2eb8d2682c70b54021800701a21b8498981e7269e1a3c11181630cf629043608a5f0a0208b618f871682c708b45438715119a232c46b8b9b17461d84319863513660794517823d0dc224d400391bb0a021d8c52f87f50d82290420483950aa6058c0c8422d94ea08b43168255145d08b6517871511ae1d844668ba311962a1c362934f047a24d400382e523760e5470a8501049e297c50d822d2145088e9898007145e092c28091bb0445092e2f286e114be25a445a824b16a235b496e41e783ce010a16ac06f1cb10b4e27a868d0df90b361d182610f81034606882d104ea0a4400d83a3000e0984048410781aa287a068c0d100aa041c16989f4820f03440218717119a2d8c00384fb01024c4c41482e5236628bc82f806f05f2369a068c2d501e2041c0c5829101a20b3c168800709f6168c00d8c3681a30b54078810703161844148827505a2001c2d1801b04c203441ea815d07421ecc39c80cf11c6098c677837281a3098400d82d1000e168c27d84f503161844068832d019e0c0c131866d0ce615ac18e804d059a121a196c261000e13ec66782d08607001c27d818b0c22032478b878a81a30ecc2db80d085ab0c0c5248107149627d4528866f122a179416a87128607041c0038ca7060629f4037809100860b9451343038606041c541866f07c2041c653800709f6010c38c831f919646ec51742c785ba1c4a083c2c7020e0b4413a8291000e0b842d184fb003605741bd83a11a5e1ce2083c2c7000e010c370835305c20c7c5188a4914a209ac50f867b05ca03545ed8807148633bc2eb8555116a282c2a083bb020d0c7e16382e100860d4c00384fb060629f49898a2f15f62902181c04318fa001a170c7530dc21a342b584f500ae1c1437e91e3054a30ac302428f8e2e0a3c16ec87711990b6e0378fc4858f001c02182c705a20a44131801b02ba168c06783a118fe1ce2163c04305b60b1c16942db800e13ec0218c7d14fa4c4c4e98a2f06b2033c172862e85ab23343fd8a4c85a729441d58378859728ac4ec8569145106a681d8ca71529051e28385090e561bd40a3811d0351087e27d856880071744001409d843e027421442c793860d644fa40f5944e287c6258a1c81730bac27d815501ea031405c42c189f6367a146c50101fa327209ac3bd05c613ec5d18813104e3854916882918360e24377828d0d6e09f425f875e820b172c9b185ec80670b8c3f18599166e37dc58184fb1c2a48b4414872b0dde00cc3d187b9020a32147a38135023b172408e42b18bb6478c11d8c9082470d8c102841908523a52081c5990a2614542e381251fd6337c091892308c2040a157c363195d07c65388a1114de266c51241a78c320ac20c4ca6d0cde29ba0a7c4cf0fad05360d8839907bd04d627d8b37055d010618b82910b3213ec0d98041034e04d40a680bf11060fec1bd8489104e07c4346844b1e5222440a7818882d306c40b4862907ca0f7c42882b30d090ade46b8761119a2e6c3628c6b15c50ac6466882911a62b1446584d91cce48b441042978c261b1414b42af904e14542f48f28852f07a431a42938d8a04ec31a402986ba05c401489e2851f1114482428589f60114266828f07da144c21884a105090a3e20383fd050b08741f44231836a186427d8437046245848b985d1078d05ae464866f190213ec30982810c6e145c289816b0c260e9c0a384390f2d0a0620284990dde1d9c2d284bf1e5109ce1ae935480930ce40248dbf17de0434139426d86720f5425c834284d729343098a4884cf0d1c504867b1425096e1f1829307bd09662259301152e2a82118c3fd091e10bc3cb416385ca0e7c0b182fe82330ef41ca87170462233446a82ab023214242838813110e12149a9886484ab2d2462d423982a6) (q (ReplayFast.packedGroup 6 0x37c4341875315ae22bc15e808d898a4b9c11d405f876a1d4c02380b500be0bb408a40318032010c01881190e2d00c60218007011a00c2064cb4716c61dec083408d8066001c0218019008e01e404685e5019207f40bd8a29074a24e2064c0070626455438b88cd11a6232c46b80d5158a2c443b08a291456287451089bf046a186414384cb00fb140403e408d8066011c03c80190ea6010c00383b522aa017c38b8da7119a234c4658b63174603545628b1119522c6c5148a2b143a28844ec823512aa10dc5838d9121a61744342405f8a1e07b402f8f74803300cc0218047011a0b54517839500321b84341844917d622d41068083022610f40cd8b0513a62d44403928914a10066021808d00661d4c517839505aa2a1c2eb8007008e2a0c30c801914a213ec18f91bb09d22e843fc80cf14820bf44e98699233a30240ee887f037a09d200cc08d150600cc3a98a2f150e175c023807916a21524127853f148203cc50d915f085a19d42888019042a27b2046c0330086001c023808d0dc21a0c2248beb116a020c0cd8b510061023601987530bae010c003808d0192457c01880dd8bae011c03c8549003214fa064c043000e02bc018c1ef006102be0238079049d0236019875322aa175c0218007008e33bc5d2808d03ca1a648ce8c090b2e21fc0de8bc703ba09d2046c5d70ea633bc8af855522aa011c03c850f0a7e085422b8bd5269a474c75b866d0b2e02fc18d8cc88067001c02380e70dc237c421680330e2e232c588823f0492297a019c04701ce112410686830dc2010c00388bd17d633b40198717119a232c59b8aa5015e29d44e98df714a2241c6178981160a01cc0ef823301c100ce02380e7117a1b846f886830086001c312823f150e29d438b88cd119623545d18aa51622221c0468a1b0042294482f80c9006502368498a2f1c32316c0ee803a8043011c3708df10d06042c67688bd0a9e0084046803d185a47e406e837081cf010c00380e70e2e06e408cc00714be2a1c54185010c320c7a073c043000e011c073823f126a2a1c86f8a751506274c30c8717063e1c3427d81630232286a0b1c0070e2e2a1c30c831f09f6294446b876111aa2e544698ac5119a2e8c3868a750a520c4c5179309072a390462d83bf05fe0f9463580bf0e8a290433a81b50d0a22e47fa41118b3a291a073c043000e0444073816314362a1c54189ed05c6186433b821704e60c7c46988cb09f62b145528a51037645ca0b1c0e702220484021800704ae058c13782e3075601940fc8a4a80cb186427f8a4713ba167433b806484af039c08881210086001c023850b045a09c4145822321d223345b18ba302ce32a412b82e316321f2c45f879d23860cea138c27114e108b634c828881cf0444021800701ce286c5438a75150618641468a5109f608b2146c2e3150e24d4003850b0233046451740e78086001c073828b84e229ba073c1110242010c00380e702c6186413782e3075613fc1388a4683f313ec0fc427592063684039426fa2da314a0b1c28f1499039e023869b0086058c21184a901ce1fc477441118086001c023811104ea08fc5438a83145e27b41ca861905ca19dc139831f159613ec05f8a510a9e1d1413742898842058a13ac1110086001c0e18717119a2d8c5d180af044e2a1c5178a410c320e54172867505fe34e405f8a510a9e09be6dd816084b73e5c25942398cea2f6a11bca7f125a296c50b8a3d254a27a4137871882f72e9411b8501146628840bd89c4846f22fc4038867119a1c6433a8a331412193c4e041fd94fe296c50b8a3d051a273a0fcc5a324ca0a3a004c2d10e72237440888e51156057417383050316186407183b70012142428387810e56075e13f838f0b161af20d8c045036106ee191842d01e6300a0dcc8cd1746035458d8a25145628842e383f0833b02642a4819882f7035446690d4828b1b948364107820e27d208ac04f00a605140dd8114828b241c34186e50ac239b40de890311f201cc0fe82a1130206e474240b58d06013c2b0850f051638cc2688109016a03740dd9094822b0234027868300a6045443c9096822b158434188f9046e067423a410f84ea08e40ae402d8bb202343418c010aaa06ec087802d0a8a07e401d805303ae051457c845d02f6045430442378d0638cc11b8eba842b07b42de85bf0951004e0098045042a3c0432d423985220a8c16842378b7e23e211aca290cea28720f2c1ef1452243450f8a1d174219d40f288cc806328bc50f85a30061088e33b867513b507b628782951d0907ae4aa8fab07d107962d184fb195a21da083c10714a106c62ce84c91b050386070901a820b360c2ce81050af1058e2a7894b257d011e0b180f104ea0b440d883a306ee011c0ae80d5100e079418e82bd046d07960ae8c3f05ce356c1068be6808f058c168836d06ee0bec13a826103621d4c00380f1060a03440c58223063a011c3368671059e13d42ae84c723c618143068d990b2e0a2416f870518161b5c00e81eb0376098a023c16302ba058c168836d06ee0e8c13a8261000e03c40d880d101aa201c02382e7190a0ef40798b51058609142808263059a3d54274856111ba0fec05f8f650a4d011e0b182d104ea035444e80f103620e8c1bb818b04460c741b682fb04c2001c0688235059e06d412782c30a02) (ReplayFast.packedGroup 6 0x81434d803b0a7d03460048019024201f400382b519de1c644668b37008603440a0814f858e292a0a0c0350e32233459b804311ae1d844658b1111a62b14413881316c629345218801073605b41438183160e16a409ac68503d5006600480b9024201f40038715119a232c59b8b63154a2c441138135003201fc4c48107227204a48b84135801204840038365022a046408d804301960b1c097cc1f148d046e00483651e26118c07481ff1f9e38e4292841b021104668668008822b00241b2807f1cc102e6004807d000e1a6440d80b90ea601e403880a7022a28a452585a30635045600382c10e32030c46688cb16c62a9490388bf05d638ec3bd8a0a814f15ac27a87530bae4e1c604840302ee170a038c0090ad613d434c8365014e35c495480711c4e00dc7e7860e8173002403e881b0d32001c38a88cd11a6232c5b18827158a2a945888227017203ec92b91390b3a2ca46c185010b8e3fac71d8d5f117e163418c86ad21e103ee004869906ca35c49549255006e0e4c7e4877b1652072452340b98012001c38a88cd16c6232c552812100fe03ec92b859d16de032a055c0fd05d62334465922d105202e470a8aa501561bbc7a384be821f0c3c009410b858e270a061c8cd166e010c16080c31441041e52a850103e1040650381e3144903860da90d30361006600380cb0e32235444388cb154a234c56288cd16c62cdc00c8b03058d006648a8a4d1416291c51882eb1e060062065c90d01a101f603780cb00de01f45148c650e2901f6037807d000e1c644668b6301c103fe07f85510331038680780d584d2287a068c2c7143d033e869816a80fb1c6400480d5020201f419488cd11962a9407092072046476a03ec8d3158a040406a80cf0bca329c037831301a2026c63288cb1622234c5628007145627644df8a2126222874869807c81a300243a984f50aba35640688f568203040438c4105801203742b087530bae430429f915f17a904064668b63019e037406a806f201e03860048b63173601bc5138a2b15c61e840ee8393066902be00484f501d21d4c863825f00ee02bc15482c481bb00240748f1308c60a9c83440d58e3201bc65380cf01aa001c46688d316c62b1406e809b01c2403c073ca0714422874280806a81c300245b1806f06c6403c0048a27204628aa04dc7530bae15245a8853f015e4f240cd844d241a067c04d40dd8ea613d426391e301a2305a06ac0090ac2394c068c5971f39033e03780070192032e065866f168228a2065cb41144d032603787151f3a23342ce8b6302b22892061c8cb1622281c5158a1f0202069a057c5d70a9222d4636853e813b001c45a907914421714643408182823cc48924075941228cc01889c080bf0b5c14c825280ab1864175839b119a232c6928b63102622fc552900f071213f46de8955039e1e3a024c3c11fd9011e4ba800880872f3c48a4033844628ec34089e680630bac07e8719119a234c4658829158a2a9458885050a062aec4d58f470792086c1aa875d0ca614d436c814e805b002404e8f1280430bd4004401f9b061cc42d18a46803349ac0da81048013002400c801f0dc204ba00fc00907aa012400cc00907aa001c021801907c20d4c20682fb003605741a8861904c633bc161850123762374551401980120f540218007003201541f0840d069e0db4130831705f6057418e83510c3203541318867003e0b3c09482c300ea13fc148401f8c4a070c00f815a8033010c003800907aa0344653805507c20d3c0408261063a0d44471826300ea3d9c16140098086001c023801905a200243708683089237c4106842d004200b4030815d01aa201c6ad82e7016a033a016c2c305a2136c18b4021808e002434186e10032006c17d804304c2001c45e8beb004200b445a810f25ba066c5a8402d84c60b3c168836d060a0c5c0198aa31fc216740d986210c3e23a406580c3178e334c36e876109ce31ac1f44021808e00243418beb0dc237c4085802116a222d401692dc804304840238009117a14a4224820d0dc237c4341801905a20db400d82fb008609841828007062e2a8c7f0859d11c62f1c40481dd00620b9c010893306460a440c680a91dd60244722811b0f4500c68498e190075002600c82d106da006c17d804304c2001c0c5861900120b0c2808f6c8013006417d818b0c320b441b6801b008609840038047006200cc3a985d700be00248af85a301ba0a4202fc047000e010c00c826100360bec0c58619006200cc057810e8067098c168836d060a0c5c0b384ff1fc216740d988e711d20a4405f80cb178e21d444387610e8a0f9463582cf056634742f684e70e7500c600c82d106da006c17d804304c2001c0188cef02ba0b9c00480d5077a168c4038c6910e60a42018c01905f6062c30c82d106da006c0218261000e011c18b84ff1fc2167414880bf045a153c291841b02c2002200cc007008e00cc00c80310dc21a0c2248df1041a10b403080c914be140402f89d3019e096c50d405f808600cc00c8031019228bc1ca8a8714be24d40238449041a001c02f80b514a2286c6718b05090604d440340c98dc2011c34180611be2010c8aa80c9019e2e946d38cd912b9033e3a986e1187e22bc19284c5079e0bda064d155000e017c06440618dc21d4c15e84f500c2015c71540b58dc2)))) (q (q (ReplayFast.packedGroup 6 0x171c0798f24812f011c00c800714fa4c8419e88cd166e01a4016804900fb14f4520406980124c8446a888711962c4453e89ed14ea2a0c0038a5f00f614042e38feb04562b3424e81a912464c5405983a6809309dc00440478012006453a8a8300d2437c02482050d36011c52080510cea1c6c46588d7154a1d840658ce311e22c12023c69b13a62a1c5178007008e286c175807d20ca297c28091fe80fb294442d807589f63432024c0210012006403490df13a608f453a8a87145e2a0c0038a7d05061c5c33788cd11a6235c11082b7173622a4562876100ea003c1b18ae301c60774184839300920a1c1fa819080eb28bc49a8a1b19c649ac0a6825480d30024034806b840a1a6c0728b3480d3002400c8a83145e001c53e866f0e2a233459b80551482047c033853c80ab002453a86a70486013452884fb26da03bc0e18a5e806b0bac6de832101f20d52011c21f14a1006603e8019004600cc11a866d027e1afc5a040238046015400c807d000e01e401a80690cee28a4525871707364222034c9b913ba27642d18eb110b500d60038055004602e403e80790582117c31280cb006a24a45148a7f139a28545258a590e2e168c0554035800e1c5c46688cb16c62a9401a8de724bd00d638b88cd104e2d8c59b82c1140e28ac5108a1f0c3248b42d18f111a0614543bd8e670e62129c09140238032001c011823508221674759402380aa01a403a80190cda01f4003906500d6008c01a4075800e1c5c46688cb16c6041c588859d16de0402035c00720ca1c5c4668b3716c603841a586bf00d501a600c866d00fa011c00380350e2e19dc46689e313b22d8c60f405580120064336807d00aa00cc102814e80ab002403e801900aa0194090866d000e206c03c80a700d224a450a8a4b05ba2fd2034c67713ba27644f489d713be0bac88540658ea601c4065803280ab006403e800700aa1c5c4668b63044e0194083859d1b061afc0348b6f046901a6004881b1a02008a032c0090cda03ec986803280ab0024003807f022a00d433a8023103608d451e8a09122228c45fa83bd00a900d60038c41044d008e33b89d913d2275c1cd82eb00c9006603e80070032008c01a8719119a234c46588d511ae204c4138ac5154a2e543b088fd00d2032c49c80970186186403a81b510020e6c143816d0b4e16a40c188a08187285c52d8c8b139d025e515861901cd01a600c8023006a1c6446a8b9511fa232c58888d3158a2fb45b688cd16c6025c2f2807d0c4a001c06a850b0186042c53f89e7139a296451d91ab02da01142d385a9081e154c429883300d2367420984eb0b9e3bba085c71911aa2e5447e88d70ec2232c58888d3158a2db4466882710262d8c400839b201e169c2d4810b03060a1c4aa8685036a2c1c519410b93d2273c51e8785008a017a061ca29137e288450e89d9086e2c1c08740358032008c04b807d000e1a6403c871911962a9406a80471272030c01a925e81ab1c644668b63000e03540a08de71495035638c88cd166e010c4658b1111a62b145b18007058228a451589bf144203544ec8a1f0d922c1c18790d322a204d204bc0070e2a233446988cb11aa235c5b18ac516222e543b0822701c223f404b813910020e6c2ce85a9009229c452a8955050e2c1c34240978e2a23345b18a2b144a288409c81a30c320592011c009003201f404b87530bae02e401185490a7e056c6ac915f120607541054023825e006404b80b9000e1c644668b630046042c52585a32355042e38c88d5172a23f446b876111a62b144668b630216403c400839b0b52168c0248a4d14620a1c4aa81b50d09008e38c88cd104e2d8c59b8007137e28744ec8a1f1e22168c27d8515227a1dec7ce82cb0a26031414d802303a2072c837415b8ea60b6c0ce412f8032025c05c85d70ea601f4003869b0196457c38c88cd01a204fc35f8bd3025e28a209fcf5f001104be38c88cd104e2d8c59b8a071456287450f8f110c32168c27d8515227a1dec7338f9d245a144c091c29b0045034600485490a7e3564481934c8173175c3a980ff09a9025e00c807d000e1c5446688d311aa235c5b18ac5172a1d8411380b911fa025c06580d101c220042ce85a70b5229c44f18a3702720e6c36490d3036a012445040e1939216748e240d18e2a23545ca88fd110e234c56288cd16c628ac51289bf143a276459483af01c1032e4b98008812f001c38a88cd16c6089c065880116c616742d48a71268228440f881390d920bac04b40cb8e2a235444388d3158a23345b18a071456289450e813924d6068c364859d165206d4553813e81731c5446a8b95119a2d8c59b80070d3241941a588fd0d7e042c03580b9006a04ba05cc715119a2d8c1a588d3158a28ac51289d92286287c7888ba903461b24869840f023901ae00480070246265c1fd806b18c6282c1748a4680d7450c7788a1e803301f409080b90032179406880cb02b608dc0358007125228a450a91590e2a05b418d839b05d634947fd85a70556126a035c121000e1864073871911a6232c5628aa5162244e48b88501086e2c1c624823900d633e421585d105e61f120adc009040a1a6c0a7c8f91ebe35cc35f8b148197034400c80b9024201f400385d70aaa04140ad80cb02c224a40a74161800e00d44ee8a0b22660bac554415b8012) (q (ReplayFast.packedGroup 6 0x4c4c5178a1b05d6233441484fb14a2235c3b088cb154a2e6c52f8a870dc229f449a864b0d1e4d3c676824b160a097453a8ce30526153c0a681a121be0f8a034d313206e1b8400385011cde297a00cc021001229f400c8a410cf61c544658007119a2e6c46a8b95110e235c3b0806914be140430b8b111152003449a864b150e4c4c4b18c4b17b618d420483ff14a20bcc0ee872b0dde3c4c45889d300ea04ec2a98399035a0f7a03ac3830d760afc73d86de80d329040039093022612c4012c7530012420c4f688c313a60114294831314ea437c3a3820301e622e419b817f20ed00660048a7d11ee27b479e88cd119623545888887117a0084004800714be14045cd88f7080227b40068a7d150e4c4c4b188290c6a0af41798a750b8e08ac98a81c480270004003802500ae004c620803080270024000802500ae1b846f88683006a0064483807301d6004c3a98f7500ee148429284b50836176c26282af22bd004e009800680af008400486bf001a4d7c0d28753060100c60188730804b0064012834100d2009402b405d8dc217e202bc019068201bc38a88cd16c6403c004806f00320d0438a88cd16c61ccc6af8393173618ec0038f9d0b4e16a450e8a2713b2015c1d6896303ba07842a983ff0ec61bbc69080ad01661c7c5cb89be804b01bc00c805d004a01a600c871500be2332012c06f003201740048021000208f4370800700de032461f87151f3a233446585970b52169c5cd8b63154a2c44040914f201e1ccc4df8a2700ae0eb404e80250776071a02fc06f17362d8c3998d5f0736289c30980f480bb2d0450e867b144d015e5158fcb144d012e2d1811080330024000868d003213d43708753057a018402b825905a61c1447b82e123c60b241528d9907a2065c615837c806b4aa400440318b464cda017c8f7001100660048001000e0064018802f0d7e06940374031800e0004027806f002500be38b802396ca007a00cc0210002001c0068013988204e2008c1510b4a0e647ed400fa29e0022000c00700322a0c5178a870c32003c2f2801113da19dc01789d30026008c5208031000249648f8880b158a026a000c9d31482011454186770bca2a1c003815b14be46140c086d70db61b64000883f0f06064c437830e8003001c52f8501150646144e98a410cee2a1c30c8ae7162219648938cf9041a08442e280f300020cdc1f3823b08b213c426f80c7037e023a018c0450cee186449a8a51193e13ec46688d311962cdc4548b6d17da2b1414281b500ba09ec16b805f181e11e435e8651091e11bc10e92128047274c4f686770ea62a1c30c8935000e13d405c869900f2297c6ba802300621c6417882f31436234c46588d7158a2c440c990d30eba19643298533041a1b5c0798337079a4232009c019005e274c541801113da19dc00785e5150e18645178935000e29f401a8a41193e233446988cb11ae2cdc5b68bed158a0a7455281b5050a4964528815b14be46140c98012806b29f44e98a8313da19dc3a98a870c3224d400384f50172297c2808031035249e450d82f105e6233446988cb11aa235c5cd8b37104e2b14588819321a6033c3ae8a51177614cc6c8855d041a03cc2e28337079e22b2017c019002227b4007875315062a1c30c8a2f000e00bc01a804b143647c417581050045012e0048a410cee24d400382b519de294452f80230e320bcc46988cb11aa2b145888230806b28bc03c807114a2286c27d9236805f0064541801113da19dc0078a870c3228bc003802f1436496491b880b09f614045628a5114be02bc082402f94fa19dc5438935000e03746778a5114be49e401188cd11a6235417882f317362cdc4138ac5019d0046007801915062a1c30c8a2f000e00bc008869b0196286c67182eb006a290433a804b00d22f6c52f40698ea6175c8af80d08097294403a8718806b274c00380b9048a297a008c9d30ea62a1c49a800714fa19bc00880b9013e290417583bd0e32233446988cb117e38545628aa50a1206d401a401194fa19bc4e98a870c3224d452f80110062286a017c00900322a0c5438619000e00bc40d8989019629045288a1b208a012a017c00f00322a0c5438619145e001c53e802f14360bac0238a4101b2297c0828a51009713ec7df8ba0808f00241b7875309ea1a9c2b580ed009a131c24383f7261e478c6cc8ad0805f002453e866f06de2a1c30c800701ba33bc06d8a51058229049c6814b1741003e0108019150e28bc5418935000e29d402389ed0cee025c4e990df08ee233446988cb11aa235c5b68ac5154a2c445ca88870ec2434c92c8d5d001e00bc5208045036a04a404488b9031e1f8c1e08e0d035e25fa017d0df13a629d422f8699005e419452f85010b8e0c3c6b2822f009500be59b893514a213ec2cc81cd175217cc2e4811d226e00bc1cb827b0f21003e01089ed1506232c5528d5d150e19dc4698ac521a6235c3b088d5110e2e5446688a9173629d430c8935000e29f403488c9044214a400780e3030a029c0448361043222e40c780a9035e0902053c22111ae1d8446a8887045200bc2e585e702a20e640b48788812f006402389ed14ea2a0c0038097014e290464d88cb154a2c4492c8129022a297a053c097008e006434c833d0012025c023801914ea001c1b281150236495452f8a511c72) (ReplayFast.packedGroup 6 0x12416183c300410056000808d011e006c0c580f1062e001414883cb000e13ec17d859d0e62239445580e311ce221c471885d0c32098c0d981cd002a1f8c314812710a21b6c34240058002001417d801b00020c5c00380198002023404782e70316167439888e51156038c46e8817102218640ae8059076e0e6c1de8f1f0712054413d827f04fa051a002c08d011e000400d800703160bec18b859d0e62239445580e311ba205c078861902ba001416183c3016e14045768765091e185c0a981550db6002a002c001011a023c0ae839b0626006c003818b05f60c5c2ce873111ca22ac07188e90ec2237440b881111c61ebc44980f10a52001418e802d245e098c1ad8efd11b6060c34e82470f4a26d2002c001011a05741cd801b000e0c5c2ce873111ce221c47187af112603c417d818b0032007413181b3000a0b3c02886711a3a33547e581c10b8a077402a802902f202fc1dc812d00be4734079822504ca151c037844d0475001600e854b0009025e04683af035a21d2016c001011a0c74016807d06ea165c77240938002037a047c0010609023600082d080cb00dc481806481131524033809c80130ac40044087855e0022042c1d30011020698b800880ff25c4004407da18e002203dc07f001101de12e800880eb090c004406f810e0022035cf130011019e6ac800880cb35ac004405fa61e0022010c0212529015689f8008809b3e6c004404b853e0022021d059001100fe8608008807323ec004403781d60022019c0e9001100c6185800880530c340044025860e0022011c201001100761b18008801b0d94004400380d60022000c0010006464c05e80cb001a000c000835f13a500360378001000601dc2058613067200340ca867b013d003600480010006102c30980bd23260ce447b80750cde027a002c009133a08ec2b98c910a1a0cc2001c0210002001400e833900062a34011903f0102019c0038025006e00cc00680b50dc200c46f888e3085a21a409280291db900de0008005003a0ce40018a8d004640fc00380670102048420e82c6804b00240008005003a02040018a8d00ce001c19c86991ae249549548037072600943bd88e310d200f40328038807b2fdc11d877e80730004002801d0672000c5468023207e001c0448e390cee03cc7f589e2804b002400280010672000c34c8d71255200dc1c9801d000e019c04085a316cd008e7308008803b00240008005151a000c08d83eb1e26118c15a84e300a6081c7e783b906ce06dc31f80a2800b000c0478000800700040018067000a00741a08024803b0004001800501023cfc5468067000e0ce4134866d207605145fb83cf0efd0016004800100063cfc5468067000e0ce40748f1308c6037447d81fb1d860e4c09c8429066600fc471903f01e61b9c43485010faa3fac29880292075000e0008003000a099c04b80250012000c0028001012e01bc00e826701d2158483485210a4626542cb83fb07261ce44718893068e449200ec001012e001c09c808d11c50016004845f0002000c04b8007008e01bc12181390096238c46e88e710ba21a440b8887000a192c04981710582010c2c7801d0f8209ac72685131d0e0fba00ec0070582000404b804b02e2163c4628dc1062a061c5088103141500160038001012e01bc09b4003801200141ab812b003a001c1608313047a04840008339187e329c998803d14fa29445208a5f15064e3421b865f10ce227489381f3000614ca00ec085000b0014003801d187e4cc438988cd166e017c03e401d801200147898463003207741c990f91f9e0d9c21383f700724cc4653807b0faa2fec53e4005801223dc0038005145e29f402a8a830cde11da002c009009a000419c86a7261e11f402488f700f611c4121800712ce008c471885d014a1b5405f801d000a062200ec009077201cc1888143021a1054084400580120084024800704860b04025896711c6217447b807b0046029428983fb194e337436a80ad11ce221c5c6889f10d20134353847d08e204840af81b701a600743cd84bd09de12042168441000a1f8c09281090d52295c52c86db01410296525866f1491008e0118712813f00243ea901f17f502762a4820a80fb01f453e4097868e286a047c339023102365c6815681130d744f3408186ba277203bc35f139501d61af89cc80d30024095855d0572356411281f709560b7c052406786ba27b201ed331004b017c5f9401980ce0022009c6e1187e22bc26283cf064e0bda000c0090026009452f803d1482001c280800100321b8422486831be20834216806914362c14406880f0fd6235c6378c9b13a64c344f6406980121b846f8868314be29040038501055e33cc4f68c9b11962c444be8753011a0b2201ec013004a297c00c80010e2e232c58880070dc2361c216812500c229d2012c001002628bc00c8069004a2904224820d007627b464d88cb154a2c1201dc0090dc21a0c6768df126be08149a7803d120600ec15d9080804b00245208007055e424c08989ed0d0212c438d88d511ae2e544438761004901a645e80008033004c51780010032286c1758a7d000e24d43258a87262601a4520867b17b61c5452f88cd1196235c5cd8829154a1d8427d8a5100ea27b414b8b0519c60cac109820f01e61d8c5a88a75029a02c203ac009000e))) (q (ReplayFast.packedGroup 6 0x57402c83bd048a0b0c0f3854916a222d49078076802302340008009000a0b9c0038263001f016c18b40098002023c046800700120b0c280800502ba0e8c00d82fb04c603c4001815911c6239446e88e711d2224c3d787dd108622ac40b88870326002c61f831d057a0d6c14e82cf008a19fc1bf863512c62ef40f083fb0ece003c07b86ef074e16a404b858f077e12fa007c08f06b604cc09881ad017e049c2928f010b2e12342c9400b8002023418b859d00310026000808d02ba00141cd83130036001c13180030a52017461f8a79062e04e418e82cf0b3a06cc47188e919aa1ebc3b081da800b0004046808f0746006c00380f1000605741cd800505c2037416782e700b20ef4004831d068619fc00582c309ee14041078e5d0f923d540f4881511c612941ff87670715002e2b085d700fa00fc29f85bd26f500262b0800305c21b84019868f269e01dc23f8522800b023400083a300360bec00380f100060c5c09c859d11c6224c002831d001201640318c01007e0b3c1fd809480130004046803301e201ac006803903ba4e843368fca800b00040468007062e16741d1801b00061b843478c3f269e01d402c80630a9e33b403b40038002062c00382fb00360044161800f0006098c0ae808d011e000414885a30a0218641cd87330f66238c47288dd11d20334062885d10d21f24455857f03262c1c17886db0eb2002c13d848f0d79000e000800700220b0c280818b05f600141738003063a035c0ae400380060022002c001011a048400782910012001c00882c30a0200143a9818b05f6186400d80cb02ba01c418e839b059e19e439988e316c621043e4400f8002003c000808d000a0024065831d05f603741318007031601e41678011058617940ae818107a62d8c36d86d9008a19e41cd85010c32006c45f873905e60bc42cb801507f6149401b89030c8e020403f80251c7201bc27989651d7a17749374015800210dc280846d107e212458881931892002c2be87bc80130234000808f000e00441618501000a062c17d8619003603c400482910b4602ec00a804704c6007417380bd01fa007c177802111c6217440488690f4e144c62f8977160e12fc2028278804300040468f3b0521007e000808d01220a4200ec001011a00143a980090022006c0c580070522168c05d82c301e2005435384f51a9e478c00e815d07361ecc05f804d0062008c7e783b902ea49ba00ac001000e0a440c582fb00360c740ae808d011e19cc2d185010c320e6c39c88e311ca2374449889f0f920a7440b861712c6320486982f3050100260008009001f0b9c0c582fb0c32001c00882c30a02003c05e826301fa00ac0ae4009811a0004007826301e2001c00882c30a0200142f2818b05f6186400d815d0736005439c88e311ca23744748b631126227c3e488ab0c2e064c17980e300120c74339829d07a6258c86982cf07f61aa42ae8523004e02fc0a881ad02dd002604680010036001c0c582fb02ba0e6c00a873911ca22ac071800f04c6004416188e9032603c428088dd0c2e238c44f8313000a1d4c11e80091eea16f401182df008635541678671086e093200ac001011a0574002800f04c603c40038011058614042f2801b05f6062c2cb85a90b4e002418e8673002a0b3c1e98b9b117e3f2c4b182f307fe0e9a00ac0050ea605ca004c00102ba0c4c007826300220b0c002801b05f6001c0c5823d003a002403482cf00a200540ee8055009a05e409e8965077241e493786f300bd0056000808d086e03c433885010c323f2c72e888f11320bc45738193036a0932007c001011a001c00882c30a0200140c582fb0c32006c06e83b702ba23741cd87390b2e003a008c001011a00143a9818b05f6186400d80070bae05741cd801f002a0a4439984fb0b46238c47288dd11d221743d787dd1156205c1db80cb19de03fc18e8263059e1ecc778835b008a19e40088f0f018a0ff40108153231a163a010c08f01c6186409383c70db62b041284015803e00143a985d700f202242a4801502b601b4369853f22be075200fc08d000200143a9815d0736175c0c582fb0c32006c00380f1003e0a4439984fb0b4623741db8cef01fe024a00fc001000a05740c582fb0c322d44079801501720b3c0ad867105ce02f404d8ac70655005600287530bae15240338149006610f4082820903b2012c0418098800b0004046801b05f6001c0c583170b3a0014312801505860f0c280907110ce220c09482cf00320fac148801f1d42337c2e688e3091e217424f8c8e803300041e1817d062d00560008007062e0bec00d80190002023400d800703160bec010801f11ca22ac07188e90ec2239c44388dd102e204414884fb000a0c5c2ce8619019604540ae831d04c60e6c1ad8efd11b606cc3f1887505ae0052010c001011a001400383170b3a006c03d826300420b9c014c15d011a48ec39b40218002023404783170366001404280070b3a062c17d86190036032c0ae831d0e6e0e6c47288dd11d222ac40888170ec2038c75c8efd11b6060c34e82d7002a1c340eb8762802b023c00080150042123c246815102de0e3c06081f48043164c1c386bc802b000417982f1070a002c2478592800b000400d8317000e0bec00c8001011a006c0c580f1062e001414883cb059e0bec30c815d002a) (q (ReplayFast.packedGroup 4 0x400480050522000c18b85ad00361cc447188690dc237c4216800705860f0c76e400780020234047800300121b846f880050522001c27d844900360c5c2d6873111d21d8446e881111c6217417d88bd059e00ec787831d1de21b540ae83fb07fa02fc1cd8cf712061244173834300b20ef478f9007035500260468001000a0a4400384fb0012023400080050522001c2d1800b001a0dec5e08ef0801b002c003800f011a0004001802f000a0a442d1873111ce221c15e80030032003401e400f8002000c017868d000e00143c684170896098c44880410b8a022c6148116801700041bb40098746057402c8f8902b100160008003000a1a0c0278907006a0194039800901123dd416180070a021b8422487531be2057400982e720d2019c2928263252e12d42e2915e801302340008003000a241c341803500e6019418b80070dc2015c224859d1be210b400482e7001e01ec005400f8002023418b82c307860e046c8400b8052098a004c001011a10b418b859d009e021c248805305860f0c280907110ce220c297800b0bda03cc0068fa8800b0004001800504c6001c37083a300120b9c008934f063a0d24007815d00b20ef412282c316a222d40cd8016801f0234000800f000d0046000800905ce0e8c00186e1000e001413180bd0022) (ReplayFast.packedGroup 1 0x468001000600243418057089208340ae839b0e66238c404800505ce09b46ad400580061b840048df1000a01843a984490d0601740094005811a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458784 : (runProg 6 (evenMask 217) (s2458784,get4 s2458784 0) p2458784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h58 h59 h61 h63 h64 h120 h122 h125 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458784 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R Z4058 u117 117),Z882,Z882⟩,Z1698,Z2477⟩,⟨⟨(R u71 Z301 71),Z3758,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z4155,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1848,Z2667⟩,⟨⟨Z493,Z3905,Z493,Z493⟩,(R Z1293 u58 58),(R u57 Z2076 57),(R u120 Z2908 120)⟩,⟨⟨(R u7 Z691 7),Z3981,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1434,Z2281,Z3373⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3616,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z923,(R Z4080 u93 93),Z923,Z923⟩,Z1733,(R u57 Z2506 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3789,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1095 70),(R u6 Z1920 6),Z2689⟩,⟨⟨Z527,Z3923,Z527,Z527⟩,(R Z1345 u59 59),(R (R Z2166 u105 105) u122 122),Z3098⟩,⟨⟨Z735,Z3999,Z735,Z735⟩,Z1488,Z2334,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3653,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z954,(R Z4111 u126 126),Z954,Z954⟩,Z1773,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z422,Z3837,Z422,Z422⟩,Z1132,(R u7 Z1965 7),Z2758⟩,⟨⟨Z572,Z3943,Z572,Z572⟩,Z1379,(R (R Z2219 u105 105) u123 123),(R u127 (R u125 Z3241 125) 127)⟩,⟨⟨(R Z789 u96 96),Z4020,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1537 32),(R (R Z2379 u109 109) u126 126),Z3467⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3713,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z984,(R Z4132 u109 109),Z984,Z984⟩,Z1800,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z454,Z3875,Z454,Z454⟩,(R Z1210 u96 96),Z2011,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R u6 Z638 6),(R Z3961 u109 109),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1395,Z2262,Z3322⟩,⟨⟨Z849,(R Z4039 u109 109),Z849,Z849⟩,(R (R u32 Z1611 32) u64 64),(R u127 Z2427 127),Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3575,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z4065,Z892,Z892⟩,Z1705,Z2484⟩,⟨⟨(R u71 Z309 71),Z3763,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,(R Z4165 u126 126),Z1057,Z1057⟩,Z1852,Z2677⟩,⟨⟨Z503,Z3909,Z503,Z503⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2083 57),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z700 7),Z3985,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1450 u61 61),Z2291,Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3623,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z929,(R Z4084 u93 93),Z929,Z929⟩,Z1744,Z2548⟩,⟨⟨(R u1 Z370 1),Z3803,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1102 70),(R u6 Z1925 6),Z2693⟩,⟨⟨Z538,Z3927,Z538,Z538⟩,Z1354,Z2170,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z746,Z4003,Z746,Z746⟩,(R u32 Z1493 32),Z2339,Z3430⟩⟩,⟨⟨⟨Z163,Z3660,Z163,Z163⟩,⟨Z964,Z4116,Z964,Z964⟩,Z1778,(R Z2593 u122 122)⟩,⟨⟨Z431,Z3854,Z431,Z431⟩,(R u71 Z1152 71),(R u7 Z1974 7),Z2762⟩,⟨⟨Z577,Z3947,Z577,Z577⟩,Z1383,Z2250,(R u127 (R u125 Z3252 125) 127)⟩,⟨⟨(R u1 Z798 1),Z4024,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1546,Z2384,Z3477⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3719,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z994,(R Z4137 u109 109),Z994,Z994⟩,Z1818,(R Z2645 u123 123)⟩,⟨⟨Z463,Z3879,Z463,Z463⟩,(R u57 Z1226 57),(R Z2034 u56 56),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R u6 Z650 6),Z3965,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1409,Z2266,Z3331⟩,⟨⟨Z858,(R Z4043 u117 117),Z858,Z858⟩,(R u1 Z1644 1),Z2450,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z4069,Z902,Z902⟩,Z1716,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z313 71),Z3776,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1069 6),(R Z1874 u5 5),Z2681⟩,⟨⟨Z510,Z3915,Z510,Z510⟩,(R Z1321 u122 122),Z2126,Z3052⟩,⟨⟨(R u7 Z706 7),Z3991,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1454 u61 61),(R Z2300 u61 61),Z3386⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨Z937,Z4102,Z937,Z937⟩,Z1749,Z2560⟩,⟨⟨(R u1 Z379 1),Z3820,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1116 7),(R u70 Z1944 70),Z2706⟩,⟨⟨(R Z551 u44 44),Z3933,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2193 u44 44) u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u32 Z755 32),Z4009,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1499,Z2343,Z3436⟩⟩,⟨⟨⟨Z189,Z3689,Z189,Z189⟩,⟨Z976,(R Z4121 u126 126),Z976,Z976⟩,Z1786,Z2613⟩,⟨⟨Z440,Z3861,Z440,Z440⟩,Z1158,Z1979,(R u120 Z2791 120)⟩,⟨⟨Z590,(R Z3951 u93 93),Z590,Z590⟩,(R u32 Z1387 32),Z2254,(R u127 Z3296 127)⟩,⟨⟨(R u1 Z806 1),Z4029,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1581 u93 93) u96 96),Z2395,Z3495⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3733,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,(R Z4142 u117 117),Z1001,Z1001⟩,(R Z1825 u44 44),Z2650⟩,⟨⟨Z472,Z3897,Z472,Z472⟩,(R u57 Z1234 57),(R u120 Z2045 120),(R u120 Z2888 120)⟩,⟨⟨(R u70 Z668 70),(R Z3969 u117 117),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,Z2271,Z3339⟩,⟨⟨Z868,(R Z4049 u93 93),Z868,Z868⟩,(R u1 Z1656 1),(R (R Z2460 u44 44) u64 64),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3609,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z4074,Z911,Z911⟩,Z1722,(R u57 Z2499 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3783,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1076 6),(R u6 Z1909 6),(R u120 Z2685 120)⟩,⟨⟨Z519,Z3919,Z519,Z519⟩,Z1336,(R (R Z2143 u44 44) u58 58),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u71 Z721 71),Z3995,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1484 32),Z2330,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z4106,Z947,Z947⟩,Z1760,(R Z2566 u58 58)⟩,⟨⟨Z391,Z3825,Z391,Z391⟩,(R u7 Z1126 7),(R u70 Z1950 70),(R Z2721 u61 61)⟩,⟨⟨Z556,Z3939,Z556,Z556⟩,Z1375,Z2201,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z769,Z4015,Z769,Z769⟩,(R (R (R Z1531 u93 93) u96 96) u126 126),Z2351,Z3445⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3707,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z980,Z4126,Z980,Z980⟩,Z1796,(R Z2618 u59 59)⟩,⟨⟨Z448,Z3866,Z448,Z448⟩,(R Z1186 u56 56),(R u71 Z2002 71),Z2818⟩,⟨⟨(R Z602 u5 5),Z3957,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1391,Z2258,Z3318⟩,⟨⟨(R u65 Z830 65),(R Z4034 u93 93),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1601 32),Z2415,Z3508⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3742,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1005,(R Z4148 u117 117),Z1005,Z1005⟩,Z1830,Z2657⟩,⟨⟨Z480,Z3901,Z480,Z480⟩,Z1275,(R u57 Z2067 57),(R u120 Z2895 120)⟩,⟨⟨(R u70 Z676 70),(R Z3975 u126 126),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1423 u96 96),Z2275,Z3353⟩,⟨⟨Z875,(R Z4054 u109 109),Z875,Z875⟩,(R (R Z1687 u105 105) u113 113),Z2466,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3570,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z4060,Z884,Z884⟩,Z1699,Z2478⟩,⟨⟨(R u71 Z302 71),Z3759,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),(R Z4156 u126 126),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1849,(R u120 Z2674 120)⟩,⟨⟨Z495,Z3906,Z495,Z495⟩,(R Z1294 u58 58),(R u57 Z2078 57),(R u120 Z2909 120)⟩,⟨⟨(R u7 Z694 7),Z3982,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1439,Z2283,Z3375⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3618,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z924,(R (R Z4081 u93 93) u109 109),Z924,Z924⟩,Z1736,Z2511⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3791,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1097 70),(R u6 Z1921 6),(R u120 Z2690 120)⟩,⟨⟨Z528,Z3924,Z528,Z528⟩,(R Z1346 u59 59),(R (R Z2167 u105 105) u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z739,Z4000,Z739,Z739⟩,Z1490,Z2335,Z3424⟩⟩,⟨⟨⟨Z141,Z3654,Z141,Z141⟩,⟨Z955,Z4113,Z955,Z955⟩,Z1774,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z424,Z3839,Z424,Z424⟩,(R u71 Z1142 71),(R u7 Z1967 7),Z2759⟩,⟨⟨Z574,Z3944,Z574,Z574⟩,(R u32 Z1380 32),(R (R Z2220 u105 105) u123 123),(R u127 Z3245 127)⟩,⟨⟨(R Z790 u96 96),Z4021,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1539 32),(R (R Z2380 u109 109) u126 126),Z3470⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3715,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z985,(R Z4133 u109 109),Z985,Z985⟩,Z1803,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z457,Z3876,Z457,Z457⟩,(R u57 Z1220 57),Z2013,(R u120 Z2838 120)⟩,⟨⟨(R u6 Z644 6),(R Z3962 u109 109),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1403,Z2263,Z3323⟩,⟨⟨Z850,Z4040,Z850,Z850⟩,(R (R u32 Z1612 32) u64 64),(R Z2430 u109 109),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z4066,Z894,Z894⟩,Z1707,Z2485⟩,⟨⟨(R u71 Z310 71),Z3764,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1060 6),Z1860,(R u120 Z2678 120)⟩,⟨⟨Z504,Z3910,Z504,Z504⟩,(R (R Z1318 u89 89) u122 122),Z2117,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z701 7),Z3986,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1451 u61 61),Z2294,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3627,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,(R (R Z4085 u93 93) u117 117),Z931,Z931⟩,Z1745,Z2551⟩,⟨⟨(R u1 Z373 1),Z3806,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1103 70),(R u70 Z1935 70),Z2697⟩,⟨⟨Z548,Z3928,Z548,Z548⟩,Z1356,Z2185,(R Z3103 u123 123)⟩,⟨⟨(R u32 Z749 32),Z4004,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1494 32),Z2340,Z3432⟩⟩,⟨⟨⟨Z164,Z3661,Z164,Z164⟩,⟨Z972,Z4117,Z972,Z972⟩,Z1780,Z2594⟩,⟨⟨Z433,Z3858,Z433,Z433⟩,(R u71 Z1153 71),(R u7 Z1976 7),Z2770⟩,⟨⟨Z578,Z3948,Z578,Z578⟩,Z1384,Z2251,(R u127 (R u125 Z3253 125) 127)⟩,⟨⟨(R u1 Z800 1),Z4025,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1560 u63 63),Z2386,Z3488⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3721,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z998,(R (R Z4138 u109 109) u126 126),Z998,Z998⟩,(R Z1820 u44 44),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z466,Z3881,Z466,Z466⟩,(R u57 Z1229 57),(R Z2035 u56 56),(R u127 Z2849 127)⟩,⟨⟨(R u6 Z651 6),Z3966,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1410,Z2267,Z3333⟩,⟨⟨Z860,Z4045,Z860,Z860⟩,(R u1 Z1647 1),(R (R Z2456 u44 44) u64 64),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z903,Z4070,Z903,Z903⟩,Z1718,(R u57 Z2493 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3778,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1071 6),(R Z1875 u5 5),Z2682⟩,⟨⟨Z512,Z3916,Z512,Z512⟩,Z1322,(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z709,Z3992,Z709,Z709⟩,Z1481,(R Z2301 u61 61),Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3635,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z939,Z4103,Z939,Z939⟩,Z1751,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z382 1),Z3821,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1118 7),(R u70 Z1946 70),Z2707⟩,⟨⟨(R Z552 u44 44),Z3934,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2194 u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u32 Z758 32),Z4010,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1500,Z2345,Z3437⟩⟩,⟨⟨⟨Z190,Z3690,Z190,Z190⟩,⟨Z977,(R Z4123 u109 109),Z977,Z977⟩,Z1789,(R Z2615 u59 59)⟩,⟨⟨Z442,Z3862,Z442,Z442⟩,Z1163,(R u71 Z1991 71),(R u120 Z2792 120)⟩,⟨⟨Z596,(R Z3952 u93 93),Z596,Z596⟩,(R u32 Z1388 32),Z2255,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨(R u1 Z808 1),(R Z4030 u126 126),(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1590 32),(R Z2406 u63 63),Z3498⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3735,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1002,Z4144,Z1002,Z1002⟩,Z1826,Z2651⟩,⟨⟨Z474,Z3898,Z474,Z474⟩,(R u57 Z1235 57),(R u120 Z2051 120),(R u120 Z2891 120)⟩,⟨⟨(R u70 Z670 70),(R Z3970 u117 117),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,Z2272,Z3341⟩,⟨⟨Z870,Z4051,Z870,Z870⟩,(R u1 Z1659 1),(R (R Z2461 u44 44) u64 64),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,(R Z4075 u126 126),Z913,Z913⟩,Z1727,(R u57 Z2502 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3784,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1077 6),(R u6 Z1912 6),(R u120 Z2686 120)⟩,⟨⟨Z521,Z3920,Z521,Z521⟩,Z1339,Z2156,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3996,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1485 32),Z2331,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3647,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,Z4107,Z950,Z950⟩,Z1763,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z396 65),Z3830,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1127 7),(R u70 Z1951 70),(R Z2722 u61 61)⟩,⟨⟨Z559,Z3940,Z559,Z559⟩,(R u32 Z1376 32),Z2203,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z772,Z4016,Z772,Z772⟩,Z1534,Z2353,Z3446⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3708,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,(R Z4127 u117 117),Z981,Z981⟩,Z1797,(R Z2619 u59 59)⟩,⟨⟨Z450,Z3868,Z450,Z450⟩,(R u120 Z1193 120),(R u71 Z2003 71),Z2819⟩,⟨⟨Z607,Z3958,Z607,Z607⟩,(R u32 Z1392 32),Z2259,Z3319⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4036,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1608 32),(R u127 Z2416 127),Z3509⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3746,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1013,Z4150,Z1013,Z1013⟩,Z1836,Z2661⟩,⟨⟨Z481,Z3902,Z481,Z481⟩,Z1286,(R u57 Z2070 57),(R u120 Z2899 120)⟩,⟨⟨(R u70 Z677 70),(R Z3976 u126 126),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1426 u96 96),Z2277,Z3355⟩,⟨⟨Z876,Z4055,Z876,Z876⟩,Z1693,Z2469,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3572,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z886,(R Z4061 u126 126),Z886,Z886⟩,Z1701,Z2482⟩,⟨⟨(R u71 Z303 71),Z3760,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R (R Z1054 u69 69) u93 93) u117 117),(R Z4159 u117 117),(R (R (R Z1054 u69 69) u93 93) u117 117),(R (R (R Z1054 u69 69) u93 93) u117 117)⟩,Z1850,Z2675⟩,⟨⟨Z496,Z3907,Z496,Z496⟩,(R Z1295 u58 58),(R u57 Z2080 57),(R u120 Z2910 120)⟩,⟨⟨(R u7 Z695 7),Z3983,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1440,Z2285,Z3376⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3619,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,(R Z4082 u93 93),Z926,Z926⟩,Z1741,Z2541⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3792,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1099 70),(R u6 Z1923 6),(R u120 Z2691 120)⟩,⟨⟨Z529,Z3925,Z529,Z529⟩,(R Z1347 u59 59),(R (R Z2168 u105 105) u122 122),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u32 Z742 32),Z4001,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1491,Z2336,Z3425⟩⟩,⟨⟨⟨Z161,Z3656,Z161,Z161⟩,⟨Z958,(R Z4114 u109 109),Z958,Z958⟩,Z1775,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z425,Z3840,Z425,Z425⟩,(R u71 Z1144 71),(R u7 Z1971 7),Z2760⟩,⟨⟨Z575,Z3945,Z575,Z575⟩,(R u32 Z1381 32),(R Z2221 u123 123),(R u127 Z3247 127)⟩,⟨⟨Z792,Z4022,Z792,Z792⟩,(R u32 Z1540 32),Z2382,Z3471⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3716,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,(R Z4134 u109 109),Z986,Z986⟩,Z1806,(R Z2643 u113 113)⟩,⟨⟨Z459,Z3877,Z459,Z459⟩,(R u57 Z1223 57),Z2016,(R u120 Z2839 120)⟩,⟨⟨(R u6 Z647 6),Z3963,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1404,Z2264,Z3327⟩,⟨⟨Z854,Z4041,Z854,Z854⟩,(R (R u32 Z1613 32) u64 64),Z2435,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z4067,Z898,Z898⟩,Z1710,Z2486⟩,⟨⟨(R u71 Z311 71),Z3774,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1063 6),Z1866,(R u120 Z2679 120)⟩,⟨⟨Z506,(R Z3911 u93 93),Z506,Z506⟩,(R (R Z1319 u89 89) u122 122),Z2122,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z703 7),(R Z3987 u93 93),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1452 u61 61),(R Z2297 u61 61),Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3629,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z933,(R Z4087 u93 93),Z933,Z933⟩,Z1746,Z2554⟩,⟨⟨(R u1 Z376 1),Z3817,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1105,(R u70 Z1940 70),Z2703⟩,⟨⟨(R Z549 u44 44),(R Z3929 u117 117),(R Z549 u44 44),(R Z549 u44 44)⟩,Z1365,(R (R Z2191 u44 44) u59 59),(R Z3104 u122 122)⟩,⟨⟨(R u32 Z751 32),(R Z4005 u117 117),(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1496 32),Z2341,Z3433⟩⟩,⟨⟨⟨Z187,Z3670,Z187,Z187⟩,⟨Z973,(R Z4118 u117 117),Z973,Z973⟩,Z1783,Z2600⟩,⟨⟨Z434,Z3859,Z434,Z434⟩,(R u71 Z1155 71),(R u7 Z1977 7),Z2771⟩,⟨⟨Z579,Z3949,Z579,Z579⟩,Z1385,Z2252,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨(R u1 Z802 1),Z4026,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u127 Z1578 127),Z2387,Z3489⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3722,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z4140,Z999,Z999⟩,(R Z1823 u44 44),Z2647⟩,⟨⟨Z468,Z3895,Z468,Z468⟩,(R u57 Z1231 57),Z2038,(R u127 Z2850 127)⟩,⟨⟨(R u6 Z653 6),Z3967,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1411,Z2268,Z3335⟩,⟨⟨Z863,(R Z4046 u126 126),Z863,Z863⟩,(R u1 Z1649 1),(R (R Z2458 u44 44) u64 64),Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3593,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,Z4071,Z905,Z905⟩,Z1720,(R u57 Z2496 57)⟩,⟨⟨Z315,Z3780,Z315,Z315⟩,(R u6 Z1073 6),(R (R (R Z1902 u69 69) u109 109) u117 117),Z2683⟩,⟨⟨Z513,Z3917,Z513,Z513⟩,Z1325,(R (R Z2140 u44 44) u58 58),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3993,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1482 32),(R Z2302 u61 61),Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3637,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,(R Z4104 u109 109),Z942,Z942⟩,Z1752,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z385 1),Z3823,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1120 7),(R u70 Z1947 70),Z2713⟩,⟨⟨(R Z553 u44 44),(R Z3935 u126 126),(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1373 u123 123),(R (R Z2195 u44 44) u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z761,(R Z4011 u126 126),Z761,Z761⟩,(R (R (R Z1529 u93 93) u96 96) u126 126),Z2346,Z3439⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3692,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z978,Z4124,Z978,Z978⟩,Z1794,(R Z2616 u59 59)⟩,⟨⟨Z443,Z3863,Z443,Z443⟩,(R u32 Z1168 32),(R u71 Z1994 71),(R (R Z2804 u117 117) u126 126)⟩,⟨⟨Z599,Z3955,Z599,Z599⟩,Z1389,Z2256,(R u120 Z3307 120)⟩,⟨⟨Z814,Z4032,Z814,Z814⟩,(R u32 Z1595 32),Z2413,Z3500⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3737,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1003,(R Z4145 u126 126),Z1003,Z1003⟩,Z1827,Z2655⟩,⟨⟨Z477,Z3899,Z477,Z477⟩,Z1269,(R u120 Z2054 120),(R u120 Z2892 120)⟩,⟨⟨(R u70 Z673 70),Z3973,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1421,Z2273,Z3351⟩,⟨⟨Z871,Z4052,Z871,Z871⟩,Z1661,Z2463,Z3547⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3614,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z916,(R Z4078 u93 93),Z916,Z916⟩,Z1730,(R u57 Z2503 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3786,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1079,(R u6 Z1915 6),Z2687⟩,⟨⟨Z522,(R Z3921 u109 109),Z522,Z522⟩,Z1343,Z2158,Z3096⟩,⟨⟨(R u71 Z730 71),(R Z3997 u109 109),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,Z2332,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3651,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,(R Z4108 u117 117),Z951,Z951⟩,Z1768,Z2580⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3833,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1129 7),Z1958,(R Z2725 u61 61)⟩,⟨⟨Z560,Z3941,Z560,Z560⟩,Z1377,Z2214,(R u127 (R u125 Z3239 125) 127)⟩,⟨⟨Z778,Z4017,Z778,Z778⟩,(R u32 Z1535 32),Z2366,Z3456⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3710,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z982,Z4129,Z982,Z982⟩,Z1798,(R Z2620 u59 59)⟩,⟨⟨Z451,Z3873,Z451,Z451⟩,(R u120 Z1196 120),(R u71 Z2004 71),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R (R (R Z630 u69 69) u93 93) u109 109),Z3959,(R (R (R Z630 u69 69) u93 93) u109 109),(R (R (R Z630 u69 69) u93 93) u109 109)⟩,(R u32 Z1393 32),Z2260,Z3320⟩,⟨⟨Z845,Z4037,Z845,Z845⟩,(R (R u32 Z1609 32) u64 64),(R u127 Z2418 127),Z3510⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3750,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,(R Z4151 u126 126),Z1019,Z1019⟩,Z1846,Z2662⟩,⟨⟨Z484,Z3903,Z484,Z484⟩,(R Z1291 u58 58),(R u57 Z2072 57),(R u120 Z2906 120)⟩,⟨⟨(R u70 Z679 70),Z3979,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1427 u96 96),Z2278,Z3359⟩,⟨⟨Z878,Z4056,Z878,Z878⟩,Z1695,Z2473,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3574,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z889,(R Z4063 u93 93),Z889,Z889⟩,Z1704,Z2483⟩,⟨⟨(R u71 Z308 71),Z3762,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R (R Z1056 u69 69) u93 93) u117 117),(R (R Z4160 u117 117) u126 126),(R (R (R Z1056 u69 69) u93 93) u117 117),(R (R (R Z1056 u69 69) u93 93) u117 117)⟩,Z1851,Z2676⟩,⟨⟨Z500,Z3908,Z500,Z500⟩,Z1309,(R u57 Z2081 57),(R u120 Z2911 120)⟩,⟨⟨(R u7 Z697 7),Z3984,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1442,Z2289,Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3620,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,(R Z4083 u93 93),Z928,Z928⟩,Z1742,Z2547⟩,⟨⟨Z368,Z3801,Z368,Z368⟩,(R u70 Z1100 70),(R u6 Z1924 6),(R u120 Z2692 120)⟩,⟨⟨Z532,Z3926,Z532,Z532⟩,Z1353,(R Z2169 u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u32 Z745 32),Z4002,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1492 32),Z2337,Z3427⟩⟩,⟨⟨⟨Z162,Z3658,Z162,Z162⟩,⟨Z963,Z4115,Z963,Z963⟩,Z1777,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z427,Z3841,Z427,Z427⟩,(R u71 Z1146 71),(R u7 Z1973 7),Z2761⟩,⟨⟨Z576,Z3946,Z576,Z576⟩,(R u32 Z1382 32),(R (R Z2222 u105 105) u123 123),(R u127 (R u125 Z3251 125) 127)⟩,⟨⟨(R u1 Z795 1),(R Z4023 u109 109),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1545,Z2383,Z3472⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3718,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z993,(R (R Z4135 u109 109) u117 117),Z993,Z993⟩,Z1812,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z460,Z3878,Z460,Z460⟩,(R u57 Z1225 57),Z2022,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R u6 Z648 6),Z3964,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1405,Z2265,Z3328⟩,⟨⟨Z856,Z4042,Z856,Z856⟩,Z1640,Z2437,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z900,(R Z4068 u109 109),Z900,Z900⟩,Z1715,Z2487⟩,⟨⟨(R u71 Z312 71),Z3775,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1067 6),Z1869,(R u120 Z2680 120)⟩,⟨⟨Z507,(R Z3912 u93 93),Z507,Z507⟩,(R (R Z1320 u89 89) u122 122),Z2124,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z704 7),(R Z3988 u93 93),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1453 u61 61),(R Z2299 u61 61),Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3632,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,(R (R Z4088 u93 93) u126 126),Z935,Z935⟩,Z1748,Z2557⟩,⟨⟨(R u1 Z377 1),Z3818,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1110,(R u70 Z1941 70),Z2704⟩,⟨⟨(R Z550 u44 44),(R Z3930 u117 117),(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1370 u89 89) u123 123),(R Z2192 u44 44),Z3178⟩,⟨⟨Z752,(R Z4006 u117 117),Z752,Z752⟩,(R u32 Z1497 32),Z2342,Z3434⟩⟩,⟨⟨⟨Z188,Z3680,Z188,Z188⟩,⟨Z975,Z4120,Z975,Z975⟩,Z1784,Z2604⟩,⟨⟨Z437,Z3860,Z437,Z437⟩,(R u71 Z1156 71),(R u7 Z1978 7),(R Z2776 u56 56)⟩,⟨⟨Z580,Z3950,Z580,Z580⟩,(R u32 Z1386 32),Z2253,(R u127 (R u120 Z3295 120) 127)⟩,⟨⟨(R u1 Z804 1),(R Z4027 u117 117),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u127 Z1579 127),Z2393,Z3491⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3724,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z4141,Z1000,Z1000⟩,(R Z1824 u44 44),Z2649⟩,⟨⟨Z469,Z3896,Z469,Z469⟩,(R u57 Z1232 57),(R u120 Z2043 120),(R u120 Z2886 120)⟩,⟨⟨Z656,Z3968,Z656,Z656⟩,Z1415,Z2269,Z3337⟩,⟨⟨Z866,Z4048,Z866,Z866⟩,(R u1 Z1650 1),(R Z2459 u64 64),Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z907,(R Z4072 u117 117),Z907,Z907⟩,Z1721,(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3782,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1074 6),(R (R (R Z1903 u69 69) u109 109) u117 117),(R u120 Z2684 120)⟩,⟨⟨Z516,Z3918,Z516,Z516⟩,Z1330,(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3994,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1483 32),Z2329,Z3403⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3641,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,Z4105,Z945,Z945⟩,Z1754,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z386 1),Z3824,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1124 7),(R u70 Z1949 70),Z2719⟩,⟨⟨Z554,(R Z3936 u126 126),Z554,Z554⟩,(R (R Z1374 u89 89) u123 123),(R Z2196 u59 59),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z766,(R Z4012 u126 126),Z766,Z766⟩,(R (R (R Z1530 u93 93) u96 96) u126 126),Z2348,Z3441⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3696,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z979,Z4125,Z979,Z979⟩,Z1795,Z2617⟩,⟨⟨Z446,Z3864,Z446,Z446⟩,(R u32 Z1174 32),(R u71 Z2000 71),Z2806⟩,⟨⟨(R Z601 u5 5),Z3956,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1390,Z2257,Z3317⟩,⟨⟨(R u65 Z821 65),Z4033,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1599 32),(R u127 Z2414 127),Z3501⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3739,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z4147,Z1004,Z1004⟩,Z1828,Z2656⟩,⟨⟨Z478,Z3900,Z478,Z478⟩,Z1274,Z2059,(R u120 Z2893 120)⟩,⟨⟨(R u70 Z674 70),Z3974,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1422 u96 96),Z2274,Z3352⟩,⟨⟨Z873,Z4053,Z873,Z873⟩,(R u65 Z1670 65),Z2464,Z3550⟩⟩⟩,⟨⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨Z919,(R Z4079 u93 93),Z919,Z919⟩,Z1731,(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3787,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1091 70),(R u6 Z1918 6),Z2688⟩,⟨⟨Z526,(R Z3922 u109 109),Z526,Z526⟩,(R Z1344 u59 59),(R (R Z2164 u105 105) u122 122),Z3097⟩,⟨⟨(R u71 Z732 71),(R Z3998 u109 109),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2333,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3652,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z4110,Z952,Z952⟩,Z1769,Z2586⟩,⟨⟨Z421,Z3835,Z421,Z421⟩,(R u7 Z1130 7),(R u7 Z1962 7),Z2753⟩,⟨⟨Z566,Z3942,Z566,Z566⟩,Z1378,(R (R Z2217 u105 105) u123 123),(R u127 (R u125 Z3240 125) 127)⟩,⟨⟨(R Z786 u96 96),(R Z4018 u93 93),(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1536 32),Z2368,Z3458⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3712,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z983,(R Z4130 u126 126),Z983,Z983⟩,Z1799,Z2639⟩,⟨⟨Z453,Z3874,Z453,Z453⟩,(R u120 Z1202 120),Z2005,(R (R Z2831 u56 56) u63 63)⟩,⟨⟨Z633,Z3960,Z633,Z633⟩,(R u32 Z1394 32),Z2261,Z3321⟩,⟨⟨Z847,Z4038,Z847,Z847⟩,(R (R u32 Z1610 32) u64 64),(R u127 Z2425 127),Z3512⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3756,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,(R Z4153 u117 117),Z1022,Z1022⟩,Z1847,Z2663⟩,⟨⟨Z490,Z3904,Z490,Z490⟩,(R Z1292 u58 58),(R u57 Z2074 57),(R u120 Z2907 120)⟩,⟨⟨Z686,Z3980,Z686,Z686⟩,Z1429,Z2280,Z3372⟩,⟨⟨Z880,Z4057,Z880,Z880⟩,Z1696,Z2475,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458784 ok2458784)
