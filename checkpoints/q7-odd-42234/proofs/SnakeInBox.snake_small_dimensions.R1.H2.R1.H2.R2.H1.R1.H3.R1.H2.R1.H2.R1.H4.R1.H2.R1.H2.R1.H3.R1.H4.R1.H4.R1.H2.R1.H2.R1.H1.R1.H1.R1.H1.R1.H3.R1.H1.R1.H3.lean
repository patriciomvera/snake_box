import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13429788193594314162220) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 3277119) (lf 11476983971) (lf 11476983971)) (node (lf 136901614182553) (lf 123156577386536) (lf 136901614182553) (lf 136901614182553)) (lf 5704933443)) (node (node (lf 385055) (lf 13577312604388730732592) (lf 385055) (lf 385055)) (node (lf 89464347790445215167578120) (lf 3457381) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 35738356211743) (lf 14630469704) (lf 35738356211743) (lf 35738356211743)) (lf 12765570287405265141786)) (node (node (lf 47832446984211) (lf 17249067199) (lf 47832446984211) (lf 47832446984211)) (node (lf 3154468903) (lf 12214902838) (lf 3154468903) (lf 3154468903)) (lf 5033746499) (lf 140202833862863)) (node (node (lf 85837127663781805736280084) (lf 3195157) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103915996881045) (lf 16912539772) (lf 103915996881045) (lf 103915996881045)) (lf 129207314768067) (lf 56631493189671))) (node (node (node (lf 1597603) (lf 139104127590605) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 3375433) (lf 99517413499043) (lf 99517413499043)) (node (lf 104466222637210) (lf 125356405981236) (lf 104466222637210) (lf 104466222637210)) (lf 51132995510293)) (node (node (lf 270353) (lf 9445818464107210014896) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 3408241) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 140200686117051) (lf 136353669906516) (lf 140200686117051) (lf 140200686117051)) (lf 68725718605901)) (node (node (lf 2214797335) (lf 141304224686305) (lf 2214797335) (lf 2214797335)) (node (lf 8781505959783715651750) (lf 15301910628) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 97926681079912863791333380) (lf 53332555735073)) (node (node (lf 6375612447) (lf 3293473) (lf 6375612447) (lf 6375612447)) (node (lf 11437260579116744491030) (lf 1187912) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 13758980293) (lf 66528037642343))) (node (node (node (lf 1122439) (lf 13503521126143398363182) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 3359063) (lf 56628003282983) (lf 56628003282983)) (node (lf 68723839311901) (lf 15704965174) (lf 68723839311901) (lf 68723839311901)) (lf 47834326425623)) (node (node (lf 10134659219) (lf 2039929) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 3473785) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 9371806279240076607646) (lf 131956025983066) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 139103053766869)) (node (node (lf 1269787) (lf 3227907) (lf 1269787) (lf 1269787)) (node (lf 106114751783081) (lf 10201653272) (lf 106114751783081) (lf 106114751783081)) (lf 56630687883331) (lf 6913040483)) (node (node (lf 14966841503) (lf 3195179) (lf 14966841503) (lf 14966841503)) (node (lf 66524279136297) (lf 16107315312) (lf 66524279136297) (lf 66524279136297)) (lf 7449731147) (lf 132506789404901))) (node (node (node (lf 9887797121271134814212) (lf 9372026984762366017742) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875364007) (lf 3342685) (lf 127005875364007) (lf 127005875364007)) (node (lf 139101174472885) (lf 138550948364346) (lf 139101174472885) (lf 139101174472885)) (lf 5704851481)) (node (node (lf 99516339626131) (lf 141304224522429) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686315) (lf 3473791) (lf 11879686315) (lf 11879686315)) (node (lf 141300197744801) (lf 139653278580836) (lf 141300197744801) (lf 141300197744801)) (lf 53332690034775)) (node (node (lf 120407194820755) (lf 3178765) (lf 120407194820755) (lf 120407194820755)) (node (lf 3691405347) (lf 1106006) (lf 3691405347) (lf 3691405347)) (lf 99135754491495030974873608) (lf 13134568226422339960868)) (node (node (lf 123708011454621) (lf 3408183) (lf 123708011454621) (lf 123708011454621)) (node (lf 136901614297269) (lf 123155503644696) (lf 136901614297269) (lf 136901614297269)) (lf 62127843434569) (lf 130307900137643)))) (node (node (node (node (lf 286739) (lf 132507057873101) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 3440961) (lf 55528088969251) (lf 55528088969251)) (node (lf 9150449853405433495704) (lf 131952670539816) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 5839151123)) (node (node (lf 1302673) (lf 141303419363561) (lf 1302673) (lf 1302673)) (node (lf 128104447402149) (lf 3424615) (lf 128104447402149) (lf 128104447402149)) (node (lf 34638576148527) (lf 1917000) (lf 34638576148527) (lf 34638576148527)) (lf 122610245001371)) (node (node (lf 87421443301523) (lf 1153061708313116862) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468967) (lf 12885991488) (lf 7449468967) (lf 7449468967)) (lf 13356277955) (lf 1144037465621479630)) (node (node (lf 14832345243) (lf 3227927) (lf 14832345243) (lf 14832345243)) (node (lf 103366241058964) (lf 10201735192) (lf 103366241058964) (lf 103366241058964)) (lf 5436448843) (lf 13208337187768711561254))) (node (node (node (lf 172037) (lf 8855504637150434525356) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 3195211) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548349) (lf 136351522422836) (lf 1548349) (lf 1548349)) (lf 120960574849172)) (node (node (lf 1319057) (lf 9445818463007429755056) (lf 1319057) (lf 1319057)) (node (lf 32438613270563) (lf 3539313) (lf 32438613270563) (lf 32438613270563)) (node (lf 140200686117039) (lf 15033172054) (lf 140200686117039) (lf 140200686117039)) (lf 53332555767837)) (node (node (lf 3825410069) (lf 141303956250817) (lf 3825410069) (lf 3825410069)) (node (lf 62126769446959) (lf 1917061) (lf 62126769446959) (lf 62126769446959)) (lf 125908377182403) (lf 123710025212065)) (node (node (lf 4228112407) (lf 3227941) (lf 4228112407) (lf 4228112407)) (node (lf 12819292327) (lf 1187926) (lf 12819292327) (lf 12819292327)) (lf 14832771277) (lf 66527500754985))) (node (node (node (lf 1122313) (lf 140203907735787) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 3490135) (lf 56628540203047) (lf 56628540203047)) (node (lf 95509714830349899919622172) (lf 139650191573046) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 8120885333)) (node (node (lf 1220629) (lf 16712016057) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422562) (lf 3219847) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 35738222010417) (lf 125359358771296) (lf 35738222010417) (lf 35738222010417)) (lf 123709890928845)) (node (node (lf 50029859659795) (lf 3326211) (lf 50029859659795) (lf 50029859659795)) (node (lf 132503030833321) (lf 12080701492) (lf 132503030833321) (lf 132503030833321)) (lf 113263053914246) (lf 6913024035)) (node (node (lf 53330676293663) (lf 3178801) (lf 53330676293663) (lf 53330676293663)) (node (lf 66524816023605) (lf 16912621692) (lf 66524816023605) (lf 66524816023605)) (lf 100949364644900102929465414) (lf 132506789404841))) (node (node (node (lf 1286277) (lf 9372022478413690945710) (lf 1286277) (lf 1286277)) (node (lf 8486322024707362447494) (lf 3375457) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 139100905971869) (lf 12885606464) (lf 139100905971869) (lf 139100905971869)) (lf 8120967193)) (node (node (lf 117108525703317) (lf 140754468700348) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686309) (lf 1105925) (lf 11879686309) (lf 11879686309)) (node (lf 141300197728417) (lf 138553901154406) (lf 141300197728417) (lf 141300197728417)) (lf 69825498701855)) (node (node (lf 981871590655615122) (lf 3293453) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482805) (lf 15033491552) (lf 1482805) (lf 1482805)) (lf 50033081278531) (lf 130307497435301)) (node (node (lf 8265006124671624773776) (lf 3211577) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 101717107875993) (lf 131951596797976) (lf 101717107875993) (lf 101717107875993)) (lf 62128917192777) (lf 1071986469458493610)))) (node (node (node (node (lf 1204357) (lf 130307900350637) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 3457347) (lf 55528894308389) (lf 55528894308389)) (node (lf 11584834534455804051498) (lf 100067638165556) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1744981)) (node (node (lf 1433735) (lf 141303419347177) (lf 1433735) (lf 1433735)) (node (lf 128104447402121) (lf 3178861) (lf 128104447402121) (lf 128104447402121)) (node (lf 69823216705567) (lf 17046683720) (lf 69823216705567) (lf 69823216705567)) (lf 120960977551514)) (node (node (lf 711652314142883974) (lf 141304359002305) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819243183) (lf 14228168788) (lf 12819243183) (lf 12819243183)) (lf 1613893) (lf 1144036915530023070)) (node (node (lf 12684861589) (lf 3244315) (lf 12684861589) (lf 12684861589)) (node (lf 34638441930791) (lf 12080783412) (lf 34638441930791) (lf 34638441930791)) (lf 5436448837) (lf 15638257831))) (node (node (node (lf 1220741) (lf 1957999) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 3457359) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 33539064504349) (lf 105565330604086) (lf 33539064504349) (lf 33539064504349)) (lf 120960574849172)) (node (node (lf 1543675923) (lf 203416228479026) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 3473779) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200551866551) (lf 16107044950) (lf 140200551866551) (lf 140200551866551)) (lf 68725718556701)) (node (node (lf 88520954912905) (lf 9482770506747171700928) (lf 88520954912905) (lf 88520954912905)) (node (lf 62126769446953) (lf 16644087928) (lf 62126769446953) (lf 62126769446953)) (lf 1026937276495052932) (lf 141302345474257)) (node (node (lf 10805829783) (lf 3227943) (lf 10805829783) (lf 10805829783)) (node (lf 35737953558581) (lf 15033573472) (lf 35737953558581) (lf 35737953558581)) (lf 15906611405) (lf 62129454227497))) (node (node (node (lf 684626317392527492) (lf 132507192058063) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 96218610196643) (lf 3277145) (lf 96218610196643) (lf 96218610196643)) (node (lf 139101174472891) (lf 12482953274) (lf 139101174472891) (lf 139101174472891)) (lf 6510272537)) (node (node (lf 29139004497941) (lf 68726792364093) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009387) (lf 3441021) (lf 4094009387) (lf 4094009387)) (node (lf 11806208975238779502624) (lf 136354475212896) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 139103322218653)) (node (node (lf 10404368998033204142098) (lf 3482023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8855234388183685070992) (lf 12483354682) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 4899528773) (lf 59930162520101)) (node (node (lf 87046200935750735069642768) (lf 3309873) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35737953443865) (lf 98966247473176) (lf 35737953443865) (lf 35737953443865)) (lf 16040730831) (lf 136904835899561))) (node (node (node (lf 1679533) (lf 62129856946225) (lf 1679533) (lf 1679533)) (node (lf 31338833174565) (lf 3195235) (lf 31338833174565) (lf 31338833174565)) (node (lf 9298023808194401632412) (lf 126456722931776) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 12691900407449651839000)) (node (node (lf 7822122132367603810436) (lf 69826438225983) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906218149) (lf 1187973) (lf 15906218149) (lf 15906218149)) (node (lf 9445602264933595480224) (lf 16913350780) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 69825364451407)) (node (node (lf 4093878299) (lf 3244303) (lf 4093878299) (lf 4093878299)) (node (lf 33538661720085) (lf 15436144742) (lf 33538661720085) (lf 33538661720085)) (lf 120410416455883) (lf 129757741613220)) (node (node (lf 6644080675) (lf 3440955) (lf 6644080675) (lf 6644080675)) (node (lf 106115288703129) (lf 98967321215016) (lf 106115288703129) (lf 106115288703129)) (lf 132505178595533) (lf 68727060930661)))) (node (node (node (node (lf 1335431) (lf 132507057823949) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 3342661) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105016045559963) (lf 116560312827956) (lf 105016045559963) (lf 105016045559963)) (lf 46734814781461)) (node (node (lf 1695919) (lf 141303419314385) (lf 1695919) (lf 1695919)) (node (lf 128104984289417) (lf 3285391) (lf 128104984289417) (lf 128104984289417)) (node (lf 96114251527134608856825886) (lf 125358553464916) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 53332555817037)) (node (node (lf 1253401) (lf 141304358772929) (lf 1253401) (lf 1253401)) (node (lf 16040452267) (lf 14630821978) (lf 16040452267) (lf 16040452267)) (lf 55530505183301) (lf 6510338129)) (node (node (lf 1302559) (lf 3178785) (lf 1302559) (lf 1302559)) (node (lf 11437260579666835947558) (lf 12483436602) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315497029) (lf 62129454243941))) (node (node (node (lf 73735) (lf 69826572574799) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 3227987) (lf 1368103) (lf 1368103)) (node (lf 35738221977645) (lf 119858981978166) (lf 35738221977645) (lf 35738221977645)) (lf 6376054807)) (node (node (lf 1812127763) (lf 2089191) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 3375481) (lf 102816082649251) (lf 102816082649251)) (node (lf 9371810785588751548590) (lf 123159932829786) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 123709890977997)) (node (node (lf 828750302635278484) (lf 3162371) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 91882494649641645356941328) (lf 17046741118) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 47833655337027) (lf 1153045214564941984)) (node (node (lf 12819095707) (lf 3424553) (lf 12819095707) (lf 12819095707)) (node (lf 35737953558569) (lf 15436226662) (lf 35737953558569) (lf 35737953558569)) (lf 5436465223) (lf 66528037642313))) (node (node (node (lf 630801) (lf 131407411994831) (lf 630801) (lf 630801)) (node (lf 127005338443943) (lf 3440987) (lf 127005338443943) (lf 127005338443943)) (node (lf 139100906021037) (lf 126456320278586) (lf 139100906021037) (lf 139100906021037)) (lf 6510256201)) (node (node (lf 83418980732527781374738436) (lf 1711436585126035516) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315267629) (lf 3359103) (lf 7315267629) (lf 7315267629)) (node (lf 106115691421857) (lf 15705342052) (lf 106115691421857) (lf 106115691421857)) (lf 9298167940976811278492)) (node (node (lf 102814874558611) (lf 3178761) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959857203) (lf 1105992) (lf 3959857203) (lf 3959857203)) (lf 5436416069) (lf 13134568226422340206660)) (node (node (lf 123705863954585) (lf 3473717) (lf 123705863954585) (lf 123705863954585)) (node (lf 94300641436780481776779288) (lf 10201137176) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 16040714439) (lf 1117020816129425576))) (node (node (node (lf 647185) (lf 13577312605488510992464) (lf 647185) (lf 647185)) (node (lf 57728185999397) (lf 3342691) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356244535) (lf 138551351017536) (lf 35738356244535) (lf 35738356244535)) (lf 12765570287955625001034)) (node (node (lf 30238247673875) (lf 1720444884026638398) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288719403) (lf 11275378728) (lf 3288719403) (lf 3288719403)) (node (lf 4765294659) (lf 139654083887216) (lf 4765294659) (lf 4765294659)) (lf 105784551419033653416149022)) (node (node (lf 6241394717) (lf 3473683) (lf 6241394717) (lf 6241394717)) (node (lf 11363464594523139899412) (lf 16107233392) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314784459) (lf 57731273482279)) (node (node (lf 6644129827) (lf 3277117) (lf 6644129827) (lf 6644129827)) (node (lf 136901614280857) (lf 11274879016) (lf 136901614280857) (lf 136901614280857)) (lf 1080978823360118928) (lf 68727060930605))))) (node (node (node (node (node (lf 155655) (lf 13429788191944442740780) (lf 155655) (lf 155655)) (node (lf 93469629776035) (lf 3350935) (lf 93469629776035) (lf 93469629776035)) (node (lf 7084382990303170461848) (lf 125355600674856) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 5704933395)) (node (node (lf 647199) (lf 132507192107241) (lf 647199) (lf 647199)) (node (lf 89464347826474012186542088) (lf 3539301) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 69823350956087) (lf 15033172040) (lf 69823350956087) (lf 69823350956087)) (lf 122610379350219)) (node (node (lf 47832447049751) (lf 17114718399) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243499) (lf 12482723845) (lf 4228243499) (lf 4228243499)) (lf 6644359235) (lf 140202833862815)) (node (node (lf 10805813403) (lf 3227925) (lf 10805813403) (lf 10805813403)) (node (lf 103366442524836) (lf 17046683655) (lf 103366442524836) (lf 103366442524836)) (lf 981897982156300482) (lf 61029808136231))) (node (node (node (lf 873787397950718084) (lf 139104127590573) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 3424585) (lf 125905692565667) (lf 125905692565667)) (node (lf 855787295844155546) (lf 126455917625396) (lf 855787295844155546) (lf 855787295844155546)) (lf 12544200348022960848916)) (node (node (lf 401425) (lf 8892402629997261095088) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 3441009) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115691372719) (lf 138552693194836) (lf 106115691372719) (lf 106115691372719)) (lf 68725718605853)) (node (node (lf 18143619751945) (lf 141304224686273) (lf 18143619751945) (lf 18143619751945)) (node (lf 1450033) (lf 15435874309) (lf 1450033) (lf 1450033)) (lf 97926681115943859833552900) (lf 12986944728738600452128)) (node (node (lf 2080595991) (lf 3359011) (lf 2080595991) (lf 2080595991)) (node (lf 12819308727) (lf 14227767313) (lf 12819308727) (lf 12819308727)) (lf 14832738507) (lf 62129454243913))) (node (node (node (lf 1237127) (lf 13503584177088541343790) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 3408215) (lf 56628540153895) (lf 56628540153895)) (node (lf 68723570810925) (lf 131953610063926) (lf 68723570810925) (lf 68723570810925)) (lf 12617996332616565440534)) (node (node (lf 10403094675) (lf 206716307046456) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 3506553) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1581121) (lf 136354072559706) (lf 1581121) (lf 1581121)) (lf 121510733455517)) (node (node (lf 32437673631771) (lf 3260675) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030849705) (lf 11274616839) (lf 132503030849705) (lf 132503030849705)) (lf 56630687948871) (lf 6778806339)) (node (node (lf 8191210140627843104918) (lf 3244331) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279136281) (lf 16643981329) (lf 66524279136281) (lf 66524279136281)) (lf 6375989319) (lf 136904835916005))) (node (node (node (lf 1286289) (lf 9372026984762366017710) (lf 1286289) (lf 1286289)) (node (lf 6715398561535624495238) (lf 3211615) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139101174472877) (lf 139650460008506) (lf 139101174472877) (lf 139101174472877)) (lf 8120868889)) (node (node (lf 117108525670547) (lf 139104127525053) (lf 117108525670547) (lf 117108525670547)) (node (lf 11611234469) (lf 3506559) (lf 11611234469) (lf 11611234469)) (node (lf 106115557171361) (lf 15705358438) (lf 106115557171361) (lf 106115557171361)) (lf 69825498701915)) (node (node (lf 120409073901723) (lf 3195149) (lf 120409073901723) (lf 120409073901723)) (node (lf 3691405331) (lf 14630469639) (lf 3691405331) (lf 3691405331)) (lf 1663051) (lf 130307766132933)) (node (node (lf 123708011454617) (lf 3424567) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288719529) (lf 125354526933016) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192783) (lf 131407411765419)))) (node (node (node (node (lf 548883) (lf 132507057873069) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 3522881) (lf 55528894275619) (lf 55528894275619)) (node (lf 1531963) (lf 136350717116456) (lf 1531963) (lf 1531963)) (lf 6107586627)) (node (node (lf 1433745) (lf 132507192074449) (lf 1433745) (lf 1433745)) (node (lf 97318121824393) (lf 3457383) (lf 97318121824393) (lf 97318121824393)) (node (lf 34638576148511) (lf 16107044936) (lf 34638576148511) (lf 34638576148511)) (lf 122060556427466)) (node (node (lf 100615582834835) (lf 141304359002361) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449600047) (lf 589829) (lf 7449600047) (lf 7449600047)) (lf 13624713411) (lf 1008928926708908190)) (node (node (lf 10805813397) (lf 3277079) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163456660) (lf 11274616849) (lf 846777897163456660) (lf 846777897163456660)) (lf 5167996997) (lf 13208364209916567142438))) (node (node (node (lf 303109) (lf 9298240007368015970476) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 3342667) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738222026805) (lf 138550545711156) (lf 35738222026805) (lf 35738222026805)) (lf 14765695124)) (node (node (lf 1450129) (lf 811091) (lf 1450129) (lf 1450129)) (node (lf 1342097980676988962) (lf 3359091) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 140200686117023) (lf 15301640278) (lf 140200686117023) (lf 140200686117023)) (lf 68725987057741)) (node (node (lf 88520954929301) (lf 141303956119745) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416605737) (lf 16107044869) (lf 35737416605737) (lf 35737416605737)) (lf 125908377247941) (lf 141302345490641)) (node (node (lf 6375596055) (lf 3309861) (lf 6375596055) (lf 6375596055)) (node (lf 12282290327) (lf 14630469649) (lf 12282290327) (lf 12282290327)) (lf 15906513101) (lf 57731273269289))) (node (node (node (lf 40134926082057) (lf 132507192090831) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 3539287) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115557187765) (lf 105565599039546) (lf 106115557187765) (lf 106115557187765)) (lf 5839167513)) (node (node (lf 29138736029715) (lf 141303956185273) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 3375485) (lf 1417261) (lf 1417261)) (node (lf 96716463925156082222497824) (lf 126458870415456) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 139103322218709)) (node (node (lf 50031738740763) (lf 3350935) (lf 50031738740763) (lf 50031738740763)) (node (lf 132504104607917) (lf 12214255623) (lf 132504104607917) (lf 132504104607917)) (lf 126457193447558) (lf 13060754226330580041762)) (node (node (lf 53330676293661) (lf 3211569) (lf 53330676293661) (lf 53330676293661)) (node (lf 31339638497305) (lf 17046683665) (lf 31339638497305) (lf 31339638497305)) (lf 14027448523) (lf 136904835915945))) (node (node (node (lf 1679493) (lf 1974385) (lf 1679493) (lf 1679493)) (node (lf 8486322024707295297670) (lf 3490145) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7084401006900703232156) (lf 119859653066816) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8120770585)) (node (node (lf 117110136316053) (lf 139104060407996) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685025453) (lf 1089543) (lf 12685025453) (lf 12685025453)) (node (lf 7121298999747529801888) (lf 139653412798566) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 52232909938767)) (node (node (lf 1286173) (lf 3326221) (lf 1286173) (lf 1286173)) (node (lf 33538661834789) (lf 15301640199) (lf 33538661834789) (lf 33538661834789)) (lf 1486230763086635074) (lf 129757943210180)) (node (node (lf 1335331) (lf 3277113) (lf 1335331) (lf 1335331)) (node (lf 136901614297257) (lf 136349643374616) (lf 136901614297257) (lf 136901614297257)) (lf 101553310987325458780586000) (lf 129758144315562)))) (node (node (node (node (lf 1335429) (lf 139104127639757) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 3178821) (lf 55528894341157) (lf 55528894341157)) (node (lf 11584834534455804051482) (lf 102266661453876) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5704933397)) (node (node (lf 1695879) (lf 132507057856721) (lf 1695879) (lf 1695879)) (node (lf 97318121808009) (lf 3195245) (lf 97318121808009) (lf 97318121808009)) (node (lf 69823216672815) (lf 14227783764) (lf 69823216672815) (lf 69823216672815)) (lf 122060489179290)) (node (node (lf 819738705199775878) (lf 141304358969569) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16040468655) (lf 704517) (lf 16040468655) (lf 16040468655)) (lf 55530236715075) (lf 1843297)) (node (node (lf 14832345237) (lf 3277083) (lf 14832345237) (lf 14832345237)) (node (lf 34638441930775) (lf 12214255633) (lf 34638441930775) (lf 34638441930775)) (lf 6241787981) (lf 128108608413863))) (node (node (node (lf 1351813) (lf 69826572574823) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 3178833) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570860085) (lf 12214403126) (lf 68723570860085) (lf 68723570860085)) (lf 6376054867)) (node (node (lf 1812111379) (lf 2089209) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 3506547) (lf 102815948431523) (lf 102815948431523)) (node (lf 140200551866543) (lf 16643981398) (lf 140200551866543) (lf 140200551866543)) (lf 105180088500219139439820828)) (node (node (lf 101715631349909) (lf 9482770506747171569856) (lf 101715631349909) (lf 101715631349909)) (node (lf 91880723694654925561987088) (lf 16912449541) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8412670172895966150788) (lf 123709890896033)) (node (node (lf 12819112095) (lf 3309863) (lf 12819112095) (lf 12819112095)) (node (lf 31339772813353) (lf 15301640209) (lf 31339772813353) (lf 31339772813353)) (lf 8707854109071898132676) (lf 66527500738633))) (node (node (node (lf 756683911430455428) (lf 132507192058031) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 100616656707747) (lf 3293529) (lf 100616656707747) (lf 100616656707747)) (node (lf 103916399665325) (lf 119859250413626) (lf 103916399665325) (lf 103916399665325)) (lf 8120885321)) (node (node (lf 46732801155093) (lf 208915598770268) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234859) (lf 3473789) (lf 7315234859) (lf 7315234859)) (node (lf 11806208975238511067168) (lf 138553498501216) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 139103053717709)) (node (node (lf 87421711769747) (lf 3514795) (lf 87421711769747) (lf 87421711769747)) (node (lf 8855301943827497320592) (lf 12885426183) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 40136939708425) (lf 55531981545509)) (node (node (lf 106113677910173) (lf 3375413) (lf 106113677910173) (lf 106113677910173)) (node (lf 66524816023593) (lf 100065759117336) (lf 66524816023593) (lf 66524816023593)) (lf 13893198023) (lf 136905372803241))) (node (node (node (lf 918828892453732484) (lf 62129856913489) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727112241189) (lf 3228003) (lf 57727112241189) (lf 57727112241189)) (node (lf 9298010295745849426076) (lf 15705047104) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1794139)) (node (node (lf 7822230218758660702340) (lf 210015244632158) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15906349229) (lf 10200743941) (lf 15906349229) (lf 15906349229)) (node (lf 9445602264933327044768) (lf 17047568510) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 69825364451359)) (node (node (lf 6241361947) (lf 3260687) (lf 6241361947) (lf 6241361947)) (node (lf 11363464596172608782372) (lf 1916935) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206509478091) (lf 1062977070777794724)) (node (node (lf 2886000675) (lf 3506491) (lf 2886000675) (lf 2886000675)) (node (lf 136902151184565) (lf 100066832859176) (lf 136902151184565) (lf 136902151184565)) (lf 132506252353743) (lf 62129722662989)))) (node (node (node (node (lf 1597575) (lf 132507057823917) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 3211591) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399583387) (lf 12080300084) (lf 103916399583387) (lf 103916399583387)) (lf 6241820741)) (node (node (lf 927837191354318982) (lf 141303419314353) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6789194545579406164104) (lf 3309935) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691405495) (lf 126458065109076) (lf 106115691405495) (lf 106115691405495)) (lf 68725987057755)) (node (node (lf 18143619768341) (lf 141304224751857) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226791) (lf 15033171973) (lf 12819226791) (lf 12819226791)) (lf 55531042054213) (lf 6510338081)) (node (node (lf 2214846491) (lf 3211553) (lf 2214846491) (lf 2214846491)) (node (lf 11437260579666835947542) (lf 12885426193) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315628109) (lf 66527500755045))) (node (node (node (lf 188423) (lf 69826572574767) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 3391829) (lf 30239321546787) (lf 30239321546787)) (node (lf 35738221977629) (lf 123157516910646) (lf 35738221977629) (lf 35738221977629)) (lf 5839052823)) (node (node (lf 5570224147) (lf 2089143) (lf 5570224147) (lf 5570224147)) (node (lf 129204361715875) (lf 3408249) (lf 129204361715875) (lf 129204361715875)) (node (lf 9371810785588751548574) (lf 125358956118106) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 139103322218715)) (node (node (lf 828746454143238280) (lf 3187075) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97318524526761) (lf 139271) (lf 97318524526761) (lf 97318524526761)) (lf 56629748359235) (lf 9445746397716005126304)) (node (node (lf 14966579355) (lf 3457321) (lf 14966579355) (lf 14966579355)) (node (lf 35737953558553) (lf 1916945) (lf 35737953558553) (lf 35737953558553)) (lf 6376005711) (lf 66528037642281))) (node (node (node (lf 368669) (lf 131407411994799) (lf 368669) (lf 368669)) (node (lf 100617059360931) (lf 3490139) (lf 100617059360931) (lf 100617059360931)) (node (lf 139100906021021) (lf 15704997946) (lf 139100906021021) (lf 139100906021021)) (lf 8120967253)) (node (node (lf 86321931657363) (lf 1711436585126035516) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009381) (lf 3383707) (lf 4094009381) (lf 4094009381)) (node (lf 106115691389089) (lf 131956697071716) (lf 106115691389089) (lf 106115691389089)) (lf 9298154428528259072156)) (node (node (lf 120407060603027) (lf 3211529) (lf 120407060603027) (lf 120407060603027)) (node (lf 3557187619) (lf 14227767303) (lf 3557187619) (lf 3557187619)) (lf 44535120437257) (lf 13134568226422340206628)) (node (node (lf 123708011454623) (lf 3506485) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288719541) (lf 116558433779736) (lf 106115288719541) (lf 106115288719541)) (lf 16040845519) (lf 1117024664621465768))) (node (node (node (lf 253959) (lf 13577312605488510992432) (lf 253959) (lf 253959)) (node (lf 57728186064937) (lf 3375461) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738356244511) (lf 139650862661696) (lf 35738356244511) (lf 35738356244511)) (lf 12765570287955625000986)) (node (node (lf 47830433718291) (lf 1720444884026638398) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719399) (lf 12080021509) (lf 3288719399) (lf 3288719399)) (node (lf 5033730115) (lf 138555109113976) (lf 5033730115) (lf 5033730115)) (lf 123710025195727)) (node (node (lf 4093878293) (lf 3490067) (lf 4093878293) (lf 4093878293)) (node (lf 11363464596172608667668) (lf 16643981319) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416439491) (lf 61029942616103)) (node (node (lf 87650737709102135901454371) (lf 3309885) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 106115288604825) (lf 116559507521576) (lf 106115288604825) (lf 106115288604825)) (lf 1080987069898653840) (lf 68726792429645))))) (node (node (node (node (node (lf 286727) (lf 132507057873125) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 3375425) (lf 1351717) (lf 1351717)) (node (lf 9150449853405433594024) (lf 126455112319016) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 6107619411)) (node (node (lf 647215) (lf 141303419363565) (lf 647215) (lf 647215)) (node (lf 89464347826477860678582280) (lf 3359079) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 69823350956079) (lf 15301640264) (lf 69823350956079) (lf 69823350956079)) (lf 122610379350171)) (node (node (lf 84022336846697872777953286) (lf 17114587327) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449468971) (lf 12483338298) (lf 7449468971) (lf 7449468971)) (lf 6644392003) (lf 140202699612367)) (node (node (lf 10537361557) (lf 3277077) (lf 10537361557) (lf 10537361557)) (node (lf 103366442524820) (lf 17046757502) (lf 103366442524820) (lf 103366442524820)) (lf 1053955576194228418) (lf 13208364209916567371846))) (node (node (node (lf 1089541) (lf 9298240007368016167116) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 3457353) (lf 125906229436579) (lf 125906229436579)) (node (lf 103366643761306) (lf 15704948788) (lf 103366643761306) (lf 103366643761306)) (lf 121510330671253)) (node (node (lf 663569) (lf 9445818464107209818288) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 3457393) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115691372703) (lf 139652204838996) (lf 106115691372703) (lf 106115691372703)) (lf 53332555767885)) (node (node (lf 2214797333) (lf 141304224555201) (lf 2214797333) (lf 2214797333)) (node (lf 35737416622121) (lf 15436128358) (lf 35737416622121) (lf 35737416622121)) (lf 117111747289283) (lf 123710025212113)) (node (node (lf 4228112411) (lf 3178789) (lf 4228112411) (lf 4228112411)) (node (lf 12416639143) (lf 14228267092) (lf 12416639143) (lf 12416639143)) (lf 15906480331) (lf 62129454243881))) (node (node (node (lf 1368199) (lf 13503584176538181550126) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 3424599) (lf 56628003266595) (lf 56628003266595)) (node (lf 68723570810909) (lf 136351656640566) (lf 68723570810909) (lf 68723570810909)) (lf 6510272597)) (node (node (lf 10403111059) (lf 17249018089) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064430763) (lf 3539321) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 35738356260913) (lf 138553095848026) (lf 35738356260913) (lf 35738356260913)) (lf 139103053766861)) (node (node (lf 50029859676187) (lf 3285391) (lf 50029859676187) (lf 50029859676187)) (node (lf 132504104607919) (lf 11275395112) (lf 132504104607919) (lf 132504104607919)) (lf 98530627489893313900199942) (lf 6778806307)) (node (node (lf 1318945) (lf 3260715) (lf 1318945) (lf 1318945)) (node (lf 35737953542185) (lf 16644186232) (lf 35737953542185) (lf 35737953542185)) (lf 7449731143) (lf 128108608659625))) (node (node (node (lf 1417361) (lf 8855513644349823500462) (lf 1417361) (lf 1417361)) (node (lf 8486285992611741450374) (lf 3318163) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 139101174472861) (lf 12885491776) (lf 139101174472861) (lf 139101174472861)) (lf 8120967241)) (node (node (lf 117110136283283) (lf 140754468831452) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992683) (lf 3539327) (lf 12684992683) (lf 12684992683)) (node (lf 141300197728441) (lf 131956831289446) (lf 141300197728441) (lf 141300197728441)) (lf 69825498701911)) (node (node (lf 120409073868947) (lf 3244301) (lf 120409073868947) (lf 120409073868947)) (node (lf 3959840803) (lf 14630838362) (lf 3959840803) (lf 3959840803)) (lf 43435877294147) (lf 130307766132901)) (node (node (lf 7084274890716363292816) (lf 3473719) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115288719513) (lf 126454038577176) (lf 106115288719513) (lf 106115288719513)) (lf 62127843418185) (lf 130857723322570)))) (node (node (node (node (lf 548899) (lf 139104127639781) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 3547567) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638710399003) (lf 138549740404776) (lf 34638710399003) (lf 34638710399003)) (lf 6107586579)) (node (node (lf 1695889) (lf 132507192074417) (lf 1695889) (lf 1695889)) (node (lf 128104984289447) (lf 3506535) (lf 128104984289447) (lf 128104984289447)) (node (lf 69823216705591) (lf 16643981384) (lf 69823216705591) (lf 69823216705591)) (lf 122060556427418)) (node (node (lf 100615985504407) (lf 141304359002353) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702699) (lf 1089608) (lf 11879702699) (lf 11879702699)) (lf 13624729795) (lf 1144037465621479582)) (node (node (lf 12684894365) (lf 3162395) (lf 12684894365) (lf 12684894365)) (node (lf 1499191) (lf 11275477032) (lf 1499191) (lf 1499191)) (lf 6241755211) (lf 16040927463))) (node (node (node (lf 565253) (lf 9298226494919463764140) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 3391821) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723839311931) (lf 139650057355316) (lf 68723839311931) (lf 68723839311931)) (lf 14295793812)) (node (node (lf 1712273) (lf 811059) (lf 1712273) (lf 1712273)) (node (lf 1342104577880981547) (lf 3391859) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 105015911309487) (lf 15435874390) (lf 105015911309487) (lf 105015911309487)) (lf 68725987057693)) (node (node (lf 84122774184073) (lf 141303419248833) (lf 84122774184073) (lf 84122774184073)) (node (lf 62125695672361) (lf 16107217008) (lf 62125695672361) (lf 62125695672361)) (lf 954875284410613892) (lf 123710025113761)) (node (node (lf 6375858207) (lf 3162407) (lf 6375858207) (lf 6375858207)) (node (lf 855785096552431766) (lf 14630920282) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738501) (lf 66528037642341))) (node (node (node (lf 79790579942186610048679940) (lf 132507192090799) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 3178841) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115557187757) (lf 12482838586) (lf 106115557187757) (lf 106115557187757)) (lf 6510272585)) (node (node (lf 29139004465171) (lf 140754200363192) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288703019) (lf 3391869) (lf 3288703019) (lf 3288703019)) (node (lf 11806208975238779568176) (lf 15705309280) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 123709890928797)) (node (node (lf 50031738707987) (lf 3416479) (lf 50031738707987) (lf 50031738707987)) (node (lf 132504104607913) (lf 12214919222) (lf 132504104607913) (lf 132504104607913)) (lf 126457663250566) (lf 1876069)) (node (node (lf 53330676293657) (lf 3244337) (lf 53330676293657) (lf 53330676293657)) (node (lf 66524279119913) (lf 17046839422) (lf 66524279119913) (lf 66524279119913)) (lf 14027448519) (lf 136905372803301))) (node (node (node (lf 1417373) (lf 62129856946281) (lf 1417373) (lf 1417373)) (node (lf 1384489) (lf 3514795) (lf 1384489) (lf 1384489)) (node (lf 9298023808194401697964) (lf 123158187999296) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 12691900401952093700120)) (node (node (lf 117110136348821) (lf 1153060608667254972) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906250925) (lf 1187845) (lf 15906250925) (lf 15906250925)) (node (lf 9445602264933595545776) (lf 16108044400) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 69825364451415)) (node (node (lf 2214830107) (lf 3162383) (lf 2214830107) (lf 2214830107)) (node (lf 33538930286629) (lf 15301927012) (lf 33538930286629) (lf 33538930286629)) (lf 1486237360290627659) (lf 129757943210148)) (node (node (lf 2617548835) (lf 3359035) (lf 2617548835) (lf 2617548835)) (node (lf 136901614297241) (lf 138548666662936) (lf 136901614297241) (lf 136901614297241)) (lf 101553901283135817486237712) (lf 130857655943338)))) (node (node (node (node (lf 1597573) (lf 139104127639725) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 3195205) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11584825526706189451290) (lf 105565196386356) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 51132995625029)) (node (node (lf 1433759) (lf 141303419347153) (lf 1433759) (lf 1433759)) (node (lf 128104984289445) (lf 3309933) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823216672799) (lf 119860995244116) (lf 69823216672799) (lf 69823216672799)) (lf 1810525)) (node (node (lf 819742003801809030) (lf 141304358904033) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11745452199) (lf 1089622) (lf 11745452199) (lf 11745452199)) (lf 55530505150531) (lf 6510338141)) (node (node (lf 14832607389) (lf 3293467) (lf 14832607389) (lf 14832607389)) (node (lf 31339772698647) (lf 12215001142) (lf 31339772698647) (lf 31339772698647)) (lf 7315529805) (lf 1071984270166769830))) (node (node (node (lf 1613957) (lf 62129856897103) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 3211601) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723570860077) (lf 116560447045686) (lf 68723570860077) (lf 68723570860077)) (lf 5839151127)) (node (node (lf 3422724115) (lf 2040039) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 3539315) (lf 129204227498147) (lf 129204227498147)) (node (lf 140200551866527) (lf 16912449622) (lf 140200551866527) (lf 140200551866527)) (lf 105181121531399715324264476)) (node (node (lf 6789122479188201341064) (lf 9482770506746634698944) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 91882494582086001678942224) (lf 16912523388) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1026937276964839556) (lf 1153045214564942032)) (node (node (lf 14966595743) (lf 3375401) (lf 14966595743) (lf 14966595743)) (node (lf 31339772813337) (lf 15302008932) (lf 31339772813337) (lf 31339772813337)) (lf 1695823) (lf 66527500738601))) (node (node (node (lf 237585) (lf 140203907735759) (lf 237585) (lf 237585)) (node (lf 127004935774371) (lf 3359067) (lf 127004935774371) (lf 127004935774371)) (node (lf 103916399665309) (lf 123157785346106) (lf 103916399665309) (lf 103916399665309)) (lf 5839069209)) (node (node (lf 46732801187861) (lf 208915598770236) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703013) (lf 3506557) (lf 3288703013) (lf 3288703013)) (node (lf 11806208974138999439392) (lf 139653010145376) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 139103053717661)) (node (node (lf 102815008792731) (lf 3547567) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855301943827497287824) (lf 12886007872) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 5436416071) (lf 59930430971941)) (node (node (lf 123705863954589) (lf 3391797) (lf 123705863954589) (lf 123705863954589)) (node (lf 66524816023577) (lf 102264782405656) (lf 66524816023577) (lf 66524816023577)) (lf 14966972619) (lf 1117024664621465828))) (node (node (node (lf 253969) (lf 62129722695761) (lf 253969) (lf 253969)) (node (lf 31339370061861) (lf 3260771) (lf 31339370061861) (lf 31339370061861)) (node (lf 9298023808193998979228) (lf 131954281152576) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 52233044189211)) (node (node (lf 7822230220957683957892) (lf 210015244632126) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8707709976289488486564) (lf 10201636888) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9445602263833815416992) (lf 136355548954736) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 69825364418639)) (node (node (lf 2214830101) (lf 3293455) (lf 2214830101) (lf 2214830101)) (node (lf 11363464596172608782356) (lf 1917063) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410282221763) (lf 1892455)) (node (node (lf 3422871587) (lf 3522875) (lf 3422871587) (lf 3422871587)) (node (lf 101716973658265) (lf 102265856147496) (lf 101716973658265) (lf 101716973658265)) (lf 132506252353741) (lf 62129722662957)))) (node (node (node (node (lf 1335443) (lf 139104396091597) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 3227975) (lf 99517145063587) (lf 99517145063587)) (node (lf 105015911211163) (lf 119858847760436) (lf 105015911211163) (lf 105015911211163)) (lf 6241820693)) (node (node (lf 1187857) (lf 132506789224625) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123428) (lf 3342703) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691405487) (lf 15705210964) (lf 106115691405487) (lf 106115691405487)) (lf 53332555816989)) (node (node (lf 13745439023113) (lf 141304224751841) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040452263) (lf 15033475168) (lf 16040452263) (lf 16040452263)) (lf 55531042086981) (lf 6510321745)) (node (node (lf 2214846487) (lf 3244321) (lf 2214846487) (lf 2214846487)) (node (lf 11437233557518980268054) (lf 12886089792) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 100344827939109294114947140) (lf 57731273498697))) (node (node (node (lf 319495) (lf 69826438291535) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 3424597) (lf 56627600613411) (lf 56627600613411)) (node (lf 68723839311925) (lf 125356540198966) (lf 68723839311925) (lf 68723839311925)) (lf 52232641470535)) (node (node (lf 5570256915) (lf 1892535) (lf 5570256915) (lf 5570256915)) (node (lf 129205167055019) (lf 3424633) (lf 129205167055019) (lf 129205167055019)) (node (lf 9371810785588751483038) (lf 126458467762266) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 123709890977949)) (node (node (lf 828750302635278472) (lf 3195139) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751783085) (lf 1105937) (lf 106114751783085) (lf 106114751783085)) (lf 56630151028807) (lf 1153045214564843680)) (node (node (lf 12819095703) (lf 3522857) (lf 12819095703) (lf 12819095703)) (node (lf 66524816023607) (lf 1917073) (lf 66524816023607) (lf 66524816023607)) (lf 7449747535) (lf 62129453998121))) (node (node (node (lf 630813) (lf 140203773485263) (lf 630813) (lf 630813)) (node (lf 127005338427555) (lf 3178845) (lf 127005338427555) (lf 127005338427555)) (node (lf 106115557138605) (lf 131953878499386) (lf 106115557138605) (lf 106115557138605)) (lf 6510256153)) (node (node (lf 99516071190675) (lf 141304224653533) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315234853) (lf 3408255) (lf 7315234853) (lf 7315234853)) (node (lf 141300197744825) (lf 136354743648356) (lf 141300197744825) (lf 141300197744825)) (lf 9298167940976408625308)) (node (node (lf 120409073885339) (lf 3227913) (lf 120409073885339) (lf 120409073885339)) (node (lf 3557187603) (lf 14228185172) (lf 3557187603) (lf 3557187603)) (lf 4899512329) (lf 13134550210374361710628)) (node (node (lf 106113677893785) (lf 3522869) (lf 106113677893785) (lf 106113677893785)) (node (lf 101717107974313) (lf 10201251864) (lf 101717107974313) (lf 101717107974313)) (lf 8781650092566125297862) (lf 1117024664621449384))) (node (node (node (lf 385031) (lf 13577312605488510795824) (lf 385031) (lf 385031)) (node (lf 89462576903014139050622984) (lf 3391845) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 69823350956091) (lf 14227767368) (lf 69823350956091) (lf 69823350956091)) (lf 12765570287955624935450)) (node (node (lf 30238650343447) (lf 1720444884026638398) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228259887) (lf 12080685108) (lf 4228259887) (lf 4228259887)) (node (lf 5570601027) (lf 139654620758136) (lf 5570601027) (lf 5570601027)) (lf 140202833862875)) (node (node (lf 6241361941) (lf 3522835) (lf 6241361941) (lf 6241361941)) (node (lf 103916265447589) (lf 16644104312) (lf 103916265447589) (lf 103916265447589)) (lf 129206509461699) (lf 61029808365639)) (node (node (lf 11208532131) (lf 3162431) (lf 11208532131) (lf 11208532131)) (node (lf 136902151184553) (lf 11274993704) (lf 136902151184553) (lf 136902151184553)) (lf 5839167571) (lf 68726792429613))))) (node (node (node (node (node (lf 548871) (lf 139104396091627) (lf 548871) (lf 548871)) (node (lf 29139809902627) (lf 3408193) (lf 29139809902627) (lf 29139809902627)) (node (lf 9150449853405433594008) (lf 15704850472) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 5839151171)) (node (node (lf 9961593105864873607174) (lf 132507192107217) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678565896) (lf 3408231) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 69823350956063) (lf 15435874376) (lf 69823350956063) (lf 69823350956063)) (lf 121510733373595)) (node (node (lf 84023517438318590189256710) (lf 140203773386943) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228243495) (lf 12885426181) (lf 4228243495) (lf 4228243495)) (lf 97322144410151951708749891) (lf 140202699612319)) (node (node (lf 12684861595) (lf 3211543) (lf 12684861595) (lf 12684861595)) (node (lf 101167217803412) (lf 10200743953) (lf 101167217803412) (lf 101167217803412)) (lf 1679437) (lf 13208364209916567371814))) (node (node (node (lf 73733) (lf 9298240007368016167084) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 3162443) (lf 99517413531813) (lf 99517413531813)) (node (lf 104466155389082) (lf 131953475846196) (lf 104466155389082) (lf 104466155389082)) (lf 14765695172)) (node (node (lf 1187977) (lf 9445818464106941382832) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 3482023) (lf 1400875) (lf 1400875)) (node (lf 140200686117047) (lf 14630469718) (lf 140200686117047) (lf 140200686117047)) (lf 68725987057749)) (node (node (lf 1677893641) (lf 141303956250849) (lf 1677893641) (lf 1677893641)) (node (lf 62125695688745) (lf 1916933) (lf 62125695688745) (lf 62125695688745)) (lf 125907840311491) (lf 141302345490653)) (node (node (lf 6375596059) (lf 3195173) (lf 6375596059) (lf 6375596059)) (node (lf 105015642742935) (lf 704529) (lf 105015642742935) (lf 105015642742935)) (lf 14027432133) (lf 66527500755017))) (node (node (node (lf 1630343) (lf 132507192090855) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 3473751) (lf 56628540137507) (lf 56628540137507)) (node (lf 95507501207548606221221916) (lf 138550679928886) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 5839167561)) (node (node (lf 84672462880915) (lf 17249018041) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944578930204834) (lf 3187075) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 35738356228145) (lf 139652607492186) (lf 35738356228145) (lf 35738356228145)) (lf 139103053766813)) (node (node (lf 50031738724379) (lf 3293443) (lf 50031738724379) (lf 50031738724379)) (node (lf 106114751766697) (lf 12080021511) (lf 106114751766697) (lf 106114751766697)) (lf 98531217785703672605851654) (lf 6913024067)) (node (node (lf 35736342749209) (lf 3309867) (lf 35736342749209) (lf 35736342749209)) (node (lf 35737953542169) (lf 16912449553) (lf 35737953542169) (lf 35737953542169)) (lf 7449862223) (lf 136905372803303))) (node (node (node (lf 1679505) (lf 9372026984762097385646) (lf 1679505) (lf 1679505)) (node (lf 8486322021408760414342) (lf 3342687) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139100905971885) (lf 116561118134336) (lf 139100905971885) (lf 139100905971885)) (lf 6510157849)) (node (node (lf 99516339658901) (lf 140754468831420) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218155) (lf 57349) (lf 15906218155) (lf 15906218155)) (node (lf 106115557105825) (lf 136354877866086) (lf 106115557105825) (lf 106115557105825)) (lf 69825498701903)) (node (node (lf 837756402579759250) (lf 3260685) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3959840787) (lf 15033171975) (lf 3959840787) (lf 3959840787)) (lf 50032947060803) (lf 128108474179749)) (node (node (lf 8264866511433774596240) (lf 3522871) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 136902151184567) (lf 15704719384) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192781) (lf 130857723322538)))) (node (node (node (node (lf 9518817198302440767492) (lf 130307900350669) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 3391811) (lf 55528357437477) (lf 55528357437477)) (node (lf 94902964506261946789871642) (lf 139649252048936) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 102157552558725185994768402)) (node (node (lf 1302663) (lf 141303419363537) (lf 1302663) (lf 1302663)) (node (lf 128105521160359) (lf 3539303) (lf 128105521160359) (lf 128105521160359)) (node (lf 69823216705583) (lf 16912449608) (lf 69823216705583) (lf 69823216705583)) (lf 999920078253801626)) (node (node (lf 100615985488019) (lf 141304359002337) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702695) (lf 14227767301) (lf 11879702695) (lf 11879702695)) (lf 111063963566275) (lf 1144037465621381278)) (node (node (lf 14832378013) (lf 3195163) (lf 14832378013) (lf 14832378013)) (node (lf 31339772796951) (lf 12080021521) (lf 31339772796951) (lf 31339772796951)) (lf 7315497035) (lf 131407277777063))) (node (node (node (lf 1122437) (lf 9298240007367613317292) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 3359055) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 33539064504365) (lf 102266795671606) (lf 33539064504365) (lf 33539064504365)) (lf 120960574849172)) (node (node (lf 1204243) (lf 679987) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 3424627) (lf 102816082665643) (lf 102816082665643)) (node (lf 105015911309471) (lf 1917014) (lf 105015911309471) (lf 105015911309471)) (lf 68725718556749)) (node (node (lf 88520954929289) (lf 9482770506747171700960) (lf 88520954929289) (lf 88520954929289)) (node (lf 62126769446957) (lf 16643981317) (lf 62126769446957) (lf 62126769446957)) (lf 1026932878448541828) (lf 141302345490593)) (node (node (lf 10805829787) (lf 3211559) (lf 10805829787) (lf 10805829787)) (node (lf 1515577) (lf 15033171985) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 62129454227529))) (node (node (node (lf 79791760533807327459983364) (lf 140203907735783) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 3211609) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115557187741) (lf 116560715481146) (lf 106115557187741) (lf 106115557187741)) (lf 8120967255)) (node (node (lf 46732801122323) (lf 2072701) (lf 46732801122323) (lf 46732801122323)) (node (lf 3020251173) (lf 3416479) (lf 3020251173) (lf 3020251173)) (node (lf 11806208975238779568160) (lf 131956428636256) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 139103322218701)) (node (node (lf 10404224882845128286226) (lf 3449251) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 7084346957107568115856) (lf 12482723847) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 44535120453701) (lf 59930430972003)) (node (node (lf 87045020344130017658339344) (lf 3260721) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 66524279119897) (lf 92369177608216) (lf 66524279119897) (lf 66524279119897)) (lf 14966989007) (lf 132506789388457))) (node (node (node (lf 1679517) (lf 62129856946257) (lf 1679517) (lf 1679517)) (node (lf 26940786663461) (lf 3162467) (lf 26940786663461) (lf 26940786663461)) (node (lf 9298023808194401697948) (lf 125357211287616) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 12691900407449786056728)) (node (node (lf 6641530511650192507012) (lf 2089087) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12684992677) (lf 1089553) (lf 12684992677) (lf 12684992677)) (node (lf 9445602264933595545760) (lf 16644915320) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 52232909938719)) (node (node (lf 1946378261) (lf 3211535) (lf 1946378261) (lf 1946378261)) (node (lf 33538930286613) (lf 15435874311) (lf 33538930286613) (lf 33538930286613)) (lf 113813212455107) (lf 127558718357668)) (node (node (lf 2885984291) (lf 3391803) (lf 2885984291) (lf 2885984291)) (node (lf 106115288703145) (lf 139648178307096) (lf 106115288703145) (lf 106115288703145)) (lf 123709085573325) (lf 1941613)))) (node (node (node (node (lf 1204359) (lf 139104396091621) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 3227973) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11584834533905444192282) (lf 12080185396) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 51132995624981)) (node (node (lf 1695903) (lf 132507057660081) (lf 1695903) (lf 1695903)) (node (lf 128105521160357) (lf 3342701) (lf 128105521160357) (lf 128105521160357)) (node (lf 96111964126363120197550110) (lf 123159530176596) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 53332555817045)) (node (node (lf 819742003734659206) (lf 141304358904001) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819226795) (lf 14630469637) (lf 12819226795) (lf 12819226795)) (lf 55531042021443) (lf 53332690051153)) (node (node (lf 8117414157133615939732) (lf 3490077) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638307581975) (lf 12482723857) (lf 34638307581975) (lf 34638307581975)) (lf 6241755205) (lf 1908841))) (node (node (node (lf 1105927) (lf 62129856897071) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 3342673) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 68723570860061) (lf 12214517814) (lf 68723570860061) (lf 68723570860061)) (lf 6376054855)) (node (node (lf 5570207763) (lf 2039991) (lf 5570207763) (lf 5570207763)) (node (lf 129205167038635) (lf 3252619) (lf 129205167038635) (lf 129205167038635)) (node (lf 7084410014100092207262) (lf 17046683734) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 123709890978005)) (node (node (lf 720660063086346376) (lf 9482770504547611443392) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 91882494649641645491191824) (lf 17046683653) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 43435608825923) (lf 1013431976714698912)) (node (node (lf 10671579287) (lf 3408169) (lf 10671579287) (lf 10671579287)) (node (lf 66524279136309) (lf 15435874321) (lf 66524279136309) (lf 66524279136309)) (lf 5436465227) (lf 57731139051561))) (node (node (node (lf 368657) (lf 140203907735727) (lf 368657) (lf 368657)) (node (lf 100617059377319) (lf 3391835) (lf 100617059377319) (lf 100617059377319)) (node (lf 139100906021045) (lf 125356808634426) (lf 139100906021045) (lf 139100906021045)) (lf 8120885273)) (node (node (lf 83417800140907063963435012) (lf 208915598639164) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094042157) (lf 3539325) (lf 4094042157) (lf 4094042157)) (node (lf 106115691421881) (lf 126459138850916) (lf 106115691421881) (lf 106115691421881)) (lf 8265136760400524181660)) (node (node (lf 120407194837147) (lf 3383707) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691421747) (lf 589831) (lf 3691421747) (lf 3691421747)) (lf 44535120453641) (lf 59930162274341)) (node (node (lf 106113677910169) (lf 3424565) (lf 106113677910169) (lf 106113677910169)) (node (lf 66524279021593) (lf 105563317338136) (lf 66524279021593) (lf 66524279021593)) (lf 16040714443) (lf 1080992019110461608))) (node (node (node (lf 385041) (lf 62129722499121) (lf 385041) (lf 385041)) (node (lf 57727649128485) (lf 3309923) (lf 57727649128485) (lf 57727649128485)) (node (lf 1564735) (lf 136352327729216) (lf 1564735) (lf 1564735)) (lf 51133398278171)) (node (node (lf 1237015) (lf 210015244501054) (lf 1237015) (lf 1237015)) (node (lf 1433647) (lf 11274616837) (lf 1433647) (lf 1433647)) (node (lf 1597507) (lf 138554572243056) (lf 1597507) (lf 1597507)) (lf 69825364418591)) (node (node (lf 4093911069) (lf 3326223) (lf 4093911069) (lf 4093911069)) (node (lf 11363446580124630417428) (lf 16107044871) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206375243971) (lf 61029942616163)) (node (node (lf 6644097059) (lf 3178813) (lf 6644097059) (lf 6644097059)) (node (lf 136901614280873) (lf 105564391079976) (lf 136901614280873) (lf 136901614280873)) (lf 1008921229322190992) (lf 68727060930637)))) (node (node (node (node (lf 1597587) (lf 139104396091565) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 3342663) (lf 125905424130211) (lf 125905424130211)) (node (lf 104466222637226) (lf 123157382692916) (lf 104466222637226) (lf 104466222637226)) (lf 5704818709)) (node (node (lf 139273) (lf 9445818464107210014928) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 3375473) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691405471) (lf 131955623329876) (lf 106115691405471) (lf 106115691405471)) (lf 68725718605909)) (node (node (lf 1677910037) (lf 141304224751809) (lf 1677910037) (lf 1677910037)) (node (lf 16040583343) (lf 15301640197) (lf 16040583343) (lf 16040583343)) (lf 97926090784102505085681668) (lf 6510321697)) (node (node (lf 4228128799) (lf 3277089) (lf 4228128799) (lf 4228128799)) (node (lf 11437260579666835849238) (lf 589841) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432139) (lf 57731273498665))) (node (node (node (lf 581639) (lf 69826438291503) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 3490133) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723839311917) (lf 126456051843126) (lf 68723839311917) (lf 68723839311917)) (lf 52232641470487)) (node (node (lf 82814444134824463330082835) (lf 139654621610166) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167022243) (lf 3449251) (lf 129205167022243) (lf 129205167022243)) (node (lf 9371810785588483047582) (lf 15705260122) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 121510733455565)) (node (node (lf 828750302635262088) (lf 3219847) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 132503030849709) (lf 10200743943) (lf 132503030849709) (lf 132503030849709)) (lf 56630687899719) (lf 1153045214430625952)) (node (node (lf 14966579351) (lf 3162411) (lf 14966579351) (lf 14966579351)) (node (lf 31339772715033) (lf 16107044881) (lf 31339772715033) (lf 31339772715033)) (lf 6375989323) (lf 66527500509225))) (node (node (node (lf 630829) (lf 140203773485231) (lf 630829) (lf 630829)) (node (lf 127005875298467) (lf 3277149) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115557138589) (lf 136351925076026) (lf 106115557138589) (lf 106115557138589)) (lf 8120868937)) (node (node (lf 117108257235091) (lf 141304224653501) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315365933) (lf 3441023) (lf 7315365933) (lf 7315365933)) (node (lf 106115691323553) (lf 138553766936676) (lf 106115691323553) (lf 106115691323553)) (lf 1826911)) (node (node (lf 102815008776339) (lf 3293449) (lf 102815008776339) (lf 102815008776339)) (node (lf 3959873587) (lf 704519) (lf 3959873587) (lf 3959873587)) (lf 5436416009) (lf 13134568224772871192612)) (node (node (lf 123705863938201) (lf 3359031) (lf 123705863938201) (lf 123705863938201)) (node (lf 101717107974297) (lf 119856968712216) (lf 101717107974297) (lf 101717107974297)) (lf 1712209) (lf 131407546245323))) (node (node (node (lf 647175) (lf 13577312605488242360368) (lf 647175) (lf 647175)) (node (lf 89464347826477860678582308) (lf 3424613) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 35738356211759) (lf 704584) (lf 35738356211759) (lf 35738356211759)) (lf 12765561280206010400794)) (node (node (lf 47832447000599) (lf 17249067231) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449485359) (lf 12214255621) (lf 7449485359) (lf 7449485359)) (node (lf 6644342851) (lf 139654889193596) (lf 6644342851) (lf 6644342851)) (lf 123710025195679)) (node (node (lf 6241624093) (lf 3178773) (lf 6241624093) (lf 6241624093)) (node (lf 103916265447573) (lf 16912449543) (lf 103916265447573) (lf 103916265447573)) (lf 129207314800843) (lf 61029808365607)) (node (node (lf 11476967587) (lf 3211583) (lf 11476967587) (lf 11476967587)) (node (lf 136902151184537) (lf 119858042454056) (lf 136902151184537) (lf 136902151184537)) (lf 6107603027) (lf 13429734148748914294828))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x17d471c4dcd88ca3732748c5ab0b4e1daa746ce8d1d1f1b3c41088e49d1b37bc47288e70da23732745cd890b053a262d880730da220b2743c5ad0a593a163d5879f19093a0e2d685329ce739cc740ce8117f21ec46424e818f7a1ebc6014e739ce6336a73cce751042208c73c4e7f8f2e00cc01a8b0d0f6e39f63b78b209cf739d440f881d1cf335ac0398e7788ca23a273ac8e511ce118c6b54e7399161edc6044e6b9cce321c3db8c049ccf1e743cf8bf89ad71b1c6b54e4f9582230a4eec9dd1c9e230a732c34d09d9398e189889e9cc309441504a25954e2892715c48d1c592bb617780729503120c47a4951965e254457683af1cc61e5c45b88b515fe2c4c59183951c562bec1d98af70fa22a0458f4e2b962638ac7308af29cc70ebc4664aed92a22cbc57688b715fe2c4c1d88e669bfb234c6f0cdc515952bb64a883af1c562bcc57d8aed1b9f2c3c6cfcd9f16252a0658587410a7e36dc72d878893ab20cc6e74951965e37f47318afb1c562bcc01580291bc222dc45a8aff16460d5c1bb89d513b225344a889b7150223343cb8db7163e1f445858e6b15ed37861f683ff08022bfc5838af7116a22cc5918b370486120c6f04dfd965e398c57d8b131cca2c6c495891d124e244c5838b3316562cdc6fe84831cd139c64ab8ad91c5939be3728e6d890623da735c02b004e090c3d58282948b2afc5224a4195b62902733cb071256399a734c8b715fd399e58d8e658c9a2c2a731cb131c562bcc1fc8e6195da397e5878d9f8c8e2c2a576caed004a03ac6cf838505de0e1a72ec331050d396e6d08a7a9cb31e5c3e387cd1caf2c8c6db8b1e9cab021c24b8a0192e62a645004e538a7e1e12728c22b0f9e20143b64e1f8b76387a6ecc3ef1bb1393e4aa8ac49c9b112c1c14e4b87de0d34275497794ce252e043894b12ed392621984129c8f0d5c1bb4e2b9c562c4a722c45711d5390e40c80729c83118447449bd92aa26f271fc83d11e526e655f89b89c7b38dc46b4e3b93a60dda6dbc02d005636da71cc8191151386640e8e189c6f34cc4eb4e35906638ce3a087849c631d043c44e2f8e8220cc3cc87869c5b1b9447b4e2b8caa2c2a714ca7d136d389e4798dc514d1389618d809a9c47386c5034e218c462c3a70fc5bd11e538764fb84489c372b3c4ea4e139c2623ca53ecacf14f9386640f80729c2f35344da4e159a5a20cc6e449df93be2b6c502494f929e2af2709cdc71a592636563898c9c232af455f8a089c1f1b7c7004e0d838212fa705c8f70b8e23d24b7c08702a225bc4c7cac9131d38263f887991b31381e70089d29c0b371c47b4e03907223ca700c95715b223da6ffc34d09e537f60158029087a0dec4e989d513ae255c4a6894f15b2281c56888f5099a21c446a4dfb90aa37e62f988a49bef2b0454587869beb14ac0394df3885a235a4ddc951137537c645889d315b62aaa6f7c82300e537b636f88f29bd71b4c4724de991ae379e55d8de5959e2b326f1cdc513a53786015802906ae0ddc1cc8ddf9a9a274a6eec4a11a85376e37188f69b6b36d44dd4dd9869a13d26ebc42b0821375635b868c9ba70ddc6e8c95513b9373e4ab8ad911e937362318072947f2aec56789d506ed254e4a98a3e94772b3c51d4dcb9af227626e4c8f51b8f2ae46e2cadb15b1370e3f88b1e9b83368455c4dbf957a2afc5514dbd928a05426ddc69b11ad36e629e87849b6f1d043ae4db5954e2b026d9c93b137e0aaa4d8cab7136136c620889ed92ae27b26d7c3591b5b00ac01483769b5720344734a1d956e28726c2c08712de24fc4e082aa938b36144ea4945932625144e282aa9b5311844734da7953227126d2c35908660dca6d1c3570766090c1bb878913a6368656d8a849b3f18ac3168385032a36762d680729b37146c3ae4d998e821d6a6cbc45d00e536262d18d889b2b0d5c56c8adf12ae253c4e98a0513c60dd4267811b0735364e3b7876d0b5e206c0394d918ede1db42d7852c9b1f0afc3f64d8d8b4a0b9c0394d8b95b626d26c4c5a511c9361e53e8d85959e2aea6c1c103020234ea6c0c9e515172a9c5454d7f840a1dc26bec42103821a326bdc1650d1935e64a88a809aef03fc1cd4d7584860e626b9c94d13aa0dd26b8c93d001d35be64b8647190535b63b8876b0fa208ba6b5c6c500e535a625984269acf116c6a44d658fce1fb417985a500e5358e288862c9ac30c6c1014d5f90be1f9a6aec96f1ab701844b1c93f12c5356649d80cf1aaf24e40074d558b021faa6a9c00f00c224e456389609aa30e646a7cab91a9b2b6c4ef4d4b8f5a1d6a6a4c815102601ca6a3c57f1a8b1c143454d43889610826a0c48d11e934fe3f88d3d887a235269dc247049234e60078087127a2b244b74d3792de021a69ac8d31a67253c5684d31916234ac5558adb157134be28587e49a5b1e844614d2b8f5a230a694c0e50c59349e10e83869a4b03ac3164d2398461e846134d21879230c268fcc311a3b0f4c5f94d1b99361e8464f4d199a2a32a468bc66518fd34563278d138ca6320a688cc330ca630da687cd0d18620f246084d0d876e0ef460a4d0b9a163374673879919e9342e6858cd70f42336a685c79b0f5a3392684ccab0c9e3322681cd031a0f3414649864f192d341632d86491951340e6508cb30c8a3342680c031018606140b3808900e5) (ReplayFast.packedGroup 6 0x3ed62de88809f67080420f4fb18d36234a7d7c0ff17b53eb6171841e9f57211c64e4fa9848e1d243c34a01906a20dc0438a0109313e9e15f841e9f4b08ac7264fa390661fc443d88d5064610a427641e7835e060c0f34fa183b6058c0e14f9f9f2e32827cecc930cae2f6a7cdc7f11f213c3e7878a849f33195463e4f9799263e563298c7c9f27181464a4f9190f63e3e46a8f8d9bca2a82721c427083e061c6b248279036390a412c82500e2209a7c5c75b0ec21d0c28f4f89957e2a243c34f8786be12342094f859a8223d47c1c47d18613e06037806d10513dfe36088e909771a3434582f3030e362403944b98976025425c4f7d892a3dee37b88f69ef322b474f88f49eef1e2c7baca89157e3dce56f88f49ee330046678cd518aa0cc423e84cc9edf0c641614f6d938a0dca7b5c6d50da601ca7b4c6cf0da201ca7b3c06f00e211aa7b2c79b118637043c44f63870e0e0c0c880f09ec3316c2168c729b23364401a876e9ebf0ee47aec35f08f20e62556caad11613d6e10f876c9c4b01147124f59806200d43164f578cb231927aacc4d0cb231527a9c7cd0ee53d46175846a9e9f0d641ab8c2e9b9708446e58efa9e9b2df404d4f4b916632ca7a4c74119c53d1e714828292db2b1c4b64dcb9b960dca7a2c50b0b09396e3c28e5b0eb13d0e01881911c313d0601880350c5d3cfe35d8d029e7b021c08289731532262a79dc35906e53ce612183b30f1636041cc4f3786622202798c6951be53b8e3cc875880cf3b8c5d08ba91e62019a51ecabf14793cc635b8647174929fe55f8a7e9d3f3a7c5704f298422368a791c48306ae3a741d88eda9df31d043cf8ef89e2b1fc471a8f1511a5288e55f8a229db72b444f1839a93cf28344f34e9f95161e124a6c7410fe23a7a36bc8310fcd022e54387f11299019e76c80ad0152018c033808b174a1b5c36d8f311db62f12790cdc711e53b465de88f69d7302ac05484771d723b442794eb9815602a475c4f1b8f3238d477488f68117022c3658ee397623ca45d44ad99dd223ca045c08b175a3b6405680a900c6019c34a86d90e7a3c745e28ba90c0a2f245da806500ce249c4898bc1105e2f343f886ed11a62b2c56d8a5515b219e4479856310623b8a5cccdf315e3379c4614957906223d2045ced9015a02a4031806715e21b6439e808b1e362f32045cbad1db202b4054806300ce2bc436c873d0d2a022c2148ba90dda23bc3028bc911ae2b2c56d8a550cf605045d08653178a24ac45b895681172ea476c80ad0152018c0338af10db21cf40458b9d12563c82045cba9175a1bb447786051db202b4054806300ce2bc436c873d17921a540458add159e295c33d8141173222dc7904b998986255a045c4c311de022c044806500c6023403388f711e639b423b847d10622e545cc841f084205a400e801f0586160c3f28805116e24c25decdc711852bc65d08af1178a2ef45d886cb0cbe2e925dec66517892bc67918af117793cd6570887f154b2a9c5524f31923a1cf2578c08b00ca2bc40468067101a1f9c3f285830042142c160876b1ada115c46288e69e47022c0468f311e462f1445988b510cd3c8e7918edb17493c8e3658f229e67160c3f54f319db202b40548f31178a3c8c490873c9e63205c05680ab12361f344544f2f88fa23d2796c80d17793cae456839892e325c40434a278f821daa4b0c06112c22b1c513856a94d729b45354ec9803e05947644f1b9e36244c78e8bc49e3722cc5d88f1b17893ca63268ba09db33b6478e88b317893c9e3f7876c9e4b10cc46b4f1d9e3a2ea2791cf1b17613c8678e8bc49e3f090c1ce4f1d8ca62e824a6c94d159a234a6c5c8b10506362c5554ed99db20234044870f0d6e1c4278dc66517413c6641988f2957b34ac3f88abc9e2f3ba43c54eab8e823aaa78acda115953c4e43c8f1195b23c3e56d8a9e9e1b219c3f24957972a2f340458089173a12fc7368ad912ae2b2c46b8429085a10845cc4f0b81d604fa784cde111ad3c1e4698de111e53c1655e88c29e070d5c1b94f01828219ea6b1c0c91ac53bfe07283889dfb101407584089df708446cc4ef984221d7277bc26f10f53bd63e188669de71fbc3ac4ef184861e1a777c4831cda3bb61cc8eeb95be278e55f89e29dd32b7c773cabf15113b9610883731b96366a2afc55f11013b8e3f28bbc9dc310a446b4edf84220dea76ec24306620a1276ccba51db22ea276dc64917513b663238ba09daf290455c4ed5866221ea769cddf07353b461f38b949d9f10a44754ecd9b0e1d6a765c6bb11d13b262c286929d8f11f46ed4ec5921a239a505c90d11c925564aa8a0a9d871b944794ec181fe3afe1af839a9a6734cc53f4ebd8bd221e275dc5e911013ae623b848d09e211445cc4eb78d2a18ba75ac5190eb13ace303893a9d6303fc757c47907353ab63f788ea9d57090c3c44d71801e26bc49ecac9127924fe49f85171ae135766ae80869d530d5c1cd4ea7839212042694ea581a20dd2751c42b099d3a861e4835908560dca69ac96100c12af669a8abc9d3f146c3ac4d5788ee107a49dc93b1aad3a7621e88d69d37034c1ba4e99810e21044ba8a65153523e623e88f89d2f2b1c513446f8a161684299446d88de01b42364deb92463a546e6881d1bd53a5647488e70daa3862749c8d71596255c56c8d409c73)) (q (ReplayFast.packedGroup 6 0x29da53acb2514e929ce5908a7294e32be45384a6f960a29ba536cb1914d929965778a64808300bc020403795d600da501c025140502ae0198fb681370c340554053805e014a028c02f00a1009e04f8026809b027c02640278072009a026c0390099006e00d809a8033006404d4017802e026a011cb7900452ade5b08022956b2d740114ab396aa008a558cb4d00452abe5c08022955b2da40114aab96fa008a553cb8500452a665ba802295272d640114a799692008a53bcb41004529d65b8802294e72db40114a71968a008a537cb51004529b65b2802294cb2cf401140918122008a047c08f004501160228022808301040114037806e008a501cae90045024e04980228087010c011406194060182007ca03001d021e5328086928f29944a34a5394ca294a4d0ca651341257e532895e932b29944ca49979532265a4b3ca9912cd252654c894892872a644a149cf9532273a4becab712f9183e55b860e92832adc4a049a9956e26a24c4cab71311260e55b898292bb2adc4ae474b95921d2a52dcac9152528a65648a2893832b244e049a79592269a4c0cac91301283e5638a0e93fb2b1c4fe49bf958e26fa4d6cac7135928be55f8a2e94af2b3c556459d959e16724bacacf12e929565678a5693df2b3c4f74a2d95b628b24bccadb12f107ee56d81fa941b2b6c52a40bf941a02fa4faca0d13e90606536818092e729b44b94a4994da296a51cca6d1491172655385c88a0f2a9c28348b1956a22c2518cab3116128be55788b0945b2aac4584a11956222c23a5ca710e95283e537874a934729e43a5499794ea1d2a4beca730e9525ee53b874a8c1f28e430745c9946217224bcca2f0b911676516859c8a0f28442834975941e141a0fdc9a303f506064cb8180817f25f405f497392f602fa4b5c979017d021e4ba808692cf25cc043406192d601824b2c96500c125264b38060801f25240074947928e003a4a1c943001d25064a0800e9ecb1e843d38c8a9e2b1e6478a4d95876a3652500c83314013b963db8ee49cb71d0472d4d838076360a69dc03d1a7525363d1894c9cf7248c73d4939805624e277dc7411ec917ae3cf8efa820f00ec083433781460cda19ac0a306690ce60518338839f02840e741d18142074206cc02901b10cce0518332843300ac10c42158056085210bc02b042d041601d8104849b00f4126424b807a092a127c03d049d151601f85448a8f00fc2a34521805a148228fc02d0a3d148e0168522809f02942f54027804e013a026c027009917b605285ec81af00a406b4fb785c63eda7d2c91f1f750d4e1f98e4c815702ac1a94e8787de3e92741c0351d0d152601a8e82808f011c2a4454b808e152a2a6c0470a9914c601a853080a7010402945fb815a17ea2fbc0ad0bed17e605685f881df00c407740f3806203ca078c03101e103d601880f486a302ac1a8434f81560d3a1aac0ab06a9079605481e480a3010402841118086044208ac0430229044e021811284d301141344263808a098a08bc043022d14b601a852c846f00cc11b41e9815207a2133c04504cd09ae022826a84cb01141324533806a14ca297c0350a5d14d601a8534846b00cc11a4231806608c2119c033046508be019822e83cf02a40f34fb980623ee27a2c5a11e8911be01a846e92731d043a38749001e085c49c8ac71349405e4568361042a1d6a1a9c2e106a54056407876ca02707341e384ce9f3f065436e807108e92a167cf83fd150a40464948a898fa62332542d00d192e24ac45a8c9b150a12846528c9f1066324c1fe847711ea2b7c55f8a8918fa23343d1853f0fa238d464c500f8fa22332806cc932017193463e500983c61cfa803cf1111e9401640388e6a007077427a50018bb6173c4534fff914217444544ffd8a9e21e27fac57f10b21f927e6ce2d19253eae3728c929d230ed46bb4a8598fa3a4464d8fcd150a22d465087b91f553a465428797174a2c443d187a70f3a327c6508c99069a0ff449484ed089e113403988271d2222a27d5cfab193d3f365428797174a2c447e68c7d1fea326c45a8ca10f721ecc64f8c99069a2284413844f09e207846814ff5950a1e5c5d28b110f461e9c3ce8c9f194232641a688a107fa209c22784ec9f9b2a147fa8ca118fa1ee47e64ffb86e6275e55f89d69ff31bb464a4ff784521db27faca851252327c63e87a3116a326a7f9c18309dd3fc615783209fdf06ec2104fed8c0a324a7f5c5f50e753fa6404880b00e53f9e6a488e69fcb0adc20f496d92da021a7f1c5730fc93f8617382c29fbf16b43b84fcd993e24b47e64fdd8d5a3f6e22288d69fb30c2c18483989faf12547eac6e911ed0346068844506e92a165428f9e9fa705f41ba496980c229944b44fd1929e230a7e7c7ef0ee13f363328c969f971a6c64a4fc987fa23327e2c8a10b56229a542c3fd1f922a144664fa38bd23c4c7614acd836a13ca542cb11174a0ff47e48fc51946324c63e87d10f961f4c64c8c9b193e14fc4598ca51c6a2a1c5428acf15b62b3454f8fa29f93324c63e892b1f8f193464b4fc588a2239c47484ed09de0bb42d8818f00e53e3e7c788789f871d0464c493d927a003a7e0c6571925258e199806112c6272a50bcab7142d3efe17e82fb07313ef6214841e942b2b2450a4fbb88a2239a7dcc0c3030a03d27dbc1ff0469) (ReplayFast.packedGroup 6 0x2b7c57289d713c625548618c6908fa10ac1e284cd1e7609bc87450f1891a35d2877c64d0ca232041ac86110c0a3edc632847d085638b456f8add15ca275c51789ef12aa104420981f9028e053487788cd075e13341ba82f9059a4372877c7cd19162fe4876c331078a1332875c3ff119943a61cc90e7916e30da861cba9162a430a872c3b31ae9438e56f8add15ca275c4f7895521c30dd42099013099e05b4059819b21bf054406c89831321434e246839aa1a32b744794fb799122c345d090a49a1343447db8d0919fa3354865c64f196d43161988eba9a133424841cd19196534565d48b1511ee11f48624d09a19641dc6848d152106434a68acd1519a1420e3278ae512aa420c4f78e1b06b21844854847d078a10ac80983750826104479d84cd028e05340f7820d064a437606c8db312fd436e0748630a1b314a428750cba1963002869c64f1985420e56e8d0991ee11f468a90a8977341dc20590831772337c6018c2119c20d646848cdd21a62b7c57289d713c6255486a8c6f08fa0f142158f3b099a09bc1cc90d7916e30f286acb211ce32ed473850d396422ed48694d099642300c5da8d0915723714869c8f708fa31bc738d0a519b12ee62059083177239c4868ccd3219f33ec863c64f196939c683b8e71162a431c65b4e719ce23eda866c491091e3572865c64f181542a68648c769a130f346844e71a15241dc738864f19f939c68658b8d15f2302c60390a520f62fdc684847d1ce22ae2865ce072196193c63b50cb8c9e43265988bc5214a33ba854d07721512ee683b8bb9162a32dc65a90c797fa2ea460d8e07218b31a4861d0a5195d2ee65dc8cc716322ffc5d68c1d198a381c63590a5197d430606c894313092ee65dc90bf99a642f63268c8e97732ee485bcc1f215f193460b50ab86be42225dcc60506b242a43268bb9181e42dc52b8add116e42aa5dccc9106b2381c45b90ab15be28bc6328bb900ce22d47ac90aea15742ac47b50a999aa2c745d890a9180142ee0a68d52a17323dc23e8bf7214a301a85bc741216b22d46024bb98e8222d47a08bb9215d42ce4c18964a157123482590ab188142c605c8680a15f42947a450ad88f231ea855cb01172a4292854ce0718da429e66690a5a12a1b5436990a39a923734473509da13a4286654865918fd427e1988b40a13b191c3228c82a1370d6452b50839a0622cc841909998aa313c3228c50a12f41fc0a75083a1063064846cc1f0c8a306a841c35920ee420c6528c99192a324c30288b5116e326c8468c34a12b239447484651a91420e8418cc90c8a32aa849c7490a8d3cf62478f3ca11f26244b85083a11e420a848c64517f9423e2ff835920ee423c65b88b5116e32b48468c36a11f0d643228cd5116a22dc6658c3b211b1d04845d0432113295c56e50879b12143c2d785ad11c942160e78949133d420e65c8645194d42063a08a569c0f11f47038b58a0ff263c69b507d945215aa83dd07b07a60f245f8507b97ee0f3460a5079a0f20f041e68c10a0f32fc41db8bf296b310ac5ac5077a0ee41e465c86ed195141e637186e5194d41de66a8cb70dc2331a83ac35f073141ce15887e8a0e3334434d8cc2a0df11e421684cca0db0afc7214d09918634243da9062a0d7179c2f18d5ca0d303b422f8384a0cf419c5f983d717a5419e1e183c1179d4196312850b0d21418e60090618cca2fe282fc3d700960a1a82ecc332086313282dccd50d36331a82ccce10f6a303a82bc82700e614ac3b8505586320c741015053857e3fa43f350519fd21f92827c0990baa1fb45a482c0a09b07343915045999a1a6c65f4f839f064112825c47d091a30c27c1c8f720863e0a824d0431881411e0dd8166811b0234044870ea08b312c7368c2ea06340c46765043891a23da820cc55189a199c5ea503f8cce3242755cce1181e33ac7558c48a07b176c43380950e1d1c360198031070d1c2638680970e1140ee049808f0e1d40e644488910fc93eee80f8fbaa06f06fc08b5035814e014a819d03317e60eec5e7503387a20ee45e950318fe23362817cb31178a01ca816c5290b0218bc3f28b490d22203c680502b9816317c6148e8d19b940a661e8b71182140965ef80ff1871407e80f8ca90cae2f82574cae9204a234a813c62d0326189a5b4ced90d7e2da2812c8d50866307c34d8c1ca0470d44176902185c21f9a80fc64f0cd22f7280ecaad2037193c55b50198a1614945c04b65803a2d9280bcf2511a61fc46104fbb99a232cc3288bea9f6f307c60d864f18513a3621987f116e238dc46a4e3580de059a6e5c74104862e1652b87890c8319041ce4b818fca2d244174b7d8ee22d160ff8b4496f31eec4614b7597a20fb46084b71842236925b6c79918092da634186c3169201ca5b2c0e516c30e1c1c282ef04612d762c085790d0614bc3134ae995d2234a5acc359078a2d56108837296a311e41dc84cc969b16042874b498fca0b9c3f64b4585c608ba5a0c35f08f20ee41218399167b277c2664b359a5e14ac2c187e495d3315434d8c5295b7083c6cc4acf86ae405a564c79f1b952b1e4928e8c957f1e6471a4023965a008a55bcb15156d2ad65888ab495672c245594ab196022ac2557cb35155d2ab658e8aac95572cc45554aa796722a9a54ccb2915312a4e5868a9294f32bf453c4a7795ea))) (q (q (ReplayFast.packedGroup 6 0x118c0338e71962a35aa4c4c9891b4f11f4634498995be275c83f82110ce626246348ae512aa10ac26784cd01420cc47388b6b102e2dda4c4cadf13ae41fc56e89ef13c6083410383590ce6239c21483750826104406780d302a226444c989891b4e041c1cd9181230f22dc618518195ca25542668325055509ce2b2835911e62b7c5728a7f13ae2554888827309221a948c08f3b06ee10a447488e700ce1fbc8bd91830c8a46166558b151cf1460e8c59186a30312444798adf06b22b744f789e3042246548c1918111d210a420981a3073622dc5ca9184a33736cc69a51818422019c363919b230239e28cdcb212333352466c518389222b744f78adf13c60d6447388e50852019c2099183231d46561088ae512aa1a946379195232f2034639519595ca25543528add13de2b7c4f1835911ce22dc2148c310826460e0d1839a84e715944798adf13ae41fc1ac8dad04e612348bf8eb9232a3cec1bb842911d2239c36391832316464a8cac211232722dc8c2519196422034594518f91ce23942318d6b231b22dc580517f916e412a13bc87904ee21f2139c6730aca23cc56f8add13de2b944aa917713ae0d648c784291e760dd410880d31eae118c232827300ce2ed479688e484e7084456f89d720fe0d646d68ae1154a09cc8c6917e84e708441028035164209cc3b8517fa2fe35ac472518f8ce615944798adf15ba27bc572895522ee275c83f83591b5a23a447380670d8e45ec139837701a6460c3cb918b231a00cc01a8e7ca31b1e5c73c90eb17c5462e3a6879f1ce639ec8c4c8b51649460e3f78adf14fe460c8c3c61f0ec109ce56f89d720fe0d646d689e30422460c13988b720ea461661e8b011cf1460e5708aa522fe460632c8b0ca2ff1fbc70c8e7916d62ecc66d917d90f621e4193906aa2f71b1c8bccb091a9231ca8bbc9d720fe0d6423e842b099a3cec1ba841308220c941958207019e36f22b2c56522eb1b945fe51739c460dd24e7cd490b3b0ad43f34565939e2fdc23e88f722e22b944aa8add13de2b7c4eb842b08fa2d0c57b8b8b0ce63cec352859d0ac9273e57c8b8d22e51a9621581c9099d16762178af9171a0d6410982cf1806104473c847d17ed159656f89d720fe2b944aa8add13de0d6423e842b1ce2133420984111e760dd404280b303de05444c88993135225044e78949042e145c19a86a50aca1fcc2f3859ca2e7428c60351718762433e45b8bf2a0ff0d6421880d506e939c6572895515ba27bc56f89d706b211f4215841308220dd426680b302a20be483f408d9772023473890cea2df06d4278516d8036005c022516b86ea05bc2095169931e2704155841522cf02cc0a85165938234da8b1c80521c545464088770a1c71f043b64e71881639c459c8bcd181e329467e86c1079a23a447284bb08520bcc4ee8ce11cf220348a8846a9ce339c487150b98fe6179c43c50a9839e1c8a738d0b91ce20f341e290a89ce342e436088e9085223947a0840b22c643244ee8e711e5a39e2738c6c11e8239c24eec2110f6a277479d51638d8223a447282f308d645860c8862aa2bf08443b0515da2b62b7a85cc6c111d210a44728f4106b2102c5c68c0b097642e456f915b20f6452e2328dcd1b1216bc348914b0c5d42e63608f41171a12ec36f90b8a2b7275c8acc37522af0324315408d9772023487e50e195ca255456e89ef15be275c1ac847d08564382046c40b011a2f347bf8ca4811b0234871cbfb1f56438a8aac30512dd454e1f384ec897723a425d88e4a1c72c445d283590ce6454c64c8e7918ce11f421583c521c623da86fc0b321bd454e5888ba51c0e319c64e90a3a12a1b1436390a2811b0d64205808d1efd45460c381910d2218bc8a7c5d51e89023636088e911ca0bcc214840b00c62ea4046846b0d1a3ae40a08e2d229b450c2094f7f8d8223a447282f31e823dfc8a4819100e63624348914b8186411a8a4c6c10c55451e3a391458e9234e28a1c9f515c945063e187cd199620cc667513f9b5633ca89ec80d19e544ee35486a51ab544e61e6911186b2444230cc8ab0c321d7289bc8331a81148627f8520a26b1804301893aa26744c487c8c30a26331bc3e18c70a25f18344a04ed188fa0f4c768512d96122e7463988e711d21b546a4512b9002018454b5129976e2dbc6ae51278422358a892c7bf1909448e3338bee9ac729f470d875d1ac60dda88ec76d223a31b2890c60b14ad447e120823d1a7144761028ea09e433c84461511b9d4209dc26651198ede1dac178822ea22f302c8768cf4a22b0cc426651139f6e3192888c42f221f08341b9510d850e0a140f6824ea20f20348838f6b11c9442e306860b029634e2884cced0bd23222883c82311ce0bbc17287710fce1fac29485d71d15441651786790cf61d1c2c485b7028e25825dccbb91a29440e6518cd32203191465a50a199aa32dc6b7c6451949345668490a1192534266b7864520152ee65dc8d091a2a43fe66990fda17a32d287dc95515c943e6821848d076643de12190a69a2b345487accd5196e193464850f399e620343b688e511ce0bbc7b54d159a2a43be60f90af1835429e77590749a2b41dc2058d151802429c636847d08560f1447b8adf15ca275c4aa8f3b1ee20814874c81721871f343b650a797622c748534d1586b241dc8778bfd1a2a) (ReplayFast.packedGroup 6 0x2b2c56a89ed1b8a29ac5ab91c70e46387c8e2497d891a19cc20591cb237225f45658dc5116e439c326905ca3a722dc61a497d8866275c79d820716e20d641ba91111b5a123c2488f251fba1aac8cc894912ca34d44c289bf12da036400580b7145e0aac20a89f515ca38fc4be51b9891a1b9487347778ce627c45688adf23723c944ec89d30e2a26ec2468e69091a472c47986730eee38fc8e8c8b7116a30fa8e7c207055547362bc85f68eef123c24889671a6e264c3bb51cb916e2d2a3bbcf250d5610cc46a8fdd09220d646ad820d05a61ff416c841502a202f4004800b145a1d2c3bb877f04fd46e656883591b5a46e28e4cc8d0c9a32ca8e3c48f09220d6421986e7238b45a469b51c38c5632828e0c665173d46f608c8fbaa37327c479286ab1fba123c248835908663cec8889199040e25a48dc8414a10746f484151bf8c9e2dea8dec64f236f193464651a79e7644448d2c2071aa5466e2948626a3330d648888375129202cc4c981508acb15948c1d18319a915961ac8063086646648d38b1b175e15940408ca90bfa1bdc8cd88f68acb15946008673236e46d45d78b1b06b210cc8dd91a511e946ee1ac8433107620fc1828ccf199610443e389f113ea275c56b8f3b16e223541028f27199146de2b28c010ce646da8cdcadf15ba28bc6f289ef1e4a235420886af0d6207e4169919aa373271c15551b796ce2c6c5d791af236b0ecc8d051b386b22b4456589d7145e27b4209841103f20aac02d820d02a246c60678378a35f0d6421991ad1c16469656f8add13ae37944f7907f22223c9420986af234a263469a51ad86b210cc4b3896d132646b479288d50d5e1ac469a8db1a2220b4c6d889d2a35b0d645688acb13ae27b48d28412a34f0d6421986a71e4a2b2c4f68dc50826104447a88f71c5a1ba42b28bfd15a219cc21991a723570ecc87351a7860a275c8d351a981aa0de28d3cf3b222225168d28207128946961ac907f06ea468e0678150a33312342b29199234322dc61d519f951628428cec7411dc94666246864521cd423645b8bd297730aac20a406388162ee40318b91185642347bf8c18a2971b0447288e9229612ea8cbcc271066308a874c8e911ce208c6b5493f811a28b43ae8365127d02363a287431279018e5dc840b00c6334c5d8808d1efe325a046ccd518022ebc5b3867308160234636847d08560f142b2919516b23cec6648205232e23d4572895521d23dc28cbd1410eda20346665195878a10ac23e835913a6386c4f68dc5140e104c20888f511ee133c0d383050b8e05b44b6894b1332299c0e8864b0df102365d88b1d21463332031c08d00c644028c7c6010c0624f2853c8330486429c47a518b84020b0279ec4911e79018e0468bb900c6460a8c2c5fd196d460e3228cb6a30331ec23c8c48a2a728b453d875aa267027c0518286a11f42546774f2d882639de0a0868c9ce30bfc184827e976b13fc52b4989929e27c2031c0630ac9238e1cd8fd9211e041a2b2c6111a0509ce21488e880c7159403183b3078a461c2b283b304e622dc5ca42738aca0ecc8c786451769018e2b282731312018c47186e523022ea45dacb15233d238e7388bb511c6019c75c88e911ee10a456f89d71e75238e2b28e710fde3cb482188e311d210a479d89d9226635e473b9095165a1ec48988b0c9cef22dc82448e38aca39c47968645162a238c47b84771cee35ac6a482ed22a64122899d18d1cf53cb63f7835915be29fc4eb91829ce3239c472842908c6019c79d8d6b13a63714821918c80c7159413989890816018c73886df0dca23c48c28f2d141244cc474842918d21c6e38d84cea26744cc3f783590d8e45e42158ac92316462470c5185881620c41ac88e711ca10a47b386c71e7611ac4e98e1b05d60b944f68a07082605048c2883123161f9c639518b899a0cc46585185914a17dc2e586929ce3102c0318565131239c47968adf11ee11f48bc86c7230a465c637518591d210a42b28f2d15be23dc23e87ef06b22b248bdc8b518e144c628d87609e5b275c79d8429085645ec4744e718816239c2148f3b13a637147964989840a08444c48bb511ce239423180671ad600d459087731ea61f0c5968833164926264c4821122621b9437491331ce1018e031806500ce11ac4745133995620346574e718422081420588e711ca1b1c235913318de39c43b65177906631c2899c8e705d610a447886e5042220c48bb8e1b140e13346558331226632c28bbc8e705d610a41068207042220c41ac867320fe0dd40678cab226632c4198883b099a281c4f784131b7a1042899c7cd114144c62058f2d916e3e0a738cc6f22621f344198c7493130844738898909224652738ce71176b46448998f2d176944ce73b8e79233139c63229180931319cc73886e70dca2622738cae512aa2b744f78adf042245dc6379197042231bc10288b722661db2139c56504e61b948c5918511ea35048ce8eb9231a39c48cfce771a9232ba8c9c3ff07ce2f4a738c8e711ca118c738518595be275c79d8429085623a4473806722f6461456f89d71e7610a447387ef085623a40338a7f22f60d648c1d18306ed462e2b28211231623d46a0919d1d72464a8cec8b71f09462e2b2821104e61b9437386e913122c545d4918a9cef1b1c73b518b9cf232aa8c0c8e711ca)) (q (ReplayFast.packedGroup 6 0x51c0a69183141a2b444f189d719aa3cec8888375040e432c67e90771e7a22dc624811f07353cf65e58b83166e03644bf8985196e24ec4a486051e3f159c33c4a1d981e480c82d8f2515a2278c4eb8cd506b210cc1ba80c921963c7c67e45898aca018c8aa85890aca018c1d983cd143a47a49079205198528762c483cd076647a42c483b323be16241d983cd0796018c2b291f3091e12441ac8cc320e22cbc5bd8bc31e4a2b445658a45141a37144798cb30c0a193451786790cf61704282814d1a6e25c479e893d143a424c3214fcb8d4e3f2a2c4c56500c616248aacc0117fe483c2468bf320c6478a2c4c56506b2018c21985891972455490a89d31ba227b46e28ad7082623dc33a8f24a42b45548c984331e7644445b88205040e332490a921799722ebc58d8b6706b210cc2058ae91e4a1fbc2cd86a312ca41dc65488f70c0a2b7c56e8a2f13de104c3b6814d0f8625043a38ccaa32732e41ac84331a064854792920713a627b48c9521595963714909d07711ed481e219835923fd46f655d8ab913de464e6e284130cea23da8aac48d187622dc832ccd122aa33448328433222233444ee8cb9091e12445d78b1b16ce102c5748f250b361a8c6ad89691a6e2a5437887ff0f7620e4790510593de47b22c4c56500c644142c4920f22ba2b2c6e28e2d194d441624691bd220a374456b8f250d364812882c589237a123c246849106b210cc6d68f3b22220dd410392070d361b8c7928ad115962b545068dc514d6464c0658667024a2d5c39180a51c3e34dc8e8893d0c1644128c9cf251596371406488cf0816423445b8f83232648528dec47d091a16241ac8433119e484c34d8f2515a2275c1ba80c91a2e46f463b8c4517d60f9490ac62b0c5a16b436c9035031e04fa68bc64f1a2d484e66192118c9e329a2c4c359086616249078b1716c62eac64a86a71e4a2b2c4f68dc5082223d447b8e0b060a1ba48d6520f8d361b8c792920d9bc223da2c4c48d1a0616248e9520b993620cc64f458988fa123c248835908661a9c7928ad115962b544eb8a0d1b8a29ac6d68f3b20fe44441ba8207019e034c90386e30bfe23cc33c8a2f0b8214142c492098ad628ac0308b3b001d162602c85890e4619140e7899916be25b2903c48d240b22dc61c520387660f3462488b719f948060d180b902a147fe1ba80c923fb3c9481fc6950c5515962b290f49e3f40fc60788b7189240d423c8c7b07fe22d409d8ceb01ee3c7a81fd03f17dd47ee3a0879f0eb947be0d29198a3db02cc20a877786060aaa2b2c5650ce6018c3bb8c0123da25bc1d983cd23d347a461d496f975e2c6c5b38359086647bc66891f915a22b2c4eb89ed1b8a0dd420988f511ee382c0b780b32376069c4b751f986b210cc79288d50b3636c48ba817302fa104c1ba89d713e147be64b8baf16360d64219899723de2b2c4f68dc50826069c47b51ef86b210cc79288d50d2a166c6d8915b22ea27c40b98412a3db123461d91ed079a47a28f6c48d187612444cb91e9916e33428bac6b31292297a4cbc99720cb2b444a79064932f325c21989dd175e2c6c1ac8f2511aa1a548ad89f1132e05f41ba91559ba22b14832c8c30f7e320a4cbc59b06b210cc3598a5d14c2297c4c6806122220b4c4e98dd1082a2b140a888c30012002c05e87a9132e28b23bbc5650ce60d6403184330eee47a45fd915522ea23dc56f8add13ae37944f78f250826104434a8141054e41846059065179e0ed486750658c56189c45a88b720ca032406f868d0d2229c48fc8378a3d70064538515595ee2e2c1ac843322d6455447b8adf15ba275c6f289ef1e760dd4792841308220b3c0f780b30d5625a44a489c7132647b40a85155a2d62d0c5c5835908661ba437391eb15a22b2c4eb89ed1b8a0dd4209841111ea02cc8aa51e986b210cc8f491ef07660f341e591f311ee2b7c56e89d713de104c2088de5054e05041ac84331e4a1a548e488b70c56189c45a906517a6032406f868d0d220de455891f98baa08143878203012a09a28fbc379016603628fac019155547ce37290e720b947be8f4867306b210cc8b591ef22bb0d642198f250d2a47ac8ae88f6a3e325a48f84ed392a236b47698afea2d70d64219916aa3e346644e391eca3df2b4456589d713da371479d911106ea104c20888f511ee081c05983050dd236f28f6c081055547ae38a8f24a3d3340c8f483b323a547a61ac8433116e30d48f4916b9fba2b4456589d713da45aa8f4cba3161e19cc1ac84331f5623dc56f8add13ae278c6f289ef07363c9420981a30d5646628f3cfdd1c6e03428f2c6e70dd20d6421991e515a22b2c4eb89ed1b8a0dd4209841111ea032c8aa51e58dce1ba41ac84331e4a23543558db11ab625a469b8a9523ca23d456f8add13ae27bc8cc8412a3cb0d642198305107610443ff89f113ae2dc26d8c3591b6142ce85980d88eef12343bb8bf320c2478e45b8c0aa3c307bc16782aa8eef12343bb91df916e477661b91db8c9a30ca8eccd3311a91dde03185650eee0f348e451d7a2ae0de28eac20d06f140b66508bc5166233748e1902d01d2037c31387e7155614ac15a8072a0bb1b946594777891a420c3bb897d916e2e4a3bbd083091e1244339835908661ddc4eb8f3b22220dd410380c912fa03443288667024a324c31586951e4a) (q (ReplayFast.packedGroup 6 0x48fe24690e6a47b0cb43fc887aa47700a40158378a4731e948e85237840e471a91ac6e51961294652286428cdb259c8498a51138228a43369101039d19b639185e90bce19b43028a2f0cf214142b5522f814a02843915221990245e63268ca696771a6c79245238e12018c494861100ca10cc8bc8adf15ba2b844eb8a231bca27bc5528f251fba235434a86ab24421fe43f8922f007e2b9c59d80070072259450b8b570a4617a43de8560a45f10cc46a87f90fde3c9435586951fba0d64917915d082218ac064837904f209d434a862b01920de4103802b24621c7443f5231854e20c441d82ab138e25a43f38bbaa45f10cc46a87f91e4a1a547ee848f091a124421983590c5603241ba8379005609d48358279227621fa835c0a520d548861ac8b2b177e18ac06491d506f2484e4b4821123272a543ff5179a08623cc49490dd227720cc8e8510180b60d640ba816d239e0de287ec64d173d437665890a98c9a322a848c0c9207d34068488bfa80cb0194352cbf90c9a2ff2032c70900c6019435291011945273e2f4883310f11a961ac891f12361a944e78f5708fa10ac1e28331099a28245038a0513ae27bc6e283751e76444420988f711ea382c0b78207034e1b8c41d8b63175647124e7c359193e330463a8d010dc617fc34b847d08562b7470389ef14aa336c2088679054e33b42b1880d0fd51a9633989cf15be2b7457289ef12aa1a949098f56928b34dc4b3913b133e42a2352c9d706b2327c63a847d08560f1435284cd1e76104c2089111064a25124e7c67306b2273c86e86e90dca31a423e842b078a0cc447a84cd1076282450389d713de44441ba8f3b08261044059816f040e36f286ec8f708fa3d5e7ab8c66939f31d423e8e2d1961019603289cf21f93a961e58ea52222356a4e7c6110e12018c48f891b139e464c56f8add15ca275c4aa90dd22f2484e23e90ed885643b286ec9ef06b231d423e842b078a133c26683751e76104c208911103960c9405990dca327464c23e9212a327018c3849179923e420e6348ec78c9a3192680ccc11d8e31d25cec47d11ed273e0318709123e273c5728955218e48c24e7c3cb1236247c4e7835911ee23d470586e30dd22d8c5d58c6b198210ac8639221107628244b389d713263a941ba80cb02a1273e48f847d2461019687e91930ce61c24308835900c6247c48d86c100ca23d456f8ae12456275c4f18aa518ea420c31580c9116e30c41d9839906ee0dd413784291d5a21ea032c6c100c61c2448f86730c220d642058831245e22dc0328adf2456275c5ce8bd718620ecc31580c901d20dd48bc8ece80cb1b047a088f70dbe1a2c346862b0c4e1684285922901d2037c680816700ca025c04789cf1e8948ce8238690a45f018c384891f245e48c63338c64a45f1b0433986112456488447b81410dbe1a328eac359085e47528c9c0630e1243f448f917ea1071ef46325065916e311a6d7cdaf0d15345e402876a9a0b0b943f347098e12265e8418cd08e131c2468b8c01079a41944cb8d04a0cb41948c949978c220f34339896f0922265a88ece2d17f941866f38f248e13018c3848adf13ae253c8308cd3180233441e688c30f2e1ed43dd8cc9199e205c491911ca45b1dc4911cb450fd547265a2876ca0c341848e450dd840e437290ec60519651a7634e9222a42b356c69a8d37127620e42b485c8a18f11f4809c42b2025418686390610e122b7c4a78ae512aa275c03183cd1186193c3dd83cd242a487488dc42b223548ae1e290e0a44f12346bb47098e1234646685225a45218aa911c1470cf5163633d858d0d011c2638491c88a8f036400580b10a8e190a90dc3591c3629541bc80d9001605348e0c56b0d011c26863870920c136be0dd86908e13340c0318daf238221ac49b921b0e1142a683590a8a4370f343dd88c31576386c1ac86c11e82193c33286270c5603241ba8377085208444758cab0b5e48aa8e0c0632436489a0e7c1cf237f259c4cf4dafa43623dc6818063244619a491283cd237e1eec4618abb1586386c52a8a6b227247046d788f3107220c447b847d091e12448498967133e193c5d48caf194e2c54916816b0d3a051c6a4867d0ac61f92916d06b1ab6073c34c8722a4572e846448dcd240548a60c280c301dd488e1e683590816488c91351bfa37e2d7a913c8f7244b193c90e52238f76230c55d8e1b2431486e372921b196548861ac842b2026104c90fc9ef140d486e3728d03243632d26a7c48d0f52090c4618d4f20e9486e372806317fa1b7c1e6921b11861eec90e907706b2102c36092191e821a3434586270c56274c0a085a1030a27b42098d01085201944758e191961487623e9214a4371b7c1ac840b1576386c83b92198d823d04313862b0d1a1a2c06481850186059c28585a106ea025c04484290b0a352447552159962248c63451f386b247ca8e7d1cf082934166688d05192d480e40688eaa3e710c47e951e98b36356a8f1c20706ed3a961ac84311d49460e20a9155854e1f9a869c0050555018e03190eea19710d446a82d30821424e248848f1a6d2b6e3fe8ada9e7b0d7c8694d5188fa16225c8c7a9048635444614a1d8b3e17da2c4c42d039b073426745659722005c00d801914f1018e03185650b12303c9018c0f0866416c7928acb13da0d6450e8cc70826) (ReplayFast.packedGroup 6 0x14b2384c141082914de05881068a4308448ab837680cb0bf4142406386b2018c384806516ce2c6c5d78c010a42334c2198537125231b423e83c512de325c7e688f71c1623d48dd916b219e2b445658ad713ae27b44aa907f0826133c0d3911da37e0742867cbaf078a10cc5b38f2511aa1a7c3f7919516b23694664820521853f361e2843306b22b7c56e8ae513ae37944f7895520fe3c9420984cf0d3e1abc0cd919892df0f1423e861112de18441e2847d175e2c6c47b8e0715be2b7466489d71bca369488891f9040a081c33992168a6f019403187090a42334c2198c01175e2d9c1ac8ccf0a6e3f3464b911d11ee382c47a9141159627b420981a7219e40328a0cccd106210cc46a87ef0fe233243f39141239145ae21983590796184c4e98dd113da2b5c2098f25034e1a7c8d6511d992e10cc5d78b1b06b22b7c56e89d71bca27bc79288d508261044865869f0d5e1ac43f787f1054e32e44a48969199a3324870c993138e35543f585790d3a08141bc80cf0c2e0544517808121bf07e41554fcda36a3f34308896f92de433e3399076a0fb275c1ba4fcd8c2210cc5d78b1b16ce0d6447b8adf15ba275c6f289ef1e4a2354865841308221fbc3fb87f102e645d44b2896900c2332469a814d0cee260c4e38a2b145e07e4155893b010a1d1c66587c30eda08146d283cb24353eae248848f12da28cc35786b1219a48f43fc832d0f7a013c43e4f71842246c40464ea58d5e1ac4866861d23a934066848ca88b1325a44e3843306b216224a2c43313a637446e28ad711e63c9446a88390d5e1ac43fc90cc8a6f1c24032848d2341148e247849108660d641e58ea501a236941ba909322ea259410380cb0bc2250429b92148a4330045d78b6706b2102c48f891b18da11f421583c51ee228245038a0513ae27bc6e291111e76104c20888f70553382c47a8207034e0c146c240658552340415480650e12018c290920f0a46302488e892917ee18448b890e08a47483c291911c8dd337944f0452397fe2bdc5c5843306b22b7c56e89d71bca27bc7928fdd11aa104c20890cb0d2a1aac3f787f102820a9c4b28949180e26a44c987e70d1a1a442eb852302a20024059821706f1148e0cc870e8a431c24154848d219d0aa603284330e120d6403185230552483c29089290dd21a9c7928acb13da371420988f71c5a382c47a81a720f91ba69078c67078a43847e64521a41e10cc29089450dd21b9c3728fab0d4e3c945658dc511ea41f65af8ba7201b0d6456589ed08220c142098ad113ae48ec04389671a6e271c4c991b30c06463c0a8820723513eae2908fab128b10cc1ac88f715be2b7457189d71bca27bc535923b1e4a3f7446a84130822432c91586ab0d4e3f2c3f782a712ca327c4c187f1193a32646aa87eb0af21a7410291f68d3b14b43b84521a41e10cc1ac869d11ee1484353861310e738dc7924521879614841ac91e7241e2c3c5ad91e48d3b0f2c290835923ce10cc56f8add13ae37944f7923b1b4a444479284130822081c35591f0855311f41548f568c270f2c74d42a992520aa4372866d19262e9c5af86e519620d642198f2515a2275c56589ed15a62a94478869d10e6184c3fc832d0e3221f2309c3591e4a2b2c4f68433092203543739093131e1b8c0678151082a2b448e381f90c2628ba439c37904f209d438c865910fe322a34ec35908661b8c6d28375222241fc91b466d8d4e324a2a3ce3706e9148632e8ba2855310cc86f916b15aa29ac91582a90d3648bc5658dc511e60d6456889d724762b545358a0d13da11f42478491118214842ff86590d3a28bc33c8945239e141402f907d2125148647989d708fa123c2488359193e20e433642a9a45e45ac56a8a6b24562b2c6e288f313da2b4452289d7137211f4247848d092210cc1ac852100b6017c10691d5201a151c06786450cb246e4849894b12e2073c4c78a3712ba26c43918151004e17b420a8833065a21cc154824f050146e641c8cb08a8f11f42478491193e20e441990931296073c4c08a1f0e4603642f48c930c12151a806c48f09221a9c64f88391066424c4a58981143e036464986090c9a151a290d16b15aa29ac9158acb1b8a23cc1ac843315a2275c91d91b9201a48d402e80d506f2081c10886590a42473c8494521947a28548c78a2f0a42188a91ac8f306b210cc4eb923b08fa123c2488659128b473c4a28c8aa3731ab48dc522f96b619645ab522b97461a9c91751efa2d2424a8e7c839191546e635586a7219a20e464f516b891a3c9435391d2a2bb14f43c550df891a10cc1ac83cb21be2b444eb837501a6474a86fc3590796479c24784331e4a235435586a70d362c3c5d18b5b193e1fe486689691072271c4798adf15ba275c4f785899b4a47bc8e7452380ca10cc38483590c22148c8dc86e30dd21b946d38589245645ac8ae8ad11596275c4f6837521be104a915c3c518d116261e5915d06b20f2c8f386e308662b4456b89d712aa48ec2c48b9b16a647928dcc61122fe483c47b8add245637948ae91878766461a74fc83d0a7a3a7c71f45238e1201940318523125246e491a86e50dce1ba4371843306b22e9c5af87151e4a2b4456589d713da3714209841111ea20ec0438967138e264c921815100b605bc155820706f1490e00480b323aa0aaa920c27510fd))))) (q (q (q (ReplayFast.packedGroup 6 0x2fec2fe80d3145e074449c88b713322fcc4d6824d1ddd174e48e86cb0c621cfc39c85cf0b4e17e2139c91d15f22e347088c0680cf02b41ac8fdf0ba6019c4ea8b7f178e33dc63c847d08560f1413949d5a432247436f840b219247148d589d51c36281c634847d248927564ea86f30de244441ac88b521ee11f421592451e76281c502820713de3714208928111ea20cc1558b6f176e459287bc8b518e220cc45b904b186243dc7c249d598d611f492288b5140a275465e51c586b21bdc37a86ed18d62d8c5d5847d08560f149228a09140e28144eb89ef1b8a3cec1ba911108264a04103816f2389486648e86df081643248c6ccc122671bb465850c98d761ce447288e9031a2686179846a80cf019c4d08cf6a14f34dc84991b897831adc31549a1916e22d46238ce9091a0ecc8534067934224ac45b90c9076624ac45b88c100ce2f044958ed9195e2c54708497792ee1be2864ced9211f2c047088c4097833b6436f83590dda2f042468ed3211e2b7c4eb8e75163208442148f3aa11f123437686f50dee0d649408e7504221ec458c84291e7627644e989bb1a9a44cc946839b1a6e18fc080808d14592c6658c8ecb197d2c6670888e90d762c6273acb211c2233625e0ced9160230e435d8e7511d21cd42d58dcc80cf019c4958ed921921bb465749a1925626822e9c0ad1782423a286c50d0ba6011a88bc6d111d1423e88b908ea2f71ce439f85cf0bf1445e87d88b7222d43ee1e290faa22f30c487c917aa11f31d423e842b078a23dc56f8ae513ae278c4aa8f3b099a09bc83a8eb9916e310a5e0c0ad1fbe2f0475c88b7188e43e445a8ce89d73445c7398eb9116e22d48474eb992563ae456f918d1db238428c6cb0d164208445778aeb004a275c53f88b724e62c0492e8d9b0766497a75cc92b11ee410c75c918d1c21445e45a8067116e423a033c92b24b2203403388e4a11f338c87c8c409f2b23cc4198ce2978324ac67b89a197822cb47088cec815b0d647ef8713015a30345c58b43181630247ca8bf720f611f421589a111ee4a0447a8e0b1062301c8478c03101a1f9c5fc82a70f72262620889891185423e21583591a562aec70d89ef1d421044209820b0426496a4d0c42b06b22b7c56e8ae513ae253c4f789551d420dd469584110826133c0f782cf02de066c092821703a226844d54f95815a30347ef8c07124a2be45c68e11a12a1b4493640ad815a4924708924906b2445a139d247248902b690c926f24963f7c7ca80ad04e632ca5d6cd79142109ce5e28b310dda330c35d908e815b2eb41e687bb16f22b044dd80ad24fa2aec1399289250d4a3601c803d16d64a2e1088282a513197c649528786b2386c6d68a7d16ae321463e821124ba0ddc30c925f14ad09ce1e686cb04e502b65d480aca50b0294051887e815b1b7c05692592507322432f8c9c815b1b2c94180a9015a1cea941d259195d4a06247927f907623d26f7c8211bdd2eb65d6914b8ca62c325d6c6df0dda2eb4329914aa4fb44cc1088bb2a4f72f6c93cc1e307ca13ba8a5c6ed081632048a5864918f92eb605480ad175a1aec39d50c9a4b232fc5948e789f2b3f7c7ca90c9196549de0c5873ea1933f7c7ca8c8d2192191c6504f95879a2de455d8ac1157229f470d89bb1b8a23dc47988391f2a32bc76c925924ee184493990a4a4ef44e41e683591b5a1eec649907f24ea084492e913316be433293ac65f1909496692c880d24d700cc01a87709f6f19ac5f34f959f6e19247ca4fb78ca63eda76cced924d549ce018803516221b2c3184ed9815202b476c873ea4e3194c644525f8e861d1492f526f9962486e645865319e9384667b8c79243611f47089244a237492463a847d1da223dc56f8ae513ae446a936d0951fce118c7b4526b815202b439e52698d9623a2933c96d24cb25640135263850e0a0c17d8336a4c3013c0308a36a3530d6421891a8a4bf0d64888907f06ee35666ac8d34a4bb14743f9915ea4b336ac929c465158d09ce86a827313b9494664f8649196148661ac8fdf24a224c49249117a4a6496490c8b7b178631dc23e9116a4332de455d8ac512aa48649229254a43311f490c8c68a4b7069c6c25259a4920d6467a8b77177e31d4645847d08561efc4618abb1572386c4f78dc522220aa47505253a492494c87d925798ee4956632865318d143ee23e924521f623da929ccf518ea322c3df8ed0a4a32494925524f996a194c647524d8d6e1a2c39b857f0af217e2925ccb5191e194c67d5249879a0f1463b52199c3611f436f835908161bb4324921918d5445e88b842b248f28245038a0513ae27bc6e291111e760aa620982a9082149162159114a46f2d6465d5219a432319a91ac6571961446e4aa911aa45f07cc155522b90fe10a419184eaa22f31dc2159116a23733d488d8c74a43733ec67b83cd16f1485e32b8cb48e3f1c7c2674d5187a235428dcc83b064e46e28fbc6ad23e310dc46b51e7886a47963fc88d49def38bc3f88ef71b31473e16e88d4a38f0cdc16c91bf886a23528ddca9d10813f7e7ef90eea3733cd447a51b38d2a3b3a8d8c65b183146861219074847b1d2411e8786a32b47243f3518f8c4e45ae28591418b4214ba867ca151ab6083c7c541cd88fa07327efc06321e93f36360862680a7014c09f496f9fbe1dc43b688891a5e) (ReplayFast.packedGroup 6 0x446c87d85fd145a40bc13d87f70ff246ae86691a904f24902817c5fd16f62f0c8498cc3147a123c24887130bbe1cdc35e86b9205e0b2c8b8918d891e12444b691839466191c0275171931e0d6402e85910c46033c8b4815103f2105213dc87904f621f287dcca10d6e43ea88dc47d18ee2f0c5bd8b2f0e261a547d590faa21b1fc443c50fba0c233ba815cbc316f62cbc815502d8a462ee45e18b7b165e40b46e88ad720573c948f3902b19861bc4437502b99de1a5423e8c7717862dec59786df20c240ac6da50619942470c346922903c64932816cbb908663694103902d15964184864c6ed196541864f6835906ea0324888848f09222f0c5bd8cc31782328483f8cb30dea47ba816d11117862dec59784331e4a23548f987f7219a40ae37a8cb2977310cc1ac83cd0f762de455d8ac11572379470d89ef154a371479288d523ce48ec1b9928123e61fbc3fb82071772104491888f4977347cc1ac8433247623c49428d350b1226fc33a8bb88a47148c67a45d386b210cc30e83748a470f342e99251079a0d64219837501922f048c6410580ce04142914ed7a3e63a362cd856792d2464a291d2490ace43ec76b8c7717362de455c8dc511ee148c4794567a23633d2082c06708660d647ef871324de04142b388f715be2b744dc89d7129e37944f78f2511aa479c20884130fde1fdc746817306b210cc91d840b1b4a0dd45bc8205040e2f0c8158d5b1a6a252451a89bf130a1db415587970102021419391b90602466402782850d3e012c8b245678ace3a361e68cb28acf159c56f894f16f232ca2b3ced711e62e9c6598523907220cc88883591b5a123c24684330f762de455d8ac11bca26ec79288d523e61fdc4388965219a13fe4d88039221904167ef806724de10cc1ac87130a460f341e583b3165e2dec5e18beb03c613fc47b8adf15ba29146f289ef1e4a23548f3841108261fbc3fb87f1054e05cc6ad8d3519de261c4c689bf020a45d490087e70bfa190c3f585d7145e140c0fc8a0f05561dd417b8866820b2914302814b029a28bc08281f90c86140c49d44ff8a460f341e58beb17862dec5978433081613fc4e98dd1128a371456b88f31e4a23548f38831107233bc34a87ef0fe221bc8168cc289ff123c29183cd07962fac5e18b7b178a2cbc1d7843306b2159c65085fd09fe2b7c56e8ae1148a37944f78aa51e4a479c3a586b10d5e20e44a489691326271c30e869f06f20d6413c820704ea0aac43f84150b72480432144ff8bfa23cc41988391d1a13fa3a5cf2523ce36d227fd09308660d648ea8379040e08446da8f2515a228f4517862309fe1d2a6dac6b10d5e43322b3c523079a0f2c5f58bc316f62f1459783af08660d6420586110ace330c6da8add15c237944f78aa51e4a479c35086a310de34d44a48839137e2614830837901b200248f6506184f209d443f85e1191936d630288f3106620e46da8e8d8192014a6dad09308660d648ea8379040e08444378f2515a22b2c5178a0d0e96141433c486f8d421a8c86645678c220f341d98c4507962fac5e086b7019203a43138379040a084466e852b205e159c56e8de511aa1fbc3b688bd0fb5159e66e88f3106233bc408902c8a4710cc1ac8ed706ea148c2b388f715be2b744a78de516f23c9430e8ca08acf43246da860510de159c56f8add129e37945bc8f250d3e3282437cbc317462de434f90608acf23cc41c8da5040e44441ac843306ea36b4746909310de2de4650907f019e1a7c866893d1e4a159c752cacb141a19e2437c8f31072424c4e08833091e12441ac843306ea36b455d8ac11bca295c79288d50e96140c8f986a110de441490a4db5891e44441ac8dad1b6a2b7c56e894f1bca27bc5bc8f251786328435886af0b1136d6247848d092243244798ea5106636d2864cb7b0c922d6a6dacda5040e44445e18db516f2093c55d90c9135d3a964798839091e12446d2820722220d6421983751b5a424c8648abb16f2328483f8ea522d23c9487bc9f515ad43261ac843306ea37944f78f2523e645a276bc43306b2274c6e889ed1b8a2b5c56288f711e63c9446a91e716f220c441c8cef0fde1fdc5978b7b178643340b991828a4710cc1ac871306ea03245e0852311ee2b744f9cde523f9148e1ac843306ea369410391111b5a18444f98adf15ba2b844a78de516f23c945bd8bc3198647cc3508d35129226fc4c28c8d220a148c06c49f3891e12346d2820722220d6421983750c223a344798833107243dc864860513e626bc1278db5212600fc01d8b7b0c863b5c5bc4db5813e028c5e187bb16f236d414249f3930227041559165082a27c44f98a2f14921d2c2828680a2cb05340a380d8a1933694103911106b210cc1ba8cc321922de48f99060a1ef23cc41c848f09223694103911106b210cc1ba8dad01a2032c8648605240e2b44565894f141a2de45bd8bc312e243344a086a11e3d4326247849119862d8c5d58b7921262aec4f79168815b02b465845d39ba22b1446182738f7e322a056c6531915019e7ef80ad00ce30342e986df123a102c13990c917fe3a6e3768bfc971b078c39c49d5878e3a6a2e9c27317ee45c45fe8c0904e62fdc215847d06b223dc56e89ef08261044572895515be275c5a1871306ea3cec26784cd019205bc05981ef059e07140cd83290ba6)) (q (ReplayFast.packedGroup 6 0x4a0456f8add15c23b9c51789ef154a104420985c9060205440058a0f0f4a21fc3c5853f009d09de73484ff04ee474227fd1cb0e2609ec56e913b11e909ee21983591bca27bc79288d523ce446c20987f704f305cc8ba427584f609d427f843306b2140c13c827509fe16244e985228b133c9435891e70d5e25a44e384330d3e0d644f68dc5205a104494090d28a4709d42e98f248a07020c03f80850de246ba13ac4ff04f609d227fc8c106b23b4c1c68e6884f709dc45a8bb684ef1e944199007250909d621983590e2609d413b827995a22b2c4eb89e313da37146d291110822104c9408207034e0aac4e3808700760e6c8e54277a3f21bb45af911a84eb1bc47058de123f1060603e812704f20d6421984ff15a2275c91d8acb1b8a27b45698aa515aa09dc1e5848f091a230438991cb12fa423413a87f70ff209ec28186f1212643344e080d52202051c0c045038e26230413b84ff15a22b4c5528acb13da371424691cb12fa09d43fc87f706b210cc4eb923b11e248fc37a8503235509ee246897d239623c436f87130d2a3eac37a82a91b4d09d61ac843313ae48ec1e588f1091e124413d8e1f212625b45198a4d0a061bb4291804f0f7a3e4491e82752352356a291c5e50cdd140e248848f1296299c1ac843313ae48ec4788fab212628f437c85fd145e463402f917084ef23c4247848d118210cc1ac87131cd2472c4be84ff15a22b4c56589d7154a27b46e2861320fe36941ba9111040e140c13b87f7219a1bc42c44503891e124470f909312da433452685e50cde1bb48b444ff891a25f48e58e690e961bd48734279824e01f413c848d079623c436f843306b242348e9923909fe2b4456989d7154a439c376920517821adc064837904ea21fc2ef917f12561cd227fc6df1e4a1a548bf82a992562e3213cc07d091a049c219835923a609e456889d706ea03245e092050dda439a13cc48d12fa472c734848f08660d643898f2511aa479c3fb827923e605cc4e989ed082a48fc37a909313820aac0fc8633145909e68ba86f12199049e03e8523177e2cac5bb8127205610cc1ac827908660d6479288d50d5e1ac46d889691ab62a543ff8b7113a627b46e28411082623d470581a7060a34da093d02b177e2ddc21983590e26049c13ccad11596275c4f68dc51b4a44441544127977e2cac89991f880fb10cc1ac87131772049c47b8adf15ba275c7738de513de48ec79288d523ce104420987f70fe205cc27f894912d2356c69a807d1326271c51a83b3239609e434f85030b920aac89a808110760c0451781510016283c3d2878b214e155402745c993ae081c0fc83790c2e28ba281c083010a490c0a842798766472c0b984ff1a6a3b9c1ac871323a245d43d28833047a09e227fc07500ee01e44be90f9116a44a203ec9d706b210cc1ba80b31b4a081c0b9923b13c625a44e382ab010201f41809199234e41d433b8a2f0e8e4742093cbb9024e2b2c6e288f3106612348e84127891e123421983591e4a23548f387f7239639a44be81270d4621bc4b48d351072271c479923923a22b7c56e8ee713de08f4155841504f3053433b893b04e31d1c5174127891a10cc46a897d1cd2472c3fb91e71e4a049c247849104f21ac46da8945129225a44c989c7107223cc5708aa515ba27bc56f8ee706b248e48e8823d055610540a880cf06f209c413a878b0b7221fa13cc97d1cd2472c1ac871322ea05f40b9923923a220cc4798adf15ba275c77389ef06f208f420a8d8504ea081c13c83cb11820d64389883911e62b7457089ef154a105443f82ab0bc2271c5298670824f123c246849108660d648e58e6912fa049c5688acb13ae27b45068dc51b4a0dd488888f3040e20e469b89c1055610540b780b31ab645a449e86a122163c7a093c43311aa1fdc79291e7091a39a48e5848f06b213fc866894912ca25a441c89851362271c4798adf15ba2b844dc89d713de36941ba8589040e441434f894101b2182c2b48a2f0a061d1c2e4824f10ea21dc093828489ff123c246849106b247cc0b989d913a626ec4f68dc5082a23cc419883910e221b481782ab138e270c27f8086a05f081c0f9827e977310cc1ac8b2b177e148c47b8adf15ba37944f78f2511aa432c2098bb920570ecc75c4bb982e6166c4b48a9513ae2dc43ff4523891a3ae2082c0671fbe04142918bb9205640bc864852317722f0c5bd86df08660d646618cb30dee1bd48308acb13da371420988f5028240346ea8ca0a0c3330c92483cb17d6078c5e18b7b165e10cc1ac8f2511aa479c34a87f70e6e33bc2ef90610d6225246ad89931a6e429c940827915be2b744eb89ef06f2468c209502fa056148c5dc8bc316f62cbc2198359205e1bc4379911b15a22b2c4eb89ed1b8a369488884112502081c6c2511b8de61bc421983591e4a479c33a86a10d46104c6ad89f51a6e2b94940502f8a462ee45e18b7b165e10cc1ac8cc3205e2b4456589d7205a0dd465090fb81922f02817c52317722f0c5bd8b2f08661c4c79288d523f21fdc358902d13a640bc37b8cb2a05f10cc1ac91af23324534940502d88660d644f68dc508264a0470581a7235940ae2918bb9205a40ac56889d719661bb42918bb907962fac8158acb13da2b4c5528ad108fa31dc0f188f117862dec59786df08660d646618cb30dea) (ReplayFast.packedGroup 6 0x1d2c0338fdf08160274467898f08da24b476c8433091a11dc61e8053928a014c5334945944e1d2e0338fdf08160274467898f08da24b476c848d08ee1d2c4a28c4500a62faa4a2c74b00ce3f7c205809d119e263c236892d091a11dc4a290350cbe30cc5298bd8928b0f343a580671fbe102c04e88cf131e11b44968433091a11dc1ac90351632251456889d7129e0dd452680c91866148c5ec4ba583c604fa58cc46d186a2f6c529c3e503c613cc09f82eb1631251621988d50fde0f3420588cf08da12345298dd1158a29346198bd9128a0f940f190e3027e0bbc58cc19108e5294e79284330d2a0f341ac9158938b1bc471f498f931e11f4246847700ce3f7c58c89c518ee24b452949c588fa123423b80671fbe197c632892d13892c664c786630cc23232533cbeb17c627761e689dc931f0274219847d00ce21ac4c79249173631dc58389dd18ca293455d8de51c363c9446a91111dad289e033809d08fa123c4358a27079610cc1ac89d913a637444dd89ed15ae2b1479288d50b36299c5978bc3191a337402582110f6e1ff41418287238e27244e589bf1ab605cc917841494cf10cc4ee8a4d1909289e1e58b7119ba195c655498f80ce3f7c496809d091a11dc3a5898f138a289c5298a4d1576379470d920694a7311493c8bea949b1efc4614a27875e0f3427781e317d52716619927917b1263e93d8c348e971d2c43bc66b10ed25166468c870f52230a49fcc8d10ef1954659474b991a187e32b8c7e813b019c7ef809d0c3e1234832466fa3f618ce28886268c3f45fc4938ed9091a22dc84745c98a56289a13ac6ed1955027623e80671fbe027413a8cfb18ee24845e28b311c2233ba290ca2d1c7509d623e848d08ee102c13a86630a422f246238c7917da24b4029c1e307ca13cc17584730322014a290c3cd0852198c4ee847d091a14844908ed918de2c845f184630b92078c7b485d38bea1cfa290c9211db2198c23e848d0816205c29086cf0d7606542e4846b05ca0bbc63991510fd61f9c2eb850b1d1517266e6802f00622c0457a852383c60f9409f4521902e10be49088e484eb0f3423e848d08ee09d44ee86630a4224842918c6f187a49e45f1427588fa123423b82750cc6148213ac86b091a123c23e842f0b920f341ac874d04221ed44618abb15822ae453e8e1b137636b41bb928d019e186449f8a57135e272c3a2874104e917264908ed908fa148c73a8c6e8a47248440b88e6820b17fc33d409d88fa019c04e8b31178a33ec6508deb18ed02760338fdf013a041429145898bea1cd2291cca3124211f46338b11174a384464e4105879a11f408289dd0a46162446187bf191d16261e683591576386c2c48374820b11f42468477020916260648bc10abf3314140c6ed196904162148280813b11f4033810515de02745e38ba31bd62e6a206cabb118504161e6847d08ee019c7ef810513ba10346518ba51622319c64c881724a624844768f69069613c439988a5115220c43cb8f20881b0f344ee847d091a11dc0338fdf081610342918c4718f224b490b8bed03c60f9427982eb08e61b34074873f0e722f0409c85f3021a1c42291c9210d9649cc76c88e51bd6205c637440d88fa123423b8281881a0a04290cc4718f22fb44969278881b0a0490b41f986962292082c3cd08fa123423b83590852103429081f9129e230c3df81051f82157a082c1050d96323a082c105191d14861e68b33161e36b449086cb1ba223b4562881711861ed458f440d96fe2d6c140c92124d107e621483cd08fa123423b85230abe07e446187bf050107e623b848d08fa10a4291855f15be23cc52c840d085e10c41e683591576386c0fc8521212643344c0858d0c1a182c06c91e3127914861e685c10d0219f430286950a4232d4490912d11da205c86a455f99462f6c61a8c67124249e2281c1e309dd07e6214847d0a0611f464981f91969140e32985028a4711f4335850398fa0a066478921222509d6127833704fd07e64908ed9163244b2082c92111d1019e7ef806700fa302413a8b43171610cc1ac81f9020a302c28188f7250223d470588311066301c602852315a22b2c4eb89ed08220a042094523886623543f787f118061f9c3e191c88a07184457b8b8b08660d6456f8add13ae37944f78f2511aa479c20884130d3e1abc35887ef0fe20a9c5ff894912d2300c8708c068503069c69b898f138247841bc91a9019e3a6c0a8427b938a0dd2082c10503f32d0c57b8b8b0e26060460581f904f62b7447a8833216907e657b8b8b08660d6447b8adf15ba275c6f289ef1e4a23548f38411082605cc3fb87f122ea25244b48677130a26ac51781f9042e36941bc812922c909d62468bf3116e09d213bc1f1042d09d6605818197fa194c5fc412797f604163248bfc80fb019c7ef810500fa049c0c08275076639a44be8275076609dc2198359050208443d887f111aa2b4453f89d70ec2187c1bc44ff9ee234da140c27507960ecc13b88c108660d6438991cb09fe2b445698acb13722a944f68dc50822104c94088f51c16069c419900d1a6e25b44b886ed0bfe270452689b1145e07e4155824f041a1fe4196866f0f7a157c14044ff84ea0ecc8e5827708660d643898f2523ce446c35786b1129201846ad8d35132628dc87386f70dea17f469b883b064e))) (q (q (ReplayFast.packedGroup 6 0x29da882cb210e9a464434e51018a3a145c6a950f98fde1fc4879c771164143865168acaa1ab175434850c99022203c03950ad84861d1c1ce81011281401e1fc8fab81d60e126cec06f00da20b26b7c5410a8634e25e6c46708d201ca5a0c8e711ca119c2348d9c809322d445b8cb71192231c1d78d6f00922d045f78401179a43246484aed91ce23943b6819515d92f362888bcd1672401c8798ce0968301246b788b519d622dc6248cb71192231c1d790ad18f603fc1ab8b411f5633843a08bcd16723f046638605216a318c80a88e711d23dac40a8cf2a02b116422d9014a16b11e41cd907f93ce22c280acf6b00e616bc4724fc19efe1b0447488e508b2116c2d7807296832f3459c864b21e63292024ccb7205641fc67088c900921fbc3b6820519fe22dc624835706d222d467583af08020ffc6078b4518f6090c21e837313a635341cc847708f2318c213841f11b70bbc7e04049a0fe338467f88b718920d5c45a8ceb196e23241d78bcd17962e0c59c8b37216a33e446d89b713c2281c55090d308020ffc6078c7b04861e9421e8331073a0e646798b4104fe21ec14284d501ee0404081847708fe318c1028207106220d402481c51c861db480a906d1a6e04dc173893d00e613dc06d8aa6a1a740ac65b48db99fe22dc6248357196e0ebc8698bef11b631ec856d0ad1921236e46d8faaa1a7379467f83ff1a7a31ea867c15d0d2142d683f8ce119fe22dc624835706d222d46758cb711920ebc648853f215a31ec8538401181e090c3d590b5150e236c864c647194942d63c5883119e620148ca48db887a379470d88db22b142b665b83ff214f19545f7508f8c962fba83fc3af116e22d465b8d6f0a22401c200902b97de1954648500d8c0a28ba46dc69511b5401e67587410e9a31241ab8bcb1706303c12182110f3e47ec53d8a831b4235344de8eab0f0e0e74141853f0a863f6408180ff24cd35be45b8c4906ae0da445a8ceb1192231c1d78d6f19fe40ac20083ff181e31ec1219007087a0dcc4ec89d313762a2c6a6839908ee11e4631900d19c21d04564879f0fde1fc413f878719f20c8c817c831114140363b7911904462d1420f84271f83061c23a4d6f916e31241ab88b519d632dc46488c7075e3f046078243200e35bc631900d0fde40bc89f8ce1159217ac2158a7b18f635341ff839d01fe2fba817c7ef04860d5c5e68b3908520dcc56489d319c235346f7839908ca42b2806cc0f200e33ac624835711ce1dac2148ce106e61e7c4ec8a8b201a3aaa6b7ccb7118e2f3459c902f11ce239422c8f691ed635bc66a502f9f82303c45b8c4906ae22d467583af179a2ce43f7902f0852116c5648def19c140be65b88c7179a2ce48178ca5204e3f9c6794fc1916e312465b88c7075e0ff42008fc118f540be3238c90a00f0814108902e9f830d5c1b48bcd16722fbc07f8fc120fe318c84789e1073611dc8038faaa11f2fbc7e08369179a2ce470d83750852239c4748fab0c5a3dac91482e7084941fe1ab8479085641861cd8d739ae62782817c76f19c140ae5f78fc1196e22dc62480ff06ae0da445a8ceb075e33fc81589d30c963534652839d073618b4813824308ee48a460783fd205a31ec23c8c62a05b108421382e508e940ae45b8c4906ae23241d7837706ea081421e876f18f633841fe8211181d403629f8c90a00f18b431392291ed63ff621082e5084d3f0606480d30c5a32927d5c64b19493dc61ab87990e8217ac564824314f610f46d08d4d0f0e0e74500c3990352280278fc42d213d3c5643c8dbf11853c3e0d787369def108421283171fc13b6e115876c9daf0cc43dd887e9da710f41e282111be93a6e24183571db634f2745ca7d154139d602790cf146939a61cd8a67090225b271dc8d511a6110421f859324c137d653f89d71b6b1d6c6d8c8ad06e5369e5e086b724521a345ae86909b2f06d40f24d858962107a5dcc58b0a3d2eb628d85ff155b2eb43ac4a1b9762006400b8aac92c3295452b867b0cfe1414378858f12c128563a2835b145d1c5e22187fd11a916463a2835b14ad15163f887410f3220cc6d388f30a8a1e1472d8f15150e3b9c016859714fa37945518d9911aa4a1443c817f05b6018470f8717146e156402745459066369c47987990e821fc46cb85c30b222a8c5508a7f1bca1d6446984f9142a286c31b8544942b165c50a861b0a3d287e01f8bb88b2320cc6d388f30b86365c01f88f51b0a06b43cc87410fe24a1443c896d129628cc50f85910eb235e456988d30b261c5c02745918b8613e42c885450dca013a6d3c8330f321d043f88adf15ba2b8453f8ee71bca2a946cc87591b6e38bc77b88d311aa4a1443d82db03da165c17d817f1ab625a44e589ab066634f410a4d9790661e643a087f11b2e23cc56f8ae114fe2a947fe87589b2f14fc5d388330f321fc46cb855510f1365e01f88330f321d043f88aa315422a7c53f8de51b8a36643ac8db711a6235447a82db0a3205fc6c28bb99ab62ee26c2c8330f321fc418382fd1c5e3c3c43d4bc987e239325dcc5c3163306b469b4a6787360c1c1ce4a5381960d741ba4a278c5618b40ca8df4931f41a46cb49458eca1d9c2d9474b8f6a230a04ec0190036010a029c0671fbe102c04e88cf131e11b44968433091a11dc76c874b128a27740298c44928b) (ReplayFast.packedGroup 6 0x68c5809217167200540098011017629c405f8b2103f62abc1db835715de2bac01a801500260094008803312b2230c55d8ac1157237945528dc51a9a39f44fb8b250ede1f043b88b0d00461fbc59488d311aa1a5422282ad10723f6469b8d5b0d5e469a4fbc3b712b2230c55c8d4d1b8a2b045458abb1bca0d5c5778035002a004c01280110066090c1cc849315321dc43f7880511a623540118445088620cc78a88f30f16164c50f4959806a00cc3cb876e83f70054009801114e202fc590919124d502fe20580150026004405f8aaf08a207ec51989f70022004c00a8aaf04221ed41db83570986230c55d8ac1157229f470d8aa5137637141bb837302f6112402f82d705be0a1c8bf915f0e862a648028b1d0cca284c4ac802701a6147a802c015002600443898925200a008c4408e1f0ab6013a0fdc0110026005455782110f6a0edc1ab8aef15d600944618abb1572386c52a8dc51a9a0ddc1b98e7d03f645fc45587450e8624ec05980cf01622ad49398a6722e22c744b68a6d0dc623cc7e7c5c10d0107ee0bd80110026005455784c315de00943f782df089227ec4b487f3165a248c47340bf84221ed41db83570816130c577802511862aec5608ab9158a29f46f28e1b137637146a6871706ee0dcc2228e651ab634d44b289cb131a285c73e81fb01a6032c0a780bf115645fc3ae87f109fa147c82f8fbf066d39f624a839b035623da732c7fb22be18a62cb88d283f70edc10883570f6a230c55d8e1b06e611141bb840b131a07ec31489618166053a314c3b711862aec6f28717004a0d5c70d8373088a2bbc46987fb12ca260c55c8dc515822a2c55e8b2d002a004c0088a99235a1fbc21483771a9a00d40188e65163a196c55a80d9016e02c44b0839b14da11dc3f284210d0e18a2732d14d15de00d40188015002600940088ab501b202dc4b08a6d0d6e18ba0fdc3b704220d5c3da88c31576386c91d8376817f0d5c575802514ae16443a1893b01f2032c05f40bb817607ec7324b29888647923abc49501fa0e6a156c7b915de2bac01288f311ea21e40d684930bc217946ae41fb802a004c00881fb055a29dc00a801300220dc632b8ab6855b0fec91c41fba3522c7205dce650346102c90b8b3916020054009801103f60d341568b1d125a02ec54942ad802a004c008901a83f70edc01a8015002600440198023157a2c8458687b911862aec6f28fcf11a502ee05d8b21165239f205dc26d076e0d5c57780150026009400887b311862aec5608ab914fa379470d8a25151637146a688d711a61c5c22287ef0ff634d44b28d5b153225748d688a51142177c3e48a750e82295c0fd837704161d5c05d85610cd6013205dcaef15d6009429e853b127602ec1cd8a67239507ee3a089bf1a9a0d5c5758025016e0dc43ae85131276091c0fd839906060ab273ec03500661f3c3b94e65834600540098011155e399453b80110026005455784511cfa19a458e5171806a00c4360862ea2b31b8c47b867b08ee05042104e7d8022004c00a8aaf124a39f24fcc449129227e273ec8e90d96198c5884e6596020edc00a801300220fec732802322b239f4461515987f600c40179171027539960d18451005e004c019834d22b2399414d87c9093a09aa732c9231cc945c655c8d4d0346114458083b706ae004407b839b08ee10840db81168347068c00a80130022486288dcf591569068e0088013002a068c557911b163a45c43288ab6a2e32bd4018802f00220ffc09f813b03ae045a88dd2730026004400a8b05223629da582c3ff2471068e5829217160248c40d18afd22e247bc59851719602485c0d1917115f9471635788d2a2e300c400a8013002200cc1c38f5907e245c458841a3967212341af8aef15d6009421991c503460dd44e989d71b8a35344f68ad111ea410c705839b1fb2104c8658f2511aa06ac4b6859b02e634d20d1c433091a0d7c5778aeb24763c947498ad11596278c6e289ed0736410c70584130162047c0d1863911c548ee00a801300221a5430e91a6a47300c40178ba4a38b00c401783af076a4712918d21716722c14580848d002a004c0088b1d246229e48d48f25159637147168ab6a46300c400a8013002200cc8f7838715560fc43348a7689af0e1c26b8388a45f279c1ce52199556452e8a58b1489b7136c39c4447929227e42235217802a004c0089207156d39f63cb803500661eb473e52158e0e1a2a903c01500260044459914b155547f61ff8134a3df00c401991ee9dc33b841c451f9918628b455c4df784860f046fb8b78a3df0fcc1c351ed8896107a8eac31306a13f562488fd482430484267417789a605dc26646e790721b9c47951d386523f6443d51cb892a34da8e4c92511d1471e12b84a3075943e601a803321f147165d28af4a373084c21c8372a35f124c7ec88f4a35b2bbc00a8013004a0044418884711ea23cc53a8493143e1e6c71951ab857a1f9a8d4c0150026004434a86a7234f3d0455a51a3a03a2aaa8ccc0ff156d04860e280f7006200bc090813715e946562418398a31b18841bb4b29900a2ca28acc02f006645628bfc7b504223b3676688c2a2e3198c53b51698c922ada8acc34d054945363248b14a27f1d0c3a2893aa277090c13f513390663e42896c33116a1446e3258b14a2271bb473651118c96)) (q (ReplayFast.packedGroup 6 0x2b1a6e6c0111b9939ee0088e7a9ad700446b54d8d802236326c9c0111b2535b60088d6c80e700440394d65802235926a4c0111a91359e0088d66a46319345d45219832a06242114f7187663dc290bc5af0a5d47be37688f2a34f16842c1503b802240ea8ccc18702cd10be365842ea2970b8c16050f9831613c27b6c18902d12c661db83571eda230a2ddc5bb163143ce5558ab72037194c5494f41870a0e241fb8230965b00445964ee183e60932742c6f7090e23ea73fc90f11c938460f2873a9673211c3ca4b31848239c43c34b2d924a3842107c20f0412354a590c35711762ac258ec20b06b60dda58ac3e307592a261f58a8886e30dc4555487390e63692588c85b23552c36443873a961310e4109837a960310ac1ac8ac895fb1bcc47b4af98dea38fa57ac54500452bbe27784eb113624ba575c5130e861d72536c5f3113d27de2438d5c939b1bb447b49598e8e1d244a0470d8d1607ee2ed87e48343067c0d088f68023452c59888b7002107d6198843d1f21048626688d501773794503406b87ca078c275403583b61cda019c653156d00be183802e806307d40f68372805f0bec266402586c6180c52b401593622732009c0b11aa500460088013002a00bc57e8b0100d60d7c5378e7f155e00c40198387071210a40128023006a43e446a403581762c2458080351672120c386802f15fa2b4456b894f12aa25642668b3106620fdc57c4025805e2bf40188033071210a41c380bb16122c0401a8b3909060044009801500d60d7c5378e7f155e0d841b188ad0e1a2bbc57580250242235c5688acb15ae3b9c4a78dc512aa256470588f511ee133c2668b3105fe06841fb88b5162a27dc69b8a7114ea24f474287890a762c32090c02f15fa00c4019838908520e1c0908b3107f20054008801303f504860088013002a00bc57e8b0100d60d7c5378e7f155e1a547a08b110d5e1ac405d8b09006a2ce4241870d15de2bac012895915762ae45628de51b8a255446a88f51c1623dc26784cd05fe068416c8d5c806b01ac0088013002a00bc57e8b0106be29bc73f8aaf15ea1a547a08b110d4e2c74090869f14da3b84214870d11662aac4ac8ac512aa2c840088013002a00bc57e8b0106be29bc73f8aaf11aa1fbc37e803500662cb48794ee1805e2bf4018803307112cb60088013002a00bc57e8b0106be29bc73f8aaf0e1a02ec58488d5099e1fc40e28b2d122a1ce273fc031006635a622b838895eb00bc57e803100663b84090c70d005e2bf405d8b09160200c40198ad115ae278c4a7895512b22cc457a838913ee10a4090839e964300540098011164101ae00a8013002201ac590d21915eb2c0405d8b09090635a2035c06b0e1b00bc57e83af0e1901ae0178afd01762c24018801500260044019806b13ca278c4f38a8b14122b144ac8b31070e0e241fb842914e213341988b2d13ee39fc45a8a75162a2c843a08af50f112c5601a80330f9a1dba57ac0150022004c45a8a75162a14fc5494959806200cc0178afd070e005400980111186256457c83f506e30dc453b406b960200540098011073601ac504894f20362aac0178afd00620054009801100660e1c8cc8af507ea29c446189598f6a256459051999602005400980112331406e8d38b0083471a7c46b406b96020e6c0178afd01762c240188033071210a4090402f81762c2458091ef1672120c0d1806b15ca2554017406b96022c5405d8b0923de2ce40358e6f1639068e58a806b163a47bc59c80bb16122c044f18adf1cdd01a62f4887e805f2c0403581a315ea0d5c05d8b09076201a4018802f073603dc80d8136a21f10e4887520788720dcc16a84cca03707140f481b3035e406a8f7c011002a004c58a806b163a22cc3278aaaa3cb1a9c792501b81762c2458083b1002a004c00884cf1d4610a480d51cb857a109a8d6c9a9042d46a62e18784a2e3281c6f28e9c80d7004400a801300d62ada802c9b104993d6618f84be80d745c40358d6991662ce227fc2bd1ad10c9634a873880d70c9400a80130022068c57a9171200a10045388f59162217f4580835701762c241d8848300d62abc8d288f51c163df427f91a793ee0e6227fcaef15d634dc52d843d004a27844f18de51c36295c5048d3d11ae0dcc27f919110e20b7435787fe93ef0054009801103462bd4802840114e227dc58051a5887a120c1ab83b115be2b944eb89e312aa0dcc1cc918984de4642882c69f0dda483474e406b81762c245808483002a004c00881a315ea45c4802840114e23d6458885fd06ae0ec40358033116a29d4121839913c2295c3a0910493ef090c8c44325802a004c00881a315ea45c4802840114e22c041ab80bb16120ec423f8325047e0e644f18a09240e2ce48c88aaf234a29b435d89f7099946960088013002a02ec5848b010762068c57a9005080229c41ab823f0dda3bba8c8c43d099945c67ac8b11002a004c0088649155545361ab83b10902040c1cd511b841a4692751c3b108f23a8a80dc42114dd4016018802f00222c9609d813f160b06c408b4a1391ee382c4bb49f7802a004c0088429087a2abc48e88e88177004c00880150176446a156c8d7085245620fdca7703472c5432a8b0c817702ec5988b150c8a192c58e8b0515e902fe2a388d48177068c018803301762bf422583888177) (q (ReplayFast.packedGroup 6 0x172c50e536995ba35029b3c48d06be0e82084c109011d4d962fc8734a6c7076c39c53619fbe304a9afc8d31bc239b29aec545184d4d6e450935985c20d3a9abc0890e5a07847f488a4a6ab3cbc6f092ba9cb7146c72d535394ae2b7447e5351815e24ea9a7c6f711ee06a4321534d811216042bc815d02ca01cc6b08090a697304c9a4d2bb268f37845ce53459b8a283447b88f30cf20c2c2e08e98a687146c9a0c53f1cb71e7472d533f98260d7c6084eaf87623aba99ed0e111a54cee62b821117e940a68148bf2a6730ec41e28bf2a3433054609842d23414cde0de84b6a66b01b436e533398ba1fc462b5331818a059a997c79d0f32322a996cc271832308c4a68c16a657313c0698bd4813b022400b809ca6531d049944ee38e823b8a994c7850f3e1e646044fcb9f96325c34f8cb8a64f0ae420f5325832211d26b9cd731aed4c8e04480190036005c55752b5863a45b294ac65d17b945b6044916c9b971e7c6e5405386d2014a03ec26d00f9019e477806680c70da4031525d87764ad2431c089030a01ca430c8610132218a73ac0a51ce9014e136805280fb23bc03e420f8056083a6fbc7a91bed35be01f8d6e80cf0da4033496f900a25ba031c8ef00c5447e01e911e8adf15bc94a4e9b87623a6a8bfc3cd22fd073e05081cea2532c8c8944b01878a2c02887c3c5221d172640c85c8a0bf1ec492e504f8bb6413a3dfc7bf20bd2b6e3cf8ada8b7702942dd51c787c6471a5dcc4fb177101264598048a1bf0b4c86f518b862a462a8a5c1ff22954c860448019002e006c53a531f8112006400b801b15654c7606f80c69c4b0224712516d803245b298dc021045d4c6622888e8a62f0d7c1ce4ba1891a41d2044c08917413d8e00e82251ec54c5621e8f0387623c0a989c91f11c94c460658376978b49bc5e2530f968a107a3bec77d1d854c3621980bea617034c1da8374a61310b4896530781d64c161fa8386a6071a5431353018866235297fc48324754bf69178a8ea5f724a487552f983fe08c297bc2bf0fcd4bd6080839ca5e703ac1c44ed3887a3b4c978cad111a9393e6bc8e4e9d7f11e475f4db594fa386c6da4f718fe23dc2977c4cf09aa0bf419a52ed86ae0e72918c74503da1d6a54eca9d108935c66b8824a9c2f20fc47a830725c12ec61ce8e1705050226044923117613a461ab8e90a5d714bc00f80eea5d33c2447a52e785b20b7c26a52e585ae0cd2971c95b004d4b863a08786a5bf1fd469a52dd89061d043cf82431eea1e1a78ec80711d53b661218f889aff201c4724bc5907621fa044c08917412ea63f78d7e971305e426740899db23c745e288c701122ea432a8b88a5b710f496cc35706e94b5e35186a11ab540662949018a5ab0b04969c8670fcd4b4622092cf8d62235a966c95509a9022645b8088a597469473652c98ff20cbc43d52bd8cf2234c2b192bca58f0eec069843d06ae35cc95a52c59076124c47a52c3844a0e22960c83f11e939763de804b07a2397295fcadf11e54af63f787e4a57710b446a52b981e20e2295bc43f09994ad62418d76a567160434552b186621352957c7bb1da94ab616c84cca557243c47452a98fde21c4475842909994a9e0b28424a54b1fc494e8758a5472a2c5708ec2817702ec26752a18f463af294fc1650d214a766bc8ad311a502a652b89e11aed029e30290891399022605480a7011203028f1c35b23c54a6e249883b11f5030609f813d0182045a94cc0eb0c554a5e3ae88ad06ed4a5640785270fca17642875293885a30ba948c34d11414a3e22b841e8c8322bc32051419a5e450290fc1931d06007c0784b5188f20d7c5a8921f08214a3615f87eaa4fb0e1c1c1819124f94a261c1928788a61154039527f870e0e0c3b6876f032216bc93ec2f300e52a764a58a9c9ac31f7c1788d611c85357e15e8d5ea4f349e4345868d0afe058c5ca927b857a107c18f87e6a4f349cc15e92790d1215fc21081c1172949e63f286910bb6058c5ca5273884a1a243f5526f85fa49fa936c8d311ae1fdc21b8d34a4d71084213819505ca01ca933c7510ffd36fe1988b791b7e21ea930c5b1032a01ca897c60b225d497e92c86d11ed2386492dc45911cd425e3408679034a05cc84b525991d2239422d8e1888d3352423488e8a4a718bc3b48388a49b29fc4eb8db10eb93ad63fd8eb4972b2e5400c801700362ac2923c34d11511c6e38d871511ad1c6e56b89550e35491647a8e0b03420bfc69b5243805a00ac3b04af395e62e1c4b452418ea236c291fc0e501da05a286ad0d50d1929de5c480190036005c53b523b86ae0ec41cc523996820e641cd824301fe2f928d0cbf1184630446138c15213e304a5a0ccad23423142008c01116813f060088fc0a02b004480a498f8022263a5e6c01117990276008809c9bdf00446f750c9802243227f3c0111fcd429600890a495db00445764a278022289a25dc011097543a600890e8a1470044851516d802245b282bc01120ad42560089094a20f004488350538022414a836c01120d902460088090a0a300448284b6980222da2047c011011d010e0088042812700440494045802201127b5c0111ed5209e00888269ed300447b44e438022390a7f4c0111fd13d8e0088f629d2b004474a4e8980223a2270cc0111c3137ae0088dea9cf3004473c4ac78022) (ReplayFast.packedGroup 6 0x51ee45c87d4a8f31cd468154778eb23362a3ac5a70a5900ce049803323e951ce2c99174a8e305740c884249a7734ec1cc4af595ea29caa37c0730af24142a36c7e710123fa49bed28726f951ae0de81b7084d51a618d84bea8cf06dc0628116a8cb33a434f8cbca8c701bc0388472a8c308441e28282a8bf24b49b64dc18f364b846e088c2a8bb196c66a545b8912122c69b511784560fbc1c54ac7924a445c563541f8032507a2e9c92d0ba551662d385ad0e7d515e25184f2a8ab119c40f88e6a8a743547a28690a1f751443608cfd076e21ac21486270a56373464889370f72230c55d8e1b21f60dd2a28c6c121d223944068def030e0644a27d0d50d223d14317544d914a227c18682e10f9e0d3aa25d0511fd24502a24c07327de4fd2a23cbd30cae30daa22c3671459510e113838aa177051c85d544187a64452a1fc7ef0fce3102401c061152e200aa1ec433260250ee87b8412a8730f941d6543780a20a6aa1ac7270c4d50ce2c087e4a863034c05f542f80362a62a16c6630cbe2f62a15c43d099d50a61f49035026d509e24d8420a84b17e439f542386222292a10c5630cf1507e00b801b154d5076453889f05da0d3aa0dc9a912c9213e4278917121150662c0938ea82f006c00b8019156d50566f9841328271a5473b54118b6201caa07c073281b14ac313540b9bca3ec2a04c2e906a1501e9c9862aa80b08941c354039bce37caa00d03502794ffe116927d0ee14ff681a813aa7071bfc9c153fb87f6078c09c4e279c4e1c8a9fcc2e7083d4fde1fe84ed09de0d1c0c78072a7eb039c1c253f38d3e19fa9f8c89b11220bd29f7c45f08ba01ca9f6c5af00e54916346868b02ba15e403949ad887a00bc2668373240e09bc12689ad042d004e241877f0e8e004a8f4c43d14122b4456f9191099e34f474e82d9248a05e48f44325887a282456884cf1d3a071419253eb899a388c1b952ab8d964aaa1e1c3c317ae0ef45e943c387aa0f0c6184d978e7e365c39a481d9d2a20749f4c8e711ca1b4c5e64013887a0ec41ab88f515be2b7457289d713c637944aa839907363a7469e920706ea00c40be859b00254f9e230838311ce390417885b110514f9648f90a4a7c708741c153e191d2239440ec81d17994f7e5ac87411be14b5e2f9900890df2aec55c8de51b8a4a0496b886f10721bc4479486f8922479c437896d24d94b5e55c8dc525022aec6f291e711ee382c379896d1a6e4b5c93653dd90aa00626d9c4791b654f6e15d8018931311f44c4425f84be094c3ed53d98e6e226439c53d7884a06e40b453d5889e113403953d391d64f4622d93cf88b201ca9e6c8e911ca116c6f753cb819218c29e4c5110c614f1e48692589dfb0e0c77e8388a4bf248492f53c597fa0f4c63453c38a7e1bb46404e9991ea382c74c52ad85be4ab29e0c3b906c208ec8ca53bf8566107a9dec84b109a005a9ddc7e50fd60c644258feea773037c31553b7a76e300c3d48cd6a76f1e6c3da8c049ac3337c3da8c0c811302246b0526181124982935c08924d549f6044927ca5130224944525f8112497a92cc08924b149fe044927e965b02245964011811200427e0c0891f8140560449014931f02244c74bcd81122f326f7c0891bdd432604490c89fcf02247f350a581124292576c08915d9289e0448a268977022425d50e9811243a27bfc0891efd415e0449056a12b022484a51078112441a829c08920a541b6044906ca0a3022482840198112006200bc089002d006e044801a9ed702247b548278112209a7b4c0891ed1390e0448e429fd302247f44f4381123d0a74ac0891d293a260448e889c33022470c4deb811237aa73cc0891cf12b1e0448ac69b9b02246e64e7b811239ea6b5c0891ad536360448d8c9b2702246c9405181120142039c08900e535960448d649a9302246a44d678112359a9dac2df088d3db6212841f03723db29d9c7410f361d629d8c0890d861afc03953af831a3eaa9d6c3c91a594e6e075939a828725940a18970846b0bbc11a53ab878e294a9d4c089179a239c9d3c2f1071147d6044801b23e93d3604487050e0e3d329d2c08904563b6c3b785af24f94e8e3248cb6a74333e42418c74a73f30ec1218cca9b670ef46d9539d8e721cf42d485f89b6736cc461528781124a1a9cdc0891f560e1c4c7939985de4e5e0ca8470a72b0bcc178838aa3d726044cd4b0d811235243f34885910a2c327f7c089003647aa7a3cf8d10f138760e08fee96633d1c8fd44c58766090c3cf874104221d7453d8a831b4235344de8dd125c21e241cc839d166209fc1b983770b8a06a416b84c502f625b470e539381121b243668072a7231afc34848fb890623ea766c7ad1d994e3e3f587e506320b029c6c65d17a94e2e0448019002e006c537538992061f92234c08908d22392851c089123e428a9c3c2430f561e22808c3fd20214e16010857d05854e0e044857900e61af40ab868ca66306dc99848958e72225439b5381831607929bfc69f11a54df60ae8424a6f70adc3f353798ca6305a9bbcdc513994dd64969290935b26b44d25373982e194c60d53718486091c10a536f887e0cbc266536d83c61cf26d9cac512aa2ae46a68abb13de3794216835f1be64aec8f39075082610442cd81731a6a00bc0f98db292c319fc33c81a712c14dae0de80c6943b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc45a88c503f2527aa5ad5350589528e3c794b1051a514c0b295310d161b7c20c815d083a53cc23b85112a6654e425f83110122149403982f5294622d410287972969528e10286df0f2e528ca7a87dd044e3094a909518a9eb1b7c3cb87c929e9528ea518ceea9eb53d41195539896654de6a2942eaa6712b4a9995358df650baa99c8b7058954c67a2850b012554bea649148a6774cec609552d98920edc616552b8cca3322a94c3b71881549e31594c928a5548ea648bc0aa273224666866717cd542ea40868ea9c30fd41c254b78b4e17daa58c78f28a606e4a40d4c90c551e3ea85846f29c252c423794cd051a11dc28887972a26548ca5b878f0dbe14c400d86fb116a5202a92c017004552de146950b2962548ca89846f299a53e423b85110f2e1f4c3e385310a6a006c038868b0bb608c436f88c5114a52dc1a7552388de5334a8a868aaa2711bca668d452a2552c6a85846f08ee0c7c24e84b3062212b4348868b083223aca5855219a4231141d88c769a43343469054b993c6253c4618ea9188952c6a7c85110dbe547c9cf88b50f2e33cc3eb94b111ee527456f82052971547e36f8797114a2314a8c8cef2a3b546c63383bd1869546e324865f18fd546667988f715be253c4618ceeaa1711bca66950aaa2f196c62a4e358036005c71a8532aa2b520ca89c01b2a23005c54c550f92462292a86d19911d5542e23794fda9fa1a42a64c0c3299154263ac8aad1af252ec56992baa903523c67988f715be2b7453f8de519e240c4a405507a0622352a82cd3325754e367ef8c4f271a3152a81c54519e95406651865b19a553fe3248cb4a95b41ec4618abb14fa52b2a7ec5310a6a007c71a54f98b4e14d2a59c5a711493816037807108e10a3614694f3003252cca3d94d71c0951ee3b394ec9c0b52cc14694f3003212cca29841911d63d1434586df093a0c4418f84770a22381445a947b2963523c3cb94b10fa653e467854fb94fe1d62a7cd03119e623dc56f8add14fe37943ac88d529ef31bc21e8c20a8f722d401088c528f64f8c3eb547b914a169c2974e05a96651ec1468f450d161b7ca798019095a12cc24e84770f2e33bc70292990f2e33bc36f8cf311ee2b7c688894f1a1a230aa7ac62b01d633bc702ccf31c0a0f0aa59c28d29e652cc00c54f3838206e434654f1866231baa51d48f294653be64894cb8ca632daa59d4d7012a51ec00e94b328a551ee1468021299651ec3b394ed0032058c0e0868f1e8a15e429654ed863653ae15c8202a9d312cc25a8018a9cf1b7ca478cf319b223dc56f8a7f0eb253968188cf0a9c732cc3258bea87870f0c46154e191d6106434854df8a8a33b2a6ec9310e69536e47b88f5292e20cca4c54d998be313c3318bd4a9af0c7c18b87e6a9ab303c67e8c2d079a303c6758cfd17223122a69c6fd1a05528e47b94a315bd3e566e28f9519e5534649688a4a99f4e8c65254cb804214b403785a1299653360e081b90d1d532e00e81670d2153260c28166a98f1f44a61412d825a18aaa62cfdf18c10b1668c8996851b0b141468097003a4354a59c167030a18aaa44c3591c910b16010947b0ece0b142b8869c89c3340c39a84e10e6d4e7e64e8cef2627192465744d9993e17f465843a7a73e3002162d47b0ece0a3404c809700420074a5984c1097a522434e83e700de01c40b3868f0df6176c3f282c504060e9c98987d1206a13641c194c39fbe316aa44c28d29065222a60cdcd11d552fe9f794bd87b60e0aa5dcc510bfa313aa44c09700420074a44868e89b3518c26c813d1ec552ce1468097004200741d4948982ce01bc29654818eb2234ca408c9887531c14347428d81320a3486a841d29121d9c3e787c107515226146802108ee14443cb94890f8e14bc03885a10b4e4a346a2868b0dbe52cc10294b599e652d4a5cd48f294729fca5154b38d161f1c2ed86df251a1f4c86a841908ee1e5ca5994b786a652c2a5acadf11ed52ce3e387d3013211dc3cb834f114a232c1c194b199e623dc56f94af94fe52b666c94aba91e1d7461294a98422301aa53d079118552961f88faaa9471d7466c54a1922a1cd2a2ed45d19491e3e237868a851b02643c790d5083a22d41468767291b1f44a48428d8f1e22d486a841911d60a34288948d0dbe17549468797293f51dc67853e387ee4f8aa3bd48f206233b467994771f2952761fb8382a91b0084a46868a898b337c5bf8bc719d230346238c2b06ae1312a4dccff196a1b946695485a9321514a428caaa933332c3728caca92f33e465886e5199d525629f8c88a927339429f8c8aa92322dc1348202a91f3d2466c547795be1e4e53f94768753080c1d482688f1f0a3404b94890ece1e3c86a852b083a10640ae820300e61e4412f946905ea0d1c3ed478fa90652243b3828d004214b43c985a1251a1a3c430841d0f1e080aa44c021291252362b8852ea91732cc3728cd0a9134a3434586fb1a3233baa43c8eb11ca114449b54858dca3322a41c6fb1a0552063538cc8a8ff0e0c1c483f501e10a36459828ca8f700842985295a52a51ec5ed8651192d51ee322864b17c14a56654929519250a36a3d876728fe4354295841d0832057445c87db040601cc14682f4a8ff1c14010852d0b421a2aa3ec35717211e4e3b380210a5a16842d3868f0bba10742a587930405) (ReplayFast.packedGroup 6 0x142c3f594d71a5e107434981c12b3d578661e83b71841577e15b87eaabbb4fc417a9423111a177400d55db8f9e14baaecc6e51999560e0e09582a8f7026404a947b0e1e3b2404854d5989230b41ab94d4abaf0264a5b9422abab1fac3f3857f106223d4a0f55d3996a30ac6238e9117d92c865908b90aba30acc54c55b9a9ae0adc3f387eb2b1715fc43344e1883a1a4a26bccef199a196c64e44bd9ad6116487444b9851a16b4ac5876709c2535cadc84bd2b8e1f4434e86b70c4a22dc25c84d72b9f3f7cae6cc552b973134ae4c64d18a112f601084bd209e070400d55c7851a5654741828cab8b553c65b55c38d061f942ed8866ab7f3b0c62855b989c20a34adf88b32b7146868d08c2aab7f1a0c48387e4ab73138414684bd058a56d635b8e82ab37317c7928c28ab13005c53b864b156912f600f858109791386ac58767051a16b4ac481c109c214a4adc95bf0f9a1f44acd86fb0d7a006c039831706220bd4ada88b727de12e2acdc1c12b3539e648f8e78ab83303c616861317dd3d567ef8f54ab7f562c27095bd8a524e7aaddc6bd00e556e64829588ab6f5694aad86492a9e533aac4c28d2b121382adad5a509ba553c3238c4d00ce305aad9c647182d56c66508cb30c8e3232ad6cc4f189a191c62855a39946566664786471969531e0c9819507111386ac58767051a16b4ad186b70c4a56b4aca84e10972135ca6344e18ece531c2709598ab23025cac855af87ba0e1a6e3cdc7149956b6ad188b32b2a0a32ad5cc251e4a316aad4cc5101fe2f52ad1d58b0ece568c14655a784060242ad2cc4f194a019c60c55a38b5a1a729b6c91926d9538ea718ca0ab430f7c1c3559f8bb6006aac6c42b2b195676219842d1829565e063808eab1f315c6f98c6eab170a34ac086b72b1e562c0e095972b371c3c04c88b70981508e18f9422ab3322dc25c5597851a5604acac6b705891e3e3c78cf0ab2724a40fc559181321302ac7c9052b1556366308c4718f233a467b909f1819544600d80192a21562e14695872b13007c28584bcab0f0a34ac2c5ad0a5d560e04b81b91e8a1a4aac0c28d2aff16b429a557d86be2ab2906d20d19e512f625e8692aae73d8446b527799e253943c7d48f0f1d3bd66518cb50c9233ea3c7c8d30f262b4225ec1890372059a146c28d097a1e3cab9876729ae3bd429494f30a5655f4abf957501262a4caac87cd0f8617e443387e7056e01cc462870f24ee18aaabfd57d29ae35ec922868d01260adc20c87e705ea22343c68866aafb241492282b712061f9aabdc5a10fd53bd6abd81c10f1e12f4ab994d72aea55f414695630fca176c00d8a931dea5562abec9052af712f4ab9876725661a2c2bc869caaf34a1c1c455738f1e12f48b58691083a1faaab7ccb72a6f195c5f75535877a230a3c7c78f2a6a14a414694f3097a535c8a0904f002e2a4ca9b84c1116e556600b8032aa6f54d4a7984bd0f1e535c14685292282413c00b8a930dfa2adc3268a1a9deb1f3477a5535897a535c14695350382413c00d8e34aa6b12f414692b31c6b558ca9a852c8f1f1e3c14684bd1c6a53cca9b801729024352a9bc28d097a53cc8b5869102ce01b49c75141a9021a323c7c4bd063e45043c75503a0fa2b7aa66ccdd19fa33eca818ce69c6b11bca66878f1c6a413c3454e3588de38d4348553580e24e3a3c7c31f0fc912f6146878f097a54d4294945302ca2a62a9ac28d0f1e1d9c25e95592a6a55bc3e890352ac64a7ca9b88b7097e0d4c54c801b2aee1a4437d90371f72232409d9294aa6f4a7ca9b556f851a1e3c3b384bd2ab254d4abb95752ae655baabbcd7b2a621a2aaacc099062e0c447a2929f0d22024420c815d0a4e5562abac0170baa4a7aab9d483003555c694f8a98aadf2aac8b4d1691569559e01889ac897b54d4a9384bca7734ee480f547999c620cc676498fa7de3bfa270c3db131e0e0a25ed479097a54d43c7876709c2130404c8f452ace1f343e886912992135cab6d4b519e555ae1ac943caacf51e4a9a84e1098202647a284bd0f1e1d9c23b868b0d221b7ca6484d72acd55a6a53955aaacf1e5c6128cf311ee2b7c4a78cef2a52230aa8ac38b29921a42270c4bd2a6a0a3425188b72a2a138434555659a061bec00d8017282e192455a4f97aa363e5a270cf450b96138226ed5491949136e26e84daaac71684285852caac331644198c5caab7317c67e8067185151e6a9a952711662414480868b1e8a172ca3c4b41986e2d045fe54a3a7de0e2225ed5350f1e1d9ca5184b9097a02647a2955b11d61a440c394c902ce007c1d1838722923d9c296555fa0f6230aaaecc5f18520d64209555baa6a528c25e828d06220c5c3c787672a9a14a429580910c560394071846d2ab30bd40395557aa36319aaaacc6119fe019c6155553993a5524aa795518c8e3222aa7cc5100ce306aaa6cc9d2a9732243238caeaa9332443238cb6aa8f546c1e48c66aa8b33bc768c6df299e546c6278c671da22feaaa1c0e1018d528e48294a2aa833144a9fcc4d2a7b19545ea553b98a254e632b8bd4aa6b025c7a294ccaa670d642158412a96b30940338c5aa9633f7c63154a391761a3434581b91e8a026425b478f851a1e3ca7994b128a6059420c815d11d654c434594a3093a1284a5a953529eb1b7c28887970e1e40ec2ed85cf0a4a)) (q (ReplayFast.packedGroup 6 0xf761ee8382a5a74854299879725a65984b2387c52cce340c29593ef1fbe571caad56679fea59a429593ef0bf255a4aad8ab91b8a59ac34686df2cce18aab36c2eb08e559ae7fa818708e60b943f3885b006a3d5ab34c52d2c82169c01a5667a67e10a4064819108e60b943f388312cce23cca9656679e4209ec616566591aa235c2cd91750ff20b746218b19184d598e8f99174ac6b558c2968e350fca1facb17806f003a58d404b8866acc3381423696470a5a598416254379f062cdc631943719f159863c687e705ca597603980ed280d591e9699215117d50de63d8db318914b4e45e92d3242a14cc3b3828d2c8e1f6c1f1965d28c65984a1b857f0fca40f43455661812e0254b0e88670d1a1f9c0df82e523160eb2b23d2d3242a14cc3b387db2cba518cb2c965f286f591c8e3c3e3002e095c8e38341021650dab2fd6590dfe5874346565da7de56bc2d095f4acb729bc0338a78acb315fc37d868aac8f569c9ed82e52c8d569e3f392b52b4e219a01ac6ff00694b4e45e846d1c0a485429987670a5a1f6cad795f5032203942bf847105ca588c96954e3882250b60d28150880f0144203829a85b321fc16c8878a59b0cc49668ac49f3b538ca168f9ca56331c49588c048eef10543bb8412ac97055c03955238a7e1e2a90ad5230e0e1a3490a85a12c9606bc04b85f90e6e0b12b25c707012e485434685a11e8a2124af85523ac960b1437e95230d19595e00b815b2c3201cab2ac43d1895594e4248908aca336b457d4ff3830e3fcab27c53f270d59366288c3718d211e45a0564b9a061bf4ab1868aa017324c8058c96a1f3064487c564980da056cb23c091058159160ee8136ac87317c6058ce719ea31dc78f8c448cdb19b46545641aac638d4b178018ac7f506c10a563d98ea11e46215639ac7230d2a78d4f1180558ee1af8c4484f709ec461563988f2319a824d04918b558de49b84612985585e37f9616ac6b059c9ed85db0d1d58ceac296319836195c5e855f7ac5e15e4af987e7056257dab17c7e506321faab16c85b2be61f9c158962babee18aaac2c3b7079e2f4a700cc571a8230f2299ce012b0a14cc3ea562995ba410ab13d6251066310c8218c5cac4b31648218c3e95eb005c991932100322bd4a0f56238562588c04852d580324b52b11c2510405588600b93232642006453980230fe24ecab0fc21b0405587604a88672be1586e04a8866ac33217c15887e6a723058404745498fe24c02299cff50a6645ac29795810fca4e44037885b03763d5a299cff50a9214cc23780710fd636bc9ed938eac2f1a3c39b81af02cd58561138382ac27194c6485611987a1514621560f8a8a31d2b06d301183d1e3e3c79453277218aab05c2e5071158266258483185d581e8b58daeac0b318c67f8c2d20cf10cc20a4d4f8c5657d42bf95f32bee0ac417082e3002e507c990938b29a229c45558fdf297e4a6455890671a9d2e462468b90abe74f6c3f35585ab0a57cab01c2b50fd557ceaf995db0b4214c4b00d5f50c5557c60ab81612be201caaffd2dd172957ceaf98e00abfb090c6e055fb98f631a47618c6cabf3361c8fd55f780e60b040718090abeb1a2c9dc8690abe745ac3ec88470fc957c62ce808eabdf53241c4533f9e9e4cfaaf6ccaf199a483471655eb891a30d2af1d45322924ee60dd94c89fa30ebc7e84e01ab024ee470095e30a6157a65ee865317b1578e37d8f450dfe548c34853b9ab0245ac297853100de16b49c89047277233baaeed0671185575e90688f68cbb33445f5865d1941343668695211821571e626866518a92d96630848d188d2c1609f8b65160a04eaacfc68b0f1e11baac3c68f0e6e06bca85558398ae11f46375581a2d614bc2d6868aa9eb318423e8c78a41b316c23e8c72a21308446154fa5868a22927abc01702cd380635b85488f1f1a2c8a080971e891a9637e82c4897311e4637428d8f2e11dc14685ad0972571c352850b0a12567cac1878f0ece14a43e687c30fa222dc45988611c0201b47ab801b097e3e9422686dd0df61a4c2ee841d0bbe0bd4191910919e547f66458cb10caa2fa2884d47911ea2b84552887f19d93d5e34a84772bc610a420c84590d261b7c678920d11ad380681a801f0d2a11dc6b5807302ba064c0c786bd0d2655e467986df11ee2b746f28ccd19e2309474e8f57022e47f494a478f89721a94acf95c7051a1a5428887972b021b0470094e5116a1e3a700c4b92b8e1a941469581116e4ec431286b72b3e560c01087d31166380425f844d221208cca3dc3f3070944261469581276212e4ae386a5116e567cac1850b0a1222cc35b8e01097e1b043618021003e53d4aee4e01918a575a534c6fb0bb91a96ae384b9051a16b4af286a52b0e1d9c3e1869d276222ccadc46a5851a16b4ae395e5097211dcac387670f861f4434e86b70c4a4ec4ac19579116622dca3d84bf089a29a43438c25084a33cc15994db15322b7c06389e301ee3334620835707360ecc3524a6988ee1f0c45b88c9118a4ec425f844d0d6e17ec34a854b2bd21b7c342842505c213d40e28cf31c0229a466691090e4557a643085dd1d92579e00c8a98a8f712e4ae3828d0b5a561c3b3869d11661adca3d55e58f9a14baaf1c31706220bd2aeec693083a106417a889d2bb9571e25c95c72b3e0a34aca939eab3f) (ReplayFast.packedGroup 6 0x11c46cb868d05ca40f43f3556d80661f0c3e6876728061a7474196352ad935466a88ae4aadb558c74187d10f9a1d9cb16956d2ac61d9c1f995f5070d58b63e887cd1c0a55b4afa8388ac4f334c65a865117d9585e8b5852f0b5a5802af1ccd7180a31c45ac8c22ab93300c6378f1f187956d664595af999e1934658558d8c9a32b2a97c66717b9545e6388479187d5366ae48c54a983274c6a68b9096031fc45805403916600ca336c66d19694ff6ac68c78a68f0e241c183f901e14856ad28fdf2a2d456e3608f3ea1f74d1c6f950579be637847974f5f90663cba7abc3f11f3938d6a018e349da3589c6274e3591860f4c093403380660b125c8c2431ebd14ce46b959d18263a7462544e5ab3a595460940c5aae633c2019d5b50a66485401988e511d6031427287c10f8a58dc29984e50f8a1f0490a80c50066239447584290f2e24945c8852b117a2f3482b8f5719dd2e463e287972ac633bc768868a89cb031467782c5242a0314299803311ca23ac49089250fb61394a2995e30d163d1404b952e89cb1d9c3cb95630a5a3d9c67984e528f2310449b8ab91b8a3e145c888f4926f54d4aab44e5abea56ba062c533242a00cc47580c50f821f142728c5f181633d449b8b2d08c23f7a49bccfd18be23ac2148c77066222f487d8c4489cb03147fa85330f8a1f0490a803311ca23ac3cb8e35126e5304230846308ca13942d0852b271e59047ef801d036e03d49fe94d89c6b23ac21488e5124a38d42958bcd20ae22f47ab50fba25a2d4450282a71b8a1f9c4188f849eaf41ec8c088c3158a255487d8f5717e943ee0338c1517e211f4a20505798c633e4616835921f622f46244e359fea558c2968e352c8201bc2d3801d2c2d3d5e6258c2f09065102062c533242a00cc47584290ece0a343cb905704da1f3cb1a852b179a37340628b7b18be32346738cfd19ea30a463b8cb310660d6423e853f1e5e2b7c56e89d7148a3b9c4f78e532aba104445581410d1a1b7c3219149017203241bc82cf12710316a7780c5131331343298c50818b23944758dcd126e597c5e68429117e03146118c711b8e0d641e4898922b60a9c56f89570fcd031638680c51186187c1d7914901d2037c6a7962300e503166e68bcd0e1a09b42148abb15822ae470d8a8b1b8a58ac36f868d2332061c7ab80c5015e01cc15883af05962c344188f2f18d22d4c6328c151ca624e479d562b973a45dc479505791ca23ac3b387db111240e43f3956305ca415c0c89148ac4f19246284d5192aa316c6788ccd18e6301c6a88be6ac0b227427955fb8dbe1ce230fd5e910ee187aadfcc4d08fa3192a6ec17909a9353e8b6809d075900ce6a7803329b9551e9808c22aa2b54541d788c3157237147c186df2bde1a3aa6ed527273d522e1db8c24a30b551c790518198ba019c613516fa302318a7b9cc6118aa1a9c6274dc798b211f46384d4f8066025c7a28dae836f06fc0db4b918906312a4c7d48b19f906de0db868e8e3746146524035ac4e23ca019d2150a661d9c14680330f821f3c01a852b0e1a1c6c4c78dc717221f9caf9916f0d1a3dcca5b870d1722353c3f34f73925a56fa5c8c84d277a2e5400c93212716507c7f78b911555371e4c78533006a485401987cf29b91c6e29980350e1a14ac90a80330f9e1d9c146898f2bf652dc38d94bf1ee61f9caf9916f0e1e1a3238dcdc712661c6aafdc70d29ba24b4a5f8f730fce57cc8b7868d2b7f58ac0fc82e5069655a639684f09ee720c442693bd00324e2ca0f93231fde15945558359079a10cc029915b1ee553763868dc72be618acafb9437802e4b4eaac8a92a2df592482b82b11ead371e418884d277a4c7c00c938b283e3fbc8fa8a931e5e0f4c6e3498f8a6600d4295803302560b1238dd44d0fcd074eafd8f2f2b7e3152095c6ff0d1a57c40d7888911161cea01ac0332ac614b471a87e50fd640e42d3884b2cd64f6a019d2150a661d9c146879725a604acb3387c51fea59bc29585f903a600d4019878d0e1e1f9caf9871b0d1900ce38987971fea17e40e986110ce61e343f395f3054e00cc99f95692aaa556c55d8ab920f2379470d89ef1b8a594438d868d0dbe263c8b7962d271545be03390431821263e99f8bcb18c630b4b0284331e4a05ccb32471bac9201cc8e38f568067263c01940358f2e14cc3b3921525a604acb3387c51fea0a34b37852b0bf2074c01a892f0f1a0254af8902322de1a3201acff50bf200d20e9cefd2ad25554aad8ab91b8a1c6ca6e86df03a51c6e83d8fdf172e31546098c63185e312ca1b843d09061c6ab37d5630a5a38d4b2087e52c06169c8ea966f006a24bc27881b5035e1a3ab37c9312cd7340cb34c6ff0d1e06bc39d5667a42a04ac45f5661991a32ccb23c65517d500ce549809100655876074862aa5ab03a4a03470d8afe1c328e3c2b121ab0cf417a4b9186be0f045c84aefa7b6569a0e9cf83179650da095d2d3242a14cc3b3828d117a1f6cb1a812b07c614ac8e3892f15de13b41a0834700e63fcc0e990d525a9471e3ed96592cbe471cb0e825f27b6080ab0ec043008a2c52095c12b058907ee2bf81fa818b095c1d680c500864154af955c7985a0f2463d5177a2ee31d29c0d61d299104ae45e9215126214cc14696350a565964b2f85f90c561cfc9c0813301be04ac1d6825f0089))) (q (q (ReplayFast.packedGroup 6 0x2a46b45902b0ece2a44345857f0d1a058c92282b70fce4ad46bd96232c3e4b4a548d02b2d16491415b828d083e5a2c815868b0afe1a340b19245056e1f9c95a8767036e43cc1658d7b0f1a1e5c226968115662aac557955f15762ae46f28dc514ea02445328037036e29e43f388310e9a1f6c4358849154e57542428e9d1a7a23cc0d6859b0ffe2a444b68af9156d5a561288320ad2724b4a6888311e420ebc27981e30c3d5a46a558cd6ad1f51e44794fa590ae245c7d2568da4be0b12b45ccef2d1349c465756878d161a342d0815d00e5565e6e28cf328f255c6b3788f4a90733bc83d8f20a597453cab84045808601141d783b7075a2ac2879d02b248a1f7622c88ea8f1b1f74879916b0f1a1f92888c3cd1e4143ce3ee902b051a43cc3c6906ca1e71f748158b11117a22e43e290350f823fd40db90f324062394a43845108b2116c202924500e61cbc37f852b2aea505c0609111156943ce3ee902b162222f445c87c51fea06dc146879721e61b7ca4185a10d12108421382e500e6113c0c892cb037e565a965c6df2aea1594a0f8b9526463fbc965931ea9074a7c3f28aab154e20c483c8f20a1e740ac6bd90f28fbb520c81587dd2b0245ac6d781b70f924a7c54c852f00e208dcb3f96858df60b12b41ccef19b230946038c4104222c62b35c3b3009603fc5d847dda90640ac146945302c6059454c87dd2b020b1412a86fb003259fc15c82952cd559fe95c825d0031520e81587672906514c295816302ca057403987912cfe5a061598202acff024cb3f5483a0561d9cab1929f1b5e1a2ca41967f8f224ae454c567d83c659ee64e9679995e59de3258be6aceb0a241905109a2123032b39d3a1188540ee6388483187d0dc615f8426836f40ac14681b706e216b431293b11f5b4a1c7d6957886e306dc31580e52cea40ac1b896732b0222cc81d8371205606dcb399675253245ac9469512aceb0dc445a81b706e22f0407280ed051a22cc94c902b2ce639148b5852f2b0236bc03885a70df659d4b3387d3124e08c41a98d96aceb006415c841f089623146cb56738ece14ac4649288ace3112ca52566facde31021b8c1b706e24a647dd566f890631ca237cab91b8a0dfe6208e6d18e50dc60db862b01ca03b494c902b051a11bc1bf967122d614bcac08daf0b4e0dc437d966f0032226c1a28d96ace30a3481581b706fe18ac23780e522d61f74ac08daf0df643cc10e825525710dfe315846f01ca4a64b38916b0fb20144ac08daf0df643cc10e8019057209441a1841f06fe0a6ab38c7d508df0394076852b250e01cc237841e836f3a0c0db8530acdf006412e82b92cd71e34190566980324ae482a830f1149096e00c825b257155660b186ff0d1d53ae64d8649195940e693a8c98836f40ac14681b7253e1d9c81c87cd0f861a74037934706a64a7c45995ed116e1a4420d94eb0472080c54c54eb8f2e51fe6799479238f31cc6448ce3195e310429f91c6a0731d9c815828d036e4a7c72290390a5a01bc2d38bc91172340c3b390e3126240ac94f87352cd21bec3c892b915260244aac52b9a9d6006281cc2c520560a340db947f253e1d9c296806f17924ae42d380710f9e40e49cf5617990e52863298caca0734a7c3cb946f207258bc946883110961cd4b348fef263e47d455386df07a63c8295cc52d0b4e52846814bc988962f2495c54a18dfa5282ae8c84928dd51fe8158e45051a06dc3ed852d1d0e169ca3f95d1058957b694680932a61574649887350df64e7ca98c7e52c5e219aa3fd02b0a5a01bc681828d036e4a7c3ed876728fe1bf4347841b0fd64e7a237c2b72ba106de2d0846f250e1d9c20f84212af2059443182b7056654c2088c1b7022152168b596009aa333cc6a895eca05740ac0199616a8ef33cc6788ced290a51dab33c0910126023c57a566599d2337c67b8c0d18f2311c41992dcacbf23248d082ef0709596e2a28c56ac9358d467f4b01981e30b45808c7aa05700cc2984f9599e233b4a838f95159500ce019902b2c922314a285649a05600cc74188e52adb247468a540398c633ac67c8c0f18f6427c624502b80661f443e68767280655b481586250d6e4684a9355f7a67e31846748cf7181a30ac6238b65048620cc6a083b31dd9573e0338c2718462fc45e88c11048620cc1df848d1dda3502a93d5c51fbe4e06626864d18a9471e2418f76a34323241c3502baada14ac01987d10f861f343b394032a4e46843c788b70c56573c38693810d1a1b7c06485f91256597c39f81e103c601cc07780172bee471c4188429267e571481588f315be275c9fe806706ea2fd41d98c2ea7fb305c32a8bd0a343549cab6852b00661f443e187cd0ece500c8d093fd19e258d462d80672b3a309c6118bf1182a427c6085641abea514c7a2962d812e53229fec8b700654686386862b116e17e4462962d234257349fe80672c6958b6386965f0e7e062c0f280df15de596c5535527aada14ac01987672a4e0fcc9f78382aa4f55b401987c30f9a500cb168f0d2a4d542e2fc80970b9e542aa93cdaf2a4d3c36b17870d1e1958b601994030ece1f343e1956d116e14ac3e8962d1e8a025c2ea85cb0c564a6407681e50e6e58de678963528f235440e9563598c633ac67c8c0f18f63c7c624562d8afe17e446288c90c564a641c180ed2702) (ReplayFast.packedGroup 6 0x40d445e8cef2092519c56f9645129e5772147c8610fb65a1400d85f9051e1c3c498873e851f0d04275828f06410e962948021003e142c348904700da0b1c0c18daf23321e5c3e79685003655143e787c1068a13c4275888906420e94133446f983208445fd433b91d614949e74111808a142c0db8f35008a142c348815d02224f3c47541118d4a0442119c43d1dc90446022850b036e1a446d7811104664e7c0ae833b0a4a1b7c67894e508de10a49ea88d519e62b2c6e288bd06fd11be0ae852500e60a34b42801b07570abc20f433b8dbe007c3cb87670a521f1429388bd00e60cec943838317920ebc679846f19dd0cee6798cef0dbe529c55c8dc506fe0cec226826086770084ab24261855e4352119c1110faa011428581b702222184348815d1b5e0a3429387db2d0a01cc00d833b055e0c8412b88be8223011428581b71b5e1a4436f828d0f2e044444c888911360eac3e4823308361e34943844b0a4a24cc67986fb00360c8413091a28f1b10a43e487c10f2e4c9a119c3ab0f921f0444d88891132057436f8021003e0a343cb8233083e1e340388525046222f45e48cf32347547c8d19491988a120c63b548d98de39b461e478d8f1a01ca119cf3504652a4632b8bd684670084119807305ea1e36157968500350eae0ae83ab083656f4677878d15224a1a3c6c7970a22226c444828d0f1a3cd49ea478d99de1b7c49994ad0f1a1bec00d93f184ae0c821d5c89b11120a341d5968500364fc479a8072a90754a461253f1855e59d417a43ab87561f6226bc21118150eae3b385272d0a01cc00d82af27e10446022850b036e1a440ae8daf0dbe0a343cb81110f920eac26b844b19e622f48d18c0b18ee311424183b92a31468e67991a31a3f347c965c3bd07822fda8d1d66f2a31135e20f91a3061a135a8d1c02123460b0a1d5c111008a142c6d787970d2205740db83ab0f920a349658429264f22f4b4152cb804208cc96580730b4e4c9c42988a5277f0c3420f532780420b0c20f52cba3460cfc26b82f4a347006c879c12f1f2b0b8420f4111808a142c3488daf036e0eac0ae8111051a1f64b42801b0686135c20f92871e6b2a44677411182220b12548c525250504be2e785db11490446022850b0d2236bc0db83ab0dbe1bec00d80450a1606dc348815d0042007c14687970fb20d0c26b841f046a33bc67981110f1a5a4c2d393d482230d0c3cb8257064220c44458f21075e0eb414d8111025e1cfa3c6ccf319de3434237c46f1185135e1578319296601ca1d5c15d051a1e5c3b385290f821f3c29380732d0a006c157833f05ea4a1c22684d7117e33cc81a86df290620c445283210e5a0e941d5813d1f3906de6d7870d2c5e006a022c04520561e3454881b70d161a34abb96871e8a106c45a82ef01325234ac041b78f1a01140db88e51ba724745774da39e6a23ca577cc89195e193466641b7808a22cc815804515221e348a78691051a10a496588b5083636bc36f81b71f2a1e5c3b387c30fa2231445b82032922232411c8099061e1c3ca3f93d509e614acb3e41b78f1a40ac0db804515224b2c8a78691083605746d787cd0fa61f1caf280710b4e11d411b8aef01325242577c9292cd103be077862a95231e34022902b036e0a344758a912aee4efcb434a91a29e4a7c6d78a910e0a2a6499380189523453c348815d1b5e14443cb8a912596107c15982b900321bec45a947700e614ac68a4a918a221e5c3e687d30f8e14c445b862b01922a446028c2319ae5a4461f821115060d5c1d98dd295233094603948f19b208446448c41195e14fc6d1478d808a40ac3c690f31af61a2c346924502c6106c17788b30b4257942bf902b152259fc5774a918b4257942bf809115221f9a879d5a70f1b40ac14688eb0f1a3f949224a9190ce1f0c8b5478d808a22cc3c6828d20563e9c0228a9122d64a7c45a966695231e34146902b008a1f0cafc8f0c8f1b0a348158fa7008a1f34815916b253e29cc3e98a710f8e29d428881b714f208448fd8a7b1b8a024c04895810dbe36bcaf2807100de5752022d68b0f1a40ac0db828d0f2e2a4402290f30f1a0114146902b2d162a44aed870d2d2e4a7c8d19530ad2f0a3481595f91521468e37e91a2808b0a34815968b1522576c36f81b70f2e0112aedd28d0d120dc26c3cb19156101166c395db00de01c42d0929f1b5e2aac53c8091012601144618ab91b8a5756ae8946f283e20c44794d878f1a1f64548968b0f1a06dc815828d0f2e1c346c387cf2baa43ce87985a10d4a3486879868906e21b7c21382b7057a01cc0c896971a4255d2b4bcaab14f229d40118aa7008a58864198f20abab1a949ddd5f92a61361e3b38a912d1640ac0db828d0f2e57546c393bb057e3ecc10153bb8d4a1b7c9dd95f98d1210829ddd29f1b5e1f949dd8aab14f22a9c4189110abab2a44b4595a7a0560a3487985a12ac643cc3448427056e458403950f38d22106c3f54d878f1a1f6a690c1bf018d2a46b45878d205606dc14685110d161a3492290f30b4215fc15b8a912baa576c20f82b702c635ec22682ef2b4e058c6af801923ea4c842b288bb00463484b108d871a59575654881b72d1640ac92282b70d1a058c345857f0f1a0a342888797083e35ec22682ef2baa41b482a8018abab2aac53c8a7314ea29c4aaf82112bf1)) (q (ReplayFast.packedGroup 6 0x1d9c06280450b5a1a5414687972ac614b400f8693031201cc2fd8167035e3bd40e98d5505ca0b8414784eb1eae56da147ce352b61074eaa98cef051e0a42019c1d3006655fc022413598ee10f46144033808a00cc35d81d31a2900ce09a88b3008a16b406281d30ece51dc019850b026a3d543e88021003e1a54349818902ce01cc36e8097012a06bca9882c906aa24ac9ce435586aa0bd421488b7280633c4ab99479159637146398f2f18b524de462939c826b074c0228f3f02692196825916e826b51dc019850b003e074c06280450b5a1a5414687970d2606240b380730dba025c04a81af026a25bc4328d5505ca0b8449b891909e124de3cb8ef52b6222ecaab8ed11be634446f3893690cb21944848919117633bc77a8c412aae55cc6f3953492df51dc019850b018a04d4349801f008a06240b381af03a616b436e828d122a527c48442919c6a3bd209ad4770066142c0628693003e01140c48167035e025404b85ad00e64cc40e980210ece1a54146896f0fb654c41648cf319de3bd4a3c8ed120ae555c1a382f527de22fc07a8b1507c60a4409a8f9c92df51dc019850b018a1a4c00f80450312059c0d781d30b5a1b743b3828d0f2e1f3ca3f896f1a5e527e445873ca92b33f462f905718ed51fe349818902ce06bc2d686dd00e61a54a3f892d069613cc45f83e51f3951fe77a8cef1c6b3b4471a9556a8ef074c06280450b5a558c349818900e6577caa65277a8f233ca6a8d287268d29a6678878d2b2e2b2a446cbfb048630d23c6cc251d3a31ca2fdc0732bbe4e7a25cd4950f1509862f98a6883a712e445981d283cf089c1c341d3818a01140f381d30d821b0c34a85110f2e0984815801f0a161a4c0b380972a6249da130c04503ce1adc0e986c1051a14443cb949f28ed079e25c80450d6e074c9d886c3018a16b414687970ece14a42fd902b279e22dc4308ffd02ca1a1c0b1854b03ce17740488261257208e4a3f41e790c2152c2ee95e683a712e406280450b5a1f34af2801f0fa640d48b586b70d824ec431286c3051a14443cb869303a6079c9988167012e02540d794b710d204dcac98d5083cf22dc0f38fad19e632bcaec878c83cf24a41a593d509e213b41ff81e683a712e43e6916b018a1a4c02285ad0fa6579435b86c12762189434a828d1a5e3554b1795df1062212c44682e505c6006c0d785270712074aa56c7411ca5074ea6294b10a6637840e9549fa7624f3e8cc95dea34332243328ccca3331a1c7fe503d86964f5417a4f558f9a14d23e1c2e50fd504469ea8422818b044445980c48f1f3214655864d19911c9e6668c9d0c8a32ba0dacf552b49031602280c50d821aec68a40c5808a16b40628535022222d40da452789e2232c27541b58a4e01149d881b5207a2bbc02286831a5e1fa415b902a8a4f031402285ad0d6e14d2062c0c51a2a0114342828d0a524ec47fe902a818b04443e887c3036a011434186df0b5a1a5414686b70d7a1bec37f87270e5214b403995310036008467988612d1e2b746f28527018a0cf445b84f104ce0b9419045278fa2149c8cc41b5822222cc02281110f9a16b429a86b7276218943e98685051a06d4935965f298506d602281110f9a16b429a86b7276218943e990352bca35540fd82b705c61c3c0df81b5026e46843c75327989a2fe46438c33172231923c7cfdf2a81044625c8111273d12e6aca80448223044402286832c5e1f2c1624111808a0a3481585ad0d0a49aa022c0450a1604443c784b90d151e3e46288e4897312e4022850b036e1e3a3c9d48f0f251e3e3c7954ca57f0fcc1c147cb8df61bfc00d44b9822222cc3e584b91a29471e61d86a7186912e63e580450a1612e40db81110a221e5c29488b528ed468e64f8cb10c962fa2879c44b07e6468a3e5c0450a1636bc37d801b036e0a3408888b30d22057425c86df0a221e5c87991c70fa21f2ca4f51c7916614443cb9199116e22d48e3523399b248cc61251c799e6338ca738cd92cca1514b3951998f2e1f0c45b8cf328f2338c6038c410486471a879d0f3233148ce8af8c06a347107c18684eca333149c29a892b2cfa5162293c7670a4e09869ea826100e543ce292889b055e01ca86ac34509e112e6022850b0972044400f87cd2c0214d40379232897312e468a80450a161a440ae852500e6044445b8daf116606dc25c828d0a22435467988ef0f8e1f4c3e686df0f2e1c3c3c69287118a43ca86ac07312524f541a588c909d912e6022811109721bfc3e6850b29fa142cb0050499e6a411e3238ff18c962f6279acc7f179319845ee44b9808a1bfc37d801b0222142c348815d051a22ccb1787c70f9a1f4c36f879709721cb4aa689270a221494039833f055e2294418889b03ca4a6467994af257d226e9ea841e8973142c348815d0dfe1bec00d89270f9a12e4a7c873e8f1b52bc56f837e8973249c3e387d30042149445b873f00e6099c44e888b1fe10446022850b02221a2a147d3ef051e0e241c1815707e203c21d2ce1b06e50a3e8cc95ee82230114285801f02220a3c3488daf2a190a3e352828e858f12e462b428f851a0114088850b036e1a4400f9047051e01bc3c78534851f008400f850b0d22411c03682c7030601bc6d791990dbe1e5c3b383a5051e1f143c68cf31b5e52d445e951519dd1e3634895f519e6) (q (ReplayFast.packedGroup 6 0x50d608580429a4b34947dd53dd8c92313a3b2c765101e49f29e7c7470f0946866fd91a0a77706243494ba99c3637949808ba91b4944463f79110a73f230c96986650cbe47d431386b7183e0edc61d52d3982e0edc61951f598320edc61a519981da4e7a8c2c15b0d19456e3238e3519413a360be8e8ca22327c456f841111ea0a9c36b50d988660d6420850ad8e9242b2032c24100c93e7e35b92989f3b194c6574dfb8ec600ca6c2c4331d2535169ea9426962b194c65a437d8d860df24a2c4250fc21a4247fc8f711e659cc419903a913351e447a4791889a4fe22e6cadd1bca33c4258cc251a7a31ca1d4d49119f90a269d8868c83fb161494f41fb851207ec022877103fa08941d484b3096a12c4aba8d7a89632c54a1743a9808a1dc40fe8225045a0a240fd83a9250e112c2e688990b6612c447f868c89634a1c2b8822502ca058c20d84b08b9b07ec2e684270f22167c34845cd82ca058c20d8b15096322ec3e78267285e215c04883210aea22744a243a98bf6107c0b2815d05862c5403980910aea25ba0fec0450ee20a243e781fb168a351411785cd1b0e07f2148c357182e593c5f841fd845e00745a281fd096612c42508419051e0d3c1d488550b9622920fec1fd084e05740b182c91202006438282909203215c1a283208b9b1734480841e9a8b1f3c5a281fb05de088c9538d85162a4c3c147c477096612d41474b15962a3512147cb95264247d47f7828f0ac90a260fd82891b0f24541624d218caa29da590cc8f0a7e32d24b7c54d0a1d0a261448cee8be32154452429190aa2422144c0450ee20a24116919885131f3c0fd8b4505120a4411793b10b9a06547cf8073094216a42138fa50d0a058c9ee89088b9b109420f815d09661284a748073069e21542f888a485231f3c5a281fb05d20bbc111896f254e36149878477096612d4148801b10aa15ec45285cd21b10a263e78b4528720ba41778223254e361483c841f08ee12cc25a8dfb1fde4c842b28b9500362c820fdc04503f60a243b88d21097a353ca5b8d871ad6480c22d80730af24a7caf64d8785de56e49e792029a9f1f3c4448b450fcd12f625e88e4851333bc0fd80450ee2348410291110f2e456c10f822905120a5c6b588e5290e23ac214845b00e646146a784190d1a50d49414d4f9a9e35eca1a88bf1f3a0eb26a7c093011e024453c8d4f1b0d4616a1b85750e5625128adc7db22235a340fd4d219c8a08b46b542658d82341a0fdc0450f2e099488892d3230a456c0fd95310af21a249dd8d2128fb4a1c21053bba9ae0704a3b52d3a51a0afca5a85790afe1f9c111807310ce0574a6b8370a2b752dc8ad8aaaa30b0994022947f222209943cb918503f654c434185811a42535c0e0957500324b4a690c1fb2a62160434185791a424eea8c2c26522220114a5b915b2bda15fc3b8947d04464614922547d811e51f28adc1650dba35ec34995b929ae15e42bf807322b6005aa5bc5810a1e1f942ec9530a96b4a3415f82030afe1f9c18e8866a223444467954b39bfa23d2a3fd47f0ee13e760858f9ca2234444022877104ca51fe11587daa73f4ec43175185a7620df2888d11104ca01143cb918519de4e7c3b8821f233235ec346868b02ba058c03985750ae251f6048901aa30b33bc8c286270ee208a49d851858dbe51e461291852a362a12a1bc68d0d1605742ba8072a73f08a43b846dd82ca35ec7fe84210d264ec4a1c81950b461b72888c2650fb53cfe9d886269b9311347d9968089d31cd4274873686fb50e46814265808a1f3c79f940323560994a0f837d0dfe0b121bed4032356507c9cf94032356507c0b1837d06e250da1bec477095e5352132cf3f2356500c3e780451b924444a3b8163038206fc1b8826528fa10841be8770a8fb0704a1bc771051b2d14146822ea223372479f91ab0f9e01143cb91110ee208941329437038206fc70e837d86fa0eb445f5437a356500c00d9436a8930fc4a245111a356500c5be8d550fce1fac41886892222070421351118dbe006400b8565222229c26e4cf3f2356500c3e780451b9251dca3e939f8ee208b49cf515b837a456aa3ed403235651dc3b88163168a1faca3e8579248a2d14a3e8073032a1092a3ec2ef084951de00b91f49b933cfc0228dc90ee208b48d5940320364e7e0b192450d2622fc2bc84af24d546669d894391a0d456e0c980c69b933cfc8d594030f9e01143cb8dc8a037006400d80172036505a6e4c771233237248ad4f57a87249126e4cb450fce1fac4188dc908ee15e45a2947702c64e7c3468f5724321b72a3bcb45003208bc177841ea35721348d554398d7256eaa01c57f10961f929cfc163051a4e0a99ad229084d4cc624d9438a1ab127486a51a19f2e466671a8d18a2b7049c461951b079a3062815c44311ad3cfe6778f3f23413dbe4b689c9066d3d5e34684231eab0bbc9d84f3fa73e3bd60228e358d6e189a58ac57b012525be03893348f233dbca2645fb8842109418b82c286ab07e403942c985de11d2148ca79156229d45558a71051f0f04a3e428d85de108a022c033116a00cc45c8044818b006c0b18692808b01148ad80450b5a0314aca853483a71e3467840c5808a0a340e993b10a5240ac8cc804503a600cc294902b27621d9c06286932bbe05943c896811531074e01987c10f8a) (ReplayFast.packedGroup 6 0x151466755bf97ca195c65655bb8bbe1cdaacfc2bf0405456e3fb86ab11a500ce019915b0fa93d7e67b8c791ebe3182acac18b031a0e12aabcc9f0a8a328aa95ccb10a8a32d2a5bc0b701b100ce01994b6a88b44d4a22893aa973202414b49758a8225d2a40c30d1149513e18b84208bbb0d6451645b38ae217742d95073868a21349ab45dd91061772683c6c11d2a35fc4728e191e86061ca274a1b8036286a15dcfe9109a41ca132d3d5093a13c2019c2bb19de456c15d803304ca336436f948f1a0e3e5c3608deb2a56575a683cf970d824964448964484cb0aec683915b00660994941959f0c4d341e019915b04ca341c867d18f0d15341e92f8d06a07328bc2fe8cb285770aec019494598a20d6460d42bbaaae0b12019c03319de00ccb4440ef82f24bba019c2c52cea25140778ce722b633743a084e10066317c15d8adf14fe50f215dc8f311ee2e74821883108ee31dc15d8c44928b456c4a28d25990a194c655494589c22514867948115be2b7453f8de50cca52e46698ccb0e823bcc6929303207152e635b96170e8252e2a40c2c5219e03bc4a2967511ee11dc47988310ca631445ce904318d20aec68850cf858a00ce270915b0d6e189c019916b219e3fa24a2c4e101de59d44a282c5190e1d0435b94812a572b7c53f94b99de6189aa40cc4d11e623dc821883108ee56fc15d8c329a4b29fc7799480928b59d42708945058a321c3a08797025634944618abb14fa50f67798e349a4b305c1e492d318ca126c686d3d52ba92516a9593b1128a2024b224945a76257646e08073083a46644a2803289c33e5cad842bb87c60d34095892d09e613b40f081db03c601ccaee805105de17cc14d825722d904ae2fa95ba81df03bc67780ef19f6456c66e8ce70e821b7cb3a95951a4a30a42708c5f06b204ac9d8828925661a2c0a085790afe01cc0ab815b28ee2aac426834305765a548c284770fde50f2095c6df101604ac4c744e1985233ec5e18b7b165e1b7c3cb966910160d24270937d1a1a3114226835718ee0ea4a9091e9297228bc31f8cb29a4b565436f915b1a4a4ec4959868b2b0215e4af74d25acea1b7caca961f101604ac0228d24ac3f54acb34559581de56c2aa9c8932aa554ae405968c9a1b0adc953821b155503be8ad80ef19b203bc6788d0d01de456ca4786df2a5600cc90b8ef322d61fbc44980211af22b4c46986952aee561c162552bab2a189aa40ce351a4950662299614a37f1ff48df4d0da50603be0778fe91016224c44886df22b634349d882890d1606149ded16b0c5d343636f95151a0d03be07780450dbe34349b5d3b105121a2c2bc88630c5d4c1638b8d34a30b500c81ed03d003145a601094189a1b03bc68380450dbe55d4a1c8073230a1b7ca1c92b3008a55d403991691a1a500caf981d527b140f642695f29bb324b46ec40ef8dbe03bc7cb812b058940e662a8f25183d04ae03886b71baa4acc0959480a03b305c32f8c188437086c15a82f49a1b2224445873495e30fec0f184f4880f037498240ef8dbe03bc40596691eae341a077c6df22b603bc64284072a5659a4038937d0d6e04ac6bd96592d2229ca203d15b01de40e214bc579251903beb3a8f9701de0a5c643866519950a5e36f96692d1a0adc038829704361674b0f903d1a190a5e36f96692d1a0d2415b807126fa40740b286dd254e1a4c22682ef0afe24cc2fb88a528464ef49b584af01be09ac20340ef8c221b7c9be87970ce61c4c35b8dd52cb235ec922815d02c60b2cb46969114ea00dc5018a791526299455780ef15660f24578969881df1adcb468349056e0114aba892d089a40f414b84f503c603bab4cc7411a7a0f2474e87fb118645d45608b89151623c40d684850f0a394c2e18976ad2f11dc213536b8dba4dac00b56939b8215e43f5537d8b02500c8d580c49b834df40394d0d906208e41298d0d1b815a468d58018aaeb17d4aba568d88a60d2415b822705e92516943894489c3138436e943310962134a3b81631ffa0a22a19d06d28662aaa270c4af095a51dc2bf884b09c21fa2b42d28d1f4e15e49ea568395a247a44fbc48513ed59f64eb91e88a8720f42a18784ab6f12bc256947695b72b6c69995b6aceb456c3ec5669a7624912b22c0450c4d57e6076862aabdf466403955e78142028c269550daa1a1d727f7c0171fdd57962dc8784946738fc86688f68bdb28cc2f655dd9fd20d52aedc649174d576694395d58842107c0ae957eab7b326c32d8cca85fb39c447a82fd060e09faaddc809008a55d2adbc7fd087e2352ad3c241107e4b82acbc59b0eb155fe15b8072aaeb20242bc86b90b652e265628955157637942208b8911ad18a66f28a7d0ff618a49d95565807e00f43c455578d7624846bf52b786564ada967c445259d554e39a880b28713bce3cb85111de600ca97cc2e325f127de96889f6aa8b14743fd8758aa532484476551f835e060c0f2551b86ae295aa8cc64f19995456a1c8734aa1b18841bd53ff80e24ffa1eac3d307aa2f3aa7ec0e50c5d539ea73822d1ad6480aa73c2ef101a08945e68579271d53566218bf3288230c2a65cc5d1a82310a132c6bb04c9531637f868ca987394c65754b799225246a658cfca90f192465251a18d621abc69a515ba34232346fd8cb322b60b12a3fc581296e4acc34981892191))))) (q (q (q (ReplayFast.packedGroup 6 0x3064237966b17b5581649387d3206a0ffc0f1813d0e7a03040de9604ad871d043e996c72d862ff46498bdd18360d6421983cb1dc95b265168a7b1b355b1e1f387d3206a078c09e813f27b2042c35e80f4ad8b1d04493903507e64fbc45b96c117922f645fc8c7d18fe30cc07f85fd06be090c83f936697935b0c5e48c92ad87191c32a8bdaad83078c09e80c1037a13bab5fc64718995af67158ee9270d5aeeb5d8aeea957146ca5556bbaa9a06be35b8dd527b206bc31555ebabd6313aaa8d551193953a66308c8f181a31e4a748c46ad7306cc39e56b798ce31f461a94e917f55ad617482ef09e15a6636084ba90432084b4c5433a8662422b53c3b318511f568cf93868307060c3ea8ceeaceb0efc1ce42f584520bd29b5cee70f151f563ea8dfb2cea4dac0c195b0a0c304040679060acaf12a42559476a8770d7c21692bb08f250eab0cc329106e3e6aaf7c22d0ee156ae62e8bf51daa312aacbcce52b1f31d46218b911811500e6718c7318822e446034183830600cca018d18a827025c00f857b02ce1a4aa01c6bb121e12ea6dec4cd099e0be40cd8dbca73f165cacb4fd198421d046114e4998ea10ac613418383f6060c3ed45d986b237944f795ab28263922287c5d90bae143c0494183830633c43ea81831a3237ec01987971176316c620939f04563f443b8868b0b4a49f41fa861ea73f4e7c55d8c25076e2ea27e8c6952872500c9ff8fd115a150ce35b9432830707ec0c187daa99350e49c1868a830734643ea8dfb299250e40fd96590d161a342bc85f9030601ca9b5d36b299308a48a8540391a61fbc3b8822b2b554eeeaf9965701214c0e5cb84468fab07ec3ea4f4d8afe2e02238cd6505ca11c2505d58f11a6235c99987f1085a31d2448c4d92d66310a444d30311a512f635b9140883b0d1c275418383061cda1bec5b10d150a3e651864b196907ee019837d097a3d34019841d097a0a3c1be87cf1176222444881fb051e2124402940291230df49dd8032911300cc14788911112282ca6494039abe4df43f39477057e2432505c89100660a3ca0194c8897b00cc352837d0066282c1be8c5f083a1f3c6058dfb006633ec25e95ef1176586463b955328ee5aecb535619988a0d7cae8847913c233bc42491ccabdf215448493c719dd12f625e837d19f6328462f841d0f9e302c0198915122e334463b86a71be62b444f188bb2ba35ad467344bd86fa00cc20e8dfb097a33baaa9c85709522422a74c53f1a9f2e446c09386897b212440293c70ee22424aa98d4e851f205c25e41fb83f6206441388831d920574484828f29d24a1c77b54c9912207ea486c4b50dba023a25ec90d097906be0d794c8aaa708b479f54d3989e223483a8c34a78f212440293c6a8671a3431781b929914f1ea6b8ec58fce452c3b8441d80661074762841d278e00cca198f4d9e9a33bc8d58fe902ba13faa19d3c700661074a6986dd2d7a2244444943319dd534e9e38033083a12cc25a9477277733bc2bf96b92776351a586c57f2bdd10769e3841d0066282e6778807141510769e38ce719ba1d04019841d122e32cc5868ca10bfa554ca6996bcaaa7245c62f84a7095612a4622947706be2154aa985f32d525afaaa9ccfb19423344353933d19de1fbcb5b4b0da78e00cc20e8917161a5af47a68cef0066245c42b834516d2554c7f496192ba12c369e3841d006612ac25494771e9a2c34b5fccef2d733fa4a01441da78e33ec62f8ce719ba1d040198c77058a1bf448a8cb3083a32842fe96b92d7b2424b5dc84919dd5ae62168477117631141af8a2f13e22b44a0a441d80660b1448a86fd278e107467756b78afe1f92b5acb91188947362168de513de4aec20887ef22a910764248c5f19f631dc2168909161a11dc45d8fe90fce1f94a6b8c45239a0a9c2c0841d06be104434a89f515ae235ab59c35f14ad2e1655c8d4d15822a2c55d83c104860d7c5c256b188ee24221bec37d2d115abe1e68b70ad5b040c6b74a738032006c53953c7ad5a0df49414ec5a78e35ac40f84591d895ab601982c50dfa433e35b90ce8bbb31f463f8c170bfa177225bc0970132215425b8908ad5718843ae56a98dfa1af4aeec1e10e75554e87c862a9b0f0fec2794b0d8d86361a1becb0d101600cc1be82c50dfa3d5a9c4c4b320da02421becb0d112200cc1be86fd2aa50df6681837d161a3fa401986a51b0d4cdeace88d49b0f1a340ab914086fb2c34405837d1fd12c366c38f97008a2c34313531d8d1a53243174b0d8066245c8e688490d6e1b0c58695dc9b0f3e5c01988491b0e1a949bd96689b0f00cc35280331b0e47344248f97121222eca6b93890fce12dc99b8581083a57c435b93b10b3a023c98e901e9b0f361c0194b0d961a1c142fb51cd80de01c4ae84b0d909224249c494032399282e5868a0a836f16040db4a0b9ad6282a586c06d10922c341728ec4a33301b48cc490189522402b53c4ab0e0e242220ec90511761a34af8841d096d5a965458aa5106e4b8417d887aad4706740e855f5abea18bab50cadf13c64972363cd490d8e359c474569fa452514a32dd69f17b6196c5f0569f8cd2198c64b569d856e4a9a362c6c527a2239ab4dc315040209aa868d09b21a15a6636288e4ad2303a45e0568d8c92306ab22cd4911d5587e667865b193d57be5a49668abaf) (ReplayFast.packedGroup 6 0x1004b3e9111916633aa7a4c42d13c2278c6f28a571e9222cc675911111a9399e68a95b317920ebc7338b1f16d62ecc6378c3d08f254241fc84011842300c5c889e323d222cc67055099956192c5f14e679a2a56cc5e487411cce31a42168f3507f21004a848c7e9ccf1d045e485fd208e0fe4200933f14ae278432393269793326c64c8bc907ce0fcc1fe83ff267e31f4733966b19252f2645b8c4f0e265b9464c8c4f07f210045e496eaadcb19ccb7255b39a2a249cad956eb91663292b74c47d2da55b9e1d883b517ad5b9664d8b0f174632646338bdb2c7230d463e8c930e8210b41af83bb0f3a35dc4f08a7d1bca27bc75a8df304f3432c13c8412adc7596c64d56e18c962f5aaebccd31992332caeb8cd4adbf555c64c56dd945e47a2b6dd1e913c63abab69c3c701a641f683e91e8ad8f0bbc039558d92525632b5fc0c3030a03c2a01c9e328055ade632866117ad5aae1e58beeac6f313c64c8c930e825adaad9c11511993b962198ee4ab1b0454ac3c3f3119955f622f81930709542e3d58c028307328c6278ca51d2630d208ac11503061b04315868d0c4e06140228d492c8143a660c95b318350df687488211799060e0c1811506fa345448e86bb1d962394179950b08d6063439c550b9d961aec6e68d890d1535ae7ef8c5886fb04540c18d15123a1aec76588e5179a16941be4765835e247c1f993e6835f246ca2a8d6b27c104560c188b3030655f408a8c5919d606bc6fd87d11c6a1d940318c228ecb04546718765035f06bc08a957d2a16332cac68c86aa171adc71a916b008a16bca859586ab131914665557d822a5362a93ccad0c8e321a08ac183116604528cfc3b307962f4a59ed417003256223c7cb3d247504560c1878f0fa237ec08a81af233e38d4a93543d9256078c1ff939d012e03028cfc1af022a060c3c787d12b4a5714ad996bf0fa2019c26e5141a33e394a3c7c183116655f40d7878f19ee337c6478cff196a1d0429f8abf150e193453e943d19a51e3e0d7957d22821e3cada854521e9581e3268cd4a2831adc71a96072281588e3268cce9cb754ac2a295571916524c72d558bad561d042a287f1194a324438d851b15592c06b0d955529be562c5808ce0ac37460467c558b8a8a019c61054fd863609aaa09ccf7106633fa9caccdb10663382996c0972c353cfe9968c20851f0a3c5f64ec58b6220ba0f3cca5211e32da08ac1831166060c76281e71bf638d43e896dd035e045479f83f307f258da79fc1e71bf63cfc76241e7ada65b1c76281af2db6060c1fb81af03ce45acac080450d16149441786252729079e0c183f7035e4664a0981e72cce08749f186270d7e4ec49f7927d2c46580cac5847083cf53f407281e72761504e5a694130a995726ae48c569c0338046704f3fa7fe3cfab6ec8b703055b6e41280451c6a2bba762d6d31d89596eb2d8c4eaa4b0064a924ec59d8a5532b6cc8c9118a4ffca1c96d78d16167e39a85cb0b3e17e2a3fc65517cd3b16abe8765835e04560c188b70fa240d46fd88c928fe4ffc3b28771044a4e3c2bf85791d8a01cc04a80912b2a03840ad80c1022a031a762c8671d895b5617482eb071155f6abe95a2ada722cc0c1557daafa5aaab68ccab2d9f191c642557d830622ccabe494d8fe215146528c91129a31eaabec1af29be060c3cb88b70e825b343f88545194a1c6c6488c490a3655f2b66ccb1193e191c64556c98af21ae43454f479e8e234ab63c1af0fad537ea6f8c6294e7005c53956c586be30caa82cc7f0cb2324a4a6d50512995b0e00b8019282e006c549864715695af63228c54ad773024621889118ea27845c8565b993e2fec61a8f1f18cd537eb2d8c5ca933537c66c45dd8c8a333a0d7c1830f9a1f4c81a88b30bba31646028ceb2d7606bca4c8fdf116e30fc5829625091a0d7c5f28adf077e278c91c567d98462edc5b78b23180a31646388dc72bc60f14b3e56bb8bba53666438c9b0c8e32b2917caad145e44422eec18311661f4c81a87cd0f2e17746488c6329b206bc65b853f296232dc60788b718922c14755835f04862fbc54783bf01fe48baa6cc183116613742eec1830fa61f342ee8c61191e53640d78cb50a7e334c66f8741181a22dcb5e8c46a9b3177465181830f9a337c3a08c8f18c25aec3e9879729b204ac65a85fd2d865b1445b94e8ad8730ac88483592d9153662ee9102960b03ac1fc8b048bbb060c2ee81af11661f4c3e694d918ae33246558fdf2d8619445f154d9830617740d788b30fa653645fc8c83189a31fc7ef88b72d8630cc5ec848d048603fc1df8e2b1dd60e7aa6cc5dd035e5b1ca6c4d639ac62a1ab63c1830bba06bc45987d31fbe22dcb6196c72a5e32a2b63d6c72d9719545e756c78e82195429f8be12d7a2f4ab61c0eb2532597c9d845dd83061f342ee96ab990a32643238caaaa132ff46348c1b078a0d647724bc9961e2e8c5ad8bfb1832319c5ac83c508fa59f22eed5ad03061f4cb5d8d15116e17743a08797179231f463f9327186617f4b5989e097931d045e48bfd174e2d7c6498c69186e146c1af8d4f1722542429d89e10ff629f46f280251b364b441074bc98e82191cb5b45ddab5a1d040c1812b0fa61e5cb628bc917f231f42ee8c1714f62b2c4e983590866084479296ab06f12f26b619605179159ae5fd8c35111a)) (q (ReplayFast.packedGroup 6 0x22cc9ca42c79cee04544a688b31e5a3d2408a894d12564cfc1638fc92b9d0b1e4a682c69e5b326c6528c19186a327caf58bdb10663a4477588f49cef04544a6933f1166255c73b8c9318a230dc60d8cb717ba123421980d3076a0dd44e98d4d20222d0273bcc5b116633cc64e933f184a31042198115129a12345f38d7381a60ed46b94183a206426479688b3030632b43368cb1186e306c65b88331b09060e0c195891935060e79688b30ce642840c185fd0c8a2c6c5d78c3b199e307c1f0c833091a23d456e89ef1bca2b7c2198e930d621abc1f04183992e306461a8c9f086638ac419818315ba1a544f78e771f0d415e7618d4118753cb60b3811511664bec808938c967b006c59e41678466045468a816718c233a465a8c791e5a22cc67f905728263cbc56f89e320ca41867588b9117da30341fc93a4a0af32d449385d92097323c32a8bec9e5b059c65a8f2d116e31e46308c2b08560d6465185fd19d22dfc62388b308f20ec48308cff1ebe01f456f8ae513ae28bc4aa8f3b240e24e2796c167046604546788957a6de488a0b3c8b7046634540b388b3213e04544ab8c591896318c62e8c2f1066120c47a8adf13c63b9c8478bf50f4a3cae12183b91e563bc24abc115046634540b388b3213e255c6388c7518d230c463d91771a822b7c4f18ee7211e2fdc3d2824326ce18ec3c54957822a08cc68a81671166427c917908f2c925b8c8258f2d187e3394602835f2612281c50291cd1b8a255a796d04b1e5a22b41af836506ce5aec57f8b9316962fcc41987a526aa415c7bc87f70ff21ac469a893b26a3150461b4f2da0963cb44188833239a2784ac74f2d885a3cb2917ccf328f23cbc9aa8adf0fde3b6ca01509f9166045449395270bb25504817d02f18d22f5c32a8c64a05f22dc847902f21a5423e11583f724fd40be819940308fa10b45048ad115be133495d88f506461fbc81745d987f223320b3c8b702cd0b1e8478ca482cf059c4598d1504664cfc2ec82c716062e5c62c8b4f2976312c6318c13185e120cb1c42c78ce656741638c7118ea319c5838b9b18d230c460a8c7b22ee17f48258f851d262b7c56e86b10d5e37944f783e196524c0469a898d137e0c92163d59d022a0b1c1f08b1319622e9c5af8c37183632dc419847907624d548f487ef13ae1db41028f02858f567499f8b2316de2edc64d8c2319d630fc7728dc700ce0ec45f282c723d2100407b89d71e060dd410280c90eda04e40ef90c887c3567499f8713022a19ccae485fd07c2309c57d8b47171e30b46088833213e3cbc9aa905717e22b7c3f787f70ff21a543588a2f0eda4acc69a87470e92087c9a88a7887c319cc38995c90bfa567499f83e108fa48bc4198f2d9e5e415c56e869513de3cb2917cb2b16ee2efcb1c8c4287c3045499f86730e2657242fe959d19f258d4624916f076241841f087ef245d0f861d8959d266e4c34a1d8ad115962b5c06a8a2f13da25543a483e1082158e61d891e913c628bc009923aab9356745878ba316b6329460c8c352c72327c4198e93076247a49aa859b13ae1fe4b3145d998b631cc0b388b3184a49dc679847d1e5e176456e41679a2a08cc45b8166a44720143b5876d2ac6488a0b3c1151166249c0b3933f192631445898ba716be30dc6348c1b196e567423c96d3076247a45ee89e31682562e20088cc82cf5724b1e8fb928ce059cac596e118cd059e49388cd080240d409b81df03b2209c0b3876b003e558c741868aac7b1a3434994392ac6206c3b54ee588fa3b92ae4c80526de5b243b5876d0a5a2d146aa55b3adce0eec5e8558ba67e562c6278c63182630bc9638bd4ab175674ac595b315fe2e4c5a58c4918225ba45e955b397ce3ac44f08e1b13aa3092ac5cb0f17462d6c6528c19186a58e45ed80ff058d555e6c9882705d222a2a93c8050ed61db4ab1822d044a4e3a9cad137196d4dbe402922f8ed61db4ab18229043e4e3a875d5630ed52aa64de8aa89b7b08946c84b01aac60f9eb17914b0fd50f869b78dbc846708ccad142c786be0ec4b6d423384660b1c66b88b7190a336c3d18c57187a0d7c1f042c787ce326c68a82c7195a0454823894d925643aa1f3c8b71a2a0b1c4958233022a4cbc46683f307fe4cfc8fe83e19166562a163c3e7129a32ac2fe8cd718ae31bc216823319b62ecc58f8d150ce60b1c4898ce1272a560c47a935520ae2b7c56e87f70ff21ac44f7894912d2264c4e390d7064b278c1af8f87145e104490090df04924d9a163c23319b6335c68a8115119a0b1c45983e0858f0ebc6378c57187a57241af82c708020fdc5f18c211aee278c192494d8466253462c88b329bd25361f39527116e1d041f382331a2a2c04489894d179233e463a8c432c7a322c216835f0a361e749178cec960308cc08a9557119a10041fc88b31601555e8fe85451166434a772c42d06b25b4a758c35f07763ac25e4c4d90a8a1c6a1f0c3eb07c22c021f3c23319363264aab96ea84673454ad983af179208cc1f383f307fa0ffca84933f2dca3b94b3e56e5a08e32b2772c741208e31fc60d8ee517f9399e3258be4846722dc68a95b317920ebc7338c5918ae312c3a0967d07f21004609933f17ea08cc626567d98a23d263258bd49ccf3454ad98bc9075e399c66b8c71187e32b423c835f0bfa3d246bb8be507f2) (ReplayFast.packedGroup 6 0x33845d98b1f085a43ec9a4847d173a1abc3588adf15ba37944f790cb1a6a26344df832521ad180678d85fd02ce1bf436f8f99116e1802845d60f18dd1806300908b1e5a311c2a28c3ca11731ec67f8ce1189210b43f8835f21c223527cccf1b02ce1bf436f88b70bfa3e647e4c5fd1e5a56327ccc92718f631247cc835f0bb2295c3e989e11722303a78dc1670dfa1b7c6338c93194a326423e8fc9035e327c78d853f18f93f260b386ff0df6567437e8ca518ce1b7c6518c9d2dbe4d24493884d0fde562445b96369e5b0d7c84542a184563d2415282a1061e09aa73cc7cd2a4d399e62c8c3f21565892448c7cd11991d9673c90a30ec9180e54393868c0333e447f889115b91776a748cb484f3536c68a86012b5a1bf437d86ff0dbe09e4a6c960506d21d0430184dd0bba255cacc843300ce1f444a691a32cf220cc4798add1bca23543f790eb2a61255e3a096d08bbb0da408596d10f9a255cb3c42798df60da413c86bb123a3b2c47282f31ece11ac0c694250bba35fca474de3a27a338213cc8ad0dfa1bec37f87130dbe19cc13c8de316462edc9908ceb18e233a417b8dc721f64d2447b86af0d622b746f289ef219643646f8c969138e437a6f1c6730dbe1c4c37e8279115a0da43a08de309ba019cb6887d12b3258ac56e8de515be275c1b484331e4a4cdc3f7876d040a18741bc4de3ada21f344ab954a9793004c8ca4601a9b6345437e86fb0dfe1b7c3008c9b195a316467585fd21362b745e48de32b9233a26f1cc9b195a17f41b48de30216399a6f1cc59086633ac1ac8a2d1596426c56e8bb716462dbc672930121a2235c9678b2911ee166c41c90cc97932e746384a338fa6562a300d5ad29b6345437d86011466428caa64a33923a1aec47288e905e60da47b3846b031a28cca124403919a22dc2014a33923a1aec47288072a991806a6d8d150dfa1bec37f86df06d21804301959906d21bfc37d86fd0dbe18043018de314662f246f88cab0fa257126f8c5fd0c8e1374a5d8c8a979324ac4a68fc908660d641b480670e3637c4ae04a3386b22f245168a5715962b7479292cf26021c5c35787f116ee2cac5df8a3319f1378e21983690c02180c085904706b232dc5ee88b7186e410c6f1930a821724ac4a681e307fe1f4c81a80c1027e04f4085809d01ea0d1425190f88c0756746528c930c065b7cad287d1116e25347964603868a24ac147894d03c60ffc3e984f3206a128c060460186b21c4c33982792c6a2e9c65b8b1316be31a465a90fb08fa10ac35786b1173a2b7c56e89d7145e37944f786030c02185c865841106f225940f78940ac73012446656358bfa0d6452b8add0c8e31945ce8c90ab130d0cac4427986b2319c5d18b0f194a328c21590fb08fa4d245ce859b15ba37944f78278959b24a41fe834d20021c3c0e08accac33452c3f356059cf2428ca4755c9a146338aad9cadd1739567600b801b2b395306a608b58ab4f005c00d80191525567600c8ab4a1830ec4781837504164302ac7c80529ad56363238c328bbb246c3e685dcab131f4c450555395ba3cbaa90c1d90e71539e69a8965127626a4067837506f20f1410b54db82ce56c2a5dc83321a10c962468324a95b10f4b69526da3ce49b2a2ac8ef29b536fe1e98dbe9ae70d5c6b954518f3a52b29f9c5ff27e5487e435921ea20f51448834e8f924251547b493e0958f24945638e8f1b9934ee1cd8103020234ea73ad2431ce945f6942917ca8531e74b354e3b814a38ea5c2c7a91709004e01e8012a8071ed47694f8ba4863e2a3c7c3b10f1d0a464568290a75301b47ab4b318f3e2cc26dfc7b11b7d014e4778052959f490c56753958f3258629c6c7992d494c0e5819302a6af58144a64f6f81463dba57ac01b15e94d363f0934c8e5f1cbc9ab538980e24ea2044c2bf01114e163cd8e1680fb0da403e42458e920912839c72f20e543ce24e90f2a6df1e7cad34fad80e23eb29aac6252c814c36a148138a4ff0d649864eaf86ae3aba93bc9192d514986361961c857701b415d522f90be4e2290fc77524ed419e1ac9066a3c70f348f14865881621928d3c4c32b6545a648b9552a2070da4a90461f9182187a873c09927094286312921ea13f142c8d3509985e64982832c0a10146135282bc80d0ed9091641b82450f0d404e41a8d36897702cc3bb416782ce345448e86bb09752c06406876b16021db2805c80d29ce1db27d7cc9318ce2f6c7588c349f3332dc6318bef18f61c6c624835f20fe3ac2749c91d252936064548fff0bed277eb3e8c4e8cdb404c4ef8e908bbb208440b8aec886b3ebc64942339b021e2a0c1c1830f561e8c604418399161e945fc4167822a059c0c183f304660b1e49588cc851f324c7cc8bda8467440c08a823302ce060c1f988b3051e3d241638cad0cda32c465b90e710662d7c5d38b1318a23a4c6a08435086e2b7c56e8ee71bca234c65787ef0fee3b6c3b6896517fa08b43d28ef1047a45a43a38ab7015e2502163c8b720165af480595890466059c0c183f3051e402c16385dd1066415c56f8ee70c8a045464193a50f4614fc1d3878a9d6718247594f49844a49fa73bc78107410b1e45990a0851f059cac68183916e059c1198115030625341478115129a4cfc73b82c7195a324c6288cb1186e306c5ee843301a60ed41ba89d31b8a))) (q (q (ReplayFast.packedGroup 6 0x3d6425f95b92d764d345c04a93abaa49ac84c86870fd529d66bd868b2cb249142878019011249ec17794b483cb22dcb5e8d150d8a29d40f2801f02ca1b746bd8693097e1ae404c858483cb345436296bd116e29d4534868b2ac607945588a9319e52ac601082252db23642549d56319e22a04b3796db11321fbc62088d115be1dc463989d7040a3c0c61241e59a2a1b1445b96bd14ea29a408b81e5153129a668a86950d721af4a1c8a690af708b46a841e58d1a1a2cabb943702ba15ecb5487d1126e5b64464903503ca3ee409d4a759a2a29d425f94d714f320447ab4a758ade345436e95d52bb25b7c53a837102ba4324164869c94eb29e455a8aaf15622a4c0118a03006e29d455b8ab314ca2a9c3d188330a7e17f4241889100263ddab6fc581256650e484c95deadbb40ecb3984832db9143eb33858125661ae429a8b81169a143c2a6534399d632dc648934319c1422e8458c70adbb15146374a8199e23104540878cadb751e42e688f4ada734f461256d18342133ab67c3712bb23ff421396c58fc235b2b5ecd150d8a025c0b188b70d1a1a4c34a86b9287249acab181b3126e5aa41be967d2b325aeca728cf31502234ab5dd5b9056e426421256a98ede0bc43b54a8195963714639947915015a960b194c4acfb31243008c3eacd70d5c1d88546a097412c65a4ecb818a058c36e8371011d031604a809701891b1648e86bb1d961b149e885ab0e69022e67c8ce101163aaab31ccf90fe233829aecc23185a30ac9ae8c20acb701bc036882e97772c9c5b98bbb1ab9590658f8b6b17663572b1bc5b11055095e1a18257054558d61218bf6ac4b31546368c3b17223002b08cc6118f230345c88c46ac0b4d1c0ae944fa89e1092ae4c8a9113e0c4c1a744c59946337c647851b0989570e5ed8ca3183210f46ca54ad86ae52b2acbd59718b957066378c3d1722300a150c7d107ee0a820c1c18319ca30143de8c86aa9731cc66c94791882338c96e8c06aa630ec41dc8bf09d530ec4754552b86ae3092a93c4ad095e2bd2a74cf0911fd536e1798474a97716bc29a46c78d8e1b12a5ccf0d26ce1a42776ceed11e9151e2a388d6a8db4be420f53cf916e31029b3c15d219148be1b18940a39b0afc8c2946d109600640b1842529724a1a8c2c84d057a51b21bec37d193544f6036822d1b2542ae943807302ba17ea847d29f154d41ae1fc90608adf203c2bc962f2a623c34ae1856f0d260594af65061a50e4a241c2822d01ce01ca817c771008a1db2034c7a300d13f2621c906a865311fc19484d29f5f15049e74d178f9a345a5e4c35707622f244484f9986ae28ba78dcbfb078a30d444683572329208641093d0921b0d5c24183b11a751b1636288e48e0f12d438344ff9e36059427f470782c60dc404a8707121a03162c080c49e37217c15e922f0b021fb273ccee713c60d5c8a68a2f0c0e18246b789410f0a20d44b8499591ee23cc23b883120d922461ab848307625b7237ec3f312562242192c1670dfe1bec45b876507e624ac37e86df064a2bd44ca8c9b195a33ac66b8ce919ca1fc4b128add1bca192c46a8be50852078c27a831109dd26563b284dd132a37c6a958caa932b18041be85fd12ae3cb2300d611188d0df6b6f8ca4864b059c37f86fb07e624ac19293210bba338a192c167116e1bf419281670df60fcc49586ff06fa505c65785dd868a213483984f527de04ac7e2437d82ce1bf436f84dd1f921d04b674325916e326463e8ca519261b7c61a853f0f3a410c56f8ee71c62404444641afab5a059c37e86fb0dbe43a40d7837d064a31c46758ce908fa43ec9a488f70d2a1fbc57289550bba339467181b72a6215e434e822b180a22dc9848c3e8bbb39e41bec91d06f90c9645b85dd1cf2059c36f83250dfa58ac56e89ef1bca2b7c4f188ad0df61bfc4328601132a2e9c5898c69196a505c6f992bb085a4b4486582f70d5e37c420849958dbe1bf4b158adf13c61bec3238c891f32265463c9061188d265643286df2c562b744f78de515be29144f188ad2196265478d4f998fa24c9a78dc7490e8e2c1c5a98b9b186231d478d81011276250493686af0d62259278dc8ab0c861e049b3499593de379445690cb11561b7c3398df3257610b496891cd0d2a1abc3f784110826219c0db95310eda050417b8579045a089486f80730122271c4df80e1015e031c4ca80f702a2190c03a87811a6a4d9c57f4e7982ce1bf449387cd0bb2549c8178cf08bbb22dc2ee81670dbe0c94b158adf13c618047e48c69196a30dc9a48b910fde2ff43e88eda8c03328c7d7965b07f218022eec1670dfa249c3e685d9116e549c817908f0bb90c960b386fd064a22dcb248e6787ee18063e893a4864b39e467941afa1d2059c37e86df035e326c6568c7119d617f41928ce90d76247445b8469187e523c79643259936335c0b386fd19d632b42fe86ff0df64c845db8b2316de1b7c87d93490d2a1abc35887ef0fe21ff469a8ce519c646140db8091116e02bc89f8e66835f43a40b386fd0dbe3c6c19281af0d762474234948f19e651e445b8caf0bfa191c43288fd15be5b14517432582ce1bf437d86ff0dbe0c9465b8c69196a32aca0b9349173a54ac3f78adf124e32bc4f1884d2b1222dc5fe8b91186d0c960b386fd1e361b7c33985fd0c0222b43a08c6f19be) (ReplayFast.packedGroup 6 0x1f4c34295891f8a1b141d5c15d00e6536c1d546c5a4d61a32342c09501320c6495a8427083e0a7c0ae82c8862734540f289270fa60c4c260c3f711990c4e68a81e5124e1f4cac58a8924be0c4c25f84c10be615ec35e943906923ffc1738589a9b6107a189c1e51a2a025c189886902c61f4c92f89272d4a1af4a1c834911420b9ca6d8424862734540f2831308ee058c49387d32b162a2492f868d29921a5415b8425085223342c485a5809230b22c4c5890832143c6338c19086a3c8a287d0470a1d162661b90471869143e5898ba716be31a460d94ad17b9106665a8ca3185635cc5f6431382c6249c3e9958b1512497c36e82b98226070c0ea902c854334540f289270f9a22dc18986fb0dfe0a8415c87290d8a10647ac8311062e38e4450881b1b81106620c815d2d7e209c7d680730bea398c71c44198842109c943830d1c710ae61508d1506261bfc37d88b703ca1f3449385d92446544415c8f590622229c71c88a10e4a209c0ae86912ac6161401091188573497c15c815d1b260b2498742b9a05a109c35e82b90d22558c88c42a19a2a0c4c37f86fb116e07943e6925f124e562c02882a109820d0c71c850f02ba16940f28d1524be22dc18986ff0df6249c3e6958b00a20a84260841906861b7c0f385891eb251a4ac482a30fde1a122c4c1e51a2a497c45b83130dbe249c3e6958b00a20a8437f86fb098210640f383431c72143c0ae85890fde109c18a82a30d0b0ebc342952b18811a16678868518ce30d424195c31cd91a16b3b8c1b28622f722c4c9272b120c642134419900a46aa189c8b703ca1f3468a89270626106404c85f3097e1624342857b0d7a50e44138fff0d8f0b84175841e8b1317cc3e689272b1615ec35e9439104e0d247ff457b8e76547c34644199a2a07941898419116e497c2c486850d8e1ca43b286b90d7a50e4764857a8ecb249c6bd87652c0a0894116882090c335ec15c82af104350dc0484765a50e11542fa8e108e53505c69095a68d8f1a14362c7cd124e100a342d0350f9a497c49385d92c7a0574a338fb9104e364c09b876b05922d14ab1841f0d163d6425f83110e66229a2c4cd150f9a249cac58051054213041a18e390a1e1af40ae868c8a1f0d0c3e6882700e6562411492b5053d130698f9323282e5674a0f8b9514ee4b1c2b24419924e345c402937d1d06162429643138f9a34540b1963c83cb345446081e504f206bc87488b706260c943b2833d98ae31646318c5d0a8a3182189cd15118209e40d790e907e624ac0b386ff0df61a0c0288f630542553419e841906260c44a6b84f503c24322189c4ef09da0784189830d21921f9a20cc4c110ce408c276433da7de11742bc880f271d079668a81e50df61bfc20c892b116e143c39486b90d7650e419e8af514ea1a1219ec33d04c9143e68a81e50df61bfc20c88b712564c642878af506fa1274acc9549156a1b143258ab08d8b24ac4a683ff03c603043eb829909e5143e68a841903ca1bfc45b850f0d0b59ec341c94d07fe078c06087d1206915be1ff81e30181143e68a8419125615bc9ea850f06a60fcc74390f3045a50241c28073031613d2287c41903ca15bc9ea8d150dfe1beca5c8d0d2ac61a2424e842500320adcb6244b192560ffcb6044199a2a079437f86fb0dbe106434a86850d7650e42588af506fa5664aa4850f29d21696214944e8a1f549c7fe44b19a2a106435d943903ca1af435c86830d0a1bfc37d86df0e9a22dc2748cf3096229a4943944f002d13a615b90c90fd51066274850f19e61b1c0f2850f19e622dc2748d150df6153437f891d11d2239422d845727a2169494f903701ea59ec84386910832106c4308a990032552c2009695119a0a6409d450f916e13a468a81e50dfe1bec36f86c515ea0df415e95992a922ad4410864b15620fe428792871b824a2417892728a1f01c42bc96930fda1fbc7ac8fbd0a1d2086b3e837d11fe2ad456f8add0bfa29fc6f28f3f06ae28bc4ab8c7119ae34fc67246c7aaa22ad2362c91d0d8d13a6274954c896333c447f8a8109622b7c5728c410b36309446889d713c625541ab8c730906469491d83b11e0607b426795e71b5a4ab410b8179283513a645b8d1509d2079437f86df0ade52e4ab186892d9e12fca6b944f0fde10a426e850f91fe2b746f288d52b4512c6b478add1bca12c2274c91d104223a20f2cd150d8a079449584e90a1e0df4a728cf32b3251e46c786950d724f544698acb1b8a226423b93f70fae33644a68e5b2dc9363e68a86c50a1e0df42748cf303ca0aa48238ab48a1f13a468a81e5125622dcb6b94390a1e0ff43e883470452253455bc05105492a4eb54876b0b4a01ca287d035287a59ea274c1e51a2a1b1454984e906fa566434a86b928724f54287849f093a2bd423b837d2b723d343f7883129664d0a287d4392d3a3e9c28744e99a2a1b14549837d2b3207944958d7b2566599c274849f093a2bd42bf95ed1b1e1fbc41885d126861cec0f18ab10c962ad66f88cac89d335ec95996671a2a3434b428fa70b5613a2559c35726152ac65f28be90a8a2f8a549cd1503ca24ac2b78a75152615fc9b24a93a56635ecaf693670d1d29d62b786bd2872432415b95b92bbe1a1c08841e59a2a1b14b5e88b703ca0df4acc8a7519e652646714a7594ea1ae4a1c82b71526)) (q (ReplayFast.packedGroup 6 0x39ac0e98c848547523c64482a32dca52ac53d8da1298509460f280c50226345404c809502160944b3d4313854e0c82151ccab0bfa32ac66b8c21054630f207ac3451a2a249c3e680f51c720c6444d4261986a30641ab826085470d5c8a0411383ca345492f8113018a404445b903503fa079c1518b3d109659ea150ccab190a335c61e964f180504ae1a594390d15044e0f28d15018a404481a8113116e04ac0fe967a84c3324c64d8c7d2852326211bc5f3124e564c0229439286e1cec2a581e10b6601ca0fed3570dfe15ba095c12b1a19044e68a80f524be249c4a688b703ce1b740fe81131f422cf42f988a7113e0d2ca1c882d286e15c413041fd83ce3b2c59e85f30982227a0f3c6fb0dfe2cf207acd15124e1f3480880f50bea4f540f3930f2185079e2fa93d51036209c44b943903c2057487c819681eb229c44f834b104e50e40f0873e818b079406280f5230a55320e9d50b19ad03d606281e703ca345492f82a1081603d4418884d291e22dc2628531191232740e98e6b062630f20e9c57b15be55c207ac0c503ce079468a925f0542102c0e986df03fa11dc256831106360c5c262853101ea1e5c47b8adf15ba29fc4f18de5046e14d43f3857b191114d664d8c671e36306211bc797013215343f788d5085253dc9538237191252ac64e4237825614d411b40f58816345492f84c50dbe40d449388a711421cb43f7840301ea4a9c1d5c429057323dc6f088d483fb074c36f80c503ce40d40f28d1524be0a84205892705721cb42fa87250756026420188b70a1e03d400f81fc81eb40dc09b8fb901ea0644a27450f857a390a15cc1d30dbe03140f381e51a2a497c150840b124e0ae41d5c79704a222dc2628531191232741bf857b15bd094615e82510fcd0ae6453889f061a09446ce858884a33fa40ae842683a703140f381e51a2a497c150840b124e074c3cb825108ee12b418b84c50a620ae444984190fce322464e8cd90af60eac6398a0915be1ff43fd95312bce382c5938b732d06309215cd4230fde13046448c9d0af60ae2128c1d30f2e031404c854d03ce079468a925f0542102c36e850f113a17d4a7c8251116e13146448c9d0af62b442c286950f19161604c88610642099c01085850d1515ee53f94ab19b1143e493873528720abc19f88a52132107a0e9c0c503ce40d40f28d1524be0a842058927116e131429881d3062222843f784190982322464e83aba91e0c4c735851b295e0ae66398ad12da508de04a8099169a202c04882372571074e68a81d30bea22dc04a925f124e1b7408b82b90d7a1ccc07a813708050ae6430868d02ba01cc19f88a10642536c7d9826684a341b45a6809083a7249c453833f2a2903160f382a103ca345492f892704a203140e988b70572222c1d584bf0dba1cd435c86bd250e51b46a843ab9106011444580970546153443481b3239a04ac5a68737250e023cb4e9438857334540f282a103ce074c45b8251057217d42f983ab097e005c00d80192bb22a621d5d28702c65a9421286bd28724be415b8ec9268d0ae692f8927057212fc36e83ab0e6a229435c86bd28720bc46a842b9924e5ae40b183ab08423ff421388a508aa50e46c6955883a734540f28251018a249c15c81d3111622dcb5c84be83a70ae468a81e504a2249c45b84bf03661cf40f382a103ca345492f8251018a22dc15c84bf0f2e224cb52869528724dec6448c9d19b2146ca578ad103a50c4e6558c6f163e2dac5d98c210bfa224215ccd1503ca497c15081e704a2102c15c8831054622dc26285310626212caa642b99a2a079492f82a103ce0ae41d5850e8a6333ac6528c9118f633846248c2d181e10f4a9883572339143e68a850f0be65b0a287cd1504a2249c45284c11b3a536c20f8fe11b1a008400c82618a960982260d3a91fd10ae60f28d1524be094445b86dd018a058c15c8d1502c607649ec86b924d5094637d86ff2d8503160f382a103ca345492f892704a222dc26084bf012e058c2878869018a473429894f3011e55d4a1c92872d39143ea0e85f5250e10949ad82e71041130668a81e5124e09442ec81e70542497c36e83ab09820a8c39485f31ffe212c2bd8d9d287203c47d644c19f8a228494395d9105a3674178934684a3079c0f28d15124e100c0f3903503ca345492f82a10816249c45b88cd098a094423b84bf012e058c0ec81bd0d1a04dc34a86b90d7a50e407a8ec92d3a3fa421482eb114220c497485a4883330dcac68c3484a309441d5c6c7069d094636e825110620a8c1d58313283d0eae2f98fff0e6a50e484c93f886273fbc98f8a732bfe4c82151c0971d9621a2128d41d1f8a22842f986c502c6057400d80191fd22a620f3c1e51a2a249c3e984c103ca345492f892715121f4cac582510df61bfc59e834300a20a8415184771eb251a418b95891f8a0a7c3f782f100e60574212842903ce0c4c6338c351946306421a8e9a86270c4c28784188627411c61b42a3a4be249c1a187d30d0a56247e283ab205a109c15e8d9c84a334540f289270fa6562c0288a8924be0c4c04a83430eca0fdc15182a528d2094411386dd012250e4a1b476583ca0c4c1a180951a2a249c3e9958b00a22a24150925f0eca3d64a3495891f8a0a7c1788821a8724914416476583ca0c4c68a89270fa6562c028925f0686) (q (ReplayFast.packedGroup 6 0x33ac12192eca7f308b40394a838a7614f469c411d86ae29ec5418d4d137a37449768283023a0dda7e5cccf19963c6466a46979f963314669869719454fde48e93f191ce239422c8f68a0fb10f483e53e99f564a6484c93e88e1f06fc385c70b022a1c3a019c11500654f6632493a8a77717fc2fe8ca6a75f4fbca218072a7532ad465b53a7803e045a988c3cf06ba4c429c5c5d10bb61cf29b3ce6726cd4df61f99068a6cf434c81a935b81da0fe49d7813ea68f195465b53438bfe331a98ec91d11ce23943678bcca6330fdc2d2530f870a4a2407682f100e500560f682fb05aa093400a8332a6173e0c6f08532a2e310f419891710999462621e84831d3a47a456b89d713c625541b99189232949761e3848324ba4bf64f191e8a5c330bc9808c10a58f43243b8822d044a4e3c2d18072a57306446f7419d833e06741cd52b3822a33ca93bd087194104564599277022a56c2810c80b20422282953c2ed05e613c294fc22d0ed949de08a8f96a4e7006ca92511d82a21dda76dc7c51db5066e0cd816d223949b63248d2d195949ae5fb83d717ad47163fb91c4a48b38ec79b52258c9245426c3c1d71b0d488ea639346a3cf206c451440f86b210ac20751cdac4a332a8d0c15103de10528ced1e7234249b2879c83721e5461648b9652840308041315151986e0edc60d514b82a2105288ac22b07ea0e0a879c24925c142263dc87bb17f137066ce8cf519b61ecc6454d9d9b8236746465087991a146c66e50379936319c61a8c990f3654d2811c42d282937063d68dc09f8b364c11480729a3b0ef468e4fc189da13cc9ea93ef05e606342394fbd9d92321c7b2c7b319ad3d3621589dc86270c8c18949a191d226844724f0f9eca321c3dc8ce49bab0d2c4504d6386ea2fc26a3d3b7118534864f092ec9a1f2aecaaf4a3f86864fc23eed5c118ad1c1eb2582888e0b42649d346a599be38cc67444bda206343c61441fb947e230a08acd211e9a12f442481fb022a1a9445986b71baa5b2448a8d4725663f14a1994772b0220149dd44ff861a452a25ec6a51a423d34b6486b71a8e17e46ea8f0f1a423d3435281fb2d921adc6a385f9116604546b18cfb1baa05049598c5f28ee217c45d8c45097a4eec3f790c9287649dc63b44bd916604547a68d210d6e1a946b188bb188a33ec6ea8141256633d40fd8c5f19ba56043f894332876246463b41fb822a1a947a688b32cd213fc38287dd0e0e51da08ac6a51e9a22e44598d210d6e37546a392b30d1615e408a884903f63f140b08fc1100a4eec7de4161898259a208ad0231e9a1a9469086b72566375445c9037022a12f4a64816110223b2c04744bd8d4a40dc25e8d20a06f1a946908f4d0d6e351c6ea84ff02c6406a811cf4d1a421adc6a386a50d1615e42fc8dd51e1e408a816cc4d18ae514462850238d4a348435b90231f823d32811cd211e9a1adc6a384ff20353fc68a5960a9f8b4acc345868d0af2055c7f495f09f834accac0931c9f7b58643b64fb3845a45427d0ceb314ad1f7636088150fb93e06a1684149eaf06447434f4d91665a2a79fc349044e0a9278dcc650792305a784c051053d3b2e111876c9d931e6c3d38c849d0f37bc03988eb05de1db2735cce3195e3224b278c069cc70fd49d24e5b89de59b427949a19f022682708d01511d137c666f8c2b22fe30326e0c7b9190936763d78cdc9b1f41ec13d4d7b99ee303476a8c789ae71d8c0224d63921e5a626a8d60d18a9350e630953318f1348645982c48d4b22cc3524d0d8f661ed45fc4b3d8396133a586d57908a60b8c2124af5878a2f3a54cc43d2cd52a0653f8e088e0b1c1442e8b0c94eb1d041ab93870422358a539cbe5195a29a632a8c8692af2f9c65786551911226632a8c8a9107193464348618f624a92410c289276248923c7cca917c21e3632a8c828ecb1934626472d81be18b2394c64d17b119b66308c7919a6311c5f68c2b0cda32d2341c683282d1c96ad3864d14351bf68b587ec8dbb0fdca0c46c798e22f5c6348c6517ee177461846c5abc63162342cfc11f991a0e32a95a68bbb14fc12183bf01fe4bf49c345b3ad6e319a2c4c85b0fd916164f18ea88af73c24479454b98f2120c623453599f233843d78c908a6322d413044c58a363fc463f44c1856e202c3f344b1a34a23d2192cc7b222a303a18bc91f26310a8e6108357187909e62418eec84c322cc0624251a7aa13ba11bc9271465044e08994f683fb2ac45f641e78f4a3b520f2cceb19f231ec6248c2d181e10f419882430f1d06be6748cff18f2311c6158c0d282654c41ab816784863bb2095c7a503e9044eb078c7082170d5c84440f5848620cc77640c59a2a23040f28927018a09e40b381af21d21bec37f83f30dfa0c949c585dd18b5031668a81e5124e031407a835308960fcc1c2810b0936044c09596bf084a404497c412b929a12c43e990348227249c1f9810b0936127c22583530d06089411696bf287217ec34895631a2d042e2258d4309de078cb5f40f5818a079468a892701ea127c24d849d0226404481a81fd167a079c13096791096130411b810a8227345449387cd0d062cf437d810b0bae04ac7ff881b104e50e40f08884821717cc37d88a70696137ca1c873a81eb079468a80c50226026404a810b01ea404445b826104a220c442682a303a7) (ReplayFast.packedGroup 6 0x4b7e3e4834d05394a3e93985af0b62189a939c3ef20d24fbc96f4f3f80a23cfa932c4291c39497640485f5113d48de076862ea45b4f5424f84f0a447328434f8cc290a3214c4288016a2db31646388c3f1d622f92859cbdd18fe19846494fef99f615ec67e4f6d99622fa43288cce9e830b841a84eff99ca310cafe8c089def31441af8c369db31baca2d4e9381d6406a722c5ff26791b6694c862d0b5a065436c4b1d8416002458e837302f642ca6ffd3b12be935a601d803d25da2d2a5cac8f3061623da59cc3fb1bfd2c064e0893d029a1dda576c5e90d363d1a557c6052281116e9f88def0da2116c4744aab989247bc61b42c787e60b1a53bc5d9253203acb2f9392922723bc489963894e32034532c8e50ed616b457647dd90e2135222bc8e90da23f9a078cc6b246e2ffa049c9e3145e1d043ee409188ae03c400e801f012602440728f4100e214bc31641ff813212fa049c09101e2115c0728eff045a3dac315409181223a4c04940f1812603c448e8091252903c60788e4503fe37bc0768d6910531da431841ff83fe03c40498e45123629944148a6f8b5e189a532d5f91a91286e313862b0b5e218a0ffc0f11c8a024c22b8071118e4c3a078c093123a024422b88dd14ca3db40788f6b056e544a078d22303fe0b8c0788193118e0e12078c0f100e60e147a085ad11961daa049c45711d2286c0498a658d8214c250dc45711ce23a42d885fb003a286c7f380731dee030c9c44a1b80da064c7a0409388ae239c47485b10bf63db41738f6b00e6488c0c981ff1e81024622b83f91f560e0c1c2853101ce037450d82e300e6299447385b111d1023e0498091011e005a50dc457143529961fc84571f5655b250dd3d7251d280e3028c688bf7115c47388e91b5637bc4118189298e08942fd49f98fe23ec24edc37706e605ec16f89f88b8738fc41e85c30f1525ce456835b06ba250488f8971107e1e1a392c80d245908f655c8d4d04860f045608a8b0f521e1c456839d073206a43a3878b047a26ec32980ff020235bc49d926500c91a0e105912f14ad07a60f493f08acb0f248f442d1882e3e1c16882aa89631f2459c41e99ace50b204ec24311ea3bb4020cadf115a3b6201bc7d1101a4fdc580402392e6276a00dc35927bd00661ab925c802f2aac45b8aab002e008c459941e802f1a0c53b80170032006c5559417008215bc3924023a82e1c945ca8aab013a1a0c53b83f90aca0d5c2008fef075e4c7c24180170032006cb61802324e629945018037124e22d4990942f04860e644f191e9155e04ce3658d7e813b4c7c5ca868314ee008c93996c30036006400b8041013a04f409d84b103162abc0f489210d9635fca1740239556505cad381330046193432a8a1b14ee22cc48e892b283e4c8c98f88b7172a12c6b61801b0032005c5328041140600dc04e813b01d603242b280ab89060ec41ab907c804704ccad3886b15565b0c011801b0032005c020809d22da233445b88b511662e54990941f10ce505c29f88330c9a195450d8a77027a04ec2b780eb038a032498f84bf0aca120c1d88f77048654448b98a7114de1f440558e428267569c4358aab2d86006c00c801700824dec45b88b511662e54990941f282e20cc3268655143629dc2b783f9080204cc98f85651fde4c8c24184b082671b2c80d862702665166a2c9424a6f7231c555514581d2077c09b4e7fa5561b2c1798e7ea0371b2c3154aaba03651da011caab2642008ca3b87a72b4d008e55593210032006c00b914500461e8cad35145ab4e2aac990801b0032005c3d58a71282e193432a8a1b046e29da555c0190036005c80d88b515553f264a6892b2b0e48a26d1c6ed1066368a753c81126f50ca675383291f9213526c1c1011b061e2c3c48837228954ae0ca86daa0bf169c2d6873a815702ac04d829a9ddf32943538cfe9ab30f141988211090639b41ab8eef15be4fac11d8a7f13ae28bc21c843b20be0ddc3a18d58a4a703b49294937916e25340f193570ade025c49b4de99bd2230a3e1d099032a1dc42d6850b0f8601ca847c1b7211d549e5d58115179516fe00580b327e604142df856aaa4b1b943708c49022a30e2a8fc5af1b9954566b98e34aa1706fc09e52a3a546394aa7cc5ad0db134ce699915ea5e337d497854f398da30ec5f08eb118a9416e82d8cfea9d332a465a869b194d471e8e38c46a9af2b7c4f18f3c8e371c6c08a8f92a52730c49498c469eb3109420f81b91eb14eee23b841f10c93e4e7c993bb192553264189432a2df2b74a194865a2de2194b0454c3a0ea56a41cf54b9a04a329aa5ac69f296552be61c848318d53e4e9dd8f92a957409c039549998f21a7c633415382a6550a8b9c35722e551b6121853d106a1e2aa21d27f2caa02fa992cffd264a1082a1ec6cb1c214ed646988d70b1e05c49da45859cda120c2c28adea86f30ec3718c38a2e710ac8b98ea2a18f431c61d54339f0a582447a50c798222f4c61890c7185d50c660f8c6d1876120c75452dfac2a01ca806d00d198d1fce3f992dea85b23a440a8f68a82b130c467843d13ae3c0c10283b106ae0dd4064941528534d1c5f754158fa258e4315876d282a24d49c9881119e5505665b82372c0d280667587a51892090c1d9835717962e0c4698f4715a2278c5009414a83b3b2c03954159892))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a2c4dd89e114fa1d041219387042251842a991fa9423341c04987c70fa60c746c0826b267e28446428c7f1902321c99386050e8241fa508cd8104d6024c3e387d3063a246c5088c0318ae32ac61e8c6f19ae14fc6a7948f0c9a35fc3658cc89423360413580930f8e1f4c5088c51183631a461b8bfd298232b2508cd8104d64cfc04987c71a0e1f4c18e891b1422308c62c8cbd18e21b14a8b86050856274c4f68a0d145a1044a4782a71afe201c3f58695284128466c0826b0126341c3e98a11186230445f98c2f1872181400d4a11863a024c3e987c71a0e36041358a110a7e1d0499f938717fe2fd45fb8bf10c0a11e4a98842b145a22c432689d313ce300453286cb22ad28465438e1b1422181460e80f118a528465458741267e28426c0cd811a0e3e4c04987c70fa60c747448e950c8e3c22799cc2d19c2318c63d8c0f003633aa784ccab18a2306c6348bfd003632b274acc85182e31345fc8c650036321a744cc99189e2fec64d8c190036319a683c0930f8e246c68382609b03497c68a4b55a1661c9e823828e84d7246cab88e94818b025c04a886881271c9c0498e19123609ac4748f4308ca4f8492c88070fde0c7431580c4903f1e4c56f40c5916e4cfc45a948f116603146578f931162295c50889e7150e35e40e9932705421d6c323846e8e4f246c5198093100e246c135925911664f84544933f063a23a47a1862b116a523c0628f931162374470c846508521c9a063c0c7011d1c9e99f8c2518e62f9c4ea8c9c8da7431c62446bb895613c2087cc6306b230b2021c10f008516969a18ca484d7024c40f8f6b063a201c135430f916a308c1ab91d084d73a2439340939236239404986cf0da63452049c8b7116a22cc48d88e511ce065418e8073179a37349e882e505de0bac432933f11423ffc4188b550d961aec7c988cd075e1694135830f01262b7c47e82751ac61d044588a5713ce2a1c99394512c99358e65686ed197909d613a8cba81274cfc4eb80930d890c3e11b8f0884d70c3c135886900423cca5aac91b1b01299699f86c514ca35d46b14a65982230f45aa8bf2863b205c3e6891b14c90c3e18e830f11414d969ce806f031e4d92a89c1e3125a13d2416c5b105e23fa4413882ca77f0d1425484f2a5af16c484c9512a0c7418c5f883cf179e41ec83c83af03c64b5c492892d1232303460495f5181e019c5fa8bfd1f2a10a422793d5089a22f460288330a8a300c9df8bff0dda15ec34f93f117f54efe6078c09180a15146019439180e15e48648f0c9f2b13ac7ca93bf06a14b5e5e781e317e24b5cafa84f309de0bac1a891d52bfa22ec60755fdabea019c5fa850f180d57d6253849b181e019c5fa52d7979e078ca2b92d7024e4e4c1a584f509e6426425280170be604bc39e52d783c6515c96b8017021a50060f19400a8af0d14a2b55298d9654a2af8c3bf02cd57b649288ecab17175c84f446988d2115c84c931c90272474ac547c390261f0a963cc6d19aa3cbc62a4dbd804236f22fdc1c10e1500462fd880d08d236ac0088195258d579647388e910463da2070c0e1011d3d5e3808f56abc75afc1c255ddad4223d29fac3f927e9507640290c2a82b13bc27a831106a11f0e4068dab11ca065403982ef0f861a72409c81311ca3624392c5ad0e49448e78888f29eaf1c0c00b4de3924e58e2553cc9118c60d643a69639282a303c55387ef1bc62014864881119fe10cc9808ad113ae3d5c315939319aa24d4ab691229eaf032407496ab06e92a9ea0a83690ed614ac5538cff2bb21b048a48f5724052a9e3b68205282a303c631941d17de55b463d83c510e61a5431580e901be2a9aa0ecc6308661db41029415181e58e4648835906d20f2c1b989d913763f7c493892b19f2397463d54158c2250543b5876d0a5614a4114821f00e6023c071941d0c5550566488c630e9a1fbc6f18cff26022b4467f88b7196e3124a0a8c7b0caa55b45f755d98ed61db41f38b45213e175c3f34a018bd22802192cc7b087a1fbc40290c919f234f456b8955064a11dc7d3818706e113fe44f88a10be6427c27f87e8ab87212c4268016a7074e0c6d755b9923a2392752cea511a556c63cc88352bca21e2ad4c7410e8a09320ffc09703fd569e60e8c15185a304460d8c190dda1a7c9af5025a04a31ac74d8c388a2b24f428a8d5aa0eb0d7c83f9074ab3b181465a55998fce175c3f5410b821639b2ac9c1c1002d56369148420ab1316b431651cb895a472aac3c0e9032a18aaabac3310f6209faab8d3d112361b4c92c413b87f203ac09d556d929a43d2a0ecca50d9a43d2553c627233614ac864941d154d556678685a11d0e45aaaa8c357184d552e6458c8f190a151464341b9884a107c0dc84beaa9320cc8f744b3896a12cc00b55438dc63c1aa99c6c304c1544e2108791031201caa65d3f10c56466ca4ac0e3011d524e2a294931c61044e21e8112a8ef3ee4992542f857e1092a16c83f091e23d2a0fc92d2bb944863a39120a82f12ac2548016a46b525467d4321a46a2fa212ec01704ba4f6c42d83209a5314bc694808ea81f195464653f78c3e59829f8d393281d4f7e3b6876b045a14ac03953d781da1976366862a8cb7196c32e53a58ae6005a9c4c7c527494deea658cf8a647490c58f532190b2216c00b531f893e005a987c1bd0271) (ReplayFast.packedGroup 6 0x15bc9328936872f322c31390270c5a1a5406484070a4a0e5c67b452599621b2cb1144078fa25aa4a08876a872f06c461388b718860e5c54c8c74836303ac31688b7027606c407583f9260e3eac6938227011e1494ac380728363007400f872d080e4a6411585ad1a5104ee07583f9206a4d6c09d8b050a563eacb638386827704ec1fc8f0b03621cb408b4eb981d65682528ca5115bd0e5e6458eb9224e0e5c03680e90c564e4cad7512799162534ad750a9a2d6449a75cc8b319f20ffc45a8ce519b61d04645879d123e429445b8685196251e49f38c43198255445574397916a1f5c1ff839701d64ebcac49298872f33dc4598cf9116a339466d874119161e746138eb906ae2314658853f2152333c0f191d919821bb430280a714ae290c5438643072e524a8ecc3810d6e38d4b2c9458a033011480c9216a34f1a6caa15127a032485c3f250c586ae1d041d9879f224d3dbe3cf8243136e27845438add04fe39f49b785c31edd42ae12183b30f3e4a2a84ed2fd24753fee3a089cd014e2b7c1b0836313c63b9c1cf96ad1c613d7e1dc83571ebd3f9e33d867902de13ec6a94fc799f23394621967311fe359e7758d7488b33f1c22c8d671ed623927e3c8e90daa3f9a420c081010621027cfcbad0d82452407496449ebf08447304f5586ae08448a94f33894213ba71ece3d06e539868f4843d1ff50e061c087d69b030e043e98927119a14c420083f71b010fae1fb80eb253253847aa8386870322d42988bad104a0e043cb8045022a2eb471a95d727525394a478cf328f2552c9518fa319c90e06298838108020fdc6c08bad116a04541c083eb2cfa0fdc9ae840103fa0ff4a7289352c4e4ea407f8e61123658e21c0c8b5070204545d693a92bae33cc784c64d2a95398674d92b287030e042988bc11c6a1adc46688b726aa514c0618e612c2a4f8c8558525011d39862988e350d6e2eb445a81152cfa24aca72935d19e245ac34586df19e6044eb6e811305710e065d68cf1175a20942988f091c6a01145e086b726aa514c0b180c31e663e7c1fb838128324a1cb4385250df601440478e61002d3cce2988f09175a209471a804517821adc08a88b529ca10a406494531f9222dcb3e935d06ae02fc1d88c729e1310a408a88b5175a575c78494e5275223545658dc519e61b94b474f09975a33c274ad1d90ec13a3e5f083b5187537ae42887948127024c5e98c11078e30c26e9cc15090630b26c5cc3b2a4a30da6c0cbc11c6a1adcb4f4d4f98f6335460790c51921349e1fb8d269a0f0644177838108d52eb66e986850a61208e9e68f6b1046496a22dc91d08b50c6e18d826884f320cc13c409d8eea30545f88c2d232e120c04e488d86ae0e343ba9339090606bc776843d111a090c974869f17fd2e461ab8af5878a462253ac48d241d284699f93611fbe4cac2a344e3a8c6138ca9594249237422c63c47c79ebe33a22eec69f22e107f60fe8bee8aa71fe421f913287a30f445eb8af517a10f461e883cb078e2fda1e8cc1507a22fc221ac06717a90c765ef8bd9175a2f8a135c85d10be005a049d1a72dce305200dc8b714ea024c3e990350f8e0c7400d85dd086a09ac5828e950bba10d404987d3063a40d400d8b0514221f1c1358a751a0e1e5c48d8b9111663ccc3768552903b2ffc3768c0e886b177421a8f0901261f4c18e8c9918fa2fec61a8c670e82324c29f8d4f189e497c7e345dd886a3c2453a80930f8e1f4c18e8deb193231f45fd8c3519261d0429f9387150e193464b925f165a3a3c99f8e88886b3c2404987c7193637ac04987c722223c2404987c71936006c68387d3206a0c745828d631421006e21a80930f8e246c00d8f09103a326a21ac01b1236207400d80911e12024c3e9831d193231f45fd8c3517b6313c3a0835f0bba324a00dcf0901261f1c3e98797213a006c1358c7d17f6326c61a8bdb183211bc44683cb00960d5c21a8bb0803729d468380930f8e006c6118c3f1b02358c888401ba67e42747848a7501261f4c3cb8741003631f45fd8bdb183211bc44683cb1b15006e00d9401986630dc9abc65517a5006e04987d300361b1e5fc96cb17f9006e84e8741267e29d4121801b18fe305c5ec80ff076641fc1ce401ba13a1d0499f801b17a2177460d401b81261f1c84e8741267e29d43e9879704220ecc9ab8bd5003637ac36353578486362e0258d8aa13b0c74824cc8517c619546554f09a092427445b8f0901261f4c81a83ff0ade4d5c0df94008d9f1b3c6e64f0991663c229f0c47920e93c260498f090f8e29d43e9831d213a497c7478e949e133c24747909c8cc319845f24f09916e29d468380930f8e1f4c3cb831d1422154c83b925f1e661bb4784455399762ffc61c8cbd198e31ac60e83570486154a53acd0714ea3e4a2a9c3b90aa646529cecbff0bfe2fea53ac8b704d6341c04987d3206a1f1c3cb831d123637ac9ce8b91160a18145088cbb19022ffc60e8c39197a18f41d98a74a73b246c04987c7063a1e5c3e9826b1bd6341c9a18b9198d232ac63f8c3717fa32b46288b910aa6207460d5343915e22ac3028c8117fe2f7c61c85dd19794966640865517bd431e65b8605198d36065088deb01261f1c1ab8a110fa60c7468a8b2d1b013d0eaf58ca49d13523c52b4d81a91e295c5438e6a94cb0b946b2455393ca)) (q (ReplayFast.packedGroup 6 0x33fc6758c49194a31ec6638c0f17de32dc07f824320661a7c1cf86e911a520a60de883311ea2b745708de5154a1dcc3d281e71af631ac9bf8c668ee730345fd937f17fd06f66748c3f18e2326ca328d6326bd062607686cd105255e20a9c80f03aa41ac94390c902a610840c492532529054e0ea8397101e41ac406928713be589c40280e321921fbc23b81ff14f20af43f084bf037a054c047896f2af203b43b9496f8ed225ba53cc477101e0754835880d250e589c40280e321921fbc212818924a61dce3b990d293bf0afc1128fa729da06e21cbc1d51cce203c94390c9100a4df41f983532b2a0e5c4958d1490fb30043718bfe904733fc6308ce9181a2fb45b28c4706be504caf843aba8ca326a0eac80d01c6432440287ef116e399c0ea86952132064ca6383850ed20fcc4329649204e20843e383ab296613264198d6283ab038c40890c9101e203440287ef03aa49f43b492372b2a399c26493ef28920e5c4959294872f13d41cb84ee8ee7515434b8dfc899322dc43296490f8e0eac36f8d6320ee1cdc2ef88210ee620cca198add15c2379455288d510f221f43d284c917ed208602491a2875722dc01a82b915ba10a46f293f513be4aec2d941d59cce22dc40680e3219220143f783af07f20fcc46488c710ca59241d593d723461f1c3b985df0e6a1cfc6de904f03aa1c423e3cce92c223bac3e347738ee631646b1934918e11dce419943315be2b7457089e31bca2a94a69887926fe1e945ff43ab901a2014b24886528aa2b7c4f18b41239a193499340e3a1921dcc07183ab10423454a9995f8904322d41d5465b9dde33521d5c7730589038e07188b50cb5038e1d581150ee6208462a80e31fbd208655390c924c204541d588050ee6038ca5884350cd2556a071c811154e4ec432d83ab01c6087c12a82030fc25802071c81107562a9c41193b12192023c071862a8e33318c6528bef181e30b41e580d324fd196e08a880d100a1dcc1d590c9101e208453c961f1182196cade945d2a021e84460892f0fde1c64693847719160fec90a4d27906623d4a598add1ee6379498091b11aa11c6641987a109ca23547c78acb1b8a23cc38c92c699171fbc0ee8fc109de0c8c214913294f3498480f4821822a2034402877307561fbc4108cf719f233d462e8c2726022b2c6e29497116e00d2410c773219220849308d149043045440688050ee60eac40887ef154e4ec431388211ae61b7c7dd872d116e00d456f8add13c637948208a79164b2d94ae94a7994f2551a553c7731a2929e64198a7915ba2b846f28aa5260235449508c1694f323cc6a088b71b151dce86480f30ee65a449fb4937a8724e0a0adc15b011d244e7a480e1070916e62dc878a886b10d45e848238b0214a46ff477389c203ce408943901e60074a65853081e743243b980f3116a09840768bc08ee720444078863178214c22c4c01727b61622079c8112872432434686df116e22d41309691178243240c580c9102250e4b2c83ab022a203c40688050fde03cca8a85f90e7e22d4495872d0ee630ac9a58c148ee700d47a7886501262b7ca2189e32ba51cb65538c2c87570eac3b9853087571cb4864811510461bfc37d8017057a51c41d58cfd196e19245e08ca487571cb441186ff0df643240ae88112872005c34882bd28e2203436f83ab19f632d43248bc11945208e3b98d0287571fbc3f08427084a11dc1d54773a192057440893b10d221f842129471144d1cb6864815d10220a242988a791a05185645588d30c2a1d62203c5b109de13b40c782ed00e50e5e1889408870301243278cf480935b3445a8ce5177e2ddc59588b7188606c46138049072e31d41d88407198204549308cf92ce61cb40228dfb19b60e043a08ef31a9229fc8f48cf68e5b22dc62188b519ca06c4613839718ea101c660872d022a59cc67c83b1177e2ddc595877319ee24d484e88cd048610046044773880e33049308115009222d45d686c11a925562396c11519f22efc5bb8b2b178203240558cf7123a1a12203c1b1184e22dc621839718ea0ec41ab88b519ca2efc5bb8b2b080e4374667891319f232c430286ed11fe3f1c56f8c0913c6204c5e48cf6880f101c4598cf88b5b1ce439f87010bf1101e1cb81b1116e22d463a8c43090623bc61383b106ae339465886050dda27347e38add18121f448408cda872f322c6588397129a588a1cbccb1072e01242888c8b116a33942038cc1008a37ec3f78cdb104a40642b7c8312681101e65881b1184e0e5c4598cf9009222dc6218357116a33946458605080e1d0466d87d1206a588c292c3ff0a49101e3cb8c8b19ca32c429f914114ae20c4a3c8a8721524e1c3e88c088093101c67b8049072f247c8528cec8093101c67b8fcd198206c461388b718860e5c60483b3206a1cb41ab88b500922c94074856f119a1f5c6f788230ee2341c473456f923a242c6678cf90dc63f1a024c3970362309c45b88b50092278470d856e809331d46218c09076633941218357232a01222b7c40719ee06c461388b718860e5c60483b306ae409c31680c906ea0ddc72482050422317466d88231bde232c3b94407880e032431644079166101a292c1e30ade542c49b440796ee22dc62181b1184e2cac5df8cf9015631d43138695072e30241d9903506ae322c8c095af0a8e) (ReplayFast.packedGroup 6 0xb7c9204b4186ba033c1bb4515811a1d6c3ac820b0a292ba686493de94f3069c0d6955c94234e4c3134a01a60243dc86c49df8c56466c06f49cf80523f9a49ac1031b0522361d8909c823b0efc08e487d91de23fa411c8ad215920863a095b08e5b0454847471986d2363a374c1151e1919861e291708bbb0ec48b945cf9182014a2d2c35f244d05a63cc90f281cb428c5d6408f81ca023a0acc159011d057e0af808e81b7036c04740df81be023a06ec0dd011d05960b2808e8187030c04740af815e023a00fc01f02d1007600e8168822f007408b454f97b62f7c0d18bec8a4f2ffc34f8bfa89c7526463541f59a5a230c3d48c08837b2034925815381c6203440287ef02a604ac0fa8d151166568c3e88b550092253445b95a709ba06f441984e31a7a2b2c6e288f509062aaca5744e398d631a4a4c86ed1e0d13260248f6c83eb04ac3e880e310224324406880503ea03a420088b3116e18aca0388cd20ee24d487f86950fde55b44698acb1b8a00d4a2a847725ad07d609587d102a6038c40890c9101e203440287ef086a153c36683970c56286c45b88b3032250bc82581f50e5910d63c7832507a354bc63f43258ca21ca20fac1f5183630dc6588c69090613220fac1f50dda409460e41f591fe2b746f281f50caa305c69e8c6483eb2f4469e8bd6836b23ccb159560831b01245f4412b916e04aa07acbff01ea32f2095c18d025622cc40680e302a62044864880f100a1fbc0da854f03ea0c946758c2d198e303c6248ca50d3e0d5c1d988d30dd235d2192c1f50a9e078449583d100ce0c9464d8c8718b24f54a0a83ff0cc10f4660e9197296a3062192c1f50a9e0c944198820864b24aca598695075506d60c688b3101a054c40281b503eb33fc6158ce9188e3034a0983d0836b22cc40688050306063409584c301c6054c3f78fdf036a07d447b8adf15ba2b844f18de5154a0c9460f8ccb187630041ab90e4864b3ec46608cbd139e32020fac0e320ed063619285a5031a4a520dac1f519fd06360c685a5064a11dc09588b302a6432440688050fde24ac0f081b51e86208c21a8718836b2044407880527aa3e9c278911906a2475418695630fd906362d2832508ee04ac459815301c62044864880f101a20143f7818d27aa4a540f0852706a20c3449592190755063623b887d031a06d40f0852706a202642fc93650e7e1b7c34a88230e3237f401a418d90fa10a4a95818d0bba13cc1d784e30d2e284441144e389c61cfc2e787388bbb060c1918351013217e439f94b11ad6586c89988228b4b20140c19035064a11dc09588b302a62044864880f101a1fbc02481dd07fe16942ee887d1f8213bc191842903222e94a588d6b2266555243ec92b036917761ff93d5118a50522d2c12b064a253468a4435886a192caa74325825622cc40680e302a643240b5880f100a1fbc0c1854f064a52c4afb8ae915a62b2c5528dc5006a50dc0d688f110fa12349bd923d16062d3c8be8c54864b201440790c90256153c26188b302a6038c0b5880d0fde0c922a7c92b0d9a0eae0f0917a864b060c1928cf719fe33a46629413191e0eac66943258816060c0fa8325184e30748cb8c17183e0eae37191231d790c960c183ab180230241928bf88757060cada83ab19722d9c58d8baf199630ec6418833092612542a786a10b4a356c69b89c51dd251b22d2c32d088644ca2a7c49311a63d1c7838ad30bca16ec552923d1ab50eae1928c87190220cc8d34325864a1a6c8bc43258bd2234c7a38acb15aa20cc41d883911e237145358b6f187e1c8c7eb8667039d07d667c8c2d181e324482d8a0119a904ae40680e31166054c40890c9100a1fbc0c183ab03ea59cc4328aa70a9604ac6078c7b078a34f41928ad3154a0e5c6a7412b901a22cc3f7880501c6054c0c181f50a962a9cb39903b295e20cc0958bf7186231941218c6923de14fc78b41f5835e07940fa917718e230545fb8c3107a30d5c1d9816683eb07940fa8b2b16ee2efc6728049184e302462183d1048642720fac1e50a9e30445f98c3f106607d22a7d5310992027461144c99a7a10f456582b91b8a132447a43ab8306277c2a781af075630b46638c0f189231ec65283b30bb90eae0d785a5075630e46088bf3186a4ce42ee43ab8b4a54c4446919710660d5c5b78bb7164630141d59188911b1694a9894b30756223404e45a5a2ee31aca4c94b28a9f2a9c53c854b0b4a40eca5788330256319c5fb8c3118ca52649bf82431e8e2b442a7936a94f329e42a5c54b19fd29e655385a514f240ea553cdd3182129e641994af0256319c5a98b0717ee30c44b7949926fe1e94249835704860ecc783933d1e8e2b443a487470b7628f44f1893d0c4602c4976412b9066120c0958bf28b4b2e0c59b8bcb19d630b46638c0f189231ec2d28ca50d3e1e941ab8a99090207d423f933d019e20d48a349df96562ddc5df8cf719f201246138be918864e8463a94ad193d25be63585ff18cd20a63288bd88ee7032475b41539166054a1cbc6cd2995079e8198bd717ee0efc61841d5986e32d46568c5117fa3c7c6344189844a080a0a9c8b7072e0754733880f20d6038c864880d100a1fbc0a981891052434ca5781e70b671bb461b848318d1079e4149673037a20cc47f8add15c2379455285b303ce1dca414d1a31052))) (q (q (ReplayFast.packedGroup 6 0x27660a8c23182254c404e41af8a9606ba816c8ff15be278c1ce839b090658d481d50138d46259241bc8372025169e03993930e6a169c313502598721a7c61a4fc1885210cc20f814487af10b423c87410eea0d7c12192391f8227844f2934314fa27bc4dd8ca718fe2e9c5af8bdd1d6a104c305860d0096051c1eb501f8fe24aea760c42d15a22b5c4f189552b2e13341988bf31d822f3a80cc65517c93f9e32a8c1a9fb752a43ad47c38d3e37ca008c0110f853f4eb598c329f8f467c5e883bf18213f0612193e09f77019c60a4ed59daa3c4678891ee83f307e464443098f120c243c24f9d890e5b420fcc1f91f3a33ba7dbc3df1f5507e60fc8cae817702ec46b43d7841e0a0a0fcc1f907ae3d94a47853f116e31047db8cbf022a33ccb378fbb15be3b9c9c38c071b022bba7ddc1f918e604546798f6504c239bc47b8ccd0dbe433a7dbc8b718820f5c29f8f65291e3eec603938715162b847db88b319e53eee3268ccd206208dca3f4fb783f23c7eb3789cc83f332bc0fc8cef2a9a40c445b8c412022301c6448f1f184a0f5c7b2948f0a7e4e1c54390c519b13c7e644903103f233bcaa68caf28fe3bc645b92fb0fa604ea483c357042243147b741f9995e546464481f91f6d21a63518fda87af3d9467141f9a06224b47b281e3262632740fc8f7b171a517c644807106961a542f98f1f10d20f5c59c8af11dde10a49f78c41291637a21ebcf6519123c7c46090310fde0f5c3ec8de911423c34214831f09e121a69898c9d206224b40fc8b8d1eca322478f945f0be61a547bd834b03c645a400b84ab0d762ce421483d71bd107e60f19031125a23047b287ef03f23d5c1a284a916723dca0fcc7ef20623d9449681e310d21b7c9898c9d118233cc48383d71e4220c4778873f03f24e4a778c92d0bea17cc3ec903511420d2c1a28073002e06fc8a2490799e61fbc8188f65125a078c43486df069a2ce40978af108ee3bbc0e088f71882005c56f9423129e17d446193ef291521a63cb93b71de22ce494885d1063e241c4344f7ba7262e327b9c8570fb222822f8c5f30be1213e381884e9edb18146574f65995e322445a865319dd3d3e4288e250f293d0e0df873c9e3f3b247b245f1922e17c2786c8a11ffe21a2778c797248e4eda775cfdf028929b6496885114da3baa427c4ab109d3bae4288017068a22821ebccaf07ae49c467743d79de23bac1eb9035116e04ec2928d149de3301c61283cd19de0ecc9e74eef8946129400b4eeb980e31cc1e983b9279e33ba1ebceeb18822f9c60383d7116e33ba775cc07077e2f9a724c92d27de13bc27681e11c070d2c0394dfd9eae242235dc1db0d7537ee69a87f304261d826f3ce3f107a46a2099c921026536f61db83571cf936e641e8db89b070d5c1db84451fa637a26bdc7c9069a4a44451892d1439341e241856498ab1bcc24388f698a71d0453e8de514ae38241b5c36b11a9313e0f1892d16712f5621e81a28ea71d4c8c64b978dbe1cf25a7d3930c61247e3b693df045a08941cb4145916a05123b2c6f51c051c763d281b59aea22b47784145989a31440a28647189d051645b871d0eca316438e8bf5185e051462e8c131166318c3cc8c4b2a821c74ae581b518a91e664198d7a828b22cc0a28c130e3a1d966288c4d027654f20a2c01b18c205143e68c590e3a2fd461782430eca314497d953e8ecb318c6178b03172e2d3c625886511191c7662888b70e3a0fdc99f8c1308022f541fe8c4b18b230bc0a287d10eca31744598c6310ca20ccaee476597aa312c5818b97169e006c63080191bc6410238ecc510e3a31343b28c551256341ca9e471da01e051645981448bc740440dad0350a49051645b8c2f18a2051400d8c6118c62c0c5cb8b4f2b96315449381b50fa6404411b88cd18962f541fb8019182506d662c8c5717ea1e7cad688b7185e31443a08c4d0a7e19549c38bd5150e2a3c09d8a7d137a304c99d90ab0aba1d720a2cc5929be31840a28c5318a256b47bf891d2701051662c94df18c256b448f8c6318b2537c6308dbd18aa1b8c62e883318ae1e645818b97169e312c0da8adf15ba2b847738a55154a42e48208d8317ea56ac198936f0fea21fc62885e30e3a18147d786790cf615ac5158061028a252a6ded5ad0d96247480d862711d223940c882f327d9357648e86cb0c4e23a4a8f88e4923f247c6ae4d8f924e23326c1d5cd1a0f341c6298c59046e31744598c631066360c63088b7102650cc3e88adf1dce40b26c1c8cf046e318462e8c4b16062e5c5a788b318c6537c41988b7286630bc7338adf18a2304c4f186051791341e62c8b03172e2d3c08a82611afe318c6098d83189601146308d071782032445b80ab185d341e6098c6118c6312c5818b97169e315445b8c2f18a202ac37280c9207e4c2a022d261175a3e7c3608fcd229258046a48d07008a415c8b54d83822a03948088c6129be1f444a695cc9aff0fac1304781915a1e041ce4d7b878a0d5c2418166836b1b8c0da4a6583c60f9427946d1909235fc3688f6914ca115a6b9c1911a9135ae2e382ff12d935768528c5a9a4f20fc6934d518c524e146ae4d4b8fea10e41098db11a95353e2438f7a9a5320ec693c48511e9322e1e48d2b1bce34fa5f6c3cd23c60ddc1bd9101115a0b7c8bf4b65879a1ed48af875d2256) (ReplayFast.packedGroup 6 0xec446786110f86423411b88b7238d1f0e45b93388bbb379474e89ef08fa52240b98d3d0b3643641ac90cb09a2386c21985dd005202cc4b489651a6a26ac4e38983131a38147168d3f11f23cec1e380d90f86185c0a8808121be295a47cc1ef11f2085a716cc9f13aa063247cce9d02e611f41b4840b04da460487691e1140a020441d8dc502a219d447c4e059bca34f474e859b13de11f4a44817306b2432c26884331c3643642ee802912ca260c4b489ab1a6a02cc30880d9078e36940f7807d13e7085c13b87f116ee3e8465845dd86ea0de41e283c7005607bc0c689691a7e3812268d179178646a44f98b9b22e62e8c8bc8bc301460284219847d09a228146e28e2d019217744be4e2d974e38b44e68baf17822eaa5ddd41d177527ce8d180c922e627cc5d151a991662f2a8d1d179178601e403b807500b2015402b8e1b1bca10cc1ac837506f208148d18bbf116e2e4c1d98b8b116a22cc8948bcb0a8a2ecc98087d11e4d468e4598bcb2346404403151a3916e2e4c2f183b5170d467e4e18776a31b19dc52b51898f924a428bec62b22f703241bc8205205d45e65cf8653174d45ce6f28f250c221a7c5d595db0a622f0a13bc75104ed2ed675b8e9c89fb13f45da51718b32165c46c51478d4637a2899c07100da1b6a88cc1150a621adc87a4f3f8fa60fac79f50d3a632043a82dc1650849099613280169ff32c4400b4f75821e303c1e68cfc9d5f1f040194eab8f9200ca72ec4310eed2d665ac902e8e1736bc385868a9c231d141b2c365145938164d582169bc31fc4a014d97a0b6235c67f4d798d6e5a926b6c2ef032201ca5acc21f045201cc0ad8288953323cc2d988f495034dbc41f84851ee926763fd929d2a89236e9d482751ac61bb42a28cc490c3234c7528acb141a19ec3f888d3159637145688a3d11e623dc5ca8839034a34dc51488610b16145c2b5486190c2188c059808c919737849bf47bd8d3e1bb487d469d97d231d46218eb1196116ce2d994ae8cc33fe4649446993f22a0456843ed844601ca0f2c62b0c4e03a46a4833a821f043c87a41c581d6289a087cc9109ba043c45b813b285105b62fa8d96821f3244607801119f222d467587ab003633fc81a8c2d1bc61f346708211196e14fc9a38bef116e31242928eab18f62a1c70d931481173844624401190d633cc0458ce1002205b449581c5021e22d409581e5168a0fb445b964887db4a343f385d710ce0c7c93d88db06e107960458ce10f7a05b20e2c10f02da24ac679808b19c2004464881c5044a1db4465940507060794075942883cb1dc4010869d2ac64a34702410f82da022c670810f038a13749b3891f27e2232c1168a270ee214a404741c599e6022c0e28ce0821f33cc0458ce1021e071645a812a821f33cc0458ce1002233fc86981e5021e11a4663853107da2f02087ccf301163384008816d181e24ac63d8331185a0f14869810f19fe40d40e280c91532103e45b8c4887db14c435b81b701bd071621e83c50662198474e847715ae255426a81c5027e04dc46583ed28ce0a343b6410f99fe24ac63d8c2d087a043c20787bd918a1db2234c6950d3e3294294845781be18aa207c20527d622dc43241e5811633840b688c5223105b645b8c910116338426e88b519d632dc29f886b19e604ac0088cff181e1ef481a871317962cdc5c18c4904864d1c5f7813b185a58e41ab9515198e431c3ea87470e92149463d96490662079423b848108fe05b4a36878b1a6e20c449e87e50fce41b405782b70a1635b20b6c43d07662a1c5478de513ce255474e882309aa1a8c4ce81d0802324748838010811733cc6488c0f0f7a40d43898b371706022c67f891d211e2cb422b8469028a31ec2148c2d066208441e28b5913b2274c70d8d79137635344f68a0715d6397413f8bef116e31244328cb71d5e08ec11f84cb01ee04040e281371276251c0c88999138e11acb5182cb02da0aac207408b89ba21ac3f888cf196e022c2b7c5110e9a33cc64888b5215215bc675408b90d61d3465b8c91181e1ef445a88b70c4e33ac34a853f0115449e0ed922ca24714443a68c91057a1bf4418885b268233aa6cbc6c91b2d44468478cf2974b0ffc0f184f309de518c1758073032240d45d250ff8fce1fac2eb8582a0ab415443350f38d3e3c46376857a9d833c4443f46858d0a09823e3c7ef104a20bc9d4806d05e20b9c179838927761f1c20f8f5903721094a768b49012a030c9a6801e8f8f0514b2487c712363b0495d50e5883e12bc25680168b6301c42d895c8a1bb026404a87109acf23bc1c68c23183630745538bf11ace2732708c35714592686365891d1aba189c70889a0979b1b2c48e862724d24c742d78bcca19f02440a241c7890e071ca1550b984222fda84ec8b5213942b6635869b18f1428e0ba9128a13b33b484e88b3243d4276a3c91109ebf504c6744bb798e22dbc5db8b23187e40ec7af508f923a07a2835c4331565415e42387e69afb35f4a27868d0d22175400b4d7d82c635f2820c443239e36c2513c387045a289c1c244bb81b2002425d503f8ad619e2819c8390de23c8236ac53f18c9119e7b584671ed608b436a83889bdf14a43b846d59ed608b436a8def0c4a1dc2815c69b20553f9e5e88fe7182d02766118bf111de309c3d2809ca0631e7c121936f1ff5)) (q (ReplayFast.packedGroup 6 0x3794219835910aa2b3467781f9197e2dcc5938cd9094e5abc46c8da5180e1a84351821312ca1a0c74487c9109e29b2566c78f122a03c44f78849174a22e46fe8acd068a3dcc64bc3fb27ed2e9623b8b3ba2aa4362566c849122a46146fe9073277d21563c7891501e2386c219836910aa081479d8acd094f245467784a7079e078c5f34af390921f9a253c36919de0f341db83cf20c631045f384a7167121563c7891510aa12ac25480171eae17c42f9885789be1cf242ac78f122a215c8b4918512122154a88876d122a076ca4f48578f1e1c047ab88570ee20454078909f0fca5a2a566c8490fce2d14544c7cf252127562ea896fa13e1dc23e1c7cf069a0f8c152478f822a379421988d70f1e32e4078921120e11e3e08a80f11bca10cc46b9071119e36ec68994e88d0719dc89781ef20cd197670d843306b20f2475092410d0503c645980f08cb70b74a0d827681e311bc18080f11bca10cc4678ce1021e4c046cb87f119f21f4c6f1461988de03c46f284331166331c0d18ca488df22d418080f12232102c13094850c4d0f867b68a56860322dc18042339aea090c119430181e2386c6f28433119e0d64459810f18921f44b1c930111ae1fbc34a876d040a0de498a80c918f618ac495865a81e3386c6f2843306b20f848ff846f01e224ac1f088b7060223bc4f78de50866233c1b483af119a22d430c967d091a0ed486c818d054e405c98095070d2a1fbc3f587e70c4e3bd4ac5461992560ebc46688b70fa240d4292853081e30c041f080f11c363794219836918ea4c0446b87f10fde1a54637919b0c32019c3e888b70eda024c10f84568c330da46d282050eda1f447dd430187c211bc0788e1b08660d6449383010c3231bc3e688cd075e36941ba82050192197230cc46f07c222d4078830118e2386c21983590e82295c30c8bf7230e2dc230cc92706d208dc544809318d20dd430280c9178231aa180c46f07c222d426889ef1c3610cc1ac8369116e40442f185311b4a0dd410280c9178218645b8865d19761e3c5b590291f0e123418090d88cbb1f3432e8d928f1f448466b941d19c50c0670d88b72022178c2988375016605bc10380c9040a36b46f2911b12821a844e188d90fde478418083050732278c56f88fd21862f0413a46199c3610cc1ac853106ea36946d684d113de37945f98bcf168630145ff8f87091a032c89090d9059e07bc85d893b0d42269446c87fb042d14c61b48fc717e60ed45e7446f81e2386c219846f0a6231b4494861919921c2479d91b518021f4c54492fb1d1d1c2610890111801186623780f10a6231b43e692fb0f1d14c623780f109a227bc6f28433119e0d647ee930111ae1fbc2cd86950a621d3430c820500560b747a9941d12d226ac031826d2022085c85681ef0e12514a30cc46f0a620f842198e1b1e760d641bc80290e9a379446b93010b363f746dd886b0c2203c447784d113de159c16590cb05a612442468415028202cc0a88991130603641e592050f9a0a2445b8c31159a2fca298cde50866235c980859b1fba11bc43584d113de0d642988b1f0ace432c24690d68a633794980843311ae166c7ee8dbb08de0f8407884d10e2e14c458b8c6b12d2252449489c7130a1864108901117fd186630889ef1c3610cc1ac8f3b06f212ec1da83cb18722a245ff45319bca10cc46b869508de0f8470d835923ae3794980843311ae1a5438b859b1fba36ec07884d113de0d64015821104161d444b48949138e264c3bb81410d1a1b7c29888b70c3114c62468f2d21b202f42984619986240445f945dd876a535c821446f89a227bc70d8de508664c0446b859b08de152438b8ccf031a2cac6dd86ad12d2252445b89c71326310c7c3848d076a43646d28a530a634784293c08102a111be6f2843311ae1a5498087ef07c2386c1ac846f1992018c3e8876d040a475a237c8b508de0f846f2843311ae1a546dd922106b2386c98087ef22f911be46788ef2a9619349d443e18a6222d407884d11c3637942378527192a32ec65e8c6b0bba0f845ef906b24090f8658b8c95116e253461c87cd1f260f8466045dd919e1a5c792452788de03c470d8de508660da4205852718ce32642ee87cd116e30d453a8c97129a2f6c1da8da5193a0814a0e45dd91de233c46b95a50d2e1f444a6828e8a4f379421981a288df3794219846f1936068c65e446f81e210cc1ac85450e82295c4b7846f192a330429390112739149e70d8a7d04221e7c30c837888df37942ff8c9f1e4a24a42ff89ef1c3610cc467835906d2102c34b86770826404423b846f0a4e2e9479d83cb17b503c64f78de506b234f423e8e9d0fde4364a4482a70bba1f0c3a681f901e2415c4ea8c9b04c21d048c68c9493ab11f44f78de51a7a1f0c3a681f913aa0d64811948902823a7434a86910e9a2d724eacde51d3a34f43f789ef08fa436415385dd0f861d340fc86950fce1fac42588f9a13e189a078c4c31c36379421983590c2247944ea81a301e2415c13040f19c36379421988cf01e232e411b854e8f8717744358de51d3a27bc23e948902e634f42cd83592196134470d87c31b5a159a3e1c7c31bca3a7469e87ef0bba23e41e383b110d627bc23e948902e6166c34a83592196386c2198af3046e22dc61a8c3d18762cec8be8c3895e72bcc8c948f9878e) (q (ReplayFast.packedGroup 6 0x1d243a38855018e16d40218016816f04a470d835908660de46f288d702fa1a5498080c91e7607c407884d113de185c05b82eb05a6432c20a81a50cee05444c8898301b20f3c8e142eb8e9a05f42cd80290acd04a670d835908660de46f288d702fa00a479d82eb0c2e02dc23d812901b111ee6f2843311ae4c042cd812509a227bc1ac897f130a26344a4871705a6432c6708415092219dc0a842eb9c360d6421983791bca235c0be93010b3600a479d80f109a2295c17583cf01962dec66e913f26090bae1ac8a571bca4c0470d843306f2235c0be859b00523cec0f8812501e213444f7836905d633745b58ce10ace578416990cb117a105466b80b30e921d1c4a18947132626144e3847b03460362175cde50866235c0be93010b3600a426889ef06b21c5c2c8894912d2264c4c289c709761ddc34f82ea89c707c465880f1243607c626889ef1c36379421983592602235c594859b03e2184427186a30d063cec1bc8029129225a44c289c7025212ea341c4e313de379421980f1024a21ac59488d72602166c26886a3005625a44e38a030cee26ac4a4898503e2184470d835914ae09dc136807d1eea0dd425d852790ee3242271c1f10c223794219812511ae4c042cd8b2909a2386c1b4852709c600ac341826d079a3f7c8f9871322e91a0e29384e31bca4c043f8843311ae2ca44f7878e8a4f379407893010fde1fc421988d70d2a07c43088e1b06b2330c66e917b238507c66f284d101e21a0c597812510d632848ce89bf131a4b3c67e81f10866235c98089ef1c360d6403e852706f2185c06782eb14ae11ec209468383e23794092886b26021fc4594843311ae27bc2718683194a01f43c7c52702e6419c50181ef235a270a293c02b1bca4c043f8843311ae166c59484d113de0d644a489690cb6264c4d589c714ae085c50180bd0a4d1a0e271802b1bca4c043f8843311ae166c59484d113de386c1ac92cf233a25a44c689bf1356280c1758375079a085c004852783de538a175cde5259e10cc46b930113de0d6430b80cf14ae05440d282ea89c73794219812511ae4c042cd8b2909a227bc70d835906d23cec1bc83cf005205f44a4896912ca264c4c289c70976185c0678a5705d611ec5c1952d117a2564675447b891e124486f914a85d74364a44852721bd07c66f2843301e2049443588d72602166c59484d113de386c1ac867303461a8c9118ca5161e2d6c4a4896912ca26144e3807d032a3cec1bc83cf097506566f2843311ae1a8c980859b09a227bc1ac868303e1049626889ef1c36379421988cf06b204540ca930111ae166c175884f1b5a36941ba91f305ba25244b48993130a271c09284e3140602cc23d81510346459449f8c9288f7020423d865da3c24362092ce1b06b237943c784a7032a0bac4278dad0866235c8f984d12602166c6d282dd00c22a5c4b287130c2245d40928b7718ea19743ff41259bca10cc0ca88d71c361e3c175884f23e613441ac8dad2602166c6d282dd0e2618448ba8969138e26ac4a4898506ea27bc25d8a030cee295c335812504ee31949668b78940710cc1ac841320ce0c0c8f0493f8cae0baa427c3c924a90bae1758de50866129c07888d72602166c597811519861a8c2688cf5165225a44e38949130a068c4f78e1b06b20dd449f84ba85d703c40ca8c771bca10cc25388d7022a330c35193010b3613445978cf5165225a44e38949130a068c4f78e1b06b249241e384bb06f22c9c0f8c65b14ad0656078884f0f1e24644f78de50866233c20581f119de22ec62283b517d6065425496571eae21745d287ef11b21a545c64195875e24641b481e309e613bc1758473032a280c7ab8738940722ec1a08c450766302a0f8c84f01e222e467388bb1c36369408a80f1109e330c659860506b2295c0f88c4519de129c67a8b2f16f6134452a89ef1bca10cc8908a0311b20b743fb8b012176104c76c867a9407213c0788115198632cc302835914ae1d0466e8e1b08660dd4064878f1232488c6468a03013212a442f8b352c8d280e078878f0d2a24647ab8a02909f1e3c4278f570866379448c80f111ae1a54501cb8d27ed213eb4480991c3610cc1ac8de50f1e213c1ba885f11ae18745014b3583c6501c31692a71669280e25381151bca10cc98088d70fde1a543f2909f0c4e2ea447ccc9f0fe23262427c91906d20ebc1e6906311ae213c7ab84a9068213cc0f188bb2b09213e34a891911762e34ac244a79bca4c043f784a701e2280c6778a0311f2379498087ef109222ec4274a0391f2280c6f2843311ae4c042cd886b09a2386c1ac83c914ae36b48f990412482159a47ccde508664c043f7878f122a27bc1ac8b3b18e61f9c15388f92d62104247cc4330f1e379498087ef1676235c08a8c730fca233c27186950e0223e259dc84918e5280e08a8b3b140631aa59dcde50866235c980859b0f1e1c4c08a80f109a227bc70d83591676488c1e48ea11b5a0dd48f982dd0c2e45d44b28b5b0d052cee3088b278f1e1c4c08a80f1164e379421988d72602166c26889ef1c360d641e48ea11b5a47cc16e917512ca18145af8682964f48746614acd99321a7c65d4a6d8e8232aa42acb7b165e34e226fc9151212505c2f885f30696137c9c9873a909f03c44f78c4508f22cea253c78f022a03c426889ef1c36) (ReplayFast.packedGroup 6 0xac4b489c71292264c4f783590eee02f40a88081034a197203dc00300f600145b38dbb22390e06021802b1bca4c0421988d70b360b742688949132634d4068803313de0d641b48713125a078c17b865b09c6295c8318b3908ee4364a4481ef017a19dc8ba815100f644d2068cde5260210cc46b859b008600ac0f884d106b22ddc03e848f01a20e0430892cf0cb6136452b438183e2333c6608b771bca4c0421988d70b36010c16e87ef005613444f78e1b06b2327c8ba817320ce32c40f7825719b60b4e8bd8bc084af0b7401589ef0ea21ddc52b89c70c12181c4a340d183e201f45bb848f1bca4c0421988d70b36010c16e8033005613441ac91e51fba259469a865b1352295c068820b13e503464d482dd042e002400683810c1d00ce0f880f1006633d45bb8be900fa123c33180d080673794219803304ae018c13682d3079636ec5b3848e8797379421988cf11ae1a5c30880d117bd0b4e01980f100c6379498087ef00860814755876d0ce6095c6f284330066235c16983cb0d4e198c5f043cb81a22f6a169cde5260219cc12b843311ae166c02182dd005613444f78e1b06b21844169958506ea47cc4a48969130a271c06884ba85a718446f280f100664c043f7843311ae1a540fc81b704ae018c7558673069a166c02182dd00560814268835907c60a7412980af01a22cfc5f08be31fba082c3a889651282295c3038bdc81a33794980843311ae166c02182dd0056134470d8359079e0344334917484af37940788033260210cc46b859b008600ac102812509a20d645f5907119a219cc26b8fdd04ae302c32d834d14ae0b4c62283e3156d0b4e021802b1bca4c0421988d70b360b742688949132603c44f7836908163e1c05e8151240229e42ee425786d209b47ef4033808607c407884d108660d6416984ff00662fac6f282050422337470d86130796294c06882571e4e23643508cc319de20148174257842233741068b7b0e2600ac1028de52236095c8ba856711b1095e8908ce722c633ba019c0f109fe2fac16980331816095c62283b50a9d095e49683e304ad153e6f2843306b21344078804300660b4c27f8e1b17d60344529837501a632844f78c451f0e123486c81ef059e153c84888d88a9f302c1a68b7b125a08143f7929100a20a7c95a81990a9e1fec3b68cdc8a9f00ac4a489650cb6264c4a08a570c16054227fc2d30066386c6f2843311ae0bdc27f853da3e6138a27fc92d06d20ebcac2825720c5138e1ac84d1008600ac6f2843311ae4c042cd865b14ae0b744b489c70e2627bc70d83750c2e45d42478677000a1dda17bc0431bca4c0416e843311ae166c01581f109a2386c27142d38e26010c01581f109a2386c6f2843305a64c0446b859b05ba0bdc271d6af079a47cc2b342f781e20bdc59f8bcf091e3aac5ef448f8086379498082dd0866235c2cd802b09a2065480942f78086379498082dd0866235c2cd802b09a2386c1ac83cf0cc60344247917512ca01fc0ca42d38f2e00cc021802b01e213444f78a7d08660d645bd8beb09ae330c1698c0b0f9e1f2466e8c8d19ce084c10591210e82295c75a912f2176467a169c0f10086135c661879709a2386c6f2843306b208441e58cdd01a2294c3e082d3191a339c8b886a1009623642ca858f05ee14f4378883d12f228842b042f781e2010c26b8e1b06b210cc1088cdd1bca330c26883cb01a2294c16986a111b21fbc1028cef0ee2427c106802b16f6081c3e08ce7224225044e189ef0eee052c49e8c8d00961e5c4969093223e215486c82f705f220fc1538017050a1fa40ed89b5111637145cb88fc89af3abc75584d719b90b4e5bd802b0422446c66e87c12242339a019c92d0be60b4c38984e301e2025c021802b03e213446f284332602235c3f7859b05ba00cc66186a319de159cae18211114a0d3460544e38f2e16d4021802b03e203c42688de508664c0446b859b05ba00cc2718611091e2cfc5ef86a30ace25941088194891f010c6f2930105ba10cc46b859b0f2e00ac07884d11c360d641e780d1118645d456091bd1516124402990cd091e196cab28b430f9244a2271c0431bca4c0416e843311ae166c01584d11c36233c1ac854f079e198c06888c316b6325486691bc80671fbc75780331fea07e2169c5f3125a3794219930111ae1fbc34a889f0bb61cd2094c1e30252544a12bc34d1dde13cc0ed801700a2095a094c5f31ffe229c80090991109010e70d835908660de401481f109a2379498088d70b3605f4094874d0ace386c1ac843306f2379446b861d008502de1b483cd20c60edc27f40439c360d64219837913de379498082d3082a02cc0a090cb034a11dc09488d702fa1fbc27180c91e76233c1b480b7079a3a841db83cf20c603644bf898d02a219cc6dd804309ff30ec6188c4f2b09010e0218bdb18ce1a5c23dc34d05d724b453240438f9e102c3b6876b043e14a4063943500862f845f38bd72b8624b427f40b79c360d64219837913de379498082d3082a02cc86588d702fa3cec09280f119fa3284246847d016e03644c089e900a60f6205bc4e31bca4c043f7812901e20d644f790cb024a33f423e8c77091a31142478e1b08660de41698415016605040d280b701923cec1d784d102320f2c0288c0b0f861f3c45e821f0ed6095c673852914ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2eb4360807b08da2e1c7cf804527a2237c8a481e5052e037a236cba722f22f0c2478bab081e2eb403d891d08d9123e8bc8bc300362efc03a807700ae01e402a805905ee44a40528bcb08f7028c3d18b9e814b45e44598bc281472e9c03a807700ae01e402a805905ee44a405180a51b4511b63288bae88c359042a28bbe88b31b242e9415982b201ca1c0d40705d703a49f8427d87f6140a113c0eb260e089ca03409f85d62e9c13e8bbf00ea01dc02b807900aa016417b91290f4a2e7c1c0807500ee015c03c805500b244a429f80a3013e02944598bcb10664a147608aa31756288c1308e350a22158220ac655174d09f613e8b9b116e2e7c5d386550c9a2e1c2f18bae84fb09f41dc897c84fb09f4af388b71726120c8d4427d80ea01dc02b807900aa016417b91290146027c50489b9082a1e7c5d98459116e08145c9824304f9116603a807700ae01e402a8059177510564dc807500ee015c03c805500b20bdc89480a3013e0a14121897c881f2e7c5d18647174d0fae5cd843d171d0f6623092be8797078c78543978c8a2e8a1c0cb9f175e19345d342f7916a0bae8bc8bc285a72d8c8f78b5e84af49bc199421ba72253120f8c043079a10320d2c1db0e66570ca68415187e2544a094c2b70849043e648808b2921034606886a30d4225a2068c8d711a611043fd89688117137464890f5021e03440d28cf90252022c48e8cff116a231465b90c719d61e8c0ca8ce103e21fc40a88c2c832b1dac3b6852b043e08a41cb80728117034487a81a519e604a467c8c91021e22dc45a90d3189232dc8638ceb119a1e8c3e88ce10e8207c4616808b06ae2b2c8a088310fca1f9c32a916b17de189c365939319fe0b94170819483e322d46758ce10e82069467c8c910f4632dc06890c7116e312487a8129021e4c7467f87f103e215bc1af862718c61b749c941a5a1ea043c49387d321a62332094c8b51922034467c81290e9a14d465b90c7034a30b4675840f02521d043a687ef21ea043c0f8835f18c6444436e8ec5105e16bc31880eb214d07c65168a7b0eb61954102930717dd06960948ceb0e821fbc87a810f02a222dc624808b06ae2b2c55685110c4e1954365939321322fbc67f82ed032b34fc5788c7a82a31d0429f90f5021e09b459b8b83123a24ac67f8c7b18a634f421e8a8715a24e547188a7f201a28543ac835706ba144c6b8412999c233cc45a815281a343d40688ce1025203cc6794129821e43d435b902f024b087c11494ca81a343d471a86b7021e1d346c0916b2cb258046d78017196e448c3f7928d0e5902f620080eb1f564a641f5862d2b0e53e205bd01100360fac93080df08da3fa40398349043501ee22c8f7e80c7209c40d92d4808703c4092803319fa018c70d843306b23dd41ba8043181e44e4b57802b03e213446f293011d1a235a031c12501e200cc67e836904da018c05b807b2b8e138a05bc06304da04940198043005613444f78de508660d6466a8dbb2602235c16e859b1292196c4c98a57016e02f400481ef1f0101ee09281f1006633e41a6806301e233f402184d113de0d641b4892d00f60ebc1e7952d17de11ec777847702524364a448eab03de0b3c663814d01a101ee09281f1006633e402182051c3610cc1ac8375019201ec670815117de034c652862b0f9e1b346c94151824a07c40198cf900f633843e784330086081470d835906ea0324496834d032901ee09280330866010c10280f103e233e470d835906ea01ec05980c9125a0d3403184d10426082c068815117de06560f183fb189e04a414e930f1c49054607881250066149a03dc43306b204940f8803319f203c44f7841308ee01ea068c26d170600ac53e87971d561f3c3e48cc719c20344648407b989e01ea068cceb1272448475a8d5280f7149c5f74063824a07c40198cf901e233f44f78e1b1bca10cc1ac836911ae47dc0b991f319aa104c1e795c72a5a11dc23d8bee80673794019826d02a24b3c068403380f63794219803311ae386c1b4907b00c60bdc29e415180f63794219803311ae4c043f7804313de386c1ac840b04da0344356817323e61a8c2099067079231ac0f78c6716a631b4634825705a6560a068cde500664c0421988d70b36010c16e802b09a227bc1ac89490cb6264c52b80b7092211f45a9848f017a00248d040b79bca10cc46b804313de4364a4481ef016d01ee6f280f100664c0421988d70b36010c16e802b03e213444f7835918ee11f486c948903de05cc4b48a9500f6295c05bc677017901ee16e9266806707c403d8033008600ac26889ef1bca10cc98088d705ba166c05b80d121b207bc9098de5260210cc46b859b00860b7401584d112ca03c45bd83590cb6065405e8a5681a3010c0158de5260210cc46b859b05ba1344019807b016e25244f5898501e204642618e1b06b21234029865b07b20dd452b8617296d02de07881f119ea27bc70d8433119e0d641b4840b02d61ab40b991f319a2104c1d7892d03c611dc72d407b8066130c4f78e1b1bca10cc1ac836911ae034403d86ad02e647cc17b841320c611dc1a680b705d6346203dcde5260210cc46b859b00860b7401584d113de0d644a489691326271c1c0806304da196c52b807b091e02f400481ef082210542488150817b010c6f2930105ba10cc46b859b09a2) (ReplayFast.packedGroup 6 0x2f4c52a8301070231040a280711022577c15b856321fe19e434a919a8a7b22dc61988b7186e191c61a4535986e2a647618d791875059e3d58e5281e3022c99f8865028a14d40b38c1101e245ba29acbf117ee03c4aa9416782ce308c63891a51e5d08ce6068c4719d208cc64744d78bb61c4225dd38b0e221ce20c7c9270f9a100c23d88b3031e4e2c38884ba831f1ccc0c785b12aae01ca25dc9270f9a100c23d88cd00364e2c39e8017110e0c643b5876d097644cc98d8e8289770814459808b0d2a13fc08c83af10624e4c1778f5927764cfc0a2848f181a311c674823396421eac119448f875e21cc6b38b7488f740d42928927003622cc4188097018a0764247847b075e232425d873d0e72221c29384d7283a1dac5a2909f0fd5149e35b826089af006c459808b124e1ce434a84e30a0613fc41884d68a0701540018b1318362ff46348cb5172230da27fc0550006305c6478b0b17f231945c88c3289c701540018c21187a0a8c58f8c6f18062bd466f44d789ae13666118c05176e33a226bd45115162b8454c44d18e8230547948bf6897722fc81a852503b2022c36f86ff038206fc0dd8137264a21940a288fd15be275c4f18ee72c9a4c9c25d812b2bb112ee36294512b8111ee0ec8927027a11ec466448f83b2249c1fc85d9027a11ee4458f4288db34348928c0288c3063c39e440fac76317a1eeceff19b50e5e48b93be85a3015400189ef06be3504821848d1e7a46bc73e85c711c6021c05c89c705a10bde11f824918090b4e1868f40854b112c79940bd854a192405e42a597fa1eec658429780424e3a0b8c411082e05c4900413182622ff45bc8cb08263192446180bd97f61eec64f407f80aa000c34f85ff0fe2218201fc4f505da505201dc1c10e2100e63f785630fd100464878e7f0d964aac74986272b0e4054235400396ae000c5bd865316bd000e00188b516dd000e0018b5e800f08ac1f7834d0f9e3d24152829d000e445c1ee94fd00a204c472540078f9e08ac22f8d92800b359415f84708007000c5c188b316f6001401c40038072000c5bd80058f4e2d5a001c03f052e2d8c302803b0dda190c5228adf148629546f2807f000e00140018ae700222d9c78c8b7700362dfc34d86790cf602f47d888d70ffa1fec0b89208817b0a5c5b18605007600fc3768643148a2b7c0088b671e322ddc00d8b7f148629546f28ae7081d004601f829716c6181401d86ed0c86291456f82d3052e2dcc01c80110eea20c44198b77007a2dac3ce8b56807b249c0a98d17113e17cc84f87e480730a5c5b1860500221dd401e803900762b9c01f80bd16f60bdc5bf83970c86290c5238de514aa28945458e310f162dac4188b7302a61dac28888b3170620cc5bb840f16ce249c44f85df0ac22d5a207c0550d363ec446b86790cf60b7c2c781710acd0bde05e8b7b081e0bdc5b9440f80362ddc14b8b630c0a00ec01f891d12162e0c83b83eb94a2552217bc0bd16f60a5c5b18605002200f401d803f14e22dac7188a8d1472190c45986ed17050a5e14b80bd16f50a5e08a8b8300221dd413082970d6e0fac5bb840f05ed105648e8684881f004401e9299116e25345a38b4b16a60ec41ab827887d709845e080c90d6e006c6c78b7f075e22dc5a582f7253225345a38b531ad2377c96d42f7967e19545ab4297852e2d9a008c775007a00fc3cb801116d61d047188a8714fa2d5c3238b5b07d62d8c7798e3505ed0fae05e8b7b007e00f43cb801116d638c45468a390076181432183978dda22cc045401196ae004417bc64d16cd004605e8b7b16ae1f345bb87d10f2e00f401d803f11660044419878b151a28e43238b5b2a2a2d8c30286ed0c850a5e3268b56817b194c5ab40a586c248ba051c645192902860ad80c6813f0afc15b815f02aa15dc0394079813e01e4403892311ce211c40387e5124636246e6409f900e248c6d4801b19ba23946d58a711b9a1f3c2d1872480f3006c4038923191a239c00d8923214a328428d8ce70e82201c6d48c2910d6114462f8e7b06b201e42ff80a1013e0d345168c0b14f63be2050cdcd124616a484a409f80aa006c2288c5f10d6373473d80791246429465085ff100e36a461483590b0e10a4673879d0a361d045978b7b013e543c67e8831213628b44588a8714f627d46dc87850f0e1d7429d81ed042642ec58090930825027e6e68923100e21246c487e480f3330400d8cc280ef051403a8adf15ba278c0788b2480eb35046c588f280b31dbc2848d9080af1ca45f04055973e105414b8bc700ea01dc02b807900aa016417b9129174e45e45e1809f17162e1c0508ba304c22eac34f80a517961bb405e8baf046e2efc2a2883301462ecc2bd87971cce25341f540bd974e2e1c1cb80a1a2f22f0c8d4840f22f22f0c04f8b8b052e11842368bbf2022249c5cd88b7017a2e4c0508b8e88db01d403b805700f2015402c82f708f644a2230c40f22f22f0c04f8b8b08022334519879701462efa207d1791786027c5c58401052e2f1c03a807700ae01e402a805905ee44a4a93840f119a28cc3e88460881f45e45e18ba7081e24ac87e8bae881f0bdc8bc8bc3013e2e2c5d58d7f171e549c5cd897d01430a5c5e3843d01420ec4241840f212202ea207c297178e10f41d890651c464b6a14bd1791786103c2478bab01ca)) (q (ReplayFast.packedGroup 6 0x3ce02a8d5a81cb015469a40b780aa447a050c0031271011645a8261116622dc0228527178238d4050945326aa058c05b87ef14360bcc17882e7083e0394a8a919b1f92030ca34820281cb38d4288808b1b020c6cb4081652aee1f2c36f81d3093a207c1bf40b7916a09840228e350a4e0284a29851117821054459808b116e3bd47e480b71b0245ac0e9868b0dbe0dfc6788adf03f21e4a05bc18523364fc476580c2814322d413080451c6a149c05080b701ca45ac37440e5816e011405088b50a4e59641308e35082a22cc2d7882f05e6039443387df063e5754b0040e5808a028445a8415016e09848548e3481c722cc45b88b50b5e01cc17982f107060ebc1f987c6816f011405088b50a4e59641308e35178222cc04588b701e654542958195205e247c81a8b451ada1f9c433927b028a4cfc03395cf0a4a0272050c8b504c238d429380a101e654548cd852b283a065448f8b450435028645a8261014208dc3e98d8f07ee369a050c8b504c238d4050926108f6512a050c8b504c238d42938da722d64f5c6d795c320a102666028c030a8a3022022c04515dd01de295876924f9011602288b504c2038c8178077276206dc386870b0af201cc04c80ed044a02840ad870f0511026645a8261008a038c03b93b10e1a1c2c2bc81b7205e0b0403988b3045e3bacb34815d0bf60dc203bc04501c640bc4598229045a0b8c11182ef1aaa416c7754045916a098445988b701ca02640b0884b0a9a01dc038880b0bee011438595df0fd6580c0a283e72d360b9417080b7206a3f7c582838921422d3404740b78fa622a4463829c808b039404c81612b8620c402288b3011622d43f180b702c6109c2128477038210a4346869525d233a465a949b19be323c4798ee928a102de04c81610fc645ac2c080e500ee01c44268831008a22d413080351166022c45b8145091a350456e8de50c4e18b434a82211fbe404405b85330cd9088645a8261116e023c110820304d20fdc79f407781ca02640b095c31062011445a8261006a22cc04588b7276236bc2bc916b0fc618ac0398707233203a4a3886df028a01dc8218c1b182e308c1a98ade82c3026407288b504c2058415993b105861c2c34587e51bfe12ec82742c381320394159946f116a09848b590268567202c5a487e7143a0b8445288c51145058645a826102c213045b4946f02ba45846be4099995e33340228cf100aa000c459808b0dca22d4a4780e504c200d445b81f905661e5c0e9826d20220dfc56f8add14fe37941928d7f08024cdc46988d5028a1a5435686ab085253dc313851122d61d7c385820500560b6c04c8d3503725a6c14e8349058607acb1f8eb32a350d4e773865528a22f8a159c1f91166022c37288b501ca098445b82b320220dfc56f8add0f2637942888888856722d466c81f9291e00d429a814506a61a5446982b315a10d4e459808b0dca22d4a478035116e0d4c285837e86a707e4459808b0dca22d4a4780350a7a23dc23b82b315a22354214841f25f20d4c612854f14f63684735454f83f23f6a29ec1f9116a098456f86330f2514d645988b50116523c01a8e2b0a172b7c159cee71cd5039602288b51166575c9d48f09011501ee32a818c808b22d4130801b175a1b047e6916b0dd21a4440a8a1a806b22cc04588b7116a47441598c470036310c4198535028a00d413080e5175a1054360807b1f0a23145728fcd2c022554285804520162d74ac0404581ca01143694035916e30dc459808b18721bb429a91d10566311c00d8c43106622d401a8adf1dce477c61d891d186651443238c41187a441c61a4535916e310445b82b3188e30dc84791db187512ee0109216856722dc15991dd18750b065ac8229043e1c3c3448073292a031a159c8b7116a12ec159815318810ace25d854f116e0acc62189270a7a22cc6208fe910161b34813862b01d206440c588950e7e17cc44392171b4e1c4437e802121ba387416044bb8af622dc2a782b3188614f429a876b0eda06542958529168a086c62040c58ed614ac294821b0eda249c45988b5018a16a49c993f10c5651c40c584ba8b5322cc45b88b505de0ba47ac841f093a3c3210dc8b521fe1f9c29395c304363b2c49b4535916e30cc2bd82b31886249c29e8c410b5214d492e902100e514d68e888b7187a1e7429e82b31886310461b853f0a9e3044459808b1062570c7198a871516010c57081450a6a4bec9ab45a9916601bc03686cd204e18ac297916b032206140c58021036e34bc9c784210976070439c457b916e153c60882b3188614f461b88b301161f4c3e68ef517e630f46208c3318721bb49ab85e31862381c0a2847b09824b542b7447b916e22d423d95c28adf512c2608a108a9f22dc1598c430a7a249c53b940088df1f3441393de856714f446788b7186e4744459808b10d6180461982b31822399c09d9356856714f445b88b3011630dc8e888cf10d61804619864d187620cc45a83690a9e30e42938bc11c6a54548cd852b08de23d447986df0d1a3f240618863030a21941598ecb29b64eea237c8b7119e4744459808b10d6180429e8c371866193461d854f187238d42958bc1116a149c56e846f18820514079902f1ada49e22a7c53d116e22cc0458c3723a2233c43586011866193461d86730dda1814aa4865515ba) (ReplayFast.packedGroup 6 0x2a9456f8ee713c62b7401a891b09064ea43f7965b01ea0bc417980e30d2a06bc9ae80f906ae3a44089802d09fa06346748cdf104218ca0d7c08b123652749af966481c7004c03b965b01ea0bcc17887ef116a22cc0458045072a4ea403d8035116e189c28880f92532527407140f9811623fc56f89e314fe246c241935d1d22044c0c68ce91dc6337a07ad39314de01ca03bc013203624745e686cb11ca23a46b989a08027004c80d891d0d96579495c88e4802701ec02288b3011622dc45a80130fa2399c0ca87ef02a642742e68a98802701ec4598045006a022c45b88b50306004c6568cb118d22ff441984830772090c54c8eed15be22b47c44013916a060c03d88b3008a00d404588b701ea01dc04e81af01f20a14024883315322b7c4f18ee71f520e9417b824317ee2bdc009861c874b4bfc36a878a850b22d40c188b3008a022c36387570d4901de03d88b3008a00d404588b727ae04ec51393f103ce01c49ff822d0a5201dc9448383011e051443282e503120d7c87f8239213a3bb207ac8b5030601ec4598045006a022c46388c901ea4f5c2ec8ae90d8e4274539875709ad03d646488c7075e22d40c188b3008a00d404588b7013a100c0d78357009203e44198a9915be275c4f18ee71b5a3ebc07a84830b6631945fb902d0a7e51b437440f590660d5c07a8d751dda029c0098bf681f340ec6388c05197a46944e6407b916a357403d83af11920fcc1fe83ff01f229cc459808b050a20cc658889903190a1645a88b30116011436380350486060c82584d70eae31fc5ee95c51836012c1ab8eed08ee0a141028b4505063f041d289b6850b22d43b7876d0a56054c3c8882a81f301ec1fe8d5d1166022c45a80f9180a300c6048545181903e603d8d5d07e622cc45a935d075e00d49d483ff03fa03fc534803506ae0114459808b04860e744f089e3218a2b7c65d954919b501ee14280f91aba24ac46688b3008a22d404583950fae09b403d8ce2850b24ac46688b7116a1f4481a852514e61b1c4598045125623343cb87d1116e022c07c90350a4a1a943ab8cae81f31344136892b119a22d43eb84d104da24ac45b88b502a640d42928a73119a1e5c02280351166022c12186a50eae2c4c6538cb118fe2f743798833077e012c42a884d0f0e3ea44568eed08ee124c246870d028a03e43c08bb113ca08144dd8771050a14ac19193d509d9213601a88b301162a3c54589bd13ce2b841418285174223d41028323028a11dc4264855806a090c459808b0f163ddc5478477091a26f40a28283050a0814191884d8ee213b429593d48eaf1bb492c46a5806a22cc04584d7106647f226bc24311e62b7c4f18ee70f0e3ea43c588ad09ae2c4c63f8bdd077e3bb43ab8781092603e438644d7848614fc5ec863b2ce9134645b84d117fa40d45fc86550a4a2f3a268c92b119a1e5c45980451aba022c45a87d109a20e5403d8ce519ae32f43f886a510624cb44798f0709ae2b8434a8aa50e6a177c88646a5916a22cc9d48605011601141ca90a90c4e1a549c98ea50ac62d221cad3a90dda236c660407b9166022c45a892b1aba23343e8954b27520e54419807a872b22cc04588b51256357446687d12a964ea429f80450f2e134401a88b711e62b7c56e89d7148a3b9c1a98de51ca61e2c113804903c614944558fd10532190c59484f502020e5421480a11b611346674855f1ebe2c8456c86a4873f431469040d181fe0efc1cf40a58a7e1342001c0030149015602a80d09097015442a465b80aa196a2b3c0550acd20de02a90849047000c02a8d06903f0154a39480780aa37ea401c00300aa284a3f9c05520611f8e00189068fbf000c02a88368f9701545b247c780aa000c5f6451580aa000c28a47c380aa000c6b5479380063dba3c7c00300aa39523b4c055000635423afc00300aa273a3a8c00300aa2232399c05500063982396c0551ff51ca602a87f28e4b015458e470f80aa000c88d470d80060154541423d8006015411e470b80aa000c4b9470780aa000c54e456580aa000c2b2432980060ca2374c055000624d2372c00300aa4402055c00300aa02aa369c00300aa41f2362c05527691b0602a89da8033015400180188d5b01540018d588337000c02a819a8d570154b1f46a780aa4672344c0551a751a160018eb28d07000c02a94e68cef000c860466d80aa258a334c0552255197602a88028c670154486461d8006015473c461380aa000c448460f800601545e446018006015477245fb80065112223c055088d17de00180552d05177602a800312ed176e001805513ed004e02a80128b8f01540018e988b770154001945a8b63000c02a90ba8b5f015400191e88af7000c89f454f80aa36ca2a6c055000621ba0a1c0550006050a29ec00300aa4d1229ac00300aa425a299c003225d083e0018055041d149e00185ba8a17000c41144bb80aa000c734441580aa35ba200c00300aa3dc2192c055143d0236001808c8637015400190cc85c701548ba41cf8006073a170c00300aa238a007c003001d0b0e00189428583000c49e42b380060154885428980062502134c0031275098600180551a6d0896001805512e1088e02a800312d9088600180551295086e001805512cd021e0018055010d06de02a8948830b01544b4406180aa01820b0c05512c9))) (q (q (ReplayFast.packedGroup 6 0x1dead3835701160514272861913c22b7470580bf0572593463980290c66358a01ec9270f9a23341d788b3008a006c00988b7116a2d1401e87ef02a6206403b8d6d01923ee4212933f19e2139405f95a6807b1f3449380130ed600f417495c9045e17d4010852c80ef2d1410289270f9a233400d903502320114459808b116e22d40a988271036077c1178137022e06fca358739028a4cfc34a848f19e100f649387cd1c722d1446683af0036004c45988b7116a1dac450852d106211ec010822f05de16a49dd933f01e208ca009c045116e22d4009892700ee1f3403d803d014a08dc03183810ed61db4765852905d2037c450818f0c55029601e807b002601dc3e68d8f075e249c00d8045006a22cc45b88b500a2100c0ca8153104e1b3431581250322062c39f88950be6225c388829f1c3a08e40a28865298633c44f083011fcd00f603d8013116e178c7f3803500ee029445b80130bc6404400d904b01761b1c3e68d8f075e0d5c6ba89e1060200f205dc8b3011600d445b80130bc64044246803d828a255c03d801300ee1f3402288b5007a04aca0e8b450189029603d801300ee1f346c783af0e9a22cc022801b006a022c45b88b519d232b46b18c87061e308c05285e3203102965918c71207639b456f8ae513ae278c4aa91950e6607b44d6407b80ee004c9eb846e80ef22d4009807700f6249c53b8a7280f7004c03b80a5124e29dc0228035116e22d403d82c707e61e5c05d824301f251ec1c1820525f2038c63f8c8517b24d0c3a083bf01a209fc19184ed09ea11dc0d99075247e10940a240d198fe00d445b89b7136a3f4c6a681451aae0342071c01300ee029403d83f301f20e0c97c8205006a02ec12182c70f2e249c53b93d70036038c6558bdd0e82012c1df8283166226d42888da10c4e1e1c41686d7195d03e69eb8013124e011445993ef08ba11642d380f503b6139c097871081c700d412183f31166011404588b7116a4d0c29f865517be2f8c37687411c621f545438a8d151e0d7c53e8a39137a05143218e4d071e08148fd855d050502ee0098077014a249c53b86c6814b1f4c1fb8d8e80f7004c493807714ee1b1c009892700ee29dc8248035048622d400981d3116e249c03b8a7703ce22cc022808b017602946328c81161601ea05dc8b50026074c45b892700ee29dc0f393d70036011401a88b3011632d463492dd195e20c42b783d7028902963a0824303ce14fc9c38a8714fa36dc32a8bd717be01ee2418a810e5901de45980450026006c01a808b116e22d403b869500f608dc2f184e30a06074c27f84d9014a307457d8dd3182a2fc4a988a8104861cb2052c53f0e82011401a88b30116024c5fb8bff103a181408540938e824314301407b916a29cc03b939305961a540098035116e029403d84c32022044c30293fd06ae14c40498bd917c62f3c054c53f0e821f52049c35701fe024c3a088b113ce0e7432a824317f1024e32a8c8480f7004c03b869527260b2c052801b006a22cc04588b500f61d047e88b1f19be31bc00c8be280f722dc049807727261a5400988b3008a00d404588b500f6044c60a8bd70dda18141ab80a9145e11dc4328a591e023ff203dc01b1fce120c1ab807b014e52e203dc4831e4601ea052c01b116600d40458cab196a306c5ee83b5014a31a424180e31e4610f408d80ba814b00d41da88b310d6022c26190110fc62ff203bc0131166011401a808b116e22d4313862b0a22032403b80a5195a32ac6348c1b0bc640445ee8bfd048608443cf811d23f5029645a88b71166022c01a8045002618ac064807701f208dc2f18c7118de074c0528c6481f322d445b88b3011600d402280130c56032403b81130c0a48a407c8c71182a31bc0498bd706ae1d0407f813b116103e63159229116a22cc0458035008a004c31380c900ee044c49380f920224ff430288b5035e29a45f241af916e14c401a8357035e03fc5e78be304221d0429041af806a0d5c09d8a4b1162190c3a0853f190904ee01a83571166022c6e889e706ea0e6c79e842908ee10840a241138026011401a88b7116a32ec65e8c6b183a178c808853129722ffc121839e81f31b7c37687390e6a31ac0f181e10bea4baa03bc01b01c601dc2af86ed162e02ac60e40e3962632d40558c1a80ef120c03b88f70b0a2b7c60e8c23148a1814321853f182d01ee6748cdf198a30ac3a0860506ae41fc754407781fe23044a88483003623dc56f8ee700ee02ac60e8c231fa22f440538237052101de6748cdf198a30ac3a086051f31004e02280351166022c45b88b5118201ec009807727520e5448d88ff09062b746f280e326ba044c1ab858507621a544a8862b01921b4c07c40e3916601dc45a808b00264ea4071929903fa1954aa540e3835e038c03d88b300ee22d404588b7008a004c1ca88ff15ba379456f89e312364ea401a86952726189409d81fd1d62051417b86dd2cc904ee45b822702750bde02280351166022c45b8a0b26be3eb40fc81ff213e577a0d7c0e300f622cc03b88b5011622dc0228013072a23fc56e8de515be278c48d93a9006a189c31686952726044c07581fd1d62051436e84532cca4d7c0fc82b724f606e2089c48326ba0d5c74e80f999d2337c6628741014d038e03d88b300ee22d404588b7008a004c1ca88ff15c2) (ReplayFast.packedGroup 6 0x34a078c013116a220c66540e380263422068c0450026488465c407b8092004c01f90bf002601ec68a80d101a719443c640d1807e22cc1f9808b116a02945588be51cce0a12052d2992ce203acac4939a81230a24112407b802601ec64186551a023bc45f0407b802619343288bd91de23452024c013216d00fe01a803f06be05140488357002643ba01fc0131a2a22dc00d803f116601140099077011622d443e8adf13c60124048807b01a20294a798ca881a345b465640a595be420c00d89e30122051445b807b0d3a2b944aa8ae1154a22cc01a808b106602943d18ebd01a219343f78bdd11d60eec21481cc81a32b7c23383532a5d02964148c7e80f70fe494c900711c24fa2024c8b7003600fc4598045002641dc04588b510fa2b944aa8ae1154a2b7452a8adf13c6275c467803500f628bc0528b131952329c6568c691962306c3a0883309064bfc1d88779240e012463f8ebd0cba163c34c8678814b22cc009808b006a02942418ec718d9029645b88b3008a004c83b808b116a21f456f803500f628bc3088ae512aa278c4eb8add0992029458d8ccb183e31b4a1880c51d220ec43cc810112fe481c0508f0306ee10ec06c40a59166004c0229077006a022c46090af014a25442c28b06814b28bc4f189d71166004c0229077006a22d40528883018b29144f187490e8e09a408080bb9cee190a052c0a507623b1a052ce910c2229541cc839b03ee040c0808ec712fe481c02480e501b20dd41bb842b014a32f434c858d0cf2053c28282c3132502966ba80a080f721f4572895515c629ac56f89e313ae2b74020807b0c0a31aca5786351d5101ee5898ca9194e32b46348cb12242183424192ff1d520ec44198247240e09a4161898b009203942f386991c4e41340e48106809310ec59e40419836181460e403f80262bbc9f28d14807b3f0c64d402594da32b2009c8b5004a00f45638b2d291e006c495804500263e4c01a80410d2a3da423188e70fde0bc417696cd07b243a41ab8a3112a6327401f9509009213140698622807f24ac1ff81e315e200fa024c31d2a121ebc5ec4041916a009401e8ac7165a523c00d909d125601140098f93006a22cc04588b7239256e418b8e4108521fbc0a2933f091a22c49a98dd10dbe358c3308275184a0aa49978ab3063900f6020826d206a01ec009803d0092411c5ee40498c9642ca01ec04104da00f2020c041004a011400980351166022c0248661194630645fd8a85028a1864b144049804a24ac45988b500922ff41fe900f20224ea2024c0251166022c45a864717f2192c5ec894d046e1f44aa540418082012481a807b208e012481a807b1e6a010204acda11a9a06d203dc025116e149203bca5915a22b7c33d867920861b12024ce67008222cc012808b116a40449d486472a9501064598013004a22d401e8e6720220df201ec013004a22dc81a8525051d00de1d885af13c6183a012c02500261c9c01b403b8a36366c3ac82dd0d5500de01280132165009602280131f2600d4459808b116e22d40128237009200ec419803718d2120c47a8adf007a4ea4655891d0e8232bc51781e91ded00f6459808b006a00dc6348483004a08dc024803b1066011447a8adf13c62c4c0098f930fa2399c4098c1b0c1e568a01bc025046e0124459808b007620cc02280131f2600d40208b0f18ce325463e848323de1e8c29f8adf1ef2278c64e803d006e399cad1860f183101060128237009222cc045803b106601140098f93006a22dc45a864718ca320424186ed23de2b7402087d11cce204c60b91052b450106aa58c850e82042c7e990cf182d00ee00988b529b100960098045006a22cc04588b500760fe40208927119a536401a88b3011602ec00d95a3015200d4459808b008a025412187cd0f2e3e4c03b883f107a01ec5898ca7192631fc655869f0e822b6c4ce80a51c6214ec0628c5515be2b7453f8de5004a366c968820e818b0894130800301e628bc56892d0814b2a1c5458de515c24b4462a809c80f700d4459808b008a02541dc88b7116a01ec64086471929027611180e480f71f344e68adf14fe278c7738e591aea1fcc45682a080ef23d456f89e31dce01dc795807a80ef2ff496e8caa808301240c194d90152120c419807717fa090c1dc8279008223d203bc07b1066090c1dc8f77278623ec56f89e31dce1c7201dc013008a00d4459808b116e22d401d80490306027403b80a5195a32f464d8c7120763014882807d19d2116c0a240a586ae022c41980c5014a31a45fb8c650a7e3ce2062c08b0177120c054cc6918ca191c633407780ee02a47c98b231ac6326c63886ad180902a63a0883306ae02946348c6b155e3192052c799012b2ff403dcbf90c8e2fea03bccd718de300c3cc8c20807701140098f93006a22cc04588b7116a006c01d81d32b4601dc03d80a50e8202546328c171616184a04ac0951836191c60c40a5959a138a04ac3571f261d0452b8a2d15ba29ec47b8db70cc2184c85c8d9a80f7120c6e98c6918de2fdc6328357015101de26c8cd6807b029c3238fc28077249c00d90350026011401a88b3116e22d43e688cd075e00f46c88d93283a1db427b87ef0076219403b8cf08077077c00d8013008a22cc45b807b026e064ca3b889503fe00ea03dc021116e4e9c04a8fe128d5)) (q (ReplayFast.packedGroup 6 0xd5c1c683c506d21a54672833104da2c8c67387bb294e2aec5608ac514fa386c5528955221e081c66b82111bc206fc7818ce9085208cc7568f36846705f42c9831d00c2039453086b516821884119420786d2339467387bb071a09b4a538ac512aa2b045528abb1c361a543a68ce3065e5104781848308fe120410283290b26081a194cceb022a0cc443f8f3710621c1c3f785b512de1f92103ccd719ce0d5c1b48ce50f760e3413694a71576386c8878ac512aa2ae46e28a55078a130c591832f28824ac48968f030e3211fc2408175040e05840db80f32252264c2db82790a4e2c8c1948115197a14cc340432f885210f49018ce886530e3426188ff19d50c7639084d502fe0ca218bc34b24590c5604389d0861f0fec801430187b617d42f98eef1c910bde1a68af085e3120c3a842ed98aa271411142c795d61c2a161c32f0aa50ab646589cc855302c41cd42a1857a5a5a148c7e726b22292147c1d9021a04f2142c02d0052188a141c141284d09e6059816f029d08be117872282bf057c210427598aa2e54130423f84a6567a100c20103a108de41d823f1dd908be70f822e846715ec3ae422f844617b2100c21b133d07fe28f875c83fb013c0308a3683f70c5410041e99a3e04c20f3cf8d11ad074e2558d86839b03249e441bf879a06fa0e4c18513a106fe3da821103f506d621e837b1b6203243ae8511176906ce0078a188363143c6fe41af84220d5c1d983731592386c3fe8792833753442f985f5224e005a090c7f1066204820cac83904c1064e79b8e8b22bd063e7df866c831b03cc293418b99de24448528b2d1a05060e5f5940f1e9504de11289b1049504260ec8109026d054e3e180e482773734af6411d823a15aa097c8dd2c3a3522095c411054e1faa092c1250f622db2092cc090f3e339208eca2904c1046e07583f504560e1a089d2ad0acd03e663f87ab195903c603691e705d2364a071d3f9297d035e0cd84ce81a703b4af7807281a31ea45fc40c581d2065a05dc83315822ae45528dc524de21ea052d09d19dd028e943944e812705fc171407ba90633ba02bc1f911a501262078a2c808b3344659898f0dc20454661403fa0f2302cb538c44806b22b455c8d4d078208f42858fd90449004e01f80350026334c85e8092806b024c03d8013008a00d4459808b116a012458d8cb9199631b430284830146015c01b8c1e8147004c680804980f6012476380928093024c4598035011639bc56e8de50146015c052869b1d3a0122052c0571166011401a808b162e307474e90910155015e0d88056814700d4459808b012639bc56e8de5002600fc02290770d2e43ec9af88d71d3a10fc22080a3002622cc01f807b008a2b746f2869711ae10a40a28f9314aa2b7c51e8057023241dc45b867b0cf205042c78421289e12fc0cc80a5029e26444c98983036e035c0168e20814b004c022803f0d2e3e4c56e8093006a22d41b1810114ae191405d8c9a80af02940098057012502960698093812600fc65a88b3008a01ec634801329d241dc04580351cda2b746f28e9d1836029480380eb0db102960098d1480f7004c03d8ca92a0a22cc022803f011601ec65a8013195241dc45a8cad018a0464071818d106623cc5718a6b15c22a9456f89e301a237941ff94e9194e2c4c2618035014a31fc60d87a30bd201a41ab8fdd16522bb439187f7106e02040ce83b30cd9038e062807b002634547788c1b01a2031445a807b195a00d497d90110f9a2ff48628caa81a303141ff8119007e01ec65a88b30116004c02294e9116a32b46539077006a2b7482188f711e6051423b8caf106220cc0c6892901a210a49ea844f11ae414456585630b42168c50686790c4e3e4a068ce43056e143c21084ef1fe6075c82893a500e5031603d809380260f44654407b802600fc85f807b11660114009907701e200d41ab808b01a2181406980e3118203e406289510206040431d8113172a552471f822512ba024c0c690110c9a009c08d87cd25f62f6208dc03517f2321485590c5136d024e4598045002641dc01a88b517c23f2c80892fb1802320c3e680931991044e56f8add145e379452a91210e92234c46b867905121114221858f02c1031603d88b3008a004c83b80f1006a034430280f9116a03141d98113180240447e58adf1906291429f86428227181401a83571166022c53a81450176295c5188a2f15ba292456882ac817718144598045002641dc04580bb14862b743be8642817718144598045002641dc01a808b1bca295446b867b085205048ac842115be11dc4f18a450175031603d88b3008a004c83b80f1006a0d5c04580d10c0a03e41b4811314ea051408d8de51c36295452b8fdd1f62235c81596510cf619e42c7842901ca05048ac842115be11dc062411b93c2290c56e839d0c861e0c761411380f622cc00980f1006a0d5c068860501f200fc45b88b502261d343a095d714ae40444f083a70739044e0098b1b1166011483b803506ae022c3028c830a7e190c5218a451bca386c52a8a5715be234c46b90410cf255242c784450acd03e606980f101c601ec0688605006a0d5c4598045007e004c45a8695208a1a6c315862717c203a428880f91992054c8cd852b21fe037c085c2b500e503e63a687412bae28b4808870914f647ec60040d38026) (q (ReplayFast.packedGroup 6 0x33ec66e86050f3a14fc216874114ae28b45178039150e29ec56589f10dd61bbc1848eb511b2104c11187fd028e039201dc013022a0e3c15d81190e2623bc01d839700822cbc2078cb3191a31dc62f8cfb19ba18143ce842d0e8241d42b98a57145a28bc1248247020604045038a7b13e23ad42088413028e12d44cc80e503a20b3426544b5937e09a48f08aea80830aec764802507fa181438d8cb518a24a6402088c300862aea012c775004a1d04230c65319090ff61fe8653189a3f4c20643fd9dee47e21cbc013072d00ee009803b072f3444622403b80760ef492a403b8026440c25e8115071e0aec597840f1966323463b8c5f19f63374302853f0f3a10b41dc874114ae28b45178a8714f627c47188eb50826091c0a3803b2532328215dc01327ed099e48a87010be61cd442480211176245438084b70982497c2f9939308c2212408a86db0b464142010c01304ce008445c94170be6212448a8905051a1f6442b88a684cf0084a0b85f3122a24141a685f11fd2078439e4021851a245442491851bfa41cc1a284f100420aec3f29051213243e413394072975099e009862f09c100860098915109237f48c29073072e1c0414688b9117604541fe88090fc2160c4808021192e099a1fec013068a24544508c970fb10a364248115100a17343f282c5122a12d4544828d230a37f42ea87031f4a427c1fe8b7c851b212416284b5051a20143f293c7120a137cab144b5858a245442488050fca173408a944d0be6427c292958f002e12d49e3452580260b1448a8849100a1734a2685f30fca04542fa85831bfa0ac429284e0851b1734424880525ee1f9404f81150942245c5448ddd230a0a344ea45d98026265a2e6c80515e50b1600982c48b6f4e4c8cd45b38fce027c3f245a9923237f22d3c9150361163611c959e895b0af42568a3e8aef004c677457386be42d22b7c01310ed09be21482052979005613780148abf010cad9455d822a0e3a2a9ca0915be05dc2698e0b18aa080207cc0f917f914c61ab86768a4b1f946978577295514862aa86428a3f3f8c039451b938a09d2281c02900560dea0a2c14518bd022e0458cfc88cf119c31544ffa4f61fac3f381b90bae439227ec3c9237113b6108917f037e0dcc0bd872889c720143f387e5143a5132154c0b505510b46705835f05a20024170402f88fa00bc38a8b9c89b31eec14344d781d65382268c35d0511132610882fc82e33b840b844c589264b02118c44b07120e141f78230897f178441a887889532ae46e28ac1151612a2255c1f9257512a641987650a7e394c247c78b0e9204da240c3df038911ee03780e90c620794297438f80260e3c661446f844246ea189cac512aa2ae46a68abb13de11e4189446783ca037a231c3430fde1176450872b11450c4e1af842d1eba41bc20882390625116e21e875106ae559a201c07100de4fc209dc92d1fd604ea0acc357235d027e15e82b7013e005c2b990e702b10ffe24e931e87fb24b42f985f5002e4fbc8b484a9068a55a21fcc7fb01e50fde0cd81e11fd10fce364807101ea55ec31343d982f20b8a1ebc1e308b23c2c9f78dd920690f5694082230d4d0f463a08de70ed10f163ad83c186da23521ddc34d2a250ece0808414874f120413043a5a00a08921cfd23106c20e621cad23104990e3e6408653194d0cd64e48334870f1d24144410981be04221a9c7411c620c2409b432f8c56189c074852b1d0d00e64588a31145e27d45248ad1082219e446c82a700710ca61ea926a863b092423f8398833b2b144aa8ab91a9a12040ce84ce840f21c43ef819f899a067c26a41eda5921e1c0b081ed2359064e22094dc824b074426a402f95ca255438f401b846609b41b484c3276e006c70d8d0e803709b49db801b0b361fbc017886b19ae08441e2869516461d2c0928abb19d229f40c98c9b1682081c665892111da10a46d8950c840f084435487cb0c421f1a0c9c8eb085236c41bd81cd0eb904961e2874b1576386c53e82110d2a2c8c21e87fd06e636c41bd835b06ba1d74064817d0dca14443188c9a803700bc34a8cd704220f141368369098604946fa8ad10326386c55d88d52abe006a0c9c211078a36c48bf8ed30037339c00d8ce8824b335c214843d19d2006c673917f1e3a523a017ccd704220f141368b2319ca049419882070326164c0098ce711862aec5608ac514fa386c4dd89551a9655d4143802f02fe018450c831d22fe457c45687430ab61d4c28f431d84da0f14108859311862aec70d8ac512aa29f46a58ac1137655d40178de1063900be261802e863b1fbc8d98ce8832733941988cd704da049410883c50d2a130c18e819313b2386c55289bb157621fc79b8d2b1ce21fbc3f8859b0fea339c67488e511d64aa4485842919d64ac441c848702f244a20c9c31d040e33941988cd704da049410883c50d2a0ca444081931546144453f875b115a1d4c1bb93cb19350ca610883c504da1a5426187ef0fe2166c3fa8ce906522a8c4dc957511d610a4017c02f065d0ca61988211078a09b434a84c310fe3cdc3f7859b0fea0ca467388c3158226ecaba8e711d9e0cbe59192b106f600c40ba824f13620582194c7ef0986239447592a9121610a41858ceb25620dec41c848721450c766728cd7078a28244a78d2b0467004c67342078026) (ReplayFast.packedGroup 6 0x1fbc25e83af0026432440683fd096a01142f4816b0b6a130c232883b109a234c5658ad51b8a29ac7eb81cf0e45213634a869b0afe1f2c1c795911fe511968d38f0711e615fc34a8add00861f2c0a242ad8e260b12149c7d500b31f4c02c9633076e307c149828b053301b496a429380b24894362405980b20a2e864801280b3149425e87d3053e0ed414681e3105a12dc35680970fde00fc1d7806f00da0ab4563882b06260304191829905260a2c1e18059046620cc3d1887b153e3714aa4881c80b321643ca838100b10fae37686050a7e0faa156c7d3053e0ed4146803f097a0ab4492830f88ca0c3a156c06f00da20b43f7882b07fa0ebc25e87d300de0a7c1da828d03c61ab4424831300da0ab2425c57f0d150ab63e9829f076a0a3440e8381055a1b12424c477091a13ac9ea8144906f15fc3f2482d900a004a414c7f701e520763c688198afe1bec3454813a2ca0de23fac44d089e4fc23f1c5550f151b3e9e5837888a30084009413b925a373423284511c321b3c2fa95912846564c09d47db8cb21b123ecc65f0d891b5636a86d08faf12f459680128fab199436847d38da2132c36ac6530da91f4640680128f9b24947b4873e8f9705741c747a58f4a1e842b9469786d20f3434b47c786260f3c5ee47b587fa33a467b83c91c251ec60f18b548f53059c1e1445788ae0aea18fc1650d190c46188831f08b917ee1ef906086cb0d942fd47998e6222823c6c6b90d7a01ca3c3d0090575175e49685f30bae507c1aa4319868a0c64452478387fe13ba3c0d56315251df649686ff26c51de62f986fb0e751dbe0b184208eaf435400b47538f9e24b41a681db1c7248b23a8c477189d1cf632383c28e5b0ed414646998a4a19341894039869a00e496f43438f8a214c12c83430f2a228c34c876a86930d248f3472b8a521daa393c7c51fed03761ed9069281a038a00fcdef02c9007600f801d01b91c9634593b9071d1c868a78f452c5a1a3238fc29f099612f496c471b8a66058238ac2bb0e2312047cb4273a11209cc604470f8d3e17fc6f28a5525791c3660d9379053d00d608180348e1317fc87081a28773347426583b90ae504e61fd84f5032204e22cac87b0b2a21fa383cabf1dd2552219cc6b70d1508fe10f823e84af095c19c400186b60002348c49b0e0d16ce97b85b289d301b427446738ce61c4200ec6730039007e339801e8b0719cc2c1438f8d220e3a345c68b071d1a36346838e82cb05941c7415b82b60e3a35fc6bf071d1b0e361838e8d0f1a1c1c7415782ae0e3a0aec15d071d058e0b1838e8aeb15d41c746ff8dfe0e3a37dc6fb071d1af635e838e8d731ae41c746b78d6e0e3a2bfc57f071d15c62b8838e8b0316041c745798af20e3a0f6c02b03d906be2a281ae806f120c01b400180021c920acc3b702b108de249823687bb0f7425b4515a4861452383c3e51f2916fe34f85be8767040c1d941c7878e071a1d5c06f07551c0e81b82b08dd337c41fe46e5a9aa132a370c7cf1f8912fe3d184be8dbb00ac38746db8f4a51b2355c02b0d551aee0388b0c87af0fc41eb43b187624b6a32dc02b0cb5101e48c86ba85bb4264203409f857e027a13bc2dd04ed1b66408929e821f008408746d5a2a20c4a368d2d307851b1eaf081148d8b47d415846adaa5a022a354cd6107f91a9e82c808a8d4b346c158469d9a460a7a34cc50928e91a5e83185728d1f1a3c1c746938d260e3a1e4cc2b07fa0f2463c4069896e14941198069078501ee3d087868067410c0198adc8027004c03d44bd802612f201fc013007d011600980448317004c0c54049802601220c1c0130305103e009840e8cef004c4254661802648d232ec0131fdd192e0098dc08c8b004c93b463b8026421a31ac0131b3918ce00995b68c43004cae8461d802640e230cc0132cad0ea600983a8826b004c09a460f80265332301c0132ab917c6009959a8bdb004cb2145e780263bf22f1c0132ab5097e009825e8b9b004c92440538026014a2d3c01320b9102600984088b47004c49845738026302a292c01319a113860098b2e89bf004c63b440580261012265c013188912de0098cf4896b004c49744a7802624ca1fec01319f50f0e0098c8c8627004c65942b18026328214fc01318510a360098bea84cf004c45f416d80261f6a08ac01319b9014600987d88083004c6854039853e0fec0284025802633ec6308cdf1e9a3032010c013004a32cc01091b719a1009668c80218026008492b8849051a22ec01080410072169c45c803b022a31840128c46822b04540098849051a22ec01080410072169c45c803b188a317c012c479004904560098849051a22ec01080390b4e22e401d8267187a30dc3cd81151576192446183c3186a12f41138d1e822b22ec42480390b4e30bc48a8dfd004204546f284a71be64aec6088695204a50fc94c93d7056205b40394267922a37f408a838f077a099c1898c5118ae18143a0879b07f9099e764953480832454368403b802600ea01cc8b9002600e401dd61719cd00e623b80211092245445d828d04ce12cc3688025822a0e3c01d869500723444764804118a2312c302802480833b240208605096a31bc012c3bd004a0ff225ac60506be1d043298a2d191e31945658df2808332d463483bd173100e60098b2f081e32cc6468c7718be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73c1e184b700b200fc1d780810f46192c3d782fb00250a7610f825505390bee1fe8d85028a0d5c2708451020e23cc32e8f0715be2b7422184450fee29540db806113260bea290c21f07430954acf42fb9456041c18986050cf219ec51785050ad6268c04181e78012053a083c6ed062502066c2814503c6138408c826d09863d1c2bb87f1022a114417a8081020e2b745708de5154a48ac46b4107a58a23cc37986f103cd02067a385771b0a05143fc87f706ae1384261847707fe23d497485b515be2b74570844513c63b9c52a8aa501e606dc0b0806110fe261c4c98a2b0cda0bec04083a12b320afc08387e510b208cc12291210a660a242b580b90cfd041e2b190e7015e053c083867f0c7e19f217ac347089a0adc17a445183c60c3c1ff8451089a1072228c1e30f1a0edc2bc93d501b601ca1dbd62f002e1bfc345430f8afe13a440e41e79e8e1fe43fb808704c227440798333088a079c43f4299810a1be2149cb1125ee1f942bf85810af20ffc00b93d502bd065641d8194846b216441b41dd8fca13042bc807283831cac7ad831e822f3e3c56585df01eb37146f6873680b311cc3e9803f097a03d402c86d1076e045c60f892d05260a643ec41178faa016623980f508a2045c29283c30fb612f401f847301ea0c3c08b86ad0a4a0ff414f83af00b20d343f787d3002620247f481dd01d221240e082b911ee10a42198add028a502c36180da83831b7c37186c3277a1a2a08bc473075e12f401f805901ea0d34a899099125a0a4c62781e30ba6225439f8073038217cc44981391c4a0a7408b82348533078c22c829900e50c3e1a68e1912460c3a25ac0210aed11ce3e996330e5a0a7a1e0ca7d07810f1656f8add14fe0f066f283c10ec10ed608181010ced061e2f088391e261d9207ac4bd0daa03d435684c3007e09b43e980590d8e0a7c18983b50aee352440a81dd030e0b121dac64b07860d5c25b84e10fde0ff4412854503160ed46e28d4d14823df43b292c50446089413089c913620f141b6820b04262354126825715a22b4c7c88aa5110211cc51786070c1219da239c8ab011a04041d088f10a410f1625b87650446272413083fd0c960f0c27087ef078a3a543b08443088a29f412b80f31542179444043c5844629741fe864b07861fbc28886450c761464289847300b60f1432686b288e7088c27080e5088a23545688a7f13ae1d6c1bc8745019b13841118677019a03921e2c7ef07fa234c56889d70596110c76286ce876b29ec5658a9f0e2e234c46a836d088a1d848988519012603cc7d18ebb13960eae41d833283170ff41ab84b709c2047435086a3031629ec5658a9f0e2e23541b68761075620ec336855911010eae2ac910c83171bb43028dc5148227347be876525360e4c111864301ca154422182131d290476376860507fa12dc4698f07267a3a945658831107620e43a185631b8a2e047be8587023903d636a83c300b200fc25e83130316596c1628919052603d41a0c6470d89062e25e86d503150bce32c852485bb4cf4145c6050625065e53e8de50789036e0ae942f032e036c2c0838e830f3da449287cd075616ac03940598026061c36287d300b20edcb1990c90da2199414c8c1e830f1f4c02c83b72d19016641687d3053e0ed414684bd00b2077414540598fa20b740c384b507fa0a7c02c87ef097a0ebc1798add1bca010c46a814508521e0a179c7d105ba061c25a852507fa12dc35687d3053e0d5c02c84bd075e3f5c17984ef038612342e8814485e71fbc23b83ff11ee23d470581450aee1b8c41d821b04c210cc980956b140243244c989c115a247840b589d722ce0de20e1c04511ed061e3e883fd05ba12dc35687d3053e0ed414680590fde00fc25e83af03c6061c00b83410b962b7417984eb08ee070c864857685e70ebc25e87ef053e1f4416e83fd0fa60ed414681e300b2061c00b803f0682172c56e84b70d5a0bcc2f4814508e612340e145e9897a1746227828a8b97379402188d5028a10a424e84ea838723dc47a86df106220cc11987c504b20c4c3ca86ed0a1a1af434541878fa60a7c1da828d097a078c3e883fd05ba12dc356835700b21fbc01f826d0332172c2e8842911aa2b4456589e31b8a004c40790c927aa061c0a2848d140223dc94091371c161b7c11281c3136203dc77083a08ba30a2c25e87d3053e016416e86ad096e1f441fe85cb0fde17a456e83130ba235048f7876f028917a63e9829f076a0a3425e81e31bca010c46981450d2a05543b780c526fe1b122e8c16b0332138441d883904c2174456e8de500862ca4469814501e61a843b745d186261744246814502aa10822e8c8f7139a1b7c35e81570d19172e0cc83570fde11dc1ff8145008610cc980956b14022b7415c8ad11c164a044eb8577043609848648993138205ac8f0831306f21bb48b342dd897a016430c87d3053e0ed4146803f075e0b742ec44658c9a0f0a16ec1e3123213cc16e8341002e3d5ca9040598fde1f4c01f84bd105a01642ae870d076e0d5c1da828d03160ff40e7870103c624641498f7b0d8a1a7c232890908ee12840a2843311b22b2c4f68411054e4db42f785cb0fda20aa232c70110ba1744b1b873a85270d1c1798af0839f1f4c38683b70bb1016614983c30fa60a4c14f83b5105a12dc02c87130d5a) (ReplayFast.packedGroup 6 0x189c8b5868b0dbe0dfa239ccf9139a32c2232cc7b17de1194624441d883a18aa232cc631d6232da211ce4f0ec1107639287210c4d0f16457867e878333cc1ddccaf241a27321dccf1f195d0e9e1628e9305750e4e232852487230ee468f84de86f3078c22c436f8936078c532852308b20d2c4318d4486831ee464443038552036217dc47f074d06460398f6b0c56064447542f98ca63132175c38f1b1a108a16ad18f0d150b360db8a5e834b1ae43c693ef0696202c0d284f4855b0f9c392838a852b1a7c722413b889608d4040cb1107fe1dbc00b407982ba09c48298164807f00fc16240599af61f9201fc0130daa0c4c1e1803f0d6e0d0201fc6d5097a02041d7803f08e60eec0f180130aba313c09d807927aa564402c83c3125a0c4c14a8a890aee09c429786470e720ac437f86312be6037a14ac6d5097a02041d7803f08e60eec0f180130aba313c09d83fd053e01e49ea814500862b7423b892d0d5a20c4afd88fc80f324b435c94630ef20ffa009c6d5097a020414a83fd00f2004a14ac6d5052a051425e803f08e602041d7831307860b1432381e307760ac422c93d4852b1b5418987d3053e020425a86ad05171bb401942718b021f920e7d38b03350706021936881031b5404082ad0fae14920b4c2350af24e3c1c7868b03761622088c2b72bbe0ffc3438110828f15fc1ff40f59e9622e4119855d0942357c0a384ef09e63d5c41893d5155e417c3a0811502d20a543b8408181021b541fe83c3096e016423984bd075e03d425081c10d8e18d43f88013058a078c48c84f309de0c8c214814710623e420e0c08101ea12f436a805908e600fc1d780130942357c0e085d903c624647ab84f309de0a549ea905f0ee107061e18313028e09ac0eb81690317193429241699abe128448c8f5709de4f540a5d05f0ed5051e6af84a10b521a6207ac08111721b5407a83fd053e05140218a87010215741e184b70fa60d5c2708059007e09b411987a302d215dc3fb87f9028e052c41887e7054e419c4f889f503162b5c434865b145e18147a5414b828a010c54384330aba0d5c2708fa9029626a410b818b20ce52243bb83030722122c4e0915d04c1062e0a284330aba27c44fa89d715ae0de479281a301921a5431582b0829710cc4e181610eee43dc43441478f46052c0a3814d01e605843ef8fa905121d1c29d878482d31b5425b83c304661e8c1fe829f028a010c5508433010215743e9835709c211cc08c9301097e2b440b48a012ad6062c18282f91f21062e0a6814b13ae10cc13082251302062c3a481ef0e12204a0b4c6d5053e05141fe9301159627b456884b700862a841e18233097e1e8c21980810aba1f4c1ab84e100b200fc13684bd098612242458577044608944e4816920ce05340c58749051601220c5c53304e20a220b4c2a70fce20c47c882cd066503d636a83fd053e05140218aa1150e02042ae83c3096e13843e987f10f5e4c045688acb14fe03d4119816910421d046cc8ee30092082c289860d056619dc245956a81eb22e4040c6d5096e1f4c14f805908e600fc25e86ad039e020441880a5106608cc07a86c707fa12dc3f880f503820f0c13684c30fce0a9c189818b052605142468a0081eb1f1407a41c18f2e192c07ac7e50ed6558c0c68727272502060e786ad0daa0ff41e184b700b211cc3e9803f097a0ebc040869501ea1e8c3258233031a1b1434f82d5038223d216ac03f08e6016436a83fd053e12f41d78add008615440a241c187fa1a7c24682d502890636315872705d5045e0e090eb0d1503d6040869508e612f40e781e30d5a1b541fe83c3096e0a7c07a818d08862ca43fc8116831b1b541fe829f0d5a063456e8043028a11cc25e8059007e16ac34f82b10aee0bd41c0418d8d2a11cc25e81e30daa0ff402c87d3007e0ebc96288f311ea350436f8495028a56ec23b836f0e26138408c826d09860bec0c6436f83c6161c35793d505620db620e838085f71a8c16ac4510aed0636336832501e621fc4ad8261154601343788a230ac2186c17140f5810211cc25e81cf03c61c4c35686d507fa0f0c25b87d3053e0d5c270803f04da130c36387f101ea3e3c43c836f06da110c2228aa315422a7c5528a7f0782065c6e2913115d61464455874511e623d404981610cea0e4c4b5828881eb0ff43f88695078613842ef85e10bca03d40c6844501e609242ac83c484934b14479852711e9063646a8f911596371496288f504ae125418a40f587fa2ca407a8aca8103073c35686d507fa0f0c25b87d3053e0d5c270803f04da12f426180810bc217940c686c70c6a1fc446994b315a22b4c249849514fe275c5528087044621ec4e8833300b60b2c22182d5100e0de4288864501922d3a0c6c6d507fa1ab425b85b5031a21d40838f06831b1b5425b86ad0b6a17942f083fd0fa60a7c1ab84e100b211cc01f84bd075e0634479865d15be2b742bb8443088a3b9c52a82fb02c201847d49121145614cc81f418d8daa12dc35685b50bca17843e9829f07fa11cc25e84e100b200fc1d786f300260bec12487e3150e2a2c6f28ae1165221a4962818d11e909261c8824929664ba413087f9088a03ca17dc74d05f516d636a87d3053e0ff46c281450b5711cc25e8059007e0ebc2a8c4510025020636a87d3053e0ff43568473097a)) (q (ReplayFast.packedGroup 6 0x16642cd858f0eba4a5c45587450e86258433f899101660a2205ac01111862ae46e28c55158a255455d8a551c3629f4599824d049e10ec9208edf06e61d7405a816f02ea22bc1ad83c5099e19ec27d84850de20242127c011166619a2126c01116660b3412641ffa6e61dd431d8611098611b446181ff15762b0455c8a7d1c3626ec6e28d4d005a156c264818104771ff44618abb1bca21a43fd818513a20cdc0b08a17136603cc55c8d4d1b8a2b044dd8e1b14fa0844006827f163236f411d88d104c214cc378853c83ff0e3426193730eea18ec30888c315762b0455c8a7d1bca386c4dd8dc5005a156c43487fd0ff606140b089b313a2285c0c0800d84220bf419b827f049e003400087450f7e07fa2adc011249d0a061408678859b05f40bf837a849b0b3435a408d957a1fc46958abb1bca23540bf8ab91b8a4b145608aa50f5a40cc350808d01e6093462a8686811b2af43508d2b157237149628d4d15822a9455d8a550fe21eb416d82d71d9a21ec45588ad0e8639f43438225145202344d8856b2b520e641ce88f1216111be2e2846e89df17cc223c1e109dd09364618ab91a9a371455d8a7d01e6111c4d7835f091a2e848d7839f0499136606f8630845f2e54332822e865b2af43f88d2b1576379446a817f157237143d690330a9a27e4350832d088e03946948c5504450cb66958ac113762a9455d8a7d0f5a0b6c1968761110213642ad8e748d8b195c01346b3925a0f940f194570ef20a3c00b46ad82fe1d6c9cf82db05c5041e1a2801680ff041c03f46999a523e74343c261032a387c886467d837e15ac05986f30d0119d63a48ed704951966042926f03f9193600893d88c773e5c20e461986ea38dc46c460d8d5e267206ac4450d6203542a345ef8886084c97845018b224e146f287170c52010c52a86ed10d2273407287690a6a09a4280934e8bd311146f4817d04f517960108ce28bbf008467845d382ba3fa403c45d1802253fa2e5c0112b4516d60218c5a899305642648bf28b5731a44118c368b531a2c2c0831e89df113c2774589802233c22c2c1630efa3ff43c645598f621cfa008c011058912960ed84a509e513be1ff84f08023004459685771a3213bcb444551a91e45fc6034111822215fc2744171a26e2e8479e835f091a05c229dc84b0d1a058c00b4531811a1d62291c64b118513d66218c2719ca0d5c840442f80fa10bc5d044ef965a0042276c5ff1fd9134e3768c7e870f44841c38a5689a332645fd8dbf193d00b6016802900564a5c57d447f8f920a4223dc1630dfe1a32239c84f203902de05b807a88d70744973446789a64b94267442f83ee09320fec59503f9097e6958abb1c3629f411184ed026e48c412f803088570f0c1bfc647056100461bf8011083b0ac41e1864706250fce136816c8783472c00b43bb8dfe005a0fec1fd10fd0e9e389880286ff00447cb433b86b61342197c3590a6616c44e18e5d02c1097e21d87288027157445d8012840703240df41e58016140429a401180220b12099c579071e01e603c81632b8504be129820282571f2412a87948023004445d812b025e205c217412f825604cc2bb812b0576406c0748e192a5210a4064925f074e4dcc427812f128a32ac63f87b304f504be095813324e104ae1d3812f053e022c26f80110d9607940a28359085611f409582bb2336406c197862701be03a412f876727e2080c15382b5082210748a183ba8257137c0a2847d074e0a7c215835906261b2c15d901b0c4e03a48b58725139a2b742bb89ef1a9204aa0f2c6cb03ca0c4c25b808b07861b2c08a82bb2036189c07488bd0a2208cc41993410a7e1fbc2bb870711d60cec27a93d0825f04bc00886cb0576466c80d832f0c4e037c07487630ece097c9f8820305ca23aa0f2c47f057504be15d86cb074e406c31380e922d604bc39281e51a92591423582e506fd07960f28adf07810796325894f195e230c3298f1a825f1b2c15d862722d6406ca1e9689025e079427742bf8c5e45ac1c7419188e6273470a8cac8023064400882ba83230644099857703220aec0998cf3074e04cc3658c250c56497c1d3933f124200fc06480e91c3254a42148f5104f60dd43cb89d311423714a644191857e0c4c1d382bf053e137c15d83a9011600fc265857707e6051423383a70d96480c7b3880d233610ac1ab803f2036064406480df056a1f9c41895032865119e14f814508560d5c365901b0c4e03248b583750e4a4ddc4e943f38626132c26f83a7007e1b2c23f86cb03ca0a7c1ab84e10232184408a847b2c8a352421493d109ea273437680a715be2b942c2874313ae2554080853106ea05d4267437fa2d61faa15fc6cb05760dfc15f847f074e1b2c901933f085200fc80d832f01921e5c13d9372857f0dfc15d8119074e00fc38986110c96230c55c8ac51a9a255415f8c2d18f631241ab83f310ca318c754842b1d4609ec0ba96a323d60c0a1f9c6cb08f65914214915704f50afe32583a7007e230c55c8d4d1b8a2aec1bf82bb02321b2c15f88651f0623d436f82d5139a1bcc61b82d118a10afe365847b0d9659149e88467057e0fca27ac5790c5613be94680de86ff0aec365837f19e60e9c01f832f08fe1e5c20e8bbd077111fe313832f0a561d8c9e9437f874e00fc32588c31572371467986cb0772) (ReplayFast.packedGroup 6 0x37145608aa514fa1c4c31d861119161fc401292430ca603cc4e5825710f606546de88bd186d093645e8c408397156c006886b0c964dcc31d81cb1a4908363fb86a11e09072e4618abb1bca2ca44348a7d20661c4c30887f1157a009492186a101ca194c5fe804f9d2e230c55d8a7d24862ae46e28ac113762954108917f05fa2bac45588ad0af619f4111402d8dda2aec55c8de51b8a21a459488d50eca20a413a40258f5a230c55d8de5165221a45608aa514fa40cc64587f1157a490c350818501e605844e88a35142e013c7c5910d110208441d5400d839634940128d19002233dc9b9802d18ea10f431d800d0d6e192c4618abb1bca010c46a950718ba1fbc0bdc47b02b308d47fc4025804a00b4006815902f634620ffc20d113d07c66368c3b090616ba0bdc7c90c764dcc35b817b08f6214445e81f103fe3fa43e5857f0a1a005c7a7850e83e307e405fc39705760d5c08c9255087a34f474d80bf15a22b2c05889e3035737142418e6d11ea382c0d5863905c105ee3e4863b09ca05ec45e884710ca093436f86ff0df60ae4231801682f707e446a8ad1129e230c3d98c8882b300449b9802d191e1ecc4618ab91b8a35340088c790eea32d445e8d4f188e152c0ac85c6804b0044016800d26e618ec0128cdf19b631bc0f8817b1a790a46241845a83e3004466f81f1094e0a020f8c01119be07e43f78c030d6e07fc23681f118ad0096008802d26e618ec0128e7319ee302463a88c304222aec53e8de51c3606d2140c7ef03f2211c3f387e5143a520414842798fce4084450830d069d0096006802d004a3462126c6b705a9009638993730c761844012824d08da093e4618f05157629f46f292431a7a1c5c46a8bf71cca024a126c63b0d6e1c4c30887ef03f21ff43fd81ff09ca22f499f846d1bd21c642f4802905c50096008863b0d6e4dcc3548c0d22120094374842302df22b40b74025802231e49b980250c761adc3f7858903ff211c11a827116224bdc1dd831e805b3494016800d26e607fc68c422f891a2e84705839f074907fe0ff855b0c761adc308852315762ae46e28d4d117a310c1ab91af1b7a00446f287170e262cac0218c5d045e234c46a80930b0e10a43ba8ced0b8e080c23b965b105e1dbc7d382eb05ce4c840b2823b8b021fb20ffc55b0c7606fc35b892d057607fc6278b8d159611dc707402d8c7600349b9802d19b634640088c0319be1adc4968c8508da29340f88abb18ae379411788d5085219ac5f181e3171a1de486a83ba845f1fbc10181f8805b34640069373005a004431d800d0d6e1c4c9b986111ce633dc595961b1812230c1088abb14fa379470d87171cca33b410187ef11a60b34171420385262c4499086ff0a7500b631d86b70e26184423688c3157629f46f28e1b005a156c02187170406234c46a80931cca0602101c63b0fde07e442387e5052645ac5fa88bd0c5e4cfc101400d9a4a00340e5ccf9021e33ca006c00d0396230c3d9855b26e631fc5858c650c0a1bb421e822f0572120c45e8396845f1d3c45e8613072d00360e5855b001a346446187b30c9606fc0ff8acb1b8a31fc15d8751139907fe49688d508520bdc15d41cb8ab64dcc55d894f039607fa106ca1d0fc907fe10687b3161622f40ff420d9c3629f401688bd03fe194c2d541ff98ca208c61941cb8ab6003468c8abb1bca02b41a6892d037e23542148af1057506fe3e487ef03f2211c9ba415f82be005a006c00d1a4905ee568894f08da230a059c05b041a0cac887837b09aa0d740e891eb01b1003600893730c76003467f8c0f0d4e0844059917f1e0a108c456869502df14449e581be8167004467f8c0f0e962aec6f28a7d1c36084405980b5836a31ea059c01119fe303c3a58abb14fa33cc67c88470fde1f942b18de51cca1c5c59b8869030a274456089bb04221844261926300023242025c64f19a900063a58abb14fa3794732871710d206dc4c9816114aa386c0f8821115d6012c19d8001037e0dcc299805d91a22582006d3730c76017405a846d0eea18440c08f050d46230c55d8a7d24861a846f2871702c2285c0c289d1136603940798d3d157235346e28ac11376295470d821122fe003417e88ab0af636f4723826101661bc47e78f20816b004402e93730c76184459986a9181a442437488c3084622ac45687450e862aec28881bf14fa386c52a8db502f6072c05a8c7909fa058450b8b151f1502d600880c90d52230c55c8dc5157627bc60684c302de02d20e5c0110b2e162c140416f80221aa44618ab91a9a37143ba863b05962d3c66986e3117a311c6de8eb70a7902d6008817b1666061407289c713f609a422480b30b9e105c47a8305055501769b9863b0c2207fc02e846d0ff61ff43ba88c315762ae4562894f14fa379470d8a55008637144aa8869005a061407980e513a2266c4c680b5087a16bc74e8c55090a1a6c13086f11e4217040b792ef03a2294c0a786810c0a2ff20b7c2111dbe0dcc13c88af0d0102d63fe87fb11862aec6f2886902c2285c0c289d113662ae46a68dc5158226ec70d8a7d17ee00340ac823a80bb00440ff93730c76184459986a9181a442463c88c3004a2aec55c8ac3158a102c53e8e1b14aa3714535895518aa01740b7824f016a072c16686e3045d05be0088c79255a22f42a5405d80ba))) (q (q (ReplayFast.packedGroup 6 0x12b2077c79b11862b045458abb0e8218142c88a5706ae0cec2a08efb0612092a027c79b11862ae46e28abb10d609b402786b701de30540218c4b18e611ec2e9868d0dbe1bec47b82a1002d03be3cd88c3157237145608a8b1c2e2aec314874114fa37940c08ac512aa03bc0d084871712072423340ef8f361d046f38e1707a2021c22089d101de37a2027c79b11862ae46e28ac115161d046f38e17157618a453e8de5030229040918c15035231a200ac01b0ab60034675804f15760052027c00d184631c459187130c7618446f280430e2e34f474e8c5919c61fbc3fd8695009e0b8c23d816b2b860772027c00d184631c4591886b0c7618446568de50e2e34f43fd8869036e26144c98055153605840798e1b087a49040218a550dda181452b835d0676013c3aa837b0cae0362027c8c31e422ae44208dc5029e09d42b48680803753bc00d879b009e00041a6892d0ab6003431d88c3157629f472b81b50d6e4dcc0218107131106d63cd874111862aec53e8de503022ae46e28ac11516379c5208d4d016a06d443481a90ed206643798dbd2b8623dc23b834d125a314461b83e3095a0fdc27941b5816a304c059963083031ff446a82db0eb502d63cd88c3157237145608a8b157602d421b9146816b37948df879b0e82379c314876906362bf200dc01b016a2aea083c47b0ba6570c346838f0e5e1bec2bc8264816b156c0068c23000218ec0218c592b7e02ce49682f706f24f52027c55b03f20034a4787130c761844027879b1e0a230c55d8ac1157229f46f28a8b1b8a290472b8d99273e235416d809319e61e6c6f38c25035232ba027c00d19c5006e00680159f7a230a000d3730166005400693b70c76351c55d8a7d1bca386c0008c0f042202d46a38abb14fa33ac60782111c1233e42f587ef276e010c6318e57158226ec261804f003632da027c6b708f6014403c401b94fa08448fd8e090e82379473287170c0a21a452b80f302c20cec4ad89cb0a261b149314001802218ec308800d0e264edc00a80b326e6351c55d8a7d1bca386c72b8001003615146048ab9148237145608a8b27521d046f38a7d1cae06a435b82110cdd006e38b8ce5180a1fc455e82111cca0b3417180e52066013c0124001801a351c55d8de5276e29f472b8ac512aa2ae45208dc515822a2c31d800100361d046f38e1710d6041c6f2871717fa2fdc6a78e9d0ed2088c19a8192820f386c6f28a7d042247ec0da8511039631a200dcc71180a006c74e4079925a570c44f88a10be6041a000c1811a8e2aec9db8ac113762ae46e28a7d1cae00ec31487411516379c49684c310d6010c6f28611042217ac3f7820318a2014463f8aeb00021adc03c400184221c5c43480e501e63a5c4e5856b0002498a101cabb14fa08448fd8511276e395c55c8a411b8a2b0454581cb8352072a03cc47b00f2570c34688a10df6041a0e5c6b70c4d06a63a0860514ae0d74280412391862ae46e282ed01ca11048a340b3802a003461281f90aa10056008800d19d21d0467f9109181a30ac59993b70c76351c3748abb15822ae45628a7d1c3626ec5458dc5148225548fd8e171bce005467b807d1ebe4ca470a8e2f1bee3c8427c81ad0e16097c3c74015802233a4606910923f616643a08de71c2e30ac389861110d6005463c80b31a9e32d2059c221152e200421c832b25ce2c240598123050d00560088c2b181a33a488491fb0b3221ac00a8b3309861b0400888af19d21d046f38c0d166632d45908c8f269e0b1a00ac0111666005489c866882df0d646eb400d9172003200ac43113b9003600887750c764dcc00681cb19fe338464587ad0fe22af46958abb15822ae453e8de500862a946a68b2911aa11140b785930b2e39949cf910d11021d8445682ff002a22f41998c4913920e6497689fd035212620b7c01119fe34ac55d8de516522ae46a68ac1154a29f459b87ad157a1a5464587f10eea05bc45e8c4906ae063e101818f10f5080e0c28a9b1fb219b47da884482df457c0b7917e83973464006863504ba2c7c126863b03961adc389820304da156c00693730c22230c55d8ac1157237940218aa51b8a35345948c5708f605643f78f051a7a235422288bd103e30f41518f15049e220212ec01103960934389820304da156c006886b26e618ec3088c8b0f5a1fc455e8d2b15762b0455c8a7d1bca2a946e28d4d26462ca446a86ad088a024c40f85870b2e44344408761106220ec41c832304ae08145c089c90b0215fc111857b033236f405780172cfe097427284a325c1093631d861126e600340e5855b04061c4c66c801110d653941368c8b0f5a2af46958abb15822ae453e8de5154a37146a693231652541c3568093115a164c8868881049a093e41d883904ae39f418a42039a32156c31d81cb001a4dcc30887130d6e0b2c00887131d02230c55d8de5165221ac0338203163e315c23d932102b21fbc69e8f0511aa31bc049858705c1080e00887131d02230c55d8de5165229f443580670fe22af4921824f11aa024c2c385931cca3c545fa883104060b865c0882f0afe0ffc3c842cb80223a044618abb1bca2ca453e886b0c761844a72950700ae4c8c049859724650aae0088cb48527004464741cb9a3234940e5826d001a21ac325855b041a4dcc4618abb1bca2ca44348ab91a9a) (ReplayFast.packedGroup 6 0x1fc4456833b0eb629ec53e8dc5148228345508765139a2e5434381e5269d066e12e8115096e1fc42f785450986138413688bd09960d5c08e86a10d4603cc4d7819515be2b8453f89e3154a0cca0cad1ef1efa06520a1c6b708f62064990801707fe143a03ec00104ba045414f808b009e12dc3f88545059605141ac8549008601f456889e115ba29fc94084071cfa08ba027c00106260b1414f811504ba18ec43581430eea211c02786ed0336105c0a284c1272606fc2b99035078606bc26581cd0d42146469988d2839b18147aa835704ba084497884450bde1384072857b020207cc53d89d322be07341bb41f38c0a1bb46e28a4123de2e547be846f0c8506fe423892d069a1f248c488a709de3fa20cdc847125a045412e84e10fde06fc2b990350862051458884c125ee1f940cd93930a1a06bc1318795113a1e1a0d7c92d06dd013e1628001053e045412e863b009e0514021843313c206bc9788205042215cc3e488bd07ee00e20d7c847022a09743f781bf0fce15cc1538b7100a6274c4f690d882870b140008313053e045412e863b04661d040d78143028a013c376860503e61a844698ea515a2162ca7d41f380020c4c31d82c5022a0a7c11981af02860514027860504ba17bc3a084c309c207cc2b982110bd63d549788a7b088a37146d08a41145a05844e68af91c2e0cec3c78541269d07ce0008313022a0a7c11981af02860cbc0a2404f8d6e013a0a1c25d0bde1d042708359008610cc9808a8715ba4bc45688acb0a86385c1058a7f145e27b43ac86070c120f0c28c82891386050c3bb41af80020454119874110d60c4c26182c5053e097431d87fd0ff607cc3768605063606bc1978573042210e45188a570f2638f452484cb08520a0c33d443986ae10e2197c2c5065e18ea0d7c25d0466130c468832f0ae606bc21cc4cb125a40d41b7c36f05750cbe05982ba863718143768741053e09742708145065e0d6486886a3014e20f418d41f38002097408a87fb0ffa1d041628713053e18ec30886b7009e05141ac8043150e2b742a18e17087215cc1088b7100a621cc4e988f703e628b431e87888873000408a825d053e18ec16286b7009e05140218a8715ba385c3a0854308660d643fd87fd0fde1c4c308834d0786514429f88310f1209c4a6885f50a5e07cc9e5854683e7097414f814508660d6427082e323e605cc4e989ed145a419c30186070c1207cc248867688630844021887300a626dc56e86a311ee23d470581330de639c4130432f853e097427081450be20d644398ad11596082c51789ed0c160cba0d3c1a70cf107fe2bb87ef108e2c443f281ff143a11fa1cac11504661e741e1433393960e5443d8fbf06650e5641d8195072a12541cc4417853e0974206c033080f22f426543fd808627840e0877b17410fe653f8eb50eb61d640b0820b0a2614cc19d8a2e87ef132c11c8ba0802300443da411d802204721e4c01107910cf6008833c800b004400243e180224e621e2c0111ebd0eae00890a883ab00440ea43a58022152a1bec01112350dae0088660869f004432e43378022552a195c01129310c8e0089324862b0044949430980224ea2182c01115690bf60088d4285d700449cb42e780220df2170c01108e10b2600882c885b70044a4d42cb8022183a163c01129c90a8e00894f4854300445c04287802220aa13ac0111665099600885a284bf0044253425d80220ff2127c01118f109360088c2a849700446514203802233da0e5c01119d107260088cfe836b004423a41a9802220ba0d0c01119bd063e0088c0c828f004463041338ffa0fe2092c19f024903be35b83390a7615e415e889a80b7379474e8d3d0b362ae45628dc512aa2be46a78d2704c2088c52d89990ffe016c973865703a100060008d24809f174c0278147071d013e00d85d327aa1082012c6270c5a1a54064861880371afc4048132802b190477d40019a320004006870d002a1e6c20680250002006c31d800d0e1a00543cd855d0e26184453e8e57009e32c430288bb01dd013e3cd804e81df13d43f88c52804b000400d800d0e1a0054008870d01de33dc2ae959d004903be00883571176311a012c7411a61006e00680010e1a0054010801b03f200843cd870d0aba10343a0879b14fa37946cc836b07c1006e00885df00010056008855d11de33a459185e5008233944618c8b0fe22af41068abb15822ae463886a31bca010c5528d4d12321c5c46a8c5919c610a425088bb187e0d5c20f818f057a0adc1368dfd06a2101c135400180221c4c006863b0c2200042ad801500824d744618abb14fa395c00d804f004a33e2027c74111862aec6f2871714fa1fc455e8c531c1223549cf820b02fe1c6c049402580224ea4329954a8037004430887130082230c55d8a7d1cae010c19e8de50e2e2ae46e28ac1154a09b46728ceb19c6322c3f88abd211623540bf801b05c61ab440f8587221a22044188257170227242c0857f0af60ffc83680ae8037339467587130c22528401240158ab60004389800d0c76184400d80150f361d044618abb14fa379470d8e570302013c6168c7b008633cc69e8e9d18c61fec34a80ef0ba60b8c23d868d1b06570c37d8c49095a005a077c79b11862aec6f28d3d0ff61d0453e818104da21a402a8161136603bc65b4107ab86)) (q (ReplayFast.packedGroup 6 0x2aec56e88c300a6018692a8b9d0f4e134a029c2bb125a1e1c2f9867317190066162803900a6035412e84e1053e022c03080fb02220c4c26f828d0032101a030c0d5028a014c06a808b00c20a3412e829f0086278418985a5080d018606a83c300a600e41628061022f0dfc18941118f82018408886ff02c611ec34986bd0f01044603087c110a2047400b81110d7a1e34413833f11421cc4451411190a21f0400b88bd022203ec08b816b02ba1f2c28687951e9e07ec213416b8f82209c22e8311067e0c340da841e823b1f042f986fb022e03c43c641178d1a1a2c0ae8780822321443e08111002e09641a18deb104e143435e87ca82231f042f986fb02220d243c641118f82045c346815d104d03ee07d849f0b0903ee49687c110a203ec0f0811081f724b43e0885101f60446413889f114217d470140fb925a1af422787790ead0356162805300720aec7cb80618b921adc031862b21c6277c07483ec80a70b1401c806100a605ac12e84e1053e022c11982b101aa137c18985fd006e132c2bb88050ba60c3c8d58633002e3ff43c6847a81ab05ac02982c5007203542bb405b80b62aea06ac805061e0ffc07d95c308f61ae4088878c80a7018426e8061058a1c4c0b5829f04660ac40a280d50aee00e4402829f125a09740218add00a623d44188a890fce1f945a295630ee1014e496848d00a6132c2b987cf069a0f8c252811c81ab09740218add140e10cc1ac84e109be0354300847d1e5e3e742678e0b107e08020b5c0611f2d057e2e8824a80c30b14030815f011605ac0ba857682d7097426f829f09c21adc0a2835908fa455c369415f858a057c67581c9185a32443d388c31576010c631817519e5057e03082c50072057c0ba8589184a05d40b580d10e261d344358caf19c62aec02d8c7282eb027c133416b8d6e050a0afc061058a00e4389874d10d6057c06893730ab62aec0218c4b18b2016c628415f8d6e00e40a1c2bb0267018c4ef80f98f9e3d6a030c2c50d6e00e44968061028615da030c55b058a00e409980f926e603440af806081f340d4133892d01f21adc23d8017068a111c359849b125a209c0b585f50a560c6499a862e82d74f5403982af21c903e635b85f30df6507c34588270ae2175a068c8c301f200ec32980d082bf24b435b8143900a206415d8b8d233618ac37f903d01bd04ce16286b700721f3c15d813323364fc40318ecb08ad04ce49682bb2b0e0bda08ec80500f103ee2e983710fce1f940ee8271057a15fc227815e81b33094b37856518e50316361807280fb1b0c35f807280c316d455d4039800212d406280230002022c162829f04ba18ec01c8135117a138412e81150116137c435807d01f6051201cc2c50002045406c8061000222f426582c5125a00e418940d98ae61edc1e140c580020e54011c00101160a7c08a825d0046137c09a80c5096e0b2c3f88d3f0bde2b445698acb15ae29fc4eb89e3154a37144aa8699117a132c1d4871f055250ac0ba8514818b008c000825d026a137c04582c5053e0454270863b10d601f40a280c501b203ee265857709c2097405580c9108e1304a0340d9917a0316000802309be022c14f811504ba138411987410626031426583a906ae00dc2d7860713c63b9c2a18688818b0004045802309c2097408a829f09be04d4435807d018a0c4c1198741028a0b1431d8611013e1bb430280fb02aa050c2b982111da62a0456d87fb023a1a8c09981610a36260c56f8ae513ae3b9c51789551dbe150c1ae80d9038e09820aac1450116097434a939311ae0d3c40582b715a22b2c418883d107e1fa45178dc5141a158c1ae853511ed050e15d863b058a0004270825d022a0a7c26f813510d601f40a280c5013e08cc3a083c3020e1fbc7f48d3d0bde05ac1fc8ad0820f18ec08384af021a07649868323037616cc4478736820f570c08380170fca050c8b590da8287130428f40fb80020c4c31d82c509c2097408a829f0116008c26f813510d601f40a280c5013e18143768233019615cc1088ed315b61fec08e869501f5047646b8e3d15a22b2c1ad835d13ae4934506875f06f503ee000811500460a7c12e84df0c760b14270808b026a21ac03e8145018a032c2b98ed30fde0aec02880fb2b8609e2065c313013e022c376825d026a032c34a9393069e202c15b86d681970aec07d8107019503ee257810d03b24c3439c81bb0645032eae180170be61cfc39a81df0baa414204fc6b7013d03160008576813f11ec2e98819078101f61ac804308fa281c56e88f7232223d43998f9d0f860bfc1088213066901ae9c981e306f24f54039914528ce0312030c145037e15da027c49b03c60de41f282508073000414f82c50c760d5c3e4834d04ba010c24689e107320e6c6bb823901ee0a3401c837915e235b49fd4023800215dc000831301160b1414f811504ba138431d8611009e12dc16587f10bde01f40a18605033615cc10892f1088a008c2658357046e3d5408e87450e861a8407980e500c206542bd8a1915be040453f89d713c63e2c1bb839b030e1254066402384ba045425b87f1033615cc10892f10852102c270849b284e107c0a082b705a6027c035828d0046161c150807302aa4c82011c7f125e2111430285ef01e603940b081af22a615ec07d80cb00460dda0d7c6050dda) (q (ReplayFast.packedGroup 6 0x299c24c402b805200ac7238afe820f014468c80fd09861c4c04f80010e9a102c02e883101f2194c41880fd1a32584c48c84a11bfa143c64440f9996e32bc48c84a1036103be261871300021d34205805d017722eca7740b784c20c9c0fe40838c0a020c3778149238101766968abb1bca21a43d0820d16522ae46e28ac1151626ec5528a551c3620cc70a9549206623cc0d68b1301e603940c2816113fe09844c68e9713564b1405d8245060e03e4299807b042e22b43a3837306ee15ac02e4051821a014404f8d2d1572371455d8e1b01fa102c0008d190e26130c00988331c2a23cc23b86df016e0e341ab8dad01de049c11e80db192503be0779688816f102c38984c30226049c6e78ab91b8a20cc47981ad15822a2c55d8de50f42041c96785e9192622b41ae8af91f5e02da083cab91b8a20cc47981ad157637945948ac115162a94083810901e6324c3fb8af901761e3a083c83311e606b44ff8107092e0c1ca9186588227034415d40519a32027c07e8051021b1574a77405184da34b455d8de516522ae46e28ac1154a386c3d08713098620cc70a810d06ae13146c18dad00a21fdc8e28f05103e21e2086cab91b8a20cc479826d157637943d0840b0e26130c0868a851b3e04243248106821b2ae46e2883311e606b436f847715822a2c0778caf191212e418384a881230d5c07987a10122025a06dce150f4220cc79081ad1a5a2aec6f28b29157237145608a8b154a386c8e292cf021a0d5c2498dad0bba036c12185c2821b2bfc08381099652471496780f2820f06b44ff8a630532125a07ed373013e00ec6968abb01f7010c4c440f98f4220cc70a8f210de6125c5e282410cb201942ab878a81e32de46968c0481b71e8441992c500a1035623d8819002d03460f1855d0fea1a4413340cb87f6078c228881121921e3422780da81671bdc24888f6813f004c0564097830a05844d5821726220a22048c2471f520e7407e87de80f3110c8e78b1880d7155c43f405181e619b4124887e8033072c70a82028027004c00c88bd007d004e02880130031014615d809106260a7c162801900a217342b9806b085615dc3e788050e5603e43b680df0452501a035c0910aee02441198313003200fc162829f00a217342b9863b078614fc08a879d0e82097409a84df01160e3403581450196027c30286ed02aa3a7c08387ef1a7a065c15c8ad1150e12142438a15026e38c2035c74108fa0d64021855f014e2a1c36f86f70dea1adc19c835322d616040f584d880a302441898019075e00fc162805100d640d4215892d03c6515c1bc828f027e005c07485f32716209c1aa4051858a078c0358091003200fc1d7863b206a01442bb828f027e01e40748fe881234dcc16280190d2e213c30f806b925a0d3400c803f189e0bdc0f18eef0be64e2c39f909929a1014e6f291f71faa0f4200cc053096a0062031c0212505014e00c804f80425a2200cc0190c7500e615189cd0555006601c8019058a013c031806b080a0aec81a805280d700e400c85c9058a1b84366814280a7014c2e487c110a203040ef88271b2601cc76582e901e21e644ef4063917a0062027c039058a006402782bb125a172402982f72b0e1b82029c7c1206a018c1c0872b1d960422027c2c50072006415d8851125a1f041c080631ba9006600c82c50072014c035825d053e022c119804f09be04d42bb880506261bb4302809105621a7c8798bd510622b2c3f28a0d2841024627084df04ba0a7c04583130c0a00dc26586ed100a024415d84af012e097409a81d9021a4c3407483230b66100c4188073069e13a434a919b0b05024640291ab0122570c00b939325ee1f942be8456809f01ac189804f0855018646588f2809f014c1628039057602cc0309035009d01ae00c82c5007201ac2ad93731f2e53bc01d92550e260aec08c80fb01aa034207dc1330d921b3437040d5887a2aec55c8ac51bca386c6e2895510d23a7469e850318aa349c17686a1133211ac0724091ab861302035c053058a02447cb80390ea640d415d804f83b624b40278379062e01aa048cf9700a60b1401c82bb00c324b402780b303c60de481a93d500d6435440d834b039e005a029c01900c2097414f808b028a010c56e811d00c2051412e829f0086290c4f083590466022c0298019058a00e449681db07860c4c37686050a7e191c32182b1057603dc22c80fb069a04e4370406180c233ac0e48c2d18c6010c55d88c30f4e3242030c0d500a6066400c898900c209d412681cb049e0a8c1ac82930f4e230c55d8ab91c3627bc8908dc51d4205bc17e942d138a07bc0a6809080c3262406a801900721d34435806115f6308c60a847d182e1e9c4618b9915762b145c486a11bca2554089933680c3262406a801900862aec56e88c300c200ea06ad4ef26e6014c16289890ab6025c0218abb1186034401d82bb189e1e9c1fe8eef1865014e00c80d504ba0a7c045814500862b74029811d89be11f4088c9cd0625014e1e1811700720b1400c829f078609740218a4313c20d64119808b06261bb4302853f0c86014c15d80f70d9a078c41380fb0f9e03e49fd872b01bd03ee2b99035027a0f9487884ca81ab156c9b980d50d2a0b1401c8989086621cc7cb8de9040a1b343cb8d9281ab0064162937329de156c4c480430076) (ReplayFast.packedGroup 6 0x22ec04082b100120a7c1ac825d0866002c189855d0d3e132c02189e1002612dc2708709034621cc00687470e922b4456580cf058227b404385730f4a090c6ba848909161f7c06040878e920024270874704d2269416084cb04ba0a7c0218aa1002612dc13680a104ee0f0c16784bf0b764362040c0090016019c12e829f008627841ac80250626004c01993930176204445d84cb123208cc0f180810ae635d423b96b502da1db2040c919068e074c578826b1a0901de4df8776806724641e18655051a078c1c080710b5900960048233002618ec16281150082004c00484b700160a7c01981451176132c3a0855d062618141ab825d0fe22ab428884010ae6128448c8025145e2b4499e88d50d2a10a4ac6862e804b09f42148024806709743f887410aba0d6421983130c0a28bc55688b115a214446e888d90ee60dd2005c0090626002c15880090e79002e0198009011602040118085058a01dc2bb800904ba0a7c18991ef15ba37944348013096e2ca452a8adf148a0f0c376860508161dd445e84cb06ae15bc517828d00163c1c33c87ef0ac613a4946939313bd002e302874d09c2097434a86a113be03940f5898d141e002c29c85050c861a04081814e80ef021c0118085206a002404082c5002620c405288bd00ee3a9c9c982bb13be4bdca1790c928ce4512030c69f0bfe1dd403088f30fee1fe456f8add030a06dc5178a550e1e264c0828679264214140cc81e712f5021e0408023010a0b140048313078615bc1468647056202dc2bb408180660214004808b053e09740a283130dda1032019c0090aee008c04282c5006603249ea8087061e0202043c0c927aa2044864878d02ba02ba019c009062602143ba8013011612dc14f825d0bc6051413683590086278456e80b325021d94043821b1366264c45e84cb00663cf421781710c7e28bc4f840238026192c01140858012021420e40c98d72203c2bc830f076d03064f18ee725da0ecc3c540afa89e0352042c0090116004c16582c50626024404280af001202ee1468655078502be0098009096e08cc3d28573062603441e1954915be3b9c419853f07d61e2c07b823904864cc4265408580120c4c0488013059612dc1e18085013f1954146408584660c4c04585770a7e1e8c41980cb010a55241f5939315be03dc8cd8ee727f6037c3c5821f0b1902460458013096e08cc419829f04ba178c0a2826d008607041e18a8715ba1e8c29f8e5301664a043b2848e810b204417a4077889e4f546b290c90a562df2033c0090bb100361ac84330a8d002600488b90ab60034048803e801b0aec0428009001a004c2618067013e2bec6138c2d18362fc430286ed16f21eec7908abb1572253c2a68831184a371460989950e1e306405d89df18221a5403b409fa9de019c042809f0122004c13980ae817734640f18009001a004c4c487f50d21019e9b994ef010a02447cb801304e6230c55d8e1b072e40d40338d1903c6002400686b70c56189c4ef80c901d214ac7238073040a262423d8dc9018259fc37d84da812f004c9284091917a0022042c2bb26e653bc00488bd013e024404b8f970012003468c8013016e021434a93930e4e1fbc1a08f04810b021405bc52113be4e4c4088726815f020c1cb4097815e1ee40418aff012d02be6198c7f0516313204bc8c30106153461740918012003468c8f9707f61f1435b89df053a0d1c1c0408593be189c0c68255043e5a04295828681070d5c46185e915762ae46f28e1b1b8a3534594802b258a36f402e406b8d3e17fc461903315762ae451d8de51b8a35341428109258a36f4130406596523f74373826122b603ca02ed033041a027201ac24315762ae411e8a571a9a20d401a839c8013156c01d9373001200fc05d8009007e01741e78697075e346403295e90936078c7cb87f506d9019600983050ca60cda02ec009007e02ec02e8009079a027c3d0803f071a130c41980fb150e2a8456e88f32a9227143798c51285a31fc11189c900d61554032406b85b2095c43f405d8aba53bc004803f00ba1a5c04f8d190a8a01ac041849b0ca6192454286b70fea466c64494271f4e0592041c7c7019632ba035c0130aba1184184405d8aba53bc00483cd013e1e8401f838d1a3220cc03580850dee1bd431b8083150e2b743c5878511ea0c1c02e4085906623cc56e808380860be2035c0130f8e314465781e3008631fc56e865f11e6324c36f86b706721cdc40c85790bf101963c5878500bb07dc09b40518ff221ec16b88d480134dcc01d80fd081600043a6809f1a321c4c26187a11a5a2aec5608ab91bca386c52a8a8b1b8a35345948051041a21a402e80ef005603940b081071d2e01943028faf06760e1c52b808300d600242858aab1882106425087f51f4e107c05782b70b6d0026004802b02c20cec0db8985030a26ac07989ff17e6085c324809702020434723406b801200ac0b0833b036e26140c289ab01e627fc205874d098609b410b8649012e0ddc0588653021a30ca032cd2d1576379459487a1041a21a470d802b01e627fc26187130816017455c8d4d15822a2c4dd8aa5196e30dc1ab8fa9224203e4657826b03320244121871d0f1612640428fbf00ca01ac05b409182c20a241ab81b7130a06144d580f313fe261c10b80911c8e2d0429b810d8606))))) (q (q (q (ReplayFast.packedGroup 6 0x213c461827b129e00a42d74019804a10f4004884f118637a455d8ab9158a1a8c6f28e1b1b8a255459485031f3a34a402e400d917a002e0198233002612dc00c800b0e1a003401984cb06ae08cc00984b70012137c270825d097a15741898605006e00b45688ad313ae278c5118ee7145e2a9498a83b1063a45343a38749078614fc32a804d097e08941da89a90a164bb410b877f259101361e18205022a08cc25b825d0fde1fdc3fc877100b6033428889ab0db617844af804d0ac100b6019800b0e1a003412e800909be004c25b823309960d5c2ae83130c0a00dc08a813509c212f45948d3d1d3a21a43f787f702c203944d483c30a7e00b43a387490512040402d8f0313a6353452084bb0dd6190a02dc205042e0fcc3b6402d945e4504504802c806f1d048708d3e8067156cb0b803300161c34012843d0012003425e80010e9a15743d093ad041a37a455d8ac1158a1a6c3518de51c362a945458955165234f401580f302c200b44cd803722420dcc02d83310dba13540cf93ab03a1016e32d81ec806f22b41ab833b26a21e12019c0131e1e002c3868013001a310c1ab8b2b004a10f400484bd00021d342ae95351bd217a455d86a11bca34f403c8566803f1a8435180e50b6201da008c74121c2407a006c8bb0017004c004800b04ba138414f84df026a12dc119808b059620cc00684bd09960ea41ab803701560bc40e088f525d21ccc30b82390aee05146ca8695040a0ac4146959f13bd00360058013096e08cc00c800b06260044158800d0116004c25b82331066002426f82c50e26007c5698acb154a37146948e8511ea1d9426382230b2a460c43f401180160a7c00484df001a0f1c14685cd0ae6022c00984b7046620cc165825d058a0994189809100222b746f28e9d0aee1a5411f89de801b002c00984b704660034158801900160c4c0458013096e08cc419825d001204d426f829f09c2007c5688acb13ae3b9c6e28faf1a523a143b28225067618741ba8749019e0a2200fc00b04ba002426f8233002612dc04582c3062620cc2a28135053e138496891c50212058400f8adf13ae3b9c7d7833b0c3a1d24341401f9a523a143b28260801b002c0458013096e08cc41982cb058a002413283130122004456e800d00331e8c1e14011802623cc8f78032801b184400484df053e09743898de51c3634f474e87ef0aee1a540068869059a0c3c06a820508f6096c00f91ca801b097400984b70012137c14f8de51a7a1fdc74e8e1b058620cc09a84e105c603cc0b086052a92293c56f8ee71f5e0cec1ba8387275602c41f586708017004c0048011097a00043a6800b039230b46758cf9166e31ec62487a1275a10f41ab8abb15822ae4562819d1bd22c642f48de5154a2a2c6a68955165234f418e87f7005a05840798fa91352098410b82430b723b5a005c009002212f41628713001a006402d800b00ce319c324806a80cf002c02d8011001212f400c800d00021d34162871300ce2c8c64d8c3f20760d5c41180ab0cc6275c4f180cf05223aa40d58a0480cf10f400484bd10661e849d682c31c2a019c7908de915762b0424184850d5e1ac46f28e1b154a2a2c57f816101e60c9469e89a90a4e1e1476b82771b6101ae00484bd002631c4618917718ce1e840e0806b01b5016e0088009097a006400682c50e261844005805b0076019e21e8009097a1e849d682c31c2a37a455d8ac115722b142418de5151637144aa8aff00ce1fdc69e400b8022002425e8019001a004c595800b129e3c3c461405b8022002425e8019001a0b14009826518e231d461891770f423c8404180338dbe1adc2cf833880230044a77402d8fba081c0bc80f2802300440af8011001211cc008838d0026025c01688c324da1a92016c033012e0b1438994eb157637945948ac512aa2ae46e28ac115162a9470d894f10661e8470a88f300b610f474e8d3d1a4e140c2cd806725a204242fb85270059016e00480a88067004c0048afb0d3a308c60a8c27232e306446182c31c2a121455d8ac1157237945528a8b1b8a471496885db02c2387c6f385c3136219d2016cde71dae196c6d84011858a004c004802d0792072c10183c50002385400882a30dbe0aac37686b70b121a2c34681bd103203542c0815d0b6649ec18f82c920a900b69b98611071a0b143898009109e00cc012843d00b603c455d8ac115722b146f28e1b151637144aa8b291d3a34f4281859b00ce32b4958802d07b1019e21e8f9d1a5220cc3d0812300ce0b8c198819280b7002442780010e9a004c6728cb100b607d2019c009109e00040098f0f11862aec4a78de51c36009421e8e9d0a061a542d7847700660aea033c12305c617a4456835b00f6379c09b40338012004c1f489df04a6087c09783ad013604b414d40258012495200cc00900260e9400c400d8012004c6118aa71c2a309a005c009002659cc2d78c748013002401f88bd001200fc45d80848013002c45c80090aee0024033800b001a128411980251232004c021803316aa078c04080871eae0d44278816d089e4f54864814a810f217c287408180120a7c45d84cb06ae128448c8013096e078c1fd827d089e0f0c86487a301e900ce006800b094200240338043004a0c4c0098032808711347f24033a72600ca006c0090aee00240a2800b0466) (ReplayFast.packedGroup 6 0x1dc61b40158016005432588c315762ae46f28dc500a2282c34a8f970aba22f40188f830dbe0b5203ccc7b19f2407c6704031806231ea028cf970002005432588c31576379402887ef11aa10a4a5282ba80a301447cb407580ee310a028c009001622f4261855d002a192c4618ab91b8a2b045528abb1bca29f4308808500f220c4700937b157a1fc48868051264623542c9817f05c64c0c389807521e90216000800b0107016c9394015802a3e5a02cc00104e21f942bc87e700b201cc17082b501860e2202cc27102ae57cc0ad401580020164041846d11862ae46a68dc50016211c2ae88bd1a321adc00a92990dbe3e0c232408380163e5c040c001108e02047f4880b01da1b0c31792170dfa14248c584b08103000442387e50fce09c4286812b0962023c12c8ff1231501660058f970002211c02c80791fd201ee07686c30c5501e6000805b0fce09c497c94a301da042c04740598002211c947805880ef0d7c24691af1cfa171a035c3150dc9019e7398f0480cb1534a9d405b80e21afc0b44053a6661fc42a68ce0809744f4000400b8016156a01bc0f325c5002e7cb82bb000200dc005804b1e1e230c55c8d4d00a6046c99395970ca6075201bc001006e014e005804b0082230c55d8de51416013e34a82bb009b4a64000404b9a320aec01fc00101d60fc40f1813f044e40d2011d38f0ed61684011400b809e002a01dc0011a320f5c15d4039800200de24082ba806700041ed906901c600b6295880f0059002e0058266805f00042c082ac8017002c38a8000805b00049ef8771045605b2015c001125a0f6c03781e10d7a39243bc8eee804b000401280e2803300041ed801880532bfc2a68c42804b01c48648579271d008eab182970a59006683480e30d7e0372006c00107e20712005c00b001a072c0a381c90342093c151879b1c2a230c1018ab91b8a2e7479780390dbe0b6c41885890b96005600086b7067216042bc965d0c56202c2ce808e801b53bc005800d19ae31bc62b8b1f2b063ef470a88c317322aec56280151bca255495d92ad0027166c2b3400d801600345918c5918e2371c6568fbd085a230c5cc802315762ae400a802f1bca37148df92bb139a1fec171400d80161d043cd88c315762b0455c8ac514fa37945458dc512aa395c0c09385001a3b4405a8053002602cc1e8802d002a319a006c00100161e6c4618ab91b8a1d045608a8b270a2aec53e8de50302395c5628955001a02d4029801301660f4421b8de90d2a4a64548801588fa2e22009cc69195210b423e8f9d074d0036000800b0f36230c55c8dc50e822b045458abb14fa37940c08e5718a2312c6a783d1088237a434a92992a71002e2ad80010026002c66b8ce118ae32ac61e8d19091a385466d865717c60f5c7cb400b8012004c0068ceb166e32dc6318c490e821e6c1af88c30c922aec55c8b85194a29f46f289ef14ae353460781810c1218143038015048e1a1414489a513864dc46cc87ef03f21fec00580e50852235c0b98776801b0064a75800d00321e6c4618abb14fa395c05a95ac801b0064a75801900261d043cd88c315762b0455c8a7d1bca27bc5458dc51cae06046f38d150e2656b401280b30ed210dc01688d7001a30d200cc03b0002006468c879b11862aec53e8e57016a0cf40148c508033000468c86b7253256fc0008d190d6e4a6438980130e821e6c4618abb15822ae453e8de513de2a2c6e28e570302379c00c802501661da421b88d702e63e1ca234025804a30da00cc001253254ea009cd252c2e004c65b94870002004c65b879b11862aec53e8de50096006467c87f11c1209bc46a4019800232dc1eb953680271e6c4618abb14fa395c015854500324944000879b11862aec6f28a7d0e8206045608a8b157237140298d150c5202d400981f907b624b418081a50ab100b635891f0803300043cd88c3157629f472b80b50c522ae46e287411bca06045608a8b00a6004c0fc85451a321adc94c802d064200040fc86b710320f6c00c8e49068a15e400b86ff067100b623b8eef11ee1b7c425402b867a314468c93dd000200a61eb9538804b12341af8dc51a9a410c8d78e0b1cfa1772011c42d11862e6455d8ab9158a2e243578de51b8a25548df8b9d1e5e3e740a984cc80330004180892d07b612943f781f92b862292009c79b11862aec53e87411bca060455c8f0511aa4ecc21b80930a2e039430a8364801b05cc7c3400b80020fbc1c192730af20f9a004c36900030004006803e8003000400580091172022a004c00d00461d34000831311de004c25b800909be0a7c270825d00161dd426583a9015616bc4eb89e308b645345038a051bca371469e8e9d16521d946948018804723bc01140198fee05f404e40018e1a156c00588b929de00244278001001a009401680190f2e1ee46198b0b06ae120c39982050eda1fbc05f4019805200b40068025087a0024427800b118637a400c8abb15722b144a786951bca386c6e289551a7a00ac7ce8d290fde0364032817b03e100a60168009109e003401487b91866313405f886d038100c667c8b371922312463187b90a9d00b6477800d004a10f4004884f00021d34005877500262cacb398c430b5e0d5c05582f113ae278c01889ad1d520aa4502811f035500a6006933f001223bc4328025087a)) (q (ReplayFast.packedGroup 6 0xd40018d1f007602c401e8de903d22b044dd81191926194c04940b18076015c0288035000607a468f855d0212049ca67805100ae016c324806b986e31a465684831c29016e6e78c351926326c905823c800700ec01a80030016047c2c3808302121fe445d80552746014402d80550212014402b813120662aec55c8de51b8a373c0c885db01510156084805100b2324c64d8ca50dda588201dc0350006346402b816d2d1203c41c040358006009e07e8f96800700ec45d803b11de04ac092805100ae046468f8d4715762b0455c8ac514fa26ec5458d4d12aa01ac00187f10ff253c46378cab187a335c60186050ca63b741218035004e09fc1b0895b134e02c2001ca7d00d6379466d8c75181233946218cb107ba1ff43fd80551b961d041218a9b0f1217142a0884300060bfc185817702c1021e0438d18807704ac0928057058e1fbc028800b0612598c06e86ed0076230c05a8f21157220c46e292f710fa026c060412b9a32015c2ae809100f1049668c805700ca23e408487f124e9042602b925081bb015c32688f8808f230c55c8dc5008d024e16f8c67161e327c61a8bfb193611043fb8037806e3b7201ec0511a3e3464389805702321a7c35086a3065623445878c9f186a2fec35295350ff20cc456281b712aa267c092400980ae0104028869f0d421a8c1958b0f193e30d464c8703007a326c1de8abb15822ae47668a7d1bca2a945458d4d03022084079800905f60e7a03ec0990211019e02880571a3e019a039c6bf0d86034c051807280c7037403e82be80af015c0058d190126018a000c13b0001048e0d28000823f17ec000411da94a000208dd2f30001044e7288000821f4454000410d89ae0002085c231000104269c48000820f0c04000410389020002080c3d7000103f608d800081f747b400040f9854a000207ac9130001001e003800081e31b6400040ef9bba0002076cae90001023e047800081d7062400040e9a7be0002073d28f0001038e76d800081c351f400040dfa4a60002004c0090d55037635d800081b7398c00040d9ace20002069d579000103462f38000819f512400040cd9ec60002065d287000103167d5800081873d2400040c196c2000205fc3db000102de0768000816b03ac00040b387060002058c009043102be0048214815b114c00040ab88aa0002052c44b0001028e116800081430874000409b87be000204cc3f50001025e1f880008127000448a80eb2532501c3828fad2daa12cc4818df880af015c0498d191f2e00043e0913d01d6501a049c26700021c4402b40839a3202447cb40778f1a01da02bc55b1f2e0004028808308da023468f88c31576379468c800b01d64a6400086952726015c2298705056e13fa048c0010d6e4a62046cd191f2e021e00080eb1d723edc177940680ef00042e9838f01aa15e4051401d80020fc4225855d1bba12848f692f905a60e2c27580e703ae0072035c08716550146000800b2ce23e5a005c00b00ee01ac028805a810b31d41e98c08807700ec1be83d301310146000800b00ee01ac19480511a3d020e7cb8001044e3462036c00101c601b4a24407780ee3e5a03dc8590afe2d2203cc3090c920b9a03bc61f00160ebc03590351a3201d61e5800080d73e5c68c861f00cb089c000405d80024a3c041405ba78a192402cc0a907a62fea029c00100a33edc75c83e1009900ee12783d3031d00c6ae18fe91149005e0008031005624b41a2834b005e1e3403987390efa139c00b85712bc61a3a018c001060224b40f19457005e1cec35c878d27de0d2c0a8402f8df60eea012c001100a009422f957d070a00bc070400b8016156a00ac0310001002e00588b9002a3e5a018c0eb2586277a00ac03b0062014400a804f04e6230c55d8de524aa4aec4c4404f809e0002023cc5500b900c60008051002a002c3f78edb04e6230c5628955157235346e2894f1576011c01d82bb023207141ef8865006201d403589cd28663e0c6ed92c510e21bcc2a982d11895014600580150b921f04025807300024f5c68c404780020054028804715a2253c4618273009f046c15d4047809e011c01d8f6111a9013e000800b002a0144023803b0fde3b6c13988c3157637940279572808f0004028803b002a002c45e88650062011c03d90c8808f00040058015117a014401d8edb00b608d41398021118614a455c8dc511ea3e0c02388310dbe1f9c0fd87950ece179c02c82e505d61a32028c001001600543e0804b0b9201ec039403b9f2e0054014c00d057500860008fb301a603143174015802a3d940054015802a22e400540158042192c4618abb1bca00ec00a807918c5005601d8021002a192c4618abb1bca282c34f8a7d015a021c2a68029010a2fd2014c00b00420054056826d117a00a2010cf9700760054000802110d6002c45e810f10ca0144565925505762624798929880a3002c3ba8dc51a9a27340288c5080773e5c00588b9000200ec32588c3157235346e28abb1bca29f400a807700ea021c02988d508520194a52956e80cb000432588c31576379453e808700a6235421494a500c9021e6e19322810b0024581832d18ad01de45e800a8053192c4618ab91b8a01dc014854d091a273458940778012002c3ba8b0318ae0234617407580161dd467c807518b900ee01d8f9680a3) (ReplayFast.packedGroup 6 0x15c00180990016022c002825f002622f406283a9085201140ff82b88027000c02b800b0a4a137c0028145085a004c56e8de5095636ec04040138006022c26f814508fa070a005c1010589001600184b50009001e00184cb028a103c83f9316800b000c20e8003000e00141e183130016195401a828c8017000c1c9400780060c4c2158003028a001c002808b0aee044c2b9800b09be11f418989cd15be0aec4f181030c41002e00180050626000c1e1800d013d001e00180070016000c2bb8005000e006400d8266800f000c20e80030116051400384df08fa0c4c0028233002e3cbc56f8add1dce37944f785770006015c02c842d0e9a21ac08985730786059c4568df32576432c20981730025005e0018007000a20c42bb8017004b024415d401784be138a003c0030aee000c0128831005600140038573028a0c4c04582331a2a005c1e184cb0f5614fc1218f171a8100960158005100a1f941338579017e009403680cc80570064002c003083a000c0338071005608cc2bb80030626022c08a8741006215cc00291ef15be3b9c3d440058062001441882bb00e701342609392800b000c02b8115011615cc18985250d3610d40398005018a20c42148f10800b000c2b98115016a01cc06280c101560012039c00300b2137c04583af0136132c1d48e6f1dd21fca033c00300e2019c005c5770016345200ac0150aed019e001807100ce000c038831300e60a34328852480e7000c05a80630ba615da038c2bb0006015c0358573058a1c4c0a2802b09be0454045811900e20c4c02982b10f7a015c02c8003062617f4119879f0e82022c30684df15020514039836b21f637cc41e86f715a22b4c56582210c3a38445158367082a19dc2b685170a0d01ce001805700b208cc3cf8741011618341898a8115b61ac407980730dee1bd4130407380b2015c00182330f3e1d04045860d15b61ac40728e97062617f45ce8adf15ba186c53f8ee70c3a47ec2a18367041e15b44ba407180ae000c26f82330ae62a0423e842d09960e4431092dd13c2278c41e89ef1412035c7c3406b80061074018c2c500ca0aea015c003083a0b1408082ba802f02fc083802b125a048c3be80170061019e005857680b7000c2bb40598006138202bc00304b90156a2784211c1a1a32028c0b7104e03a2016c0cb015600b2010c0730c4a0082021c0cb0085011e35f85750d15010e210841f02ba55fa00dc5d30016006c12f84e301c212bcae140198032099a005c077015a010a000c00b0002035496b878d00f60ffa021c5d3025201da01ec0a1074100ee0738000806f14ec1c78e0d0af20382013c0a501de1284b5f80431f4e042a00ac01b0ba6032c212842125f203441d180b28017127415e80fa8007000c15d40098de6125447b40038ab60024001879700ae002c06d80bc8017000c02b864a8013000c68c805700ca09ca001cd190e260144001808d0016042400486491cbe319c61a953515762b046f28aa511aa10a400a8c99021e2fec9578f370b7a194c71d401581060144001800b00121924633808d186a0ef478286a31cbe042410695351576379446a843f02c226c44d480e515822a9453e84ed1a321c4c00a92af1e6e16f401d4015aa6a2aec6f288d5087e2ae46a68ac1154a29f41de8acf23f2474c2bd95a925e9002e04680031a3201440328d1f1e0a1a540264009811a000c041805118d230dc64983bd0d3e3c12001c0031a32002c0048027006a22e40019487002900d605a940700e2028c069402780ae000c00488b92cc5005645c8cb6801300d400a87f90fde020c001805100ae23bc01b8027007a397c376805501c6347c0f48f211576002441d8de525a2011a02ac03d006e015c32488f8807b00dc0138035002a1fc43f78083000634643898051023232ac61b80e3259654d455c894f1b8a00f201bc035002a1fc40418d190e26014408c800b016a019468f88c31572253c6e283b9006e00f48f788311d4e501a01ecc6917fa30dc69483310906154a01bccab0dda523201ac8bd0005009e02880a8802b020c0018d1900a2015c63a8cb10212019404288c3157237140438c43222622e467c40098ff21fdc6e78ab91b8a319c6498ca5186a120c69487651a9e2e2404e40039a321c4c0288057006a000c01380150012042401b8c67161e01646498bfb1936015409888bb15762b0461a8de5154a08f43298835248900de0048027006a000c028869f0c924f14782400980ae00542ae800900a2009c0f48109024e00dc68f864900d632da01bc05b194900260058009002a346408f80c92505002600a8027006a000c68c871300a2015c0958109006e22ec03381e900121a84351832b0d3e2aec560833109a2324c64d8c9914fa2a9444088350077194c73a403780ae01e400ac027006a000c028800b016a00dc0818d1f1e0a1a5400a86310a56032a01bc0b5004e00d4001805100ae021c0338d1f0d2a351c3188abb158214446f289bb11aa10a408d82050846336c66b94f1187a44ec6014027806a000c68c805104da0194013803700760024a8e8f048077009c01d40379176009c01b403b8aba00de68c806500ae01e201ac0571e1d000e0288057023200d401d80031a3e07a455d8ac11bca26ec6e781090fee1fe4093803d083202a4a75865f25a200da01ec05100ae))) (q (q (ReplayFast.packedGroup 5 0x106c6b240178006022c008863b00ae000c2658145001e005c26f934928761b7c0a0868d0d6e011200bc05d000d004645e8006801f005402b800700061fbc3f880e30229001e00183c3022e000c2bb8057000a000c00a800f002e132c00384df0466006400885730bda1e941c8833104860f0c0b680ed01e201bc05b80d3280e0814292827f15523aea00cc00300ae00140078017000e1fbc00885ed003200d4016816d081203b439580f48033000c00c83931e95006600a80050006001c26f85730662005c1c882330f4a132c04583a91066025454f80688023013c007c00500b2000c02b8015002e132c1198115059601043f887410aba0044158869f052a4a94469836306c2145c28e8ad115a62b2c0078ee7154a4e345068a2b104219dc2b580570d3e17fc0d393f28023001400a80030c22004411981150e82010400b84cb000e137c18980310ae60e4419882430032006c10280d101961b2402680ba8037015c00a87f10eb638a413f4019800a000c02b801500b20b2c2ae83130c0a08cc08a87410fe2010400b84cb0a4a006402284690d363a9410482dd254a2ee427d836303650046002800300ae005402c82cb0aba04543f88041002e132c00384df04660514207901f085a11e4a1d801115a22b4c565939514fe3b9c55289ed1b32208420881ef0565005e00183c3022e00e4002800311760b2a006c00300ae005408a82b10c8a1a7c9524007800615dc0028003002e01ac0038313078605b432a80f1051a025c0618019123200340f180f9019e203c01140198006062a003c00304660064265806b0ae6090c00b855d022a1d0418986050036007c00e828d077e03fc0138006803b0054002800300ae005c2ae8233003201ac08a87410626006c00f82b10d3e18143f887a5003a025c207804922a62b2c10288d9085202ca00fc003007e060a00dc01500ae000c0028313022a1fc42ae85250d36194416e828d003a103a00cc8bb002f000c2bb8267000a000c16583c3062600cc1bf4015800a000c25b40058006001420e400b8006015c1588e6d0e1e2b72002c00b000a1f0402582c500a2501a009c0030752022c009816500a9004e02b842901960ae436f8047063d002e15d8003096a000c2bb800b0026001442380728017000c02b805900260244005808b09be04540a2842d08fa0054265840f06261bb4053911321f64d243a1874515ba1ff44f7801e802b002c029401380ae000c045800b09be0014292825f002e004c34d86e3002a132c0ff935e802b22f400240138006005c00580130029005e0018057028a002c12f85250026022c26f80050b4e0a049a4401380ca) (ReplayFast.packedGroup 4 0x132c000808b022a1fc40048e730ae60c4c376800d09be3b549af88310d2a0eac15d80b50c61003600680d90575000600183c3001a0b14189837f0006001c00a80570002137c0078477022a00242b988bd0d6e0e4406a81210852004a00bc78d0b51004e003885b000e001458882bd289e08ec3f681650af202240d4400f800a000c003801500ae00242b983311ce60454007883126423e6c214876e801f010c35c8e43057a0352006c003083a015c00a8003028a022c08a800f001a005402b8003001e002481a8145011604543f883130dda004c265848d057210a408e82ba80270b1405f80750575003e00a805700060f0c0a2808b022a1fc40128045001e4d2426f400f800e015c00a8003022a1fc40a288bd099612342928045057210a408e86670519003626f847d203e2b2c6e281108013001c45c8007001201f415d4009800a000c00a805900ae022c007826d022a004c00884cb00620ac42ff869f26fe2b445698acb14fe28f45528dc5141a4b1400483c30c961914898800d0d0e188c3a289a7145214c4057805f0b7d004e00183c3022e000c0038057002e022c00788bd00760ea400988312642216ca5981630d2a00da009c0070006005c189803b117a00f40078019051a194429286b70026035415e823a803302d408680630156)) (q (ReplayFast.packedGroup 3 0x4324065804302ba513c2128e0d0fc21a4a007c0070006003c1588001001a22f400281591622058c1e18013019200bc06581b9285e0adc00b401380060bca007c00d0002003c40790c901961b0c06f400f800e003400088bd000a05645888163006e1afc010400d800e22e400a805700b2000c0a28001001215cc04580110996103c246800509be0e442168331261208dc5a88a09140e281415389e31bca27bc6e293c11d7e46547c38e0b1cfa03dc11c814101720f540758677056213dc04780c6800b000c20e80290003001c45c80590006015c00a8115001215cc0458001000a01fc15840058006005402b80050022) (q (ReplayFast.packedGroup 2 0x3c376801109960ea41c8911315ba2b946f28a5512aa05dc95b80130562002c34f91c510624c8408281b700c206644c98363029d004e00180150116001426f8011075200241c8857306620c4c00784cb22262b944aa84cd0852000406883c3014615bc14683810315003e0038005001a000445e800f101e) (ReplayFast.packedGroup 1 0x2d80071172000c02b800700b20054006840b00021d3400485730116001426f83310626))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  intro h44 h53 h58 h59 h61 h64 h100 h107 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2777 u53 53),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z830 65),Z3610,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1421,Z4040,Z1421,Z1421⟩,(R u57 Z2072 57)⟩,⟨⟨(R u7 Z295 7),(R Z2885 u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z974,Z3780,Z974,Z974⟩,⟨Z1540,(R Z4104 u100 100),Z1540,Z1540⟩,(R Z2302 u61 61)⟩,⟨⟨Z490,(R u123 Z3244 123),Z490,Z490⟩,⟨(R u7 Z1122 7),Z3910,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1653 1),Z2416⟩,⟨⟨Z656,Z3413,Z656,Z656⟩,⟨Z1312,Z3976,Z1312,Z1312⟩,Z1895,Z2610⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2796,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3652,Z876,Z876⟩,⟨(R (R Z1477 u89 89) u125 125),Z4056,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2135⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2907,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z3827,Z1001,Z1001⟩,⟨Z1564,Z4120,Z1564,Z1564⟩,Z2337⟩,⟨⟨(R u44 Z534 44),Z3304,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1158,Z3926,Z1158,Z1158⟩,Z1716,Z2450⟩,⟨⟨(R u7 Z695 7),Z3473,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1348 u59 59),(R Z3992 u100 100),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1938 70),Z2652⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2829 u53 53),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,Z3716,Z905,Z905⟩,⟨Z1497,(R Z4072 u53 53),Z1497,Z1497⟩,Z2185⟩,⟨⟨(R u65 Z396 65),Z3052,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z3862,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1586,Z4136,Z1586,Z1586⟩,Z2361⟩,⟨⟨Z580,Z3321,Z580,Z580⟩,⟨Z1194,Z3944,Z1194,Z1194⟩,Z1760,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z732 71),Z3519,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1384,Z4008,Z1384,Z1384⟩,(R u7 Z1974 7),Z2674⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2853,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z942,Z3749,Z942,Z942⟩,⟨Z1520,Z4088,Z1520,Z1520⟩,(R u44 Z2238 44)⟩,⟨⟨Z453,Z3200,Z453,Z453⟩,⟨(R u70 Z1086 70),Z3884,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1623,Z4152,Z1623,Z1623⟩,Z2383⟩,⟨⟨Z619,Z3372,Z619,Z619⟩,⟨(R u57 Z1231 57),(R Z3960 u107 107),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1822,(R Z2567 u58 58)⟩,⟨⟨Z781,Z3574,Z781,Z781⟩,⟨Z1405,Z4024,Z1405,Z1405⟩,Z2017,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2782,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3616,Z849,Z849⟩,⟨Z1426,Z4044,Z1426,Z1426⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z301 71),Z2890,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z981,Z3787,Z981,Z981⟩,⟨Z1545,(R (R Z4108 u53 53) u100 100),Z1545,Z1545⟩,Z2317⟩,⟨⟨Z501,(R Z3261 u125 125),Z501,Z501⟩,⟨(R u7 Z1129 7),Z3914,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1670 65),(R Z2429 u107 107)⟩,⟨⟨(R u70 Z668 70),Z3425,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3980,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1909 6),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2802,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3663,Z884,Z884⟩,⟨Z1481,Z4060,Z1481,Z1481⟩,(R (R Z2165 u105 105) u108 108)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2911,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1009,Z3832,Z1009,Z1009⟩,⟨Z1569,(R Z4124 u107 107),Z1569,Z1569⟩,Z2342⟩,⟨⟨(R u44 Z543 44),Z3308,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1172,(R Z3930 u53 53),Z1172,Z1172⟩,Z1727,Z2465⟩,⟨⟨(R u7 Z703 7),Z3491,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u123 Z1366 123),(R Z3996 u107 107),(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u70 Z1946 70),Z2656⟩⟩,⟨⟨⟨Z141,Z2834,Z141,Z141⟩,⟨Z916,Z3722,Z916,Z916⟩,⟨Z1505,Z4076,Z1505,Z1505⟩,(R u44 Z2226 44)⟩,⟨⟨Z421,(R u123 Z3087 123),Z421,Z421⟩,⟨(R Z1056 u69 69),Z3868,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1598,Z4140,Z1598,Z1598⟩,Z2366⟩,⟨⟨Z593,Z3327,Z593,Z593⟩,⟨Z1202,Z3948,Z1202,Z1202⟩,(R (R Z1794 u100 100) u107 107),(R u57 Z2503 57)⟩,⟨⟨Z749,Z3545,Z749,Z749⟩,⟨Z1388,Z4012,Z1388,Z1388⟩,Z1979,Z2680⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2858,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z949,Z3758,Z949,Z949⟩,⟨Z1526,(R Z4092 u107 107),Z1526,Z1526⟩,(R u44 Z2242 44)⟩,⟨⟨Z460,(R (R Z3207 u122 122) u125 125),Z460,Z460⟩,⟨(R u70 Z1095 70),Z3896,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1629,Z4156,Z1629,Z1629⟩,Z2392⟩,⟨⟨(R Z628 u69 69),Z3378,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1269,Z3964,Z1269,Z1269⟩,Z1863,Z2586⟩,⟨⟨Z789,Z3582,Z789,Z789⟩,⟨Z1409,Z4028,Z1409,Z1409⟩,Z2028,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2786,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3627,Z860,Z860⟩,⟨(R Z1450 u61 61),Z4048,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2117⟩,⟨⟨(R u71 Z309 71),Z2896,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z987,Z3810,Z987,Z987⟩,⟨Z1550,(R Z4112 u100 100),Z1550,Z1550⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R Z522 u107 107),Z3294,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u71 Z1144 71),Z3918,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1693,(R Z2434 u107 107)⟩,⟨⟨(R u70 Z676 70),Z3445,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1327,Z3984,Z1327,Z1327⟩,(R u6 Z1918 6),(R u123 Z2629 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2806,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3684,Z894,Z894⟩,⟨Z1487,Z4064,Z1487,Z1487⟩,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u1 Z370 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z3839,Z1034,Z1034⟩,⟨Z1573,(R Z4128 u107 107),Z1573,Z1573⟩,Z2348⟩,⟨⟨Z564,Z3312,Z564,Z564⟩,⟨Z1181,Z3934,Z1181,Z1181⟩,(R Z1743 u100 100),Z2475⟩,⟨⟨(R u71 Z717 71),Z3501,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1376,Z4000,Z1376,Z1376⟩,(R u70 Z1951 70),Z2660⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2838,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z925,Z3729,Z925,Z925⟩,⟨Z1511,(R Z4080 u107 107),Z1511,Z1511⟩,(R u44 Z2230 44)⟩,⟨⟨Z433,Z3178,Z433,Z433⟩,⟨(R u6 Z1065 6),Z3876,(R u6 Z1065 6),(R u6 Z1065 6)⟩,⟨(R Z1611 u64 64),Z4144,(R Z1611 u64 64),(R Z1611 u64 64)⟩,Z2371⟩,⟨⟨(R Z602 u5 5),Z3335,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1212,Z3952,Z1212,Z1212⟩,(R u44 Z1801 44),Z2548⟩,⟨⟨Z761,Z3550,Z761,Z761⟩,⟨Z1392,Z4016,Z1392,Z1392⟩,(R u71 Z1994 71),Z2688⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2863,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z953,Z3767,Z953,Z953⟩,⟨Z1531,Z4096,Z1531,Z1531⟩,(R u44 Z2249 44)⟩,⟨⟨Z469,Z3231,Z469,Z469⟩,⟨(R u70 Z1102 70),Z3902,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1637,(R Z4160 u53 53),Z1637,Z1637⟩,Z2396⟩,⟨⟨(R u6 Z641 6),Z3385,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1286,Z3968,Z1286,Z1286⟩,Z1880,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z802 1),Z3593,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1413,Z4032,Z1413,Z1413⟩,Z2040,Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2791,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z870,Z3641,Z870,Z870⟩,⟨Z1457,Z4052,Z1457,Z1457⟩,Z2126⟩,⟨⟨(R u71 Z313 71),Z2902,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z996,Z3823,Z996,Z996⟩,⟨Z1558,Z4116,Z1558,Z1558⟩,Z2331⟩,⟨⟨Z527,Z3300,Z527,Z527⟩,⟨(R u71 Z1152 71),Z3922,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1705,(R u44 Z2440 44)⟩,⟨⟨Z686,Z3469,Z686,Z686⟩,⟨(R Z1344 u59 59),Z3988,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1924 6),Z2648⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2814,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3701,Z898,Z898⟩,⟨Z1492,Z4068,Z1492,Z1492⟩,(R u44 Z2177 44)⟩,⟨⟨(R u1 Z379 1),(R u123 (R u121 Z3036 121) 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z3858,Z1041,Z1041⟩,⟨Z1582,Z4132,Z1582,Z1582⟩,Z2357⟩,⟨⟨(R Z576 u108 108),Z3317,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1189,Z3938,Z1189,Z1189⟩,Z1748,(R Z2484 u108 108)⟩,⟨⟨(R u71 Z726 71),Z3510,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1380,Z4004,Z1380,Z1380⟩,(R u7 Z1965 7),Z2664⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2844,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z931,Z3737,Z931,Z931⟩,⟨Z1516,Z4084,Z1516,Z1516⟩,(R u44 Z2234 44)⟩,⟨⟨Z443,(R (R Z3183 u58 58) u61 61),Z443,Z443⟩,⟨(R u6 Z1073 6),Z3880,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1616,(R Z4148 u53 53),Z1616,Z1616⟩,Z2379⟩,⟨⟨Z612,Z3351,Z612,Z612⟩,⟨(R u57 Z1223 57),(R Z3956 u100 100),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u44 Z1810 44),(R Z2562 u58 58)⟩,⟨⟨Z772,Z3568,Z772,Z772⟩,⟨Z1400,(R Z4020 u100 100),Z1400,Z1400⟩,(R u71 Z2003 71),(R Z2697 u100 100)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z2880 u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z966,Z3774,Z966,Z966⟩,⟨Z1535,Z4100,Z1535,Z1535⟩,(R Z2297 u61 61)⟩,⟨⟨Z477,(R (R Z3235 u61 61) u64 64),Z477,Z477⟩,⟨(R u7 Z1113 7),Z3906,(R u7 Z1113 7),(R u7 Z1113 7)⟩,⟨(R u1 Z1644 1),Z4164,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2404⟩,⟨⟨(R u6 Z648 6),Z3407,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1294 u58 58),Z3972,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1886,Z2598⟩,⟨⟨(R u1 Z811 1),Z3602,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1417,(R Z4036 u100 100),Z1417,Z1417⟩,(R Z2060 u100 100),Z2768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2778 u53 53),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3613,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1422,Z4041,Z1422,Z1422⟩,(R u57 Z2074 57)⟩,⟨⟨(R u7 Z296 7),Z2886,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z975,Z3783,Z975,Z975⟩,⟨Z1541,(R Z4105 u100 100),Z1541,Z1541⟩,Z2304⟩,⟨⟨Z493,(R u123 Z3255 123),Z493,Z493⟩,⟨(R u7 Z1124 7),Z3911,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1656 1),Z2418⟩,⟨⟨(R u70 Z661 70),Z3415,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1317 u89 89) u122 122),Z3977,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1900 u69 69),Z2613⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2797,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3654,Z878,Z878⟩,⟨(R Z1478 u125 125),Z4057,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2142 u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2908,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z3828,Z1002,Z1002⟩,⟨Z1565,Z4121,Z1565,Z1565⟩,Z2339⟩,⟨⟨Z538,Z3305,Z538,Z538⟩,⟨Z1163,Z3927,Z1163,Z1163⟩,Z1718,(R Z2459 u64 64)⟩,⟨⟨(R u7 Z697 7),Z3477,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u123 Z1355 123),Z3993,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u70 Z1940 70),Z2653⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2830 u53 53),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,Z3718,Z907,Z907⟩,⟨Z1499,Z4073,Z1499,Z1499⟩,(R Z2196 u59 59)⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),Z3863,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1587,Z4137,Z1587,Z1587⟩,Z2362⟩,⟨⟨Z583,Z3323,Z583,Z583⟩,⟨Z1196,Z3945,Z1196,Z1196⟩,Z1763,(R u57 Z2496 57)⟩,⟨⟨Z735,Z3521,Z735,Z735⟩,⟨Z1385,Z4009,Z1385,Z1385⟩,(R u7 Z1976 7),Z2675⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2854,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z945,Z3752,Z945,Z945⟩,⟨Z1522,Z4089,Z1522,Z1522⟩,(R u44 Z2239 44)⟩,⟨⟨Z454,Z3204,Z454,Z454⟩,⟨(R u70 Z1089 70),Z3885,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1625,(R Z4153 u53 53),Z1625,Z1625⟩,Z2385⟩,⟨⟨Z622,Z3373,Z622,Z622⟩,⟨(R u57 Z1232 57),Z3961,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1852,Z2579⟩,⟨⟨Z784,Z3575,Z784,Z784⟩,⟨Z1406,Z4025,Z1406,Z1406⟩,Z2019,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2783,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z3619,Z854,Z854⟩,⟨Z1428,Z4045,Z1428,Z1428⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z302 71),Z2891,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z983,Z3789,Z983,Z983⟩,⟨Z1546,(R Z4109 u100 100),Z1546,Z1546⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z503,Z3291,Z503,Z503⟩,⟨(R u7 Z1130 7),(R Z3915 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1673 65),(R Z2430 u107 107)⟩,⟨⟨(R u70 Z670 70),Z3427,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1321 u122 122),Z3981,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1912 6),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2803,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3670,Z886,Z886⟩,⟨Z1482,Z4061,Z1482,Z1482⟩,(R (R (R Z2166 u105 105) u108 108) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2926 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3833,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,⟨Z1570,(R Z4125 u107 107),Z1570,Z1570⟩,Z2343⟩,⟨⟨Z554,Z3309,Z554,Z554⟩,⟨Z1174,Z3931,Z1174,Z1174⟩,Z1736,Z2469⟩,⟨⟨(R u7 Z704 7),Z3495,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u123 Z1368 123),Z3997,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u70 Z1947 70),Z2657⟩⟩,⟨⟨⟨Z161,Z2835,Z161,Z161⟩,⟨Z919,Z3724,Z919,Z919⟩,⟨Z1508,Z4077,Z1508,Z1508⟩,(R u44 Z2227 44)⟩,⟨⟨Z424,Z3096,Z424,Z424⟩,⟨Z1057,Z3873,Z1057,Z1057⟩,⟨Z1608,Z4141,Z1608,Z1608⟩,Z2367⟩,⟨⟨Z596,Z3328,Z596,Z596⟩,⟨Z1204,Z3949,Z1204,Z1204⟩,(R (R Z1796 u100 100) u107 107),(R Z2511 u53 53)⟩,⟨⟨Z755,Z3546,Z755,Z755⟩,⟨Z1389,Z4013,Z1389,Z1389⟩,(R u71 Z1988 71),Z2682⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2859,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z950,Z3762,Z950,Z950⟩,⟨Z1528,Z4093,Z1528,Z1528⟩,(R u44 Z2243 44)⟩,⟨⟨Z463,(R (R Z3209 u122 122) u125 125),Z463,Z463⟩,⟨(R u70 Z1097 70),Z3897,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1634,Z4157,Z1634,Z1634⟩,Z2393⟩,⟨⟨Z633,Z3380,Z633,Z633⟩,⟨Z1274,Z3965,Z1274,Z1274⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z792,Z3585,Z792,Z792⟩,⟨Z1410,Z4029,Z1410,Z1410⟩,Z2033,(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2787,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3632,Z863,Z863⟩,⟨(R Z1451 u61 61),Z4049,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u44 Z2121 44)⟩,⟨⟨(R u71 Z310 71),Z2897,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z989,Z3811,Z989,Z989⟩,⟨Z1552,(R Z4113 u107 107),Z1552,Z1552⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z524 u107 107),Z3296,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u71 Z1146 71),(R Z3919 u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1696,Z2435⟩,⟨⟨(R u70 Z677 70),Z3446,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1328,Z3985,Z1328,Z1328⟩,(R u6 Z1920 6),Z2630⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2811,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z3689,Z895,Z895⟩,⟨Z1488,(R Z4065 u100 100),Z1488,Z1488⟩,(R u44 Z2171 44)⟩,⟨⟨(R u1 Z373 1),(R u123 (R u121 Z3026 121) 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z3840,Z1035,Z1035⟩,⟨Z1575,(R Z4129 u107 107),Z1575,Z1575⟩,Z2351⟩,⟨⟨Z565,Z3313,Z565,Z565⟩,⟨Z1184,Z3935,Z1184,Z1184⟩,Z1744,Z2476⟩,⟨⟨(R u71 Z720 71),Z3505,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1377,Z4001,Z1377,Z1377⟩,Z1952,Z2661⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2839,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z926,Z3730,Z926,Z926⟩,⟨Z1512,Z4081,Z1512,Z1512⟩,(R u44 Z2231 44)⟩,⟨⟨Z437,(R (R (R Z3179 u58 58) u61 61) u64 64),Z437,Z437⟩,⟨(R u6 Z1067 6),Z3877,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨(R Z1612 u64 64),Z4145,(R Z1612 u64 64),(R Z1612 u64 64)⟩,Z2372⟩,⟨⟨Z607,Z3337,Z607,Z607⟩,⟨Z1213,Z3953,Z1213,Z1213⟩,Z1803,Z2551⟩,⟨⟨Z768,Z3563,Z768,Z768⟩,⟨Z1393,Z4017,Z1393,Z1393⟩,(R u71 Z1997 71),Z2691⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2865,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z955,Z3769,Z955,Z955⟩,⟨Z1532,(R Z4097 u53 53),Z1532,Z1532⟩,Z2276⟩,⟨⟨Z471,(R (R (R Z3232 u59 59) u61 61) u64 64),Z471,Z471⟩,⟨(R u70 Z1103 70),Z3903,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1638,(R Z4161 u53 53),Z1638,Z1638⟩,Z2398⟩,⟨⟨(R u6 Z642 6),Z3386,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1291 u58 58),(R Z3969 u53 53),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1881,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z804 1),Z3595,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1414,Z4033,Z1414,Z1414⟩,Z2045,Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2792,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3644,Z872,Z872⟩,⟨Z1462,(R Z4053 u107 107),Z1462,Z1462⟩,(R u44 Z2128 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2903,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z998,Z3824,Z998,Z998⟩,⟨Z1561,Z4117,Z1561,Z1561⟩,Z2332⟩,⟨⟨Z528,Z3301,Z528,Z528⟩,⟨(R u71 Z1153 71),Z3923,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1707,(R u44 Z2442 44)⟩,⟨⟨(R u7 Z688 7),Z3470,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1345 u59 59),Z3989,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1925 6),Z2649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2815,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z900,Z3708,Z900,Z900⟩,⟨Z1493,Z4069,Z1493,Z1493⟩,(R u44 Z2179 44)⟩,⟨⟨(R u1 Z383 1),(R u123 (R u121 Z3038 121) 123),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1043,Z3859,Z1043,Z1043⟩,⟨Z1583,Z4133,Z1583,Z1583⟩,Z2358⟩,⟨⟨(R Z577 u108 108),Z3318,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1190,Z3939,Z1190,Z1190⟩,Z1749,Z2485⟩,⟨⟨(R u71 Z727 71),Z3512,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1381,(R Z4005 u53 53),Z1381,Z1381⟩,(R u7 Z1967 7),Z2665⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2845,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z935,Z3739,Z935,Z935⟩,⟨Z1517,(R Z4085 u53 53),Z1517,Z1517⟩,(R u44 Z2235 44)⟩,⟨⟨Z448,(R (R Z3184 u58 58) u64 64),Z448,Z448⟩,⟨(R u6 Z1074 6),Z3881,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1619,Z4149,Z1619,Z1619⟩,Z2380⟩,⟨⟨Z613,Z3352,Z613,Z613⟩,⟨(R u57 Z1225 57),Z3957,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1812,(R Z2563 u58 58)⟩,⟨⟨Z775,Z3569,Z775,Z775⟩,⟨Z1402,Z4021,Z1402,Z1402⟩,(R u71 Z2004 71),(R Z2698 u100 100)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z2881 u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z969,Z3775,Z969,Z969⟩,⟨Z1537,Z4101,Z1537,Z1537⟩,(R Z2299 u61 61)⟩,⟨⟨Z478,(R (R Z3236 u59 59) u64 64),Z478,Z478⟩,⟨(R u7 Z1116 7),Z3907,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨(R u1 Z1647 1),Z4165,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2410⟩,⟨⟨(R u6 Z650 6),Z3408,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1295 u58 58),Z3973,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1889,Z2601⟩,⟨⟨Z814,Z3603,Z814,Z814⟩,⟨Z1418,Z4037,Z1418,Z1418⟩,(R Z2063 u100 100),Z2770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2780,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z845,Z3614,Z845,Z845⟩,⟨Z1423,Z4042,Z1423,Z1423⟩,(R u57 Z2076 57)⟩,⟨⟨(R u7 Z297 7),Z2887,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z976,Z3784,Z976,Z976⟩,⟨Z1543,(R Z4106 u100 100),Z1543,Z1543⟩,Z2306⟩,⟨⟨Z495,(R u123 Z3256 123),Z495,Z495⟩,⟨(R u7 Z1126 7),Z3912,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u1 Z1659 1),Z2422⟩,⟨⟨(R u70 Z664 70),Z3417,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1318 u89 89) u122 122),Z3978,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1901 u69 69),(R Z2615 u59 59)⟩⟩,⟨⟨⟨Z35,Z2800,Z35,Z35⟩,⟨Z880,Z3656,Z880,Z880⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4058 u53 53),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2161⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2909,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,Z3829,Z1003,Z1003⟩,⟨Z1566,Z4122,Z1566,Z1566⟩,Z2340⟩,⟨⟨(R u44 Z540 44),Z3306,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1168,Z3928,Z1168,Z1168⟩,Z1724,Z2463⟩,⟨⟨(R u7 Z700 7),Z3488,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u123 Z1357 123),Z3994,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u70 Z1941 70),Z2654⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2832 u53 53),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z3719,Z911,Z911⟩,⟨Z1500,Z4074,Z1500,Z1500⟩,(R u44 Z2224 44)⟩,⟨⟨(R u65 Z405 65),(R u123 Z3083 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1054 u69 69),Z3864,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1589,Z4138,Z1589,Z1589⟩,Z2363⟩,⟨⟨Z584,Z3324,Z584,Z584⟩,⟨Z1198,Z3946,Z1198,Z1198⟩,Z1768,(R u57 Z2497 57)⟩,⟨⟨Z739,Z3522,Z739,Z739⟩,⟨Z1386,Z4010,Z1386,Z1386⟩,(R u7 Z1977 7),Z2677⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2855,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z947,Z3756,Z947,Z947⟩,⟨Z1523,(R Z4090 u100 100),Z1523,Z1523⟩,(R u44 Z2240 44)⟩,⟨⟨Z457,(R (R Z3205 u122 122) u125 125),Z457,Z457⟩,⟨(R u70 Z1091 70),Z3886,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1626,Z4154,Z1626,Z1626⟩,Z2388⟩,⟨⟨Z625,Z3375,Z625,Z625⟩,⟨(R u57 Z1234 57),Z3962,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1853,Z2580⟩,⟨⟨Z786,Z3577,Z786,Z786⟩,⟨Z1407,Z4026,Z1407,Z1407⟩,Z2023,(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2784,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z3620,Z856,Z856⟩,⟨Z1431,Z4046,Z1431,Z1431⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z303 71),Z2892,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z984,Z3791,Z984,Z984⟩,⟨Z1547,(R Z4110 u100 100),Z1547,Z1547⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z506,Z3292,Z506,Z506⟩,⟨(R u71 Z1139 71),(R Z3916 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1679 65),(R Z2431 u107 107)⟩,⟨⟨(R u70 Z673 70),Z3441,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1322,Z3982,Z1322,Z1322⟩,(R u6 Z1914 6),(R u123 Z2625 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2804,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3672,Z889,Z889⟩,⟨Z1485,Z4062,Z1485,Z1485⟩,(R (R (R Z2167 u105 105) u108 108) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2927 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3835,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,⟨Z1571,(R Z4126 u107 107),Z1571,Z1571⟩,Z2345⟩,⟨⟨Z555,Z3310,Z555,Z555⟩,⟨Z1176,Z3932,Z1176,Z1176⟩,(R Z1741 u100 100),Z2470⟩,⟨⟨(R u7 Z706 7),Z3498,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1369 u89 89),Z3998,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u70 Z1949 70),Z2658⟩⟩,⟨⟨⟨Z162,Z2836,Z162,Z162⟩,⟨Z921,Z3725,Z921,Z921⟩,⟨Z1509,(R Z4078 u100 100),Z1509,Z1509⟩,(R u44 Z2228 44)⟩,⟨⟨Z427,(R (R Z3104 u108 108) u122 122),Z427,Z427⟩,⟨(R u6 Z1060 6),Z3874,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨(R Z1609 u64 64),(R Z4142 u53 53),(R Z1609 u64 64),(R Z1609 u64 64)⟩,Z2368⟩,⟨⟨Z599,Z3331,Z599,Z599⟩,⟨Z1207,Z3950,Z1207,Z1207⟩,(R (R Z1797 u100 100) u107 107),Z2541⟩,⟨⟨Z758,Z3547,Z758,Z758⟩,⟨Z1390,Z4014,Z1390,Z1390⟩,(R u71 Z1991 71),Z2684⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2860,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z951,Z3763,Z951,Z951⟩,⟨Z1529,Z4094,Z1529,Z1529⟩,(R u44 Z2247 44)⟩,⟨⟨Z466,(R Z3210 u122 122),Z466,Z466⟩,⟨(R u70 Z1099 70),Z3900,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1635,(R Z4158 u53 53),Z1635,Z1635⟩,Z2394⟩,⟨⟨(R u6 Z635 6),Z3382,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1280,Z3966,Z1280,Z1280⟩,(R (R Z1876 u5 5) u53 53),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z795 1),Z3589,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1411,Z4030,Z1411,Z1411⟩,Z2034,(R (R Z2752 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2788,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z3633,Z866,Z866⟩,⟨(R Z1453 u61 61),Z4050,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2122⟩,⟨⟨(R u71 Z311 71),Z2899,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z990,Z3816,Z990,Z990⟩,⟨Z1553,Z4114,Z1553,Z1553⟩,Z2329⟩,⟨⟨(R Z525 u107 107),Z3298,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u71 Z1148 71),(R Z3920 u107 107),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1699,(R u44 Z2436 44)⟩,⟨⟨(R u70 Z679 70),Z3447,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1330,Z3986,Z1330,Z1330⟩,(R u6 Z1921 6),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2812,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3690,Z896,Z896⟩,⟨Z1490,Z4066,Z1490,Z1490⟩,(R u44 Z2174 44)⟩,⟨⟨(R u1 Z376 1),(R u123 (R u121 Z3027 121) 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z3841,Z1037,Z1037⟩,⟨Z1576,(R Z4130 u107 107),Z1576,Z1576⟩,Z2355⟩,⟨⟨Z574,Z3314,Z574,Z574⟩,⟨Z1186,Z3936,Z1186,Z1186⟩,(R Z1745 u100 100),(R Z2482 u108 108)⟩,⟨⟨(R u71 Z721 71),Z3508,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1378,Z4002,Z1378,Z1378⟩,Z1958,Z2662⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2840,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z928,Z3733,Z928,Z928⟩,⟨Z1513,Z4082,Z1513,Z1513⟩,(R u44 Z2232 44)⟩,⟨⟨Z440,(R (R (R Z3180 u58 58) u61 61) u64 64),Z440,Z440⟩,⟨(R u6 Z1069 6),Z3878,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨(R Z1613 u64 64),Z4146,(R Z1613 u64 64),(R Z1613 u64 64)⟩,Z2374⟩,⟨⟨Z609,Z3339,Z609,Z609⟩,⟨Z1214,Z3954,Z1214,Z1214⟩,(R u44 Z1804 44),Z2554⟩,⟨⟨Z769,Z3564,Z769,Z769⟩,⟨Z1394,Z4018,Z1394,Z1394⟩,(R u71 Z1999 71),(R Z2694 u100 100)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2871,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z962,Z3771,Z962,Z962⟩,⟨Z1533,Z4098,Z1533,Z1533⟩,Z2280⟩,⟨⟨Z472,(R (R (R Z3233 u59 59) u61 61) u64 64),Z472,Z472⟩,⟨Z1105,Z3904,Z1105,Z1105⟩,⟨Z1639,Z4162,Z1639,Z1639⟩,Z2399⟩,⟨⟨(R u6 Z644 6),Z3388,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1292 u58 58),(R Z3970 u53 53),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1883,Z2594⟩,⟨⟨(R u1 Z806 1),Z3596,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1415,Z4034,Z1415,Z1415⟩,Z2051,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3645,Z873,Z873⟩,⟨Z1468,Z4054,Z1468,Z1468⟩,(R u44 Z2130 44)⟩,⟨⟨Z315,Z2904,Z315,Z315⟩,⟨Z999,Z3825,Z999,Z999⟩,⟨Z1562,(R Z4118 u53 53),Z1562,Z1562⟩,Z2333⟩,⟨⟨Z529,Z3302,Z529,Z529⟩,⟨(R u71 Z1155 71),Z3924,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1710,(R u44 Z2446 44)⟩,⟨⟨(R u7 Z691 7),Z3471,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1346 u59 59),Z3990,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1926,Z2650⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z3710,Z902,Z902⟩,⟨Z1494,Z4070,Z1494,Z1494⟩,Z2181⟩,⟨⟨(R u1 Z386 1),(R u123 (R u121 Z3040 121) 123),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1045,Z3860,Z1045,Z1045⟩,⟨Z1584,Z4134,Z1584,Z1584⟩,Z2359⟩,⟨⟨(R Z578 u108 108),Z3319,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1191,Z3941,Z1191,Z1191⟩,Z1752,(R Z2486 u108 108)⟩,⟨⟨(R u71 Z729 71),Z3515,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1382,(R Z4006 u53 53),Z1382,Z1382⟩,(R u7 Z1968 7),Z2666⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2846,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z937,Z3742,Z937,Z937⟩,⟨Z1518,Z4086,Z1518,Z1518⟩,(R u44 Z2236 44)⟩,⟨⟨Z450,Z3198,Z450,Z450⟩,⟨(R u6 Z1076 6),Z3882,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1620,Z4150,Z1620,Z1620⟩,Z2381⟩,⟨⟨Z616,Z3353,Z616,Z616⟩,⟨(R u57 Z1226 57),Z3958,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u44 Z1814 44),(R Z2565 u58 58)⟩,⟨⟨Z777,Z3570,Z777,Z777⟩,⟨Z1403,(R Z4022 u107 107),Z1403,Z1403⟩,Z2005,(R Z2699 u100 100)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z2883 u64 64),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z972,Z3776,Z972,Z972⟩,⟨Z1538,(R Z4102 u100 100),Z1538,Z1538⟩,(R Z2300 u61 61)⟩,⟨⟨Z480,(R (R Z3237 u59 59) u61 61),Z480,Z480⟩,⟨(R u7 Z1118 7),Z3908,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨(R u1 Z1649 1),Z4166,(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2411⟩,⟨⟨(R u6 Z651 6),Z3410,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1306,Z3974,Z1306,Z1306⟩,Z1890,Z2606⟩,⟨⟨(R u65 Z821 65),Z3606,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1419,(R Z4038 u107 107),Z1419,Z1419⟩,(R u57 Z2067 57),Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2781,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z847,Z3615,Z847,Z847⟩,⟨Z1424,(R Z4043 u53 53),Z1424,Z1424⟩,(R u57 Z2078 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2888,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z977,Z3786,Z977,Z977⟩,⟨Z1544,(R Z4107 u100 100),Z1544,Z1544⟩,Z2311⟩,⟨⟨Z496,Z3257,Z496,Z496⟩,⟨(R u7 Z1127 7),Z3913,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1661,Z2424⟩,⟨⟨(R u70 Z667 70),Z3424,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1319 u89 89) u122 122),Z3979,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1905,(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2801,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3661,Z882,Z882⟩,⟨(R (R Z1480 u89 89) u125 125),Z4059,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2910,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z3830,Z1004,Z1004⟩,⟨Z1567,(R Z4123 u107 107),Z1567,Z1567⟩,Z2341⟩,⟨⟨(R u44 Z542 44),Z3307,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1170,(R Z3929 u53 53),Z1170,Z1170⟩,Z1725,Z2464⟩,⟨⟨(R u7 Z701 7),Z3489,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1365,(R Z3995 u107 107),Z1365,Z1365⟩,(R u70 Z1944 70),Z2655⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,Z3721,Z913,Z913⟩,⟨Z1502,Z4075,Z1502,Z1502⟩,(R u44 Z2225 44)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u123 Z3085 123),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1055 u69 69),Z3866,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1592,Z4139,Z1592,Z1592⟩,Z2365⟩,⟨⟨Z590,Z3325,Z590,Z590⟩,⟨Z1200,Z3947,Z1200,Z1200⟩,Z1769,(R u57 Z2502 57)⟩,⟨⟨Z745,Z3524,Z745,Z745⟩,⟨Z1387,Z4011,Z1387,Z1387⟩,(R u7 Z1978 7),Z2678⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2857,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z948,Z3757,Z948,Z948⟩,⟨Z1525,Z4091,Z1525,Z1525⟩,(R u44 Z2241 44)⟩,⟨⟨Z459,(R (R Z3206 u122 122) u125 125),Z459,Z459⟩,⟨(R u70 Z1093 70),Z3895,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1627,Z4155,Z1627,Z1627⟩,Z2390⟩,⟨⟨(R Z627 u69 69),Z3376,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1235 57),Z3963,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1857,Z2583⟩,⟨⟨Z787,Z3579,Z787,Z787⟩,⟨Z1408,(R Z4027 u53 53),Z1408,Z1408⟩,Z2025,(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2785,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3623,Z858,Z858⟩,⟨Z1449,Z4047,Z1449,Z1449⟩,Z2086⟩,⟨⟨(R u71 Z308 71),Z2893,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z986,Z3792,Z986,Z986⟩,⟨Z1549,(R Z4111 u100 100),Z1549,Z1549⟩,(R Z2326 u125 125)⟩,⟨⟨Z512,Z3293,Z512,Z512⟩,⟨(R u71 Z1142 71),Z3917,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1687 u105 105) u113 113),(R Z2433 u107 107)⟩,⟨⟨(R u70 Z674 70),Z3443,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1325,Z3983,Z1325,Z1325⟩,(R u6 Z1915 6),Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2805,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3680,Z892,Z892⟩,⟨Z1486,Z4063,Z1486,Z1486⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z368,(R u57 Z2928 57),Z368,Z368⟩,⟨Z1032,Z3837,Z1032,Z1032⟩,⟨Z1572,(R (R Z4127 u53 53) u107 107),Z1572,Z1572⟩,Z2346⟩,⟨⟨Z558,Z3311,Z558,Z558⟩,⟨Z1178,Z3933,Z1178,Z1178⟩,(R Z1742 u100 100),Z2471⟩,⟨⟨(R u71 Z714 71),Z3500,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1375,Z3999,Z1375,Z1375⟩,(R u70 Z1950 70),Z2659⟩⟩,⟨⟨⟨Z163,Z2837,Z163,Z163⟩,⟨Z924,Z3726,Z924,Z924⟩,⟨Z1510,Z4079,Z1510,Z1510⟩,(R u44 Z2229 44)⟩,⟨⟨Z431,Z3158,Z431,Z431⟩,⟨(R u6 Z1063 6),Z3875,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨(R Z1610 u64 64),Z4143,(R Z1610 u64 64),(R Z1610 u64 64)⟩,Z2369⟩,⟨⟨(R Z601 u5 5),Z3333,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1210,Z3951,Z1210,Z1210⟩,Z1800,Z2542⟩,⟨⟨Z760,Z3548,Z760,Z760⟩,⟨Z1391,Z4015,Z1391,Z1391⟩,(R u71 Z1993 71),Z2686⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2862,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z952,Z3765,Z952,Z952⟩,⟨Z1530,Z4095,Z1530,Z1530⟩,(R u44 Z2248 44)⟩,⟨⟨Z468,Z3211,Z468,Z468⟩,⟨(R u70 Z1100 70),Z3901,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1636,(R Z4159 u53 53),Z1636,Z1636⟩,Z2395⟩,⟨⟨(R u6 Z638 6),Z3384,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1281,Z3967,Z1281,Z1281⟩,Z1879,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z798 1),Z3591,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1412,Z4031,Z1412,Z1412⟩,Z2039,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2790,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z3635,Z868,Z868⟩,⟨(R Z1454 u61 61),(R Z4051 u100 100),(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2124⟩,⟨⟨(R u71 Z312 71),Z2901,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z992,Z3817,Z992,Z992⟩,⟨Z1555,Z4115,Z1555,Z1555⟩,Z2330⟩,⟨⟨(R Z526 u107 107),Z3299,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u71 Z1150 71),Z3921,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1701,Z2437⟩,⟨⟨Z682,Z3456,Z682,Z682⟩,⟨Z1339,Z3987,Z1339,Z1339⟩,(R u6 Z1923 6),Z2647⟩⟩,⟨⟨⟨Z88,Z2813,Z88,Z88⟩,⟨Z897,Z3696,Z897,Z897⟩,⟨Z1491,(R Z4067 u107 107),Z1491,Z1491⟩,(R u44 Z2175 44)⟩,⟨⟨(R u1 Z377 1),(R u123 (R u121 Z3029 121) 123),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1039,Z3854,Z1039,Z1039⟩,⟨Z1581,(R Z4131 u107 107),Z1581,Z1581⟩,Z2356⟩,⟨⟨(R Z575 u108 108),Z3315,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1187,Z3937,Z1187,Z1187⟩,Z1747,(R Z2483 u108 108)⟩,⟨⟨(R u71 Z723 71),Z3509,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1379,Z4003,Z1379,Z1379⟩,(R u7 Z1962 7),Z2663⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2841,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z929,Z3735,Z929,Z929⟩,⟨Z1514,Z4083,Z1514,Z1514⟩,(R u44 Z2233 44)⟩,⟨⟨Z442,(R (R (R Z3181 u58 58) u61 61) u64 64),Z442,Z442⟩,⟨(R u6 Z1071 6),Z3879,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1614,Z4147,Z1614,Z1614⟩,Z2377⟩,⟨⟨Z610,Z3341,Z610,Z610⟩,⟨(R u57 Z1220 57),(R Z3955 u100 100),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1806,Z2560⟩,⟨⟨Z771,Z3566,Z771,Z771⟩,⟨Z1395,Z4019,Z1395,Z1395⟩,(R u71 Z2000 71),(R Z2696 u100 100)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2875,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z964,Z3773,Z964,Z964⟩,⟨Z1534,Z4099,Z1534,Z1534⟩,Z2283⟩,⟨⟨Z474,(R (R (R Z3234 u59 59) u61 61) u64 64),Z474,Z474⟩,⟨Z1110,Z3905,Z1110,Z1110⟩,⟨Z1640,Z4163,Z1640,Z1640⟩,Z2401⟩,⟨⟨(R u6 Z647 6),Z3390,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1293 u58 58),Z3971,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1884,Z2595⟩,⟨⟨(R u1 Z808 1),Z3598,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1416,Z4035,Z1416,Z1416⟩,(R Z2059 u100 100),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3651,Z875,Z875⟩,⟨(R (R Z1476 u89 89) u125 125),Z4055,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u44 Z2132 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2906,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z3826,Z1000,Z1000⟩,⟨Z1563,Z4119,Z1563,Z1563⟩,Z2335⟩,⟨⟨(R u44 Z531 44),Z3303,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u71 Z1156 71),Z3925,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1715,(R u44 Z2448 44)⟩,⟨⟨(R u7 Z694 7),Z3472,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1347 u59 59),(R Z3991 u100 100),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1935 70),Z2651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,Z3713,Z903,Z903⟩,⟨Z1496,Z4071,Z1496,Z1496⟩,Z2183⟩,⟨⟨Z391,(R u123 (R Z3050 u107 107) 123),Z391,Z391⟩,⟨Z1048,Z3861,Z1048,Z1048⟩,⟨Z1585,(R Z4135 u53 53),Z1585,Z1585⟩,Z2360⟩,⟨⟨(R Z579 u108 108),Z3320,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1193,Z3943,Z1193,Z1193⟩,Z1754,(R Z2487 u108 108)⟩,⟨⟨(R u71 Z730 71),Z3517,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1383,Z4007,Z1383,Z1383⟩,(R u7 Z1973 7),Z2667⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2847,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z939,Z3746,Z939,Z939⟩,⟨Z1519,Z4087,Z1519,Z1519⟩,(R u44 Z2237 44)⟩,⟨⟨Z451,Z3199,Z451,Z451⟩,⟨(R u6 Z1077 6),Z3883,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1621,Z4151,Z1621,Z1621⟩,Z2382⟩,⟨⟨Z618,Z3357,Z618,Z618⟩,⟨(R u57 Z1229 57),(R Z3959 u107 107),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u44 Z1817 44),(R Z2566 u58 58)⟩,⟨⟨Z778,Z3572,Z778,Z778⟩,⟨Z1404,Z4023,Z1404,Z1404⟩,Z2011,Z2729⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z2884 u64 64),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z973,Z3778,Z973,Z973⟩,⟨Z1539,(R (R Z4103 u100 100) u107 107),Z1539,Z1539⟩,(R Z2301 u61 61)⟩,⟨⟨Z484,(R u123 Z3243 123),Z484,Z484⟩,⟨(R u7 Z1120 7),Z3909,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨(R u1 Z1650 1),Z4167,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2412⟩,⟨⟨(R u6 Z653 6),Z3412,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1307,Z3975,Z1307,Z1307⟩,Z1892,Z2607⟩,⟨⟨(R u65 Z824 65),Z3608,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1420,Z4039,Z1420,Z1420⟩,(R u57 Z2070 57),(R Z2776 u53 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
