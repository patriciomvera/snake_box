import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2477166 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 61030211084387) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 3522869) (lf 6644129827) (lf 6644129827)) (node (lf 9150449853405433594024) (lf 117659824472116) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 123709085556937)) (node (node (lf 1695903) (lf 140203907735783) (lf 1695903) (lf 1695903)) (node (lf 31339370061863) (lf 3440993) (lf 31339370061863) (lf 31339370061863)) (node (lf 9371810785588751548574) (lf 126458065109076) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 136903762043081)) (node (node (lf 118207768879251) (lf 2072813) (lf 118207768879251) (lf 118207768879251)) (node (lf 15906218149) (lf 12080685108) (lf 15906218149) (lf 15906218149)) (lf 56630151028807) (lf 123709890928845)) (node (node (lf 6241394717) (lf 3162383) (lf 6241394717) (lf 6241394717)) (node (lf 11363464596172608782356) (lf 16912449543) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314800843) (lf 7181459523))) (node (node (node (lf 1089541) (lf 1071986469458493610) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 3211583) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548349) (lf 123157516910646) (lf 1548349) (lf 1548349)) (lf 6107586627)) (node (node (lf 1812127763) (lf 62129722499121) (lf 1812127763) (lf 1812127763)) (node (lf 128104447402121) (lf 3457387) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953526433) (lf 125358956118106) (lf 12953526433) (lf 12953526433)) (lf 9150562459341049888920)) (node (node (lf 18143619768329) (lf 17114833137) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702695) (lf 15033475168) (lf 11879702695) (lf 11879702695)) (lf 127008023109831) (lf 53332690001951)) (node (node (lf 1302559) (lf 3326231) (lf 1302559) (lf 1302559)) (node (lf 34638307581975) (lf 15704342545) (lf 34638307581975) (lf 34638307581975)) (lf 13758980293) (lf 129757943210148))) (node (node (node (lf 1368199) (lf 68726792429645) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 3408201) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103916399665309) (lf 128655343566906) (lf 103916399665309) (lf 103916399665309)) (lf 121510330671253)) (node (node (lf 29139004497941) (lf 679987) (lf 29139004497941) (lf 29139004497941)) (node (lf 10994736874783114616866) (lf 3391859) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 111063963566275) (lf 131956697071716) (lf 111063963566275) (lf 111063963566275)) (lf 14832853195)) (node (node (lf 6789122479188201341064) (lf 16711950529) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783085) (lf 10200743943) (lf 106114751783085) (lf 106114751783085)) (lf 119311039013063) (lf 9371954918371161194702)) (node (node (lf 10671579287) (lf 3277089) (lf 10671579287) (lf 10671579287)) (node (lf 31339772813353) (lf 116558433779736) (lf 31339772813353) (lf 31339772813353)) (lf 6375989323) (lf 130857454854310))) (node (node (node (lf 1417373) (lf 9298240007368016167084) (lf 1417373) (lf 1417373)) (node (lf 96218610196643) (lf 3490133) (lf 96218610196643) (lf 96218610196643)) (node (lf 1432179320012783646) (lf 2080960) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 122610110881991)) (node (node (lf 117110136348821) (lf 2072763) (lf 117110136348821) (lf 117110136348821)) (node (lf 7315234859) (lf 3416479) (lf 7315234859) (lf 7315234859)) (node (lf 117111747289283) (lf 138555109113976) (lf 117111747289283) (lf 117111747289283)) (lf 53332555767837)) (node (node (lf 102815008792731) (lf 3350935) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691405347) (lf 14362001415) (lf 3691405347) (lf 3691405347)) (lf 8560262138234951729288) (lf 15101321425)) (node (node (lf 106113677893785) (lf 3522857) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288719513) (lf 116559507521576) (lf 106115288719513) (lf 106115288719513)) (lf 1712209) (lf 132506789388489)))) (node (node (node (node (lf 548899) (lf 59930564976683) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 3473719) (lf 11476983971) (lf 11476983971)) (node (lf 34638710399003) (lf 126455917625396) (lf 34638710399003) (lf 34638710399003)) (lf 8265082710607389065360)) (node (node (lf 270353) (lf 140203907735727) (lf 270353) (lf 270353)) (node (lf 31338833158153) (lf 3375461) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691421873) (lf 138552693194836) (lf 106115691421873) (lf 106115691421873)) (lf 136904298930389)) (node (node (lf 100615985488019) (lf 16980484285) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288719403) (lf 12483338298) (lf 3288719403) (lf 3288719403)) (lf 98530627489893313900199942) (lf 139103053717661)) (node (node (lf 85837127663781805736280084) (lf 3293455) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101716973625493) (lf 10201735192) (lf 101716973625493) (lf 101716973625493)) (lf 1053962173398221003) (lf 59930162520101))) (node (node (node (lf 565253) (lf 62129722712141) (lf 565253) (lf 565253)) (node (lf 88255274414894044227608580) (lf 3350935) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 68723570860077) (lf 131953610063926) (lf 68723570860077) (lf 68723570860077)) (lf 51132995625029)) (node (node (lf 5570256915) (lf 1657386792527724592) (lf 5570256915) (lf 5570256915)) (node (lf 8560081976655523119240) (lf 3211631) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4765294659) (lf 136354072559706) (lf 4765294659) (lf 4765294659)) (lf 52233044189267)) (node (node (lf 10330428900450345598984) (lf 17114800353) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819226795) (lf 15436128358) (lf 12819226795) (lf 12819226795)) (lf 8486466157489704943750) (lf 123710025195735)) (node (node (lf 6375612447) (lf 3473689) (lf 6375612447) (lf 6375612447)) (node (lf 11437260579666835849238) (lf 16643981329) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832771277) (lf 1892455))) (node (node (node (lf 79790579942186610048679940) (lf 132507057873125) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239321546787) (lf 3539273) (lf 30239321546787) (lf 30239321546787)) (node (lf 139101174472885) (lf 17047175226) (lf 139101174472885) (lf 139101174472885)) (lf 120960574849172)) (node (node (lf 83417800140907063963435012) (lf 25233924152) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 129204361732267) (lf 3252619) (lf 129204361732267) (lf 129204361732267)) (node (lf 55530505150531) (lf 128658296356966) (lf 55530505150531) (lf 55530505150531)) (lf 1810525)) (node (node (lf 7969822190145161576584) (lf 1144052860462039232) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106114751766697) (lf 12080021511) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147913) (lf 9371954918370892693662)) (node (node (lf 14966841503) (lf 3391779) (lf 14966841503) (lf 14966841503)) (node (lf 66524279136297) (lf 125354526933016) (lf 66524279136297) (lf 66524279136297)) (lf 7449862223) (lf 130857387475110))) (node (node (node (lf 253959) (lf 62129856929895) (lf 253959) (lf 253959)) (node (lf 127005338443943) (lf 3424599) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115691405471) (lf 123158724870216) (lf 106115691405471) (lf 106115691405471)) (lf 122060287959238)) (node (node (lf 1237015) (lf 1925339) (lf 1237015) (lf 1237015)) (node (lf 4094009381) (lf 3539325) (lf 4094009381) (lf 4094009381)) (lf 125907840344261) (lf 68725718556701)) (node (node (lf 120407194820755) (lf 3514795) (lf 120407194820755) (lf 120407194820755)) (node (lf 1482805) (lf 15033171975) (lf 1482805) (lf 1482805)) (lf 58829979623499) (lf 15101305041)) (node (node (lf 7084274890716363292816) (lf 3309867) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136901614297241) (lf 125355600674856) (lf 136901614297241) (lf 136901614297241)) (lf 62128917192783) (lf 128108474212521)))) (node (node (node (node (lf 1597573) (lf 13355938164705535475786) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 3359035) (lf 29139809902627) (lf 29139809902627)) (node (lf 11584834534455804051498) (lf 138550545711156) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 8855446076609772716176)) (node (node (lf 1319057) (lf 140203773452495) (lf 1319057) (lf 1319057)) (node (lf 10920724719606218145800) (lf 3506533) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953575601) (lf 125358687682646) (lf 12953575601) (lf 12953575601)) (lf 136903762026649)) (node (node (lf 6715326495144419672198) (lf 2089151) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3154468903) (lf 13422862408) (lf 3154468903) (lf 3154468903)) (lf 118210990497987) (lf 9298167940976811278492)) (node (node (lf 14832345243) (lf 3178773) (lf 14832345243) (lf 14832345243)) (node (lf 103366442524820) (lf 12482723857) (lf 103366442524820) (lf 103366442524820)) (lf 6241755211) (lf 1603340847750594596))) (node (node (node (lf 1613957) (lf 59930565189677) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 3195205) (lf 99517413499043) (lf 99517413499043)) (node (lf 11658617006051033448476) (lf 12886425658) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 1531274456545771588)) (node (node (lf 10403111059) (lf 16175194321) (lf 10403111059) (lf 10403111059)) (node (lf 1400875) (lf 3342703) (lf 1400875) (lf 1400875)) (node (lf 5033746499) (lf 126458870415456) (lf 5033746499) (lf 5033746499)) (lf 50033349713947)) (node (node (lf 119307280507029) (lf 17114603713) (lf 119307280507029) (lf 119307280507029)) (node (lf 16040583343) (lf 16107217008) (lf 16040583343) (lf 16040583343)) (lf 1477224663142154308) (lf 123710025162959)) (node (node (lf 4228112407) (lf 3195163) (lf 4228112407) (lf 4228112407)) (node (lf 101717107859607) (lf 2080785) (lf 101717107859607) (lf 101717107859607)) (lf 15906611405) (lf 13208364209366475784230))) (node (node (node (lf 6198790635083801870468) (lf 130307900350669) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540153895) (lf 3342667) (lf 56628540153895) (lf 56628540153895)) (node (lf 139100905971869) (lf 14631305306) (lf 139100905971869) (lf 139100905971869)) (lf 47834326425623)) (node (node (lf 99516071190675) (lf 16712016089) (lf 99516071190675) (lf 99516071190675)) (node (lf 1053937981860438178) (lf 3449251) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 55531042054213) (lf 17047535718) (lf 55531042054213) (lf 55531042054213)) (lf 53332555816989)) (node (node (lf 50031738724379) (lf 3162371) (lf 50031738724379) (lf 50031738724379)) (node (lf 7084346957107568115856) (lf 12482723847) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107668906181) (lf 53332689952801)) (node (node (lf 53328528793625) (lf 3309861) (lf 53328528793625) (lf 53328528793625)) (node (lf 66524279119897) (lf 136349643374616) (lf 66524279119897) (lf 66524279119897)) (lf 16040730831) (lf 128108608659625))) (node (node (node (lf 9961593105864873607174) (lf 62129856897071) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 127005875298467) (lf 3391835) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200686117039) (lf 131954818023496) (lf 140200686117039) (lf 140200686117039)) (lf 122060220711062)) (node (node (lf 47830836387863) (lf 2072701) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879686315) (lf 1089543) (lf 11879686315) (lf 11879686315)) (lf 8412634141899923931268) (lf 123709890977997)) (node (node (lf 981886983818403986) (lf 3211529) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33538661834789) (lf 15435874311) (lf 33538661834789) (lf 33538661834789)) (lf 12175328513094859710530) (lf 8302034753247350751392)) (node (node (lf 1335331) (lf 3211569) (lf 1335331) (lf 1335331)) (node (lf 101716973658265) (lf 136350717116456) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192777) (lf 136904835670185)))) (node (node (node (node (lf 1335443) (lf 13355938164155175485482) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 3244349) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819341499) (lf 109963377180726) (lf 12819341499) (lf 12819341499)) (lf 5704933395)) (node (node (lf 1543675923) (lf 9372026984762365821102) (lf 1543675923) (lf 1543675923)) (node (lf 92919941079177) (lf 3457383) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115557105825) (lf 136353804124246) (lf 106115557105825) (lf 106115557105825)) (lf 136903761928345)) (node (node (lf 7896026205551422750854) (lf 17114718431) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7449468967) (lf 14362386518) (lf 7449468967) (lf 7449468967)) (lf 127008023060679) (lf 53332690034775)) (node (node (lf 12684861589) (lf 3162391) (lf 12684861589) (lf 12684861589)) (node (lf 1499191) (lf 14630469649) (lf 1499191) (lf 1499191)) (lf 6241755205) (lf 130307766132901))) (node (node (node (lf 319495) (lf 62129722662989) (lf 319495) (lf 319495)) (node (lf 125905692598437) (lf 3211591) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557187757) (lf 119859250413626) (lf 106115557187757) (lf 106115557187757)) (lf 1531274456545656852)) (node (node (lf 46730922074131) (lf 132507057660081) (lf 46730922074131) (lf 46730922074131)) (node (lf 32438747488291) (lf 3457393) (lf 32438747488291) (lf 32438747488291)) (node (lf 97322144410151951708749891) (lf 138553498501216) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 12765570287955624935450)) (node (node (lf 88520954912905) (lf 16980517057) (lf 88520954912905) (lf 88520954912905)) (node (lf 62125695688745) (lf 16912523388) (lf 62125695688745) (lf 62125695688745)) (lf 1477224663142137864) (lf 140202699612375)) (node (node (lf 10805829787) (lf 3490079) (lf 10805829787) (lf 10805829787)) (node (lf 101167352037526) (lf 100065759117336) (lf 101167352037526) (lf 101167352037526)) (lf 5436465223) (lf 131407277777063))) (node (node (node (lf 368669) (lf 132507057823917) (lf 368669) (lf 368669)) (node (lf 56628540203047) (lf 3375445) (lf 56628540203047) (lf 56628540203047)) (node (lf 34638576148527) (lf 15705047146) (lf 34638576148527) (lf 34638576148527)) (lf 1540282755446358038)) (node (node (lf 117110136283283) (lf 136904768684216) (lf 117110136283283) (lf 117110136283283)) (node (lf 1417261) (lf 3187075) (lf 1417261) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 17047568490) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68725718605901)) (node (node (lf 50031738707987) (lf 3227907) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959857203) (lf 13422362631) (lf 3959857203) (lf 3959857203)) (lf 128107132035209) (lf 1585320401457250336)) (node (node (lf 106113677910173) (lf 3375401) (lf 106113677910173) (lf 106113677910173)) (node (lf 101717107974313) (lf 100066832859176) (lf 101717107974313) (lf 101717107974313)) (lf 14966972615) (lf 136904835915977))) (node (node (node (lf 1302663) (lf 13503516619794991923246) (lf 1302663) (lf 1302663)) (node (lf 8486322024707295297670) (lf 3277151) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200551866551) (lf 117661971955796) (lf 140200551866551) (lf 140200551866551)) (lf 119311441764505)) (node (node (lf 84022336846697872777953286) (lf 208915598639164) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686309) (lf 10201636888) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 139103053766869)) (node (node (lf 4093878299) (lf 3244301) (lf 4093878299) (lf 4093878299)) (node (lf 33538930286613) (lf 16107044871) (lf 33538930286613) (lf 33538930286613)) (lf 120410282221763) (lf 6778806307)) (node (node (lf 6644080675) (lf 3391797) (lf 6644080675) (lf 6644080675)) (node (lf 136902151184553) (lf 102266661453876) (lf 136902151184553) (lf 136902151184553)) (lf 114912858317001) (lf 9150634525732254580904))))) (node (node (node (node (node (lf 286725) (lf 61030211084363) (lf 286725) (lf 286725)) (node (lf 87650737709102135901454371) (lf 3359031) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 9150449853405433495704) (lf 119858847760436) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 132505178579145)) (node (node (lf 1695919) (lf 132507192058063) (lf 1695919) (lf 1695919)) (node (lf 26940786663433) (lf 3473761) (lf 26940786663433) (lf 26940786663433)) (node (lf 9371810785588751483038) (lf 128657088397396) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 119311441666201)) (node (node (lf 100615985504407) (lf 2072797) (lf 100615985504407) (lf 100615985504407)) (node (lf 15906349229) (lf 12214255621) (lf 15906349229) (lf 15906349229)) (lf 56630687899719) (lf 139103322218709)) (node (node (lf 4093878293) (lf 3211535) (lf 4093878293) (lf 4093878293)) (node (lf 11363446580124630417428) (lf 16912539772) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314768067) (lf 7181459491))) (node (node (node (lf 73733) (lf 1941613) (lf 73733) (lf 73733)) (node (lf 88253503491431971867082756) (lf 3277119) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064504365) (lf 125356540198966) (lf 33539064504365) (lf 33539064504365)) (lf 6107586579)) (node (node (lf 3422740499) (lf 1657386792662171728) (lf 3422740499) (lf 3422740499)) (node (lf 128104984289445) (lf 3195245) (lf 128104984289445) (lf 128104984289445)) (node (lf 12953460897) (lf 126458467762266) (lf 12953460897) (lf 12953460897)) (lf 9150593986187843141784)) (node (node (lf 18143619751945) (lf 17114833121) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819243183) (lf 15301640197) (lf 12819243183) (lf 12819243183)) (lf 7896134315035445444742) (lf 52232909938767)) (node (node (lf 2214846491) (lf 3375385) (lf 2214846491) (lf 2214846491)) (node (lf 11437260579666835947558) (lf 15704662122) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14832738507) (lf 127558718357668))) (node (node (node (lf 1630343) (lf 68726792429613) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 3424585) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100906021045) (lf 131953878499386) (lf 139100906021045) (lf 139100906021045)) (lf 120960776315076)) (node (node (lf 46731190542357) (lf 203416228479026) (lf 46731190542357) (lf 46731190542357)) (node (lf 10994736881380184383522) (lf 3424627) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1613893) (lf 136354743648356) (lf 1613893) (lf 1613893)) (lf 14832853147)) (node (node (lf 7969714099905612644488) (lf 16175079617) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106114751783081) (lf 10201653272) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035271) (lf 8265145767599913156766)) (node (node (lf 12819095707) (lf 3293473) (lf 12819095707) (lf 12819095707)) (node (lf 31339772813337) (lf 117657945423896) (lf 31339772813337) (lf 31339772813337)) (lf 7449731147) (lf 1071984270166769830))) (node (node (node (lf 1679517) (lf 9298240007368015970476) (lf 1679517) (lf 1679517)) (node (lf 100616656707747) (lf 3539285) (lf 100616656707747) (lf 100616656707747)) (node (lf 1432179319744348190) (lf 116561655005256) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 122610110881943)) (node (node (lf 6641530511650192507012) (lf 2089195) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288703013) (lf 3441021) (lf 3288703013) (lf 3288703013)) (node (lf 125907840311491) (lf 17047683192) (lf 125907840311491) (lf 125907840311491)) (lf 68725987057741)) (node (node (lf 102814874558611) (lf 3416479) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691405331) (lf 14362402902) (lf 3691405331) (lf 3691405331)) (lf 8560262142083443769480) (lf 15101321377)) (node (node (lf 123705863938201) (lf 3162411) (lf 123705863938201) (lf 123705863938201)) (node (lf 136902151184567) (lf 117659019165736) (lf 136902151184567) (lf 136902151184567)) (lf 53331750412365) (lf 132506789388457)))) (node (node (node (node (lf 9518817198302440767492) (lf 61030076801099) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 93469629776035) (lf 3506487) (lf 93469629776035) (lf 93469629776035)) (node (lf 33539064487979) (lf 128654940913716) (lf 33539064487979) (lf 33539064487979)) (lf 8855378520966094717072)) (node (node (lf 401425) (lf 140203773485287) (lf 401425) (lf 401425)) (node (lf 10920724719606218145828) (lf 3391845) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115691421857) (lf 17047388244) (lf 106115691421857) (lf 106115691421857)) (lf 123709622493337)) (node (node (lf 118208171532435) (lf 16980353213) (lf 118208171532435) (lf 118208171532435)) (node (lf 3288719399) (lf 1572869) (lf 3288719399) (lf 3288719399)) (lf 98531217785703672605851654) (lf 9298167940976811344076)) (node (node (lf 10805813403) (lf 3326223) (lf 10805813403) (lf 10805813403)) (node (lf 103915996881045) (lf 12080021521) (lf 103915996881045) (lf 103915996881045)) (lf 1679437) (lf 55531981545509))) (node (node (node (lf 1122437) (lf 62129722712109) (lf 1122437) (lf 1122437)) (node (lf 95119098552483) (lf 3547567) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570860061) (lf 136351656640566) (lf 68723570860061) (lf 68723570860061)) (lf 51132995624981)) (node (node (lf 82814444134824463330082835) (lf 16175194349) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8560118005452542083208) (lf 3244399) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5033730115) (lf 138553095848026) (lf 5033730115) (lf 5033730115)) (lf 52233044189259)) (node (node (lf 10330428900450345582600) (lf 17114800321) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16040452267) (lf 15704342533) (lf 16040452267) (lf 16040452267)) (lf 1646665) (lf 123710025195727)) (node (node (lf 2080595991) (lf 3490073) (lf 2080595991) (lf 2080595991)) (node (lf 11437260579116744491030) (lf 16644186232) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906513101) (lf 61029808365639))) (node (node (node (lf 79791760533807327459983364) (lf 132507057873101) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56627600613411) (lf 3162443) (lf 56627600613411) (lf 56627600613411)) (node (lf 139101174472877) (lf 13423345736) (lf 139101174472877) (lf 139101174472877)) (lf 990910679573102740)) (node (node (lf 83418980732527781374738436) (lf 25233924152) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 129204227498147) (lf 3375481) (lf 129204227498147) (lf 129204227498147)) (node (lf 55531042021443) (lf 131956831289446) (lf 55531042021443) (lf 55531042021443)) (lf 53332555817045)) (node (node (lf 7969822190145161560200) (lf 1144052859925168320) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132503030833321) (lf 12080701492) (lf 132503030833321) (lf 132503030833321)) (lf 119311039013061) (lf 1843297)) (node (node (lf 8191210140627843104918) (lf 3457315) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279136281) (lf 126454038577176) (lf 66524279136281) (lf 66524279136281)) (lf 14027448523) (lf 132506789404901))) (node (node (node (lf 385055) (lf 62129856929871) (lf 385055) (lf 385055)) (node (lf 127005875314855) (lf 3473751) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691372719) (lf 125357748158536) (lf 106115691372719) (lf 106115691372719)) (lf 122060287959190)) (node (node (lf 30238247673875) (lf 1925307) (lf 30238247673875) (lf 30238247673875)) (node (lf 7315234853) (lf 3383707) (lf 7315234853) (lf 7315234853)) (lf 125908377215173) (lf 105180088500219139439820828)) (node (node (lf 837756402579759250) (lf 3547567) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538930286643) (lf 15033491552) (lf 33538930286643) (lf 33538930286643)) (lf 58829979639883) (lf 15101304993)) (node (node (lf 8264866511433774596240) (lf 3457325) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115288703145) (lf 126455112319016) (lf 106115288703145) (lf 106115288703145)) (lf 53331750395977) (lf 136905372803273)))) (node (node (node (node (lf 1204359) (lf 13355938164705535475754) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 3391803) (lf 55528088969251) (lf 55528088969251)) (node (lf 11584834534455804051482) (lf 17047126068) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5839167571)) (node (node (lf 1450129) (lf 140203773452463) (lf 1450129) (lf 1450129)) (node (lf 10920724719606218129416) (lf 3359079) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12953575585) (lf 126458199326806) (lf 12953575585) (lf 12953575585)) (lf 136904298930377)) (node (node (lf 7895918115861830975622) (lf 17114718431) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243499) (lf 14227767301) (lf 4228243499) (lf 4228243499)) (lf 127007083520195) (lf 9298154428528259072156)) (node (node (lf 10805813397) (lf 3195157) (lf 10805813397) (lf 10805813397)) (node (lf 101167217803412) (lf 1572881) (lf 101167217803412) (lf 101167217803412)) (lf 5436448837) (lf 1603336999258325028))) (node (node (node (lf 1105927) (lf 68726792478797) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 3227973) (lf 125905692565667) (lf 125905692565667)) (node (lf 11658900734477227884572) (lf 109963645616186) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 1531274456545771540)) (node (node (lf 84672462880915) (lf 16175177961) (lf 84672462880915) (lf 84672462880915)) (node (lf 25841543503907) (lf 3375473) (lf 25841543503907) (lf 25841543503907)) (node (lf 5570617411) (lf 128657893703776) (lf 5570617411) (lf 5570617411)) (lf 12765570287955625001034)) (node (node (lf 88520954929289) (lf 16980582641) (lf 88520954929289) (lf 88520954929289)) (node (lf 8781505959783715651750) (lf 16643981317) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101424440460528091144) (lf 140202833862871)) (node (node (lf 6375596055) (lf 3244315) (lf 6375596055) (lf 6375596055)) (node (lf 105015642742935) (lf 2080913) (lf 105015642742935) (lf 105015642742935)) (lf 8707854109071898132676) (lf 1612345298024710182))) (node (node (node (lf 7379382255801213173892) (lf 130307900350637) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 30239724199971) (lf 3211601) (lf 30239724199971) (lf 30239724199971)) (node (lf 9298023808194401632412) (lf 15033958496) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 52232641372183)) (node (node (lf 117108257235091) (lf 16712016057) (lf 117108257235091) (lf 117108257235091)) (node (lf 1053944579064430763) (lf 3473785) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 55531042086981) (lf 131957099724906) (lf 55531042086981) (lf 55531042086981)) (lf 51133398294605)) (node (node (lf 32437673615379) (lf 3187075) (lf 32437673615379) (lf 32437673615379)) (node (lf 8855234388183685070992) (lf 12483354682) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119310502109321) (lf 53332555735073)) (node (node (lf 53328528777241) (lf 3162407) (lf 53328528777241) (lf 53328528777241)) (node (lf 66524279021593) (lf 138548666662936) (lf 66524279021593) (lf 66524279021593)) (lf 13893198023) (lf 136905372803303))) (node (node (node (lf 1302673) (lf 61030076833871) (lf 1302673) (lf 1302673)) (node (lf 127005875364007) (lf 3195229) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200686117023) (lf 136352864600136) (lf 140200686117023) (lf 140200686117023)) (lf 123709622509781)) (node (node (lf 47832447000599) (lf 68726792364093) (lf 47832447000599) (lf 47832447000599)) (node (lf 11611234469) (lf 1187845) (lf 11611234469) (lf 11611234469)) (lf 8412670170696942895236) (lf 139103322218715)) (node (node (lf 1286173) (lf 3227913) (lf 1286173) (lf 1286173)) (node (lf 33538661834773) (lf 15436144742) (lf 33538661834773) (lf 33538661834773)) (lf 113813212455107) (lf 6913040483)) (node (node (lf 2617548835) (lf 3309873) (lf 2617548835) (lf 2617548835)) (node (lf 136901614280873) (lf 138549740404776) (lf 136901614280873) (lf 136901614280873)) (lf 101553310987325458780586000) (lf 9150666052579048063176)))) (node (node (node (node (lf 1597587) (lf 16040960235) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 3277117) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325099) (lf 116560447045686) (lf 12819325099) (lf 12819325099)) (lf 6107619411)) (node (node (lf 1812111379) (lf 9372026984762097385646) (lf 1812111379) (lf 1812111379)) (node (lf 128104447402149) (lf 3359083) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953559217) (lf 138552827412566) (lf 12953559217) (lf 12953559217)) (lf 9150593986187843240136)) (node (node (lf 1253401) (lf 17114718399) (lf 1253401) (lf 1253401)) (node (lf 7449600047) (lf 14630469637) (lf 7449600047) (lf 7449600047)) (lf 118211393151171) (lf 53332690034767)) (node (node (lf 14832345237) (lf 3211543) (lf 14832345237) (lf 14832345237)) (node (lf 31339772796951) (lf 14630920282) (lf 31339772796951) (lf 31339772796951)) (lf 7315497029) (lf 128108474179749))) (node (node (node (lf 581639) (lf 62129722662957) (lf 581639) (lf 581639)) (node (lf 125906229469349) (lf 3227975) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557187741) (lf 123157785346106) (lf 106115557187741) (lf 106115557187741)) (lf 121510599237829)) (node (node (lf 29139004465171) (lf 8892402629997261095088) (lf 29139004465171) (lf 29139004465171)) (node (lf 58827831894059) (lf 3482023) (lf 58827831894059) (lf 58827831894059)) (node (lf 13356277955) (lf 17047486560) (lf 13356277955) (lf 13356277955)) (lf 12765561280206010400794)) (node (node (lf 119307817394325) (lf 16980385985) (lf 119307817394325) (lf 119307817394325)) (node (lf 62125695672361) (lf 2080773) (lf 62125695672361) (lf 62125695672361)) (lf 114912455614661) (lf 122610245099679)) (node (node (lf 10805829783) (lf 3178785) (lf 10805829783) (lf 10805829783)) (node (lf 855785096552431766) (lf 102264782405656) (lf 855785096552431766) (lf 855785096552431766)) (lf 6376005711) (lf 128108608413863))) (node (node (node (lf 630813) (lf 139104127590605) (lf 630813) (lf 630813)) (node (lf 88858040197222780681601030) (lf 3391829) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576148511) (lf 16107700336) (lf 34638576148511) (lf 34638576148511)) (lf 1540278906820018198)) (node (node (lf 99516339658901) (lf 2089213) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288703019) (lf 3219847) (lf 3288703019) (lf 3288703019)) (node (lf 112713432342723) (lf 136355548954736) (lf 112713432342723) (lf 112713432342723)) (lf 68725718605853)) (node (node (lf 10404224882845128286226) (lf 3260675) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3557187619) (lf 13422878792) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443769540) (lf 1585320401323032608)) (node (node (lf 106113677910169) (lf 3424553) (lf 106113677910169) (lf 106113677910169)) (node (lf 101717107974297) (lf 102265856147496) (lf 101717107974297) (lf 101717107974297)) (lf 16040714439) (lf 136904835915945))) (node (node (node (lf 1433735) (lf 132507192090855) (lf 1433735) (lf 1433735)) (node (lf 1384489) (lf 3318163) (lf 1384489) (lf 1384489)) (node (lf 140200551833775) (lf 119860995244116) (lf 140200551833775) (lf 140200551833775)) (lf 123709622509769)) (node (node (lf 84023517438318590189256710) (lf 1711436585126035516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685025453) (lf 11274616837) (lf 12685025453) (lf 12685025453)) (lf 47833655337027) (lf 121510733455517)) (node (node (lf 6241361947) (lf 3260685) (lf 6241361947) (lf 6241361947)) (node (lf 31339638464533) (lf 16107233392) (lf 31339638464533) (lf 31339638464533)) (lf 129206375243971) (lf 7181492323)) (node (node (lf 2886000675) (lf 3424565) (lf 2886000675) (lf 2886000675)) (node (lf 136902151184537) (lf 12886376500) (lf 136902151184537) (lf 136902151184537)) (lf 132505178595533) (lf 9150666052579047833768))))) (node (node (node (node (node (lf 286739) (lf 59930565173323) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 3408183) (lf 11208532131) (lf 11208532131)) (node (lf 1531963) (lf 123157382692916) (lf 1531963) (lf 1531963)) (lf 132506252353741)) (node (node (lf 927837191354318982) (lf 132507192058031) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 31339370061861) (lf 3490145) (lf 31339370061861) (lf 31339370061861)) (node (lf 9371806279240076607646) (lf 131955623329876) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 136903762043033)) (node (node (lf 118208171548823) (lf 16980484317) (lf 118208171548823) (lf 118208171548823)) (node (lf 8707709976289488486564) (lf 12214902838) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687883331) (lf 123709890928797)) (node (node (lf 6241361941) (lf 3244303) (lf 6241361941) (lf 6241361941)) (node (lf 11363464594523139899412) (lf 2080775) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 981897982156300482) (lf 1876069))) (node (node (node (lf 172037) (lf 62129722712165) (lf 172037) (lf 172037)) (node (lf 88255274378863047984037892) (lf 3309887) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064504349) (lf 126456051843126) (lf 33539064504349) (lf 33539064504349)) (lf 102157552558725185994768402)) (node (node (lf 5570224147) (lf 1657386792662171696) (lf 5570224147) (lf 5570224147)) (node (lf 6789194545579406164104) (lf 3309933) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7121298999747529801888) (lf 128657491050586) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9150593986187708924056)) (node (node (lf 10330428900450345598996) (lf 17114833089) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040468655) (lf 15301910628) (lf 16040468655) (lf 16040468655)) (lf 8486430125394151096454) (lf 52232909938719)) (node (node (lf 2214846487) (lf 3408153) (lf 2214846487) (lf 2214846487)) (node (lf 11437260579666835947542) (lf 16107044881) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15906480331) (lf 129757741613220))) (node (node (node (lf 1122313) (lf 110016382146554406048989228) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855876) (lf 3457353) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557138605) (lf 136351925076026) (lf 106115557138605) (lf 106115557138605)) (lf 120960776315028)) (node (node (lf 46732801155093) (lf 2039929) (lf 46732801155093) (lf 46732801155093)) (node (lf 96218878664867) (lf 3473779) (lf 96218878664867) (lf 96218878664867)) (node (lf 46734143692867) (lf 138553766936676) (lf 46734143692867) (lf 46734143692867)) (lf 14967070875)) (node (node (lf 7969822190145161576596) (lf 1144052860462170336) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132503030849705) (lf 11274616839) (lf 132503030849705) (lf 132503030849705)) (lf 128107668906183) (lf 9371954918371161194654)) (node (node (lf 12819095703) (lf 3326241) (lf 12819095703) (lf 12819095703)) (node (lf 66524279136309) (lf 119856968712216) (lf 66524279136309) (lf 66524279136309)) (lf 6375989319) (lf 127558852591782))) (node (node (node (lf 1679533) (lf 9298240007367613317292) (lf 1679533) (lf 1679533)) (node (lf 127004935774371) (lf 3359063) (lf 127004935774371) (lf 127004935774371)) (node (lf 106115691405495) (lf 117661166649416) (lf 106115691405495) (lf 106115691405495)) (lf 119311441649815)) (node (node (lf 7822122132367603810436) (lf 2089179) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094042157) (lf 3473789) (lf 4094042157) (lf 4094042157)) (node (lf 125908377182403) (lf 17047715964) (lf 125908377182403) (lf 125908377182403)) (lf 68725987057693)) (node (node (lf 120407060603027) (lf 3449251) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840803) (lf 14630469639) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443753096) (lf 123709890961617)) (node (node (lf 123708011454621) (lf 3195179) (lf 123708011454621) (lf 123708011454621)) (node (lf 101717107875993) (lf 119858042454056) (lf 101717107875993) (lf 101717107875993)) (lf 53331750412361) (lf 136904835899593)))) (node (node (node (node (lf 1204357) (lf 61030076801067) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 3522871) (lf 1351717) (lf 1351717)) (node (lf 33539064487963) (lf 131953475846196) (lf 33539064487963) (lf 33539064487963)) (lf 8855446076609906966672)) (node (node (lf 663569) (lf 131407411994831) (lf 663569) (lf 663569)) (node (lf 10920688686960707141640) (lf 3424613) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12953575613) (lf 119861129461846) (lf 12953575613) (lf 12953575613)) (lf 136903762026697)) (node (node (lf 118209782145171) (lf 2089199) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228259887) (lf 1572997) (lf 4228259887) (lf 4228259887)) (lf 98531217821735768159698950) (lf 8265136760400524181660)) (node (node (lf 10537361557) (lf 3358995) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163456660) (lf 12080783412) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448843) (lf 59930162274341))) (node (node (node (lf 1220741) (lf 68726792478821) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 3490115) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570810925) (lf 138550679928886) (lf 68723570810925) (lf 68723570810925)) (lf 46734814781461)) (node (node (lf 10134659219) (lf 132507192107217) (lf 10134659219) (lf 10134659219)) (node (lf 8560118009301034123400) (lf 3285391) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5570601027) (lf 17047437402) (lf 5570601027) (lf 5570601027)) (lf 51133398278219)) (node (node (lf 88520954929301) (lf 17114734817) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819226791) (lf 15704563818) (lf 12819226791) (lf 12819226791)) (lf 44535120453701) (lf 140202833862875)) (node (node (lf 4228112411) (lf 3522841) (lf 4228112411) (lf 4228112411)) (node (lf 105015777091751) (lf 16912449553) (lf 105015777091751) (lf 105015777091751)) (lf 14832738501) (lf 1612349146651181126))) (node (node (node (lf 79791760605864921497911300) (lf 132507057873069) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 3195211) (lf 30239724216359) (lf 30239724216359)) (node (lf 139101174472861) (lf 14228652116) (lf 139101174472861) (lf 139101174472861)) (lf 1761367)) (node (node (lf 83418980840616371454885892) (lf 25233924152) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 129204361715875) (lf 3408249) (lf 129204361715875) (lf 129204361715875)) (node (lf 46734412161093) (lf 136354877866086) (lf 46734412161093) (lf 46734412161093)) (lf 53332555817037)) (node (node (lf 1269787) (lf 1144050660901912768) (lf 1269787) (lf 1269787)) (node (lf 132504104607917) (lf 12214255623) (lf 132504104607917) (lf 132504104607917)) (lf 128107132035269) (lf 53332690051153)) (node (node (lf 1318945) (lf 3178789) (lf 1318945) (lf 1318945)) (node (lf 31339638497305) (lf 128653061865496) (lf 31339638497305) (lf 31339638497305)) (lf 14027448519) (lf 136904835916005))) (node (node (node (lf 647199) (lf 62129856929839) (lf 647199) (lf 647199)) (node (lf 100617059360931) (lf 3490135) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115691372703) (lf 126457259802696) (lf 106115691372703) (lf 106115691372703)) (lf 118761685827734)) (node (node (lf 47830433718291) (lf 1794235) (lf 47830433718291) (lf 47830433718291)) (node (lf 7315365933) (lf 57349) (lf 7315365933) (lf 7315365933)) (lf 125908377247941) (lf 105181121517887267174711324)) (node (node (lf 981871590655615122) (lf 3383707) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339638579237) (lf 15301640199) (lf 31339638579237) (lf 31339638579237)) (lf 58829979607107) (lf 15101272273)) (node (node (lf 8265006124671624773776) (lf 3457327) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115288703129) (lf 128654135607336) (lf 106115288703129) (lf 106115288703129)) (lf 62127843418185) (lf 136905372803241)))) (node (node (node (node (lf 1335431) (lf 13355938164705535279146) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 3440955) (lf 29140078338083) (lf 29140078338083)) (node (lf 11584825526706189451290) (lf 102266795671606) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6107603027)) (node (node (lf 1712273) (lf 9372026984762366017742) (lf 1712273) (lf 1712273)) (node (lf 97318121824421) (lf 3408231) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557171377) (lf 128657222615126) (lf 106115557171377) (lf 106115557171377)) (lf 123709622395033)) (node (node (lf 7896026202252887867526) (lf 17114718399) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7449468971) (lf 14228168788) (lf 7449468971) (lf 7449468971)) (lf 118211393167559) (lf 9298167940976408625308)) (node (node (lf 12684894365) (lf 3227925) (lf 12684894365) (lf 12684894365)) (node (lf 103366241058964) (lf 1573009) (lf 103366241058964) (lf 103366241058964)) (lf 6241787981) (lf 1603340847750348836))) (node (node (node (lf 73735) (lf 68726792478765) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 3342661) (lf 125906229436579) (lf 125906229436579)) (node (lf 11658900734476825231388) (lf 116560715481146) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 1531270608053633044)) (node (node (lf 1220629) (lf 16175177937) (lf 1220629) (lf 1220629)) (node (lf 58827026571307) (lf 3408241) (lf 58827026571307) (lf 58827026571307)) (node (lf 6644359235) (lf 131956428636256) (lf 6644359235) (lf 6644359235)) (lf 104575551798932480008470554)) (node (node (lf 119307817394327) (lf 16980582625) (lf 119307817394327) (lf 119307817394327)) (node (lf 1450033) (lf 16644087928) (lf 1450033) (lf 1450033)) (lf 1477220814650114056) (lf 123710025162911)) (node (node (lf 6375858207) (lf 3277083) (lf 6375858207) (lf 6375858207)) (node (lf 104465954168998) (lf 92369177608216) (lf 104465954168998) (lf 104465954168998)) (lf 1695823) (lf 1612349146650951718))) (node (node (node (lf 7379454313395251101828) (lf 139104396091621) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628003266595) (lf 3342673) (lf 56628003266595) (lf 56628003266595)) (node (lf 9298010295745849426076) (lf 15302393956) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1540282755446358086)) (node (node (lf 99516339626131) (lf 16711884985) (lf 99516339626131) (lf 99516339626131)) (node (lf 1053944578930204834) (lf 3506553) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 97926090784102505085681668) (lf 136355146301546) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 68725718605909)) (node (node (lf 50029859659795) (lf 3195139) (lf 50029859659795) (lf 50029859659795)) (node (lf 8855301943827497320592) (lf 1572871) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128106595131529) (lf 1585320401457348688)) (node (node (lf 10625473221738958618640) (lf 3227943) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11511025036863824265240) (lf 17046896664) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 14966972619) (lf 132506789404873))) (node (node (node (lf 1433745) (lf 61030076833839) (lf 1433745) (lf 1433745)) (node (lf 6715398561535624495238) (lf 3277149) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 105015911309487) (lf 138551887888456) (lf 105015911309487) (lf 105015911309487)) (lf 119311441764553)) (node (node (lf 47832446984211) (lf 208915598770268) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992683) (lf 1089553) (lf 12684992683) (lf 12684992683)) (lf 8412670172895966150788) (lf 123709890977949)) (node (node (lf 2214830107) (lf 3178765) (lf 2214830107) (lf 2214830107)) (node (lf 29140480991253) (lf 15704342535) (lf 29140480991253) (lf 29140480991253)) (lf 120410416455883) (lf 7181475939)) (node (node (lf 2885984291) (lf 3326257) (lf 2885984291) (lf 2885984291)) (node (lf 136901614280857) (lf 17047027752) (lf 136901614280857) (lf 136901614280857)) (lf 101553901283135817486237712) (lf 9150666052579048063144)))) (node (node (node (node (lf 1597603) (lf 15906726059) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 3309885) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325083) (lf 117659958689846) (lf 12819325083) (lf 12819325083)) (lf 5839151171)) (node (node (lf 3422724115) (lf 1974385) (lf 3422724115) (lf 3422724115)) (node (lf 128104984289447) (lf 3391851) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953559201) (lf 17047404630) (lf 12953559201) (lf 12953559201)) (lf 8265118743802991411352)) (node (node (lf 18143619768341) (lf 17114587327) (lf 18143619768341) (lf 18143619768341)) (node (lf 91277957943850287122169894) (lf 14630821978) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127007486173379) (lf 53332690034719)) (node (node (lf 14832607389) (lf 3227927) (lf 14832607389) (lf 14832607389)) (node (lf 34638441930791) (lf 15033171985) (lf 34638441930791) (lf 34638441930791)) (lf 7315628109) (lf 130307497435301))) (node (node (node (lf 1122439) (lf 68727060930637) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 3342663) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472891) (lf 125356808634426) (lf 139101174472891) (lf 139101174472891)) (lf 121510599237781)) (node (node (lf 46731190509587) (lf 811091) (lf 46731190509587) (lf 46731190509587)) (node (lf 58827831861283) (lf 3506545) (lf 58827831861283) (lf 58827831861283)) (node (lf 13624713411) (lf 126459138850916) (lf 13624713411) (lf 13624713411)) (lf 12765570287405265141786)) (node (node (lf 119307280490633) (lf 16712081633) (lf 119307280490633) (lf 119307280490633)) (node (lf 11215841098488869093392) (lf 2080901) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 119310502125765) (lf 140202699579599)) (node (node (lf 12819112095) (lf 3211553) (lf 12819112095) (lf 12819112095)) (node (lf 104465886920854) (lf 12886147096) (lf 104465886920854) (lf 104465886920854)) (lf 7449747535) (lf 131407143297191))) (node (node (node (lf 630829) (lf 139104127590573) (lf 630829) (lf 630829)) (node (lf 88859811084653856798556166) (lf 3424597) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1432179320012849198) (lf 16644571256) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 1540282755446259734)) (node (node (lf 117108525703317) (lf 2072811) (lf 117108525703317) (lf 117108525703317)) (node (lf 3020251173) (lf 3375485) (lf 3020251173) (lf 3020251173)) (node (lf 117111478853827) (lf 138554572243056) (lf 117111478853827) (lf 117111478853827)) (lf 53332555767885)) (node (node (lf 10404368998033204142098) (lf 3293443) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3557187603) (lf 14227767303) (lf 3557187603) (lf 3557187603)) (lf 7969930299079227113608) (lf 15101321437)) (node (node (lf 123705863954585) (lf 3457321) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614297269) (lf 12886278184) (lf 136901614297269) (lf 136901614297269)) (lf 16040845519) (lf 128108608430249))) (node (node (node (lf 1695879) (lf 132507192090831) (lf 1695879) (lf 1695879)) (node (lf 26940786663461) (lf 3375457) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200551833759) (lf 123159530176596) (lf 140200551833759) (lf 140200551833759)) (lf 136904298930391)) (node (node (lf 87421443301523) (lf 1711436585126035516) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906250925) (lf 11275378728) (lf 15906250925) (lf 15906250925)) (lf 56629748359235) (lf 139103053766861)) (node (node (lf 2214830101) (lf 3293453) (lf 2214830101) (lf 2214830101)) (node (lf 33538661720085) (lf 16643981319) (lf 33538661720085) (lf 33538661720085)) (lf 120410416439491) (lf 6913024067)) (node (node (lf 3422871587) (lf 3473717) (lf 3422871587) (lf 3422871587)) (node (lf 136901614182553) (lf 109963242962996) (lf 136901614182553) (lf 136901614182553)) (lf 123709085573321) (lf 9150666052578913616040))))) (node (node (node (node (node (lf 548883) (lf 59930565173291) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 3424567) (lf 11476967587) (lf 11476967587)) (node (lf 34638710399019) (lf 125356405981236) (lf 34638710399019) (lf 34638710399019)) (lf 132506252353737)) (node (node (lf 139273) (lf 140203907735759) (lf 139273) (lf 139273)) (node (lf 26940786647049) (lf 3514795) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691421881) (lf 136353669906516) (lf 106115691421881) (lf 106115691421881)) (lf 123709622493385)) (node (node (lf 118209782161559) (lf 16980484317) (lf 118209782161559) (lf 118209782161559)) (node (lf 1433647) (lf 12482723845) (lf 1433647) (lf 1433647)) (lf 56630687948871) (lf 139103053717709)) (node (node (lf 6241624093) (lf 3260687) (lf 6241624093) (lf 6241624093)) (node (lf 11363464596172608667668) (lf 2080903) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053955576194228418) (lf 59930162520133))) (node (node (node (lf 303109) (lf 68727060930667) (lf 303109) (lf 303109)) (node (lf 88255274414894044026257412) (lf 3326271) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723570860085) (lf 128655075131446) (lf 68723570860085) (lf 68723570860085)) (lf 1744981)) (node (node (lf 3422773267) (lf 1657386792661942320) (lf 3422773267) (lf 3422773267)) (node (lf 8560118009301034123428) (lf 3342701) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1597507) (lf 131956025983066) (lf 1597507) (lf 1597507)) (lf 1794139)) (node (node (lf 10330428896601853558792) (lf 17114800369) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11745452199) (lf 15435874309) (lf 11745452199) (lf 11745452199)) (lf 8486466157489772093574) (lf 12913148743045081579550)) (node (node (lf 4228128799) (lf 3424537) (lf 4228128799) (lf 4228128799)) (node (lf 11437233557518980268054) (lf 16107315312) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027432133) (lf 1062977070777794724))) (node (node (node (lf 40134926082057) (lf 110016824868412175078228012) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 3490121) (lf 1368103) (lf 1368103)) (node (lf 106115557138589) (lf 138550948364346) (lf 106115557138589) (lf 106115557138589)) (lf 118761551593620)) (node (node (lf 46732801187861) (lf 3080313) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816082665643) (lf 3506547) (lf 102816082665643) (lf 102816082665643)) (node (lf 55530236715075) (lf 17047519332) (lf 55530236715075) (lf 55530236715075)) (lf 999920078253801626)) (node (node (lf 7969822186296669536392) (lf 1144052860462170304) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132504104607919) (lf 11275395112) (lf 132504104607919) (lf 132504104607919)) (lf 119310502125705) (lf 9371954918371161129118)) (node (node (lf 14966579351) (lf 3359011) (lf 14966579351) (lf 14966579351)) (node (lf 31339772715033) (lf 123155503644696) (lf 31339772715033) (lf 31339772715033)) (lf 7449731143) (lf 1071984270166769830))) (node (node (node (lf 918828892453732484) (lf 1957999) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 100617059377319) (lf 3408215) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115691405487) (lf 119860189937736) (lf 106115691405487) (lf 106115691405487)) (lf 122609976533143)) (node (node (lf 7822230220957683957892) (lf 2089147) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7315267629) (lf 3506557) (lf 7315267629) (lf 7315267629)) (lf 117111747322053) (lf 68725718556749)) (node (node (lf 102815008776339) (lf 3482023) (lf 102815008776339) (lf 102815008776339)) (node (lf 3959840787) (lf 14630838362) (lf 3959840787) (lf 3959840787)) (lf 1663051) (lf 15101305049)) (node (node (lf 123708011454617) (lf 3244331) (lf 123708011454617) (lf 123708011454617)) (node (lf 136901614297257) (lf 123156577386536) (lf 136901614297257) (lf 136901614297257)) (lf 62127843434569) (lf 136904835899561)))) (node (node (node (node (lf 1335429) (lf 58830516477995) (lf 1335429) (lf 1335429)) (node (lf 24741763391523) (lf 3211577) (lf 24741763391523) (lf 24741763391523)) (node (lf 33539064422427) (lf 136351522422836) (lf 33539064422427) (lf 33539064422427)) (lf 8855446076609906933904)) (node (node (lf 1187977) (lf 131407411994799) (lf 1187977) (lf 1187977)) (node (lf 10920724715757726105608) (lf 3457381) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12953575609) (lf 123159664394326) (lf 12953575609) (lf 12953575609)) (lf 119311307448473)) (node (node (lf 118209782210711) (lf 2089183) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449485359) (lf 13422362629) (lf 7449485359) (lf 7449485359)) (lf 113812943986883) (lf 9298167940976811344028)) (node (node (lf 12684861595) (lf 3391763) (lf 12684861595) (lf 12684861595)) (node (lf 103366442524836) (lf 12215001142) (lf 103366442524836) (lf 103366442524836)) (lf 5167996997) (lf 1603340847750594628))) (node (node (node (lf 1351813) (lf 59930565189709) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 3178821) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570810909) (lf 17047142454) (lf 68723570810909) (lf 68723570810909)) (lf 51132995510293)) (node (node (lf 10403094675) (lf 16175194345) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034107016) (lf 3309935) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 6644342851) (lf 125359358771296) (lf 6644342851) (lf 6644342851)) (lf 51133398278171)) (node (node (lf 84122774184073) (lf 17114734785) (lf 84122774184073) (lf 84122774184073)) (node (lf 16040452263) (lf 16107044869) (lf 16040452263) (lf 16040452263)) (lf 44535120453641) (lf 123710025195679)) (node (node (lf 6375596059) (lf 3162395) (lf 6375596059) (lf 6375596059)) (node (lf 105015777091735) (lf 16912621692) (lf 105015777091735) (lf 105015777091735)) (lf 15906480325) (lf 1612349146651181094))) (node (node (node (lf 110512261243017) (lf 139104127639781) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628003282983) (lf 3244363) (lf 56628003282983) (lf 56628003282983)) (node (lf 139100905971885) (lf 14362869846) (lf 139100905971885) (lf 139100905971885)) (lf 52232641470535)) (node (node (lf 86321931657363) (lf 25233924152) (lf 86321931657363) (lf 86321931657363)) (node (lf 837765199746654370) (lf 3424633) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 55530505183301) (lf 138553901154406) (lf 55530505183301) (lf 55530505183301)) (lf 68725987057755)) (node (node (lf 50029859676187) (lf 1135043461647171776) (lf 50029859676187) (lf 50029859676187)) (node (lf 132504104607913) (lf 12214919222) (lf 132504104607913) (lf 132504104607913)) (lf 114912455598217) (lf 53332690051105)) (node (node (lf 53328528793629) (lf 3227941) (lf 53328528793629) (lf 53328528793629)) (node (lf 66524279119913) (lf 131951596797976) (lf 66524279119913) (lf 66524279119913)) (lf 14966989007) (lf 128108608659657))) (node (node (node (lf 647215) (lf 62129856897103) (lf 647215) (lf 647215)) (node (lf 127005338427555) (lf 3359067) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200686117047) (lf 128656283091016) (lf 140200686117047) (lf 140200686117047)) (lf 999917878962077846)) (node (node (lf 30238650343447) (lf 1144052859522465978) (lf 30238650343447) (lf 30238650343447)) (node (lf 90673421238059478307651620) (lf 1105925) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7822338331541218279556) (lf 123709890978005)) (node (node (lf 981886983952629915) (lf 3178761) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 31339638579221) (lf 15301927012) (lf 31339638579221) (lf 31339638579221)) (lf 12175256455500821782594) (lf 15101272225)) (node (node (lf 8265006124671624741008) (lf 3178801) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 136902151184565) (lf 131952670539816) (lf 136902151184565) (lf 136902151184565)) (lf 62128917192781) (lf 132506789159081)))) (node (node (node (node (lf 1597575) (lf 13355929156955920744490) (lf 1597575) (lf 1597575)) (node (lf 55528357404707) (lf 3522875) (lf 55528357404707) (lf 55528357404707)) (node (lf 11584834533905444192282) (lf 12886392886) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 5704933443)) (node (node (lf 1204243) (lf 9372026984762366017710) (lf 1204243) (lf 1204243)) (node (lf 101716168335525) (lf 3424615) (lf 101716168335525) (lf 101716168335525)) (node (lf 12953559225) (lf 131955757547606) (lf 12953559225) (lf 12953559225)) (lf 136904298930329)) (node (node (lf 7896026205551489900678) (lf 17114587327) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228243495) (lf 14362001413) (lf 4228243495) (lf 4228243495)) (lf 127007486189767) (lf 1826911)) (node (node (lf 14832378013) (lf 3277077) (lf 14832378013) (lf 14832378013)) (node (lf 846777897163456660) (lf 14227767313) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315529805) (lf 130307766132933))) (node (node (node (lf 188423) (lf 68727060930661) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 3162439) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557187765) (lf 117660227125306) (lf 106115557187765) (lf 106115557187765)) (lf 12544200348022960848916)) (node (node (lf 29138736029715) (lf 16175177905) (lf 29138736029715) (lf 29138736029715)) (node (lf 58827831877675) (lf 3441009) (lf 58827831877675) (lf 58827831877675)) (node (lf 6644392003) (lf 136354475212896) (lf 6644392003) (lf 6644392003)) (lf 12765570287955625000986)) (node (node (lf 119307280507017) (lf 16980582593) (lf 119307280507017) (lf 119307280507017)) (node (lf 62125695688749) (lf 16912449541) (lf 62125695688749) (lf 62125695688749)) (lf 1477224663142154248) (lf 122610245099727)) (node (node (lf 86441664369572614550798358) (lf 3490077) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 104465954168982) (lf 98966247473176) (lf 104465954168982) (lf 104465954168982)) (lf 5436465227) (lf 131407277777095))) (node (node (node (lf 368645) (lf 132507057823949) (lf 368645) (lf 368645)) (node (lf 56628540137507) (lf 3342675) (lf 56628540137507) (lf 56628540137507)) (node (lf 1564735) (lf 15436611686) (lf 1564735) (lf 1564735)) (lf 12617996332616565440534)) (node (node (lf 117108525670547) (lf 136904835801273) (lf 117108525670547) (lf 117108525670547)) (node (lf 1053944579064422562) (lf 3539321) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 97926681079912863791333380) (lf 138554169589866) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 51133398294557)) (node (node (lf 50031738740763) (lf 3219847) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691421747) (lf 1572999) (lf 3691421747) (lf 3691421747)) (lf 128107668971721) (lf 1585320401457348640)) (node (node (lf 10625756950164884652048) (lf 3309863) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115288719541) (lf 98967321215016) (lf 106115288719541) (lf 106115288719541)) (lf 16040714443) (lf 132506789404841))) (node (node (node (lf 1695889) (lf 13503521126143666798638) (lf 1695889) (lf 1695889)) (node (lf 8486285992611741450374) (lf 3342685) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 105015911309471) (lf 17047289928) (lf 105015911309471) (lf 105015911309471)) (lf 136903762043093)) (node (node (lf 47832447049751) (lf 208915598770236) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906218155) (lf 10200743941) (lf 15906218155) (lf 15906218155)) (lf 8412670172896167501956) (lf 121510733455565)) (node (node (lf 1946378261) (lf 3195149) (lf 1946378261) (lf 1946378261)) (node (lf 33538930286629) (lf 15704580202) (lf 33538930286629) (lf 33538930286629)) (lf 129206509478091) (lf 6778806339)) (node (node (lf 3422855203) (lf 3375413) (lf 3422855203) (lf 3422855203)) (node (lf 106115288604825) (lf 100067638165556) (lf 106115288604825) (lf 106115288604825)) (lf 101553901350691461298487312) (lf 8855486620552901755048)))) (node (node (node (node (lf 873787397950718084) (lf 131407411765419) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 3162431) (lf 55528894308389) (lf 55528894308389)) (node (lf 855787295844155546) (lf 119858981978166) (lf 855787295844155546) (lf 855787295844155546)) (lf 5839151123)) (node (node (lf 5570207763) (lf 62129856946257) (lf 5570207763) (lf 5570207763)) (node (lf 128105521160359) (lf 3441003) (lf 128105521160359) (lf 128105521160359)) (node (lf 12953526449) (lf 123159932829786) (lf 12953526449) (lf 12953526449)) (lf 9150593986187843240088)) (node (node (lf 13745439023113) (lf 17114833145) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702699) (lf 15033171973) (lf 11879702699) (lf 11879702699)) (lf 127008023044291) (lf 53332690001999)) (node (node (lf 8117414157133615939732) (lf 3277079) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 30239992635415) (lf 15033573472) (lf 30239992635415) (lf 30239992635415)) (lf 14027432139) (lf 129757943210180))) (node (node (node (lf 1237127) (lf 68727060930605) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 3375433) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 103916399665325) (lf 126456320278586) (lf 103916399665325) (lf 103916399665325)) (lf 119311307415701)) (node (node (lf 46732801122323) (lf 811059) (lf 46732801122323) (lf 46732801122323)) (node (lf 10994520702001000833058) (lf 3359091) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 13624729795) (lf 128658162139236) (lf 13624729795) (lf 13624729795)) (lf 14967087323)) (node (node (lf 119309428007061) (lf 16712081601) (lf 119309428007061) (lf 119309428007061)) (node (lf 11216124826914795126800) (lf 1105937) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 128106595147973) (lf 140202699579551)) (node (node (lf 14966595743) (lf 3244321) (lf 14966595743) (lf 14966595743)) (node (lf 1515577) (lf 109961363914776) (lf 1515577) (lf 1515577)) (lf 5302214727) (lf 130857454854342))) (node (node (node (lf 9887797121271134814212) (lf 9298240007368016167116) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 88859811120685952352403462) (lf 3473749) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1432179320012849182) (lf 16913006716) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 12617996332616565440534)) (node (node (lf 117110136316053) (lf 2072795) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094009387) (lf 3391869) (lf 4094009387) (lf 4094009387)) (node (lf 125907571876035) (lf 17047617648) (lf 125907571876035) (lf 125907571876035)) (lf 68725987057749)) (node (node (lf 87421711769747) (lf 3326211) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959873587) (lf 14228185172) (lf 3959873587) (lf 3959873587)) (lf 8560226109437932765320) (lf 15101321433)) (node (node (lf 123708011454623) (lf 3506473) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288719529) (lf 109962437656616) (lf 106115288719529) (lf 106115288719529)) (lf 8781650092566125297862) (lf 136905372803301))) (node (node (node (lf 1433759) (lf 132507192090799) (lf 1433759) (lf 1433759)) (node (lf 22542605918217) (lf 3408225) (lf 22542605918217) (lf 22542605918217)) (node (lf 9371810785588751548590) (lf 125358553464916) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 123709622509721)) (node (node (lf 100615582834835) (lf 1711436585126035516) (lf 100615582834835) (lf 100615582834835)) (node (lf 12684992677) (lf 12080021509) (lf 12684992677) (lf 12684992677)) (lf 47834058006599) (lf 139103053766813)) (node (node (lf 4093911069) (lf 3326221) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608782372) (lf 16644104312) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206509461699) (lf 6913024035)) (node (node (lf 6644097059) (lf 3506485) (lf 6644097059) (lf 6644097059)) (node (lf 7084382990303170461848) (lf 116560312827956) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 132505178595529) (lf 1925227))))))
set_option maxRecDepth 524288 in
private def p2477166 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f743df4e9392ea017a748c3c511953a3e4928bb29d1b23e4745cdc711953a2667b8ace9d0f184c742c0c50c653a0e268878e9d031344727878e9cff24c45ca4d9b87a2232a689cd9b0f1d254e4a98d129cfb140c32a4e7b95aa367c3194e79818a0e02547c78f151e18c273bc2b7057a1adc359815102b215b42b48d0e9a33041c68c4a4b95b2292a73ac4bd0b4213d2739c20507620e4a738c3df1cdf09ac156444b889a112a736c5ab0b4e1e7a735c88504de1f02734c3df076938de2908e369ccf16b42774e658a3e398c3df8671110a220c08780849cc7007428f87bf0f8a221413a4e618b5a13d272fc3cd1cbb011c0954e5b993a19dc64546fd8dfe1bf272cc3f703ce052272bc4490721395628b87be9ca719e43364e518faa1f02727cd37118d39361168e4b84c20aaa724c2630771391e52d8dd49c8b18d452dca5b12c6390e56688c69c83379c4634e3f957629124b3c535148a259c71ecad3118d38ee3988e398a2a19ba71bc8830f7d38d6411879e9c671c643ab4e3189d6192a715cd931599384e24e83909bf7091c3e04de3848e0ee26edc96d14ca19526e1c68511b136be3f287d913b9369e4fe83829af32bac5444a6995a229a26aecd1d0ca935665758a6493bb3564593473981d23574599873901e62c0c6fd89dc9ab3384c5914d17930e2ab45114af384761f8c3d049dd8e7203cc5818d5d166603a45858b3b119611bc013802315a6259c4ee83b7077a0f7c1238dda94e7345c53949f98ef626ae28187ac8e7303a46ae8b330e7226ac5818b0b07a2369c4fc8d79160e380c23283df077a2bec1238dae9357357459983d11333009c01283571b451ce639c8b03161603a46f1496993322b644dd4739962e2c2c6ac8b0b1aba2ccc1e58aff01d22bcc57780250046232c5668ad315aa258c4b3896914b629144d5812b039a2cec498892f163e2cbc6e58b131c322c3c33a8d610a2a19ac28c89170e721cfc5938b1b010a38ac6e18afb08420fac717c3430949386601480231c31372e01480251b9538b621b838e9c5709446d7498b87d60d3c252496180e225844c54e29884e104a713c5f10eb1389630d87190d6d37c66f885389c47296c5708a7e9c4337dc5214e1f918218d270ec4bb0a49386e1ab83829c3317c429c4e1787ba23624f0c85700cd25ae147896b13c1276e56889da9c2b383447c4e138052009c6be4e1189d61e7a6f1cde315fd383e2378db29c1b33d44fd4e0b99ea2972704c7730f59381e3b987b29c0b37545894e0388ca0eda700c26b0f8137fe1df83b69bfb14643df4dfb87a22bfc5858de39bc636ca6fcc32d010937de4b28a8094c3298447c896915cd37d657089f89be71ca43354df194822a2e5708a8a9bdf2b546f6ca87135537ae27386429bd323246f3c965159d26be56c89ae9bcb1fc46c849b195b626c26f1c46f1675378641b8d509bbf13946eec5730981376e1478afa9bab00a40128dd49bb32b4c54c87ae9baf13b40334dd58c2618d26e9c3dd076d37464b389dc9b9f13843214dcd90ba019a6e5c6df0c71372610382d09b8f2b346e2cae115bd370e49288cb166e2b346e0c6cf12c62b7c47c4dbf8cee23626dec48d071d36ee13583b89ac700a40128d629b731f3446c49d9940625b44ec4db78cee19b26dac963152936ce1eb83b69b6319cc399866a9b5f009c0118d719ae20a3a4ecc9d9051d36b639d86709b57357c1bf4a0192d628026d4ca5b1b4f258c6d2cacd1195112e22580669b4723345668ae113f20e0a6d0c3d90771367e4b48a609b3b1e4c6cdc635151f2a3c55d8a5e9b330e0c6cbca61150e27fa6caca411b272b8452d4d9187e623626c7cd2513f936361f584371b1708ec1c74d89906e2c8a6c3c7ad1b0b35545654d83959e2b4455b4d818d9e23e26bfc5010f5935f63b987929af7291455d8ad293ab2b244ea4a1192da28426bcc3591aef009c01283829aeb14646b04d719ae227726b9cd5d1665291e4b48a469ae3259c6b7cad3119d35b628386550b921eb26b5c5190f8935a64c28a3b959228ea6b3c4eb0f49359630d87230a0e19526b1c6150c69358633a866c9abf233469acd3513f13576585892b1675356e1ee83b89ab32cec4928b369aaf0d64213837e9aab2bac5494d5389a21e4a6a8c7730f21353e276863f072a111c6a6c44500cd352e33b866a9a930c2415f4d4794962b645174d458f461e842d7885900cd350e3d187a10b5e13ba69cc5db1a71350644985db010934fe3ba8825102534f63ba882d102134ee56e8a9b95d62a6a69cc331010934de5458d3595c22b32699c0f701ea33f2698cbc7018a3012697ca0915332aec54c4d2d816a18ca695c20d0f4934a605a83829a4f2b4c3c78d2592ce2a3a691c0f30749348626886309a3f09441d14d1d94ca25b452c4d1b8f4a1e7c3f3823e9a1b002c1108d0c8dfb1bf40334d198d0619b268bcadb1379260e4c1897780be255e4ab89769a2b21a43d74d1392a2002a688c0bf018e343e0058d0d80be254456c89749a1723341d18d099596341e5758a029a0b29944b68acb118d340e3d98cb09a0314643344cff8afa130267ec25704b233ee005807112aa2b6c4c14cf9930601c267bc8f519eb25945714cf387ca0522678c1070cd933be13587c499db08b41c94ceb81be191a674c23b0f45339e60b83c517f5) (ReplayFast.packedGroup 6 0xfc08a4275808209d208cc03f023113be01884ee86ab024c1aa4245805e09120f6c09103d909e6020827884ef010413b44f5806213d2278c03109e113de01884f6848700bc1214241805e090211fc02f047d3e6e0488fd89f1f00b47f94ea18b423e3a73acf9d1f3529960188e7494071f9c46c47c781e6232c5658aeb140629941d483a5048e230475087c692a31dcc3be877f001608944a88ad9139940b60278148a05717e42ae50298a421f22550cabb1541409e14c855ea04b3a2c7595023809e052a810c239055d27ee56889faa03f08e43d04a9d95c22a7280ec4df0981406e27487a695bf232c56f8acca033186c63c5017909621340334981930201c280ac2f705a1404e29b853909521362808c6e5201f10bc47c500d86360c641d140c1818210bc1c0500b830a0e024bec05f14f625f2804c61b0ca9401e45e878ea00b390455b500390461e92800c82711ed3ffe3678c7a95732ae455d8a8294170d5c07983c3074e282c32e4ffd89f219a24aac95500153fee3678f2a92af0cf402f895713e13fe602f84d512f228ce5648a329fef0c3418583a29feb24c46454a3195b628c27edc20d1fb53fce057818d01cd3fc627c87c29fdf013c0a04fcf906e3f3a7f6c5bd11513fae27c87be9fd3013c34c81489fcf1b3c47a4fe581e62f0256fcae115be23da7f1c2570efe1eba7f0c6010ee1345e437887100e2345c2304fdf8fe223627eec5110cd13f6e12382a49fb306e40c581ea9faf36144634fd58d923caa7e2cfc50f593f4e2618fd18bc215727e7c42111ed2ace4958c8a9527228c5598a929f9b1fc477b4fcb8a3619a22bfc57f09813f264738c8a9f8f186c63d4fc5917a196a7e1c8a511ee3f066e28ab49f7f13a43cf49e180e226044b7486190b2278242fc85f00ca218251bcad9146d3ef63c887950eee13527ddc26b07692a5e5688a970f5d3ee613883bc9f6f145c3e24481838a07246a5447f890201fc23f4fb58a06231c770865c9ed32b8c54086e51ed223e27d9c4771a713ec620f88eb06560b427d7c7090e0e019a7d6c71f0eb23eae2dc86549f53125c24683b49f4f15243364fa58be221a441388a29f4723246c287b29f430e4c1c7819901c93e7e2368103076d3e7647288ed18913e6e65688e71871350e6a180310f452a3e30a8a8e95832b044614f9989a2319a7cbc22f0f4136563188d950a6937e60208df89a4318546904f9586b20d5c60a4f938cee19127c8c1c50ce13b963b9877519913aa67548ee51dbd260656c89809f1f12f42c34f8d91863b9432a4f8b805a00c43244f8980e203e44c38aad133d3e1e1ac837e9f0b11e41de4f8386ae348a7c0c82d11e93dfe41188f499ef091c3d94a8d8f1e33dc5464f6f9ede1eb27bec42111f93de641b8f789ef7382c3184a5d95a229727bcc4d11eef18c47baccf714b9258e4518963156925964b288f49ee72b4454649a795a2269a7b8c8c10c653dbe78c88f49edb14dc5718a4395a2290a7b5c6751a013da60bf87569ecf03641c84a0d945628327b2c8c512893d8e00d851f022219c27b0c773106e3a0a7afc83711e93d7626886389eb723945d94f5987ee12927abc6550f5a29ae54c8a6a9eab20dc7444f5384ca1f02522cad3008e2aec52285349cff39fc5d94f5189863d1a7a7cee1119d3d3655d8ab89e97140c7a4c5f10a613d1e4638e2b0c613d162818ef11e3e19527a1c23b1e831f443d14f3f904a3b1a79ec7d10f3d0e861d087b4930b26140384e899d12231a79dc5030cb53ce67958f379b8e231a79ac7cb0f3d3cce0748140959f2b3c7784f318796233a768ced117653cbe0388987155a27040ea4acf959e233a542ca8715093cae41388f49a7734ec409496392c63caa796cdc711fd3cae56f88f49e5320dc3c74f278c363b7a70ace1506fd25b6532896d15ba23e2792cf1f0ead3c8e21388f89e43108447c4f1f9ab229f278ec8c9106e3a2278dc7731d613c666aa8adc95672bac5594f1781be052a78ace8911913c4e3ab88f91e23371453f4f0f91b23c361f1894a9e170fa40a44f0990d21dec3d64f03816a3c0a783c0d907293c160838e528803100406f84029e07130c3234f01843e35426bccd7914053bfe411878e9ad335a40384efd9de23bee56788c69df314643ec86810ac53bde34088d89deb03141c14ef384a21eba778c5f10ea936d612888c30f5e36d45604a0795a2281a777cad1152d3bb608383e102913bae0628ee99cf62332773c1070291282e5368a8714153b965338ae1158137de4658e2b1db12b3e6fb8ace9abb357476c4ee387a62332770cd5915953b7e07986589dbb184c3184edb9c9e354a76cc6130c653b5e5d9892b17293b560e8875892eb017c2b78a4b12e93b4e72787909da324945ca4ecf919e34dc3c84ecd84e21f22765c2710f893b2654487909d8f1dd43c84ec59abe0e1a4b2cae312ca2a343c84ec38c261b7c3198e0b11f933d667a8a8c9d830f741c74ebf8be2228a75ec5f111513aee28187b29d731b243244eb7899e1e3a75ac61d12a53ace41688f69d6309443d94eaf8c2e18646874ead8eea20bc269878e9d5702d41c94ea986be230a753c8f708420e3a752c7751d4720943c7495595b625524c1c98300e13a8627c865a9d3f0b8c4544e9d81e6196a74dc35707493a665d9892f17293a5e06083809d2b)) (q (ReplayFast.packedGroup 6 0x32c4ad8996a10703a41db508182b2343a82ec3cd01da41747c3507f932a25e283ec3590da21b347498423070a3e1c04c83cd019541ee2f8853697370234044875894532e6c00b8013002a28a283cc4d7001628d2838c4b50b7218cc31880bf0a5a164c838507786b227b283ac9c9153639dc4094175834a02840ba815aa0e71dcc3bc906aa0e3135c5178a3712a61dfc2854969834a05440ac81d512d203e2837c1d520db257c4e0506b807616fc285800b147941a61ac8d931bea27b41c18f870eee1de406380bf0846254c74990678dba41962698630a0c7300c38c8c00a0c331f482fcc7b0e3231e282ec4231a1d416e30d8658a0b32f741e78bfaa0af415c1e483cf17ed415e5eb83c517b1415665d8c9d0e3232b2829c35f0745414665b86cf1951413e39e873f002d41362e785d90ac5412e2f785e9130541262a585511175411e07084470721411664e904381e61972820d04117b20f4c5dc504187960f245da503f87a6011c149503d99761b3c656503b90c2019c27687a4a0730cac197820aa06f09bc3e450358faa1efa819c5d90baa1302818c043007e19b2817cbcf17963e945df4ff38bb214a27f4ccb30d9e32925c3cb871fb333644168cc69f6f336466f8cd11e3721a44084b8799b22dfc6634b839dca20b43c74b7f8eea1e3a5b3cb6719a620b46604b7b97aa32ec5fa8c7716ef17c4023853696e7331c5fa8cd11e3630ba44dc7410bba1d1c03f81c711361edc3364745805e00b41c947418e8a02043a04b6f80fa01e43a44b6b89ce1572047c4dd0ab90156047805496cf209c41b8cbe96af2f140798c1e95932b245ab88f496c72d7c388864296bf191c0cd864296b704341db4b5791ee109c60286cf18052d4e06f8144969f28a43678aac963b006458e4b4b884e20dc5968b479c1a23da5a1c06302d52cfe02180410f912ce64f687b30ca319441d34ad1840e2b42596c21f1aad2c7606c8aef87260e4417f824095932b2447a4aeb8d1a2b863ec88d88b07160c2604adb8d1a2b663f288d895a30bcc11f4ac998761b3c61c4ac7843a354200fcb31003d2b1658c8ac895872c545634ac1961a2b1255fcb0515852aee59c8ac0955b2c8455f4aa3966a2aea543cb3d155929ee5968aa294e32c445434a6f960229ea536caf914e1295e5948a6e949b2c945364a2d95fa295a515cb09149928a658e8a2c810f2bd4515403d805600f2019caf1006502160108a2880ab00ac02a405180560142029c02b00a5012e043804a8093021c024404d810e0132025c0350095012601a8048809b00d40264017802e021200ac0150109004e0098084803f2dec00f4ac996c6007a563cb5f003d2b165ab801e95872d3c00f4ac19706007a55fcb6b003d2aee5bf801e955b2e1c00f4aa396ee007a543cb5b003d29ee5a5801e94e32d0c00f4a6f96e6007a536cb6f003d295e5a3801e949b2d4c00f4a2d96ce007a515cb3f003d01ee03d801e80f301e400f40438086007a020c041003d00f601e801e806700cc00f4a2995de007a03ec07d003d00fe01f801e80bf28a402f400b9452002a513ca29144d27d651489f4938b28a44e249a194522682038ca7b00e1257653d895c938729ec4e1497b955a25ea4afcaad12bd256e556895a92b32b244ac49cf9592273a4cecac913392656564899492e72b244b94a1f95b62a8a50bcadb1499279656d89e493272b6c4c94a1395b2287a4f1cad913c5274e56c89d2936f2b444db49ed95c22b024c4cae1131102ae57080aa93d72b8453849cb95c2284a4c7caeb131d261e575898692ff2bac4bf49c995d629ba4e3ca2b142d26b651589ac89732a1c25c41b7950e06da0c4ca87031126e65438a6c863b2aec18e42ef95760bba101cabb0405230e56388c2936f2b0c461498f957e230a4c6cac51185189652b8624897328b425c431d93da0c72177c9eb05dd080e4e58202931327241014987938e080a0dbc9b9036d06264db81888157263c055497f931a02aa038c98900e125ee4c3807080bf25fc02f497992f2017a4afc97b00bd002e4af800a92bb2574005495b92b6002a4acc95900151f1e1e587c69a9f00c46a74965906e2592732c0171cc9398e00b8e629a6700dc6994cfd807233f27d9c3d11dd53d8e00b8f6292a3009c4a84fa38ee63e8a4fcc86913f13e7e0218fb29def1f3c7db4e6787fa3fa2730c3e11f3d26661e289989a83010c6a040fb806e03ea19fc08b067d075604481d483af02240eb40cb804a032a066c02501990cf6045833c844f009c1134223804e088a114c02704510896013822481f300dc07c425d8072097212dc03904b5097e01c825e8a1300ec284450d80761432285c03b0a15135e01484d689ab00a426a44d9805213622f9c08d0be5012e011804a8093008c02445f7811a17da2fac08d0be90136011804c819300940644e1d8fca3bda6a4c3ef1c5918460218e1c8c1f00c4733460d8062398204ac0950c1d14a602185288a47010c29145278086149a292c0430a4913ce01884f280ab00f402a460b812a1842304c0950c110d4e04a860c86a3025430540e3805a038a072c02d01c9039e01680e68127024c1a941e981260d42048c09103d107be04881ee80a300f40284053807a014a16dc2db1a9107ae04881ea9a73010c69c4111807e0442089c03f0225045e01f8116822b) (ReplayFast.packedGroup 6 0x46963408d0094fb272453e51a3879a3a5c8548976a3431d6485c919f83a2260a8cec4f90981452e1ac84232295466e346913ea333237462c51978ba6161a8cac8490f3d464e36f8de8a3231b840638ed8a31f18e431a86dd21b146362f890eca317208c88251898cf20f8408390ab092605228bfc6d122fd461e66a8775198541b63ab8755034a07542f7906ca30b17c477881810eb1460e2ce86eca30317b441488a2a2ff054435b517d8ae21af28bdc0470a6945e613987c8a2ef130c876517584da0ed28b9c939194d45c60c680af01c545be2f888a3114e0b9c19e516d808e433629b90cd0a7141ee01d803520f62d62805c359201545ae3e78dfca0171094805516984220e0a8b3c84f0f493a5e1ac84251d2d45961e788cb1a6a43e27d6c3cf1f5943164c0904b137643128b1c42911ee0b84208516190862b1a8afc0e90cd52e365c68013002e00545375135823a1d5a87acdc51e453ffe36f8ffe9abf065c0a54533884e0d641c080b521ea2ec45c28b3b1e4623dc36486e31f2619143248c9d0d221a342618bd518ee02dc023913d0c3a13ec29990a912fa27a47c3821106b2104c208913500d606bc8a38f8c942b357c50a8de99d163c8a50ac42706b20e0405a90a91916439c66390f517622cec36486e31bd219244bc8a1509d6265420988cb18ee44d404d8ad50356068c0658ded008e04a286bc5370a06435c668515d8bca13fc29b48098362069c094474d836a1c7c67c44b98d922ec45c28b3b06b23e1c8548381042225f405a89e91f2619143248c9d0d221a342618bd518ee02dc023913d0c3a13ec25c8809082a14ce50a8a4314d214cc3a68654901306b489a44b986260b048a388090972230a259ce8b084e3c8c80888f70d921b8c6af84271916439c66383591bd228545d88b8516763e1c8548381042225e44be80b5132a27a432484c309d6232c63b8acd15a638fc8ae80cb227a011c29a84b5096627b28aec09b013e10544f68313228d456e375895f14e945660c291579abe0e028aac0151459454e00a8aa2a1eb0d6421390f493332664581515191962df287ad01115c62b744fd8a1121e941fe83f80caa29f2b9c5428756a16f1b8c85b514d8132187c32c514b84360e128a4c1db0281451e40382c08e7300940118739024d451627587a6a287041c0a3514193fe37b4093513f89d6190a89ecf87215244ee1088d0ea273187c0508658a26f1394321513586b242a41c0895f013626d40ae513391d233527d6cd5f21b5270e4e181b5034e1d5a4e1ced9018e3b7425791270c260d644e18313082a05744d989af133a25644dd80f90ef2075432d90710eb5270e2318a25138601c40ea8faca263133463b512f86b22b8c56e89fb136e2844209841104022034160805904360574896c0bf070944ae0638384a2531a1486151278c3202fc31951258b8e1952891c7d51bf944863bc877712a9443e30b861912a91d4e4ff8ded1b3e27f471f8d25018a011c268910f1cbe1d4c29c511fa12a147c6a1511d84120b3a88dc4ef0f4944663098c9c9d93263c7645117820e444a88ad11104e219c439b90f6a2271a0c28c866ca22309c429090f6a21f134431888bd1aa5443618783190515442e25789eca0d337d45458359043e18b483451098c3202fc77451078c62441626187a4a20713443ca51018eea325287fc8a511460ce482550fd8c2e1e044db50fb8c26196287cc359084a031c1c050f7802e004c02050f5870205dc20950f3808e0a42878c84921d543be42987a4a1db011c29c50eb8f961e82874c8390bde228a873c21f1abe3e1a53bc21f0f291bb602f8a770dd943963bf8cfaa1c71b4c83250e190f61efa86fc4bb0ce1437637086dd12ed436e1e790a986b242a2316c383117a18b43c950d98422086c7574d99818a366474250d78f9a1e8a86ac6170c32254a869c77912b143463118958a19f37d41c180b513d6191478186c9117a1ada866c4a90a193c0e5458df50f263c0c1c150cb8cf2430e083866aa1772fd463b8bb1170a2cec3c286270be2430c436898112c226ec5178a3d217543263c090c78c4227b285dcc770be22fd43c286270c9a143429b85312176011c26c86c900b643160ea875aa1870d641e788a711460cec19c8829130228bc7499013084a0a1c1bf50c195320d643bd89ed0c46188485f87af10ea26144ac82bd0422080a85fc24f049633ea85ec981145d42ee65d8c770be214c45bd84c30cf2190a85cc6cd216f17ac3aa50b5841a1e82859c3cf119542c63d1879f060208fa857ce6d0c1142b61f090ab820e0eda854c42304360dfa853ca37145d4296311862102ae33ea84bd0a50be2425c61450a598960f8c60c50a399a617c46374ddb9bb62b2a850c6350706130c10687a2a13f3c7c778509d8d9618ca84dc7df0f4142662ed8522a12f0f8c62d50958f9a1efa849c4eb18ed41f666f8cd109f22ec45c28b3b0c4e1efc3e2832f113216d42eb908f20fa025c07a8a8704e230ba83ec00b12a628f44c8850b1de21b44366907d04363a4a846c4b50b8e202c84681ab0d7942463bd8cd1096a186c5d88b8516761f2c3e78cdf18ee13fc77885f10da21b343ac81a5211a228c453882b0672260a846c783101621b4846508f89ca1302846c6bd130a05644ac508b8b9a1822844c339114d421e3ba89eca10b))) (q (q (ReplayFast.packedGroup 6 0xe8a40ccd5906b2186c4c786590caa237425a8cd90f061dec848907c88c72fd467183cf19be23245668df521b62b545428ad31ba233945c28b3b19760d6474b8463198e087c1c1880f0d921d5c3aa81d10246412c19c8292901f0f3c4648acd1bea0d6410f8383016a2a2c32484c311ba3a9466c446399762fd466f8ce3079e23245698e3f21761e145d9811b00a22b346fa8e9704be436c56a8a8519ca189c5d88b3b239a203c63b846302ae07440db875701e21b244cf8c9c88c72cec5d8862715a638fc56a8a85159a37d474b8785101e31dc85d8bb3170a2cf41ac84630d923ebc3aa85e10bd217bc02f8a5120ba327433a88190aba336428c90c119a1417656a8a850eaa17845658d5915a63d3456689eb0c3619544c786590d6613e425a855f212215c2231cb3b1762189c5698e3f15aa2a143c2880f18ee42ec5658d591e9a2b344f58df5170a0d6446e8cd92192267c64e861b0caa118c4c78659041a1e0c82e908d105243fa4cfc6750c85203e2f890b9008e25e4519901288c72b545428acb1ab22b4c7a68acd13d6186c32a898f0cb242443d1425f99c62fd41e78cdf11922b2c6838ad31c7e3d345668df5129a33945d88b8519760d6412f81b5101e439c1bf8381198e083405a90c5098613ac63b85f10a7214c485d828704fe1714453831b00e225ec512899f08c60e9c329809901f5431632489070f4942ee26184eb231a31da407cce3129a337c12f81b50e2e2fd41e788c9159a37d486d8ad5150a33945d88b85167632ec212880f1a522f5446f9055195a432c38d8c2f08b24312694c71719c62fd41e78cdf11922b4c71f8dd1159a37d45d88b85167632ec1ac8d29198e087c46f9055195a1c6c8498c770be240fc8768339099e468c67c50938cea3dac78190458ee63342694ccbb19c61c5c66f88df20aa32b438d86ed23a12066275867521de191c1068d288ddb2fd41e788c915aa2a145698e3f1e9a2b346fa8bb1170a2cec65d835921921bb2407c425036a2fd41e788c9159a37d486d8a8b0c4e2ec459d83590d92203c5ea8819198e087c8e783830d4e02d482a8d678cf2191240ccbd50d9206d45fa83cf11922b346fa8ad5150a2b4c71f8f4d19ca2ec45c28b3b19760d6446e8cd9239a1a9c38d90c920aa430433c913f2175203e5fa83cf11922b346fa90db15162b2c3138bb1170a2cec65d8359101e331c10f91cf07061b3435480b712f2263c3bb90d2901f32ec38b8bf5079e23245668df515aa2a145698e3f1e9a33945d88b8516760d6446e8cd9239a1a9c38d90c920aa1bb686090bb1ed6334212fcbf5079e232456a8a8515a637445668df5170a2cec65d835904be439c1c08cc7016a1bb477e8c7709d6203c5ea868f0c8d203e86d83cf1d2e1d5c3aa81d10246412c18b830d861a0a42376cbf5079e23245668df506b2097c1bf821121ce331c1c090db159635645698e3f1e9a27ac4e5862717622cec65d900b10321bb4366897912fa26544f480cb0c46026c4c784150d7a0c4c40782c08ddb189c5d88b3b23061bb42ca9045114520666fa8bf5079e402c1ac8381016a0dfc10690db19ca2ec45c28b3b1976046c05b88190d9a44f431090c9131e33643be84b5109e1e8466887cf16f52066364862717622cec37685990b2a1924876909284bf2fd41e788c9159a339465d83590812359c5ea825f1dfa31dc347837d198e240c89f437d9bea087c1c180b506fa433c656437d8df2191212fcd6717ea0f3c4648acd1bea436c5698dd11e9a2b2c3138ce517622e1459d8cbb23a647442038409084a2a741ac91d50d9a206486489790d5a25cc4ea898f0f061dec402895921fe228c035845b036217c412f897f00960df414751d5a3061bb42c88814a3a7359c2128bf5079e23245668df521b62b2c6ac9044a39f460c376859914ed411618d8bd508ae33945d88b85167632ec46e8cd910d64734366897719f2116c0d88c2f07c242ac82d8c9c9acf10945fa83cf11922b346fa90db15aa2a145698dd11e9a2ec45c28b3b197641143ab8efd0eaa074463b904b06360c5c18690ff0516208c106821f1ace331a822ccbb080e10242128bf5079e23245668df521b62b545428ded159635645698e3f1e9a2a745458ce517622cec1ac86c9239a1b344bc895f234628cc51191cf198e087c1c180b5208a34fc8e8c8dd19b141163138bf517622e1459d8cbb0636411467c81a710121d64023889f1f79411618d811b00da171c2318b7b208a19d432251cf97622cec3668979147635645c288dd19b243248e788190d5a263c3c1880512b243fc05b81b112fd206654e89eb0d7a22f440c51cf97622e14433831b10d221ac6688cf9036220240238c770a1645ac32e8c9ca39b33948a3c8df195908061009146a25b087c8969120a3971a6456c51bf907a228a897c35915ba2844208831508262b8c4fd91bf00e225ec67c89e9136a44bc30c910f02ba084489551c98f421e943f284ee9c1b38347914e79879a39e28e3ce0d070147162758646a387187432a51c1867620fc45251bf804a009c1c251bd8116229a8ddc4b70ae146e67918f110ea946de3678f22a097023482551b5828e05240c981eca367186c4f651b187f62b828d7c6130ca946b63ec8dfca35728e428451a9820e1a140a44ae18d322b82785c1070d0a3c2a8d3c5f1114d) (ReplayFast.packedGroup 6 0x184c6ed49c7938e2ba28e7c8e9195147360ac81510195230e6cf88c2a37b184c5f051a98a7e467e25d84f0a31f1bbc32251898f06256279fc21f1e7d460e39a873121ed459601a803916da087c147514b811a46f26e6c0b50d16191242dc85b1b9944c60d281d6a25f079c33f8eeca25b00ec01b865aa25725bc025510585260a3c185833ea1cf1dec4f650d98d7a1acc0ac81510da6343a86bc359084a44aa869c4d3107229da867c67f2185431619a84a49a0319ec68050c18a061eb445e8654a17723443cf50939bf6424474986e3107a23d2848c6e5211b10ac47c50858be23bc485b87590dca467a7fec4d9146625e2781c33b115139e65408f69216e3a4a6fdc4291bd320fc47b4abd94d2297487d811d1db1280652e8a69150a3b6489a90fa93ff1d544fecf1111e9270e187831905211d3e3f08e1089733ff429b44b38d06430a146c25120a50a263bf824b0f5d09fe25e85a109e1097e609835916762e145d88bf504be109c2598ce304fe0f346308bd5127e337c1448cc7043e20dc47b8ae315ca3dcc4ed89fb1e9a3c0453b8791070a334426187770ef202d425c8c8b09a2134c89680c7017e31dc4b889590fb2012c4bc91c10676219c6fd828c89731a44323428997ea12cc671827f18c224fc66f83c1079a2f541df8cbb2396015463b84b919161a4414488d913fa28043e68f4d15d233447918fa5207a14ce4748cd8897332ec2f88c2f17aa12cc671842717622e1459d83590dbe3c8c8dc8ae315ca2b745738a5d14d23d345088a850eb607340d491a920aa327435386130e3e3b644db80c713863cbc89790888513318449f8cdf078230bc1df83cd17aa1a4446c87cd19a2472c63b8cbb0be23184213835909723c8c8dc8ae30e2e290c8659085193a02d42818385051214da25cc627197617c43c2842717622cec1ac903d0dc61b946f480b522960e144bc82891466404c52388e9157a3e9466c427f97ea12cc671827f198e2d2c50a427f97ea12cc6718427197609fc4fe89f713fe280471f8a111bda2a145748f23202223dc3648cbb0dbe322c8cd8c771046109c5fa8bb3167a0d6425c8bd50d2237a432180d301ba130c27284ed150e019c11987a10fbe1f3466f8cd10be214cc298871709f2140c3348c9c897332ec36f842717ea0d6425c8e5b0d9232ec36f8c8b233631dc5fa804702363184299893f0e9e337c094865316f512e63648cbb0dbe322c25c8a1599be203e49f8c608a6732ec36f8c8b10461b8c3648bb11676318449f8cdf107e209c4af897d138227a42998bd50d2237a4321913f01a6139463b8a870be207c43ac81d500d6069c16084108a6712e446890bb0f3d12e685d864284ff2fd42598ce3197609fc64586df1e462b9c5428ae306b2109c5fa8e7921f2355c1068bb1170a2cec25c853318c23c0c49f8cde8a6729741ac8381017e43e45d88b85167618c44db84c3095e1e8c89e87e5226112e65fa86df1e462b8c52e90f92152109c1ac8ae7150a29a45038e7917622cec630893f19be203c83690fb193909fe13f8bf50966338c6ab820d142a015463084b319c6355c106842706b20e0405a8a1518ee189c65d893f19be17c484286911cb62f5438c87210e3e011c25c8f2315c6290c85d90d689730d640608d57041a109c1c080b5142a31dc5d88b8516761b243718649234642ec67c8a41148e0ce46e28abd1d7a12e42995085997637a43238f2315c62b9c5218a8521761d6c5ea81cd07f6052a13fcbf504fe318283ed14f1e4509fe2598ce3127e337c2598ce31aae08342138359070202d450a8c77197617c43138bb1170a2cec8dc86c90dc61b946f486911cb619245ea90bb016e28fc89e8d5904fd37a63648644942b1f9427587a289670f3c6f48cbb079e464c36784b31429097e672825f20d324dc63046ed92e625e212fcbf517622e1459d8cbb19c60f3c12f8c8b21662b343769069198d41763aa81a90eb51bb612f8cbb17ea338c8598acb159a37d46c986ed19153eb62f7859b11453c0e10890d921aa17bc4dd8f028ddb33945fa91651f5a0f3c5d88b8516760d6448088dd19b2417405f86ed20fa263c31887830f021dec261895919a21e7c4bc87cf226141f630a9146a0bb0e0c1069105231d3c0e3ad81a903a91bb631586ed0f06263a694c6150c61203e5ea8bb1170a2cec778906d0eae1d5463b81cd0bde1a0c4af89c103aa069c1d28c2f07c2041c0a280b50706436431946ed8dba18ac4bc898f08c71e044ac425f99ca097c1bec93918c109fe27d91c284bf33945fa8ce3079e2ec45c28cbb06b2337c4648acd15a62b547a68dd1150a097c38b827f198e087c873880f084a1b2437c9055195a424c38d871d18ee17c43ad8d291e5e0ce488688a684ff338c66f8cbb0e2e237466c88df20aa32b438d871d0dd9097e12f8ce317ea0f3c66f88c9159a37d44a68ce50c4e2e1459d8cbb06b2118c5ea827f198e087c8738383084a237c656880f0d923bf463b868f06fa3c0c0ac87770ef2421213fcbf5079e337c4648acd197609fc36489071dfa31dc2758bd50d1e37d41ac8647016a34ac1c1427f97ea237c1e788c9159a37d456a8a8515a638fc7a689eb04fe2b2a40cc4eb133d09fe6568bd51a0e337c5fa8cbb06b2206464e86790c8a190c89f80b50986015463b8383231217c429c8c2f04fe)) (q (ReplayFast.packedGroup 6 0x2bf46c98a8b120a2c945828af515e200849478fbb23e2295c45f88c106ba0d6c1b6836f1aa21e4c319859d09961b7c3708959157625e449c883b003d10f65808af9077e0044007800d166229bc1e78afd16522aec21e8b0906b247c4582802b005e122494283b3054947c64828b25160a0044007800d1f760edc52b81070ee62c64799c61313d92cc62108011001e003494492c715752c061df802d0022003c006802f07a22b045809289071a2aec594c421258d28b65658a2d24d22cc2516cd59120a2c941df8b05005a0044007800d005e3ccc5948b0d25263eec51683cf23e14a4e586928fa5b22c12941c6130cb53cce58688c5120a2c9431383bf005a0044007800d005e3ccc53683d123e32c04944838d1f9e2aea799cb05005644bc8f886951e6549ce3be877f12b149c61f09267820e380a92cc1070cfe37ca91dc32d04ed241659e8011001a003c482923b1669495e1978276a3af0f840f384a4920b24145864b1586ba27b2482d1d7167a0044007800d120a28b458a929314de00c401787a5104649b446d8abaa3af2cf4008800f001a4a6a58ac3bf079e4a0a482c8c7159a37144828b149f171b2447a4f41a4ce23d2482c011001a003c018802f1f161b243d28823120a496258acb05001e00440068ac107be3d0452b88c725ae1fa45658d59118a2c548eb8f3324ae041c96c83b6a4af2314008800d001e2b0496b87e9162a475c93886a49e672c54588802d00562c64350869b0c26140c0f38f330cb5475e007800d00223d0452b8ac124ae007c4638acb1ab22b4c7a68b0507be00b401591d715f2450c0a38b1901d249cc309928f0cb54b560ef8770a3af2c140078011001a2b041ef92d514de3d0452b8d9b15a63d3492b801f24e62c4496b8a99159a364c1e880c5006200bc3d2882323ae21a453d88e31679495e58283df0fc6495a8ebcb0507be00ac01792db054a091c3d7921f0f6a22f48eb52db960a0a7473492d988de2cf296bc031005e1e8a939c031005600bc3f487a7055e15944119272a5ab2c14016802f25a70f641c952d183fa07cc1bf4f41806200bc7a052cf8f961e8a966c3630c3227b2965c75b0b7617d2964c4c51a1d491626892451d054b1e36f88f8a58b03cc87d52c388860e52960c6d511f14afe30a86d50c652c165828b0ca57b273c11252bb93aa097289dc21b22754ae60dd8118a56f1f6c46c52b589962562959c7191dbd1d4e0628752a563087c4b252af84ea1f22956c84114ee166447a52ab8136056a6f4c42d1bd14aa607783a4a54f0fdc8f852a591964a8e770865aa4cf499c59052a190463c5294fc6e711e947c6016802b23e12c165828b3c890f0e4c2438394a53b0f148c95297895615ba942c02d0056122c2438140960b2c14007800d00224a4c5378931124a24ac55d8aa3250a23245668dc5252e4a6e4738a2aa53303dc32c529796420044007800d23263c8c56186c91f154a5668383a694371b7c7aa443192be286c2185293805a00bc1c9849707294a464928abaa51f140c5884d6f953235ba946c8c92517263c5654dd984a20f246ec88c8a51300b4017928788920e52942c3bf078a4a0e3a28b00a50321a43bd8db4a4ff17c493ecff7114d49ee2c985951db949e60be8ed8a4ef061c0c18ed8a4eb1a0c3355273866a1784454527192622cf2937c7191de149b62138adea4d7099c23583baa4d3250c58652678022003c00686c90dbe3e2c56152658df21922931cdc50f0e23d2930c62913d918be3178382a4bf21ec89147879b2627b43c38630a4bb0e0c3c68638a4b7074c3ad525991ea2aea92bc02b005e494a92ac21f1d9d494e1a782aea4a31efc927c7c5110a09d2926c10503d9492e3bb877912a51d4e10f87530705492615582af06420d52923c9251679450e016802b2285491645e8634a4871ddc3bc8d0ea48323443b84b47968e0e028a0d141070548fe0a58147037607b27a2c6131e89388e7118756a47b2cf491dc92b158127f64fe8ef0a473134c2658d0ea46f263c56e4d1d8c263b7c68e8e84a46b19cc322523384423b1a429c85310a2019a918c2510efa0e9c07a8958a45f0fd4916c0df072129ae32d8a6b0f6548ae282850719f51146227845100cd48a625d8528a44f1c7c821522581e62f52911c3570ee63c041288a891aaa341c3d783a724430e8c0d88d16a43f228c6c188c883f70c440fd82bea43b08ec3d0521b95162ad290ccf7313f61e4490bc8bf06fd48562c784d4a42708ec4298851071e0e4c0cc8066955b2e7c00a8013155948463bc835b136d343610c8d0ca41f10b4906c84311ed482e3bc835b13d948261ee83b4a3ff00ec8ff520793e20cf2902c6770cd147fe4bb91fe9b2f109c36a83811b2e18ca901c3ed1c5948060e08110a3ff17140da8cf8862f0e9418b83a6a3fb187427d865aa3f702dc1ae83809baf1914323819d1bad35368238d4ca3f31fa402785609a2b1dec68a51f78f321e6c2d951f589ce267a8f9c015002e00fa8f8c1e7029547be43d87c0a3db00b4018864aa3d719b42ec8610a3d3130c32151e789da3cd28f2c1e707c2052a8f1c6150d6d478605680e29a6b03146cd8d350701477e0fa82dd0581477679b88f6a3b707e41124f4f8c263d3c32c51d9818a049a8ebc52d0c6947563be89b6a3a720dc4514ddb95ba27243594ae99192) (ReplayFast.packedGroup 6 0x2dc1c14bb3a00a228a549c5f110d22a4c4fc4baf88f20ed25d3c10707b60ee2039c073174d2e8e00c80e2972b3e84992801925e101ce5ca80731d1e2ebc4138bb3174501ce0398ed1175d4e1e341856494032b8c5008ae6a70b1b7c7ba53838dbe3c525a3c427168d4e0606283c307012eae3f38baaa6ff037c9bec3f107254dde9bb8ae2a6f71b24744537991c6218a9bbcde71b353d6e21388f69daf08ec73fc3eb071d2eae3488b9f87fa236203bc2e905ca0a2a03ac3cf24d901ce76b8bab1eb639fc5cf807500e601dc51493758d9e3a229b9c6511dbd4c163b993049b1f0f0410f8a771b1e3e1a9b8c0e900554dbe1038240a6db13441068639016a0e5a803cd931516401a9b5c26307694da600c80e6a44f0fc434780df20453a662839226974f3a645d349f5946a27d419e5367803208147d0536586ae0e9a9b1c4d126c31b7c546535f88de4cb24e9c25d13a64d764f7833c9767238c5d9535b8ef207cc3c85359a5c621e2993c775264d39464408e50a6af0884172837ea41b10a4906535588424d4e79b88f8a6a30fb4916534f959a1dcc545878e93b327641d3534d8036038a803d0070c614d2e08992f0a6931dcc3d753478d961d5a9a2c82d0eea3acc3c88421041a0e3a9a1c6cf1f014d061028240952f094454b533f897e149299ec68b1e2d3f162818fc4a67700640b553398362196299bc6131e8d4cd637488f8a6671b9c2668630a6631ccc3b8532f907e23dc17288a4a65b0f7c7dd51258b924492995c235072938d62618e34a6531b546945311a6222b322ddc5bb0b92228a677c7d119dd4c9e4128ed2a64b0e4c0568fa09c3f0f4469a80c51c3d4c8e0e88756853f0ef414f83b6a643231c69b8792a63f3f5c4fc531d905a1e4298dc99501914c6636c88f4a62f1b5479553158c2a3d1a546c83715194c4e36f8f77904e3dda988cdc5261f1b5447a530d9ab22bc2985c6df1e554c267d286df156a371479553079ab239f2982c6df09a22a32981ca8b14cd45a61ad9168a603130c3cf52ff829605240568118a5fb130c71a88f4a5f7208c45d52f981be191297bc793117e0e0a914c563245215926e4c46507ae018497a818d0326107c25288eb063e37241c752f587ae0e42979c825102119464608650a5e30ee491d83b6a5df066c30792ed80360392972c393071e066497252eb871e4ba621f844100cd4b9e1c9838f0f421e8c0cc85af25cb0c0c03352e392c22ac2970c7db1b214b7e47a88f9107a10ac74952dd87e60fd402852db866212140408898a5b3209474152d78cee190a953c5b1033a019a868c62121a14a4e0c5816ca51f1b1c47681b9031605aa945c7d7251309a43e0528590823ada934d0b70eaa1d5c2f2817f13052e3e5c780150026005c55f52478052009c3ca523da59a0d844ac522380be2a9c4224b89919234dc7524a6d9712005400b801314d90a36649828d186d470e2a8860e9a9b12a48e1400d801a3532228c00d08a1460e0069182a3e700348f9485b801a216a429c00d10a5484e00692129baf00346eb5111801a444287bc00d21ed44560069114a077003481d407b801a01ea5b7c00d16dd01e60068078807f003401f407d801a01f2020c00d008140c60069030808700340214b3f801a2cfa7d7c00d1f5d21860068860a02f003480b4fa1801a3e82225c00d08951bf600686fc9a8b00346a24d1b801a346a033c00d00cd47c64b8804ca3db28bc26b51438782488a7fccdc513da23d480884ad0dc61b7c7fc510d8eea42fe94588c69fa31a3c0a1435585f60d527a0c18f02d50b5e16b83048e1b066c38686410c7a1572706c2f3059d378e4928a869b57236c47084849a1b0f141ab8daa99ef0e441ca83f304812cf626984cb1a192ca63b98b31158e2cd459e45c58cb6171432c4ac79aa22b1c5944b3da17e33e414582e712ed2cd6127910d0f5d2cc610e8b298426343a592c3df08ca3eea590c00d008200fc1ab8359157e3e145154b1984320d6c1c14b1188de2c361ef83ba961303cc0924b05821e0eda580ce0d1aad2bf60e0811295f31f5c7004af58a062bc630d89058e321952018c5250ce10086078872521f5004636d88f8801f043c1de400d961a2cf4008800f001a00c44958aa300422b346e28905164a24bc498801f106e3d02018c031161929be30a8a2d8daa3d1a3a2ceb911f10e362f08335117500c6006800f0022491c55d402f8bc2157a016c0e91bc5008601088ce8057186c38c865880432c34008800f001a0084561838d15460efc3a28a6f07a22be41e78afd120a2c94015802f15ea295c3b988c715a62a6457882a5048e1ecc016868f0cf22c442818b18805b24145928011001e00340108ac3071a2a8c57a8a57118e2b4c54c83bf0e8a29bc1e78afd0ee600ac01783d115f22bc415282470f6613e456a8a85145a2c845828031005a052c8a191ed039a2c6436485030eb63f445384af1805a00ac1a784a315e2052a57ac3bf0022003c006838d15461d1453783cf15fa2c149478fba95e3241459287730f5200ac017868f0cf22c443f98b190a0633dc1554a2d8d164a9a010c00f001a00440108ae31bce231c5164021801e00340088021145b48f459a443d8dbe3b721c6c00f001a004491e4021918e2b345868a2d16422c0457c843d077e003c0068011005e00b41c68a6f079e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f22a67c3df1b75533613583df0fae532e9d5932c811f3dac33a85cf011d5326847879b2649531e2b384c0a98b053405954c38026005c5434ecb84e23b2c3e485dd29863ee40e391f3296e40e411a87fca98717740e48331002953060868670a97f0d2416954bd88da37e41eb846b23e60ee2a5dc015295d52e6447888d23e552de441888523e552d64e78978a9671cfc08787bd0ce152c61ec8fbaa95f147c2908013008552b61388015112240a2562c0170026005456254ab87b236eaa54c273222219c2a53c5730bbe169c26054a592de0132a51c921199d52860cd80e49fbb47cc086826d1fba00faa4fc3d92765527603384ed0c85526603181932931526e2298063032a0674a4cc3510ee1525e7d080e500c20902a4acacd105a524e6e28fe69bdf0f4c02388cf1bde049aa48c3d3008e35c2a47c7c104e63952a46c2f90125522e34594070c89522611a8392a90f11ec1da54859122224c8f95483847a4b943d25481a09e19c23b7c055028e05043b7869aa8ff33445fa8c131e86331aa3ecc4d186a306c6408b2517c151ee1908092a8f30f8470152a38c264a8c463547781b60e4271dc695174e041c8558e611c7637e2a3ac6d50d7551ce223844500cd51c630a86cb1dd151be06e8066a8db0fa41f38050a8d71fc434683e711b151a61ec92e4a8cf2ef41e58c16a8cb0bd4169546388f6518613983b4a8bf08bc3d1545d845a0e3a84cc7c121321f12a2dc2350f4951662058812a8af0b3400a54558ef64a32a29c27104c61feaa28c43b0872019aa27c7cf1ca951362b4898288030e3c2008394a8971dd4759882d1a7551261df839320ad4a9e65b86cb195101ce03992a6a5bb01cc96e52e580e64b92975c07325d54b9e03992e6801b01cc006445180e611428c1c0732305216e039885a90a701cc429521380e6484a6ebc0731bad44460399110a22b01cc88a503b80e640ea00ac0730029004e0398012802f01cc00b504f80e6413a7d7c0731f5d218603988609f3f01cc7cf501780e6405a732c0731cc9112e039844a8dfb01cc37e4d4f80e6353a6a0c0731a8135160398d4480a301cc028405380e6014a69cc0731a71019e0398066a88f0bb421854458c264a32685c2511a15510e1108d5105da0dfaa20c7d5110650fe28b87c29dcf0f94773543d8eba1c2aa1dc0730df61bdc03354398cf2191aa1bc393045a00faa1ac1952459509e06f9426a867236c8a3531d8eea4c728a9c073002e454aa18c5d90bba3b32a17c0731f5e218aa16c073047648743d185af25c950ae6aa8d071d6222fc1d354299842094465852e980e64ba2a13c073245a0e4c006942585fe508e0ce8452a8430c0c1808396a83f036ca0ec3ed0721506e36f8f80a83301cc3ec855f0ab61a6402854178cd219c43418110a2ab01cc00b9154a75701cc1dc87c527561f02a0ac7171de1504e4138f2b1f82228aa08c66b281f02b4088540d8a02179429b540b865e09d2a04c01b003213d40328242a80f01cc380870500cd501603980150026005c515540380e613ac89f879f0f462d7c2d8830100cd50064958c12a7ff174c25f85849ad71f746b553fd821a0ef29fdc22f20714fe603f80830a464fde00d8112a78707049e153f58f961f029f9c4d10a614fc63e787c0a7df145433453a78fde4e9a9f6c3cb17ed4fae128825704454aae35d86b3035e4aaa9f4c7752519042e0858078a7cf0ff481153e5951a4f8e45e8f78a7c3099c73453df957a1d5a9eec26505554f6e33e8668a7b309cc3e049e589863dda0c4c6df1f022b945508d3f1a7a2b744e48f4d15c63dcc573882d0eea2a3475687911146229426581f505ba17a4184904b19f2279450b910f12aa0b6c2b78159017a45fc215875103114f5e5fc835f17ed4f564938c0ca7a724ac5fd53d18e321d529e7cc5718a6316c62a8c4d189e4f363b986df106e4f2e30993c9a46e23d288fcc43187a2f6c61f8b91182a2d4488f53c7906e316a9e2cc43106e30f29e1c0b102d54f0647a8c5b106e31527a4c4d11e9147ce039801323e54efe3b9878ea77b3ffc63e86d5193d4eee4958c5ea77316a438a53b78b96167c1a953b5820a19aa9d9c267076907be0f681ef0326013c0a353b180e6005400b801315754ebe29493ad8ac2158c2d384f4a757071469c53a9809e0aba9d3c04f05594e9619790f6a467043c33550f780e643da8a1cfff11e941c645e9070a23f20dc8a14753879a1d4a6cbc6151b2d34d61e88d349f071f3488f4b838ffe2e0a44bc3c31f05225641892328e1f225404188968e171c2c031870ea1b3185486c506d973641b291ec8bf24792cc60138b30967b009c59e522b807648aa6cbc3591b2d49561e792549e5f0224797511fa2d6447a979c77525e5479e42b91e6a0d712c48355073896e41ca96cc77525b14a2e442928aa747222c3e4526b87be49aa90ac4ab242908061708200a23b0c9c88e533f8ba64cfa706c2071c1948060589200a74315842e6856494af01cc00a8013002e295a9cfcf7918314e7603980150026005c5604e559caa4e6a57ec0b115f94e6e0398013002e005459f539981a602ca6fcc0731bf143de00a90f6a72f1b7c7464a63935a298a9cac3e923954e4e2758648a7230d7c1d3538f87ae11bc1da538d86be439a9c5c0b507214e2600c82351f413b4605a86389d1f) (ReplayFast.packedGroup 6 0x3184609922f08d608b40888db72855091619882450a7e40da122c22b1d422394198807f297e007400c84c309e2018c032943102d6083436388df206e148c39486610c8a56b43e987db048a037cada55b396ce56cc66255b5998e336463b8ce519762fd45ea8cdf263a37c62f880471be156b610695aca97f23b4a5f55b399ae209466e55b1a8ce2322ad7c8c718b956b66638cd92aaa338aad5cbf519ca334466c8cdf185e2e1c1288a891aaa3452a5fc22b297e1e6ca1895a191d23a82ac9cbf519c6304c1e78bf519a2338c6858c2ea97f08aca5f853f003a130c27a8a6528de018ca1888e92b260054198820d11be40dc77295a108fe56ac4a08cc70f2634945728ce519163364a0d8cbaab57005481b95a9841a3b94ab58ce2ab4311ac63055999192338aac9c01902d6245c36354bf803a13cc277879b0b4250c6a18946f8392070c3635431802a37e4194820a891711f423d8014845723b424588e52b2615442aa853f09d6139c474808101061214241808301020064322959d2862569ca3787370e5608acaba546f8c8a569c334822b2b4256643fa422b8032098c1ef83b9297e08aca378112ab331fbcacc55a7ab0e03841188066a8633b34a1885d70d8d56760c6816aab270204476808311ca1214241848b2b261e6c27695872b3956963f3959eab3b23a40408083090a5654241959d2b2e568e3f395a19282567e12f8c48ab2f1feca29959707be0ee4029812f026e1912acec0830102120cacdc7e32b33250caba55978ff6514c1ef94bf841652fc15255958106020400c88e904e2082ca1882d300c205ac36385d30bae3b32ac9c08111da020c47284850906007400c84c309e2018c2d0816b0d8e23a446f872b2862558449f921a9d7732746688ebb18ed55c6662957119b938a61ac8e28aae33a9466b4d8f884e363a245c8ed0106020400e84c32ae21e6c24585750ba616042e585d5239213bc2a887e90fc2239424284832b0e19a446f9591aa9e563e2498770ab1b051c0a4819301cd562e3bd87aeab1332143098c96aaff320c3bd8c80aaf3338466e8cd717e630b46678dd990d21dec6ec5429a8522f9a245d57111da020c04088e5090a120cabc848b0fbe55fc38b87370e5624dc3f287df19ca560666f9565aaca3272245c8ed2ae2020404188e5090a120c3cd84c30916560439b872b11d255dc3f484e92b0e237caa7d54f04be560aac3d4732b0b0f5c1c75583986e184c61a5577803a13bca299576ab0355e4abfc081003a006447486c70e1e05ac03184ef0a7e15342ef557d803a0064363816b00c613bcabdc5510a7e19a2abcc79b0106007447487cf04e213bcabbc20b00ca0b4a245c8ed11ca55c43cd801d0fc21f8c27780810032018c0b5806500aa020c2418939090a23a436382d30e6e1cac105869b091e0ecc245838f2aeb097c7ce448b88aa122c0a49388aae71dec62c557191da020c040801d0032130c27a8a6500c605ac47284832ade554e47288e911be1b1c4a0873719ca554cab15559aab231faab7c4c311ca23a446f9560a85731dc5fa8cd919ca331c64e8cd1185e2f542818b8304a203cc1e3942b15115586671956119c955b64638cccaad74c84663521ba4363392ab4c3f328b9486e90d8cdeaacf0fcc1c7521b997631dc66c8cd1170e486c7d25565997631dc6458cd10dbe3d12817d02f17993b967728cbf0ef632f2ab1d56519394c4e9898cdaaa9f3394aa795632626231c5668d932acb32ec21e8c8aa62733546439313196d558e6428cdb196a1b7c7a35561918e2b345458b86aabf231c671555d99ba3384aadccd7264e3312aacc6df195d555e1c7839507e20392aaac7752641554e52f8d25170d55466488c971d4a3252aa7cc8f18f2325c9898c94aa9b30646148c27184a3e94610554b8dbe3ce2aa4c8f5189a1b7c629445580c6019422a55478296280c02a4d6f9ade4d22aa2c45908b633e2aa1c23b07d60e5a0d9c1d10eae06cc0945541849e21d43d7553f91d232b2a9ec7350e62530e00a94c2aa7720dc7695539869e1f5c156537394ce28149b955378c9202d48ab553589b6157ca99c59f098154c6033947328ed54be11693dcaa5b16b4a39552b8fc650b2a94c6872a09549e1b3898ea9d3130ca74552584ca5352a91c7bf0f921f4413a5521911637f2a8fc22f1a8554762618f429c6b3d3471f88a31c6a14c2a8dc67925f1546633c950f01be19142d68faf08a2545e11b8396aa2b19a43358521020a47caa89c9710091544646d894eaa1f037ca1c50818fa21f020a8c151210154364978c16aa1729942af55078e7e541aa84cf6b1aea1cfc39e91f2aa0f1cf487b55058f9e500aa81cbd319ba2ddc65c5501925e3032a7fc273077a53643339036a9fb0ecc3e454fb884e3d6c4e38412a9f302d491a54f79262315aa7ac9af02b553ce3658e84a9e3109c80054ef8cea4fbaa76c47b08fa005a071c64716be038a827d04f04ce0eeaa75c6490262190aa74c6c90c8553861f294e0a9cf003ca6c847b123652bc3e454e586860a92a40c0170a365202a1fc891287d35ae1358d6aa9c7248464d54e188fa537e08183ba9b2f03146188d9718bd537628f8042a9b7043ca4254d9801e0ef49fe948529a200fa007c47d001d535e9d287c4a9ab1f443e254d3820e2f52a5dc52108da11aca5d54d18a3e)) (q (ReplayFast.packedGroup 6 0x3c1cafcd5fd2a9d53c66228cd519c2336ca788c0eaa9f338caf288c8a98b13b427592db0f3650aca6295f32a9e57daa62c79b09da50ac23584eb09ca4b6c22b95f9298a57de67195ef99b231dc66f8cd1263e3272a62d5d92bde339431f807d2bee0434a6255f98f3613b4a1595f38fa2571e6718075989233945fa8c132b6a01d2ac9c6c51b7a13b427288e52b524b6c3cd822b08ae1f8c3e595c7090a01ecac98f07a8e63c1aae3c8e50d8a1f8c6de84ed2b524b6c3cd846b2be650ac62494c30e56097aa15c3d7001a0e3a522cce318ee2fd46098cd1193a2f542818a451b3536f647295a90d8a1e6ca1595f90fbe1f343f396031b7a567c39495c69b7b0fbc6de560991f21b7cb03cc8320023212b02ccd919ca322c63b8cdf19a24c2465d5603a5b612140418ea108ae1b1c0a6959d090e580aae3cc4919b2322c66f8bf51826334464e8c2f06b2571ab01cc4919ca304cada94fb86b253eab00c6710cd21a1490055fd959a3714af4cc492bd23392afcc8e5285656a436284572bf257f4aaf55db990e3354aed8ce0abd757ac67255ff8e52567aafec7e30f96564e4a1959304be3e545fc55f9ab521b143cd848d091e0e3aaf5ccd91916338c66f95d3aa9632eaac7cc49185e0d7cac9542bab5211ac47292db0d8a1e6ca1587e52bf6563cae695d32b4957361f18dbcab1f0f8c3cd86c72b3a0e4cad1542bab522394362879b2b1e50acaaf559b99ca57ac463559191324e6aa15c6c50f3656a4472942b0456563c23587e30f9609dc96d846b2aea1cacae6558f87ae36f2aa7c46b0e6e530aa15d5a911ca4b6c362879b08ae57b4afc95fd2b365644363814d2a9e1fa467195f72855553e26187fb2a9e15442a6958eab23130c75085cb2bf615443f49590abfb1f2caaf55f98d8a1e6c96d95a92bda239422b95f32af657e40a686c72bf7168425e84eeabf33394afbd5eb118e311466a8cdb181e0d6441394faabeb041c086803f0d4a12ec33455f38d8a1e6c96d95a92bda2394acd55f1a7861b1aaf7d1f30c2219c2af6d58707ae16841c9959d0d8d557e672955f2bd72b346e28c492bd3336466f94f118250a3660e828d17c5579ea398394abbf31146078359082557764138c949eaf336463b8cdf193a334428186130ef621a47ab55db98e632dc666930919b5572e99283b895ef1ce457b55bb9882209c62155b599b2209c66f52db81023a84a374db782860ebc0a54b6f8cfa567a362c8ed11be1b146db822b11ca56a4aed8b6f090a56ec96d89412733130cae552db9b6e2dbc24280830e9225147c995df090a020c3a4832d25b6130c90d8f932b3a19dc3ed87c92b8a199ca6e9399198e2fd4ada821f1825571697c8645281e0364a6e866c96df36dc23595c516de574e39594c296df130c5b785512ac21a446f890258fb6486a5b7d5c51b6e40943a485d90bba130cab083e30c8a124cae9921b09ba1fc4af38b6eaba71f643ed87c900aa0ecc0a48df1997631dc5ea8cdf17ea37c4ade502588d64094aee55c588d636dcae989412bd257ac2a8868b0ffa09fc36395c5299e1fcaaf5cdb72bc63a842e5958eabd319ccaec55d39b6e130cae9956107c657a42a8921aabd3578c3228ea1097a09fc03e87f12bcf02b497855d388d636dcad687d904fe1b1caf1959d2ba643dc3dd87b90bbe169c30555e3abc61b1aaf2cc2f078a304aaf1d59d0c8957861eb8aeeabbf14fc26e8d61015a01eaaedd5a911ca576a812c46b0e6e19dc33c8017002650149d894bd171a29b4526915314f6109c1e89024abbb1cdc00b80132061576e49f95acabb319acaebc66923e6043428d80429b6f02046db55bb81063a84add86c6abab12ec29155d39f261a4446b83b92b8b02c408955bb8d8a01fcace864511ca130c4689560aaa70fc41c846c591da1b12957c7db255d4c161288d149687339c62e46c591be4c14adc943114ca08acaa981c30d8a56ec2a885551686177c362866911ca070c24184852ba61c3c3dc848f077202c494795c49687005c0098b4309e9574e4728483090a1f543f7923b2b9a22bc2ef555391ca4c14532822b09861b1c0e484850906573c1f195d30fb21fc4978955323e5574e98288e514ca1b1c0e484832b9e130c2799553002d57466638c8b19b231dc6728cdf19761dd49b155cf91ca56b2ae6d1f3091e0ee2ae5cce31c9e57266638cd91d4a337aacec0af2b39571e3099280a627321c6708c990c264c4aae0c0b12b824802ae2c0b102265706ace814aa60b0cb4198943111ca237c3e495b72b8256a423584c32b561fc44a093049d47331466b8ea319b9570e5b388f6ab8356dc46f88e504561fac3f684f7127e24f446980652b4209041c7825f18614c166638c8b18ee33946688fd9260a32eaadfc8e5128d56f65c38ce4ab7713cc27b801b168556e62a685a709ed56de47288df2b5b130cab055a991ca3182ad0c06300ca114aa18c53f097613ca115c8ed045509161188304845708ac6db8015065237e4122879b041550ae63a8cd7199e326c98f8cdc9b6f07240e195a10d8d091647488e5098609146db942b0fe21fac46f9430a97f11ac4a5543198c211acad5542b865a0ca4105824511ca130cad44db7848a08ac75088e5297e00742618525286256a410688df00fe00647ce8cc719b2339498e882d1a4a2b947598f5b0842) (ReplayFast.packedGroup 6 0x82c3dd86710d42338c3b79119a232322a3b7cc8b00ea39141f680b50edd59c62a8854d128e59ac4a2566f807e0104586566d87b20e3ab35c72f25a959a62089667835a0572b32cc931dbe2f2ab31c8a705ce228a160c41508260c4c16054bfa97e30c2b30c82718b1597e6bb8afeacbb0a74252565b95a62a6475856598826105422c845b057a2c2c5aa8cfa831705ac031818b09de595e2a8854d0ee13e361af8f8cacab320463c8e7d18c5594eac58cd6aca332cc68a8cb0ac9f0314722564d83c2050ab25cc8f0dbe31e2111d4b50445592672281851e8d4e6e1af8c2aa06f0d7c4f64b3fa73640dc59f5647815a00fab22c35f182d573e47495ceac871b7c658564187d60e4a822c3c507a22ee2794ccc7208a3ca2b1fc26104153f467e8814707ee07b2b1ecc431e463032b1dc16900f158e641b8f5a9e0f56cc7835637846e0e3ab1ac7290cd158ce7ad8c049e0f4c4c78388c7159a2a2c751878f2ab158c6118820b05ea0e52b17c393072a125cad0562d81c20364a398067048a01e2b15c427082940c633680ad206158a6ace8394a7af326c6678e7d18e93e567ca93d684db0edc1da803f04da47cab13c21f17b158964a18c60a573052c58e92b9028d4b6e6638cd925b63392b11c21f182158866618c7f1922556499b561f98aa3e0462c413791da04dab0ecef11895586e1f78390ac2b4814b0a866c86470ca41918304ac1b31644138c5aac1723d465c5551ac16554463f8c851d4a320aaa8d60b2aa2583499b8cd51d4a336ab0ccc23078a301a794ccc719be3ca4672561799b2337c6718f3919c9585639b91f2a20344046485603a66e313aaf9cc27104e30a209bc8e9026d470e99b8c9c8c7718ec8e14b6f988a3c8c607422b8792342a09bc22b0d7e04da241cc6318fa3bc4642447f8dea019a225d5f52b7623d21d7cc890c26326a16bc7292b7a1c5209bc4830f3608ac2d686c90986112c00d801d097a12ec26f84e511ca237c16b81370fce0ebc23f8ce51916336464e8cdf0c263dda23fcb6f0cd10ebe36495bd2c3211fc1ee958f0726108405a83af2b2723e467243af95c6297431c8c8a826f237c472879b0b5a1b2426195932be61fecb0186690ce20ebc0e2847f2c1e04442428df9026e0fdc19182a4ac07338c79b96152c2e57d67918765981a3cac60543af91ca1c3c46f86690ce20714afa83af0766041c3b280532b36177c152832322a5564e36495bd0e2a564cb0c847eab27563cac992590ce20ebc7d05593ab263c845718a5d1bce580aac7c395071e0f6c07242d7889608ac00d88df11ca120c27284bb0f3616b422b84c30fc61f2c3ef95ef0dea0b5c23f958f2c33121ca3980e52c230fb41c742d7abde1bd4033801d2476006c36496110ece00743348ce31e6e5854b0b88f9084252fc1a6846b05ad5846b0892590ce20ebcae5561199c6584407283db071e3cdc790961799124cdc64d561187260e541df88c9159a37147908ce4abdf1c54acf95bd833606741ca444b89061e6c11585ad0d92112c37786410df22394b0c95ef2b7a11fc24395a4ab7b13ac3cd96110fce1f3412f8c41188e30ec61f8c43186656f47955611a856252aaf7c6f90dde18ec32084eb0f3616b4b0887fb2c3611fc24796172c1e149433495eeac1f0204b07561ba5a6566cb0b56118dde19043cd87d12c2211fc243959eac231f4437c86410f3616b4ae3942b28760e4c3618395075a0ebc05982f504165844551561991ca08ac225864109061bbc3cd87e30fbe567cb0c848708fd5866377959f0b5a50ac37786f91291584637c86c9072a1084b08561799aa338465b8c73199a336ca7895bd9f823e92247d4732a85112e241879b045616b436484c30c1e470c8e4853f0a9a1f3c3f487e111ca56f43798669129a112c247838f19c6097cb0acc352b063d1aadec5ad08ae56f423f848f2b1e584ea39838eab7b1c3c4a3846b08da1b042ef94c29b5336a476e55ad87b60e4a241c8e9090553160e180b300f152fe2138bfaa6971dcc546448384561afc472822b2b7a1be432086ef0b5a1b24261934b09061fac3f894bf12960fbc6dbd4730721120e9a58db7045616b4ade88e50df21bbc36484c309e20074a6287ed0fa648ec49f848308fe07146ad94bf84be310461e8c4725b720b496d534b845656f447286f92b5936de11585ad235256f437d863b11ca19a437c86410dde1b24261807f06620cb4a5f801b003a13743e495611b6e24fca624db788fe07b44a587ed00aa234c6db934aa97f08acade86ef0b5a2394a1d86f9098613c4ab087eb0fe252fc23f83230652123424783052b3e08c458e807aac1f020c2424e4f9c9e2dfa783d60f1c8656cc7835611918e2b346e288f918bd583e6618ce1151a336aadec8df2b79583663f93371985582e5488d251b3e2b4cb01c8c7190e3b7464c55fd86be5112adec22b0b5a13dc26188e50d92573c3f594c5a98a3392ac9cc8919364cdc67054c5ab664b6e47a8ae31ee656f2783ca8b1b8a23d4751422b91d208aa6ded2e907291b1661183cb179108ae47688df2b524b6c362879b045623946de84e509d613b4a6287cd2b261214041807b1d42149478395fd2c0625043a456039f2619dc056866cabfb578c34495a4ab2750acad154c58d8a36f427684e511ca56a496d879b0456564ca62848500f6))) (q (q (ReplayFast.packedGroup 6 0x13ccab785510fb21f4c3ed84f10b5a55ec46886451296363c1f183b7076a09c4b23557b8fb213c42d687d30fb6130c46888e925f237c290dc76f022515460b48551163b24fcad44551aade198c47284c30aa22c727abc12d09492c76474921a8aa355bc47281690fe2567c7ab84f309ce05a43f8866311ca0fbca398b1d0aa21904a1d839704622a1a2a8cf5709e6139ca39816907de1544ab781370c8a4be40708067071e0bcc17c84a52c5a07aa7abc8e52ade252a6c7ccc71892339466f8bf51826363c61744f38cc623940b484f30fe23d5cacf956f82d24d864a095a89eaf05a433184f30fb21fac4728f57098647266638ce519a2337c6458cbb0ee64d827abc1690cc613cc3ec87f10fd6239409b84c309ea3d5c47495aa9eaf01941ee920912824d04ad0838e8cc7237c0b488e50cc6568cad446638cc613b40b4879b2b520fbcb0948d786a202042e795e28cc705a43f2879b11ca04dc8e4860f2bf6018c474956f0fca1f9c3e68663131a567c33e87292af9198e3ef87e50f9a55ec46b83b727861b1c38b86631ead55ee3f3957b2bfe55f2abdc7df0f9a1f9446983b727861b1c38b8f579eae322aab7c7e50f9a1f7c3cd956f2af555f6af8866aaaf75684469838eaadf2504b02511fa23e2fe26c7c8371b1d557e31d8c80a893592c64d511599ba1b7c65a463bac86333a0b4c8df02d10b5e79c8a7a82d323940b485ad2ade1e6c16b87e10fc6183c32086ef0c76311412f95e718b918ee36486ef0c76579cacf463b918e2b346e28c5f148a3c841ca42d791ca338c47281692ade0b5c30786ef12890b5e31d85ad0d921e6c261853f09d61fa488a944905ae55eaa24d5ff0cd144568e18c8a9b9b24bc62e4a45a97e23e22f5c93118b9128608191f285ab583447a418bac0631320b4c8df11ca55bc26188e902d2062c3f087cb0fc62914250967505aa2ec459d8b851892338c6728cd117ea31dc6178cbb04be546c1e4825106be231c5ea8d0b159a2b4c023949108b611646e28dd11c7e5034148853919f2424417185eb12ed1286522956f03161f8c3e587e102d223a4472879b0942130cafd84ef00c6373475dcce3222a567a6e6c7290d8e56749e1867109f2338c66c8cd117ea30bca24877b2cb623324c6cc4919b233445fa8c2f22320d7c128877b1d762632522c8e52ade062c3e587e30fc205a4474879b026e29146e682d52b3e2394ab7818b0fc21f2c3f18a45026e1e6c0b48dcd09da565a6e6c4ef1b9a1ca439b85252b3e018caaf83db07ae1a94ad0866d021a563aaafd0ab172944566728c8b19761b7c4638acd1b26371431c911511f1373627780632bf655f436393c30ce20ef4292808304ed2916472956f03161f8c3cd84a109da557c261879b0fc21f2c3f184ed2b2e31246718ce517ea304c2138359079e455c6e68a44ab2f561c63055958d164be2abbccd7192a32cc21e8c82894355bc0c587e109de57ec47287cb0fc605a4474879b098612846248ce319b233445fa911918260d641e79454894358bc05a959d0d8e1c5c250542ba1ee47cc1dd44a199a2322c63b8c9d223218d49838a58831705a447488e52ade04dc250942b03160b544a250398bb2149224acd7b21d90b5639486732bc63a842e98668831750ac81c879b2bf6251c0c589450e521b1cace96412bf1062eaf587fb09de019403195fb0e521b1cace93c3031619c400c87bb0f6e52bc16a8333092a338c82b9576ab23209c4524495872612541ca542ba0725644a1589472072565427684c32ce1565681c894719c61d2c27684c30d4e189c5d88b3b189233945fa8c77185e56d403a83c911922b7ca39961715a610a421593511c7e456c5ea859521d9564681c942b19c61e6c2618ce519162fd461795b5223201d41e48adf1c8a445621080b5072940e63e787e91bb3337c6718cd919a22fd46ec8c2e894305a447488e52ade1e6c09b84a12b7e40e43fd9115128e0f7c5ad966f22ea565aabbcc4919c63394ada926d182544563fd894707be2d6cb3791752aed40e63cd8137222a043401f95951d42564481c8b3f0cce1994af1957ca22b59dc88a83bcab7f1e6c3f484e92af61ca4aafcc612b0e567a250c8e511d255bcaaf84a128571f44afb44a1aabe23940b488e92ade1e6c09b84a109da50acadf51d7816200fa765cce319ca56d456f44a18ff6251c25095c707ae36ccaf683930e9217647659646894313bc2d380632bf61fec25093c30d8e1cacac88273076a0f5cae344a180ca59dc6d995910126115439591d7076e1a842508770acef09cc1de555f91ca23a4ab7879b09d2251cac3955e82d323a4472956f01023a843b781690fc21f2c3f185251b5a59dcb3accd117ea30bc1289674acef0204750876f026e0ef412387cb0fc259d66718cd919a2231c3bd8ad31d772a6475d566b988e30ec36f8c3482d323a40408ea10ede2394ab7816909d659ac3e885252ce736b4afb476f838e1dbab35c8e92ade23940b495bf09d613b43cd84c32cd659c66248cdf19c632ec5fa8c7704be231c2f8947326a22b4c5ea8e3f21d959ae04084eb09da0d44b358d4f2b8d50aea1595c682d3020475081690fa21fa4b0280810a4a1cbc36381c10ce257da3b7c1c10d8d05a60408ea100fe1e6c261967109de01942d382d3128e25143fd872f2cd61b1c0b481c100f2) (ReplayFast.packedGroup 6 0xbcc9b74dd98dd249dc47c455789a621043c7433f951637149a24281843e4c72107c8e911da237c6718ce519b2083c66f959b050208ec79b900118c2108473f428191d23364668820f19be237c67188ed2b363394ada877b0d4e39d4ae28bf51bb21fec63083d729060cfcb20943b227e411c5ea855700ce0f4c1408ecb153a10847db838f0ace47da19fcc6119160cfc6f995d2867f21a43bd91190502371454e89ed28b24002107c7e118ee1f8c5fa889d11d2237c6728ce30d4e39d4ae2820f1f8a304c63083d729060cfca1d95a50c9240ec05a80df046a2f5497880e91bdd0cfeae286a71cea338c46f8ce50fc62fd47e28c1311d21f8444e820f19b231dc63083d719a21dec59d8bb11916231c5668ad31b2637146e88a992a82589465d86df212223d447c8823106a20cc21087a512fa0e44106823513e602d4978833f1db240fca698c9c9f8b0f3c7e288c8ace3049c07483b89be70f5c33d8e3b0e5237cc3349389021a59762888042acb752f41db548380ca520aa34d4692b4259b2b2bc0d90c91592e79b9000850321a454a958b156a2b34ac8828111913f167e28accac871ba43738e92ac831a3c675562f8476484c3d2562d81fe00fa972c79910a24b92b14c77d0f59588eaf983c917de209c5f656218ce2151433556179eb62fea7e2cdf51b8a3d6c6ab8d2b904634aa1d0c50307423f12b0acbff078a306aad2c0e12b4917de4b08a550bed48c6213835908213ac64c28d0b8efe48c24cec3cf07a62eda186c24f061917de29a85370b2617da107ccd119b21dec63b8bf519c62e1459d8bb12cea30bc326835f0792094468588c908b611645668ad31596439c6e88a991a0e562c75883a710e613f4052954500e226144aa89f3133a0af44c3820f01f60cfc87955ef8dde5652af1cbdb07923052ae2c79700e922264448347066556de63a8503193556be49d8c60ab57004c56055a5a8761922ab7c51109814d8627c8f08a55f335c7848cdca4830fb4a9851538026454a90dc6131e7511fe378847e8063005c8f98030a393250c5de50258dde190a7b1c42d11f13d5e321864901be1a8a7a0c98113de0cfa786c3ef15dd1536472894a831756cc74441698cd219fc7b1407591be239403a8169098623a436492da82d3237c472818b00ea16b40b488ed0f36153438a8663928231822a6c6f52b7a56920c5c8df00ea2394474818b0d92585a0c5c8e502d223b4331879b0a9a01d43f184c30d923d040c589431e193d0625d86690ece3c362d695ee9be331f42f88c628317062c62e4dad97c2094460d4d8f8ee626aa0b4c8e502d126363bd87b291af010c01f866e82d301d437c86c9098605a447492da82d313940b446bf97de33746608c43181a2f3c10f83cd16011a8667a931c8a9b1afc03a4137acb6231a03ac137098605a400d801d097a12ec03a88e911be1a844728b1d11ae15346c78dad11ca57422a6c8e511da4a3c92093db0a9a169c1a895b901061f343f38277131a0ef41da83e92435235e58e84bd11ca0074476801b251e12ec26184e509ba138446b90251be105ae0b5959d1e82018467b4df18fee37c4040807f0ede22649578f0d076d37c646895e291af1a2446b87708fa71a4497c46a191ca23b4350816911d201d409b84c30fa64d846c795d11b5b1f648e44d8f89be1f34b0247d39b5a01fc04184bb003a006c26184e509ba4d843a486771f2619b46c787db12961f4c03f83f927c20d0c7ab81109b1f19dc336807f0fee363c0838df09b1f57146c74dadaade56acad795b71b5a1fc4ae84dadab6e00746d695d10fb209dc904959eab8f1cdc39d8016ab6f00743f387cd04ee36b490495a4ab5f55bc25d84bd003a006c26184e509ba252c81295af2b561fdc95783e3076e234490d92f92b3d56be39d86772c2956ae2ee8898aadf1cac3978016a733308436f8c1a9d7755bc6594dad8976007426192af2c0a1f94ad547d388421f4a350cb1d00eb05a409b80751d76239446f8945003612f4947965711d256dc25e88df11ca007447488ed0d8e006c94784bb09ca138cad79399010201fc3b78351113236b43b89523128e398435053998f364e6446f87d111ca571aad7c8df11ca1b1c94795af0ede59caad7c7fb1e8257dc33886690cfe04444a383df2cba39a275dc16900ea237c47288e9026e130cad78ebb0fc2558275dc8df11ca23a42618ebb2ac1573e1a783df09493aee25e88e5003a23a447686c70976006c3cd87cb0fc6567c9cc807f0ede09dc6d68ebaa7333d04b144ebb877a59d203ac8df11da05a475d88e500ea23a49cc407591ca251427184e509be1e6c47488e509861ca4ae787d118c2338c645911900ea391405a95e6ab9f239447495f69d7705a447688e51d76573ab01c3c9183556be4a195a89d77130c3cd84df09ca1f2c3f18ebb0e2e1ca44a19603159656bab01cd5918ee327466891191cf957fe705843cabf34b145de55ed8c2639f2af5cc1707922f723e9ccc719b21f4c67255bf8bb217743e455a384de005269dc8271a7640025c1d62317e515465c18550ab2f118c4c2416991da05a2abec43726a155ee62a9577905a316209fc395027e0e3aab7c6df19053c1e6e295c297074c4c78388c70eea2b346c995768fa72e0c67a8eb28aa3588466244f39c8a32220b4c8df0cc623940b481370986)) (q (ReplayFast.packedGroup 6 0x23941078ec3001a5714b70820f001a3b0cae2943b290650861f78c608d8308f4a1087a4801b239410786c107e61fc476196cb11d2217c03a96dd2d9e4b5c37b943b001a252ab67cee5198e33646728cdf18ee3274b7196ce8d832394761820f2d961fdc34688e910be01d4321864701b231841f78ce50dee3184a39943b1dca1b041c7820d04622a1c26084f919be5b8c3d68a9515165b966f08cc6adc721a466c56e191a2190ab6fc27724115b7637786890c8558864958c5a9d872394474820f1d861f94b659620adb7172c2cf83509d87239467288e51d865b664728cc6ad33591c5774ec3ad96083c76187f111d258863319604ab07134463b4ec3841e198cb658ec311d2083c3fb86810cd213e4ac18cbb191633645b98f192835560eb65820f0fee1a043349621021e09b463053cf8cc6083a761cec3041e24a410786631d87083c76193c7a7763392761d6cb11d256cc7618b071722310c6208c37186a560c5a88c3d187659ac434818911ea1c845718ae714d22a1432c81a50ead3b0e10796cb2da65b54b65820f2da623a4ad98ee512565a645718f730f2208349e783dd07260e3c05a84211d86313462993c7189d3b0e64b8c851d8632d2b4fc0132d3d5b4eb698cc6adaf24ac61856d5925631529e7d645279d4f1e36f93c715c63dcc52e8de11d563b62b69c77319be322c88c8c9d197620dc36f93cb11ea0d7c5718c2f1ee629741ee8de10c663aae1068eaaa573037c1fa869125715b461028040a37b46f45f156cb841e24fcb658c60ad9f26ac19f8a94ad9b006c08856cb924e083a006c00d2c6d5b261e08c0e8bd717acaed56c781e60f1c1d356c58efa25629b6c0c726d95b0e238847322a54f2e36f93caad8308f43d256bf8ef6315ab5ec5d70b0d5aee11d92d2ad73316c9938c54ad6f0bfcb5ac18f00cd5ace60d8bf71d0a2ee281dc59920755ac6603877318115abe2ed85d7098201f217bc2f705a55ab661f8c43186630dc98f8c40903f207c105474d8efa1dfc4aa922b0e9a1952b55c14d082d58be1f5962e9e371dec78d56a99262317a14fd42b02060a7ab53c1bd038a05229e3d3c711e936de1f58db69ebf332c65e955f1ebd5a961f583909e670d7c7995037ab1240dc61456a386921292b50cc471912326c616861306be263aaadd55b19b90a361468be307923072a02cb8d084e501259ccacb1a0e2b4c54c8acd079209441af8b38965b0f3c596569f802a005c526569bad3631aab4ec7b3073e263a75dcebb19ad5a6e65e8c7f2bda3242b4cd61f2ab23aec626941b18a556ae00b95aaab4b0184ad2488988e22222b4bc101007d083e472820ead2b013c1fb86832b195a4e54c8f4d10e24d2418588a4ad2320e47498b19070643543c68634ad1f41b487d505d90e2227c82e8cf8a6db02fc59e420f91be083a5fccbf907a22eea930c82518b13ca617f82fb05493a9e3b98ed28ff3430c5d390ab0e6e1cec6fc420f99c6231c10787f9198e337c6728cd10ee6498465d87f50fe64db47538c13106e2cec5d8852b159a2a2c7948de104423fe66e288f706e23fe2753ccdf198e339441b8cd10ee6338c1f588c72a762b341068dc51d4d5a0ea10943aa4c3338c463874b0ff2337c1078cc719ca20dc668877316762ec43538acd15163ca46f0968324c15a3676f8c2ead0733941078cc719a21fe466f8acd15163784794874b106e1dcc5c28b3b17621a9c1b48dc511ee23d417481870b325a0c8ad5261982608846e288f711ea10bc1b8859924c2456ab41cdc511ee23d417486e908625a0c749556bad16037cb20956b28755a261ba8792aa5b543cb45952d26a15586334851107be2d6c9b58a8684c30984a724e9b878a3a6a9b6c7f9128d4d160c9819507211fe66308939041e338c67288ed1892231c5668dc50ff2304c7ad88e91fb11fe61078cc719c61fe44638acd151637146728c6107d64d1429947f9ac4a4db431388ed189233941078cc719a21dcc67187f917ea097c29596892d162f5446383d3159a2a2c8b088e9197633946e29091153a338c59d8bb11fb23364ab08adf11ea1b8c4bc8a33242a135440b84ad081627b2b45c68f25f15a261078ce5198e338c36488c7159a37147c08532aad7508403a536d91da31246728c61041e331c668877319c6322cb128cbb0dbe231c5668d931b8a3c8c47c936d18254dbeb438e92a6db10849b787ef07d64db29b7ccbb1916338c4638acd1b8a42446638cd10ee62a2c2ab8b3b176210a47498a3711ea2b4c54c8d9315962e143fc8bf50a564dbcab584cb2d0e092c1b282891c0e498c2e386130a115a1e86a952712a55a1627c8e06a6db31dc9b68edaad07132c31489ed06ce0d944a9568186b2263a556c017155918b65458df50c5a27b2b3fc01901c959f61f58237054959ee1ba8e44811b0f7c9b58b5b2cdd022604680890eb559e62818536acef171c2de93f2aceb4a1445e9332ace70dd431a55d3912a33d49074eaf8c7218c40638eae887f10fcb1b559ba41e3a4a76ac05f12ee295467c85f51da90b2e1eb83b4848b0b2c122515580264552a69c5b90f59516630185b2a11b1ba4846536f84261e3431c8f4703063aba99ac17f0eb509b61eb85150a2252f45ad826ca07716743c750258de216ca7e2c03b00721eca7dbc42f26693bfe34390249d97130c77f80749be7) (ReplayFast.packedGroup 6 0x5c7c4b6864f12da324c6408cb1187e22f438b83690c76333c62b892b1d965bec8dc8f231cce2b8c6368a5d14d210f4296865492db3dec88f893718923dec64e8f7b223e1dcc49f836904be322c45f87172d36399c4b687e72cf23392b4dc36904be5cac3f38ce506d259e24b6ccc52ab25a6c213896cae573314aac96f91791447e6188f7b223e5ca646f894aa23f3dec3b9893306d2097c3f6836918aa447c62f4f7b9256247c62687171862313c62f877318a622f41b486df148a3dec8dc8ae30052297453490710ca95c966d78cd0ae3f5c7c4958c9d12563124559892b126e339465d86132e2d3a1e7438bd4ad1b5a345ea571fae3e3182733c699009e1fc48268749038e06fc7334a718026005c00a8a70ae3f5c7c48f8c5eae4716ac1a9571f9862313462786132e2e314ab8ad561199a44ccb8a971f1276558462283591932321c309898f15ba5c8c4749724ae4f0d2411c93a8ae4b0da4a785723ae2a250cb8fd561199a5c7c899c77b22655c7eab08c87188a5c7cb8a5721818e1b84319571f996e3264309971dae2e33844928ce2ae0b031c31954c9907608846a84ff9804e3fe23a6c8bd0e994b7e6fd92de9fa3013c7e84fdd821e3f7225ec4bd29910a7ea4f829e9dff006477f54ff88f653faa0fc447283d5a4644993d8aa330fc4a8c54758c2a51d26e4c4411b9149a641d96909dab2e6c76a514b973649a2563d247158d43fe8a590feacb30d7cb2c4fd18d1e3f42a64c4bb299141c601d90709f7b491c7de4f4187ae5c1214fc3f1053d022e0458f4082d3147c0b455c183825702a7fc89329fd52660cd9498aa8f472caa342558efe0952047c515011d55063bd95409c770f6c71d53d18d964f425a3c359168d1fe61ed87f8acfb0d24b3e562b86b258aaa79c61529e550be2d8942ea2d30f3c8b4511184e644429f0c46b27c15c6e1eb8e56aa7b1ccca9e52978b1e4a5a977c64125dd4a4e0dc929280e70c0c039571992ee3a4c67c825512a55c5e1ac86df246e3c8a9d4c3f727515c56ab08c5c84ab21c412a87aeae2721bc67c57118ee642fab87c87504b2562a80dc09b058100be27c802e9213242480d8450accb5994612556191be55823a9c753198d5c362688c329fcb3f9463c5561aac25c2e4a096d4ae1334bc3da5561aac2153449596168a9b1534b83c92718c15c1611d966d2deb126c15756e1ae0208ec15782ab068609e2ab0d6f52ac23874ad4892b127e5b82b77d6ef18b55bd6ad489412b5224acb7a8ce4adff472c5e956f5ab5224acb7a8c9c9e433c8489456f5aac256a458e8ab312563124b7f936f272a5b829b7ccbb0dbe337c5d88b85167633443098bd511d25bd466c95b52dc622fc1b28f2b1eee2b8c5728add14ba2a8476c88111026030c2c784ab056e4dbab81c23b2cd93ad630f8eb4ae0308d497356ffab5224ac58e8cd11892322c617835f11d25bd2b7ec5ad0f3d5beeaaf8bcb2df33c8c7058e86acf33344b3c96f4adef24ac672567984be09ec65d911916762e146458c1319be1b7c7918ae314ba290c4db95631d0e3b64893877d0efe130c5ea80b512a61e7c4b78853009207849f38c770be259e29f3c69927cd5bd665d95b519b21dec9e556f384760fcc97356f181a20e42b77cc592612312aab9c2351a85447e6268c530dbe55cc88f8849117a1e7c2618f7aaae71b7cab9911eaddb0fd48e556e9ad022b727bdcf7b14895b9e1fe91caaac355844a095612dab24a463056cf89f217842ad56cb87862ef2ab0c8e52ac15ade3908cf8aac35584b0b8c60aac3203c65d95611295585e1f783f92b3d5586ab08cd0a7c74f8c9b1556199ca203cb0b959f18925adcb658bd51916337c6638c13018a20dcb678359168e55841e18c2ead9700346e155618d0219ac3349561021e145423594c2ad6f31246458cdf198e327460988370ee60d649e55617ad6e585c67256b7901e003446c86812dc1585e40796d318914f3e0c6839107265684b5b524385fe019a0c6c0af031a0392894c8c11a5b34b41c8511f97f60d6462f8a4515c626dc3098c4e9fb71dcc2688ec2801b237c0064eff821a4bc23a9cc1318ee2fd43a98bd49d97097c61f4ec3918618c2327c93718ad0036006864f041e36be4958c568c9f0034668425b817e490a006c8e5001a083c12d87e70cc6567a12dc8e5041e3b0c00696cb04b61fc477f959e84b7083c761825b240a13e46a58677001a5b2c3fb88e910be3b94ad980752dba190c32386c9287602d405680e322520ff40978f95129650041a48ce5189223d42138ae313f63bbc1c28fdb0f65096e1078ec3001a5b2cb7487f11dfe567c9dd96cb001a083cb7487f11d863bfcacf96d52d96003410796e90fe23b0c77f959f2c4220dc12d911f279e5b9c5fd425b841e5b2c0068ec32dd21fc477f959f2c4224ac618820f12560e6441b87730fe21a3429586272c2e313c5718ae51ee63bbcb498daf1bc23b2c3c78fc50c861b245fd83591e0208644db8be70c3a187c4ae800b13ae28d412d84d50f66164c32791b89dff3bfc03a88e910bd5bae4958c4eadd32394672800d2d96312447495b3198e304c7ad8ae31dde337cb718c9d1b1e31dab73d61715c63dcc7808bdca79f24ac1074ec391ca4f3cb65820f1d861fc4b70c8e92c095b3e3b98c8b18ee4d8c65d4ec3841e31844a0959f001b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c8d757fb86be4432799cc8f18763ccc61042bf857e205abfcc4d11c895fde2668982afe7006cbf957f5986a30ec6238c412a96310abf9c511282d5fc6309936f187632cc9c68c20ad43335c3bd96a0afdf0d7c93157ed9962332c667930b199158266a2823900cd4a66390929892eb320c6408b9716263214463882710d22b345698dc5153a3d3454c8f2b2c123c6c45288a32c521b8c37282e50b6e25d2a85d3b72a155f7630988c71dfa2b345698acb15aa3d1c6c98a991ab22a146a697bf1db243ec8d78edf229a1d5c07b850702fa3cbcbee825520f15f7607a85070a0a03dc67e88c715a62a645668d930c261dcc83397dd10e24d2216bc013002a0b5abf5c92527393e2601b8f88afd3247c9dd4aab92b22aaa4fad037188526ae4348c7f118e20949938acd15a62a2c7a68a991d4a229468a89ab05c609f44fa57e789962cc498e56a1918e5a8456557e592423312bf1c7751d515f8679f8c54afbf0f74a3157dd8a0a03dc07a9719245620ec10b8ed2afb732647c68c2aaf331f74bcc57d9996632bc6028f3f17cd37c66f88c84afaf3564afc55ed996231f463495ed191d3e9e7d38c7cafab17fc45d543f84d650fabe9c7d5041d5f461398e50af9f21843a757cd925e4e721a2c3e5009e0d12be5cbf3106e2fba7b7c8370ee63dbaa2fcb4718614fb63f4945ea08b41149f68bb6af931f3cb0b502d87ee40b2be3c82715ca2a8478d57c583a2412abe1d2151a8e4a5abe0d5b31516371447a95709fe712fc7f957bf8b32164c3aa57bd99ae1dd466257bb8a261302bdcc81719295ede3fa80510abd5ed624b849d25fd5ece49097b1925e317a877c23d21dd5ebe3648f56accf599c20a57ad877a091c70357ab87b60edabd4c5f110d2228a810c34920410d2e1a58237055d5e9e6648f81197908ce11987a0af4b037c1cb534fa69e231abd1c34b055e0c0445d57a187e250b2783cf0715995e7e2e98ea10f3e5c7cba843058692129414b8304ac6758cc61d4bb3904a2eca7acc1db1eb155deabb8c54af3b3354661882d19c15e6e1349080af3309a43e1579798a65e5675f8c4aaf2712fc3df52b18eea4ac2bc8cb4b17b95e3e7b98de0832707b40c981970c895a0e069864699d71a4497c80df07ea5a0c34883f519d601d446c537395c63714534937320855e3662c886918ad5e2e3468de4af13223c94457878a465d8abc2cd43216208fc03284eeaf0709ac1f393ab1f755e062e984bf2ec5525ea4b8aeeaeff208c3cf95b2aefb0fd4570577ba68a07b2735ce6b002938867108ef0aef323d462f57778bb217743df4325864a0c843e0432b864e0cac3e04897993a304c617889717a93a1e6458e8719395dd63de88baab03304c66c8cc70eea5602bb9c51d09815dc6bb18df91a721f02bb7c04100861f12bb6c517283133fe28e8cfeaed73a146005769802e0054ba557678f8a1efc1978898a9af535c59f576587ce3eeabb1c7c5274a1efa2e9c5d70ba61efa2edc7c10bb61f12bb0ccd118ee3d8666f8f61198d5d7e3bd8812aebb15e42d9575b94d257e66268c4f2bf2305abacc355055d5d4e00e90b08e5b1fe4476872caea3585c3cf85a500cd4e061ab9380ac2f1e8c180879eaac308f41ca4a9787fa280a3fcc8e50a9b153447695610e761cdc63088e92ea61a0449f97511dca41a464594c3197656cc42f96171f9a236403a8a970ff23bfc235805122ea2a1c288855d2eaf4edc260575198c21534ba988ed2ea15d4e630893f2ea55d5649b95d0aea723a463089372c095d46b0b8e1cae9f03141c24a9799be339436f88f519a22fd46178ae32dc62a5a5d0cb2b16ea2e844c1574d8b62218aba5c043007e19c2ba4c27905595cc608383e92e6242aa1a2c3452e8f099c1565745999e33143b98d52ae8724cc6725741821e47cab9fc05f146a135ab9ec8610f3d5cee2b185610b4e0d4ab9cc3fd1b853d7e7af8cceae6f1f9c1f98ab29f4f32bc65a8c6925b232ca3fcc681020e0fa46e18fa70ff2041c1f48eff2b195cd61f38fdea767312c7d28c5888eb11d49d957339e9a282237fc6ff0dfa216c80f4e49820e392227bc5af09ed5cc66fc83b8ae5f00fc02083b8a38f471c47c48c391863a129c2cc8b197632f46658ccf2abe20dc9c28ed8ae5b0fec8e5572b8476559a95aca5d136e18c41b18361256955deabb8c5e9abb184c6ae572990ae3efab8fc06300c2218ab8ec061047a3512b8ac7e72de55bee97492eb072208f406d8066a5c71e9403a87a09f0b43dc8f98f85171d2e6e5cd87550b7a4b8c43b454d918a23b42a656298a0a58a2025c96f1d26012c10d829296ef140c5bb56d383a61d5a5cfc6990fe22e7a4d5c77313561eb4874850509a95a6e1ab9236acf313e42ad5581991632ec88c8ce5185e3f6436f835727911cb64a0872ca8031a4c56c472daac21cb4630454d8a9a2394671536f8dbe364c6e292fd087944ce3f4942c956708ecb80863b855e0aac19082788a9b18ec2a68ab3223f24ac6684ab3a80224ac6248937125624fc6728c9d1566558438b96d32b025bb49b74f7b86be3082790c8e52e51153646f854c9d97364c6e28f2113d9399e7888ef092db08ec992463bae2a18ec4b6872d19c525b631d8ccd226618ec65b8c45190e3264309971d0c763172327ccc7109e336231dd7150c761cb4331463bae2a) (ReplayFast.packedGroup 6 0x37c06880db025a1544b2384990ac2143c28891f302320d0cba34551803a08b4b808e4b002a613428a93ac8933591c26d947300ce0d24c29413581620fdc02787dd30ce04d48f985173092158c06885d11c0237f408c41358fba0fdc027952f016203f40e281db00f2408c28980db0ac615842d38131a8e65a8c03340b187ee013c24c87dd2a5e02c4040813530ca51ca058c04f07ee12643ee98670aa204c4341868f0d2a1a648f98517016251ccc349863072d61a63ee986723e6145c9818e710232006c72b84f50abe17fc4a240b189321f7402780b130b5619e13483430559619607e984100f104d609884990fba0fdc027952f026a0e5cc2891f301fa071403c84a50a26618e14a87c4b0b7145c824c5f90abd02c60988499260615443ee83f7009e54bc341868f0d2a1a6426d85af0b5a00fcc2180b11cae0e4453287dd0842616c4a294b72091616e074834f068661648f997770d8d4c0ec2d848e8aa312643ee813107ee4c0c2a88396b0b713a47a15859b0b66164aaec8c719c14c0e34c86830d1e1a54106823b2606108422488e501d224bc471955d30b34ef4c2c8ae314d2617cc308f55195232640158cb6b0c3329c65a802b192d617e6508caf00563242981c13107ee0e4224cc3f7026212641c8418bb0be4ef40c59302afbb1c64bee530399b632a46668cc3193232dc6f093030055062e471818ab0bf33846448c9b197232ac463985d8d9600be38c802e89331264472804f07ee04c496386830d1e1a5434c80e908421124c2e820d125e616c463956d19b6321c6548ce11986378467a92c0b0bb0fdc0988392b0b72b345658dc51ab2616464d8cb9005632aac2cd3bd11f1154624d93a889330fdc098868f0d2a1a6424c8397084211242a852c7ad761fa4b704551991632ec67188c7159a37149638ce489330fdc34c81310932083411d8e572dc9126609a83f7009e0d3c3f793a727520814c299473045a08ec10681310d32154401f985909b61264b7258598262615e1fb8e568933013c3f786030932157a2a8c23b041a1a0c34781310d2a1a641fb804f01fe395cb7287ef0c0612642a856e599c6231c5668a8b19ca337cb728cd08aa308b411d855f098616bc72b8551069e22ec156832f04f1154664e8c8b1976338c2a8933711d261569de86cb1955614ec2882ad094a0ecc13c5851810601fc1a182ad1bf21292c24c3f7009e408c2b1856103c2169c726d4732a2e019a24cc3f7009e126408085150a22041401f8e4d23e512661fb804f09320ab49d4820527ce398407f826723e6143cc2653e784f2020c03f9848893313e407484a327ce1262c27ccd9198e338c4fad32713e912666718c9d2546322c9a88499244d613601f8119309708b413182aab09314a400d8118b08f3d5466f5845838a1212c21c0fd03b63fbac20c5132a6960fe7dd826b27553a3e1e8835d1d1d60f6545931d043222546e287751f023acc81d8371085e27b44bc90d122b560ee3e7879e805f2b345658ad51b2635645428edd15e21d54261802eb07302740c18d0eb06f3184c1ac3ef208d50d607083f50d2250d40a558338e96327482a8f44b0631854656582f8cd60414aa5582db0564adc396582b87f23182b79c7f12de560a66458c9d1cb64b5cae288d893a707cc18582e313a54ace30d92b2b04f31145a38c0eb04b237cc11c8e519c9608647287370cc25d9ac0fd119253232720d3c1a7034a0e9294bc78113d90afe94b82beb03b1f44bd0581b808a14e2ac1cc8b2b06331ac0cc36312a5605e3e8921cafcf209c75697e716fd604637a847f300f08e46a257fd906620d44bc4a7b802e004c00a8a7aafeb2f741e98bbcafe30ce44c057c78b763eac451529f907a4a7aa21c9311d23248c62f471f8c260f147488acd15962a2c6c98df51ab2510c8c890670e3e4a644c157a786be1dd49e45769af8e4c2ab88c85911755a866448c851eaa31fab21cc8919063ce464256238f961efa93ac10524e9361e6c388c6aaa3310c61e8c472cd63d52aa5c0132ed1462605a8feea22b37ecb2192de87570d7c7f196291d6a5ff44a9825908b203d41d550378ee63d5481b4f3390e2601a761c35f2e212e86104827492eb4ea4102827891ff25d4bfa8613231223fc6658c2913ea44545d28cb519a62de4597877b06be2e84c0b93c91d86208cc08962291ff462479988ff2a96332446397f115993cce6598f331c854626b508cce9743334c6148c0d078a462247fc6df113a184cad988c72aa22b345698acb1516364c6e28d591db24c2cbd388ff0e3e309c65f818325325a4c6f084d305d22e82c0bc35f119651145668acb0f021e0c6e28d071ab223e447a9091253210a44199812b02b1dd49e542d7802e0b5a8c4c6df0c26232c7748acd15962b540128dc51ab22a14985876511ea4a0c0448c2906ae44240638833106a51144bc87812311604e4bc8e9312b25ff407a8316ae5f0344b5d54ed88fa53b4009972eb023130cc07c23b0f4d25d663e897519116036a8e8f7693eb3b944fa8e429357231c5698a9918365c3c4d5580b8dba3a4ac04c2f305a11c7e283871e9e6732c43bd8f32b00f09649a45805841a4b8a844c86d21115386677826b300653846a0580384d64202bd5c1032f554a0e01d803725062d82c00c82b2fff0cec45257fd9302254c07a85c48e3f)) (q (ReplayFast.packedGroup 6 0x2d47928e590086144c25f8743053e12163f88484853f0034816804f07ee051c0688e591e4a037c05881310932076c09a870f0086144c25f87432526005c935834309f2073405a92290c760ab4b708237071637e49d2832700ce107c2d5860310420a7c772892b20aa32746178c8b0c263e34624474391ca1534107928f277248a2387c66f0a22235a24cc131001a38e43878131009e0fdc006814701a2037c8168f251cb21264472854d041e1d0c1a480670bf215d42b285ad251d1d0e387800d009e39641fb814701be23942a6820f01a23c9415693a9040a010411b850f2a6a019a387cf25009e1f7428b85630bf2019c294c23706924ea224cc083001a40b40ed83f7009e12643f897352f6a128cab49748893302c4006902d039a013c1fb814701a2037c05a8e59090a1264bd0829e89330fdc027834f0bfe0ab49d48563040a143c02044858fd21fbc14fc529275e062c4638acd159609846c98d592e8e31e463d865315e1062e6438ca919324a9cba387191c4504c6058800d205a073402783f7028e037c05a8e590e2e04c482685d90b9e1fa43f787dd0fe2083c2ae84c303161cf49d78261118e55b466d8c8719c2330c953934a84c32b3456a8d93150a5d1c3ab93bd1911062e6718c8b30623912098c00d205a076c02783f7028e034472c80fd026a5974027800d205a076c72c8130826b08b41308014826319b407ec74311ca1d22058c0b111be24e4006902d009e0fdc0a380d101be3c942a88de303b6143c00b926b0a22144c27c8e5911c2249449b905501fa083411d88dd1dca3364663876f13ea5b94bed8c4481fb013c1fb800d028e034406f8f25093102c602783f7001a051c06880df1e4a15446f184491cb202c403382372aad02c626d85610aba1fbcbab400d81620034a968101020e041479280fd0aa200fc2889417016204d40c587f1041e0034a968f2501fa04042a8803f0a2224940828107009e04c449d87468263020c2e782790aba59f426d806681fb03f4098800d020a04040588f25020e0fdc027829f090a0d0c19682a52cfa08b4033803f09b615ecab7448591d6121214fc47123e614547e9413181fa02c40c587f1026a00343f4952d020a040410787ef07ee013c42f8131007e0a7c11684c32b7250c4532826123e63f4c7728ce30e1e177c39888c7159a2a2cbe093bd1d453f4e39e8668826302c4792800d020e54b409a818b0fe2083c3f4804f003a1444098855d09b651cc03382372cfa0c8c13c4f2587ee036c78fc1e1204504c6adc84c10b3e172c2c440fd801a041408080b107ee013c07e829f0a221574a9981309357594465a460d99b6333468a8cd4826302c41fb813120460784726413187ee036c0968130853f00fc116826123e614542ae85f92c2503f60068105020e040409a83f7009e03f409681e1053e47cc72684db007e08b4130429f810650dc00e84db04f259f403340fd801a54b40c587e928621fc4083810502021fbc05883f7009e408c06d813109b6591c116826123e603f44a28731244d03f639e9416801b04d40c587f1041e02c41fb804f001a040c07f860d135602d406d812d053e03f47928f1f098624c46458ce32dca3912792c5fd0c0247cc23581309e3f013c1fb80b10316003407f860d1356036c096829f01fa1fc4074855d09f2612214fc4490aa2563cb2382370546019c25284db297a143c81540fd935604b406d80b5001a183407f813503161fc410787ef0fd202c407483f7009e03f478f846f0bc24dacb37829f0262136c287855c93570034306813503161fc410787ef0fd202c407483f7009e408cb8d81cd03ce14a2306c0b10c190036058800d0c1b037c323968b0b5a36da006c13503161fc410787ef0fd202c407483f7009e003497f81cd03ce04b472b8529a75e14a463c8c8718f6150e682802a8a534ebc2948ca919324a9c38c8f25005514a64638acd159637146ac985f30c214a464d8837228514a64638ad5150a2b2c6ac8acd1b264a8c01584f919564ef421e8fd30eb503f66458ce3193a41544638ee121f500360c587f10fd21fbc09a80b101d20fdc027808101fa076c0e3902301b6183427c853f0a8614a425f89ab001a6126498974b9916338c9518c9c801b003447688e10e15003600689030e1526ae0e28131038e1dc42d989ab128a238c42f49ab8892129415195568edf31e46438c81190a26ac63e460d838a04c405a860d2c8e136ca99855c8c1b071409881c70fe21fa43f780e9003a1544913860d0aba17849db85a90ede3c7e9d78f1f118e2b345658d931ab25d1c63c802b18f55d1eb7298550c653c7e6438ca9193200ac78f93d08c1b154400e80e914ca18343b7974708426162ba3c22d2aad5b9630a861319194ebe65b8cb5197232bc9de8f54a44f18042ae860d0ee1154611684998892555a0c5c13501620fdc02785510102041408181db2dc2489c0c5801d275d062e2a880b107ee076c8119647009e04d406d84990ac212fc04081052452040c31d823700ce16a43b781c5071618044c5820d244e5b840748de52dca24940c556e5adca4f9e4708e4b91ba613a2a8c13501620fdc02785512046612472591f30a2a143cc26801901fe09e425182ac9c9702c4c24813507ee013c1a193a9055a08b413393e702021444333974a8aa304d405883f7009e) (ReplayFast.packedGroup 6 0x38c056801b1a9640e43364a658d9e399c7f349f58d225a0a4bac3fb18c124f68348ce484b7096c7208ce284b714acac18c8b198e297412d893d197627d410f821904422fd44ba8c8b17622e1459d91190c2a4354656982d0d0a2f540628f5d0dc2602a4faca5d198e322c295958304b624f465d89f51ee6354a4fac8bd12eb18c436f9742927b24f412dc52b2b06322c6638a5d1ee62ec45c28b3b19be096c65d893519ca59d441b878f0f2a22f43bc87770442344431a425b9ee6322c96c8cd914ba2ec45c28b3b12ea440c6a98839107622f4b90825b0c6925d652e8f7317622e1459d822112ea1e3c45e97210c6a419c12d4975906e237467248ff9e16124c85548d799a230bc12883c106ae2ec45c288f512c62b8c5039221116b30bc668825126c922c651f8d5915e91e0611e80668edf00743a4c20521311d0e10f883724311c3e3138691244a396a2a8c4fd0a0233ea2a6c93719c9152e36896d28a8b12a4284453d9aa222949ad82e304fa088a294d3bd195632e43658c888933245c8274491a4961e044224305a4160d6c42282798f0627b2121d22f01be242c22884e70c95062e3ed978282e3174c2c3413f855a0aac1a48242826b3804677846d1a7104c628984df0abd039e033885b1f7d02c602783f730ce00341a79539275243dc0ed80b100c20c0417982ff04720c14b5381c50d1e0504073940902621ef42a097a28263157c45890348163013c006834f07ee54e49d482650162019c12181312da2144c26f855f116a60ea098c3f7019e610a058c06300ca180c12184e910c25dd42af400d87ee013c0068749026a1f74c33952f027e019c058834f2a724ea40b890f703b6050406881310a265b420b8c60330b6220c2d788ba816300341fb80b101a23fbc24e83f72de202c60b88749027e019c09a83f7009e1f74a97986701621a5434c818b09d2136c03e8278831705c43a4813f00ce04d41fb804f0fba54bcc3380b10d2a1a647a1985b031609e603c829f11ca530a0c5c749027e019c02781350fba61020b8c749027e019c09a83f7009e1f74a9780b112721264c2b80d11bc6144c26d855e827f04d43ee8528826b1d2405886830d1e1a5434c800d009e04d449c818b0fd20fdc72b844907ee04ec09f834324d61294196846708e20a941068e4a827f03442a8813b041e11241fb853d04f204fc49287410a8a38b415281710922072a2a2c925041a0a8c25284691c9504fe09d844907ee04fc1518dab094914f6ac7829b1b41062e09a893908921d2405886830d1e1a6400683f7009e14f41a4834300ce615c06885511bc6136c0c58ce9027e083414a892527ce11b41dd453d826a0fdc72b8749275208dc033822d07ee013c1568135089202c4068813b2da26144387818a8933112434a854b0a824edc1c884c101a2378a244c8e319490a7e55d8aa3149a007c5a78f548317136c00b850f209104d61fb8135016a0e4409a80b5001a0fdc24e8fee826b0fdc89980b10d1e1a643418695091204d40e680b10d061a3c34a8699001a2394707829f069e1fbc0c5429fa75e0a7c6708c89118e38acba3429fa75e3ffc14f88c7159a364cba38c7f19023f2481b8c34853f4ebc66d8c871952330c41b97471c163f9a0c5c29f04c104d605886830d1e1a5434c83f7009e04d427c818b258e12641a793a7048e24bc29e8c9919261514648453d99c614f463f8c810a8b231c6c28e068a7b184c4638acd15a6364c54c8633198e381caaf418b816204d429e854509f21a0c34786950d320fdc02780d102760a7c674818b045a0e2c021850f002e1c3c2a682ac8e1f0a54387827883171a64341868f0d2a0fdc02782ab2752091c1a7818b11ca338c64e88c7270a2b4c54c8e07198d04d609a834b8fd25e8209ac0b10ede03443a48743026a020c341868f0d2a1a6400683f7009e0d2c2a682ad04c24ea41028e0f026225123b7c7490e8604d404180b10d061a3c34a8699001a0fdc02792c71fde0d2c2a68261092636ca3a4c00d07ee036c0f08fee8e870fdc899800d009e0fdc0ed814100fe02c4341868f0d2a1a641a5854d275209841c5870f88da3d622a6c34f0933062c47284899916338c64e8cbb118e184c5668d930c66121636f8ce484c30fdc0278975055904d605886830d1e1a5434c800d07ee013c09a80d100264b1c726834324d609841a5c7ef041e062a130c2ad274a098430188bb0b5e157a130c18b0d4e23944768ce3193a23a447f413581621a64130813511ca083ca61829f801a013c1fb8141068661441c593a8826b02c4341868f0d2a1a6409a87e90fde062a09ac04f07ee04d405886830d1e1a5434c800d0262062c11d96e1275249acac78489285504c61fb804f069604c40334261809e0fdc09a80b10d061a3c34a869902764b1c726829f03161fbc098418ba75e062c4638acd04c2364cba3905e853f1a5434180fd0d1e1a6402788e5041e04c4a858a8709b64a3c2d4855e82630fdc027834f0c064e9c2af84db008102c600683f7009e051c72c8f25205a02d406f80d1039a076c0588131093204d4387829f0e921214472854d041e1d0a3a4c29f0932003481681db009e0fdc0a380df0fba6074c338017275912162428743a4521584b9d85a70696019a14fc00d009e0fdc0a380d1026240b40ed8499026a1c3c05881cd01be))) (q (q (ReplayFast.packedGroup 6 0x540098de32739170600b8013002a1704bf58aba8b832e6c8a9803d22aa005400b80130d6a2b0c4638acb1a0e2b344f58dc51b2623945148615010e021401991f321ee1b5495f92c111ea3d1c0c182ed0b3625dc4228a2b1582441c6cc8b8f04a2414c204954528ea170435b4845802a005c00986b5158623945148b9b22a600f48aa88c7159a37149608d93257e060c36a88f505da021404386151e8e166c4be8aa51d26292c4d7897914662b4c54c89eb0f0a00cc2028f85255612ac91e84d721ce211428085708d6b239451487a9007a45545cd9153002e00540098087010a00ccbf593b1118e2b4c5658a991ab200c42028f85273a24bc498801f155a2d3c9828fd115e200ac30d8d65074203dc38c850510e21ad2018c8e51452005c00a801323e600c455f8d611b622b1430d939d11ca28a488386db0db2005c009801514562e6c8a988c7159a37d401e9155010e021401991f321ee36647078a17171a50141f08b212152355c8ab8a6d13da25e410880b72d89441e00b8013002a28ac5cd9153118e2b346e291f31e462b047078b8c9ac32e6c8a988c7159a37144728a2923e6005c00a8013155a36045608e0f280900c600b8013002a28ac5cd9153118e2b545428acb1a0e2b346e288e514521ea401e91550086021c042803323e60f24128905308b611647588ac51b6235840188aad169e29c438b8d810852452a758c3c91596341c128905308b2116c1af8d591aca3ac459c4fd19736454c4638ad5150a239400a80170026010c8f98ac51b6235840188aad169e505453843a19596341c12883c915a62a643d788bf074e0e8c0d8877d0f6a0a246ac8dd1074203cc07a922b12a644ac1864d99877e0f2450b8abe9623364c883403da73a00f4a61471f8d9618546cc403d9736454c46390f711ca28a4a188aad002a005c0098043007a295c9d1892f003e1c7c6f18aba8e3f2e6c8a986cf05ad128e00b801500260d7c94d403d89464a4453887a9159635645668d9323e643dc5888b8f11ca28a4a188aad1736005400b8013008600f438f8a6d25662b146b08ac30d9653cc30a8b8d0c66378c1f580b5258e0a7e497829e8e3f47cc87b8b11171e23945149431155a2e6c8a98017002a004c01e800d205a0fdc0a08b8d0d061a3c05a83c5158a2b0c3658df689474a445388acd1bea47cc87b8b11171e50c45cd9153002e0054009803d039a4d1c536800d07ee2e3459083c50e3e02d41c1820d09460a9238fc017002a004c9488a71001a2e3459081e115a62a648f990f716222e3ca188aad1736454c04380850066525c5268fd1286e5a5456187ef158a1c7c799801ea68f2b545428acb1ab22e3c4728a29155a005400b8013008647cc9598ac5282e358438b93471585525e5658d59159a364c8f990f716222e3c4728a2928622ab400a80170026010c3f4943714da07ac9598063158a123c5c68d6129e62b0aa1bc7a923e643dc5888b8f11ca28a4a188aad1736454c00b80150026021c0428033001a09840f08fd12d2a0d3c5618ac5003e1b2cbee5291959635644728a2928622ab457a8ac515aa2a1400b80150026552c38b892f003e3bc45a792909a67359430d8e7d0a063cec3928d32a86324c4a614b9ba73a24aca614a1788de0eea0f1c0dd03c6050a4d8c60116d51c0e3438703227d1ad656a8a850eaa1d5c56689eb173633e42f789b1142e05d42b886b4a52f187494b47ed91b21fb44a5542b8c8e16b47c950e58cf614643374d3381ea34cc3da87b310e243927f0c7011fc112162428c8a8203147c3358105020239ac01f540b8cce071cbb15409aeee5d8c0e3866c9e0720ac78153fd818618ca9fdc3ef241236cc9f3c27120914f964958c50a49b523425252278cee0fd4a1a80df244e051c0a58937249906f61fa8f0b215606f4bbd53b987e61f6c46c8fcd1c7219f433b8c67194e4ee449b8c50a77331ec2688cab0a524f929dbc5191df246b42e89766a75f42549d6d40b0f894e9e8899123020a52da9d2ccef0a3e09ac3e885db30064ff4bb78fb927f65d02796cf2d118d4e1605a80df0c66322a9adc3e714054d2e2b5887310214a9e272864900e61e92949c8cd1a6e4c7221fc3eb087d2e664978ca6954f2e644728bb0892337146c98615258223d431882ed0306166c749895f00be265c51a8aa7254e4d2c0648373252612444f6534b800e027493184d6a54f364c30a86310b3627ac26884c5108a4a4c064809d013627b44029474a527364c318859b224e0c144a9528f800e026ca3a91e324a317042b8524f8e322dde61788e5183d22c64588b76a4535714b6e52278d2250d4675950f25f248962d687109f07425428f916b0f9a3e0c10282972f094886344918ea3d70aec208511998a2314c82fc6cf18bd413e81e8ce4a0932bbc0569496a0734e646165037803a4262815c4bb24a13ffe3ba8c589fdf44644728f5d9eba5b9463c4fd99fb233927e9cca1195620b46524fc796ae32327dfd2bf0c6a3e3663a84d119893d76b728fc69c97137c2898f431c953c96324807307213a8e62f8e598daa3132725d24f2c4538e6493880e8883110420f4611950e1844040940e9c47171cb31450184a2140443787b49c1721a4700c8e319ad36aec1588d89b4324dc6c2c91f18c1344636492d6954758dc0334a878cee47ac6a540e38c8e) (ReplayFast.packedGroup 6 0x24041f5838f24260c04432429d91ea3392020c041120201ec411844710a623a43ed848d296210841f588d9128224ac294829d0c9a1a040298aa3041a331c63b8e5b2772134430a863114be3494881429da0aa33947ae88f715c629a4b468c9c80832404411800d00821f6cb9c8941125640d2020c04100f624048f98853104623a414e42a1a48e2c8a14ec43728e6162c210800d06d209ec14e8025054213dc4638acd15a62a2c6e289cb1e9a23dc5d68b8119ba31d46628cab1f1a311c74191030c2a592445f87770ef2088c16e82e30822105445288a902ae056418d85e719f513de6708ca90c2a49a214ec421001a0a74150861519524774655429d853a4a6c8ee8c868543321c8ee8c8880830facb5280d10082517403c4041808201ec006890123e6214c411851f1cfe238c474820d054225044fe42a19eba48ac69b429da53649a44638e45159a364c95f8f9880830fac020888d05360e3a020d6a501a202d403d800d120247cc42984f707d6206c3df87c90fb609a413282a100820a7400996a70b0611cc4a2867f1eba48ac94d4f999f32328294dcce119123e34722529584ca082a151c2a330c54a46446888f00250a6e3df829b0f9149a666d8cc31bc63de4639525388d2004a69bcce118ea331464488c71a6e440a915cce3195a322cac18a2ca3e7018c030844701b6550c4325155a9ba1efcb579766853b09a414e8f59002544ae3e085db11313e465ea83cb185d169661483cb179d0df6338866b0a321a92153c1c91f2101ee1f5807d0b5e16942d8965700f611241c7822d00f25eec26094dd127624dc7ab41df994232949938ca680f701f42d785b12cae3d0c1f5807b04ca08b410581df103a217a0efc7d7069e0a9a03dc07b084201f42d78f430b4a0fac03c97bb06fa037c1c580531546077c3eb925283bf208c42f88e303bd2a8e1f587db2de91f1ea5e94b083bf338c4638acd1b8a23dc672407b80fa16bc7a185b10b4a0fac1c8838f245a036411680792f7613043e3864309f21474a6e87d70fb60a8c42f86a311c623a4551801303be1294236807a95474f8403dcce3118e2b2c6ac8bd5195a30bc64e861b1d3901e603c807a8f8f0fac1c7822d07220364916807d0b5e3d0c2d885a510465eec260864329ba2a8c42f88e30f8e1a2481ac8e913fb415466f8c771976339482789fc8f8f01f42d78f4307d648b42d297bb0b62190c1c880d9071e08b426094dd00a6619c28e801315461a8c0ef885f11c660fc40d8ce30f820a54252845717aa30bc3e38c9c954738e44a186a280fb0fac8239473154501ee03e807b00250df61f583911b6e01cc2d7864881630df46729625129202c44118cbb19c6231c5668dc51fce54fa7e8d5832ac502c63eb834f1096589481a8c2f10f6338c45d8fd1048e1efc27c85cd0c1202c48918bd5193a0f2c07988cb254a2b2c4609294909721ec032884b1176167c475912b1041454e36a8c8aa25744748f7507f83ce41fa883c18724d141fe34a902ca06b09ac7e8c7d723dd3e1631388f119761214ab18a5d15c63c8a71ecc8b0daa32b26f1cc870daa32a2442c8851106004a6ccd1830ce1358628b90349a7323946464d278e7a1cfc28c97990025024e1788092973730dc1af8c1c971f0f6c8554b8d8d0e44fa5a7c35f114622942f38ff72a8a4aa467c4b3f98be2c8646d8c60958b3164561c8e318c12b064968c60957f349c46441019c6e04043344abb9862239c6304aad9102448a555d495119129ee102827494e318549e44a6da8765a2a52bd2f92a1e16b4a134a4d8432001458c837f030641fa50bcc6111ca3142422c47b08fa50fc00941ef809e430c0838ee7037e07ba402d803274a09ac6778d39038a0ee235ac8050d65128e01b803926ca2d3216bc7e91c21021e2f886cf12c502163f28adb09d64b742b287692335010e23e8012807b16bc321403389a22efa018c3dd0721007e33b85190fb23dac00bd04d2e75005641b8fe680274e7400a80170026007c55d89252985007e251969f0062295c00b94c30026005402194d70f9e29c459f8867149a007c4728a2921ee4e8c53d8845007a45545cd9153010e021401991f3118e209c16b921f15be2b4c5658187169e1b542ca85e71e9a356456191c12b2236c44bb8339273a2b1467c861b0e4a196407b80f1157e29b41f08a168947530c00a8013002e293400f88e51452010c0188a5721ee4e8c53d8845007a45545cd9153010e021401991f30eea20944668acd1516371479f8791171a087410986b527623e047598187207625e486889ed273a383c2518b8e949b5f34a614a2b8dce20cc47a45f7af7e18c22e0c0470bed00c601894c2853f36cc12f40319736454c8f98017002a004c4728a290b8221144668acd0062186c30a8ac5158636c49ce8925053d211601e91551736454c8f98017002a43dc009884480632e6c8a980311c7921166cc939c8063005c00a80131736454c2e08a4d0ee61ad49d889ed16422e34545803d22aa021401991f31ba22a64018931d1afa37844228abf1c1e56aa422c77307920944779836306c22cd470385c709522aac43b4031802e005400985c1149a1dcc4728a290d6a4ec44f68a8b007a45548b08dc51b26021c04280330426211456184a31f0a00c2422c6d5257e155c31884cb0f1a60e447e46b5802e)) (q (ReplayFast.packedGroup 6 0x1cb471c87db0ebe252c1f988ed02d61b1ca508ced003a60fc6db85ad22aa559a0b8c72d1c721f6c472817105f6018c0728cec82d702b40c6816b19db33b403c416b815a1d7c39687db07e638e447288ed11be0074c1f816b0102559ca6e97668ebf0fcc39692e10fb638e447688df0ebe1a4c3b3894100a654bc03c82fb279e1b1a17dc8e50af205c2056c3f30e5a4b843ed8e3911ca23b446f801b015a1d7c3498767128219f49e786c70ba6148cbb340ad80320bec39688df1c7256cc1f988e511da5af467b80ad2956322c66c8cbb1892331c6178ce52ba21dd41af8fcd27963272bbdc77512c95af646f88e50e5a38e44a583f311da1234a5895671f9a5742ab3d5b319b232ec6248cc71fde30bc67284852f4d0bee1f9872d25c21f6c71c88e511be019411b956728e60bec4a582af0d26014a676c3f319d905c6b5e979302e15dd628f87bead7b175c44c96bd00fe5e02549cc7715263342940cbfb06ae4a02bb7ccdf19ca31dc7bc8cc6a5032f749408c58aeaf0ce4bfb90ecaa3f1f9ca8f57299976322c6568bd52e5230ba019ce850c6200cc5e45753977a2fec1e68bdc9e233c44960574997a63a1464457438a525cee52e9497a92e3132b7ad6f51965365e6268bbd17f6365c6285737904e021ab94c3570e3d4b9e60692e7180d525636594f3292a2f2496c8bbeadeb5bd464154b7a96e322aa0bcc2f191632b45ea96ad19b2304c3659416ad975b2c5fd549d8fce5ce4b9b83f329395bd65e68ca529e6302ab78c7db189a53cc3658bfb1a42492462a544d8ad65132a76c48b29d95b965f2861517c15b860e3940f0c8d5abe64e861b195902ce0598078821331241ac8c12807f042401f475399761d4c64556adb062322aabfcc3518f2306cabf8ea8a9b71a043ec8519234a177490953458d021f6428c894b1226236433794db290a04141ff52e797fa4b645ff4865821e041c08683b304e609c4888801300f221943df9623097a520c260947b0ae651cc033934509492196b52807900262214a4287b9111a5abc2ee92e710ca138c334948d047a51cc03386a503ca1292b52c0790026513c26f96aea0fb1f84b944543ad5a4164b52854317b624bc12f49698c361c64367907d1e462b8c56e8a69139200ac4b486b6ad8b420c0154bb59b8a27ac47c86b70842053420f4543ad5a2f9c82b905908ca0efc5eb83d1176a42ac5f196c517ca51e40748542ad8b5ab4b6256df893622eab69c4e50f495b464708bf2ad4b5ab41df905720b22f5c1e88bb52d4a5b16472825f11da2f6ab52d6a521562f9c5f28be30e322f5cb528e412d8a2fcc492825f11c22f6ab62cae315021b3c3ab88f91e46073421080ff17b55ab682c893117e90bc641191dc81ff1294b56806105e2107c4768e6128f203fc0b656ada8f60ed2b52c46f17e95a7e4c78a8914b2354cb4ac37b0c6900ce0198bc0a75b4eb43df56838eae5f143aa567d80a259ba831d06311ca304ab3ac0530d3a250492456498e323d12924c3f30476605c15782fd249123feb2488d88ec71a141fa8f0b020e23fc0de87630cd5357e06d8d5ea49308ec924566f802e19a2b2ec6810fca3be428c916b0ba25ceaab9c01d2ae507a60f488baacaf036c1ed83909fcb3f9432d565581aa01e2b24c67d1295426e424909aac6f1f6cb9c470b8e1616cc04a80830ba258767068820ac270f649d594b0a9bf0f94a6f55ab99ca32ec656904f1fce3c449375535a1da2f5206bcc4901ae0da4331825e81af3124313935b185e56ac3cf87a109da13941068239045e019c03c80d70c8a1b243848ce5160254d4b0955aba6b630bcadc8c7718920d643c287ff1046193c424885319ca337c2138f5b15c62b9c4fd8a852b561bec32280b501ba0e04b09c3c317a956e63469402ab5760ac50186890cee32ec82790551de1235e2f888d6819b04a409580990199563e2ed87c521325754ba95107803a0064b6887b90f4121fe43e887f0025387e1238251185e0fa408383b8870f366c5668df51b2603141e8883b070e391470f88c1220d0e1e06283d116321e347478387030e48e26edcddb11e955be3ee83e711b21a4c4a554d390de534c451556d92aa13244bb5029911a40a25abc6550cb61c645ab556987be380aaafc0dd033a1912aabc69107ea037c0a3554b8a425ddc90255398d2254caa9acc8b0d223184a99c3fb11b1542e36498292079535e39694c3b06652de3658caca13f427c57a453da99220ec29e5363917a185464f8ca71956319c9b18ca0a93b3f3402954979d0a2ef2a4acc711a423302a1fcc4f18a6316ca1bcc4b1e8a315a68ecc4f17f6305c68e8bbca86329fcb0e54278e7e004a55ccab90ea9505e3bd83571185501606b8078a7db29a452e8f5d2bda5d1cb2a53b987ba4bc403f81c52dbd07ae9a281eaa76332ec9cec92b18a54b2630a92bf0c624ccc06180b925914d1e3678ddb1fcd4b7647493ff10414b564718c58a18f1df486352c7ad5a3112954c4eb27d94a6e39a92d4a4d3147c915c6690e62484e336940b0cd147cea03949ca06b1cd43358f9983761dc269bc7a10f3e08f4276806695470384382864490cb007427291548b071f3c27bd7772ec50c063e8942c8083010447489411256240403d830110a20194ab4882319ee0c6e05a8c8b0a5232b430a863314ba2b8c14e43018082) (ReplayFast.packedGroup 6 0x35c47594c3063623a442788491046316c6298c4f18a2186c38c952f150229fc5348dc527ae1b3cb5e552f9896417c937524391d6490aa61c7e72b711e5e05a92be81af235c42788e911c60c6c424882319be33946098cad01ae1e5c64586d5298623d45718a5d257e03145ea86850d2e5592a61ccad19ca1b5463b8c1319a2337c47a8ae315ce297454286631976530c77894f30e2e430c5ea47979826035c63b884f109223a442988232a5e1e5c5af97858c4e5e1466f552f8c4e304c06b8c77109e212466f88e9104654bc46c97858d1256ac72d552f87c6318206bc8e9195a213c41187e52a5e1a3447580d6aa5f339464586d518c23dd69ca83e31c3a3dd474348d791ae5b2c18d88e31586235cb96952e91af2b0c4a088e3109e2124474831b1046097c46b578395ce2a143ab8cba91af235c672552f909e208c475952eaf0323acacf48d799be304c5fa8c77209e235c65d55ff98be313caff8fe6aebb22f47795733999e32ac65c8c9b2c9231d2a1fd43f189d5cc605a80e9028d5b2e3f295b8ad7b52fc47d558d989e14a4a1fcc4d18a2314c38c943eab032ef45ee83c7182d0c6e471831aaad708d4105556794ba2b8cbbc530fa61e313218dc853063660d418d8853109e21244a586891545559682a95648637213c474885110465084630947312820c6c1c85561890a32eaaabc6df1d0954be6728b479892322c5ea8bf518260f340628b46aa4b31242428c8b17aa304cb7c8c9caa4746c44a554dd848e4202a6dcb5b26d601e2723ce47162505960b28078a9435c04b2a8390a487035c6094ba58c825584a1d49c583ce1a543b84629917a23d4314878e92d31c6491445f5aa4a548a0bac64d02ea1a3cac48c850a56046c4b48acd15962b546c98d59150a2e94614929919be239465387190d964f445788ed90eae49ec2dc85f502fa07544e28a54a44f46bc76e87570eaa35340ea85b9137628dc2854ba587c225a45658d59244e03a45d252278e9619349139860974b0edc2378cde92d33ffca5041759ffe336c638817517de25a41e488cf159a2b2c56a8de71b8a3564542924319ba489c5d252b986ae086c1c14ba58e96193408d8ba5165e329cc30871921721b3c7f380f71ed223e43ab82ed20dd490e4928cde92d330a41f08fff19b61d2c326811b118e2b2c66f8d5911ca329cc3080e91c06383c6218c0d12d2249466e417582ea337a7edc17f030e1d5a0bacfdb18e23ffc3a5864d02362e9459788e5194e186c38c892519ba1b3c95c94a1159a2b2c56a8de7248637144f58d59150a3f9c47c86b730c21d5c1768175135e39e2a50c8c719b54ebe03d9816a5732394653811b18522c942378c43296225a460652438d9e1c6430d8acd15962b546f38dc51ab22a147b488f9253242e43ab842920dd3f6e6388fff19b6332c4638acb1ab22bd49144eff86ae3f6a0dec10707d2015477f81bd2b1927d606f83f500aa50d408c876b257213b4916924307250466aab83f50d223c5c0dd89f52a1e04629a2c0df2b59493e34888d8a453329c913c8e519bd343e35b86b302ee12ac6875221aad61cb28aac3b70292051cb5380dd03d940de6428ca719ba32d43678ba516f22cbc6c984912e8d3ffeb108cde9ecf1f640b8476b87ea1a1497c92270ed63c5a6dbc01d0a3e4eba6bcc7d91bfa24a448f934499ef0fa434290c319e235e45ad8cf69af31a14678852121860724b9843b3aee2176cbbb83b29a2752ec23687c509ee0ece1d994a899ff111c2524cf7a9ba199c7dc4ced83925dc2547c6cb09a22a3a24dcda109351a865178a3513c626044a9805f05b61c74311917e85f71cb446c88df11ca48a456d87df2b8a190c3648cd919ca334463b8cbb19be209c2f896e312c502b606f923e812b025405688df10be0bec3f8807511ca237cb6e8cbb2b6660943508c9d25ae1b2447a8ae51e9a336466f8cd12f5231da350d5b315250bee46f80ad2b66239435083bf07e60fe460982fb244202d467288ed28bd0bee46f88e505f61a8646f80ad2b66025447286a11976126c64e88d90d1a2a4e66c8a9319bd1a86056868911b1126e33b88d905f70fe44a54095815a237c47287db02d60bec346868900a633b471c83f32a5e217c4a5986709360abc1068095084233646638ce50d423aca04acf67046e01e41c8943b01c218fc0338cff012a5d7224dc8e5093644ac14a838e99db02b40b582fb0d1a014c33b87db2b520fe409f826b0fb602b417d86770d1a05ac02995a907f204fc12388df11ca33b4157820d19b22f546098cc719ca30bc38783c3263a35e49b24ced815a0bec33b88e50fb61a340b580532b520fe409f824711be24fcad983350d121a3466f8bd5182631dc6178cbb0e1e3af41e1973326c904fe81b813e8ebf5b2c60b45479842493c60e42fba56e0fe4ad4416b8d220ff495b40ad9c7205ac05683fd0e5a3c8434b92b682e3536c6fe416b8e5a02b48d8893f128205c2056cb1d015a1cb447288df05f6151c3af956f02d656023afc54705f6237cad980ad17f631546268bbd1896134462780c50c263ffc689454785f62394790867d30590bee1fc8941015a1cb447288df031656047e6817191ca237cae8416b8d2660b2056c72d0fb6239471c92e107e602b43af816b2eee6084bb3869d0a8e144ca97807882d702b40b888df11ca)))) (q (q (q (ReplayFast.packedGroup 6 0x9e61b08278af8b0f946dd44f78cda19a408284f69b77041c6dd5577aaee56ccbe0c92f1fb15ed6235846d002552f6a5e8b8e869b0d3403357a986be0f249f457a7886e37241eb84651c060ed4bd1841f064e0824c048e2caf475e8c0e08018af47475c0e0801aaf4319cc2908668af3300ac61b5793a7560ed2bc1c4d1117a4c84741821f0442086486a896f1d2616742cb86390a72031402457798fa2083abb5cdc51f6d371e4638dc71f6d5da633f8cf0aeb31a2c32557498ee62a2c6e289ed1bc20dc447b462f8f1618bab6bd6d718912b861f48ae09e1f1f64787574787ce2012ba1c6810a322504b37805107f24ada917ce1d2cba0fe40284e2182d65df44fa449d9c4243b20f6c3dd15d605ac34880df268a48bc02a814705fe50d478b810300ce12740f689352b415cce1ee8271076a356cb97c1c5022508fe102823e94c718d45318126ac6b1464b1a41bd8d0a06f2b24c6cb2c915c663f28e10adff5c8c70856a5829e2582500c7190daa280400a4305860a311ab21c8e905f557e66198af5186d57b610c951f24154f6e13583bca30717c475f88a90b760c3c4c04d0f974e433c133918297231a046f280511df21f6428c966f0ec24f6a182cb070c2a1b2c31988f9030618c447a859b17220bb44be8aa51d26292c4d78b510d6e1acc04d84ab1a1e056caef81a31e561d5c53f8305288d577e30a86b70d664a3c0ad806d0ae1576e39a810521c956e637480c31dd1565e138803eab1b0054621556d8fa204d499644919b26124495f41ef87ca1a0c0f7552f86ba02fc1c1551f917a230431649d793ae0972890d1210f221e3c10c956caa0f214c69b53bb81ba216c3cf84ed09ca4eec0335295845e4a52a76c1af036a577a4e3cf5b138e48c2a69c6752805205640a881710da21acacb54c189be5eeaa54c7831025521603c8648a90301ec90e51eb86be25644aa89852a8a47aaa29c68f28054ef611e84e924814eee11980d2a76700fc9cec15f01654d2e1ef983ea55f1a2c322902ba26e034a7eec3510b9a1cc43344fc59e361aac47a452d8a5a18c27d0ccb90be23372796cfc52e31343e0128d0e8a7b017429e41bd99ee06f2725c6272e8d342e45f8d0a9b5f1dcca694865804a60e22f5c01d1c9513be36f8f2c82db00748154167803a547a020ce39008103663bd934a80f3036403c416382c601e20afc15f00f104560b38078821b043403c40cf819e01e2069c0d300f103460688078815f02bc03c4097812e01e200dc01b02d9006600c816c8223006408841138032044a072c019022903564878247223603544328fa1041a514c1db810f0026518c19080e509de24bc4938c5d0bd62ef25adcbf3292231d22f5cbdd2922312a277d11b076e238c46d810f09de236c5ad8fdd11c617ac6d78ccc9fbb23946f18929277917ae2f5962119b517ae7ee85eb12524e727eec74b2bb624ac16a8ae51e9a4eca5add3bb19c113be47288c5118e2b345698dc5153213bc49881eb0d4a14a425286692c86108427c97ed11f24aba072c0d528a60edc0878b5b11c6236c009946322364e2403c824711ca38742888fdd09be19ec26085290ace1624031907d01ca0e442109481118e590c5668ad31b8a2a64bf688f919ae345466e5481990e333465b8cdb19c25da466a545388fa37e27d0d325172a0edc23e94a890cb08ec133932529da0eda06ad11b2712020404180d50a2a5304b528fa1047609da06ac0830102446c9c488e501aa043499280790476238c28d827711b6521484a962310ca3174277c8c7159a37142778c5ea87f2f9436a8be0a29b2f4c5f98def18e913be16a84539d46314206ad11b00a6020c0409389076e5204707866b295211e4978823b071e035449388d12eb1035611d838f271201e4b5d80d50d4a248cad0845309de520a88dcb8f020e2e9c237847d08f611e4a408df92a0e19ac83194a90d0a446c13b972f00f1446e11a94892e02514c46d838f01b62184ad0911aa0c71454341866ea00b185436984cd1e8d38c68028ebe9a630fac67f4cf3909e238c672470581ba1c147184a87809e33ca18dc8231092213c474831b01ae27f43ff8a87125254bc626952f0a524534ab288f515c6297469896e7287d34c67ae86331a62418c7428bc320c63a1438c8bc4aacb32ac65c871919354536a9785292ef254bc62d85291eba2b8c52e914d18225cccb739748a29b2b8c5348a5d2a5e316c2948f5d2aca18cc8a68c052bda0314b738bc6a29b3d741cc8ae7150a1d542f48ae314ba18c45738a852f7e1d5c3198add139229a46288c4f1bb61adc015914d1a9a2af42b881ab01f22684528556595c629a4ac696e72bf154be1fc892b0a5254bc7ff956519125bfcb995565aaca472c5ea552f8a523d7467288f519164154571978314ba2af4bb54a87909e4f1c06b87e72e72208c42788e9063627f4543952f125631345fd8c5118a618547f3974315c554be29487e72e7223d45718a5d1916304c6568bd529e632ea543c0d70fce27f4494884f1092250447f83bf11d25ce418d88eb1b2d27f606b87e70636214c42494c313fa5ce433b80e326b62a1c471849b0e0a48d4308940f0e6a48124fec0d70fce0c6c4fe86891252490a4fec0d7298623a44278849104654bc49589fcaacb337c82a8cbb195a1b3c7f38ae7150a1d542f88c76aa5f) (ReplayFast.packedGroup 6 0x304c329ccff18c1054e1d48bd711ca337cb718cd10fb231dc6638cd90eea02545fa88df19ca217c03a95b32dba4b5c32486431976327405a86910be22f5402381531f0225945718ae515ce269c5218f4d150a14dc75e8ef1050a194c093415391ca337c66c886d10d6331c3ba809517ea237c6728bb116762e14ad986a70dca1b8c4d4878f0f221c3c263821d166210844bb80ed0c3e570c67c8e7515ba0d9c0a9897e93531b8c37285f115222a2c5428ab51e0625dcb5b90848e1f1dd43c88281041a3b0460943a997ae239466f96e319a21f6463b8cd910da21ac6638775012a2fd446f8ce517622cec5c2885f00ea56cc6178b7b2dba19243218cbb016a1c3c34885f117aa011c1e38127134a26a44d189a7151637147a68e3f1a0e2a04942879111ee23d475e8f030a6e42140c3827d23fe0ea25ebc8e519be5b8c66887d9198e33643ba809517ea237c67286c916f650ec4b2820d043e304c630844507de0e3a5bdc8e511be198cae849db95a62a645b948ff8f9a36da2ebd86f0cee1a0434288f119162f54ada95d12c0a30bc47a87cd15c627ec63085d707f223fca168c1291ff109c9c045d78d0a2f54c378cdf0d0231dc2f886772b6a23d45738a850eb6074c77881a915ca3d345718a4313b623c4b0295d10f9a30bc66c8c8b17622cec5c28db70bae2fd46a18cad078e011c781820d0e365d5c14945d78bae2394c3786850e5a1f34c108f6711be5e7c47f95352efe585cba688f50d8e2b8cb008a4319be13e45bd48ff8e5a1f342eb8db711ca61bc34298211ece237cbcf88ed0986183c363818d19be2f5c47f8cba97af5b5c47c82d50842586cafa48ff91ca1a143968f6715c6290c7fe45d791ca61bc342872d1ece5d1c9fd85d717ae2b8c52190ba8baf2e5c33b867d0ff223c4342868130e21f34c1087f90f9a23b4a9a979f2c2e5c7cba685d70d8e42c49e18fb928de4cea2ebc7f90f9a0f742eb88feb0e323c4ae857a789a22dfaa9ac7cd0f3d42ee2618cdf1ffb31dc5fa85f12a692f5e33b88ed2dae19f447886850d0223e447a8421104623a416a95f52b66175c01888d125de1e7a5cbccad0d0a2f5466f86770d021a14c3793fb18ee46342618c8b2b065ab426684d117161c5c5cb8ae311ea208c85d4b9797ea011c33b8c8b0be21a1452e8a4329e64afc29b8c13016a13e41ee9389006219c40868c6109822344223975097173bc45408a7f14ba290c6e289eb11f223d479582ed084200a435b86b302f212ac5c58b971ff92e2e2f894f3257e02d40188b8b17ae017c0238a510a6e16fc2b8518d991618543188a5f1c7e2f545fa918d19bd351e6a38570abe34d8c31953fb8cfa4ec267fd7a711dd175e1f185d70102043cb2d45d787c61fe40f585d72f6a518400945d787c623b404187370a4219c4992948d19fe53f42eb86c7031a4f0c223803099ff0f8c47693fb19fe1f34bcf95f0b0df19dc33e88f12ac161b62108030b0d7341473e4f29af6a004cb5182671e512d4e1f68b529baf0e4c11e8dd70721601645188a905c60c3c4ab57078e32285a8fec359118e2b346fa8dc50c4e3c8c7ad90011bd2208c41b883d18aa47f40c286db070a601462851fd98aa0d644638acb1ab22b4c71f8acd139637d45858b931d2625e44f18995139e5c1c80d91fd0c3a13ec85f570798aa0d644638acd1bea0e041c283cf041a089497181f918a2186c85f501b8196001480d51fd86b22d5458583d123f60dfc4a9820d03f24b8cabd8c5089f713ec25791fd023e14d2b7fc7230e4a2612b21c4eb0fca1a342b285610b9a5bfaa09c5710d65339e1df92f9246a44dc6738e4901a5222e1ee8e172c861fda148cc5318be2f744458c5d129e25241e988c70f9623944408acd15a631449fa96231b8a374471f86cf048e13e447a88230521222eb838c5318be316c4a585f111ca3144367986b10ce222ca098c58b0d7317c62988e518a21b3c62d85f117ba011c84a84f90a6e2904c34cdc530cf238c16a5865924e316a227cfaf089e6192016cdef005a5242c32cfaf047a0e54384cfaf047a1c2442d86410f4944d638c91350055618e41d87909ec71b3c7b145e38e361b342f18754a227444c34181050b0619a2c30c685121e19aa697cd2f1a3d0aa611c82a885930b244105031a69a2e8c818585fa81e5b342788646b0b333946638cd12b0632b43b986d51519615e41b8cc6b0ab2a743568f1aae2721c4b8943519cda0d42964c6d52591614e5e280c518f5613e083912f22260152c26c6cf0c364d1c40593c89a232a2c6e2878f11ea130c68858498c361c940788658b087509ca779275002560e61f880acb06b1b94746583381a258b40a358318e6253ba919c73524650c663d983190f5960b61ed922cb05319dc1f483dd01c5607633b88d91c2e0fa407156dd80ea5b72c05c25920a553d606981469ddb1a0c02783451dda076c861904d00253f6e38c86cf159a2b2c56a8dc51ab22a1447c82ed1fb5509e39e94269fb727ac30d86591fb61d5c04489ed0d6e06940518e93081a53d2807c6db201d5f063648e8caaf7186c9464b67aaf62d9c47897c0afef2214891438d830204aa148c04705220e3429b57ed8fae09ac3e157eb91063582beec07d27c20f7c6d9936b021e0434009851b09c23772bedc73b0e6e004abe6c6d5092158ee08a963b11dd)) (q (ReplayFast.packedGroup 6 0x29e41488db71f4e3ff47bc8cfe9ffb30bc4958c169f4f4f946564f798a561ea430d8fa712563de27d3c61b0a561ea459d86549f07186c7bccb0b0ca9367e5fa892b17b9197e27c865e95232114a584a8f91be339253ccda1278d282e34695048e4f319464d8c791ef23242148c2910066313c505829110ce3ffc6db8727123e239453c46558e323f9cc26934715c60d8c1b08a6920d6195253ccc5918a2314c6258c5f20be5c1c9378a8114fe29a46e286551f0213e484a8c5494170a44019872711ca313c30d8c5093532604bf391ec8e4f0a44630429787d2493a148c0331b6e3ffc08c886705220a5c4958cd9170a32ec6458bf5193a21b4435872718ee17c449b9095090a33949b784f91e56290453f8ae30a6e3bc43ad8a5d008e1c8493c8f2e8e4f0a444959754852f0a4449b82970e4e36dc08c83f9126e00cc1488fef1ffe219cc01892b1b7230bc66c8b8518ee32ecab08c8b193a3394609869d10da21ac2f88f2b26de046c5718a6714fe2974c0f875b2e423cba393cdb7126e00cc1488fef1ffe24ac66c95d12ac2322cc068ce4852300cc6db8fff023254e4148892b18ee2f5464e893719ca56d43938c1300f6487404a95aa8e4f3394ada8fff19b221ac4368033193a32ec5d88b3b170a36dc43395ab0d4e025484a9803210213e4617824701e6282c1ab83c3074e1c8450289811b8a1c9a4b2c7a3040a42c2148c1191b6e219ca9c8291212a13e40198fff126e24ac6728cd9170a2cec5d88c7719762f545fa8c9d10da21ac2f880470a6e290471f8a431b8a2a0c55b8f031ffa421439089810e4f424c73a4291852224ac5ea42918e4e0a444958bf48e4f24ac63b42919b6e3ffc08c8867008e0a44393892b19b232ec60985f1126e0fbc67287bf09f214dc19f8a4085230a44393c92b198d0a4649b892b1976087c0198fff05225bdc367977b20790a465538291304632aa148c21f125633645c28b3b193a21b443587751e7e26a44b240339b6e1ea47ff811900660a4439383bf07f60fbc1fc974314f224ac49b8cd9198e31dc65d8ce517aa304c5fa886d10d62d2c5bd8e7494f325040194727806636dc08c88671bfa250408c8dbf006624dc148829792565742148c03302320a441fd8dc28523219c08c8db7006624dc84a84f9128245ac3d48fff052236fc49583ef07f2336463b8cbb19ca2f545fa886d10d617c40238b7b0a6e32b45208dc511da57a2148c8671b6e00cc49b894122d61e1432687a91ffe24ac66c8b8516762ec463b8cbb19ca55845ea8c8b10da21ac2f88f2b15c62b945738a5d1e9a2a14778875b0352074c4c0897b14f21c9c30a94f31eee4ccc2618e93075251fa019cd8518be36dc08c886700660a5c6dc867d129636fc47285291b8645ac16a8ae314ba252c472805318a2314c6258bbd2de20a4214bc033023223646db811910ce1efc33286850cfa46b40198dbf052e3c8463088db11ce2444ad9852917f60edc54895670ebe317c7d396f528be3134a4a9852852f36dc019811910ce1efc33291ad2eea1a1433e87c11b7e4d9c54788db11ce4f3c05980b5052d2a3e33e8119006636fc83495d0852f239446d85292b66559caf88c4c80670a5c6db811910ce2a3c0198f830f8100ce5478c611252361447282970a524ac462c8db710ce56cc5488d9f223e4b9cab38c4d26c600ca88fcd272349367e9588d8518c223944948297151e56cc5488c591ffe50d4bec4a918a522a446928d9f15ca23d46558cb918222f4ca798c88951f31844948d8511ca0a5c29492b11ffe3164435886d1b6e219c1f9946f2b662e445478d25223e2b94b05546fa2d60fcc494946e951f0fcc14b8c61125223946c292b11ffe3164435886d1b6e2e4488f8fa6852f318414b890f1a950a5e6308db70232219cbba87c1235a361449488e525623ffc62c886b10da0ec414b964704ca0ffc5de8c5f18a62f741488827151d0a5e33b8c611b6e04644339775235a1f046c2892911ca4ac47c986470b5a1c44278971f0f420a5ca37cbbd05230a4462552b19b0a31844338db707fa0fd462c81192eea3ffc472892918a62f7495890950f821484c3081052b465a5a9fdcd271ed546863bd93c887530cec41f8ebc82a7034c0a1411982a6247c08c4153a0d204666db87cd023223940a983a882334fec08c903d9256336208cd3fb02325bda7fec719230a468208cd3fb125604626b4d2b318312dee02385f10d9e3cac5718ae714862a1429b90ed20f649bc778808909523ff428641199b6e1f34663877527f656cc5bd87db00aa1ea466f8b851762054c5fa8c7710d621b44a0903d2ba232ecad58f8125b625942f88ae315ca2b9c261821f134e290c7a68a8518263af408c8287050a2f548b681b31ad14feeb6a8c591b6e1f343ed8c5b27f6314ca1acbdd25634ac482fd05f18a14ac662a8c5f25622fea9fdcdb70f9a2dec3ed886b10da314c88fcbdd2b66317c547ca8f21771b3c6284a8f80aa1ea462a8c5118962e4c5aa8775151e00542f88c4d15c62b9c0568a43150a2ef49378ef122da3ff638e8d68815b0fd4348943501593ee6b718cd09b6f3ffcbc6911f12565b8a5bdcfff16f633fe66c8bd7925631625bdc7d910d25c92387cccf19ba21a466b41538cc6336466f96e319a21f3466387750fb21f6c5fa8ce52ba2054c81e8965043e) (ReplayFast.packedGroup 6 0x31dc0238663197613e44078cdf0be214dc51f8a491c7e35544d68a8316e6147c2788647016a049c07494150cd515be66387cd24851586c3688f884131f1410493ac812b4e546254075a0d2198c66c8cdf19ca209c03a8ae51e9a046404a856118ed02560428c1300ea2b7466c856f17ea1fc42d5849b28d615046178cc7012a0d5c3ba96af131d16ae2b78bf519760214609807515c6297464595610b56025465694f3173e2f522d5d6e71d0e60ac7e6456f810a304c66c8cdf00ea2b8c7778a5d1ee63cfc66385412ac233944a58cdf104e3dd4b968c2f1d0e4c149178cd08a830b6cb96894a810b01d45738a8515ba27245728aa11e9a2b8c4d38f7317622cec5c28cd919be04642a08bf5010a331c4128d3f25e641a46728c61263a2e1c1f7820d04260874255858f1a925b5c15d894119761584ac888a318ee0a1c14285e90ade189cbe186a1242915be65d8ce50eea20945d88b3b170a322cab081890ade23643ec872d195a5ab438e90748adf1a640d98bd4810b01d45728f4d19b204640428c7720d215bc66f45618ac2337a2b7cce5104e31844a085619d7e32ea042d6ed0ac21a34042906905b51586b768bd50fca15045fa807515ce2a145718eef19b2337c645856119a21cb49828c2f1c2e1a043498c9d197641a4ab0905527bd158664585412dda01445ea87e500ea2b9c5428ae314d229742b796ad276e32742b08937128233948278cbb20aa558cb4684c30cad158603a8ae314d233642b08e170d2641a44a54561985e32b466f8c9d258a03cc82a865b0d2624d427c8ce50ac21b544f2456fa8425bb45ea8f67193a3fbcc1288df0a8201443f2807515c629a452e94012ac6252c26195352c2e218c2d58f0f0abe30bc27c8e9c8a831504b7983f30a820bec2eb88df19b201d45718eef0ca6252c6c696d70ade327466f9825104e32ec52e865515265474ab145d799b201d45718eef0a820bec32990690bad194e3f38cdf0d121a4c34b867d2cea31dc64e89f919a1175e66f8cad07e6150417d807515ce2a1465d904f12963634b6b856f193a49bcb798c768adf32ec6728fcd0cee175c0c596048a830fcc66c8cdf0232331c04a8825195a15047e68c771b425c2c67280871975150604a8cad0232336403a8ae51542337c6638d3f15ba27245718eef14d23dcc2a0893d25c2337c41288f10ade31dc96c9785191515be97096af193a32b45d88b3b170a5e2c5cf86932ac241544a58e772d1a2c94b6b4541993a33444fc8c771bca5e2c8348b9f0d26322c6728bd5140232ea03ac66300e90bee1f98a0280eb15046458cbb20d20bec5ea807505b615bc32a8c7719be2fd42f880470232336467288271d7e2adc521853709f214e42618eef1916197c3e68cd115261dec7798e5b185e222c329465f823231dc66c8cdf19ca209c75f8ab71dde197c6688a930ef63bcc64e981d185d197ebcf87a32a6a585c84782352e9a521232accd919be33944138cbb0fce126c64e8a932902252a2b7d06919b2337c67288271976304c7ad8fe71ce90b6e56d894b07f20144b21407599b2337c2a0906919ca209c65d8c8b17622cec08c8cc710be00547c08cad0d921b94371809517ea195463b868d0c86130c03a8b7f15122a2c54d8ab51a7a34fc8e09591114625f402f85e918c227a4528856f00120b6c20295e907de236232ac82718c23afc55b8ab51ee63cfc60983ef067d0bee66c8cdf0a8241a467288271976322c08c865517ea197c63b8ebf156e3dcc17d8cc71f023cfc36487d318250bee4ba854119161a4466c8cdf20d2339465d8db905f63fec656465f8a8241a4645865f0fca54e44a5465f8a82322c3488cd919be41a46728cbb198e217c00a8f81195a1b243218c6100ea54ca32ac54120d2339465d8c8b19be0ff432a8adb198e025400a8cac8cab33640b58cd10ef6337c4138c7715263e9464e8ab51a222eac663454199b2198c8348cbb19be4c2c672411982322504b6a8119823200cc148d6eb1939046653c88f10cbe252c32f8867023236dc1488a7911e215044d48c2f2b6a2cec66c93b10a5600cc3d483f915d63fbcab0829d19162b8c32a8a5d195a3b644768095016a4c0cb969524935355bc135932d0f86145cbda465f823236dc14885410e4224ac4728a79276214ac3d4865f1f4e31647c18c168e432114bb2454194f2197c2a093b08cbf3ffcada882717ad150608c8fff1b6e00cc1488a791b3e3de467f88f110ce21b44358a0b1fde197c5c28bb118c2558414e8c8b15c62b745738f771ee6297453489c9150a130c76c80b5135223b432b872112f6270478785e10eb605f40ea811b168e5ccc70b8f0d0a824252787c3e328325db428997b528c20ed41db95970025195e1f187550bc25064bb684f92f6a420c32b49a99eee2ec45c2886b10da14ac7d39055268e5efc35b87570ada026c0bb81a31351197e7f788f111ca24ac7d3905f22862b84b838c4d15c62b9c5de95ff14ba29a454284c31db24f443ab85e1023a197ca0c4a0b91e22bac3468a0b07c60f747878c5517f6239479f8fa71a4a2b947f34f799ffe29e44788291006636dc7bc88e519b230bc630903d15d60fbcaba503d91ca2cec5c286a7154e3fbcab088ed053a322cb6b959f15c62b941af977d14ba29a455089b717aa3b64c0f87831016203405c88149ef3))) (q (q (ReplayFast.packedGroup 6 0x14241068213147235244aa83672dad044e6638cd1010a198c65d8bf5193a044c49f8cdf126e33941e38d590d82091c1288c2f093a356c9b88cac8d83198c65d8085198e33443b98113127e01d449b8ce519be20dc1e386c1118227246aa87ff193a2fd45d88b850f664d24283850510e212746569055209e00549a386b7151a2b8c2c780a71ee615c456396a514a11b0664e93cb131e322c67596ae878f20dc6688a8915ba4efc7f384c3195a590439641138cc6331c5fa8cd117aa044c61783c704a224fc49b8cdf00ea33944748c9d197632b482a93730029044e64e86631976331c0898dd301d21274656802b14ce37146568cbb127e24dc66f801519c9127649f83fb91d201d2089c3ef08da0fec9fb811287f70fbc1dc92f1040a5732089c1132d31021624e8c1317ea198c04283fb18c21b04384ce3900ea31dc66f8cc7193a24dc33e8ce48d830fbc5ea8c7719761c2471c87cd1b7201d4360869c8e133274668893f19be01d4458953e8d8360dca8346978ca6318224ec49d0d27203c03a449d86d2127233ec8370cbf23a4ad543fb901e01d433183fb0cbe27d4bc0465f98c202143318653927e3fbc6458c9d18ee32ec66f8075126e3394ab0976f0cbe194c64543fb810a31dc3318cbb07f6322c630893f19be194c7f78c8b193a31dc65d8cdf00ea24dc67295612ede197e3e6936f14fe3bc432ac8e920a9194ea6b8cd08c2324cc672889d191632745d88b3b170a33443968cad15ea5f3453343fb98c20a5c0428c9d18ee198c49f893719be01d467283fb0f9a331c41b95ab19d65e021fdc93f052e1fdc49f80750d220fa433188eb2b3e0f8e06f8dd6828f23acb6b40858cc60154042814719161dacacf8c61127e15820a3cc610cc6021483483e319ca189c3428c7700aa32ec5fa8bb116762e141fd8db9127e33443968cdf00ea32b4b5680d70c221d8c61788eb2dae051c1af8a590caa263a0a3c62719ca55841fd86851b721cb4b568653127e01d431893850986551c0a386c10f4a0784b4b80670af61c2a32ac77f0efa4c2452c8a5f14ba35544e48f4d15c614041d49115253e0544525857128e9194e11a9489071e4e142108a608c2324fc03a849d8cc65e021f1c6270cc641a4ab0958325b623a4b56880f2edd02166308937093a02141b4866307c630bc1ab875319162f540628bf5078e55846728cbb0b5623b42b08cad2e5253cc1068a5d21362b8c47a882321d6505c66845ab8ade5b5a2b0c8eb00e90216630893f093a304c04296ad195a31841f783e3185e198cab08c8b197631dc5ea8075231a5dbc261938911d65b5c1af856111fe54d4428885328e65954b0d456180ea2fd466f8c2f078e011c3318cbb19a2235c12887a50c22083427c828f13b2277c0748a85282a19c21f1c49d0cc655846728c61191632ec63b8bd517ea0f8c2b084c32b061344266893f19be01d42d58c13010a4e2465696ad172e2e2c46c8db911d61c5c9728b9527724bc433481eb021a4cfc28d870b00265ed4a399209064212922d5cce517aa0da41e680c511d65b5c084856f884e471a2b0c49d0cc655846728c6119162fd463b8bd5008e15844d285ab0ade304a2d5c3e3079a0314093863901d229747018ae31e465b5a2b7cc61093a198cab08cbb18ee0214656893f231902164748e39010915866c98dc50c7202d40628561182512765ea849d0ade318490287170cee19b408786270cc632ec63b83e3127e24dc6df8cdf00ea33942f885ab297236e47669179198e0434ae38837209e27fa2d5c663197631dc66f85f100ea1c5c3268bf50fee035ca8588eb0eaa5b5c54091b91486304c876888b09861d1c44d87a501061754b0e456f893a189c5fa8c7717aa011c331864d09f215bc26185ab0a6a29046e28c6107c624fc49b8dbf00ea33943fb88eb2a1613b43cd96d72b0e175e7918c128b57127427c867717ea2f54331880f18ee011c65d8cdf00ea23a465688dd19ca19546308cc707c636e22b7c4f90cee2fd463b8bd5008e198c65d92d716be15bc4078cdf00ea23a465688dd19ca1c4432a85b12a6a331a2b7c677093a2f54c0e80e30ade203c3fb456f8cee60a463b8bf5303a4b5c3648b5f0c8e13e4023866319762ec459d8b850fbe1c24a418cdf00ea222c67280670be2035c656858b0a6e1e9471f8a43046a2a0c55b93b925e23bc43ad83a90cce1c7438d81d312ee57641838cf8893b19dc5ea8c7717ea30bc1e385ab093a13e42b78cd104a2175c5af86110fbe5cf2308cbf5008e198c65d8cdf00ea17c406b85370f4a2924106896a8baf15bc24e85d70c223e4a2b7c5ab0f0a19dc3318db91c7201d446e856f07de252a2ebc5ab093a13e45fa880f25de1b24261867718ee2f54023807511d6237429a96d719ca29046e28f2318c2304c1f78dd6893b19dc3318cbb18ee2f545fa92050cda1c5c0e3940f1f26191c36484c3101e337c2f8849c8b5719dc2d585d7240a19b40e3940f2855175e2d58bf5198e2f5461783c718ee011c3318cbb09f2175c32992d70e0e1bdc6728cad142a19562f88f6d0029194e27c8677197631dc5ea84c30b5a14d47c98a491c7e02d44d68a83024e03a43358c610e2e24fc7788cde8baf318449f807511d224dc82745ab8bae16ac364919f25ad175e33b92050cda071cc2f45ab97ea2f5461783c70cee) (ReplayFast.packedGroup 6 0x73e6718cdf118e2b545428acd15161e144a2894d19761e443c7820d098610d426485e10be217a463b89a5039e304c224961117aa074c3ab893d0e1a23fc82a470d8cea1c3249ecce3118e2b545428cbb129a25145668d93089258445ea81d30eae1c5c6f68ad315321e1464580c30c663fbc49e838f077e0fac09297b701d20df249ec4f90a320e3c1f583d716e51c361c783eb00a215742b285190fe9073e63b84c3041a338c4638ad51bda2b346c98cbb17622cec5c2821f04322fd40e78627099646449b68633224e255464e96ad12e201343868bd5009e24f2386c1d312e9073e5fa836918ee05cc26188c715aa2a146f68ad3153232ec5d88b85191650cc35381cf0cea267c3238faf0e0e02d41a4870d17aa47840e9854b07a235d438e812b19a20134b4989e08e1b25ac02784f90e19073e353805b118e2b545428acb1ab22b4c65d8bb1170a327482a8af11a9a1d5c3fb84d5039e5a4c85e49a58da2451a264cce319be1324368943291ff23c4c1244c9918e2b4c7a688a311620c3c02c8acd15161e441068ad5150a364c5d88b3b170a1d6c3aa81d3039e16ec5ea807119f227cc19e92550426304c22483ed072e037c9c2910f191510d666f8ce3118e2b345458791041a1e3c56a8a851596341c5698f4d129a32ec5d88b3b170a10d402e858b0b3213242c990e92f7e1d6c45885bb03520c3c797898500e227cc19e925504260f4c13e8c1312b2561c617836301d60e9a21acce319be231c5668a8b0f1e1e441068ad31e9a25144a68cbb17622cec5c28435043e08641108bf5300a3a4c4bc85f112e6013447f8c8b167a435458a497587a204aa49ec6830aba159428c820e91ff17c463b8b3b176225e451984c3118e2b2c6ac8ad31532189c26a84a9127a02d447f8bd512d61a3c1a48faf0c8525ae1fb804f27520a943ee82471c0e334247fc8c715aa37b45658d5915a60f4447f493da4ca32b45788c9d0cea191a47fc5f118ee2cec5c28127025603a40e8875120963534b498c9d1aea334221accdf19c6231c5668a8b0f2208343c78acb1ab22b4c54c8785128a253465d8c13089210d4ac28c2f11fe129c25684c709520e5463b9351071e01e45ea83eb16e624d474e8c9c926b3dac6ba81c7022123fe10684492b0a30bc31388c71596341c5d88b3b170a23fc1df83eb07da2fd45ea821d166225e41b180eb14660e9c26a827d0be222c247fc20d08920e3a21ac945182625342248cdf19c6231c5668a8b0f22083421a821d1cfe2fd221ac8c7159a2a2c3c78c8b0996304c2248791041a2b4c7a689cb11e232ec5d88b3b170a3a4c4bc897d12ee287421a88ff13da186486a8b3103ea2fd4c0283eb2cda17a47168c2f1892551420848ff96762e1491e838f07ae30ba089c6752a1e267c3238b5f00a201e403385110225235ea4496969163231c6c188a891371e7cb0b886291171f3c10747f78a161f7e85384d48ed71de43b1c365131d1d4e2f4886b17651c2e6c9900710723aba360c95f12f226d44ac84ab2555195e82795928943518425083b682ff05fc0c1812a8baf175c6244561994a150636a8c82893b18040a3c4e90ac9035e76e84c30eaa5b3c8d740a382164e72042d069014602143f2880f00ea035c3d0820d0cc612745fa8ce52ac21504609856117aa0f3458081468ac35cb46304541901e01d44748663010a028c4078075093a322c3f280d70f3e137c27487a1047a019c11a965519ca558426196ad0c62297457188f90842586c4a540d78cc60214051880f00ea127465d882301ae213c474952319ca5584b568051228659745718ae7193a415452e8a69150a558cb4684c30cae252a24ec7e50a82213c70840a398c215340518c13127e01d466f849d19a22fd4663821f0cc632eca9f81b7836e005224ecc61010a1f64331849d0a321a0449f89372a4659f224ec0850fb22fd466380a31826087c3318cbb16762e1464e849d127e24dca9c8cdf00ea33946458fef2ac21ffc41b88f515c62b747b98a5d1392434c3c89721224e3b6412f959f24221ddc4768959195a41544d98a4f2bbd127649f8bd5126e337c5fa80a318260f346638ce516961584b6b43ef940232b2051ccc7010a198c5fa8bb116762e1405187d92efa2f5424e8c9d18c224dc1f7893f19ca2bac66f88371916558447a8ae315ca29747a68ed92ac602d406180b91e1a07c49b392390f82219c8e0449daefa117671c8b908147028c63043c781be48b432384e725d1028e22e80a2822716a42ae40a381462fd43318cbb010a331c0898681126e24fc1e3805119be01d466888e919ca20dc3b98cbb195a413c00a8a8d27922b8c26196ad1dde190c5af87b30e2213e42d48b6a81472fd43318cbb010a331c0898937127e0f1c5ea8cdf19ca20dc03a8cd10ee614ac22e80a3152a371468888f50e5a52da22ec93719ca24fc66f8cd1198e198c65d8bf5048e0944617849d1f5232b47608015041a06debc78ae281471934663877317ea1ecc9a485c710e223a4672877319762ec459d8b85195a413c00a8a8d15c62b9c2548f730a12378451c8a3d04262554513896106ce029c051836308ba074438e81b6878f24fc66f8681126e339441b83ef11b2193466887730a562cec5c28e1f2a5a48841e38c8b2d5a52dc8a18d55131e2a3457187b32692132c7b985c71bc2)) (q (ReplayFast.packedGroup 6 0xd646bb859d134a257c4cb897d13d20e043139001203647ec51389d11282232c5698e3f106e02d437f917b18aa1d9c6254a279b8a27d44ef8f5b1bea239446c8a15143a355c175842711f2402c2ce89a506b235dc4be89d1128200ec25a913c943b109c47c86c91eb6208c478836920b20f4462d8453177a20dc3458c5519ce0b5c62791fd1895285632b89df18b9282e41b8c7e93bf24c446c49ad934a37142138f5b11f21b6c4d697fc88c7118c4f649ad8b3a26944e5842706b226b44ef89ec935b1e0c41a89ac94031dcc64849ff96fa2ccc67d49f5925a23624d6c9cb2192201c4d649df8d5e43440fa962a91b3371421389f51b02277c46c8cb493bf109c6e288f911ca277a4fcc5f1202527d66e288e5084e27d44978ca7200212224facdc5193e109c85d88f893c30af440b49ad82a2105246cc92f18a5195e4f08929135a195c6e28f5b124e236441b8caf236e32824f2c2eb296a25024f0c657198e3714407963919bd195e32b89ad91ca37144788369080a318449f88e92bd11a4ebbb8cec8d13577464b46578d26371421388f1135a32b432b92c10d12322a4d6cdc5084e24a44d688f913bf40044718fe8935b24a46e2892711b332d48db8ca68d2737d46e2869311b20efc7ad8d57104642d2349c9ad1b8a109c47887e70f9a021434988f9125244624d6c9ad125602124eccd1f04a25c224d6c3f9140526a6035815c934b269455349a78d9253e24d2d0f50d9e2e745c98931176125063c491da8ecf13ac343864680d30f3421391fb1d2e09ec1b491a3227a26f43b388cd00d200dc1e68ad51bda075c09447678e96097c6c0871391ca2d9237fc4ad221512466458ce50daa2ec459d8b85128a227424846fd80ca018438944af895e1acc8d7858f20e616fc299c4d7214e142a1fdcba7247642aa16dc8c7159a364c8938f472e4248e20cec4dd269a191a0b5c8e502d6065e58e83fa82d7067446f88e519c605ac0cb86c911ca33944658acd1b8a23b42eb88f904761084b36419d91ca065c46f8ce519c606744658acd1b8a0b6c0b586c911f210842998c8b11da567c63083d7072202d437e453391ca237c672819d0d92065c67186ff11962b346e288f908420b6ca1d88ed0a66567a37fc8df11ca338c67281970de71b24950419d91ca338c46f8ce511da31240ce8c13084e239446f8ce5032e5f0216dc8e511be33940cb86c90d261f343e58ce3128a23240ce8acd1b8a23b42eb416b91ca05ac34982db151d1a4e472820f0d260212299c23d174a1e9a23fc4c31da10b6e16d88e50a660fec47288f1032e1b246718945119211fc56682391b8a3dfc971453391ca337c0cb86c9010a338c4648acd1b8a3cac29942db91ca05ac6688c2f032e1b245c2889d05b6338c3798c132e3a11fca1d8cbb1916232c5668ad31596364c6e28dd11532341c7bf8af325c61e7c5fa820d0986094414593970c6201dc45e88c1166a1ebc3d9822b074e171c0d8808a8de723940b582db0de6338a16dc8e5010a0b6c39646f3ab520da447289430de6322c16d95748de72394ad48943197630bc353876682d723940b58c6085b750ec37d980682d723940b588df05b65c5404242db91ca338c0ce81970d9233944a287cb2e3a50ec4658acd1b2637147bf92e30f3e605c11a84c32ac6398c9d685190c1d06760cb86c911ca11fc37986f5047a3394971882311d2218403a8f1519c505ae16d894311ca0b6c49f8c1312721f2c0b58bd5032e1b240ce8c8b018a1bf66728ce311962b346c98dc525fa18e20cec2db0f9650ec37d8d450472067216dc8e502d62f546178c1306ae1bf437f86f92876251416d80850fce0fe402990208dff23946098c2f06ae05ac5ea86fd032e1b2464580c511be16ae4728ce5128a23b42d546fd91ca1bcc3778ce50dfa250467146fd91ca322c3538d35084e39d20b5c8e5185e05ac04286fd2a9e2b346e286ff12eb237c4a246ff91ca304c36486a70de633947918e748dfb05ac4a1819d91ca55d20b5c8e50fa21bf437c943b0df61bbc0b5819c8dfb23943e886ff19ca1bf46718c130d9225d466f8f390a6525d637e88e50fa21bfc6728ce319161a9cc088cbb0ecf4a7473a46fd8fa223944a091b12e72194a349c7e7041d065e47288e9032e1a4c6714197832e23943b38c130ff22314bbc88230dfe4dec672419791ca1d9c60987f90d924b8c11c86fd08fe50ec672897519c65de40cb879e92eb239464592e3047208bc1068c130e5a346c47684c32dae042421385d715c629744fd95632e9e58dc5ea47f9810a2fd41e78ce28ecf0efc47287670ff208f411d86fd08fe02144a28975134a269c03996fc8ff326a41cb476791ca26b467180850fce0bec3b3863d0ff238e4c0b86ff00ea01044a549ad8336239446289ad047a1bf4033847f0b6216b44a289750f3d26b61df838f135301cc97149a7934a4ba40399473284a4b8a4d2c3bf07211c5661783c917e9065eae288c5077e23941b483d1079e3184af28bd517ea065c645943b0df61bbc0cec2391a8a25120cbd5c50986231436488e5032e49648e141978c4e16b426188e519ca251438a834f033a065c25297b508ca31247c281071dda1cdc86f860e92eb1f2c107496b86e63dc249ec5e90e361d5247fc8dd12891c3621282c08993251466f81cf104a474221ac68f16a5) (q (ReplayFast.packedGroup 6 0x10403a893719ca33443468c7719be32ec2f886271cb6140c0428143198e1f9c4fe879f098614c44758a41040302a4624414398c2010403a893719ca1a3463b8cdf0c4e19f472d404198c2010434c86810286331c49f808520d255846728bd51fde327465d8cdf00ea20dc47a8ae314d208040c586552d19080664e8c8b0e5a0fba0a1c085008241a467281432de6304a020c0410d0a1a5a020cc61126e014c0428c6107f2322c672956104021f9c0a1893f182601d47a08ab300824872100cce518ee32ec663893f27c6337a0d6c8eb1891057665d8cad209e49ba0a1c14302ba1a5c617835711e2558464587e72e722f5463080c5078624fc2d58cad2e524afc1068a5d0f422b8c411829c82bb23c4ab08c8b02860da43f383e702ba370c4028bd50e5a0314b56863318c2297449f8ae300ea23ac2eb415d87ce31dc65d87e70d3a046c329894b307e18420a1c8f10d1a1a0434c8c8b2ac232745ea96f918c23a1c6248a5d15c60a7449f88eb2b6902ee25a8c608153109c1ac83691b8a37d44e589a50cae01a40bd82e1041a009c6718b8519be02a45fa87f904be2cb41088381198e02d40ae81ad02e6402c74b90f902ee02ec43088fd17aa322c209962b03ce1a2c3b38313231e31dc02a90eb195a050c8f28cd101d230bc86388b504a2116c4ac8a090aa2279c54c82010f65114e24a8ee2835b195c1b4806919c602a412f874b1bea109c1ac87f907020b845fa821121b62cb45c2802702f626946e28f5b11f216744af922314ea26b437580bf08a505760348c60815301a4054880718c102a60d6827b00d20b8401389a5139637142138359197636047ad88f905d616744af89e5136a27b40ae80a9000a07d4b33480780d205ec25ac94319bd118e261864a835b01a40bd8cdf1b8a4244b128cba82bb371421388f905c2272c9188e2903ea1abc054c2e11b8a3d6c175842711f216744d2802712fa27a44bc89cf12be26d44e58359044a3acc16080a902ba01ac0d68a1488a70094373862b08c625e2208c141028a1a5402a42e19bea0d642138385004a3e1c0bd89a5139637147ad88f90b3a061425a878513be0b844af9223136a265c50e83d113da201c2088415035a026c4d4815c85c3109c6e288f905c2114c03496250dbe32ea170cdf506b2109c1c289cb1b8a3d6c1708415013605348b181ad096a23e40c2882308a602d47c388f106d228741e783c507a2150c0658991135e05743538d81144e30844a18c16944f289c62689430a51289e3f187a10f3e08bc27280b32c5a47245e34a1d80d2195c67149df896a37d41ac8427070a371447c81851eb6114c7c38657134a272c315809f13be20d41709163082a06b4357815d1366265406583d1239e33524efc09f0c560614364859d016a00941df895f132e032c08d83d107860f346438c2b18ba2fc41a787e30c92191427284ed09d6014c1578239045e250c03390510d46059408680b2896b37d41ac8427070a371447c8185004a3e1c0348657096a18ac04f8a1d13be032a50ecdc5084e23e47ad859d00d226944cb895f241e331a25acdf506b2109c1c28dc511f206147ad859d004a3e1c32b89a513da12d41e880b716fa330c925959a896b0d646e28f5b16ce1ffc6fa8427070a01a425a8cc693534b0406544b59b8a109c47c81851eb6167401289a513960d64907920b12be25f44da899713d2406c16086d51351114e0348cdf02f701a432b89a5139637d46e2842706b23d6c47c90011bd21674229862702f61b6c25a8f87070a00944af897d132e27a480d89df87a2338a25ac17b13963714213865700d240046f488f91eb616744d286db004e25f44f48a2702b21abc4e8895f132e114c31388371bea0d641b489ed128209ec671825f170a1fe4663913d0702232425a86ff016a406c56987671c7e45ec63b417b88a6189c6e2842700d223e47ad859d1bd226946fa8369143a277c013817b04f60f3c12f900b0e96456a0bdca1d13be37147ad8837084e23e46f49001139605ea50ec40506d223c46e28657113a32a447494f088a7195c229806919c5114e2298069147e322a0bdca1d02f658ac51381f5257a279a50ec0271b8a3d6c41b842711f216746f49001134a272c1ac895f12fa27944da89d113d227b41128a270152287251fc9df004e37147ad8837084e23e42ce8de9200226944e58df506b23edc88a897d135e278c4e88a2713520e041e78225000a28760fa9668935337147db842711f23d6c4e583590c5602fc4f6815d035a26a24efcdc5084e01a447c8f5b0b3a37a480089a5139637d41ac83691f0e0e141df83cf07a200940c2854312be25f44bc89b5132e27a480d862b017e27b44d48457170a57947dd927319a126a69188e2913520802229cdc5084e01a49608c8a80d3371421388f111ca277c47c806908a528568ef923093eb329c9608c8480d327d44ef8c5b1b8a109c4fa89df11f237d447288d9142a287480589a506b235dc7ad859d1aae0bac4be89e9139640040348a27884e0d64209962b0626477a034cdc513ea277c7ad8df511ca236450a8a1d1aae0bac21388f92016272c1ac8d770b3a26944af899712fa27a41c086272002406c3a5915b13a21abc4f6894103f2289c0a8803500d1289e2138df51b8a239446c89f513be285450e8f5b1aae0bac47c900b1396) (ReplayFast.packedGroup 6 0x1e9496189a28f1b2a0c5b08a9316e214645318b5d00d22d2452083b311ca2d9430a8a4916fa1e345b687cf275a08d47a887a28f1b2d745248b7d07662d145318b4d079201a45a48a4111ca2d9430a8039006a00dc4648acd159635c46c98d07041a18c431983a70f1a02d41af8b5125863c545c04a6380d22d241d98b4515062d845248b7d14ea232401c8a4916fa0ecc5a2803515062d840348b4914ea2d745498b7114c62d6458e8b6915562db46b8820d148223945b28615159a364c6e28633016a2c543ea8b79002a2aca58aca9316e22aac5b68b1d16d223945b2952116ea4d0c559cb81250e2d52555c51922d61f3c44887c529665d8a531ca8316c20ecc5a28069169229d45ae8a4111ca2d9430a8a4916fa2a4c5b88039006a298c4668d7116d22b3410689671b262de43188d2109864b3c5b64a7594922df453a846f16a9298e0348b4916ba29041d98b4511ca2d9430a8a4916fa00e401a88cd159a35c46c98dc5041a18c431984c309a202d45b687a51246268e1ca88231efa2e02034c3b3168a29245be83cf11b6239c5c08b5100d236921d9c3b316d22d744728b650d9629245be8aab16922a0c5b0861515262dc47d98b412f8a2d341e288cd1a12128a4b3ca4915662df21d9ca8316c22d745248b7d15262dc401a803b0e6634045ac83b30fa22db4268896687672d745418b6115562d245498b710e6634045ac8a4916fa268c5a083d10765268e33f898311264a221d9c8e516ca18545498b71006a00dc0628a63024e13444d18b6d1a0e128c9d2847d07652aae5418b6115262dc458a8aab16d22c763998d0095572a4c5b88b1d09863d0c5b68a8316c22c546b58b4d14922df45968b4107961f74a908b7511ca2d945aa892515562e0258ecb5d148223945b28615163a18c2596c7dd0a321a0c27b4b1d95062d845498b71162a1f74a908b751ad62d3428c8a5914be341c6928b1d16da3a945bc88810f7d2c765498b710a3229245be8039006e444c4738b4116a20f2c9c84b1596ba29044728b650c2a00d401d8b59162a3652520c8e516ca1b2c36a8a4116d12c565498b71098613447a18b6c950719345ae928313722b545414ac7806e00ac389c71317092ace29588c71af641ea553c3e51c9129d61e983c914e92a4e547803b15062b4c54c8f09170a238c5ba4a8f96aa2de44978b8495130fac6c587e30476111c6a24a839492231c5be44998bb212642924a4994922e1253acb41171e2d32524c92b16a9290e8a282391f5d29064918b80947f24c45aa4a27919a3b8489645d18f9e14646fe855b0ba2484a50ec26b2c25285661a8c47258230e2504cd6918c9277e492891f18b926b65288570934b269461649a98f4612ec6a149a5a73e308a4c1d4272a2924de41b8cae8ddb1b9c832404d8112008c376804c901f022401180351305201e28c91128ff321a490f4451889e1924276845107291d9e0748e9a8e5b1b5476e449d83ce0f7c34a87e920fe013c81197270206127403381990336614400985fd209a27120cecb5f03391c261ec826b29621f749d5469787b244ca33ec0df26fe08dca45465788925612044c657175219f45d68aa717622e4c4988b9d0d9e3bec044467d976224945c941938d22432c78581bf0325195e32b8bb08cc7031472f465f89ba190a32bc92b1725195648f80848ca72d9c78a45a1909216848ca461190361f022ebc8e30081168643d88e9104216849ff90e08b57043ca5c454d8f9252e41dc44b58ee654ea24ac8a52f8e5fc21fcc0a9079e36921f7c2890496381c2e3850886274b2c3ab416b82d6331c3648041308e338a170c0a91c850a5621091dc84b70fac7164197906e12d20aec067280e37aa0a1c77b19b101d61b688ca8083198c042804100ea60ac95b40758286203c03a8cdf008232ec0428cd104b632740cb8cc70fce27f4a6187a10f3e31dc11782390986139427680671e96501471f8645150605ac7d7815c832f41a44078cdf19a21dcc12d8c9d0286189c65d808516762e146728837032e32b482796af2b5641540db8ddb27922a3463b84ab242a07dca358a2f303230ba12dccd1101e01d4474880f19be32ec042814309361fc463b85f10fce331c3b98da119ca20dc03a87ff04f62cec5c28bb1195a413c00a81b7010e2a346888add10e221bc26784c7156a272475e814f85c6601419e89ef149626042b8814f0e3a1ae20a1c143008236ac04241438286203c66f8cbb010a1f9c3f887db198e31dc396825b195a2b8c63080150a99050e645880f19be01040428c1325c2379417d872d20d2616209fc3fd01be48b497c8ceb0c8e557c912404198c202140a187db00821a3433b813f18265204384413f85c20cd40a1808507f21f6c49b8ce5008224fc66f868d18ee1a440298bd50c4e396c33b8cbb06d20a54663813f106e3af4123826b156e30bc50380f306ae0f0c1d3429585c2050c020893f00ea021466f87db126e1a3463b86271cb619dc18995350f42139414a90988627208c32f42e18286010449f8075010a0fe43ed893719ca1a34348805317aa189c72d8e6f055e0ab4617824701e60b84609835707860e9c50280a903590b86020868d0cee021411d87088287318449f8c61008201d449b8ce519be02141fc868d18ee189c72d814318260b8433e8cc685c31f9ca16414398c2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x14a47ae843511ea37ec215883d100a259e58b8c790e27017c51a8712900b364c32c8e05011220f402f906d146a1c4c63e465d959a37142948a1511f2559421ac089006a2b545428acb1ab22b344f58d930a523d746558bf319362cdc644865d19710c4e6e289ed11f25ef20b5c43502d629b4222935082d710d40b5806900720c4a389cd930c62498c37f859b09ad0c4e08d852b11be022464e8c8b19762cec46289452ac233944658da9113a2b345658ad51b2637146ac8a8511f20a746ec981f05da166c4bb906f14a60c4a21ac16b0072046c4628435006e32b449c84911b490c1661c8c35060a30ea21ac16b00d200e4006852b086a046c7b288e1011200d44658ad5150a2b2c6ac8acd13d6364c7ae905516762fd465d8cad296e322c64e8c490cbb45fc94c8eb1244d10d61f688c501be395c4a2416b80d200e4295816b12761c4c2c589430cba0da44658435080a339471e8804851f02246ea828e900b232c5668dc51b26022459d8ce51916327414e828f1d191c4ea39935102d601a401c852b12860fb446584350ab35bec2a7ccad19ca151e6458cdf198e1b5478e4435959a32740448dc5167632b46728c8b19be312436a92c1253e36a46fd8f1d06be10ac37f973e82d71a540f384351276250caf780690072151c2a780130bfa05ac3b8454f834223b44658acb159a31246ac8d07011200d41af8dc51676339464588e9193a3fbc66f95b519b24a7ca228dfb11ea23dc94b8783030e604a0b5c16b19c9151e34a81e7086a24ec03483ed00fe4bfc0f38695100a23b44a195ef001a2fd467288e91fde05ac6248cd9138a5ea42ac854f1136331a21ac4351276339221ac0690072022401a88c50e5e250c38b95ef001a2fd464588e92b32327466f95b519b22b345698ae91e9e2b7c78a8a8b153213e407a8187260a5f9c6688583198d0a3e93b944680d31c24034828f0d925a2c81c428f80d230b401c8e8d08420fb40348c2d00724d4460d88cb159a364c147854712ce307a147c0350112306c4658acd1606046c44e97cd16ed01a6224803907da237c60f8e5726a202d460d947100d100e601c83c9051e1a3c21a871316ed0a3e01c83c9051e1c4c60f83c911ca30ba4b3c8e5118a25d2389c03907921c4c610935118360fb43658615118e2b346c986330a8e30b4445c0b51cad151e9c592be851f00e41e4871318421084a398449088a30b421a952d01be139c536828f0a8e192c60f81cd0d92453c6c0443580720f242248c2d0e26108481c9352851f00e41e48449185a11142108713184254b421a8a6d183a03a460f828f0055201630086f10ee1136e34a81e707da0e3c1c8823d046a034492084db0a22180426085a30ee11c4e01c83c90e1324c4617465d81be4d44222948a80d324ec610403b90464dd201cc00d07da00e401d8be900d22fcc1c7820d127223745f7932717d901a601d8037001a2fa408d88c7159a01a4251c8e517e901a6044803517c22bec5f2943f1eaa5f3201dc00d007200dc5f083ed118a0e3c1c88235047a02d406d80d1248241f45f788c7159a2b4c6c98a990076578c0348beb0946083c5f292bf2da1128e26f879f2ea2214c5f6919d1e1101a626f87cf0a2639b42ad813d0abd00ee5fa8bd906be2394b72803b17d6231c56688e321ce2fb201dc7cf0a264eb201cc037007251cc006844917e610844628f3709d22f8447b88f910461b2436f943f30762f9c44581e70c021a5481287710ab61ca47f94039801a11245f9842117c22fa44638acd1b8a23dc47c97cb0dbe250c5f340378d1e037c9a8947309ce191a01aca4916fa2d544b38035007200dc5a683c907962d140068b40806f00e401a896714922df45498b71006e2d041e98709168900de01c806912ce268c5c08b55006e00eca96868f01be4d14c168b6108420bfca398a6d09ce2d94325861b0e02196c5b4828f9b82299a01cc035077e259c5aa8a4916fa2a4c5b88b49079e0f145a28b4d0fba09aca654035807200d44b38a4116da2d844d18b8115262dc45b3883724be2de201ac9a3170200d45b48805159a37147f38712807300d45b4880514c62b2a01ac96700d22a4c5b886872a0a00d45b689a317022d5441b894316f100d64028ad31ba2128c5a2916516922b346e2896713462e04034803516823e2cb45403589462d145b6880515a6374401a8039051e0874106806922ca2d244b386870e962d545498b710236014432e8b610a3235d47b589b10e6a51ccac3940f07291976044880515aa37b45668a8b14922df44d18b8100d2189c01a803715da289c0948127117a186c0be8f152076456a251c96700d21a1c4028ad51bda2b2c6ac8b5515262dc401a803700761f742518b49001a0fac5a08aa3147e2d8432e8129024e1c5c0e680b51fc2393251fc06912ce1a1c5498b710a3248aa251ca4916fa268c5c08b551526128c5b84967951e2e145ac8967147e2da2251c8c9159a2b2c0548d0716a22c942514a758e625e82531cd59158d07660ec940502be067a520c06916c22a4c5b887cf29a5268e5aa89251709201652491508f1b0f7c40243b39cc22214a474069970a2d745248b7d007200d401b88e516ca18541d98b4500d22d245208a63169a0f243c68b59119a35c45668acb041a364c6e28d070c6218cc1d384c309a202d41af8b6d16a2) (ReplayFast.packedGroup 6 0x59fc492971e825b01a44728d011ed6239c49285292b665544b508e89185a32ac6628cd706be024e30a910c80d3340400b88c50a3201a404983eb0ce2503c72b97f71289024e6808017118a3dac1be8017118a01a40888519275a34043ea87cf11fe23140964069802e146433882a700d2146490081bb0faa024c7b587c5025e0fac4c58265264a51cc0858299308104be28c87d50f8a497c900807f1ed64eb47328a7b26ce125c04083952cfe018cade85870d8e24e44774093886e262c104841e80d32314680806922d6024c096ccc709921dd466c4093918a340447f40699a02231403f808111fe226201cd2ed2c8d005e00b8931006f00dc00b868300d258d449d85192bb6250ca9680390126160c2a740938a320a3a034c037002e079c34180690e5220143344069806e005c4a1893b00720034034843701261b243ae84db11d623140974093802e24ec01b83ed128601a421b893103ce54b43418039001a04b4300929b0ee2232438b8731159a004c23384a5195a3394b568e3d01262ed2096c017127600dc1f6894300d224c4a9680390ab101a601b8017127654b401c812d28e601a43b084db1262153a034c03900d200dca968017127624c4672812d28e600341f688c9027204cc38b89c50dfa25d209cc13919c904b600b893b006e079ca96868300d200e400686011262339409687710e2e232409981399c7a3a32099cacd13d62fd46568c4919a25ab471e86b706be1024115412d807200dca968017127618044988ce5118a1a0c00686c90b5a3a34210943d09b61fd4b3c831e802f00dc341952d00d200e4006852b027205ac00b842128e610dc2c581330f0a13a42e880350a5223247468acd19562cdc6448cb9188e333ca38861506be431c4f68f47025a1dfc04c9078826710844648acd1b8a28541af84210a5223247468acd195632246628dc50c2a0c4c3c388e3053904b64648acd1596371468388f9074e2fcc1288cce802f0fb41c7812d00ca00dc341800d07da005c12084e9060a1444260859f0aba19bc1c84017841a00dca96813902d614a401c800d07da231411a8207040a0bcc099801709f20c7ca13888911c604ba00bc01711922b3408d8490802f509c2388889002d04ce34185190cda56fc3e4810512321d1a00bc8c50d061fd44648133002e2b3456984a5008a2a2c6e28dd1066a3d7c1498bef17e637845f4432383b604140a242f3846a00dca96813902d614a43418039001a231417986690a32238c497812e85e700dc3418039001a19a427c8519063d04beabc95b31e2904b609680370d0619b41a0803702d60bcc1918683020a1d1c826812f28390d06096828f006d04b601b816b05e60c8c09c8683007200341f688c509f21464288851506820d340f080670cd604b4b4b8231072d0d361f6871286830fb43a3866703b607240a284a501b60d344a24323921e0c8a099c6830cda04cc00b43238d0654b41f6866924ea5fcc33585152d2e5c0449784f506a61594097839085e700dc00683ed118a0c8c0f0806705e6243c497834085e704e446282f312890d0621a85190a7e520c3fa42f38fc21f5401c80372a5a2324566816b03b607843418069001a0fb44598493115e0d0421a87470baa177417988211dca235c32e8c4891af0d7cb5689ec8bbb17741cb465d883e5e8c33643418fc21f5427c831e864704e401b868307da231432e85110a2a152446b81490296041406d801300ce0d0411884a5064611c445989448cbb05ac09c80372a5a1a0c01c88c9159a19a408d890f092323142488cac82d7231432e97d302d519761f6865d28e600dc09c88e52a5a00e40b5897511d25c744b34975a8ee019a4b3c8c9159a37147ec95610539201647280370d0600e400683ed118a13e428c8511041e1c4e38988d68cbb197409c88c511ca20144a248d781a25a5c0a24805806e4e9c30188c52fa6239401b8683007200341f68805028a259c2ad84f90a22235c18f496791ca00e41f684c309d223a477288c907262b341068a8b0f26331a402c603118a5f4c472868320fa0c7c27c85630cdf04bc336465d918a239401b8039001a0fb40b597d30cba13e428c85110cde0344389d701063d19be1f68e128cbb5f4c341865d0c06158c099866c8cbb0fb4a3983910d061776096866c886b1a0c337812d07210a3e341866882d723947b2813991be24e41478449006e1a0c00683ed118a395c1c78139025a10d4041851520c629ec82685cf0bba15743cd816a886b0a3c1f68e57025a11241c781db001a00dc492868300721d1c33784f90a32144421a80d0851f003401b892508921a0c01c83ed11c20e441c7828f0cba01fc9da948d0392129232ec6830e8e5fcc33480d109f2146421ac235063f276c464428f8106583c926416b8f921fd201bc16b124a00e4034816b006e003408d852b126224bc147430581a20e42147c8cb159a27ac6e28d9311ca40dc21a828f11ce0c12049c31f01250a3e04488cb159a371447285291eba0da4ab2828f162e31e46468c8f1dd24b048a18183253e511a147c8cb159a37146c988e50a520da44b388f911ea4a7c147443581122b346e28d930a523d74202835f0cba10d4ab288f51bf610ac41e880512ce3754389496798f61c6463e48058112259a21ac089080a19741af8ad5150a2b2c6ac8acd1b8a)) (q (ReplayFast.packedGroup 6 0x33b606e8cec9713331c66c8b8919bd07061e781c099f32e2465a4ced87ee3c7a675c04f07e2357cc1c4a879936324464b8c9d002a34e2350c5170bfe158a0e0c21f1b4506e60dc81c102910f964348f1b2ebe43a445286a124290aae02783e5055a004c13382ab00ce139c2b285a90c8517e60818a86855b013c1f285f900ce4e8426e82ab04c658b4a7a42ab85560be415645f989ce17e42b24ce787ca408a5ebcfa7118e32a25dacfa7195232ac2948f548fcf238c08c43219346102217dc67725ae2d7c38841679fee255a09ec16704760bec1908053027a4df21aad3950d0a4d6c02a819303790c8611d87e707e60aac157832124920d54760863a82df06e40b749ad918235546ac89ac8e931d243d045a18f9616823b6c76d23ed2e8eb1784ed00f91ee688e88210f72495a1c6cba30c9106160c2838c976727ac5334a7da2fe29f42a5409181224cc44a34bb1a2463dac6ba87d51106502a576c2bb056e2bb255cc82715712b1662f8ac5104e5e525d6d16d175728ec26d4ba98bb250425d2c05f14692e7608692f0972f24ac020491783ea089a48ac043122a245c2ef4aa589162a944234b939a5e4c12121c68d04852e46a36964286170c2c4ab49078fd2241a485c0df1f5e242c5be4b8bb09213225c2c73d29dd221e041888703d12e06a03864896fb0fc4a8b4b7980f219125bbc08300fe5e1a4b4c969192d2ae62f88ab91d7d290e33c8982920f241c5214b758a3e423a5b8c0df07e208ec1c946c389da1b0a17ec66b29324782154c2fd05512db6455910696d70184b8882f91a892da611d92e107e63d0c31f839296cb037c1ed86791bad2d863f1878187b250b223dc7812b0d010e23d804296bb153c5994b5981c25b040334b5584761fa48a24b539c6e22149ec801296a31f848a2491d8d1e192a40ec79d1a9d1ede2d7879d2b0d1e9e04183df2f6a38ba361c8570f4d1af610d842d1a19121e116825a8903061c2ea445199aa302c1e28c26883b2d9c47a441b99c6331c6b78cd088330d5cb134329906a20cc20442f7996e3264671871911ca32a217ac6bd0d722544368847085a7415c5f896c91855063e290851f031e01e407087b7046a0ca43d187a500fe1eec429956b08360bda0c7c5210a3e0b4c20c97710f9a1f440c7810d2d2e19946eb8647080613b43cd95e6831f147c1698419016610740c7864903221b0c0b7418f85a6148428f84ed031e0bd220cc10b29890b4e290823529120ca41ca8451090e01fc0e281c909021064ad0866b05ea19cc33c82d3252a55ac138840285a7018416988e3103a43ac4a647b780f218fc19481c5039219aa194c0131bf20ca4ab542f580ce08f428f8393072a36f422895e705ea0c0cc0b8d3725c61f343dd87b72c624b7447794e7123a100c33c8b4fad2e19aa0c7c0b3031e057c1ca879b2ee12d3645f8acb1a0e0f241d08889201a136a5a4cacb1ab22b4c54c89adad3a196a0bcc9eb1b8a14a479588f511f21adc359883f107a05e425885bf00be26b25a3c583136928065008c92892b14fc20440898992102201ac035011212520a7c0350112053a4ffc08913fd279604489e4968b022491142db806a022416d4b41811241ba385c089006a1c2a360c03501121b0259ec03501125e0a599c03501125bfa598c03501125f32594c03501125c4a350c03501121a8258ac0350112460a57dc035011247aa40ac089006a2052576c089006a5132574c089006a5d5a563c089006a448229ec0890a790e1e01a8089070d29360448a4c956700d4b414a93811200d489d4551806a02242a84a8f811200d45a74a83806a022496443a1806a02241d04a6d811200d46994865806a02244324a63811200d49ac4a53806a022491c4a49811200d4c1e45c1806a02242e042238112088a1d5c03501120eaa520c0350112604a51fc0892229289e04497fc942b00d404497e693b702247c449a3806a3ad24c2c0891e59260601a907892af02244ab404b8112012a4bec035256925ee01a968692f3022401a936c92ef00d4044905c88630224218496781123fe23a6c089006a1d32045c0350115258601a8ed492bf022401a8eae92bb0224b2c495b811200d4aa24151806a02240a84959806a492a0c4c089006a06224aac089288d254e01a808920e9254601a90d09233022496f48ff806a452a46bc03501122cc2459c03501122cf2457c089006a2ca2444c0351a1520160448e788feb02248494731806a022486c4713811247fa37ec03501124212337c035221d19b601a90d48ccf022486e465d8112468a2eec03521fd1756044915a8ba300d4797459f806a412a2c3c03512b9002e01a800a8b0700d44ad455b806a25522acc035011242922a7c03512b114fe01a895289eb00d40448cf889b700d404489848993022401a8980892f00d40448960892700d4044897a80e300d40448070892302244af448b811225f202fc08900bd11c60448978886b02244bb440981123a4a1a6c03512a10d0601a80891a2d0c7e01a80891ced0c4e0448cfc85e7314cb838c4e854f218469b428f8a063572104c3b92e5e0ed20e7d407246905ae9cd8c448273122c1da412f8fde156a096ccd1198e1dcc0e74069921e01a4471892f00d23dac28c8017025a1f3c8b5812f02670faca16412f91261f3c3e293ad14f6441c3d184e92bce) (ReplayFast.packedGroup 6 0x23947d386150dbe068c49582d5189e2b8c534890d1fd624120d1c627113a04649d88021008223947d386150dbe23c43e68b670e4e26944b1808706be428cc0a8c6a814f4dbc53391ae80631f3408c841d1f821f340de4021804200c41f48041014e224402184a0814f0104053846f004200c41f4946327621b7c493986715ce2a140d141bd96ce5e520d1c0310082249c7ff93b1004233dc69a86df1de211f42378d111895029e0208021006233dc69a83e911ca3e9c30a93b10dbe249c495986709420edc1da8ae315ba09c452e89c90c6258b435984c30a3a531a018c041125600c204dd4ff284d00c63138041004200c404d818b11ca239c24c409bafbe509c05380431122026a053c3dd0316374c90480d527cd026e02180958a4253f4338403180824ec436f892b0062249cc334031808224ac020986527621b7c5738a851a6a313c3aa85e10eae010457180210be223947d3861514ba18c42618a69157a46bc5df84f90fb21c84a0c4021873201044728fa70c2a4ec436f81bd1a6a00c44958927004202545718ae515ba2b9c52e8a6913922a1431986b70eae313c62d893d0136068c55e90fb13b62f2c5e488372d2502560108041124e24ac9d886df2781008605388d5006206f402088e51f4e189c0109389012a4b0421083912e564bc49dc8d2e812b1e140538041124e06f401886270d3a24ac2958d3511ca3e9c30a93b10dbe2b8c56e8ae714ba27245428dcb0c6618c435986b70eae313c62d80950136163c2558abd01ae26043bf8bca80431e1405388d1008206f401886270d3a24ac2958d3511ca3e9c30a93b10dbe2edc571802114ba0c6a69dd3010c612ede4738a448043185436f862715c62b7452e8a691392372c319863118ae5bd435986b70136163c25584d70ef605dc4c08a2f136e26bc1ad8365176e3004010815a8063029c0208699006224ac6254ad985720102018c1bd1a6a01044728fa7276200c456c4d2d8dbe3c447784ad98dbe249c9608e671ffd00c60538699037a34d402088e527621b7c31388f10842249c4958fff1de22a049f680b500621ec215cc9271ffd035e30a86df25823c4c5718add15ce29744e48a851b9618cc31886b30d6e24f4bdf8ef1013612ac0d184d7130228bc4d78a4b0992367c2b8886d057234ea053c0a7008206f44958e392762035c23c87b191ce52fa23cc42111ca3e9c6db8ec081af01044958d3527621b7cc348a7f18b63bc447387b1297d02562108d35008223947d3861527621b7c62d8ef11a5a53cc04a8bbc814f38e402081bd125634d44728fa70c2a4ec436f92c115c62b745738a5d14d2272454286b718b63bc423c8ad9131e029c6d187b101ad368e3c28d35008223947d393b129e60d6c6d18dd5087a3534bdf898095b311e43c28e39008206f449588e51f4e4b045738a85276234d436f8c5b1de22b8c5348a5d15b2035ca798d3d1b472f0c9ca8c649a7b46bc6ea907127a1035e6008bfd0fca035a56cc04111ca3e9c9d886df037a34d471c892b25822b9c5428c5b1de21ec61ee8ad9189511e602088e51f4e4ec471c892b08f22fec1ee86150dbe4b045718a5d0c6602d46db839288f301044728fa7037a34d430a93b10dbe38e449592c115ba272435b86b315ce2a145718a6914ba0da462d8ef11b465c5cb6b84790f6234f26d1ca01235e37549e8913920e641c269ec3b701d2185436f92c11e262b8c56e8ae71ee629745348eef13922a146e58631224e5c8401586b30d6e24f4bdf84ab1402324c64881a3299226123d8c3e71b5506f60208927008234f449581bd1b4623947d393b10c4e1ec4b9a8dab07ba2e546dbc20d1b6b316c62a81b718ad36ae02088e51f4e4ec462d8c5518ae2fec5ee821f036d1ec6020892b1b461ec49d84d3d9b4601049d88681122b249c49587b18dbe316c62a93e318951266ba98d96837b0104342892b020e0fa431387b1037a33c424c90c28f6301044938fff1256041c6d18b9f11c6010449393b10dbe0464772841d16ce2b8c57289631ee63bbc7a68aa10bc2229462a8791124e046462b8bdd18b23c0413e8d3d17f61ec42b38dd309f224526d1c0411b4624ac1aa4da39c7201044728fa72762368c70e892b07ba316c5de8bfb11c653cc62c8a5d15c64c2a6d1c04111c638e402093b112565bbc62b431b8c620c6c9804d978c4e23c46cb4d2d97f60f746964d9f813605dc0ad4d95983234846114d9191d610726c1cd8b1e8613a4a394d258ee620dc52c8a5f14ba263c6928ae31bc20dc447e4d7b88423b5a54dca9b131e20444098365056f15b42b482b7092927de52c89f721412e4e62c8c5b182e315c5ee835f172535de3b98db49ad332242948d208ec325643c9401f803e3dac3b08ef894ab5c2c4a545f38be6017c52a4d5f8d1a3f7a2ecc5d9077207246fc4d5d952a2ad47048fe31b5e356e2ad91aa97430c9c5d04d57840a09da6a4c8e32b65351642b96fc9a87019ca39819b072134e603f8a7b225534d61798a9f1256415254fc8e5008125a64b48cb48aa7209c54f8ae31f8904f611d87db1b2249243d18b690aa604f2699c0bf018e1252697d3f72c8d346e264832893af161c4eb4d178e3201044728fa69a231f6472a4d0b87422332684d3f3113e3a0a67fc3ed2f4933f66718c7719a22f545fa8c2f04a2524267dc51b0afd))) (q (q (ReplayFast.packedGroup 6 0x4ec471c8031004233245cb96ee804338e408c8217276200c4010804111ca3e9c413930b15ca3d34aa680a7010e31b2053d3b10dbe01044728fa70c2a4c2c5718a5d056a3bbc10b813d0c9a029c018802126124c1406b8c6b293a2f7a10bc217276204f43268e39014e00c4010804111ca3e9c3408de51256315c60b8b0b17ba035c1288c552dda1f94028966f11c613e408c8c590f6a3bbc2a942b58052009431b42918ae24aaa10bc1a3042d035e3b980d6851f16dc2e18962842f5b5c9d88e39014e0da402088e51f4e185436f86270522046c495828f1de21d5449e85ef0572450c9a38ae315ca2b747b98a5d154227246e586330c621adc8bf84ab02b2055c06482b51322265c4ac853f0922085c3c842b9a7621b7c77880a707ea010449588371896472c62a4291808224acb6b93b1027a38e4018804111ca3e9c30a86df051e3bc43aa893d0bde0a445718ae515ba297455089c91b9618c435986b722fe12ac0ac8157056a20dc18f80330ffe15c452882b900bd0c7e30a86df15ba272435b81590d662b8c52e8631095645fc6e5831f14a610243bc8a4b12a615c218fc6150dbe2b744e486b702b21acc5718a5d0c6212ac6e58429057229442b8831f28950ae63c286df0c2a2b744e486b315c6297431884ab1b96002c10b8db4856b12ac26b8981145e28d452584c900be15c443682b5107e52a2148d3b10bde1784b6b813d1c72029c01880210dbe315c47a9091278237ec60b8b0b1896227c21a949d06be1a043f2895b00a256045ee856309f22762147d86914fd04f61478b97008223947d38021006234d40d196d70c2a238c09e428f85222e5c9d8804111ca3e9c0538e391a6a185436f83f50d32472c9e08c4f15c62b9c52e8a69150a0a3a148cb97276201040188e391a6a588436f9437189d0a3e01586330eae03a405a81cd0289068e4738040827b313c60b8bbd18b25afc75440a7814e4f4c02040a7808224ac0208927051e04f4053804111ca3e9c9d8829105721a147ff8a9703460fa41e08bdc87d31b7c5db83570c2a1b7c5718ae514ba27ec4db8f4d2cbe1df43bf8c4b17ba4ccc1d48d330c650ae6148813d004201044728fa7276223143af8c1706ae35cc1f482b915c50fa631386150dbe404447a8c4b18b62ef4a4b8823107a17c4461871f14be08344f28e3f22ee1e92148c28f027a029c010804111ca3e9c30a93b10dbe38741df829107fe09ec60b835705722b8c80888f516162ef4461871f18b620f44f242b9808223947d3861527621b7c313973a85233ffcb7388e32502305a147c0312e49068e0108c16827b0104018892b18ae4ec402088e51f4e008401880a7027a38e44958c550c2a1b7c313877303460a3c3f8868105220d5c1ae8c29036e3494546820d2d6622cc1fe804f02e618ec9b4923e852301044728fa70c2a4ec436f93c9106e3ffa147c6150dbe1dcc1478ae3002a30a477f8c70851f185452e89b706ae36520d1c021008223947d3861527621b7c7ff8773106e06dc20c93c8827b029c3268031004201044728fa727622fdc6048aff2d62301c9ea80d78c2a1b7c00a93e3106e06dc5718ae51b8a4f2454681f71dde3d34b4983630996134c005855b1b5e357452884f510d21c742b89346814f00c4010804111ca3e9c30a93b10dbe23c469a81a30236029c56c889d027a035c5fb8c0915fe5ac46038015106e4f345718ae515ba4d1c534897d2d2626b42df929909b5035e30a86df01ae2b8c56e8ae714ba29a44e48a851b9618cc21e912700561acc35b8ef10eae35340bc81a5136e5c5c6cf835b168d05e68d7912720e634f206bc015197a2c8cb2480d6827b30746008a8714025a6a053c291034600c469a804111ca3e9c30a93b10dbe189c47880a7164e2b6462b972d18da3bc45408a7f14d205e48d740a7814e4ec40d1811b1a6a01044728fa70dbe0ae4147802502790ae602082b90f0a046c02088e51f4e4ec406b8b0b2e5a2c3a06bc6150dbe035c6c98dc513d65dac3188de9253e1acc255831b974a135a06bc6150dbe299c53f80d70c6629740b8cae31ed237a4b4740d78dbe29fc3ab8a67005606948d78505018e02fcb4781d5085a26ec06b877f0a7d029e0d180311a6a4ec460480a717f504f657a96491662299a053c6df2e5a24fc5fe8f451ffd00c6020892b014e00c431381711a6a008402093b10dbe238c1f440a780821f3418d892b027a00c431381711a6a00844728fa70c2a4ec436f80a7098618c4beb8a58814f1e8c11a93ad09f2029c627413d806205c469a802100824ec436f847d1256347471c813c88fb010447180310c4e05c469a802127621b7c49583e9883a5d6c571431b806205c40d1cd3500424ec436f8b971a3905c60d193b100820c6c0b8891486371a0428c86691226349a0b8c1a30fb605c40d1804112561f6c0188053124e492447380210ebe01044728d968347010449581a2837b312cb9b8c58834701044718041006201440d1892711e24ec436f811905aa316c5728f4d1589068e3ec86810a32249cb374031808200c4bbe89271256068c5968d78834701044958d352762010401887d92efa1b7c473890d0f7e291427c8c4f15c629a48d7403180820ae402093b10dbe068c471889d0d0a24ac4c1803111261f04bba890f04de2d3a0d1c04111ce5b5c47193b1113a) (ReplayFast.packedGroup 6 0x30e23d8c61118a11c9e63d88f10a521c9a3afcca70e8324bc65647279f4e32a46468e411f4e32a457188f906f2296c76c472181de132238fd2bb09b51b4e71d80168c2324c465645eb830610c22e5c8a51f5a255a2c1c7731942124e3f4940288e702a46d243ad8b0627021c6c77f0a9d0cc64ab88a6865f250c65342999f4e232c654423f817218d20e2cacb1ab22b4c7a691250b763eac90f4195adb23282098c0f7074a06d47a740e7809a1f3c295804119c6322c609904501ce06547f78130832b30bc1ab87cf22d614643e28247065e5f6c33880e9074e237c5028f9d01523392098cc2f17aa32740798c13018a01046718357208a1ea44fb8d071ab2225c1a2968d0b8a196c0da84db1476142c2548e4481cf304c0268c8b17aa03140208ce3185e0d5c82287cf195a5ab409889f71ab2039c64e968d2b5e4152073c7cf009a322c0208ce306ae0314073916b0a321f14123832f074e03a477586cb197654f48724131809a322c60996ad0082338c5ea9045018a04c20afc4610926288a098cc8b0082338c6728e3d1dd1039e68389f6804300849e3404d8f9e38440268849109e500c3469529128a238c026407385a2107a026c7cf28061a34026813111ce54a403984eb2f920394708942f27264aa4a0280e7128904c63e784eb01ca01cc3d1851302620a64a6a404d81ca1f3c70884eb2f9201cca1793932552065402687cf0d26500c34784eb01ca3d0c70897c900e650bc9c99171016a1a34a9494d310465d4407386c711de246c422979b289e1474239815f18bd013607287cf1c2213acbe48073285e4e4c954804d032b018cb8f940511be0654bdd404d8f9e500c34784eb01ca3d0c70897c900e650bc9c980b504f61a34a9494d30f460834411852b00ce039c8f0858b27b63e544a288e50a3a057c6708c1119362f4c65c8c47195655948228ec50c3603cc8a08a7d084601320afc15f15c62b220afca691bce057c8228c99195232dc9598bd082bf232cc1340738f9e3844072886100e6500c34684eb1e8621548f392a90d1e5f2441182d1251608fc0e283310a2650140af93b3272602cc7ca86c90df603a4477888127ea1474497824716860e9c5028a0d1b8a2b5cb5e8498866303943e784eb0f463844b1194d5115a409a0e2c8ed032a5eeca0281630166071420f423f910a513a0cac5d30b1101ce0cc8073272503963e794030d1e54a4a6984eb0f46384411f8861071a0eb411a8207040a039472894412b3e23b41988e6b0e82058420f8195039511a64769054875b0e3411f87cf29a6500c346868f09d642c4708886101c219240398391080624bc0c895a510922154be482d10bd602cc477811708d211021c6c7cf1c2208fc43084eb075a0e3444097d12162588c6b0801301c2144c9d943ad8f9e384411f884910c2215427597c90da60e3485880e12b4a1924477819105a211041d68477110a4fd2168c32b05a10e363e78e11047e09c445593f4847f1f3c70889010f9e500c3469529047e0e344718944826354a427587cf1c2204c4bdd85cb2e450e363e784eb0f4608d4be48e11285e5c7c32497512f7601e211fc7cf28061a3c27597c90f46384411f90b10c2250bcb8f838c8c231f3c3088e1086633bdc3e793f10662384440d891b11562262369c7cf2f2613acbe487cf0f4638441358271047e500c34780511e4a038403c984100cd08be11787d127b91ad643d88ba8d3b071c7cc46998c861914273940500cd1a16a408b7128cd1a061a7884b00f918ee4f683671535147628e86068c6f449443684f48c0f238c2a9cc27184254346148c171ffa30ac4728c1f0aa61b3c79c41b38366346a2dfcacd13d637143678fe70d6a3f6a2dbc6cf1df9154e4928c2c8a3b24c460b44d38ace4d1a251d3bb0c890f9678d80d90ada0f9224ccce1185a3cc45e9431b8a36529a003c4a317c900060038001063511f62cd8b4488334af423843ff95fa107a1f4d1311bdd008e011802705250d561e990f2868b0d5c18b405d80ba178c87488390bde1b344588755061e1c74038c33d00e227ca11cc7e109d61a1c30382b90aca08e4028431f9262334217dc6cf1e290ae63439407227d0ab66678cb126ee3f9a10bc2ad068a004a0eec5690da61aca0a7c8b70949038e9078408806738e462b8b0b2e16314c4788c5b18c223947d3905f057200cc62a8db5002a1dcc41b8a8d0442086410f8ae315ca2b742618bdd13f629a47a689c901c6312c2f880871d7a133c2638fa510e221bc0a740e39f4e23c4629905f0042313458597351abe2e7c60b83bf177a0d5c06092b32792313c4a882fb0b1611c2019d70b18ae23c462d8c6111ca3e9c629905f0572008462681dd00662e4456d4033ae16315c4788c5b18c223947d38c5320be0ae40ee8021189a0da4625821700660d540714217842e314a15cc021189a314c34686771896085e69a909f189d0776478970b18a63184472905f1f4e316c62b8021189a077469a8c4f213e312c8cd84eb0fca5c64b0b89fd2e99077660b821718c25c2c629803303b9085e1df83c114062f72019c8e51f4e316c0108c4d09d6312c4718c5900665cda0eec021189a305c1ab88e511e2314c82f83690c8e02d43d891c6827b00846264103981603145e640a781320e92018c1dd02060522010d70b1c723ffc02088e3042e)) (q (ReplayFast.packedGroup 6 0x31ea0b7cc67048e0d8c1cc827b04ea01547d38ca906c60f240d087b1193e233c5668ad315962a746e88e3f1a0e05bc5e28355008e179419a8537061e0ce47fb83090bc2329c45f92fb102505be7d38ca906c60f243d88c9f119e2b4c71f8acd1b8a0fb40ed81052e020524650867918f63d24a0d8ca7127232aa057c7b1193e3e9c6548c67048e0c1c134832704de0cb45f280550792233c5698acb1ba238fc68380af18720d7c82983a708b603a42f28bc507da03440a080b303c205ba2f2d49106aa011c17185370bca17c404540af9f4e32a421b841f015e0e441ca83ed041a52445e244739946091c27c8473131921162398f0886c7307c1b180f1195912d61eb8b8f1b66129408781ea86c7328c1b182470ebe3454239ca9915a62f5a1b1c4b5183d027e5458fa719522c6c3ba8b7f24aa130c2638c030a7e543c1b18bc513da03ac04f8dee82f705ec6d24217994232945b38b7e81e31ec4078821708e632aa078c0f108e7249462840f19f4e32a46d287b1195611cc13588e71872327c6e288d91806314407888e3125e31ec652930b194d11ce4738c391f4e32a46288925271e32ac60183c708e5179e2f3886f11451a6634583db07c5197e32f86988e8b197c5bc46eb924a32aa14cc3c70531119e23392528c232d24466457f82c601ca287c84108690eee05a8dee865f069c0eb420587d6360a0c0cf6b1aea48d439a940e81e30f5c1e38fa71952411c0788181178a1d149a883e316ca11ec210868f09da5ebc74641819f4e32a41e38be50302319c0238205041a35c412384b485cf232c56a8ded02fe60d2102cfa719520f5c1c980b51bde03a430841819f4e32a41e380f111962b346e283d703020e3c1c995870842139c47b88f910461b244cf820500f21e944118ca116ce20dc2bd9459194d08166468fa71952327c1e388cb159a37141eb8e2d18724244ac3858b1596046c10481f110460f1c7d38ca91636091c1388ca30f4a32844218fa30ee6102423885051346549c2a741819f4e32a41e388cb159a37140c092f5084251cc47c84e71d710606102838b023603c41eb904700f213740c0847b047a41f408981852f6a04aca46947b00fe4fdc1dd41858a1e377a0c0c4dd041a03c47d38ca902360f1c650824125260be4652812b0a1e15fa095c3d72f6a12940f581bb2cb503c61eb904717ca0f1c7d38ca9030248b497a838f178a02d410680f12b4e11ec03c8ca10256061463384dd0c861b2478e832e830b3e9c65483d7005904ae7d38ca907ae0f1c34388c918ce2b5402394911bda091cb3840f1841a2f143a583c71f4e32a458d858b030a1a1c0788c67008e3b8c5698ad51ba237b481f812702fe04ac17281a503ae12444e041858e0208345e283d71f4e32a40168deb18cd06061eb8be508421114a398437280e162c61c8845178a061405a80f10c86139c633858b0e96189c1e38fa719522c6c7718047159a2b546e28ded0256250c6538dfb1d1a06042ea40f18e96189c1e38fa7195219cc3438c8d18ce3b8c0238ad51bda04ac09380f11d1a06043758a7303ad06165e2858b280e1d2c31383d7078e3e9c6548b1b07260834322868718ce3b8c0238acd15a62b546e28dd11bda40fc47b8e8d05ce06142ea4845888a501ca3981e701be1a2c78b864b09ce01523eccdcf16f118467078cac88ff015489743c798a2184410bc2171f4e32a447883c717ca0f4c1e48c51183e11fc6508745176a1d7a3a2cc51178a037c9a295e1040b081425ad38f195911fe7d38ca9078e2f9462883d3178a327c10b847f084251cc25a8c7b17ae037c2768acd1b8a1d1225ac6df26a511fe10b8fa719520f1c5f283c9183e31441e98bc5193e0efc4788391071e595cc1680b5046a11ec63d830509c611fc7258e2b17ad11fe1fd8107297a2e3ca5d90330ce10f1e10b88f1078e31ec29484b5194208ec6288bd7159a364c6e288f911ea1084411954308fe1e92393d355071d12d67d383c71952231c5668dc511e214a462888f5106e1d7a1e3c27b1f4e327c10b8ca916360f1c63384b5183e0f2c6288bc516e255f46508c390ebe231c5668dc521222b4c7a685f1106e3d546fd91d31d7a1b8c1878956896b0f1c633821704f63e9c64f8ca916361c9c65388c7159a2b4c6e28f4d0fb22f1425a8c51187201f48488dfb0b16122c4f9884519421e043e88ba319463e9465248458be220dc8e98ebd061e0cf23ecc217077e2dc49168fcf19411c9e3a08c50878f31443af8fa71952085c2c18bc518a20f2c60f807d0b161a5c6508c9f0a56189c58d83c71872231c41b8f55159a1b945458dc51bf623dc2388421146659b41068fbc8b0700343478ceb2d150f1e10b83bf096a2f1434783c6896b085c1df8fa719520f2c6288c1f1b1a38b42328fbb1942083425a8ca2842f0efc7d38ca918060f3c1e283d117ca2f1439387b11f4e327c60f8c51180632a43ec852b0d1e33b42fc8217194e0aac3ee87e9194632842c18837118e4d3ca9d8acd0442259a155c68f19da17e415542178d1e1fbc10b45f983b617e23eccfa7183e314465487d91f4e32a460f8c51118e2b340548c390ebe499c6468fa71952319c98f8489891232b240dc7910fe30ddc47b47279f4e32a41e88bc5078a307c62883bf0e4e499c61c80a9159a2f5a393c7b10e4d1f666518b2505c2) (ReplayFast.packedGroup 6 0x2ddc13a478b88e203ac2a7475f97ba5f8462c474191da01a239fcc4b18b22ae462d473d9e4e323a32fc6eb0cbe2b92333c6671899197e7a6865e807b16c401e46fd923e1bf49e3470b9a7e315237ec03317f51bae7f38c528dcb23ac5b346678d96314a32fd79718b51896b6b8c448c3b010467145698ada15a424a45e587724d9c97840a7a63611c204ec09d014d01a60348c508a6b19d48e24529971e010c083873d20c513be45e878b1c89122628a801288e7037caa943c7801618920d0c35d0a9d01a67d38ca900d2300c0d08cab078e232c56680a91ce90eee8c8968e870305f41c043a98b3e2d043ac437d84d640a4bda932c86c71ebc3da877d0a110c9e3b98acd1516354c10f8ad31c7e37d46c984d1064e01241e8964f1d2e2cf2193c773159a2a2c6a9821904423a0c5698e3f1b26134429c85350b2e13f44af8d330dc22cf431a429989a21dcc46385f11db64d3c5668ad3043e088410c8e3f0e1614e41c386672a2508a62e8875a842f0c4c4d194a51011077e347865e839310b45a0416f885a20fc277415f90de25da078c5ef237d01a62448fa719521ec40348c8d0ffe0da464f8b1b01e232844638acd15962a2c6e28d071ab2068465583c7083a3acc98e8217037e14a43728421041a33fc21895851f8e307c1af9297074e07cc0b740f1995a1bac0af8c1f195a4e3c12380f119460a645698a991a2a2e620afc15f034232aa0afc7851f4e32a43d88069191a0da464f8b1b078e0a645668ad3159637146838d59037e057c13d8d8d18720d7c848809f252e122c4e8822902de1e0c13c82bd1eba080c12b93af194505be848809f08120d7c4d1832682bf3e9c65487b1193e0f1c0df8299159635646838acd1b8a0e640348c8d16362f940af8c67002e3f1c0e4827902de30e41af9297064d07264608f5d074e01341288ca282df01a41cc8fa71952057c6338017178a1ec414c8acb1ab2323476f88e720a9057e5f2829915962b341e3816f0392077c0af835f1ce9057e7d387b105322b2c6ac8ca900d2327c6469299078e06fc6838acd1b8a0e6458d9297064e30e41b18bc516ae3f1c69184ff062e057a1b1c437078e23c43d88fa719520fb4abe839118f614a405a8df6864f4a64848809f1481077e7d38ca90f62327c1e381bf05322b346e28069191a2c6c4608f5d0c3a187c4d1855b03be55f461c9091013e10220efc7b105322b546f68acb1a0e2b4c71f83c70732323464f8bc51f8e348c023831722ba202427a41c99a0e0e64034836104921e0c4c383a713da0af4193416f97ca0a645658d07159a0f1c1cc8069191a0da410681df039209240fc83a713da05bc193cfc71eba55f461c41c99f4e32a41e382170f0a2c6c0e482271346273210bc83505d22b7a0efc3991f4e32a41af8c39086e480c1ca8bc51f8e0eea0e4c20d1f4e32a43d88c9f078e06fc14c8acb1ab2341c5668b1b252e439c65181c91046209c8758ca683934a6478a8adf0dca0ba452041bf8dc620cc78a416f8f6201a464682991596327c6568acd06be4a5c5f28d0715a638fc6e283c707322c6c4f68f5d0c3e05bc2108cff178a3f1c6918047074e4574124855b12b505be8008b98813f20d42148ade80d31d04653806903421ec464f8fa71952027c1b18b1b19560f1c41382991e2a2b345698acb15aa32b436485291b8a3d346838a85284e546c80086690ce22f1433a80e918ce239c75f8ebd187221ac43682e506be1fd437e83a5036a1322034c7b1193e3e9c6548ca706c60e641b48b1b034232ac0b783c7104e0a641238f15159a2b4c5658cad0dca1b8c6e28f4d1532341c8008d15194601a41348c6717ca0ea475f8435086221ac4ad905283432494656416f8f62327c7d38ca9194e027c1b187ff19560f1c41382991e2a2b3456986df1516371454e8f4d153240042108cad02de328c3fc93051e123c6c7d285b917ca5f0c1f58d8b042d05be44987c8813f32b404f830709f219343d88c9f1f4e32a458d8925125e32ac65383c70532209c5668ad31e2a37147a68e3f15321b2429486e50dc63c24a8d8ca3178a146473a8c670fea37ec2f88ebf1d7a28dc4ab886b22d9027e27c836307323e9c654809f0a32005c6518bc50796233c5698a991e121d7a04fc4f9013e328c3a08845194d02be7eb8f08813f319c05785211452068404f8be507d605ba04fc1f10f62327c7d38ca9015e13e41b187ff16360f244678acd15a6371471f816f07da2f14023917b0a6e130c2f88593194e24e465582e7037e32847e9841d252614a410e809f081106fe11a92ce82df3e9c65487ff037e05bc224838f041a24e40ef41bf846a55ac1c78e2d28c9068628f8c6706c61ffc7d38ca9021606845f28055079206fc1f680d1229106fe7d38ca909f2147c3d88c9f119e2b4c6e88e3f037e042c5e280470a6e17c465381c90166045449788ee84df1b2420e41c99f4e1ec4085807906fa1cfc65641bf8f62327c0df83ed178a011c29b85f122e506fe224810b0f623e9c6548e57071e01e4068820d06fa2f1481f81c9037e43120d0c3eb060232840b78775034105be7d38ca919560f1c4658acd067e3282057c4f906c63e9c65484730a42147c3de85190f76319c05790f702de2f941f58265285a32843ba88c7159a068419f8caa83433e9c65484491cae0e3c03c820d1db6)))) (q (q (q (ReplayFast.packedGroup 6 0x7c67e416b803e05aa47dc01f13fd04b600f812c91db007c8c348e9803e53b2058c01f0161237e00f92c68c1b007c30648d9803e609a46ac01f2e95234e00f97b6918b007cbce420f803e083a461c01f2d8522de00f8f569167007caa748ab803e4c4a44fc01f29e1213e00f8b6e8803007c2004809803e57da3fec01f2a211a6e00f869a8807007c20147fb803e2fc23f9c01f196d1fb600f894c8d3f007c34f47eb803e33523f3c01f18551f9600f8cda8fb7007c4a247d3803e25223e6c01f19c11ec600f894e8ebf007c63946a3803e1a8a39fc01f19311a9600f86a48dfb007c64346bf803e303a358c01f17a11a4600f87fa8d1b007c6664677803e1fca32fc01f1985195600f87fc8c97190c26193be88d708b4b1f429fa4d611ac14f461198221b3c60245d7ab6e11ca2c6cacd1fb6524a2b0c84129264d1c53f858d0ea9152612b8fe31f46171c43b449b9b8a239403494bf1b0230ec46c8c0488f3186c9e444739972326c6828af087fb13447a341398272546a1fac3131c0d0fce6678c2d1d8633121f3c5030c210f7600f946718b904fe09f8cb887831b3c6294297803e23940348c990c360bdc67090510d65090e00f8dcc83db2d9c37541bd803e338466a8cc317e232dc6078ffb19ea0a020d1c8e51fde068c4658acd1b8a23e44fa90010ac1068e00f8cd519b6378c7bb8c868327007caae40cf819e02ca0c5c877092e2ac209fc02b193504f644097ec818718c431980c314a504e6a8785ad08e64dfca8c92e92849046600f8c5c810b23846724021928e007e4628021003d0106210820d2b0900ce13e89d2804324ac30e401f83465b5c46288b3010a007c7fe802117f6313c0198bbd01e618744728069123e00ac9e380a914cd00ce020803307fa04646258d5f116d0466472891f1166008471c8c5b0be25c2c179808517f6068cb6b93c720be46e2072c20d1f0d00ce072813d0042007c71c8085116623940348c5b03da00cc02687cd2b1e247c4b293c709ca1b3c3d88823292629fc625926f189d00ce0d196d71c72021400f8c5b1ffa2fec5ee8c5507822d2cbf44021808222dc0108e392e16316c0198c57027236843ed93c70936239403488e30232227c62c41399c72008407288e500d204fc0de4033810a2fec3d4884e80433d9c04288c50dfa187200fc021189a00cc00f818b013648146a585210a3e043c08694ad222204e446996908317064c62b401f8486064c62b970b1c72252c0198e3919ee062c028801f0cee0e6404288b311ba046414b87cd1b72552cbb384f91206240432287a1016a08345fd88b3010a5d4c71c81a32dae0d6462590971c6a369a14bcbfb0cbe2adc7b9875e848738e462d41939c72316c14b82430326313401988e500d238e445986771b424d6c9e38d490fce021a14bc24307ce00cc3f68c4c84870214b8581a32dae097c3d481ed810a1bf20c9cc4d032651ac6254193810a36843d481ed03464f1ca5f8e39006619dc459970b2b3e239403486cf1b022b8c7778c4b170a010c0c98c550d7e1dcc54684c316be191c81891e109f25eb20c9c0332e160a5c0c985491e0907b60198677010a5c2c0d196d726b61bf412f4033808222dc0428bfb1c72316c019946b008222ccb8581a32dae2394034891f278e34d436780a9286102b60a882f4806702b40428bfb00664f1c09fc91f01c902b605680e583465b5cb85808504bd02b671c808503465b5c0568ae101ca5d4c48f93c718b63154bc88bfa815b247c4718e390232239403488b32e164f1c69a873e810b0214056880904860fd2056c809010a5c2c056869100aa1f4c09f40d991ca01a2042ce391b0a5c2c4a588ab01b207b404283dd15b604f632a813c83db03643f283f32f16362c11d89090279021606c808512665b2c09e408583da175c32a8ffd11664f1c04288e500d2316c5ee87bd18b107b60f68c5681b307b462b8a9f00d200840f685d71dca22ccb8581a30d4e0364626868d1c2e1fac020891f278e56cc367847911f62b8c7b98c550f221e3c10684c31d8256845b140d98d4e175c0f6970b034603641f9978b1f9a2f047ae90612afd03665ee8ffd04a2068cb6b835f0bae230c6308c5518b2249c08c8c5b2692192c4128a950c42188c4e58a9d25e634fc06c86b1080e2572461d58103465b5c2eb81ed0082249c5c9464b98aa35dc5ee4555989e2bd462543f581be1a441fa924f2e1602b40d18555245a0e4ca12864a916f247c09e47d392161f4a17ac2f50d9a1ae20f6cda103d9197ebca926118a911764098aed102106f60de93c683db38e40f693c714aa239403481bd91c6316c0de88b283db5df422e8c4f101238e40f6970b1e4107b60f6970b1c72238c46e894a83db068c32f81ed1c41197e03488c3116e0f7471c8aeb18aa0464b8588c518b2316c412865f11a922de0d188c31166345c62a8ffd00d25b5c5de88b718b1230e461806891ab4f1c468c8db0c39230e71c811916d203944598d17118a187446d93c70e7f1b3c39f48b78c365f8a3f6d70b1b4219dc3f641bd823206f2459d70b18a522b647480689157238c495891f124e4f1c08c892911ca01a462c8c5b113f209c32f4855a4de31ba427c03314f107ae1039808827704ec0f54845a9262a52010cda1004120266d0813d827a4f1a3decffb1e324c123d8c7492b1e) (ReplayFast.packedGroup 6 0x148e41187cd118a142c44089152c461f2c9ec82710f3e5c7425d88870a46004c83e8a0d80ce59549d948878b9a24bc4434a05992a209c64d40958086224404d809494072f1c0158bc2910f605c3e5971d110d280636a88f32c0d2686ad98b672f6116e64be8bd28a171fac41387e481f316e430d850b147a268407c91390d6d125e2848a39147a156c12a849690b317c471386a90eb51c1636583fc85731dec4398d7e847308e438297ce847308e415c885916a127fe3088bfa8c772b3431d8aca93fb4c4446349f78c3661aa4fac95b0455184649886112a011d96565877d1ab2355453646118d7e227406c88c7159a24946e28c110c22238c3b249e58c6e00d24ecc0f7169916fe30d8acd0b7e20cca4949d3a84e043caeb492386d20f4433380a917a5176630a923725810cb60838cf10bb2430a0d4c2712f2502be4528597114d011633d953d27de004a018cba7065a2e3a005c02f15822fec1e88bbd008a315c482802f0016312c01884f90a065da4627403198b62b0c057400b97f60f445de9059120a011401783bf001606a40188c4f0b3b54f486740318d2a013c018801313a6130c2ce892309d6313495197311c89274e32685fd18ae15943f48c550ee6248c460861b13a61bbc321492398ae31543b98c5b18c2239c4918c3118be5a0441b8add1eb5002e482802f17f60f445de8695077e4164027803109f25da4627859d001615742fe81a90025167630d8a168017002c2758c550986011462b877317f64c841b690be8017011462b890520b200bc5fd83d1177a13e4bb48c4f0a0a1a540278c5b189a231c3098acd15a6364c7a6800b0ee61eac3bf8c550fd247e42b184c30bc218c472288a32cc616744a7400b98b624140178bfb07a22ef400584f92ed2274a005c04518ae24140178bfb07a22ef427c9769118e2b346c98a8b189e313430985050a562c2c1ae835b06da0dbc00586331c8a28d42cc84d71bc24c9c8cc8c5e93a7313c6268613217d1b0638c86c080b30cec574404b80b2012a001c35b000518be45f862e81ff119407f48ef8c2a3efa342c7d10d091c4633e85828beb5e6c2fa46a78d4e1c423a3c6a711dd1626353874680331a9c00c401b8d4e006a2c2c6a70b110596353858480d30594034457d8afa01a237bc6f700d11bee37d80688df31be403445798af201a239dc73b00d11cbe39780688e571cac03447298e5201a237ac6f500d11bc637880688ddf1bbc03445818b0201a239bc73700d115d62ba806893631d2c44e88f110d25cdc4d6c0d90fb5269600e851f27591b063658d3c8ac30094360453d8daa577a02bc6e30ac1012e02b853c8047008c02543ef80120fba001c0031499175e2eb87cc88e711cc3e643f387e61f323a4c01d0e9126661e48d0a9323491c56340ff87c203fa3c0c6d5251d1a163c08684930f1a9c6b443b38faa0eca4c0c3df1e51182e7ee860a92fb2d6c3e64977a29a1f324b9c67914ad25beb5086fc92cf55443124965aab61f32146c28d0e7d0576343815c92bf1f8cb0441dd8c2a07724aec3d31cb9253e0128d328fef12a43fb43fb87b60fea4a6c7ef1dd917d6c0185f49297009c54949498052294a111c0270445251e01489808d431f5435049458fba2a424a0c7dd269524fe01389e492670f5cb2d492b87b2612a494caa71a1d1c163478704924f1fa4b93491f87d6393248dc6871361078e34581e2922f1b2c69041358fa204d248ac88127e9244e4cc8d728e0f1c1c8fa490f85ba245a472c2eb1281211e7238d728163238c058466797f21892330d6190cbd1966b0a86fc8a87578c31243bbabca1872133c5430ff5083e26f91f88353241482c8267077e521c63040af808a315c0578c58808b0efc4829059005e2fec0228c608093221457c404584d62ebc61888c7159a02a4748402fa0b224141df8bfb07a2314c5de802f18ae09ac4638acb1ab236ec6278c6111ca01a4a708baf0c362bc462a8c3109f20d649d1910d18b100be0178045121e317a022cbfb118e2b340548aba805f2fec629802f1896231c56a8a8515a62a6471f8f4d159a0f445de905904f6241462d85f1041e041c0228717219619c462684f91e923c242988537099a01244b7897112e6287c4df83bb0eb606a40ea8b1500b25dac4234045920a2fec1e88bbd005e312c62d820f020e314c2f888c715aa2a145698e3f0f5241641df8e271de20734364865909f24cfc29b80451dce050433c86611f1e199c363c6c700d119665fd802f1896314c62d88c715aa2a141e88ef1041e2ef44828f050777199c50b420f98a6231c56a8a85159635645698a99189e0bcc7da90c1230a389c438886f034a1742017c7a917f60f445de9059120a0efc0f7804f189e0bcc017820f0fde1fa40348c5b18aa186c4638acd15962b545458d931ab22a14a64865901d20eec34791548777314c5858c4d0cce0eea017d059120a2fec1e88bbd03de00bc0748c4f18a6231c5658d590056285a017cbfb20b224141e88bbd03de313c0278c53077e244c04091b50d1e31344638c6111ca01a4333802e92272414489804318c1244e6ff8904921f2484630490b8e9e13ac3478b5f10c1242636f93e2893322ec1a387d2819f5a5c067401f803e1262228c01f08a1241600f8b4285a7007c169441b803e106a17bc01f05ed024600f80909207)) (q (ReplayFast.packedGroup 6 0x2b546f68ad31e9a1c5c7b58c9d0e3203cc37c8649016a2c240938751050e22a2443c04d19a11c0e34783e288672384acf42df8dde2e32133c369079e099a156c2ad11a20ab438182df11b61fb216fc88725520ab4483939305ae216ca0284a702e613ac3f487a3041a208c67480b5009a243c478892518263b144658acd15aa37d454e8ded07062bdc45f835906b60d742a78a1908660b7c66c882b1025221e48782ad0fd213ac6748703110e00bc4928c13113f0f445ea488791a20ab2333c9250c390ab63f494030cce0ab434387da8ccf1fa42758ce8855b0364026882f121e27fc4438667113e0ab4462861b192a325c1c588c9159a615478a42ad809a243c6648ccb1796232c4138acd055a37147ea8b8c918b227c333804d105e27fc487888701b2239c48888c528a92446669817b1881227e333804d105e27fc487888701b2239c026882f0e7e186c34687eb0ef6243c4629237113d199e026882f13fe243c44380d91222186c48a87eb0d1a1dec47386672dd2227a48ac9ff07a22f2c5e68bcf11ce1dec41386672dd23d6a488c73f07a22f0a487c7e928a523161ac86251776310c6cd8827159a3c546e286c90d9e2e34b19488781b21f3464d8cd7199e2f4c30d83d128aa0d64440c8e7188d20be3f494d290573ee466f47fd8a7e0f323e0d4612e820eda3b7c23b07b2572a3b1c76312f51bd637886f500cd1d261358b0c8dc3006c8eb4689928604622e6c3c30d6112fe25f91968a8315fc2a041778c2a1acc8f1856d09ae05dc5d242bda0fa5c74a984203857a092c101457f82320646497861c819f543c27286792a1e4be42d686a72b7a064411a80ce8a770e441ca823b08050bae1ed970107f509d6c0b87cb21d62454440879f046a09d4b1182eb064a22ec29d90ae8a83187428589df0f9905b63e5816d0f3d148e9d69763021e24ca17fc6150e8108ce27484df28e6528423d41eb88f613b437b945b0c920bfc5ce411583d604545a94207a1d61f2c11982071cd6019c0b0841e83d74eb424c811580fe04540f5841e8933221424c94ae8a0f1f2c231895f1f2e15fa282c04d23ce1f2c25e85050f961e7c875804d0a0e57543b793ac8a0f020c4418a7b0f811416a2890eb0f9611945bb874903d6107c08a8163110a5e1c03396230b9a2daa279c2512d8d12f6272879e88c71f4480f41138cea13ac4cf945b16be113c08980650d4d10564738624879b20ac4148408876b5b4c03c4389acfe4caa0a3c603028d0bfe83e84e325da15e489b88b723ce130433292f0858b1cec39b801283fb0f3435841f98dc24ff20f4c95108e103b65b394e316ce5f945b38ee501b203b4a51892119ae239c65c81f919121b2c06c8b6719721c644738c4719ae20c44178b370c36231c99b8acd099607a20fcc0d9305a4d1406f82ff041a24bca1185d72aaa1a3c23141e993d627b48f1836502a103b65b388c7159a2a2c4ee80ed12422f4a076c0ed124232e2076c8c715aa2a145658d5915a62a64566889d01b200ac57880ed03d220bc41894a30e32152c204861b15ea141c28290e712c221d429f81fd269107a64908cd6829b02e44a4400f93fe238c46d88e7029a24344d080952962208c8b5800f125a24543e582eb125e09ccb8e90af03d1003e8b58095171e026c1c481f9059653641de800f0f921ff4ab582350cca004c162949b072a52648f9967e83f302545c794b10136208c12382730026043c70786710f761e8410681f90a1616e21c4c095171e026c04080830a4252b43e487bf0ce20ec408680d5097a529c53a948300ce411c3fe414d91b6238c41189ff01b22444a588523029a020404188912aee513c17583891d9a1f243df838b0c360ed466e841507b60edcb1684f3047a1e6c81994a72482317a279d5ad0f4a4d1405a84c309e5105646d8c7517e6091c5e988c715a6374420a43b591b60e2c12380d9118e2b345658d59076a2fbc6388541179e524410686891c1e316a344c3b127ee591c1c94541965e046c1ed8b31076e32140748699005632d21dac8c7159635645698dd1159a37144138bed18de10541da8bcc882b208ca488355041a22843d284c308a50ed606c83db076e03a40158cb312621a642a082d48717281464b43898102020c448944f10460bac1c4868901b2186c27c94b11046231c5658d590cb603a470783bd076e091c3dd83db216a07e21c4cc9b118e036427c8acb1ab22bc4b548cb885d722444439622829b238c46d9577121a05320fcca0d0b7105364ff8823122252c446288e311b6148c47383891d9a45e43e487bf0026091c3e797ab118e2b3456a8dc51bda0e2c70783b7077e2bdc62f89cb1b8a1e1441189ff01b20b5436c86db11e6283410682eb0f4a122c2618ea113a2068c113890f211e01e40fc81f7016627b40a6861b082a30da1c5c0132f56091c46d882301b20ec401f81bb097a13043d28585041a52342d185b9076a0e2c2528a0dacc22fbc6389491179d0ed647388db01b20e4432484212b423604960893118f90e261c4801327b209cca3087cf077a0f6c9fc4389904652c4462852301b22834aea977f0f4a1eec46382cb076a2b341c48dc518be0b5436486d511e61924b034a0d8f9e60ec9f8851309d21e84138823d1419231644089152c461f2c9ec82710f3e5c7400984bb2baa00fc29d8e0f03d1) (ReplayFast.packedGroup 6 0x3b3474a8589021a0144047418383060dfa511c02b18a5287e2e88b41201a598a50cccaf18763084bfd8cb2942f331c6178c49193a33641af861b221928364678acb1ab231dc64e84ff0e464022502cbbb256630da4efc7191939271e61792b3193926fe6358c9115ea32f24d0cb7f18a9264e2d3860a923b037c48e49618fb2019a493c3b7293e043c009936b12431f6403c863f0cca377248ec4e71239098e0298677055d08261318208828317c45238a8524de1d6436481cd0c920504261981a8887110c9164905918e046203acf731bce26dc03a879091d31dcc4378d7e836b06d499c48d184e2082204ec09d0195231638e84f48fdb32cc67c8cae8ea302045d445419ed654244498d26856f1ffc2a08d7310220adc409466188924d4232cc4dd2f7517663f1980e8b9f10dc20f80190e810aa607098170fa23d0c27684e500ce01e413282a88b9b1f3c28c93ac8ac75024334451d8f9a08bc65c4349a8ba01e21a1c6d514e10a9648288d105490c561a787d712864384425908b0d690a961a486bf0b9a0b4c48283150fda1f3430e80d9054a196430a89310fe60d0c596851d2e2e105228ec68d05df1dec177410583b604121a1c7ed077e241416985cd062a0d2430e82a512621fcc06c87cd0cb21b543f286bf1ae6046c39f82f702e24afc1bc88f91e2637140e68a670ac505c652c8d9314ba356453f8170854b0d2430e83150b9a0b4c482868f092624c41a4861d01b21fb43e687f30d9e17341698315009e14ac3f2851d0d7e0d5c6b98905077e198441b801515c62b947b98eef1e9a173c3268b2d30861a341a181b70ee64efc6d7820d04324f2425682a50c46091c3a845cf81b21f343f986cf08f2238c47643bb8fd21e7a18ac315077511464df81d4862b173c0e5c3bb11ce072a159c9b10785072e1dd890512620d243f287cd0776114432f8315120a17640e5883f05a616d435f8625015229fc06c875f1ae6173408d87f30d061b3c5218659127a0aca2ecc7cd0d7e189421385d901b1072e1a481cb05a616d448283c306921afc31280a914fe03643af85cd02361b3c937873f1486196430a86cf0be22b745088ae313f6297435f8625015229fc2138d7321ae4ccc696875b11d22d020e5c2d30fa2072c85a431586920eec18a88e30a8117666c083c2873b3f8c3d787ad04b2154218ac3490fca1d7c34687cd0d7e18940548ab5084e0eec06c851d06ae35cc2e6811b1eb6179c571839d138e53ec2ec831506123f0a2ecc15902ae27ec21384f509b6264c48a877f03ea1764462439d86921afc31287cd01522a541dd851d073a238c306491592a247542a749079fc615443da445186921f343f288370ebe0eec06c890508a2236e04383c288a30d2435f86250f9a1f9441b8f5b15ba28445718f730ebe1e1421383bb01b235cc28e88e308a223b498e8b7f2ba621ac9428219098e0544a7d845b2d02188c57d48c381421aea107c1e70d2a083a251d53d305d118e33c84630fa23ebc25148638f1e1e543bc82e90445072e46d81ca88f311e439f45cd8a3a41142e686be8fe32a2c6e287f10f29206e5458d932d2a440a341c7cd0ebe1f943f982f714c90f0e49887f283970eec1e181cb0b9e217a2b1c61b0d9643ec31980e923110f0e47183ba86f72a2c6e2881a86930d2428e422f8c2a231c3658e7a841f013c811902d045e591c289820e839714740e58349878a09864ff8c12829f21840f0843b029d072e0e583ba820b0414341902c839724144928905125e1f34482826101b2147435f83c30d62208c16987e512621fccb9186cf1fce2b9c542837b03961c5ca1383431de21d7c3f493a90f3a158a0e5c8230fca241416982610a3a1afc1e186b112621fcc1bd87cd01b23f9c5728f4d2e46072c19a834926f216bc2b18ebd0ebd072e41187e5120a0b4c130851d0d7e0f0c35888c312621fcc1bd87cd120e072c00985b50d1a238c22888631362249c3af41cb83b63d6408283032d6a072a483c8230fca241416982610a3a1afc1e186b1118624c43f9837b2e461f3442885af08a2158c3af89b10d1a16d40098f5911ce11522dac8932f35158e02787e9270d0dee3e680d91fce2b9c5428ae314d22974367851d0d7e0f0c35883570f0a0b4c39f926f0c361d7c9e4890f0d821962130c823120a236c1dd8925126214744ff83c50f9a0f0c35887e51ae603642da80830fe63f9c5738a8504c21b3c3af926f0e7e0acc37e867913061a3419bc9b105df238c3f542b38be21b3c7f38ae7150a2b8c52e8ae50c2a3bc4b9092bf0c62449c999875b0e3a0dec1bc84c50ba207545a089bb066e14fc15982ee84c314744ff83c507861ac41ab890501b2020c040878505a61fa4a29865904c22244a2742618d9618540278fe715ce2a145728f4d15c629a452e808304c24f2419a86c111521cfc2f085150d06158a46dc90511a324bc1dd47ed8fda2412462d1cd070903768f980dd039d10e621c843b23e51fde3678f548fdb24941dd41b9820a076cb5381b90e76072a28ec51d07751d466ad8e068b9f249448243538cea267ca8785191ed601442ae85a90b9e0d4a093c7ff15aa2a145658d59159a2a2c13d86270a56331c60987db0fda32ecae48825264e11243a984c3041a4d44ac28bd5208230bc09397bf0fee410c64e86751aea5b847b541279976))) (q (q (ReplayFast.packedGroup 6 0x13c08286dc83b32374156410999be2c8449d8cbb18260e1c042956d19a22cec46385f1159a2b4c5658ad51b263d3454c8d59150a2bd464e81d917aa49c408482bb191618543658a91224e3bc43ad838d0e3a114215dc8dd1e0a4d8466c41d999be17c4668827b1676290c46e8cd910563454b3188a723020c2a042c0852865025e2728068810b025c08d88dd19b2304c61782a5070e1e1449d8cdf11e20aec0ec80852b3d0aee1ab8cbb1676322c30a94710d96232c05f8acd15962b546c990c904f227b46838d59150a156c360893d14c5076646e8cd9182630bc1ab82a5070e24ec65d8cdf16760ab463b88c7159a2b4c5658ad51532341c54281d919a220ac873970f1e123f8c42c8623034e15420eccc13127632ec66f88dd070e0ab44638acb1ab2341c617835719b22b348648a9d13d6272c1528b3b11c231240ec8c9d13be283430d802b01ea45fc13c92990575076604b88dd070e07642314097a86624ec5ea8433127632ec6098d9b159a364ca798c8b185e0d5c46e8cd921922b545428ad315320a941c38cdf16760ab463b85f11486025c668882b21ce1fe47f186230ff9025e49d8cbb19be23741c38c131b362b346c994f319160ab463b85f104f630bc5658d59256632741ab8cd921922b545428d0715a638fc6fa82a516761ea43e881d91e7a12f43d08f970986025c10685391c36048c08f8859068a0e9c13c89d683b30e1c3e882ad18ee24ec65d8cdf1642208c42e885b285e38c422688670bea5e6cbba8f5303b252ba1c3cc131276337c5908cc7099e0e1c37c88c7159a2a2c46e8cd92b92209479f9583025a2fd40828fef15b51be61c384cf19be331c609893b19762cec59088dd19b21dd4412925517ea1be463b88c70be238c4993812d116221b410c82212f8a2b6c19e8c9d134627ba37cc2ab0fba04b21c3c93b18262f546cd8acd1b261be46458df507a2133c66f8cc716762c844708c492b3e042474b83df070e2bb4538812c8df324ec65d8c1317aa366c56a8a8515a63d345668a8b07a2133c66f8cc716762c8431388dd19b22e244128f3f112a4c9c096821915b6230457e44cf99be331c609893b19762cec61782a511662b345658ad51516364c6838a8511ba33645c488251e7e2fd457f84cf19161434549812d23222cb464e44cf998e336465d86270236130c5458f3f104a37d41ab8b3b0d521be432195370d1e31dc2f884cf15d6061c99a46a98ea62a2c4128ec7043222543ba89eb1bea0d5c864910d0c36188c3548ac695ff304c66388dd19b2337c49d88b3159a2a2c4128ec704323cfc1528ad51bda37d46c98c2f19762cec5ea8aff19164b649c08a932e4205fc33791f095ff2f546098cc711ba336466f893b11662b3454588251d8e08641528b89112a3cfc56a8a8515a63d34617835719762cec3138afda8662bee864805d221a188c4a8853f08e228bc52185f109a92be60748316870f03141c3925c95db322c5698e3f159a364c5458cc71676560c63b8b3d2c9d2bae2f883571c6222c4806935712ad19863308b2082eb19e40ba4ae987a24762570d7b50f810c6e1eb807d06925f7427097b520660c6a250c0311aae2e9a244d7b5094104160838d19020a49ac244417582ea325a39ecc210e7a2f1a081ccbf18de040c9224a5596421c1c03e432d87c20cb4856441796420f362248ed681570d7c30a815901d602e4055420f87ee083a15dc53f079a156c2a7835f15f6136c4ad8423068a0aec20b856914a92b6e3ba8acd15962a2cb408f3f18922c945fa4ad98c2a406217eca750ce63dac17e4abf9982334c3ba8abe927724ec59045f78d961854319874b1ae61cfc17b926f0bee05da56bc77f1593156c07d4ac78ab6298e07d899b8e3a069c3ab40fb933613d407d83448d5f364c5488d6315251aa635486af0d5a40ec00182f4871b431c1c689ec8a671b2c49e86310e322bc49378d4d0bee14ca462d00d14c513be4a784ef070514b638d88c481f31b2c31886330e322bc401593d1226a353429680f8958b0f641804ac199663084658938d18752af66218ec319952aee0fc814c8dbb617464e45c990f64fd20c5c5c9031517de36e85f6957352440644ab781a20e4a549ca8b152622546c987752bda2ada553caa700620b1255bc66d13da0d744a4863506ea555230cc6190c2e2b4c54c8acd1516102446b8a370cda354c1f748318eea20c410e8790954f2e9c08382472d0a19c2482cde712092a4e7568a92953f00a4012802725ee2bfa54dc91315fd29ce6ea8b16899b13342628a728daf132c4a4854f02a21b5c59991e2952f3ab444a90f90cda1022549c89508112a4630a86d72e092a06afe8c4894fb320c3ba8c7e8be749ec2f94a798e5219a22d5ca790b56223ca9e45ab94f216ac8724a798a3245e4a9e8d0094e71d8c2044a718fba60fa52dc0af14b529b63bb894e94cb2a2c6c989ed2ce6354a52fc7731b1e140c684472f8e5e004a52dc5f3114d295e30a90e294834a5c5204a55814206ac40a450dab062e221c0c359084a0e02143c033050e414c29b845b17561432529d5f9187d29364f18408824b02dc0758124948f2bd464e41a186b6068222ec06b10da1172386c35912a205444f3870d08e11d665218759086a2312522c21907c9290e368925a945320e475b408f9aea3dac28c9117021e) (ReplayFast.packedGroup 6 0x32bc2218c06892b098422e892f05ca2cfa22ec4ef04c10b964658acd1b2637d46e2920f05ca2a2c54f845c85cb22fc172402380ba008c219cbff19123f241708c348047008c224802f086624bc66344338892008c017892f0892008c01782a504c2099c4a083d105ea32ec6688bd506de1dcc4a68fef217d0dbe36f836f06d629847b8402380462ffc21988e31915008e02e844904c2008c6629559195e110e8c988cb187a2b34193cdc51b21008e01188cb159a37d46e28d9304c2125459f40238892098401184ef01b2238c772832716ce0d0c06c88e308860c9e02e86151972335c46686cb159a2a2c6c9920b112a2a44193863089df232c5668d931b8a37d417a8495a41e110cb2f82e508b9118e5a0875a88bb1254465444391962b3445f88c10aa1008e497805d089209844658acd1b2637146fa859d2cbe008c17a8559241e0b944f6845d24be35ac20e93991d7618ac22142e5917a1de4172445d80ba3714a2289ed28921854456841c85eb017467240238892232c5668df52cbe0984295802305ea497c5b3845d0b950bd64658acd1b8a483c6fa8d932bda118c17a82e58eee1bb4277402380ba232c5668df52cbe2b4c6e88d9319722fcc5c195ed03820dfc3168ef52a3e54bc063877720ce256401182e5129d16762ce82608b974e0c5f3459d80ba232c56688c1117e1544672456991820db41b78d9c882b0d6420a4559885e1ba406391c68aa32a2c6c98dc52bda27b49078fb706ba2524b448634899f041c935859c897310bc8ac8e8c81c712e40718773118e371c5668ad31516364c71f89dd08c6482c3098b3d18c9038e6498b2718da184c26888c71b8e0ff4bfc8acd0dce02fc6e28a6512b2038a25cc05d075e31d47c68ccf0ee629945668192892b2b34af68463918e2b346e2920f1516371c2ab84090cda42fc1ae89492cf64c82227c44f118d117610f90b3159a2a2c6e28df52bda483c7db92ad2a5e10244a4876088a3232c54d844f96622b32226c94300151126496962488870d5c6e28df5259a27b45158b190c2e1252219c05d08650e1e4758c3c865b1ca46804103865a2d9c0818bcd177e1dd4740410396ce0f446cd8adf159a2b54216842f1516364c6e28ded020628ac20e8af7070e1022196c05d166e335c5e983d1018a233c1968acd188e364c4778740886731fc6418c89105a49b47e48c34870f232c5668df51b26031458c866d0c6a18bc1c34417869e1f5c73843cd80ba33946638bf519b2087c9494387a51a56e41ad835d12910d866a28d4282db05b43078f34865b1dd44668acd151637d4af68a9720ed0c9e89389488617256c68f42f5a37a087ca8f42bb8cf20cb2149c6210c46156c2ac85690a5a0bd2143c77b051215a440841f98ef21e420ecc73f0c361fcc84e86fc830b24c464e414d864e19bc4b8405d964224e4590805d0ccd012e3b9804b0b961e3a0a5c3df2f8a014c737412d937e32ba02ecb21124a0172093c533192102165048bbe80bb2c8449d8cbb010a049c645805d2e3602d4096405d80ba50ca08fc3ed03c2036c0a54059918e2b4c71f8dd10be2011c2298059098622c4695829280bb05345fa8c2f0792049c49d8cdf118e2b545428acb1a0e2b4c54c8dd1159a27ac6c98c8b00ba1e140428cbb16421854365822f1e8e130c0c28cd104a24c1466c864f22ce1e7c10686911ae20a2c00b833b17aa07e408f80b902460e9c9c8875b06c217bc2b041859642112465d8c8b17ea08bc05a932b118e2b5454286cb127a185461783c9159635646838ad31c7e3d345668d930f0a2cec3d48533193a17344708c77189217c48028ef106be1d6c38b871d02fa061408d8a1e830b31dc5ea86a5008e12e20a6c05d16420f34042412780ba2c84042893b1976113c33088dd286624045ea8cd9082e2fd41e988cf159635640938c2f2e36195c1eb80b501c2083411a802d08f601e463b8707030a32749b88932824f337c1e988cf15aa2a145698a991c7e3d3465d8b3b260a221c63b85f1008e290c8768f030a6e130c25487a50c92083405a8b59292237bc2c582490f1501760428cdf198e049c02e412d845e50ca093cb210cae083499391d080bb50cc49d81271916331c617805d17ea0f244648ad5150a2b4c54c8dd11e9a2b346c98a8b1596337c0428cbb16762c8448b86150d9608bc52b8c771e8e24f400b84cb17aa07e405c88d7264e0534668812d1e6622bc41d871d156505366178bd51b26322c30a81f90d9624f46838bf5198e1ea44708c4906be1e1c3b5899b029a2314bff4127a86630bc02e8bf5079223245698a9919be049c668930523a1049e59080850892049c9a88bd4824f1ea4617805d17ea0f2449d88c9010a0da466f81d9024e47420eccc2f127632ec663805d17ea0f244648acb1ab24acc3d48d0715a638fc7a68cdf18ee17c4023853708a612a44708c4911ba336441293270ea6422414388b080bb50cc0428b2107d624ec65d805d1916222c117405d810a24ec65d8cdf00ba021459083eb2a32110c46e8a1680bb09ec6178cc716762f547c888c9159a2b4c5658ad5153a3d346ac8a852566017464e8a5518ee17c452188e11892237466c8775104a4c9c458845d02130b8c4ab4085810a24ec2194085a8662c8449d8cbb18260e1c042810918ee1fa40ec8c8b0c2a1b2c4638fb317aa)) (q (ReplayFast.packedGroup 6 0x23245668dc5241e2a2c41b8f1d2e92378447b903b0432061c0f48480870f189c3a588c9159a2a2c4ee8a49015231244758cc885f7210c47b82e90f21060e6fa90e7018207a20b3c67327c20bea03bccd1166a30bc45a835704a2347c77981b106fe0a2c03b88730115031e1ab81831c3500ce01988e300ba00cc06c80c7198a059c65786cf0ca5059e063803312623152063c03313fe03640118627018e23245668a8b1b8a37d454f8167015200545248387078b238c6594387926207064738c3082cf017406388c9159a2a2c6fa8a9f006627fc011862702ce32e40e088e300ba09ec4648ad5150a2b2c6838ad31e9a2b34545889d01b256ccbde8cd72ae21e4407188950432230430d8afb19362f4cbe286a91859070602e80c711922b34545803313fe2fcc79f8e0082cf510c01940e380ba038a063c167018e00cc06c88c9159a37140e08cb506e31b3c187c8e3083907b63998f6a83830364471892f03d9059e019892d1262316a071cacb2d022202063c05d00665ec466e403380ba1ea40118c13018e339466388371e3a23246308acd15a62b2c5458dc501523d346838de911ee312421780e30b2a1664956903b23a622a43ca8bf5117e0c3c0198b25067a30bc4f783a326ca284c0d8846081c7017467288c9159a02a46248dc51bd22b2c6838ad31e9a37d45458627167622743ed874b14923c743648c61106e1ea420480e317ea2c9461783570382059c45241c189162abc80689571fda21e2071cb3b043e29dc92a84c3117e25640e08e8f01c50c9e41e86d91e290beea9e866885cb25444f640c780ba304c0638ce5118e0b6e56680a905031d04624410b8ce6042a0fcc371134627b2063c05d018e339466f80b116ce589402e8ce503330bec65d410b8fae49a443d90e12f123d4ca57953d021619aa0b7c61b210d031e60980c702de315402e8cc1198a250c17d8cae82df01746628b6717d20fe41c340c7818e304a071cbd5016a5d62063c05d19ca2fd44648acd15160a0466c83f90359008e01180e30cbe031c30e87e500ba1f3437e80d90daa1a343b988370d7e2a3447a8ae31ee629746f0897900ba1f3406c92bf0df9031e02e80e30cbe1f3401187e5106e1bf435f8d730f520b6c3f986df121223d43af8ae315ba3dcc52e8a691392031c15281190332036430a94f30d624d7c3fd821f14ee445c3c882f70e7e449c25740c781c6046402e80e305b61fcc37e865f0f9a008c3f288370dbe23d45718a5d0d7e066406c94f3018e01743e687e706ae156435888370fe61b7c47a8ae7150a2b8c53489090ebe35cc081816f0ff62cb417b968f0e7d031e02e80e30f9a197c35f80230fca20dc16d86fd0fe61b7c47a8ae3020624243af80c702de25043fd416f93f63dcc10f81f902dd0b6e0718199053324c408c422191da10544c7419981c61872063c05d0f9a20dc35f842f018e1d0c46c8b250ff505be10f8a772a5e2522081c42d04424862071c05d0046038c0818c7d1912322c06c86cf12dd040e02e80230332038c0818b23198a55646578c07198232f4463816f1b8e2b346c98dc5224e23e494f896b08e20654148c6150719040e011819901c6040c14881cb01b2185436a8e431516371490589dd241e23d416d883719690a4602e802301c6040c0cc8b37197233740c98ccf05322b3456a877318ea2a2c6c98dc5150a5324148802f054a099c1e88bd3020a2a1c1d79191241627b41ae89490ad10a4602e8cb919ba2cdc148419980ba1ea41728bff1912066402e82e5191231fc5ff8023190a038c63e8f1d11921b3c56680a90e82259a172c05d0046038c1728cc5180e31541e7805d198a556465788cb23262b34193896685cb017401180e302060b941e2802f079f0a941338b2505c2259a1e2c05d05ca008c0718103135a1b5478e8b2f196a232ca388acd018a2cc2172c05d0046038c08182e5005e0a9413383d117a65f144a0841685cb017401180e303262b545428acd1972337459b8103052326b4af689eb1bea364c54586150d9651c454886af14ae24f48848f4705b625e42659863242e153c21189b3149e0a420e5c05d0fb5040e02e8c11180a286c60640e381c6040a0ccc3cf078a0b84a3e41039fea3132071c0e318aa038c081819900160b920ccc05d01c6317a081cbfb01c724c4663805d0332040c609802301c613bc0e5826707a2133c5ea4199982606642778cc68333304c152826707a22f5434a81e7020a17e483f804f19ce327407480b50c26235472284f9098615742fe86010026260403381990f4d040e0818cc6832322b45b3410380ba0644609802308ba072c1338b2508660df4be281028867231c566841701524f14b8687f0882f01744638acd18ea3e3466e83af10365fe4532920b107220ec53641919826053422e8cc6829b0a944a082668047008c08c819100470174219805d113a110c0118b23198a301c1e8844f0329008e2248443005e0a94011826104ce053402483d101c6231c6e38acd15a62a2c6c980a91c7e277420b86df06de498c59e8c3324e22efa20bcbc724e230ea024c4170092014a0a6c05d0886112401182a5005e09841e8826717a6012402e8ccf0ee631d41e88bd319723e3459b88c7159a2a2c071974524e208641b68c47029a5a7a024c26b009211b4a6f444380ba112424a8cc52ab2) (q (ReplayFast.packedGroup 6 0xa762d08ad121e1012603b889d0092232c5668d931b8a322c2428c131e463124592874129e6114212fc2791481012612180770f96479c026895f0092232c5668acb1b8a341c60980b1185e02a462494511cea3f9c41184bd1f2e5014283816308ae1d9c059407780ee18720a7d4f3166101de03b82430f0a334464582f519762cec2428c132326232c8848c49159a364c6e2976b053a23e4176896b029e336451382911ce9053e44e87ff168a166c17f8630826f12540548c3480ef18742b4814f048601dc4658cd105ea32ec59d8c9d2b3e04dc66c877b037e16343a042179fb63f9a09bcacb1ab221243a78c7715ea1d0203bcc130c9a053c12f86270486227466882f519762cec5fa959f042e232463b8acd15a62b2c56a8dc51bea374454c8d071bda2a1480888eb19b21dec15c9541067a22d4617807706ae04dc108822121ce13f405283c6867b2cec65d82f524e22f540238e7503671b3c0d98fe6842f1f84a69414f8ad2053c6094201813e06fc21a414f85ea085c0a7820111d6244c4658acd15a62b2c56a8dc51532341c5428cd11976336463b8c2f20220d5cb8782b90e8208867f386cf1336346a10bc243029e1f8c13d852b09d6242c8ca82211226232c5668acb15aa341c6ac8ded19a232ec5ea8cd9193a30bc44b877b01e63a641ab83a713da4a5c12b861f042d08863f194d2829f090c100822111d6034c4658ad51bda11a457b8cbb19b232742df874081a711941ef87e3029e3e5c25e962d01a602cc3cf816309da257a110c46507be1f8c93894db08ea4dac47584bd202a218421d95cf1f36107a100c8c904022b320b3c16708ca1f6c28d808c8433107c8b89234835f06bc35941bd8b1e12ac6a392148207000c287865f0d7e090c3f288370fe6126406c801515c6040c5728f4d1ee62b746b9802307ca1a343f887eb044206f479f931d0c36188c31082190e7e14fc4f785410ebe3afc75e886d06791fc6471849887cb143c41b87f301b20054571810315ba27245728aa11e9a3dcc6b986272d2637849df821911c61fac4d883e48487000c12184988fb755a49f097408933000c30e405d80ba1262341c05d0d051f4e02e963a822b017408a451d80ba1472067c05d019d16e602e85b88e8f01743a346a780ba1a9a3e6c05d12450e2e02e838a8baf01742eb447380ba11ca1f9c05d07e50a5e02e8296837b01740de413f80ba04fa00fc05d003d1ec602e89868f5f0174543409180ba02423cac05d2b6d1e4e02e889a8f1f0174abb478b80ba5092387c05d0e1d1e1e02e95608ef301744be477780ba25da3b0c05d1f411d0e02e8972853b017414e470d80ba3a8a383c05d1c151be602e8f8c875f01741d7448580ba1212374c05d1fb11b7602e96528d5f0174bde46a980ba25ba34ac05d12cd19be02e89648ccf0174bcf466180ba5dfa32bc05d2e3d194e02e94228ca301747af464f80ba51a20c9c05d032518d602e88aa8c5f01749eb462d80ba55c2315c05d2cd5185e02e95b28bf30174ad0445580ba11522fac05d2a05172e02e8b3680430174010459d80ba335a2b4c05d0fa5154602e8c2c8a1f01743e644ef80ba304226ac05d0f6112b602e8bd2892b0174644445d80ba3372224c05d199d106e02e8cb8882f017463a43cd80ba326a1c3c05d198907e602e885e83d301745f941ad80ba311a025c8430a1d000e02e8003198a012c60388c9159a02a44738c3c80b701746628fe7195d012e663800380ba00cc1c381ad01b2000c6678cb10d9e238c329400380ba07e40f48387197200cc0d689ff0046017431380d9079a1ffc4648acd15163374a6489dd139637d43b9804b00b6239c62383591d2e27b486380030e190f3602e88c9159a2a2c66e94c913ba2b4c7a68a9d13d61dccad9870f2ae2335cb498ecf1c622912025c05d11922b345458cdd299227745698f4d0ee60364313804b0ffe105c1ac89ed0c46106c2f788392d260f3220dc8c9159a0d64863877313da2a2ca648ad5150a2b4c54c89cb1bea11c421a870d1466086412a80030f261354474885903a213d2025c05d19ba277454c8f4d0ee656cc387969324aa012c3d7441780ba22021e6d2551322481c45441e980660e1c0fc88c9159a2a2c4ee81ad13fe008c31383cd03d232d21e6c0d911922b346e286cf002a0afe473963c83f301740d688e313fe03641c380330046189c4648acd151627740fc8c5f125e06b20fccdc516ce3f9c5248cb2835b318402e83870066008c17a84170ee623245668a8b1b8a277417d8c13015232ec6249011086610240d68c9d11d63f643c888f7043207e20d6c43311922b346e29011015231243b98a8b05f627745658d0715a62a646e883cd035a0afc5fa8259185e11944758e6919b2091c43a8d6e84b3403412c841a857f1dcc10f8b34835b01743b988c9159a27b45458dc505f64044219805f14a2122c4f48471146602a45698a99153a189c0d68fd919b22e1c3c88fe7095a135410c82b9057d110e9388bd4886721043718f14879b0d5c617846511922b3454589dd08e20684253808d11d60f3220bc03319a10f3e3288fa2870f00cc01186270e960e1c4ff94f7079e105c4648acd1516277421981e918b510ce02e8c5f082f24c41c343cf925a0e1e3a580330046189c17a9625182623245668a8b13ba0e1c66f81e98ee6) (ReplayFast.packedGroup 6 0x2a145668d9329e61254035878515a62a646fa85cb086a122c23889f113a22ca41c086c9127a13d412a82d287031e144638ad315323d345668df5095a0f4420d88190c92105c05a916f07060954112406b8b9601ac38e81d115660de671386c91032105a170c48b08e210d44e882bf05a70894747854e857f095c7f183a701de2ca2114d70f05720882108c0490422184407d88e7087508460248611026f04dc4648acd0152239c61d4137809204dc473802f0c2203643678f15104e238c4884137809203640178cb50d9e232c5668dc5057d03ee07d81370b9613bc22481e904ce23245668acb1a0e3564169855106ae094411583a70362012406c8211079a186c6b28b4d13d9084609b84ef05a615441ab802f01f6099c22488c9159a012406c90c703d22b4c54c845d260a2b2c6838251074e08ac56a8a851e9a37d420d88e70c9a03640d884ef0aa20d5c0018785005e11742e5811b035a42a411486d1018e109449e821122ae0264564422988b2172c2cf82e10d9a178c11442e188b2172c5528435075216ec4ad42d381f604dc277826711922b2c6ac841b07c2012406c846f215a5b141e6413781f600bc17082d3009203643088137163e32c465a8c2117ce50a446483270d7a0d5c11583f9159a2b4c56584b9218e3d346e88a991a0e122c02f83a7144a28f40d8834108c20e843da806f1fee0c34284817b8a5e229a09bc0fb0092184409b8beb07f2239c61f413781f60b8408d80490c2204dc06c86cf05a6232478a8e8d064e2b4c5658ad5107e10bc2138f4d1532341c6ac8a8506f22a6c245805f086a289451e815f02f624f460e8be306ae0944115899b06c649fc230437981f60b8416988c915aa2a145658d0715a62a6456689eb0236012430880d90d9e04dc7468427085e3c5441f8827064e19341bc8a9b127a017c238843514a2057c1c083571fc6431c4cd8951159215c427a86bb01420c5a1c0c8eb184d0de616988c91596341c5698a991e9a2b347ca8c15160e2f6c863848b00be09441158a25147a0e9c0d8834108c21ed40378ff7234e142209bc04901b21b3c16980030f0a00bc6658b2f18522fbc09b88c906ae1af4128822b080a2b4c5658ad51e2a12e454c8d07150a0e9c07481b106f225a41f287550b2e2d121bccb2f01b21b3c08d844f190a19e4729866b09f21c5ca1387b50eae1d5418385bd0ba10b8607d80490c22239c1708c3b07f22f9a170c0fb00921844133846f01b20f8414e88cb159a2b2c0548d592d8a30da14ec46f215904de62183f917dd03ee17082a50092184407d855111ce00bc20d845d0892232456a8a851596341c5668df501b20d5c86385cb023604dc0d6864d053a125430a86cb221227b449e899b15ad0a76017800308360d5c22e85cb01b209ec08d86790926105c3b0829d159e24f43ad899b0e2e0e043358af90ba10a7633c83570f0a1b2480586cd1ace0a7405a81f122ae386c211841881f7012447380fa86531b548848290853b40ac6b3417b8e3241b401540fb8092184406c82e1054a046c017813701f630ec0bd8cb481f719347ca861101b20a9401786cf1536232c14e8acd15962b546e289eb0152341c542900f1ec658f47fd8c15187e266c49e883d218e017c21a8a5109ea03ec2b883170c46230a170c04901b2184415588e7026f04dc20d8449035a0f341ac88c70e32186c85f8acd15962b544fb87731b2635645428417070e1b044878494826f00bc1bc8329026e0b8461d43298652231a09bc7e9009e243c4638acd026e02a4c2e8c3686f3231c5668dc501520dbe61e958d18750aae23783f7215501260e5802f805e0464024802f001507f64ce81fd0d7d00be497861d005e012415294cd04ce27fc024802f054a5334069c267182500be069892d00920aac0178118855724bc069c2ab0232250c06942ab889a034e30e8c1300920f445ea8049054a126c01782670556034c24c82f519a232ec64587871fde33641b7877b136e263c5718a5911f20de4319449984ce0f44069889d19162cec17a844f1159034e06984988557012413383d1093600bc15280230a2a0aac2568bcb1792231c3b98acd06f61b943e64515918e2b345658d5905ea334465d8c77193a02a457a828085571fbc155449b89361a2424d844d889a0122008c42b0021126e24d861c8a0f13f433a866927c20b1224dcc130092126c44f44fd8a221454bda808c8937304c02482a5005e49c424cc2f508a30b84624443b8f9a390a024c43b02320124496845081c703641e6859d0892186c3bd80e288eb0c4c3d944698d9e31f20cdc7e10cea14d427588190336159430186a688a310ec02488e711962b3424d8b3e887724bc02443e5919a2b545428acb1a0e2b4c54c8acd1b8a1dec36781bf1ec62a6c807858d086a30745f18a2106ae5c3c4cd84611a3d06ce02381b2878f144480e433d8e3216fa194cacd159602a46ac82ff94a630ea14ec8cb24da2b34a498c3a8093012463042438daa3baa09bc13717fd081e23b8b04829f1704023824f13861ed208ad0db03d101264a1861d0ad2012465d407786524c64204404985ea2274024807711962b346c98c8b1676053c60940778e820bfa024c049048601dc3e591e7009a232c5668dc5053a0bfca2887411fce208c28284bd21d638dc23390af040e045217fc0492b3d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b345698acb15aa364c7a68d07150a039424a86cb200a2a4449e875b1336287a072c807082e231c5658d0715a638fc7a68acd01b21e141ab85cb0c4e19e44c183070b6a07a407287170a5a238c33586691462167407484f921924d94298853709b20a0c41488a881cb231c56a8a851596341c5668df502360d5c85c8efd1c4e1b2436881a71ace0ea405a92b8815f00bc04c845d083613bc00180af095a0f446cd8033159a2b4c5658ad51b26374471f8d591bda2a1402480d929e6125402684170ec203941e686a30e3200ac9378e2702421b248f4853881cb013420b846f095a026c3c681e90bea011c48684f90f923b34338824701d20ec4086877906aa37bc094820d066a02d40e692a7094902be001802f0132117420d84ef0b96046c0578417118e2b345658ad51bea3564542804901b211bc14e83cd0e3200ac71390b9230a03a40d28b4128f206b43a48114815f02642778003029a000c017809908ba106c3d480330f0a445c02683cd119612541d78acd15962b546c98d59150a0bd429980d8813301243088099054a04da04ecfe711ea1b5463e4099809211bc30880d9005e000c47188e7265a099c4658acd1b8a02a422586cf187502360dd811080eb09445668acb074227b4683886f13b20e9a037d57b0eca2332035c67f0872074a001c00300d624c417a400380d60c7c001826080db246435b81590a7d000e0578003054a01ac13383d100da01bc046893117aa327430d8075198e231c24e8acb18ee356479d80e92ad101d63b9883700ea2b8c47b836b06ee3b22046c931088501be72180e500d501b63a080d908a1009e39490ce800709840358003063d009639280f720b50016686893f11ed000e03780fb080a000c3c280af00d623245668ad3159637146fa89eb1532341c6ac8de902ce0c9c8078211004a1024238817b1496061430d962903420e34a2a89ed00da026400288890e110016002802508e2068424889970916274421a8a2117b2089404682d301ea009c70d4099800a009423881a10922265c24589d1086a2884202878504f6089404682d307063f2404c8f3b004e30644878bb8804f027418b8460804b00940138e1b160505ee05780fb00d624c40bd42118e9610144648acd1b8a403c1938de9159635645698a991e9a27ac1cc8931193a2cec30d8435081211c451089e3149608445fa817b2c520a240d0854f28aa0b0c036845f04861c8c27a8339049e0c72121cb3b13ee35940aac4f50672296a036c61b00da1c940aa917c842323245668dc5201e37a4193800312622cec24589d108e2186c5658d5915a62a646fa878504f605ecb1481a1071a001411282d307062f5404c849d1e7631da0bdc8eb2dc50236245847113a20684a22877f129e08941c1406f80d624c4668806b01f624c40b3808d0c9a101405788c9064e2b345698acb1b8a3d346e88a991a0e37a4807821117ea22d459d8c2f04a210d41ab83a3144228e40d88461068201bc7fb830d0f6a05ec1b1421191922b346e2900f1bd22b2c6838ad3153237d4193893100061e1413d8b3b185e11c41ab90c704862f5410883291915084633f84390421090e1ab82e08423189c13d87850236074c4988457167630bc245849106ae27444cb83a3013a095c1128e1a83a719cc0f383f72d460372046c06b1262023466841838c2a090a046c0fb24e201ac49880af11922b345698dc5153237a40468167201e0c9c5fa8bd511d62cec54e802f105656d466c8289050e0d740c141678e8203ea07fcde9253e3edc21a408d91922b346e28de915aa37b49388465011a059c2538fc9253e3edc57b847103420ca43a040fb84c201ac4648acd01cb02a44988c4881c71a2c0f3843901fd02be01780af00d5031e3438492815f24c466f406b805e03ec10884ef08361124256845d118e0f445668ad3000637d454c878501c6154403581e9260a167447581ad21520d5c4638acd0b960f445658d0704a24d9407780eb05ea0364863822b15aa2a145698a991e9a37d474b845904aa167c2f186cd12b61d6c2ad811d22d101ae10884ef01c615441ab802f0892117407d88c715aa2a146f68acb1ab2341c5698a991e9a2b346fa8d93095a0f44001841b00920364a7992b3218e12541e6806b01ca598c2f8882f082d01c64cd871d03a20de2035c3cd01b209ec1e8845d0892172c035854b1486074c063871d0e3617c4092834d092e11d2035c0d904f60d5c3c283d108ba11242e5806b01ca3f8c16985e3015e3fdc03842d3891611c44e882d281cb238c38740e3842213bc07d84ad07a2000c017844908ba231c20d80e503d2012416b88e301c50b5e4638acd1bea0f4447381ad2152231c5668d9301b253cc24a878515aa2a145698a991e9a37d41e885cb1d2e01ac12a87070bba20a4471859c84ab0f4474b83590b9619742388b29051217744a894551549039610880fb118e2b2c6ac8acd1b2613bc25683d10006106c02480d929e6125407283cd01c61c6430d8cf305ae18ba072c21109de03ec25683d10006106c017844908ba231c5668d9300920364a79849507be11bc13d8ad5150a2b4c7a68df529b6239c25384e5035a0d6474b80e504aa0b642118f872a6e08343d28cf3285d039606c85ef0d9a1d6c0e68707015e228c19a8823094a5b4c21080e484ab106c25688c715aa) (ReplayFast.packedGroup 6 0xbc3f2875f0be2026406c850f017e142c3418fe715ce2a145728f4d0fd61b3c08180050f520a743c686b10ff6422449e8b7a81971b3c2f88ef126661d6c318871d168207542628215075902fe4718098800b0264498800480130bdc39f86fd0c2a143c3f986cf1ae610f40ec9721224e0024a498ddb14ce29fc2c7817909564f2c1ad8946801320f441f805f146a135c0048d4d1766158205bc6bf0a1e00bc06e40058132239c002401f866a3af2002c09901b2000c06586fd0c2a143c3f986cf005e02dc3c2868d0fca1afc6b98625109e0d64054842716020014b8b8ae315ba15645338a7f156a007c05f877d0ef61dfc52e8a110d821ac448a855b0e7e279c07187fb0436252c16080f102ae2ca2071c0031ae61a343bf877d0b0e27442ad850f0d7e02a455a87f3005e1f9413d82ab11ca0d343f382e305ba22a491885e912b5037628587eb082a4682065c09911ce032a069c8e70131032e04c80d90006143c3f986cf0d1a1afc312884f06b22b8c065873f0c360bbc4db40cb8006143c017809901b21fcc36786bf0c4a001405a80b70d1a1f9429a80c5866e1d7a060c0e9272102de04c893102050266001861c806726ec197401f818a1b7c47c91c715c6230452e9556800b0d642b74003800624c400f400385ea000c00282a51826099c5928450804b1cac00cc5fd13890016002802518262f545fa83f91892006464581830e8100660178cdf1826006464e802517aa232c5668dc51bd22b546f68acb1ab22b4c71f8dd1000a2fd41fc8c491676000c019801f0e96013463b806b0e8228348079849086a26f427a81d70672397c81f80b706ea252c27d957a804b304c04c8005003200bc66f8b3b193a2fd430d88c907f22b341938d931b8a27ac6f4900f00be124452889b5004a322c36a92bf25823cac6d492ab06e61bfc2b887230a79009659d802f19be00145fa88c9159a37146f48099064e403c24889b508e2265421a8409159635646838ad31ba23d344f583f91892006464e861b0236000c019801f0c4e013450680e3185e0d5c4f6802509ea403418b8ff7049a00d407a828b02b6252c06584b722ae23cc35d4099982600145fa83f9050100166098005000600cc3e88019005e007c66f8bd5167632744658acd15a62b2c56a8d931b8a37d40548f4d1c7e341c6ac8ded1bd2312459280e7185e225c63b835701e603049b28345048e034c04c9849064e283404440d3993a3fbc6459333036a17144078ae88133337c59d874b0c4e23acada8cd91e2a17542ca91810b32219c7f88530800b304c00180190066007c0f3820f013209ec0178cdf167630bc64e8357118e12e45668ad3159637144f580a91e9a341c6ac8de918921d0430d8327141a55ec002843500be102452889af004a13d480683171fee03d4452959102b623cc8dd86ba815f04c412f40998fa200bc592826b300604d467794df2132176c25d929100261e4c22a87a6803300641df82a501a6000c00f878d004629d457040199826037400c8099015e000c019801f0e962f540738b3b18ee30bc0c183571916232419384b90ce62b345658ad51b8a341c6f68de9086a26f419780fb17ea011c07f40fb803e00bc0578099003203745ea8183191619cc001803301ce232456680a9189210e453a87d111d60d4466c80fb0d923ce207fce5f025202d407492350eba19aa07dc01f000619cc53a846725360864195801281cb20fc19d88f705d240fa035c83d0bda3c542cc84528033304c001801f0066037404c80af167630bc1ab88c9064e12e45668dc513d602a46f48c4900be124452889b50032322c30a86d51e8e3cac77486ff2556494429e401994ea0064233806a81bb304c16d88c88037264c3b840198cfe079c0268a7501ba10e402a846709460184163807f083e006400d91d702a502be6098003003e00cc05780e501f62f540c18c8a81f7000c00f8033015e02643c6804d0ce629d491997b51192004c56682731b8a02a45ea8c7718922fd447583bd19b203a479589a71bdd0396001801f006602bc04c878d0e960cb44648acd15aa37140548ded01ca2bdc63b80fb1b8e03fc4de8bf5018a0fa433140fb800600cc00f80af19161ca401786ef05fa48d2072c0af0e822eea057c78d309d02660178cde803f000c017809909de106c22e80af054a154401983570f0a012406c801f079a232c38c861b159a2b4c5658ad513da364c7a68d071ab22a14360900925664a6424a804d082e1d84713918509fe04342e8401f8092036400180af054a00cc3c2809909de15441ab802f08ba106c2e587a90c9a0394256801f159a2b4c5658ad51b263d3471f8d071bda2a14a798495009a01c420b87611486043407d81e90bea011c08881158bc62eb2088c9f9145e28d42648e2300bd03ee1ab80d91b2653cc24a804d082e04340388df50c9a172c3d4827b01f61c6c26d89d514764334088812102464d9470d81f304b9044638d8357021a2a743ad812510b21aac36690bf0eb2598c462880d100209e440a40fb86ae12540268417021a036452190b901f6389a086d00d24f903ee13d8495009a105c2e580fb11c616744359663066103ee3c284db09ea28cc21a89f92cc6048443394dd26c9039602480d9013213bc057855106ae000c1528033005e117420d85cb0236201c20b88c70ec2)) (q (ReplayFast.packedGroup 6 0x137c2b293a102a61e7a0bcc00307ae1f8415e417180060f5c823886108f613b437b874f116d059e0018e3b099e11fa0adc38f000500760018063006252f425083fb1cc20b142ba87a5003a4cec30786c682af000c1eb8a890fc20bacb808051173a137c28883c720fa1e7c2af857d28e6054e45c812a81f7000c275881901f614d20a6c003103216c4089413780062a241eb904708f6218403284ed28b62e7425e87470af633ec3dc97b5059504d6339872900461bbc89b86450cd21d4429241259746000a091c003151203fc1eb904710c207aa08ec79725e9040e03c95e681ff000c1f6867907c5031600184eb103214d406280fb8de62d6200fcc61003e0bd2073c42911f9007e663800901ce007c6688b3b193a3124617877306be23245668acb151637144f68d0705f6186c1e78257134627349f581911aa103c600186870e89039e6638cd10006007c64e88c9159a2a2c4ee8dc50ee6012c4a18cdf008320dc6f0804111ed032621095848097000c4648acd07ae0cfc66c8cbb08661634456401f85ea3184663804b0e96007c6688c8b1676032202fc009258217ac95f404b998e232c5658d0715a62a645668dc51516012c00f8cd11916072c65d8b3b189230bc3b9941b113a4244219835f05f6017c204825913da2ac42a4866c80970bd46308cc700963342071c6150daa4afc3b580b90185012e025874b003e23245668a8b13ba322c064cc49032e1dcc4648acd1516155c78a86d501910376001867b246609b453c40c991922b3454587731b8a0bec5658f1511ee4efc215848109961024314876280970bd46638009009623245668a8b13ba37146c98acb003e19346688c8b197631245fa878722c21dcc2ab9091092218644cb876b13da3ba47a3836715760322025cc6127c2007c4648acd15a62b2c5458d931b8a38fc54c89dd19a2322c0e58cbb1892331c3c3889d069e4244a0d87731e2a107417d882300962aa406e80e30c2a51c4227876b15763d1a071c003154e0b1433486710d4a043c3f7887f2faa004a06ec77309f213f43d6831918ee59dc43b40d38b02177a011c6730dde19140118642803f007c17a40bb800608dc116940712c1007e00f867311922b345458cd1198e02ec060cf1d106e1b2432540238e5248cc53c959d0d8e22b47508575097d007e01182f50182034c00f8c4881a723245668a8b13ba2b2c6838ad3153237146248cd1185e32ec0ca8bf516e61dcc1af8433212245847798d1f086a032e2e3895a8183008c6248c610182007e66388c9159a2a2c4ee8acb1a0e2b4c54c8dc5003e10a42158cd1185e072c65d877306be2274219934304b227b4238848b12a22abc2a440c58dee47d2060c00307d62324024c049159902fe00180df2a361bec37b891e80470bd40018023016e23245668a8b13ba31841eb80a91892007c210842b08520e3c1c8820d016a331c5ea8bf5017e00b463b40bf8c4e14ac5698a991ba22b344f58a8b0c9a334465d8bf50ee63a9c59a86cf086635f40258471147214b451983ef242a254435940b7800612849a240a980060f5c0244023800623245668dc507b2026400f8421072231841a480a916ce008c02d40a9800601f42708cfb2f6a5f7204cc00307b20126456802f998e008e001833f19b1007e746800b8d9e32ea004c3690007000c08c8009000627fc59f800b11922b3405481c08013000c0178020800b32cc4138cb48007000c4988098800700141528003005e007c0118049017e0304ab68009016d030628780d90d06238c285400980061afc01787e500461e1402480d9003e02fc08d852b009a1bf417b873f0fe6143c3678d7302e20022011c01f00061fcc0178005054a1f94287865f01320364367801515c62b745738f7313922a1405f873f052e49bc9af850f005e1f9432f88370046189c35f87fb1e7e29dc14781bc817f00141528003053a07f49af87fa816f07f43fd40098dfa1cfc30d87f30a1e0024054971714ce29fc360401f8006026434687f30a1e0364367801f0e7e186c47180b6803f0014152809908de0efc001801f0dfa42ac00187f30a1e036436786bf0d6253cc52e88e715c6213a00fc09900061fcc287868d005e1f9406280030a1e1fcc04c80d90d9e007c473884f15c627ec35f8625084e0d6429a84eb0cea02d44cf8b5f070a1a9c10685b10f49007e00187f30a1e026406c86cf0d1a00bc00287e50d7e197c3b98837002a06dc546837b15ba0db42618ab5003e1cfc30d898e803f000c35f865f005e1f9406c850f0d1a06dc10f87fb041a20dc0118005054a0efc15580bf0ebe007c13140bf800a0a9423783bf29b619d40ce4005813224c4002809901b200bc00187e50d7e35cc28787f302061b3c3c280bf0a161fac20a8fe715c62b745738a5d13f6272454280c10dfa18547428f77224e1ac4065875f100e0bdc14b85f703ba15b42168947042a3852065c6cf224e185474285590be23bc499980cb0eb61c740e4837e8183034c0018103000a013406e87e701320364017850f017e142c341875f0fe63f9c5738a8515ca3d345718a0713f61afc20a87eb0d9e1ea43f2862511b22c0405a80e30cf250e46b3898309da16d43538ebd0ff60154b26827d0181038e28784270fe61d7c2f886cf0d6224f43ad899b023a4e441a292d116f61c7a06ec0030fe6) (ReplayFast.packedGroup 6 0x3bc189417782f2051a0a7c5031aca053a067c01f11c601b40678177125a007c06c88c915aa37b462b8af711922b346e28c5918a6313c0df877b042d05de00f892d019e01b40d2801f11c603644648acd15a62b546e28a991bda2a1462b817715ee07340ec8c31177a314c8488c5917ba06cc62541d996c2000a0e6c01f01b223245668dc518ae2b545428acb1a0e2b4c54c8c3118a6424460b8c59039a312a0bbc8c915aa37b45698a99159a27ac6e28d930f0a238c44e80d90a561f84a69954915ee208c0ec81f31862313436a86150c6656e49608c530c620bb462c8bdd0b360804aa0852d02ed07ce00180d90bb207762619329189907063158d29186906ee08d801f01b21dec0dd88cd15a62b2c54c8d59189e312c30d85031aca39f4abd83e71e760c64392836713b5033e00f892d0006077408d806d034a007c47180d911922b345658d931ab2315c0f981c1019e15540ea41f38006046c44e80d907b6077c0f281eb02f6113c62641eb80060f6c9a2982d01be08d43c592f10c921394b1641e5aa56000a0efc00307b60364067911a83bb007c49681a500da007c471889d01b223245668ad3159637144f58a991ab2315c0ee81df18a6313c3678fe70c361c640158c1718b2439c359839f1006562a0efc0030fc20f6c83e971d2e0225d42108653258236040ef8c7c83bb000c00f80d911922b3408d80cf16162cc462640e79b8a364c36a861504f22a0c41a80e6829f61240a741d9889e2f020eacc8f0c362b020e9cc15140a30ea0d9c2b92a8206ca0e6c35f0451072600488cd15aa37b457b8acd1b8a310461d8bbb18662f6c0df8d811fce011c17389548383007c471889d01b207044668ad5150a2b2c6838ad315322b346e28d930392358c22741c99626320c60d8c7d18c60d7c848822883832c1c2278c34834b007c471806d125a06920dec70d1e2906ee60a8c37186606de30d83e6836b000c61e833f1881069600f80d903432d9c0c8c3c11e2906165668dc50139022e00183ed0e8501d621588fc80db24bc00f4027801230f4011c2fb0861007e63082f5003e334459d8c490046009c66f88c9159a0c9c6c98dc513d637ec04587ff00ea322c36a8615147e4b048468a4b084211c406e8c2f06be431c94682910efe0564036925128e9037608e800280eb022c6688cdf1192072c59d812517ea0314617835f0196327430d80748197000c3398aa32a0e061407d8690818b000c1eb9047030a11ea045ccd119be23245668a9d1b8a56d466c882b11ea23dcbaf8f1b0ef6102c356928c804f000c6248cd1003e1e1444e8a8917ea009c04580cb185d022e001802719a2007c5448bf5113a31243c28190804f000c00f8a8917ea008c6248cd1004e30bc1af808b1286327430d8b3b197623244cc90bf15961eac986408b800633445448bf5185e09441af889d01fe250c028819b119208ac5698acb08b2116c6e88e3f1532341c0459390804f334400f8023128604dc65d8c9d02f223244ef861b18ee4c1c565402398922cec668801f018a337c4648acd15a62b2c6e28a991a0e35646fd8023185e0d7c0138c8b211a4a7c51f843501ba3274098819d96520eaa06ec0c51892334466f88c9159a371400f8023004e322c8468b3b1bf64a7c2388435147e30bc1af8acb1a0e2b4c54c8f4d1b26072c3c280dd18ee065c5fa850113e9065e66f8b3b19a209ec45695b519b220ac452970f12ad04d600194731dad03760018a33167614ac3698bd5057e19b4946877d09ae08fc2a740278006072c16f86ef2b2a04d40ca4023818a337c62488c9159a37146fd81cb1676007c0118c8b211a4a7c238802701ba14ac0ca40dd803e03140118c8b0396337c62488c9159a37148468b3b1bf64a7c2388027193a3fbc5698f4d1b261d2c45695b51056228c0e285f2804f000c64583d71676334406e802718ee2f549c4819717ea2e545ce8047041a129c6b8802d049602e42a7419780060f5c01393890e52037411d96bb27c21dbcac39325031a3664378933f0d8d008e0e582df004606564568808818b000c6248cd1003e1e1444e8a8917ea065461780c50197250c06541498006079c1f6867f0291022e63b8cd117ea30bc1288b3b17aa240c1aa80eb008e0b8c04589070b8e16f429b40cb991609441af8b3b19761e1c464822b1d1a3c545698ad508b2116c215842915322a140658b450b2e166c3aa8f4703165d72065c8c915a62a64100898d0196562a062c003151222744a18cd117ea30bc128835f167632ec464822b1596116422d8d071ab24e440628c9d01ea1d3459c40c599a22fd44648ad31c7e374465d8c2f04a203fc0628bd518ee240c1aa804705c6503404541958006007c5448bf5113a31246688785024606464a1800319160f5c59d878711923a3478a8acd15a62b2c210842b0852364c97a838f225202d410686391dd2166c37f88bd08122d14101897a8247250c0918170830b13b4032885102ba060e0018d370f4a08ec348417b94e62c4a0bcc00307ae411cbe74153812e054c43081790207000c27684e50f36040a0bcc0030dde1e943248b5900f218142bc91f6812f000c37781e5088e03840cf86492656025a0a9c2a70005047e00183d72e02047c430847b0f3e138cc1941478fc205e434f8051028e000c0bc80510fc20f5ca39847b2942))) (q (q (ReplayFast.packedGroup 6 0x238c5f6415f800623245668dc5003e03646c08d7b031503ae06780fb00da232456a8ded15ee2b2c6838ad315323d345668dc5003e03640af8cb1196a30ec5e38c691bf60c9c0e68c2106be431c0e98f150bce1b6c21a895b074a03ac07741d3996a209c1e2415f8c4e033c07d806d11922b546f68af7150a2b2c6838ad31c7e3d345668dc503161e1400f80d91fce3604411842102be074c0ea88e31fce20f47fd86cf188255345f68c6f214640bc848835f008e04344cd8111822214da0eac0032a8608ec1f596d30691074e036818b01f6007c06c88c9159a37147f388231b0210840af82ed019e2b546f68af7150a2b2c6838ad315321e146658c4318e230a45e7909106be08a46698b45024a165c2cd845317dd057e00197032b0a4bd43488235097a01e207dc0030316033c036801f01b203ec4658acd15a62b2c56a8d931b8a27ac54c8d591bda2a1404e8af702be32c465a8c3b178e31f46fd8a3f107a209c30a95b925824afc5258471084202d43c092f51ef60e320afc00313d637146c9852b0f0a03643678d8108420bb476b82112122044c08e8ffb0fea24f441e8a37149610d42388a3303aa057c0e996290c361c64a0941d59b263094640835f0c2a18c437f84d683a724f40af83631b5a1854318854509ae1df46c3411d9b26332c6428c290c2a18c41af90e708f9044e00180d907ae4e3c70780d501d2047207dc18b019e01b400f80d911962b345698acb1532341c0898cb1196a30ec5e381cd18420d7c07d81d5191e04942798be681f720bc0a680fa839b000c9c7824711c65942089c06d0316232c566801f039a000c00f80d90d9e033c0368dc513d63f9c6c0882305da2d5408988cb15962b546838d591bda2a140e98af72122080c41e893d086a087c30d871915e238947ed86b32cca12c43bf8150843f30744ad828c840725a464b8c291e4e2f3a0e6c00301b20f5c7078697208e03a423d814d11962b345658dc51ab23f9c01588e30715062e067806d003e03644648acd15a62b2c5458dc51532341c4ee836f040601040e681b7031632c465a8caf178e30841938dfb0ee63c741af86db131e10d423882bf12a1062e4648acd1516277456a8a851596341c6e2801f01b21b3c8488fe71b020bb40c58327002a24f42db8435197a308c4ad980b0a59062e03688c9159a371400f80d90d9e10743ff8fe71b020bb454589dd15aa2a145658d0715a62a646608ccb18521dcc55e835f0c46266c1ce900d031623fa101cdc506de2a2c4ee89eb1b26194404e8b670ffe07cc36790911b021aa41768615257e3d1c2cd840908e2292c3c0829106ca219420684ab28e9073600f80d900da23245668dc506de2a2c02081cd196232d46578c21106e1dcc78e835f277e1b248d984c3133e323a0e6cdc50399010600181cd196232d40208cae839b0dc406c40cf80da135400180cf00da117420d81ad0236007c06c81cd092a064c30a86cb0a3a3d1c5698acb15aa3d346838d59150a24f410f82030aa2005c1af841713361d843ad810d02fa1742101c0030836036470781df0405087e00180d90c2a1be41f98e0f02f2080e074802b07990736001806d039a2dc40968691040107360678449003e03640e6808b0bad073600180df07da003400b846f271e57849a291751aad033e03680cf09a904b600180df0d1e4712067c12d019e046c036801f01b2073434888c9159a2b4c5658ad51b26371471f8a991a0e35645428203013a208c1078215064e20fc108821b18fa1b5430a8d3a84371b3c848893d042e38642f885b704331d6c38e8b40842f31b460c8b0f17be0d7c21a830a842b2cbc2278c8484232c1c6218c35253e017a107c00301b24e3c70781df048e03a4471811d1355080e03681cd019e1a44096820180060fb406f8393047a411c9208d3709da3c920e6c00307da04b4067806d003e036429580171c1e077c07488cb159a2b4c5658d931b8a3d346ac81cd02f63fbc100811d196232d463e8be7191e4a7c6fd86d5211a4a8c7a78ecb1aca10d43d5872502a904760018d810056108408e8c7884035e6461d41cd8e06000a096c01f01b223245668dc5039a000c00f806d019e23245668dc501b206fc0f7808b025a07f69c781dd1c1d07be00180d9002e4e3c70781cd03bb000c06f8e732bc1033e001806d003e03644648acd1b26371406781bf04762dc4aa4882303ba1e920dfc3c12781033e00188c9159a371400f80d9019e08ec5b8809d10461e94261801f01b206fc5378c7c837f000c00f80d911922b346e28d7b1b01033e03680cf11922b346e2811b003e03640df836f025a022c04e81b703de07ce49b8cb483df23245668a8b13ba2b545428acb1a0e2b4c7a68dc51b2601b400f80d90d9e360484886a9085218542279333122e3d1c2668ef10be210d461188bf021a14b20dbc1ef18d504b64648acb1ab22b346e2812d03de06dc6658015196106de3b981f3191e06dc61041f3959635645668dc515ea1eba0f7cc71002a31a20dfc00311922b346e283f101b211bc707936b2c5a06fc0e6c09d11c62d9a0dfc00300fa60b427084212f8253aa067c00300da007c06c800d0b060d2c4648acd1b8a39649e0406d819e01b459f41a58f62105a0bcc5290005013e001841b0fde160c02784950c2a61741f981ef079903be1af9053074a) (ReplayFast.packedGroup 6 0x78c1eb8a8b16ce1074ae18187043606d4214821f198e2fd466c8fef19162854112c36727d1087e6608c852b12334c55f93e90ed60d9c4a4421b8fba03ea0f1c32d039505960478747011e007c026806d03961a1c377864309862e22047c025003e023c456816503c6086c56c821f3076130c5168c8a843f01b410b421b800601b400f85470f9e1e8411a85cc83c7000c03688cb159a371400f820519be615c8a988f482cb22b4047802500da007c02681e300a2075c0b2821791922b2c6ac8d07159a371459d8c49193a331c66f8bd5185e186c78e832701e60d7c793865b0db60c5c1d28dfb0e25059600186870a323dac6ba9831123654f439a8aa302ba5b340b2888f0591078e00f81d700061a1c3ee83eb00fa411c38084e70c021f6405d85b304ca207c7a941d780da072a047c003003e00941eb806f115a023c078c7cf046660ea047c06d0a8d01be001801f128201441eb806d009a22b403781cb0d0e234407895e100f2190428987690ab901be6ba85ab021e4a440474025800601b400f803707da3984244818500de075c5b381d30049075e00187cf30764ef43d04025800600dc00f83ed091201b45b38f150d9200940e541d58e6e12ca037c083003e046c03691172522232ca278acd115a01bcc2b81d3a2a63c520c2c00307da122428b8e61001a01349a89345084211149a0854d01d501b6036892d030907466e2870d2c3d06eeb8e80028317000ca03891d00cd0616630894300d9032e391895b1a4501b6001801f00da036447180cb030a057c411827516cd06160c2806d11c6036400f804d03410616497806c82bf061446540cb8012007c03680d9001e24bc0c8406d8ad2007c3ea806d0196232c566815f1892062c64e8cbb26de322a0c5c8cb159a32ec6638c2f191612147f797ee82bf000c036801f01961f5428c925f028e45ac10287c516da4eb20a3c8cb159a37143c3841c8197032c0af956d028d057e00183b301961a7c3ea83d7035203ec02886a1209224ca07dca1d0005033e01f89328197000c3ea83d7035214646b5809f800638dc291406d8006007c3ea804d00da005c5d888cb159a2b2c56a8dc5153a341c6f68af718922f5464e80cb01e60d7c69183171976331c22d9091019e10745b38cd90dc623dc3ba809f080e10d440988170b8613d2067c8cb159a37148488acb1a0e4e441238a8b10f602c43e18bf5086613e412492a5134622f417d84088197007c617806d800601343ea806d084251cc56f860310462d9c43d96de80db000c1d987d507ae06a40268a1d2b0a5fac12082f90255007e00f80cf00da510a037cd9302f62cc4642406d80da03ec037801f018303644648acd1b8a313436a986680df033c036801f01b203ec060818b11922b3456a8dc51bda057c0658c5b0122315c57b8c311896305c627835f00dd024600186731b622a8c8f980650c16238c16a86c90d3a0242065c00302be01b407d818b11922b2c6ac80c1019e007c06c8b710d22015462580cb189e186c62b81bb1e76316407481e32a0d032e00180c116e201b407d88c9159a3714067951b0196074a0afc00300da03ec0c588c915aa37b45658d59159a371406080cf0e96007c06c869902be0c9c0ea81d1042e075c03680fb11922b346e29867003d075e6fd8af70c4e036436d843508e226f44ca8009177a312c5ee8c4f008e61240eb80cc842f000c11d96bb029a193c1da41d580061a640e688e303a71b2416a41d191c6237a0e6c0030ce636c408786431546264c048418b818201b407d80cf09d623245668dc5171a000c364940721de0b520afc06d01f6316a060c01f01b201b407d88c9159a37149e086db0db21b2454589dd019e04740af8c311bf6102462b8acd177a2a2c06c80c118aa2b2c6ac8ad315323d3441b8daf2d262e2c62740c18ce6030462a415f80da316a0a6c00307b2082208ed595000503ee0678931003d03be5668a9d1b8a2c0c61395f310d24004795877b1e3610ac356863a81d73c1c46440cf80da007c07581ad019e12b426a844908ba233c56a8a851596341c5698a99159a106c2e580d901f6125430a86cb0a3a24f405c814d0aa20d7c863838d133603bc22c84da81f711744678ad5150a2b2c6ac8d0715a62a647a68acd13d6106c06c80fb023a105c3b08a43029a15441af810d11c60d7c224845d0b961c3c2ce96631fc6515415c8292829b000c224938f11c6091c38786dc823b106c06c84eb023a154495983cd105e206433a814d16be1a9a08ec003083603641eb8e0f0d2e411c074847b005605341e640fb889211744678ad5150a2b2c6ac8d0715a62a647a68acd1516106c2e580d9070e1dcc07d855107e64acc1af86230c42047420b876111d228a442c8a4303a2261441d8e9f30c504761e68551070e106c22e85cb01b214ac33a81130c861b2449e899b092e0fd2089c4c311c618b207dc00308ba11249c782470e0e35ba075c06d09aa033c036801f01b203ec4648acd15962b546c98dc51bda2bdc0758113196232d461d8bc718d231f46fd86d50c2a56e47a384cd0efe2a0a089c06d01f623245668dc5003e0364075809d019e1a9456a8ded15ee2a145658d591a0e2b4c71f8d9303161e143678d8102260bb41089091023a3fec49e8327086a057c10d82171de217c49378717043e19a427c8537008e)) (q (ReplayFast.packedGroup 6 0x23245668a8b014b560c5c34007800e023e00587468117000c3eb83eb0cf2250c06f810106465ddc2c44007811e022c012800b16ce23345668a8b0542371456f8f15004e10840c38429005a331c66c8c9d185e001c5c3931d2f5216641098320805b000cc16802c8117000c0058b6711922b346e288f708424d44045408f9d16000c0058b67004a107447b86c90842061ca8d808b11922b345458027005a331c63b800719b22f546178b87263a1dd41af84c30b32131c4f6864911ae02d40528dee805b000c1eb958525ea083405a808f263a31ac5f4802d1791023e6378bcd005a2fb2013cb670542107447b8187188230f43ba903b004d022e001802500a6002c00f83eb0fae0d3c157820d11962b345458cc7263a3362005cac311c6022c012800b1192032c456400b91c6000c045800b11922b346e288ad011e337cc2b88f708424d4410b40bb9b120a82047c0030016009405d8655003e23245668dc507ae06a4af080b501be337cc2b88f70842023c1c740bb81160094005801f11922b545428acb1ab22b346e28d93115a1ea405d8ad9019624c40db806f013a1aa41fe81f3024e3302065cacd1b26012a05dc8e30006007c04580a1001622b466f81cb198e085c78e86c92b290286001807b0f8e4f8403e888d00ca15dc4108e0d059e4d140a6408b91c6002c05d801f0142002c012865511922b4c71f808b0396337c339856309f2331c63b8bf517aa3c74a74917a8143002c05088e30177151c45640a191c60094005801f0396337c05086c930ae3c52050c0030ce62a8c05d8a7507d6546c321805313264a6c009826929c9012e64595830e5a3272005c04b001624bc4a188c915aa2a145658d591a0e2b346e28de7115a32ec6638fe70d9e277c7b484331676312464e8c2f10863c9c3ab835f13362d02025c9430016009449788ad11922b345658de71b8a27ac6ac8cbb1fce1b3c4ef8b3b198e31dc64e884320b620140258e2501422562060c0030fae1a02005c00b125e227445689431192057c5668acb1892364c6e2806f11f20bb46458615056a113c0718cc680df1b54234400b800624bc456800b1046405c42680e1039e0662005ce8b115a007c497802500de002c060808b113a232447c88f5159a2b4c56a82ed1ba237b46638af7189231dc5fa8c2f17aa21041af842b008e11c424589f3220a1e2410982e48183009400f892f115a1b243678cbb000601bc43d867314ea48d4321827f10422e848f787c929a246a403c85a72536515a005c003011600941eb8943001623e42108391071e02d4047c20d00ef31dc5fa802d17a901be3eb834f021638dc35a884b0c1101b600183ed0cfe079cae0814880b703640e54025803e01b4012805b009a0304037405b80b6023c5b3806f01b200940de405b800601dc047806d004a016c62a88c901d62b342108c5915164c74106840080b7000c03b808f003e01bc03680250fba1c4402d95b10d0e2b346e28a9d2782316c3648c590e8a09941168f530416219c158870a80ef000c047806f01b201b401288c901d62b342108077305a074203bc00300da00940478b6700de23245668dc518b62a2c1508acb1ab22b4c7a680d91e2a1b6400f81a1163a03ac0c38c59128a032c2148bbd17ba313c03b84353092186c4f240cb804a30c2047c8e300df01b40108025800601bc00f806d004a01343e782050196005c47180d911962b345698acb15aa364c6e28f4d1ab237b457b808f15b203c456f88f50db61b5436c8c35190a2f0463c8c8317c210a4c248077086a2792078c00301b22b644118661071657cc3d084c3046a068c9d688f309f218c47f2408f800608143e7804d01b214648b585cd0f8a441c411808e81970024007808f01b101be012806f01b2238c064cb67011d01be001801f00da0094037801701b223245668dc5019224c44648ad51bda2b2c6ac8d07159a37141b7820315ee37ec19380f11e2a3f9c36d8c210e7a2f1c647843506be032a078c1f3106e2f2464892b3184503260018675126a1d14471826e80b7007c4718b670a82036403688cb159a37142a98fe706de016c1af8cb302de323a037c00901b2003c037808f9262057a037c00900062514007806f271e09c41eb94631c1e0364a8488e32d3219649fb80810b0a01949a080c901d501be0018e0f271e036449881dd02bd009600f806f009a023c012882303a501be04780251046074c001806f002e023c012882300da007c0eb8f150d92060410b406f803e01b401281f9011e208c78a86d519160614037408f80060094411806d0a56007c04788ad03f2195c10280f1002e232c56f8acd15a62b2c56a84211b8a3d346838d591bda23d457b8187022e17340e5874b189232745fa8cd919be3fbc6458c2f08520714373835f086a04c431b8154822f0e2400140f1800607e410287cf0cae208c1eb87b7035211ec33394c111962b346e288f708424bd4182964700a2616c499408f804a01b400f804d115a07e2012c01f011e05944658acd1b2637140128c8b0c2a1b5420e8631098660ea012c00302ca023c012806d003e03c40a387cf040a60ec3d084e909be08f411a80672caa01a405985cd1a72045a0a3ccc7028e327466c8c8b185e1dd45404147803e0cb40a340f18006007c1eb80f10006007c036808f02ca232c5668dc51596) (ReplayFast.packedGroup 6 0xd439c805b1ff624f46378bed00b2320a02dcc7119a6039c6424035842a3fec59590a308c500b6016893100060214003802d00d6007c00593af00b6025c3a38003004a001c00f88cd159a371441188f71e2a1b6436d86c915aa37b457b8acb1ab2341c5698f4d0f521ffc4298cdf01c248d46248a0d17ea2f5464e8c2f0852612430d835f0812231401a409780060f5c82388530e8d0216016893100b61d1c00180090166001c016806b003e00949d788cd15aa37b457b8acb1a0e2b346e2805b0e96189c49880851e2a23dc36d86d90842025c97a8c49085211c42488bf518ee2f5461789951382011c1af832f019902ce01689310006001c016801f004a002c9d788cd2b6a021400184ed09862b4c6e8806b012e579c66f820d17ea31dc5ea8453114240fa04bc00309da51cc27280e100f2019c11a8245093e0e3a042c00328b61e7c3d290ef280e1924321807916b215ec3b6406b80060fb434583e280b7000c00580d9004a001c00f93af00b6208c78a88c9159a371447b802d0dde565456a8ded15ee1d2c3138c49085201aa02dc003005a1bbcaca8007003e009400593af01b2232456a8ded15ee2b346e280970e96189c69b80ad00b60214a2d8f1511ee13b403382d900d712049148bd517ea01ac63b40ad80061924322879b1a9d021600580d900bb22b4ada405b80061bbc03c81032da644dc5ac85790ed900b60018025000e007c9d788c9159a2b546e28ded005a016c4118f151fce23dc36486db0db22f9c61d8b1f18d210a424889c1010a192440e864480b7000c0168025000e007c9d788c915aa37b45668dc500ba016c78a8fe711ee1b2436d86d917ce30ec58f8c69084210a424889c1010a4cac0818648810b000c05a80df178e0fa44ae405b80060024051802d004a002c003801f275e232456a8a851bda2b2c6838ad31ba22b346e28785001e238caf980050d9e360421082ed019e02140f8823528b64cac67f863f15ee0724215835f08e210d44cd89cf044e016c38b852d0e320c5c8af838a810b0024001800b003e009400393af0146003c47180cf11922b346e2802d000a360417695f300ba2b545428ded1596341c5698dd11396040c3d2820d010a191c0648af703921a8c05680b2819f20f44198cd281671b3c1af899b08560bb421a805b0e3614b44ad831720a603a418896ab0165016e176848b13e61d5c3aa805b1682428c18b8121104e44145f740c98d9e03fc0ba838b1ff62152042c0090006007c003805d02061e94106802500164ebc4648acd1b8a00b4051800f11c600146c082ed0d9e57cc56a8a851bda2b2c6ac8d0701be2d6403c8af70392162c056838b010a49bc10140ad8d9e0d7c4cd842b086a129c5ba851f0ace02b438b852d15f219c2056c35f08561b3c4f586b900b61acc056840f117a094c4c440a38016072a02ec003005a00940058007003e4ebc4648ad5150a37b45658d591a0e2b4c71f8acd1b8a1e843cf84bd1a6e08f411a84c3088e03849a892f515ee072c47193ad05a2072427c805d1fce2f9c634917b178d017627c8007003e238c01295f3000a3604176805d15e20e2a02ec0030d9e0d7c47180e102e6063c29080a30026350418383250666091c9c890530362016c38d822109921fd4669405b91fe1d542cf8c70805b016c005c92f11922b346e2802d001601744a1809c80bb007c003800b0f9600b4411879f0986250c03793151915002e016800b019e3c52005c8c9159a364c016801f004a001c00587cb10461e7c26189432ac6000c06487cb0f3e57ecab980691c6e148c4d2816d215e01743e9873b0d8d032600187cb03760f5c1b080c8819f250c3c340c980061f2c3cf95fb2ae601d406480cf25ea0634363977701fa071c49940cf80061f2c3cf94731cda138cb6f8883019e2212064c00307ae38dc68987c080eb000c1eb806900aa1f2c08f84891c6e1a6a034c0030f9604ca016c92f003e0094003802d00161d1a016c00323ce51cc3e581bb00ce038499593af02a61bec32483910c8a13941f680690d4602cc71b86650a45002e3e581bb0b4244742e440078012002c5b3800701b200b403a80eb11923c540c38c59159a2b2c36c80f1153a09ec064842918aa5ae43ba8223022e1daa078c025005a001c06c800b16ce232478a8acd0db61b645458dc5054223dc62c80c90852312c62a8bdd08e24c745bf8213098e2544112854e819300b46184075800e00b406c800b125a0682016c02d000e036400580c8805b001c49880f1004a01d400380d900162d9c07588c91e2a10840c38acd0d9e1b645458dc5196a2c7c61d8be7196632bc0168dfb1d8e11c41098951143103c60128075000e036400580f11262000c5b38f150d921b3c45b84c30fd903c6004827b00ea001c06c800b16ce007c49880eb11923c542108187159a1b2436786d91b8a2a740788cb5187632cc6578dfb264e1dd450c8223022f1ab44f04075925e001a013c6db00e9001e003800b004e0094286410180060f5c2448e610ba61cac363959d0721023e00183d7077236cc338846d2221009e0478627000e002c07588c9159a2a2c6e2802708522d9c1508f1502021d2c24085991711042e03e80028203001c0e540f18006533c3e3958525ea01f4116892081972d9c5458c5918963154bd38c4c800f3184003800b004a)))) (q (q (q (ReplayFast.packedGroup 6 0x2b346c9861b0f0a1ea401984950a6624c420d4033800601642a8835f082e233c56a8a851bda2b2c6ac8d0715a63d3406c861b275e07a4471859d00e21d2c03584ad1a4603ccc24804708b217143bb8129099205f4019407188ba186c2e5841b0ec24acc38c91852532043478190b907510176001802501b2001400583cd0c3600b40d685cb003e238c026859d092a232c5668acb1a0e356402c855106be09e494b805d095a005c59f405d86be348c79380ab08b22d7202cc05d1195002e0168025000a06b400f808f00ee02440f48071167e036424a8417001615441af893108ba233c56a8a851596341c5698f4d0b96106c3b0851d0d9604344cd875b127a05f402c85d080e3001404881e9011e01dc00f8025005a06b4005855106be2cfc313841708ba233c56a8a851596341c5698e3f1e9a19343c280d90b961ea449880ff08361d84256810d1486011c0388115022102460018005011e01dc00f8025005a0364c0b8f430b5e130c471805b092a185472280b5091e2cfa02dc003302e01ec02d400b80062b1404a800a811f000c00f802d004a036400281ad0b96238c403804d0f9e14648b58aab155a167425684950f8a219c448855108ba232c30a824706be2b345698acb04f227ac86480ab1e9a341c2ad8b3f20a60814291895b03d2441c2b59801104616ec398402d804a00140d6801f005a15441af8077011e024459f80d9082e0f3430d845d11922b545428acb1ab2341c5698f4d1262106c239876125661c648c2929909fe04342e88e268123000c002808f082e0e1c03b845d11922b546f68acb1a0e2b4c7a68acd13962a2c0d6801f004a00b42a8835f01b2172c04881e9012622f430a86230c4228a424a88e30b3a185c337862d1062084c46b84c30ab60544a8784ad008e2a3c0bf886b12b6104a048c01f000a009403b808f082e06b4016855106be2cfc13d838708ba232456a8a851596341c5698f4d159a036404889ed1262106c3b08859021a069c471859d0c2e19bc3a988a909920b8c9ae408f800a23245658d59003e0094016808f079a2cfc001855101b2005c49884ad2566106a047c005070e01dc4648acd035a007c012802d0aa20d7c047800315160364002801f012e185424a81ed02260d4a04bc1ad0aa20d7c049c9ed0123238c357408f81b21f742a09521092a024c2ce4077800a5ecc012402d805a232403b83cd00bb2b2c6ac805c80ef000c04a94b10017002c59f402d91922b2c6ac802d079a017659f800301b2383c49880e90056106a016c003070e25140f488c9159a364c54580d90b96026c0bc8b1d1ed6238c256841b092a1674556866f0d9651c430a80b91062084c0614025800a0bd2005c00307ae36cc1658b8f01d2091c3bb8eab0b71001e14f82c5011d00160028007004a007c02e80d900ee002c4658acd1b8a4c3c471802c80173a2c057809700ee017406c8005000e009400f8c5b11ea23dc36484210192016c62c88c915a62b2c56a8f4d1ab237b4048800b15ee02ca005c00b00050246001951b01210326471805c816723d436c86db18622f746278bbd1bf6186cc24843513ca1022057c07700ba0014471960c80ef007c003805d00ee24b404bc05d01b200140c840778012000c411800f125a09d202ec00518c1016e0018ac5302e3d0c5b886570b5e014c03382a9060614ea005c0df26564aba002c0051262002a016c003001203644f58dc51b26208c00780cf2b7657ccc0b835f140223e4176842b005a209c6378b2b17da320c48c84710c2a4afc5888a4b132a27b47a38781041a131404b402d965e016a005c02d11962b346e2805d104623d48a9800a80db13dc11d89a880172cec4648ad51bda2b2c6ac8d0715a637447a68acd004a002c016800500ba01dc41188f50d92001c45688f70842033402a80b3189210a40c3874b19b22fd463b8c8b185e28fc94f835f092210d44e0832f01922f5405781e70e5219fc03687712db61b1a066ced7000502ce0058cde8147000c3e8813280ef000c4118005005a002c00f800707ae1edca4188c90dea2b346e288f708424bd4051838f031a4e243cc88ad0cae199c97686c72c8e1a4c6d9405d805a002c01288c9159a364c6e2807700ba322c36a861525823c5415a82ed042202cc3ff88272be6016e02d82148167000c0048025000e007cc0b88c9159a371484686d51e2a4b041768d930c2a0ad456589eb19be20f448c8a4b08e22fd463b89951e8e4afc58884c5099a1e041068097812e153a02ecb3b0006002c0168025000e007cc0b88c91596341c03b8acd1b8a017447a88f7030e22b45698f4d189210a466f842115aa37b46ac8dd100aa00143a58bf518ee33646458c2f0dce28fc1af8491086a270419780c917aa02cc057cfef015e3272064c047151e04a44e1886b0e4102ce001872907da19fc0dc815b072205a411a80d080bb002c02e409783fe2ae203bc003004a001c00f981711922b346e28005005a0f5c04288ad012e23dc47a84210d924bd41c780b5041a01dc051c00307ae0e3c11a823d0912040492083050f3615d4bb94097801656d2042cacd1b8a364c6458035a582108406e40058012000c016800b003e001c01288cb159a2b2c56a8d931b8a341c6f68a8501460364037815f11f2208c00782ed302e084421588e3000a033caf9835f1336) (ReplayFast.packedGroup 6 0x2fd46638cdf211a297c6f0877322c220dc1428d6d0be622c2019c011000a00c40038011000a0efc0198055006e000c0f3933c8067000c9a8941f088a062c0e54011800a00f47c880030066004413d800d0146012c02982f48097012c17a40538012001c4638acd1516364c6e28c9d198e3fbc6458c772b06337c6ec88372666014a025c003001a00cc00880370cfe012c3e8806c8097000c004800d006609ec0038c49198e322cac18cdf106e231c8ee8f55159a10ac3738a8b10c500ce019803d85ea000c01e8011158a086c4638acd1b262a2c03480a5009622b2034c003158a0df4052403d80060044a58846d0f8e533c5628037000e00141df8a75011e028410493f70c2e591c1c892d3084208348ee866e8023001400882f5007a3e42012c025000900f60038011007a01a403a8081118e2b345698acb1b26371454c8d071ab205ec6688c49185e32747f78c8b18ee337c6ec921b266628fc6fd843501ee0672040c007000a00dc008803d00d20efc0408c49185e322c66f95b519b2231c8ee8f3915a610ac21486d50dce3d3454c81968103000c33f823b03ce04d442887a50b4e16b42718771156e54f4166846a80eb000c3f4813280d3000c01e801104f6001c0028c491f22322c0068c7705ea231c5668a8b1b8a42347b08009118e2b346e28a8b199632f494f84d1106e014e43191dc807b0044019c037000a023c7c8401185ea000c01e803300225c0ca39842100a613a417883ba80a7001c4638085032900f6001803300225c0c22396bb006e00141df892925da1234a6d403380060044b819473088e00dc00380c7018a002c3398808802300dc13d8007189200446458033193a0bd40048613118e2b346e28d9315162b2c6ec8cd1198e337c6f087730dda0bec3b5822280674f840198081008a0bd464588c7159a2a2cbb0401185ea000c003807d006e1c0400283bf208e01940ae8677189200f4029892b0fb2231c5668a8b13ba2b2c6ac8ad3153237143398c9d0b162f546688809198e31dc66f88ad1b1e37ec438886f00226124044403d800600340b3867d193a322c4638acd15a62a2c71f8a9919a2331c63b8a5f19bd00de00381ca801713b401e8182800f318400580070e2a0012005c943000a001c7c8800700ea002c034803705ea00141df80a70d3602a45b38095198d02a6001834f0fae0c5480b80db03c234c40a297893089029e001800700ea002c034803705ea0d3c3eb807b0182029c45d888500062d9c0548cc719b2285c72786f7098622da054c00303b6037ca39891f1eb2070c0cf8a170df5029e00180df014e247c30481e12c1e34c2053c0030b52169c45b40378006001c00280371f2101d6002800700ea1c5204dc1e90792154204cc8830bf622ea03ac005000e01d47c840978aa20f2c25640758006002c034800d00ea02c466386e9012b3364ac18e4e812706941c3408b9e6e027203ac08b017d001e630894300160014003809305ea32ec01883b3118e2b346c98dc5012a01d47e84095800660b4210947311ee36048f388ad0f1d024e3eb80fa800f002c44e80050126025417a8b3b18922fd40188c8b07a6041c2278006812b1f5c6b5834f0295024ea6682bb006102460f483d30959023e33e80028017002c63040778196390a038c1390005002e00582f480bb2fa41e98bc880b31cac397405797960f2c612400b9286002a00ecc1b07962f02005c005003a1c54001801d00162a2402b8037118e2b345698a8b1b8a2a6463b89dd19a2312465d8c2f193a331c281909106be1dcc3d990bf05f64a1412b832080af3e44002402597760f2c60a401d8016007402b802502ee231c5658d5918ee33445238cba80af000c00e800b151200966688b3b19763274663877313be186c46380570b190076001800b000a0efc66888c7159a00940b88fef0f0e322c45681431d95002e002800b003a1c5201dcbe70792308200ec003001631240028a891f22046c01b801d118e2b346e28011005a00ea024cc2107962f1a01dc009151627746e28d9319a2331c3c38c2f2b06322c3b982fb259a18e42ab80a6803b000c5448005077e0124463400b80062274002800b003a00ec09b806f00b2007c4638acd1b8a23e421092f5016a08bc6454059800600141df84a10e4d00ee4638acd15162774018811b016e2cc4645403197aa0f4c5fa401d8006002c00283bf003a0094091938902ae2e7435288c7159a37140188033068e04ac210878711f100c639b8fca804b231c0548acc803f2f9c1e98bc6803b000c00580b700622e9c08394bd0942075416282470ce2231c27c8acd15a6371454c88ad003e561c42b801c8017000c6248a890016231c5668d931b8a00946638cbb007631dc48b8c8a8077000c9f0803315121b3c6c0841d084221f418d92f4805b000c33c807d25f216b4a87402580062a2446380991599007e772801f1a05002e00193e100662a241a787ef09fa0414005802500de2f540168c7d195e2c7c4638acd1596364c6e2920d01c500b60168f37083900b601d802c8067000cba08932805b17fc43e88ba804b000c33a807d0c06139c097400b800613f454493e10a0e0b14338810f002617fc0058cbb1e6e007e242841c801721f40694005800a06b400f8025005a002c1e6805d00ee2cfc06c845d119e2b2c6ac8ad5150a)) (q (ReplayFast.packedGroup 6 0x4d043758ba707722b8c62780e914d2288a008c00b00222cfc00388e30032000c0058b3f16ce005c62c80df0d16522c322864716fa1b24261842111fa2b8c7b989a0802f002c59f800701b21bac4828ae28023002c59f800701b2005c62d8c55106e00440478f37261d0046001800b167e00440034017800614ac0058017167e001c06c88e3125a2d9c2c186eb00de2b8c56e8ae714ba29a44e48a85003a1ea459682f315b205ec35b801f131e29f48808631227212ba00fc00701b22b64002800b167e01bc17986b71736416c1cd81ab184203e460d401d8016001c06c8b3f16ce313477283432c8a30c200cc00b00ed005e0058b3f0006002c0038017125a19f408d80d9118e08545668dc527824c3c36a8a0a802f002c00380d9002e006400e88c7159a364c6e281bf0125007600180190016001c06c9345041a231c5668dc511c606fc3374019802e002c00380d911c600644638acd1b26032c04940198006001c471801700164d14c168071041a10842fc878b116e13c425d813d1dca03b48ee8ed3070d005e005800701b2005c4638acd1b8a06fc59f40178006001c4a2800b01b2005c0d6804f0325005e001800702f2251447180ed0023160c04580d88017001c4988003002e001c0058005002241049c7846f012203641df801f125e0074823847b00ca231ca3d8acd159637146ac8d810032108425a401d800600141df8007001600448208017271e03546828019800600140058011003e001c8208e0f01d203640158a0307a62f8a00bc00712620014005801100ba001c04880d9003e1b3c4978f5500790046001800b000e036400280190022026c707893103be03a420d83cd005626e456a81928023001c4988003000a002c00e8011006a005c01b800701b21b5430a8543023600ec4978033118e3d1c2db85f101164d4c8028ad500521c7441f842b150a118a008c009003a006400380d91262004404588c7001e2b345698acb1b26371454c8d59041d007600180190016001c06c8005077e037c096806b01fe522400e803b006e181c1e48be30e3216dc4978bee803b000c07f812d01be383c9c7804b040258b427680ad0b4613043dd82770106149a00cc0030016001c06c80050032026c707893101d2041c0294019800e24c400380190236002c0088025118e2b346e281ee8033001c498800b000e003400280d900761b3c4638acd1b8a0c3a006c1fd0005002e001800700160064006802d047624c400380d9000a025c00e86d50c2a022c8c58f46805b0014006800b0d8a001c06c80970032007436a8f55125e1692006c0030032001c06c800d002200b402084171262000c24a861508ba08ec20d851d03261b2c05a8acd15a63d1c2478b111e9a130c41188511d7e3d0c3874041800e24c4001800701b20064037800d002200b411d811b011608544638823107a20fc5668ad50f4a364c6e28a850986070447c84210856550c05a92bf162631f46f88219090500b6001800d0032001c06c802d070e125420b89310c2a1c1420d402d80060034008811b0032001c4988025800e036434a806f118e085404586a91eaa2b3456a883d107e07cc5918c6b1b8a2a142f885b7211a086200cc0030016001c00280190d0a2dc40928a89055a24c400280970b4a009402b800701b201244638ad301de3d341e5902e80330014005802d0d8a001c49785a5012e03644988018805b000c003892f001609ec06c8005077e046c00680df011e00b44638acb15aa3564020845d079a105c20d813f0e3203a40a04041918e2b545428acb1ab22b346e28a8b000e03641b781b7008201546488caf0e3216da02ac003001220dc7aa91dd004e1b2436c88b70986218a020c00701b22cbc6148cb5192e25a436790911fce360430d8e33253242dc1768b4080331fdc0244011925e001a005c003000e00141df8e0f0022002c4b68003000e4d7c497938f048e238c020838708921c3c7eb93488017000c0038011125e00141df846f26be411c03e80192d761a5c005863d124e24c43514019800601f40328005077e411c003938f048e383c074935f01b20064020838708920f343b9861b14d61e540ae80539a0a04fa020c00726be24bc49888c7159a2a2c6e280408033000c003846f2fb900460018009000e001470780e926be0e6413d80d90236003408383d5141e24bc4988011118e2b345658d931b8a35640bd82ff027e0854037809d1bf623e441e842b086900460018e0f020e24c49af80e901b22dc44638acd15962a2c6e28d59008204fa003c011000e0082008c005002200c4008800500321c5201bcbdf0792306201ad60317c100ce61483c917dd006617a80190096018c0198011000a0efc01a84891cc200dc0f3805300aa021446340558de21cac2ba86c680a756749e18410806b00cc0088007006e059c59d8c4917ea32746458cdf118e2b345698acb1b26371454c8a3f00a600d44564053967633447dc8cd9051258a43bd897a8097000c23d8061248100660088005003200c201ecbcf07a62fba00cc011000a1c5400283bf007a00dc00380330912020c17a8cc71916337c41b88c713fa3d545668059115a1b245458019014900f601b874b006600440038005189200f464e81670e2900f664588c7108e184c5668ad315962a2c6c98dc51c7e2a646ac82f519a2) (ReplayFast.packedGroup 6 0x1c004800f19b2322c98b8cde801f0094004c00f000e002c00c88c915aa37b4001800915ee0134009805b11922b4c6e88acd1b8a0064002840518b22ef45ee8c4b003e316a009c04d003200143e5801323ce005c0dd805700ce00ec0458037041a2f545fa8c772922091c9fa87c5110a3e7c0b08fb0801f001c00588c9159a371400e8029001e336498b8c8a801f003c642402f800a00cc00c803d00aa023c02e80391c0500a600e8025800e22740078c8a803b002400280030146001c005801911922b546f68af715a637445668dc5080a01345ea8cd917ea31dc00e8cdf003f0c9c8008f2b01ca02d200eccd9000a007400f833d1939007e00280a300661f2c8f381bb00ce00ec01b801d0a0a32ec3ce8b80803b00cc3e581bb23ce019c01d808b00aa028c04f89a505a202440b1806e802f006400287cb0026479c0dd840300ae019c01d80348013002c00488c915a62a647a68acd153a3714002840516763344ada8cd919be20ac78a88f71a2a5d7c78d932f030e07ec2c88a4c801300246304013805a1f8c05686c310c200ec0324009800a002444e8741001f00644648ad51bda2bdc5668dc51b26001420286d50c2a4b042278f151a5256e42cd80588013000c002804f113a23245658d5915a62a6471f8dd1191600240098741001e005c65d82390162334200bcacb1ab2271a007c0050006013c00580130e8200244a18177001e2fd2009c003000a013c0058009191600640288943000e2fd40cd800f98ee32ec023801911922b546f68af7150a2b4c54c8acd1b8a0b9c66881b319b1002600c8bd48007007c17a801f000a000c7e4800f0e81000e00e8019000a10140058b67000e00240018017002641044648f1501d6331c59d8cd9159a1b6c36c877500da2a2c6e282fa802f0024003800b16ce007400c8005080a5fd44648f1501d62b3436d86d91516005c038401380320014019803d00fa11947018df307fd000e004800700162d9c00e8029003200142028073004a41044648f1501d62b3436486db0db22a2c00b806d05b2072c3398a750302190c03b84670caa264c03390350142004c1958002804b00cc02a803d00fa119470182071be6107c00186e08013001c0058b670052006413d804900be00941ee95b11e2a2b345658a8b1b8a2a7462a8cd90eea0022012c00b004a231c0178acc80bf0064002802300c6017c0a6847727ee01e414a80348093002c00e8029000a0124039c01d0041012601980250126042c040803500f2138428f84c105460a6c2b985a308ce226405084a500fe19cc053401d80162d9c0248019000a101400e97f511923c545668a8b1b8a0a8447b8187000e1b64038cbdd18aa01c462c401d80521f5c0058b6723ba03ec02480192b622b346e28a8b00162d9c00e8c548093012405980068093250c014800b00922d9c0028405118e47745668a8b1b8a0a8420e81870e823f9c36c8bf5198e32cc038c83100d90126002803300321f5c049810b00e20d3c03a809908ce250c024807280530014473800700163b945b38005080a231c8ee8acd151637144ee841d0db21b6c01440b5830e01b2059c00f191502c600c8bf517aa32740a78c76801f231c5668dc50daa003c47a402980da0bec663400f8c2a1b540028405118e4d4c7a38acd05da00a42cd800e80131b6c36c879105f600240fb81f5131e186c35697b880933e6c02440038b9e000a057c353000502b6579800281575c0c00140a9aa36000a053c13b000502962f2800281431f64001409b96f2000a04bc2050005025618080028127121c0014091831e000a047d2f50005022e99580028113251400140858d2e000a041d38f0005020612d800280fb5614001407b9266000a03cc079000501de551800280eb01ec0014071887e000a037c44100050026004822280db0024218406bad32000a034c26d000501966de800280c752ac0014061aa1e000a02fd4b1000501769c4800280b300244aa4057a5d2000a02acdc90005014e9758002809f3634001404b9e86000a024c98b0005010e7078002808336cc001403d87ae000a01dc0e1000500de1ca8002806b0e440014033886e000a016c23b000500961f5800280470f6400140198032007e473800480330064630401d98b200243ba88f5030e001420292472076008a00cc00511ce0bd400183ed000a10dc1c880b52afa001c4638acd1b264afc645401781762cba007cd931b8a017a005c8eb0009001e3a0800580060014003800b001e5fd41ee801700325c0c21088e318b20764b258c5a8033000c0058017000a315400383bf118e2b3419f92d4802f002c59f401180062e14021936b293e274c1db400f8016004462d800f000e036459f8c4d13fa209c96a4011800e2274002800b002e003c1df80112bd6006462780d9167e313408d8847089d006688d8002801f002400180050016005c59f95eb0022001c0f5982d001e0a5200bc00b167e000c0088b710476005c001800701b21b5400283bf26a6231c2108acd072e364c3cb401780163132008c00b000e036459f80170022313436a8f37278100460018011002e001400595eb167e4d14c16878b023a002c00380d91e6e06fa00bc00b002e313400388e30f1e2cfc4fe80d8802f000c0028011000e238c3c7800b2bd62cfc06c83bf01be4d144968aef0462))) (q (q (ReplayFast.packedGroup 5 0xd9c04486d7043a1fea016c011000a009c00c8003004a004c00a86fd0daa10745718f730cbe4c74476834303ee2a3426592d90ebe2b9c542886d10d600b4017c8e7001100b600280090006002c00886fd0daa18940b58367163a445c47d87f30d621c7499140158006005408c402b8032002400580030026001400888ed0cbe00b40f684c30fe61b3c54640158032002400180270042001400980250022001c00a8ae7150a2b947a68ae31ee621b4435886711da197c98e8b7f098600ac030802d0d621d7c49892850fe617c45bd8ebd14860422015c0190006002453488ed003e002400180110e7e11bc020893101d200ac3f9402d8012002c00781ed27f602ba00ac0030026001400880090cbe00541e140298146002a013c01900061faa012c019000a003c001850a8047002c3df948f0a2e144c01f807a80431ea4005c0030016046200bc0050daa18540d794748017000c346800900321fac0058021002e004c00180230009005e06c89310006004c00287e70fd61dec3f980170f7a1fea011c2b30ebd008600489310006003c00280090106091c00c850b01b21fcc422860c8017000c34680190fd61dec004800b003e004c00780050006002406c800b0e7e186c34680190fd621a43bd850b11ce020c31282470c1a2a546e28a9d21ce009c1b38365056d002e0028013001e000c34680190fd621a4285800901b2008c00780050026000c326865f0d1a00643f588690ef6142c00480d90a5600840058009008605e408780691262000c0098005001e197c34680190fd621a43bd850b001203643f986cf12c62a342f084c311a5002e00280130006003c004868d00321fac434850b01b2002c011c8db0ebd002e009800f00060014326865f0d1a00643f588690ef6142c00480d90a56002c010c7e71262000c003800500261fcc36780d712c63dbc54685e90bde151425487de8017000c00780050026001c3f5850b01b2239c02193e10016189408786fd008a185436a87f3013a062456e871d12a5007e4988013000a000c32f883701b21fcc367847911ce05aa00ec75b02fa1c742e8401991c6002200bc00f00060014285804f055a05ac1a186fc8027003c00187e48023000c06c861c801f000c2bf400b804619d4008400980061872003c0031ae500162878003800a239c17a80030032001c1df800900160254820802f2fe9002e00480070006002c0108003077e00640f297f480170efc00c805d000a00cc02780352082015497696470149002600383bf000600640028009000e000c00c8005009e00c2004d7f507ba00b40558053084213b480191dc800f23245668dc50016) (ReplayFast.packedGroup 4 0x13437e86d51e562b9c5428add13922b947a68ae314ba1e1404287fb2382046449887f30bee18d200bc003002200240138013000a002c006804d0dfa1b5430a87cf155645ac28c88930f8a3ddc261804b14f61e8a00ac00911ce002c0018005004a001c013801300220034433916b009a1bf436a8f2b15ba27245728aa10c4a00540b584790f06202c406801728ea056440a40158016000c00687cf10ce4fc41388023023100360078009004a000c008800d00560a64341400d8012239c00c80130006009c01280050022005432f800d0dfa1b5420e8ae515422b8c7b9931d1e9a564469f830915ba27244768a8d12c6164c015873f00620d0a006c003023200640018009005623b400f80090006002c0128005002200ac39f861b011211bc020803d12620034468806b0fe60bdc26e84d32f7500ae01280050026000c0088009002a00ac3af802d810e0a643f9402b8012239c00c80050022009401380090016001c001865f00561bf436a841d002a23b456e86150c4a254c0168b1d0fe500b60138005000e004c008871d031100ae004800b2a12224c0154015804e004c01280050032002400180110cbe005437e88ed0daa2a3420e8ae31ee64c7475692d90ebe2b744e4886d068600b439f88e70063002400580070022000c0fb862502d6)) (q (ReplayFast.packedGroup 3 0x2b9c5428ae314ba00043af87f30be23bc45bd801d257d002e00c800b0012003c00180270022004c002802110da21ac000875f001a016c3fd8119126203fc3f98b7b0d61001e0028011000600240078001001a1b2436a86cf0dfa1fcc054867312621ccc6d881cd226e190c04d808d00350006017800302320094013800b0006004c0028011000e00340268625003e05ac37e801706861e0c36a8f2b15c643f43f3801512c61cfc5728f4d15ba18542958785012e1fec8e080230b26251c0a8800101ea02f44bf4023800600240058019001e01344988634803f001400c8009001e002c0088003004e004c00a8017001a) (q (ReplayFast.packedGroup 1 0x16008800900060094002801300021d7c01680270026000c435886d001604640018009000e003401487fb1262000c01380130042001400886fd1e56) (ReplayFast.packedGroup 0 0x18005023200940088009001e000c00089310d05))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477166 : (runProg 6 (evenMask 217) (s2477166,get4 s2477166 0) p2477166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h63 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477166 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2701,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z811 1),Z3570,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1423,Z4053,Z1423,Z1423⟩,Z2048⟩,⟨⟨(R u71 Z312 71),Z2837,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z956,Z3760,Z956,Z956⟩,⟨Z1583,Z4117,Z1583,Z1583⟩,Z2257⟩,⟨⟨Z504,(R u128 (R u125 Z3186 125) 128),Z504,Z504⟩,⟨(R u70 Z1102 70),Z3908,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1752,Z2366⟩,⟨⟨(R u6 Z648 6),Z3382,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1292 u58 58),Z3975,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1892,(R u57 Z2505 57)⟩⟩,⟨⟨⟨Z35,(R Z2749 u113 113),Z35,Z35⟩,⟨Z863,Z3608,Z863,Z863⟩,⟨Z1481,Z4069,Z1481,Z1481⟩,(R u57 Z2081 57)⟩,⟨⟨(R u1 Z379 1),Z2875,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z987,Z3806,Z987,Z987⟩,⟨(R u128 Z1632 128),Z4133,(R u128 Z1632 128),(R u128 Z1632 128)⟩,Z2273⟩,⟨⟨Z532,(R u128 Z3292 128),Z532,Z532⟩,⟨(R u71 Z1142 71),Z3924,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1789,Z2389⟩,⟨⟨Z686,Z3430,Z686,Z686⟩,⟨Z1339,Z4005,Z1339,Z1339⟩,(R u70 Z1938 70),(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2770,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z894,Z3653,Z894,Z894⟩,⟨Z1513,Z4085,Z1513,Z1513⟩,Z2161⟩,⟨⟨Z433,(R u57 Z2928 57),Z433,Z433⟩,⟨(R Z1027 u5 5),Z3835,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R (R Z1687 u105 105) u113 113),Z4149,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,(R u125 Z2310 125)⟩,⟨⟨Z574,(R u128 Z3309 128),Z574,Z574⟩,⟨Z1191,Z3943,Z1191,Z1191⟩,Z1830,Z2429⟩,⟨⟨(R u71 Z723 71),Z3472,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1377,Z4021,Z1377,Z1377⟩,(R u7 Z1973 7),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2801,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z925,Z3713,Z925,Z925⟩,⟨(R (R Z1558 u32 32) u63 63),(R (R Z4101 u32 32) u63 63),(R (R Z1558 u32 32) u63 63),(R (R Z1558 u32 32) u63 63)⟩,Z2201⟩,⟨⟨Z466,(R u125 (R u121 Z3138 121) 125),Z466,Z466⟩,⟨(R u6 Z1067 6),Z3875,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1724,Z4165,Z1724,Z1724⟩,Z2342⟩,⟨⟨Z609,Z3328,Z609,Z609⟩,⟨(R u57 Z1231 57),Z3959,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1849,(R u128 Z2469 128)⟩,⟨⟨Z777,Z3515,Z777,Z777⟩,⟨Z1407,Z4037,Z1407,Z1407⟩,Z2011,Z2685⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2710,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3577,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1431,Z4057,Z1431,Z1431⟩,Z2059⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2841,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z965,Z3775,Z965,Z965⟩,⟨Z1615,Z4121,Z1615,Z1615⟩,Z2261⟩,⟨⟨Z512,(R u128 Z3199 128),Z512,Z512⟩,⟨(R u7 Z1113 7),Z3912,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1768,Z2374⟩,⟨⟨Z656,Z3388,Z656,Z656⟩,⟨Z1309,Z3980,Z1309,Z1309⟩,(R Z1902 u69 69),Z2548⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2756,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z871,Z3613,Z871,Z871⟩,⟨Z1490,Z4073,Z1490,Z1490⟩,Z2122⟩,⟨⟨(R u1 Z386 1),(R (R Z2885 u52 52) u64 64),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1000,Z3820,Z1000,Z1000⟩,⟨(R u1 Z1644 1),Z4137,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2277⟩,⟨⟨(R Z552 u44 44),(R u128 Z3296 128),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1150 71),Z3928,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1798,Z2409⟩,⟨⟨(R u7 Z695 7),Z3436,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1347 u59 59),Z4009,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1946 70),Z2594⟩⟩,⟨⟨⟨Z162,Z2780,Z162,Z162⟩,⟨Z900,Z3660,Z900,Z900⟩,⟨Z1520,(R Z4089 u63 63),Z1520,Z1520⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z442,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z442,Z442⟩,⟨Z1034,Z3854,Z1034,Z1034⟩,⟨Z1699,Z4153,Z1699,Z1699⟩,Z2329⟩,⟨⟨Z578,(R u128 Z3313 128),Z578,Z578⟩,⟨Z1200,Z3947,Z1200,Z1200⟩,Z1835,Z2433⟩,⟨⟨(R u71 Z732 71),Z3479,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1384,Z4025,Z1384,Z1384⟩,(R u7 Z1978 7),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2807,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z931,Z3719,Z931,Z931⟩,⟨Z1563,Z4105,Z1563,Z1563⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z474,(R u125 (R u121 Z3148 121) 125),Z474,Z474⟩,⟨(R u6 Z1074 6),Z3879,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1731,Z2348⟩,⟨⟨Z619,Z3337,Z619,Z619⟩,⟨Z1269,Z3963,Z1269,Z1269⟩,Z1860,(R u128 Z2475 128)⟩,⟨⟨Z786,Z3524,Z786,Z786⟩,⟨Z1411,Z4041,Z1411,Z1411⟩,Z2019,Z2689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2721 u61 61),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3589,Z847,Z847⟩,⟨(R Z1450 u61 61),Z4061,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2063⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2849,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z976 u52 52),Z3782,(R Z976 u52 52),(R Z976 u52 52)⟩,⟨(R u128 Z1622 128),Z4125,(R u128 Z1622 128),(R u128 Z1622 128)⟩,Z2265⟩,⟨⟨Z521,(R u128 (R u125 Z3241 125) 128),Z521,Z521⟩,⟨(R u7 Z1122 7),Z3916,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1774,Z2379⟩,⟨⟨(R u70 Z668 70),Z3412,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1318 u89 89) u122 122),Z3987,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1914 6),(R (R Z2563 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2760,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,Z3633,Z876,Z876⟩,⟨(R Z1502 u32 32),(R Z4077 u32 32),(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u65 Z405 65),(R u128 Z2893 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1004,Z3825,Z1004,Z1004⟩,⟨(R u1 Z1653 1),Z4141,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2294⟩,⟨⟨Z557,(R u128 Z3300 128),Z557,Z557⟩,⟨(R u71 Z1156 71),Z3932,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1820 u44 44) u52 52),Z2413⟩,⟨⟨(R u7 Z703 7),Z3443,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1356,(R Z4013 u63 63),Z1356,Z1356⟩,(R u70 Z1951 70),(R Z2617 u52 52)⟩⟩,⟨⟨⟨Z188,Z2785,Z188,Z188⟩,⟨Z907,Z3670,Z907,Z907⟩,⟨Z1526,(R Z4093 u32 32),Z1526,Z1526⟩,Z2185⟩,⟨⟨Z450,(R u128 Z3095 128),Z450,Z450⟩,⟨(R Z1053 u69 69),Z3861,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1707,(R Z4157 u63 63),Z1707,Z1707⟩,Z2333⟩,⟨⟨Z590,Z3317,Z590,Z590⟩,⟨Z1210,Z3951,Z1210,Z1210⟩,Z1839,Z2444⟩,⟨⟨Z746,Z3495,Z746,Z746⟩,⟨Z1391,Z4029,Z1391,Z1391⟩,(R u71 Z1994 71),Z2677⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2813,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z939,Z3735,Z939,Z939⟩,⟨Z1569,Z4109,Z1569,Z1569⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z481,Z3158,Z481,Z481⟩,⟨(R u70 Z1086 70),Z3897,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1742,Z2357⟩,⟨⟨(R Z631 u69 69),Z3352,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1274,Z3967,Z1274,Z1274⟩,(R Z1875 u5 5),Z2483⟩,⟨⟨Z792,Z3546,Z792,Z792⟩,⟨Z1415,Z4045,Z1415,Z1415⟩,Z2028,Z2693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2726 u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,Z3601,Z854,Z854⟩,⟨(R u125 Z1458 125),Z4065,(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R u57 Z2074 57)⟩,⟨⟨(R u1 Z370 1),Z2856,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z980,Z3789,Z980,Z980⟩,⟨Z1627,Z4129,Z1627,Z1627⟩,Z2269⟩,⟨⟨Z526,(R u125 Z3251 125),Z526,Z526⟩,⟨(R u7 Z1129 7),Z3920,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1780,Z2383⟩,⟨⟨(R u70 Z676 70),Z3422,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1322,Z3997,Z1322,Z1322⟩,(R u6 Z1923 6),Z2580⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2765,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z3644,Z884,Z884⟩,⟨Z1509,Z4081,Z1509,Z1509⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨Z425,Z2901,Z425,Z425⟩,⟨Z1015,Z3829,Z1015,Z1015⟩,⟨Z1661,Z4145,Z1661,Z1661⟩,(R Z2300 u61 61)⟩,⟨⟨Z564,(R u128 Z3305 128),Z564,Z564⟩,⟨Z1170,Z3936,Z1170,Z1170⟩,(R (R Z1825 u44 44) u52 52),Z2420⟩,⟨⟨(R u71 Z714 71),Z3465,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4017,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1965 7),Z2627⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2792,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z916,Z3707,Z916,Z916⟩,⟨Z1545,(R Z4097 u32 32),Z1545,Z1545⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z457,(R (R Z3102 u122 122) u123 123),Z457,Z457⟩,⟨Z1057,Z3866,Z1057,Z1057⟩,⟨Z1718,(R Z4161 u63 63),Z1718,Z1718⟩,Z2337⟩,⟨⟨Z599,Z3321,Z599,Z599⟩,⟨(R u57 Z1223 57),Z3955,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1844,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z768,Z3508,Z768,Z768⟩,⟨Z1403,Z4033,Z1403,Z1403⟩,(R u71 Z2002 71),Z2681⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z2832 u63 63),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z950,Z3754,Z950,Z950⟩,⟨Z1573,Z4113,Z1573,Z1573⟩,Z2253⟩,⟨⟨Z495,(R (R (R Z3181 u58 58) u61 61) u64 64),Z495,Z495⟩,⟨(R u70 Z1095 70),Z3904,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2361⟩,⟨⟨(R u6 Z641 6),Z3375,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1281,Z3971,Z1281,Z1281⟩,Z1883,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z802 1),Z3564,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1419,Z4049,Z1419,Z1419⟩,Z2038,Z2697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2703,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z814,Z3572,Z814,Z814⟩,⟨Z1426,Z4054,Z1426,Z1426⟩,Z2049⟩,⟨⟨(R u71 Z313 71),Z2838,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z957,Z3761,Z957,Z957⟩,⟨Z1584,Z4118,Z1584,Z1584⟩,Z2258⟩,⟨⟨Z506,(R u128 (R u125 Z3187 125) 128),Z506,Z506⟩,⟨(R u70 Z1103 70),Z3909,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1754,Z2367⟩,⟨⟨(R u6 Z650 6),Z3384,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1293 u58 58),Z3976,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1895,(R u57 Z2506 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2753,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z866,Z3610,Z866,Z866⟩,⟨Z1486,Z4070,Z1486,Z1486⟩,(R u57 Z2083 57)⟩,⟨⟨(R u1 Z382 1),(R (R Z2880 u52 52) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z990,Z3811,Z990,Z990⟩,⟨(R u128 Z1633 128),Z4134,(R u128 Z1633 128),(R u128 Z1633 128)⟩,Z2274⟩,⟨⟨Z538,(R u128 Z3293 128),Z538,Z538⟩,⟨(R u71 Z1144 71),Z3925,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1794,Z2393⟩,⟨⟨(R u7 Z688 7),Z3432,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1344 u59 59),Z4006,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1940 70),(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2771,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z896,Z3654,Z896,Z896⟩,⟨Z1514,Z4086,Z1514,Z1514⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z434,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z434,Z434⟩,⟨(R Z1029 u5 5),Z3837,(R Z1029 u5 5),(R Z1029 u5 5)⟩,⟨Z1693,Z4150,Z1693,Z1693⟩,(R u125 Z2312 125)⟩,⟨⟨Z575,(R u128 Z3310 128),Z575,Z575⟩,⟨Z1194,Z3944,Z1194,Z1194⟩,Z1831,Z2430⟩,⟨⟨(R u71 Z726 71),Z3473,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1378,Z4022,Z1378,Z1378⟩,(R u7 Z1974 7),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2803,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z926,Z3715,Z926,Z926⟩,⟨(R (R Z1559 u32 32) u63 63),Z4102,(R (R Z1559 u32 32) u63 63),(R (R Z1559 u32 32) u63 63)⟩,Z2203⟩,⟨⟨Z468,(R u125 (R u121 Z3142 121) 125),Z468,Z468⟩,⟨(R u6 Z1069 6),Z3876,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1725,(R Z4166 u63 63),Z1725,Z1725⟩,Z2343⟩,⟨⟨Z612,Z3331,Z612,Z612⟩,⟨(R u57 Z1232 57),Z3960,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1850,(R u128 Z2471 128)⟩,⟨⟨Z778,Z3517,Z778,Z778⟩,⟨Z1408,Z4038,Z1408,Z1408⟩,Z2013,Z2686⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2712,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z840 u89 89) u113 113),Z3578,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1433,Z4058,Z1433,Z1433⟩,Z2060⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2843,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z973 u52 52),Z3776,(R Z973 u52 52),(R Z973 u52 52)⟩,⟨Z1616,(R Z4122 u63 63),Z1616,Z1616⟩,Z2262⟩,⟨⟨Z513,(R u128 Z3200 128),Z513,Z513⟩,⟨(R u7 Z1116 7),(R Z3913 u32 32),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1769,Z2376⟩,⟨⟨(R u70 Z661 70),Z3390,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1312,Z3983,Z1312,Z1312⟩,Z1905,Z2551⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2757,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z872,Z3620,Z872,Z872⟩,⟨Z1491,Z4074,Z1491,Z1491⟩,Z2124⟩,⟨⟨Z391,(R u128 Z2887 128),Z391,Z391⟩,⟨Z1001,Z3821,Z1001,Z1001⟩,⟨(R u1 Z1647 1),Z4138,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2278⟩,⟨⟨(R Z553 u44 44),(R u128 Z3297 128),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1152 71),Z3929,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1799,Z2410⟩,⟨⟨(R u7 Z697 7),Z3437,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1348 u59 59),Z4010,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1947 70),Z2606⟩⟩,⟨⟨⟨Z163,Z2782,Z163,Z163⟩,⟨Z902,Z3661,Z902,Z902⟩,⟨Z1522,(R Z4090 u32 32),Z1522,Z1522⟩,(R Z2169 u122 122)⟩,⟨⟨Z443,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z443,Z443⟩,⟨Z1037,Z3858,Z1037,Z1037⟩,⟨Z1701,Z4154,Z1701,Z1701⟩,Z2330⟩,⟨⟨Z579,(R u128 Z3314 128),Z579,Z579⟩,⟨Z1202,Z3948,Z1202,Z1202⟩,Z1836,Z2435⟩,⟨⟨Z735,Z3483,Z735,Z735⟩,⟨Z1385,Z4026,Z1385,Z1385⟩,(R u71 Z1988 71),Z2674⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2809,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z933,Z3721,Z933,Z933⟩,⟨Z1565,Z4106,Z1565,Z1565⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z477,(R u125 (R u121 Z3149 121) 125),Z477,Z477⟩,⟨(R u6 Z1076 6),Z3881,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1733,Z2351⟩,⟨⟨(R Z627 u69 69),Z3339,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1270,Z3964,Z1270,Z1270⟩,Z1866,(R u128 Z2477 128)⟩,⟨⟨Z787,Z3531,Z787,Z787⟩,⟨Z1412,Z4042,Z1412,Z1412⟩,Z2022,Z2690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2722 u61 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3591,Z849,Z849⟩,⟨(R Z1451 u61 61),(R Z4062 u63 63),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2067 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2850,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z977 u52 52),Z3784,(R Z977 u52 52),(R Z977 u52 52)⟩,⟨(R u128 Z1623 128),Z4126,(R u128 Z1623 128),(R u128 Z1623 128)⟩,Z2266⟩,⟨⟨Z522,(R u128 Z3245 128),Z522,Z522⟩,⟨(R u7 Z1124 7),Z3917,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1775,Z2380⟩,⟨⟨(R u70 Z670 70),Z3413,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z3989 u32 32),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1918 6),(R (R Z2565 u52 52) u58 58)⟩⟩,⟨⟨⟨Z88,Z2761,Z88,Z88⟩,⟨Z878,Z3635,Z878,Z878⟩,⟨(R Z1505 u32 32),Z4078,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u128 Z2896 128),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1005,Z3826,Z1005,Z1005⟩,⟨(R u1 Z1655 1),Z4142,(R u1 Z1655 1),(R u1 Z1655 1)⟩,(R Z2297 u61 61)⟩,⟨⟨Z558,(R u128 Z3301 128),Z558,Z558⟩,⟨Z1158,Z3933,Z1158,Z1158⟩,(R Z1821 u44 44),Z2414⟩,⟨⟨(R u7 Z704 7),Z3445,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1365,(R Z4014 u63 63),Z1365,Z1365⟩,Z1952,(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨⟨Z189,Z2786,Z189,Z189⟩,⟨Z909,Z3690,Z909,Z909⟩,⟨Z1531,(R Z4094 u32 32),Z1531,Z1531⟩,Z2188⟩,⟨⟨Z451,(R u128 Z3096 128),Z451,Z451⟩,⟨(R Z1054 u69 69),Z3862,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1710,Z4158,Z1710,Z1710⟩,Z2334⟩,⟨⟨Z592,Z3318,Z592,Z592⟩,⟨Z1212,Z3952,Z1212,Z1212⟩,Z1840,Z2450⟩,⟨⟨Z752,Z3498,Z752,Z752⟩,⟨Z1395,Z4030,Z1395,Z1395⟩,(R u71 Z1997 71),Z2678⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2818,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z942,Z3743,Z942,Z942⟩,⟨Z1570,Z4110,Z1570,Z1570⟩,Z2250⟩,⟨⟨Z484,Z3178,Z484,Z484⟩,⟨(R u70 Z1089 70),Z3900,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1743,Z2358⟩,⟨⟨Z633,Z3353,Z633,Z633⟩,⟨Z1275,Z3968,Z1275,Z1275⟩,Z1879,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z795 1),Z3550,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1416,Z4046,Z1416,Z1416⟩,Z2033,Z2694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u125 Z2728 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z3602,Z856,Z856⟩,⟨(R u125 Z1469 125),Z4066,(R u125 Z1469 125),(R u125 Z1469 125)⟩,(R u57 Z2076 57)⟩,⟨⟨(R u1 Z373 1),Z2857,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z981,Z3801,Z981,Z981⟩,⟨(R u128 Z1628 128),Z4130,(R u128 Z1628 128),(R u128 Z1628 128)⟩,Z2270⟩,⟨⟨Z527,(R u125 Z3252 125),Z527,Z527⟩,⟨(R u7 Z1130 7),Z3921,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1783,Z2384⟩,⟨⟨(R u70 Z677 70),Z3424,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1325,Z3998,Z1325,Z1325⟩,(R u6 Z1924 6),Z2583⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2766,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z886,Z3645,Z886,Z886⟩,⟨Z1510,Z4082,Z1510,Z1510⟩,Z2154⟩,⟨⟨Z427,Z2908,Z427,Z427⟩,⟨Z1019,Z3830,Z1019,Z1019⟩,⟨(R u65 Z1670 65),(R Z4146 u63 63),(R u65 Z1670 65),(R u65 Z1670 65)⟩,(R Z2301 u61 61)⟩,⟨⟨Z566,(R u128 Z3306 128),Z566,Z566⟩,⟨Z1176,(R Z3937 u63 63),Z1176,Z1176⟩,Z1826,Z2421⟩,⟨⟨(R u71 Z717 71),Z3469,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1373 u123 123),Z4018,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1967 7),Z2630⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2796,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z919,Z3708,Z919,Z919⟩,⟨Z1546,(R Z4098 u32 32),Z1546,Z1546⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z459,(R u125 (R u121 Z3132 121) 125),Z459,Z459⟩,⟨(R u6 Z1060 6),Z3868,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1720,Z4162,Z1720,Z1720⟩,Z2339⟩,⟨⟨(R Z601 u5 5),Z3323,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1225 57),Z3956,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1846,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z771,Z3510,Z771,Z771⟩,⟨Z1404,Z4034,Z1404,Z1404⟩,(R u71 Z2003 71),Z2682⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2833,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z951,Z3756,Z951,Z951⟩,⟨Z1578,Z4114,Z1578,Z1578⟩,Z2254⟩,⟨⟨Z496,(R (R Z3182 u61 61) u64 64),Z496,Z496⟩,⟨(R u70 Z1097 70),Z3905,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1748,Z2362⟩,⟨⟨(R u6 Z642 6),Z3376,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1283,Z3972,Z1283,Z1283⟩,Z1884,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z804 1),Z3566,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1420,(R Z4050 u32 32),Z1420,Z1420⟩,Z2040,Z2698⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2706,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3574,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1428,Z4055,Z1428,Z1428⟩,Z2051⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2839,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z962,Z3762,Z962,Z962⟩,⟨Z1586,Z4119,Z1586,Z1586⟩,Z2259⟩,⟨⟨Z507,(R u125 Z3192 125),Z507,Z507⟩,⟨Z1105,Z3910,Z1105,Z1105⟩,Z1760,Z2368⟩,⟨⟨(R u6 Z651 6),Z3385,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1294 u58 58),(R Z3977 u63 63),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1900 u69 69),Z2541⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2754,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z868,Z3611,Z868,Z868⟩,⟨Z1487,Z4071,Z1487,Z1487⟩,Z2086⟩,⟨⟨(R u1 Z383 1),(R (R Z2881 u52 52) u64 64),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z998,Z3816,Z998,Z998⟩,⟨Z1634,Z4135,Z1634,Z1634⟩,Z2275⟩,⟨⟨(R Z550 u44 44),(R u128 Z3294 128),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1146 71),Z3926,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1795,Z2395⟩,⟨⟨(R u7 Z691 7),Z3433,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1345 u59 59),Z4007,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1941 70),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨Z141,Z2776,Z141,Z141⟩,⟨Z897,Z3656,Z897,Z897⟩,⟨Z1518,Z4087,Z1518,Z1518⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z437,Z3052,Z437,Z437⟩,⟨Z1031,Z3839,Z1031,Z1031⟩,⟨Z1695,Z4151,Z1695,Z1695⟩,(R u125 Z2318 125)⟩,⟨⟨Z576,(R u128 Z3311 128),Z576,Z576⟩,⟨Z1196,Z3945,Z1196,Z1196⟩,Z1833,Z2431⟩,⟨⟨(R u71 Z729 71),Z3475,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1379,Z4023,Z1379,Z1379⟩,(R u7 Z1976 7),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2805,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z928,Z3716,Z928,Z928⟩,⟨Z1561,Z4103,Z1561,Z1561⟩,Z2205⟩,⟨⟨Z469,(R u125 (R u121 Z3143 121) 125),Z469,Z469⟩,⟨(R u6 Z1071 6),Z3877,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1727,(R Z4167 u63 63),Z1727,Z1727⟩,Z2345⟩,⟨⟨Z613,Z3333,Z613,Z613⟩,⟨(R u57 Z1234 57),Z3961,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1851,Z2472⟩,⟨⟨Z781,Z3519,Z781,Z781⟩,⟨Z1409,Z4039,Z1409,Z1409⟩,Z2016,Z2687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3579,Z845,Z845⟩,⟨Z1434,Z4059,Z1434,Z1434⟩,Z2061⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2844,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z974 u52 52),Z3778,(R Z974 u52 52),(R Z974 u52 52)⟩,⟨(R u128 Z1617 128),Z4123,(R u128 Z1617 128),(R u128 Z1617 128)⟩,Z2263⟩,⟨⟨Z516,(R u128 (R u125 Z3239 125) 128),Z516,Z516⟩,⟨(R u7 Z1118 7),(R Z3914 u32 32),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1772,Z2377⟩,⟨⟨(R u70 Z664 70),Z3401,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1316 u89 89),Z3984,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1909 6),Z2560⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2758,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,Z3629,Z873,Z873⟩,⟨Z1499,Z4075,Z1499,Z1499⟩,Z2126⟩,⟨⟨(R u65 Z396 65),Z2888,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1002,Z3823,Z1002,Z1002⟩,⟨(R u1 Z1649 1),(R Z4139 u63 63),(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2281⟩,⟨⟨Z554,(R u128 Z3298 128),Z554,Z554⟩,⟨(R u71 Z1153 71),Z3930,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1800,Z2411⟩,⟨⟨(R u7 Z700 7),Z3439,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1353,Z4011,Z1353,Z1353⟩,(R u70 Z1949 70),(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨⟨Z164,Z2783,Z164,Z164⟩,⟨Z903,Z3663,Z903,Z903⟩,⟨Z1523,(R Z4091 u32 32),Z1523,Z1523⟩,Z2170⟩,⟨⟨Z446,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z446,Z446⟩,⟨Z1043,Z3859,Z1043,Z1043⟩,⟨Z1704,Z4155,Z1704,Z1704⟩,Z2331⟩,⟨⟨Z580,(R u128 Z3315 128),Z580,Z580⟩,⟨Z1204,Z3949,Z1204,Z1204⟩,Z1837,Z2437⟩,⟨⟨Z739,Z3488,Z739,Z739⟩,⟨Z1389,Z4027,Z1389,Z1389⟩,(R u71 Z1991 71),Z2675⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2810,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z935,Z3722,Z935,Z935⟩,⟨Z1566,Z4107,Z1566,Z1566⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z478,(R u125 (R u121 Z3150 121) 125),Z478,Z478⟩,⟨(R u6 Z1077 6),Z3895,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1736,Z2354⟩,⟨⟨(R Z628 u69 69),Z3341,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1271,Z3965,Z1271,Z1271⟩,Z1869,(R u128 Z2478 128)⟩,⟨⟨Z789,Z3540,Z789,Z789⟩,⟨Z1413,Z4043,Z1413,Z1413⟩,Z2023,Z2691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2724 u61 61),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z850,Z3593,Z850,Z850⟩,⟨(R Z1453 u61 61),Z4063,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2070 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2853,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z978,Z3786,Z978,Z978⟩,⟨Z1624,Z4127,Z1624,Z1624⟩,Z2267⟩,⟨⟨Z524,(R u128 Z3246 128),Z524,Z524⟩,⟨(R u7 Z1126 7),Z3918,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1777,Z2381⟩,⟨⟨(R u70 Z673 70),Z3415,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z3990 u32 32),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1920 6),(R (R Z2567 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2762,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,Z3641,Z880,Z880⟩,⟨(R Z1507 u32 32),Z4079,(R Z1507 u32 32),(R Z1507 u32 32)⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨Z421,(R u128 Z2899 128),Z421,Z421⟩,⟨Z1008,Z3827,Z1008,Z1008⟩,⟨(R u1 Z1656 1),Z4143,(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2298⟩,⟨⟨Z560,(R u128 Z3302 128),Z560,Z560⟩,⟨Z1163,Z3934,Z1163,Z1163⟩,(R (R Z1823 u44 44) u52 52),Z2415⟩,⟨⟨(R u7 Z706 7),Z3446,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4015,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1958,(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨⟨Z190,Z2790,Z190,Z190⟩,⟨Z911,Z3696,Z911,Z911⟩,⟨Z1532,(R Z4095 u32 32),Z1532,Z1532⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z453,(R u128 Z3097 128),Z453,Z453⟩,⟨(R Z1055 u69 69),Z3863,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1715,Z4159,Z1715,Z1715⟩,Z2335⟩,⟨⟨Z593,Z3319,Z593,Z593⟩,⟨Z1213,(R Z3953 u32 32),Z1213,Z1213⟩,Z1841,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z760 u32 32),Z3501,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R Z1396 u32 32),(R Z4031 u63 63),(R Z1396 u32 32),(R Z1396 u32 32)⟩,(R u71 Z1999 71),Z2679⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2819,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z945,Z3746,Z945,Z945⟩,⟨Z1571,Z4111,Z1571,Z1571⟩,Z2251⟩,⟨⟨Z490,(R (R (R Z3179 u58 58) u61 61) u64 64),Z490,Z490⟩,⟨(R u70 Z1091 70),Z3901,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1744,Z2359⟩,⟨⟨(R u6 Z635 6),Z3372,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1277,Z3969,Z1277,Z1277⟩,Z1880,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z798 1),Z3551,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1417,(R Z4047 u63 63),Z1417,Z1417⟩,Z2034,Z2695⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u125 Z2735 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z858,Z3603,Z858,Z858⟩,⟨(R u125 Z1470 125),Z4067,(R u125 Z1470 125),(R u125 Z1470 125)⟩,(R u57 Z2078 57)⟩,⟨⟨(R u1 Z376 1),Z2859,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z984,Z3803,Z984,Z984⟩,⟨(R u128 Z1629 128),(R Z4131 u63 63),(R u128 Z1629 128),(R u128 Z1629 128)⟩,Z2271⟩,⟨⟨Z528,(R u125 Z3253 125),Z528,Z528⟩,⟨Z1132,Z3922,Z1132,Z1132⟩,Z1784,Z2386⟩,⟨⟨(R u70 Z679 70),Z3425,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1327,Z3999,Z1327,Z1327⟩,(R u6 Z1925 6),Z2586⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2767,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z889,Z3651,Z889,Z889⟩,⟨Z1511,Z4083,Z1511,Z1511⟩,Z2156⟩,⟨⟨Z428,(R u57 Z2926 57),Z428,Z428⟩,⟨Z1022,Z3831,Z1022,Z1022⟩,⟨(R u65 Z1673 65),Z4147,(R u65 Z1673 65),(R u65 Z1673 65)⟩,(R Z2302 u61 61)⟩,⟨⟨Z568,(R u128 Z3307 128),Z568,Z568⟩,⟨(R Z1184 u32 32),(R Z3938 u63 63),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1827,Z2425⟩,⟨⟨(R u71 Z720 71),Z3470,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4019 u32 32),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1968 7),Z2639⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2797,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z921,Z3710,Z921,Z921⟩,⟨(R (R Z1556 u32 32) u63 63),(R Z4099 u32 32),(R (R Z1556 u32 32) u63 63),(R (R Z1556 u32 32) u63 63)⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z460,(R u125 (R u121 Z3136 121) 125),Z460,Z460⟩,⟨(R u6 Z1063 6),Z3873,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1721,Z4163,Z1721,Z1721⟩,Z2340⟩,⟨⟨(R Z602 u5 5),Z3325,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1226 57),Z3957,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1847,(R u128 Z2464 128)⟩,⟨⟨Z772,Z3512,Z772,Z772⟩,⟨Z1405,(R Z4035 u32 32),Z1405,Z1405⟩,(R u71 Z2004 71),Z2683⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2835,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z952,Z3758,Z952,Z952⟩,⟨Z1579,Z4115,Z1579,Z1579⟩,Z2255⟩,⟨⟨Z501,(R (R Z3183 u58 58) u61 61),Z501,Z501⟩,⟨(R u70 Z1099 70),Z3906,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1749,Z2363⟩,⟨⟨(R u6 Z644 6),Z3378,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1286,Z3973,Z1286,Z1286⟩,Z1889,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z806 1),Z3568,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1421,Z4051,Z1421,Z1421⟩,Z2042,Z2699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2707,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3575,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1430,Z4056,Z1430,Z1430⟩,Z2054⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2840,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z963,Z3763,Z963,Z963⟩,⟨Z1614,Z4120,Z1614,Z1614⟩,Z2260⟩,⟨⟨Z510,(R u128 Z3198 128),Z510,Z510⟩,⟨Z1110,Z3911,Z1110,Z1110⟩,Z1763,Z2372⟩,⟨⟨(R u6 Z653 6),Z3386,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1295 u58 58),(R Z3978 u63 63),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1901 u69 69),Z2547⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2755,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z870,Z3612,Z870,Z870⟩,⟨Z1488,Z4072,Z1488,Z1488⟩,Z2117⟩,⟨⟨(R u1 Z385 1),(R (R Z2884 u52 52) u64 64),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z999,Z3817,Z999,Z999⟩,⟨Z1640,Z4136,Z1640,Z1640⟩,Z2276⟩,⟨⟨(R Z551 u44 44),(R u128 Z3295 128),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1148 71),Z3927,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1797,(R Z2408 u63 63)⟩,⟨⟨(R u7 Z694 7),Z3434,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1346 u59 59),Z4008,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1944 70),(R Z2593 u122 122)⟩⟩,⟨⟨⟨Z161,Z2778,Z161,Z161⟩,⟨Z898,Z3658,Z898,Z898⟩,⟨Z1519,Z4088,Z1519,Z1519⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z440,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z440,Z440⟩,⟨Z1032,Z3840,Z1032,Z1032⟩,⟨Z1696,(R Z4152 u63 63),Z1696,Z1696⟩,(R Z2324 u105 105)⟩,⟨⟨Z577,(R u128 Z3312 128),Z577,Z577⟩,⟨Z1198,Z3946,Z1198,Z1198⟩,Z1834,Z2432⟩,⟨⟨(R u71 Z730 71),Z3477,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1383,Z4024,Z1383,Z1383⟩,(R u7 Z1977 7),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2806,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z929,Z3718,Z929,Z929⟩,⟨Z1562,Z4104,Z1562,Z1562⟩,Z2214⟩,⟨⟨Z472,(R u125 (R u121 Z3144 121) 125),Z472,Z472⟩,⟨(R u6 Z1073 6),Z3878,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1730,Z2346⟩,⟨⟨Z618,Z3335,Z618,Z618⟩,⟨(R u57 Z1235 57),Z3962,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1852,(R u128 Z2473 128)⟩,⟨⟨Z784,Z3521,Z784,Z784⟩,⟨Z1410,Z4040,Z1410,Z1410⟩,Z2017,Z2688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z846,Z3582,Z846,Z846⟩,⟨Z1436,Z4060,Z1436,Z1436⟩,Z2062⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2845,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z975 u52 52),Z3780,(R Z975 u52 52),(R Z975 u52 52)⟩,⟨(R u128 Z1620 128),Z4124,(R u128 Z1620 128),(R u128 Z1620 128)⟩,Z2264⟩,⟨⟨Z519,(R u128 (R u125 Z3240 125) 128),Z519,Z519⟩,⟨(R u7 Z1120 7),Z3915,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1773,Z2378⟩,⟨⟨(R u70 Z667 70),Z3403,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1317 u89 89) u122 122),Z3986,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1912 6),(R (R Z2562 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2759,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z875,Z3632,Z875,Z875⟩,⟨Z1500,(R Z4076 u63 63),Z1500,Z1500⟩,Z2135⟩,⟨⟨(R u65 Z399 65),(R u128 Z2890 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1003,Z3824,Z1003,Z1003⟩,⟨(R u1 Z1650 1),Z4140,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2283⟩,⟨⟨Z555,(R u128 Z3299 128),Z555,Z555⟩,⟨(R u71 Z1155 71),Z3931,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1806,Z2412⟩,⟨⟨(R u7 Z701 7),Z3441,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1354,Z4012,Z1354,Z1354⟩,(R u70 Z1950 70),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨⟨Z187,Z2784,Z187,Z187⟩,⟨Z905,Z3665,Z905,Z905⟩,⟨Z1525,(R Z4092 u32 32),Z1525,Z1525⟩,Z2181⟩,⟨⟨Z448,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z448,Z448⟩,⟨(R Z1051 u69 69),Z3860,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1705,Z4156,Z1705,Z1705⟩,Z2332⟩,⟨⟨Z584,(R u128 Z3316 128),Z584,Z584⟩,⟨Z1207,Z3950,Z1207,Z1207⟩,Z1838,Z2439⟩,⟨⟨Z743,Z3491,Z743,Z743⟩,⟨Z1390,Z4028,Z1390,Z1390⟩,(R u71 Z1993 71),Z2676⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2812,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z937,Z3733,Z937,Z937⟩,⟨Z1567,Z4108,Z1567,Z1567⟩,(R Z2221 u123 123)⟩,⟨⟨Z480,(R u125 Z3155 125),Z480,Z480⟩,⟨Z1079,Z3896,Z1079,Z1079⟩,Z1741,Z2356⟩,⟨⟨(R Z630 u69 69),Z3351,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1272,Z3966,Z1272,Z1272⟩,(R Z1874 u5 5),(R u128 Z2480 128)⟩,⟨⟨Z790,Z3545,Z790,Z790⟩,⟨Z1414,Z4044,Z1414,Z1414⟩,Z2025,Z2692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2725 u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z852,Z3596,Z852,Z852⟩,⟨(R Z1454 u61 61),(R Z4064 u32 32),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2072 57)⟩,⟨⟨Z368,Z2854,Z368,Z368⟩,⟨Z979,Z3787,Z979,Z979⟩,⟨(R u128 Z1626 128),Z4128,(R u128 Z1626 128),(R u128 Z1626 128)⟩,Z2268⟩,⟨⟨Z525,(R u128 Z3247 128),Z525,Z525⟩,⟨(R u7 Z1127 7),Z3919,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1778,Z2382⟩,⟨⟨(R u70 Z674 70),Z3417,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1321 u122 122),Z3993,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1921 6),Z2579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2764,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z3642,Z882,Z882⟩,⟨Z1508,Z4080,Z1508,Z1508⟩,(R Z2142 u58 58)⟩,⟨⟨Z424,(R u128 Z2900 128),Z424,Z424⟩,⟨Z1013,Z3828,Z1013,Z1013⟩,⟨(R u1 Z1659 1),Z4144,(R u1 Z1659 1),(R u1 Z1659 1)⟩,(R Z2299 u61 61)⟩,⟨⟨Z562,(R u128 Z3303 128),Z562,Z562⟩,⟨Z1167,Z3935,Z1167,Z1167⟩,(R (R Z1824 u44 44) u52 52),Z2419⟩,⟨⟨Z709,Z3456,Z709,Z709⟩,⟨(R (R Z1371 u89 89) u123 123),Z4016,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1962 7),Z2626⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2791,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z913,Z3706,Z913,Z913⟩,⟨Z1534,(R Z4096 u32 32),Z1534,Z1534⟩,(R Z2192 u44 44)⟩,⟨⟨Z454,Z3098,Z454,Z454⟩,⟨(R Z1056 u69 69),Z3864,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1716,Z4160,Z1716,Z1716⟩,Z2336⟩,⟨⟨Z596,Z3320,Z596,Z596⟩,⟨(R u57 Z1220 57),(R Z3954 u32 32),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1842,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z763 u32 32),Z3505,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1402,Z4032,Z1402,Z1402⟩,(R u71 Z2000 71),Z2680⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z2830 u63 63),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z947,Z3749,Z947,Z947⟩,⟨Z1572,(R Z4112 u63 63),Z1572,Z1572⟩,Z2252⟩,⟨⟨Z493,(R (R (R Z3180 u58 58) u61 61) u64 64),Z493,Z493⟩,⟨(R u70 Z1093 70),Z3903,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1745,Z2360⟩,⟨⟨(R u6 Z638 6),Z3373,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1280,Z3970,Z1280,Z1280⟩,Z1881,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z800 1),Z3563,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1418,Z4048,Z1418,Z1418⟩,Z2035,Z2696⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2742,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z860,Z3606,Z860,Z860⟩,⟨(R Z1475 u89 89),Z4068,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R u57 Z2080 57)⟩,⟨⟨(R u1 Z377 1),Z2862,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z986,Z3805,Z986,Z986⟩,⟨(R u128 Z1631 128),Z4132,(R u128 Z1631 128),(R u128 Z1631 128)⟩,Z2272⟩,⟨⟨Z529,(R u128 Z3291 128),Z529,Z529⟩,⟨(R u71 Z1139 71),Z3923,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1786,Z2387⟩,⟨⟨Z682,Z3427,Z682,Z682⟩,⟨Z1336,Z4000,Z1336,Z1336⟩,(R u70 Z1935 70),(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2768,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,Z3652,Z892,Z892⟩,⟨Z1512,Z4084,Z1512,Z1512⟩,Z2158⟩,⟨⟨Z431,(R u57 Z2927 57),Z431,Z431⟩,⟨(R Z1025 u5 5),Z3833,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R u65 Z1679 65),Z4148,(R u65 Z1679 65),(R u65 Z1679 65)⟩,(R u125 Z2305 125)⟩,⟨⟨Z569,(R u128 Z3308 128),Z569,Z569⟩,⟨(R Z1187 u32 32),Z3941,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1828,Z2427⟩,⟨⟨(R u71 Z721 71),Z3471,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1375,Z4020,Z1375,Z1375⟩,(R u7 Z1971 7),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2800,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z924,Z3712,Z924,Z924⟩,⟨(R (R Z1557 u32 32) u63 63),(R Z4100 u32 32),(R (R Z1557 u32 32) u63 63),(R (R Z1557 u32 32) u63 63)⟩,(R Z2196 u59 59)⟩,⟨⟨Z463,(R u125 (R u121 Z3137 121) 125),Z463,Z463⟩,⟨(R u6 Z1065 6),Z3874,(R u6 Z1065 6),(R u6 Z1065 6)⟩,⟨Z1722,(R Z4164 u63 63),Z1722,Z1722⟩,Z2341⟩,⟨⟨Z607,Z3327,Z607,Z607⟩,⟨(R u57 Z1229 57),Z3958,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1848,(R u128 Z2467 128)⟩,⟨⟨Z775,Z3514,Z775,Z775⟩,⟨Z1406,Z4036,Z1406,Z1406⟩,Z2005,Z2684⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2836,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z954,Z3759,Z954,Z954⟩,⟨Z1582,Z4116,Z1582,Z1582⟩,Z2256⟩,⟨⟨Z503,(R (R Z3184 u58 58) u64 64),Z503,Z503⟩,⟨(R u70 Z1100 70),Z3907,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1751,Z2365⟩,⟨⟨(R u6 Z647 6),Z3380,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1291 u58 58),Z3974,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1890,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z808 1),Z3569,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1422,Z4052,Z1422,Z1422⟩,Z2043,Z2700⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477166 ok2477166)
