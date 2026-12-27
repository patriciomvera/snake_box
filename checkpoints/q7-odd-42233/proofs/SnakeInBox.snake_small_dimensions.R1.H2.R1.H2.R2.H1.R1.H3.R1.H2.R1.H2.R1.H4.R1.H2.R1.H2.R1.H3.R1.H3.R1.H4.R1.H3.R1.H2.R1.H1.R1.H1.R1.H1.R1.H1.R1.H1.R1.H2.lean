import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1833887 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (lf 91277957943850287122169894) (lf 129207314784459) (lf 128108474179749)) (node (node (lf 10268893331) (lf 3473779) (lf 10268893331) (lf 10268893331)) (lf 4362543157) (lf 132506252353743) (lf 62129722662957)) (node (node (lf 2080595991) (lf 116561655005256) (lf 2080595991) (lf 2080595991)) (lf 139101174472861) (lf 12765570287955624935450) (lf 132507192107185)) (node (lf 385063) (lf 15235342531) (lf 12913153249393756454942) (lf 3482023))) (node (node (node (lf 385055) (lf 3211601) (lf 385055) (lf 385055)) (lf 7583703085) (lf 14027432139) (lf 7584161893)) (node (node (lf 119307817394325) (lf 3441023) (lf 119307817394325) (lf 119307817394325)) (lf 33539064487963) (lf 14295916691) (lf 132507057823949)) (node (node (lf 53328528793625) (lf 1785946) (lf 53328528793625) (lf 53328528793625)) (lf 11732417495893935505438) (lf 999919527894007962) (lf 811059)) (node (lf 58827831877675) (lf 117111478853827) (lf 53332690051105) (lf 3178773))) (node (node (node (lf 12013707411) (lf 3408225) (lf 12013707411) (lf 12013707411)) (lf 11289668610479358230546) (lf 5302214727) (lf 59930565173323)) (node (node (lf 120409073885339) (lf 105565196386356) (lf 120409073885339) (lf 120409073885339)) (lf 855786745484361882) (lf 121510599237829) (lf 8523751535)) (node (node (lf 2885984291) (lf 139653010145376) (lf 2885984291) (lf 2885984291)) (lf 17114325167) (lf 68725718556749) (lf 208915598770236)) (node (lf 1053937981860438178) (lf 1468216364308684866) (lf 1013431976446263456) (lf 3277089))) (node (node (node (lf 10182981046451145187346) (lf 3391851) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11363464596172608667668) (lf 8781650092566125297862) (lf 1071986469458690218)) (node (node (lf 6241361941) (lf 123157785346106) (lf 6241361941) (lf 6241361941)) (lf 68723570810925) (lf 123709622493337) (lf 140203773485231)) (node (lf 29140078338083) (lf 869299194305118384) (lf 139103322218653) (lf 1720444884026638398)) (node (lf 11879686309) (lf 128107668971721) (lf 15772442787) (lf 3473717)))) (node (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 129207314768067) (lf 1044961022799544484)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (lf 12953526453) (lf 132506252353737) (lf 68726792429613)) (node (node (lf 10805829787) (lf 128656283091016) (lf 10805829787) (lf 10805829787)) (lf 9298023808194401697964) (lf 122610379350219) (lf 132507057856689)) (node (lf 3288653861) (lf 1613893) (lf 140202833862863) (lf 3178765))) (node (node (node (lf 1433759) (lf 3473749) (lf 1433759) (lf 1433759)) (lf 132504104607919) (lf 14027432133) (lf 925801)) (node (node (lf 7969822190145161576584) (lf 98966247473176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105016045559987) (lf 1744981) (lf 139104127590605)) (node (node (lf 53330676293661) (lf 1966192) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405471) (lf 68725987057755) (lf 1859763)) (node (lf 10994520702001000833058) (lf 117111747322053) (lf 12986944728738600517664) (lf 3227927))) (node (node (node (lf 12013756563) (lf 3514795) (lf 12013756563) (lf 12013756563)) (lf 12148170899) (lf 7449862223) (lf 61030076801067)) (node (node (lf 120409073868947) (lf 119858847760436) (lf 120409073868947) (lf 120409073868947)) (lf 35738222026781) (lf 990910679573217476) (lf 8523735147)) (node (node (lf 11476967587) (lf 139653278580836) (lf 11476967587) (lf 11476967587)) (lf 35738356260897) (lf 123709890977997) (lf 1711436585126035516)) (node (lf 1417261) (lf 13826056386) (lf 7181475939) (lf 3457321))) (node (node (node (lf 117110136283283) (lf 3342701) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571348) (lf 62128917192783) (lf 1941613)) (node (node (lf 12684861595) (lf 138550948364346) (lf 12684861595) (lf 12684861595)) (lf 106115557187757) (lf 15101272265) (lf 1144046262788145326)) (node (lf 6778429477) (lf 869298094524989600) (lf 8265136760400524181660) (lf 17114710206)) (node (lf 15906218149) (lf 8560262142083443769480) (lf 13134568226422340206660) (lf 3391803)))) (node (node (node (node (lf 1245321) (lf 3424585) (lf 1245321) (lf 1245321)) (lf 12819226791) (lf 5436448843) (lf 7449894951)) (node (node (lf 84628054252200188107210760) (lf 3416479) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1581241) (lf 1728595) (lf 132507057873101)) (node (node (lf 10671579287) (lf 1736788) (lf 10671579287) (lf 10671579287)) (lf 9298023808193998979228) (lf 121510733373595) (lf 8892402629997261095088)) (node (lf 7046832165) (lf 55531042021443) (lf 1144037465621479630) (lf 3293453))) (node (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (lf 131954281685166) (lf 15906480325) (lf 7047258185)) (node (node (lf 50031738724379) (lf 116558433779736) (lf 50031738724379) (lf 50031738724379)) (lf 105015911276715) (lf 46734814781461) (lf 8855504637150434525356)) (node (node (lf 123708011454621) (lf 125358956118106) (lf 123708011454621) (lf 123708011454621)) (lf 17114341567) (lf 51133398294557) (lf 15638143161)) (node (lf 102815948431523) (lf 954875284611965122) (lf 123710025212121) (lf 3490073))) (node (node (node (lf 29138736029715) (lf 3424613) (lf 29138736029715) (lf 29138736029715)) (lf 12550824099) (lf 14966989007) (lf 131407546245323)) (node (node (lf 1286173) (lf 131953475846196) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 990910679573102740) (lf 8523735119)) (node (node (lf 12013854883) (lf 138554572243056) (lf 12013854883) (lf 12013854883)) (lf 11806208974138999439392) (lf 139103053766869) (lf 16980345020)) (node (lf 4094042157) (lf 48933703852101) (lf 811075) (lf 3260715))) (node (node (node (lf 117110136348821) (lf 3441009) (lf 117110136348821) (lf 117110136348821)) (lf 12819308711) (lf 62128917192777) (lf 62129722712109)) (node (node (lf 14832378013) (lf 1572928) (lf 14832378013) (lf 14832378013)) (lf 103916399665309) (lf 1794139) (lf 62129856946225)) (node (lf 125906229436579) (lf 5570617411) (lf 1826911) (lf 3187075)) (node (lf 3288719403) (lf 58829979623499) (lf 13134568226422339960868) (lf 3277119)))) (node (node (node (node (lf 1417373) (lf 3244363) (lf 1417373) (lf 1417373)) (lf 1450033) (lf 7315529805) (lf 13208364209916231598118)) (node (node (lf 119307280507029) (lf 3539325) (lf 119307280507029) (lf 119307280507029)) (lf 12416622745) (lf 6107586627) (lf 130307900350637)) (node (node (lf 14966579351) (lf 128657088397396) (lf 14966579351) (lf 14966579351)) (lf 69823350956079) (lf 999920078253867210) (lf 974947)) (node (lf 10920940896786177097736) (lf 55531042086981) (lf 1144036915530023070) (lf 3244303))) (node (node (node (lf 3422773267) (lf 3277151) (lf 3422773267) (lf 3422773267)) (lf 3557187619) (lf 5436465227) (lf 15638241481)) (node (node (lf 102815008792731) (lf 125354526933016) (lf 102815008792731) (lf 102815008792731)) (lf 855787295844221098) (lf 12544182333624451366932) (lf 1957999)) (node (node (lf 1008911880453079196) (lf 125359358771296) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 12819325087) (lf 68725987057749) (lf 15571026104)) (node (lf 129204361715875) (lf 1026937276964864197) (lf 1013431976714764496) (lf 3244315))) (node (node (node (lf 46731190542357) (lf 3408231) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608782372) (lf 16040714443) (lf 131407411962027)) (node (node (lf 2214830101) (lf 109963645616186) (lf 2214830101) (lf 2214830101)) (lf 35738221977629) (lf 48933972287513) (lf 132507192090799)) (node (lf 8338730055520019054755) (lf 106115691389089) (lf 123709890928845) (lf 69826438225983)) (node (lf 11879686315) (lf 119311039013061) (lf 15772459235) (lf 3277107))) (node (node (node (lf 954862087519248530) (lf 3539313) (lf 954862087519248530) (lf 954862087519248530)) (lf 101167016493206) (lf 123709085573325) (lf 68726792478797)) (node (node (lf 8117414157133615939732) (lf 128655746220096) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138605) (lf 51133398212635) (lf 13577312605488510795824)) (node (lf 125356406513826) (lf 14161584323) (lf 69825498701903) (lf 3260675)) (node (lf 4228243499) (lf 12175328513094859710530) (lf 130307497681093) (lf 3408193))))) (node (node (node (node (node (lf 548883) (lf 3178821) (lf 548883) (lf 548883)) (lf 11879702699) (lf 120410416439491) (lf 130307497435301)) (node (node (lf 10671562903) (lf 3506547) (lf 10671562903) (lf 10671562903)) (lf 35737953542169) (lf 123709085556937) (lf 68727060930637)) (node (node (lf 4228112411) (lf 1638472) (lf 4228112411) (lf 4228112411)) (lf 139100905971885) (lf 12765561280206010400794) (lf 132507192074449)) (node (lf 3154436131) (lf 14161633475) (lf 123710025195727) (lf 3514795))) (node (node (node (lf 647199) (lf 3375445) (lf 647199) (lf 647199)) (lf 7583834161) (lf 13758980293) (lf 7047258185)) (node (node (lf 119309428007061) (lf 3473791) (lf 119309428007061) (lf 119309428007061)) (lf 11584834534455804051498) (lf 14698569923) (lf 132507057823917)) (node (node (lf 53330676293663) (lf 1835104) (lf 53330676293663) (lf 53330676293663)) (lf 11732696719620923834398) (lf 1810525) (lf 679987)) (node (lf 32438747488291) (lf 125907571876035) (lf 53332690018337) (lf 3195157))) (node (node (node (lf 14161191059) (lf 3440993) (lf 14161191059) (lf 14161191059)) (lf 1482931) (lf 6375989323) (lf 59930565173291)) (node (node (lf 102815008776339) (lf 109963242962996) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 121510599237781) (lf 7584210991)) (node (node (lf 2886000675) (lf 128658162139236) (lf 2886000675) (lf 2886000675)) (lf 17114325151) (lf 68725718556701) (lf 208915598639164)) (node (lf 1053944579064430763) (lf 113812943986883) (lf 1013430876934635680) (lf 3375401))) (node (node (node (lf 117108257235091) (lf 3441003) (lf 117108257235091) (lf 117108257235091)) (lf 101716973740181) (lf 1712209) (lf 1071986469458493610)) (node (node (lf 6241624093) (lf 125356808634426) (lf 6241624093) (lf 6241624093)) (lf 68723570810909) (lf 14564368585) (lf 1144046262788374734)) (node (lf 55528894275619) (lf 869299194305118368) (lf 139103053717709) (lf 14093884494345342271550)) (node (lf 12685025453) (lf 7969930299079227113608) (lf 1053967672365564066) (lf 3506485)))) (node (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (lf 11745452199) (lf 981897982156300482) (lf 1062975421309026468)) (node (node (lf 48930482233365) (lf 3219847) (lf 48930482233365) (lf 48930482233365)) (lf 12416622745) (lf 1008921229322191048) (lf 110016382146554406048989228)) (node (node (lf 10805829783) (lf 131954818023496) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401697948) (lf 122610379350171) (lf 132506789224625)) (node (lf 2617548809) (lf 46734143692867) (lf 140202833862815) (lf 3195149))) (node (node (node (lf 1695903) (lf 3490133) (lf 1695903) (lf 1695903)) (lf 132504104607917) (lf 14832771277) (lf 860233)) (node (node (lf 7969822190145161560200) (lf 102264782405656) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559963) (lf 48933972369477) (lf 139104127590573)) (node (node (lf 53330676293657) (lf 2064508) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117051) (lf 53332555816989) (lf 1728691)) (node (lf 10994736874783114616866) (lf 125907840344261) (lf 12986944728738600452128) (lf 3277079))) (node (node (node (lf 14161240211) (lf 3539297) (lf 14161240211) (lf 14161240211)) (lf 1532083) (lf 100949364644900102929465414) (lf 13355938164705535475786)) (node (node (lf 837756402579759250) (lf 123157382692916) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311931) (lf 990910679573217428) (lf 7449960527)) (node (node (lf 12013838499) (lf 131957099724906) (lf 12013838499) (lf 12013838499)) (lf 11806208975238779568176) (lf 139103322218715) (lf 139104127525053)) (node (lf 3288703019) (lf 1646665) (lf 6778806339) (lf 3162411))) (node (node (node (lf 99516339658901) (lf 3285391) (lf 99516339658901) (lf 99516339658901)) (lf 828761849185206420) (lf 53331750395977) (lf 62129722712165)) (node (node (lf 14832345243) (lf 139650460008506) (lf 14832345243) (lf 14832345243)) (lf 106115557187741) (lf 15101272217) (lf 1144045712696787118)) (node (lf 55528894341157) (lf 4765294659) (lf 9298167940976811344028) (lf 17114579134)) (node (lf 15906349229) (lf 8560262142083443753096) (lf 13134568226422340206628) (lf 3440955)))) (node (node (node (node (lf 1638537) (lf 3490121) (lf 1638537) (lf 1638537)) (lf 16040452263) (lf 5167996997) (lf 7449665575)) (node (node (lf 84628054252200188107194376) (lf 3441021) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1515673) (lf 6107603027) (lf 132507057873069)) (node (node (lf 12819095707) (lf 119860995244116) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 122610245066907) (lf 1085498367919390896)) (node (lf 7046733833) (lf 46734412161093) (lf 1008928926708908190) (lf 3326221))) (node (node (node (lf 1812111379) (lf 3391835) (lf 1812111379) (lf 1812111379)) (lf 131954281685164) (lf 15906611405) (lf 7584161865)) (node (node (lf 50031738707987) (lf 1245208) (lf 50031738707987) (lf 50031738707987)) (lf 105015911276699) (lf 48933972254741) (lf 9298240007368015970476)) (node (node (lf 123708011454617) (lf 128657491050586) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117039) (lf 68725718605901) (lf 1900760)) (node (lf 129204227498147) (lf 1026932878649893058) (lf 123710025179345) (lf 3522841))) (node (node (node (lf 46730922074131) (lf 3457381) (lf 46730922074131) (lf 46730922074131)) (lf 12550824083) (lf 16040730831) (lf 130307900334251)) (node (node (lf 1946378261) (lf 138550545711156) (lf 1946378261) (lf 1946378261)) (lf 68723570860077) (lf 1777753) (lf 8523735087)) (node (node (lf 15235080355) (lf 139654083887216) (lf 15235080355) (lf 15235080355)) (lf 106115691421873) (lf 121510733455517) (lf 139104060407996)) (node (lf 7315267629) (lf 99135754527527676485877768) (lf 811043) (lf 3309867))) (node (node (node (lf 810733705035423890) (lf 3457393) (lf 810733705035423890) (lf 810733705035423890)) (lf 12819308695) (lf 12396644407632502292552) (lf 68726792478821)) (node (node (lf 12684861589) (lf 119859653066816) (lf 12684861589) (lf 12684861589)) (lf 139100906021045) (lf 52233044189259) (lf 13577312605488510992464)) (node (lf 125906229502117) (lf 6644392003) (lf 53332690034767) (lf 3195139)) (node (lf 3288719399) (lf 58829979639883) (lf 130307766132963) (lf 3309887)))) (node (node (node (node (lf 1679517) (lf 3260747) (lf 1679517) (lf 1679517)) (lf 4362477615) (lf 6241755205) (lf 13208400238713250562086)) (node (node (lf 101715631349911) (lf 3359103) (lf 101715631349911) (lf 101715631349911)) (lf 12953526425) (lf 6107586579) (lf 139104127639757)) (node (node (lf 14966841503) (lf 131955623329876) (lf 14966841503) (lf 14966841503)) (lf 69823350956063) (lf 999920078253867162) (lf 974931)) (node (lf 10920940896786848202760) (lf 11953940561512800755778) (lf 1843297) (lf 3260687))) (node (node (node (lf 5570256915) (lf 3318163) (lf 5570256915) (lf 5570256915)) (lf 3557187603) (lf 5436465223) (lf 16175145161)) (node (node (lf 120407194837147) (lf 128653061865496) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844221082) (lf 12544200348022960848916) (lf 7584211051)) (node (node (lf 1008911880453079192) (lf 128657893703776) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 17114325179) (lf 53332555767837) (lf 15571026104)) (node (lf 129205167055019) (lf 1630279) (lf 8302034753247350751392) (lf 3277083))) (node (node (node (lf 46732801155093) (lf 3424615) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608782356) (lf 14966972615) (lf 131407411765419)) (node (node (lf 4093911069) (lf 116560715481146) (lf 4093911069) (lf 4093911069)) (lf 68723839311925) (lf 53332287234073) (lf 140203907735759)) (node (lf 1351717) (lf 106115557171377) (lf 139103322218709) (lf 1720444884563640414)) (node (lf 11611234469) (lf 128107132035269) (lf 15369789635) (lf 3375413))) (node (node (node (lf 954862087519273109) (lf 3359091) (lf 954862087519273109) (lf 954862087519273109)) (lf 104465954029718) (lf 132505178595533) (lf 68726792478765)) (node (node (lf 2214846491) (lf 131954281152576) (lf 2214846491) (lf 2214846491)) (lf 106115557138589) (lf 52232909840411) (lf 13577312605488242360368)) (node (lf 125356406571173) (lf 15235326147) (lf 69825498701855) (lf 3326211)) (node (lf 7449468971) (lf 113813212455107) (lf 125909316706469) (lf 3440961))))) (node (node (node (node (node (lf 141841429446674) (lf 3227973) (lf 141841429446674) (lf 141841429446674)) (lf 11879702695) (lf 129206509461699) (lf 1062977070778040516)) (node (node (lf 10671546515) (lf 3252619) (lf 10671546515) (lf 10671546515)) (lf 3825639449) (lf 132505178579145) (lf 68727060930605)) (node (node (lf 6375596059) (lf 119860189937736) (lf 6375596059) (lf 6375596059)) (lf 139100905971869) (lf 12765570287405265141786) (lf 132507192074417)) (node (lf 11745419427) (lf 15235375299) (lf 140202833862875) (lf 3547567))) (node (node (node (lf 647215) (lf 3391829) (lf 647215) (lf 647215)) (lf 11216124835161333678124) (lf 14832738507) (lf 860261)) (node (node (lf 6789122479188201341064) (lf 3506559) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11584834534455804051482) (lf 14698569875) (lf 139104396091597)) (node (node (lf 35736342732825) (lf 1867876) (lf 35736342732825) (lf 35736342732825)) (lf 12953575611) (lf 53332555817045) (lf 1666396739890462770)) (node (lf 58827831894059) (lf 125907840311491) (lf 53332555735073) (lf 3227925))) (node (node (node (lf 10403111059) (lf 3473761) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 7449731147) (lf 59930564976683)) (node (node (lf 120407194820755) (lf 116560312827956) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026805) (lf 119311307415701) (lf 69826572574799)) (node (node (lf 3422871587) (lf 131956697071716) (lf 3422871587) (lf 3422871587)) (lf 9371810785588751483038) (lf 105180088500219139439820828) (lf 1711436585126035516)) (node (lf 1053944578930204834) (lf 13423403202) (lf 1859683) (lf 3408169))) (node (node (node (lf 99516339626131) (lf 3457387) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 53331750412361) (lf 1062978719843958954)) (node (node (lf 10805813403) (lf 128655343566906) (lf 10805813403) (lf 10805813403)) (lf 95507501207548606221221916) (lf 119311307448473) (lf 1144046262788374702)) (node (lf 3557138469) (lf 869299194305052832) (lf 139103053717661) (lf 140203773386943)) (node (lf 15906250925) (lf 8560226109437932765320) (lf 1876069) (lf 3522869)))) (node (node (node (node (lf 13020446866) (lf 3375433) (lf 13020446866) (lf 13020446866)) (lf 12819226795) (lf 1053955576194228418) (lf 1062977070777794724)) (node (node (lf 84628054252200188107210772) (lf 3375485) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1515701) (lf 1080978823360118984) (lf 132507057873125)) (node (node (lf 12819112095) (lf 138551887888456) (lf 12819112095) (lf 12819112095)) (lf 9298023808194401632412) (lf 121510733439179) (lf 1085498367919587536)) (node (lf 3288653833) (lf 55530236715075) (lf 140202699612367) (lf 3244301))) (node (node (node (lf 1695919) (lf 3539285) (lf 1695919) (lf 1695919)) (lf 105564995961004) (lf 15906513101) (lf 62129454227529)) (node (node (lf 1269787) (lf 105563317338136) (lf 1269787) (lf 1269787)) (lf 103916399648923) (lf 48933972369429) (lf 9298240007368016167116)) (node (node (lf 10625612834976808796184) (lf 2080894) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 12953575599) (lf 51133398294605) (lf 15168323762)) (node (lf 102816082665643) (lf 125908377215173) (lf 12986944728738332016672) (lf 3408153))) (node (node (node (lf 7748434236364146507923) (lf 3375461) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466531) (lf 14027448523) (lf 13355938164705535475754)) (node (node (lf 981871590655615122) (lf 125356405981236) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504365) (lf 972894631594852500) (lf 69826438324303)) (node (node (lf 15235063971) (lf 138554169589866) (lf 15235063971) (lf 15235063971)) (lf 11806208975238779568160) (lf 123709890977949) (lf 16980476124)) (node (lf 3020251173) (lf 44535120453701) (lf 6778806307) (lf 3195179))) (node (node (node (lf 117108525703317) (lf 3375473) (lf 117108525703317) (lf 117108525703317)) (lf 846776247694688404) (lf 62127843418185) (lf 68727060930667)) (node (node (lf 10805813397) (lf 109964048269376) (lf 10805813397) (lf 10805813397)) (lf 139101174472891) (lf 14564270233) (lf 1974385)) (node (lf 99517413499043) (lf 5033730115) (lf 9298167940976811278492) (lf 140203706269886)) (node (lf 8707709976289488486564) (lf 1663051) (lf 13134550210374361710628) (lf 3522875)))) (node (node (node (node (lf 630813) (lf 3162443) (lf 630813) (lf 630813)) (lf 16040583343) (lf 5436448837) (lf 13208400242012188328006)) (node (node (lf 88520954929301) (lf 3473789) (lf 88520954929301) (lf 88520954929301)) (lf 106115288703129) (lf 5704933443) (lf 139104127639781)) (node (node (lf 14966579355) (lf 123159530176596) (lf 14966579355) (lf 14966579355)) (lf 35738356244527) (lf 122610245001371) (lf 1085498367650955440)) (node (lf 7046897713) (lf 55530505183301) (lf 1144037465621479582) (lf 3162383))) (node (node (node (lf 3422724115) (lf 3277149) (lf 3422724115) (lf 3422724115)) (lf 1466419) (lf 8707854109071898132676) (lf 16175145189)) (node (node (lf 10404224882845128286226) (lf 119856968712216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911211163) (lf 12544200349672429731908) (lf 9298226494919463764140)) (node (node (lf 864779649745649816) (lf 131956025983066) (lf 864779649745649816) (lf 864779649745649816)) (lf 140200686117023) (lf 68725718605853) (lf 1900728)) (node (lf 129205167038635) (lf 1026937276696404162) (lf 123710025179297) (lf 3162395))) (node (node (node (lf 46732801122323) (lf 3506533) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 13893198023) (lf 130307900137643)) (node (node (lf 4093878299) (lf 139650057355316) (lf 4093878299) (lf 4093878299)) (lf 68723570860061) (lf 53332287332425) (lf 140203907735787)) (node (node (lf 12013887651) (lf 139654889193596) (lf 12013887651) (lf 12013887651)) (lf 106115691421857) (lf 139103053766861) (lf 139104060407996)) (node (lf 4094009381) (lf 99135754527527676485861384) (lf 7181459523) (lf 3522863))) (node (node (node (lf 954848893111279762) (lf 3482023) (lf 954848893111279762) (lf 954848893111279762)) (lf 104465954128038) (lf 12396716465226540220488) (lf 59930565189709)) (node (node (lf 14832345237) (lf 123158187999296) (lf 14832345237) (lf 14832345237)) (lf 139100906021037) (lf 52233044189211) (lf 13577312605488510992432)) (node (lf 98967590576290) (lf 13356277955) (lf 69825498701915) (lf 3219847)) (node (lf 4228259887) (lf 58829979607107) (lf 128108474425541) (lf 3350935)))) (node (node (node (node (lf 1679533) (lf 3457359) (lf 1679533) (lf 1679533)) (lf 7583703087) (lf 7315497029) (lf 13208400242012188098598)) (node (node (lf 119307817394327) (lf 3383707) (lf 119307817394327) (lf 119307817394327)) (lf 1531963) (lf 14698586323) (lf 139104127639725)) (node (node (lf 1318945) (lf 138552693194836) (lf 1318945) (lf 1318945)) (lf 69823216705583) (lf 999920078253801626) (lf 974899)) (node (lf 10920940896786848186376) (lf 11953940565911115702338) (lf 53332690051161) (lf 3293455))) (node (node (node (lf 10134659219) (lf 3342687) (lf 10134659219) (lf 10134659219)) (lf 3959840803) (lf 6376005711) (lf 131957033566408)) (node (node (lf 102814874558611) (lf 131951596797976) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844155546) (lf 12544200349672429617172) (lf 69826572574827)) (node (node (lf 1335331) (lf 131956428636256) (lf 1335331) (lf 1335331)) (lf 140200551866543) (lf 68725987057741) (lf 2072701)) (node (lf 129205167022243) (lf 4899528771) (lf 1013431976714764448) (lf 3178785))) (node (node (node (lf 46732801187861) (lf 3457383) (lf 46732801187861) (lf 46732801187861)) (lf 11363446580124630417428) (lf 16040714439) (lf 129207851638955)) (node (node (lf 6241394717) (lf 1523770) (lf 6241394717) (lf 6241394717)) (lf 68723839311917) (lf 1549291054346862616) (lf 140203907735727)) (node (lf 3557072931) (lf 106115557171361) (lf 123709890928797) (lf 1720444884563640382)) (node (lf 12684992683) (lf 128107668906181) (lf 15369789603) (lf 3391797))) (node (node (node (lf 1237015) (lf 3391859) (lf 1237015) (lf 1237015)) (lf 104465551376534) (lf 123709085573321) (lf 68727060930661)) (node (node (lf 4228128799) (lf 138551351017536) (lf 4228128799) (lf 4228128799)) (lf 139101174472885) (lf 12765570287955625001034) (lf 13577312604388730732592)) (node (lf 1368103) (lf 13624729795) (lf 69825364451407) (lf 3350935)) (node (lf 4228243495) (lf 120410416455883) (lf 130307766132933) (lf 3473729))))) (node (node (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 129207314800843) (lf 1062977070778040484)) (node (node (lf 86871620378770) (lf 3449251) (lf 86871620378770) (lf 86871620378770)) (lf 4362543129) (lf 132506252353741) (lf 68726792429645)) (node (node (lf 6375858207) (lf 125357748158536) (lf 6375858207) (lf 6375858207)) (lf 7084401006900703232156) (lf 122610379350227) (lf 132507057856721)) (node (lf 11678310562) (lf 8338874188302428700867) (lf 123710025195679) (lf 3383707))) (node (node (node (lf 148439304618014) (lf 3424597) (lf 148439304618014) (lf 148439304618014)) (lf 132503030849709) (lf 15906480331) (lf 7584161865)) (node (node (lf 7969822186296669536392) (lf 3539327) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584825526706189451290) (lf 981901281160872082) (lf 139104396091565)) (node (node (lf 53328528777241) (lf 1917034) (lf 53328528777241) (lf 53328528777241)) (lf 106115691405487) (lf 53332555817037) (lf 1859795)) (node (lf 58827831861283) (lf 125908377182403) (lf 12986944728738600517712) (lf 3277077))) (node (node (node (lf 14161207443) (lf 3490145) (lf 14161207443) (lf 14161207443)) (lf 12148170915) (lf 6375989319) (lf 61030076801099)) (node (node (lf 120409073901723) (lf 1474612) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026797) (lf 121510330671253) (lf 69826572574767)) (node (node (lf 11208532131) (lf 138553766936676) (lf 11208532131) (lf 11208532131)) (lf 1581121) (lf 123709890978005) (lf 1711436585126035516)) (node (lf 1053944579064422562) (lf 13826064583) (lf 827491) (lf 3424553))) (node (node (node (lf 117108525670547) (lf 3309933) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163571364) (lf 62127843434569) (lf 1071985919098699946)) (node (node (lf 10537361557) (lf 131953878499386) (lf 10537361557) (lf 10537361557)) (lf 106115557187765) (lf 14564368537) (lf 1080995317913600174)) (node (lf 6778363941) (lf 869299194036617376) (lf 9298167940976811344076) (lf 17114710238)) (node (lf 12684992677) (lf 8560262138234951729288) (lf 59930162520133) (lf 3359035)))) (node (node (node (node (lf 4899151881) (lf 3408201) (lf 4899151881) (lf 4899151881)) (lf 16040452267) (lf 1679437) (lf 7449944163)) (node (node (lf 84628054252196339615170568) (lf 3391869) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12953526425) (lf 1080987069898670284) (lf 139104396091627)) (node (node (lf 14966595743) (lf 139651399532616) (lf 14966595743) (lf 14966595743)) (lf 9298010295745849426076) (lf 121510733439131) (lf 1085498367919587504)) (node (lf 3825606693) (lf 46734412128323) (lf 140202699612319) (lf 3260685))) (node (node (node (lf 13825851550) (lf 3178841) (lf 13825851550) (lf 13825851550)) (lf 131953275027628) (lf 14832738501) (lf 7584161893)) (node (node (lf 50029725442067) (lf 109961363914776) (lf 50029725442067) (lf 50029725442067)) (lf 103916399583387) (lf 51132995624981) (lf 9298240007368016167084)) (node (node (lf 106113677893785) (lf 123159932829786) (lf 106113677893785) (lf 106113677893785)) (lf 12953575583) (lf 68725718605909) (lf 1040503)) (node (lf 129204361732267) (lf 125908377247941) (lf 12986944727638820388896) (lf 3424537))) (node (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (lf 1466515) (lf 14027448519) (lf 131407546245347)) (node (node (lf 981886983818403986) (lf 128654940913716) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064504349) (lf 990909030104334484) (lf 69826438324271)) (node (node (lf 11476983971) (lf 139653681234026) (lf 11476983971) (lf 11476983971)) (lf 11806208975238511067168) (lf 121510733455565) (lf 16980476092)) (node (lf 7315234859) (lf 48933703852103) (lf 876643) (lf 3244331))) (node (node (node (lf 117110136316053) (lf 3408241) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163456660) (lf 62128917192781) (lf 62129722712141)) (node (node (lf 12684894365) (lf 116561118134336) (lf 12684894365) (lf 12684894365)) (lf 103916399665325) (lf 1008925627771322520) (lf 62129856946281)) (node (lf 125905692565667) (lf 5033746499) (lf 9298167940976408625308) (lf 3162371)) (node (lf 1433647) (lf 58829040083011) (lf 13134568224772871192612) (lf 3277117)))) (node (node (node (node (lf 147339658756124) (lf 3195211) (lf 147339658756124) (lf 147339658756124)) (lf 8781505959783715651750) (lf 6241787981) (lf 13208400242012188327974)) (node (node (lf 101715094462613) (lf 3506557) (lf 101715094462613) (lf 101715094462613)) (lf 12953526453) (lf 5704933395) (lf 130307900350669)) (node (node (lf 12819095703) (lf 125358553464916) (lf 12819095703) (lf 12819095703)) (lf 69823350956091) (lf 120410684874907) (lf 1085497268139327664)) (node (lf 10920940896786848202788) (lf 55531042054213) (lf 1144037465621381278) (lf 3211535))) (node (node (node (lf 1812127763) (lf 3342685) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 1695823) (lf 132506789388489)) (node (node (lf 10404368998033204142098) (lf 123155503644696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 102816351084699) (lf 12544200349672429731860) (lf 9298240007367613317292)) (node (node (lf 1008894837821505688) (lf 138553095848026) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 12819325103) (lf 53332555767885) (lf 1769656)) (node (lf 102816082649251) (lf 1026937276964839618) (lf 123709890961617) (lf 3195163))) (node (node (node (lf 29139004497941) (lf 3359079) (lf 29139004497941) (lf 29139004497941)) (lf 33538661834773) (lf 14966972619) (lf 131407411962059)) (node (node (lf 6241361947) (lf 105565599039546) (lf 6241361947) (lf 6241361947)) (lf 35738221977645) (lf 53332287332377) (lf 132507192090831)) (node (lf 15235113123) (lf 106115691389105) (lf 139103053766813) (lf 2089087)) (node (lf 7315365933) (lf 128106595147973) (lf 7181459491) (lf 3211569))) (node (node (node (lf 954862087250813074) (lf 3506545) (lf 954862087250813074) (lf 954862087250813074)) (lf 104465954128022) (lf 114912858317001) (lf 59930565189677)) (node (node (lf 14832607389) (lf 125357211287616) (lf 14832607389) (lf 14832607389)) (lf 139100906021021) (lf 51133398278171) (lf 111225344864161882050265136)) (node (lf 125355869642914) (lf 13624713411) (lf 53332690034719) (lf 3227907)) (node (lf 7449485359) (lf 12175256455500821782594) (lf 128108474425509) (lf 3375425)))) (node (node (node (node (lf 13691617436) (lf 3178833) (lf 13691617436) (lf 13691617436)) (lf 4362477613) (lf 7315628109) (lf 1908841)) (node (node (lf 101715631349909) (lf 3408255) (lf 101715631349909) (lf 101715631349909)) (lf 33539064487979) (lf 14295916739) (lf 139104396091621)) (node (node (lf 35736342749209) (lf 139652204838996) (lf 35736342749209) (lf 35736342749209)) (lf 69823216705567) (lf 990912328639266970) (lf 811091)) (node (lf 1400875) (lf 112713432342723) (lf 53332690051153) (lf 3326223))) (node (node (node (lf 10403094675) (lf 3375457) (lf 10403094675) (lf 10403094675)) (lf 3959840787) (lf 7449747535) (lf 1925227)) (node (node (lf 120407060603027) (lf 102266661453876) (lf 120407060603027) (lf 120407060603027)) (lf 846779546229620890) (lf 121510330785941) (lf 62129856929839)) (node (node (lf 2617548835) (lf 138553498501216) (lf 2617548835) (lf 2617548835)) (lf 140200551866527) (lf 68725987057693) (lf 208915598770268)) (node (lf 837765199746654370) (lf 5302198343) (lf 1013431976714698912) (lf 3211553))) (node (node (node (lf 10182836931263069331474) (lf 3359083) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11363464594523139899412) (lf 16040845519) (lf 1071986469458690250)) (node (node (lf 4093878293) (lf 119859250413626) (lf 4093878293) (lf 4093878293)) (lf 68723839311901) (lf 15101272277) (lf 140203773485263)) (node (lf 6778298403) (lf 7121298999747529801888) (lf 139103322218701) (lf 1720444884563509310)) (node (lf 15906218155) (lf 128106595131529) (lf 15772442819) (lf 3424565))) (node (node (node (lf 152834129715218) (lf 3424627) (lf 152834129715218) (lf 152834129715218)) (lf 1515577) (lf 132505178595529) (lf 62129722662989)) (node (node (lf 6375612447) (lf 139650862661696) (lf 6375612447) (lf 6375612447)) (lf 139101174472877) (lf 12765570287955625000986) (lf 132507192107241)) (node (lf 319523) (lf 14161600707) (lf 69825364451359) (lf 3449251)) (node (lf 7449600047) (lf 120410282221763) (lf 130307766132901) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p1833887 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x157c2b0801e962f006c00e8306962b046c1a24b1388e21aec313866d0de52c461358267161f03cc03a4b0d865e020c13b4b0b91ca0b2c47c4b09885a122a538c5c714e121f643e8724960f1b7419e8768960b13542498a94960718d43064b0188561c4a57dc16915f62aaa57fc51b0a3a0e0c2064afd81d2147a3cac8890f292bee4ec825895f30ddc20647f18c2a1fc42f44af781e6286a57ac23704b12bce25a88530bd92bc6339873e8dfb088c37e4aef8c4217a2576c73f142e12d2413c887104d2bae3bf85ea90a3221c4284ae993121cb23d7c8870f5d217642e88a29553171c3128aa8958719f450a8ac30e7d2046443881090bb217430a4ae78cba0b02572c04901952b8e121872c95c3171c33e8a7495bf011415d4add95a21ff256dca9d0eb52b6616d874295af17dc3964ad591462b4e37d8ad190ea21ca567c2490e592b3618b875c909319ac42444a7800e002c25348498b9217aa3ccc799004d211e4248846959719b439f49a99352193215bc72b081225b415b852095930b0c3a14ac785a21d0a562c6c10eb52b0e4e1888c9137226c560c89d10d92afe374865e957b091415d4abb94721d0a55cca390eb52ade2d48743156b27a44204ab386261da2557c04f155d1e063c0866910e62a0a558c06904d92abe1c484cc955b2a643964aab82d226f2554c1690bd92a9e0c486f4954b135c551c12b0b512a8602d825c953f135423885a6953b228442dc88710b52a6e0b4825913b226fa54cc0070012178a0cdc22303352a5e11186f4952b0e5c25a4a93829a1cb2548c6bd0eb52a3e25280ca9443172433586bd144217aa546c54b0ea12a2e2f1872c8fff229c1a687858f0a1ffa544c6c90c291dfe3bf8850950f0a341218266950b11c43794a8388e21bf2540c6c90c2d29fe1ca85e894fb148c1c484ce94f719cc3a0477391161dca4b8c971004d29e602b825a8f131e2400b4a7780b612da53ac3970bd11dc64f085e88edf1dc43b74a7380b6096a538c3970bd2214c25a4a6f93b217aa536c3170ec12056444881486170ddc21183b686130c2c00c830894d7127428d49eb94d220ac35289ea94d31d443a78565143520ae180882a94cf299c2af86a90e99299e4f6874d0e9e15844154a659346102a531c7670ed60cd44d84a618866007c2b086b494bf10bc1d84a5d9206296e274892294b310bc1db4a49949218cc317890694af18844924a558c5618a44854a4994922512528ca4d0d521aac5284a53949a1a9c3528a51930a007c527c3010ea129363a6874f05fe2612525c285001e024a524c631121526162ab8984948f0cc43b54a0181e210cc5004a458e2e08243864a438cd21812520c1e7003d28fe14c8736947b0a6439a4a3b8e7e28e64eb888c946f1b045014a358daa1d9a519c22303391fc64e1884c8643009c190879b10d61fc230ec17d0c3928c62ec872c887f10f421f479f848a0b9c133477d804e1df43cf4a2f85a20a92510ca210eb528b60648520901f203c1ea4825904a22444204a2b8e5e1b443ad4a29851a1ce2513c0c905812896350801e94470bf43a847c7910e1f1a510c9d71099287e50c8742943b27844df4a1b8d4a28024f2c33113c928663bf87de942f1dfc4134a158d82284e2e386149423171c30d49f7864a27da507c24b06760aea506c75b13ae20fa505c211005d28261468736940f1f743fc443f887e1d6a502c2970e6d1f7644887dc9407275c3ae480f901e213e448884e94031a9c00f47b190921ec24ffc63b0e651ed644487b493fb1d7c224875c93f7009c05b87970f6f222c3db49f984960bb415d49f7849609da4fac3af003d27ce121828d04ed27c616587428f931e043e449ef8e4a1f6c44e887a93db1aac00f49eb8ac61d324f4c891111d279e4eb87da8f871f0c44d49e584860a2413b49e3893a151c28d47e58f0a1f92415c2ff003d1e0e3c1882a93c312e4429c85310ea20a24efc82b10921f8a4eec891104920364eb880c93b717b44ecc98f0fc1275e44e889a93ab14a43a149d389be1cca4e8c2910e691f9e15187878f0e1f9a409c7831025273e34a874e939b138c39949cb852e1cd24e4c243051a09e24e3c7bb0fa321ac3e849c5846e0b4412c49c3913a215a4e0c42f003d26fe1cb85ec937b171c2f549bb81ee15b421284330cc926e62758736936f0be400f49a3884a268a0d4c1f1035126d61b6841307ee0e6c40a8889100526ce304860708621a8c00f49b188ba269a4d7c1bd0ccd26b62e4866b0c9926ae2e486730c9526a6446885f913a217a4d3c215005d269621381df003d1f0e44e87c29347109c3a649a18e560ab428d499f867e0cf4017499d8bba1cb24cdc6db0ecd266645b805b1195217643a885c92bb25740024997809e12da4cac0f70575264e15d811b0a352646064851a931f1e04429498d8b1a00ba4b3c00502d6259a4c5c51f131312944c3c4a3001926162aa801e93070bdc4b2498185ee0bd400f497f84a225f6129800c92f7198433381eb12f3109c00f49778802007a4bac6e112e71b7c01749718f2e25be00b87758eea1e2a3b7c76f000925b62ef84090cc925ae02e8969800a259e00b876f11121e224b2c69d0d36007a4b1c24505ce0aea4b0c67d12bf0b6c3a0495d804e1dcc445879692b71e5c013477f8efe224a4acc37b06ee197a4abc0e7003d) (q (ReplayFast.packedGroup 6 0x25760c0817f12b911ae23585a697af182430281e902e92f56111834a979b088c4354a658d2a299458d874c94cb1aac2ec874f03ce077430586610cca0e9c22c8a648ba31e7427e84ff177a17442088439016207ce1fc88150f1100160f98005125624b45cd89111242231c4918493046e14945e88bcd177a249a5e9c31711e12f4631a86391252240c506c6c1141a2a7a5e7c75f062e274447a4bcd8bb21a543a6874f0c0a10bc5e5c0f70ad100160f98005125528863c288a6800b24b446380051245149e31a8606800b2e6c00284d31442229c3c28bcb11e20c5c16282810696088c2934bcb89a60d1c39984d30c72240c26d8ba89793088c140834a800b2e6c4908a211142228c45288a7108e1e1400288f1062e0a041628b69069622cc11184e70a4f24a40c6c6350e650016568885b102208dc2548bc1124e2ef424d849913a21b242f2861f0c6a18e45408929120605fc23880050b4e1bec4038527031a0e725dec5cf0d92200459ac89f0eb528863af875b062e23c45e087758d92249a33bc49f074e0e1a0f9c1f3124919d610e86fa83e70a740f98bbc844b0c7c18e897083e72e6c496892b118e2e7c4788bc1124e2cd445088510f8e1e5c2e488f102d20a445d387370e6a22cc271861f050a240c0078a210bd62bd40cc819d0cea19dc16781f30eea08925e3c4e717692f160598968974f139c5d34bc3843204741b34bc1975a15942b1896510561d3a5dec8dd177a2444269892309ae1cdc14988b2977b2ef44924bbf873600144034bbd922224844638923092608dc2928bb910462eee2e3879a977312dc25a805b072e22cc4818bb789da2ed61498736976708dc4004bb18e5e24b25d7c2930e692eb63a68751060225923d4c7a90f312eae1268186975323c44598ba785361cda3e0c12d0ef61f0240dc12d07f2206c3e04ba5800a202a29bc23713ba1f74400825d15ea172c2e6805d00aa0b343b787890a6e2e8e1cc84b497431ef40964b9f862e220c4f3875e973b1edc4ad4883858a220a5cdc92d124615d449041af835e198a5ccc1bd0d5d11be237846912e12e5e49389290d7619325cac07105f609a25c9c3af0c152e46107821302b12e3e5a7865e971b00b422b8b8b8cce21d40df4b89825616aa22dc45b07912a062e7872f15012e0e5c1894f0ce625225c3c6bb0c952e1608a80ca9707253c5bf89489703171c33985e896ff17242f44b6f96de252c339894496fb117c37480290b2d2dee2f08595848e1cb22c8c595005616425bcc49f0bbe1cb25bbc119010d2dd635d893a96e7091c396814d04cd2dc6134826f048e05da5b7c66d0cfa250a5b6c52912452dae57d856d09912bee26680f50991285612484a10e59221e0038249110d27e6168867d111628643a0489d8036032a448c65f10ea1ada41dc1491075222e0b489c491130a4c45c488780d22216135826903ce05da441c237050205a412c4881849a093c006487f88120e1a43ec4e310f718e439c48758cbe077c333486b82560a1c1a8483b83b605d2419c167137920c63128afa903b188450a47f5864a27e200bc7f5002d00163fa8004804f20ec013478f90d61e3a3bdc86b0ef51de64358778903721ac40d4777910a1dda3d4c8850f511e9644287a4902f222c40b47cd91161f323d1c88b0f451f2e44487ca8f3b221c3ce4801912221f23f6c89110651fa644887e88f3722743cd47d9913a20c2100c80104011f5640087ec8f6720043d9444b90ea112a392c8830e491e7643f87248f3721ec392479391021c92225c81d089509063ec824084031f5410040278f3a009a3c7c79b004d005e3c980168f1b1e3400b477b8f1e005a002c77b00091de63bc80048eef1ddc0024b558866007a4d7c5e1135d2b0e3108ac2953718c454d47f18b8e1fc2538c62314e12ab60248aac95c3189c5704b298bb22d5250ac72f14292c363108b2895570a3c586479f8c4a2aaa0e5c2970f3d06a60e581a895f3108c57c4b6982560a0c1a64b67803a0c425b2c4070a312d8e2038664940328041b44b6191361d725afc45f08a21c525aec70f08a61c5a5adc3cd0de52d664c4851896af101c230486590ea2192430c6550a3d1f7e12c8797910e1f7a3c5c89110c119ee072836285c30b8c36680270f2e222c3c582e10cf619e400b4b558d2e197c211860496a7045415d4b5180a20232500c74f14021d425a7c6910d26007a3cac795004d2d360ef81c0873b0f4c1ea836b07390b8e29f82e30e850b863a0873f05c60b8429e80169697015c171825a9693038412d4791802e20ec3c84b478e560aea061c0c300192d163368740968714a4489487390e621d442247d7952228e456547738ee600123bac0170eea1f5a402c88510092d06176874e967f13b439d415182a2053c15c4b3d91361bd259dc5290e7d223e1618891111e1d0259cc1db05712cde21386b2966b1b243ad4b33837a0ae2598c66d12312b7e1298ade95830424072813690af2b0442b4b2f86ce0d840778136965b1bd43a08b2b93d221ba512c3ab0c091abe16082b901d225ea351c6a314491ab6356801d0d5d2ab60258aac9653171c39786c10c2d2c9e3178a96964b006c00c86b0964712742a8875114d62c8628c81eb01d2268c00f40db9126210c29f874301b616a258fc33913612c7610781c0963715942b1801e9633) (ReplayFast.packedGroup 6 0x227c3cb89e90fd22e741668ac7054a150460687b50f111f4611b82d10f1e1e543dd87d1158e1d042a085430f121f9e16681cf0fce1f6a3e8c237112622343cb8787181a0a92256c23705a214e4563888d0f0e275c15282a30eba1d7c2bd8bbb09ae224c27882d1095a0a0460544ad83f61e5c11b8af5059a096c606815d095a1eec3ce87d10c9206aa5ddc539158e22344eb875f0af215ec3ae82d1046e1e1c15181fb054a224c3cb882709e22f0c3c7895b0f7602dc02e825f096e05045dd4c0f80ba097a606c237173a096c02a80b697a3097c25b815d17752f0e24b8055096d12ce0028923062e23c46028285062e302c602828504fe14e456388b3112e211c44a8ad11126209c4288317178605a42598ba909da240a5e1c31317522744276861f124a2f4448186350eb224a423886fb178616ba602c539158e225c423888d13ae224c3cb8827062e0c7418f823705a22bd45ce82cd04b6057402a805b180a302e2698ba8980b0e3c237c57908dd0e3e3ca838f12b5001600288c698071b044684c018ea21d3c355898497ff04ac454438f8f120e3c3b94bfd8b9a172c3b94005800a248a5f9c6c9127520f63be883d0b010016002892a9777125424b8772806f00dc03f4bb988ae00ba591c5d90c0d07c60a781be800b2c8c0f88004938f14dc4b28a4c83e307c449645f1858a2da22d1c4ed180d12ce1cb8631096a1c7c4df438f892a0e3c25a446f887e169a0f8c23703e20a04478853708de294c2598a4c88df14dc13f8a4d0b4615c4600816908de21344eb875d0626259449385c90f3612446028b208b471d6c4508851149a300c600846f8cd218944de41f183e211bc526853714a612ce4b28c0888df07c425982370be215c43ac89c717e6302c3f587fb08de1d441618af5054a1f8c05687830a361244478834d0b4616845dc446f8aae11bc1628a1b1775271e14e86b9046e1d3c3a682c3162e155c57a83070fb61f740f187870ff20a940568bfd17fe271c4924bfd97f22eee1a582231251271e38787130c76122c226852109222eea2f8c4b3138e2fcc45085f088df286c4b2846e97e721443cb8af505860b145fe8750938f1d3c1618af50fb6275c2f8cbd30ebd12ce0b485f1096605940ae816917e615ec4e38c0b924a1a5434f8c0992521af449349c782d21ae414e874f0e9a155c18381e3138e23dc5ff8bf8938f1d3c0f182c30eb205a435c89c70fba1fe41a5892504462ffc49449c78e9e078c161816502ba05a435c823709e22e7412d8055124a2ffc49482230d7a1b1c1a587f90fd20a9415180b7138e06aa5ffc6350e1d2fce11b875f062e23dc5ff8735052622b45f986950d3e23e454888fa97e71d3c3a682c30a462fca5ffc8f70c6a2fe636088fa97e7135c02d825b0fc61e0c4238a77097a16a42d38be1024e10543c444b382d217c4259831f17fd17c6526853714a2294c4b289450d7a250a259c4f117f111be47c86bd11f507c625985710af607c4237875d062617c46008237149a30243ed8a4d0a6e25945f98b2109221e6c2e4892697e71d2c5f94c0995ea0b0c3a88bf385222fca603c6390e6511be45088510f2e2bd416182c50ea21d3c5fe8c0111421e5c57a82c30e9e19a4162875110a22ff42ab82cd173a228c56886250bd617243348a5312ca11bc4a541f182d207c460085f0980b1d2c5f9c36103ca26123e0c17d150117c65e9875c83e305a425985790af630040f845378aae293a0f8c8a10f2e2e7427881f111e112ce11b875b1142227c45388510f2e1e1416687c1063e2fcc6028af504ba0b0c3a8874f0cd22ff460086250bd617c438f84b30a6d301618f875b17fe300e0b48c0194a224925ffc8a70f0a2fcc47842cd859a059457a4bf99142227c3f488a70f0a2fe447847c189e21d6c450889f0fd2229c3c28bf90f2e08dc3e082c315ea096c02d88f105fe0c040b488a10f2e2e744518ad1130a2ffc600874c97ff2ffc4c2874c8f8313c43ad88a1113e1fa4453878517f21e5c5ce823710a21d443a785230aae2ff4601825d00b61f043128c018c3e286c5288a4911720a6c59f47c180b619a445288471142214460085f109660e643e085a8980722843cb8b9d02d2300430f89d09803228c5688bff8cd2286c528894508df1bd4379821d08dd2ff63348557130a259450d86ab11f223ec47b85c902d218bc2f54bf98f2e2e7411b8317058a0d2c57a825b054a0a8c10d821f02ba015405b87b90f761f440d58bf90eed2fee31a873497f312542ea879c97ef2b444144b6980b62da4503825a97eb17840d9866097e70b14091834c973b08dc167805d04b507c64538785113e1fa44508797046e0c5c16282a50546096c1a58033016e07c45ce4bf184b6034c1524bef8f6e1f340d582a7006602da5f6c5d90d32182a1eac00f07a92fae0b485f0964700144958b23122127ee0fd89fa96431d443a68b210a352fa64b2874e96470a7457ec5510ea21d340f5849d16462bf434a86a9003e03a4079851f099e2f9e22b8af895fb15443a8874d03d612745918afd01e6007c4d1851f007e2e1257ec1eb093a154426584cf09c610c41d9801f06ee2bf25f2c7d5114d2f3e5e7875b0c6a2f8e360893c97c3125424b876e97bf11c426d85a694ef135c53b4bdd89361dda5edc74f0ea215944b24bd9909e1f742f68aaf04b9))) (q (q (ReplayFast.packedGroup 6 0xb84563484b86a21e144254c058f2e096a110c31f063a1e5440f85410a8608945d08685044218cc23986f897fb13b443d42e38f221f4c168823705c52d4616887db0fca275c44c875b158e1d0436285410a862d420fdc9fd0eba057408281fb0b4b256c35e85a497e3181c30586390761286650c8ac697df0a145394bcf9432096a5a4c53912210b8e4e282e316912f2624e8b9a90bb1b441df885d14552e8611086850de92d46342822496972b1c55a85a696930a9c0ae81aa8b3b0a0c2ce4b43849a003241fc7d9107d168614285a1059a25ba53cc31713f70b145e4488b862e1d7a41ac12112e120ce250800c90372e1428f47e789c6304233ac6750a311f3634686048f97182c3ddc83b0cc91ee625287ab849e1cb233cc52b0cf119be236866f0de51b3e12686cd8bc21cb233cc0b109fd19d608a851e8c8f0fb432f4645830a09d230cc0e7007e01ca307c2370c1d184634a87528c1f0b3c5a445f1883e25ba2e8c95b0b4b1f340d545a1846e0b3c53c459d846e17c20e7c2d30e82073c151453d8d8e19d2256c31f063a256a002c005118d11ae344883288970c5c01b43738ebe0c7418f87430e7e169c23782d3083225c2028c421091500de165812b069900164968051006e00141428373089624bc45b8bc7173624543af852f0a79112e256844b173604b4235453d94722b1a1b9c051050a00dc11b8005063e0c741b9892f116e2f1c5cd89150a5e124c5638893111a1e743ec89d709fa13fc3ad84450166256c5fe8bcf12710dce0288285050200dc00285a106e5112e5e388b486e704b45638893111a225c3ec89d7108e24842ba875b122215d4413831f046e124c3ce84fd09fe111432383730162302c25a85a90b4e105440d412d8a722d0a028c923006e001402884ad1241014602887e511322b1c045c529124101462258317063a0c7c11b82d115ea0b3412d815d025a14a42ba8ac71126223444b87d913ae211c2d2859d00a214f404585ab087e256c3b984990ba116965638897108e22344eb8c0b08de16a43ca80d9174104b618b88f318262f1c14888b50e6e134c096453d8aea11bc2d3895b12de1dcc208849909f9112e11b82d1089612b44898539158e22343c389d705461d743af89fd03f615ec3e844ad8a5215d4235cac714721d7a225c317180a244c47785290aea2b1c449888d0f2e275c445875b122e274431a86c1123500de01b892c87df171c31285ec85c7040c3de4037806e248a070c23705a22b1c3a0841f07de040406b80e1054a096c3cb87ea820315143bd8834806f12b400280371222040414082850b410406488849d09e208dc16882e30202224c44687970f0e275c12d82a50ebe00cc2bd80b70f721e94235806082030b8c11b82d1158e1d04291853d07de112c3af88a1113e22943d787970fd2211c57a825b054a0a8c0ae804f0066132c269896f0f1a1e443de88210f4a1f4c0108023020203ec03081ab0cda1692225c44b05c708dc16882e28b4b16b4048800f08e90b8e1718893111a1e5c3c38bf08b3b0b8c50c8b4a88d715e42bd823705a2112c449888d0f2e1e1c4eb825b054a0a8c3ae805113f5112e2bc857b046e0b4456387410a7a0fbc4b7879112b6219c225875d1142227c3cb87e90f7a0a92225c23705a21b3c0fd86c705461a2c3f5879711150fbe11b87e685c3225c42385a8832714f42354037895a001401b8911050a0c5c2d0418b8c6a274201dc2910e6d00de01b84d3063a0c7c278823705a200ec3cb8af5059a096c0ae804f05c22d2c0458051122212742658523158e2254446889710ca1e1c4eb8847031616ac3ad843f03250b862698317175100ee27887eb112622846098ac70fc21f6c2ce87c9007500de27880370c1e04b616882370f2e096c0288b4b15ea0574166831d063e04b444a888d112e21943c389d7108e062c3ad82e10f7a1e2415387cb0d9a1e52170c75b063a0c7c11b82d10a7a11bc0c9c95b0d922fba0c5c31d063e08dc16885790eb21e644ad877712de2fbc1f786790baa192a096c2d1046e1e5c12d80511696222c1668af5063a0c7c56387410a7a1ef43c48791181a1e544338579025a0a9c3ea88a70eb60b84362868a825b1e5c5a5853d0f121e542bc87cb0ef61eac0ae885b0f5e04b40d5879d05c219141b8875b00fe228c22585a50122062c0c986188c1f0c5c48885a1975212ce27388b2825b190c0d5403789e21fac44988a118261f843ed87e30f921ec40968ac70a7a0b443a082e309e200dc01dc75b09e228ac18e831f0f1e256c3dd803a806f0c7418f82370af216843c7895b0f761eac4b781cf054e02dc01b8b50825b13c460987e10f921f6c4498ac70a7a148c168874105c622843f58317063a0c7c2598c15025a1d6c01dcac70a7a0b443a082e3063e08dc4b78165039e074c15380b700761e6c3078611032d305618e831f046e0b442b8857912b624444b781cf054e02b45354c139126304a366c6cd0355304e45087eb158e14f4171831d063e08dc1688af5059a1ef40ae896f0f220a9c4ad87d30af206ac170875a98230eb42644c0d95ea0b340ae89688f7f0e9c26447bd846e0b3412d877b00661eec05b412d9142210c3df812d12b512ce45088430f761ed43c787bd0af204b621f812d0b5912b64968005096612b44914bbb846e0b443e889fd1142) (ReplayFast.packedGroup 6 0x9621ceca6d11362c9a0fdc55b0e9a1d440f581fb003e10b42dc85c306ba043e087813483f703bc07981fa871f0cec15c42cf8b4217a20fec6990d2e099c13580f3003d07d6212801e83ab058c4b341d18b9a08e440040e38cfa171c310872f0d820b3c3ae875b020e07d40e886150fe22b0c42c885b0836213c4f48871137a1d0437980e303aa1e2421f879483a31b0439782cf0eba07d43ad86210b8e19f40e8887110de21444f489bd0bd21cfc3a0841b01c607540fe436b851a09d20e8c6c10e5e0b3c3ad844703a21d740fa81070c42171c33e86f30f2a1df440f880b06d617a44c788950e7e105c2cf847286d7111c1b583c0859f1b0431088a11146214442d8ad1154d0746360872f0c42171c33e81d10eb62284451885115a22d6c2f441d183a21b0439786210b8e19f4438886f10da21444f489d7137a17a439f87410eba07541ca80e303ea07f64b782ce83a31b0439786210b8e19f437986f508da0f342f4884d131e275c44a875d0e7e1d040fa82cf01c607444b741f58d82188433e81fd03ea2c3442b86f4863b0b4429782e384b6277c25b42cf888e0b36083895a854f132c26680f713e908865ca89b6839b17fc300843483571ca45c541958afa28aa0c8c4df0075063e12e89d907dd062624984fe828708ac38940e1828207340d54023831200140a18929031e008c27584df05c60382080ca031119038611b82d1122203844498797054d0386168823703221f6c1534023946e008a012c0d70201008e07082d1046e008c0ca80e103221fdc3ed864500490646563852f0fa1009607082d1046e2fbc5d44023804600942be8bba81c30b4411b859b032203840cac893111a1e5c3c389d7138a0b3415182a518361d740ae81050b49038629980e0832315f44fe8a3901c1063e494814305a208dc2cd87590322134c27584df09d20b3c14288b1115e065453984ad0c66224c44a888d104e1e5c56889d704422e840c78bd10d0614d2167c23705a2134c4888195059e1f9444c8a72859f0c7418f82d1046e2e744e2825b059a057402a8a0714e6285c1c7419589a6111c21e8a5d116618cc0078bef18320f4a0c7c2d10f2e209c1428759063a0c7c0ca843f095a08843ca881f105e0e74249846708e618cc5968ba1031e0b3c4b74467882a11b426e84b4873b0c7c18e883c832300ec5e9414385a208dc0c884d309d6137c274892902861d7c450889f0f2e27a43f48ac70e82305415182a50d0619b417182d101ae1e443e989c502ba06ac01087bd0a5e24420a1c14305c70a144594143828622344eb8ac4854f2fbc459414385a21d043368683182a2b1c4fc814305c62b1c29782a685c722c4480878d044a18cc00788050d8a119c3ad880d073906464948191007623c2153c2d1158e1d0460a866d02861a0c18e8a0716a21b141718be50eb5050e18e831f046e183c06b87e10fb61f243c389d7054e1d6c36286f10dde17440ae8143032d14d602e82248a6715fc2be82d1046e2b1c60a84f50a6614d4152896f0faa256c4538c1a8fa30b4411b878713ae0a9460d89fd020a1f420cac6f3032a1be2539cac7182a281e2a1854104491c9656387d5113119263c187248a5b0a0c53941fb8ab613442e185bd08a210a439983db0919062611b8005031214b4324895111fa0c5c162828103f5192611b89290c9213ac26f88f1122222cc16282810c8a281c5f74649925215c414e8bf7146e19243ee87f911e2191618b8644946f0a045cf4649982e15fc2be82cd0ae208dc60e8a37092623c418b82c50c8a2bd43fd87f90fee05743ce87e913ae0a8c60d875d0c92174251bca3711dd30762ad85b908c623c418b82230c8a18a43608ad30ff9305e4798a37862e191451b87f697ef152c2de874d0ea203bc0f583068a5b14b4495483987ae0dd41d94581893a151c265452d846e24a401d84eb09be13a42968a49124a22cc4888169050a016c5ef825d124e1f844c788488a5b00ec27588b3050a20e401d84df09d608dc2cd8a5d116624442968927092615f42bf86bd0b9e1e6c3ce87db1142306c2c04bbd8c5e21225cfc285175106260028bbd031225440c888fc831306240c888f0906b2fa42b0875083230a0441a4189846e0a7447d8317058a0a045cf875f128a2284453879710b61e1457a825b069606440c48bf709d6137c60b4bf7976a22f402d891b15022bf4532894a977b0014494892b17ee2ef45248bdf183a22844288bdf124e2494424c169109130765488926980f277c25c4bbd907208dc01d84df122214b4493849317792fde274803a94cf13a46034a4f94ce15845274bdf975a15845ef41fb83f619122d0c98f0f25160626c895b0c660b345ce85a10b022fdc3374c1b863a1b1c3ae49ed8d5227b260cc8130fc5305e45e805b1235303e2e4879a97bf2eb45f48bd585fe2c62296ca51124114162e788008167141427e80b3016214b44b442cf846e0b3c6074839939e0c04533478f8cd617a22c0c78f12b620e42c0849312de0e4c29684b4906b0c5c3228a210ebd07ee3fd87f90fee1e5c3f489d7059a2bd415281fb054519161628bd488970a1c225453f8a7e0b543a145ad849a19120c9c47109b62f7c0c985ad0a7e20d260ac2d30d0a1d02553cb0d0cfa2a9c4de434f850e04ac1a74c138ba605fc30b4c0d86ee302e21183b285c3)) (q (ReplayFast.packedGroup 6 0x340e004808699a704446694d018a5e1cfa67fc0c1057d33f608d8ce699f70d0c67cc341005d33de19a8333005d326e38a870f08c619a464d85a680a311340284cf58b1e00ba679c1d9045933c65668a3908911fc61cb87f099df200444f876299db2ae45784ceb87da26aa674c589005d339e2c1802e99cb1124671ca391115338614882748de318ec24484e9158616e414d80110de20fa41ba8a588fe3188c3f84cdf884a103266ec7e50e7d336e0b488e299b3148428c80eb0195335e00c856e99ab239c33e88e299a701140654aef91a2231457088c2925f171c577412d825a2454297892e92d712540b1896a99a30c2c290851901d610bc2b7480d89ae04ac4068a76811b016c141808c999f03cc1884ccd8582053c0c34ccb823231d2664c3411989331e36f8766998b1b843b44cc3842a1b9a660c3e707d210a41db4cbf924a23c449482db0cfa0a044184c75842600ba639cb51116531a6096873e9867188c639446d8cd611b218ec4930639008e3ab80229513095463443fb8bbe0fea372c62118651b8e3978a888ad71b8c01686e48acf159c00d856a8167124c059462d8c5a31d2651c67d165931b63168ca2863b08dc18e402384aa008a634c75700090fee1fd8c6c8fdf08dc3f74c618b9231a2611c28118452d461418b50971b117c5c64a898b9e2a22235c62508d529d62e48a7498bb1b2463047798bc231721c7c24b071d19de2ed867683e3082c0f845f98bf21de2618c1491861278602289e0997b0bb43a84cbb8586013c1344cb9800e05c45884cb784a21cb20cec00f050e06721c1c383081532d6125833b04e932ce00380729963090c5888c83000e318a657c63513952a9e1688aa6995b15e45154cab85a21d02639c5c718e532a6179875289cb13942654ca786561da2652c007028e2c42651c3970b9b14e4638413f8b9a04fc2f54ca1801201ca64fcabb0eb9327629c873e99372ad439f4c998b8e185a610c2831841325e1498086992b090c1b54c938ce6172453d85eb0586056c1334b618d7a2d845934c918d1e1d321c9c541072612d2647c389097532361498738975709dc5d5827a9917128c3964c8980b609824c8c4a5132128ce319800f050e28ca521c8a1113e209c4f484b50e7e0e24521444985961d0221ec43d08921bca643c4090a3132161118350990709ac01e8b10824304842d443c987020f22640c0c9057d31fe33985ea8147028c03d4c718cfa31c2576c66d15d931f61bd83b694eb18b453a4c7b8c4e2a1263cc0c90a3d31de589853910de27a45654c7588e20e5c37984170bd131ce29c839718e317a44c788950e7d30ee1bd83b28ef30dec61d42418ef20902637c06f099516861f485a107d531b634b83a50cbe11741c34a6f8c6205a4537888298d70bcc12282b898d319ac3254c0b92b2302a633c8a718cb1e141a54c6384f2307413b4c618e5e1d7262fc00900e931760de866498af09ac13380f318ad316e122826705df0bbc178801e98b3091c2ee826b04ce181c30480f30862315e0f5801e94eb19ac53a4c558bba182a629c43301ee007a5eec49917b9314662685611632286c627c2f50e9d31363a8874d05ee286a625c965060a1d4253fc68714fd27f619a876a83ef176c2ee800c81fb1d744fe80fd03ee256a624c01710d21a2a3eac49d0faa29aa623c04716ed3116094853b0b51310e395827504f2045c04346ef87d61bbc1f34043808601da620c0f300e530fe3b58b7704f930f607b80eb057930ee21883b29873108c2054c3781d2032a61ac303163530ce33e89bc9863076c0df4c2f81da0d92616c0eb01990b3621e82cc985705dc1364c2985b61d220eac3990722075250cc63b184d172e02d85ca938b28644e249e18222021a2e5c631072e27842e54c2789d21cca16bc2d702d60982612c52315b1308e1628237106121264248186971708141b3484984262e2a2e5c16910921c844df438d871a172c2f6408d82560232610c53916a21c8c53b4c1f8a32117c32f40ff8dbe16343b640fd81fa03fc3af4c1d8422061a447c5c50c2e0ae444788589833088c16d8b2c982f27a43fc4c1586621da2603c38b12d12fde179826c97cb14bc3a14bd3892614bc25b4bd184462eee23886fa975306ec1604b9f888e18525cec7f913d22b625c5c20b0cc12d6e0dd833d05812d5616d834a96a30b6c02d853904b61e5c4498ad8958718ec39d484982d218c44244aa7979e1d02539c49d099d29062ba875f09fe0c4c51bc0ad05751fbe2498a3685cb1dec3f782e485bf18bc16f4a3780b60c72503c209045d280e2c2876a93bf27a439f89dd1002179c25a49c18236045415e49678b12266a42bc5cb0b9a1dba424c397137e097438f8c06832f088c0cb482f8156029c09cc10b0271203641285a8900b0cac3b547e58f3622323eac4570a3d1f460f48b548f7b1a6434b801e8efb01bc13447598036006435a46f18c760faa377c37f089e0f22362c303060a007a322c74f0e9a0c0c18289c08c1f1d3c3a6860701ee29022e8c2f505ee2c6c00f84310e99169657e85510ea21d3417a82f70862007a2d0c375079115f624485c28a6b0aec0ee82c08a672af415f820d1699137616d828102d20fba236c62f0b921af42f48467964e105e427886e85bf17242d08848824b0b7c092835087df21443cb85eb0e42) (ReplayFast.packedGroup 6 0x25426ebc51d018e206e19b802e8e37002c003871b0e4e17d41db830b0036206c28c471b8386375c31c871a9a9b35343ae4ddb842a0834330471b8386375c1ee800b076e0c2c00d871b003a28240bd4dd992aa2524475894f11fe254c11186bb0596328a6ebc00b076a0ec42ee86010036108c38dc71b1b93046c089851c8e37001c0178a0b0196083428f872b02b1070e38d81c31b920f74015849d000e1f546e884ca9bab374c00288e89ba7001447588e301c6239a6e8c0e7019537260e18dc9093a373e2ee8dca9b9b2ec40c88dc29b9709343964dc980561c6c0e1800b000e0ecc00d80cb0fa936ee5d88005117e23ac66d8dba9b6f0f742654a2f846e28ba0e1c00b1b6e177430081c307fa2fc26e3c5cf0c2d36fe47388fb11a224f42ce88bc9b53173c48c41c39b6e18042ee871b005a00ac00580071b7e0d141268bf10522006c00e80cb0a3a15c42c1845f0cbe070c0ac817d0e9a18d430f8da904ce37165d88dc3800a23726d4c92b06260b0c5d88da9125a1d7c44f89e9168a249a6e0c34d0512099a6dfcdb70c02177438d802b0016001c4ce8dbd8196006c5f84db78e3600b4015800b000e0edc18583b500360f74065899d1b4b00ec1a24a939b4a245a4cec58d0a391c6e1288a93093a2674549871b001618ec1d9801d084610a46db4dbb9b76366c42885ed124936de24e851908be0c946db4dbb91421d7a6dcc8511b6a24926dbc02d045a1c4a6dacd9b0bda2e040b488ce9b670d5c3894db18d92250a549c71b001618ec31a83b48e37094438d849d133a094438d849d0faa0aac06082b50c7a0ea4549801e9b3b17a44924b139282243c4a78b83082e2c4a549ca931b3936b607189249b3b00b40f6832504611c6e00583890e36177431c83b11b3a108c2c18779196e12443a68dac9b5f28846a54dad9b422ed42698dab95da24aa6d4c95315b6252a6d0cda112551c6e19d800b07120edc18583b508521de41ee83d71b4e160c38d874d12551c6e2b8871b176a367a6cdc5c70b9e250a38dc929064a1c6c50488d501c6233238dcd9b12521c6c44f8ac512591c6e38d8aec9b4f1de42b584609b3b0cec00583b11b3a108c3bc856a9b4b14e449c4da388b21d9a6d0caed1b3f248c48884d711652bb649189111252249c29c8aec9b3b002c1d8842308520f142304d9b96de27a46ccc95f0e7e23bc29c88f49b2f0f6421483b09b2b09143308691169e33fe1778cfe9b27045c08882c09b23006c00e830e833305a414081989b1f094c1604c878946321a6c6c32d06cd25ae5e184bd12d612d23fac98505fe155c2a587f5064a031c147c36106ca0a3c09b4d8b86061a9c3a74bf7848a2fda6c4c49d0faa2be428f4d879aae09b26c2c551093a30043a6869513da03a407987d50a3e2be42674cf38e26080c6794d83896a36062498920978b08fc3cd47f38e5209aa191c107087a009e01387f3064502c60588bc4952b1c6c54a4d7f8cda30626becbbd0cd6119a5a9c11504960b045a981dd038129de2928a769af71b743b44d79868600ba57dc4cd15f601ca6bbc4cf013213226bac5890ecd35ce1a1808504f90c7602d88d7063a23f2059c38b016535c619282ba9adf12342e149a788be046c4d34d6d865e0cb40174d6b8e2a1c340f2822c9ad31a8c3884d67881234426b2c2cb0cda27561118b2c80ff00c403f4037859600dc3fc89e913a9358e00f83af099135865888075003205da6afc1e1045d35760b8826a839b09ac1348885039a0d326adc17318ae182a6acc33b0ed9355e124824700192d56102822e958310cc5aa836506c203c414d801f03be0af415c8ac10212094c2a580cc96ab10cc0f2801f01d630f415d820304a208bc34781c0936f198c32f8157037d25de58387690db600ba2f8c74b04d201ac50d45038a5e140a1a6c2fb136d03f607e851a83a7127453580fd8a3203044bb40dd85b61fec44988a116aa0d344af8ad903a603f406e85f083e31c9c333887503e13556252800c9aa728f451f84ed0c79353e1498010821f170c08785b89a8f29a46a38d4e9aa3138c4ff4d4f8e9e30d43a64adb8d922b6c5404d4d8d8224a26a5c223069d35263a8874d1a8f1a943624d459106171c4f7429f9142227c3c5879d053e19326a0c01107c506e60dc802e9727164c3b644bf897e0c0c1828b92897f1cac1368d41097e27b43a94d43857e044c0664d418e5601c41364d3f85d60ba400f4d3d8ea21d3417b89ec92e30fc44b84b938e4e007c4f68b929a770bd458d4d39864a09d269bc0cd003e044c17a8d3583620ae2699c45f005d34c636b86d9005d139603184e485cb075c1724c2d857e0ae40898c2c9a5f0ae415d81b51a5b030400f4d2b8aa6153c00f477d80de03bc078877d0e56132a63fc5c918fd34a6362874f03d209b2693c76918ea09f2692c5bd0b8210ac2464d2383ce348607b830c9a3f07ac0f4826e852b01ac14a8b709a3b14e45784d1b96561bca68cc0eb19a52d4e08d8b5288cb0efc23283d29a2f15642ae801e9a2b093c00389c9051a00f44424d138a9e147a688c6650cbe083c0df4d0f894e2dea686c65f1a1a198a5c7c6d5171e198c3b48d0d8bc2342e10681be9a13090c14682689a0f15542ab86c517d1312e625874c982303d413447d1875a3044302860915f61f42682c1e9003d0df622a837d0815)))) (q (q (ReplayFast.packedGroup 6 0xa457c8da58a422ab406544e5809210bc1858a590772002425183dd038613942a585210236382c2cb802d1b4913961c48049085e0c2c31b8a5907721394291861f0c76374e5d8892b1bba0c4c5b24d0d8b820d6439b4b659b361cfc449888d10a2275c5c185e91b621d72272c0090386128c30f852102361d942c68e07005d0ace42789e90e7e1e3a0e1c0eb0226032a024c1c300922d9427285f51bb634341d38de91c360acc0064d0d89ca18e470f8b6500922d6470c4c0b85de09b2272cdd31bd22d9470f84e5056601240e18e0d181a3862272ce1f1ba637a424e8b650092070c0168215064e0cf46058d0d181a0f741ed84e50996019c08785969c3f2d9402481c31c3b321c70dc9910019374e6e98b649c33269c6864dd98c761ba2686c65f0cc61c9c15a851e981708544ac800c96cb34346f48049181617d46ed81c3074e2e346ed8b65001934360248c0b0bea376c0e18d0d1b9b046c5c6cb8d005d34360248c0b0bea070c64386391a192d962528b65005d36de089800d094a146a686cb5918f20ec2605cdd9038601246e68de9093a37b46868009005e1f5422f8dd11b6e302a686c1c3009237346f4849d1a1a38361d0800c9a1b303428f80cb0036006461d8d109817302c68683b29bdb127428c851b181a37446db4dd9838601246e68de9093a00b410a820d040e07344ac8c0b080200341ee83db09ca132c6e8806900ce29ac00f8dd90b2e05e40f68ded021d37660348207041a0ccc3a681791c1937361858dc9039a00bc4c48519171a117c63e8d0d803a343263cc01d1a21073610a81af1a1901260e181cd009231e41d38dfb1b1131e60e181cd009217d431c8b59042200342518dd8953b2a7462e4ae984962ba2558c9910e361462159c02f08ae08462528c78809308440e6860100920acc1d782211b990a261a682491561088612182890442099a704c7430a7224645a2891a9b7b253c4aa891f121e254c63b894099fb008c46e42b384220cb40248dbd039a18040e18639030e2d641598e0919fa3712704c291139232c46d9809917690ace0c382910c0217d428e8dd11b66371401d84eb1c1209e439582b296b3108c1bb83b08f571b0447342119b7a07342fa81c300920d14016898915f208443a9851f01d21eac065421196b236f40248345005a070c4c48207041a07343008211074e0ebc0068e0d1bc7378c2654e0d80d2019c18481ed003d08466de8049068a08440e686010c6a383470bcbb1125a237470ac023118d38364e4828d1b66383404c8a089c2724a4708c66d124d38361218c8304f12d666de8049068a00b457c81c316b111464a7866d12a501260e685f5038611441d3849d1b121cb4024800c88a31144705c58d19f536f60158af91b9136ee11b82c505492c4e46888c31196233c63b88c493171cbc4aa4451839a18042fa81c306860acc25184a50e3636f428e42b38e5a146c28c80490e3507360e684510386362406482b3093a262a38dc377001911463a681cd1c16114438d480f92aa2c4c4a9471b83220e2430f871b07ba139c4074db3848609aa38dcde90e35336e6d9800c96df336c45f480f920624944958929124e248c459800f16de2dfc238880e9b6700f4631471b893a3832228c4511c1606440e644519c161c6c0e68de906260e2430f8e110ae200ec262859708be11446d9871304560d4c5b88dba9c23127431d8c0d0a31382e38d81cd1bd212741a28e0b1be2137c7064e0f80d20032706c4cb1ba23622705c1cd093a00b457c85189c130114043471b839a3624089871b0b1a1d942c28e03005e0e2430f8e07840e0ccc3898e05925624944788b6f1b3637f2701c3db0852122a38dc1cd1b12044c6e8849d0a32108c1bb871a9c0313544914dff9312147c6fdc0c90019376628f82b30e5907360e68dd38616070c4c4851f01920acc4c5c00d06f61cb20e6c1c31bb21d341858dc90c6e37ec1a2898b113a374401789890a32160c148863b12562ec46e982430399262e185898a9bf70c2c0178df98b1a2d626f6c3550b85376618581c31312147c6ec8029155a30dc3a94dd98616070c4c4851f1bf60cb46ec4dd1807e37426ecc30b1312147c28c8dff005222741ef83dd0ae2084418983890c3e366c6ec8bb10ebe228444f885113d21e3c6fa8ded0586090c14689c91a2a09a404380951bf137fe30f83331256366c1c48b6f11e224946fec5e9131e237444a84489bf700a431d889c9bf301140438dd1015537de49580e312511e3e4a3894d0f1e25426facb6f0e8137ce0148df1805a165a6ebc82718412e0e5c18954913b0ed41dc8009113918de1ed842907710f5e00d801d06190dd61eb83750769070e6eb81c30c6e37a440d4ded96de37b43af88a1113e21444f485e90e8237be47b82db119937b64a488d512a623fc5c1877f12c137ae31d871308520eca6ebc1c30c6e37a4017820d1416375c2ee8601049a05626f4c11b022629aa6f3c22311ed379613987369bb30cb46ec4de389be165a6eecb6f1bba251a407c4db101d375e6eb85e11bb5375e0148637093a002c0038d890196374400d871b9b6e0eca31bc1c300161c6c6eb85dd0c02267c6f1802f018e046c28e8af9080206f41d886610c6e1ba26f1c251042237860db81589bbf0cfc0174dd78e36070c1858dd70236206a6eec94d0cd6) (q (ReplayFast.packedGroup 6 0x19643b4414b8a12196c3b681791cb6195c0a5872c96870f7424e8e2309962d0c72a4ea58efe17a25a1cb430e5a195c3b44ea38ed63a863b4858f0b1a1b740174e998c7a127474c84c71d3b090c1468db30e5a05344424e9987ba127471184cb16f6383a734c28f1b2312742fa82888cb714243b68e5b0dc2196c11881ec968701045a1428f8092280c1c4861f1cd229641db83b50616006c00e83dd0c763a64502876b0ed236442c78a07051d3a6674c8c719256249463889289d33280c7418e991d3a245c48e891b1d3f23bc4fc88c49d3b3a6c74e853913b7251c47e88d30b8e05a44ed88829d3b24fc49c88cb11ea27e614089f89d330f5c00d8ae5003a3a643938e5504da05346154e9994063a0c00e872d094a3a640ad8177029219946cd8ca3122e247448a88ef0bda0b2c3bf8e089947366c6ee8e9b194614e447e894d0f1e088c35d884f1cd721bc37a4ca3927e24e447a8b750596088c6514e69809217d430086350c722fc452f8b5900362b94396876b0ed2163c2c68e6b1cd21b9a700c9031c0224425a4cb4912553a6e4a8853912793a6600e801b1bca0f5c14b8a050ed209ac58880a1140e0d9a572c72b0a3e19d45724ce399c627c274bc9f114722b3274ac7431c5622fc56c88d69cdf38ac73788be9d2724ac585c7430e7e2c2c33688e713e223ea510ca2115992fe64458bf90eb5112e472894d127623e422588ba812f09d404b827c9d231d7c723c6c91c8d3a3e33686f49d1b2a044724e8b894a39d2744c8e700462342743c8e50046233a742c04500193a0e47488e10a72236a740c1190222147260fc587183e1472679ccf30cc139fe4788acd11b9307e08485be971b101c60f41b983722e3273ec0e915c9031673d8587018a146a73dc4070b0614625c6c66118ea2e3273ccc7504f539de28d851f0b1a2be273ac02f1cda0032739c8b1179a23ba642c929190a23c2738c8dd16922b1a737c2db11ad19ee074867a9cdb1cac0c2827c9cd71cac5c88988985f03cc6174b499692248a734cb591ccf398c0174e65807a0032731c65f041e1992730c663005a06fa0d7c6e1035d031601486e90189394e28c8407099637b47298e5f80521ba272ec0e311f5393665588ca9c47388c6c48e4d0995396e22c8af899cf161c6734e599c463624265858f1ba139462f081b90cc106ce2f081b30cc9031605d80c51ca2007a72bc0670019395628c8e4d0a3d394e28d8957007e39465fa800c9c9f09d40068185005d393608a8dd0970725244a7895517061dfc5784e4b91c60c5c47b4e49981a0ecc21785189c8f239418b88f89c8b154452c4e4384521c4a720c54714b1388e28c8ded00562be26e9ce230e862bc458541c3852e09a2024c1c300922d5e1bd8a2d894638da0e6c58308c101260e18049085e38f46e98a2d0bea18045f8849d1a5607346994a2d9ba601242178e3d038620e41db83b3093a34ac1ed81b516ae34cc2f08a2d1c7f101c6ecc339103528b633182151bb2117c516800c96af0cf419f8b57005d374e024842f0386374c2fa860117e212744bf872c839b0cf41958231039a1cb26e9c049085e38f40e185230712187c1db85510676374a71ec6350c760eca71dc52101d615ba71cc5e9131e213c44a886f0dea2544578894a9c6f092c3964e33836a19926e6c461005d2d5e2c686df16ad302e1228c0a9a67376c0da82b18cc2199420386e885531aec60c41cd85620aa40f641c3809210bc0e685f50c0234cc6ed8e33001637340e14e358a12197c22f86e89c672fc4705c49d05111d9628487650cbd070e25180090812070a699c1cd0bea012469985071c1618d471985b11412385a719cae31b8938c64708a9f11b138be00288ea9c5b153400f4e0b9c1634ca713c911125637a64818923124e31dc4944d33809234cc00484a31bd1389646d891f00462312703c8d11596233a6f2c26d04ce0a2c03a4da381ea03dc1364d33809234cc2a384c11b4628246e24da3809234cc2a981cd093a17d4703872d15ca14846d18af89b8308543b34d33839a18042fa8049085e2fc21acc3590b8130761218dc0971b05640064b63848609b2272c28b1b650a26440872c839b01242728c1d023614240e682891a662562144c4e50092307428481cd02362e346958b630aa2151c21783b30c7626342cb8345001a117c5d8866318620a246ea498d823626325c6c42f14b231f40058b8c983b1394024842f1072387c1ee83db1c4a12742a984c71a560e847138e2f1bca08546ec834516c6101c4408291183a148466982789bcb2d5c5fa802f1bb607340068de51c5938be3678e2e96c706cc01785e116c538be08b8113001a093c0264e278092139470f83db085e20e47134e2d8e5214440264e2b85a20b2c4604e29809a0032713c343068225cc5ab802e98e3171c6384e258616296400484a30385388e47189f111ed387e2178e1f077136961a6826e89cb369402484e50aa213042a3852306260e2430f8bb114122d920b6c26f02da003270fc49d181a387c1d94e21925624a4638892496cb001447288e311d219cc5b24e1f8012070a70ccbb11ba936967058da49c1b0e8431e4de986ee070a6d2c4e5093a381c02485531bd238343b384591b490ace6ee82b29c1b381c01741c383861482703c02b02262be42904de9809213942a9849d005a) (ReplayFast.packedGroup 6 0x23ae48184d911651e3e5ab8072876b092c15c428f86f638da0dcc8eb12aa31bc16588fe83673a443ad4097894619d45c68e6680e70a3c06281b300922cf403989910a322ac44d081b91c920c2c1ee84cb1c6e31040a98096837317d471b40738e9a031459e828f03722f9c28f82ad018219d410881b300923554039858d005e276c3968153160e1e3c1db83b5003a0f745c8478f8c7a0f742658097188101ce062828f167a06e45f3851f055a0b0c2b883890c3e01cc4ed8d9b18de30243c7872f0eb51e3e450889f10a227a46fa878e80e706e402480c503660a3c59e8d5517ce147c15680c10cea084431a863b1c7a0ed400e831100e6117c6f5835b1c6e054c13a4d2d8ce6249a039cba700e6378a59ec1b9051e03140248d2d15622cf41288d349aab2f9c6ff4d2d97ce37fc12882b90a2b055c39641b9851e031428a8d2d1322146428d80fd1342031c0f38407001a17840dc4d2d809203146968dff00920314696828f15ce25f43964515818a01245998e1b009203145998dff0a2a25f415d4d2d8ef214542e64ae78e5214545734b3384a22cca2e6c2510b9931be4a4894f0efe2552605cc090eb52dbe36e8e42967b146428d84231a592ce654886bd16790dd60d88158851f031424e84a5051e0c2c5a1874d093a2ce414783b7003a06cc1da817b0c760f7400d8375061618dc252872b018a01240068b910576031c5b74b9180760c4259cc49d051e0ed431d83b7003a06cc024817b094a1cac3938b3900190a3e24e84a5018a18e45ac8b430e9a1c9c24e860117e210a431c83c516b218d40628049071235545c8856b093a1244605828e96df1cac39382bb02a2144c6d38b6e98171cac3938de1039a38625c8c6350c021cac3938b38935319b44d48b4496731dac3b4858d17221b9a588ce9b1235297e16d8b448b9b06f416041b3818a012412281b30b9a10bc2638d2b05de2ce460545cd8366127406282450b9a297c1ee84c50e623034135872d042205340064a5f818a06cc24e85cd18de01242658a5f181a01a432d89f294f709143964a5f80d201c412283a905de007c69a800c8b9b09144ed41b38366296431c8a5e8367031412280490b9a06cc1ee83b50bea32a41c48a7b0c6a36446ea4a7b83660f741da8601018a01242e68211048a1cc42758b108367031402485cd042232a41c4861f03660edc1da863706ea006c00e863b1c8a00343bc8e6105860b9c6cd8ddd1ca617a44c7884f112a21bc53d8951129a23f435d8b269cc3091415c81491bc929ee53d87491cb7248c29c89189ca7366c6ee8947128a23dc4a18a930d76088c1598e6a9c8b08441228a031bc200343bc856b039a00bc0db82b905ce08cc0c282168eff2e043bf8a7a9c3300bc0c28b6e9bc3031c2c3851c8367031402485cd042232a412283890bea180431a863917e210a40d98b431bab1cb4248828e9b2308445a141b384222d0c71b83c5140615ac0e68211048a16e42c381b29a2725544a988ff129e11445fac6bb13a92dbe6f0802e96871de400648878cbe398c37445cd848a108c18582ef0c020ae455e8c0b0192255c0d8871a818b02840628e450e9905b60028e871d12238c45f88d70d7a35f2062c0c50b9a1274050814b02da18ec71e8c0d0036007421785190a3e19d45c28597000e2ab401686d7110d27e672a84ca82db03142e6849d0142052c0b68c0d0766006c00e842f13f12be64078aed92562afe6d6892893f3146428f867516fa2e142cb80071cc22ab2443c1bf0cc505b606280a1029638644fc85cd0752028414b834d110e2afc263816d1a552afe2e683dd093a132c57c8abe93f3052c06280a115da375439789f895f317341d483dd093a132c038801f00d20314050814b1ca600345be8bf4818b173426f85810142390424e80c50c7606ba062c5cd09be16040508e41093a03140d7cc0d1ca903162e6819107b6173426f85810142390406280ed0b85031605085cd09be16047208abf029602842e683a907b6137c2c08e41093a01240628e7b005e137c0d782890b5a1ca466d49f9929223ac4aa895311aa27e447f45cd8142052c1c4861f076a18ec57c8b430b9a1cbc6ea4b4381420ed41ee803b01420ed41ee83b700360c2c31b8a59009206bc57282771d02334c28e851f0b0612947274af981420ed4576c3dd141117364a4895512a6247c4a085c70b9902860508d85014218e452f874c814336440504abf893a39546c48af90056374251fce63171a2afa4edc5f50e59196e7408086814318042fa814b009202845f841af8526043a050c01d003618e45ac8a5f0c6a18040d78e170c722d6457286350c0217d414b826b1caa129403a8a3f01420d9c1178203040a05644c4465789d62812147c92b1c022bb20d7c01b0c6a0f5c0d78e168367393c73a8293188d06be5728de504da129472a414b82962bf43a6874f085e29644c281e70bea2fc20a5c049051e39a40d783dd0076052a0d7c49d181a0ecc724801b1a26163c2c68b85005e3314556414b9cd201241478ea31d320e2430f814b13b623a20a5c049051e39a47518e99061212741c48b430a4634ac0a581af11c62dbc4738cd5117e235c372877f185106be1848e95112621443cb81af128a23ec44188d0835f187c0d78ddd1b6a250c47b82a9119906be0d781b3046205e40f688810e5a))) (q (q (ReplayFast.packedGroup 6 0xac44389f302d9085e04b8073085e02841db84a318fa38da0e3c073085e025c05083b70946052c02481c7140633420e3c1c7012e01cc21780a107720edc251800907ba18dc185814b19a214842a680cb021217020e3c09700e610bc05082bd076e128c31b8c7d061620e40a5852300920e2430f8cd10a421534063801f176238cc2b58461005e06b42b58ddd1b362e0c1598c0910b221bc30b817d042e086471c86f5128902860a580490ed601cc407854b012e0f6c050814b0946155c1bb8521085e0af45268009019600a4118800b0056261430085f5110e071c0f686c51b89203e1ed80a106ee128c04b814b00e610bc024880f140638ea407c073085e052c04b860107b60284251837707460af400580090bea012429080eb19a6032c00f856f005600a40848887030e071c4078d250e620d8c0f18366901f08c40f689c906111426395850f0a690f6e30085f5012e01cc2178a2d17e106e617782451bc9031624081cc812f052c024876b029601cc40781b90aa2154c24e85230712187c04b80c500120ddc1bd8521019600ac4438d9b1c41025e0a58073085e203c41c854703721544695849d00920e2430f85090ad62be404b83db0742032428880c7001a118412881b1005e0ae40c281e3042d14266958509036a25b2407c49d0bea0e9c71b80c48373052c039842f0c6a2ec471e80090c7630ec60685470aa234ac2a9849d0a4601241c4861f0a4225f471b8cd3019600ac0148e030dd6050c0dc89f316ca391c407497d8c6a18ec606849d02961484039842f187638f42a385511a561304291804912b225b47318e330d721b5c38281dd005e04241b28a09101f2ec44c58e2f1d2a28e473f45099a56142439485e11bf614d2284ce330a2225f204bc521012e14d4129871a857b18d431d83b8851f0774332422b9a7e0af20a5c22b00e6141c2b8842f0a4601241478a030a1226142a88a4d0c8a1d3c3b482c305ea077435c814b12da0dec3968235101e0ee41ee873704fe249c4948925118e19ac418480f8c3e18e43bfc9291222248c48188f1153e11c41118ad31089142611580730a460e2430f8c7100e601241478a030efe163c2c6822b0a1217d431c802f1cc6389a3bfc22b051e276c0398d2b0b1e1634024850b0a12148c3bf8e0d02951dfe29a87291c660e2430f802f035a0af41618ddd1b3624ac4928ea50e910a3e11580730a16141c024828f130a152c4d08df306f6203c5d88e350efe2934571816d82da38ba407c073051e152c4c289a106f6002c6f98551045615c421785230c0218e45d88e35125a302440781c70eb622944238a51046207b436289291c4a0014718480f80e60a3c4c2850b00921dfe1258534851f08ac039842f00920a3c3bf8df3101e0edc63e856f0016006471a81c1187a2d5a407c77f00e634ac4d083a1051e08ac2b885230712187c5d88b7d13f224ac4078a07924e30246768924934301cc2858049134127e6039850912b2198c0da80c48eff0a3c11580730a1215c429183890c3e39041bd8ce71cc62e0c6cd8ae50566227a147c0730a0e10bc02486390efe37cc4ed83b1051e2d5a4edc0730a1601241d38d2b134303144bec09712fa14d23bfc6390bea08ac03985090a0e15c421785230a8e16c42c183b1110e24b4572889f13d20a3c01d8e928457012475080730c6a10bc31d83b90a8e154469584c71c7a002c61d85070ae20e2430f8df3134238dc0e38e9d176227e40bc8005045607b44c582c30efd26860398635085e18ec1dc85471a56131c71e850712da06d474e8dc4913b090c6f241c589ba224a04bc25103620b02039c0730012128c1bb837b038a025c28c478f89be16f20e2c7530a3e19d439682ad186d025e44e807306ee0dec04b84a30016002402483890c3e1e3c0e28a031cee163c72a8b85186e006407289a113b60e840bb8a0716c637747298c711d06328c4628c2311dd281e1b28a070ed1276e73b8b8500360e2430f83b91cb21cc44ed8e049343128c73b800914060dec1d183a715c6268430f892b16261da435c892711e235fc4944b3d9c1224ec5858b451621268614889da838b1e3c44e807306ee0dec04b804916fe00b4014859713420ddc25180090712071431b85710c3e147c72a8b8d03722b9474e88e28467366c59e41c596fe0dec1bb84a3001600241d183a5005a123430f892d172215c457288a110b62ec42b5851f170a00640e28233042e05f47468ae31c292e4628f8b8d970a276c07287310b8526865bf8029005a165c1d384a313412dfe6738b578016061c64a8dc4967b21446ce4ae59762302a471cddd1142227c42889e915ca251c471894495cb2fac5bf88ce91c7250c4668a5f11ed22763a6807306ee0dec04b878f113a18ec31a85710946002c00480490712187c4718b3d0772006c00e83d715ca2e140bb8e771bca27e259ec04900e6002400584a306ee0dec04b889d0f1e238c31a85710712187c59e84e716ee3a844f989f8967b01cc251837706f6025c3c786351c45262e474898b000927e60dc872f125636e445081b291c718ec31a89f90772006c5728b851cee00ec398827704ea3a046f881868eff23943bf88e293f327e4398851f13b719ec5c2489d80e60ddc1bd85870b0600bc731878f06ee128c2c3863b0c6a276c44e851e93b718d44d0c4df1c45) (ReplayFast.packedGroup 6 0x278e504828d044213ac3f5c4a509461fac658486391ba18ec343863510c6240c2e389e3122222cc463823705a228761428a9a93c70a4431d8013026613ac05480ab0b7a02042a6807893570e5c1348267009e056c50e4863852e088460e8657094a128c3f5cc43097b051c00642178e5e041451a88dd000a18ec3f588dd0c3e085c48189230e5e23c41658317097a244210bc105052e18d431d803b048608842778727094a128c55583c510c6101c36b82170e0e1182431c2431ada393a110c28d04411fae31a892484432dec1218e9d0e5a318c2ef8e64820b24ac6e9892d124e18d4492872f0ce61b2446e810519e223c2082c61f0c6a374c08289250fd62372065cbc70442153c28e865b0196044c4f947eb8e5e001414b830b8d92090c1858859113e2a0462e817d06260daa3c7c911120624941cb89270ce608cc4498b490e7d041631a81051ba624ac4928927176219cc478892d11ba1dd46784437872e36d2082cdd30c6a18ec30f8105021224b4481892b124e244449287750ce60e5c5c08233109a218c4e189ab15020fb4148817d04f609d43958d18821312742a389e309be1e3c08484ca820b374c31d8bb10b3618d430f84f106262f146b6802b086e33ac35c892d11ba240c4958927122224943398397170208cc42687eb1142270c3b18beb150220f40be8105145e231c32b89c91a2a021a5e2c6350c76151c4f18ded02262f12675cdd30c6a18ec30f848103222ec4481892b124e24444928673072e08cc43189270ce61dd43f883bb19d611823bac7751259243e48486c9121d36c66d889489c7712742a88b208d531aa42aa874c9a33146468c85208e8b0b2c54b8b2b0e8938e6355816f0c1538c647788c1154222b2717c459081938b649d812b117530de2a5876712da38bc2528a8d0ed630dc7168cc29c5f152c5904e2d88b21472046c93d123623ec468808d1179389e492892918c2388e35d89289c4300ac0048403019614825b1c1e701d2007a4b6c02b00521b9a440c5d90e5a2204643814b16c5076e0ed896c9c3f39c44634b638812321c5b18cd69c3705c40064b878b9e2e1a70cc2151af1224620388909be325ec0ee830c99ab1cfc3a18cd50cfa0b2c47d4cf3803610cc5474b8f867e2dbe00683b7894a0eda0dfc5d9042d050e2ec86d50d1a2e3c6f886611ca233cc0a18b6f037d04260848dd09bdb29ac53981131ba12f1670f8dec937f2d3c10b44bd8b8e14e43a1889310a20e644468787104e13541cb89bf186612d425e86890e46125415282a301a605045e24e159222248c68e892a9c1b0cec4bb41c78a16071a6e9c9db1ba538261a087689ba71d9c3b586dd1af12a4e6e98e831526396c339844911de347447a4e05867a2e640064e039c561d026f8ca350b1a122a5c7c01b003a2e3a6f5c6610e520b021f0c01907c12e3e5c7801e90ff128c43f4de392562d2447889f111b92e3e2008b8e9bab154424e87510e9a0bcc3628431084e36e672a8a72974b2e941e047ff8ffe31726d3c9650aae36764c18750976706d44be4b3597662cd20eacc4503a93266036858090c303044308c989a0f341c6254d9181da03bc1344be19236038c48e4bc58f122f845e2876e99471a44668417782ee05340a48ca286eb09441ba4d7184a20afa669c70719a6286a106c20d05752a3e28c8a8f0a39359e0d682b89ab715445348c910e9a286c57b80e91aab362453942ff8d4e0bfc3aa4d359532094c3964d2f893a1322692c8dd046e231a67fc8e1046e232a638cd3f1a5d0b4e1698c708d0f121c34344ad895a0fda169c68905a61d0266bc00b0bbe359a43ac5df081221d207ec0c1046203f4669c0ef0b7d334620087789947326420086649933091467f801e8a1b1c9c2868e3288eb208423a4c938a6a28b25ccc5e104a22e62640c7791666100469f43b784a60eda63fc79701b911d64ad8475024616aa0e9cd2b03a531f6362875298e314fc1124c6f903e11d2343c69100921a1a43fc5df10fd2fae0c086d319311a1e34884010a9210d21ccc3990d0e17a2185cb910e560c2a5c8c84f13d2324a5c6c109170b039409a43db82d231fa185c78b13d22bc41ed89aa853f227c14f830a97072a044a54b7f803a356a034c06914e518465bf8173130a18425bfc1e70d2a17640b886c5080234425b2c02b0b0e2bfa5b1c52101d61ef24eac2cb13a92d5e121860b04d6176c2ee8cda83fb17fc0fe4b1380d609ba21ec43d088e21c442d86e285632124589818505610f8624e83e0959f2624567800c87c301c41f04b13829e212257cc2d1046e0a8a256c81709592b4e2fe8048957b34fc51d40fd81fa14743958655057d28ee1258d70945b34ac53549f9870e00324edc58d1335268617a89849317275c62e892692fb094c6404839995205cc4c2445d894610241c3865f08ba221a407ca3b0eb90f8669584ce8143091406480a113210f76251851b0a3203041ff801e87b7148c1f68518876f03244c8853505761484695823101ee10942b7430b93d22d12159c5bf07c216f2118c5491c59085e20386d70cbd071e29a8d2a82db100c017414b803a335a050c521084a0bbc04bcabd057e08340e04073894600bc06385208093052c024876b038e29340a5809700e610bc05083b709460af418585210a96155c0048c7d00922ec410b8cd30196)) (q (ReplayFast.packedGroup 6 0x2f1452e45cb850a172a012c1cf004a0a92448cc7f148e24ac46c828d124a01a439c8cdd11222454470893d11ea19f4224889310a22b8452e489180d21ce466e8b3f09da2242608c521029610946908c110add2cfe66e8b3f0a723354449885111b224a4372815b19612cfe66e88db11de246c165867d0e8222643c28e7291b3337459f892311b20a4c47888c70a720b6c3a18893104e3084455823718e5236646c8916967f2cfc4914d198b8e249259fccdd00d224446928925118e224459f8c7299bb374c63f4cd393b633ea5f0cbe1122d3016141805b180a03725b1c07504d209ac1eb8b6280eb00fc0738074896308dc74a8e2b19ba224c42887970bde12c412f4997846a1c8c4cb826898e731cc4784c7f80d22fb639a8bb1051a370a590c5c7072e192229bc4330a6d288e0348734933b1894492453788561c5a159c9d100d301a457e8069056614dc31a899d0a96288a4cec6a918021dac3b38b210e9a128c34a89ed1c5e330c074899c944714dc31a82b300d230045678a5115a61dac1898767130a1d2c0f38bed18aa182c66189890e52116468c8c630526167646388dd1222248c478859d116514de03482b318fe14dc2a58a8d0e9a07ac6698a8f060e30dc07487670e9a194428e453785661d9c35c8c7f1aca14dc31e8bb70cde1dac1898a231a3f249446388f11afa249a556caad1a3d298e4668b271181288e6df891a8a6f359431e82b300d21dac3b38a4d14c614dc4e38335198611642298a23130a1d2c0f28daf0e620a6c00883e314b2128c7104daf8e6e0da427681369acb0acc6a0c76b133633ea052c737014a13ba68fc009094a38bc2904c7f80d20acc5558d070ece1dac661845914462cc46a98c1f851a32c2511c76b0e9a2c945114b318aaa261436281e90e9d0ace03482b31662152c54686a90e9a1a544f68b5781d203bc57f851d089a16fa598c06905661ac65d886b11b852b3e60086a90d891ac6569828d020a1294251800d048605c465c8d5d16ae01ac4f642b380d22b3c598854b151a1d3466981eb151e2c5c18386b101d203bc28e85bf080e0acc2464a8f951a152c29b882b134610b460f8a8e983b0c5c2ce4b7f8dda29344e386691b36302431646498c9212d2598cbb1159e370a588c54b151a1d343628427085a307c6794a239b922a3a020caab149a0a5c29b82fd144626146a981e91a3e01041334acf959e01a4555863d1a2a2cc455580cb16220a3430f8b7f1556354a5bfc8dd1962056c5d888f116fe25247258939117236bc5664b7f882e0c5c5bf893b16c319ac5b04417929e19ac593841713792dfe18b8acd1146229c5688785152e352c33588ba966301a455589289623090c1468a4d144610cc62b81e913092b3e68380689557362c4c28d48820b0a341b58ae28083010403a4069820a2aac034892b148e1d9c35c861f125219bc5678aef91e235fc4934ad7966231fa567c8bf119e35944604aab820a01a470b49d58d721d9a4e2c92b124a187c4e2867d13aa3a0c46b88bf09ba224c61449d5918e08dc65f49c591ce2c4446888fb02d20a044e248d992363a7c46d483d8056397a40ccaef11991ade21986b68be71e2c5c345958bba165214fc9251bee24b210bc96d0ed9042627187368197302435d894e80d3085c24e828d0486042456983e106d62dfc695801f00d2132427380cb061a099c0b88c63001a0ffc32d40cb893a090c1468b7f1a561324273806907c2007c14f81710c16109c065429f84860a3414f436b8bee17cc5ab410984860a3410b849d020a0424396866f0d5a2a6402483e11032178c0a9814d13920dac6d9834300de021a40cc2430e5a38841c28cfb1a3227ca337c76b0ece0fde66486df1af10a7e6318087048600a4197818706d5042614f861f021224aa18fc49d0a8e137c2644109924a0424496429f893a088210bc92b053e085c31c81050c3e0a341218a47063e0fdc4dc8cb11972262456b43f79252249c35d866d07ee23644ea88ec87ef19b44888c771556238218fc24315a6176460e429f92562b3c10b8639020a187c278892d12062ec46a08929181238442cd88dd1222249c2e7831f1142227c451829f10b61e2c5688497092a1b8c6098b870cde1ddc1df881907ed0c7e3ad875d183610f418f883c9a8336f44948927120619b46048b4919d611c44914d1b848e32e2567ccf1042d11762ec860b08ba05c45674cf18bb22b4c1468243183b2b8c0fe84a50946386c30549b19cca221210bc92b042e041460e86ad009226c467889249a2b13a450449b194061d9c4b68cc31362114c31e8d5309d23502678c1051252038c4964ceb9a361cfa63fc9d511dd30764f1821696f713a4502430b9bb60d1210bc92b11ba041410b892d0616377430f8a4716eb24a449388f11c462752555c8f516ea2752448c9291246240c488867d18650c2e46e830b1249218e3b5876706660cd44b9430b820a085c496861f051a08845238727048624a46f188f10cfa224c4ea88510d721b943b6815b19f6099c1eb8890842f04145764109851a038c185894a820b041451a892d125623740828217021212743978a350c6a088400242178c6a2494082821710c62aac46e863b12061cbc5bd8e2b0b8e2f1647888c7050208dc54d4b8189d62ed25bdc8c511de220c140831718fd2aae31a8105042e) (ReplayFast.packedGroup 6 0x30ba12fc2d1046e00bc459825f143a240a12fc4e908762b0c3348764828308dc5d8859b09e2009449688f11256338c18b82c50a82150c44588a1113e1e5c3ce89e90fd2125c24a84af039e0a8c12f878d02821dda3b2c27f106110ee31d84891489009611b88ef123e24741628ce3062e3394445841f113e27a43f48024827f085c09f843b11b916766188660887710ec38c8255000910ee2e7858d0b1e10ec49385f3005d10ee2c7858d0b9e171c2e2843b124a249c01786950dc2376c3b4443b887624442b88255127a1c8456d892a887724442c7858d0b3a173c2e387210b8a10ec01786dd1af6081c49286350b461c54584870e8b3b17142588d9b0daa324434787650ed110ee017892b124e10ec47b88b916a224e221dcb691af5050e44f888a827f085c2b88255028616744e28bb111ba24b4488892312521b043ad8b351142227c4518497092a214442d89e915a2387c4958a51149a249452b866916fe2c3440e86f3027e10ec5d249c58b1a163c1488331007600bc3b48c75041209d413d8367049e02745bb45f3866633122cec5f30b3a2ec22f9c5f311b91dfe14d862d89da2b0a2f9c255000a16762c6858f005e0ab61998d7a8287085c2b8825502861c745d8858d0b1e2374488892311e200bc16283411af624a431682930b5a262449e859d0ed22edc5d78cc918021ae463a89030c3e249c3bf827508e2088c29182ad0df61d3428f886f0cd20fb42f9493d8526248c49489111692378c44b8847153e240c27685a3138a1ce2316c92311e230dc488414391ba09540028217127a244411b85710b1a163c0a18929124623c401782c50b3a168c4818a5508e2088c14083410ed21ae43bf86fb10e21e5c3ce84af04b516760178923124a33245db892712061aec3164143842e050c2c7858d127a244411b892b0b3a3004161892311e230de459812b050614b43ee87f91909167612a89290b3a00bc18987690d721b8468f4c058d7624625e2c4ef0e6d24f649e88dc96d31a346ed493d84aa001410b8143127a12c4495493d842e244412a893d03aa23c4492896192060b145e2493d8b1e16344788237058a248c01788b316d21b74559460f83c61c4a258c6350c1e1cca0eac63b166d050e46e81430e7a15c44888c0503aa24a45a48e711246225c4238a9f0957168c48141d58e7a0954478893d1252125c5a48e711246249452b88970cfa12c46fe88470956075249ec2370d861e6c49e8939111a2582549c02f049a33ec736872c828723742b88143137b1cf45a4892d19c623c20a1ca930b1e24446028143137a39c2602c23715b731cc49141438b46050a549ca930c6a08dc4888923175e31ca549c73d152626f6449879711e21a0644189248a770a0412d405d80ba14ec25b416b8d0205ac4de45f58eae3012067c007019d0dae2fa836a8e97046c56d42fb8e962d0214ac2fb05292fae3978bea8a07124c28140cb8dda032a608c24f1ae529966c28a64911f362c58c8d48870f1ca444741bf8bb60e1a0a1c1bf02852186430801e980b2ec46a64b6985062da2282c72f0a092b963ab8ae481fb006407e40cf9a6e033a5a9c5e51b6907ee26f81fa90bb1cbc42e4097848a025a56dc02916a52b063978ada8e971d2c5604bed803a34a214ac019052914ce122853297d718945f54b85823636da5b1c4a31d15172e26c85ca954f08dc55344e189c232625aec6e11c092d5e2c589fc94ef124c53b4b238bba38e2588c5511a5d2bfe1238d5c855b0ab473e4a8f86ee30e23f2c1eb18a5060e4b7878912b6060c3b746c3846e14e43f28ac68cdf1a545914123824616a20c1c6c30306185a0dfc68d037d085e034821715fe2a3c33789c70a962c44546874d162e259407480ef0e6614742df84e9080e1232337c66f042e341c547466f8cde3712308c5d90d2a18443034a8f8cde085c0348bed0a962c44546874d03d62a3c58b8b57060d18b6335862c95ff19bc10b8aff19222aac2a58dc495ff085c5298aab16ba152c546874d162e286c07780e90b7e120457f460f98021a7c307874d0bb626140f381e31606365c38b4b5d8cde2ec410b8aab1b852cde276873295c31c5c5ae848a8cdf01a439a828d0cde085c3b58069175e291c6e98313186e1672307c6a90d3e183a1c3c605166e0e1a159c17118b1085e15982168a0b1b24282889f0eb9085e49580691446085a448c22318ce2b3210bc21700d222445d88ae1167f13ac6464891842e01a4448873309d2280c3b382150686295435c8929118e00bc36f8aee967b16fc5c2851c9123085c034889117622ebc570c91111ba23c4463892d11b222ca3ddc5d90d1a18143038b590f75236618b88d89123334c5014217925601a410b8733175e13ba440ce631862199210bc069042e220427682990e71220610b828d04861fac5b18c110a35085e46e82170e372ec4002424985322ff210bc8dd1a82224403482491222168c38d8727092219bc0348da10712182430281e90d66109c2198cf31b92085a38dc8811c562cf44498797118e38ac11b8ae111650926146824317fa32e45b187eb049215be2ec8ae28493146c290814b084a15bc69086b301ea09a439482490e361812570c52d11e12246448892a94470a3439a48d9859608dc602489194460a4446e892500d21ccc2e38a23051a38ac44889110b36))))) (q (q (q (ReplayFast.packedGroup 6 0xad618c813c82ef05dc24285df0add05de15a8aab0bc205da2b7c00d094a15ba3fccc1710d51fc647b8947128618a45fa46d9848a0bcc3a78751164a261459881df12fa3792358c9d70d4330243ae467f848a17840de867f1b2a1b5c01780c7057e328c177467f8db206ec6ca456f85e615bc5d9800c8adf2614654869b10c105de0de8007048a0bcc63582bf018225946f28d3302ed1216122845b8f7212c40064423848a0bbc62d826902e601d404b43a588460e942178dfe814318d40208245051a0acc39c8ae90e4e176c2b784ef0cfe05cc2fd801118c627840fb809701420bbc22d848507c919fe62d86a107562c0a2b7c635051a0acc57482450d62318a2aac2990aa90fee2ec86970802398c4438a3f1c6a0fec29080c91685155612282ef18b609a40b9806b003d0c66146856f0fd633c451e42b58bb21a5441c825f8c160124303413d8082155448888f1118e04f433f892b06760ad424a8927124624a46f48a5f0b46224c6eb88b2827b244446388f1124615540208bb1125a1fc45a4892b15b2224c4138c21116604f435c87750d8224a431a825f0d1a2ca44ac85a3076104f6495891112462d2456c8893104e3084459888d13ae1d6c3ae85710af615e41898319076e256c3c785a31786240c0fb8e370922128c25a800d071604f43b947f18aaa19fc02047cd8c4e2eea3c7ce010b46367a2d6c2b5133e163466342b5856a03fc2d6802e8ecb07dc71b41c18a6a070239dc2db17991ade12582748d6302040fb425f8c6a097a354c58f067e1daa2cfc2db06a21fe43fe89e915a230a42cf86f88cff30042bec6a91301049e09385a888cf119c3cf45558afa01043118da70aaa19fa344ca990f7119fe49489271c46347a311c74d13421d3a2bec8c7125615f44924611933e16b401782b5856a094c0648b5a8b5b031c2e685ac8afb1554494867d0afa224c6cc45ad8052163c0398b8e8afb19f4428879e80e7102403942b58dc206ec5ae85df0812199a0a5c58d01fe101c36f89af131237e4290814b0d6e0ad433145578b9a00322aac0410afa31342aa85571302286c3a745a18496333413e459d830e09f22bec8c7125624445a4892311e2249456c85c7112621444138c2111660a4c3168e0112060e5c3118c3314fe17b4344896a8a871d7c3ad83130d722e62258c5df191512b620481bd0019125658389db19ea2c1c6ef876a88bb2f8448f4449852e00ec1218d6d04ea16d45c5802e873b2374463839d159e125410b85851762160c2b8849717f2227c4f4828d077e23c44958929059611245a28669124e11742ec8b59110d125e31a8a22892b085c2c2892c877f13a443d439d918e085c2c28571077e2aac2a5874d189619a44968c0911e224941ce8928877f085c2c28bb10ae224b4478892b124a339433989e3124d0dc637d867f08e50a5672e88f684bf17643e64041804a097c463804106e20a544958243042e2df40208bb11be60a5c2b88911125a248c4948b491bee1b04492875b113e27a464e8743159619a4161892704ce17642ce429586e2010410b84950b2e062c4e8803b0c3e18ec2778295077e1e3c4954495842e046c08c89f28877209c25b43bf84421c9c4df4371842e16342c783708083294402043718662325409f802e860f08d4670425f91ba097c2e785c7004a0dc44638307124a1ac43088926860f085c38c830686e3231c10b858f0b1a1714146824315c61ee42518cf91c9d097e46e82170ae20094488825f06e237cc5d88b15118e24b44788929192a222c360817d1142216c30b861f14450dc612f8371118e2b3c6838243051a354c65887eb16621cb474e875115322c3a1b8c92b042e15c412f858d0b1e231c49188f1169200bc4948de3051a0b2c1a085ad112e22644c488470f0a2a7c3148223120621ac45985a3124a088433e8b7486bb15bc11042cf93ba27a44008ac9132d097e10b825f059e2ec4183c571137a24aa167caab118d097e10b858f0b1a00bc119c3411af505060be8c94827f084c3b44025842e04fc0a088dd0b0a160c2c380250b8e173c496825f04662ec4011423384aa08ca12fcbb104aa125401140258b0a160c2b88255004a152c546874d058607ac58b830701de0d745d885c70b9e0b3c12f854286bb12c46488d9a84bf097c24b8022859f36a434a891684bf252434a894e804b16145d882550b8e173c012825f0467249431a87bb124d009627885710b3616145d880250b06161c12f84e90b9e171c31d873b04660b3c1ae86690d1a253467288f886bb10ec01742cf8b8e251c47b88d9111108ce0178949129e1a3421d414191ba085c09f8585176215c427882370282152c3a687510cd208cc52889c714a620ac207842d12220d7449689031252249452b8775124e29d41cb87f1109a0b3c1b883bf13ae217c3b184ad1c4d0d7627485c306ba1cda119cbb10466097a2a1c48d0b8613ac11b892d11e224a445986c10a5a279c53642338a961d4412a874d03d60c1c0778669176212c43478911092e24b44788903124a1dd418b83970c461d8c11988a0892f13a42be4141842e04fc0a0892a892b01e431d80a88283161c2c185850ae20504244cbb104bf008c496414184aa0504488807904be062c49240a989d2122400885a080f304cc14d84eb0efe004c05580a9010200bc03c8229065a) (q (ReplayFast.packedGroup 6 0x12c46ec814b15ce17846ff4105836e010404d85870b060a543b2816d0422288c5ac810482db010404d85830b0e05bc0db816d0ae22ec44968c0b125623c444f89e9118e257c334822b04961cb40ba85db0e621d94108840d0842006c087422b84561cd214acc471bb22d8a0bac0410136092c2c186110e5a176c0ba840d04221d920bac01d02ea0e94306422b95a608ac39384a3094a310c25e860a8457092c308872d18c6176c4f0802f0a3e0cdc10681cd881a14d435841b7970201020b7c57d0ea105b62ec814b8082026c2c1824b1c6e1ee425885130aad026e020862301360a7a080c1e912f2181204dc14b0082188c04d852302de0c4c5d8892b125a3024080816c82df01041ff809a82db384c39f409b82da0c940b6814b0ad6264412582910eca026c35b89f7094600340a78d9282970104311829f008205b40b781b7080e052c36c872b18e20ca4193802e836f321c4c88b43056a14720b7c14b0bb2153411887bd036a34cc7198511045505b6020862302de24ac3668bb1052a15ac6ee892d02da128c252800d036e0c4c21183fc836f12940db85170a1e07320dbc24b058206dc0a785a1192e1ada0e6c4a3078a12943938c090496147406087f1039a118c23c801f03620ae416181e71bea0dd4449889502fa216c5688a550de62e0a0b6c2950082188c0b7892d1812377449586cd176238dc2868313066e0ff43ae828d113e27a46fa873f0586148c5b9851902da178a286ce37052a05bc69a80410c4624b4125892b0a1a00340ab8153058209f437486b68a1b30246ee83850a32148c494873f112a2b444788a55152d0a5612580410c4605bc4958bb1096206e439384a5001a06f428683131bb2101c5a186670cd21ae449684230eba228444f885113d220644af82948a1b129400680410b9a2ccc060851716860204211c28d0fd618f459f41b9849612c42bc800d01920edc71f852082df01040dc82310a92092c21187270946143c4c481b102de0afc3f28bf088471acc18980410372152429186230a1a2ec430884230aaa1a844964555913e27a4478892b15b2231a211c28d0aaa108a359c04103720ffe1188623076e14243b241b98a1a0ffc3fa80410c462644189898909460f1439587270ad62ec46ec81b90182145c15581cd08f20ec400f816f03d222745f8861f0cd20ff447f8d1312aa0b6c46a43fd98121d7444f89e911e224ac4af88c683732644311851d16b211341fe86b3003206c40b782bf17e206e404046b3803e1acc30585bf029203bc15f47f587fe14342b586cd0137128c1e2872b1322010404d80c10a2e261c3f881cd08f2007c1d881b102de0ae40f58c548fe31cac7278e750dd30a4c4f0409b8e562644020851d058226240db814f005e168435b844d010e026c2df43ff8c22146c060851913221b34020800d08060ffc24685bf026a1b8e27585b88a1b010431185d90dc6153411887bd0a1a38cc699861108122dba371c991190e1b6437180c10a2e1ef45a146e3990e264428e84070aaf37642ab46d9990e2644308800c83d318240f486048d9b010431184ac8cb701cc06383b70aad01ce014802b00e512b6063802904960ce42d082c10a6a0edc15d808304620f7432d800d095a053c5b28c950d63006c18846238a962a343118cbd05ee260421689a30b7e16e46f084eb02691aa66ee87f1128919fe442872d15323582196c229065a2cba051c253019200bc026820d01e6028a308c5dd196d083610682be8b5b1c5c3868209045915e612886cc8adf238448a88f5116e232c162852c892b272450589f2890b03d403d44178a42337c28d432b929a234c47e8d7d12a10ac647f894912a6253c06586211afa105c46a815b183d07960a9827c82f70f9c1bd8cc082ef2a74371413d837a0ac43bc86610d6e101c10a86e8814307a40bd408183d60c42020c04101420204195876b0d521da42c68c7502ed020649180a103ca294c495813d124a244404089270ce630cc1fd8902810302040f2c13d124a24b405080411bee293465e898503ca1fd209ec0a114a22d24020818b027907e65e78742827b248c4968a5112562ec41a3829d125204f449385cf0cda2b2c44a888d10ca275c5cb8a910bea07e42bd857906410fee31d89d081030104050824b064a31c43488cd1052209dc4e8803b096218ec006808109dd0bee17d8cbc82ef0a4465a414b829605da15ac0c10f7905de4c483fa82971a5c668413d8bb20c94125829109621ee413a800d02a2320417587bc8143010409e88f1014212544948177124a052c49386d91bba388c70a889515a22c9a0a5c4951a0e052c30841778082028409e8acf0b5a249c4958911124623c45a485e5048a13c44948de90cda31dc5658249112a225c4598d9f10ca211c0958b870b520fb42b88443136a36ac24885950e5a14842ed8dfa8143248c4888041027a09145d8892d02ee249c3ba85cf056a2d2449580a1124a37dc68e867319da22544468c330ae221944eb89030c9a1d740cf8313076e0b04063828d13e618b404340a192220ad40bb813d014224ac6f4845b8c72288a15ac177124e1dd44968bb1008204f45558acf1252249452b866b05e6173c122828d04ce056c2f5884d10be1ac44d68313033e31aa0bbc92d027a01040bb82b5124a37dc020867f048a116c18cc7270441) (ReplayFast.packedGroup 6 0x2a9c3548d2b10a2013c5a9838914e507361d38bd70e622bea0e0cd2b14e506e601486b9042a31d410780790e5230fa0d8c49d0aa237543a885a51882133a03cc0790f722a640db817b15fa3254495892914aa2bbc463417b82f61634523417b83621ca40bd802f06661da463a8ce0836f18e44e641b1836212746e541b18f7205ec24e81b10b1a0034201880519b106c65d3817b148e0cc4148876916ee39e20d6c33105222eaa0bdc58f13f905de46b88e711ca23a46bf88be82df3584442414b922a39cc48d413d8856123a099c9a3042103f601480fc821b2aec3ad40fd92fe032e0e082c08193006c5b340a983620afa04dc397120501ee6ee8d9b0e922bac354404d853226e2012c041004a161410b833b1405009602080250082013404d807b0efe18ec054858314ce1bc203dc04101360134274807b06520c9c017858308fa343203dc09b05f601ea04dc041009a13a44ff809a818b04342e040a18c522a5a04dc09b00823454026409b81360c4c020804d17620ce419b81b7018a032c01785830142032415840a186720cdc017824b062612c40dc840701fa1c9c252898904e22d0c0de80a102b1032e020804d036e0314274801101360cdc19c8313176218e41df82710266052c0b7895311fe235422880cb027905be00886a1113e27a4709873f0a4600bc2c1847d07d216ec22a8b8d0a39052e4aa8951129a00bc23e862907d20eec0bb41338496176451884b10f7204cc377413d8c523062099c5d9005e003420381bd02b2180c3bc40c99bba302406480a281fb06e42038727131226bc09e86b90cd2028c064895311fe252423388d481931d7444f88a313d22b443a08def1cba0b6c53188d08147251c4a888fd08ce234a03dc07b053d026e03d8041009a2ec404d80291702004406280c9056230240518689010d028e0648ddd005200b402084e904962d8c13e8e3702fa082c1e482b902f60b0c30f80a30d510326014802d049606ec25882c101921fc42bc800c818b13a42a5875105ee2604241810e81470e1c195409b89d2092c5c080a3013600bc2c1847d076e021c2d0827d01822e340c38151062216ec0a985091c6d028e67386228137161c256407b809a299c020407984a6289a026c041004a010404d804d048a0b9c14b8269064a0b9c4b18363026601d2026c09b064a01340208c510136028c016802900f20a4403d89f7076e021a051c0410136092c1488b8113ee09d44f08ccc8137026c07e80c50082028c1078215042606b2051c0c5066e028a082c75f14721d02051c0a3018a00b41e3804d0082026c08285b30e66187c0b7809b0ae20314014802d0082092c5c0814b1a6a2ddc13e817d02da24b2082c0a3018a00b41e3804d0082314404d81d902de00a40168c5104962e040a58d3516ee09f4105820505720b04082871282df06ec34381cd057a37ac064816e83b31c543868203044e07343ac86b50102109c21882b912fa1ca4395825113f107363488b4f077203046c7816e835b092c5c0817584fa05364f082c08147031419b814d0c3e031401683c7009a0104628809b076e028c31b816f009a0104628809b076e0314014802d04962e04495808716c609f471b820b030a178c1c282b90a320b0c29189030e86224c4888851086e2492051c029014608c40d682270e261f941da414d818a01340a6804082df2e6443f800c829b00a4628824b17020cdc1db808704fa082c10282b905821c3c082c0c10101031604d80c501fb09140208b8113c60a343f58cb11c6e053433f40c580820134628809b19ce05d406286ff0e0a1c0c35c810506262ec41258b81095a24ac01784590dae2cf429185490a9a08c45568135010e1704398827918c6051c0a781ed058608aa062c041009a026c673804118a2092c5c084ad005e120407e8713045a078c00c81d9018903f62408c51095a2e0412580fd0eb2073404080c5826a0afc2df85110a1e031471b838107890416020804d18a2339c0ba83b702de1c0c08280a3046214241258b811c6e021c13e8153030d05be020804d19ce05ba051c6e3014507365a689a5001600bc1e280c481fb03f45a7416f808231441db824b170212b40b7802f010e120413e80a30e26061c3f2815082eb288c026804118a205d44958bb1095a0734189802f090235ac35c8459167a148c0f0822b993e24b20f0c8f105b6231a0e6c4ad04960edc043827d0b42061c01780c102a21204040831103c61c5a0bacb3f008105be11681d903c60ae2082c02b0cb61baa051c5bf171a04d428d80ef168d026e0268635008231445c08a230e661cd43dd809b0b06161c2d8802f066e052c3b2810515be028a0a5cc4716c504161258e370eca176c06481cd0421026e020804d170218d462884ad013600b42408d6b08b22cf42a4854d04621a8c38b81e1160626cc1bd83b0813701040268c51095a2e0440d83b70eca021c5b1404d80820134012c025042e0e742c185870892231a026c041009a026c2c1858700f700ec19282910b6a0d9c35b8205005d013602081050a960a7c02081050462026c2a6850b0a0e16c41258bb514121cdc29a807b04e601343b24105820a24b4576814b013601043a8874d17022604213821116ee15c4496824b0082161c2c182950a3e0aac13e817d14aa05b656089268297092c020809b0b06))) (q (q (ReplayFast.packedGroup 6 0x312c199883484af0e4412b43b18c660ec2309c5251241142617e89cb0a121d3a306c8a50a4a108a2ffc4a70b29175e08d83b68bab1d345e5874e8ba31744181830513da17520fac06b03e9175658c874c83eb0a2c1344097812e1a5462589cf0c8a03dc0fa45d18e9e1d443558b1880cb019400643298d560ca212ec58904b917063198bd08b0f1dac2c387688b73117c1db433d97020a34511833d1a2a32c42ff863c882f105c13345278bb21a34293441d81da106e1b18369040e08ba07ac0f5052e2dc212bc5d90d2a273c3a680f7003e079c12b8bf087632f4444d8acc87231a6c3a689a3085e106a16bc639076109762c5802e82ef138c0bb41d1850205a431285c7109e1f743cf85ed05ae097420e83910e461c740e845b58e4e198422c8664884f19843338427081516ce16d8c888b4b0cdc5d445979302158c6264593805600b41a244559086210441389e908aa32ec5f2458f901a22ca16cc8b905b223da2c6cb250e9d161e22f896d076d161643985a68a0711c4281458394e224922a9c553004915f626f857d09961efc72b43a5904e380449183a5122107de6808137942e2f4a04cc243051a318c0148117030e325201ec2b3048636cc6318099007a399464181f7074e182202ccd91026d014e24984d917a612d41c9805900a6301a2c0c1bd1ae115f668b8d628ad7181c302817313e915864a489390aea24c205dc0bb0a3d157e45989031222172c49245579256022c45988c715b2305c39d45558c5e24e209ac1350b711536294871f13d21fb439f864109f9152e6958db88a93156c3a845338eb607fc3af452b88e214a46754377805e1624663418f82d2156c1bb84c9009e0e240c7451984c227b42b082f70ea1145e4f78e308903198c4bd8713070a120420542c7980a246a0a4c2f30ea20b1c0a484338aa20092163c2f30e9e1d442198097048a001c1638be9003e14cc01f8bec858f006407a8c2a82930bcc3a787510866025c1228c2d03be2c6c00f82c701ea0524615450b848a0bcc2854513953e240a288c5251221143e4128a9e8a1b1cbc562450b9a8631aa04bc24505e61d3c3a889cf13da1aac0758da302e2025a284c9ed0bfe2c4a283c67d1675140e09584db0b5d12f62ba888a895b1c8411c823b0eee25743cc86d30c2d128e35d80a088371a542ec87ca87ff09844c1841a87fb08dc6a243778ab6132a0a0c313028104d60788134851f0fcc365864a84af1f9407b85df0c1610bc1bb828f003d00d624f83a7099e1f94305400393d227742498be50e7e12d40eb80df083a1e243bd80170f4e201c43484a30006017c12b83fd07fe2002001c003006a277c1cd44a393ba124c25a841d0fda0e5c1c5868b07fa017c01a80331002190428143fd93ba12d420e8bc307fa1dba1e9c0030066140c0c4844307f1066e111862708e2003c09585af108621143e3881115a2066c1e986130f99123e569831e8907137c2c042c9803215b214ac2c9052905be442803d02dd022e491808b125511e6277873288ef24b403c845088ab2f4c25c890d072e251a228cd81122111261cb8770886f240c1cb8d8288630c4c3af842d914a108e42384219166248c55188f084a300b411641398a6a333c15d40ab8ab60782054c2510151029e27380ab014e1344078813888371d4434e8b18882f05cc00f43ef82d218bc33e83ee824f14ac0934403825a24dc49f852512390b6646689311272124c292880c84c31d3c3a682f5163107463ee880103a2098411d876f05b21e221ffc8570baa1a2a1fec1d104721a2c2eb8800878714946c143b982320eda1d8c01f13da28921cfc39f005e0f0c1d843b78b2601e42cb43b5886615a21d2cd81074a12da1d8c47707c90e960968525126d086e10d8315069d0e763a6842d0b850e1e229845f0b810e060b88375893e20ca1b0c29717290d36038829909ce1df4055434b85fa1d3a19ec74f0e9a0cce2af86c4865709141348c5b00e234120d5c2db04462e741a5415580f2199c0aa81ab1a1600b40148b9283eb17643de860b02e605c40fa8d1083b7076c66b430f861e246a194c1730c0d06e637081b8864f0cec3b5430f95ae2472163cda31bc90af60638416856b06d433142b1933635e20f6c243010607b214ac2c712dd09c61b083671a7e0d340f580ef061d098e4b088c680f301e40124253927624e45de88ca830b0d040c2824d04f908ae33e88d0844f251449c88b91bce21ac47b411392da044c3b64217867a359a108c41b082a169a104c5d903d107b6145827683c317443a841d99c9a23820bac88313b22ef20abc15702a605d20e6c9e104f906e61a0876c82f721443724179972224920bbc5d90fa103fe33e892880f301e466481770ed603fc67a417799920d0c4c689730ecd01e603c858d0ed60cec03c858d1c7605ec4ed849d0ece116428c8521015a148c3b586b9062601a4511873309c629540bb892b118e1c94517407980f205e43738cf50ecd05e603c8d791d4501e61198078809317e402440799c122f1c03c40a38b4a2c4203cc20f005231d410a86b9093a01e40d881b90e5a028c27181b70e661cdc356804915f6098c26640a3893a06e4396817b00521ae410a8c750412083c03c81b10ed62ddc1258a9313e609ec006830904fe29540bb81cd1bba1ab405181791c06231c71581ed1126) (ReplayFast.packedGroup 6 0xd6e3de80c10d2e0bbc2c08245131228c21abc72904f2054c6314207840e357a1aac5bd0b861624246435380de13921a5ccb506761dac3b4858b0b1231d219ac4ff09fa034c1b68968865f0c145b8431d88ae26ba183c4e70e6d0bee50f825881bb037416d87de85e7127469584c9099636241d48956856301bc41742ad97e6250214ac02502662bf213dc031125106c603c892c826710cc01280a30ea2139c4c08133036107ee69e8b1b0d56313a022c24b06760c9c3b4845f12da1b9c693820f071e0b0417b8045019904de096813715b107b646788c111a2232414a88cc826b0e1c229813483cf072445682811151072614282871181067648f872f1c49066647788ad11da13640bf418f956a2f92078c0f1127505fe47788ad11820c7447940f181e22462097cad10f2503c645d893314ee233a041c3f312e1015e01884df03f61cda018c03113d6063a018c083025e23740418911066a351c5e380f10c3e079c0f68bb10466067446389250e3223c4459836512460a1c007888302d219a426d812b0fc21f8c3a6898f0f921ec458d85ed071a0664525809103920e540bf803100ae25a20f6cd4706ad06764b38d7905e5063e0418910825f0d6c48840a589520c0204ec5251245026e13b827516ee001c0c3408383da0a44078809b0e9e1d345ea808281371a94384882b1401020e1ec84a903da0674148803b055a03c431d859109de09ec052809d010608a4017809b05621a94384882b06d1026e0f68291045203c41568bb10076134c0c7863b03ce0bec1b1836710561c2c38489a30e9a26dc23085231b360f140058187060e249404d8648814b09ec0f6829109520f64052874d0baa0ac42158e43175502960f6803b01e218ec25484ef143604bc078870903da0a44254863b0026029457b8368856307b425483d90e9e1d342ea8353160109ee0f6803b01e218ec25484ef07b20ab45cd8bb109a60a440c7801303ce1ae437f870506962d043a7874d0a4609ec15886d71b3624b41978bab06260d543b180a51142013c21d432f813a0d9c1898d2519dd09ee10a82130452027413d42b1805e020c1978baa855b07b4131c2ad148e30542c681ad0db60ee20f6c443046607b4158876a83db110c11981ed0952063c078863b03ce09742778a09060107b6221846d088612a4078863b03ce07b45c084f3124a098c46e450b8e9e2c5c2ea44f387b2079c2e28d9b19221a3c36a865f084a17520f6c443095207b219ac0f10c76240a0f6cd8b1a920a6402683d9048608cc2f8822d0baa10ac38986db066a38640f6446d864e0a4c125833b04ee04644bb444381e218ec48183d9124211b42218149125a23c44478bb112461494582882313ae12f446e446d81e2063c31d81e708da31446268523124a12a47008397096a20a44c78aa9118d11b65d88357831e079c1fe418f87b2063c22842ff920a124c480421f9262124c48b419d803a00642b482fe831f27ac6a38bc706b61c7c1ec80f10c76187c0f3818f09a6137c47889251242240c46e88b3118e248c140800f02d2220c09587e10fc6263c3e487b10bda06640ce8093072a05fc10f805706ad063e5e3835b01e218ec30f81e70e6e09fc391871f092223c4492890311ba22cc463818f02d2220c4918bd90fc2136c09587ad131e292c55785ec8887079c492426384c623c21fec92511ba231c1fe88f08847245c46d88c507fa23ba1eccd5b00490d6e2cb8a6886af2f743c643018abe231a152ca77116503c61528a1b01e231346a4875106021ccc1ab835b143213b41ec8911118e237449188b3183a23c21ecc0f11a920a9450d875106021ccc1ad84ed14320d5c626866903ce24b403c83d886b71cd4149873501e21d441618d49054a1a3c0f3835714360c046268669124e108c492827f12061144692835a88470d5c012435b8b920d6c4638a9b14de236a1adc8ad1182172c47743578e660a9450d80f10ea20c046a48c4d0d1e19a40f384e3118e249446e8d9b11e229bc48142f39af60b6612e876a81e30a9435380f10e020b643b4873506ae081c11641d58ed2046c3b340f19446079c152868f0d4e298416c82f306b607540788335805e0edc36e876681e31a9c58d868f143603c4075898514c21f943348335141e0f66492836511b60d9445f88e111be22ac3cf885314ed0d964638c2311e10cd619a836486b71ccc39a82a50d4e2c6c0f3868f14c20a4c27742f396be266a16cc2a50d1e079c511873309a61a9c58d898514c2148c33489d1175e231c16c8b9b0f3e108c42a42d98ac20b6448b4085810a0032152c74d0e9e03dc39982a5003e078c38b85b715c2138c02085d4854b1cd400e853708560d6c2d641e78c6a1a7c0f387350e9a1d3c07b81e306b6007c21585ac83cf1a7c31a87170e661d343a785b70a6e03dc570801f07b2079c58142958cd618bc54b8b6110de1e2c630846d08261c7443689d70ec2110c4d687e913d213c42bf84f309f62bc417981a5054a0a544ad42f38cd618bc54b887110a217242f5815b10de1e2c4d6819f065a24ac46e824505e62fdc15f803f01ce142a196cd7d118d042e014832c80b3042c02c458d846616322e9c24b16aa09d2114c2291b1916365238b5719d105162e98801028a186a1dac751076a1d3a1c8c3050b1903d617e8bad06962fa434e80f48667)) (q (ReplayFast.packedGroup 6 0xcc447881fd124e02cc018833c8167231c692805b058a14b43ed87e30f0e1f643c18dbb054612dc25c84f509f206840d380b284af19b42514097812e095a0f7c33b01d9047e125814d1a4d014e297805281db03b43ab84df08ee13a427584d300f2240c49089111166047c297836903de24a431a873504fe0b6446e87ef1446231a16ccb0705b107be26f80ed1222047c27588b309a607bc463835f05b107be493866d0dda01e4490852f0b9e016c5e98823104e217c4498b970e8e067c16182d1071e237208fc0ed124e173c27588b309be244403c892109d2240c3ab847709a624ac018876b125209742d8862703de0d7c3a8874d118e0b0c334805b008a34942248925149e27b447881e701a214b400787e10fc61f2443287b114662e1c0498165023e020a1b4c4d306b6160a1afc769042632520a0c925178e06440858141124d042e148810b035a291c60a845f077105064e88191125a187c5d88291021e231c00283db11ba213419289c30f821ada087c2431722216444f8a8102823172001c52f0005006e00d8487085e043a1adcd2d124904461ad8111000d0d6e742811100110c7651586d1173d0c3e2bf831b0ebd0c2616d8be4822f0a3412182751392045c68142c7822e021a15bc4e719410aa62ed8e0e851f2f6c61a8c4a813737cc58a809a84e3139c39c41c5838a257a127c15b150d091e1c084be824315ec090400393ba000c5e94231879a0f3c25a422f86ea1cb20fbc71d095901ee39e807a808b01e402241f58062161a0f8c49d0a9506ae14081aa8227045408941b999fe15ba0cec6290551066e6ab89b081fb173c14740c3818603f20b5c62102d5065e4c48ab082b3091c0ac4177848607d20aac2b712fd033612585a4817b127c3df400d817a0032031c063001900fe01f800c808f011c006400980120332003c0070199021e00380868277236c163830e826b0a1c0cb4123850e066a07cc1350ecd02e62928122814f00b401483b7037101b64bf8a30808701b40bb85d90d1a1a5c3de8067008601b405380b9017e385a077c75b17f21eaa05cc4df0aba092c71b8b790942003407280b90b7612342268453135d02e60de824b01de03a405c82b90b32269c18e40ef8b9a0e1c22b8dd881cb03bc0728580814f029c346869500da019c05f8bc70461029e34686970f7a010c03680bf0d3206440538dc480db1a54036892a814f0a441928abd1a7e03942e9835e80db03e434a8067017e1a5c346866900da23444648c03118a14bc680872f101e18a444a831315a2028437a88c104320a44138406d81f2010c033868d0cd2176403685a30c72029c397813b004622f449a815500b60a142978d0103ee224c26988270f2e21ec25d8291071223ec304815b0b6504ee03386950d1a19a42ec872f0046055431486c1183204ea0aac491092638dc46f413b8d821cbc09d829111e104ee31c83bf0f1e2e6c2018a430eb5029e03685a301f2010c05f86970d1a19a448d819d0d8218a460c88ef05222af44f089f680db03e40338043017e1a643de86970d1a19a452a806d1236067448989010d82306429588ef122a0a4409880a680db1a3452a80f90d2a019c0218669027601b40aa852f1a0222544468ad113ae24a43608c190dea087439781950046203c3ad81070641055649a88b50d8213ac60c803b11e501b6334868d00ce03e402d806d03ee2482036ca5509a6136401d890b00da23b209dc4030e7e24a444689d71736143207cc0431259029e69f841a80db1b0460c404b91e6124c47740438d2a019c0fe806d0ace02fc3de85d902aa168c31c89d1014e2f5c1d1800d049e1cb4021804b008e33240c3827d18220cec09d80f882ab07c403681fd00ce1a6434b86950d1a19a4277829302aa17cc198822f04e107c634a806703fa1a34334803b06d2168c0aac92b14aa24a44918921120623c459d822316562a0a053c4a71b9d01b60fe80bf00ce1a5434685d900da139c053872b0942127c006815506b61cc40ea87670ed2310c0438a9308ae0cec0f841558dc21b7c67d83090e62026c3b540a782ee07f434c85d91c6e1cb4367824f001a029c36f8651078e19da053c1550ed2101467d406d8d1a07f434a803b017e019c03685fd0e720a4c118406d807605dc00981fd0f7a0da40368293014d0da601d868d03fa02fc033869504610d9e5428a9711d90d6e34681fd017e019c34a830993a208c20bbc5a30c72138c1d680110dde05da118c9291246155c47842078a56240a0fec0ed19920d0c1bb41d9908610820acc17102b103b63b587690dc2097205fc243051a07f439a407786d2081c1b140678d32019c03b80bf0082176424e80ed142a08c205fc68d1252009434a807700ce1a643de86691a5603b403c892d1256237439786c1093a1f9c05f889f114627a45688cab03b231ec46140bf893a1d6c2b88a6b017e373c00642318b2a0032076c49d08120e9c2a540778d3208c403b8007094a03b207cc30901f103b62be802480ef1ef403b802500e2120a03bc077093a009203bc7bd004a138424187bd01da1a641188e7b0d2e1a3403b87e709be35ba033c6990f7a03041ad8025093a34ac1b384e1090615f40338c410b010e1e2e689a7135d0d9e1b387bd01821a6424e8d2b0a3e1f54204865512fe175c16043678f7a030434c8a2d0049) (ReplayFast.packedGroup 6 0x16b457082510915065e0958b890b52104421c84db12de11d20b1c62b1205046e2ec88810c15031e2e786c10e5e10f43ad88a1113e216c3c5861508822e1a057cdfb032d01ce03980af00161d2c06380af093a14841c28e3680e702bc24e80730812177c33a8d2b036a38cc0f589c081770d6c39f40af818e02bc516897f067214d2057c0bb12fe127408d8119038e02bc33a40bb92fe031c015849d057a046c1608515018502be06382bb0a6a10042e680bb003d01b624e83a700da362200bc80b101205ac0b18017015e1dca0d3c49d034d03563f689e908062b2c39f874309fe13f4342868301aa0dbc22081f287b718d4351856a868709e41a18274858f09e416382748037132400d83b287b3272464a8b81058d0f564e48c9506870d0c04343cf8cce115c2134095812a09a2051c02509be028a1e6c28d0e5605bc631409d813a24421e0c02b06050efe2a08ba2876b092c69c42a38926115212fc245150e32540a38187005a082c181403d851a00f451441cf8cf604420d6c5d904bd067e331819f15660a8a010c079004224b2070c02103622484010892d01662db44f48ac6816f1da40d686df0771008605b80e1032200820c6c4df031903863978a8881af176414440b7804a02da010c02111e102de3ee89e905a208dc05b891301ae2e045f788b481af1cf42018ac6816f24444f482d117c9008601087dd1105008601086ed13d22b643f48317145e035c4af841f046e073c3ee82d10502096c3c888670d1602dc2578504816f27a44af80210dda08dc3f48317039e2b6420f8a2f01ae1e44433868b15f2190c00b88370eae2ec44f48ad90fd20c5c51780d712be107c11b8a891002166c27b8544804327a456c87e9062e28bc06b895f083e2be411b81cf0fba0b4429d80330f221e243e987b500420a0457a402195b2035c18b892914be27ec07087f700421b1c4eb80b709ea29b21d0c3a1194213321d5cdfb057d065e4c4819717ce147a1d1c4690ae6169a05cc57701710e761e08441088e13f21cac3911a762f6a1c8cd9d0e9902ee4c480f701e602ec2048e28871b2b343e18a3280c7018c266434d801617841a643878bb2097c0ed8e0a87032dec032802506d20bf407ac0f507220ed21b4c065053d0ca664a836913e50196136845b00ca0ca449588c71252047c4784329804a116c182c63900861764303860510760eac1d1834c80cb01940128a6704da168c18289230c262442182cb9b08a2248c16bc8f11222163c463426d8c722742032c295125a052412486390796019439485db0bba272c2e88a29051a318c7328b9b176222cc13480ef0586229c3c2892914ba2f3447840658c720ca416b8305070218241d18d5704da17fc0324381849205c41c08243051a02646818c62870318e4194817105ae0c140328d0886ef176433786951102181454783ab074600b4618834c82f7141c0bd889286d332940b7403580de00d21b2cbe503fa2f4a1afc04f1a110246095828701210d6603184ca869738dc1258b7906ea06f41a685b506950d565328096869b1984332845908150d2e064830283db2864613863911ba24a413f8bb70e5e0d2c36081ed06990d2e025834a869b0c5c448434b91ee23042e38169046e145a0f6c2c3106a07b4025834a83db0c5c16281ec869723dc460823706b1028e05180248607376415c42b18e7a0a7a154c287001e18cc09584db08e21ec4409884701260f54281804f14f909c61498270854f272c46340ab91f2242449d85031175027e26f87370ab602ac2a4809f00ad0996269873684bb137c50242158532139c1a682b08247136c091410f851a1894087420d849612c424e8e370d9e38746fd80cd0a3e1f540178b8515cd07f602782c31a11069e0d3820d0a362ee428f41a7818e264a0cec6bd18c104e630c8138806b00d40b982a7099a09a41d38d56806b09ac1378729006a355a0bac19d16360c0c0ba419d848e06744f68071060a133c30183a71b0d06760d3819d03de182c132875483df177415441a7848e133c0cec3af18f905d62b28b1b13da05cc0ba826d0e52355c1d3860a82eb2c6c0b9856513da131c3058b230551047e076892681f330243b040e781ce0442059cb81016503167118926816702cc01d81fd11e20314059818d124e24a407c80ed1412231a07cc8b3018a02cc3998639120606340f7892b0a32174402b88dd1a4a231c48882c517de016c26c87e30f061ec425b8a4b0a4604741ce835481db19b40ce40c5834e02cc39980f90ed6085407686db0e06031401740ed81661ccc076863c81f302cc39980ed034e097436e863c81db03e407688c681f30d2c0d380f904ba1b74370892511e2249c494811f02ea23721acc16904aa366c3cd82df08461f6c55088ba869702cc01d40f9834e02cc07c88630e6e28643b5835908fa330a19ecc1911e103e60d3876b143207f40598cc312da2e0407c41ef80f2114402b892a83ab249c495867306c9069e6ba81d51c1200ba08fc33b06960c9c3b482930b1609742c4820f023d027e4c084d1013e0e72076ca09016713ac45984df122201e449084e9120607bc46e80ed06261d5c23b84d3066207f447889270166288c0d3861f125614bc1b486351252388c16cc66d0e89069e26984df0eae11dc076831303de2374274890300f2248448884eb1166)))) (q (q (q (ReplayFast.packedGroup 6 0x67635e8bbd109a213c42f886f033a26b41f983f507e21dcc3bb88210f9e11cc0d486f6825f1af4466832d118103f6059892d0d7a13a401d87330c72187c0518921079600c439780fd11ee33f4059892d09d21ccc31c863f1b361af430f80a304c2027c334821f025e2a5a07ec66b177a0b7c42684990936270c42f8a13182603f45d241dd8b8e2164437889f063a2fac3ad875d0afe0c843ca8b270446207c1b841cb913e1fb445088270a6212dc06984fe83830c3c299895a837f2d3c0da8dfb0cc60334203802e8337045c0cd4155887e1e54637412d891e274a083c107016f02dc4314107866202cc2c34101828e061a079c727048601e4543826b01e60f5c6f8830d18ae1b7c0ee83830cc9038e19d8b98819f0edc3b6405180520cfc06540278202038c06789290202014449380370ae201e44028921025a244446e8acb11261e5c01388c705a208dc5f78209053622ca013c03700f2009c06789cb0c3e18e4103402780a2249c06789290cda031408080370e7a1ab455f892d00f2248409685671222249456585c911262254428882710ca192c1f68027052e28144e584d30c3e360c5e98ceb0bd60e24027846302b610d46d24027806e15c40678abf125a201446e8051124e24a433680c500f224942e48101025a2b2c44a88650c9a0694490864b09f60fcc4468787068e231c5178107004d033e08080cf0eae038a067c92d006e15c4067410180a200dc0aa8101195e0502080c15500a200dc39e857104362e6c4968bc9157e06dc0e5821d038206fc6ab83a707c207a408081f0837f070410e829703961ce415983610ad60a2470784c3098a07a408081bf0a3a374401583c685130a5c0e1826b0fca180c53941c1852e1ca40f781c30fe60be42fd81c0843b09141738a7b03de070a0e5c069039617dc53d421b82aa00dc03c8a051396138c30f8207924201444938929018a19b4103892282ab00dc2b88155148e2e6a104c0370ae2201446e82d100a2249c4948b45111a1e1c44a88650cda2754070886f0eae0d1c39a861f165a2e1c10e832309f628ba0aac0790e36055446e41d38e52074a0aac49d006e15c414883251c6e092c1da8153030e082c16082b91bf60ba469583dc80a300dc2b88863173624b4104849d00a2019c0d685d902aa076c14442098ae200dc43180e380822e6a028c92500a223743ab8b9b006e15c45d8806913960012028c757173615c401280e31252354402841d587be13420dcc0e90221043e491817b1251039e16182cb1a12237419d8a0f01ce27ca076c025093a0d7203fc12b116500de2b8810f01da00dc4938a35173601fc46e80250e66138c028407f806e249c076810f0ae228d4511871a806f18fc08788f1144606e45e3873303ce138c46382db006e01e4496890300fe248c259812b093a01e42b88bb1000a1ffc46e831304961cb430881d38bb637ec649407f924a0d6c31881c4806f043c511857117360c9c46e892103721ccc5e381e711e203843d6892309c6134c2bb8573006e12cc4818315001e01fa0dcc10f144615c40128b9b124204b41938e951126209c3cb8baf0372231c1528910806f00dc45940ed83a6043c51188f1125203b446341d3924e074c39e820917360a7c0ea80248413249c0f5c571058d0756033838683a7075408788f10ae207ac03c8025125a24a424e87330436249c0e985791c3a13041048dac843707ac03c892d004a1ccc39a827f12521af449184b30256288c46382230b3d07ae2b8832717350756334810f0ae224a4336867d124e24940ea85d90c0e18140f58b9b0ece220436f8a8e83d70e1c02041d58ae2249c492815517361dac3b3833f0dbe07aa0aac1550049043e2b8892303aa2e6c0878929043619a4336867d124e2494012806902ab12740aa8a30843724a44968b9b0e7a009414f86c117361274494861f11e206dc4818367067a21dc46382a9006a22ca087c1d5125a2e6c30f88f10ae218ec31a8069004a2494028892706b6071408788c683ab248c478873d0ae201e449085290aee15cc16688dd05b218ec31a8a351206004c49280bb06b607546198893113224443d78785042a22cc26d800f043601fe3d4807e85b323c449182cd00f2248429485711252237430f82c7018a0b6449342cd8ae20c9a028c073093a074c2bc8d310d2606d443a81550cc60eac028860e819f1dac3b386db19ed02a62b18b1b0aa2260406780a8850f1c9c26541ff976e18f45d74125850e2a942088125069e0b744b781ff059910463fc874088170a34164804d1961073e14889f7064a073c51d41fd83fa1d0a204c53d1136306a202c84b0b5d0f2631c84e3079110062ec8043069508ce19d82331c1a046408a85a0858f0c9c51a82c6816f17cc0598331016d0fde05980310662161a163ccc90ece0b1c3b543b7805a00a41db40939b8e249a048c679107e049a03fc12b050e024403f8092810706940d08082854f18d415341f38cda07ca164c4df14110b1e1fb82c8849b0934163414d829a27ca1f5c63907910f9e70780991a050f261d683e707d6113c1e486ef0fa10e1612281bd045d00d6273829900690d1635c86c10ed224b2164c83d06890af60188d5284a3007416441ad80ce06b20e6c33b039a283a01ac06f006a2bfc1ba41f388e2161454241eb876e00bc6e0876a838f) (ReplayFast.packedGroup 6 0x248c00180791242009c00b84d30e32179407d8039092614e41e5863900ba274447880e7101a231a07dc003002e134c03c89210952017c27783cb0c7224a402e89d1092e019446381c90fde237202fc29317f624a201cc4930a722f9455b8893111a225c41387d9108e12dc25a84fd09fe0e8c1088a9f00660db407d839b177e200c3da88150f2a034c1fc86bf034626a200bc027000601e449089230a72017c01d803917ca225c4238929153e005c02e808909ae108200bca090072005c01d805f118e1c7465f4039800600ec02f802700f224844918539058600e40588e6f1bde283c05681890fb224a4446850681630b0c03c892101ce2a1c0ad810c80730b0c001803b004e01e44908493124614e40588841125200e454f88230fb213fc0568a0f11ba39bc165828d10f623b2058c2c300f224844f487ed0e7e13f427f866907da02b45078e6f161628a45438601023500e61618027000601e44908493124614e44948a9f007229dc16d88ad0b4623b201cc05d09ae2a9425b835f1181005e00b805f000601e44908be5112e211c49180270a7224a454f8893104e00e44638a7700bb12ac4594039800601e449089230a72009c02f8be5112e211c4948a9f051a21ec481401780be24a468c800300f224840138493124614e402f8be5111a1f6427f879b0072005c27e889310a2231c514861f124a043c33e892f0732059c0af836d0162090200bc00300f2248401384931246017c01d8be5111a09544948d190d861e6c46e823506760474249853917ca22343ec84ff09fa224c42d885104ea05f402e84d51a32249452b8a11073205ec1b7801707390176249853917ca2adc449888d112e2144413885b0fb2211c25a8bc300ba13f427f83a304220db468c892514ae03ec0b58182823b0a4c081405f8076000c0328003141239bc46e802700f2248449184a90e7a1ccc5da81e70c76367c02f8198821b23ec0bd88f68207000c03c89211246040c47d88f7118205a40bd410383ce000c03c89210926248c29c81031126225444b8899104e2b4442387851252043416d83ef044d043629c88a9119a135c0958629044619f41df85af024a1bd2081cb3b0e862b641158dee80bf14e402f8bff156d017e11b805e80cb08cc193405f892614e4254830905b6203409b8893111a0bec4578055104e1f640b2815d07260cd425a4003925a1cbc491892d095214e40018025124215d402f80050205017e491892d0952019400189d1004a24842ba84930c7600ec269818b05221cf429c8243054616a408e822900be040464a83130ebe228444f81cb104e27a43f682cf096a1cfc3a184fd0a9a104c2f381d70351017e254806513a20094490863b05221cf45438db30586013c5f283a51125000e03286ed125a248c47881c31242043414681e904ca09542ba853900061d7c3ad8533061e1ae40f688410b5211bc1a4879917ca1e9402f41ed8aea124c29c89e90fda0b3c39f80bb09fa17143348646800714e444f88a5108e000a0f4c28d092614e431a8a2909a607a444f8a430b8a0b3a0f4c2550a7215d467188dd0ebe14cc187831304be0b0c5f2889700be211c3d0846f0f29017e2498893111a225c41387d9108e12dc27f8aa5188a00cc02f410d924614e449688f1038624842ba8ce311ba092c4638575092614e4254873d15b20b6c449888d021a209c4eb87d90ebe14cc18784fd09fe29041898445015a03243ca895b0a6a200c3db8817003e034c0688137097602d426a836d082608ec1cd8c0f07f1040e25488dd004a24842498347039e0b0c5f2810d111a275c3ec875f0a6613f427f8103088a0c82032c923095214e401380251242114403281ed113e07a44f487ed04961d0c27f82c3146d07b601381ed1259019639e829f124614e449684a9004e0c4c2fa892900ca2294423851283d324b43978dc3004e24b439e84a906d207a40f6c50d125107a6254802512461cf429c88a1113e0e944f481fc81a700cc06980b4838712a401241a9920e2a7c62440038b5204ac001407592c60b9c12280750385068603c8304833b0b4446e8133994e0a4419383b513ee117c66540df892627744f487ed072612d43a18acb0716037c3c687890eee20541e940fd85aa0892051c8a11146209c42d8ad100a7304c5d08052813f317c00c841c80af24ac0518b8101fa027c0ce813300ae166c0d088c314ba28220d0c8c7016624b446e8b8100620ccc062828d176232c40ad838d1165067604f892b016623740188488826709ec495409f925614641ff814901fa028c0ce809f0266231a04fc09f1221067601880c5121624241968906826724ac28c8b81124a04cc49084930b9622ca097c13305da073a07ec92b014623c407e8a4f124903f607e825d052a11444e5861f140a134c17e829717be090c2f289031b3626ac48840fd9702015c488829512422e042f284930601031e42f879b0c96193411e83f507e206844b440a3970224ac01889290062028c06284e9007634543998639016624b406388f91286233c3978e8708ce19a413040a389d200ec68a8737014602cc49683ff00ae07b2063c4e90076345439986390c3e02cc0518921079624b42cd863f0d7a366c09780fd0e3a08e411d823711ba0984334819d1bce1bd40638b3910e221bc2bf885b0f1607dc30a836f0c95)) (q (ReplayFast.packedGroup 6 0x1d6c1a3801b055a222c00a8001124100561a3801b004a127400a8053978e009200ac75b0ebe0d1c723824b0626095439e81390d922b6444b8847112621443ad82ad158a1d7c18d853305b638b445d8ab70b56136c2698155121e133420a83ad00a500064968ad911321e1444b8847112621443ad86b90ebe0c6c29982db00062b945628cad000200540688129156e16ac1a8846302aa0f4410c80530c6a35a2029cdb106b6366c0b485ee800307043d187b715b2225c423888d0fb2224c3cb875f063614cc16d8053000208e405a825b04b214040308161032d014e56c888d0fb21d7c18d853305b607043cc87b717ba13fc0698052809f04e4265804f0999014e0fc823b0169013e217856d01d62652026c24b00e612742bc8d31041a2de42a981bf1a5500b60de8b3301920d32011c8f1003700b4011801f09be02cc49682550e7a1cbc0278a190e661cdc13f804d00a623741258b7900361c9c1ba834b037a2d3c37f8707079e157407285be8037092c5bc804d1702137c71b801b0ab2157468b8c3b169e06d4266861905820afc19c81e31a621202029c317046e24940b480dc809f02cc4968023157d01362a3831f0906127410681ae805b008c1ad895f112621443cf89248047007c0c680b3125a095439e872f004623740148401023e007c0c689288053137c2a3831f093a01b405e86111bf5007e488800380be000c03d802d005213ac14c87390c7a000c01484eb00f60a6439c836b003d00a600180b3005a0ac42548025124201344498be5058600a2026c4a90006017c0168025124202cc496882710b600a41618be5112a2b4452a8bb1009900a600f85db0bba01ec14683571cca342200fc02d00f6017c00180b3125a12a401486571396187c0128bb11242007c4498895104e216c568804d9252240c45986c100a5007e254807b00520a5c001804f004a2484059892d0cae00b402f8bb11396187c5f28d010586075c026817300ee04c400f840f1252240c45986c1014606543ae831301fa01d446e404f924a000c03d802900be195c475802d03862484297804f01fe3402027c893104e10da026c26f04ce027c6ab40298052000c059892d00be01ec047802d125212a4012892111e214bc2288bb114aa022402e86c104463a5c46e809513ba27a40268be50586342412f804f062612ec3ae83d115a9025600180b3125a2ec402f84a9004a2484478852f0d823a5c46e8223005a295403d886f113e0284747875d0cd2249c1898e37192a129c424408f805a24a447884a9004a248402f808f11d60132047c07b09520a3402f802d14aa346c1218003016624b43e28859113e1cbc360875d159a0c4c46e8c9502fa061c109820b011e2a0435788ba811f01ec254828d1962056c02f802d14aa04d2026c07b13ba27a41b2402d80f6125c014c029000601ec02684a90816090c146810113920f640b74029805200b4001807b009a12a4121828d092a021c0b7407b83862484249809500f6023a04acb810005023e02f80a480f7231c00180b3012a2ec431a861f0386248402f892d09122374125807b125222cc2758293007623c44818309112a2b44449885b104e14bc24981ab04461b0418986fb04ea08c430e407b924214bc249805f0112016c142807b052200ec4fb84d300fa12dc41687b3011e003c48140958006274459f81c3118e01ee490805f11e214bc24983091126209c459805b096e1364481405f800602cc39e84a914320da202cc291064a073c13b827505d604442e680cd030d00e60b88aff18aa013c64740339b3e108200bc9f111e1000e00180590952005c27780ad079600e4269802700f2248449185390e7a017c13f828d00f617940d08033012a2b640bf833b00ca161a04ace9500ca381a019c4930a7212a4449888d104e1f6425b84b501e213f427f803308260db42e78bbf0f3a08e4463407b851a005c0018059095213bc056803900f22484249810300ca0ff202fc00300be0d0402c84a9002e13bc05689230a721cd430f86390c76040c1218cb10162056c080807b068601fe1e6822080bf000c02c84a9002e13bc05687350c7218ec08182430651016600b84ed1206009c00180791242248c02c807f012a017c49240d593d21d0a04ac539031e2a7a03fc059002e13b401c84d3004e000c03c89210926248c29c84a90e7a01fc4948a9f1086210442d83a513d231a406a81d714aa051406f407f85860a4c376806511ba0b44165805f11ee233419889e506c6090c04a40598072005c2698027000601e44908493124614e45828823104e1f6444984ff0a0e24a403288dd0e860a845904039802e134c013800300f2248424989230a721c6438e8039124a016403f84ed12062a546368823104e24a43c387d91126019427e874711ba0fb4334835b0daa067a03fc0590006005c2698027124614e425484ef015a23c403f8ab6815b0a4439a863b020d016600180ad00b2231c16d819d11e10166161807904860a3407388f106620d8c02c89e4815b005c2768903002e0b0c01c892500061c6426980791242124c4918539072e31b4494806511ba18941688af3049e231a01cc0030e32005c269802700f2248424989230a7212a439e85e501f600e4161810d09de022402e8a9f108621041d287ed009e13fc68480ad118e283c16888dc821b) (ReplayFast.packedGroup 6 0x16840748113000d00ce00080650676092c00d8cb50526021c4b681191ab1006e0a7807702a100261ba84e706b1000601580011256006c1ca80088037000449581fb0055003648185c112510026004802a80030004148802b001a21f45fd801b076a00cc52a817d125a009c0b640338056092c02185d9045e06f4030400d800200ac12582b100b20502000c73d125a00045768001003600ac0068bc706b62484019889f13d22cec4914033806e2ec41ad892d12421d6c15685290e7e225c4238033051a0424487842109b622ca019c06d12590036000801b0e7a00ac1258b79006600341a585e1007e032403183a9181a10a42c883c5008e0ae415d81bb1d0a1672023c339066e011a031c03f005600cc39e800d06961784393824b16f2006c046807b00c61324027842b084a0ce419b8591078a011a03dc73d003600cc046803f019200ac006834b0bc21c9c1258b7909ce16441e28085099e186409c80cd057e0ce4017865d0cb201ea042c02b09ce00741258b790856109404280ab0e6216b2055c24b18c502164f08085019a011e6988dcc807f00ac019873d001a0d2c2f087270496006c4968bb1006e011c0468b6b09a600fc27380ab099e148c2b680eb01ee10c415d40ab8056092c5bc8cda807f00ac5b5824b16f21cc457081c703c609440da82bf007e133a046cd510055011e01580330e7a00341a5872704962de4000801b076638f408484e304e2353c0278339066e34c4017847f07d21c441be82b504590036019801b124219a45a78047111a275c015824b16f224b45d880370a861d7c117800d0626194c1604033800200ac146831900661a44177832a80f711ec23040338056092c39683850b6a376403d89f280031cf4015824b0002010c2ec834b045e00cc0b885268003006c0158001036e01d64968921124615d42948bc70e5e302c452884700ea02ac4a54075925a248449185750e5e302c4518ad111e2095c49440018036248c49689210aea14a4015863504e2006c1258bb100020a3451482b309a60dd463183e713c209a417882ef0d460ebc267842b085a1d6c3af86b906261c440a68203019500065d8892d124215d4294802b0c6a09c40f388c711e2000451c8ad880db2ec44788775118e2ae44af404796761d0446582db11e901164658939038a23d2019c02b0496010c1c2822f00c2056200dc0330056064400d88c7059200aa019c02b032223c2015c0a30e7a015c4918911005609ec018873d00ae03140978149004a24842928045125a2e6c5d8875b141a00cc044805d1a3d00ce45288470a4a00ca015c0250e7a015c09781490062248414e83550056011c0368b3700ea1da44968b9b176224a46cf83cb011a2444360860d0eb5023647a8939119624542aa8be3133207440ee4075825e1cf402b8d9f004a2484189833b125a2e6c5d8875f114a211c48889230a4a1082036c0af00621cf402b802512421da40464047804a01d401583550e7a015c0368187008e02bc35b829308f102be39e805700620094490833b0119011e012807500da061c015835504962cdc00880af008e1cb419c8b1f005e114c1f2837914b20e42036c33700d902be32785df00562cdc008873d00ae367c35c802500ea0d5409780311242061c023831306720cec58f802f125a2e6c229876107ca2284453838914b2209c3c2875312460b0c1e1814a808f092c023827c80eb129c3674047804a01b40158b37002200c412589e100ea173415d865913021cb40238c47073e0c9c41e408d973601f64948923124a244404e89030a1e2c12015c02b0bbe1784393803106aa18f439e80570292009412581ff0722148c24280b11d0a023415d82f700f9023639e8057004a11440978149067609cc5cd873705ae296a03ec3910e7a015c0128569085600ac39385e10bbe05241aa803103fe1214058807d14b2148c0088d9f0b8a18f430f812f049601d405786590e621da41f18b9b17620eec0ec873d00ae00c43d7885b011a0d1430a40b18722092c71480eb12ca2fa42b482ab055e268c13e866300da061a015c031004a1cf402b812f04961cb4253802b18c60a4c6cf83910a4602c4189833b125a2e6c21685f48163092c13e8849030e25940dd8c3c80570094253803106aa18f439e8057008e0dfc1bc80b1015e0a4c3988d4f1a060f8c1c8802b027902c601284a7008e0d54018833903fe340a057c025049601d435b81bb030d02a60c08200814b0e4402240a3803e24aa005c00b093e08bc1bd84c9056e133a004c2950496028c58d8565011e0bd4117874f0bc6077c15f83c10011028e14a873d00ae01145cd8bb1006224b40978c0b014a2f1c062824b02921d340f08669164a028c054827a808b00c402240a389c6028c26840a991462b44450885106ce094a052c61f0e66138c52440a3996632842f1822e81431be4063886c813f090c13c8ca518c5025614582430d8a05dc20b408f8aca02a2028c11500a101ee125830300ef06e4160407585720b0417b811080db092c1078213019a0ae40dc827c80c31994330883d08b231d202fc4ef1409014e42188931142036c2d3873f0e860dcc20c82e48037006c02b4015804e16a2000c75f0eb60d1c723824b0626095439e801b055a000429185291242009424e80531c6e04e4267837b1b1202bc4f081e48003))) (q (q (ReplayFast.packedGroup 6 0x3601f8013004a24842888009147a004c00c80010c3e003449580030275003631e800901120174009802508a2008c700800912522444478803f08e218f44908019018a000446e8927001a088c01685cf10e221bc43b8879125a0254413878b108e07d420784b701720e8c2d7831301b2013433887890f2a069405440138012008c0098214802b136c4814009807224ac0218009092e00fc03c89210a52008c50484d3002a0a340248047028e2a1c16180d51082009c21040098056058c00c80391256010c4968023051a090c5d88001004e06cc44f88a110b6229c3c2844b008a1b2400b804101262e440be89251392325408b8009007a27842c98d090772348c1eb840d0a39011630f863502f1010e0118039008600044958003003200ac52a813b051a090c03a8a23013601a2021c079124224a401c892b007e14a401588f11206048c45940398072090c146802b0062288c31e836b048e1cb201cc02b004613bc504402b88b600e4490802b09520a34121809f02de329412640398046010c020402b89e2010c00c803f123223bc4588917008a00c4062891b0cd62c9c56e802a8033012c14680390032008c5e2404b8072009400c804500960094687807e8097000431c8376808b008c4958403002b008c001800111ba23bc4f88897108e00fc458812b1b3e005201cc0390087138c5044039851e0064000803900860a3424b82210092011c0a380f2808724ac03c8921141200fc29488f1120612cc091892880732ec4496800111ba00fc0768921002e12f44784017925600fc49085290002237444f89e9002d006614c830705320064316803597fa354a00cc01903d60064051802300f20d54018807d1241006601f8023000223744968019006a1cbc01289210aea010c00c892d0e5e00d4124803f00022374018892900721b0402740398002237401f892d0032092401a85d9017e00940188929008a1cbc490857501de227c3f688a1104e0a64292803909fa0fb463c8094808b012c01682fe808701444954019925a0a640118001176203b45cd8043008a00641108d0f12ca1c9c424809906163252021c02300022374495804300a3100c0018ce311dd006600c806b065d013e48d88ef07622402026c64d0106192a024c243110a0f9c631404793920f540cd4045806a0af2014c72f005229e2021c27109ce008c000821500de0d4c0098d091a46075201fc023124500de0118923006701e4011800111ba231c48188b302c60b1426d812b006624a42ab822302462f3429187fd0f021d32019c0790046000446e80311256022c01b82e0805f008c000850a805b1cbc36083b08057088c00088dd1a9621ac1898317058632544968a87027e0402011c0070592015c01188c680531b04510401d978e22ca00dc6bb03e5002e01880a2801301c40f783da800f007c02b4001849600ac0008079093a001c1068a310aa2013414f4007800200ac1258295000e0a341488293001204e400585351a563552005c001052a24ac125802b093a1cb400d800705220a4c14680090272120c013807906b624b406089e104fa054c6fd837b001626745d88187099a148c02282050426134c3988c9b140d0026003828d00020a54495801b00120a4c148824b005612743968079125a01cc1898337005e00a406086190906009c01684cb001629cc3988389076617e400e84290b5a267447180f8805b1274291854f017630ec44b84cd108e134c2104029852a24ac1ad87d50a4602ec44988f1124a231c481863109b9006e0038291051a000414a892b049600ac24e872d00f224b403980290bba176c6fd801b06260cdc4c5802f118e22343ea8c2511e1006e2ed85dd1bf6032c1db81d28013001c6a7802b09c60fac00d8001000e00ac1498009049612740ab872c8037000414a892b00f2001c015828d0526138c1798019001232cc241824b093a1cb41438523017622344eb892d06262ec4013875e8013001c14682930056138c000849d05e600641d0824b1515001e015810900560004125849d0e5a002400387350bb617741ab8e6500f22ec414a892b0012009c496849d0c6a2b4c26789270a461f5c494400989be0c7c0248738800f0004125802b093a1cb40398357000e0c4c35b81530bc62f1c681400780020a544958079133a24945d8802706b6092c015849d0e5a1714496898b020a213444682c30bd617a405d815b0712148c54384cf1aee18640d3400180020cec015824b0012001c00d8769064e2c6c1ca845f00a20bd410b802e8037001c0048001067604cc059824b04a200b407b8033192a27cc088801b058100b619d824b071e283c075811104fa006e1058186800f00240008065067604cc059802b0496023c128802d003600cc507811301d6001a019c0f70621006e000833b0496325400d89f2805b2ccc2f081bd13750026000833b0266092c05280330012038c59985cd037a25d40748d9313e60204016400980560004125803316f2029419d813301660dd411780091462088409c804f099e138c0538c3b030e03240e6403380020cec059802b049600cc117803f06ea010c74289e106f635da021c2c10a6a032c58e80ce807f0004015824b045e0dd4052833b026602cc4f98277052604e4267837b064e1da406185b880670004032833b049600cc13e818502a2) (ReplayFast.packedGroup 5 0x160048003140a134c4e5861f000e0974018892b004e32bc12a800d068e000446e8921001624b45d880110e3e2494491808b000a12ca008c009000e000c14b800b176224b44908a0509a6272c30f825d006224ac013800d178e32bc12a8347000223744928923011612cc68c80530122214442d879d009211ac53f823d047e09343c4817d0ede0ef4508400b84c60022003c00b0012000c05182fd052a004400380f480230044051800900060a5c2844011800e00341e5800900be000a002c85d00a6214442d8a7f08d62fac002888d112e275c423875f024e0892002c00111ba14fc169896f0ebe256c45288470241000e004800111ba000c03c8025125a00445d88005031a2a241534005800601e45d880250002237400a80130a8e001200ac003004a01e45d8800111ba137c00240138006009424e800d0796000426581af09910046001801100f20a54012829f093a00040d6806703b6035a008c0030022009400683cb025a18f44e94011800601e45d88011052a24ac496800111ba232c0138021113e302a008c003052a24ac03c892d000223740088ae5118e008444f401180060a54495859b004d000e00189110012005c496801117820fda008c921002224ac294859b004e00341e58009002e24b45d380130002237400a810b0011005e39787570022166c0008dc2802b24a42388b4b118d004649180030012064448840038022000c4958009006200341e5863d13a10046001892b00220024254809707ed0046001805700023712006c903001a02b4004400d801a09b4004400d801a00244e88bb1002a000446e863b00221cf402b8004802b00241fd8380802324ac001845c801b240c271803b00130044488800d002e24a41498011004a11444908015001200fc011800111ba000c292892b00322ec447882c50e6a2edc017861f1c02240c334847114e224941aa81f50dfa088c140831318ca21e200cc011004a248401f8525001a24a400088dd08a2005411b801909aa11c459089250002237447882c5000624ac490803f0a4a114411b800d0012088c1408355005e101417180c5124e19a409480550b9e028200cc01701120004008802508a2002402e83fc802f23c400880231b3e00942288921002a000446e88b3122202741418237116623c402d82c505c5005600488c680232f1c008800d001200fc00088dd118e22cc478892900520b144968bcd006e1fec1e487970d01004e00a88b2801b00c40068bb1004624b4004892b004e231c00088dd11e203840a1400d80163544004803f11e22f1c019400980120a6400680310c5a24ac009801e801b002400682990069)) (q (ReplayFast.packedGroup 2 0x446e892912461b0423884db0021005e002800d0796004c31e8015125618ac0048003000e097449681b1140a134c01389291246022c05b801b124d005600381750005004e4e8800880231d6c20488a1114622944088ad1108e11945d08192801700740034005800a00c44958009000632bc00380ed0281) (ReplayFast.packedGroup 1 0x140048003000e097400683cb002618f400a892b004e001400683cb002618f400a80090006001c12e80170e5e24ac005800f0c56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1833887 : (runProg 6 (evenMask 217) (s1833887,get4 s1833887 0) p1833887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h43 h58 h60 h61 h64 h84 h91 h107 h115 h122 h123 h125 h128
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u20 := (R (R (R Z4038 u43 43) u84 84) u107 107)
  have u51 := (R (R (R Z4126 u43 43) u107 107) u115 115)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have good : Claims4 f s1833887 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1132,Z1886,Z2583⟩,⟨⟨(R u91 Z503 91),Z3839,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u20 Z1386 20),Z2045,Z2766⟩,⟨⟨(R u7 Z697 7),Z4102,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1523,(R Z2300 u61 61),Z2889⟩,⟨(R u51 (R u20 Z905 20) 51),(R u65 Z1682 65),(R Z2404 u43 43),Z3335⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3690,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u20 Z1176 20),(R u70 Z1935 70),(R u51 Z2648 51)⟩,⟨⟨Z566,Z3883,Z566,Z566⟩,Z1434,(R u121 Z2100 121),Z2791⟩,⟨⟨Z746,(R (R Z4123 u43 43) u107 107),Z746,Z746⟩,(R Z1555 u27 27),(R Z2328 u125 125),(R u57 Z2927 57)⟩,⟨Z1013,Z1721,Z2439,Z3412⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3759,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1237 u27 27),(R u7 Z1971 7),Z2706⟩,⟨⟨Z616,Z4050,Z616,Z616⟩,(R Z1480 u125 125),Z2154,(R u51 Z2811 51)⟩,⟨⟨(R u1 Z798 1),Z4146,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u91 Z1578 91),Z2346,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z1053 u69 69),(R (R Z1768 u3 3) u43 43),(R Z2486 u128 128),Z3472⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3803,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1295 u58 58),Z2005,(R Z2748 u125 125)⟩,⟨⟨(R u6 Z651 6),Z4082,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1499,Z2262,Z2847⟩,⟨Z850,(R Z1635 u128 128),Z2371,(R (R Z3235 u61 61) u64 64)⟩,⟨(R u70 Z1095 70),Z1842,(R u121 Z2532 121),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1146 71),Z1895,(R Z2591 u122 122)⟩,⟨⟨Z527,Z3866,Z527,Z527⟩,(R u91 Z1402 91),Z2054,Z2771⟩,⟨⟨(R u71 Z714 71),Z4108,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1529,Z2304,Z2898⟩,⟨(R u20 Z952 20),Z1693,Z2416,Z3372⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3712,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1198,(R u70 Z1944 70),(R u51 (R u20 Z2654 20) 51)⟩,⟨⟨Z578,Z4016,Z578,Z578⟩,Z1455,Z2117,Z2796⟩,⟨⟨Z755,(R (R Z4128 u43 43) u107 107),Z755,Z755⟩,Z1563,Z2332,(R u121 Z2943 121)⟩,⟨(R Z1025 u5 5),Z1730,(R Z2458 u64 64),Z3425⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3763,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1252 121),(R u7 Z1978 7),Z2713⟩,⟨⟨Z625,Z4054,Z625,Z625⟩,Z1484,(R Z2164 u122 122),(R u51 Z2817 51)⟩,⟨⟨(R u65 Z824 65),Z4152,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1590,Z2357,(R (R Z3184 u58 58) u64 64)⟩,⟨Z1057,(R (R (R Z1798 u67 67) u107 107) u115 115),(R u57 Z2493 57),Z3512⟩⟩,⟨⟨⟨Z457,Z3817,Z457,Z457⟩,(R Z1318 u122 122),Z2019,Z2753⟩,⟨⟨(R u70 Z667 70),Z4088,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1509,(R u124 Z2266 124),(R Z2857 u115 115)⟩,⟨(R u20 Z860 20),(R Z1639 u128 128),Z2377,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z1102 70),Z1850,(R Z2562 u58 58),Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z3654,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u71 Z1153 71),(R u6 Z1909 6),(R u51 Z2607 51)⟩,⟨⟨Z552,Z3875,Z552,Z552⟩,(R u124 (R u91 Z1408 91) 124),Z2064,Z2782⟩,⟨⟨(R u71 Z723 71),(R (R Z4113 u43 43) u107 107),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1533,Z2311,Z2908⟩,⟨(R u20 Z964 20),Z1701,(R Z2429 u107 107),Z3378⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3733,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1214 u72 72) u84 84),(R u70 Z1950 70),(R u20 Z2663 20)⟩,⟨⟨Z590,Z4021,Z590,Z590⟩,Z1465,Z2126,Z2802⟩,⟨⟨Z781,Z4133,Z781,Z781⟩,(R u91 Z1567 91),Z2336,(R u124 Z3098 124)⟩,⟨Z1035,(R Z1741 u66 66),Z2462,Z3437⟩⟩,⟨⟨⟨Z424,Z3778,Z424,Z424⟩,(R u121 Z1260 121),(R u71 Z1993 71),Z2729⟩,⟨⟨Z633,Z4059,Z633,Z633⟩,Z1488,(R Z2169 u122 122),(R u51 Z2823 51)⟩,⟨⟨(R u65 Z832 65),Z4163,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1613 u64 64),Z2361,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u6 Z1071 6),Z1810,(R u57 (R u51 Z2502 51) 57),Z3522⟩⟩,⟨⟨⟨Z466,Z3828,Z466,Z466⟩,(R u91 Z1353 91),Z2028,Z2757⟩,⟨⟨(R u70 Z674 70),(R (R Z4092 u43 43) u107 107),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1513,Z2276,Z2863⟩,⟨Z880,(R u1 Z1655 1),Z2382,Z3318⟩,⟨(R u7 Z1113 7),Z1860,(R Z2567 u58 58),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3665,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1163,(R u6 Z1921 6),(R u51 Z2617 51)⟩,⟨⟨Z557,Z3879,Z557,Z557⟩,(R u124 Z1417 124),(R u57 Z2081 57),Z2786⟩,⟨⟨(R u71 Z730 71),Z4118,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1543,(R Z2323 u125 125),(R u57 Z2920 57)⟩,⟨(R u20 Z975 20),Z1710,(R Z2434 u107 107),Z3385⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3754,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1225 57),(R u7 Z1962 7),(R u124 Z2687 124)⟩,⟨⟨Z609,Z4025,Z609,Z609⟩,(R Z1476 u125 125),(R Z2141 u58 58),Z2806⟩,⟨⟨(R Z789 u72 72),Z4140,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u91 Z1572 91),Z2341,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z1043,(R Z1745 u66 66),(R Z2482 u128 128),Z3445⟩⟩,⟨⟨⟨Z434,Z3786,Z434,Z434⟩,(R Z1291 u58 58),(R u71 Z2000 71),Z2739⟩,⟨⟨(R u6 Z644 6),Z4078,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1493,Z2238,Z2836⟩,⟨Z840,Z1619,Z2366,Z3231⟩,⟨(R u70 Z1086 70),Z1836,(R u121 Z2519 121),Z3559⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3832,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R u91 Z1372 91) u123 123),Z2039,Z2761⟩,⟨⟨Z682,Z4097,Z682,Z682⟩,Z1518,Z2285,(R Z2883 u64 64)⟩,⟨(R (R Z895 u66 66) u84 84),(R u65 Z1675 65),Z2390,Z3323⟩,⟨(R u7 Z1124 7),(R Z1875 u5 5),Z2573,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1139 71),Z1889,Z2586⟩,⟨⟨(R u91 Z506 91),Z3840,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1387,Z2048,Z2767⟩,⟨⟨(R u7 Z700 7),(R (R Z4103 u43 43) u107 107),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1525,(R Z2301 u61 61),Z2891⟩,⟨(R u51 Z911 51),(R u65 Z1684 65),Z2410,Z3337⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3707,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u20 Z1181 20),(R u70 Z1938 70),(R u51 Z2650 51)⟩,⟨⟨Z569,Z3884,Z569,Z569⟩,(R Z1450 u61 61),(R u121 Z2107 121),Z2792⟩,⟨⟨Z749,(R (R Z4124 u43 43) u107 107),Z749,Z749⟩,(R Z1559 u27 27),Z2329,(R u57 Z2928 57)⟩,⟨Z1015,Z1722,Z2442,Z3413⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3760,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 (R u91 Z1246 91) 121),(R u7 Z1973 7),Z2707⟩,⟨⟨Z618,Z4051,Z618,Z618⟩,Z1481,Z2156,(R u51 Z2813 51)⟩,⟨⟨(R u1 Z804 1),Z4148,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u91 Z1579 91),Z2348,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R Z1054 u69 69),Z1773,(R Z2487 u128 128),Z3508⟩⟩,⟨⟨⟨Z451,Z3805,Z451,Z451⟩,Z1298,Z2011,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z653 6),Z4083,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1500,(R u124 Z2263 124),(R Z2853 u115 115)⟩,⟨Z854,(R Z1636 u128 128),Z2372,(R Z3237 u61 61)⟩,⟨(R u70 Z1097 70),Z1847,(R Z2537 u115 115),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1148 71),(R Z1900 u69 69),(R Z2592 u122 122)⟩,⟨⟨Z540,Z3868,Z540,Z540⟩,(R u91 Z1404 91),(R Z2059 u72 72),Z2776⟩,⟨⟨(R u71 Z717 71),Z4109,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1530,Z2306,Z2904⟩,⟨(R u20 Z954 20),Z1695,Z2418,Z3373⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3713,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1204,(R u70 Z1946 70),(R u51 (R u20 Z2657 20) 51)⟩,⟨⟨Z579,Z4018,Z579,Z579⟩,Z1457,Z2119,Z2797⟩,⟨⟨Z758,(R (R Z4130 u43 43) u107 107),Z758,Z758⟩,Z1564,Z2333,(R u121 Z2944 121)⟩,⟨(R Z1027 u5 5),Z1731,(R Z2459 u64 64),Z3427⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3764,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 (R u91 Z1255 91) 121),Z1979,(R Z2721 u61 61)⟩,⟨⟨(R Z627 u69 69),Z4055,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1485,(R Z2166 u122 122),(R u51 Z2818 51)⟩,⟨⟨(R u65 Z826 65),Z4158,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1609 u64 64),Z2358,Z3204⟩,⟨(R u6 Z1060 6),Z1799,(R u57 Z2496 57),Z3517⟩⟩,⟨⟨⟨Z459,Z3823,Z459,Z459⟩,(R Z1319 u122 122),Z2022,Z2754⟩,⟨⟨(R u70 Z668 70),Z4089,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1510,(R u124 Z2268 124),(R Z2858 u115 115)⟩,⟨Z863,(R u1 Z1644 1),Z2378,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z1103 70),Z1851,(R Z2563 u58 58),Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z3658,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R u71 Z1155 71),(R u6 Z1912 6),(R u51 Z2613 51)⟩,⟨⟨Z553,Z3876,Z553,Z553⟩,(R u124 (R u91 Z1411 91) 124),(R u57 Z2070 57),Z2783⟩,⟨⟨(R u71 Z726 71),Z4114,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1534,Z2315,(R Z2909 u128 128)⟩,⟨(R u20 Z967 20),Z1704,(R Z2430 u107 107),Z3380⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3735,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1215 u72 72) u84 84),(R u70 Z1951 70),(R u20 Z2666 20)⟩,⟨⟨Z599,(R (R Z4022 u43 43) u107 107),Z599,Z599⟩,Z1466,Z2132,Z2803⟩,⟨⟨Z784,Z4135,Z784,Z784⟩,Z1569,Z2337,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨Z1037,(R Z1742 u66 66),Z2466,Z3439⟩⟩,⟨⟨⟨Z425,Z3780,Z425,Z425⟩,(R u121 Z1261 121),(R u71 Z1994 71),Z2733⟩,⟨⟨(R u6 Z638 6),Z4061,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1490,Z2223,(R u51 Z2824 51)⟩,⟨⟨(R u65 Z834 65),Z4164,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1615,Z2362,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u6 Z1073 6),Z1824,(R u57 (R u51 Z2503 51) 57),Z3524⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3829,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u91 Z1354 91),(R Z2033 u8 8),Z2758⟩,⟨⟨(R u70 Z676 70),Z4093,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1514,Z2278,(R Z2880 u64 64)⟩,⟨Z889,(R u1 Z1659 1),Z2384,Z3319⟩,⟨(R u7 Z1116 7),Z1866,Z2568,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3666,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u20 Z1168 20),(R u6 Z1923 6),(R u51 Z2618 51)⟩,⟨⟨Z559,Z3880,Z559,Z559⟩,(R u124 Z1420 124),(R u57 Z2083 57),Z2787⟩,⟨⟨(R u71 Z732 71),Z4119,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1544,(R Z2325 u125 125),(R u57 Z2921 57)⟩,⟨(R u20 Z976 20),(R Z1716 u2 2),Z2435,Z3386⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3756,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1226 57),(R u7 Z1965 7),(R u124 Z2690 124)⟩,⟨⟨Z610,Z4027,Z610,Z610⟩,(R Z1477 u125 125),(R Z2142 u58 58),(R u51 Z2807 51)⟩,⟨⟨(R Z790 u72 72),Z4142,(R Z790 u72 72),(R Z790 u72 72)⟩,(R u91 Z1573 91),Z2342,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨Z1045,Z1746,Z2483,Z3446⟩⟩,⟨⟨⟨Z437,Z3787,Z437,Z437⟩,(R Z1292 u58 58),(R u71 Z2002 71),Z2742⟩,⟨⟨(R u6 Z647 6),Z4079,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1494,Z2241,Z2840⟩,⟨Z845,Z1624,Z2367,(R (R Z3232 u61 61) u64 64)⟩,⟨(R u70 Z1089 70),Z1837,(R u121 Z2522 121),Z3563⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3833,(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R u91 Z1373 91) u123 123),Z2040,Z2762⟩,⟨⟨(R u7 Z688 7),Z4098,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1519,Z2291,(R Z2884 u64 64)⟩,⟨(R (R Z897 u66 66) u84 84),(R u65 Z1676 65),Z2392,Z3327⟩,⟨(R u7 Z1126 7),Z1879,Z2577,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3635,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1142 71),Z1890,(R Z2588 u122 122)⟩,⟨⟨(R u91 Z512 91),Z3854,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u20 Z1389 20),Z2049,Z2768⟩,⟨⟨(R u7 Z701 7),Z4104,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1526,(R Z2302 u61 61),Z2892⟩,⟨(R u91 Z935 91),(R u65 Z1685 65),Z2411,Z3339⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3708,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1187 u8 8),(R u70 Z1940 70),(R u51 (R u20 Z2651 20) 51)⟩,⟨⟨Z574,Z3885,Z574,Z574⟩,(R Z1451 u61 61),(R u121 Z2109 121),Z2793⟩,⟨⟨Z751,(R (R Z4125 u43 43) u107 107),Z751,Z751⟩,(R u91 Z1561 91),Z2330,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨Z1019,Z1725,Z2450,Z3415⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3761,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1249 121),(R u7 Z1974 7),Z2710⟩,⟨⟨Z619,Z4052,Z619,Z619⟩,Z1482,Z2158,Z2814⟩,⟨⟨(R u1 Z806 1),Z4149,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1584,Z2351,(R (R Z3182 u61 61) u64 64)⟩,⟨(R Z1055 u69 69),(R (R (R Z1796 u67 67) u107 107) u115 115),Z2488,Z3509⟩⟩,⟨⟨⟨Z453,Z3806,Z453,Z453⟩,Z1312,Z2016,(R Z2751 u125 125)⟩,⟨⟨(R u70 Z661 70),Z4085,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1502,Z2264,(R Z2854 u115 115)⟩,⟨(R u20 Z856 20),(R Z1637 u128 128),Z2374,Z3257⟩,⟨(R u70 Z1099 70),Z1848,Z2541,Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3652,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1150 71),(R Z1901 u69 69),(R Z2593 u122 122)⟩,⟨⟨Z550,Z3873,Z550,Z550⟩,(R u124 (R u91 Z1405 91) 124),(R Z2060 u72 72),Z2780⟩,⟨⟨(R u71 Z720 71),Z4111,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1531,Z2307,(R Z2906 u128 128)⟩,⟨(R u20 Z957 20),Z1696,Z2422,Z3375⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3715,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1210 u72 72) u84 84),(R u70 Z1947 70),Z2659⟩,⟨⟨Z580,Z4019,Z580,Z580⟩,Z1460,Z2121,Z2800⟩,⟨⟨(R Z760 u8 8),(R (R Z4131 u43 43) u107 107),(R Z760 u8 8),(R Z760 u8 8)⟩,(R u91 Z1565 91),Z2334,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z1032,Z1733,(R Z2460 u64 64),Z3433⟩⟩,⟨⟨⟨Z417,Z3775,Z417,Z417⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z1988 71),(R Z2722 u61 61)⟩,⟨⟨(R Z628 u69 69),Z4056,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1486,(R Z2167 u122 122),Z2820⟩,⟨⟨(R u65 Z828 65),Z4160,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1610 u64 64),Z2359,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u6 Z1063 6),Z1800,(R u57 Z2497 57),Z3519⟩⟩,⟨⟨⟨Z460,Z3826,Z460,Z460⟩,(R Z1320 u122 122),Z2023,Z2755⟩,⟨⟨(R u70 Z670 70),Z4090,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1511,(R u124 Z2269 124),Z2859⟩,⟨Z876,(R u1 Z1647 1),Z2379,(R (R Z3263 u123 123) u125 125)⟩,⟨Z1105,Z1852,(R Z2565 u58 58),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3661,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1156 71),(R u6 Z1918 6),(R u51 Z2615 51)⟩,⟨⟨Z554,Z3877,Z554,Z554⟩,Z1413,(R u57 Z2072 57),Z2784⟩,⟨⟨(R u71 Z727 71),Z4115,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1536,Z2317,(R Z2910 u128 128)⟩,⟨(R u20 Z969 20),Z1705,(R Z2431 u107 107),Z3382⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3746,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1216,Z1952,(R u124 Z2684 124)⟩,⟨⟨(R Z601 u5 5),Z4023,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1468,(R Z2138 u58 58),Z2804⟩,⟨⟨(R Z786 u72 72),Z4136,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1570,Z2339,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨Z1039,(R Z1743 u66 66),Z2468,Z3441⟩⟩,⟨⟨⟨Z431,Z3782,Z431,Z431⟩,Z1269,(R u71 Z1997 71),Z2736⟩,⟨⟨(R u6 Z641 6),Z4062,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1491,Z2234,Z2834⟩,⟨⟨(R u65 Z835 65),Z4167,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1616,Z2363,(R (R Z3210 u122 122) u128 128)⟩,⟨(R u6 Z1074 6),Z1825,(R u57 Z2505 57),Z3543⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3830,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R u91 Z1370 91) u123 123),(R Z2034 u8 8),Z2759⟩,⟨⟨(R u70 Z677 70),Z4094,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1516,Z2280,(R Z2881 u64 64)⟩,⟨(R (R Z892 u66 66) u84 84),(R u65 Z1670 65),Z2385,Z3320⟩,⟨(R u7 Z1118 7),Z1869,Z2570,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3684,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u20 Z1170 20),(R u6 Z1924 6),(R u51 Z2619 51)⟩,⟨⟨Z560,Z3881,Z560,Z560⟩,Z1428,(R u121 Z2096 121),Z2788⟩,⟨⟨Z739,Z4121,Z739,Z739⟩,Z1549,(R Z2326 u125 125),(R u57 Z2922 57)⟩,⟨(R u20 Z977 20),(R Z1718 u2 2),Z2436,Z3388⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3757,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1234 57),(R u7 Z1967 7),(R (R Z2696 u84 84) u115 115)⟩,⟨⟨Z612,Z4028,Z612,Z612⟩,(R Z1478 u125 125),(R Z2143 u58 58),Z2808⟩,⟨⟨Z792,Z4143,Z792,Z792⟩,Z1575,Z2343,Z3158⟩,⟨Z1048,(R u51 Z1749 51),(R Z2484 u128 128),Z3469⟩⟩,⟨⟨⟨Z440,Z3789,Z440,Z440⟩,(R Z1293 u58 58),(R u71 Z2003 71),Z2745⟩,⟨⟨(R u6 Z648 6),(R (R Z4080 u43 43) u107 107),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1496,(R (R Z2248 u43 43) u60 60),Z2841⟩,⟨(R u20 Z847 20),Z1625,Z2368,(R (R Z3233 u61 61) u64 64)⟩,⟨(R u70 Z1091 70),Z1839,(R u121 Z2523 121),Z3564⟩⟩,⟨⟨⟨Z474,Z3835,Z474,Z474⟩,(R (R u91 Z1374 91) u123 123),Z2042,Z2764⟩,⟨⟨(R u7 Z694 7),Z4100,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1520,(R Z2297 u61 61),(R Z2885 u64 64)⟩,⟨Z898,(R u65 Z1679 65),Z2396,Z3328⟩,⟨(R u7 Z1127 7),Z1880,Z2579,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1144 71),Z1892,(R Z2589 u122 122)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3861,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u20 Z1392 20),Z2051,Z2770⟩,⟨⟨(R u7 Z706 7),Z4106,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1528,Z2303,Z2897⟩,⟨(R (R (R Z947 u67 67) u84 84) u115 115),Z1687,Z2412,Z3341⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3710,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1193,(R u70 Z1941 70),(R u51 Z2653 51)⟩,⟨⟨Z577,Z3886,Z577,Z577⟩,(R Z1453 u61 61),(R Z2112 u107 107),Z2794⟩,⟨⟨Z752,(R (R Z4127 u43 43) u107 107),Z752,Z752⟩,Z1562,Z2331,(R u121 Z2942 121)⟩,⟨Z1022,Z1727,(R Z2456 u64 64),Z3417⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3762,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1251 121),(R u7 Z1976 7),Z2712⟩,⟨⟨Z622,(R (R Z4053 u43 43) u107 107),Z622,Z622⟩,Z1483,Z2161,Z2815⟩,⟨⟨(R u65 Z821 65),Z4151,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1587,Z2356,(R (R Z3183 u58 58) u61 61)⟩,⟨(R Z1056 u69 69),(R (R (R Z1797 u67 67) u107 107) u115 115),(R u57 (R u51 Z2490 51) 57),Z3510⟩⟩,⟨⟨⟨Z454,Z3816,Z454,Z454⟩,(R Z1317 u122 122),Z2017,(R Z2752 u125 125)⟩,⟨⟨(R u70 Z664 70),Z4086,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1508,(R u124 Z2265 124),(R Z2855 u115 115)⟩,⟨(R u20 Z858 20),(R Z1638 u128 128),Z2376,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z1100 70),Z1849,Z2547,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),Z3653,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u71 Z1152 71),Z1905,(R u51 Z2595 51)⟩,⟨⟨Z551,Z3874,Z551,Z551⟩,(R u91 Z1407 91),(R Z2061 u72 72),Z2781⟩,⟨⟨(R u71 Z721 71),Z4112,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1532,Z2309,(R Z2907 u128 128)⟩,⟨(R u20 Z962 20),Z1698,Z2424,Z3376⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3725,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1212 u72 72) u84 84),(R u70 Z1949 70),(R u20 Z2660 20)⟩,⟨⟨Z587,Z4020,Z587,Z587⟩,Z1462,Z2124,Z2801⟩,⟨⟨Z777,Z4132,Z777,Z777⟩,(R u91 Z1566 91),Z2335,(R u57 (R u51 Z3010 51) 57)⟩,⟨Z1034,Z1736,(R Z2461 u64 64),Z3434⟩⟩,⟨⟨⟨Z421,Z3776,Z421,Z421⟩,(R u121 (R u91 Z1258 91) 121),(R u71 Z1991 71),Z2727⟩,⟨⟨(R Z631 u69 69),Z4058,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1487,(R Z2168 u122 122),Z2821⟩,⟨⟨(R u65 Z830 65),Z4161,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1612 u64 64),Z2360,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u6 Z1067 6),Z1804,(R u57 (R u51 Z2499 51) 57),Z3521⟩⟩,⟨⟨⟨Z463,Z3827,Z463,Z463⟩,(R Z1321 u122 122),Z2025,Z2756⟩,⟨⟨(R u70 Z673 70),Z4091,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1512,(R Z2271 u107 107),Z2860⟩,⟨Z878,(R u1 Z1653 1),Z2381,Z3317⟩,⟨Z1110,Z1858,(R Z2566 u58 58),Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3663,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1158,(R u6 Z1920 6),(R u51 Z2616 51)⟩,⟨⟨Z556,Z3878,Z556,Z556⟩,(R u124 Z1414 124),(R u57 Z2074 57),Z2785⟩,⟨⟨(R u71 Z729 71),Z4116,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1538,Z2320,(R Z2911 u128 128)⟩,⟨(R u20 Z973 20),Z1707,(R Z2433 u107 107),Z3384⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3749,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1223 57),Z1958,Z2685⟩,⟨⟨(R Z602 u5 5),Z4024,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1471,(R Z2140 u58 58),Z2805⟩,⟨⟨(R Z787 u72 72),Z4138,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u91 Z1571 91),Z2340,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨Z1041,(R Z1744 u66 66),Z2472,Z3443⟩⟩,⟨⟨⟨Z433,Z3784,Z433,Z433⟩,Z1275,(R u71 Z1999 71),Z2738⟩,⟨⟨(R u6 Z642 6),Z4077,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1492,Z2236,Z2835⟩,⟨(R u65 Z837 65),Z1618,Z2365,Z3211⟩,⟨(R u6 Z1077 6),Z1828,(R u57 Z2506 57),Z3546⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3831,(R Z471 u66 66),(R Z471 u66 66)⟩,(R (R u91 Z1371 91) u123 123),Z2038,Z2760⟩,⟨⟨(R u70 Z679 70),Z4095,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1517,Z2283,Z2882⟩,⟨(R (R Z894 u66 66) u84 84),(R u65 Z1673 65),Z2386,Z3321⟩,⟨(R u7 Z1120 7),(R Z1874 u5 5),Z2571,Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3689,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u20 Z1174 20),(R u6 Z1925 6),Z2647⟩,⟨⟨Z565,Z3882,Z565,Z565⟩,Z1433,(R u121 Z2098 121),Z2790⟩,⟨⟨Z745,Z4122,Z745,Z745⟩,Z1550,(R Z2327 u125 125),(R u57 Z2926 57)⟩,⟨Z1004,Z1720,Z2437,Z3390⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3758,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1235 57),(R u7 Z1968 7),Z2700⟩,⟨⟨Z613,Z4049,Z613,Z613⟩,(R Z1479 u125 125),Z2150,Z2810⟩,⟨⟨(R u1 Z795 1),Z4145,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1576,Z2345,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z1051 u69 69),(R u51 Z1752 51),(R Z2485 u128 128),Z3470⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3801,(R Z442 u2 2),(R Z442 u2 2)⟩,(R Z1294 u58 58),(R u71 Z2004 71),(R Z2747 u125 125)⟩,⟨⟨(R u6 Z650 6),Z4081,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1497,(R u124 Z2261 124),Z2846⟩,⟨(R u20 Z849 20),Z1634,Z2369,(R (R Z3234 u61 61) u64 64)⟩,⟨(R u70 Z1093 70),Z1841,(R u121 Z2531 121),Z3566⟩⟩,⟨⟨⟨(R (R (R Z500 u3 3) u27 27) u43 43),Z3837,(R (R (R Z500 u3 3) u27 27) u43 43),(R (R (R Z500 u3 3) u27 27) u43 43)⟩,Z1375,Z2043,Z2765⟩,⟨⟨(R u7 Z695 7),Z4101,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1522,(R Z2299 u61 61),Z2886⟩,⟨(R u51 (R u20 Z902 20) 51),(R u65 Z1681 65),Z2398,Z3333⟩,⟨(R u7 Z1130 7),Z1883,Z2580,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1833887 ok1833887)
