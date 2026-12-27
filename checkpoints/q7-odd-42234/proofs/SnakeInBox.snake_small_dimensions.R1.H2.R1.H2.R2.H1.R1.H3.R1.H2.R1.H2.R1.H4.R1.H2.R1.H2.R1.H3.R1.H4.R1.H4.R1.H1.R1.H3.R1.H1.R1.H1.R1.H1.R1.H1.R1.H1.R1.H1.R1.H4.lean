import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 17249018049) (lf 286739) (lf 286739)) (node (lf 102815948431523) (lf 1638472) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 140202833862863)) (node (node (lf 117108525703317) (lf 3375401) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766697) (lf 128657491050586) (lf 106114751766697) (lf 106114751766697)) (lf 13490495625) (lf 125909316706469)) (node (node (lf 4093878299) (lf 3277139) (lf 4093878299) (lf 4093878299)) (lf 1531963) (lf 14027448525) (lf 15906726117)) (node (node (lf 11476983971) (lf 3539321) (lf 11476983971) (lf 11476983971)) (lf 9298010295745849426076) (lf 8265118743802991411352) (lf 16510632114))) (node (node (node (lf 368669) (lf 3514795) (lf 368669) (lf 368669)) (node (lf 4094042157) (lf 123157785346106) (lf 4094042157) (lf 4094042157)) (lf 125907571876035) (lf 193520556818512)) (node (node (lf 86871620378770) (lf 3162419) (lf 86871620378770) (lf 86871620378770)) (node (lf 12550824083) (lf 136354877866086) (lf 12550824083) (lf 12550824083)) (lf 129207314800843) (lf 15504023753)) (node (node (lf 2214846491) (lf 3277151) (lf 2214846491) (lf 2214846491)) (lf 105016045559963) (lf 102157552558725185994768402) (lf 9298226494919463764140)) (node (node (lf 99517145063587) (lf 3539327) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117023) (lf 122060489179290) (lf 16712130745))) (node (node (node (lf 1543675923) (lf 3293455) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 138551351017536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151028807) (lf 123709622460577)) (node (node (lf 88520954929301) (lf 3408193) (lf 88520954929301) (lf 88520954929301)) (lf 101716973625493) (lf 14027432133) (lf 1117019166727536808)) (node (node (lf 14966579355) (lf 3359079) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 1540282755446259734) (lf 17114718439)) (node (node (lf 1324114368627269666) (lf 139648178307096) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 11806208975238779568160) (lf 16980287645) (lf 69826438225983))) (node (node (node (lf 46730922074131) (lf 3162395) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226795) (lf 126458065109076) (lf 12819226795) (lf 12819226795)) (lf 1035941177416278210) (lf 15369789603)) (node (node (lf 102815008792731) (lf 3424585) (lf 102815008792731) (lf 102815008792731)) (lf 66524279021593) (lf 14027448523) (lf 1071986469458690250)) (node (node (lf 106113677893785) (lf 3309935) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665325) (lf 123709622509769) (lf 1958097)) (node (node (lf 11342766217) (lf 1474612) (lf 11342766217) (lf 11342766217)) (lf 9445602264933595480224) (lf 69825498701855) (lf 141304359002361)))) (node (node (node (node (lf 1335443) (lf 3162371) (lf 1335443) (lf 1335443)) (node (lf 129204361715875) (lf 1835104) (lf 129204361715875) (lf 129204361715875)) (lf 1613893) (lf 122610245099679)) (node (node (lf 954848893111279762) (lf 3522857) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 864788446912544936) (lf 125359358771296) (lf 864788446912544936) (lf 864788446912544936)) (lf 58829979623499) (lf 1062975421309026468)) (node (node (lf 10478020867438799962132) (lf 3473749) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 33539064487963) (lf 15101206733) (lf 139104127639781)) (node (node (lf 8338730055520019054755) (lf 3391869) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244511) (lf 9150593986187708924056) (lf 17114783975))) (node (node (node (lf 1417373) (lf 3211529) (lf 1417373) (lf 1417373)) (node (lf 7315365933) (lf 136351925076026) (lf 7315365933) (lf 7315365933)) (lf 117111747322053) (lf 193520556703776)) (node (node (lf 1253401) (lf 3424565) (lf 1253401) (lf 1253401)) (node (lf 33538661834773) (lf 138554169589866) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173398221003) (lf 1892521)) (node (node (lf 2080595991) (lf 3408225) (lf 2080595991) (lf 2080595991)) (lf 105015911276699) (lf 186922681647124) (lf 61030076833839)) (node (node (lf 99517413531813) (lf 102264782405656) (lf 99517413531813) (lf 99517413531813)) (lf 1144019871287689390) (lf 15101288605) (lf 1153058410315055288))) (node (node (node (lf 1812127763) (lf 3227925) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 119860189937736) (lf 4228259887) (lf 4228259887)) (lf 12027664488512367419458) (lf 7181475939)) (node (node (lf 6789122479188201341064) (lf 3391811) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846776247694688404) (lf 1941709) (lf 61030076801099)) (node (node (lf 8191210140627843104918) (lf 3506535) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221977645) (lf 135804250415255) (lf 17114718383)) (node (node (lf 126455515512999) (lf 105564391079976) (lf 126455515512999) (lf 126455515512999)) (lf 106115691421873) (lf 1135030266031079580) (lf 1720444884026638398))) (node (node (node (lf 46731190542357) (lf 3490077) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 139652204838996) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 15772442819)) (node (node (lf 120409073885339) (lf 3162443) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 13893198023) (lf 1071985919098699946)) (node (node (lf 1008894837821505688) (lf 3391859) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 139100906021021) (lf 119311441666201) (lf 1941681)) (node (node (lf 12416589993) (lf 116560312827956) (lf 12416589993) (lf 12416589993)) (lf 4765294659) (lf 69825364451407) (lf 17249067257)))) (node (node (node (node (lf 1122313) (lf 3227907) (lf 1122313) (lf 1122313)) (node (lf 1053937981860438178) (lf 2031736) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042021443) (lf 140202699579551)) (node (node (lf 47830433718291) (lf 3309867) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187603) (lf 138553498501216) (lf 3557187603) (lf 3557187603)) (lf 12175328513094859710530) (lf 1612349146651181094)) (node (node (lf 1286299) (lf 3408215) (lf 1286299) (lf 1286299)) (lf 32439015923739) (lf 6107603027) (lf 139104127639725)) (node (node (lf 55528894275619) (lf 3506557) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705583) (lf 1558297154224275482) (lf 2039929))) (node (node (node (lf 647199) (lf 3244301) (lf 647199) (lf 647199)) (node (lf 12684992683) (lf 116561118134336) (lf 12684992683) (lf 12684992683)) (lf 1026932878649893058) (lf 123710025179345)) (node (node (lf 31338296188951) (lf 3359035) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363464596172608782356) (lf 139654889193596) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315497035) (lf 1876137)) (node (node (lf 6375596055) (lf 3228003) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 14564368533) (lf 69826438291503)) (node (node (lf 1026915284316102818) (lf 117657945423896) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1144019321196232862) (lf 16980336845) (lf 25502392380))) (node (node (node (lf 10134659219) (lf 3211543) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 128656283091016) (lf 7449468971) (lf 7449468971)) (lf 118210990497987) (lf 6913024067)) (node (node (lf 7969822190145161576584) (lf 3227973) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953542169) (lf 6376005711) (lf 13355938164705535279146)) (node (node (lf 35736342732825) (lf 3457387) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311901) (lf 999917878962077846) (lf 140203773485263)) (node (node (lf 26940786647049) (lf 119858042454056) (lf 26940786647049) (lf 26940786647049)) (lf 141300197744825) (lf 53332690034775) (lf 140204310388927))) (node (node (node (lf 10182981046451145187346) (lf 3293473) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35737416622121) (lf 126458199326806) (lf 35737416622121) (lf 35737416622121)) (lf 1477220814650114056) (lf 59930162520133)) (node (node (lf 120409073868947) (lf 3293515) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184553) (lf 16040714439) (lf 59930565189677)) (node (node (lf 2885984291) (lf 3539315) (lf 2885984291) (lf 2885984291)) (lf 139101174472877) (lf 123709622493337) (lf 1153052362329948336)) (node (node (lf 58827831877675) (lf 125356405981236) (lf 58827831877675) (lf 58827831877675)) (lf 5033746499) (lf 105784551419033653416149022) (lf 17249067201)))) (node (node (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703019) (lf 109963645616186) (lf 3288703019) (lf 3288703019)) (lf 55531042086981) (lf 9371954918371161129118)) (node (node (lf 87421443301523) (lf 3211569) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550840499) (lf 136354743648356) (lf 12550840499) (lf 12550840499)) (lf 129206375243971) (lf 15503777959)) (node (node (lf 12684861589) (lf 3359067) (lf 12684861589) (lf 12684861589)) (lf 11584825526706189451290) (lf 5839151171) (lf 16980484301)) (node (node (lf 55528894341157) (lf 3408255) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405487) (lf 14967070923) (lf 25233924152))) (node (node (node (lf 1695903) (lf 3162383) (lf 1695903) (lf 1695903)) (node (lf 15906250925) (lf 125357211287616) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 17248821465)) (node (node (lf 10330428900450345598996) (lf 3277117) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101716973740181) (lf 14027432139) (lf 2040009)) (node (node (lf 12819112095) (lf 3424613) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 52232641470535) (lf 16040943847)) (node (node (lf 1368103) (lf 126454038577176) (lf 1368103) (lf 1368103)) (lf 35738356228129) (lf 15101239453) (lf 17249050813))) (node (node (node (lf 12013756563) (lf 3408153) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 117661971955796) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 106993846205060452603936802)) (node (node (lf 50031738740763) (lf 3227975) (lf 50031738740763) (lf 50031738740763)) (lf 66524279119897) (lf 7449731147) (lf 131407411962059)) (node (node (lf 10625612834976808796184) (lf 3309933) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115557187765) (lf 123709622509781) (lf 9372022478413690945710)) (node (node (lf 10920724719606218145800) (lf 128654135607336) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115288670369) (lf 53332690001999) (lf 1153061708850118846))) (node (node (node (lf 117108257235091) (lf 3195173) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783085) (lf 139652339056726) (lf 106114751783085) (lf 106114751783085)) (lf 110514274869385) (lf 1603336999258325028)) (node (node (lf 981886983818403986) (lf 3244369) (lf 981886983818403986) (lf 981886983818403986)) (lf 1116998273120764072) (lf 53331750412361) (lf 68726792429613)) (node (node (lf 6644129827) (lf 3424633) (lf 6644129827) (lf 6644129827)) (lf 7084401006900703232156) (lf 136904298930377) (lf 203416228479026)) (node (node (lf 10994736874783114616866) (lf 138550545711156) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97322144410151951708749891) (lf 123710025195679) (lf 17249050849))))) (node (node (node (node (node (lf 548883) (lf 141303956119745) (lf 548883) (lf 548883)) (node (lf 129204227498147) (lf 1736788) (lf 129204227498147) (lf 129204227498147)) (lf 15235342531) (lf 140202833862815)) (node (node (lf 117110136316053) (lf 3408169) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686313) (lf 136354072559706) (lf 11879686313) (lf 11879686313)) (lf 7969930299079227113608) (lf 15906676933)) (node (node (lf 2214830101) (lf 3375445) (lf 2214830101) (lf 2214830101)) (lf 34638710399027) (lf 14027448521) (lf 16980484331)) (node (node (lf 12013854883) (lf 3187075) (lf 12013854883) (lf 12013854883)) (lf 9298023808193998979228) (lf 9150593986187843240088) (lf 17114800375))) (node (node (node (lf 630813) (lf 3547567) (lf 630813) (lf 630813)) (node (lf 7315267629) (lf 125356808634426) (lf 7315267629) (lf 7315267629)) (lf 117111747289283) (lf 193520556818464)) (node (node (lf 117657945956498) (lf 3195187) (lf 117657945956498) (lf 117657945956498)) (node (lf 837768498751226002) (lf 138553901154406) (lf 837768498751226002) (lf 837768498751226002)) (lf 129207314768067) (lf 15504023721)) (node (node (lf 2214846487) (lf 3318163) (lf 2214846487) (lf 2214846487)) (lf 103916399648939) (lf 1744981) (lf 1957999)) (node (node (lf 99517413499043) (lf 92369177608216) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866543) (lf 15101288661) (lf 17249018041))) (node (node (node (lf 1812111379) (lf 3326223) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 139650862661696) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 9445746397715736690848)) (node (node (lf 101715094462613) (lf 3440961) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163571364) (lf 1712333) (lf 1925227)) (node (node (lf 12819095703) (lf 3408231) (lf 12819095703) (lf 12819095703)) (lf 68723570860085) (lf 12617996332616565440534) (lf 16040911055)) (node (node (lf 127005338427555) (lf 98967321215016) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238511067168) (lf 1135030266031145164) (lf 210015244632158))) (node (node (node (lf 46731190509587) (lf 3195163) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452267) (lf 128657088397396) (lf 16040452267) (lf 16040452267)) (lf 1035945575462789314) (lf 15772475619)) (node (node (lf 120407194837147) (lf 3457353) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703145) (lf 14027448519) (lf 1071986469458690218)) (node (node (lf 123708011454621) (lf 3342703) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665309) (lf 136904298930391) (lf 1958065)) (node (node (lf 11879653541) (lf 102266661453876) (lf 11879653541) (lf 11879653541)) (lf 9445602264933327044768) (lf 52232909938767) (lf 17249067261)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 129205167055019) (lf 1867876) (lf 129205167055019) (lf 129205167055019)) (lf 46734143692867) (lf 140202699612367)) (node (node (lf 954862087519248530) (lf 3162411) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466419) (lf 126458870415456) (lf 1466419) (lf 1466419)) (lf 58829979639883) (lf 1892455)) (node (node (lf 10805813403) (lf 3490133) (lf 10805813403) (lf 10805813403)) (lf 34638576115755) (lf 15101206729) (lf 130307900350669)) (node (node (lf 1351717) (lf 3416479) (lf 1351717) (lf 1351717)) (lf 69823350956091) (lf 1794139) (lf 17114783959))) (node (node (node (lf 1679517) (lf 3227913) (lf 1679517) (lf 1679517)) (node (lf 90673421238059478307651620) (lf 138550948364346) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125908377215173) (lf 15101321425)) (node (node (lf 18143619768341) (lf 3473717) (lf 18143619768341) (lf 18143619768341)) (node (lf 29140480991253) (lf 139653681234026) (lf 29140480991253) (lf 29140480991253)) (lf 1679437) (lf 16711999689)) (node (node (lf 4228112411) (lf 3440993) (lf 4228112411) (lf 4228112411)) (lf 105015911211163) (lf 1531270608053633044) (lf 69826438324303)) (node (node (lf 125906229469349) (lf 105563317338136) (lf 125906229469349) (lf 125906229469349)) (lf 1144019871287689374) (lf 14698586317) (lf 2072701))) (node (node (node (lf 3422740499) (lf 3277077) (lf 3422740499) (lf 3422740499)) (node (lf 7449485359) (lf 123158724870216) (lf 7449485359) (lf 7449485359)) (lf 12027736546106405347394) (lf 6778806339)) (node (node (lf 7969714099905612644488) (lf 3490115) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 1695823) (lf 61030076801067)) (node (node (lf 1318945) (lf 3359083) (lf 1318945) (lf 1318945)) (lf 35738221977629) (lf 122609976533143) (lf 140203773485287)) (node (node (lf 126455515504802) (lf 109962437656616) (lf 126455515504802) (lf 126455515504802)) (lf 141300197744829) (lf 1135026967093543068) (lf 1720444884026638398))) (node (node (node (lf 46732801155093) (lf 3178785) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 119861129461846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120453701) (lf 15772442787)) (node (node (lf 102815008776339) (lf 3195211) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280873) (lf 14966972619) (lf 1941613)) (node (node (lf 1008911880453079196) (lf 3424627) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557138605) (lf 136903762043033) (lf 2105553)) (node (node (lf 12416524425) (lf 117659824472116) (lf 12416524425) (lf 12416524425)) (lf 5033730115) (lf 69825364451359) (lf 141304358969569)))) (node (node (node (node (lf 40134926082057) (lf 3260675) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944578930204834) (lf 2064508) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 46734412161093) (lf 9371954918371161194702)) (node (node (lf 47830836387863) (lf 3457325) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959840803) (lf 139653010145376) (lf 3959840803) (lf 3959840803)) (lf 12175328519692063703115) (lf 1612345298024710182)) (node (node (lf 10805813397) (lf 3424599) (lf 10805813397) (lf 10805813397)) (lf 11584834534455804051498) (lf 5704933443) (lf 16980484325)) (node (node (lf 29140078370853) (lf 3539325) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705567) (lf 1558297154224209946) (lf 3080313))) (node (node (node (lf 647215) (lf 3260685) (lf 647215) (lf 647215)) (node (lf 15906218155) (lf 117660629778496) (lf 15906218155) (lf 15906218155)) (lf 1026937276696404162) (lf 123710025113761)) (node (node (lf 31337759301641) (lf 3391803) (lf 31337759301641) (lf 31337759301641)) (lf 11363446580124630417428) (lf 5436448837) (lf 16711983305)) (node (node (lf 6375858207) (lf 3309923) (lf 6375858207) (lf 6375858207)) (lf 846779546229620890) (lf 14295802005) (lf 13503516619794991923246)) (node (node (lf 1026919682362613922) (lf 119856968712216) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1581121) (lf 16980336797) (lf 208915598770236))) (node (node (node (lf 10403094675) (lf 3227927) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 136352864600136) (lf 4228243495) (lf 4228243495)) (lf 118211393167559) (lf 6913024035)) (node (node (lf 7969822190145161560200) (lf 3342661) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023605) (lf 7449747535) (lf 13355929156955920744490)) (node (node (lf 53328528777241) (lf 3178861) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810925) (lf 1108007568621101206) (lf 140203773485231)) (node (node (lf 89462576903014139050622984) (lf 123156577386536) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691323553) (lf 53332690034767) (lf 140204310257855))) (node (node (node (lf 10182981059645553156114) (lf 3359011) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 35737416605737) (lf 128657222615126) (lf 35737416605737) (lf 35737416605737)) (lf 1477224663142154248) (lf 59930162274341)) (node (node (lf 837756402579759250) (lf 3342667) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184537) (lf 16040845519) (lf 68726792478797)) (node (node (lf 6644080675) (lf 3252619) (lf 6644080675) (lf 6644080675)) (lf 139101174472861) (lf 136903762026697) (lf 811091)) (node (node (lf 58827831894059) (lf 126455917625396) (lf 58827831894059) (lf 58827831894059)) (lf 5570617411) (lf 123710025195735) (lf 141304358772929)))) (node (node (node (node (lf 11275534473) (lf 3416479) (lf 11275534473) (lf 11275534473)) (node (lf 3020251173) (lf 116560715481146) (lf 3020251173) (lf 3020251173)) (lf 11953868503918762827842) (lf 9371954918370892693662)) (node (node (lf 118207768879251) (lf 3244337) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170915) (lf 138553766936676) (lf 12148170915) (lf 12148170915)) (lf 129207314784459) (lf 9076870067985174806694)) (node (node (lf 1286293) (lf 3391835) (lf 1286293) (lf 1286293)) (lf 11584834533905444192282) (lf 5839151123) (lf 16980484269)) (node (node (lf 10773132750418941878306) (lf 3441023) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115691405471) (lf 14967070875) (lf 25233924152))) (node (node (node (lf 1695919) (lf 3211535) (lf 1695919) (lf 1695919)) (node (lf 12684992677) (lf 126456722931776) (lf 12684992677) (lf 12684992677)) (lf 47833655337027) (lf 15101272225)) (node (node (lf 10330428896601853558792) (lf 3277119) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103915996995749) (lf 13758980293) (lf 2039977)) (node (node (lf 14966595743) (lf 3457381) (lf 14966595743) (lf 14966595743)) (lf 35738222026797) (lf 1540282755446358086) (lf 17114718443)) (node (node (lf 56627600613411) (lf 128653061865496) (lf 56627600613411) (lf 56627600613411)) (lf 35738356162593) (lf 16980385997) (lf 16980484285))) (node (node (node (lf 801725406134829203) (lf 3424537) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879702695) (lf 119860995244116) (lf 11879702695) (lf 11879702695)) (lf 127008023044291) (lf 15504023779)) (node (node (lf 50031738707987) (lf 3342663) (lf 50031738707987) (lf 50031738707987)) (lf 35737953443865) (lf 6375989319) (lf 131407411962027)) (node (node (lf 10625756950164884652056) (lf 3342701) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115557187757) (lf 119311441764553) (lf 1958125)) (node (node (lf 10920724719606218129416) (lf 136350717116456) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 7121298999747529801888) (lf 69825498701911) (lf 1153061708849987774))) (node (node (node (lf 99516339626131) (lf 3211559) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702701) (lf 123159932829786) (lf 11879702701) (lf 11879702701)) (lf 14564270279) (lf 1603340847750348836)) (node (node (lf 1286173) (lf 3260753) (lf 1286173) (lf 1286173)) (lf 1116998273120764056) (lf 53331750395977) (lf 13429720636300764741676)) (node (node (lf 87650737709102135901454371) (lf 3449251) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9298023808194401697964) (lf 123709622395033) (lf 2023651)) (node (node (lf 10994736881380318609451) (lf 139650057355316) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13356277955) (lf 123710025162959) (lf 17249050817))))) (node (node (node (node (node (lf 548899) (lf 17248821441) (lf 548899) (lf 548899)) (node (lf 129205167038635) (lf 1753174) (lf 129205167038635) (lf 129205167038635)) (lf 15235375299) (lf 122610245099727)) (node (node (lf 117110136348821) (lf 3424553) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460909) (lf 138553095848026) (lf 12953460909) (lf 12953460909)) (lf 1663051) (lf 15906676901)) (node (node (lf 4093911069) (lf 3391829) (lf 4093911069) (lf 4093911069)) (lf 34638710399019) (lf 15101206735) (lf 15906726093)) (node (node (lf 12013887651) (lf 3219847) (lf 12013887651) (lf 12013887651)) (lf 1564735) (lf 9150562459341049888920) (lf 16712130791))) (node (node (node (lf 630829) (lf 3383707) (lf 630829) (lf 630829)) (node (lf 4094009381) (lf 126456320278586) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 1585320401457250336)) (node (node (lf 117658348617879) (lf 3375413) (lf 117658348617879) (lf 117658348617879)) (node (lf 1482805) (lf 139653412798566) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 2040039)) (node (node (lf 4228128799) (lf 3342687) (lf 4228128799) (lf 4228128799)) (lf 103916399648923) (lf 46734814781461) (lf 69826438324327)) (node (node (lf 125905692565667) (lf 98966247473176) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866527) (lf 15101288653) (lf 141303956054201))) (node (node (node (lf 3422724115) (lf 3178773) (lf 3422724115) (lf 3422724115)) (node (lf 3288719403) (lf 116561655005256) (lf 3288719403) (lf 3288719403)) (lf 56630687883331) (lf 1859683)) (node (node (lf 101715631349911) (lf 3522881) (lf 101715631349911) (lf 101715631349911)) (lf 846777897163571348) (lf 1679557) (lf 61030211084363)) (node (node (lf 14966579351) (lf 3424615) (lf 14966579351) (lf 14966579351)) (lf 68723570860077) (lf 122610110881991) (lf 16040911023)) (node (node (lf 95668787273890) (lf 1376296) (lf 95668787273890) (lf 95668787273890)) (lf 11806208974138999439392) (lf 1008926177527169180) (lf 210015244632126))) (node (node (node (lf 46732801122323) (lf 3244315) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 136353669906516) (lf 12819226791) (lf 12819226791)) (lf 1035945575865450695) (lf 15504007363)) (node (node (lf 102814874558611) (lf 3490121) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703129) (lf 14966989007) (lf 1071986469458493610)) (node (node (lf 123708011454617) (lf 3482023) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021045) (lf 123709622509721) (lf 2105581)) (node (node (lf 12416524453) (lf 105565196386356) (lf 12416524453) (lf 12416524453)) (lf 9445602263833815416992) (lf 69825364451415) (lf 141304359002337)))) (node (node (node (node (lf 1597603) (lf 3195139) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 1884262) (lf 129205167022243) (lf 129205167022243)) (lf 55530236715075) (lf 140202699612319)) (node (node (lf 954862087519273109) (lf 3195179) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3959857203) (lf 128657893703776) (lf 3959857203) (lf 3959857203)) (lf 58829979607107) (lf 61029808365639)) (node (node (lf 10537361557) (lf 3539285) (lf 10537361557) (lf 10537361557)) (lf 34638576115739) (lf 1008921229322191048) (lf 130307900350637)) (node (node (lf 29139809902627) (lf 3441021) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956079) (lf 52232909905947) (lf 16577781975))) (node (node (node (lf 1679533) (lf 3178765) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 139650460008506) (lf 11879686315) (lf 11879686315)) (lf 125908377247941) (lf 17248821471)) (node (node (lf 31337759301653) (lf 3506485) (lf 31337759301653) (lf 31337759301653)) (node (lf 33538661720085) (lf 138555109113976) (lf 33538661720085) (lf 33538661720085)) (lf 5436448843) (lf 2040037)) (node (node (lf 6375596059) (lf 3490145) (lf 6375596059) (lf 6375596059)) (lf 855787295844221098) (lf 186922681532436) (lf 69826438324271)) (node (node (lf 125906229502117) (lf 109961363914776) (lf 125906229502117) (lf 125906229502117)) (lf 9371810785588751483038) (lf 16980336853) (lf 25502392428))) (node (node (node (lf 5570224147) (lf 3293461) (lf 5570224147) (lf 5570224147)) (node (lf 3154468903) (lf 125357748158536) (lf 3154468903) (lf 3154468903)) (lf 12027736550504854511682) (lf 6778806307)) (node (node (lf 7969822190145161576596) (lf 3178821) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 5436465227) (lf 13355938164705535475786)) (node (node (lf 53328528793625) (lf 3391851) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311925) (lf 135804116066455) (lf 131407411994831)) (node (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 1135030265628426396) (lf 141304358953151))) (node (node (node (lf 46732801187861) (lf 3211553) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 123159664394326) (lf 1450033) (lf 1450033)) (lf 44535120453641) (lf 8634112179769926238370)) (node (node (lf 120407194820755) (lf 3244363) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 16040714443) (lf 68726792478821)) (node (node (lf 1008911880453062808) (lf 3473779) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 106115557138589) (lf 123709622493385) (lf 2105521)) (node (node (lf 6789194545579406164104) (lf 119858847760436) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570601027) (lf 69825364418639) (lf 141304358969537)))) (node (node (node (node (lf 145138219417609) (lf 3293443) (lf 145138219417609) (lf 145138219417609)) (node (lf 1053944579064422562) (lf 2080894) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530505183301) (lf 8265145767599913156766)) (node (node (lf 1252017190694215698) (lf 3522861) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 3959840787) (lf 126459138850916) (lf 3959840787) (lf 3959840787)) (lf 129206509478091) (lf 1612349146650951718)) (node (node (lf 12684894365) (lf 3473751) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051482) (lf 5704933395) (lf 15906676941)) (node (node (lf 55528357437477) (lf 3359103) (lf 55528357437477) (lf 55528357437477)) (lf 11732417495893935505438) (lf 1558295504352788506) (lf 25233924152))) (node (node (node (lf 148439304618014) (lf 3293453) (lf 148439304618014) (lf 148439304618014)) (node (lf 11879686309) (lf 119859653066816) (lf 11879686309) (lf 11879686309)) (lf 1026937276964839618) (lf 141302345490593)) (node (node (lf 18143619751945) (lf 3440955) (lf 18143619751945) (lf 18143619751945)) (lf 11363464594523139899412) (lf 7315529805) (lf 16711983273)) (node (node (lf 10805829787) (lf 3375461) (lf 10805829787) (lf 10805829787)) (lf 855786745484361882) (lf 118761551593620) (lf 13503584176538449985582)) (node (node (lf 1026919682631049378) (lf 123155503644696) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738356260921) (lf 15101239501) (lf 208915598770236))) (node (node (node (lf 10403111059) (lf 3277079) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 138551887888456) (lf 7449468967) (lf 7449468967)) (lf 127008023060679) (lf 7181459523)) (node (node (lf 1269787) (lf 3162439) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 5302214727) (lf 13355938164155175485482)) (node (node (lf 53330676293661) (lf 3195245) (lf 53330676293661) (lf 53330676293661)) (lf 68723570810909) (lf 1108004270018969750) (lf 140203773452495)) (node (node (lf 10920724719606218145828) (lf 125355600674856) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197744817) (lf 69825498701915) (lf 140203773386943))) (node (node (node (lf 86321931657363) (lf 3457315) (lf 86321931657363) (lf 86321931657363)) (node (lf 1369121227842879528) (lf 136353804124246) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1477224663142137864) (lf 1603340847750594628)) (node (node (lf 981871590655615122) (lf 3178833) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614182553) (lf 8781650092566125297862) (lf 68726792478765)) (node (node (lf 2886000675) (lf 3375481) (lf 2886000675) (lf 2886000675)) (lf 139100905971885) (lf 119311307448473) (lf 811059)) (node (node (lf 58827831861283) (lf 128654940913716) (lf 58827831861283) (lf 58827831861283)) (lf 6644359235) (lf 123710025195727) (lf 17249050873)))) (node (node (node (node (lf 13423018121) (lf 3449251) (lf 13423018121) (lf 13423018121)) (node (lf 7315234859) (lf 117660227125306) (lf 7315234859) (lf 7315234859)) (lf 11953940561512800755778) (lf 9371950412022486253726)) (node (node (lf 118208171548823) (lf 3260721) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170899) (lf 139653278580836) (lf 12148170899) (lf 12148170899)) (lf 120410416439491) (lf 1892581)) (node (node (lf 1548445) (lf 3440987) (lf 1548445) (lf 1548445)) (lf 105016045559987) (lf 6107586627) (lf 139104127590605)) (node (node (lf 10773348927599370608674) (lf 3473791) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 140200686117051) (lf 14698504347) (lf 17249018103))) (node (node (node (lf 13825851550) (lf 3244303) (lf 13825851550) (lf 13825851550)) (node (lf 15906218149) (lf 128655746220096) (lf 15906218149) (lf 15906218149)) (lf 56629748359235) (lf 15101206689)) (node (node (lf 10330428900450345598984) (lf 3309887) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 99517816152213) (lf 1679563) (lf 1646761)) (node (node (lf 10671579287) (lf 3506533) (lf 10671579287) (lf 10671579287)) (lf 68723839311931) (lf 1540282755446358038) (lf 16040943823)) (node (node (lf 56628003282983) (lf 136349643374616) (lf 56628003282983) (lf 56628003282983)) (lf 35738222010401) (lf 16980385949) (lf 140754468831420))) (node (node (node (lf 1220629) (lf 3490073) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 123159530176596) (lf 12819243183) (lf 12819243183)) (lf 127008023109831) (lf 15772459235)) (node (node (lf 10404224882845128286226) (lf 3375433) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023593) (lf 7449731143) (lf 131407411765419)) (node (node (lf 106113677910169) (lf 3162479) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187741) (lf 136903762043093) (lf 16040960177)) (node (node (lf 11342766245) (lf 138549740404776) (lf 11342766245) (lf 11342766245)) (lf 9445602264933595545776) (lf 53332690001951) (lf 1153061708313116862))) (node (node (node (lf 117110136283283) (lf 3227943) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702697) (lf 125358956118106) (lf 11879702697) (lf 11879702697)) (lf 14027399365) (lf 15369789637)) (node (node (lf 2214830107) (lf 3342673) (lf 2214830107) (lf 2214830107)) (lf 1116994424494424216) (lf 1513254010252525640) (lf 13429788191944845393964)) (node (node (lf 11476967587) (lf 3473785) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401697948) (lf 136904298930329) (lf 2023603)) (node (node (lf 102816082665643) (lf 1523770) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 140202833862871) (lf 141304224555201))))) (node (node (node (node (node (lf 141841429446674) (lf 9482770506747171569856) (lf 141841429446674) (lf 141841429446674)) (node (lf 102816082649251) (lf 1785946) (lf 102816082649251) (lf 102816082649251)) (lf 1017924579749298371) (lf 140202699612375)) (node (node (lf 810733705035423890) (lf 3457321) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12953460905) (lf 139652607492186) (lf 12953460905) (lf 12953460905)) (lf 58829040083011) (lf 15369543845)) (node (node (lf 4093878293) (lf 3424597) (lf 4093878293) (lf 4093878293)) (lf 34638710399003) (lf 14027432137) (lf 15906726061)) (node (node (lf 15235113123) (lf 3375485) (lf 15235113123) (lf 15235113123)) (lf 35738356244527) (lf 9150593986187843141784) (lf 16712130775))) (node (node (node (lf 147339658756124) (lf 3178761) (lf 147339658756124) (lf 147339658756124)) (node (lf 7315234853) (lf 128655343566906) (lf 7315234853) (lf 7315234853)) (lf 125908377182403) (lf 1585320401457250336)) (node (node (lf 117658348609682) (lf 3391797) (lf 117658348609682) (lf 117658348609682)) (node (lf 33538661834789) (lf 136355146301546) (lf 33538661834789) (lf 33538661834789)) (lf 1053955576194228418) (lf 1892553)) (node (node (lf 6375612447) (lf 3375457) (lf 6375612447) (lf 6375612447)) (lf 105015911276715) (lf 186922681647172) (lf 61030076833871)) (node (node (lf 125906229436579) (lf 1245208) (lf 125906229436579) (lf 125906229436579)) (lf 864796144299262110) (lf 16980386011) (lf 16711884985))) (node (node (node (lf 5570207763) (lf 3195157) (lf 5570207763) (lf 5570207763)) (node (lf 3288719399) (lf 117661166649416) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 6913040483)) (node (node (lf 119309428007061) (lf 3547567) (lf 119309428007061) (lf 119309428007061)) (lf 828761849185206420) (lf 15906480325) (lf 59930565173323)) (node (node (lf 14966841503) (lf 3457383) (lf 14966841503) (lf 14966841503)) (lf 68723570860061) (lf 135804250415303) (lf 17114718415)) (node (node (lf 126455112851618) (lf 102265856147496) (lf 126455112851618) (lf 126455112851618)) (lf 106115691421881) (lf 1135030266031145116) (lf 210015244501054))) (node (node (node (lf 29139004497941) (lf 3277083) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 138552693194836) (lf 16040452263) (lf 16040452263)) (lf 1035945575865442498) (lf 15504007331)) (node (node (lf 120407060603027) (lf 3539273) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184565) (lf 16040730831) (lf 1062978719843958954)) (node (node (lf 864779649745649816) (lf 3359091) (lf 864779649745649816) (lf 864779649745649816)) (lf 139100906021037) (lf 136903762043081) (lf 1941713)) (node (node (lf 11342749833) (lf 109963242962996) (lf 11342749833) (lf 11342749833)) (lf 1597507) (lf 52232909938719) (lf 141304359002305)))) (node (node (node (node (lf 13020446866) (lf 3219847) (lf 13020446866) (lf 13020446866)) (node (lf 837765199746654370) (lf 1917034) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412128323) (lf 140202699579599)) (node (node (lf 1237015) (lf 3260715) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 136354475212896) (lf 3557187619) (lf 3557187619)) (lf 12175256455500821782594) (lf 1612349146651181126)) (node (node (lf 12684861595) (lf 3359063) (lf 12684861595) (lf 12684861595)) (lf 34638576050203) (lf 5839167571) (lf 139104127639757)) (node (node (lf 55528088969251) (lf 3473789) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956063) (lf 1558297154224275530) (lf 1144050661371723990))) (node (node (node (lf 13691617436) (lf 3195149) (lf 13691617436) (lf 13691617436)) (node (lf 11611234469) (lf 109964048269376) (lf 11611234469) (lf 11611234469)) (lf 954875284611965122) (lf 15101321377)) (node (node (lf 18143619768329) (lf 3522869) (lf 18143619768329) (lf 18143619768329)) (node (lf 11363464596172608782372) (lf 139654620758136) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5167996997) (lf 1876169)) (node (node (lf 4228112407) (lf 3514795) (lf 4228112407) (lf 4228112407)) (lf 855787295844221082) (lf 14564368581) (lf 69826438291535)) (node (node (lf 810742502202319010) (lf 116558433779736) (lf 810742502202319010) (lf 810742502202319010)) (lf 1144019871287591070) (lf 14698586269) (lf 208915598770236))) (node (node (node (lf 3422773267) (lf 3162391) (lf 3422773267) (lf 3422773267)) (node (lf 4228243499) (lf 126457259802696) (lf 4228243499) (lf 4228243499)) (lf 113812943986883) (lf 7181492323)) (node (node (lf 7969822186296669536392) (lf 3195205) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542185) (lf 5436465223) (lf 13355938164705535475754)) (node (node (lf 53330676293663) (lf 3441003) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311917) (lf 1108007568621101254) (lf 131407411994799)) (node (node (lf 26940786663461) (lf 117659019165736) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389089) (lf 1826911) (lf 141304358756543))) (node (node (node (lf 10182836931263069331474) (lf 3277089) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 26941189365801) (lf 125358687682646) (lf 26941189365801) (lf 26941189365801)) (lf 1477224663142154308) (lf 1876069)) (node (node (lf 120409073901723) (lf 3260747) (lf 120409073901723) (lf 120409073901723)) (lf 106115288604825) (lf 14966972615) (lf 59930565189709)) (node (node (lf 2617548835) (lf 3506547) (lf 2617548835) (lf 2617548835)) (lf 139101174472885) (lf 136904298930389) (lf 1712305)) (node (node (lf 1400875) (lf 123157382692916) (lf 1400875) (lf 1400875)) (lf 6644342851) (lf 69825364418591) (lf 17249067233)))) (node (node (node (node (lf 145140366901257) (lf 3326211) (lf 145140366901257) (lf 145140366901257)) (node (lf 1417261) (lf 105565599039546) (lf 1417261) (lf 1417261)) (lf 55531042054213) (lf 9371954918371161194654)) (node (node (lf 1252047977422446610) (lf 3178801) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11289668610479358230546) (lf 128658162139236) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 120410282221763) (lf 15504007367)) (node (node (lf 1319069) (lf 3490135) (lf 1319069) (lf 1319069)) (lf 11584834534455803985946) (lf 6107619411) (lf 15906676909)) (node (node (lf 55528894308389) (lf 3383707) (lf 55528894308389) (lf 55528894308389)) (lf 11732696719620923834398) (lf 12765570287405265141786) (lf 25233924152))) (node (node (node (lf 1433759) (lf 3326221) (lf 1433759) (lf 1433759)) (node (lf 12685025453) (lf 123158187999296) (lf 12685025453) (lf 12685025453)) (lf 1026937276964864197) (lf 15101272273)) (node (node (lf 84626873552489231146975240) (lf 3178813) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363464596172608667668) (lf 7315497029) (lf 15369576617)) (node (node (lf 10805829783) (lf 3391845) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 1761367) (lf 13503584176538181550126)) (node (node (lf 1026919682631073957) (lf 125354526933016) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738356260897) (lf 16980386005) (lf 17249050861))) (node (node (node (lf 12013723795) (lf 3326231) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 139651399532616) (lf 7449600047) (lf 7449600047)) (lf 118211393151171) (lf 7181459491)) (node (node (lf 50031738724379) (lf 3211591) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119913) (lf 6375989323) (lf 130307900137643)) (node (node (lf 53330676293657) (lf 3244397) (lf 53330676293657) (lf 53330676293657)) (lf 95507501207548606221221916) (lf 1108007568553853078) (lf 140203773452463)) (node (node (lf 10920724715757726105608) (lf 126455112319016) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 141300197744801) (lf 53332690034719) (lf 1153061708850118878))) (node (node (node (lf 99516071190675) (lf 3178789) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369129474381430828) (lf 138552827412566) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 13490512069) (lf 1603340847750594596)) (node (node (lf 981886983952629915) (lf 3211601) (lf 981886983952629915) (lf 981886983952629915)) (lf 864792845361676440) (lf 1712209) (lf 68726792429645)) (node (node (lf 3422871587) (lf 3408249) (lf 3422871587) (lf 3422871587)) (lf 139100905971869) (lf 136903762026649) (lf 679987)) (node (node (lf 10994520702001000833058) (lf 136351522422836) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644392003) (lf 140202833862875) (lf 141304224751809)))) (node (node (node (node (lf 13423149193) (lf 3482023) (lf 13423149193) (lf 13423149193)) (node (lf 3288703013) (lf 119859250413626) (lf 3288703013) (lf 3288703013)) (lf 117111478853827) (lf 1843297)) (node (node (lf 118208171532435) (lf 3309873) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824099) (lf 128658296356966) (lf 12550824099) (lf 12550824099)) (lf 129206509461699) (lf 16711999717)) (node (node (lf 1302559) (lf 3490139) (lf 1302559) (lf 1302559)) (lf 105016045559979) (lf 6107586579) (lf 139104127590573)) (node (node (lf 95119098552483) (lf 3506559) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117039) (lf 122610245001371) (lf 16712130777))) (node (node (node (lf 1204243) (lf 3260687) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 136352327729216) (lf 15906349229) (lf 15906349229)) (lf 47834058006599) (lf 17248821409)) (node (node (lf 10330428900450345582600) (lf 3350935) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103916265447573) (lf 15906480331) (lf 16711753897)) (node (node (lf 12819095707) (lf 3539301) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 1540278906820018198) (lf 16040943791)) (node (node (lf 1324083581899038754) (lf 138548666662936) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 11806208975238779568176) (lf 16980287693) (lf 2089087))) (node (node (node (lf 29138736029715) (lf 3522841) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 125358553464916) (lf 11745452199) (lf 11745452199)) (lf 963883583378350274) (lf 15369789635)) (node (node (lf 10404368998033204142098) (lf 3408201) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023577) (lf 7449862223) (lf 129207851638955)) (node (node (lf 123708011454623) (lf 3285391) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472891) (lf 119311441764505) (lf 2105583)) (node (node (lf 12416524455) (lf 139649252048936) (lf 12416524455) (lf 12416524455)) (lf 9445602264933595545760) (lf 69825498701903) (lf 1148553160883421374))) (node (node (node (lf 99516339658901) (lf 3309863) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460911) (lf 126458467762266) (lf 12953460911) (lf 12953460911)) (lf 14564270277) (lf 15369789605)) (node (node (lf 1946378261) (lf 3162451) (lf 1946378261) (lf 1946378261)) (lf 1116998273120665752) (lf 1513262256791076940) (lf 13429788191944442740780)) (node (node (lf 15235063971) (lf 3506553) (lf 15235063971) (lf 15235063971)) (lf 9298023808194401632412) (lf 9150593986187843240136) (lf 1859763)) (node (node (lf 129204361732267) (lf 1572928) (lf 129204361732267) (lf 129204361732267)) (lf 15235326147) (lf 123710025162911) (lf 17249018081))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c3474cb78e461f5a65acc45168932ce28785289963311433b4caf962619da561c77915861e62656c4a70b4132ae028855696df1e2c5b748c58782208e41188c499531c943474ca78bb61f0a562cac512713296221869299471c943484ca1882a19d264fc40d087611c264ec5191011326e37687ae9933144c28a8ad6992f192437784190ce92bde19b82c2901b2614406480f901e104457b4c9582aa2b86570803499271b5436784b1091d32463768ad0991f019c1584bc580d62f12646c2d3051a0ce41574c8b8dd62d0a416c82d004d322616c8796990f0d341698c85903a1ec2563cac712f1320e2878c8180d614a263fc4170ce9202e14888099016202263ec4430a7531ee4bf8b930a5120764c6881d12f21e5a63cc06b056131de20b8c758cea2e342934c73806a1ccc420892312c131c60f881f50b22163c06b80db091a122456b48e9930623a21bec3fd097610d21bdc37d00520dea637c7fb18da16fc5cb4c6d8f7a31ae2e08be298d3191c3248aa10e722a9a633c2b3056a0b3419b83e498cb015c0504b9786e62e5a631c5bb177a1ef42de8b9698c312f42524c5f898a10ba62ec4c50869316e6298c598e3e2bca62bcc5318ab1c6c5794c538f7a0dc45794c51826e050c1f04af38b662bca627c57b0c8531361b782c4966b1d1459a4c4b822e2f8a624c28707b9311e1698796988b2c4c3c94c4392ee1e4a620c99b17ba1e4a61fc96511c530f65c089769877242c410c795104225fa61cc23b005d30de17687a896cb2d943474c35970214b2412c825121e14ea619c7ad18632ddc4c34c2f8e762c9a616c98d0f592656412899517f530ae1a687b098532d7c29d491392f6244a613caf50a7530964cb890e98472d2449a4c21806a0e5441f895f1175307e38d83750f79305e1bb8375182d3076221868e983719743c04c19909e260c4354beb89a22faa5d0c2e31741305e38c802e982b0a641ac82c29087249440cc0351032210a609c77f0dc5304607885a0920b24144c58928981f0fec2304c0d8e5e1f0a605c715005d22264118888910b25ec4424c0996ee24d2603cc030f6130165c78b4497c71c645f14c03958a22a25b2cb6512913006562890697ff191c3474bfd8c8e1a4a5fdc5db0f8d2fe649b888297ef183c5fac7550fad2fce5bb8926973b1f645ce87da97e3099401e4bef903a24aa5f6c5df0c4e2fae26987c297d30b9c3d448a79316229a5f3c5f30aa52f9646f8937931624da5f1c71b005d2f864bf885d925e21725efc78716712f7640e897890c3260c4304bdb92f225ec4614bd9828e0eba5ebc7c709be1f125eac299065d2f4e01a80df1076218e4c2886297a314ec26e87c2979f20944ca87c6979b0a1c1f14bcb8e8e2f262828770978f10b40174bc58a1e14aa443c33d0f61207e40f888697871de4452899712cd2f063028bbf894216825dec71f005d2ea63c58ba897771d043ec4bb98f622ede4bb8bb59316262240dc81b13121ec25d9cb7711492ec62ae87a8974f1e1c2b18ba6975f0e745694bad9036250a5d5c5d50f8d2ea62ac8ba78bfa154a5aacb5503ad2e96304855697470d943de4ba1850e0f925cfc339062522be41188ae973b18445cdc74900792e664bb8796972f0dc40174b9592ee262c45382b2972720844854b918fee1ea25c7c52b171b24ec4b28908971714ac5c4c2b3170f242c5c2c92f11592e0e46f8b81931624125bfcb0711552df63fc8b7b8e261ef25bcc97516ef265c4ca4b758d1e2dce5a4897496e31dfc1614b6f8c0e155a5b6c4410d1d2dae471896512f92da65a9899490fb25cc43e48b1904a22c25b3c45516ad2d565aa888696cb11c4472c82111c92d8e38487bc96c3111c29d84df0d1d2d7e489897b13352d7641e88d992e623625adc64f0ef12d6628b85e3088e14ea5abc55b0aa92d5640f897d0f312d4e4128b5192ea1e625a7c79916232c444534b4d8fce0dbc3de488f92be223a5a5c28d06860aba5a4c99712812d1e262802e968b105c33c4b438c8e19da5a0c7830fd615f43d44b3f85922cf61b6836b005d2cee2888778967315742a94b2989e22ca259bc20d0dd12cd63a1803c96671ce43744b318f0a1e02597c6490dda1b32596c6490dda2b443668b2b930e252e4cb894a965309a401e4b278f061fa43eb4b258c921b52591c4bf046600ba590c74915f92c7e0fe8330963b0e9458dc3a300792c663f187da962f1f8c58ac7470fad2c4e49b8b11931625da4a3c965128d2b2e5658006961f01742944b0d83161a22585c78b074a18443ef4b098fc61f62583c81f12752c1620b852695eb2bd44874b0389921b82580c7030dc12bfe197877d0fb12bf63068afb8c1600f257cc77b0dc12bde406800695eb20944814af38b6200ba578c36906ce00ba577c33315db0a7c575c2a1001d2ba637186e9047e12fc0174ae78fc61ef2572c73b0dc52b8e3a8803c95c320ec56fc02715bb203c41748099012001a56dc66909461b9a56cc06d15af001c0138809130620b256ac839130623d2387c7110e1e00ba569c29906b20cba568c34d0f5d2b3e22a854e959b12742034acb806a20344c2883a959320ec01a4ac78f5a2b1640e898c9587259c4cb897495830ffc1fe86e0957f020c29a4abd85a627fa55dc9ff15730b744e24ab7859a0b0c55ac9ff05a62782559c10d005d) (q (ReplayFast.packedGroup 6 0x37a63fb8daa9bcf0b9c60a4d9985c636625b3c78d16cd354e25d8d529bcb055c16883c09bc704742e6802d0705377e3fd8dde96b712843734969931625a45ad4de18e061ef26efc35f18960f926eec4a10dc1376e0b083e49bb3128427a495192ca25424c4c9890f2d375e40e8c9a9bab2da465348a992f622a26e9c78d0f0125364c5894c9ba3042c1ef483b8f121f62417cdbf0e5600d441d8985105e1eb437a86f3004d373e0fe826a931326244bb4dcd8a2e2962625cc4b0f79372e3828707005d3726102832c907320e401a4dc7892a1b826e2c2330421370e26286889b83110c6734dbf86aa1ec26dec5e10f8d36ee0338355056120d60138923106936e62f28db78a2e14ea6dac7730ce936ce09d83e29b632ed44884daf8c8e297a406c80d000d2b760138add1131304e609832c91a325cc4684dad91ee233e4c288ce9b570d7c3de4da980a604340454da7830606041964da58efe19743308211065926264c589890f5d368e117832c9b431c943e14ad589fa2b5401a4d9f8baa347a6cec20d0659366e14c832c9b3306ac60a4d33854234ca6cbc4510a9d365630387de9b2704d408581689b23057c07781489b1f127c2034d8d8a2e296a6c5c335065a043c5744c0b8e2e302a46ac98311a936263e28d87871627fa1d5c5ad0c4617444f643a9875600dc1d44cbd88861e4c65e85409b0b26344958d3f0f61360e2f787c69b03098c1084d7f8b8216fc0174d7d8b7616f40174d758bb2189c267853a9ad300ac016837898ef1e545b9869298eb0b1c161811901112e76513833d14792ce63238c768e331e1c6b487e90e322e7249dc51118e91c663f486b90f0e35a4352893b1aea2ce43a4825d1a1617f45c18d5f0ee21c0c6aa86eb13c228045038be306ee31b450185111ac20a2c38c4d7b92d21de25d6c46b0c412ce63c38d69167200f25c1c6ad14151c666aa87bb0e32171408d82c90316353459dc41714012ce63f487870c221f5c3918143167230bc6b48d750d4a1ae42a985570ad610e423084030f020a2c35686bb141635545c18d7b13a227343478bad167535ee4d38a011406105c5b2c01316c92e0e5308a7f149e26e44eb8511082e004c2938b8308e12f965f284709aeb1e1c6b487e90c0e1f6c3eb8c2f0e9200f409f81430b42155c2d88d7492771e1c6b487e9127635e66ac8d6d8e920e8c3ec4d698c1e2c5a6b2c6110c1e00f249dc7e90d7235b457387130e061bac3c386a50d761d6c68587d90c0e183c3088c6d127600f26b1c5111ae524ee1cf8d6b1ad235546b18d65032e19dc49d8965121235dc19c8a35146235c45174d779436286450f8d718a222c126b4ca2314720ce41468d689adb35b43a487470e761fa43c38d710c0e16c43ed803d027e050c2d085571aeb10042534d71823a1fa46b687470e9235c40168787007a18443ed8143174e2ce42e24d71823a35b43a48747054a0de46b88611007935ce20b8d4c9ae31e1c3f487470e921f6c6b7c3a1007935b63f487870fb2342c30786111aba17f435c8d5f074e09743dd87709ad70a344fe4d69941635966aa8d631aca359e16789fe9acb2dfc5308ccf149d358e6aa89cb13a227346b0c417167619d4583896c9abf130c2864d5d873e00f26adc4c30ee1356601e8b1d0c221f6a66dc06b134d2dfe0cb8b7f19b5355e0a185569aab191c3248a9e97f32fe40eb4839930620e25bfcb7f055d354e1fe84a69aa31a3c6118674998b1de4662853a92bb260c4ae4cd5806a025441f895f10a9243e487899719a9353e14682ae9a9b149c5c686789a971f843c187d69a931bb43d6490792f6241a6a3c74b0fad24e64bd893890b725ec42d4d3b9a7626726a2c7ed0f51350e4008be89a831b7c2d04cd98c8e3362470c97b11c12b3e2ad8ace9a7f04143114d3d8f262dd63238b749a77251c3474d398dbe0cd269bc05901e534d63c6800b08b602842ab4d3380aa0cba698c1570c512b3e3c68ace9a5f1f8c696c74119fd34ae2218d298a761a3c693c94712292d4e347894196a62502692cb790f85348e5b487c69a430a8c3c04d1f98821f0a68eccd10f85346e19b8bb891c725f4009896511c611c268cc7230f89306e14c8c1a9a2f145c63e4d15887214ea689c793187a149a688c78b0a9d2e1614e87809217242c5c282b09a1f10242934d0d87161f12685c78b0fad34264c581ef11660c4a683c6490ced20f641e80349a0b110c29f4d0396ea1e4a680cbb70f2533fe3c487d699fb1c4c5734cfb8e461dc25f9cbf30c4524b6497892c995b002c0788cac99eb33d43114cf986861ec267bc81d0f5933d6612892697631e1c5d84cf38e461bac3b84cf18106034a677cc310f6133b661887c299d7188c3d88ce9976a24a2673c64f0d1d32e621c8cb899bf017466f4ce580fa0b22671c3b70c45338617c808305fd337e204853499bb331c3c04cdb832e2d0a66cc1970cf11b6e36d833499af15ac61b4cd592ea1e4a5aecb5d0069334e0ab8622975b2eb44b44cd1933625164bd8944999f065c1578b7f168933360358c7b98f61e62665c6630dc1332616f8796998f0024005866c998b24444c5896895eb143c22184170a762bd42934bef85be25e60ab87970c462fbc4bc4cc3866e1ec2613cc271965330617680d2997f0b843cc4cbd984a25d2410c821122d32ee28785269973) (ReplayFast.packedGroup 6 0x48c12b8819106623f44338e5d0b2224744838d770a4e11a420c84fc9cbb048c02480fd01b920fe378883e9c5b38b44f04e5b926e135472c89010526204472388ed1062124437889189cb3191c3268e469c5b38b45014e5789aa391c2488415096219ea716ce2d1415395626a8e53883a233446a88090ca6112a728c391071638a2727c39119a938b65038e2d1389392e48089989c5b385c5028a09183314441468e4b122224a429d853d0c42188c26781231c5a0b3c16a8c190b2224744838e451141306609180d701b6056460c80949c5b133c0cb85111c9e192c3268e451206243446388af0b22163c6a780d701b612b47164e458c9a192c32385271966105c0328e449c9f065c288828d1142228c3bc891d172622bc2c8858f196624c46a780d7095a01ac19f8e4d82b2205c4374e4b8a220a345c088a711fe24042938cb3126216442c786470c9619343248417083201b4035806501b2391c29d8c25124e188431184cd1c93056424888ef10dd391e26a8e458896001c46d4e3d851a2e0448085270c8e105c53886ab148d38ee1468b81114e24041598d4f0c9619340368065067e38ce404882d1c4f10642934e199422386471989fd1c4e297c4e68a5b14b227a416b8517051a1e5c3ed89770f1224043238a609c4f27841468e270a2238ec71e89d315120b5c3ed87970f1225dc71f8a8a9c7b14441468e3d13aa0b5c3ed87970f1225dc4ba897f152a2e0447f8901184a24b4329864f0ca232cc293858f16b2188403284b31c871244720c81111d938f61468e3d0fb61e2470d879713ae25dc71fc647120138f614682d7032e1e5c6898977083210445c088a7120232cc157864d00da01947164e3b94de1e4c3ed89770f1224043238a709c4f389c6214e339c3238d47198a21143e38e62e88a1c9c6738cc4f789ed0ba227aa719c28d1c6638de4bb8e1c9c6b297452d85d114b138ce3ee8e270a2224047198a890ba229ba719c6470c9238cc2e88a8b0e962a32719ca730e9629c2713ca7d14d6143c3ed89010f12191c53f4e19942238bc70b8e191442286c4f18a1f143a14443c98d9f12ee25d44bf8b8111fe30945bb892d196616442c7853d0f8e188403680651c4d38667178e171c3138c64da8e29136538be70b8aaf153a277c5168a7914d22a1c4fd81970a2e1e4c16b828d12ee344c5c088a711fe240420c84110a520abc2c8864d008603fc716c33f15ad38ae43581589c531444310862317d620cc437815901fa040c2c88529120e24725d9c38b12622ecc3e34e278252037426682571c4b218c5644e2385ae27a44f789ed0a221e4c6cf897712ea25fc5c088ff184a2ddc49685910f8e03641c889e913de27b44f585110a7614a431185910a7a1374081804301562b24423806e9c43145c29e4e1f9c3e0b7416989c29c3f272416b89e49c3338644cd8bdd1c3b1e5c70dc9c505ae278270cc7c7140628144e289e11416281c28782d7051a065c3cb8977114e23fc15783070b2124c619c89309c2f385c70c8a7b0bca29b270cc5d50bb629aa70bca9314f217445434e1583fe1b92709c53507f61552708c20d1b15383e5db8c9a9c1b02141b682c49c17271417089a69c13283c3768a0a9c0f0b8400981da9c0b04ec0b44e03981600bc21686889c03098c13381888387070c34d4dff841a372c3714dfd9b961b826fdc03b09d637e63748923041d37de0a280a488cf13bc2334ca38c9e328a6fac9fd1be7361c3e34def9bde37c655586ed153937be5558c63153937b66aa8d7b8dda19d2631c6490ce9265e01b861a8c2f19ac14d87808c27185c01c861293171d7c3b286e0930b19a43c04983828a029a4bdc2c505960a6c0d84973938a0b6c4d34971941625944f0496f8b9225b608d853492bf16ac4af496b845a1b8a4aac009053a25524b3c689123705f448d4965832e2d2a4afc5990b5e248c017495580fa24ce16382c5047606c2498c28d059e065c157492f8946101a491c6e104661ba248fc15705b60f1248dc22f035d24660ca8b42917f1ff46314027917e009a003c8bf000d215e45f8856806b248c01a481592462052478c92311e121c64918870909b248c426483392be20ca40bc95f102d204e4af881291f7257c47d48ef92be23ba44ec95f113919664b98658902325cc408485392e6214a424c973109120ae4b9882a852f261414b4917930a2552475c98511d522364c2888c90f3261443c4847930a211a439c98310e521064c188409117260c445484f9306213a450c97b114124064c58d7a87f3262c1fc48ff9316246a459c98b116522564cb8894906f265c41b48c7932e2462115c8c70455217e463885e90d324bc4344109925e0422465c92f123d23264978916907f259441f417b92ca05ea3bcc9710ef1228e4b78778914325ac3bc489592ce1de2449c96d0ef11966498865890eb24cc32c452192021482439c8ff0a410fe646483f890d3232c1fc429791460a5a420c8a1052d08ae44a822a907f224c115417b90ea05ea41bc87302f504264348108806b210401a4833907e00d2013c837004d20c64188026902f20cc0134007902e001a40ac815000d204e4098006902320440034b378cd62cda6b0c6491ac135463238d5099bb1e5c547405980b23372666c2d9199937ae3fd8c5698ef191c63b4bbb8f122eea599c6631665))) (q (ReplayFast.packedGroup 6 0x281c3e3838b07220e4c3e187730cb228dc47d8a8d0caa195c364872b0b2e20f406d88108cb30b5c3e3838b07220e4c3e187730f2e25d44bf8c25125a14ec29e83f50d1a13746bb883d031a20fc32c4e37851a39ac4ed89d10a2e240471b4e6b851a38644808e5b8a2e281a70cc9771cda2842427c4e30a190eae1d58a0a907f20443648e188757184c180884f1c2e20fc1d58a85152227e45568a7713ba2ac428b8e6d032e2ecc73843ab9c2e0eac53a8a79139e27ac16b8e6d032e2ecc146897712ea28cc49b88a716ee23ec15787c70f8629cc1a0833f07260e44324872b1c7b19dc56486ef15bd0eae70b8e3d13f627bc4fb89ed0a2e0eac3c98d9f12ee25d447f8901184a2ddc14982950a7614f43e384dd025e0e44186883d0b2e0fc44084e3d9c2e0a3471e8e5b1cd62a1c4e88a83032e2ecc16b8e6d146a25dc4ba88fb126e229c5bb8a810cee0abc3e387c30e561bbc37883411ceb0e4c1c88ae09cd70a3428b889512ea39ac5578e6d13bd39ae4e28197051a145c48089990f8e0e2c45188cb1192225445289271cd63312736c2d70f2d396e71e8e170c92396c73689d1150223ec5d98a349cb72abc4ef8e5b1ce724c45888c469cdb192473689db13b223ec70f89c9132b1e5c1c5899512e939b63b98197176639b451f82d70f2e39c64bb897512fe229c47f8c2516ee24b429d853d1aee1f1a736c6491cde0b5c3cb8b791cd939be47d8aa69cdb2ecc0cb86490ee623ec3e38aa705ae1e5c4bb897512fe229c47f8c25125a14ec735cd770a7938f61468e171526274c53d8a8f1766145c16b8a370f2e23ec4bb8a8d0c92240241fce17107e2812476c0ab0c4520fe50388ed14110cee0ca833b04e607c441f48ed91da27821d5c5170c96193432489f511f627941c58bfb1332267c47f892d075635fc2c786210b22055410b84ad143f036c56b48ed8a2e0a3447689df13ba287c48089990f8e0e2c63789c8943f0a3429186470c96193432489d713b21e1447d89c907160ce45fd899b1332268445488b310460c546f280d701b6268c4048577108a1ea403882cd056123b61468517032e287c4768ab11c7a2fea476c28d0a2e39ac0cb85170c8a19242e088ed0f8e396c5558d7f12621c3c45287bd118e08c42c784850dcd23b6324864d0c96191c28b899b133224e448988ff11d939ae48089991cc71f1c50a4e5f8aee395272ec8fb1375287e0cb828d0a2e287c44a88a31202331449388a51192232c4cc89310a7a35dc50a4e53909220c26bbc12f07221f0c26e883310de164431180d71ca5287e50986491aee229c4988a1f1cb72aac47d8a42943f287c6c34e53860e056416a8d4e9c3301242cb4d779332192450a8cdd860237d450fca0f11f717042df870f172e1ef2427ce19070a33744278a211436271c51189e3143e287451585110ba223ec51482d70f2e344c4bb8975082e10445c08c250a5201b403288ff0b22398c2c748fb9a96394c50d8a1f0a2223ec6b5890091f7352c7298a1f144228742e88a1b0a222444494853b0a7a18843118d6b099e286c50f8511112a228c48188cb1aee149c2c884690832397443388fb09f9394e3238649144a1d2c513484f9ca6213a72bca8914de174453e4e53940a2824721c5d1140d38be16b828d0a1e1e5c4bb897512fe2e044808c25125a14ec716ce230c4130664e88a83032e0b5c3cb8e3b12ed23364528930909f306452f8a9b151227c45378a7d051a143c4278b8111fe240429485270b1e0fdc03284af119a14ec61289270c42133471648cd8a4e12bc294806507ee1354716484f8a1e0a3448889290a7614f43108623024638bc44a89030a52149c035806507d211ac259841d119a213c04a4e2f8c42133c1fa8e231206231c2c8858f01b612b4716ce2d0ca6193c7214e2d9a5e2a52711c3f5099e14a4293806508d612cc7294c19940628145038a0913c230644e24cdd9c2e395c7168e2f0f8e266c4cc899f120e244c5ee892d19ba397c7358e6d0a2e14ec29e8e5b139a388c5324e5b91fe14a42c785270c46040c02083f1095e105c72d4e6d94ea388c4e74e6b9532388c4ea4e5b9cb639644e18e69851a240272fc9d11506388e711879699bb274c5478e2319b9395e70b8a1b145a288c4f18a1f143a1f1c72f851113362e0447f89131aee32ec65985910b1e11a4208806d00ca398a716ce171c5a29a452f89cd14b629644f487c7032e145c1468e3d9336266449c8913114223fc323864b0c9a1924476c5910b1e036c40888ed1cae14ea716ce171c5a29bc53c8a6b13d61f1c2888e3d1331395617987a89c5b281c2878e2d151227c454e828d0f8e266c4cc899f120e244c45088ff125a149c659853b07ea163c31084af08d6019472a4e2d8a1e38b44fd89c313de1f1c4cd8999133e241c48988ff125a149c659853b0a7a163c31184170832104408180411cb538b671687c7152630644ef4e2d851a143c4cd8999120e244c45088ff0a76163c26a8e449c3338647168e678f061f6a716ce171c5a288450d8a2d1446278c50f8a1d0a22397c5c088ff1aee149c65985910b1e11a4208806d00ca398c4648c25133e249c3e387c30c46049426c82571ccb389406e4e638a7614f472c8129120203741478e619022219272fca1b1442287c28889111252266429d853d0c42188c3e387c3099e) (q (ReplayFast.packedGroup 6 0x186630c8a5b132a33763568a7c97db144c28a8808932b1e1c4cd8907051a2ecc43aca3510ea1dcc64089b30ad6395243ac1970f0e266c49c8999120221d42b38b45149121d645489390f520b3433c85250565186630c8b828d1b1a343d4467b85e6269a30cc7871336241c30c82cd05aa1ea42b58567135e35c44d64619832e266c4548d4f066e186432389990cf61dcc71d467b8d4a298230cc99b1272337433b417b941205ec4f045978a3e2042136c38b05ba348a0bdca1502f60eac30c89c510ea0b5c1368a9b14fa2a5c2ea88fb14720e2c691426d85ae1e544bb88a7126209b42ea8a85150223ec51a426d832e0b5c146879512ee229c157893112fe24b442e897516ee25f440f87c7070a0e4c1c883070cf62a14520859705ae0a3415783370abe156c4df8a551c0e09b41f0814b0c45165e47f85970ee6164233dc19705ae229c1578337056614dc33d855f0ab626547288e5d0026381c02f826d07c2052c5f680bd107a214c04b4e51947a337e3de85c10e1d19ee45382b300ba24dc29a84090cf6337637587bc90eb282c74a8cdd10ea2ab43528aa290eb2ecc7288bb30d4a21d266eca13176639443238197051a15743c387a9059a165c4cc8cdc976307e4447884a8c33271450a817b0756284c1468cdf0c32173c2ea8a7d150619240cb855d0f0e153c3d48439059a165c4a18ca90d4a29fa30cccdf14162ecc74b89990c321ae46bb461997661f0c392872b0f8e0e441c981970c92186445588a5160e231c33b86ef0de21b14503859301ae2b8230ccbb10f861c8c14682b300ba35dc2ae87870a6a17042df8d7f08620fec709854f028a186427286a517c61dc41428a3a9d2f337c5058bb31d2e2ec61668bb11aed3a5e0cb8649051a165c2ae8a109c331ae45264cdf851a148c29b82d719be175453e8649032e1e544bb8937114e240433b8679055e0acc02386ef0de20fb41a088731059337e70c855b05ae0a343ca897712ea2ddc3e3838b19be19240cb85969c330b5c14685230a6e1e544bb8975126e229c5bb87c70f860e4c1c8838b0e56386453e8a490c92065c41988950cf20acc023840d0a41386616b879512ee229c47f893719be0b5c1468649032e19dc15786c5060e164a66fcc6f147119663528aa48b2f24dc453867919be0aca0bdc6ad0cb238645498a9113a629ec4f785970bd217ac5468a8f05ae1e544bb897d02f63a2a70cc6591c323a562ea8a069c3319643568aaf15622a1c4fd85970ba6175c70c8aaa9d2325dc0bd897c9c33277c16b879712ee25f40bd8e189cff195428e890082f7251c146864f1202147c28e8e710d221ca441e881103ea06340bd4e71837a06ec56546598d5a19645578a9313be2ac454389fb0b2e0b5c1468aab0d3a2a94327879512ee240428f851d155e277c16b879512fe24b44bb88a717ba39c414682d70a460ce46468e7f05620634404884500e23a3e0aa86229cdf13dc3b84d259a4a1e5232cc6ad1426278432c8e6f13362684454894517ba208c7488e951d1e28fa74ac5bf1afe2e5c38f87bc9d273a244164e918f2e31bc70f4e8f86720e2c4ed8597059e2a9c1df8d4f039e328a746c79314213a2627d86209cdf1f1c3e1838b0e4a31bc2cb8a3c8cb319641c587c713362f7434e8e6e932b26545174e6f954239b44eb4e519cde28fa32cc69d0cb138be19f8e2d83260aba412c1db03b205bc0e045978b2e35fa346c9a705e627fa2cbc71f0cba1ef411d82310d121b8c373842709da31821d5c3ab0b2e284c3378e170d5a1a345578a9313be29e45348e2f13f51a363568e170d1a296453a89cf14d627ac536851105ae1e5c4bb897512fe2e0447f8b77125a14a42c887c700d60364728468d9c2e1ab43464815904a25d2346c68d13de27dc4f688151b3e27d43918e868d1b0a3474485171c5a2a3c3c9897712ea24046128b770a761f0c3468e8b8d3a2a2a744ca5b1506143c3c9897712ea24046128b770a761f0c3468e858d3a29fa716c28d0cde145c71687c70f863a2c1c9839107161c8c3458e371d0e3a147448aa69c5b145c4cd899f120e244c5ee88a1125a14ec3c98e2d14c93a2e14687c70f860e4c1c8838b0e463a1c34e851715423a14744c79312fe33344968e289d0f19743848e838dc21ef425e8e829d0b296c5308a630a2e38da741c11d0b893a061798df48b2f0eac35685969cff055c49586229cfb13e45704e7b933626644d088a91166208c73cc2b1062a37941e080fd0086048473bc0df00e221244324e378c9e1c9448089990f85265647d8a5090eb28ec47d8a9e8cb331bc51d4597875619bc70b8597150a2a444fc8aad14ee27745588517051a0b5c3cb897712ea229c47f890116ee19622cbc59713f627bc4fb89eb18de279470f8994902b367c392869d13e5165e3378e17051a165c55789df14f22a1c16b85170f2e25dc4ba88a712023094322853b0a7a0fd47388339191a0ac40c5818d0082205471b8aab10ea1c2422186890856295a738cc6f148538de3278e198d3a2a922cbca05138a385c71b859713362f747358e191cda2a0a735ce6d151d38664cd8bdd1cda26844118e191166229c14685231aee0e2c16783391bca0ac418a83131a9e0efc06b80db02e2064c1388071108a222c404865503f135de6378a3e907f109c20345979c3223fc453866f1422) (ReplayFast.packedGroup 6 0x353c1bc88ad046e24b4737862098af37ac62b8df318aa065c18087bd1ad216cc1bc8ea30f7a16cc19b87c10bb6173c0cb872306023a9445388c11bca3a7a752c7bd0b660cdc0cb8723051a0c04158806b1d3f1ab45378e9f136d3a863de83371d413a8e3568a389d4301ac15888ad172624b4640852d0c4618845f68153096620b262bcdeb18ae0e4c7554c578b16268441189991166266c75189fe8173271475485e10bbe176c62b8ea10f8a0e141c88d89051a314c75288ad10ba02e46294b898c9229ca05cc7bb15e608e41ee83e10cf6052c0358b89017220cc28a8855012d3a961468d4f05660cdc035867b07ba08e45794ea1933622a47534c57938a065c62b8ea51b11315e4e28ea90bbe178462b899b11523a644cc88b303260634146858b1d5a0e4441e8ac918aa1ef419b82b100ca3a847404ead98aa266c4548e99133222cc146858b0f7a0cdc158831500ca037c43189ff1342208c1df827115913aa67568ea88d1b0bcc3c3868c9d5b0e4c3e18c571d5726844118e9b13fd3aa64e287c3133622a47548d871d563a9e6a783371d4d3aae0cb8ea49d53162c4e287c31336266445989a110463a8c4548e99051a3a9c19b82b1062a019403580df10c221ac0ac8bf29d4f31543de4ea598b6282a751c8a91d320a341c58339077e353c1588315062609c4139818d111f019406f886510ce223c0fc8ea19022144c32a88a09d3f1e1c2b585530a9e027404d80f30b4213a420084a7001e1c3c60cc66b04061b8a44ec9a110462664459899b11520ce41c5858b1a9e3a6c60c889c9d3b143c29e4e9b8672053c1e04c19867e0a340cc821b13aa0c4c62d838b139122764cd88a91d322684411899911660a341c5833918320efc18a82b10066010c06f8867113a09d274cc28d0682389603682b09833268441189991166266c454828d07160ce418a831305620efc02180df048a3892427c173109e30645094e9782760f82743c2b101fe0c52742c6cf09621b52740c863111a07e418c804301bd39fe32e870d0d1139ee009847498e325dc4c088a71166208c7284c19983216b46388a649c7b192437786ce9c6719243968e3c98e3273416b8c710bc2177c3cb897713022bcc49b88a71166208c7288a3106e2316c3de8a5f0dd61c440cb8e329ca30a341c583391ca139e616b82cf1bd628fa72ec197169e353a427c173109e284a71dc9a110462664459899b11520a341c583391cf1213e4278c198b5a29a2427c28d0b1616b44e68c710b9e17842ef85db14b216c45798e3b1832297c62d871f14620e2c19c8e5d109e1f1446188c1115222cc15883150626010c07f8e7784a22f4a72ec339051a266c4cc89a1115222cc4118e5185620c541df8de50782010c07e827100e2212441e4e3b8f0e0b3416a87a90ad626ba60ccc710b9e176c52c8af30b6616c460c88c313362f8c427c7870f7a0cdc5cb823714620e2c6f287c5135e1c8c2b586b90ee2213c2a74c19915224c460c4e339a0e298a638c28d0b1631c452f8c5b14620e2c19c82cf1cf61f1a691c0431ced31c65d98c199bd628c2543c70f0f7905ce0b989e0875717ac2f48e7f0cae2034564839104df1cb43e2417b85ae144414681970f2a25dc5c088a7120238c4159864b0c9a01b40328e3282e72824146817b075605cc4ef8ab114d22a1c288826f155e0b5c3cb897712fe2e0445388ff120224b464085290a4e38c4322806d00ca0fbc60c85d718e22a746918c8d1a9e0cdc5b18aab0cae204c404886f105a056425986289a4710240c587130d1131c60cb8e3a98330fbc2c78621095e133441688e91012195c248426f94d214444ef826f14931ab454e46598a220a3430c8c81031a064c4818b81118e225449485910b1e188406b80db07ee12b456b426f8f0e0a340cb8b89138215ac3d482f3148624c445288950c8e19620b9c28d02f60eac4e2826f05ae31c42ea85e10bbe296c5428c1914fa1e5c4bb897512fe2e044538b77125a348c564883d107221ac52489011c623204293852907de01b40328adf102212cc0b98629191a0562718c2d71c5f0a347174a4994b60b5c14685130a2a20440c68c8d0566353c036806b067e056456f862909f61abc5244c71938a0b5c501879712ea25fc5bb892d0f8631c460c8a7d150a1c8c7438a810e4a3a1260cc2d70f2e25dc45389370f220a340cb8c191c530acc292c7730a4a19e2638c7c707160e441c98c711c5109be1378a128d1b15ac3d4426f84de3a543464d2387221f14391872d1d0e2a024cac18d03263262346ca0714221f0c39187c707160e441c9828d06021e1c5018511132a31c4346856b136e38c4743892b125226ec45088ff0d92163a638c511051a0b540358c811206243446388af0b220c1c15849958f0e065c4ca856b0ace2e2471889ad1256105c483852697130b5430c49958f520b3430c8e81134d18660358b89190109be4cf892d133223fc4cd8907051a0c0430c8a65150614442ea88a1190216442c7864501ae036c06c8485000e2a641158aa71d0e1c243de86e7023a08c413185c5041e13140be868884570fdc4cc88ff134231c432b848909161b1c4068809105a2b2419f819304de08aa003c3f717661924326880d000e21b447981590c4a12b443ac4cd0921186630c85d514b633743c3899b1152241c146893110e9)))) (q (q (ReplayFast.packedGroup 6 0xa341a18e869da7162c146834319f226344c388a911622ddc15883150f8e010c2f080df10ca212476580709d0f36fc4c68987115222c47434c039b7e300c6dd4ecb8bbe1784146834319f226344c388a911622ddc158831506261f1402f8e769ca7394c0384487890e27126bac5410a76013404a4487824202e42438ecb1ae93b3635c8a009d970e2c16a82cd07220e4c1c287ab0602361c4d38ecb0bb633e44c3899116ee24b41c04ebf95be3a845644e818e4a2a826bac0b902423afc243488589f2189a243cedb0b163b746ba8343051a22a4158805f1b76353c0c68e2f110a33e44c78987132225444588b77125a121c3e1838b07220e4c14683431d42188c01a8ac9016a21fc44f8ed31d01121e1c88393051a0d0c2ef87c1107a2b244088adf1d02121c37986550d9935d64548343051a0ac42c58cf9132224b46ba81030c46176c7664ee18aba15dc4d84d7599f22644496898716ee22c41c5839107263a841a188a91a9e063414682b11c5e22144198035107a2b24425886f10fe227c4158adf1d0201c40ac80470c52228427d864f04ee005c6ba4edf8936143276ec98d19f13b6e67c8ed9931a3b5e5ee8eaa9da71c9413b8d75838207625a7c18d15ad21c628d80490a79103e43380de87df00040028520872f2d3c71841218b160a3405c8343081e2a4c4ef8cf9131a261c4c88907122622c44968ed305ae0b3c16a8aaf148627043468a790a1e32ec6598ec111420fbc0368397062a0c4c0bc881110ca037c2ee81210c450e5e1cb813310d704943114397996601b465d83ef1d82143c1468397049e0c6406f886510c2214c408886b012a19340ac853f1c4618a21cbc397117a21c401a81591ae93b4e67c898d17ba22a43cb896514922aba207c0b9081e3b4c5044ed58e621a9454546cb851a26344c388a9114222c418a831302f21b2c0fc80210326037c03282b49da733e44c38b770f8e177c2f087c506860a34458831304a20c544c688a9120e162c76088331592219c06f806d056a14a40b88eb69da301b415a4ec18a2a0194294440f81723b042078a089d9f251c4494bd18bda2f42727c4dd0a7530a62f68c291819103e4e28d87081e0b5467c8343134e261c5bb8991125a3a844c689131152241c1468ecf032e0ad40328ecb0bb6143c727853c9d9f3b2c2ed850f0c4214ec71188949d9b269c6c38ecb8d1a2812760c9c51d822a3c764c2d71d8f1e5c762c9771d872ed467c4ec1881e3afe16b8a108703188c3e186210296134c1ef83e3107208dc435838101f60562207ccf9132224b44c38b77131a22a4483839107260a341a18d4f1d3238bc158818d00ca103c750c5df1d41103e41c840f159102e605c89e09d7b1e1434d4ebb80d202fa62ccc590f793ae641c8ac91d6e31ec2938419082220b4031880c9d5f20e45648eaf1d6e31ea757c06900c2103e416840f101923164758ac8901f05cc44a86790526203a0b9c64d0c96203207ec5db1d3902e60b980b9152203f42d68a5c81fb2a4c4e9858b1bd628dc46280fd12621ab454449258e4a2a3207ec2cf06720e2c14688a5115a229c4588b771726230418a83130f8a1f1c1e0812d04a2137c07e8839103221ac492815b190617c2462c9d31bd628dc1678a8f16d2274c5498deb146e2a3c1c582cf0672397454487c50f8e1c4c26f83390f2e3abc4c08127118902e605c8a129d6f144c28a880c9d6b22b45c988ab160e3ad274fc181041d393e1c98e4e9cf33aa4646484f8f2e25dc4538e2f1d3225fc496897516ee06347548e9f07260e443e08ea48173213c05c817298a716cc3878c52817302e450a489d8a1e29e205cc0b9113a39e44ed8deb1c3d39e644e80b91cf122766f5889c9d4b3a940ac862283a70a343cb8977114e0acc03580651c5e3a644bf892d12ea2ddc4be881f11661f143e385e10bbe3acc62a88391592209c4358897105a218c0ac80df0c520c6c27d8175002e09dc0e94eb5882e149c3b98b449d67092c12a81d498ab1e5c4bb8b8118a93aa63cb897516ee1f1c2ef85e10f8a25dc4538e9911662e040c6828d1d513abe2c58eae9d533ab475485130a4e3ac61f789009d53204c4088867107a037c128831a9d3f1e5c4bb88a71d3225d45bb8b810f861f142f085df0722315641c883d105a103c7568810913b02e42c5889d111e3a7c2f085df1d5228fc6c487c118aa3abe3cb8977114e3a64459828d0f7a0cdc18a83131cee3ab628a806518f5103e289840f0a4d3aa62c580b9113a3a7c2f085df0716223c3e28ea9115e2604755c79714213aa6146838b0672162c74c82b100ca28443cb897711660c5473b83129d4f149c32284090d113a7e2c5888f051a1f1c1c98391071628fc3cb897712fe229c4968e991c5e188c752815918aa3a7a752c86b10723a865f586209d3f01ac159818d1d41223e4cd8bdd111e1e5c51f488f933622a47178e99051a2684411899911660e2c19c8e9b077e0c541898d4f056209c40b8888e913b0a342c589db13920e2c19c889d0f2e1f143e389770bc2177c45388b31d320ac418a831300ca39da05cc9c501720b3c737cdeb13fd315e2358626817337ac4e280b918ae39bc2e787c118aa0c04391828d0f7a0cdc6b485b31a9e0de4452823711620c5406a87710d72143427085a09cdf271462b8c550e460c043de83370b66) (q (ReplayFast.packedGroup 6 0x3a6e4198ac9124217c42888adf1d27104c2934e87888639ae34787730a75394616d86c89c770d1c3d84dc3925636147494d67849609540ec4d23868a1eba63cc1d903ae087c13b484d8dea1eba365c2db02ae0f0a243c65303761a421d5c3fd097610c206fc0df13c109460ab807083a719746e1865d0d121d7c3578ac1085d0746288852681bf001c50a40b98876353a003c28d0172001c06f89d30fea2a441a18801146e0e2c16781d114ba3b843e38bd70f8a3b540e98cf9131a261c4c988a91162208c74c8315078204b41d5815a83a30b3c1c58343051a09442e784870b16385c3c3855d0a9e10e467c898d132622a4470882312620ac45a583bf151201740e88535081210ac2388a4a84a30e2c77141d386860a347748c0281bf27140e98343000e0a3405c884d18f23b945018cf9130e22c45bb83150f8e2f5c3e2812d051a261c458831304a20c544c688a9006a20cc564889110ce1b2c28a8eb701be06347684c799002361a601c2d518f121360e98343051a148c4268e3b0baa17846c38c031ace3a1c67c898d130e22a445882b11a460c52601c28d05aa300c2ea8eca9c77148c6c38ee50f8e38ec4ff4d3b8e5e110469d8c0c9bcb10ac29a4d4f8a3214ea674ccf919d21882687c78514192ec606780d1022605aa447c50f0a7511360098e7b08e6102c226484f8f6e1b82426c007100202e232cc8c7124d091632388a084570e2c3e341d39426001c3fa80b8800f001c508417b84621b8a003ce1b1d8e05ec4cd8bdd000e39ac4e9400782f602e412289db155a213c00340338d12246c3734007806602e40bd824514ca2ab44ed899f125a266447f899b1152241c1468e99109a074c54185110cb224042c785910c8a121406d80d90456001c5538a990e121b9c48d8d0f0d1121360bd80330172091453289db155a162c3fd888e848b266c5ee884d13362f743cb87fb1c3d00ce0bd80b90a4600cc2ea824513b63bbc556403382f602e4776824513b62ab45418de51dd62a844278aad0a46268441189991166266c4a288a9051a38bc3fd8a3f07160ce474d8e51062a0c4c1df8d4f056200cc06b80db031a073c0388ca317613bae4ed80b90ff628fc5d9869d15313b765538649153137964d0882301723b741c589d186723792122c17b13362f74122884d9cda2772122c17b13362f747768c890a4602e477589d11342208c4cc88b3133622a414687fb1392387c1c58339191a0c5418983bf0562087c06b80db048a09d4038884d113d3bae775817a9ddb05ec4cd8bdd1dda27747368aac9ddb162c291817b01723bb44ed8eef9dba38ee1678e3a9ddb266c5ee8eeb188e3bda775c99b1d532f74736417b82f6282273cc66b0f0105ee0bd8a129cef004c2384c7182b20eae419886e82f705ec1d587c694f70434029808682f705ec50843ab81720e2c1cb417b82f602e450989c505ae39b42ef85e10a4631c41cbc7fb13fd05ee05c839715222a3c0bd8ea90f8d05ee52e89d3017239dc53d817b151214444e982d7051a39b475689771702229c47f89010a4e19141d58409151a1c24344818b1236353c37386e3090a1c8c2ca83070f8939de4e982d714ba162c7768e6d12ee229c4598ea90f8a2f5c73b83391cf139de14682b1062a0c4c032812d1ced3aa61c58e798ff628da1cbc0b91cf23aa40e9c5d513a22a1452d8a83072e074c1c587fb146939e605c8e791d5328444e28a031dd63bd273cc9c50bbe178473c82d51de2162c50883978bbe17841cb83911d5139e62ef85e11de6162c5088eef03a70b5c7368977114e39e40e94eef9b0e1fec5094eeb8f8e0e2c77787c707160e441c98ef91dd53bee0c682b29df332241cb897f125a3a82778ca6714ca3bc46444c8f851a0d046474ea980d60b541468c8912ee229c75482b2872f01ac16a828d19120e5c4bb8b81114e0acc0c68eae9def1fec4e44eef9dde299a77ac7c707160e441c98eed1cda25fc4968ea49de7299c53282d70f2e3bc66388eef8ff628c2427c2cf1db9074e16b884f03a53bb616b879716223a621cbc2d7072d3bae5568edd8ff628fa724c39307222b22715c4f9087e11ca66ec6f912311b261c58120817302e44f044b98f8e0e441c987b10f5a18847508345096a2b821c0c4b90a19048619e8157078102e650a89c5024202e41c08a091dca281a1c0ca0919ba0b5416782d7059a048405c86c91dba33e44c8892d130e2ddc1c88393070a1eac18083811b0d1b261c88393070a0c043d58cf9131a261c4c888c716ee24b450385d50f861b241c08a308d9317544838393051a1444450858f0b22136436483f701ae149c31186210966392266ec9c51412048405c8e2b1dca3b143cb8a831dd23b944b28cdc9c5738ac774c8af132633e2715c38b07220e4c14683431a9e38bc158818d140e175467c89871322231c5bb892d1dd233e44c8892d130e2ddc75086231072040c7154ee99806017c2ea8ea10c422b2456f880d095a14742c74ee7822e034a772c5d51dc53b4e2568620825304a402480de8243048450a4bd38c8e19e2090c1211411121e14683431d8e2a3c67c898d130e22a44588b7705620c543e287c717ae03fc0218ed5025a2f4a090c1210172121c4e28a031da60b3416b82d51dba3b8e3e38ee19d86266276ec5db14223b8476dc7a90f0e2812769ced31d0f) (ReplayFast.packedGroup 6 0x3ee47dd4fb5968624647da4fbb9ce22b240ea822315bd3ee60de8eb30d213b8e3fe8ee29f6f06547dac18f15ad3ece0c8828f056530f661e852a9f63143c5c7c06b171d3ba67748b4a9f5f198c3a78f2e9efb1d2c3ec4ee5802639ec7be8470971f105c5c78ee49f5b0d240cc82b69f57110c7d4c5170ba214ea7d3c0930bce3a727d2c443082e39da7cdc0131f353e8e2f587c680cf0d5403382b68bdb17b46064fa187be1db41ed4ee5832e3b943ba8b449f3f1c943e24f9d881a192c33c4f9b887a11c27ccc14f15c13d9e7b3877719013e5e2b787eb0f513e561c78ae09f2717943e34f918a2e174429e4f8f89e61b827c6c7510c161f7a7c5c125024e1f1a7c4c7df0ebe1f6a7c3cbb511813e1614889009f0704cc6104f7f84a63dfa7c0c17702de0aba7bfc247077d3df626784fe9ef718a426884fc9ef3102c56b4f23882e3c8c63f4f7786ca0b227bac78b0f0138b61a48e2c843f087c1df4f738abe14d27b8c4db0d1d3dbe10586e89edb082c1d18334969f064c5a74e25869638925edc79717b60f0221fc5ed087e14ea7b5c137014d3da62888c7a9ecf0d3403582b11ecb22a47b1c98d18553d8635d82f69d6b01ac75a4f5f89d2155a772c1971dc93d7675b8ac89eb7071434d4f598e5620e27abc7fb0f793d5637b87ac9ea7010c06e4f518baa1f1c2c8838501aa0cba624c7fb18910f1e16383c705913d3e1f5848e9e9b330c1974b878a222e1a7a5c5dd10d53d2640b88b906ad2e1e0358b869e8f22544ba4f4586b20cb27a1c3931b793d0628885289e7f0f0c08283be9e7b1f943eb4f3b9e720f040818cb29e73041c6594f378ad2154a79ac1911d6d3cce2fb87da9e6306641a482ae9e5f082c3714f2d976a1eb45c089010ce2149a657c197195e1e52795c601162d33260ab83c111862f746644be98ac621de4018be883372fb443b819a9e5302740b54f278c9619344044eb5832e3ad41594ee5882e2d1415987731dc9242e485852c85eb0bd43d44f2580721182791c7730a553c8606980cf026e05aa78fc6931e3b024c7384f1b827e168278cc06d1e2f10642088ad69e2b32dc34a4f13912a261a788c13b02d53c3e2ed8df49a0f1be43dac34f0f691c360cc8d068e171c34385802e9e1b020c1624721805600a43904f0b8a7e349e69386929e1311142238aca9e0f0dd41bb802e968f1ef41ba8377168d3c0e2888c809dfb26343d74eef82220cca76dc32f04620cd2126c24d02ea07da768cbd5066609846e24ecb869a0b3c0cb8939115219dc764c775055d3aa60d5870d0e160b0c1638119005d3a8e1a986f90f5d3a66326828f12013a4656f8bc6970f0d0c1588b870a5139761728c149c6f1e2c30787550fbd38be09e80a09bf31994333800e978f136c0998ac89717017c14882b096fb0d3416888a912720adc157806700be1dd414786770cf21bdc37c840d15ad2dee29a811d178d29f63bf8df894b717a4606430f94223b241874963850a22b62dc85b5005d21ee2aa84ef181d0d0613f803c867f16e4605430f81be0cfc509838b051a0d0419b887b061e15f42b185791dc226ac5198a2f00d6300c28788ad172614ac20b8ea290f7280c6378d8686830e2c146887b061e15f42b18579068226ac5198a2f05aa01ac28789631472065c5c549638ffe2dea1a0c3850ffe0d02187cd870ffe1a941468a0d1bd63b8c5038a0f0a22193c3928e37112a22842f485e5114a24744a78e491db638bc74c8adf09123a14187859490f716dc501480f8bd21f0a1a0c63b07c20a146be433f81be258c508833f14260b5c19b8e5d07160d047708a3886830a3416b838b06021c4c2dd85a7023a2e5c51a83790a2208c411d879512ee0d044808a3d0c8a39fc37386e309da14961fe8c60867f0b5c19f8e5d14262df450543419202193c34e8a3a867f284c1c8838b067e0d0416b828d032e1e544bb897d12ea24dc453881f05660194292880f120221ec44c864d0c8e3bf21a0c7f9060e0cfc1a0838b14b62df451c8eef1bd629f428885e91cea12242ca8ea9123939b614283e094b70b5c736830707160e144bb88ff0b4e35dc53e871314b535de288859094b73c1c51a49638716258c5568d7714c9258e1c580df05ae258c7808a67146216f452d8e5d117e297a52dca6705ae0d0419f83051d22297c3ca8977129a1fe41c58a310f8237ac7718a5b14c617a471e8e749d231fe41c58a3105ae0e4c7688c5b14c6296c2f4869d0f2a3a44530496385ae0e2c1c280df12c639747818a671462297c3898ecb1e0f1fe46be828507c218f43b88f058e463492781c0df1e0316dc5094b11850a1dc24b1cea91cda266c3e1891d060a0c1c19f834107220e4c146897516223c047248e751032258c2c887730a3e1474406818d106e39c439984890b253c064cd87c3123a0c1c26c85929dff145c2c84efd83823be613b81d496232c4453385a714b52c462db85a3150907e60fc8312843701ac6448b11056107e60b8821b03f13bde4c388c70b1d3bd65c988a29de7143c4e64edb859a3b6a778c47707f610c2421c8430be13bbe7718a969ddb1004274845e9dd725144898e869717105c5c54ee5970e14aa771c5bd1dc52ef62ff85fb00791c7638e8bbc9dc72a1c770c3711af9075e0ed81d7048e09da76ac02711f93b465b18ecb86e622fa763c15f07c1))) (q (ReplayFast.packedGroup 6 0x4fc07a486f86ba0d6c017415b90de056a89cc7e3226f31b489ac3671afd33861618ce105913fc63fc8ff0a267110c66251318f8a2f5c6395031845240c210fc225043d44be07a802f027e0d9c100832ca25b0cac878512b8e7a1cfc01e51298e7a00f2893c2291e913f0e199832d027e3f0a892c50f1585448e0cc8b4304520aba890c6470ce9447e38186e49be7261c5bb83b31be6285288ec5af0b5600ba815c6492055446e78387bd223308f416451178c1a00f288ac6ed2035444e2a58df6a2232da47c9510f847e08f4165510d8d923e1c81e510b80fe0b944bd51098f2625fc496897516ee25dc5da85db0a1e329c6df8623199a3a843e38f8b04ae31c2883c70f0dc5441627691038b422dbc880c111213143fe2a990fd80a202825fccbf917a543ee22084f908e5192e81787930ee6191c0b9864b12ea235c5bb8c25200143e637386e104c6083a879c6e121e61b9287bc77b0fa21b8287ac73b1bfa1b943ec90f38cd643c6130820ea1df16c42d98f07150d314e3fb8c529a8b1e0c6a250ed89d2100425250eb801a127c10850e98936439e2d4802ea1cb0a7c00750e38eae1f7a7f9c5111fe5426609e9098a1c3191c63f50df84523f5a86ec41708dd436e0748332a1b3114c2a750d78e4a27d286ac07901360332869c1650c853d4e2ca858f025a3d4a868c1ef0481433e13d8770a19b192456150cb87423572864c28507c9027e04f800ea18f050c02d50c589c20e02861c15f0079430606f89e2a17f08b414450bd8c66058c6e58770a177013c06e50b98ace415285bc5630a9d354620b8d5099db33b46a450b584760cb22a1c5ef0f8e04bc2a150b388861c946a850b1a07a42be618822a89b32ddc46387c70f86163c12b84d918e535ee3248d7aa15b128c22f50ab882e110c6a850a98a1e2ce2853c4bd094d42962e88620a1473c4c3d650a19446065c4e3497192e2271284fc143074d42762d0811101e5426e01485cca13301540794b298fb62ca43eb48e191c211ba84bc51303222b6284ac37d0b42044426285cc9e1f183c3a887d69d6b1d4c3ec4b2982862ca2711c7731c4539162878e44861f0a941874e5985aa3ad26f6c3b31e1d086e16c821a800f0a94003497985ba25e2386c6c31bd9171e378870c8b87170c01585c6861f073418741d38e02074a003c7bf000d2e1e1468b86995f0b5c6574e2d859e38b2723c3f11c8d0fde1fb8e589bf713cc6fd4ca98c9e32a25fbc78b17ed070e33381c2a00f19ac8034f978f063e5a7e0c74b1f8120fe32f883e9d3f097c74f505589d241527e4c17d1f9138be02a8e2ea12706bc3445091853e1e0264ac14f1929423e3d88623045242367c58feaa1172e0465d50898dea1bcc57050878bbe3032842c08321070ba4163508186861eba83fc2e3058541f63c487808307060c3c0507b8f061fb472f501b8c8e406a83cc17d036141de02e82caa0eb0834371507381060b22765c34d1d963bf26dacb81126e36d21e2c3c1078a092413a50718e761fc4837c39d0fb136d66da8526a0db23fc2c7506b8c9a05bc33b50698e62419e3e282531ecd346e68d8792a0cb002c04350638a1e2252830ccef0f89417e11182290789417625a86288443088413a48858bbe221282dc64919613d9e323869085a30b447b350598dda192464d8677066e062c161505785ba1e5282ac40108c1414e28b85e518f941463e3904f825e14f2826c50f1a25412e1a887b0a093121437586e0a08f3cb420e50458886146446e5043812617bc29e4e4f89be393a5e8cc2516ee2f42820c1a7059140fe6008f40a07b0cf43d7503b81120b2281cc34f077d40de5bc87c4a06b0534311503388061182818c223077d40be3c98b130cf140b60788332a0571bb433b5029976a36fa813c1cb03d91b162c786c50f853b5676a84fca04b251c4ce8ca6a047143c69550219f0e0f0280fc3ff0869407666887c4a037105c33a9019960e263c3d6501787fe10c280ac9371221404e28b8e4b1f253bee1478efaa02303440698051014d403e01a887f037d403614c89ff20170cf44fe4d9b86ca366a7bec7891ef9402608d8c5f00160222803c20d0dcd401614c82c320070d841b1802ea003176c3e1853b09ba112a7ffc3a304161d4c3ef877b0dc53ff6105832d04d21b8a78fc77d065e0cd408e8231005d14665a48c251cd614ec2a0872f0ee6146428d8f1e9cd72d246128e6a9ff719843444ff98992047401745978a3a165a7fbc2991e193fd647f858f1aee1f1c26c812b008603fc12b8833107a2b24433881102e6037414989009fe717543c9897712ea25fc6cf8d1311fe2ddc4968419082e35dc3e38ea10c4204ac12b8ad49fe316f46be8be31fdf0d9c3de4fed8a222b0a764c93911523b2433c4ca18dee32827f5ce890c42188c27c810515c13fa61d087da9fcf1f9c3ab8fe5873e1f625f4c78717d13f8e32f8661001d3f8614d829d001d3f7e3e28bd71f16092c5644fdd8d5207127edcbb518553f6625b8fd7804e256c37d490580da3a3c4828cb291df124447788669fab11fc62f4d4f87d2353a7e9c11d02220cc27e8c5e50f853f3e2ba80ca99930b7c6644fcd821e03ca7e5c3751afd3f26117820e9f8f044c1f04fc5822e05a27e1c11101e93f0633187890d353efe16282c905d606c27dec78d0d353eee3238fb71f6a) (q (ReplayFast.packedGroup 6 0x51c57987c9007a0eb4279828524451f262d38af30b9e09a413281470076186c7de8d5504ba09841c283a9172e09040c5920d0f921f1c4cd8939239149fe006800b0f9e1f4c3de927d9e0e348293dca5f24f3413454c5277927a2c1c5c9897d24eb1e4c5328cbb14e949b6262843718ba487c1be8385081249b493986b9244d49ce1be8c5d24e3002c937d26b0b4149b6005926b0b4248be0a387cf0faa182c917526b822204fc07952698ec60902933d00305914996279803ca4c7051c930cdfb0079497e49c86791415497654c867924b724dc8d5525984d23854879525781e2003a668ccd11f3d495659e9253853a33925b2caa714a62a844ed8a75137a193c392844316c9238e5578a5713be27ec5528a791382110c4718c88a49b29444ec8a9f14e649344dd52518aae153c2b58e2e897712ec1fe842ea49f2c44017524d888639da925caaf154e294c53a8aa11f3e110c6688ca8a4930a3419c83149c9729945148aa714ea2a844fb828d0a1e193c7258f9ea48f037c51652458672086a921ca3d1f3e28ea920c61b001e13cc272842307fe00bc3ce8b10a47f173c91d523d8c0a00f2908ca0b2422266a91dc409244948e61fe800ea14342844f150d7a1ae27ca859ca99154e2ab45298a7515421bb485947cb8e4a1f2c775899aa46f25f44c78793207a28fa91acaa924671c9455152318c161f543e785f7098248be8b9803ca45b0ba416244c188fa1304286522b8eda1af43f881b306f60902901c1b304812af655e8a10a3bf480c6f787c713362f743ca91de8f3b1e743c052298886456a913c5cf244b47643e3899b13322f745da879315322a9c6a48aaca4471fec3b8520180a64802910ca9d14d2295c5588aa51be2406a6f7cdef1561487e23e84c1086d48768178a0aa437062c817443388ee0fec219521994720d344f852178346090290ac34d1311484e2868770a42324e433c4207840e0622907c3a5007948268a887948f9335544bb8975126e2ddc33c91d50f91475e55891d72411483654e8aab235a2aba905c9cf20ae28ca904c9df20ae290a903c26904c21b8a902c8050ee1476e8ed8aaea40724d45838b7712fa1f1c3ca8aaea403043407951ff81be28aa652ca79154a329452b51fd95622aa48a48aa283071e240c1869aa3f71abc2174c3d987a1e4a8fcc64f0d2147de5458a25147627cc4e889b8a3eb143c50251f394c6193c53051f1943a143c50d51ef88fe11dc2a751ed8f262a9a8f5c939128a479c8f251e9807600e41d751e79aaa47828f2ca9714de2a5452691e3888632a28f0c6790e1a27d40cb89d8a3bf2a9c54c8d7b15590f361e883cd0ee147761728f0c98132a9c54c8aad14ea2a3c8158c0917f5476e5538a9915422ab47cf8c090e1947665578ab10f26475e5898deea39735548e591d5205e3a067408aa6a3ab2a5c3928a94a3a7387c3cd51d1955e344c53451cf8f262a828e6caaf1562290c4fd8e1f069a2f6a8e1d1c313f5472e3e2899b12722f748e4c6790f262a62884d1091545471e8178a9aa38b2abc8178a9ca3872abc4ef8a9d032e40ba8e0c289100e1dc2884ca8b154229844f98a71076a44228dfcab114ee176c54851b3a36629ba8deca8b0bb629c28ddc1c9031135566aa8a970c9e2a528dcca79197629a28dbca750bb62a3a8dacc410f8d46ce2ed8a88a3631e3c3c051af85860b241748088a35b192481751ab92ee3a325fac78917e946a6304803ca34f00bc24d8dfca34b0a6437187051b9604f680190da80ab04f402a80a6a347034c35a801ea1a72014869494192823d9a8d0c2a1066922fe2de88be8263053431181310179467e0de87290d213be60dd8ef8a33b105c49b8b81192e425e5a28ec10a5a425c2934f7785323dda8cdcfe1059146663b88259045a1ac414451979976149c2888a6a97e700bc59e8bf2989f142c6275195852a22528c9c54f140946463a587dea31f3f843c0518d80ba034a8c5c77f058d46268c18083098a35fc783918783520b2a8c2c09d0079460e0418f72943f035c50f51818fc645328bfc5fd1a5d45f6416917b90c20372584c749161143662ad90d8810f14d44b680869e7b180479e5179869a0f028bbc45b0d3545d61428e0507c145ce12e8770a2e320242058072a2df087c13981da9d77054475d516d894643e28b5c45d0079230619e8a32812f010404b481b867a048440d88c0a2d3293452a8c9b14a1459e63a8089005206c25f0cbb50f5902ee17080130f362f8405d4b5585c2004c5aa5165834e0b1a8b1cbb7110d458600f857f019d457e2298550a2bb0a6c007515b8a1e33128acc4c90fee45641f083dd022e0bcc017823306620cb46c981350542169c07a5159899208e401781111fa60cbc12c829f0e0608427acc72d1eb1338e1d087d897e701fc16243b58bb645643d883b50f2e25d44bf8b77125a338c5fd43b58bb60ed41de8bf317f545662ed898d130e26445ee8b77125a1e5c5fd83b90c45455e3b6876504813a7e4918e9ea2ab1e1c2ae854ea2a70d9c6e45151934e453e16f89fea29b31b460bcc171f961ef28a5c2e71f2d0c5e18d831705260a541a3834515ad45263928d1d1945451e2dc8dcaa28b06841614bc39262191c5e151438e8e00f2104c209007945060a386011ab91a8634d86a108bd44fe3ab87d8a27b1cb4570513b8666) (ReplayFast.packedGroup 6 0x13043b784e125320902953c39d0f021f343e8919903124a8e92b83329f9f4a742d18059073a16bc1d2816b074644742d685331faa13142048ef10862120494f92a7047608bc35e92a305320b1419982ff00aa3f3a953c3a50746499c9514dd98c161d446ec52a38d4e1af450992a3040a1cec952c6e5094200f2951ca1125431e4c4bb893723ce282a94fc6071a21499e14c9266a53b498462e529986561682939c1430079498e17e83e498b72bcc1b38c58863b0c9c18e824087ab1f343c043ad8c0e0f5202cc0590cfa0eb49038c5b001a498c23b4c5ba4e6168c62d4fd58a5e3f5262dcc5b075a016433e868724c214cc1d4929925371ac49485299a4e21df41e35297994e2872941c78f24e1316e1d680590cfa1f543568c5a8fab16643ea86e098b70eb402c847718b649be2d19260a46328a467c89f6a347221c5184c5b875a11dc02c867d240e49cc21585af0a6614bc2d6911d18b6468c06683a124621e0487b84a121952ee65dc8792a46334dc664cbbf007903361c283a7213e332409c80cb03d603328d1c3ad00b219f49038385003e1cec37086e3094208b426087710fe2332417c909f019d316e1d6847724e6447429980590cfa0eb4343873b0dc608c4164877d24e111de00584a324dd0f5662f8fd508ee34421d6c0590d5a0eb21e5c7f718b50eb68d183cb075a0f526a9c5f50c5a18ac8b9803c87ab051c1d484330762186c134825d0c5648121d6d1a300b20f2c0a38687098a0f541e585f323464a6402c8385075a1ac46a943ad80b20eb421384c5079617cc2e6811d0236051c302803d04d213048d1868705960f341d451a38796051c918469f898245ca1d6c3cb028e016433e92730b4610ac299852f252e0eb434f9283028e1e1c302878108c2155463283a905e61a341eb91a2875b4a5c93985a30796051c9419297253249cc2d185ad0a6601641e58687098a18142608147070a1ac41d68d5324aa45741e352998d3a016294bd273223a168c1e5860b09821f543e78147162245cc1d343d595e60ea41d88c5b172e0f541308240a513299c2878a7687974a241e5528194c64a04534529594ce29dc8268aaca4eb241c5ee9274937b29945148aa714ea2a844fb850f1976193c1468ef49217299451489db137a27dc03582d5051a242a949ca67209a29da940cf9f14c149b608d811d059110ce01c9280879710cc939853300b2168c34384c5070a1ac434e86ad1aa60ea492a83c724d60a6c1e54d5381be289c5128a29138e28b44f1872505ae2da43e2443380b219f4939920d0b5a447429985af0b461a1c35886ad1aa61304273876f0ed600ec27087d7074e16843be80f3078e002410a8241066e284470d84331425354e88e85ad0b5e354c1cf928524d9354e90683a7007609a4130825d1aa61dc412085a10f9a0dec5c280f2a4e70164930c6af18bd3b6606f83d1943647c468943cf879e0f4432148c38fce316a325cc3b197510ce76c87b0879748e42d0405980b20f2c0a3859924b210cc9328ac0886701641e5859924b2051c219911d098a10c423e81470762051c3e787d516220e9a219c4c518ba407c006926087970f2c02c8409086611f4939841f1186192a5adc203007a19ac5ad464b8b4611a435c86a70d7a1e3c325873f076204fc2d086d924e24a4606f89fc8c970ea42d1911d18320f34007803f12aa037c50a8a23143a288451490a10c9549c65c28617001d33269388a2b1522290455689f9137e0ce46645271a4e2288450b89a91452278c1a68cc8a4e348ec3d88bb5235548ee1a1833d13c948ae02d800e91870164219847d090211fc26284090e762b0421a85a30a6616b488e8c1911861fc458848c38e762c9c35386bd070a48ac1d3909f0272032c17f800f12aa47dc4618a12a3ef387c4b98a3e91873b5c461898d23ee3ef491d86470f2a40bc4bb90a1114e25c2915c6bd0e76098412e92070ee219143bf866b001e48ac4aa82cd1dae263450987b1066e0b240c58fbd0cf22c1c4be8795247728a44438a3e9f7b288c4438a388867131493843cb898a3bc4219878b0c0e153c23f83ca8867016421981470b3249641d8443380b2131477883cb08fe153c2a8877b0286481c1d843cb898a10dc1d585af0a5e48ba02cc4330b4601641e5814725060f2c302814708663ef401e82690b46130402c911d24360ea27dec3cb0b9e016421985ad070a48ea59acef10d4e2cd480b8fbc875b0eb4403917384d245ca1e5c059079648341d85271875649c4218505b81be289c5118a2b14524284376905a879700ec6a992710795486e4008b10879710cc2d1803b0982131402c911d0b5a102421886b904c209a41d483cb0d4e35521e5c3850d4e2c448ed8a0b0796486c8ab522f8aa242642d040598866168c02c860b098248ba947c6b908614a3606582f6a517191434d8d5480b30164944c00b07fa49ba02cc433241a4474262843108fa01649369285074d4a1e0c18f5aa50b1fc43a38b10a4ff1e4c4bb8bb50f622a445208cc9137d49b601e920d807204fc3e4cd530b410166219847d0b5e00ec01b826904ba354c2d080f30f921a9c02c47c98f9a1dc2219c4c508120df4219921f18ba407c21b800b08fe49ac93685a70b42051c93f87c9241a4a0e30d928180760ec2906c7870aaa1e0463283a923931fdc34647c9a4fe))))) (q (q (q (ReplayFast.packedGroup 6 0x44742998c19254a12842cc859d258e1b8c3bd877f23de4774962c0a524554a9670a86e514fa3f2459f521d81be28a451189c72142278c51282d7259146ee1a189e08db34874508447d80a2003a076c66b04121b8a04ccdd9256a10242628c5d0a6644743ce8431241a11f435392a5006e4b1439180ed0b3a1b6436e92cb24e246ec3be800f00b624cc04c82fea3770a6c0d191ba81db4b4c00780ed0b42173c0a292d1053a016a969c66b04061b9a962c8070ee208b411a82370dc61dfc16480df14264b1451452a5900e44ac3b8822d04f64a92961c0e301da4b0a968c0df145228b4967ce1f1a494b365218a33194e28da965c0df1452288c8508a251c3e4b263ca8b1317a54b1e0ff803ca5874b0c01752b987561b0439c8cca9bb34ad42628ef1086211f46ec873b18ba447450992b90c1a166470a803ca5734ad4262805925721cec62e911d241a14cc2048f890ef61df4371822f04620b2450892c59c3638744bb8937114e25c451190a117a62892961cc19001d4b0603e800ea57f480416452bd94ee2a8c63e8a54a57735ac4f052b98d4e198c7be83ab13154ade5398a8d247e2fea95ad1ab2559477e8ef8795247e4a844bb8975126e2ddc38692330f854ace4bb8937254d2af655e89e0a55b102492d4f6b81a625547b580cea5574aac3ca4def953a2aac5588def158a352292dca1324b64a9a955c977126e284c953ca0b141e382463152a194460e2c51c528f93ae289418789f2a4ff1314218526594560e2c52052418e4a34328edca29147e0e2c8ed523f944e0e2c51e5237832e27e28d5c5ad18b944a613f87708f93364c1f0479d8b46317234fc93917ba1c348f644e78dda1c34583897d246e1e4c5144321953629545518aad14ee110c8a88c76863b3ef43d88d49173901663e486ad00b21f2491f83ff24ca447429985a3225246ac1fd83fd001a1aec273869f075e0d6c18e8d5303660b9c162431da4ca447402c87c9247e0ffc89491ab07fa0fec27385a30d3e0ebc14291cb0b5e0034005831d24820c8234fc6bb04ba1a7c3ce92799aa60c72273c3a324fe2bec59384e7007949963e484c524bf1ae421b525d8bea13d291fc7c9247b131459a51cba47a45526a9c29925552cd6356928e8f931f2402c912923562cd43438d5315e60d9c8e28deb15ce0eba8e2c26104ba09026a9cb350d0e01643e4912923560fec1fe84c5238a16a40178d5306431684195832104821dbc95051c5966a1a7426280590f920ff41fd91292356109c8e286b108421a1c1c285cd01d2046c2d092670b9e497c50a83990f8e00f44cd860517ba387492551c5874649fc01e84e50a0a168408885cca2530ffc1fe86e7240e2b0419585a1028e4992604ca5f24f229ba57dc3a315f52cd63e483ff07fa0164894911d25461f24894841f223a16b41ff83fb07fa01641c284092356497459a86c1050630248e2923f0f1e16841948780a38b44741ad8399070a355491e85a1065609040c591cb23893026894911d0f92107c204805907fa0fec2d185ad2356497492f4b35a25216b420480590f920ff41fd85a3223a107c8d5925d07fe003426283850d52497c1cc835b050a00f40e28743166a1a6c8ec923f244a1df42d084f5065613dc120818b036630248ee879312fa30fc95391ad23654a9e4ec8a511cf626ea92fc8070d3e0eba92ec3a3073a49fc01e876f0ed613945fa85a10d82355419583210482062c0d4925d238f471c92f902f131a475e51c8c2b13e144a63e483ff07fa01648948af323ae4a8e10286e6a3af44a402c8af3098a10dc353921f0f920fec1fe8409235637ac1b3927f075e098412e8241031628446aa921ca253131421b86a700b21f241fe83fb243e49fc35e847f07fe102489490950b4216a4195802f15b6475a950d157048245cc3b1922789ea00f28ebc32906420cac3c091d721a64ab43c751d78f020e148ed878f23ae35541c292a314160974120818b0cf224d45838b7712fa263c9218a1320ae35244ec512980b21f241fe83fb243e49fc1ff8409028e489c90391291581489e1c29226a4ff0e8c1d2803d0c161d1c27a47c9898a1f24906c6b10d7a10c2901ca730bb62a328d5c14724193f3e3c68b8995da1e025adcb8914dd1f2694e85ad0b463f3c88e82170a660164262838516b61a1c34e92670f920d6c1428241040a2854508913d9c3a25dc4ba8bb516ee284c3e287c717ae1eb43d890d706aa283c7cf8f250bc22a2a792c6f322791f2694e85ad00b22d6c343869d085619f42d18fcf223a3f54403869f1e4a0ebc3c7803901de051c95387c89e4b4a8c79283ae8d3f00ec34f4b5ba53a16b47e7911d0a6601642628385081210c4353927f07320e6c1ad828516b60a648d54b5b94264a841028b5b24054a8695091daa56325dc957c93723cd4ab67178550a4ff131421886a708fa3bc47e7929d223a16b429985a31faa0164403917324fe4a8c3c783af028603bc0a3920d25521e0495392ab853e06ca954c77f0cd648aa953c2050f021b8c3b1831ca5470ebc0a181470aa149fe88e8299200646ae933822f03464a8a7e7cfcf0d6201647ea929d074a3f3c215801f0b460e742d7816b0a661314343926705f2034c2d6911d24fe28fc4fb8aad1fb646aa93fc05907461a740e486870cfa0e741c2927f066e2bb43c092a70fa6) (q (ReplayFast.packedGroup 6 0x2a9c9848aa0a5fb392c4ba8793251d392e5bb8c25247e295c53c8aa5113a31f22f8c5f9076617cc30f85cf0b164e0459e93010be228a472592fd13b517c6980879312fa25d44a38b77184a1f1c2f89368a27f1e2489f44e789ce2e7498152ab945a2ac49a8833d14853e869558fa0a70320142fa834186820f82955c2cd255628429bfd2f714522ab48578a3ea47f48fc3e153718d621a7413f83e10ebe4dc29bec9e9032e27329b4d36914a14dee69293798e4a28329bbd34322ad4dd6801832ca687354c196427983fa09e299fce1d12ee24dc9a18a0f0c92318c99f8678a6874d0c54b5373807a4dc60e3826aa6df435c3928aa3069a28ea9b6d1d51a3d4dae528890f26d148ce9959232a6d3298c54f8a7326cf143c63e41dd83fa0774120536589ca13cc3b85363a5e634929b0d2cf0f862a9c5298aa114ea4d7e4cd864f128a30729aec67d0f014d6e3c187e91ad941168228a72a6b34bc43e14d398efe167c69c4d9d853e36729abcaed065d4a7614f929ca6ab0a243b84e01a3a625dc49b8d55259e380486b8679032e4d4e4eb872513b14c5e6aa879312ee25f44ba897f126e251c5bb892d23ca1f0c33a870d04ae1be45398a51262e2a329a8ca9d15564cac558534fa3a625dc49b8d551c0247849a6d2370cf14d2e5058a1326934cac50751298e921fc48945347954e2ab49958a98a6174c2c8e8425b8982096a95cc6a70d524ae29a2c2a10f014d0e3c98977126e282c9a0d1ad18c64cfe3769236a67b13bc279869a83bb07741355237a46e277299dcdc114014ce66129337a5ae281299ac15713714a7610683349b47026402c8299253a1314299911d2006368c933504594a22a7c4dd89d9208a4932999c29906b24772998c42d24cd4cbe100800ea65b0b2406382c296e72ab45588aa314ee2aa452a87930c9e2dca995c70d158a326a91ecaad13ba2a8c520872524794c0e5538a3d13b20b749814e019532275451c91d52479096e01e82071c02096c3b85329a0d22b82103c20700794c8e803800ea47b0b74692503b85320d6472e903a9ca31cec8d34099a47a02624cbc03b132d26864d09297256e37d439291bc8f431df43d0932304760b124d0ca131336268449c88231ca21c3450553238efa1e841634ee9832e3ba2930ca9513ae28ec49889f296432c843ec519b8d5a0262799c2c905860bb404443ad8f061fac799409981320eb42d69260875b026434e83ad098a026434386af0d62317c299919b142142be8578886a337168c991919b25214c8e99180df0f2628ac993c977264b2ed498a53239fc20b241638337059a1e54990c977176a4c7e3d88a12a62f3d2c7f5519b967a466a96eca2b156229dc4ee8a411522176c136526f910e30c46865163a2c61e4a7eaca31209a28ca5a9ca4b14da2a2c54689d316a627ba1d6ca1100b23f5404c926f075a10ac949911d0a6616bc26286870d621e4c96e897712fa2ed44a3931b0e461cec98b8cc3154629dc52a8dc115514c5e14287f107c20f7498b9319263b057417e531b8fe22c443ee84e509814c663a49142a62f2cfc172877d1c0a3e2296eca130f2625dc5da8cc325ba4c563d8923b13c630ac50b52dd85920b2c8aec29d22b94a4e3c5929f1b2a13c42305231a4764b744f143ad898a1a1c20485cd075a4a4c5568a6514ea32ec483898d262a48c2949c3d10f264a4c4bb8b81176a33e496f93159fc249b2937d26f01314c4e7388692a6232ddc5068a0f0e4a1b6636c87c2a61f283c977c7251a3d49065458a21248228da728ca2715522a3451e89d91ca226ea947d2ef155d2d4e32782d708862d4a490c76f07c517c694787250c9e32a465187c304a6136c0998833124222ec2f88395183a272c18789e696e71c945b98c1ca61b28641c58a2ea6174c148e78793154e4c265298a6514ea4c1e392864f20454c164bb897517022ddc3e193050e4a29c465d8a60a60b29cc65d8a62a607321455452fd861e27da91fc7c725fa48fa980ca2d155e2aac55289df113a27ec14682d725ff25a45cc52fd8e4a4bb297dc4ef08c14be616682caa5df28a4977924a994b2abc5558aa50f26193c4be894719494bde3c9897516ee4bd63e192f3941a4bc63928a0ea3a322748e852ef871628fa976ca25071628ea975d1b7155d227644e8a68a5cf201c97352e98c660f82973d1990dc54a5e9668d0d252e2882972c1ff04f309e41204f8f89423e3a971ca210bb62872970c9fb05a6290a087c10f1a6d0bee00e82fb03d94b7e4f58cbb13d14b761a68a16a5b71cec3ee4dd1821e374296cc2f9019145768ae82f8a5af280463e8a0c9f8f298452c8c7d1489046608c8fc6a3bf477c01e52d581ce003a969c06b18794b461ee83e105de364a965d1f514053d1e7a38792a5930bfc49952b585c60b1a954c6e104c61b9a952c2d9134d4a0e3a98e14a4ab067c0c451ef9456362455851df8ea607fc37151918f1246428d5c69f131937660d482c298bb477c8ed479d858a07941644099a356026236cca050bb6282204cd2b500b210246ec8099098a3f5462e8533223a1e747788431241a0a14353921d167a47bc36c875f07c2314409d81352552154494146d9a43a30640079255031608bc37186450db147be2628b3d18ba4474142879d256a01648f7875f07c20f741728fc4a3df131459e843118ba) (ReplayFast.packedGroup 6 0x1ec419e8a2c91c74e14975879312ee25d45da8b77262a4a5c558462f8f4616b427385a3223a04ec2628059081202646d1920d0c5e35546f787cb01e2003c14f8201065a0cdc9a3934f23a646cc4bb893723ce4d323e5c5a126a23b6c15092388c5f4474102862f0efe19ac92b8eda8f4716b427385a3223a04ec02c84090f460ff41ff841f0b421b043e58def16e642cc3c9897712fa25d45da894716ee1eb48f286ed151a29cc2ed931717f51f2e1428adb131608c496847a3a23a131402c809910de2bb4197832d01e24cba3d0c86f040a36740d985f089cf16b488e84c500b219f4343842b0d62109c04c8da309ce17c43178b7326121df419683370f6226344a28bdd23a62a845578a7514a6478c553462fa23a1b9c2ce93828be30a14437824089cf109c88e84c504024c2492b8f1e89031ab492f439784621b9a151c86f0661084e1f087a307b504ee109859b0b32131402c84090d5a1ae435d86a5166a3bc480b8437003e002c006852f0b5e14cc88e85ad0b460e5c09d87870c12472c7098781255212041518d4301423c44660448183fa284c19883372692282a1cbc7e9164104ee10986ad098a1ae421b85a30b5a447429985af0a5e2cd4006800b0d76007c352859b0b9e0164204899702760e5c10a84810f42260c6a18f1101962682240c7cb0366037c142824123fe0cdc8db43978b9e3c7c76d82991bde418c400886f1cbe45d209dc2130d5a131435c84370b4616b488e85330a5e1aec00f9017166a1a942cc85cf00b22b0456d8f8f13161c8c3b182050462186c0a2813b01960f8450a826da52e266c4cf8913128a24b45028a0104da3a1c3119335147509b65488a21215e28da109d27509ce01642cd821315e612048d485f1255a131431784370d4e1af46f58a110b9e28542048e01168e0e5c4e2826d13f918be93a84e700b2166c1098af323f612048d485f10486085c2d385cf08421a746f5862f151e2a9c5578aa114a628fc91f864f1a76267c4968e891d1e3e64311462f8d3a49d42e792f709ce28522f8c367163d120627382130b4e16cc57992ad24ea47ec2cd84c500b21202273c2130b4e2bcc305860d0fc6130401e8749219d12062e78409090210dc35386bd09ce28443c989751bd62ddc91f8a79209a29a2273cd5506ce2f548e18deb1c022842240c00b0b9e102421086b10d3a37ac2bf8f1125fa007c1b38bd501160be406988e323ee2d949bd90448427131495685f10b9a047408b811b005249d48fd83fb001a002c2cd85cf00b2102427386070c12084c21b8def08fe120435386bd036218bc7d0921d25f23172317cf1f17aa15540508a1301a60b343178aa715422a64676c72519d918be70e8d2512ee4abc8ea42138be2139c30284c124ea181c8fd91a9098a4ab42e6811d022e00a4006859b0b9e016434e862f04264dc49bf8a2d270e2ac2317c607066209641318771100e0f6c1668a110b9e4d8c50a462d824a3faa273c4c5255a17c42e6811d022e046c93a91fb0b36173c02c84090c5a182c30684c1007a44a431784370d4e1af494a8c0924ee139c5ea91e68c5f002c204868708421ac434e857f003e4a543178e4b0596260c06582fe9c9726f43a2cd01262918be94a926714221e4c7ea897717022ed461592de8c5b10248e892950c5a10dc60492770d4e1c3498291ec8c5b1024210869d261517c626285a9005e18bc315862d25ba4ab493a8059081209ec3b887230be21d147254d218f1e3482725c5f70be617e42e792951bde1f0c4cc8bb5063a1ec419b93808e8b4ab426285f1086e1af496e862d0c5616a4017827b0ee21d1413192750be6166c02c84091db60cc41b08fcc8be347ec96e862d0c5613142d4802f04f61dc43a2826324ea17dc2f9862f255a173c02c84090d0e10843588241246617c494a8e4b130e330a919c4c50b5200bc8fd92dd04f618b4315877104c61a1c12086b108421d1439192750bee17cc2e7923306c24d8450a52ad8b5a47ec213927525594ace4fb8aad14520d0c9a343218f264acc1905317a3b22dcc8599317177149d68fd83ff0b3210245608f8f25521c8c8d4803d271249d29c5c98b0f7949d630685cf23a21f0c93a899aa71347ec2cc83ff25523e3c01e860d0b5a2b6c88e822f045a08c410291a9083e14cc09d8ac10e46173c02c898b0e720f849c282cb059a3bae7758aad1a4a2ac2775ceeb145a4e1e5218df39be6221a775cdf51a4a266c5298aa11dd629d29c2d385155a27e45588a4105a634929c2d315131a261c5ee8b770f261f0c55751fb80b20264262938523f610d29c2c59b223a4e0e9a88aeb1db54d4614f820106694c26576935ca56f4adc4fc5303811224ca8d4c60523514b762fa85f900794afe14c8780a56f295453389dd153639644df52ab865a09641ee4fb194a2276453989f514c63ec44dd52338d0e1094912c86f04f200ba8f0c27f07c12c863c18b209343268495547cba5561f2c8f5899b247d46de513932b144542c61928d530481418e5058a1323d6266c3e18a0f26de48ca3e5caa914aa2a8c53b92650f953f366aa828b1426282c8f08a03140a418c49a40e3967a3f3416482c301c60b940444d7b9af628a45568aa7153246dc51f86ed216135ee3c992dd12ee25d449b8b77256e4c0c9128d7b23653f367e692bea6074a846bd9264a603))) (q (ReplayFast.packedGroup 6 0x16a412d80c101e604d43f7864284b7131402a80c7086a04ec84a85a906fa1684005843708fe487c80f8ef108120304079922f026a190c4c58def100a30c48ed40c180aa03042048a111406413450240c1898a0154063901f06fa10d409d90950b5200bc951843708fe3bc402c84090aa21684717800d0d7a071c5088a0b04b61d7c62780c10642284c9588e1c83a7131424040e38f0e155a063c4c500aa1204063919b07f60ff400580550276016407185b30b4e168484c80f3026a074c88188c3084215fc00584090d6207743f18ae7003e1f745a383370e46022c065890b140a41341ff8a6083a7015407180c72336368c343800d07fa2bcc00585b30276168407980370f1e19f40e98adb04621ef233ec6870cfa08542628d2124fa455c5a34da3898a1a1c063919b07fa1084071800b0b6604ec2d080f31bd604d484c85a707f601542ab922f0efa16246d1808b0d62373a700cd871429373e00f92d89b473c1c9964cc18f262d96392903681c7031c8cd83fd02760fec5b291030b42002c08880f3026a015426285cd08421a1c02c840903ba1fbc7c487dd0efa1c8c3b18cc107c6038c16689bd0f3225f44a38a050c96298c5308dc1148933065088c3198ba4a525b2c0c723360ff409d85a100160444079813500aa13142e6802f08420fec00686870cfa016420486b11862074c5608adb0e461d843b182310c860f845b2929518ba2abc514926f147d2d9626281110b9a42642ab85650efa40245b28a129863168408880f3006e00e4262802f081208543ac8c3119820a141208b3d1a41330694a928f18bb0f448b18fd49863131408885cd005e42642a885570c7218dc2b2877d16221dc48048a13046e2d961648b3526290dee1bd8a72963f400c14c8f3293431e1c85b40c780aa04ec26280590d5a1ac435780c7097610bc7c4800d07f63c7c58f81c7022203bc01e802f0e9209ec6e740c78d0e015409d84c50d5e12ec217800b07f6168408880ef005e031c4d0836718b21dac3af862f22ad031e34392670532401404480c726ba030c2a8878e9343015426286af097604ec21785a10222173433e802f254603bc1fd800d0d621a1c02c84090b16071c0ef825b0e461d8c5098b350f620cdc12089a1147630ac4f94b35931a2f748e98a109343085c1f381ef03fa2684265803c9643250c4a38bb512fa474c4fb8c2b147d26865088e1d12ee2e045da894d0f62238c3278e850daa123c4748a030a5a041c41648e393ea30ac51e425b8b4203bc12d826d1b9e00f23d1ca751c3e13021ffc3ff1286251c5c0897d23a632ec53244c194ea27ac51987951fb625da1ffc37b1b82294c8268a4486f72a9c8268a6284db141492e425b8ede09ec91341df900a0a1443783e107ba059417e40558276016402a81df0f063e220efc055027613143568ef122aa2cd400586b90d76007c1d585a30b5a447429985af0a5e016420485a103be096c84c80f3007200dc09a84c10eb2032c90d89a084b7096c190826d14290c869338299045e4dd2136ca0b140a284c8f59063131a176c6a48a8c84b72004142886f07c20f741798d9283bf015435686b9075604ec2d080d5098a3bc48aa86bb003e405c59a85a30b5a447429985af0a5e01645608adb25524a8c391873d0ec607bc118822f007a426409a82130196077c164825b152229dc55885db04d9096e14581df201a096a18cc6471839096e3d8898716ee22c494b83191459077e8ff9247262a30c494b405584b614bc26283ff1de24a7c2d685a3223a14cc2d7813b00b210247c4877d11c6002c00683fd083e1684360805501e600dc09a81dd042a077c0d492b505920cdc9a381e18f2625dc5da831d1425077e6aa86c1050610240ef837b256609040c591c683bf1b0414184090fe24c6c1f08723066e3554959879312ee25f45da89470f6229dc52a8c1d1545077639d8ac080ab016409d825b098a0ffc77888e307fa2c7c88e841f0d820a0c297929f1f12168402a85a30efa1dec2d6853308124a8c07787a3007a1d240fe81dd04d60cdc0dc81df03c24d1c0678320963f1d1c3ee876b09e9238e12d805902763e243be877b098a0ffc2d6911d081202646d1920d1e3e03c42ce92a3001e08041968337267e4d1a1ffc5ad084e368c21585a300b2096c297929301321a1c33e911d0a6616bc09d84c508123e24358877d1e3e007c02a80f10b3a03bc95183ff02d6032c007820103120cb40dc833711c6265e70e8a1091c725dc4be8bb5187e251c92687b114ee2954551844309cf193c34943ffa63648948a1425b8b5a44742d7852f0276131420483ff04b63bc42a7877b09ce0ff491792a324b51e8e141886f25a20cb43b5875f0c5f07f491344e787fe04ec29784c504b63bc42a7877d0ef616b488e80590812026478f80f10b3a003c9518201065a0cdc9a5425b87fe168c2d6911d0a5e04ec26280590cfa1a1c21586b1084e026427385a101e203bc984877d001e08040c485f10392201c01d825a89cf167482a8f1f0a9d0ffe2d684e70b46447429984c508121e8c317841f0d820ffc6aa8def16e642cc3c9897712fa25d45da894716ee0c743d691e50dda40bc5468a73147a062c6538c2b24ce435a1ffc3ff07fa2b0456d92a30e4608c411788e305960b341748eeb25d648244bb8975176a2ddc8f79297259a) (q (ReplayFast.packedGroup 6 0xcdc19681ef129a1c943278ca919461f0c36a82530bc20fc409d47a3801e101c21c8a0d1c3a25f44a386399952283a21ac77b0efa1a2470e891b12ee2ed450987b10f5a0cdc114832d070a44f204cca1500c602643578435154229945298aa714ea4bac98344358d621abc03180990f2625dc5da863905322dcc02c87b1066e1e3c0ef8299001203c42d08547097a10d2343cd81233118e65b986390cfa2aba31cc63916e644243438aa725d61c949b04687a212387c8e9897516ee130423f87c10e4a4daa23fcca716a50b067f18688843b284470f91d308fe25dc4be8a0d129a251c9b187c10266283c3278a011952328c36a86cd0882094c0ba821d03ee00d4448409980c61abc358805901320b0414c87810cbe198433f926d0b9a00b492b854c85830b045578ab10cfb27ec6438a4285830264160447fa3a625d45ee8b7708fd0b065088de31c3e474c4bb897d12ea2f745da894716ee284c23f936311c61eb41c28a0d0f8204cc3278a0108421bcc6518439088210f412985571a663f8c09d829f15da1a240d78407092e426a09dc94d0b160cb40f786d5118a123a04cc01f0ef61df404c86890276069c2a682c10cfa28422a6c5a1097a400c2a3cbd50666098410842c18ef603c4088859d01de05ac1608547080e003a160c77b001e101c2a680cb0582034233ec2ff241225dc5da8a130f620cdc162811b005e022425e8c1082771dec344877d1bc604ec48d90da8c7733045074639a496340470f91d312ee25f44ba898117ba2e044a38b77184a208c23f9281154a2aac4ef8ca514ae2ac453c89fb113a290c8e6904b0c9e2d840de8ad11d2631f40938839206220b2317cbd115c111fe92187c521ae11fc7cf8f63154511fe7b18aa883bf3f8c3c0413b8ef61df4344891b02760cb41c28a151426077c5088abd0f2a25dc4ba8981176a2ddc41187c52486435c8188ad083bf284450a8abd0f2a25dc4ba8981176a2ddc41187c524862f5c86b904b22f2283c5688f8b1e4904ee11d838280c716942d4802f0d5e1ac4031813b03be0a640d690051cba40ec2c280f1195a3b6c13cc505079d077e40281df070a0e641cd924b142a386c3ca897516ee1f143918b1104b7141401e413b8b4a16a401786b100b204ec12d8299035a2cfc81d80f1195a01447af85a084b716942d4802f0d5e1ac412d854f20aa16840788fe30f020ca40ef425b8b4a16a40178285100a21bc31d856524c504ee2d2886f0b5200bc3bd877d0d1206940d6891b03be0ccc1cc80f10b3a003c13c840680c716942d4802f042e187c35786b10276299c5518aa913ba2ab45588a551482193c392923d05ba1e544bb897d12ea2dcc5c0894716ee14dc654919f090e3e7c21e8441178e0e3c4068eb71d36018c63d413b80b21ac435785a50b5200bc09d825b086b400c14c81ad200a0b2434482cd00ba197c3308435070a492c3ca897712ea2e045bb9281196629e45388f9f14e510d692b8bd484b71e8c12d898d11c61ec450a8b2126de4cec506425b97ba096c8e98aa10886294a09dc0590d621abc2d285a9005e026409d9003053206b43c082c90cbe198423e855720aa06ce608800e8277016435886af0b4a16a40178099036610e482a825b131a266c3d888e3086a0e1409d443586fa10e412d898d0f620cdc47185a101e20cb43bf829f0d12003c0e38b21046a115c060826b0e4610846738aa4884332a4506437d8b4203c410081fd001e09e622b80c084b725145ee91d301e62aba0d9c5a50b5200bc35880590a9e155c31c86370aca06cc0a19173075d06ce0d9877f0d1238bc48d81d384760cc20d9ce2f1db502663bd877d0d1206940d6891b04760ccc19680f10b3a36a41c2809915462aa45568ab116ca474a04cc385003e02649258d0123a61ec4471897516ee04ee09d89fb1856290a09dd36f0f8902661c2877b05f2285400784070872151c2a680cf23ee4bcc04c40f3954232a45534099964228543e28b351336238c5ee8ca90f2a2a8202cc0550d4a015409d80590132031e3c48f88818300f407785a0813302642d6837c8133015409d8059018e06cc04c92b9098a3bc41fe85a10222426400580f3018204d4204825b0b464764354905b1af62cf47d041b3827601641be911d03a60df409d85a101de015426280c71de2168c02c911d0a660c8420492b90d4e1aa493f800d03661084437828504f200f43a184f509ee1dac1f0814b086a276c54c8aad151e2a9c4fb81970c5240ac49c892a886b1e4c4bb897f126e24b43148a8926822a32210ca110f2625dc49b8bb514164d044718aa886fb031c262805504b71a9c21b41d38b3a1f2a063c69d00a903063c68ba480ab030402a81d28183015406384c5018210dc23f8ef104b64a7c1be43ff94c24134538437d886e10d420481dd0fc61af45a383fe84b70154063837d098a10d409d80c10b42002c2d9825b01e600dc2d38ef1086e11fc9178af3203e108456d82312715108621b86bd086a00342048d55042a49dc2108b471e0e455c0c586791811108676c89bc84b70154063837d098a04ec06085a101de2bcc1b38437243e3bc402c86bd04b61ef21ffcd5524ee0ffc502927b209a4df433c43ff9542276c54c8cd913ed096e3af862f26ed030602a84c50902015406384c5086a002c21b847f243e0df409d90950b42) (ReplayFast.packedGroup 6 0xf5419646398d62246c11d81a50c7232943e687cf07460e9400787811af700f4194849d0b4134ce3a387708d0f016434486b100c634cc0d681a71af6400c1ac84c30d0e368c1d183a50512450c3b84da385320cd42cd80ef26321f726bdc2990a8e03a42cd802f0f02130c6bd83a3073a1f449aa4d7b865a1f743a482109a671ac4031891b1a6635ec0d7911d053e368c08e8de3005e0e7426183352252166c07791430fb9368e14f8333065a03a41d1839d163a00bc14487470a0314043b84d7b8d62246c0318235047606943d18ca50c720e8c1d2800f007a1d1c24e877109c620fa31cc91b01e6166c31c4d338d62246c2fb8b65046a08ec31c83a3074a34865e5803c8c730cb43be8f8880c7016403186390cba1a2462c8c5b19cf1974358875f12361b8a31cca15142218e433f877f00c637ac3588ce706ca3ddc16186610cbe003c03b82fe99cf18e40318deb0d62339c2e78d1d9c3e4d8a673c6610cbe1dfc67385b1195a3f8a673c0390076003c0788af3075e3b6a31cca151422016403186890c7206945794bcf96ee2f3c8de8f9f240518e6358806300b21a2462c8deb1c3e246c0d7823b194a18e42e79362994b0a848164c59835a2bca31cc05900c61a247f88deb0d6206bc11d8c590ed61d7c00791d312fa251c70f8639194a474c4ba8b77070a336697987c4994b06bc11a891b01e603bc9b94639893a13d421c84570c722a7c8de937a986730cc3e2454d853203c42a64aeb81e23b6c19785a1223a2d9408e81d3897a1732031c063142903ce48d81d3035d018e07980630cba1ac402c8aeb0532329430491b099830b945f94aeb8cba3024316896715d52dce94492bc95d72b6c373859f007a051c94e8aeb066903ce50880630cba1abc02c80f30d1206b45b94ca58cba3024618c62d00792dce3c98977176a2dcc50949bd8a1e3412079c0630cba302431686b100b219743c9868912361b8c3738723206e0e1424d891b007a03bc07989bd1fa61732604c73f1e5d2dce5b282990cba18b43d883371ffa00f407785a117aa0ccc24d839b0dba14349734b658b4a439a45dc56521a521ae1cd803c906f42d40d74825a0aa155a316c4a10e7a1b82079c0ef03a643a2031c063142902e688e87b10c46085c316406380c6173c35786b101e621ac05c8b64886b0e648f040b98b9e209405c8aa3149e1e4c4bb8975086a25fa412c2a50b9e0c0441b85f50bf202e455189d7149e2a7c5308a71239e00f4287897712fa25d44bf824317a22e045da881f16ee309442e8e930f861f1c74e812f1eb2211441280a919661ec4083804100dd20965388e9d025e20cc45d883d10fa26e41708013072a209475d827315c121ae07980630b9e1abc358886b16cb2a845298aa714ea1c9468e8dc090d7173c4358b730f2602e44bb897512fe293c21acbb516ee24b42d1843481731e4c4be8975128e2ddc61287c30f8e30343928a5114e6276405c8443197a2d9463e486ba6021e4c4bb897517022ed45bb8c2510d61f0c3e393691546293c53089f314e2095c395850f1d3a3a4c0978c0898230d4c4264c0999661ec4036835315c121ae5bb8c250f861c949b44435886a2a2a079c6b10d5e018c2e785f301e60a941808a11106f1e4c4bb897512fe2f745da8b77125a1f0c3e382c104ae1cac3928aa3149e2a2c6c287ad1d121ec431186f515c2053c89340f3942203cc41b8aa313ae293c4f98a8b05ae1e644bb897512fe2ed45bb892d086920de079879312ee25d44bf8bb516ee24b43e187251552294421a8a8c88ff0d4c3d844358f8e1f0c12b911d0f62188c10b908c81e710d45508a6513b6294c5568aa713ee2a3c39291490f8606ec4cd8999133e241c4a28bb5125a3b0407987ad1b7e3a2421e86f515ad10d63c9897712ea25fc5da8b77125a1f0c3e3825721ae0b043928aa3151621ac41742c18f8e1f0c12b8aa914a22a3484787ac80c7285441b80630d5e1ac402c8435058211fc5508a53154e29d4547872526be329a23fcb730f2625dc4ba897f176a2ddc496847f153e27cc8de8a7115162f3c3e1872d1e9620ba5b2c12f0ee6146c989447f8f2625fc496897516ee25dc5da8bdd223a1eb410b8b6514a229cc5468bfb0bb611fc7a585ed1b862e96398883896cb1e4c4ba8b7712fa251c4bb8bb50e4a32a46518f9f0de611fc3e1825313d636fc748443580c6016421a82c185822d4e14c800901e201f42a685ab166b06b493342c1a23a06b416044359422018c41b86b100b228343c9897516ee283c7cf8435070a0a840788b219db64472485c839112e09da21ac97516ee25f44a38ca91f3e10e41c28fe30d12246c4de890b0abe10d42a749bd866208ec88e490b9c5e10d42ab48378b46018a04cc43d1ce1018e04c805900c628545088a0d0f2625d45bb8837070a3e7c507483792fa251c56980f101d2167481d8fe3034e003c20384390c71018e0318a148277063414781bb106d018e50880630d62016409d47cb893a00f209dc79312ee2ed450987b10f5a0cdc114913d070a04ec3bf8fe301e20cba09dc7a302760a7c84947a3805a426a09dc79312ee2ed450987ad0f6208a489e8385066e0cbc08885cd09560e1470e8977176a1ec419b832d12360cbc077859d01e21e8c6d382070996283470e897712ea2ddc4be89471412283c1c28bb50f62)))) (q (q (ReplayFast.packedGroup 6 0x4cc34784db216b3d3c42150b38e062bcc102836715b63294007866b053e36743168c09066604fc01e503984e640e284dc8d91df53f367e690998e0e2d92849c02715be23f456484fd1f16189a847cadf09fa0554312508d845e41e2831ce9d224a143c097804b0a7600d478488bd05260e5282dc7ad1b0a12e489387b0a0b3412c7ca4297852e283a822d031123140ee16e85e10bbe1f041c68487201220f448c8195044608a441581db123e005a7a7c5ef15923d3c56f4fa1926e33745da8fa1205b1bac3d650098bc23ae27a7cf390f613bee00281bb08921a4a76bc4190dee19d214bc297141922e640b88b9105a1f0c3e3872b1eb239d41c78356861f135c7a74297861e018c3608eaf052e271271ecea912ed0a5e9778c43054a3554234858b0f2625f44ba894716ee0a5c6514d0d926e2ed482c429799523e7c09984db129a06ec0de8725178e20f471e888d11b2343429c8297120138f609984db129a06f401a883d117a23641ca85391dae240214bc297004a07dc71e453989b614e41f984489daf0a541858e7107e22c9214bc8eb111a0a5a757c06314153626402880b82ca313a187c0631aaa36243d5830f152e27d44ec8caf032e0b5c3ca8977126e229c33c85ad096e298c208880b042e2bca405c2d70dfa254c4ac883500da3bec40582b29c67065c16b879512ee24dc33c8411195e12dc4be8947103e3ee44c0882312ea2ddc45386d50e5e3abc1c78e329d5f0b5c41c89530dfa008489182911f7538ce81886fd12a6256441c88351f160d2c1e046d5832e0b5c3ca8977126e19e4208897d128e207c7dc82d70f2a25f44a384870d1e1a444ba8b7712ee34943e284db02662f1c7388eb71f090c3e0318d891aaa0c3c4eb89f3152a32bc37886ef0b5a29846f589f313ae0b5c54a819714761e544ba8b7712ee229c49b8ed70e561b543e3838f1c6601b41a582b68dab1cac396879512ee229c5c086d50bc23aba76bca3b0f2a25d45bb8977114e2e0469287c502660e3436a85df1d5f169c54546d595c23ae41478e24861f36246f58d8900c616b48e9897d128e328c4ba8b771f3e094c39292cf1952136c4bb894d114e24dc70f8d550b16282c18789c313ca27a45e384870716325c44688eb1d6e240414bc2970006123c36686d50de20932187c2530266136c2e3830f139a20e401a8c97105a21fc0368fb3037d0c3e2e3825309b60c3c65781971d5d36260318d8907663b5c5518a9b1552277491a89f905ae1e54692894112fa25d40de894716ee40246544ed780c63b5c507501f8f2a25d45bb897d128e349434787c5178e0fa4467841aa0133e7c26d8133061e30827d0cfcd0e463e827e6c8050a162c445b24fa18f2a25d45bb897d128e25dc5c08d250d1e121c3e284db02663ae27ccc19720553b5e70e89771d52282a757cbc70cf21bbc44688eb07d209342478b249d532ed46a44d8980c6474c62cc977176a282c5078b559a92284a073c2d70f2a039c4bb4b4b85ba0b7c4d1463b944a1c94513406380c6285205dcd8913f9018e05d80550e262d2c031865d18b21a22031ca1101761c4c0318deb13fa28346c3863a969702ec2d3871300c64a6a586c575157d265e0d5865d1d521a22328c6510d1d11ee2ab847b0aa5087608885a081cf229c5da908116961bac58640bb942a284402a899701761c0432e8689035a08740d386af0d6243e425180e70f1e15265c2800e81cf271487c84a30936039c1668e0b05ba003c4ff829d17e5039e50690f90936128c0c589fd01ce280487c849b005e128c0c58a130f2a3b5c4bb898d13362e043e28bd70e624b54007911d053a01ec5b2805b0f62026c1a289a7140628245aa8f4303763aba073c02f1426361c1c883930f2a2cf4500800f12ee25d44bf829d01ce01ec5c08bb516ee24b43c082c500b60b942a489a712da280c5b28b550f6228240dd83451d423aba4cbc99714211a0e40c88fd0d05265e10e80bb0e021ac402a89969d570d0c1468312932f38744ba8b7713fa19744cb87c5138a0c3c4f049978e46259c371468388e211cc25984fe817702ec50a415182a22b8205dc997043a1abc358805514221e4c4bb897d12ea251c5bb89fd138a283450787251952328c7cf8a011b82110421e8393140a39c414a89690a2a011c0268a030176460c4d340558d0601524cbc21d0d62284c4cb8977176a1ec48dd89fc9a3b0ccc65290e48e2b1b5c199468586b608cc196421d80c61a1437587010d621abc38a8c0b0eca1da410e886f022e0f941668eab155f25dc5da87ad1425087610e8aaf24ce401403f82fe955f173c3758a111c3e1e5468e89771562290c4fd8bb515a1087610e829924d9087637580e906021684242821d155e2ac452192e1242a27ea6f7c6610cbe1dfc6f74f8f997a3a745304def801e03c46f7832e9ebf31f47a5c50f14053bae3588eeb073a284c5088f2f9c3e3c9674d89e09dd71dec7c4860b0c1a3bac3f88ed89dd71dfc7f180f11db60cbc08e83829b6336c46154ed99ada00f274dc79512ee392e5da8e13985627fa343c60b162918e6197859b1f110f56357806300b21a2434383d5035a069c31c8def866e28446e7d3210f25368e52a844314ed18e614c854701e216743c0878b0f9a0cb4108803b001e119420343d58fe21fbc358891b0c7206bc88e829f1bc6) (q (ReplayFast.packedGroup 6 0x3d3c01280df23fe3d8c4f140258a461b0c2348b0d05ba25f44a38d9d12ee407c54889bf032a009280fcbb51f42221c4208a209f0b400c14c83851e7d3ae616e897d128e36743238977126e2ed44ba80630d820a5c01085a30a4611a475c83850f8204cc34784db107a236429c889505163cfc8018a1319ba3e8480f884117a6065c4f74eb9852e00843e28723223a0814371877f0daa0cdc98f4e33a0060a6436ad11d040a38cc37243bb80f2003a010ca0d0042018c14b86c10daa0eec5054eb381be288a1ddc4690b4e0eec4e6879312ee25d44bf893716ee24b44e986470f8630343988ab28777169c1dd8a029c67167419943bb88d20eec3c9897516ee1f0c398879312ee25fc49b892d1c650eee16e90571a4a25dc4be897512fe1cc45c0881f16ee24b41dd4e33981a191c8228ab38c4618847c5883911ea13f420c84b50ce90eee3e38c0d0c8e1eac3618469071e38cc7598839104e0b74579862312f2085c1dd80171d72063c0ed46d580c6282c4e28ab30042018c36084690daa299c52e879312ee25f44ba897f17ba24dc7d0894716ee24b46c28cdd1b3a30348494e6f981a39d43e346d58f263e1416b82cd0daa2acc0108063052e25dc4ba897f17ba2ed45bb892d0f861c8c737802b005a12ac8d3877f0cd606c4509905b0f622bdc4f74e6f8042018c7c282d70daa2acc14b86c1142625d45bb87c7070a30344be89471b3a191c4bb897f125a30945da8bdd08d23e8482d8a3713de4424737850f1d3a14ec5108901025e012c1498f089f0b1b5455986470042018c14b86c108d21e54692897512fe1c8c397873116ee309449687c720c640ec8a1913d005600b425591a70efe166c7c28a910c4618847c58ad49f0b25d45bb87c7070a25dc49b897f125a2ed45ee8cdd1f0a1ec482d8337065e28848bcc3471ce944f6234913ca2eb1dac241514380c61b04234802115661b546928723052e450c015802d0956126c8d3877f0cd619a42d081b11426191c3ca8975184a25dc69287310e5e2ddc3e3906312fe24b45da8bdd1f0a1ec482d833713de003c8a4c0530591450e03186c108d2008455986d52076191c3ca8975184a3494398872f16ee1f1c8318297227b284c884c97516ee1f1c1c28977126e25fc4968bb517ba3e8466e8f8520b627bc73790db9442423e71d8e74a077191c3ca8975184a25dc69287310e5e2ddc3e3906312fe24b45da8bdd148228dc7d08f8520b51b56559802100c60a5c360846920ae25dc4be897512fe2ed44a38b77125a367436a8a6714ba341c7d08c0d0f8e0e3c564883911ea423a36ac3b3100e415c16e8d250daa1c8c01687050936141c8e0877104b21b92559c02100c60a5c3608ab305ba1e4c4ba8b770f861c8c86d4f059b96493a737cb3d053239bc56948cf8e7e09fc1cc90bd07c11b561d9864712ee24dc4ba8b770d861f1c4678cdd0da92ace03182970d820084559903b14623c147e6503b8f2a25f44a38d9d0c8e25d46128b771a4a30343e387231f9a290481d9063146540ee4ba8b770f8e0e1460685a508d214dc7c28df513ca402680182991e7f0cbc737c32d01d24392559ca030766191c3ca8977126e16943618ab319ba1b547a74ab38f2a1694467c3b312fa251c6ce864712ee25d45bb86c3181a1f1c13a86d5956638cc4fc4275976a3e8482c402180c60a5c3608eaf0daa283401089c4839f1f143988ac910722b7c44b82751e7d00860e780210f29073e16e8e6e80430084501419592fe24b44bb893702ae417431484b3224100962f0897d128e367432385df1592245c4678977126e260441186fd15be44845a1815508360fa434786930f82073c1e1402192fa251c6ce8977126e207c5c085a708d240240108025123206541118bd303b6104481d90450bbe17847dd88390a2a209c00b80610a5140ee4bb89371232191c4be89471302208c40f8b810f561b0c719903120763ace75989eea013169c80450459bd628da759c3850716288414c915315e51b5636a8a0c84933acc3e2824904a6075275fc83922122b8236ac9c50f261b5475780630d82284c4be89471b3a25dc49b8cdd12ee3e844bf892d12ea2ddc5da84691412177c2f08839208a3afa884c8f5020a439e27e8628a137177c2f08ac910722b7c822c8f509fa1ec40828628a01311a48048a08925f19a4497500992fa251c6ce864712ee2e042ed85df0bc2402484d883c9083177c2f08ac920962b7a36ac79300c61b0475782970daa0a944208a129b3b06f43988f6695670e14932829920060cb46ce832f040a06c455982c89e9f26044118977126e4112420ca0312ee3e844ba8b7712fa251c834893719ba2ed45c0861f0b1642dc3e28bd70e463d3c85a8f8b1f9a210416e89fe908325dc4be89471302208c42090daa1cb081401750db9f9a27fa420c93719ba191c5da8b8108d2412c1e08adf105a0cf446b8efb17da240442080450a51433e4bb8bb520953e865da8f548dab191c3618fa113f2299c36a8e330e463f345204fa1940625d45bb858b0c3e25dc49b8cdd216e1f143918fcd1c3e3e827c2c64712ee24dc76b8cdd12fa251c5da81971b7e19e456f882d1062104446b8efb17da3e144084fa192ea2ddc4be894720d225dc5ee86471f4227fc7b189e0a16f191c4bb89371dae25d45bb897d128e41a45da8b810f82) (ReplayFast.packedGroup 6 0x25f44ba8bb5128e2ddc8138b650f621eb41148db4a367191c50640ed8cd618b40765027804206cc0cf8977176a45b42e790270f620a7419b91afa35e126c01781e58236079493651af853a1684029879c83cb07941625077831641da8b6c00d0cd245b2813c977176a1ec40108337001e068414d926d1fab0a6c0d091ae9973221c7ea8d1d082e28c2076c03d0e7e03b2575c8051741067e02c81b300c6008435e828315d62a6c5118cb923661e4c4bb8bb50f46466c8c1801d0352330c7de819f25ca0b8c8134cb994461e4c4bb8bb51972466e67c89f099730a0c6618fbd100a45245d04aeb95d6284a5bac6690946101c65c8dfc95d7173c0d98aeb0b46085c0108b750f2625dc4be8975176a251c5bb8db58f621eb437b913d0bbe17846da8cf9068e4ca44f9513d944233e44f74db593c644f45124b7583521e4c4bb8bb51986494c2d182830052016435e8cc31b6a19a42518477080e18b44c585a11bfa10e423292d10e46460c8708b7524112bae57587a29b6b330c628c00f033f067c101824095d7085c0d986c300421af40e68aeb12ae340462849579546295453389f90c8e105c65a87931a2606444bb897d0a2a144c4088bed170236d461f8957104e14b437e806b2335468e00a847498a30a0c2e7858b262a1ec440283370f2625dc4be8975128e2ddc6288669094611dc31692a921860f82628d315050645245c08283262a20143d88337216a187c2e786bd07c20f941c281e50f8a2f5c97292bb076210cc391811f18a2118490286370aa2468c5388a6113e6320c4dc51a38c8e41a448091f1108633e428789e8a293057c31e912b240942d6177816507c92bae680858b0042073435e81b3042e187c152910903520a0c6618aeb048219a40ff862d216944265518a5514ce28ac3238417196a1e4c8268d1312ee25f43bb88b3128e066c0b781711ece1f0426f8731063604b44214aeb8352187c14182170b9e162c6618241040607fc0078aeb0b42128485ac03d023e42dc87090b50f2543865128887147542de402815f174142d685a91a3143542d64be894712ea2ddc834897717021eb437b90b5216e2f5a68eca19110e28ba575c29d229106ce03180210d7a06cc3758707223a1e4c4bb8937176a40b410dca9b03d32a8c52a90e114cd06ce2e780630042471c10d8a9b0366447484d89f10f2625dc5da8aea8367018c10d8a9b0042173c8e3879312ee2ed40f489f122121ec419b81b31a3a32948dd85cca363126c8034aeb805a2baa884c977176a2a6c2d28b65238e2bae1028c2b0f62442451c41e99536173c8e3909b03d246cc3d8833723820834105800f01e216845e090c70936046c017421b8b9e471c01086bd0436168c88e820521362bac55189f30f2625dc5da802d18561ec451d9109866e44242f84aeba23a426c102802d15d619ac0cf829f183249542f891b095d7173c88e909b0506081401691c7001e03c41508aeb194a16841ad823b0942201c2869173218e01e40e582faa27b36fc994421b843644f28e6c385066944f62e791c7227a06ce106820b239a173424d81b2a39b046c07485a10942003c863c2a115d6431c01e513d8b9e471c68e913d0b993476074811d1a39472e09e849b0dcd471e33484a30c5a302406051c3805e400c08d82caa38304f465291bb89364c8a8dbc0e90b4144f624d86e50e7a1cfc060413d853204f4017421b941a008435e81e916ca191c2d2820505062b6c89e821aa3631c8c0dc8abd1281450e604803c8437081456d821aa27b21bc89e421ba286085c0e68a5514ce29044fc8cb5082e44f416987930322344c19b897712fa1ddc5f688a71b6a30fc712821b104e20b48cdc015096a11d28a1cd1b227b0904884cca5033e003a0f4c5a52212078c0f49004a1370d84141909aa213400c5b2909b840a06a41205093840a306456d8e32a0c72a846768aa6a0b303c41508aeb17820cd4304820b00793846335829f1c2141161508aeaa0770e3482c501f8e5e111c3474f4f89fa1882010c02114213afe66e86f920313ae61cc886a9d5f2b2427e814f0c4938ce652800e917b1bdc80c8ed68dab33745628d068043008475740258406485a010c0210b5a283403186c1004200942d186d513ba274c234879312ee25f44ba897f17ba36147d0894716ee24b48348c0d2126085c88e46d580c61b0401080250b461b523d0c4a3001d1b56234879312fa251c6ce8a13141225dc49b8cdd1f4225d45bb8c0d12fe24b45ee8d8521250a5e88e87b1040a0cdc6094025804216ac5068297004200941cac7072239009602c80630d820a5c01085a3004a1e4c4ee89d30f42176c4e7855b0bc2177c4bb897d12ea2ed47d0894716ee41a45648035117a0e544e38e3b15be25b410b802e872b2ddc1d983010daa1c8c1ca87c48f4327243c9897712fa25d45da8fa1128e2ddc68390691081009662087930c8e018c36080210b4625dc4be8937176a251c6ce802507661e843e0868f142633747d084db026600d445e908f07291e864be89471b3a25dc4bf892d223a085c5098bd7176a11a47d087b11412178475f46d59c6621bc88e86d50f420a1493c402592fa251c6ce8977126e25fc4968bb500c61b0401085a308d200945208a3719ba3e8484d402580b2018c36082970042168c75c8025071627f2012c2dd17ba))) (q (q (ReplayFast.packedGroup 6 0x66c0d98a4f153e29846a484172355066e6aa8aa914aa299c91a81e923fa105c65a87c30de21bbc0b78d13133236d40cd41b3988235543e187c7181a1c94398838514a2298c20b901b0f261a7c37c89771256263413a81b305823e1451e42278886447410b8227133626644cf8913128a2ed44968e870a821ec4311873102463faa113c4430c8e34ec3e187c71e861cc41138833122224a442a8e890c4635d40a98e74844f24dc5da8ca120fd02e65088063141631045598297033e124c113879312ee25fc4968bb50f861f1c12b905b154602e4545505b8f861f1c12b8c0d1426447410b8bb51f4202e486d4ec59d8a27f2816c9e30456279214bcc411426089c0cf87c30f8e1c8c1c2879312ee2ed488e8707052d39be4c2800e9567168c113449380421af450043f990de3cfa113c22714210dae20b8647126e2ed45a28ed71d4636fc0c8882d106223a45f6849312020a44408843d07f1089e361819f00c6008435e81cd06d640b41138a0b0d8640b43238ab31cde416c50d89e91d8a1e4a82dc6471a76105c65a879312ee25d449b8b81176a3e845bb8c7f0f8e1be4833908f13c539be50c89e70f2625dc4ba8bb51f422ddc6228dbf1cdd40b65278a9514c22a8c4f9879312ee25f44ba893717022ed461f8b771d4636fc3e187c704ae40b4416895d0e66137426990dca05b32843b98e92844f1af41138a4d1536297c3c9897712ea2ed45bb8c250f861f1c39183851c224d9c5379059001e19a4251902d0dc1089e36186bd039a191c1138ab394aa299c4fc8cb50332255a113c6470d7a425c3c9897712fa25d44bf8bdd126e251c5bb892d20d230345598a0316ee1f1c6068fa1176a2e0449b8647082e32d463f822704ea419c82d89ee95672acc52250978d7a16943c9897712fa25d44a38b7720d230343e187c714021c8c5018385126e3e845da8b810c8e105c65a8c7f044e1bac13a906713ca0a1c4378805240a304c1f085050416430a833cdbf032220b45f68895076b0aac295436b8d86067c03180210d7a0ed41b58aa31536295453381e91456191c69d8cb50f26089c4ba897f16ee24b43e3838524ca39247c2891715223a2437e436b876a067c03180210d7a419c1b58a4f144a1e4c4bb897512fe2ed45bb892d188a1f0c3e3838504ae4bb41c98f8515163fac3d85067854a1af45268a230f2625dc4ba897f17ba2ed45bb892d0f8e08ac1c292a11f0a2a24744905a9f0b1694804436b876a0a940cf86471f0a34ec1b5879312ee25f44ba897f17ba2ed47d0894716ee24b483487c720ce286c83fcc45211d419e3e38fa1176a24dc3238c7f0df209d482d90da86d73e141da819f004216941b5802f01f631043238d3b0f861f1c39883852012419c50d822b1461419e323879312ee24dc7d08c7f0df239d4833436b9882085c3238d3b0f861f1c398838506d6419c3c98977176a3e848475067942e1e4c13a897686d70a0c1b54f858c8e0ed4152819f00421af450c8f850b4a310411587c7145e0e14804c28705c6201459e83dc9f0b29143c98a4b12ee25d44bf8bdd215e22f45da8b77125a416a1b5c2e306d620141ee43b580c6008435e83b514aa299c3c9897f125a25d45bb8a9b03d22a8c3238cb5044e1b0c0cf8d3b0f863e143988a911d121bf44a9883907ff3e2c31143b5804231440cf80630d7a0ed48338a4f14c2105c3c9897516ee1f0c3e38723070a3844804802b234e19a4007905907fd0ed6152879312ee25d44bf8bdd176a2ddc49687c30f8e1c8c1c28e11201200ac25591a70cd216940078a8920b2416c1da8a6ea0cf067c010906720fe280a7c2c79312ea2ddc3e385a51f0941fe3238d3b05320a9465a8793031625dc4be897512fe2f7449b8bb51f42251c5bb892d18fe41a43e386f9070a09d4804905b0b4a28dc1ac907ea0cf00840cf86bd0f262914323897712fa25d44bf8937128e2ddc4969069181a1f1c1c290090b4a2ace5598a4a833f067c5085027882e191c2ef85e1117a406c81386f9131a24e44839096a04f191c7518dbf105a20e43988db5128626648334db5882e24dc5c09096993314b4293806d19313146383909a974b177c2f08e3b211e20b45d287c4958f08146528c50833f018c01086bd039a162c0cf8d55158e2a548ea8a4d1b6a2a5a563c19f00c6355401086bd039a162c5638aa31552295491a8db58f2605d64bb897d12ea25344a38b77194632a47cf825309b62f1c21e8133107a23ac43e8c9302ea06fa563c19f158e1e4a622c6f91a452b1e4bb8ea9141d07a662281e8836724dc5c08bb51a921ec45288a6313ea2d1420b82ad0a59067e031819f0dd606cc54d840f958e1e4a0d9c19f0e0e1bac01086bd223a1e4c4bb8937176a1eb40f4419f833e44740d98063081e288c54d879312ee2ed48cd840f0366067c2e78db49fab03b40074db58042018c3c98977176a2a6c7de82e30f620cdc6da829d235d36d68b6800f03420b2c08d8fd4881f067c0d986c300421af40e6911d1b6a2a8c52a8a670c8e32d43c98977126e07a4113840f054a255a207ca6714aa2a8c3238cb50f2625dc49b81e9044e25f44a388b3082e28ac2c590271522177c2f08d1302e31ddc28a819b02de05c47b387c10e620c6c18988330202103a813ca6714aa2a8c3238cb5044e162c30f91089b6b1e4c0d9819f12ee) (ReplayFast.packedGroup 6 0x16c02e8cb314de32e453b45078532141c08e81e48a0f1e8c39d8e510b9a1dec335849b0dca082c28383a5091e2306343803c8a0f39443bd88c083cf1e8c174850722da2acc08d811d022e0b2c0d081e701a603242bf8f358136003a559c7a322da39441bf877f0cd601dc91645078532141c08d811d2459141e14c82e90f461cec72885cd0ef619ac334849b09861b9428380772105141e0f181e70ee2123c7c48d950c1a3c442bf901088cf07ac3d180210e761af479a850708ce046c08e8f850dc641e417f82ca88cf1e8c0108e510b9a119c2c1c77b093643d2283c6bd0f460084559850708ce00ac17f91c288cf1dac35e801b0f460164010873b1ca217343bd866b0cd2126c372848f1f123654233858309053cd635e81eb00423cd47ae4f95946e221c5104f5d8f4645b439d8f5d023604744bd8f850dc641e48ae82c89f0b1dfc3358f77836249b27aec7a322da39441bf877f0cd606c4164807780ee003a79ac02103d61af43d18ab31e6a141e14c926d0f461cec72885cd0ef6141c6b693549e6b1af40f587a315660a64010873b24da39442e6877b0cd6126c372820b091e23067c691171f11123e3e7912d0b4107ae010873b0bee1fbc2d287dd0fae1dec3be90990c5a481c37188c1073a2cf47e68fc90d820b0c0f5848e91831fbc39d85f70fae1df43bd8d0b0fba1b8c4608a029df74b0c19583a6918307bc1c285a716ca08c4102822f05860b24166805d0f2625dc63d88b30eee143c8f88313118229da712c7771c493abe2d9870e9d2f08146524e878b622bc43de4e498eee14a2714c9232239365e887911c831308340c44d1f8efa365c7f04ced935226ac44389be998f011c03843818ee20e043724c9b8a2a01ba61acb37001d2dd65f6919510112b1e38291b0956706c40bf817d2395245e4168adf107223dc0a790e691730a44408488b8c8e20b456f8fbb11aa202447b8eaf0bba3bea010c0211429215614f833284b309643b84829828e3a5a37eceb9065d1bbe130832e8d3f0a3444a453984fe1cfc85e448f850e16947c28aeb216e2fc40b180b5005d0c6e0cb82d702e22e62160cdcb0e7e38520bac86f07320f820b8c937114e38a4480416f8012022205ccc3512ed02d617181a903d9018e66393448043284405c806300421af40b78d55039a162c2d88af30b4e16b410b8793091e282c4ba8b770f5607342c58a0d02e236843e38c0d14a22a345318a27016a39220b8c97516ee25f44a382c10a7225f44a38c3f12ee105c65a8d1302ea1ddc4598a8d144e0c6c2ef85e1054a05c2247c79312ea2ddc4be894712ee25346aa8301091e2a548ea8a4d152e2a243e291f90d1e36842ef8253087a2f1c44688eb049a324a247c97f125a25d45bb897717021bbc2478da114a22a345318e89082e32d46da852d03161a7c4fa46ef970224dc5278a9f14c2325c20b8cb51b6a14b40c589f30d3f0174933448f92fa251c4ba8b770582123c29cc17514c5123e4be8977187e2e0420b8cb50a5a344c0c5805d0eee3ddc18d81758e4a05d218dcb81082e14b454689f51b6a01ac18d84fb1052468a160ca51149629147cf8ca91946176c2ef85e104a6206446d84490a72066e2088d1282df28440b780b90042018c0cd848f0d3e288c3c9897516ee0b0234fc7030a432bcc2cc859b0a41123e35e870315e616b42cc859b0f2625d44bf8b77125a14843e38deb091e4bb2290c367040a4a8c3bf8332833705bc05c802100c6066c3c9897516ee42cc51182c184560b020cdc5ad0d7a066a249c2ab1879066e506879312fe24b44ba8b770336123e2d38af3042e1b0c3d587c30f8e30343988deb261a123c1158e49146e28c405ac847122e02d2247ca21142e3a247478f9482df05bc508431b926e240479a867882df018c05c802102de282a160cdeb1471067e19c82d3077d05be2d686bd0e0601640cf816f0b4e46f20f4ca1d051a27aa0e7ca21051a27ba0d9ca470bb6292a0b7c5a70e06016435e816f1402176c52e84172099067e2d68a0d0a6e169c0b7c7931402173c323819b12fa251c4ba8b770b662dd40cf87c50d1e3d9c099825309b6280c20b8cb51a2605bc7ae419f95e60a0c32387030d86162c39187c109be1cc460c819f0bc22bcc10b86470f2625f44bb8937187e25d43d5858b10662064564884b12b602d450d800f007e06cc4f4828d112a1484206843d0cea11bc27d86fc83672bcc10b85b11302208c4ba8b77039a3c1c0d4829d1bd60b0c51882cd05d2073c0ca89ae816b191c3c9897d12ee24dc4bf892d187e2e0420b8cb518fe344c29686fd0a2a3adc01184fb20ba064423a80b500dd067e3c989771166288452e8843082e32d40968d1303161ddc18a831b066e43420cdc703238e2bcc1b38283158d02e6031819f0172066c54c90631559066e05c819f00c64db40cf80b90366018c01086bd033e02e40cd8d550582293c54f8a250dda1e4c4bb8975126e2ed45bb8ca103d2326c840834711710b060cf80b9261d0a5e6768a7284eb33b4528419b8172067c01086bd00c6066c9b680630b4606cc1808d550b164c3c5278a9f15161bb4658879312ee25d45ee8937176a25345bb8d8519421c340f48c9b0f8622e42068dc30e5a1cac0c8888b11d207dc24786d283d31be465882250f5d066e0cd936c836748d468f419b839a)) (q (ReplayFast.packedGroup 6 0x2bcc60f8e1f08f64aec50289fd224a297c4f48503939a24c4518447b8f16419c23d86871f121d2493941b5804205ec24786c10a06182c3068b9b03691c565228a4713ce160e287869e8a43289450e8a1923e231f20dacaf30e3606d2281c02102f60bec360848f0b5a1e4c4be8947019a355457982170e36307c55e92bb098206d43918503152a293460e8a6e8a071e4c4bb897d128e140c8928a7313d64674523450394c2296418c8a44898300e401d8747074e1f72247ca13019a0d8e3c98977176a0c7217dc6070f16419c3438f890e9200f4076c607028604fc07685a083d7105c689417b819a00843f181e081db1e2c23d8824819b008439d80cd0eca1da46e580ed004205ec30581ea84fb0bbc1f141eb822e047486583e082f7416c3ee839f02223322076c0cd0e0e2d9401080cd0eca03b46e580e905061cec381817b03d62bf413e42839eda1df46b6427d8fae16843be8de30e2907ae1ca80cc81db03346e587030dd605ec2d780ed0d7a25aa076c79312ee24dc992821a819b03b424780ed019a00843f882830e76416c2d185af223a3c1413e85031bee416c6ae87dc81db03b4066817b0b5a2af408cc9550f2903b606681eb22390336010873b02321af41b180cd0fe20a1c3b8828301da09f613e860b0a190a0e015802d0b0509f639d87d70fba1dec87b862d1dbd03b639d87f10bee2f2c86587dc819b046435e80210e7603b406685a708ce1a1c0dacaf30b620a0c90940cd80421cec076836302321af40bd81b5019a182c306803d04fa1dc41c0850d03fe00ac2c140cd8e76419c35e857f0fae1f743bd92071f9a046c06641b582321af40bd80210e7603b4833879312ee0d8c0e686c30bee16943eb87dd0ef61df487b86e3240e2af42518efb213e43a410b8c19001e016c02e81b512ae2a6a0dacbb5170213047de8cb30a4103b61b181190d7a05ec01087e30fde1e4c4bb897517022ed46128d1d036a0bec2e7860d0c0e03b42838f8f011e141c3d1859b0b3245b44c5800f0efe016c02e8cb314be299c290ccb914350bee39d8f890ef61df43c586e10a0e128c24d859d0b9a046c08b82fb011e016c0a48fd485f74c5455189bd14cd06d60bd81190d7a00843f783630fc61db43e687cf0f2625dc5da873b0f4629f423b800f036a43cc878849b09421674371802f0efe046c02d814317e20bec04d8a0b142632e44fe436382321af4010873b06c61fc4143839d20e21dc43ee877b0c1617dc76f86e086c7008439d83630fc62acc29087dc95671f8c1d18ab308cf119c579436382f6008439d836318621f643ee877b0c1618348a14c3187460e94559877b18610d8e3f783630e76378c609820b15fa1cec70891c7161b411400743638fde0e943e687cf01da471c6f1800f05421e040f3c0f11a82329208cc17b00421b041b1848f1bd61cec3f8905b161a079c3f8858322da1cec82d80ed20ce1dec3be86e31c3a43c410792d512ee25d44bf87dd225209fc0078bb5184a24b42e785f709ee046402d808f177e299c74e8a76977f188489e4b0d8e761fc482d8b110a063e143bd91de891f008439d839d20e207ac3bd877d0dc2394424d835d1e7d0d8e1b18af3091d29f633586e3030a1e02247c17b091e25ae8e9895592ee2ed498a8a12891f0d8c579817b06c6123a31cc6e30efe0cd2247c0210e762d946f189551eba00844aa873b12d600ac24d91b11ca21b943bf848f0c7125ae0108955005e03a44b587cf0b323cfc3bf898a92d700847c48bbf1639255639d877b0efa18b43708b1d097a3cfa1b1c0210e7607ac1b187e308ce1a1c3eb87d90c1a166492c803c88cf00a439d877b220e08c4573436380421b043d1873b0bee1fbc28587d70ee21dec4b541eb80421cec10286e30dca128458e81e58ef634e47c4417b83ca0e540f2817b0f2607ac15cc029223907ae35e80210b5600bc1418c510e76119c0f58337264107ae0d48c19048207fc0e581eb05720b2414e87a114f90ae6041807d003a003c0f682b9130907ae3bd877d0dc20b2425192c082f701640f280210e761b042d585a3161a4474014817b0fe2416c59e8285162205a42818d5d07c105ee01081e50b561cec0f5817b12aa1f5c343906282f71dec0bd836292ab008439d8c1900b225547c68f8920c718346fbc599250600f24aac6c1161a00843e78477001e0bfc4aa43638ef61df4371822f19c108263be82c483cf1f643438d5c83cb00840f38dcb20c60d8c3838dcb0eca1cec6fb81e50fb21f5c343860d0b321ba410490f083cb04743be81e486c70a641b181e4a0c700840f387071b961bac83150798c463e52831c46702360474831897aa0cf181c6855063859a2abc3ca45839ca2160c017505b874218343ee4feb99c63e166ae87d88a0f29dc5198887143907ae801909283cf07ac01084670e76079c3d187f10a0e3f3408e811717423e1437186e10b321f7487883a101d93f363d18e510b061732283c39d0fba166c56944678fc643ba0f3c1eb0042079c5338a3108ce1b043c98977176a221c2838a1a9ebb35b43ec8ab38d0e483a0f3c1eb0f46008423386c103ce141c8b68ab3023a3d7414d81e49a3b347452a4f5d823a003c14e81e49bef04743bf81e495671e8c8b6879312ee2ed45c0873b1ca217343bd877f0cd6126c8798f891b2a166c00789fd1bee) (ReplayFast.packedGroup 6 0x3b6102911c80e319743164055819a1abc01080710c1618342fb80550e261f8c5738af30b6208dc10a40e797361dc202ac02100e217dc06686af0c0e183430585cf00aa039c076879312ea30945b9879312ee2ed40e982091aba00f413f87b10f5a0cdc37583e107ba44a4172850d005605a2104c79312fe24b44bb8bb5041103b650985f70c1a182c07682b9223a16ac6058285042b143498c877084131eb45df803d0dd613dc89440ed8c0e1e4c4bb8bb50c1611943a282b901da166460586890f6220fc3bf8661066e339400740e7804201c406686af0c0e173c3f88a1301ce074e3c9897712ea2ed46128d1d0a0e3d7c87040e7819a008402a86b10eca1fc43c98977176a4c9c07686890f621dfc19b8ce080e303343578055004201c438985a70fc6119c4618ae709822bcc2d882370476143434487710ef6197c3a48f89007a129c78d4071819a1abc3588055004201c47c4877b01ce1f743ad87490ec61d1c344821514261f743a3873b0e921c8c3c581d316ca0824423823b1d8d08263c9897712fa2ed44a38a0514020f4c5da888b1b8243820e9c79312ee2ed4104875f19860f841ee82e51b26168408b81d28ebf1e4c4bb8bb50ebd08261048744842b284c34480ed0f2625dc5da82150ebf330c01e83e1263a0f7210ac79312ee2ed4076931481cf00840388f890f16033435787f101ce0854509875f04131e4c4bb8bb50a0e1e4c4bb8b81041201746598a028ebf255c5094215804201c47c48a13019a01543bd87650d12255c076c1ad2239039e0668055004201c47c4877b0eca1a243af87f10f161df435786e30dc2339c117817d0946394400792d5223a01ec02d8a130f26023c4bb8975176a309468e850721c226f450140719426008406680ed00e2085407383a1073e211e5b28717050a3482073c0e700aa056417d86af0f2625dc4be8bb5128e28041e98a04841308243e6d16313f90f4e5b287b121c21c5c0d68b9d0d1237043bd8cb681cf01540ac82fb0d621e4c1e983a1073e4aec50280e711810f4e3588f2e81cf1dec1e989d713e6039c51243d392ee283c501850f12d10856038802101da0bec06686af0d6201542bf821502b20f4c1d0839f108e2302104c2a50f2625dc5da87b10f9a0cdc1668208908f1df41d982a50f2625dc5da87a30f620cdc3e682cd1c1608245f99201097a16823e6ca05141a1e4c4bb8bb50f5a1ec41148b81141e1bcc3278a030c963ce46599125106220b47a48293052a21248b88a0087a701540ac82fb0d5e1e4c4bb8bb51a3a141c3c98975184a25f44a38977176a1eb43d88c5d1f2a43841148b9d096e3704394872713fe3d7c86785dd15c1085617d86af0d6201540ac879312ee2ed45c0801f0f461eb498a86eb07420e7c95d8e1b140a00f43a386870ef61a240d7800924d616842708771079a0f4c8088a0f14064494659864f19b627ca0acc73b0e02166a038c0ed0a46168c2d7911d14260084066805518161f3417d86b10f2625dc4bf8bb5114e24b43d8833700e206b434491c50ef619843eb821524d101c63d883370f5a302c3e68217227a4c541d9828507420e7c95d8a05007a1a1c942877b09ee13843448bbf0c5216840c585dd0296041493583e5007e0bf4054815910da211c56f80710de6319c4fa47cd8e76166a076ca130042033402a87650fde1fc43af89550d5e166c3e6895701da00ec121879312ee2ed468e8975184a25f44a38b811f2a43843d887ad04522e74379864f12d503b64aa8021019a01543b287f10ebe1abc2cd879312ee2ed468e80ed0a0e1e4c4be894712ee2ed45c090e10f621eb41148b9d0de629f46e0496b9566141c60e8f5f0e4e17744b58a0295670cdc559900d0f012ace3bf865f0cc219fc819800f19560b2253ec7290e4e0e9c501811f12d73ce457040ed804203b41d349559426033488e876512aa255c0d68d1b2389255e01087f10e89255601080cd00aa1d943af859b0fe234043b2911d262a1ec40d683370d12455c33082148b37197490386e31f921a22141caf30e363fba0f2c1e50eca372c074828283cb082c3a483a31812079437242a18542166a10ec4a1043a140a412c4a11c51119e3f1873b0e06119c3eb45039b9618b20bdc78b1b2903365088a0b02f637ac3c9897714262ed46a480cc82f70334281817b0636086a23dcd4914ed0c6e60f8af2843711ec3c940cd819a283a0bdc17b019a086c35e91d312ee209418d888a904b123c010437b882e0dea10dc02102f6086c247caf30e360d9c573421b891e1e4c4bb80cd0435123e2d6848e8b37166c590447b88f6282a1e8c7a30a990c6e8e98977176a0f4418d421b9aaa209410d888b955227d47ed8a3c904b2a6c51c8fdb13e1086e5da89371a92299c52a821b13f21bc48ce450380421f8c247c0cd18b21e4a23dc97707a32ed45aa431ba3ae2a6a0dac977176a283c5098d4923ad05ee24785a7004205ec24780cd036a11a435e847b0b9e181c3c98977114e16b46aa8af3042e307c70f83d113c20a3418d8a5f224a29ba18dce1f051a0c6c892850286370a3452c831b139d0f4670f879312fe24b44ba8c2512fa251c40f8977170224dc6aa8a23144a289c50b8a21143a0f4450d91f1138e278c747841908223b045b0919f111511ee0da86bd004205ec24785ad0f2625dc45380cd1aaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb545c742b580d60d0c146850f112a240c4c388a5178a420433982b4824327fc09089a691cf28bc88a8a3c8113014c0868088907f0a2c3bb8b0f05890b4660082d08fc3191c20b8afe836728545008a051636282a045c1b30b5a06cc2d380210d76022a064c9f313d227c44f590a913cd022e47381b3004229f46a587e11cce09a43c186b90e32119c6f5801f0b6216cc1d3909f027204fc41f808b01921e9c94640c98f5203242c0483f801620fc2d04a7d80421ab40d985a700421aec01086b9004229f43c388e7155e15ac559cab3160b037c5124ab395663aca53ec0210d76008435c88e7036629f46f58a25154a2a544eb89f3237a2ecc51d4aff9dea149a559c64701be430450d89c7143242844d484171cb21ddc6a64a7d8366169c4738eb3248e037c57f48e7804206cc466c7f50635230e16a89a68e2b3b3c60e41cb84ca072a2a1c8c314090dfe1738d4486d7105c52b4235846a08dc1644227a03628020d9ca0d004206cc6178a15044e284a13ac08305da15dc7b5422780421ab450580210d720dac13a8a0113fa0dac2d18a05044e28221b5c0211706008435c81b306fe2acc35686bb0c8e0dac2a18715143647c450c90a11ae51c5632386bb0d72239c4e58a2f0e2a23344f348e78d76239c91d8647137a143c95d88a1131a4c524dec9cf146627ac167828d199d239e4e689e9146219ee7b289308a8727f401086bb03660dfc35c8ab306d628045028d870c8e1ffc5018f4b137a1c8c33d89c50886361c32389a71f4a237c46e88e713fe24dc5c08b771692309441189730daa328479d8543160919ee176857d14fa30dc3bd85a907a50dae32380210d722acc2d286c30d76007c2c58b2b143a271c50d91f11432110c6148b5313c60dac46f89111f4a14fc4d4808f0cf605942be80d096a70b9c59e886c9657191c01086b9156616945958b530e2a279c4c38cf896a74aec4908a050c8e1aec50184170a1e2d4c44a8b5512062f144e149218ffe1ae435d801f05e605942be80d10c8640440a1892096e30b546674b55882e3e9484588de96a726944d1828d032e225449a8b4496570b9c59e8a0114fa2812590c1650afa0344808814307bd29f67a58647140621b620b886d0516225449a8903168a41dc295486d882e0b14161805d031630121bfc0210d7229f41bf886d15ff287450d8a1916362882436c6b91402282457f8b550d76282459086bb0c8e282471d8c45126e21b46508b2b16a52bfe3238a09128625244a38937176a24b44ce8ca115fd2d564c6891316aa2812590c99916412d562ed8f5e964338ec62287ad0dee2c825a9cef3139d2cae590899b12262c142f08f5f14092c867a189c5160b191c6ce8b2108822b82436cb81160a280a1bfc0210d5a06cc61786bb0d721e1c5958aaf0f4e15ac1bf80df1432285c4f190a113524c545be898c86ff1e1c30b886d20aa168408887a31b960dfc0d88b7121f12abe55785529657008435681b3185e1aec35c83b31656037c4e38a1b1442278c8508a19024b3afc32388bd082e409c6da8b451a9a34ec4948943133224e43bb86231b3a1f1c6c28e59024a31c2595c78705ce185c43690550b4204443d18dcb036245b487c800f00a6462a436c7870c2e4254071892f10da11f424d87a30b9a04744bd4b218d1e1cbc5704aff9c7631145d284b894fb2e0c010492382ae02fa0d9ca0d1426248c0d98a1484eb2f7c53e91548367008435c86ad15fe2c845058b2b036609d45138a73151a089e2ed822684eb008435c8aff0d5a2c845058b2b16a606ce0d9827496a700843568b2114162cac3928ea912860c645024b2ba2aa10e450786ed19522f844a14ac59a922b146314b21942600843568a0b00421ae45008a03141e105c386c6ed20321c3258dc5db15e92c3620b91e69607002c0504aff9246008435686b91566168c5028a0d1aaa28549788a01142630744a18937254e280c20b8a0a95671e1c2b18be7155f153c53ed05510d926f680e8c1c932f29e43928a7292d7435c4fd4957a3aa2a724aaca630e4a29a2491c0210d5a1ae43f487831cce0bec34387d70e461d2401e83a1027e16842428955124628124aaca25152a2a7c5518a3b0dda2cbc595903c9247355450988c3131a0c72461c945183a2802460c23504760f82445cc3b196521b688085a0834b1c7c0d28688908f06b4344458393ae276432789cd139e160c4e1483f89da129a3e7d12514651d7e4f8864713e51d163f98fe88e2f1d446ee44f189e24412283c2e3132d0f56250892287a72ba4118837e8573126c58141d38f1643620b4c7df019b00ec01c83a680ab1d241cf87dc80432844066802100aa074c0b4860b0c1a141c15c83d307aa302c3ad80e9007a0e8c57f862d866e373a283c1e500790f4e010877b1db10ae601081d30eca1f3c6f783d482d3033402a802107a605a428382b907aa1d6c58e87dc8573141c010877b0cbe19846b682b88a0f00843b283d50cbe19846f78215163505a601080cd00aa0f4c0b486870ef60f543c986eb155d05a60b480210eca1fbc1ea865f0cc23bac1e8800e87a7197439d87011ffe471c3718071041a0ae601e8215874a2c32104cb0b007905a6010816903a71f8c62d4169804208240b481d307a9082638b911c83a700840b4865f0cc23bac5a9800e82d3197439d87010dc6) (q (ReplayFast.packedGroup 6 0x28e2168c2d113fd387e14f8e7885a3269c4f082d11855308e6118ca291cf239c51c4e198f5a30ac47186ed13e137fe01388d308390e0e2a7855320aa0e0a6fbc9ff1be7284c6f7cc2b13c137b610883309bd3429c2d04ddd94c633466688ca8870738bc2d0423f847e0e0a6dac4c7086d36567578e86978b2f149514d879dea32026aed08d065906ce3c881290faa28345018a090d5a1ae40d94ac7853219ac1068ce9234a1cf401e80ef06662b1c8014cf981e2079c61a85a0984f143c6134ce98e7e082c8d24cc39486055c4e04c358936400a0c4c65d0532069c0c44c038532400c80282c5035a01fc0174bc58b3a0cc25cecedb042119462228650971f00f43068b7d874a1f6a0a9c1530c4508561d280ef253a00dc306821516e3128c0604b5386561b92141c7f505052936250873d130a30d2524c7c70f860e143918e108fab1e0c9ad87e90d0e445c3ea49d5894246dc28147d58fd24d6c9078e66852f2834501808b0bea23342fb82e7100617e42e787d514f229dc537803d052e09fc29c8b7d07c91f5604585f50d7223342fc85cf0fa920fe59e83e48fab34842878a13141600f4500827f26ce105c4888b53204624dc01585090e464a9c35fcdcb24090c6e4fe8a0d140a280c04585f70b9e380450a87c71336244c9b38ecc82f31f8c18d4129942204a450686ad140605e435c83f5836628220bccd5d011504a650689fd02f204a404585cf07ea1afc46686470d5a2a6c54e90af14711afe356875e87eb022c305860d0c9e3484322803d173a283a0bcc12902f227cc51d8a2514e22984545808b0b9e23341138aa282f327f4094817914050f2e5c08bb51202330c41f42278a1e221c4c68991120e244c450892d197632cc6a7829505263a3c311880902ae211403741798116173c0bc8227119a27ec4f5902d0a1e2e3c4cd42278b9e284c6f989fe82f305e446689e082f3022c306860b17061fa43c186b9142605e439d87d9074e097413083810dd6089a0bcca0f222a2802094ca1101cf022c0738179025228943238db4825317e42e78129141a0f2c3ba864714061ae41fa42b582ca0bcc15a43f586261ab454d8a6f149a26dc1a193671222229c60186bb13a90ad62be90108253169c2fb85cf02522a9451d90af154504a62e785f70252191c35c8a490d5a4a845378a4d0f8e2d7c9b341798116039c2fb85f90b9e05e45308a71144a2a942878e6913320ad41fa8deb15450fd65308a710a1e28941468895114a228c5c9834306261ae44dc8a4f178a300c20b89d70d6a2a5215ac22b147505e604585cf02f2286c50e82a50d72286422192bb22b505e607385a7051a022c07385cf140605e453b850f114623249b386b914a905e62fc85f70b9e05e4501828d06260ad4502850f114623249b386ad1c310c4e0b282f30afa1ae418942b586860a3435d86b9056a26c44e78b71148d0ad6146850f198a0ad422189ac86271aec00f901082f304a40bc8a79146642bc53b41798a1e0a344518901119226649b386b9145e08ac52b4129946229a48578a6681cf022c2e7858b01ce1dcc3ba8d87151629845388a250d7e0f2c51d83390faa2a94976822b120a266c4cc8913116603f429d831506260fd4438812902f2398235fcd8714e229845458a250ee6173c1528aa31b2a35745828ce919f21afc4c68a4f120e244c65d846b0a7536565518a8b144a1dcc51d8c2b131a33a46ca8907122614ec2678e449b6b1ab45114c538d76037a1e5c3cb18a635526cac773054a4c54674898d120e244c711853a9b0f1ab4690c64714151f563f487830c8a1ab46aa873b0e061f543ec4b9d8f0634846a040e7941a2e740734d73873e3ad25cec9fd1bd6280c5028b9d14253576305860d1a9b00f46a5c783073e35063f487490fb1039e07389fc9a731974690c701240d039e0458a030b9e039c1468a151bea266c8fa88a081cf022c35c80e6937b291c19c89bc81cf173c690828d1406182c3068d390fd216c42d98af30a1a2f8c573823701cd34e653b922914a934864fe8a03140a2e762878b9c80db01b42944d018a223fd2417c72d105d32760048c9c99cf187c00347bb8f7637a262dc36d18b53396174918899b714442ca4ccf8f163c3a664c74b20ce198c7be8bf70f161f5c308803d04c21ba490384bf17e243b434d4cb98ff2307c6be4cb78e961e0c3f587d70bee198c30087d9028e2fc475e803d04c21ba490384bf21d932ae07890c6993b44bc07c4c29888e30a2633c3992555151e14c85468307199c0c147bb8f76456262ec02d2235316e014910a8c6b0a6476845398c6a14e210ec60b043931663f184c08be300b42f84321805a0c8261dc78724a1081e14f82069863193c8cf4c058c0e440a3a2c3011bd90b0601482c08503180c3a240b5850202d209dc65302752bee0a38afa98031e248714bf38abe43525f3c66b1bfd01563f88054834b19840d2430f895e0c3a5e5c29b22c92efe01d90ea864b1e247f3410f864a043a5d2c23f1ff12e761468f1319f117762ee814f829e188a5cdc5db1b4101c63808070971f4aec45047cf8f9e28fa071c7870aa642e407146c9910e3e1c3644b7d8b4a2cf25b9c1ad16c92d5628d8c9c96574aa47e486e6963732ec5024b0f910e27fa57fcb771be92abe20b932a94fb29c44f989d71372293c339c50f05ab) (ReplayFast.packedGroup 6 0x9845098a150f8e266c4cc8939176a06dc2019172836f00ec23286eb0f5e0cdc90c8ca5036e28045868a02836f169421b81b6898f1df43bd820b1b15120610385cf011a00ec23286bb00c63fc43568239142628545008a0325ea096c4cd42398416169426384810c7203c411c44c78e0a372c21b80e9234208e2103c08d0d76018c7f886ad0ffe131c5098403142a0e148b986eb21322804501825b040e27fa263c08d0076119435d80631fe21ab4822823f243e08e45098a151402280c12d898d1c31096e49c8945161a479211fc7ff16ca07f413d877104d62e9411f420793362634568896b0f8906de01b803b125e1c1c00781b70cd6081a11fcda7038d08e6708892f001d023635d86ad00c63fc496e808d053208e411f83af208a16942d490031aba2c7a11fc75b00b200e42328759158e16944979003001e3a5c5b2423980c61ab435d808d25ba08e42848505007a400c14c80ef066616a45b2908d040a32b4799423985323fc43ff8239047e0ebc82287c90ee216942d48b65047a2c7a11fc2990ffe00e411f81390c8616942d48b650afa1e9c6568b1f03464c0a11fc0ef05323b6c5b24239958e169484c90030ee2471c1448e97001d02360318ff125ba1ffc11f82390ec20ebc01c81390eb2190c08785a90afa1e7c0468e1f1956003a11cc23f00c63fc435686bb25ba1ffc50983af01de04e4263864304b62d942be8239046e08b44ff833312e61dfc3718a011406282c7d8911514f9131e35680631fe2100a12dc0630ffe190c3b8857d0dd628045018a0b203629f211fc0631fe21ab435d92dd047e1e84509803d0e7a28045018a0b082e2c3449e8b93163508fe0318ff10d5a1aec5098a15098e08fc1448239046e08b460983311402280c4708a0b082e1bb48f5898d11c508fe031825b00c61ffc3b886eb213228045018721047e118c19888e18b3a00f41368439141a283c3928d511415118e6e28b23001a00f4231826c898f1ab403192dd142a280450180631fe204940778b651db6168414584851aaa28345078725098e233628787148ce729dc5338a9b14aa27e44ee8673137d1f26144822d046e0cb23d0c039024a1d62201c4f708051c3611e8b64830f37c40c344c794e628cc4f58a6f165a29da201ca051426280c4ff8a0d1402282c4f08f630886105c470434182260f92168c80305e62c820d9c65d040a1c2c3734187954a29e452b90ab1539049608780ef208a4a74007410f806e00e45b840638366018c3f482fa81370e743ed40638d72018c04d8deb0d5a1c32031c6b9013606cc031808b0c1218143c386ad10021aec3468ab305ce185c6a18545007a043c3bf829d001e128c49792a9098e1202087c98512661cfc13f800f00f6372c702838104c20f8a031c6b90366026c4cf82d100c6173c400868d0c121ab450991a904fe043c7e281750992356a087c3990e46098c08783370f920cc2087d22101c733bc3e140c1928632a2031c09b1002267c0d987a305a21aec1d987870d1a1ab403180c1053e1e040bf81871bce284c0718385073602842ab8439021e29846ee8a68821f2834504922119a22a5c4fa89d9024a2942071ca13065a0cdc5018e23152a2a7c5578a4e818320043468787001e100c3c080c107360e646bd40c18f0e003c40080c11f8a028407185570b42115c087834085a3267c04d81b30f420b444668787186b387c00748cd8c12181482c839900791e860d98787119a387c3d08705238e003a4cfcdeb0135030601c803701de030410884bd0545233682c80f107360e645e0803c8f43173407487a10b41026e04d808b0b9e06cc61a88cd0d761ab435c801f142a280463a856b05da267a67cd0e11545267e6fa899f125a26645da899b120e284c5018fbd20f2105c0a5918d0a5931d66fa899f125a26645da89ff1426282461dcced02ae41e261ac09b0d764a4204dc6b90135239e14c87811c3e003c0788cf90c12444c01e805b057e0f42377c66121210f46377833285a319a425191a90e7e3dba04dca15050630d416881b301361e1c14c878114260f4461d85cf25ea267c4968da91462239c51d4c3b83661e1c03182990f020e0c201866d02fe1e9c63a4403880a100c61d43d187a2173c97a899f125a27fc6d4ca090c46055c4d343d18cc20f447f14c358366026c3c3829905061ab470f89851c5218143048a13140628045068a0b001e00f480d912b04161bac6528c350dc90b460d986bb01361e1c14182ed0d5a0b44386ca131406282c50084171c461c3454f42d18532387c4c280771265026e50a82830136284c1688a02813727fc5018283013636a42e792f513322ed46f94da98d760a0c0d98a130ad6007c3c3854f0aa6415404e85a101d236a40b580d3059a1ab4730409b8d76026c50186ad1ca2282472c89ff12e639e272cca67137e4adc4fc8a9b13ba29543bb82d4813739440d986ad0f0e387c35d8a131cb218143048a0901360b3473c8a02813715ac3c38e1f0f5200f43b2820b18122b6c819800f0136155273cce61147628bc4e48a3913ca04960cb81249cc3282c50089c513c237cc20b8197069a3b244c64e59836615ac3c3854f0aa61e8c82a809b013a44ac00785a10cd203a48d34e518fea365261dcc3b0b4138a614c89850c2e1e0467c800e9c47282c5008e09203538664718d491c32))) (q (ReplayFast.packedGroup 6 0x2ed43d686390be11a1e25986208c732aa43248a9a8a870e7c3a987dc894f06b473f420994da0c6454441e58fce23ea0dac2fb00421a740f281b519921fc4331821d0fde181c2339191041211dc1c2874b0f120bec2d7911d1b963064903800f007a2e1409c86a905f22fcc8fb843715322ab44ed8a291dd227da21bc79312ee26045da882319da4c545488a2b148227444fc42098e96198c303826d104a08220dac69d03ca181c3a0817b036a00dc3548542836b07940da874120ce1fc425386070f1210da253c5ab0c72199434b84a7180918e60bd8bf10b5e181c3c4869b08b637a469b8f74836b07943a090670fe20bec2d686070f1209b4585803d08ba155c2a7855f1c5e43f488e85ab08b21aa40da45f1953627e465789dc85432fc47e041e585421d2c33181e50f1217c48c887d708ee087422f8fc104ca1aa43b286e3223a080c0e245f185421d2c331895e86531d2c33183290946117c7e08bf104be3df43b286e28653198c14b898b04c23df2150c69d0542079417d85ad0651150e3c48039027e37a42d0800d0cca10047ad43298f121d043eb87f1063b078450842a18d3a16b417d85f70b9e079488e821715fa090c13582a10f26294c53a8aa7151e2a645568a3f0c920c744c68991127224b465086230c4217740aa8e7c854325dc4bf8bb5125a347418e8a9114ee290431186210bba055413dc4fb1cf909ae3f8831a83cb09ac331874b03ca2bf4412920f232109ae3c482fb0e821a74354826b04da3e2469787d7074a0e743b28059223a16ac0db827b0cce0a842ce800f065206d60da8464865301f422c41b5836a1e4a150c6970ed6489a13dc7410f1209ac7c483a504da1aa401e827b09d24a1a13dc78904d63e242d0832920f906de33281b7007909ae3c4860b0c1a070c88e859904d62bf41d182a1001d09ae3a0866515f62bf45dd81fd04f61d9413580590d32101a232caa715322ab44ed84810c923524232898c89032a9c54c86ed1559119649c8bdd0cee38740cb89f685f71a9417d446382aa0f0222cc29924ce0d841178332886f1d540b443f98e822c9a1d6d011022e05aa17dc7e905f501e603c85348627020c1768d970aee016455f42fb8faa0bec61785f70d721e0c39d87d90d0e0c4c21b826104ba0e541c042fb8f061a1c17d42f58aee0bd217dc2fb07f21e0c5c786ad06260fe421b87230b5a1ae46aa8a13075a0c7221bc783164e1f6430683a687f30c4c2d186b90f0635b43a490671a821ab459385cf0b5a0fe450944038dd645ca1fcc2430b5614348b986eb1aaa0c744c689911272244c4a2892d140a282c1d68a0d140219d420684431412283c5fe8c7d0e4e41ac28d85410c462044091883c875b26342a18a0c86fb4984512431b873e44fa189c3130fda1e0c3438d4c86271fb430683a11ccd0b468b38932852f1d3c374423981de0e9401b82390532378c3d18dec8387003401e845f0eae070a136c3a31801096e5798de2847f42341994239973a0cd2109c38f0069081e10287070dc50806352806283bf080419941b788b22b320c3ca3d12e608fa046c5b115e22bcc2d9870f040a2f12031c063011a17dc0458783075a1fac3438b1c82eb0bb45a040c58b4203c419481de811b018c04685f301161e1c2f985630aa626843ff86b90f52415435686bb16ca16841be8383018a190c28287670ede40cc8588780811b1ae4046413d8272190a073c64f0d9d0236031808d01ce0c6c4f086ad052d0236031808d027a0a646f3835905ce0b140ba818701120ccc35d908c830f0b4435d801e82eb2dcc6f3413d811a018c7f8813d07360e6435686bb003e284c0db803d140605d439e9099040d05d650a818704b6283a09ec0631fe2023409e803706261ab435d8673140605d4391873f030f35545008a0b14fa2c3449a8b49183a28120bac08d027a1ab403186bb007600dc1898ff1140619cc232827f0ffe08e40ba86eb142a084c1ee82cd047e096c0c383f9037207bc135425ba3aa1c9453e42138dd60cdc10941879402061c5058a7d18462c32109ca1504b63bf20c3ca9f14e642ac54b417584fe4814284863d02e904f60318ff1011a1ffc09e87230d5a1aec00f8a13036e4b743d0803d0e7a1d6c3b185a510de084c1ee8163059a00bc11f826d03de280c0c383f99aaa096c4a78e090d9d09b69a185f084b7096c500423f9f622a5a09ec0631fe202343ff86ad0d76007c09e81b725ba41140518d91007a081c37587690e42118c2d2886f065a0f74145829f059a003c3e5826d0872280c50a8d55140208fc5378a9512ae233211fca7d1f621c946a842078a0a486c5b241b7924217e415a413d8b4a0fe43bf92dd13aa0496092803c811b018c04681b7053204f41318269065a1694801413d80c61ab435d81b7011a090c7f88207070a098411f84030a121d9c801813d042e47140c58a13142a35545058a0114062d1449a893d160e2ddc5c9898f0f8e28149218bd70a1e17bc8258e9315c1100e0318ff1011a06dc35686bb0ffe081c130823f22e61c841308299174a32943868f32847f33a456385a50cd2400c719420780c6081c8018509047d081e14c8bd5065a03a4078908d1e6506de04680631fe21ab40db87230e7e284c5008a03141628145068e09215506de04686bb00c63fc435687ff040e173c240838504ca) (q (ReplayFast.packedGroup 6 0x51415c432b95e24d5a17dc55d05f6021a0efc29f03bd0bee17d832a86d73764017432b8aba1e1c43d8bde85f70ae401c8145181e455215cc0a1001616fc21840878f0e14d4043805100162f7c97d855480f315dc03c42b3887a1104565427d8bf6457a135cf270caa1bea12dce99051e1bec32b890084730efc1e0827102a108760f38a64842b191c658420f8c2a008430d40b5816a00ba0f3c529036f14442878a6a836b1fc45d0418784e20e1c365405f85b20a4402f82b283070b9c706417b810a0bb42bb8ee682430dbc3fb87bc823346142a941158cba1c2c34481ad034e43e4087c4bd005d03c632d8dd280b729a41b58a9c804306d4010806300b617dc1fc40c78f12351a062c9c905c226aa010c0c50042016c2fb8d2c818b1fbc02d408d82ba09f2038c6af0a19016e02d8071036a0fe4031408ba4da3cca038ca1100b60234045807109e2342c3f8810e80e3022c0788071011602340bd808d01e2031c04581210f16016c06286ef093a0452078c08b011a1e2c08c875109422f047c68b3701d203c4195800f1b962b6a0bdc39d02431d1c0bd4119804206d404680c700b642540458039030e38dc22e8755036e0e740c18115830e016c0da800f0f4608442a6825b1949043e27880cd02f5031e046805b0f162c5c045c05b0116061c01e82b90116043c32e811900b6061c046878b007a031c10a81e7070a11dc0a18b6f08c2463c08a8436821f022c02d8187007a0ae40da80c7011a016c0c3878b007a022c0f3813f0b42126c2e680fb042a11dc08c814316de118408a91512412283423484390242083c0874121811a1e2c02d8187007a022c06381e70286085423b811916de118408a9151241225dc5da898110460e14504826b02422902107c97f12ee2ed4676892d1442285c5118a2b1876065463b8d0709be095448b41198116016c0c3808d0f1600f406382152322198c23b83a124e2046208ac09d1e6d043e5118d3d1449031e02d84670117016c063810f0115031e046805b030e00f40638143027e1a5c5b7410f811a1e2c0c3805b036a483c3ed810f0fe200f40778239001a37a2087c05b011a1e2c58c408d9422043c08a805b030e02343a8820f0fae1fc410e420f89421dec1ea86e90e1a0024107421d819a3e343bd821c85730e840e2410f821e023417d90cb021e016c08a808d05f607163f892da824b06040e2408d822a016c04682b90ef61f4409284a125321ba215cc11500b60494250821d0b421dfc0788a4c824b02341d281870079023608a84470ef61df404687510e2e2e9415c8f3e811b023402d8115030e0492223c05b022a079e39d87de811b023408a410f822a016c233408d830e016c2238751163a00f408780ef253a365400787b903ce0232223c18700b61194223803d0ef612844278d94888f016c0c384650fbe1f5c01e84a10b421edc5a94115888e016c0458115073a061c02d87f10fb61f743a3803d01de3c7c6f484970b41111e02d811504371e243a087f10fad045608a8a1083c3199c4994115822a00820b5ca0f02d6282a08ac11503c20454507879312ee2ed410d8df70cb60d8e3c492be822b37ac08a4129845e084208ac363036a0454247812882f306ac17482c2822b283c5028363022a123c506864f02f22ad495d91248653111c194446581de0e943ef85b11e3d0eb63ed8bf51add0dee7138b8d192d0ca62ec888e863b105c61e418780b606d40c380630eae2c9a0c3ca110f26061c1bd805b00aa25dc5da89fd161e284a0f0c69d03c1061e0c383a30e9205ec502426d8f9a27fa0e1cbb5110e27f20c3c02106f614dc01b803b00b61e24600826d0eae0e7c132832903860c7401b803b030d0dee010836380b634ba194c00b0cca1a6c200909c8387196c350405b95fa016c0e187831a8206d403186630ea6182c303826504c23f0437486ab2159070e0e18020815725dc4ba897f17ba2e04612892d1b0a32cc4478e9d0c42188c26780aa85f727fc4fe879312ee2ed4135c8871425070e02d860d0c16181c0c3c6a70651016e0da805b030e018c3f6831a830f0084135805b836a080402d40ab824602ac638416b9c7a1e4a08ac1b51405016e010869d0e9e04540bc81b50d52016c0b58a9906c62a6a0b5c18703c205aa0c3ca6514c628c450d8a5f139a299c16e833d1bad05ae5298aad0902105c5628aa680b7282c0da86071406016c1bd8a5080b71e241d18b090c0e1aa402d8a7524162edc23d405b836a181c08a860b07461e245848a031ada18340e187490eca016402d8a530902105c93b8c6280b7143c14c85cf0f2625dc4ba8bb5184a3a74447808f087205ac078805b17aa017419b8c3d082e45a20b5cdf9001e1a6c203825f0b3e0cd208ac74f036a181c30686a9022a06d40b582fb0c0e4aec17c83ad030e119454c89f1147249144db4465a3ee19243e78465224a2842232c9bd13d50eb600f8607036a15fc30683ac85f728a45138a23143242843248cb482d729945188a1b14be27a473989cc822b1e241d18b0905f204540c3867314161bb42f88464822b007c2bf901102d6042c089811522c20cbc02b898282332ad408c41b5836a0bec3a746978d2e16823a7c6a700411cfe9048a108e432e9488c470d8072128484e4699a54a278234bc4e9080237a231cc1a71ff517c670d879712ee) (ReplayFast.packedGroup 6 0x1a9450689ff0d5a24bc50582fb12be1aec4e289e1142a0efc7f8860d13f90bee4af82fb0a22281a4dec2e706de0d043de42fb85f6280a4ddc7030dc526ce01680290b890bee4af8c6f05f6268c2bb86ad0fea1e1c18987a9125e173c5ef854f018614d42df8ef085f71fd435c86a50d5a257c72d8a05229a0bea15cc54f0aaa0ae40a290fd0a69268e72d8a04933f1c0c879492f8d5a24bc5054717846208dc38b492f8d4a28344cf871913c21aec35c8a01125e1aec4e2819712be281c323893d1ac6280a4cfc6ad141628143528a0d133e24f44af86bb13fe27844e289fd140e145c306499f94061ae450086ad14161ae44af81b70d4a105c8cb9339120524be49789fc930729bc50e89eb1466273c3068a7092bf1a942d68062929f282c16ac9e1138a280c4d382d5140124f63fa9136925f27fc4f089c51766285213dc9a713fe09ec504492193b2272c8f189ce922f28345048a051402110c2a68cc4921b1f640a387d691f700f41078749164d224e1d083e087eb0fd4506461991262c1c33b861926f923c6516828d13f5186630c89f513da35844f346198c3227644d186491b0d18660cb8619136626ec6b089ac89af29c42f28a7e861f1e0c3f6906e83ef135c0fb889111e200d42f5830e91df059440283e491cf176462d8be291c3109c344468589922e9434248d39afa0dc486448cd8ca624040bb869285070a0c4d7476980fe3b9a38fc4250d111c261bb871c86830dbc5f1871b0ed20d044bd45478a8e0dd46be45478fca1c7a08ac5470e122d8c5a3811d02291c7e3de871f1af901ee03d800e8f4b18043d244f389e6083a019c4bd098a00ca3d2c603007901ce05e80bf008201ca229c70308a6284a3d1c2990665114e39d84531429159e1a18b7e88a71c8c3758385186504fe37184ed0dcd043614c813f021a198c598413f8f0e0a6401d820b07a20cb41348e2f027e0b241628e1f0f02114c0d8823d0cd215740168e150402129225fc6e30dd212fc252445380760a6470f87810aaa06c411e866911ce00b42528e14827f0a641e8878700a6261461a410d8532114c16182c5211a0cb4199813f021a00f2229c4530f0e0a643d2908d041a0b243c08669001e11f4029832f0f4600f40a385670f911e8e3c380390f460eba3d2c787065a0ccc435813f1c5e00f43d1c60f199e1e942a9410d8f0e014c086808901ea157430290fe88a71e1c14c8de706b20b9c84682c5065a1f2c1998399007a014c08680891c5e03d42ae85550f46114a44ece430a750afe80182bf098a14d2067c57705da020c06743b59272241c45083b5168921ee47f8b771ea121ae199832d027e0eba266c5dd0c42037426688ee8d0b0cbc3428111005d217e437832e90ab37d450a484f9226241c0db81e71f8d209681f87ac8fef14447a085271d2601a40308f788fab083442a43918e620e443e247cf9dee1eb211ec23d03611f363be82c28f970e6c1964589a1e2098443544558aae154c22a85888f93051c6ab436b85c6383459e836a80b7016c8dc47bb90de0e6c1f047a39782044433185028e87198c3a187f10f12031c83884eb267a3a7c599431b8fe60c6a362c97516ee25dc47f86c48f432da46fa4001832200047d982af020e394a3cfca43004228d23b7c8c7130d1b1e363858e8ed71df43d447678f86095c3e3476585de2f323acc39d0f751d5e50a8fd114091d462de8a868e2f1b945748771080a14142524635819a1f6427987da81171fd404545678aa6159c8194283882e26b2119c7870aa5022e1198283011508ce1b287bd0992151c14c800904662a1c017863500a63172119c02902363efa045c3650f7a13242a382991f8608cc6bf802f0116046c0be8fbe8e1b0a641b2913b1b35151e14c83650f7a2d8c38e871f022249b40d385468c231e1c3f68d73199e00f41d086111ccd1bbe2ea822a8d971bcc3d646a18d0e149a34bc0130d051a463ba828f05222044738883d0e621a42339c36519f900ce384865d0065186e5c08ea7120118564108d048c1b0a345e1460b8a222252303d0490b1d13be3fd8de088a713bc22983828bef04742e54447888e074454245f19a021f0a189c78719ad034e2ae82ed02f6020c18980cf01a61fdc79445d986de1c4c7ab43fd8f0e24820b3c643022e059a1cbc48b0e4e1b32135cba5023a19a434484c507fa0e5c017425b884e2e943444003976a2e0428887b10f5a149c1148107096e20b440b80271096234c4ad85d9000601bc154825b04d62402001c003008a411a2eccb810a22149c25b88ff082e102c37d825b00de011402189010d8e336a12dcb810a4e12dc760825b1011167e001804319b635dc2bfc4d7092115362ed85d1142a15260108a0689e3051406844dfa04a3072189c17b0626460c26285c8893b00a42e4448f930a1522240c33701c511ee845891085a301f4737405192660144168427b940e14440ab846504f61754311892b08ef241c2938b3b141509ee4ef8a2d14ae016c0098527121224345c0881f187e217c41189291cf63aec0c3916f026209ea11fc2990fea0d943de8be324da044411f4467913a00840db443793fe402c50941b7886e06dc52c44659c0227f222ece091425111e52a8417153510de0db8d8c87f326c45368cd314650f5696082c4877f3a5450443879c26278215cc5550a9e)))) (q (q (ReplayFast.packedGroup 6 0x281c4fe84c1086e023c8aa88e5207a11849958535131e2c0c20a805d12a20cec08f80b701f205420ecc9ff037a09c40ec8be1110503060098a0d0c3e27fc50280c1142a00845038be10bdb250c52040c1888633441c685ec81331c946e08ecc8083282c0538e090d7627fc4d38973138a1a945068a0f0d72280400989ff1d9627840608a050f0e15743d487e90ffe2854504910d02ae27f414c8d0d10b2237c4a18999017a02fc87d8ca319522cb40208098818328345008a0f0c92110c3ad8a090ffe15bc7cb876b142a3434060475b940228344ff8a0f02ae27b45038b3b0eb51a362d18a06814f1ae45078a0b0c9228043528a0d014e27fc70486bb00f2271476589e0814f200483d80a70d1a28545048a0516771c9426f4b318a2e179c049853c914b0ba44524b2d871e36f2593c3511909095634982550d1d267681087b085db1fa49ad83f505d923968aa83fb09c517b62218ca919a225244a3838f11ca26742f6869696471e1c2ae8d4296431e0c400935b0f4a026a58fced50c4d048e2e8897712ea25fc5da8c25125a1ec411488ff0a2e14f469f862312021644091804b105a0c248bd4b1b8dea36847cf8e9119512c4e58888ac961f00f4586c50515a12c1e28b8ac295fb1fbc57dcd6d0f4a1f5a462c8c509212bce28881ea95d3145c6d8853a95a31fc46994acd8116284a563c00312ed140659e83c90a012b162f79050957f201459e83df07ba058c142802e956b1e943ee483b8fe21d041ce883a95671e5c5bc8baa9127057c4494aafa1a644a43d242518c42188c25a8c94808f011c1284aa7981a1cbc7b84a87882e1dcc8178c7f032e06640c88bed104e20b425a852d08ea01ac00a4a858f262edc6df4a7f8e5e2db253ec5eb071e1f1a3b2c165100a1d92535c617258129362be8c36948330c44de4a358cbe4b024f6c5d119ea3eaa4eacc1719bd26f6221851711be244429f8b5901261a0a053c56f0d761ae472f801f014d013648989450a7615045fe804d1e3926ce2e78bde82e306440b88e988e2f1f942cfc0210e061cec2de8d7d0b761c5c3a8441d883a36b427e40318a2216442c7859f01ba00c4248499f8f262c4c631498380d231ea4b8c79712ee2ed432584b70f59257e82586cb105a40ec4a7cf590f8924be398892e927b3e84994493b871e360a497c38d0f890ffe2f083fe902b178481a4753820e14b2001cb8100063d020b8c7730eee05c2235c6650cce11f21cbc46b0a4d09ee323827a84730b6c11c40f98c9e0e5a072c74b1995003e072800e81d703ac007407580ea003a02bc057001d014e029800e807f00fc007400b801603e207ac00b01e9028e00580a28013002407a40a180120282386c5110826344a278ca851522174453b43fd80ba3d02179ca350a2228c2176c7831ab10ad65be803c853b25cc4ff427d8fd61e0c73387d90ea61e9213ac5e5140905ee28788150f2d034e2878bd0819f158413e407d823635fc2d6807d045e1c32055c97501562ddc3b340a78f0e0bcc0b282b509e20ff203cc08305da15dc00f817b19e2033c09b807901a6029c13a829d085a3c3461c82c681a7034c1894079819e0bb42bb8cf1026e01e48c180a6924b00dc43542b79e320ada31fd13519bd15ae1ce83de81a70bb42b580d30c7e33c248bcc07055d230e20b893a914b020c79047f59516249454947e19b4232a42e7843922a91de6504854d14091d6e0108a148eb3154c78880ca84cb09940e447198bfa342a38ac8c3138918666408527050626da306c77913fa22bc4b845818ffe1482271c46109c600e40b345219ec21ea21fac60f0e8e342a19ac0e106690df63a390ca868317546d042fb828e18d4107427b8886349c63e423f98de280a045c23f0fea45340458a02847f022c11f893d140508fe3528a0d0116280c5c182fb0d7627144fe89e10c1a31bc4ff408b85f61ae435d86ad047e022c090c523129d022e090808b0fea059417988d282430484352808b0d721ab413d91c907e90b563f089e684f72e0c11f852305f61ae435d82d4847f022c35d86ad0fea26f2090c08b0d761ab43fa837d05e608fc1a08120847f022c3ac87831a9609ec01e85231e56148438c86b90d4a0bec11f437d8d76022c3ac895f0f061fd46a5827b007a1d1c3ec85231e5626cc58b84eb133e1484272871905f61ae42c08b911a860b341e692bb17061bac30c427b8e321a9404587590f06148c17d86b90fea2434140875b0a42048411fd2bb122d022e17d86a50d5a1fd404587830e323b3411f863506fa32e447d8a0b121a105c391852712062d245028319141908fe13d808b0e321e0c29186b90d761ab43fa8ff1047e160417b87a884f7022c38c87830d761ab413d8ff1047e24bc2e78f89162e0e9447d427b9d9a022c13d837c8a43257c35286ad0fea19146aa87030e763a0a1bec71905f61a9435d86ad125e4aec2e78b27185e1c8c6aa88951306229438a837c84f73b3404587190f060bec4af86a50d5a1fd40ba863511f62434391873b1aaa282c20b8527140a240c13d8b49063229fa13dca090ba2408c506408b8d722804045895f140d022e4ea8cb913fe2754045895f0a46148435c86bb0d5a25cc13d452193aa2e0c045895f0d721a943fa831313fe32e470b8a150a422a2c57a8a6c8a43148c6b8890316ee3094377852093ab) (q (ReplayFast.packedGroup 6 0x234c50182e50152142c402880b0eb64b7458d8a0691cf234c5018a1311ce32e450448d39fc215d446948e79646284c35e829913fa239c50a86a70f2625d45bb8f4312fa251c7f083e7051611a45068391210e206446d8b3b0c8e2d063578a0a96773d1c287851508924c4a591c6bd13892c863c98d1312ee2ed47968e3b0f5a1ec425b82291bfd2c6e563879291cf0dbc3f388e70f7923967f088d3810623923fec7fd11a52c5602a803c95ef2bdc3d84afd8fb2342c9038d6495cb1e2c39d8ae3999e3faa520c78b06b20a6404d8c671ac928d639e8e10937b156c6f243078b220c1c3e349b3841a081407580e1093200ba4c7c08b142111e6100847892e71e24073c7ef15fa35b43a380e68d0b0d7c3be86850f792596197800f801e00ba0dac7f106de312c0da4951899233ec830493fa10a24ee0d488ac922f383c3c948ed846235f2472c41f0a69237e7f0836a915f121c0dd8bfd09ba1122455cf7b0c45224e17288ee91130814199488385c6305242cc7f31ae6216243bc7f30f121d2c3f548598fe61fac1408ae2909b28343238a6e8bef1d243d285f6901f1fbc3ee90cb12c62c323f5c7d922821f5a3b1c65d15c917de3a3803d0fd61fbc0af84c500421d8c3b088930c8614bc2fb47eb8d121dec7c447e189d61494344479f8f06023c51c873b0c221f5c3ec8385028e3aac10781ef09d61b923b5c3ed1d611d6e13f880502ca23bc1f18ba522e51c7601680290b95120e19e8c8481733c1c16182c9059a017405c879685530aa472444558f1a115200dc55b230614d44b6801b258200bc22884828ddb3cd4915414f8bae053a26ac44909aa136c2c746618c9a187614988948c1b205c418886710220fac7a945ed820a041c05f4579877614d2175c00d0cd60baa2b3c6f3163511e623c87c28a7f3674398838d203911e613a8a06819711e406542b7832e0b3c1a68c2b1d96245c4c686f905220a3c45482b71d910afe15f810c89a70cdc08644838986120a123c2470dee1be44188835113e09dc1a68b8b1f02204223dcfab00062442238c08303b102f60ab82db0179021e2ae86a51646021a060c55d0f0e45542aa814501810f3e22188ab114e251c12a89bc86772f945e942f782be1eea175c6e30dce13b425242cb807600dc30e42b588f6223a13ec93b16be410a138c56f10ed09a62b18787134215542ff8b0284b701ec915424d94fa20e47ac880e83b307640d68b7b0a6a0b142138fe083b30b1c0ec82ca843317442ed879e83b31dfc12d8fe082eb35fc1ba8174834b198451a41758b8235fc38e81ad02ea0b243bf88e11fc105d66bf81ad0b821c742998689034a28d20a8c5d111da3e4209ec6670f0103e63c58d0b0fb20e8c6b240e78f4a0ad2060d0fd160610c429a4099a0060432047c6ad0132023c3f580c11cce09a43a38761027a00f2060c0990e921e9204cc7eb0f06030404c40c39606118204cc6b901321fac3c1808f0f520bac0ba8a0b138a022c50980c31406010450587eb011e02640458a13004228140ba89a70d7228043c187a905d6271400989a315f627f430f8cb7141a1f5c32384430b9e331429d8d29052a0a4c4888915126e30fc6508c9f08e6203426988f709fd030e50289a71402008420b8cbb016e24245078c3f196e3e9450640c18bfa1f5a04cc6a5141a1ae40608a0b0042030c045809904fa28045038a13141e11740208d611405030e35d8a0b0d721fac3c1808f0f520b3406086a515f60bdc07380210f061fac57d8a07011e1ea42888517140a17f45d38d110982030c60785351405039e323808b0c1a284a060c7830fd62bec95d4099873e0e8401e87a5011e14141e78d44811f1a942b18a050f7e158c2b784670af215f43f580e7011e237c488894325ae173c3c180211406280450389a7141a110c2f385e30a7e024435a89c5002611c42058e711e29023e0738563018227f404787bf0ade119c2bc857d140628044d38a0d0132283c380865d240e1e9461740998042281c4b480992576151c50940e79416158c2b785790042039c5c08a011406105c8cb40e781161efc233802112224b5c2e78c2f141e280450180b71425030604783a5074600f43f587830f4a2c5205bc4170dda465c5c68c6281332e045da896905261fdc1a2884c811f09f45078099011e283204cc0990ac615bc2bc857d0c3e03e40108a01134e281c50180c11702465c20b8b828133158c502408f8fd644fc3d28e668083029c7048a0b141e010405b808f142a0264766408f8d7627143528a0d22962c840478f968133269c05b856f0d76271400984690d4a283440083b30e4a0264502878716461ea44f08087059a065c7cc8409126a24fc5fc894b111222bc0de80e703b6259410c824d04ee223444c40998d4a283404c89491192168c8298a06816f1a9405b80f98d76271205bca0d14121ae45008be1122202dc07c8a14816f20040108783140e3eac502855d05da2c8c3d4808f93fa4aec4f082cd0acd01065058a0f014e269c70489ff00820b3435d89c5016e28240ab86a5141a3b34504801317c2216449480bd011e03e450a8021140e27b431189b3140903e64cc89430fc22e6c50240b7816e2712060c0130bd902de3528a0d0ade1ffc16689ff134e1eac35c8a01002603040ec8be110b2250c4cc87e1142a00841768ba90bfa) (ReplayFast.packedGroup 6 0xbb46b540f98fd2008450380e10c8a35543088c2f0e76173c6b280f915fa1f6413092310dd61ba43d984851ded0bc635587e90042281c28888a1112a22d44c6890318560bb44fe83430f661bac70482f11ae21e7a178ce090c221ae451742d581361a943558021140e14444f989f105da1ae495d82d48137281404d86a51419026e504809b01521aac0108a0708f63b3204dc9e1134e1a943bc86ab0042281c2888a0901c201ac7818903120e2d2461288c7131a28342c88c2b13fe1fb41788715170e27f4187809b0e4613cc08f8a05184e0ca443889c5088a39c41be8f6714150df60108a070a221acc96b42f18d6a282c3558021140e269c7818907131a30ac4ff82f10fda14443528a0d01c2191c6c38d6b050e0df4187839d1b6613ca021c511131a261c4c88907118e24b4294859119a63a3c021806e90a717545bb88c70f8e1d9c843859102563082423c9e700d626b2355c6ad0d5520de02180ff01b91aae3558a09142a080450385110baa1a945008a0b141a20dc323901b1206241c6c28d3b0dee1be45bb88c715be1f1c3b3859102562b2241bca011ae2282a100c523040109164cc8bb50f62266c180830921c209147de46258e7a1892355c6ab0a46018c3d585c28f0f01ac00147858c46055c0014783869a27fa089c11302d91da64a588950d9a1b3c149848d091207c456b40eb81d60cba3a7c4191975030653e87671591021e06080868e7b2fac56a40798d7201e2092c25f02491a1601083a304163f4c37284bd0b910a6e14d904080cb019456c41878026061c283809686fb1f6c1be87d6811b0e84046420994960824545460f88ae363a0efc5bf1afe16b45788c9d03bd0bae2df8d7f0b5a080c17545f185ae065c5ca87948b130e2c809401980320ba43b488a48a0f214c41e4503869e417c4c444c7898e2ad224ec2e70fda023c0708baf01362904472830e85ef4814282850905ee00f2240c91b106d0b6e14c8f44817f00ec01b820e817b141c216836a812f055c16d80bd012e02fa060c4c51de20302231c299166e400c7df41d38c1e074a229c02d093904f614d813c882b0ba48c34241848235fa206c085034a211c0174145828a31920d0c1a111050f3e70487ac872b1bd4379882c86972a3c53a92eb0ba20084541433b9c36284219ac1a71cb90c666258ba0861b1f9c1ce86848607080c017421992561d3a0dbc34b08c5060e6d78a60821f3ff443540e3946e086451940e1959a1e1c5028d0f0f0628543bd81b70be228243bc86ad14160104323830d0632281c4d180e1090a14942c7891d11fe232c48988a1133226447d58bfb194e1ec450083030e4615cc4fe820712da043a070c5f114120c64503878713460c3468786ad1416191c0db80410f0628543bc8a050ef6060c4fe8335040a082c01e811f01c237f401787230956329c071899b133222845da88ff0f5a164437c804f020245f2070c30d036e1ab4020818313fa0cd4105803d041a08143be80e106761ec419b832f0b1227fc1a689e1010a3efa19dc5f114120c64503878713461e0c50a877d130e2ddc463811d1ea10cd63be877b0dce1ba46e58453066a44aa0c1c5f10d5a06dc0208783142a1e1c3bc877d0ef642bc4ff86bb01be0cec0c18dcb0dcd0cee3c18a150efa1dec06f908d03060b9c6fe82c30e46120218cc6ad06761e1c5028a0b0e46343c2f88a090f062854653899b128a0c64766433b86761ab40db80410f0617c43be877b0dc61b8424d84a3072a00bc60c822f046208144fe83cf0592314a1e7c9fd2582314a1cac5af036d0cee35681b7072a0102186c1b70d5a01043bd830d0b5e140a186c1b70d5a010439e84cb1a1e282c3238783142a17c450487870ef228143bd8a0713460cec6fe86e101f61bac3d690a3130e2ddc4638bfb0ece1644186804f0256399219dc5f11412281c3c389a3036e1ab4020873d0996282c3c18a150ef228143be877b090a127c24a858f0f9e23fc46586f7133226445fd87b1070a41fc19b89fd040e28d44b24247840e22b2033c5e50886191c4e281970e2a269c00983cf067609ec662851900ce10542068291126a22047da824703b517c60db8783142a1e1c5028d0f0ef616e43568a0b0082191c35c85a31402281c4d185e520a634ac488872311fe37f4242858e836f06dc76642b5985217943e38da10ece29f440c88f30f0a309c44782b5122210442f847858c8e179422288bd09221f3c2c786f91196264481d41b78f0e28143c18a150f0a018c50385e5140606dc687844315ea4d9c5a982b51222244c2098bb511fe266c2c880ff0bca1ec43d68da121bd2d4e2218c26968f0d643e54b3b92722f4a590ce0919ed2c5655c848293771dc48b9828891cf168c03148e5828213ca461ca071416230c50048558e7626ea405cb7710a915ae3f883f5162905fe0bf80770cbe06c20aec7f100420b941ac8299175e0e742b58dd102ba03d40048077058915ae1ac856a8f2323dc455474f8ece361475245698aea15a2316c00d21f115a647291dc87cf15a41f38a070f221d3a1f3c3e723ba280c28883e705ca02a43c989771702000c2948a1300ba31322b4c36f0c590f9e4698a031fc20f9c14c89fd051611a4473880b14121e4c590897712ea25fc28892cb176a2ddc4968a070ad2347c71d80210b9e12e450a480b91ce))) (q (ReplayFast.packedGroup 6 0x1eb2165d36518b10ad61d283a3007a1d1c38182cb162e13ac15a86e485971c0c3bd86e3056b0c7c3de428990c620da141c78b07ea35e2134c0210e061cec4868afd007a19a4630925884cf14444b440c596960312132c7ad0f62412c1148fd8816b1414284880520122cf45d0813902c62fc405a409f813e2b3212ec39f074200f41e48ba515a109163be87ea847b0e7455a8747007a057c119c8ad0b6a0a143dd422d8a1615b489487a5115a190c142815f161d0856244858e84030bbc6ed41e192fe24b44ba8b7707fd059e0f081671ead07860b387230f7e0dbc5cb835f21ae130c2dd863b24461fd41438ce683932e043b991f30a4e14a43b5841300ca195c3298a9e82df0a1c85a41678f7e2f8c2de87f50b66022c7408c6b0e26255c9bc8a631fe62a0209bd031043e0852086c9d71b42276207cc15519d5030e06189ff185626444968da8818727fc04fca0d013e168c50386bb0d5a1ae40478a1501430d3450589c51402065c0508c2a816f29f452d883881430b3c323898d130e24e4454894516ee3e741578aa714fa1a4204fc063140502662f286471692309446385191b3a407c821858f088a231203dc6670cca01dc0f040638d5a038403d80f90ffe293435286b9013202dc2b1809f00c6028401c85ff2066268204fc5550aa617ec819406381f201ec352808f0ffe02dc2b180c301321dfc29180e1149a1ae43d58a151c5e018c04f803b006e40cc87e8b030a9e0b2433685cf066e1ec44c38b7710161f1c10591cc813f158c3ff81370a0a027a031c6a50d76018c38e81b0813f40cc01e8269013d02de35c80e100f603e43ff8a4d0186148c3528063140e1aec3d581c90dd602dc116825d09ee059c3b8871d051102de05b80c38132148c07c807b0d4a018c50380e10ffe293435d86b9018619ac70481c88187026432280f901c2350c291807b0d4a018c50382e7011e14441e589990ffe1dfc35d8a151266017441286eb040204344c681b115ed026629180f900f61a940318a070a2203843ff8a4d0d761ae40478a1501320b9c6a18be903921bac100891d131a266c3d88337021a25ec02e80c31e8206c448182c31bce0a2c4fe8895060e1794426410d805a0a1455f8245070a346490240c3823605ba04cc099016f01ec2b1823c8133030c35c80f900f61ffc07086bb0d4a293405b84f70a12141401e811f045a08cc49c810d04ca02646aa8a0b18fe2802132c07b0a4603e43528063140e1ffc05b85090186141401e811f01c213dc1168233127204343d68987120e293435d86b913fa28042888a0b134e2714506866119ba1fda086c0f900f603843ff8a4d0d76382404c8e090466038403d80f90ffe29343528265130e0432132c9070a46018c50385110d7227f45008a0b0cc21be43fb89a6821b03e403d80e10ffe293435d87ab0f620cdc0868436846703e403d86a5011e03843ff8a4d0d761eac50a898d13361eb43d883cf066e08a408689fd08ca33e47de80bb068e2f5c37b873115c108b607c807b0d4a023c2918063140e03843ff8a4d0d761ae450a81c9040208b44cd876708f21cc426b40b78186059c07c807b0d4a1ffc070852300c6281c2888a4d0d761ae409b80b703921bac0e3416781f201ec352808f0ffe03842918063149a28543918761026e11e4100899a826f059c2ff8643026e08ca0b3c03d0bf6059a061c0f900f61ffc07086a50a46018c5038a4d011e285401b80c30e4644ac1e7898716ee1f0c7e885cf140a158c5f4876102cd030e29180f900f61a940318a0701c21ffc52686bb0d72030c1738d4304fe09143b886eb039109163208509107d030e01b803b01f201ec35280e10ffe293435c825d0ac609142e789a10186154a122c07b011e03e450a80e1048a4afc6fa42458a46018c503851101f203844cc88ff0b224afc12289fc84bb1ae4070807b01f21ffc52685230d4a018c04782cb048600dc50386bb039208b411e84f702cd08b603d808f0d4a1ae42918063140e2854100898d13361ec423c822914161bdc1168417232e242461f89ff08de412c53e84dd15c108f603d808f01f21a9435c852300c6281c50a87a7040226344cd87b1066e282c288822d236621b2116c511149e28bc15a8a468403281c28886b908ed072628885230f5a20944c68939120e149c50582830822106420b806100d2272c7da8a4e816f38245008a0b167202dc54f41c78dc642fc3b84121807a14142fd88ba81f301ec07081c7100603e435686b90d76080450385110241071e4f086ad0d72148c3528063141a282c50386470a221e0c3d88a01131a105c1da418781c2160207cc57d1ca9026e0e381c904ca099c708407b8d721ab435286ab0042061c07c87790d56026c35d87e90d4a008429180e1185e1cec3ec814711f613ac11686eb0e0e372c382807b0c2e37ec231805d109e30b203dc77f0cd619a411e807b078e118c066422d985e139427580e10fd21cec3ec86bb0dc21b949b2866b045a43c424e89ba81f31aac04d86bb0fd2038429b82ed06260b543088c2f0e76333c6b287d904ba098407c838085ab1aac35280210d5a061e6aa8e09118503e6375829d13fa1aac0108a0714121eac4ff89c5134e280421b87ad02ae206c675898d13260e242e9885b1046061a04dc6ad05aa026c35286ab0042281c28880f905e2) (q (ReplayFast.packedGroup 6 0x15c44d387eb229e284c3f7804114221e243a08bbb12e6019c3eb8147074e26243188402813f240414a8768812744fc3d24091808202442c389a7141228040268a110126284c04f8a0d0d3a05aa04fc04d1412269c0498a1300822844507879312ee2ed43d687b1079e1ac40208a110f2625fc496885d12fa251c61f89a7138a382c0098c3121f617b404bc1312111024e3c5804114221f8c8c08c6f050627844ff89fd1912260441189d1070a1f6c5848d6481230134507855f0ef200844d1805912ea309499b8041142225dc5da869d141619246a48f471426018e8c087e3226e4aea027c97711fe2ed43d686c7024501360208a11009a271402785710aea157c3bc890f0042268c3549336809f01344e280411422269c0278a09012228042c380930efe19743348a0b0f2625dc4bf8bdd176a24b40318a130f5a1ec437c8337012e173c6b286230c42370c121814d09f220e204bc73b0f16342c3f8838714d61e7202bcf750f161f7c37183270dc61b842cd818520aa109c02b8556812701045088a090f2625dc5da80930b9e1e2c0208a110e76018c6858a130fe22ee41c392bf086d024e0208a110f2625dc5da878b0e76018c50987ad17de1bac4ff87f115f902460268b22811f2fbc4ff408b9fc2123a027c04d138a013c043c6a91419013e2ac8a050ada280422189a700822844026804f229e00844d18a07241218544bb897d12ea024c4a38c25119a2d6403c8a0b009a1ac44e2404f803a269c4e28041142221643be804f119225fc644879913c20b34706873b050e02d435f404f90b21df40208a11140221dc5068021134628144d38a0725ae2cc45ac85cf009e32243cc89e1059a383439d8dcb101d013e3f9854303ca284c42c877d10ee283422189c512ee25f44a388cd009e02f450580798c8e2ff412a900e809f25dc3f989e11d8608f44fe404d808228440278a0b0cba1cec38086e30d5e280434e8a0d00f21e2c5028443010e269c2c380130fde32fc4be8975187e3094239804d09ee173c4079198810f01e43c58a05009e282c34e8a0d0d5e28040108a070ae228240458faa80f3013c505873b0cba1c04371869d141a1abc500802100f228144d180870ef231f4045c8c912fe0162043c7ef0fd61f5c318919880f30104508804f14161974380873b00c63dd457e8a130fe227fc5dc900d190e2782033c7eb15f610da027c0411422073439d804f0a6e1e2c2af855b0ab2269c7058a011412004c65f897712fe2ed442e892d00c6284c3d687b102621be437b85ed15be214404b89ff0fe22b8a031c78b0e761f8c31f8ccf04d21f62027c1cd0042281c0208a11140a268c02784690aea15b44d38e0b14121de43ca897712ea229c6128f91113a02440318c6f23021f8c31f89ff13c224c44fe406392ee23fc5da8a0914261eb42c786f707ee048a027c0211346281439d81cd140e013c4d3857114121de402c8975184a3ea499b84390cc63f0409288550dd21b8c50984850dd61f3a02cc0411d19013e5008a05008228440108a07015232fc2c3897d12ea187c3f78c3f128e3094598804d0b9e178c0638a0d0c8e110c12a8696809b1fbc01089a3140a4cdc29d878910ee3df44b980c70872051c31a82a0808301644d386bb138a1a9450680630d5a282c323804d142a00840478a071412022c50980670aba15cc5028779134628042218fab04f6004c6628911122a06ec020893711fe30fc3618ca10b1e164464f8e2b0922013c72040678116284c356804d142a023c01086a5141a282c323806301c2019c3f6837f0d7201045728a0120e228143bc89a3257644ca033c04d142a0084503808f1412022c50986ad0d4a283435d806300b2269c07089ff0d72055c50087e9008227b429087a9185e281415f85cf086e33aa026cacd00f2038402686a5141a1ab435c8a0100c6187c50586bb00b209c44f085a3140e021c50289a300cd01e6070804d0d4a283435687ab0ffe1ae450080630ade1ea4166804114161efc35d89c50c8e01644d389ff030e1b5403c8669257e27f423290af24de10dc443899d0e5e26344c981271272208c650823880f30134352805900c615bc07087ff0d72239c50380790b9e1794271919280f31aec4e286a5141a1ab450589ff0a7e013402c80630ade061c07087ff0d7228043d4861f0082191c4d38d3b215e27f415f8a051346110c13e851911ba1a5a026cecd14121ab403186a5141a010450586bb138a01644d380e108d20134502855d010e27fc14e86c913fa01e42e78383077d01e602c89a713fe055c35d86a50d5a030c67584d313c1013600986470886153426f85191a761cc449a892711ba337464f804d1b86205441c4059813e01e44f08059100227fa03cc0630d7601e202cc6bb0d5a2714152809f00c615dc0708a0b0116284c76586eb08ba1fa43ff86a50d72285402c8a0c813f3b3456686ad0d4a2834031857701c230dc4f082f5138a397c4ff8a0b014e027c50a80210cf630bc50389fd0b9e0a0c502844315d1027e50580630aee038461b89e11cbe27fc17a89c51d961bac3528469014e283404f87bf00b3037c4fe8e1f0142281c02c80ed15b615e204fc0630aee038461b89e11cbe27fc352809e80c7280c0318acc85ab24ac4c6899b1b0a18843d687b1097212d489342cf8ee619145da88ff0c0e) (ReplayFast.packedGroup 6 0x1544b3400f8e76015c3f780f30fd6003c32e87010dc21abc0ac87d3101e12ea079c0570fde197439d87010dc20e8c01091990a0a14940798d39007a0e940ac40f38082015c3f7873b0e020e8c8cc85050cba1b840108509094a1c6424287dd156a173c31881ff06361ac450887bf08ce00845038abb0f3241b44bb400f87461cec38082f50cba1b840078021073a1ac45d781c501e61f8202bc0210d5e1a741da8057140e1e4c4ba8c25140228245068fab140904060718f95110e38e202bc3b50cba1cec38086e1090a0e8c010878b03e62bf43f1805702020c9c01d82610a4a1f7c2e782f30abe0c62179c021140e1e4c4bb8bb511fe27f42c7851105e6221c53343278e761c041d1865d0dc204043c580211aca1f7c193852502b10c9e3c5873b0fbe1c041d1865d0dc204040f980cc82031e2c58582f5041600f46b283ac80af1cec32e878b074604043ef8057064e3dd202bc78b0e7604043ef8d390e02197437083a31f921a2434e86af00ae12ea080c7010e7619743c58afd0fc607cc1da86e10746008450386c30b9e359410586af090a1e4c4bb897f176a23fc4968ced142619bc5dc87ad0b263e541e482290202188451784fb1fad0f265f78f9484cb09948cb43bf808200845038a750a2e0d2c2c743b5808228421d6c49f09d23cd42ab43a38e021d8a1c4cd550f2a25dc4a686cf13b22a5c65789f4870f00845038d7714cd0e0e0358f6881d72bb407543819fba3f021bfc6e3001e1b8203ac07524550df63f784c701cd0d5e5f789be869b149c29480691e2d07f61b081fd0f450b4602082bf19c105167f08d1f08a205145ab42bd857a0b4203dc77f00f505f62ef8d3a825305f4094432587d612bc266431f95da1b6c5c4431b8dc22b0424c896d005d0c664b784c9097a1b8218bcdc7005d0c4e52d80c0861f25d45bb846517562852169c2d31e610c36310853b099e0942183c7010cba1b8c35786e1218a466217ac66b20e9061e7848291030d0bc632382d3224604dc0cc82910f8240bc40683e917fd0bb682e87ac85cf0694340933085771dfc7f082bb0e3d0b6678b8d12857f020c91642b58cbe2382150c63f0f6e0a7660982051afd0a063ec84bd15f109f639d87e30e062b9c15a87d915e20da43bd8271897a37f2134c97712ea2ed45bb882f0f8508e63f383250f120eb2083c7fb06be0e741868b190fb213cc414875d1b5500563238977126e2d140cb897d187e229c5c08417020e005416c92d3191e2a1a083c64712ee24dc5a28191033231fc4be8c3f1702105c23a84b51931008e11488b711ea254c1ab8023020e041411c86fa847b0d6414c82c9058a0b8c0d842398a5a105c45542238de633da10cc6f5068a26220f9c78b0fe207cc6b287491fc907ce3f8878b1fd215aa0f8c7fb06de0c620f2c36f09dd077e2e081de83731f8c5dd41878a3624020c2cc310c9e2a9c7cf8f831b41003e1058205136600f424a8bbf001d015640285050a1200f459e8055073e09fc974414d850e0b8c1ee41318446242a084c6f715bd03b63c487f306360a043f58755007903860b285710b6a33c459e8aeb0ad2007a06bc647154e24f200cc5750031030e14388ee817b041c7a440b58ab217f45d48b291a2102ce3cb897517a225c457040ad94ce29946438a30814f25fc49681e11d423082033cbdd03c20862031c0411422013403385750ada156c4d38063130e25d40538a13197e0f3c35b89c4814f269c0208a11191246044f04063941e00844d180a71426018c44a86491681029e5048a05008228440108a07118e1de44d1858f0912013c3c940678042281c0268a0f0f7e01045088a010122187c2b88559134e28144d187ef00ce1c8c0538c25166202cc05682430e521e9467f8a0c815b30947278b49006a258439b8443015a1a4a059c6490c9e282c058c69d141902b644a8177201e32fc5b58696814f00844d18a05003a269c30f8a01140e0104508893512ea23740538a0d0886193c64487290e4e278465c8a13014232fc3cc89c5059a1ac41438a0b2056062c0f681b904f63c2c2f380b30d05019e0488559140a15c4500804d141e019c48a8c25128e029c6e08a0c80cf02443f780210ab2268c5028571134e28040268a0f140e2cc405a80bd00ce02b45a488b1118e3704506874112e627f478080d7068e16542c8848d0916173c3ee8385062a0c5c14a829303e62b2a056c7ef0042268c50289a71402281c0208a1112ea029c50692d71a0a32246e085cf13c2252465c8a1301421e6402a823d016202b44fe80d7068e042205ec021134628144d38a01140e01045088489017a25d40538a0d0c9e32246e089e1128632e44a68a130de61b3205ec021140e12245a4894b118e3704506897313fa16dc50986f30b1e165436886cd0bc6036c0fa81f30caa2b2a05aca05140202d45a4894b1b8228344b989fd1e0207c437a86cf0c921a7450540b58fde00844d18a05134e28040208a1112ea029c50692d70c9e32246e085cf13c2250c65c894d1426028437a8055047a1b3c0f889fc80cf008450380910ae2269c0208a110ab228144d1861f1402009c47e806712ea23740538a0d088634145ac84ff08e602cc3cc40a792ea1fbc3c487410fd60286020873e80cf02442db8041142201345078a01012215645028b491b8228343a087890fde))))) (q (q (q (ReplayFast.packedGroup 6 0x12602081d301ca07140ac80570236003c39d8021140e078c02480dd1422008450386c30f2625dc4bf893711fe08c4496830105ea00fc0798a91153629dc27892370c46191c28b858f0b2219e40aa832481e725dc5da83b30f5a1ec4615921913d627bc3af80f281bb0ed43c98975184a01240108a07001e015c0ac811b01ca074c0f186bd0246321c4f589ef1f56279a024c021140e003c02b8159023603940e981e3038a1cec7f08049076a037435e82bf066e2ee4091cda3038503760108a070e76015c0ac800f023607140e980e503c60ed415285230f7e01e603c8a9109e20d5a03cc6c302462a2453689b50c8e1e4c28b82df177225dc4be8975090633dc1a8834f11fe251c6128a210dee20b45b08b3105ea2184474895d007e037403c84910b29048e0918a6f109a26c43c982df02ae2fbc5dc897d12fe06542eb85d306a20d3c4a3885d125a20c44168629109220e476a8073030311b412a41238a2e17445f789b70c8e04063c9821b018f25dc0918be0809301040108a0703c6148c0248a8f155a2a6453a834b13b6010428b8647030200fc08082f51222031c51441818a2e086c36a80f9105a21840c084451f5224444898bb511fe24ac44385910bba03720c0c83111a2145c7db8811037609ec20d818117a640545ac40f986a203e210dc6f717c21f3c4948ed283033edc4188ed511a2188420d8b3b125504067108517009621c445188cb0b2101e622280790ca101263c98977126e25fc4968975184a25f44a3881f11fe008450381e302022a4454d8a7709e2277431186470a2e3ea45b08f910bba188416e81550b1e16442228049095a3eea080c0411fc20ecc0108a0717720cdc10d810105ea4b04964410187661e4c4bb8bb51f2a04040c04245a582091210dcfe105a24234371866b08a606c20f1c04115162a845518a9514e2145c2e88c8717de27cc4dc8fe103c6275c16e905719ee2ee44bb89750df21bdc1a888ff184a20b4091859110e23c9a0f1c0411542346c15f41d383a6015c01081590b85074e0f1800f0e76071410d82990f162614535805702b2074c0268245a4fe14d20e9cb0b03a61a1401e421b80820ed40ac811b07662af45098b99176a37ba0f1c1e302b2046c1d983b50f2625dc5da84370f6106065f78b4b137e120c4d440e5838a1cec0c082f51f5e0394585916b070103960e2873b03020bd47d780e50d4e3bb41c04181838a1cec33186e30436097c0c08fdc8463229c1d9932514562a6c4ee893113f108b60208aad14520efc3b78886843701040e280e50cc6056408d800f0d4e3f04354840109d2117c1168aad153228a44ed8887131a22a4498821b13ed08b61d9822d0f2625dc5da821b262908b65158a9b13ba1e4c4bb88a7126227e410dcfe11ee9078e0ac8a12838b0ed43758159081e284a0e1ca9114ee243c7d4411b8082056408d8a1082b31cec13e87e30e062b9c0e1837102b22e5a0e1c7e303861c0c13e873b004204741bc823704620b2c883866918c2447a0e1c7030fc609f439d8c1f0f7a3c1c0acc281097a43ca08dc9ff0193032400781f3015e00845038a0d0236282a093ced50c41046e323879312ee2ed45098a050f5a03ce37b81228193015c50440c791fe16445da82cf0f620c2448040af83e61fc402b873b0f12086c3a18ce3041d01e612a873480af015c4ff871714260ed4621873b00f20df40e1407980f202bc4b98a0c815f01e439d87ef00ae033450680a58042198c06381470f4a2fc41308fc1052e100425f4079808228440528b1d13fa1cec00787ef00ae0e140528b1d0b3e01e450989ff0d7a2c5203cc7190042281c057804100f202a45058a1113fe10dc4d189fd14022814323879917b6110c58389810192185463b8127052a208c2f18f7f19a902be0208021140e01e40548abd1426282c50889a30c8e2aec3c98f4712ee0a2c001893f140501e603c80a1808245445084079808203cc5028a0b142227fc21b89fd134e2804050864717b6110c4be897501922c1c30a8127015e31dc61f89470cc2178c14a8079193e39c2079c0410a2e29d453b8a1d1466454424140c992ea28046128c7d1409029639d80570fde180426087d70ef6081c3be8ff10a0a00e438c800f115a056408d81170222047432187d5014a1b8427a86eb0192313c22792c48193010408e811b0b0a03249168f7681930104079868b157a03243cc8977176a384c50940a58082141430087ef00ae13047f8873b0fae1dec10388ad02b204443be811d06661f5408d8719007600e40078021140e127c36b922b0ee2071c05286bd03c6420c0548a1100822af43cc89771702280c001844682b31cec01082710b95015e3f781c500ae451c11640578fde015c39d87eb0fa603b450690cb038a36240ac8505073a003c77182450e3200843df8467076a382c3cc825d06361c74179431b8a020db46e542f39c161e644bb89371702280c294805d04ba282c1e3897b0316322c1e6425d92ee4aec71f8a0a838b01040ac80ed001e1b02079c04114ea294c0798a6482b3010402b90cb0a0a1cec3f787eb0fa61c6435e8287161a372c38381630c860974456816f0b0903ce8548a9880af1fbc39d8ab5038a14e413f83e1174a18ac894400f8e76008432e870107461b8402b87ef01e61ac400781c5156a13ac30191290a4a) (q (ReplayFast.packedGroup 6 0x1b8a00ec1ed0d7a00721ebcfe1228a4b021eac77f0cd619a41ea439f852e1b9a1b9c37f15a50db6074835f17ce0db21afc29f0cd21b821a1c7fb08660ec46af917286671dfc334836d066508fe10292a31d720c9c15141198aca3ebc08c408d8cc61d34046417d82fa1b82100c81912b620e43d6822900461bec71d8c7120b9079e370820702fb0a5c0174119977a04620b0c28717c61fec1b98200802b079c3588014811b0b2c370408786b622b200ac015076a282c34c89e103ce086c1668287010e285400787f1011a283c10083dd073a0e7c4fe803d0e8e05845098343122d05862a488ef17c631bc91184c30701052e4ba8b770baa019a043ca0b076a118c5008699059a005410d81e7050e23bc504879312fe24b44ba8b7712fa251c4bb8bb513c205f40a588850c4618a42f084f702c231240438a1282c3086c1da869902c2079c143838507ae08fc5f18d19244508fe50987c519e61eb20beca0b076a1a6416680150436079c14388ef14121e4c4ba8b7712fa251c4bb8bb513c20f6c1f283850ff6284c5eb81e1010f3a8c6df893d010d00561da8a0b03ce086c19b86a9002a28247708dce802b086c235835f13fa118c50083b504361e4c4bb8b81002a28542a48c6f1ae2280a00ac3b508c628043c9897516ee283432389e1043605f47a183911072209c00a823e88d7284c19b8bb90769118e35e81e685af145c7e88767158a40047278b5c824f0a9416b812688bf3d04168445d871a210a22cc61d16e911563b3824c88a7199422d8406889f1fbc3ee444b859e0bcc017426384fe098c3b840658caa0192223cb3d0a1222ea032c65700c901d68c184271fc2460c26283a324da04440d3807483570b1416481ab025910de25584371d09100619d840085cf020c7ba82e71ee510de0f78af1065900865bb8bd10041107615a92c08807175416a4401863200ba1ffc7a307a204a21fbcb2d17ae2b221f8c0370252097a0fecac911d619245928c9307e232a20e9c78d053204f43c0833b06321994017836d04ba07f403b846b03a60c2618482b700790fa63fd83cb8f7a0c645cb4141828203da1ddc6670cca0eea1e4c59710610efe47f83bf078f12342c743bf91fe24046bb8293143d024e3f2878901261f6a052c74b0f121f9479e80a51ef9025626785170896236c42b809510e21642188c94d11fe1ddc3ba86d3062216521dec64f0e4e2db204fc977013e25d2027c51712ee013c3798be0875b2ae41da407b8cb601ea000c28f000101363bb804c8157176c05541458ab605121bfc2f506fd041e0f9810684631e3411841b3805206ca1d1c58b0b910e1e2c585ca8703162c2e2400b8b16002a004c58b001103d62c580f486fb162c25443798b16129207bc58b01ed0dc62c5861286db495c50343578b32281a1a5c5ab140d0cf62d78a06867716cc50343278b3a281a074c0e9140d03be0778a06864b16b4503431b892e281a18cc5b1140d0c263048a0685ff17e450342fd8bea281a17cc5f3140d0bce2d48a0685a3169c50342cf8b4a281a165c4a1140d0ade3028a06853f128c50342978936281a140c4c312a109f600288ae84f722fc2fb42718a4618620a2c8d3028909961a2917884c312cc20e42158a22085212fc7cb124909760168458820f3fc408340e185ca038212ac6690c1d08c63329176845b0a645a34213871a084a0efc29f03bd089e0078a14824f386c093421d8b42281a056c793088625d46128e6b1aea1cbc398850680eb3cd403a4041808202b210dc0411579079e020833a83c701041a541dd80824b220e9c04108a907160208edc838701046704159808231a2096c04105fd049e02089da82470104547411b808228fa080c04105f103ce02082fc81cb010440340dd8082161a03cc04114e901be02089f680af01043c7404980822a62021c0410d81008659687671071003e361873b001e015c0ac811b038a03940e9804900de01e43df84670042281c50980431c6a297452c81830202297a021c043151229b454587930c8e2ee48268f4712ee25f44ba833d06a20d3c208841911fe251c612882d16c2218447484910099010e0218e570ba607ac3c98bb91a2625dc4bf8351069e1064001892d1daa34c2021cc8717de000c49489770c4618843cb83bd0f6226344c38043120e231c42291970b1e23a434383eb10e901e60208a99154229d41a58a6515ea1af4529406f80821efc2338021140e1b0c03c8a8f155a2a645508a750696037453289db0436191c07c8af5056e1b544168831044e2184474884913fa0bd401f806f12062e045a48c2512522d84093406f808229941a58a8f043a465c037841119a6196401840798042281c3df879312ee25f44ba897f126e2e0447f881f128e3094496807915222a6c53b84f11546299c1c389dd029e3ea45ac874f1d1e21c416e84451f7501e63c9897712fe24b45da8b810d8603cc03c8a8b14e229842e8878481e7099452f407997720d3c1a883370f2625dc0798bb5110e1eb464388ff1702119c37b8647105a3d1c430828b009a121437086e50cd619a484682c900ba01dc0f38078809b163c2ca812d2175012639d805702b20714024866903ba0084026831881bb010433486e1093e12140068021140e2ab454c8aa114ea0efc11686470a2e2474465837f163a22844c8828b1e99) (ReplayFast.packedGroup 6 0x16fc5788bab0f860e1439182a10d4e4bd201ac3250b6e28242db800b04361e5c4ba8b77090a035412b87c1184a25dc47f804908d227845058a050a2e36e42358e9917a200d44b080810d8601f43994081a6b2283c28b83c705ad01f6323818680f3002c4f0406f8b6e2822024ca15076a0c94024800b0b6e086c3d0821b0baa073c51b8a89144227bc01c83390f2a25dc4ba898111662ddc4118315033e0f0406d858d1fbe05cc7344049942a0ed402485b7064a002c10d806f0c7e1e5469289750e462ddc3e383850f720a82024c3b50016086c5b4832500f21f0c39187670b6e002c024821b00fa28240548523141e4bd44f08a0b14021cac324879312ee25fc49b88a7125a171c744800101023dcc20481e10cea20f42cb86c481031e3402e83bb01023f3c3c08be304620a2c219876d0d520ac46a98125066e090203ec079001616dc1928a0904361e5c4bf897516ee24b44bb8937141e27845058a011d12171c4ff8455134e054c41640798b6e0c94037c5d51411012650a83250146002c2db807d0e0602d408d806f00f201244fe81e3051a0ce41c5822b202626646848158816b0c9405185b70016086c3cb897516ee11942424039807228da03ec0a300160c9405a821b0f2e25d45bb80cb12ee22cc03e8df48147028c50a83b5064a35fc1b385b70016086c5b480d5090a1c8c1c282a0814728541da83251afe085c2db800b020a028c054821b16d2121406a87c104ae1e5c4bf892d141e280450480f70e56078474486231592040c56f40a384362da424280d50f82095c3cb897f125a25d4612897711fe0c0406e80a30a6a145c727846b081216445648863106e0512082c3250b6e002c10d8b69090a0e146bf82170b7e170402e816d015203de10d8b69090a03543e0879712fe24b450080f7141207847448623076e0414726416d94f6419419540ef86da03bc895414584361e5c4bf897516ee121406a87c104ae24b44bb88a713c2282c4ff8a09141e3eb43958251133d03de3cb8975184a2ddc4bb88a7141e46d469287670e5627841588777052227fc502838f19aa14f2065c9e513d6278c2f2838b236902d608d8a1500de01e44fe81c5051a162203ec5e5146628745ad833907161a7c2c681e880b31e2c05a403995260e2c510400b9f96002a008c78d0279002e8c0800b0072234c15f807d010605d4164908d0aea0ed402c81230b6e0c946bf85c10b7e068c29a816d083e082479a922b028203dc2a881350195002e03e81751afe00e400881dd0efa3f840a29181001500468c0807d13aa1edc17592c10a6214cc02e8175064a16dc01c83b500b2002c23a845104ba00448ba425d88ca1e544ba897f16ee21745048bab1486248c4e0407da30201f20b4c54906fa13ac276816880fb00e41da805900fa020c2ba88d319720afc8398175211a062c1928d7f034614d4204841f0246082479a8b67141228546aa92111755077e5b4848482470e146cd846480fb00e403e81751afe048c2ad8535083e3f840ee412380fa32e419283b500b2077c25040d59fa21f0c2ea8a6c80fb00e42db8325076a016403e8a150d4e2da424492411519028e53684a307f101f614c807d0d7a070a01cd1811afe00e438881750b7e170419285b7076a016405180830246007c0b684a12306157c80b83ab08622cac06a9073013a1df43ac42098f3625d45bb849a82db0a648a9820504ba097c8f480f506f21052051c0390b6e05d419283b500b211d4232879712ea25fc5bb892d141208245d58cc30c45002e2db832506e235fc2e080d502da05d423a80a30752002c0a440d58cd244ac6fe9107093e4b1a01cd1810071023e1d280f4807305d42df85c11afe0c942db83b500b200e4041808f230610c406a8a09061e1e5206ac29924ce0dd412e408f8f3625dc4ba88ff16ee127412e832101aa0e142428a9314f2128c77f403982ea16fc6bf808f007214bc299843103ba0fec3be82b88073023c2db81750b7e35fc19283b500b2116c0ef81dd1fc200e423c41dd8592068c0ee403988a60df401c84eb1a69077e0ba85bf1afe077c254445b80b20ed42db832502ea023c6bf853108e611e43c682b908b63f8496081a3092911ce02c83b50b6e0c9424b879712ea2ddc504820925ea290c5f789c08413175450a408f8b6e05d42df8d7f064a0ed402c82090a6610c400684a908ca11ec251808f08e507760ee82c888f711ec54944a98532499c0eec1a903b9082602c83b50b6e0c940ba820901ba14d424b84a084131e5c4be897512fe251c612892d0412128c1fc84a58a2e4b5a251c5d10baa29e2104c7f5041112863cb897516ee127224bc299092d1276232849b890a285224bc07d092b1aa40e144898baa48fa242cbab1f2629b223dca0908ca2aca23cc79712ea2ddc50a846517561fd405d4477930a29ac16444758e060bac4ea87b91afe0a6462881c300fa0772239c9b5138211be2ea91b4882b44ac88f437587e203d2091c3750829016602c91811429016605083ad19ca16dc166846f08e60b34050846f075a16dc672811b024601e44fe874516f20162239c7bf08ca1de48da446f86ca3fda1d6c3ad1576046a235c133209d118e2eb8ac8886744d43de41e983d20c5450e43db801a2bb45f3820d06ba3bba0f6c2cf08962cf4142870722920f920acc64502b2))) (q (ReplayFast.packedGroup 6 0x79a037c9ff002e02343c9897712ea2ddc6fa80f7000e01bc00b808d140611945048a0d13fa02ec69087030bb624bc1fb81130e460d7c7f085df0bc2206446d8839112e240418c8f07067600bc50587931d6e25f44c089471046054c4e281a9156e02e20a9c27d031e32d205cc217039a06a406580b908323252089c777052a0a4c505819b1019023638180ef06ca1e8c19d831921c901be00b870301ee1ce4331808d16020d7c37182971fc23c1c19d8357064e01bc0f38203045e07fc1d482c9007a01dc23e81130291005e00b83b4818323fc288858f018212340238864824717545d5831314fa218c060892912ee188c1dc8796818314445c080c0804311bc5044017942a005c01080b112ea2ddc07b81531412175497a40b18f2e1ac41d64017941e008400b864f0161005e50a89ff01ee054c504812304361e5c4ba8b7725ea17842ef8981104625f44a3881f12ee229c5c0802102f62784506806d0e4a24bc41e86b110562714654848718aa0d24716819304e60a440ed891f0566005a091c9ff02a61e4c4ba8b7725ea1e4c07b81531412177c010866f0f5625dc4a68a0d0e4a3e7c05d83850426048c14c843712b207bc19d83190d9e00bc10b86fe82a71a74010c0210769046e49b811b0b8e2e04324817117da24041488f170a560aac8d641378a2a144c4be894712ee24dc4168fb711aa2fb45a2827c804328540108792818323fc29488371aed0086010813701ee001c4bb897512fe2e0447f8b77125a1d9c0608a31146e28f451c82151ae218840f0873c8183008409b897516ee1f0c4bb88ff1702001c53e822b02a6297c54b85110e5603042944153804203dc09b800702a6298c7f98a8c82a725d45bb87670f8625dc47f824d0e5623d40bd821502da03f64bf892d12ee2e046b88f4e8043008409b92f680971044817402193fe282c0bd816d026e1e4c50780f712fe24b4747897516ee25f461f8977170224dc01080070c9237d40e989e10d4e28045438cb5063a0aac7a34021800e1e4c507897f125a3a3c4bb8b8112ea30945bb89370c921f0c3b38b2d140a1cac96580fd1202389c025802119aa31fc0ab8624826f04dc2ea816c826f001c0b685df0bc2054c6aa8137146228f451c8a3b0e4a1e4c681897712fa25d44a6894716ee47e49218253178e30840fe830b03ea3adc480413782a605b400381730436280c50587971302208c4ba8b7712fa251c4bb8137141a05644f041378f2e2604411897712d64de409b8a9e82e7054c0b685e10bbe4bcc0b98a0f071a28340918a0b0f2607bc4bb897d129a251c0fe4173a06e1e4a0a9c9ff141605cc0b685e10bbe054c0ba817b141e086c3cb897516ee1f141c6883904361e5c4bb88a7170224dc4f0806d0237325c08d417b800e280a0bac0f7000e074c62080ba82a705b42f085df0f82283c0a986a90759054e3968f590c92001c501879712ee25fc4c08937170224b441188f5192e05d44168153192a13f41e084170ea505d6378821f0ced05ce07b877882db03dc504406d9c4a01b20acc6471a06229c5c0893702e21f144978bc71d6e0bc40368e271d2104de398872f0bc21f040b881b7026e3152060cd77051203020a9cc950c5100862ed86f1004220b20a2c28d067207e4646413f8826102c22c882c806b0ef43278511088600d49b384e70bce39c2082c1970a2219243cc90cd12ee0a3c14889371702171c33c81051e2d046e2e3882c820b1444036410389fe113207bc3b502060b4408d8cb90e061fe47f8865d16c604146b480f71af9046e08d82d11972001c7f892bb027e282c5018a0d0c8e182a09fc01516a1046e08187030e72198c37181058ff223b43a84103942a040c1688ff108ca001c5018a0f141a14443278f9f1336228465c92ba82073fc434e82d1000e32e400a92bb1416280c50786491fd903de11d813f0dce09ac1bc40eb8d52071a06ec0151731036e531864914bd032e1e18221078102d626784d102f5028e0bb81be81030bfc01e40798a22389a037c70f02f900e610680ea806b102c246843b10d1002e3c48b1d0eaa2bea003c3b5006a1abc2db8007007200d4005806f0f161f8c67e83f51afe16fc11d82370a1a0ad43b884610e92359401e87c91631002e00580070b6e086c3cb8975184a00e45048549140a1744252406f8e2600d2003c06f00f200d400585b7064a001c3589246800f002c10d8b510b6e00d400385d515fd001e51086b1000d01be50a800b006a086c192806f0f2e25d45bb87130baa1f1c3e180b5070a1c8c32e808114921b8c10383690646028a05ac0b500de0c941a08a0e816b00e450640a39c061ac4240404994e6345c5284047851e22e201cc69d006b0ed450589ff006a003c01c800b257601242db821b006a2784504807d0f2e25dc45382d30a92147428f85231302208c4fe8339191a24c415881910b2e204c44d884b078a0554023407d9aaa2b0a024c0490072002c01a87890b6e1f8c5dd874118da2fdc48683a71ad21a9c2868c6b22e5012601a85b700721e243f18bbb05f634ba01cd139006b28541da800b04362da400585b7009201f401a83251bea086c2e785d5159e073c51b8a89144227bc01c8a8b0c8e1e544bb88b312021634924407d80fa2852040c7c70f860e14391829c80fb0ed4005821b16d20c9403785d50092) (q (ReplayFast.packedGroup 6 0x1c4c05d809f002e1a740604033800e1fec00b8b6300662e5a060c12701822aac4788a69154a144497f40c199ce18ec6cf40bb9b56001a05cca150d8602e46738a1b00421e4a05cc0df1441029600b80070766037c4f18a1d024e030200bc6b1002e02e465c80a48173005c05c80a5814a281205cc007036a02e2052c0a5013e089c28b8007002a0ed405d810725761aa403e40bb942a029605d8ff1017632e400b80a5140902ee1da87bf002e001c1d980b9002a027c05d830114122814060c5e50f2e44445b48767014d02ee00b8a050f7e02e4052c015076a027c50592bb014a145c8668a0e8173001c14387fb06de0b8c5d0814d022e377c09c8be30d7a0d0a052c0071dc6001c63781e50d860ed4052809e816331bc003401781621ac400b40b183e2001a00bc00718de02d450a80b1000e005c0b083b50d5202e400387fb02ce0f2c6cf8a088173005c05a898f0d7a02e405d8a9d14ae29a46b88b8101b902ee05880170172263c36180a5814a280a05cc00702c20fa2052c0150f32008450440178d7a02941da8a03002a1e644bb89371702001c3fd83cb0dd6005a052c98f140600543cc89771702282c0528d7113cd02c600380b918de02c205cc00702ca0bbc3fe40b583e6001a058c6bd076a0b4400a879912ee280c5c085111416117c2938417108d027e00387fb013d029600a8383134d027e1e5871b0801024e75c83e0811b197411f82cb036501be5988c2080db0a7c10e4017941627844d38a0100d63c8a005c5111b99001e1da89ff0016005c67e811d066e003c046806f13c2086c2a487bf000e024c30f83810f2e12ac6b4897712ea25fc180809f1702229c612892d08ce280c036814f1d5a28340528969055e1ac453989d91f5211145a740a5941e1de40604093802e003c037821b0a9205ec2888093014a4bfc50740a580de4aec7f88a0881272834046c69d00170ed400b800f002e1524003806f13c2002c046809302f6144410d879712ee3554480809f2575024e501821b141627fc5048a0f140a1de46238905023625da046c0170a9202340bd85110f1201bc005821b13c21f8c0dc87411a5e027c35483f5121a4aec0808bf10d4e007c3cc89771702240494585450a962ec4138408d800e002c5018007002e1efc233868b00de086c2a4879712ee25d44bf8b8111fe309449689ff14120234502400b876a005c007800b00de005c10d8549000e355404992bb1fda280a049c017013e002c6aa806f002e086c3df800708ce3fc495d8ac28017005c8bf80170a9202c428880a5001601bc95d8093019a1e2410d87e50e8234bc48685cf17e21e644bb8975120230945ad8d15251502c600b800b00de4aec3df8007016245fc23340b1800e297c00b80a514c601bc10d90cc80171f940058092813f1f8c14140958ba6118a037c06f076902360a785270a5217447d48f91214a05446a78397012901be00b800f0f2602c40468017013e1e2c2a4817b0a2201bc4bb8b810a4e14a4204805d016a1f8c67e871307ea1ac41bb8f0705761e04357867f0cbe1184163812d1e6a48ac0a08556811b027c0bd806f011a2e044bb806f0f2e1a8c1d6408d811a005c3c585490a22149c20480f11fc2114c25e8168816b0a6c3848638813f027c00b854902f61444037866f0f2625dc4ba897f1702309449685270d620eb450285d11f5242945d68d4f016a0982058c06f0ce6005a04fc01700de151c504408d8cb60d8c00b406f802e003c03740798c9225dc4ba8b8111fe2404612866100f2149c29485910b1e0a546db83bf082e03fc06c8e470de2027c3948f0880df282c00b87e30096283c65c817b13fe005c2a4851103d619243f189fd0f2625dc4ba897f170224040378661125a01e429382950de2104450482d9101a05543c8406f8a9214445c0864912020a5429384110526204447c83110916282403c81eb12fe03f449685cf0ef222ac68581550e46027a025c36505322e8c5f1926d02220ffa010c5d50a2225dc4ba897f03c22e0447f8b7709b224b435085270b1e1d9c52d83eb1189005e1da8a1513fe008400b804b0d8603dc00380150f2e25d45bb8a0314fa144450485d509b21bbc0914021876a2854037804b01ee001c010808d146228dc50b851101620d9414c897710f625d2010c04b01ee3804010408d802e01bc35883ad00961b0c07b80070f2e25d45bb8a0314fa144450485d502461362037c3b5142a012c07b80071406282c7f98a088097001c00b804b011a01bc07b929a80df197408a86af13160a5c25d84a700dd012e02583b4811b0c6400b870301de2bc43ea808d01722f641058333240d02e65788331040a01ba046c70301de2bc4200821d040a0a7c577406f867600ba025ca15002e1b0c07b806f011a012c23289ff043628243cb897516ee25dc45988a701762cb45eb8a0d0e622b244fe888d028a2782025c9ff002e023400380f700de086c3cb897516ee25dc4538b8114122cb450180b9141a0e344f09087107a2b24505806d0c8e05c475b8c5512020664025804681731c0c3e2872305ea0cec18c802f03ce2bc41028332811b03dc037821b0f2e2604411897516ee25dc45980170e061b0c34587390cc61b8c0f7808d08ca27fc95d80bb01722cb4898824b13fa067c4f040b994422e7c4f7408d802e1c0c39c86630676) (ReplayFast.packedGroup 6 0x1c1e94113800e46fa086c0071551039600380e48213001c4fc4107800e26fa082c00714cd04060038aa2816f001c54840a7800e2ac2051c00714a9027e0038a7680bf001c2e64047808e029475c82b7016d016637c8108808f0d2c05282a3040a00fe19e802e8003282c000800f020100060008a0d007e016450a80070f2a25d45bb897d128e25dc5da89370c8e011c4fc89ef13ca04e45968140808f00cc053879517ba011c7b18a36808f1e544bb8bb50c8e24dc09c897516ee25f44a380d7165a27fa01fc033020a278450a879512ee3b0c3238937176a04e44bf892d12ea2ddc4be894711fe229c02c809f0a463e845539069141236fc06b8831106a009c40b882d0bc23e2c424887d11b2224447987c71b4207ec097812b020e14dc023805f13fa028c1f7803f037e382463b912107e6315c22440a38a3a12442c9403f8a6e1e544ba8b770f8e0e1429183ef014a0d2c0df886f18ee0cbc1f9877f007e21ca02fc7770be2017c663404780b21e540008977126e191c5da81391d863e844ba8b7712fa251c5539069141236fc06b85e11f1620c443e897f125a0ecc480804710a604340e680a318ee10f458f410d8516027c3e3838525760434052834b10bd04367048caf0219041e4bf892d0c4e3b5465e8a0480bf065c09d8bd300be0fb440440cd814a0cbc1e88eb9061202de165821c807f34945248723007e0a7c374821d04160c2202cc09f000202dc506800f0fde03340198e0900b2003c4f085491732191c49b8bb51686046c48085171466324453940cd816e027c00089e1006607cc5cc80cd0d7a003c7048a0d0c8e152449b8bb51d862d0c08389010a2e29cc5238a1d022e044c4d84107801e382408d40cd801e041a05bc033013e03340828a15016e1a32065c79512ea2ddc4be894720d225dc7d08647126e2ed409c8981104605047c5838f219e2b740654141964e035a05bc79512ea2ddc4be89470c8e41a44bb8fa1126e2ed409c80b713fd033650a810502020334019809f0d1a191c3ca8977126e2ed409c897516ee25f44a38aa7050e201409389e11b7e24f408f85eb22561f1c1c289fd228e481417b8509041621bc60941398df21ebc1128676824f1e544ba8b7712fa251c4bb8123068e3212091cbb5188a191c5538fa1127a39d47d14117926e2d0c0c885c7176a328408b811b854e1eca089c8050225045e45389691b760f22089c08702dd04160008a0c82032c8401940cd942a00cc4f0810500021e544bb809f1c961e544bb897516ee25f44a380cd0c8e2a9c089912b0202010a08ac6eb19ed044e5da8ea3023e36fc49e40cd8766148c4eb80cd19ed02de3ca897516ee02dc593882c80df01bc7c94101900a0402082c03300020414083ce091aaa1e5465789771d522762082ce09000227ec4f989f51386435c3ca89411a4a0e244bb8975037a06ec49b8bb5129a2ddc89089190f5e2cbc3e2830503ed03fe45685b50e0e0a1407f91490f7644aa080d14701ff142c58940018066000407ec81d001e0f3a07bc33d1b9503c69718df481df1bac70486630e721b8c37086a7218a09640e340e9984a2ddc562862e81bb004c2f640018d52000206dcc2516ee145c2f28fd117a22b143b38c728003000450540c1984a2ddc28b80c108d63e4a000ca15000233dc01940d9900a233c5de400193c2027c29180d900661a2c3ca8bdd1ec61be437b879512ee2ed46df883111a220d444f887f12ea2ddc4be881f114e24dc00089c881b32784345809f0a460ecc01989c5019b1be43ca8977176a36fc37b8835113e20c4468887f12ea2ddc4be881f114e24dc000c197049209dc0ea81c1000a00043268e07083619e2032c16300c903065bb80bb1eb23f4205dcc2516ee145c7c98fd1158a10fc12b8c7281731e1c4bb40b59d3600ca04fc09f076902c62f791b5025e32f204fc09f1405029e1aa8c84814b03a46e580ee813f282c4f0801500661e4c4bb8171013e1dcc3ba8f2c813f1e4c4bb8bb51d4624dc5428ed7105a2fb47a382911e2e124c81740938f2e25d46128b77158a02ca03ecac70f2d01e614f845280cb0d740494033800e284a00bcedb0895001e0198007117e00cc65c800718de001c0198ee3002d012e8a483e0802f0ed404f8017138a282c507801513c20414501403381620ed4003803306de005c04f81e5009601943df8b4d016a33f45f1846718b6382c5078a0b140627f4502877900f21e52032c00700661764003803303ca027c0328a148097001c0f287fb009501965048a0f1416280c2ea85110f26367c1bd81e10e563d6447a80fc80670ed40038c6f13c201f401980070ff61c4c05d92bb013e005400b80a5016a33f434e800b066e2e5c25580a70d5e1e644bb8975114e24042c18e31056247cc0e4806514a1029e51392ff1449029605280c100f9029603e8033000e1fec38980bb2576027c00a8a5d151a1444066407d800e31bc04f8015000e02e40058a09014a041c00789e1257601f411c81b90742083c265879912ee029c06d8900814f25dc4ba8b81120230945ad8fa91c8a282a052ca15141202e40528301014d02e605a8a15017202d400b80df014f005400383b30baa1e5c4ba8b770ece029c5d540b9816a001c3fd8015002e2a244e989ef14ba041454687031b5602e2066d2ff1d15030601980070ff6)))) (q (q (ReplayFast.packedGroup 6 0x40108571067e2abc2da8963161a05943f890cb07c2047401788c104f618ac227404f806601b401089e1001e1524043883b009d021e000866f0042152400789e100da021c0468a711516012c3cc408d94121e643278223018e2812027c04f0f2d021e5468a730ba2145c3cb897717ba2ed447f8be11b0a11fc2c784b11fad01f6009809680db07cc010404f92ee3b0c5108a27143a012e2e8804e809302a403e402180021a741da89e1004202d201fc697002606f46b3869480432854036808d000200fc4f9802113d6050435789e6804304241d983010042000435789e70f2a25dc5da804b0736055408d80488097042400080210d5e279c3ca8977176a0ecc1808087025e01264f489a50a221ec43d6870d1306449a01fc06d011a00840b180df013e00fc3cb897712ea309402481050096414c0748a448097043452c4049813e0004358879712ee2ed46df8975184a2ddc4be894707660c04024839b0e02012a01fc08d02c6037c04f80c1007d041653080e914e101f603e8a02818302340b180df013e01b401080010d6200041d983010f2e25dc4be8975176a251c5bb8c251b7e0414024c04914e2293c54f804181820102024c921030a29cc2f28048820b1974895824681bf058c036808d0042054c1cd81550236037c08381050a22333206fc0010d620ecc180866f0f2e25dc4be8bb5187e36fc0868a6101be1b0c0a4410d970204320a4ca45139a26bc6428cf706a63f5c25b84b51cf5046e2ff815f013a22ec0a485090222046a0aac15f100a08ca0a9c03300da0234043803e825f20140b28121086a03ce19b8c84807f00fc5014087804220140008559010e1ac42dc88ad18160a143ca897516ee054c079863d240a1c8c3e28385025d054e402816511de10d41f0803d177a09e2080c15f100a142c2ff85610c8503ce07983e481471e5467b8c8512fa25d41a3894716ee0e442b3409f8202027c05181419042414a09dca25143a28644879052811b000434e808c825f03cc1ee408d876a28544f080b5141a0004010806d011a02e63588301076602e206fc9cd02b2298a046c701059e023422540b98f2e25d45bb897d128e0552058c2f9100a059445d85090a0a112c4378eb91cd901b603683b4814f34943e283910726210a036c9e1027600ca035c285089501061ca87ac807f14443cb80b918f50086010869d000100861da806b004219f40534021941200fc0a7806b0082037c019802113f901ae0a7803f000219bc1d9806b154a29a40538a9313f6277c9238797150a25dc4be897f19ee32145c0881f128e24b41148337055201b4555822312d230c41ca8adf17da265444c8ef880d72824019803f029e037c501879712ea2ddc4be894712ee2ed45ee83b3000219bc67b87b1066e01ac05889f313860b540c285cf0baa02b44fa40b192ee2ed43d8833704522e044bf892d0cde36fc0368a0d12ee2e045da87b105520ecc0588267141d01ae3cb8977176a1ec467b822912ea2ddc4bf892d1d4207845c0897d128e207c06f89c7160a278c0c28dbf1fae12dc82e85270a5a1dcc03582ad1f7231c2086cf03000501b63618fd7096a12dc31085270b9e144405640218f2e25fc496897516ee25dc5da8b81000219bc67b81e10f623a84114802113e62794825892f12be20e47eb8845096e4174293852d02ae326a010c977176a1ec419b822912ea2ddc4bf892d1d4207845c0894d060230ac81482a9147602ac519802111c6490c3278725068201b2010c97f125a25dc5c086c300423f5c05284b5096e1f54310852d0b9e0174035821d13560a7c57686ec808301044f440e99702320c00140b78b9e02b2058c977176a1ec44ba8b7712fe24b475081e1170225341548a0d141e193c3928f9f00db25a40368c210a2623a41278c92815b029410e829f05962bb437e403f807e0ed2036cdbf0d96050201fc03f1429011e0728046807f28240a780df007e27f4000879701ca25d45bb8047006625d45bb92f5141e28344bb8bb50d9625d45bb897d128e193c3928f9f0d1e27848fc8dbf1822094c7484047860e1c8c3e187c50b9e17541c2834b014a3c7c036831e807f2854023879712ea2ddc1d9814f01be00040b080ad016e00fc08640ad829e037c0238163141200041d9879702c225d45bb803f179e02b44f590d71ba902b63cb897512fa251c0568977176a36fc4bf892d12ea30945bb897d103e46f45278a71153e275c3b38e89182209a44168adf01d23e2c0978b551132189c2a0818d08da075a056cb7702a606145288a73088602c42ed85190159054e4ec8b9b139d00fe38081530696023401f416795162a340c289d282c71abc000416192ea2ddc9718a25143a1f1c3b38c0d0d5e28640588c20808f011c50a4097812e1eb2023c14f01be011a0acc79512fa25d44a38b770309011e3cb83b313fa011c4be8975128e2ddc5068155941e06144e24047808e28240008b6902a71754380865d17561f0c52483850e46081c1bf81af056a380c576835d065d044e3918306821b04040898da10219054610c822315bd053e3588000828b0cf41a5802e82833044416413b9d8a1e5a075c207062d012e40288ad050a0d6c02540758e72198c7d786e1218a03aa000c0010769001e00380748257001c1d1411b800e0e1a064c007019101060038040822f) (q (ReplayFast.packedGroup 6 0x286450d8af314450046008802280db291453480bb14b100460098011015e01b4361879512ea2854009868b00f3036c5024011822a004c39c86a900021e3433180110dc6022c092823080db02cc078879512ee004c5da80a301ee00040368013016603c4046879512ee2ed405187390cc61b84371835f1dda42347f081250d3649b4225811704061f341648077025901b60008013011a01b439c86630f1a029c6da8079231d029e00080a70025028e2a480e501de1eb2036c0b301e2004c2a480a30d1a01b207bc2f31b9502ce08a80010166004c07180f10e72198c37086e306be0a5c8468fe1167a0b2402e8a0311162812078c6a90025038e39c86a901ee0004331834b0dc60d7c8468fe1167e021418192c08167028c00940a78cc6040a051c0010f1a1ce43318617011608c414f86a9024a2cca046c6a7002501b63cb897516ee01b44bb8bb501ca004c051808d1485028e3cb897516ee25dc5da80131bea038c046c0ef207901b60788a2c805f28540368a08802700cc0098022805728245028fab140100861f38000802728340518013005600bc010800f0a92046c3cc897712ea2e045da89fd134e280c5078a010a22149c294864f081601a422c808d027d028e3578020811b0e54691407d963626ba015c013001e00ac504879900261524507804b1409018e1de8c3100f900be00082e501520084009802f00c611c2017c013014e1522015c1f30025008607e80138066004c24189fc8027004c4ff40159066056c28140138066285400989fd004219bc00a80a30056002c3cb897712ea2e045da8b77011a1d5c5018e3b0f5a1ec42938345096e3f5c395805e805700843cb897516ee015c3ab87230b72000401584271fc24d72015c0011816201401581a50a6a22b431b8b10805700046058689035a22b200ac0010042004c4fe879512ee25d45da8b7700ae043450281270d1a280c71d850f01a6005432e802f0e0200ac01481410c7243e403fc781053e3f82017c001181604bc000865d00fe1e04017828b035a186a00ac50f12e20054507811d04321cb4059411d8f8a39d410c8a0e821b000400980570f2a25d45bb80210db21c8c5068725141e1974380810386be463a051c10d0f2d017e1a2882d1fae09944a7401380be004c3ca897d187e25dc5da853713fa008433786b1021a187c5018e3b0f621eb428883450d5e344c58d84b71fae2b7c05186c511ae23dc52789d70bd2040a083c0a9014f2c6c501405f8f2a25d44fe853700be187c0098b7712fa251c61f80210d621abc50689c514020e4408389a7014e283c179811c814f1c941de80a6823b00046058537023a00bc2538409085e2b0473b872322561104692811f1085041e08380a3141d0476385813880ff00b432e870b052e43e202fca0d024e004c01089fd0d621e544bf892d12ea2ddc4be881f07660e44500807f134e047432e805f0e0204e401481410d12062c4e28a091c0e0784750813119ed050625d862d085d017e605813900bd01fe0008127002600844fe82e5023a1974380813900be00a403f8cc117963f8414f90f8823b1e544ba8b77072225dc5da8a091c76047209cc001005a197414b90f9025f003462f8638824f1abc010411d9e86421c5648151141d004e3ca80210026043408dc0010b7222b401681ad18160ad47f08b3f0a661032086cbdd0766037e50480c1813e100a009c68d141a00844fe80df01820ecc33786b1134e2804504879512ea2ddc1c8897d103e3d0c8438ac9107221e444b89c5002631e40dd810d068a3212086c09f033a075a06fc00105ca157c23840c1800210ac4de834b022a1032010c0331416285450680210c8e1e544bb897d12ea24dc5da894716ee04e455389fd140a005471d893c804300cc010802393fa120c4ff4021941628545068021018227f4501861f0f2a25dc7d0812719ee38244ba897d187e008c08389a70212191c5008417196a27140c78f9b01be3b92084c001100a382417181ec817b027c3d880bd1e81041e000880505ca07b2011c00105f2382440285610a160404321810507b207b2010c3b314162854506879712ea2ddc4be894712ee2ed449b80c10c8e04e40108022820b1bac704912b0ee1037e5ba88f48047027c3ca897f125a25d45bb897d128e25dc5da8b81144a286c5108a2320d21eb48438c851a92008c0f08838818300cc50a80c10d1a037c4fe40ed92760002074c0010b6a402206fca0d024e282a060c0c10065031e4bb897516ee25f44a38a0b141a2ed46228020818327f450a80c1141500860108a0881831e544bb8bb5188a25d45bb897d128e28240108a0c816b210431140ab813e2a742018a88813f0a94000409786b63722046c3931f45021e2bf803080db28140558a02809f0814225403f8ace2f8200ac5ef07261f1a000c015000100d671d812280432ed471d8f4301ad00061da80331e4a0ed4027802101da013c036802113c21524000814f006a002c5018ccd134d00d65068549001600fc043879912ee25f44ba897f12d2251c6128291140a280c50080351389021e0b287f10a1615ec6c48aaf174a18043d290cb23c100fe0078a0e8003013c30f806d0042003c2a480010d5e053c5078087141a193c3cc897d12ea207c61f8947184a281428b8b6125ae179c4d38a01138a110c01f4087809e) (ReplayFast.packedGroup 6 0x41c00393110226035200ac0190d3a009400680190d62008405480170052187c346879312ea2ddc02b89ff00e2283c00a8f9f141901c660d8000809f29c4027850f158900563c9897712fa251c5da8975071e013c49082dd0029013e5bb8a7114c22a7c2878bd112be1bd43da4015871e0e343c989771302208c4be8947176a25d4027904b002a291c4cb8a731a4a0ef4421404f948a29644aa91f31839005e006802500321ac40108abb0f2a25d45bb8029002e1f143918cd90cba081c22540178c3e2aec3ca897516ee25f44a38537001a0e145068017141e4bd44ff8a01077a04cc22e401780020a6405280168053008400c86b115761e544c0882312ea2ddc4bb8bb501ca00a45eb87c50e46013c92187f526a62cb481c895f141d013e380865d006900a655d879512fe24b44ba8b7712ee2ed44ff838d071e412c5048cf71d42321441c8229076e0bb4416401581a6005404940258d5e00660198a1500020094010801915761e544ba8b7712fa251c4bb8bb5005202a4006804f190a33dc1e783370dd608a403886630e720dfc5ea838523d23e4c03a8b1b14b101d63c6811880e302a40388b1b14bd01c601080a9163628c4036ca6114fa01da012c001004200640368abb0f2a25dc5da8029001a020c2b88001053222b41e783610e4208d4102802510d6043c1228405058101b600c806d142a1a9c0108abb0f2a25dc4be897519ee251c5bb8a0b00422aec642822913fe29f41a880d71419013e010800115761e5c4bb8bb5001a2ee41e78337014a013c3d1402980520084072800d0f2625dc5da80710f5a0f3c375807480e300640218029942a00640388029020d01de1a880d68053008455d80a9001a1e544bb897512fe2ed45bb8c25125a00a40ef80d504ae1f045048a050f5a282c0a585171a0e0c32014c0010106460c21483cf200604ac933802902221f540d840718042006402dcabb00d62c8200cc033003201c4000800d053224fc0834019800201c417480a9001a0a6400c8bb916360cdc7868a6880330064038807700420394054800d081e05ac58d86eb00ea016a03bc00105d2003414c8d1b1e19006603880a916360062038c03300db008450a816b00d7003400f804180020294020401f80021e4c4ba8b77001a029414c8d1b0f460f445ea838517b20ebc3e2821d02861c8c00f405b8f2625dc4ba8b7712fa251c5da8a3114be291452e818314c2341c7aa8a7f165a41a449e884101f1007e36f829f0dae007c0f34041841a1f5433590030e0a0e7a00cc001004200645014021800200340ae803300020104172800d06b24ccc1d980a900421a74035805b02ca201421a83df073604840598a1480b71e4c4bb8bdd00b501ae0008041001a0d6414c817905ca300c162833500ee109434e802d058605fc99980a906361e04203843900ae008c22b83f1007a090c058800d00ae008c33783b30f2625f44ba894716ee01ac5dc8a15013e25fc496897516ee25f44a38977176a2e04006830102ce07847508421040101ae1d9800d060227345348a61030a298c011805680cf2e045da80bc808300cc000800d02ba4ccc1ac80a9004201044498a03163601aa020c79312ee2f745da8b8107660f3c020805b963601c45344041800200341ac80a500462b4c02d8385016e46d2011c00106b20a640664011883a0002006c011001a008c55d400d8022008c70580330082280c00680a916361522020c0010082003400882cd0d5e11c40468090808300cc006879312ee2ed406483ce80471ac4019800d0027003c0b5400d8022003400986a91575004e006869d0002004c00880411c160f9c03380e102ca201450a803301520b3401180a280cf2854019800d00260ecc50480670f2600bc01940678d3a0ecc3c98977015e2ed407183ce803f096c00040138002004416680411c1628541f3801f0066004c40281650aca0272009c00d0d3a00040088041141200cc705800d059a01ec0548a150f1a0ecc3c98977002602bc5da85cf079e1ce403f806680831aa40064023801a1a2c011879312ee25d45da8e3b00062964522804100d901c6001805f81822972006c00d04da00ca01ac6e10dc60a5c16580712331003601980010022017c0068035014e382c50a80a907ce0384059c79312ea309458d8a6114b2414c52240a7800200d402f880500220b347058a1502ca028e03580a311dd020617e8080806b003435880a7142a283450586bd02761e4c4bb897d12ea2ed44a38b7700690036000805f100a0044166800d1c1628541f3856502ca007c04ec0d1013a048413f83e501470f8c19b8b3d070a0a0200ec9df05c22702006c05f00220b3435880a7142a003435e80230f2625dc4be8975176a251c5bb8e3b141a048c505400d8002028c14380ed01d200740e5800d0b6a237a051c0010eca030c051814707622cf4284875a814f1ac402f8109081d028e00084470185017e05380a30cde0044705879312ee2ed4504897f125a285405483b313fa25d45bb8f431c7628341c8908718e20bb402f40a3814627f2057cbdd0181017e4bb897516ee2ed471d8f430026177c3d6805f0f61029e4fe86b101471e4c0638a1480cf08740888dfc802725d45bb8066802300cc009869d0021024e2878092811b0004172857108e1022e1c28e628023207400883ce8047))) (q (q (ReplayFast.packedGroup 6 0x260c25b80a88033006400eca15141a003405c80028033280c001801d0236006200ec00d0126004a00cc795001a0ecc5ee802301be2852009c0570049002e1c6826e800b112c03f8083014a222422540038066004c001801d1c1200d2001c0030d86007400580051405002e03582268007007400c800d0106000c00586c30d16001c113920900f225d200cc00d0032007a00ec79312ee2ed41e786c3003a1e4c4ba8b7714060014033401d82d6003400180070cc61ce43548e0b022a081c07882f51d72038404280ea8017198c3c680d501cd000e005800f0005002e00580038006001c7058b2080370bb405a400b8d86000c003801b0042009c005801d0f2600144bb8975135e297c53089cd14b23e8404c401d800e000c53489df153a2a944e0801d14f2192c44587950c8e1064208806900c225dc4be89751f6e24dc40f8947184a19dc7dc8fa716b201645644027801a029401580290006001c062879512ee24dc4bf892d12ea30944be8947103e2ed45c0801b0042009c53489df153a2a944e08a93148629e48dc888b2096191c19485dd032a449420880451f7500a600680070036008400183b300f6012c05680811c1600bc3ca402180361b0c0018007004203143ca897712fa25d44a38b77005233dc6428229000a28c4534806d14bd00a600680a5005200ae225807f040a02f2014c0210006001c062879512ee25fc4968bb50a6e006c0138a6913be2a7455289c11526290c36a864712f2055c0ca904b026e18a40f584d11da9009e001805a80431e4c006807b00061b0c00d83b30046008406c88050096001c0418977176a1eb401381010a161584895803d020a190c1ed80cf07b20142013c003008500863c9800517ba017c534401f81060d2c05280a7003e02f200dc01b0006001c09680c5001a020c67b8c850dd60cdc0778ffd10d6007e84680ae8037001c001800d1c16012c03d80830036015c4c2801f225600f467b86eb05ea027c07b809d01c2423404b86e509c20f3200fc07b01920e6c01c401b8006001c0068e0b0f2a2f741d98301004633dc64286eb003e02ac37b80a901f6006c0038e0b0f2a2f74010800d060233dc05586f7015225fc42e802701822852013c9b501ba292a010c9df0182274a00fc01f0085006e095802d097a1314803801a803f201407f4003800605aa002c511001a0c043c980491772344c4bb8351069e2e045da88ff1e821eb425b8027102e23cc4338f5307d6021a001c00f000638240388034800701c401080030d8607340068029003e001c3c9897712fa251c47f8bb5170225d400683010056002c7a087b100de01f4825834f0a4e1eb403084b70c1a3f5c0138817000a233479688f310ce00c426d804c800714dc3618071004207340038041241225dc4be8b81176a23fc4a380290a221ec43d68229000601247a081d12096018425b8fd7069a20c40f58f2d0ce210440bb88d909aa1a4c5064029800e26bc5188a6914be00a4530404d89220132020c00d00e2007e020801f142901c60b5802114060ecc3c9897516ee019c024c79312ee2ed402487ac80cf003403d80a5015a02442e7808a80970e6410580d28093144400683010f262ee46898977045212dc03340218042103a01ac007014233da010ce09001e0082014c2df019500867048007004200a402480a080571e4c4be8975128e2ddc612804a8053001c01480a08043008470486c3039a1e544be8975128e2ddc6128035009201bc025802b142901be53880db1549012e003800d0602290c4d58a39146628ec52d906900dd0126704800d0166035c06680e100ae039201ace09004200a4506800d1c121e544bf892d10ba25f44a380b30a46073400389ff00562a744e086f90dee191c642835100b220c44248035115a2a4a01ac8f702ae2fbc03988ab0c52060404a402b8196282a014c00d0166020c03d807101ae02ec07080ef01da108c24c82551d72262c07140219c12006600680b30289001e0198007001a00ac014802100321ac455d80490a9100ae00c869d00320084003800f0d622aec01a87970a92283c0158a7100962a2a015c0190d5e1ac40108007157600d43cb8975184a00ac2a4400187fe000207bc477000103c61b9800081df0f5400040ed87ae0002074c1ab0001039e247800081cb0af400040e3829a0002070c23d0001015602a800081af068400040d5827a0002069c2db0001034614d80008037006c00040cd91060002064c22d0001031e0ec800081872ebc000409fa5820002039c09f00e502f63d1800081770dac000405180a2000205bc189000102ce628800081630c8400040af83860002054c09f224d029e801800081474014000409d92660002049cd9900010216042800081232b4c000408d85920002041c299000101fe1b0800080f70d640004077835a000203ac1a7000101c61718000806b00040038549001a006414c82e7020d00a600080e70fde0a6404188ad0e420c8411a8b1d0fa22f2200cc0330026001a00bc05700e1001e01980071429005600080e5053219740528c09006a043c18486dd0439001e00c869d002a003400c86b10042001c55d879512ea2ddc083801700ae009413a92f4804b000414c865d0136062424740178002020c8c188ad085a2cd2003c001002a0064358802101ca2aec3ca897516ee) (ReplayFast.packedGroup 4 0x2c46c081290fba00ec13f8435017e18cc0328c0b2251002600287f1001e00341ce80d30186152400180070016042c09a8d931816002407a805504c6084404f80b0801701ec04183e1086a0a146d28129011a0214701400580660014001800b000e0282005c00d000e024c705400580061a7400c8011000a004c50a879512ee148c4ba8c2516ee2ed44ff804f141e1e544ba8b77001625dc5da904b12fa251c3278f9f154e0e3c00a4013800a000c00b800c800b004400c8795000600140098a14802b20e41ca8cf680271e544ba8b7712ee2ed44ff904b141e002c506897516ee25f44a3803f12ed00164bb8bb51702001c0068083000a1ec419b83fd01d10016380865d1812029400280150612087425e80a68023004400c879512fe24b442e897d128e25dc5da8003000e003450186b1025a007445686af0036004a00ec02d00ee028a00dc9ff14122834003879512fe2604411892d12ea2ddc4bb8bb5134e24bc0ab85030035004e55289c113be2aac5498a4314ae2c9c03140118006003435880131406000c38086b100321e544ba8b77000e0034096809b016e004400e8a148023156400880c6803b00340238a088023004403b88ac8033007400c800d0766000c00f8023002d007e3ca8977176a2e0400683010a221ec458d8cf703a2)) (q (ReplayFast.packedGroup 2 0x20c3cc89771702346c074805d1e82280a000c00b0012000c3588001000e02840794001801a000c0028007025a00742a4808301d202bc0428075001e00040478052801f1524041832d065e0844029803701e9002e007800480130034002839d01a6030c03d8003000e020c00781f30fe2002404480d1011a) (ReplayFast.packedGroup 0 0x3b500660024003800d000a028400085490006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h56 h58 h59 h61 h64 h91 h105 h110 h116 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u120 := (R (R (R Z4073 u27 27) u56 56) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z3308 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1035,(R (R Z4065 u27 27) u91 91),Z1035,Z1035⟩,(R u65 Z1679 65),Z2416⟩,⟨⟨Z460,Z3508,Z460,Z460⟩,⟨Z1200,Z4135,Z1200,Z1200⟩,(R u116 Z1841 116),Z2577⟩,⟨⟨(R u6 Z641 6),Z3703,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1428,(R u120 Z2040 120),(R u120 Z2780 120)⟩,⟨⟨(R u65 Z830 65),Z3864,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1532,Z2271,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3337,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1071 6),Z4082,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1722,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3553,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u121 Z1261 121),Z4155,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1892,(R u116 Z2676 116)⟩,⟨⟨(R u7 Z688 7),Z3754,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1457,Z2086,Z2804⟩,⟨⟨Z873,Z3886,Z873,Z873⟩,Z1570,(R (R Z2328 u105 105) u125 125),(R u116 Z3087 116)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3388,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1105,Z4100,Z1105,Z1105⟩,Z1752,Z2479⟩,⟨⟨Z554,Z3615,Z554,Z554⟩,Z1309,(R u70 Z1944 70),(R u116 Z2697 116)⟩,⟨⟨(R u71 Z727 71),Z3784,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,(R (R Z2195 u44 44) u59 59),(R u120 Z2837 120)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4031,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R Z1610 u64 64),(R u110 Z2374 110),Z3231⟩⟩,⟨⟨⟨Z425,Z3441,Z425,Z425⟩,⟨(R u71 Z1150 71),Z4117,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1795 u67 67),(R u121 Z2523 121)⟩,⟨⟨Z609,Z3654,Z609,Z609⟩,Z1395,(R u71 Z1988 71),(R Z2747 u125 125)⟩,⟨⟨Z777,Z3824,Z777,Z777⟩,Z1512,Z2254,(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨(R u116 Z987 116),(R (R Z4048 u27 27) u91 91),(R u116 Z987 116),(R u116 Z987 116)⟩,Z1637,Z2392,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3317,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1043,(R (R Z4069 u27 27) u91 91),Z1043,Z1043⟩,Z1693,Z2421⟩,⟨⟨(R Z469 u66 66),Z3515,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R Z1210 u72 72),Z4140,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1860,(R Z2592 u122 122)⟩,⟨⟨(R Z656 u46 46),Z3712,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1434,(R u120 Z2051 120),Z2784⟩,⟨⟨Z840,Z3874,Z840,Z840⟩,Z1537,Z2275,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3352,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1077 6),Z4087,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1730,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z527,Z3566,Z527,Z527⟩,⟨Z1275,Z4160,Z1275,Z1275⟩,(R Z1902 u69 69),(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨(R u7 Z697 7),Z3759,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1466,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2819⟩,⟨⟨Z882,Z4018,Z882,Z882⟩,(R Z1582 u91 91),(R u110 Z2359 110),(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3415,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1118 7),Z4104,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1768 u3 3),(R u57 Z2493 57)⟩,⟨⟨Z574,Z3623,Z574,Z574⟩,(R Z1320 u122 122),(R u110 (R u70 Z1951 70) 110),Z2712⟩,⟨⟨Z735,Z3791,Z735,Z735⟩,Z1492,Z2206,(R u120 Z2841 120)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4035,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1615,(R u110 Z2379 110),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z434,Z3456,Z434,Z434⟩,⟨(R u71 Z1156 71),Z4122,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1799,(R u121 Z2531 121)⟩,⟨⟨Z616,Z3661,Z616,Z616⟩,Z1415,(R u71 Z1997 71),(R Z2752 u125 125)⟩,⟨⟨(R Z787 u72 72),Z3835,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1517,Z2258,(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨(R u116 Z995 116),Z4052,(R u116 Z995 116),(R u116 Z995 116)⟩,(R u1 Z1644 1),Z2396,(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3321,Z141,Z141⟩,⟨(R Z1053 u69 69),(R (R Z4074 u27 27) u91 91),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1701,Z2427⟩,⟨⟨Z478,Z3524,Z478,Z478⟩,⟨(R u57 Z1226 57),Z4145,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1875 u5 5),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3718,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1445,(R u57 Z2070 57),Z2788⟩,⟨⟨Z854,Z3878,Z854,Z854⟩,Z1549,(R (R Z2299 u46 46) u61 61),Z3052⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3375,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1091 70),Z4091,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1742 u66 66),Z2466⟩,⟨⟨Z533,Z3589,Z533,Z533⟩,⟨(R Z1292 u58 58),Z4167,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1915 6),(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨(R u7 Z704 7),Z3769,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),(R u110 Z2156 110),Z2824⟩,⟨⟨(R Z894 u66 66),Z4022,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1586 u91 91),(R u110 Z2363 110),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3424,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1126 7),Z4108,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1774,(R u57 Z2502 57)⟩,⟨⟨Z578,Z3635,Z578,Z578⟩,Z1387,(R u7 Z1967 7),(R Z2724 u61 61)⟩,⟨⟨Z751,Z3806,Z751,Z751⟩,Z1497,(R Z2218 u105 105),Z2846⟩,⟨⟨Z963,Z4039,Z963,Z963⟩,Z1620,Z2383,Z3255⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3473,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1168,Z4126,Z1168,Z1168⟩,(R (R Z1823 u44 44) u52 52),Z2547⟩,⟨⟨Z625,Z3668,Z625,Z625⟩,Z1419,(R u71 Z2003 71),Z2760⟩,⟨⟨(R u1 Z798 1),Z3841,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1522,Z2262,(R u120 Z2909 120)⟩,⟨⟨Z1013,Z4056,Z1013,Z1013⟩,(R u1 Z1653 1),Z2404,(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3328,Z187,Z187⟩,⟨(R u6 Z1060 6),Z4078,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1710,Z2432⟩,⟨⟨Z501,Z3546,Z501,Z501⟩,⟨(R u121 Z1249 121),Z4150,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1884,(R u116 Z2630 116)⟩,⟨⟨(R u70 Z676 70),Z3733,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1453 u61 61),(R u57 Z2078 57),(R u120 Z2793 120)⟩,⟨⟨Z863,Z3882,Z863,Z863⟩,Z1562,(R u110 Z2304 110),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3382,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1099 70),Z4095,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,(R u110 Z2473 110)⟩,⟨⟨(R Z550 u44 44),Z3602,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1298,(R u70 Z1935 70),(R u120 (R u116 Z2690 116) 120)⟩,⟨⟨(R u71 Z720 71),Z3778,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,Z2181,(R u120 Z2833 120)⟩,⟨⟨Z898,Z4026,Z898,Z898⟩,Z1593,(R u110 Z2368 110),(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3433,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1139 71),Z4113,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,Z2511⟩,⟨⟨Z596,Z3645,Z596,Z596⟩,Z1391,(R u7 Z1974 7),Z2738⟩,⟨⟨(R Z760 u8 8),Z3816,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1508,Z2250,Z2858⟩,⟨⟨(R Z976 u52 52),Z4043,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1630,Z2387,(R Z3259 u125 125)⟩⟩,⟨⟨⟨Z451,Z3489,Z451,Z451⟩,⟨Z1191,Z4131,Z1191,Z1191⟩,Z1829,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z631 u69 69),Z3691,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1423 u91 91),Z2016,Z2771⟩,⟨⟨(R u1 Z811 1),Z3860,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1528,Z2266,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z1027 u5 5),Z4061,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1661,Z2412,(R u120 Z3304 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3309,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1037,(R (R Z4066 u27 27) u91 91),Z1037,Z1037⟩,(R u65 Z1682 65),Z2418⟩,⟨⟨Z463,Z3509,Z463,Z463⟩,⟨(R u120 Z1202 120),Z4137,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1847,(R u116 Z2579 116)⟩,⟨⟨(R u6 Z644 6),Z3707,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1429,(R u120 Z2043 120),(R u120 Z2781 120)⟩,⟨⟨(R u65 Z832 65),Z3866,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1533,Z2272,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3339,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1073 6),Z4083,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1724,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3555,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R Z1263 u91 91),Z4156,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1895,(R u116 Z2677 116)⟩,⟨⟨(R u7 Z691 7),Z3756,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1459,Z2117,Z2806⟩,⟨⟨Z876,Z4015,Z876,Z876⟩,Z1575,(R u110 Z2356 110),(R u116 Z3096 116)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3390,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1110,Z4101,Z1110,Z1110⟩,Z1754,Z2486⟩,⟨⟨Z556,Z3616,Z556,Z556⟩,(R Z1317 u122 122),(R u110 (R u70 Z1946 70) 110),Z2700⟩,⟨⟨(R u71 Z729 71),Z3786,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1488,(R Z2196 u59 59),(R u120 Z2838 120)⟩,⟨⟨Z937,Z4032,Z937,Z937⟩,(R Z1612 u64 64),(R u110 Z2376 110),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z428,Z3443,Z428,Z428⟩,⟨(R u71 Z1152 71),Z4118,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1796 u67 67),(R u121 Z2525 121)⟩,⟨⟨Z610,Z3656,Z610,Z610⟩,Z1412,(R u71 Z1991 71),(R Z2748 u125 125)⟩,⟨⟨Z781,Z3825,Z781,Z781⟩,Z1513,Z2255,(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨(R u116 Z990 116),Z4049,(R u116 Z990 116),(R u116 Z990 116)⟩,Z1638,Z2393,(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1045,(R (R Z4070 u27 27) u91 91),Z1045,Z1045⟩,Z1695,Z2422⟩,⟨⟨(R Z472 u66 66),Z3517,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1216,Z4141,Z1216,Z1216⟩,Z1866,Z2594⟩,⟨⟨(R u70 Z661 70),Z3713,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1439,(R u120 Z2054 120),Z2785⟩,⟨⟨Z845,Z3875,Z845,Z845⟩,Z1538,Z2276,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3353,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1079,Z4088,Z1079,Z1079⟩,Z1733,(R u110 Z2463 110)⟩,⟨⟨Z528,Z3568,Z528,Z528⟩,⟨Z1277,Z4161,Z1277,Z1277⟩,Z1905,(R u116 Z2681 116)⟩,⟨⟨(R u7 Z700 7),Z3760,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1468,(R (R Z2141 u44 44) u58 58),Z2820⟩,⟨⟨Z886,Z4019,Z886,Z886⟩,(R Z1583 u91 91),(R u110 Z2360 110),Z3158⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3417,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1120 7),Z4105,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1769 u3 3),(R u57 Z2496 57)⟩,⟨⟨Z575,Z3629,Z575,Z575⟩,(R Z1321 u122 122),Z1958,Z2713⟩,⟨⟨Z739,Z3801,Z739,Z739⟩,Z1493,Z2214,Z2843⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4036,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1617,(R u110 Z2380 110),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z437,Z3469,Z437,Z437⟩,⟨Z1158,Z4123,Z1158,Z1158⟩,Z1800,(R u121 Z2532 121)⟩,⟨⟨Z618,Z3663,Z618,Z618⟩,Z1416,(R u71 Z1999 71),Z2753⟩,⟨⟨(R Z789 u72 72),Z3837,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1518,Z2259,(R u120 (R u116 Z2902 116) 120)⟩,⟨⟨(R u116 Z997 116),Z4053,(R u116 Z997 116),(R u116 Z997 116)⟩,(R u1 Z1647 1),Z2398,Z3296⟩⟩⟩,⟨⟨⟨⟨Z161,Z3323,Z161,Z161⟩,⟨(R Z1055 u69 69),(R (R Z4075 u27 27) u91 91),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1704,Z2429⟩,⟨⟨Z481,Z3531,Z481,Z481⟩,⟨(R u57 Z1234 57),Z4146,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1876 u5 5),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3719,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1450 u61 61),(R u57 Z2072 57),(R u120 Z2790 120)⟩,⟨⟨Z856,Z3879,Z856,Z856⟩,Z1550,(R (R Z2300 u46 46) u61 61),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3376,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1093 70),Z4092,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1743 u66 66),Z2470⟩,⟨⟨Z535,Z3591,Z535,Z535⟩,(R Z1293 u58 58),(R u6 Z1918 6),(R u116 Z2687 116)⟩,⟨⟨(R u7 Z706 7),Z3773,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1479 u125 125),(R u110 Z2161 110),(R Z2829 u56 56)⟩,⟨⟨(R Z895 u66 66),Z4023,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1587,(R u110 Z2365 110),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3425,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),Z4110,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1777,(R u57 Z2503 57)⟩,⟨⟨Z579,Z3641,Z579,Z579⟩,Z1388,(R u7 Z1968 7),(R Z2725 u61 61)⟩,⟨⟨Z752,Z3810,Z752,Z752⟩,Z1499,(R Z2219 u105 105),Z2847⟩,⟨⟨Z972,Z4040,Z972,Z972⟩,Z1621,Z2384,Z3256⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3477,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨Z1174,Z4127,Z1174,Z1174⟩,(R (R Z1824 u44 44) u52 52),Z2560⟩,⟨⟨(R Z627 u69 69),Z3670,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1420,(R u71 Z2004 71),Z2761⟩,⟨⟨(R u1 Z802 1),Z3854,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1523,Z2263,(R u57 Z2926 57)⟩,⟨⟨Z1019,Z4057,Z1019,Z1019⟩,(R u1 Z1655 1),Z2409,Z3300⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3331,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1063 6),Z4079,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1715 u2 2),Z2433⟩,⟨⟨Z504,Z3547,Z504,Z504⟩,⟨(R u121 Z1251 121),Z4151,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1886,Z2646⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3735,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R Z1454 u61 61),(R u57 Z2080 57),(R u120 Z2794 120)⟩,⟨⟨(R Z866 u2 2),Z3883,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1563,(R u110 Z2306 110),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3384,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1100 70),Z4096,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1748,(R u110 Z2474 110)⟩,⟨⟨(R Z551 u44 44),Z3610,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1300,(R u70 Z1938 70),(R u120 (R u116 Z2691 116) 120)⟩,⟨⟨(R u71 Z721 71),Z3780,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1483,(R (R Z2191 u44 44) u59 59),(R u120 Z2834 120)⟩,⟨⟨Z902,Z4027,Z902,Z902⟩,Z1595,(R u110 Z2369 110),(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3434,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1142 71),Z4114,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1786,(R u121 Z2516 121)⟩,⟨⟨Z599,Z3651,Z599,Z599⟩,Z1392,(R u7 Z1976 7),Z2739⟩,⟨⟨(R Z761 u8 8),Z3817,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1509,Z2251,(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨(R Z977 u52 52),Z4045,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1634,Z2388,(R Z3260 u125 125)⟩⟩,⟨⟨⟨Z453,Z3500,Z453,Z453⟩,⟨(R u120 Z1193 120),Z4132,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u116 Z1833 116),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z633,Z3692,Z633,Z633⟩,(R Z1424 u91 91),Z2022,(R Z2776 u56 56)⟩,⟨⟨Z814,Z3861,Z814,Z814⟩,Z1529,Z2267,(R u121 Z2936 121)⟩,⟨⟨(R Z1028 u5 5),Z4062,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1670 65),Z2413,(R u120 Z3305 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z3310 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1039,(R (R Z4067 u27 27) u91 91),Z1039,Z1039⟩,(R u65 Z1685 65),Z2419⟩,⟨⟨Z466,Z3510,Z466,Z466⟩,⟨(R u120 Z1204 120),Z4138,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1852,(R u116 Z2580 116)⟩,⟨⟨(R u6 Z647 6),Z3708,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1430,(R u120 Z2045 120),(R u120 Z2782 120)⟩,⟨⟨(R u65 Z835 65),Z3868,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1534,Z2273,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3341,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1074 6),Z4084,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3563,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1269,Z4157,Z1269,Z1269⟩,(R Z1900 u69 69),(R u120 (R u116 Z2678 116) 120)⟩,⟨⟨(R u7 Z694 7),Z3757,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1460,Z2126,Z2817⟩,⟨⟨Z878,Z4016,Z878,Z878⟩,Z1576,(R u110 Z2357 110),Z3097⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3412,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1113 7),Z4102,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1760,Z2488⟩,⟨⟨Z559,Z3619,Z559,Z559⟩,(R Z1318 u122 122),(R u110 (R u70 Z1949 70) 110),Z2703⟩,⟨⟨(R u71 Z730 71),Z3787,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1490,Z2201,(R u120 Z2839 120)⟩,⟨⟨(R (R Z945 u67 67) u91 91),(R (R Z4033 u27 27) u91 91),(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1613 u64 64),(R u110 Z2377 110),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z431,Z3445,Z431,Z431⟩,⟨(R u71 Z1153 71),Z4120,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1797 u67 67),(R u121 Z2528 121)⟩,⟨⟨Z612,Z3658,Z612,Z612⟩,Z1413,(R u71 Z1993 71),(R Z2750 u125 125)⟩,⟨⟨Z784,Z3830,Z784,Z784⟩,Z1514,Z2256,(R u120 (R u116 Z2896 116) 120)⟩,⟨⟨(R u116 Z992 116),Z4050,(R u116 Z992 116),(R u116 Z992 116)⟩,Z1639,Z2394,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3319,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1048,(R (R Z4071 u27 27) u91 91),Z1048,Z1048⟩,Z1696,Z2424⟩,⟨⟨(R Z473 u66 66),Z3519,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u57 Z1223 57),Z4142,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1869,Z2606⟩,⟨⟨(R u70 Z664 70),Z3715,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1440,(R Z2059 u72 72),Z2786⟩,⟨⟨Z847,Z3876,Z847,Z847⟩,Z1543,Z2289,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3372,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),Z4089,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1736,(R u110 Z2464 110)⟩,⟨⟨Z530,Z3569,Z530,Z530⟩,⟨Z1286,Z4165,Z1286,Z1286⟩,(R u6 Z1909 6),(R u120 (R u116 Z2684 116) 120)⟩,⟨⟨(R u7 Z701 7),Z3762,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1476 u125 125),(R (R (R Z2143 u44 44) u46 46) u58 58),Z2821⟩,⟨⟨Z889,Z4020,Z889,Z889⟩,Z1584,(R u110 Z2361 110),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3418,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1122 7),Z4106,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1772 u3 3),(R u57 Z2497 57)⟩,⟨⟨Z576,Z3632,Z576,Z576⟩,Z1375,(R u7 Z1962 7),(R Z2721 u61 61)⟩,⟨⟨Z746,Z3803,Z746,Z746⟩,Z1494,Z2216,Z2844⟩,⟨⟨Z951,Z4037,Z951,Z951⟩,Z1618,(R u110 Z2381 110),Z3244⟩⟩,⟨⟨⟨Z440,Z3470,Z440,Z440⟩,⟨Z1163,Z4124,Z1163,Z1163⟩,Z1806,Z2537⟩,⟨⟨Z619,Z3665,Z619,Z619⟩,Z1417,(R u71 Z2000 71),Z2758⟩,⟨⟨(R Z791 u72 72),Z3839,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1519,Z2260,(R u120 (R u116 Z2903 116) 120)⟩,⟨⟨Z998,Z4054,Z998,Z998⟩,(R u1 Z1649 1),Z2399,Z3297⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3325,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z1056 u69 69),(R (R Z4076 u27 27) u91 91),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1705,Z2430⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3534,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u57 Z1235 57),Z4147,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1881,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3721,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1451 u61 61),(R u57 Z2074 57),(R u120 Z2791 120)⟩,⟨⟨Z858,Z3880,Z858,Z858⟩,(R Z1555 u27 27),(R (R Z2301 u46 46) u61 61),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3378,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z1095 70),Z4093,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1744 u66 66),Z2471⟩,⟨⟨Z538,Z3593,Z538,Z538⟩,(R Z1294 u58 58),(R u6 Z1921 6),(R u116 Z2688 116)⟩,⟨⟨(R u71 Z714 71),Z3775,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1480 u125 125),(R (R Z2167 u105 105) u122 122),(R Z2830 u56 56)⟩,⟨⟨(R Z896 u66 66),Z4024,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1588,(R u110 Z2366 110),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3427,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4111,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1780,(R u57 Z2505 57)⟩,⟨⟨Z580,Z3642,Z580,Z580⟩,Z1389,(R u7 Z1971 7),(R Z2726 u61 61)⟩,⟨⟨Z755,Z3811,Z755,Z755⟩,Z1500,(R Z2220 u105 105),Z2849⟩,⟨⟨(R Z973 u52 52),Z4041,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1622,Z2385,Z3257⟩⟩,⟨⟨⟨Z448,Z3483,Z448,Z448⟩,⟨(R (R Z1186 u8 8) u56 56),Z4129,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z628 u69 69),Z3689,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1421,Z2005,Z2762⟩,⟨⟨(R u1 Z804 1),Z3858,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1525,Z2264,(R u57 Z2927 57)⟩,⟨⟨Z1022,Z4058,Z1022,Z1022⟩,(R u1 Z1656 1),Z2410,(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3333,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1067 6),Z4080,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1716 u2 2),Z2434⟩,⟨⟨Z507,Z3548,Z507,Z507⟩,⟨(R u121 Z1252 121),Z4152,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1889,(R u120 (R u116 Z2674 116) 120)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3737,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1455,(R u57 Z2081 57),Z2796⟩,⟨⟨(R Z870 u2 2),Z3884,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1564,(R u110 Z2311 110),(R u116 Z3083 116)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3385,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z1102 70),Z4097,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1749,(R u110 Z2476 110)⟩,⟨⟨(R Z552 u44 44),Z3611,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1303,(R u110 (R u70 Z1940 70) 110),(R u120 (R u116 Z2692 116) 120)⟩,⟨⟨(R u71 Z723 71),Z3782,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1485,(R (R Z2193 u44 44) u59 59),(R u120 Z2835 120)⟩,⟨⟨Z905,Z4029,Z905,Z905⟩,Z1599,(R u110 Z2371 110),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z421,Z3437,Z421,Z421⟩,⟨(R u71 Z1144 71),Z4115,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1789,(R u121 Z2519 121)⟩,⟨⟨(R Z601 u5 5),Z3652,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1393,(R u7 Z1977 7),Z2742⟩,⟨⟨Z771,Z3818,Z771,Z771⟩,Z1510,Z2252,(R u120 Z2889 120)⟩,⟨⟨(R u116 Z981 116),Z4046,(R u116 Z981 116),(R u116 Z981 116)⟩,Z1635,Z2389,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z457,Z3501,Z457,Z457⟩,⟨(R u120 Z1196 120),Z4133,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u116 Z1837 116),(R u116 Z2570 116)⟩,⟨⟨(R u6 Z635 6),Z3696,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1425 u91 91),(R (R Z2034 u8 8) u56 56),(R Z2777 u56 56)⟩,⟨⟨(R u65 Z824 65),Z3862,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1530,Z2268,(R u121 Z2938 121)⟩,⟨⟨Z1032,(R (R Z4063 u27 27) u91 91),Z1032,Z1032⟩,(R u65 Z1673 65),Z2414,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3313,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1041,(R (R Z4068 u27 27) u91 91),Z1041,Z1041⟩,(R Z1687 u105 105),Z2420⟩,⟨⟨(R Z468 u66 66),Z3512,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u120 Z1207 120),Z4139,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1858,(R u116 Z2583 116)⟩,⟨⟨(R u6 Z650 6),Z3710,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1431,(R u120 Z2049 120),(R u120 Z2783 120)⟩,⟨⟨(R u65 Z837 65),Z3873,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1536,Z2274,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3351,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z1076 6),Z4085,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1727,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3564,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1274,Z4159,Z1274,Z1274⟩,(R Z1901 u69 69),(R u120 (R u116 Z2679 116) 120)⟩,⟨⟨(R u7 Z695 7),Z3758,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1465,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2818⟩,⟨⟨Z880,(R (R Z4017 u27 27) u91 91),Z880,Z880⟩,(R Z1581 u91 91),(R u110 Z2358 110),(R u116 Z3098 116)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3413,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1116 7),Z4103,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,(R u57 Z2490 57)⟩,⟨⟨Z569,Z3620,Z569,Z569⟩,(R Z1319 u122 122),(R u70 Z1950 70),Z2706⟩,⟨⟨(R u71 Z732 71),Z3789,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1491,Z2204,(R u120 Z2840 120)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4034,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1614,(R u110 Z2378 110),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z433,Z3446,Z433,Z433⟩,⟨(R u71 Z1155 71),Z4121,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1798 u67 67),(R u121 Z2529 121)⟩,⟨⟨Z613,Z3660,Z613,Z613⟩,Z1414,(R u71 Z1994 71),(R Z2751 u125 125)⟩,⟨⟨(R Z786 u72 72),Z3833,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1516,Z2257,(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨(R u116 Z993 116),Z4051,(R u116 Z993 116),(R u116 Z993 116)⟩,Z1640,Z2395,Z3294⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3320,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z1051 u69 69),(R (R Z4072 u27 27) u91 91),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1698,Z2425⟩,⟨⟨Z474,Z3522,Z474,Z474⟩,⟨(R u57 Z1225 57),Z4144,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1874 u5 5),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3716,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1442,(R u57 Z2067 57),Z2787⟩,⟨⟨Z849,Z3877,Z849,Z849⟩,Z1544,(R (R Z2297 u46 46) u61 61),(R Z3050 u91 91)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3373,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1089 70),Z4090,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1741 u66 66),(R u110 Z2465 110)⟩,⟨⟨Z532,Z3570,Z532,Z532⟩,⟨(R Z1291 u58 58),Z4166,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1912 6),(R u120 (R u116 Z2685 116) 120)⟩,⟨⟨(R u7 Z703 7),Z3763,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1477 u125 125),(R u110 Z2154 110),Z2823⟩,⟨⟨(R Z892 u66 66),Z4021,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1585 u91 91),(R u110 Z2362 110),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3422,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1124 7),Z4107,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1773,(R u57 Z2499 57)⟩,⟨⟨Z577,Z3633,Z577,Z577⟩,Z1386,(R u7 Z1965 7),(R Z2722 u61 61)⟩,⟨⟨Z749,Z3805,Z749,Z749⟩,Z1496,(R Z2217 u105 105),Z2845⟩,⟨⟨Z952,Z4038,Z952,Z952⟩,Z1619,Z2382,Z3247⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3472,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1164,Z4125,Z1164,Z1164⟩,(R (R Z1820 u44 44) u52 52),Z2541⟩,⟨⟨Z622,Z3666,Z622,Z622⟩,Z1418,(R u71 Z2002 71),Z2759⟩,⟨⟨(R u1 Z795 1),Z3840,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1520,Z2261,(R u120 (R u116 Z2904 116) 120)⟩,⟨⟨Z1004,Z4055,Z1004,Z1004⟩,(R u1 Z1650 1),Z2401,(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3327,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1057,Z4077,Z1057,Z1057⟩,Z1707,Z2431⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3545,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R Z1237 u27 27),Z4148,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1883,(R u116 Z2623 116)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3722,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R Z1452 u61 61),(R u57 Z2076 57),(R u120 Z2792 120)⟩,⟨⟨Z860,Z3881,Z860,Z860⟩,(R Z1559 u27 27),(R Z2302 u61 61),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3380,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1097 70),Z4094,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1745 u66 66),(R u110 Z2472 110)⟩,⟨⟨Z548,Z3598,Z548,Z548⟩,(R Z1295 u58 58),(R u6 Z1924 6),(R u116 Z2689 116)⟩,⟨⟨(R u71 Z717 71),Z3776,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,Z2170,(R Z2831 u56 56)⟩,⟨⟨(R Z897 u66 66),Z4025,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1590,(R u110 Z2367 110),(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3430,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1130 7),Z4112,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1783,(R u57 Z2506 57)⟩,⟨⟨Z590,Z3644,Z590,Z590⟩,Z1390,(R u7 Z1973 7),Z2736⟩,⟨⟨Z758,Z3813,Z758,Z758⟩,Z1502,(R Z2222 u105 105),Z2850⟩,⟨⟨(R Z975 u52 52),Z4042,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1623,Z2386,(R Z3258 u125 125)⟩⟩,⟨⟨⟨Z450,Z3488,Z450,Z450⟩,⟨(R (R Z1187 u8 8) u56 56),Z4130,(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,(R u116 Z1828 116),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z630 u69 69),Z3690,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1422 u91 91),Z2011,Z2770⟩,⟨⟨(R u1 Z806 1),Z3859,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1526,Z2265,(R u57 Z2928 57)⟩,⟨⟨(R Z1025 u5 5),Z4060,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1659 1),Z2411,Z3303⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3335,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1069 6),Z4081,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1721,Z2435⟩,⟨⟨Z513,Z3550,Z513,Z513⟩,⟨(R u121 Z1260 121),Z4153,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1890,(R u116 Z2675 116)⟩,⟨⟨Z686,Z3739,Z686,Z686⟩,Z1456,(R u57 Z2083 57),Z2797⟩,⟨⟨Z872,Z3885,Z872,Z872⟩,Z1569,Z2317,(R u116 Z3086 116)⟩⟩,⟨⟨⟨Z368,Z3386,Z368,Z368⟩,⟨(R u70 Z1103 70),Z4099,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1751,(R u110 Z2477 110)⟩,⟨⟨(R Z553 u44 44),Z3613,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1307,(R u70 Z1941 70),(R u116 Z2693 116)⟩,⟨⟨(R u71 Z726 71),Z3783,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1486,(R (R Z2194 u44 44) u59 59),(R u120 Z2836 120)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4030,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1609 u64 64),(R u110 Z2372 110),Z3211⟩⟩,⟨⟨⟨Z424,Z3439,Z424,Z424⟩,⟨(R u71 Z1148 71),Z4116,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1794 u67 67),(R u121 Z2522 121)⟩,⟨⟨(R Z602 u5 5),Z3653,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1394,(R u7 Z1978 7),Z2745⟩,⟨⟨Z775,Z3823,Z775,Z775⟩,Z1511,Z2253,(R u120 (R u116 Z2890 116) 120)⟩,⟨⟨(R u116 Z986 116),Z4047,(R u116 Z986 116),(R u116 Z986 116)⟩,Z1636,Z2390,(R Z3263 u125 125)⟩⟩,⟨⟨⟨Z459,Z3505,Z459,Z459⟩,⟨(R u120 Z1198 120),Z4134,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u116 Z1839 116),(R u116 Z2571 116)⟩,⟨⟨(R u6 Z638 6),Z3697,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1426 u91 91),(R (R Z2035 u8 8) u56 56),(R Z2779 u56 56)⟩,⟨⟨(R u65 Z828 65),Z3863,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1531,Z2270,(R u121 Z2943 121)⟩,⟨⟨Z1034,(R (R Z4064 u27 27) u91 91),Z1034,Z1034⟩,(R u65 Z1676 65),Z2415,(R u120 Z3307 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
