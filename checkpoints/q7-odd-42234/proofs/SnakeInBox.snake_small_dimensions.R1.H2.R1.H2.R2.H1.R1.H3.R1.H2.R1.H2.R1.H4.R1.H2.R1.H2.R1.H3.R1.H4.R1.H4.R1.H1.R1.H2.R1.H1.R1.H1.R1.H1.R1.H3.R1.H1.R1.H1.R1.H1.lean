import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2441008 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 17248936113) (lf 286739) (lf 286739)) (node (lf 89464347826477860678565896) (lf 3457383) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55531042021443) (lf 9298167940976811344028)) (node (node (lf 117110136283283) (lf 140754468831452) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 109962437656616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107668906183) (lf 141302345474209)) (node (node (lf 120407194820755) (lf 3244303) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996881045) (lf 138552693194836) (lf 103915996881045) (lf 103915996881045)) (lf 14027448519) (lf 128108608413863)) (node (node (lf 2885984291) (lf 3547567) (lf 2885984291) (lf 2885984291)) (lf 8389107765) (lf 1108007568621101206) (lf 1941613))) (node (node (node (lf 368669) (lf 1153051262549885104) (lf 368669) (lf 368669)) (node (lf 128105521160329) (lf 3359091) (lf 128105521160329) (lf 128105521160329)) (lf 125908377215173) (lf 52232909938719)) (node (node (lf 118208171548823) (lf 141304358887615) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040468655) (lf 119858847760436) (lf 16040468655) (lf 16040468655)) (lf 58829979639883) (lf 7181459491)) (node (node (lf 12684861595) (lf 3490073) (lf 12684861595) (lf 12684861595)) (node (lf 66524279021593) (lf 139652607492186) (lf 66524279021593) (lf 66524279021593)) (lf 14027448525) (lf 57731273269289)) (node (node (lf 8338730055520019054755) (lf 3539273) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022027194524) (lf 123709622493337) (lf 130307900350669))) (node (node (node (lf 1543675923) (lf 2039929) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 3375485) (lf 129204227498147) (lf 129204227498147)) (lf 12027736546106405347394) (lf 122610245099727)) (node (node (lf 88520954929301) (lf 17249067233) (lf 88520954929301) (lf 88520954929301)) (node (lf 11879686313) (lf 1917034) (lf 11879686313) (lf 11879686313)) (lf 1053962173398221003) (lf 59930162274341)) (node (node (lf 6375596059) (lf 3457321) (lf 6375596059) (lf 6375596059)) (node (lf 11584834534455804051482) (lf 136355146301546) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 102157552558725185994768402) (lf 16712016101)) (node (node (lf 125905692565667) (lf 3424597) (lf 125905692565667) (lf 125905692565667)) (lf 4228358201) (lf 1558297154224275530) (lf 69826438324303))) (node (node (node (lf 29138736029715) (lf 1153058410315186392) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094042157) (lf 1245208) (lf 4094042157) (lf 4094042157)) (lf 1646665) (lf 193520556818464)) (node (node (lf 7969822186296669536392) (lf 3449251) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661834773) (lf 117661166649416) (lf 33538661834773) (lf 33538661834773)) (lf 14832738501) (lf 1044961022799544484)) (node (node (lf 53328528793625) (lf 3227955) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844221082) (lf 990910679573102740) (lf 61030076801067)) (node (node (lf 96218610196643) (lf 3342687) (lf 96218610196643) (lf 96218610196643)) (lf 5570617411) (lf 139103322218715) (lf 140203773485287)))) (node (node (node (node (lf 1335443) (lf 17248919761) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 3391851) (lf 128104447402149) (lf 128104447402149)) (lf 55531042086981) (lf 1826911)) (node (node (lf 117110136348821) (lf 1153060608667254972) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 123156577386536) (lf 4228259887) (lf 4228259887)) (lf 128107668906181) (lf 9445746397716005126304)) (node (node (lf 981871590655615122) (lf 3178773) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846776247694688404) (lf 125358687682646) (lf 846776247694688404) (lf 846776247694688404)) (lf 14966972619) (lf 9076870068535266394310)) (node (node (lf 3422904355) (lf 3195205) (lf 3422904355) (lf 3422904355)) (lf 68723570810909) (lf 123709622509781) (lf 68726792478797))) (node (node (node (lf 1417373) (lf 203416228479026) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 3506547) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1026937276696404162) (lf 69825364418591)) (node (node (lf 117658348617879) (lf 140204310257855) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819226791) (lf 128654940913716) (lf 12819226791) (lf 12819226791)) (lf 12175328519692063703115) (lf 15369789635)) (node (node (lf 14832378013) (lf 3244315) (lf 14832378013) (lf 14832378013)) (node (lf 136901614182553) (lf 136354475212896) (lf 136901614182553) (lf 136901614182553)) (lf 15101206733) (lf 66527500509225)) (node (node (lf 29140078338083) (lf 3260747) (lf 29140078338083) (lf 29140078338083)) (lf 8523341883) (lf 136904298930377) (lf 16980484325))) (node (node (node (lf 1812127763) (lf 206716307046456) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 3473789) (lf 129205167055019) (lf 129205167055019)) (lf 118211393167559) (lf 140202699612319)) (node (node (lf 119307817394327) (lf 17249018081) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187619) (lf 109963645616186) (lf 3557187619) (lf 3557187619)) (lf 7315497035) (lf 13134568224772871192612)) (node (node (lf 10805829787) (lf 3260715) (lf 10805829787) (lf 10805829787)) (node (lf 105016045559987) (lf 139654620758136) (lf 105016045559987) (lf 105016045559987)) (lf 186922681647124) (lf 136904835899561)) (node (node (lf 125906229469349) (lf 3359063) (lf 125906229469349) (lf 125906229469349)) (lf 4094107681) (lf 12765570287405265141786) (lf 13503516619794991923246))) (node (node (node (lf 29139004497941) (lf 1153058409375531192) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315365933) (lf 117657945423896) (lf 7315365933) (lf 7315365933)) (lf 57729796874309) (lf 123710025212113)) (node (node (lf 50031738724379) (lf 3383707) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782356) (lf 126457259802696) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1695823) (lf 57731273482311)) (node (node (lf 6509830173) (lf 3424565) (lf 6509830173) (lf 6509830173)) (lf 1548349) (lf 1540282755446358038) (lf 13355938164155175485482)) (node (node (lf 95668787273890) (lf 3490145) (lf 95668787273890) (lf 95668787273890)) (lf 13356277955) (lf 121510733455517) (lf 140203773485231)))) (node (node (node (node (lf 1122313) (lf 17248886961) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 3195245) (lf 128104447402121) (lf 128104447402121)) (lf 112713432342723) (lf 53332690034719)) (node (node (lf 954862087519273109) (lf 210015244632126) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 7449468971) (lf 136350717116456) (lf 7449468971) (lf 7449468971)) (lf 8560262142083443769540) (lf 6913040483)) (node (node (lf 2214830107) (lf 3293461) (lf 2214830107) (lf 2214830107)) (node (lf 3825639449) (lf 138552827412566) (lf 3825639449) (lf 3825639449)) (lf 16040845519) (lf 9076870068535266164902)) (node (node (lf 11476967587) (lf 3211591) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 123709622509769) (lf 13429720636300764741676))) (node (node (node (lf 647199) (lf 16510632114) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 3408249) (lf 58827831877675) (lf 58827831877675)) (lf 47833655337027) (lf 123710025195727)) (node (node (lf 13745439023113) (lf 1153061708849987774) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450033) (lf 1523770) (lf 1450033) (lf 1450033)) (lf 129206375243971) (lf 15504007331)) (node (node (lf 8117414157133615939732) (lf 3457315) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136351858360472) (lf 128658162139236) (lf 136351858360472) (lf 136351858360472)) (lf 6107603027) (lf 128108608659657)) (node (node (lf 55528894308389) (lf 3178833) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 9150593986187843240136) (lf 16980484269))) (node (node (node (lf 10134659219) (lf 141303956299961) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064430763) (lf 3383707) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127007486173379) (lf 8265145767599913156766)) (node (node (lf 101715094446217) (lf 3195139) (lf 101715094446217) (lf 101715094446217)) (node (lf 11289668610479358230546) (lf 123157785346106) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 12249124497688531386436) (lf 130307497681093)) (node (node (lf 10671579287) (lf 3506479) (lf 10671579287) (lf 10671579287)) (lf 103916399648923) (lf 121510599237781) (lf 15638012073)) (node (node (lf 1026919682362613922) (lf 3490135) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1441185969645944864) (lf 122610245001371) (lf 17114718443))) (node (node (node (lf 10182836931263069331474) (lf 25502392380) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12684992683) (lf 126454038577176) (lf 12684992683) (lf 12684992683)) (lf 12101532530700077023240) (lf 141302345490641)) (node (node (lf 10404368998033204142098) (lf 3178765) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447603) (lf 139651399532616) (lf 103916265447603) (lf 103916265447603)) (lf 7449747535) (lf 13208337187768711561254)) (node (node (lf 123705863954585) (lf 3359035) (lf 123705863954585) (lf 123705863954585)) (lf 8389107771) (lf 122610110881991) (lf 131407411962027)) (node (node (lf 1384489) (lf 3391845) (lf 1384489) (lf 1384489)) (lf 15235342531) (lf 139103322218709) (lf 16040960233)))) (node (node (node (node (lf 110512261243017) (lf 1153052362330144944) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 3162479) (lf 128105521160357) (lf 128105521160357)) (lf 125907840311491) (lf 69825498701903)) (node (node (lf 1252017190694215698) (lf 1720444884026638398) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 91277957943850287122169894) (lf 102266661453876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8560262142083443769480) (lf 7181492323)) (node (node (lf 4093911069) (lf 3277079) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119897) (lf 126458467762266) (lf 66524279119897) (lf 66524279119897)) (lf 53331750395977) (lf 57731273498697)) (node (node (lf 12013854883) (lf 3408201) (lf 12013854883) (lf 12013854883)) (lf 851282596235411612) (lf 119311441666201) (lf 16980484331))) (node (node (node (lf 1695903) (lf 17114783975) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 3506553) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630687899719) (lf 140202833862871)) (node (node (lf 10330428900450345598996) (lf 17249067261) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1369121227842879528) (lf 1785946) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 129207314800843) (lf 1876069)) (node (node (lf 4228128799) (lf 3211559) (lf 4228128799) (lf 4228128799)) (node (lf 33539064487963) (lf 128658296356966) (lf 33539064487963) (lf 33539064487963)) (lf 5839151171) (lf 15638257833)) (node (node (lf 95119098552483) (lf 3342673) (lf 95119098552483) (lf 95119098552483)) (lf 139650796044462) (lf 9150593986187843141784) (lf 1957999))) (node (node (node (lf 12013723795) (lf 141303956185305) (lf 12013723795) (lf 12013723795)) (node (lf 3288703019) (lf 3506559) (lf 3288703019) (lf 3288703019)) (lf 1035941177416278210) (lf 9371950412022486253726)) (node (node (lf 119309428072601) (lf 3293443) (lf 119309428072601) (lf 119309428072601)) (node (lf 12550824099) (lf 136351925076026) (lf 12550824099) (lf 12550824099)) (lf 15906480331) (lf 128108474179749)) (node (node (lf 14966579351) (lf 3260721) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 990910679573102740) (lf 61030211084363)) (node (node (lf 56627600613411) (lf 3440987) (lf 56627600613411) (lf 56627600613411)) (lf 4765294659) (lf 120960977551514) (lf 16040911055))) (node (node (node (lf 99516071190675) (lf 141304224653533) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 139648178307096) (lf 15906250925) (lf 15906250925)) (lf 128106595147973) (lf 141302345474265)) (node (node (lf 102814874558611) (lf 3293453) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996995733) (lf 125358553464916) (lf 103915996995733) (lf 103915996995733)) (lf 6375989319) (lf 128108608643239)) (node (node (lf 123156108132504) (lf 3350935) (lf 123156108132504) (lf 123156108132504)) (lf 68723570860077) (lf 135804653068439) (lf 1071986469458690218)) (node (node (lf 57727649128485) (lf 3539301) (lf 57727649128485) (lf 57727649128485)) (lf 46734143692867) (lf 139103053717709) (lf 17248936169))))) (node (node (node (node (node (lf 548883) (lf 17248919785) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 3506535) (lf 97318121824421) (lf 97318121824421)) (lf 46734412161093) (lf 9298167940976811278492)) (node (node (lf 99516339658901) (lf 140754468831420) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 116559507521576) (lf 1433647) (lf 1433647)) (lf 119311039013061) (lf 9445746397716005191888)) (node (node (lf 120409073901723) (lf 3260687) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571364) (lf 139652204838996) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966989007) (lf 135805726941351)) (node (node (lf 6644080675) (lf 3391811) (lf 6644080675) (lf 6644080675)) (lf 8389107757) (lf 1108004270018969750) (lf 68726792478821))) (node (node (node (lf 630813) (lf 811091) (lf 630813) (lf 630813)) (node (lf 6789194545579406164104) (lf 3391859) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377247941) (lf 69825364451407)) (node (node (lf 118208171532435) (lf 141304358756543) (lf 118208171532435) (lf 118208171532435)) (node (lf 11745452199) (lf 123157382692916) (lf 11745452199) (lf 11745452199)) (lf 58829979607107) (lf 106993846205060452603936802)) (node (node (lf 14832345243) (lf 3522841) (lf 14832345243) (lf 14832345243)) (node (lf 101716973658265) (lf 125359358771296) (lf 101716973658265) (lf 101716973658265)) (lf 14027448521) (lf 66527500738633)) (node (node (lf 1351717) (lf 3162443) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 136903762026697) (lf 130307900350637))) (node (node (node (lf 1812111379) (lf 25233924200) (lf 1812111379) (lf 1812111379)) (node (lf 129205167038635) (lf 3391869) (lf 129205167038635) (lf 129205167038635)) (lf 113812943986883) (lf 140202699612375)) (node (node (lf 101715094462613) (lf 17249050873) (lf 101715094462613) (lf 101715094462613)) (node (lf 97318457409704) (lf 2031736) (lf 97318457409704) (lf 97318457409704)) (lf 1679437) (lf 13134568226422340206660)) (node (node (lf 4228112407) (lf 3162411) (lf 4228112407) (lf 4228112407)) (node (lf 11584834534455803985946) (lf 138554169589866) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1744981) (lf 15638241481)) (node (node (lf 125906229436579) (lf 3473749) (lf 125906229436579) (lf 125906229436579)) (lf 4228358177) (lf 1558297154224275482) (lf 69826438324271))) (node (node (node (lf 46730922074131) (lf 1153058410315186360) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315267629) (lf 102264782405656) (lf 7315267629) (lf 7315267629)) (lf 44535120453701) (lf 1585320401457250336)) (node (node (lf 7969822190145161576584) (lf 3482023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 29140480991253) (lf 119860189937736) (lf 29140480991253) (lf 29140480991253)) (lf 15906480325) (lf 1062975421309026468)) (node (node (lf 6509830175) (lf 3309875) (lf 6509830175) (lf 6509830175)) (lf 855787295844155546) (lf 1761367) (lf 13355938164705535475786)) (node (node (lf 127004935774371) (lf 3375457) (lf 127004935774371) (lf 127004935774371)) (lf 6644359235) (lf 123709890977949) (lf 131407411994831)))) (node (node (node (node (lf 1597587) (lf 17248919729) (lf 1597587) (lf 1597587)) (node (lf 101716705222823) (lf 3457387) (lf 101716705222823) (lf 101716705222823)) (lf 11953868503918762827842) (lf 53332690034775)) (node (node (lf 810733705035423890) (lf 2089087) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449485359) (lf 125355600674856) (lf 7449485359) (lf 7449485359)) (lf 119310502109321) (lf 9445746397715736690848)) (node (node (lf 981886983952629915) (lf 3195157) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163456660) (lf 126458199326806) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714443) (lf 9076870068535266394278)) (node (node (lf 6644129827) (lf 3227973) (lf 6644129827) (lf 6644129827)) (lf 103916399665325) (lf 119311441764553) (lf 68726792478765))) (node (node (node (lf 1679517) (lf 2023651) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 3539315) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1026937276964839618) (lf 105784551419033653416149022)) (node (node (lf 117658348609682) (lf 140203773386943) (lf 117658348609682) (lf 117658348609682)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 15369789603)) (node (node (lf 12684861589) (lf 3277083) (lf 12684861589) (lf 12684861589)) (node (lf 101716906541208) (lf 138553498501216) (lf 101716906541208) (lf 101716906541208)) (lf 15101206729) (lf 13282196222757367775272)) (node (node (lf 55528894275619) (lf 3293515) (lf 55528894275619) (lf 55528894275619)) (lf 8523341871) (lf 123709622395033) (lf 15906676941))) (node (node (node (lf 3422740499) (lf 206716307046456) (lf 3422740499) (lf 3422740499)) (node (lf 129205167022243) (lf 3506557) (lf 129205167022243) (lf 129205167022243)) (lf 127007486189767) (lf 140202699579599)) (node (node (lf 101715094462601) (lf 1157564759124410592) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187603) (lf 116560715481146) (lf 3557187603) (lf 3557187603)) (lf 5436448837) (lf 13134568226422339960868)) (node (node (lf 10805829783) (lf 3309867) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559979) (lf 139654889193596) (lf 105016045559979) (lf 105016045559979)) (lf 1531270608053633044) (lf 128108474212521)) (node (node (lf 125906229502117) (lf 3408215) (lf 125906229502117) (lf 125906229502117)) (lf 4094042145) (lf 122610379350219) (lf 13503584176538449985582))) (node (node (node (lf 46731190542357) (lf 2072701) (lf 46731190542357) (lf 46731190542357)) (node (lf 90673421238059478307651620) (lf 119856968712216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 57729796874249) (lf 141302345490653)) (node (node (lf 50031738740763) (lf 3178761) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363446580124630417428) (lf 128656283091016) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436465227) (lf 61029942616135)) (node (node (lf 6509830169) (lf 3473717) (lf 6509830169) (lf 6509830169)) (lf 4094124085) (lf 1540278906820018198) (lf 131407546245323)) (node (node (lf 126455112851618) (lf 3514795) (lf 126455112851618) (lf 126455112851618)) (lf 13624713411) (lf 139103053766861) (lf 140203773452495)))) (node (node (node (node (lf 40134926082057) (lf 15638077617) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 3244397) (lf 101716705222821) (lf 101716705222821)) (lf 117111478853827) (lf 53332690001999)) (node (node (lf 1237015) (lf 210015244501054) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 138549740404776) (lf 4228243495) (lf 4228243495)) (lf 7969930299079227113608) (lf 7181475939)) (node (node (lf 1946378261) (lf 3326229) (lf 1946378261) (lf 1946378261)) (node (lf 8120639541) (lf 139652339056726) (lf 8120639541) (lf 8120639541)) (lf 8781650092566125297862) (lf 9076870067985174806694)) (node (node (lf 12013838499) (lf 3227975) (lf 12013838499) (lf 12013838499)) (lf 139100906021021) (lf 136904298930391) (lf 13429788191944845393964))) (node (node (node (lf 647215) (lf 17114800375) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 3424633) (lf 58827831894059) (lf 58827831894059)) (lf 56629748359235) (lf 140202833862875)) (node (node (lf 18143619768329) (lf 1153061708313116862) (lf 18143619768329) (lf 18143619768329)) (node (lf 26941189365801) (lf 1638472) (lf 26941189365801) (lf 26941189365801)) (lf 129207314784459) (lf 15772442819)) (node (node (lf 1302559) (lf 3178789) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 136354743648356) (lf 1531963) (lf 1531963)) (lf 5704933443) (lf 128108608659625)) (node (node (lf 55528894341157) (lf 3211601) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866543) (lf 8265118743802991411352) (lf 139104127590605))) (node (node (node (lf 10403094675) (lf 136905775456473) (lf 10403094675) (lf 10403094675)) (node (lf 1053944578930204834) (lf 3408255) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127008023044291) (lf 9371954918371161194654)) (node (node (lf 119307280490633) (lf 3219847) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550840499) (lf 125356808634426) (lf 12550840499) (lf 12550840499)) (lf 14027432139) (lf 125909316706469)) (node (node (lf 12819095707) (lf 3178801) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 119311307415701) (lf 136904835670185)) (node (node (lf 1026919682631049378) (lf 3539287) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1441185969377509408) (lf 122060556427466) (lf 16040943823))) (node (node (node (lf 10182981046451145187346) (lf 208915598770236) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906218155) (lf 128653061865496) (lf 15906218155) (lf 15906218155)) (lf 12101532530700077006856) (lf 123710025113761)) (node (node (lf 87421711769747) (lf 3195149) (lf 87421711769747) (lf 87421711769747)) (node (lf 101716973740197) (lf 117661971955796) (lf 101716973740197) (lf 101716973740197)) (lf 5302214727) (lf 13208364209916567142438)) (node (node (lf 123705863938201) (lf 3391803) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504365) (lf 135804653084887) (lf 131407411765419)) (node (node (lf 26940786663461) (lf 3424613) (lf 26940786663461) (lf 26940786663461)) (lf 15235375299) (lf 123709890928797) (lf 17248936173)))) (node (node (node (node (lf 11275534473) (lf 1071986469257216176) (lf 11275534473) (lf 11275534473)) (node (lf 128104447385737) (lf 3285391) (lf 128104447385737) (lf 128104447385737)) (lf 125908377182403) (lf 69825498701855)) (node (node (lf 1252047977422446610) (lf 141304358953183) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11879702699) (lf 109963242962996) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443753096) (lf 6913024067)) (node (node (lf 4093878293) (lf 3326231) (lf 4093878293) (lf 4093878293)) (node (lf 3825541145) (lf 128657491050586) (lf 3825541145) (lf 3825541145)) (lf 1513254010252525640) (lf 57731273498665)) (node (node (lf 15235080355) (lf 3424585) (lf 15235080355) (lf 15235080355)) (lf 1135011022429913260) (lf 136903762043033) (lf 15906726093))) (node (node (node (lf 1695919) (lf 17114783959) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 3539321) (lf 102816082665643) (lf 102816082665643)) (lf 56630687883331) (lf 123710025162911)) (node (node (lf 10330428896601853558792) (lf 141304359002337) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97318524526761) (lf 1835104) (lf 97318524526761) (lf 97318524526761)) (lf 129207314768067) (lf 59930162520133)) (node (node (lf 6375612447) (lf 3227943) (lf 6375612447) (lf 6375612447)) (node (lf 34638576115739) (lf 136354877866086) (lf 34638576115739) (lf 34638576115739)) (lf 5839151123) (lf 136904835915977)) (node (node (lf 99517145063587) (lf 3277139) (lf 99517145063587) (lf 99517145063587)) (lf 139650796044446) (lf 9150593986187708924056) (lf 69826438324327))) (node (node (node (lf 12013756563) (lf 141303956185273) (lf 12013756563) (lf 12013756563)) (node (lf 3020251173) (lf 3539327) (lf 3020251173) (lf 3020251173)) (lf 1035945575462789314) (lf 1843297)) (node (node (lf 6789122479188201341064) (lf 3326211) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824083) (lf 138550948364346) (lf 12550824083) (lf 12550824083)) (lf 14027432133) (lf 130307497435301)) (node (node (lf 14966841503) (lf 3309873) (lf 14966841503) (lf 14966841503)) (lf 102816351084699) (lf 120960776315028) (lf 61030211084331)) (node (node (lf 56628003282983) (lf 3490139) (lf 56628003282983) (lf 56628003282983)) (lf 5033730115) (lf 122060489179290) (lf 16040911023))) (node (node (node (lf 117108257235091) (lf 141304224653501) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 98967321215016) (lf 12684992677) (lf 12684992677)) (lf 110514274869385) (lf 123709890961569)) (node (node (lf 120407060603027) (lf 3326221) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447589) (lf 126458065109076) (lf 103916265447589) (lf 103916265447589)) (lf 7449731143) (lf 135805726957799)) (node (node (lf 123156108116120) (lf 3408193) (lf 123156108116120) (lf 123156108116120)) (lf 68723570860061) (lf 135804116066455) (lf 1071986469458493610)) (node (node (lf 89464347826477860678582308) (lf 3359079) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55530236715075) (lf 139103053717661) (lf 16040927441))))) (node (node (node (node (node (lf 548899) (lf 15906709713) (lf 548899) (lf 548899)) (node (lf 101716168335525) (lf 3178857) (lf 101716168335525) (lf 101716168335525)) (lf 55530505183301) (lf 9298154428528259072156)) (node (node (lf 117108525703317) (lf 140754468700348) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 117659019165736) (lf 3288719403) (lf 3288719403)) (lf 128107132035269) (lf 8302034753247350751392)) (node (node (lf 120409073868947) (lf 3293455) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163571348) (lf 119861129461846) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040730831) (lf 131407143297191)) (node (node (lf 2886000675) (lf 3457347) (lf 2886000675) (lf 2886000675)) (lf 8389107741) (lf 9076798002144061472918) (lf 59930565189709))) (node (node (node (lf 630829) (lf 811059) (lf 630829) (lf 630829)) (node (lf 8560118009301034123428) (lf 3424627) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 954875284611965122) (lf 69825364451359)) (node (node (lf 86871620378770) (lf 140204310388959) (lf 86871620378770) (lf 86871620378770)) (node (lf 12819226795) (lf 125356405981236) (lf 12819226795) (lf 12819226795)) (lf 12175256455500821782594) (lf 15504023779)) (node (node (lf 10805813397) (lf 3162395) (lf 10805813397) (lf 10805813397)) (node (lf 136901614280873) (lf 126458870415456) (lf 136901614280873) (lf 136901614280873)) (lf 15101206735) (lf 66527500738601)) (node (node (lf 29139809902627) (lf 3195211) (lf 29139809902627) (lf 29139809902627)) (lf 4228341807) (lf 119311307448473) (lf 139104127639757))) (node (node (node (lf 3422724115) (lf 206716307046456) (lf 3422724115) (lf 3422724115)) (node (lf 102816082649251) (lf 3416479) (lf 102816082649251) (lf 102816082649251)) (lf 118210990497987) (lf 122610245099679)) (node (node (lf 119307280507029) (lf 141304224751841) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466419) (lf 2064508) (lf 1466419) (lf 1466419)) (lf 5436448843) (lf 13134568226422340206628)) (node (node (lf 6375596055) (lf 3195179) (lf 6375596055) (lf 6375596055)) (node (lf 11584825526706189451290) (lf 139653681234026) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 46734814781461) (lf 15638241449)) (node (node (lf 99517413531813) (lf 3490133) (lf 99517413531813) (lf 99517413531813)) (lf 4228325409) (lf 1558297154224209946) (lf 69826438291535))) (node (node (node (lf 46731190509587) (lf 1153058410315055288) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009381) (lf 109961363914776) (lf 4094009381) (lf 4094009381)) (lf 57729796874311) (lf 1585320401457250336)) (node (node (lf 7969822190145161560200) (lf 3514795) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661720085) (lf 123158724870216) (lf 33538661720085) (lf 33538661720085)) (lf 15906611405) (lf 1062977070777794724)) (node (node (lf 2214830105) (lf 3375413) (lf 2214830105) (lf 2214830105)) (lf 846779546229620890) (lf 52232641470535) (lf 13355938164705535475754)) (node (node (lf 127005338443943) (lf 3408225) (lf 127005338443943) (lf 127005338443943)) (lf 6644392003) (lf 121510733455565) (lf 131407411994799)))) (node (node (node (node (lf 1597603) (lf 15906513073) (lf 1597603) (lf 1597603)) (node (lf 101716168335497) (lf 3539307) (lf 101716168335497) (lf 101716168335497)) (lf 11953940561512800755778) (lf 53332690034767)) (node (node (lf 954848893111279762) (lf 69826438225983) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3154468903) (lf 126455112319016) (lf 3154468903) (lf 3154468903)) (lf 128106595131529) (lf 9445746396616225063072)) (node (node (lf 981886983818403986) (lf 3227925) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515577) (lf 128657222615126) (lf 1515577) (lf 1515577)) (lf 14966972615) (lf 8781695141208057757862)) (node (node (lf 87650737709102135901454371) (lf 3342661) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665309) (lf 136903762043093) (lf 68726792429645))) (node (node (node (lf 1679533) (lf 2023603) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 3252619) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1026937276964864197) (lf 105785658223678075989245982)) (node (node (lf 1253401) (lf 1153061708850118878) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 138550545711156) (lf 16040583343) (lf 16040583343)) (lf 129206509478091) (lf 15772475619)) (node (node (lf 14832345237) (lf 3178785) (lf 14832345237) (lf 14832345237)) (node (lf 136351858458792) (lf 139653010145376) (lf 136351858458792) (lf 136351858458792)) (lf 1008921229322191048) (lf 15638257893)) (node (node (lf 29140078370853) (lf 3342667) (lf 29140078370853) (lf 29140078370853)) (lf 8523341855) (lf 136904298930329) (lf 15906676909))) (node (node (node (lf 5570224147) (lf 141303956300009) (lf 5570224147) (lf 5570224147)) (node (lf 837765199746654370) (lf 3539325) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023060679) (lf 140202699579551)) (node (node (lf 119309428007063) (lf 3162371) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959840803) (lf 117660227125306) (lf 3959840803) (lf 3959840803)) (lf 7315529805) (lf 128108474425541)) (node (node (lf 12819112095) (lf 3457325) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 186922681532436) (lf 16712016073)) (node (node (lf 810742502202319010) (lf 3424599) (lf 810742502202319010) (lf 810742502202319010)) (lf 1441185969646010416) (lf 122610379350171) (lf 13503584176538181550126))) (node (node (node (lf 46732801155093) (lf 25502392428) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 123155503644696) (lf 11879686315) (lf 11879686315)) (lf 12101532530700077023300) (lf 123710025179345)) (node (node (lf 50031738707987) (lf 3211529) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464594523139899412) (lf 136352864600136) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436465223) (lf 13208364209916567371846)) (node (node (lf 10625756950164884652056) (lf 3506485) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 4094124077) (lf 1540282755446259734) (lf 130307900137643)) (node (node (lf 126455515512999) (lf 3309923) (lf 126455515512999) (lf 126455515512999)) (lf 15235326147) (lf 139103053766813) (lf 140203773452463)))) (node (node (node (node (lf 145138219417609) (lf 17248690353) (lf 145138219417609) (lf 145138219417609)) (node (lf 97318121808009) (lf 3309933) (lf 97318121808009) (lf 97318121808009)) (lf 125907571876035) (lf 69825498701911)) (node (node (lf 47830433718291) (lf 1720444884026638398) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468967) (lf 139649252048936) (lf 7449468967) (lf 7449468967)) (lf 8560226109437932765320) (lf 6778806339)) (node (node (lf 4093878299) (lf 3162391) (lf 4093878299) (lf 4093878299)) (node (lf 31339638497305) (lf 123159932829786) (lf 31339638497305) (lf 31339638497305)) (lf 1712209) (lf 1908841)) (node (node (lf 15235063971) (lf 3342663) (lf 15235063971) (lf 15235063971)) (lf 139100905971885) (lf 123709622509721) (lf 13429788191944442740780))) (node (node (node (lf 148439304618014) (lf 16712130791) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831861283) (lf 3449251) (lf 58827831861283) (lf 58827831861283)) (lf 47834058006599) (lf 123710025195679)) (node (node (lf 18143619751945) (lf 1148553160883421374) (lf 18143619751945) (lf 18143619751945)) (node (lf 3288719401) (lf 1736788) (lf 3288719401) (lf 3288719401)) (lf 120410416439491) (lf 15772442787)) (node (node (lf 2214846491) (lf 3227941) (lf 2214846491) (lf 2214846491)) (node (lf 34638710399027) (lf 138553766936676) (lf 34638710399027) (lf 34638710399027)) (lf 5704933395) (lf 16712016103)) (node (node (lf 10773132750418941878306) (lf 3244369) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 140200551866527) (lf 9150593986187843240088) (lf 139104127590573))) (node (node (node (lf 12013707411) (lf 136905775456441) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064422562) (lf 3441023) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127008023109831) (lf 9371954918371161129118)) (node (node (lf 119309428007061) (lf 3227907) (lf 119309428007061) (lf 119309428007061)) (node (lf 12148170915) (lf 126456320278586) (lf 12148170915) (lf 12148170915)) (lf 13758980293) (lf 130307766132933)) (node (node (lf 14966579355) (lf 3211569) (lf 14966579355) (lf 14966579355)) (lf 105015911276715) (lf 121510330671253) (lf 9150634525732254580904)) (node (node (lf 1026919682631073957) (lf 3359067) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1441184869865881632) (lf 122060556427418) (lf 16040943791))) (node (node (node (lf 10182981059645553156114) (lf 208915598770236) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11879686309) (lf 136349643374616) (lf 11879686309) (lf 11879686309)) (lf 114912455614661) (lf 141302345490593)) (node (node (lf 102815008792731) (lf 3244301) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973740181) (lf 119860995244116) (lf 101716973740181) (lf 101716973740181)) (lf 6375989323) (lf 13208364209366475784230)) (node (node (lf 88521290514584) (lf 3440955) (lf 88521290514584) (lf 88521290514584)) (lf 33539064504349) (lf 135804250415303) (lf 129207851638955)) (node (node (lf 22542605918217) (lf 3457381) (lf 22542605918217) (lf 22542605918217)) (lf 1017924579749298371) (lf 139103322218701) (lf 16040960209)))) (node (node (node (node (lf 13423018121) (lf 1153052362329948336) (lf 13423018121) (lf 13423018121)) (node (lf 101716705222793) (lf 3309935) (lf 101716705222793) (lf 101716705222793)) (lf 117111747322053) (lf 52232909938767)) (node (node (lf 87421443301523) (lf 141304358953151) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702695) (lf 116560312827956) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 6913024035)) (node (node (lf 10805813403) (lf 3408153) (lf 10805813403) (lf 10805813403)) (node (lf 8120639529) (lf 136354072559706) (lf 8120639529) (lf 8120639529)) (lf 1513262256791076940) (lf 66527500755017)) (node (node (lf 12013887651) (lf 3457353) (lf 12013887651) (lf 12013887651)) (lf 1135011022429913244) (lf 123709622493385) (lf 15906726061))) (node (node (node (lf 13825851550) (lf 16577781975) (lf 13825851550) (lf 13825851550)) (node (lf 129204361732267) (lf 3187075) (lf 129204361732267) (lf 129204361732267)) (lf 56630687948871) (lf 140202833862863)) (node (node (lf 10330428900450345598984) (lf 17249067257) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11879702701) (lf 1867876) (lf 11879702701) (lf 11879702701)) (lf 981897982156300482) (lf 55531981545509)) (node (node (lf 2080595991) (lf 3309863) (lf 2080595991) (lf 2080595991)) (node (lf 32439015923739) (lf 138553901154406) (lf 32439015923739) (lf 32439015923739)) (lf 6107586627) (lf 136904835915945)) (node (node (lf 125905424130211) (lf 3375445) (lf 125905424130211) (lf 125905424130211)) (lf 1144019321196232862) (lf 1794139) (lf 61030076833871))) (node (node (node (lf 801725406134829203) (lf 141303956054201) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315234859) (lf 92369177608216) (lf 7315234859) (lf 7315234859)) (lf 1035945575865450695) (lf 53332689952801)) (node (node (lf 7969714099905612644488) (lf 3350935) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 837768498751226002) (lf 139650460008506) (lf 837768498751226002) (lf 837768498751226002)) (lf 14832771277) (lf 1062977070778040516)) (node (node (lf 8191210140627843104918) (lf 3162419) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7010609527555859234970) (lf 118761551593620) (lf 59930565173323)) (node (node (lf 1324083581899038754) (lf 3277151) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 6644342851) (lf 123709890978005) (lf 17114718415))) (node (node (node (lf 99516339626131) (lf 141304224522429) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 1376296) (lf 15906218149) (lf 15906218149)) (lf 119311039013063) (lf 141302345474257)) (node (node (lf 120409073885339) (lf 3162383) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447573) (lf 128657088397396) (lf 103916265447573) (lf 103916265447573)) (lf 7449862223) (lf 131407277777063)) (node (node (lf 1335331) (lf 3440961) (lf 1335331) (lf 1335331)) (lf 4094074925) (lf 1108007568621101254) (lf 1062978719843958954)) (node (node (lf 89464347826474012186542088) (lf 3408231) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 46734412128323) (lf 9298167940976811344076) (lf 16040927409))))) (node (node (node (node (node (lf 141841429446674) (lf 15906709681) (lf 141841429446674) (lf 141841429446674)) (node (lf 92919941079177) (lf 3359083) (lf 92919941079177) (lf 92919941079177)) (lf 55531042054213) (lf 9298167940976408625308)) (node (node (lf 117110136316053) (lf 139104060407996) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 119858042454056) (lf 3288719399) (lf 3288719399)) (lf 114912455598217) (lf 9445746397716005191840)) (node (node (lf 837756402579759250) (lf 3326223) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 828761849185206420) (lf 123159664394326) (lf 828761849185206420) (lf 828761849185206420)) (lf 13893198023) (lf 135805189808295)) (node (node (lf 3422871587) (lf 3178821) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 1108007568553853078) (lf 59930565189677))) (node (node (node (lf 147339658756124) (lf 679987) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560081976655523119240) (lf 3473779) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1026932878649893058) (lf 69825364418639)) (node (node (lf 117657945956498) (lf 140204310388927) (lf 117657945956498) (lf 117657945956498)) (node (lf 16040452267) (lf 126455917625396) (lf 16040452267) (lf 16040452267)) (lf 12175328513094859710530) (lf 15772459235)) (node (node (lf 12684894365) (lf 3195163) (lf 12684894365) (lf 12684894365)) (node (lf 136901614280857) (lf 128657893703776) (lf 136901614280857) (lf 136901614280857)) (lf 14027432137) (lf 57731139051561)) (node (node (lf 55528088969251) (lf 3244363) (lf 55528088969251) (lf 55528088969251)) (lf 4228341791) (lf 136903762026649) (lf 139104127639725))) (node (node (node (lf 5570207763) (lf 25233924152) (lf 5570207763) (lf 5570207763)) (node (lf 129204361715875) (lf 3441021) (lf 129204361715875) (lf 129204361715875)) (lf 127007083520195) (lf 140202699612367)) (node (node (lf 101715631349911) (lf 17249050849) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959857203) (lf 2080894) (lf 3959857203) (lf 3959857203)) (lf 5167996997) (lf 13134550210374361710628)) (node (node (lf 6375858207) (lf 3244331) (lf 6375858207) (lf 6375858207)) (node (lf 11584834533905444192282) (lf 138555109113976) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 186922681647172) (lf 136904835899593)) (node (node (lf 125905692598437) (lf 3539285) (lf 125905692598437) (lf 125905692598437)) (lf 4228259873) (lf 1558295504352788506) (lf 69826438291503))) (node (node (node (lf 46732801122323) (lf 1121531562716496056) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234853) (lf 116558433779736) (lf 7315234853) (lf 7315234853)) (lf 44535120453641) (lf 193520556703776)) (node (node (lf 1269787) (lf 3547567) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 125357748158536) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8707854109071898132676) (lf 1892455)) (node (node (lf 53328528777241) (lf 3391797) (lf 53328528777241) (lf 53328528777241)) (lf 855786745484361882) (lf 1540282755446358086) (lf 13355929156955920744490)) (node (node (lf 127005338427555) (lf 3440993) (lf 127005338427555) (lf 127005338427555)) (lf 97322144410151951708749891) (lf 139103053766869) (lf 140203773485263)))) (node (node (node (node (lf 13020446866) (lf 17248886993) (lf 13020446866) (lf 13020446866)) (node (lf 128105521160359) (lf 3178861) (lf 128105521160359) (lf 128105521160359)) (lf 11953940565911115702338) (lf 69825498701915)) (node (node (lf 954862087519248530) (lf 210015244632158) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228243499) (lf 128654135607336) (lf 4228243499) (lf 4228243499)) (lf 119311039013001) (lf 1859683)) (node (node (lf 1286173) (lf 3277077) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 136353804124246) (lf 3825639465) (lf 3825639465)) (lf 16040714439) (lf 9076843046387410583718)) (node (node (lf 11208532131) (lf 3162439) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 119311441764505) (lf 68726792429613))) (node (node (node (lf 13691617436) (lf 1859763) (lf 13691617436) (lf 13691617436)) (node (lf 1400875) (lf 3375481) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 123710025195735)) (node (node (lf 18143619768341) (lf 1153061708850118846) (lf 18143619768341) (lf 18143619768341)) (node (lf 8781505959783715651750) (lf 139650057355316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 15504007363)) (node (node (lf 14832607389) (lf 3277089) (lf 14832607389) (lf 14832607389)) (node (lf 136351858458776) (lf 126459138850916) (lf 136351858458776) (lf 136351858458776)) (lf 5839167571) (lf 136904835916005)) (node (node (lf 55528357437477) (lf 3490125) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 136903761928345) (lf 16980484301))) (node (node (node (lf 3422773267) (lf 141303956299993) (lf 3422773267) (lf 3422773267)) (node (lf 1053937981860438178) (lf 3359103) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118211393151171) (lf 9371954918371161194702)) (node (node (lf 119307817394325) (lf 3187075) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959840787) (lf 119859250413626) (lf 3959840787) (lf 3959840787)) (lf 7315497029) (lf 128108474425509)) (node (node (lf 14966595743) (lf 3522861) (lf 14966595743) (lf 14966595743)) (lf 103916399648939) (lf 121510599237829) (lf 16712016041)) (node (node (lf 1026915284316102818) (lf 3473751) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1441185969646010400) (lf 121510733373595) (lf 16040943847))) (node (node (node (lf 46732801187861) (lf 208915598770236) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 125354526933016) (lf 11611234469) (lf 11611234469)) (lf 12101532526851584983048) (lf 141302345490649)) (node (node (lf 10404224882845128286226) (lf 3227913) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608667668) (lf 138551887888456) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6376005711) (lf 13208364209916567371814)) (node (node (lf 123705863954589) (lf 3522869) (lf 123705863954589) (lf 123705863954589)) (lf 4094124061) (lf 12617996332616565440534) (lf 131407411962059)) (node (node (lf 126455515504802) (lf 3375461) (lf 126455515504802) (lf 126455515504802)) (lf 13624729795) (lf 123709890928845) (lf 9372022478413690945710)))) (node (node (node (node (lf 145140366901257) (lf 1153052362330144976) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104984289445) (lf 3342701) (lf 128104984289445) (lf 128104984289445)) (lf 117111747289283) (lf 53332690001951)) (node (node (lf 47830836387863) (lf 1720444884026638398) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449600047) (lf 1474612) (lf 7449600047) (lf 7449600047)) (lf 8560262138234951729288) (lf 6778806307)) (node (node (lf 2214830101) (lf 3211543) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119913) (lf 125358956118106) (lf 66524279119913) (lf 66524279119913)) (lf 53331750412361) (lf 66527500755045)) (node (node (lf 11476983971) (lf 3375433) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 136903762043081) (lf 15906726117))) (node (node (node (lf 1433759) (lf 16712130775) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 3473785) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630151028807) (lf 123710025162959)) (node (node (lf 84626873552489231146975240) (lf 141304359002361) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3288703017) (lf 1753174) (lf 3288703017) (lf 3288703017)) (lf 129206509461699) (lf 8634112179769926238370)) (node (node (lf 2214846487) (lf 3309861) (lf 2214846487) (lf 2214846487)) (node (lf 34638710399003) (lf 139653278580836) (lf 34638710399003) (lf 34638710399003)) (lf 6107619411) (lf 15638257865)) (node (node (lf 10773348923201055662114) (lf 3260753) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 105015844126878) (lf 9150562459341049888920) (lf 9298226494919463764140))) (node (node (node (lf 10403111059) (lf 136905775325369) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 3473791) (lf 1417261) (lf 1417261)) (lf 963883583378350274) (lf 9371954918370892693662)) (node (node (lf 101715631349897) (lf 3260675) (lf 101715631349897) (lf 101715631349897)) (node (lf 12148170899) (lf 128655343566906) (lf 12148170899) (lf 12148170899)) (lf 14832738507) (lf 130307766132901)) (node (node (lf 12819095703) (lf 3244337) (lf 12819095703) (lf 12819095703)) (lf 105015911276699) (lf 120960776315076) (lf 1925227)) (node (node (lf 1368103) (lf 3391835) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 999920078253801626) (lf 17114718439))) (node (node (node (lf 86321931657363) (lf 208915598770236) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 138548666662936) (lf 12685025453) (lf 12685025453)) (lf 119310502125765) (lf 123709890961617)) (node (node (lf 120407194837147) (lf 3260685) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996995749) (lf 123159530176596) (lf 103915996995749) (lf 103915996995749)) (lf 7449731147) (lf 128108608643271)) (node (node (lf 123156108132508) (lf 3522875) (lf 123156108132508) (lf 123156108132508)) (lf 68723570860085) (lf 122609976533143) (lf 1071986469458690250)) (node (node (lf 26940786647049) (lf 3506533) (lf 26940786647049) (lf 26940786647049)) (lf 1613893) (lf 139103322218653) (lf 16040960177)))) (node (node (node (node (lf 13423149193) (lf 1153052362061512880) (lf 13423149193) (lf 13423149193)) (node (lf 128105521225897) (lf 3482023) (lf 128105521225897) (lf 128105521225897)) (lf 125907840344261) (lf 69825364451415)) (node (node (lf 118207768879251) (lf 141304358887647) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819243183) (lf 117659824472116) (lf 12819243183) (lf 12819243183)) (lf 58829979623499) (lf 7181459523)) (node (node (lf 10537361557) (lf 3424537) (lf 10537361557) (lf 10537361557)) (node (lf 8120639513) (lf 138553095848026) (lf 8120639513) (lf 8120639513)) (lf 114912858317001) (lf 66527500754985)) (node (node (lf 15235113123) (lf 3490121) (lf 15235113123) (lf 15235113123)) (lf 1135011022429847708) (lf 136904298930389) (lf 139104127639781))) (node (node (node (lf 1204243) (lf 1144050661371723990) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 3219847) (lf 102815948431523) (lf 102815948431523)) (lf 12027664488512367419458) (lf 140202833862815)) (node (node (lf 10330428900450345582600) (lf 141304358969569) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11879702697) (lf 1884262) (lf 11879702697) (lf 11879702697)) (lf 1053955576194228418) (lf 59930430971973)) (node (node (lf 4228112411) (lf 3408169) (lf 4228112411) (lf 4228112411)) (node (lf 11584834534455804051498) (lf 139653412798566) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6107586579) (lf 128108608430249)) (node (node (lf 99517413499043) (lf 3391829) (lf 99517413499043) (lf 99517413499043)) (lf 139650795946142) (lf 52232909905947) (lf 61030076833839))) (node (node (node (lf 1220629) (lf 136904835801273) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 98966247473176) (lf 3288703013) (lf 3288703013)) (lf 1035945575865442498) (lf 193520556818512)) (node (node (lf 7969822190145161576596) (lf 3416479) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 116561655005256) (lf 1482805) (lf 1482805)) (lf 15906513101) (lf 1062977070778040484)) (node (node (lf 1318945) (lf 3195187) (lf 1318945) (lf 1318945)) (lf 855787295844221098) (lf 120960574849172) (lf 61030076801099)) (node (node (lf 1324114368627269666) (lf 3318163) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 5033746499) (lf 123709890977997) (lf 17114718383))) (node (node (node (lf 117108525670547) (lf 139104127525053) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906349229) (lf 102265856147496) (lf 15906349229) (lf 15906349229)) (lf 114912455614601) (lf 123709890896033)) (node (node (lf 102815008776339) (lf 3211535) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716973625493) (lf 136353669906516) (lf 101716973625493) (lf 101716973625493)) (lf 14027448523) (lf 135805324288167)) (node (node (lf 2617548835) (lf 3522881) (lf 2617548835) (lf 2617548835)) (lf 4094074909) (lf 999917878962077846) (lf 1071985919098699946)) (node (node (lf 89464347826477860678582280) (lf 3424615) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55530505150531) (lf 8265136760400524181660) (lf 17248936145))))))
set_option maxRecDepth 524288 in
private def p2441008 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a443498b3b0f9e2d02672c52919c9362e02c80a49b13137c26d86dc9b0f1f6c6c2c1e70e15360e5eb84bc9a8711546a14d8189ca00bc2fb87b69aff13842124d7d8e1235ee38787db03d135e65918593161135de2cb85a9160d35d6270842a9ae71f6c40f4d7195e21c9c59b4d6f8d4a1b826b6c315002602fa6b5cb130b1a2c0a6b4cd6715d21c9c5464d678e321c6c5404d658b0211f42c34b9f8bda2e7a6b1c5ab0d15358622587089abf14ac3464d5d8e6e1c2a6adc4150dc135665188d578626211a6aacbc51085354e29584989aa30afc40f4d4f9042353615088169a9728c44214d4994aa351e65988429a8b287c4ce4d438fb21c226a0c7810db934fe39c870a9a7b311c5184d3b938a239642288e5147134e613d802e9a6f0c9c4324d35864e218a610cc210dd934ce623854c9a6323a44e485669a5f0c344314d2d90da34ae61d8a409a531f445ee4d27948e21b2692c8e9149e336a691c74d10cd34861c088709a3f185466d8d1d9832159a68dca35139934665d085669a2f29444e44d1584f60c1a689cc0313dd34463cb882b1a1f07243a286de9a1b1ec41ca888296f70e5c1ca8b7a9a1710e43764d098d4e20c2683c10500b934160e487450d4e1e5c36f4cc789de331a483c9e111bb00d446e89069a0727ec52889969a0320bc3bc4cff820a176a67ec16b017d26fe4df8a4513c933ee413854a99f30fa422c4cf78f8a223a67ac609112533ce082836699e31eac0174cef987627ba676c74f10cd33ae671887099d3314c5ff4ce788421b72672c7ab10412df63d78b7c99c72d844b44c219842280a670cb611381337e34886ec99bb1a443784cdb8c2a224a66cc50f103d335e3258cd58fd622b2669c44d0e11334661d89e298b722bc62d88b0999f0aa401e4ccd91c2279a665c9c510e223945254cc992ce25ea663c4f1111d259e5228966998b1c744244cc38c5e1602660c74f10c532fe4cc89f1948a27c265eca39124327ac4904cbb906e2fda65cc74d10c11bd63dd86f4996f17bc65ac41d0aad32ce4708a32924b28f44924cb1946628d44be4caf8ea63112656c15b077d32ae44984fd112132a61698360994f00d407888ff124f28fc4934ca5987a224a651c56709f6223a650c8e9149e224a64fc38f06c132763ee8c9b8a4a207264cc74110c1325e211802e992b14bc2a5494186e221c2471c8e31281324e4148c9192ca29445104c8f8c82323625c85da9917105c2ab4c898f6a00ba635c83b18d5321e3eb88ae990b21c4641ca31190329145214c7f91be290c4384c7d9876259263dc58d10cd31e62c68864981f20dc2c98c0e98ef1cd44304c758b2e2182639c74f188931c646f89fc98df183c4494c6d8b2214ac3454c6b8b12303e31c858083fb303c0fe4c698c8a161a633c38f1105315e62b896698cb12ec2ed4c638bba1752630c8e712dd317e2c98c0898bb1f5c4564c5b8c9a31663ef803c98af237c518884698ab23944e24c538a9631464fa8a1f1385313e1758c4d938a312e4f5896c98932664623ca45137d3116192886698872edc4b54c418392089261fc891187b28bc61dca51149d30e63768c37980628ba61ac82f060530ce3218586986310dc3764c2f933a287c51b4c2d949e23a4615ca2f108d24ee516893a98530dac19f497191d225c2613c7a9110530962268c10981f303c4a04c2394723086237899f91ca267a60fc79f1105307621e856709fa1bb260dc567113230664e68a3514a9305e226870e932728b44c94c158d3220a2609c5370c3a10f42b34c118b16160a607c8e3146e2122606c8e9145e2122605c84917872f0c4b34c0991922182603c92b1293286c4a44c05858e0ddc1734c0394a227ea600c4e1005d2ffe20386c697fb1a443624bfb906622fc2d6886497f314c44144bd789ae2f5a5fbc58d0b012fd64d18a3d130d2fce37086df09c61eb40174bf18dc21b7c271842497df143c5ef4bed8fda143c01e4beb84961dfa5f4c7cf0efd2f9e41a883097cb1a4c3c1876297c71a4c3c18b6f0ec62f865208a0794a2281a5efc2ad00792f7641988bd11592f6e349876897b31364139802e97af13644404bd586a217525e9c23b06c52f461da8bcf876600f25e6c8b911612f2e3558830979322e45e3c7dd11592f164f88bc3948a28c2500ca1f14012d9e5b380069783017c2a44bbf90760ed432688b4977b22e44574bbb825e0d825dcc1050ba92ede47189f4976b101c2a34ba1974227225d9c7990eed2ec61b08baf905a22ba5d6c6491757191c01e4ba990721ab44184ba790561dda5d2c8d1000d2e8e46f89bf0a912e8647489bc973f17ac0174b9d87262dd25cdc7790efe09fc5ccc4d9005d2e5e45c8882972b1e643bc4b938f32221a5c8c7d10ef12e3e45c8880971b12cc0174b8b91fe2e260138b8791a623ca5c2c1e5055d2336466800697071acc25d877c970301bc5bfc007004e233451e88f096ef2ddc47e4b7d8f6200ba5bdc7af005d2de64d18b77947a26c25bac7a70f4a00ba5b9c4b916e3191c2e94b6f870221ba5b6c44d0af92dae2038ae496d312d41fa4b67806a234451f88fe96cb23fc01a4b6390da2d864708a4696bf28845288a2e96bb0fb41f5877696b7078c3874b59810e15725abc1c90dc12d565a78b5103922d4e18e8a7c96a30c341818b4f86262a5a5a6c11f005d) (ReplayFast.packedGroup 6 0x3bc62c6855a9ddf101c5fc86c3176e289a776c8050a5a13744404eeb95623b6e01e8bd10c9a22c276cc8b9171e1fc4431830d0f021f5c3e88ee706d225bc38c84070d8627d450f896b05d201b4530496f971e0da43ef8a6516fa01b409082e91db625bc57189810a62271c2a44ed78fae1f743ef8ed71db22ad45c78edd1dd61fc477188610b1a2ada621c1b1188638d2775cee3161e00f42ad855f0b16193467c88b11dd3055c2c34ee3906620ec5874ea19d42161a76fc00b001a3a7a76cc7d70fa23b6477387df0fba1ee476f8afd15f600f45c781330f022df4087839302422b2c1638edb15ea14dc7714edf8fae1f4476f8ee78d221a4c59c4ee58242176276fcb8f1dba3b7c2af4ee39052289c5118a1f148a282c4e587630eca304c24f82311dd13b7e3dc87d70fa21f745c78edf1dba1fdc3d787f10f023b5c1fb8b7d07263b9c7718ee50ab53ba61198b8a91fb28f447e4ee587ee0b7c7748a27143e27d436186c90e36068c7758aed084e20cc7724eeb8b4616942458a91065e08b2774ceeb0b463ba456c4eeb95923ba616388289dcf0b7c59d883310c2168c2138ee5801600341f68e9e9887310c1734edf9dba1ebc3c085370abe0fdc5be8ee10ab604842ec8edf16323b8e21c87191a253b861f584be9dbf2c742d18ae29a271bb468986c29dbb04ac5be4ed99dae1f7c3e887d716662cbc5988af910661a645c787f116fa21841c981210b1a168c2cf8ad316122b9c59182c708723b647098537162e3b6e5d685d49c2720a470985669db3182430585d5162d3b5e45c88bd168d286651e8a18939300d404c890314362462474c8e913913b5616382e69da7151c62886c69da322dc41988ac9d9f20cc45e88609d9b1e0c4364ecb8f0221b2764c1d70de13b1e3e787089d8b33842a349c1946a2702761c7e1115927ce51a89f2923f28d448f4ebb9d76295a760c7750bb538ce348871b1c65266e51a899a9d5f162c7574ebf8232198275ecddd18731a4461c4ebb94021bb26f5c00b00ae37aa75cc77506cd3ade02d81069d6b20f40058453014a161a759c05706c13ac60b586669d5f20f45b64ead91723172755c4391d53159c3768ea79402273a606c6ed13f730344fd4ea5987a223a751ca4f11253a8622c800b001a0fc474fc2dd10613a766a4888e98ef20d463b4e9b9c4a223a4e6c86d148e28d44e685669d3332cc4254e9783c61c2a74acc8310893a4e72e88449d230da4642499d943e26742374e8f8f722242746c2d31a113a2e21785669d13210c743cd3d0a8d3a1641d857c9d070b5c4184e81897a1df273fc74319cd39f635281c90e661b82625c9c518960ba273dc3f70a8d39e61d488909cef20ec4564e75948a08bc4b9833e984f0e3c6134e7386d60b1c1744e718d261b1262ec83918b9240648080349cdf10e42b54e6d9872210a735cc83108539a639686dc9ccf20e44564a4f981a293a732c7a9172d33466688660946705ac3308a33109527a64f589e89cc7002c0828dea9caf395c3304e618f021b7a72fc8a50eed397651888df91be290c6904e5b8e3a210a72ccda310d9395e68b89e29cab1c544214c79906e31e2729c08701c9394669588709c9f21b4726cd2b111d392e3308e4990e2391e64089e49c8b1a643764e43874622ba700c42f1c01390602f8e389c7f02041844e3d8786198271dc32d010e0cc271cc3f70ab938de70a88309c6b06c45fe4e3383621b1a3b8c77106cd38c62cd8d369c5f1e043614e2d889a1cec2cb84989c57165c4334e2982d61982713c06d05d531c66388a229c4b2954711ca3513fd38860d882e718862ffa70fca5918aa151a70ec6ad0eed386e3d486de9c3310bc6984e1781aa033402e4e158012002c35b4e13939629145114e118a5e10e45d0c4070ace2e842a34ccd863e05ac4238661146733345194e0f86d221c268ccd191bf138365178d569c170c9c0724e0986423812703cd17145d3816394884891cb23944e84e038a5e151a700c7b90dd937fe3dc88ac9bfb1c8c6aa8bfe9bf70c944314df98a5e15226fbc1610cc937d651888489be735543624df1978a1b125afc82916be21226f7c5e1110937b618f88469bd712fc2ed4de9875231ba619c83b1865379e35b88309bcb296c4bfc3cf11cf239c4bf4de38f761bb26f0c615111d377e0b58013063602fa5b0cb6113e5377638b88429bb710e43784dd98f761bba6ebc4050d8537561fd843108dd374e29c88cc9ba318242e94dcf918e22026e6c8c71111372e3c1886e9b931a4c3c284090d85371e39a88c310c52e96461888091c3238452a88909273001c49c88d1947e2342469c8d308022e926e2c16917172e2c01a4dc38ed21d9426484a49b831e0c5b748e991d228bc4214dbf80d20ba264ac06d192936f60b580bc9b770c4c6dcc2c706d60b9a478c8f1004d36de18c88469b6b0e041898db39b4621c25b1cb63146536c62978daf80da15226d6c7231b57101c3614da9880e355436148cf98a61b0a466c8cf1199369e21c85669b4b28e462a85489b47291c4708a33108d368603682e89b3f101c3618d9d96c627ca6cdc4071b331b0c62885469b2f00d43e4890513be28726cac231046a170c2e080e901da128c24f8b7e9b27310c36249a3947a268a1cec3eb09aa10aa1cdc39d00520e6a6c8c8851106363e2fd8b7c9b1b)) (q (ReplayFast.packedGroup 6 0x253c13548fb929a09aa0c6c931031900d6482803491ef240c01a402791f6009a47ac8f5004d236e47b8026800f236c00348d991b2001a46bc8d7000d235646a800697d71ad45f54e218e4e3882689c6911a2527d638c89f49f4b211c5944e3780b638da776c6911dd93dfe3538f7e8deb1a6437a4f5786523d5a643c839190d3d2e1948f4a993f0b4c64f4e358e3638d26c3c6b11b0d2fa63568be89c571d1c7154f5384de3d4a1ddc8370775309641e8c249dc313547704fa38e92219a7d0c16b06220f3a7cfc12f0c0e3e7601683a0982b12e42e94a23948a288c60a4f9b89721dda7ccc5110a06207a7cbc8190a0a20827cac4b90a25282e50f8a0a9f2711342c884909f23290c4234207840e12527c7cda31b953e3600c80e49a8720f46a14cd3907a334a7c5cc2d1bc13e263b685d892d328d44b44f87907a20c2504ca4514113e1641988ae91ff3db43e088f3806a23fc51f88f310da1e2c3c480269f0708ec1574f81883e1b927bfc7a10eee135436e4a43948628c27bec15506c13dee29b8af29ef31e6c3ce802e9eef090c1af48fd91fa00d27bac273049d3dce27086e29ee320ec31c88b09edf10e47224f6d871221c27b5c61b11253cde79b86e491f3009c4ef88f89ed3187c7b3c5370acd3d9641186c29ec7206426f881e9ec30ac41164f5f90e232044e54f5d8d222be2468c8d1000d2e1e0138b8712a93406680835e931728b44c54f5b84920d7a7acc9b3131328fc4c44f578ea616bc4344f5580a6047c0474f538322074a7a8c01901b53d3e0cc819706bd3d363dc842f0e113d2e00c85af01c5290e5228a4310dd3d262d788669e8f09bc1af4f4586c60b641274f438f76223a7a0c51b16ef2ddc01a4f3f8c1e3a7279ec24b06bd3cee22285829e731d4c4334f3783460b9a715c8371c553cd641b88669d670b6c7594f33888a15f2798c64311693cbe081815c9e5b12dc1fa4f2b8a6e2bd2794ca55111d3c9e20f86dc9e4b0d9c1af8121173533c63d68cf09e47221c4018884931f28f44c74f218bce221478fc5d50ba609fc78ec12117ae00ba5fbc5e70cc2182c55043bb82ae056c5fb43b9877600dc1dc4e078e3a10e44218e070ad93c6e52389e71d7e21c278cc629112527fe4128ebb1121238647089fe9e2f115c280850f10353c56153824e9e2717ec2fc802e9e1b17d42fb802e9dfb183c6664eef805600b41cc4eed8e2e211461b86f09b370c1c181812b011936661b88ad698b7137c29649f58d22366a4e2c74f1bf521fe41b8f0d117a21fc62d496f8a62366243fc8bd1dd620dc7868f1312de27144fa87df053e39dc31c8efd1df63bb440e87991dce1e0438a8a9715662ae45be8397110a364455a85311dde0b1443f4f09944620a2780c4630cbd27d641b8f0d13ea00f277dc74115793bde0de86de9de7218c750c325152d21fe773887f0f5e17fc0968309034631c67698bf9880e2aca4fac8bd106e193445687b902ae2fdc6948f0d17a227147898eeb1d4216042c3859b085e33e422c83f110620b144fa8b9705ee0bc464888630e2a1d3c55e8ee71de63bdc5438a830dda31c45fc4ef794c22acc55a84071843004c6104ef395f62c645748a71151a14c420380130a8e312423749f58f021ea43f88863064a2af47738d6913ea2ad45598a61080e004c3618cbf997e11ba4facd691de5271641b8f0d117a190c45888ad1a521f7c01e815302ae17542ed85870bd63c024b7cf13106e3c3445e8eeb05be25bc32188b1115a2f443ef8f09007925be41b8f0d117a316c7898efb13ea20dc78688bd1dd62f4477b896f0b1a166c5cb87a9165e2c5c5988ad315f229bc2988699058e01b44e285489e2720dc78688bd0fae3ab463b8735115e19342b88ccf0e213bee41b8f0d117a1e643e88b97115e2f4477d49c5938a2fe44f58a2893eb20dc78688bd13ea3c4676d8f0f8fbe3c2e1d988ae93eb20dc78688bd1dd63bdc4b789f50b2622145cb874f09ca14b47838f0a9e1b192c5e44f0b85be00f432688b11e13055c7504f07857e1f7c40f49f59dee163445e8eeb12de2e5c3d487990f0220dc4fa87d71d5a1cd445785710e121c4435882a903d127d66b489f49e0b1934325803c9def22f4775896f172e1ea43cc8781106e31dc43087150e9e1fc473b86431b2227d277ac5311dad27d677c8ef71dce3bcc77a81b10d8a27d450f89c306d63c0e5658ac9159e2ed62988bb49def2b4c1b582c71ded3bae41b8597197125be77d87df0fba1f4445e883712de3bac32185eb116200f40a981570bb6161c780c3ef097d3bae4b7812f117a3bec3ee87df1dd600b441b803d0c9a22c40ab8c0f17ee17fa775c96f025e0b7c1cc4ed983623b5e2038ed299231d04372496f906e22f477d87dd0fbe32445c7827f0f521ebc3f8886310c20c342cd896f0c861754090802e99230b1c775496f908221ac76b87d10fae0da44b78ed9165e2c5c5378b3100da1a645fc8c9105d13b663eb8369080e3b6458c8a710a6201b462585469dff09dc1cc4efb917a20dc73b88af0c72192c3268efb10c2165c1db829f1dfb206440f87af0a593bee45e8837115e39dc325864d0c72190c38a87350e821d343a78eed06d20edc14f881d0f0221fc3cc8edd1de23bdc77cc2c715613bde55e8ef59dce3bcc1878c4315f638845744ef39dce2a045438eef1505) (ReplayFast.packedGroup 6 0x237447b89b9125640f42e189d913823c0c2a384610812146a81ec13700920444077503b8f0e23ea35ecff30d7a2abc54e8a7b154a2a8454f8531206a311c4c185470b8617042038409080203ac07480ed134e159c4b08a591126223c1d7833b09ee2d944c2869711a1269e4f884f32072261416688d52056269c47a871b094e1e1c4dd50398d221a5c81546bd9fe61af45818af9200e2a0a697c4f32056129c393840509921b2a35ec2c71fe61af45918b3716122c5c29b9035188e260c4c285471bf2170c2e083dd00da019c07584c7203a159c697903789e6408e2068987131e233434e8440a03b258452c8fc69a5f159c2b484f308c6197c4f18c3b11260ebc4e446bd858e3fcc80e853120462a5481a8c47130a151c34884070d7a2a34540900d106a1cec697503594a63f1a819c98514a5408e7f990232016401c596503197ae0fd427184e11101402e298902d139627942b3865f061e13b40d8853120621a5434b9029137a271c4c08c610b86170476a80e901da131480550298d2e1a5434885471bf2101c0339028a06314c4163902f9052318450f502d92ce287a815c4f3205311040038994a047401c5895021858e311c4c2900d0a8e1a44186840716162b8441a873b10c540767f98b21200e2a1a806c2c7188e259c4c282eb1daa1a5434b806f00ce0dcc46688f1200b10242a34ffd95863ff48068ab1200a2be45418af515e62a7418b8537058e211c4588a31107226143488afaa00b2a5c16390050a6240748118a8916460c5c4588847107228c48108b24a04714c4163902315160c5c4588847107228c45178a39165e311c4c189851a2e27a434e86990d3637e42a385c11826197c03384cb204f129c812c8d5134d408e163901f116220e47fb8847151a28c4810c6911309407e16383170e4a06c44238e89146210242008c4712ce26146fc82e70d2e01bc033900aa03b2c245428725108622c45188839130a1a445855005962e2a1c80287251a9540367fe9011201a2b44567901b8c162b32806d00d20332a8c80bcaa10c162a7a806c2c7201a405651890139fee211a808caf715ea182c579500d916640142988985201a2c8c3058b08a01b1a44349900d0c16403e59287e1164d403658687e11615401658b8b050a5e22c44c288390d222c627fecff31fc63ff45488b3315b2401c5554ffd9fc63fcc7fe8ad1159629fc5698a99159e2b34392853110863cfc5188a2f1472311c4c18d17187627a46fc85c30b8215a4449865f00de019c8024ffd9fc63fcc7fe4fe39fe62d2459b8a9515ba2c4c7f18b0316422abc0d8853710860c5c1638a311d12311c4b38983130a1024200854905ce170c34b80430226402e1b98b7ea01327044ec50078752287c63e8892a00b04f407784eb052e400e4938b64a0030c5c54e8aa3154a2a84392853110863cfc5188a2f1472311c4c18d17187627a42e1889301d60ebc54e8aa315422a7c29885670a9219842e1856909f6045c02180af16ca242c0384fff8a6e15a27fecff71ff7211c7fcca2f18763f1a7fbca7d062e2a5a50fc36b143d3fce7f98ff5162a187c5834ff58c1e18545824ff3965a2c4c3058b209fe308f43bd4fef8aba0fa42c14fed8a06143424c4feb84963c927f4c4830912206a7f3ca7d064229827f2cac10f062af27f1cb370e4a2a527f0ccf1005e108c3714fdf854e0aac0d04fdd83ce1c4a7edc24b1ef21de27eccf790eed3f5e3a186dc9fab00ec2848fd38efe276c1264fd18e6e1c227e7c72514653f360ac80a89f97143422f4dd98d3237627e4cab11f8f0ea44494fc19f823f165a28783166d3f0e0aa81069f832d147dd8b369f7f3b9c7dec7830d853eee34986c29f7300dc32b4fb78d6a194e16a88308c9f194c01c864e9f6b1fe440187769f671acc4184fb182b202aa7d7c6af0e113eb616a8831032a0c0a7d5c30506160b540e74fa994fa0c6c5304fa7957a28d454b4f099886180c2ab4c438aba04b42ab4a2d8bca28b2528c26d0ef1291604380de9457002416b8a2a947f00ac0834a3d8dc627560c889d4946b06c46024a2d8b9617a44ed802e94570204514c307060a09ec0e74a27897612cc2e584270aad28962d18a218e76219a50fc2c7061e286e0d882e694231a9c20d89ed89760fd24f5c5a313bf1d1c43349db8eee09cc3bf49d782d60c6c1ea49d584de07324e8cb5d0d4e108c25e8776937706bc5fe49798e36310a013c979004d001e4bc8006923725e448d491392f2244a01ac9df006923664ef88d89357277c4d5491193be244247bca1b11ed236e50d88da91af286c46b49b7943626da4d4ca1b1351256650d8958920b28b448248d5945a235249aca2d12692436516890c91df28b447742d1947e0b424d7ca3f1421269651f89a4928b28fc4a2490b947e242a498ca3d1261250e51e8942922b28f448a495d946a25724c2ca451e112536522894c930729144eb4973948a25ca4a8ca5112a1260652889d484d726041354977930225da491c981124513464f584d092c727ac4ed496193d627421f3ca1f07cd23ee50f88fa831b287c0c64829945620a24afca2910512576512882892a32884414494f944e20a2351c9ed0d4515064dd854089a326bc26843e7930a0f9a4a6c98307cd0b464af82d092632574168490592c20b42481c96305a10a664a8829884d7))) (q (q (ReplayFast.packedGroup 6 0x386c8268b450d461e7c21c86e308422bc2826c6990e5a2cfa817cff3205e2c3c35e8a84a05f3fcc8178a911f8e40d652a8cb31aad40be7f9902f1f8e2954659904d206a40dc58e504da06e2ca281aca5b11ce40d44b98967058e150c1d4830f06d63e841748341067e3b541e680e901da06040d682b500e624244a188cd0d3e08e2821c41b07e940fe3968708a05f0b1c8178a91150e14dc4c29014a05f0b1c81a89850a6e406635e8b1c9ffb1a9436e49a78a0214b22e4c5c915791af67fc90368b93193c19986bd1fe6269c7fe8ff30b9240625fbc6c516ca1e145c445c99fe640bc5578a7b15462aac55087250a6e2fdc4218f3f146228bc4c189851a2e30ec16682cf0ace15a444984fb02860ebc19d89010b920f7c46a503d87620ebc5c55037862e211a817d02f1fe640dc5a48a952077287c5e18d56a06f401c5488d259fee211c1d48d25145d40be7f98b2d200e2a224d3cff3134e40665898a85200e2a7a7f1c0af0cc1269e4d39037164134be41a8fe2934f34bc4d34ffd955a40645494f03835e0db415b8231207534be6978a9697ef14dc34a86970d262aa41d48cdb14a629644c189e9136e2fdc78985c10cbe170c0b48257098a03b45bf4d2f8a6e0b1c6978a951e06261481a4f03858e150c34886950d2e2a3441a83a906d6336c52a8a5314b625a44b988e706823e8407480ed14ba23342d3890910ca01cc18682e89a5f0b1c29b81b11ffa3c0c5a58cdb14aa34bc4ae4f03858e14dc81781b10a6e1a3c3498f030bf634bc4498b451e26287c5ba89651106260413885c1093a1df2697c6930d2e1a54348853714aa294c4f98d1b1306159c2e185c101da40946974ffd858e14dc7fe902ea05b243447a5019a00e2d2a807c73510c53ff681686970d2a14dc4e589e50ace15a40a1865f09da287c1d2896516ca260446880490b853f8e39d88609e071a4c8038b45136f1e6444049a7965a2a248038aa2930f1cd459246bd8d7a0e8c7f1898715a22b2c53f8ad315322b3c5668adb0a62182c4d38ad9062e1c944238e89146228bc2038401188e345c2a4806f00ce260c2e190430b81269e76889a715962b3c29889b71df226124dbced1134e2b3c5688acd0c162b2c29889cb13ca159c2b4865f0cc23be42768acb159e14c44a8895f137a258c78185470b861184204903d125626dc28d49a78d221a4c56a87e115ad261e4c390112002269c80c8ffd160a14bc80f4ffd8a623ff43058b0f201e2a12800cb231612182c58b49a7a0322adc163852f134e182c543903f163d269e1638b2b151240047684987930e269c57c8b3315162c8c5528b09204f0c5c163852f108e28c45178a39188e261468b902193d2159c805d0230cbd269e4d38a8315ea2bcc54e8aff0a6e0b1c18b884714622614348904d1cce2bea4d3c9a7161e2a145828a9f1c1b0c5c0d885312015269e2978ffd1c1a29ec5558aa10e4a210c5188a2f1472311c68b89e90ace269c2b44e0d8a5e383480fca87163a403e0d883172017211c8068a309c1b0b1c297900b1522403c4a88e0ca01f402c34890211cce14bc59d901f15193ff65448b2915460c5c1638847146226143488ffd1cce2c924c3d00f15f22cd45918aa516122c5c163852f130e311c4c189850a92151c2e083e500ce131c82785671a2e278c32f84eb204d001e20680071319413e2a384c70a92019c1f284f3204d261e29782c7139627942b385690cbe198409b904f12a226f42a4854700da019c1ec8463099610344c389150131413e32f84ed07c6408c4de89810b86170407684c5204f413c34e8699204d413e7568b2ea0470f8c27685490a8e019c23184cb2045403e8078a8315ea2bcc54e8b010a6e0b1c768902f209b1a443498afb0fc22bf2807cab70a5e403c5438aa1163e0b1c81fced1207e40ba824c965143d40fe348869316321f8458d500fa01e2a5c8058a7ca0431a443498a8d0fc22a3a807c52f16562a245518ed1058e40068178ffd8d221a4c8074fe39fe640847fe8fe3112629545298a591382346c65989e9207e4124826904f0a6e159c2b489a71506400457f49a7930615242e085470cc2045c02083df098e101c4d3504f961e4004542504d9666400454549a7934e40e453d904b858e2612824ca87163a40068008846a07f2a2459490011f4940867f98acb15ba2b4c54c8acf159a224c81f853114aa311c4c18d1b1e06380c6fc85c30b821184200806f00ce410a7fecff31ffa2c0c57c8a83200e2a727fecff31ffa2c245898a85160a2a7c44981b10a6240845294ffd9ffa2c8458b9037950e401c5504ffd8a5e3ff45918aa5166e0b1c4498a5514a629644e08d1b12ba260c4f485471bf2159c1f185c10cbe131c2318067206d3ff62978ffd155e29ec551889314aa294c52c89c11a36260c4f485471bf2159c2b485c10cc2101c2048401022e01044d34ffd9ffa224c596900b15293ff6163852f14aa294c4e08d1b12ba260c2b385c109e640a235ecffd0d7a411e41988b08d7b3fcc35e8ad115962b745698a99159e2b34298903f188e260c78185471bf2170c2e08461080201bc033904312c2345c52c89e31126223c330813909ee0a5c822d00301dd410e2b38569207204f44c280ef0592410646a8928a07f2b2c5688acf0a62272c4f28a530ace15a432f86611126223c2768137052e) (ReplayFast.packedGroup 6 0x8cc57a9007162e41444c38b1aa0a320dc52c89e914aa25a44e082c71932166c2cb8a6b15c60c5403682eb05d2068c0d281ad06ea419c4788947209e152c58c83f70e5e35ba4a3c5330a6a2332119d0070466296c4738a53130625cc52a8969058e0ea41b5830f1f420d0476a82e9067e0f3407480ed034a06b415a82391296251c48880730a6217044ae83e511a9261e3a09050846720dc52d88e714a6260c4b982c707520dac7d0833f0466166c53385311b2908ce77d8860831b02bc0c6907b16562a2458a8b23154608cc81d8b2884670b1c5448b2d0b1a20dc432900b04662c9c1d48a1f06d6401c4b2897118760d0419f88910b7e08bc3dc879912a21a3c3bc42338e2a0c342c682c7151206c4349823314a62cb41d488910f76261a83dd07b152d420e29f88d4a1030ea418e8ea2a0f72b1c0c6907b14f941c68388844a0fb1e4c0138a16a0f72af483f9006a0eb08e44a4890ea017163441b88609b7b004c6de4e058e6a2cfa119c9f112ce1b1c72082ea831b02bc8058e050c1241ec5968b2b15122c545948aa304660c5c3118625164e0634757907d16490636594831715ca1ca44228a31146e259c0c69075164941ee702907b20ff183c55c507b9c0a182480580af16922a545a58b21155e08cc18b860d0c222d1483d8eaf167e41f638f88451462063451b507b952a0c5c5788729108e28c451b8967031a41d459f50618d3e08d629e8984831b28041638699130a14fc29e8ff90dde1efc48088d5046a06940c64ff983b607645b34e05a01602bc7fc8b49165a2a545a58b21155e08cc18b82c7168a381459f871f0d32211451889850a7e14f4830507986d60ba283bc5150cbd41865a48a95062e2cfc38f8845147227a4518896719660b1c18b854306d636ec83082e9034a2334484807320df05a43304e05952a0c5c352872d20de2bc47028a3112ce41d63969018a0cb163c2ab50198d4a1ea436f81a31b753a9675288449ff3402c0579019155a2a4c5a3831720ca2cf438f8ff910894196352872d1f8e295465988450e5241bc5775019a0ca4062839ca551966404a832d0651f8e295452d89691c4632cc473901315220ea41b59073061e0f340fc8ed4a0e70dac1d48a9104660c3c5a083cd1daa07cc6ec50678a32197a832d0670752224c52a8a5b12d232cc47390650d4a355c1b58a91061e1ea476a81a30dbd41961b58b3b151a41941898dbb20e307e41e6506f9d5e3094669851102b21952836c6e10dba09f40e6506b8f52205a834cd890a59419e38a83a911262954659872d20cb2cec54683171089409e1b99021835a0b9a0efc20103fe05fc0ef500b815e16342e4c837193108ce3cf82331e262202119c7b50d4e220c13d82710dc61de43be841b0a16360a057cff30b921ae411980af16022cac5568b1116960b1c7e3852f14aa29644e08d1b20422572057c6b91fe602bc8058b49165a2a545898b03204e2aba805c0af1fe6402c5878a850d7a2a7a805c0af1fe6402c80cca7b15563f1c52a8cb3063a211a805cff3015e40648058abaa0334064543500b858e1ae47e3853714aa29644e08d1b196625744f4856720ca211c18b900b150541968058afea0c726fc2a34d319a6228ba82ec9e90cbd23ee353879f0eee22044418bd7203902be0578ac689a3365419f40af9fe602bc5798a85160a2a7c29882c70e824144586904f16163f1c52a8a5314ae27044ae89830a92151c34f86a11b2a1704037806707ee233424f875d1ade23c40d18373056e23ea057c6b91fe61d0482884d115522a745518aa10a5e3f1c52a8a5314b2270468d898313d215242a385670ad217042e1865f0cc201041ec849f01d2118c057840d00e2244c4c644d195722aec16390511fe614dc268904f15814146353879f1102220c36e84e1203b04bc2ff4d6d902e145423644d19fe6407435c84d1106a1a9429b8567085e349438782ab03d21a940c78e1a89a314dc7e384d11a391a8e0f4800d031e2fc2268c2c715f63f1c52a8a59138225744f4900a84671724351823315890a664738a5a84673fcc8288b2d152a2c4c5908aaf058e14dc3a0836b061e08cc59f8299168a1a6470989510872259457882e90b46108402f855c85331a9c3cf86df1102220c13d8f12846714dc1638741061e0dac352883510c2169c2d18a7915e205ac009905d168a418448f89691a36257405e8d6d1daa159c34f86a1012e025403481a3035a10bc21a88d1119a1b8436f88f11a4a1c3c5b283f70f02127c28c87b903ae0e9415a823309a20a62830c16b13ce198282fc517171541763cf86dd0a9e2202828ca971fe60b1c8288a89162a2c1c29b83a906d60c3c4498a5512d2257476a868f0346416e3d490598e821b7a828cff3156e0b1c2a19051150e0ea4187836b19b6415e52a8a5314b625a44b988e720ab0ba41a08fa1079e0444021813520a703c4039890d12514146163853707520dac66d8a5514a6296c68d895d12e6239c2b38569067e0d047d083e3031603ac07688d712320262827c6990f762614826ca53111d40be28784569a4b1a9439788350e111a8e2e48ff30d462ab45a38a930d7a2d2a351c6a3155e2a8c5558d25153d1a8e35c8ff3058e40bc5a48a9516262c8418b8537108e28c45178967130a345c34785670ad20f8c1b58dbb05d2068c0d2804111b2)) (q (ReplayFast.packedGroup 6 0x2354495890101e20a441a350ab91fa240447883fd2122235284ec8471462259c8018973058e220c1b48341067e4214848c53500ce0aca1fec53307fa151a4a4ccb312e90dce2de8c9906e6424430d861907522524448909d18c228ec4238ac2a13b0b1c1d4836b0b7a400c17480671586211c51889730682421419f50918b7a25247e34db9998e197a4a4ca5512d2409c80182c714b6239c529897307520dac84b83cd06820cfc76a82e9056a06044a44373858e16f454883a906d60dcc4238891112628c430d861912ce25cc80182e906820cfc0339084993329f41878a7d1932427416390ab0c1222348568db912ea424444283690682039c2ea50ad86661ee4163888311020da477785ed1daa0e644b2827712e20d040738819103a1d3429684ff0bb542ae53e909d1b7229547e3509da1323f1c304909d2143424478f509d8666220c4408eef0bda0e644418277110217b41b4888d0c2a18240d887b9066642844b3897b1f424272850c88304ee22042f6836903621ee4163833305d201b484ed09d0e82206284ecb09213a29ba84cd0a107624262850c5bd214142a63498b0ca14f101c2a650a58e8e21826dcc9691b71326673c90a50c32186c64c4c75906e31d264cca5512d2400c2de8c98a14b223c52d88e7214a0ec484b50a58b7a29f444790a194aa294c4b98a5b11ce4282697c5af1a5d428e2cb849aa14325a480182c707520dac1e68ed505d20d0419f82b5056e06944a4c06701e224a4495894904722354299869f12b9427e1888a5c999301b47d08cc905d1427641b859b0b0215f4050809f020e176c28383ef097e003c5ba90958d6a09043bc437394b6239c529897314aa25a41b583a90b7a3b5484b83732129426e2978568a133296c473909786d6058c1e7437386e60b1c12d83a9067d425652a89692006296c4738a5312e60b1c1d4836b19320f341a082e90066256602180f11256256415c50938a5e2572848c5ed16f9400e16383751b4b01bc1744c9994b6239c529897314aa25a416383a906d60d0419f82e9079a010c07882852005261e0578987193236945a5508f85d2044c1a0508d8eca13243b44da595262d1c2de8da4a01b1a943cb900ca1171a9c3d186e2a113004c23950578d4a403639686de9b4b0c5c58083a9134e336c4488893162213f4304861b203e211438f8729167a3abc5774c998666369454a8b031692179c18b888511023c7c1b4827f18162cdc3cf8c99073136966d2900d15fd415634987850ec92fde34987c317ed40365418317201a186c30c9053908e407e5188a3b12ce25cc4738f21858e0ea41b590529b4b369418785e71102407c7e386091e41302e0d8872518163b52365c1b10d95407e2de89a69b4b2a4483985e71e3e18247e34987815e261c56249a794b6239c529897314aa25a416383a906d641524c3c333130e17245814987858e16f46d28a83201a182430d86190c2a2bcc78f85eb173e407c4c38af90f6a0ea41b59057134e22444be897b12d225cc1748341067e010c843c113210b0a44653505786d60b1c52a8a5314b625a44b988e720a70ba41a083cd1f420f3c0218111056a01cc4868900a03f20dc186831510ca166c5334987a01a182430a8af31e3e2e7c2f685eb130e25f452a8b7d134f20dc441836904ee0ea47d0889114ce1ee42cd8eeb103a269c2be4f1f910a3c7c440500d858e16f41d4836b061e415c4494ee58086414a702cb751105369619985c98bce2214440827f1e4217243cf87b3005e3266090812b0bb2157c627c5091dc123ee0c183408b93179c442888104fe3c842e4812b005e2f5c2ec80531f85172613f85e70ab6157c2d184e3084e00bc1f58ee4815f02bc54b42b39b4a211a119c6250c46418435088d116ca0ebc0c6c7c3112102be0578aba830725dc52d40af858e06340578183152a2d2c5818b210a6208cc5a48317108e28c46238967130a151c34782b3166e36ec1fb81a30f521b8a159c1b1201908ce5818531152a0b1c41b8233166e365453c831500da0acc6d788fb034626f44e3860912a2248c34785c90b2e2bc400980bb01261d043708bf107d2161a47dc531058e0acc6d781a5035a26f4623898112a227942e185c10cbe03a407683e5098a2dfa119c837058e06c46278a790b36218450f896512a21a447024183858e06340578a7d04660c5c64c860f0c36186457a8b1f203e2c5c4238a31145e311c4b38c3b11f6240484289850a8e15241ee806711aa060c6dd5027858e409a842caf50a6614d446a81a51b75407e18b88471462259c4f88841058e06c4392901f20f70bac2a2c8230a8a1b1a64cc6bd14f908ce1198b01163e2d1c3078fc7106e183c2988a55138236bc53b859b200e326459a4233846641fc7e34d95906e166c64c48fb875e22443dc87c311f62c6a627c315056701b46278dae8467294c4c18a55058e0ccc1198aff163a14c4307895d0b86170434780e901da03ac24e9007166609ac5a088fb0f3e220c440877d025e09c415385ff049a13840c886e284d70f94529898314b63654350849f09421d7446888cd11e22d941b981ad056609aa828c4eb094d08ce52a82330c1e2bd48288b170e8220dc4b489c1058e2184431859b0b2e0c345358ae300da0bac17481a5035a0dd46d7854d128e100c478505194aa261e4b48a1e8467) (q (ReplayFast.packedGroup 6 0x40de1b58fa0922308cc52a8cb3206a36dc2a19037150e296c4738a5312e629544b482c71fee0ea41b58dbb06820cfc1e682e904be03a40768285057201cc488895aa06f40dc11950358b7a150c119903522272a444d3c30f134d40de52a8cb3206d08ce1198abaa2231ad4418423384663f1a887c01308dd44360aa805ca20b05542ec505391ee24ba80fc49d0eed383608f8053011508ce561823314fa0c5c81b86190c36150c80f4233a0a62cac5948fc715ee2a248828b151c1a08cc59143378e62334a119c53115120c5c1639037212228c46238967130626142a3868f04660fdc593879f0dc6068c4ea8ed50efa1de424e87b90b8e0cdc448510595120c5c57b85bd220a40dc518896712e60ea44488cab06d6421616382e906820cfc03381412109414e8298fc7130f183c5438af5130e2c72885c79f110d41e61b58340a0a73f1c53e86190c36414c2de8ac3130f0ea418b90371462259c4c34dbf863236dc0368a3112ce41e21bac2c706ea36fa884c2c72165441e48f89e6a0a72bfc18b9052a20b0c5c4238bc32005440e1d883af16c9440628b843508e143fe3c789baa1fb0ea487a40af815e2a5a87dc07f026143e619f8343059e03c287bc4d30a5943d61b890f382d60f3a868c8471b2b28c451acc81128102be0578ac687bb38a453c40af87ba02bc6ca830f07ba02bc51a8d9595122a1c1d490ee946b0f740578d9521ce0ea487990d115ee28d45918d21148230ec449874120163fca868c2c706ee34845238a4112d230ec1748a35112601b459190d11fe543ce1bb8b2918162c8c6908a47148232cc61d88451122224c38a871f0e521ee48388ff315ca334c5924d9587ba02bc1d490ef1cba211c58e8d9521cf31845268d209b2b43bc8478a35162e365453590e721a936568778d21148230ec66d8d95160943c609480e4a1df183c86a50ed898a197a875c13d009203c21eec3dd158d43a60a181390179368e348871b0d8d0f762de80af07ba2a241d4830f194f0b1c1bb8da3165234845238a4112d225c461d82e9068222444498cab0226010c8668141194d368e6d18d2098f3315c17443dd87ba16f405783a921d22a0c87590d5061a18545428ff718f22a42875d0d5211e0b1c1bb861b0c3234845238a4112d225c461d82e906820cfc4488043210943a618790e9211f0b1c1bb908ea1d316f416383771a42291c520896912e230ec17483411126010c30d80f1125224348738072a11f3db45238a4112d225c484750e78c32186c16383771a42291c520896912e230ec1748341067e22440309084a05b40b403950e58ada159c0268098a1c71d3455950e18f762cea332c5170cc9437e259852ca1bb108437250db8842155a86cced5204e435e0d28b7ea1a714ec0248568a193106c2ab4fa5925603c21eec0af1f4a2a5418783dca18b04e433043dd9a42291c659896913820b1c1bb88471daa400c81382e9146a2d240d181a500ce01b459b8a791b2a2c4c2978e0312ba0fdc1ee868f0dc223343a388f108062bc27d2c0af075243245448fa5218a0c3c86990d5a196224a869c2c706ee05043148341160e25d44b482e9146a01b459190d19b2a29b2862cfa51512431418790cd219f432c44850cd858e0ddc3e187c705222c9c592833f0d5a1cd44ba897712d2293476a8a3510de068c7308b22a18b2a242de830f21890bb61638a47148225a44ae897106820cfc0c58761047200840d680f100ce0bb2862d0c51956432e46f8a52a18b0ddc47b892b1a420b1c5238a4112d225c486283409f4b2a24163837716520c5c6058b231f4a28c45178c8112e630ec437833f11221e043ad822f0f7241c43bc8b26a19334845208c3b1126186430d889106ee0b1c4b8833f05220d045238969138216f486188f716ca24ac078806f05da15240c090b8a18f01bc17650c5858e400c174806701e1430e29a80670a914306500894e9947189c65150bf89f6159a68ec6271a3a33da6dcc6191b7102be0578a96a17b20d438950bb8d262aa284ec06b017d416e44288830f6a2e7a4bfc8fd16ca42e4159854708121004478806511a124b639b8cd287fb23f45b283fd21720aca1fec06b00c623c41fe88d08d7b1a5c34a88d086e7185484d40af815e0ccc1b98b2d16562a244968af70bce172478f8b290c121af2496cb2d15120b1c2de83a906d60c3c4bf892d143e0ba476a8b2300da068c5368d95160e14bc84e889114aa2574347905aa13b1d0470d90718d4a1a9c592896d8f762c9a496c30f06d60ea4163896512da259c4b88c3b18aa25ec1a0833f1122224c1e78141052213f408888fd11ba24b44f0816d1b6218aa4bfca89165a0c3c1b583a9165242ec6dd897f14aa296c65988e720e125fe5448b2d16520ea4187836b18162c8c44888930f5213f41b58847213a28ec09d897ea177318451d8fa486e70dcc56250b98a6614d446850b192da31544b58bb7216142de35386dea16b1a94692845317e142b60cb824c930f42b46dd4373930e02bc1b98ac6a1670dac66450a58b5e429264cc52f16250dce64c837321663fdc54850b3861e0dca858c4070e4e151c4118bfea15f0a2c14a81faa157211c5188c47215542b64238a2f1876224c30c861b112228c44b3900312e6311c0d282c7215942762de909ca15b424485685330a8e0f744c250ad91ae) (ReplayFast.packedGroup 6 0x21843a4832aa43f439c17450b180da42c290ec82b10c1450e0d887272285338e671886ea43742e45b252198fb60a8c385521783d21c4a90ac7c111f9484e3c6886c8a8b010c07742e585ca1512908c7450dc9483e30788930b860e8c0738360a41b0f6c252520b9c1e0d82626c5311899431630b90c4a41319242e94c4d80da3132903c951145d425e1d39096a40b0ec47b5520387a604641e65201917622b28ffc4cb1c0547f68fd83cf022e37e28fdc11b1bf147e62cc8580a3ef06ac85c51f58c6622c28f9c1b306fa0b9a8f8c2490ef147be3048fc8a3d732048f5886ca3db1f3c49651eb988e261435d8546a3d31f643854df18e4a06c46f88844a3cf056c0aa8362a3cb05ac1e7897d196637b2499c947126606d28f1c0e501c202840bb51e18d2a1a5c46650b1836242c41755143880e2ffc17588232285477e625854ca3bb166c8edc32910c9476601c8458a3af1a2442c8684997316a465c51d581ca03840a58176a3a705ac6d891d1937e19828e7c03b076d473652591cb93d238a28e4c6f1238f025c7fc51c582a6176a8e1c06f238310242008b7ea37f254452051bd8a1217628ddc0db2373053c0bb51b78c2a3f2243bc78f070621da738c5890ab51e8e0d98e708f431e8c3d0802ea36b021c18251b3805600a43db51b186d20c22753cea70de1340e6818470a35f1d3424d51ad887610f45b351ab872a0e5c0174c01910622041ca8397180146a644188810dbe04bc69c51a787220e4c789802f09c622028d2c4e3005d468e2b589851395468607e85d8a33f291c437519d87d2117a8cdc2b907a946663dc8818a32f048c1b25195905a0d841b382710741464e1b0827106cd0a361468185046d46466548365054a3dd28c7c1c90dbd46361c0830f0362462e4f989690d8a462641282e6944f241c2ee8e0d0baa289c2ec5187829e05d289ed13d0d85461634b918385922572763c6ad1d8d46061c3878f10dd45fe34b82c9130945f65c49174989b0ddc1748c4d0a9145ee0a880a4a2f31abc8bbc6b1001d45d627c814716c9018603082cb05d145ce1c0831112d227cc17782e700d2018441282c90d8a1b1c3c6878f07f62dfa8b8c55b0aba04bc64b516f8032125a8b6c6d70db2139a7e9c82f1fa545ae3928844a2d3107417646238c4633da605c3171815459e3e7870aa2cb14e446851638b06143467c5161884639a28afc623111d457630f8b08a2b714c42e1515980a2022a8abc8c71109455612d833ea2a701b46db8bc397860ba212dc18104b608e2730c1a31cc1454649290eaa29f29044c085c0a29b25dc52640e981da03a4039514b98aa257a6d0c3111b41452623c83e9084d241e2ee855a8c57241c315514787de141c22b51459c46346c8995143989a152a8a0c43915bd44fe31d8637007944f65db894e99131ecc644513b880611b289cc5f10ab544de01389b8866f1a9419b49dd91ee2d944ee862b0a622e2489ac4030a8d44ce21c91318dda208c2b3512f906a1cd4433512d863643f2895c37b10e144a64f38f1b20ce23c2893c3fb11a144963c5886ea2470c6c0b583d2a2431a740ec86eea23f155c877c3eb21ab13542134ee59dca2a5a866ce0d0abd432e1d490f2a18f0ea466d508f9c8e199a829c16b00e53dce3538f730d4e1b8c36f87f90e862d7421250198a62151a772c033158d10c62189116994f108417649df80be157a176c58b0aad07de2c7855a815f179c2ad4033858e02bc01982ed1512230c595837707520c3c0fb8af72196224c6558891219a277c6908a47148229344b4897111ce400c1a083cf0282414c0b641f7861e0ea41bb82c71dca182465385bd1fe620dc2c6857d085e34845238a4d12d2266c4738a1f05d230141e68b2300be07e40fb855d07ee10842378ae49dcb0ea486a49df86ee0b1c8738ee4934f16bc4ef42ed94fa40641bb82c7134e0ea48778ab51a4229044b88c3b0682224c655889102820b1c5208971067e0a441a08a4712d200d447b8b65129624ac1768535217203c40d290c69dcb0c546d04ce399c60ba24d3d01906ee0b1c2a189a70c1e186c1d4911f061e423c6908a47148225a44b882e91dca0d0288fcd21062a447652688e721e93aee3e284371d7633da4d3c543075243bc4d38892a23710842ae51178a72159a889cd211c8e197a884c835157d44161889108a1330384071812502ed41d62cd8f34a0e714bc2b34a218b5e28825b6c59716d9289641a8a24a06b26044f150278d22257280ccac50066230c0574f219de238342ea4ed58a0e12fa4c3d1050ba500ce057803310d6232a488c7970db908ce1388778806708cc52a8969196600cc5958a8916520c5c42287150e4a1c7c5919019164900ce119907315220c3c019426b93aa1df2019c033015e08cc8398aff168e2a44529898314aa25a416390031222261c58e8531130a17042e1868f093a03b4075826b200e2d04599879f0efa1ddc4ea87f90dbd2446119803320e62bfc84c8a90806708cc2a180330c1e24448894033846640d44888a91168e2c7488b911b16760c3c2a18a5b11ce294c4b98a551c4625a4163902707520dac84b8f2106820cfc1e68ed505d200cc07480ed034a07e40f980731bb241d288dca9114aa25a41b5830f200e3b5459981a31c371cb43528e1aa2332d043498b32a22f296c47391158752))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1249cc93903b9357641c87d71ab94e8e3e393a191220a4c9c4539f9d22210a764ce231d914e76005808aa73714bc4a853999ca222429cbc6611c8e21b29cac5a7225d273630a852f13994e4e8d7919d09314e464b382eea71f1024744538d84c609a41ea538b899a199a130c2610571199630c8664a7131a44377526d862249b29c3c7830d26372c362836903460c0a9c2c18f039d4e0e41b8830a70308b4115818f03a54dfe1f78458a6fb14dc30f8da6a6f70024083537991264dde0a18568a6eb14bc7445373870a21c29b8c5c110da12743c08776a6df101c744536d8e5e218a9b5d1eb08194da621c91c9132d4d9e04b86290ad142fe27e90be9947345c61d8ca2a6cb070c184536387561f1c448536194aa294c4e08c811a82151a9afcce12489278601389e0a6bb0dc4437535b87060f329acc4bb0ba54d5e449888f11e20eac1d6921499f70c648a9806d19f54d560b08660a6a70fc422c535187e2117a9a7c26307994d3645d8884a697210c5e286c6a6931e646e753479b2a210a9a2c10506c94d0e3c186c4a6832434038533f86ee0ba299ecc811ed94cee2e08759111d4ce603d85b8a66f3a544365137a26e146a99aca0114ae3782999c52f1d554cc61b482eea65f16bc2d18090a65b49541e7532b87da10aa994c1050bb14c9e0f78226a64b0fb4213532393e2272a990c3ed256d4c7e29b903324cd4c7602c8830a637017c159531996ca0e0c5c44d4187ee3504436471190561c4298bc78110354c5607180e500a202aa989c0870ab54c4624c919d09354c3e1f78776a61b00d449e81dca6170b4c984c3711561364e39381b11b26287a983c38f05a60d7a945c839251543565ae90d4a60b04b46bf800b01194c0e125877ca5f70c1c181812b25f54c06169830325ff0e2c1c6802ea5fb0b54355830706061b7c370812b09c64bee13f802ea5f31854447856709f6110297bc2d925eb0b6c00752f3876609243f488b510561de2978c73d18894bbe416836106ce04bc138802ea393300c68b91310ace15b43e288230a7214ec8e451319806345c89852ed864a0c9c00d52eb8b66006c24a52e98d561b8a973c58d0aad4b96272812f005d420e29e9082a5c70b4c8da4f93907a1134612892d1f5e027c8bb45858a561cdc41e844d0b223e4c97292e725c64ba4215839d09c64bac976803d0c761a140a58584a5db1f6431b8512a5d71f6c388829d10354ba639b844d0b224b8c973883d184a3abc0ac8637007a361c00780510ab54b9e9728737089a16442958f9325c613846ba85f3184a3abc01781590cd618dc01e82bd1ae54b9639b844d0b2214ac9718499107a1a9419b8d430e1e1f6c01e863b0b0a0284051801b03c6003a971c83d1f5e15f43ed913ea5c3260c2e0915b112613dc09f804302260a5c47b890116ca24ac46a86bd01de0b344c24f3f8c1e210c5188a2f14723cfc7448983187627a4204840722b6224c6dc865f027e0a5c7a052dfa5b617dc7868b7d25bb0e4444152db910a22041c98b7ca5b314c45af52d796ea0e5c442518993e625a48c486c6a5ab14ac2ce8682a5a71ce4968c1e50e15375e3c68dd6a59f2afc884900ea59b419c32f86610a2e04645c552cb8d522836355800e92ef1a4c3c382310ece0d0c4bb8a0ca5930b54963c2d7001d4b164488cab24b20a2c5b252c385ae1ab441682d5001e0b4c7e983ef0e121c4c960c73903d14afe0138a170f2146f68de85d4937f01bc83789bf1bf126a625389a912554af6095808aa57712246bf511787b2445a95cc12f02460d8a95bc4e3084d4ad630f888ea567169404552b18b4a0372957c4d50979479618f91e4a55b048408352ab8d322572954c3951e254a9e137824ca54b048c0844baf975e0c22951c6ad10721c4a950c30506120c940e7529f8c2a197a94ec8bb11014a6e0ba8688a5331ab43e7870c83f71a4494b9295215e07ea94acbfd13764a520fdcff916ca07ec1318b88a15f076c85786eea52f06bc94ac1a716fd4a4e0d582c905d534f669e854aa52314bc629c06d18a54a3e8738c04a51b1ab43f291f0a5171f8445751438fea1a22629c727080e314c8a1528986fa06cc177528788724a1629b860b0acd4a0e3228580a503025c310909aa4ff1c6c21c8407221d25e61b582c712f146c68d88f90a4fb0ea493c527b871201a417746278c4e33da93ac53724e9450e0d89143104a2ffa93cc7bb112149de28a82b110351a561fd86950d8d49d630f8568a4e705ac05c52718f721de2937c163171549b691388271b5d49ae2cf88bf10c949a61d68b8aa4cf187c44952658a6e182c2b45263917a218a930c7251085497e2e9925d8a221dda92dc7e70c8e22d292cc1390276224a92bc8b50ff222c292acc8112f5494e1658984850f0a4c1435251830e05fc1734287850e0f32927c66709de146a926c3f916fd492e1c78308a493230c63b5247907620c2922c5310a91490e4648c76a0430df4810524187660d7a91fc37d05ce48f612f83cca4771f5c45a49358b1e15720dbc935036d48e627c86eca46f09243bf5235855a0efa919c24907660d9a86bc1ad21ad36961bf8da4a463211c658ccb1079d10d631384350acd48be4638deea45b052c055522b8e7a219a914c40111a9489e1c0922580da487a911c86510c21d3c1954c4b80da312c6d8522190ca) (ReplayFast.packedGroup 6 0xf246688cdaaa6318545238a41149632cc61d89e9108e336c1e28660aa5f20444018280a34b3bc4973812b23492e362ea85d301fa2e32a96ca471a4154ae41b858d0af93dde1c88f76a69b17c49a6552991763dc2a93c31f14c1461e34691870d0554966c88b7b2551548e2d1874d1d9d4aa644192a91101418e2039063283554861388250aa3f0d1c1a182cd059e0dec1bc8b7eaa3b06f4370551b8f763a6c6ec551983760c0aa8bc88516f62202649ca1f0d22324a817c70b205e1c3a123c247007954562f8929caa271c4c385873108ad54463f688aeaa1f1f0c5c5550d901e1a1a497c36502a604220b6c92f02d9542e3988d60aa13221ca83c3932a0b0e440175503910a22041c98c88aa0322e4a7fd4fb1b2253f61c88f12a9f722e496d54f9860638ec18452df918e4b7aa7bc8911956365a9a7c269269d48f6132923ca9eb04240178153072253ce11f835ea9e30d64a4654ef861a0c1c7fb54ed8fa653ae3ea803ca9d353a435986b5001d53a63bb877d054e539e3e9803ca9cb01ec9db54e3a9c62a2c38f8b2ea9c71c5c3928a8ca54b0d941af8153254953862979207a40e211aa6fc71703662ff413482e6a9bb112c30054db963e499c5a554d98d221c5c36154d78f321deaa6aca4118763f1c56354d38bd2179401754d18376003aa67c087299b04a42ad54b7810e52da9a1c6932685532e13d81d2a9930c4403054c7a356220ca62c27d0611530e324803c9dc718243058ee3116153063c18d9ea97f07248c786e109c64beaa5ec5771f9952ee4159486a973232477554b7a36a0c1ca5ac27b296704bc1cf54b1a1fa49549ae54af8cbe41bc89b54ad8d52003aa55cb750ef1450e3f99142a953142ca53c5db1866174ca52c1232815528e2c094a180a202927bec15b1ef9527e21b851708e15276416882f0e1e3ebc15581e8a937156c2af859d084d52662f785f3005d525e2f285d8a92b1df43bb82a70499523e3bb948f0ef5524e41588a70eed52463e88fd90ef622bca47c6b5291b0a94126548b8bd617b48d58e04a5af4b5c4405489825a0c12a43c42121b61b743708c4309ca521613e802ea45720d4915510d905e056488654838a0e0fbc25e5481801a12dc127547f896600bc2f1947d81ee1752a3dc8350e7a1c2a60bc73f182d51e616c800ea8ef1fb445a4f3f8e2e14c479f540b82a2502aa3ac68710121a12a39c6911b5951c60928174a8df09a495f546d8e46101c236546b81fa0d92a34c4490af9519e3a88498a8cb1eec55453f98ea24fe2a31c07b013e037aa30c94311e115162e385c102821512a2fc07f00b951761178280a8b70af440e545983ae4e22a2bc69316bd5156051800ea8a7055c02e54518f02145440b544f8c2a38442978a5514a629644e08d1b190227a47018df90ace21b4438929f0812046c21e878f226d4e4e9c9944d843a006aa25c4ff21ed512604e800ea88f3b9454c54459032510e13682c2a883013c077543f8a5e14c454f8643154150f62cb9320a87739e4695935ca873270480c543783c608a2a1ac5930af9508e2039422a867261452988989c9b3934766543184f60d7a2b7c6291126050c2b7542f88721eec689542da6ba50ae6958fc6a85330ec4c08893111e170414b84f71b2d3ef63498fbca84f12ec22b5425880e10e4a11c7191a25508629789f4a83f1d342d48490a83b135c25f541b8c16197aa0cc52f282f46fc436541595a606c453f4fa79f4e29f2a09c30f14f950460ab83b6a81f176c2e98123020d50360148606a817015c083540995f6501e553926d14e1266e4cd846c970314cc0d58b80a80b09141af5403873a176c2e9812309c2181a8e8c16b23a236ba939c06d062249caa00c12b07414ffe32587e711594ff68d68566a7f7125c24c84db08554fe600c822aa7ef0aac01e5153a2c2298285ad16114d1408e4119022a05314bc8144d9f8e32367a858c31521613f3e18c915280670b7c0194fbf863a3f3a3d1c72f21691c463ab8fbe8e1b1e1c3d146018e221c322fec5fd005618027b9c7971ee500ce4458032a44f1c747554c4d858e31326f8c3171be142d619b90b494670c7c5194979861e25e28b0c311244d40861879020a0731eac8b049bb8e3626ea815c3df20550f961f290389fab14447ea4de38d32378a87fc71b21fd335e41d8cd6a5a71f6c9694a21906a28827eec6b11fb94c0e35a9302a4d720cc93552a38fc24a8a9fac58922714dfe4198ac6a0871aa482150ad854642b2990c50726fd1b463689320a54f0644953517b80ae45ea6b0cd6100794fce2258fd0a7e3321442553ef80be15329f6c9af16c94fae16c88309b8b058c6e253e990e2198413493e7a4b24b329f2cc471c054f8e3c5878917154f8669a85b2a7bf063c38753dd93aa0d7a9edc00901154f663a0859b1d9d4f5e3a08ecea7ab237c4e553d38c3233da9e8c087279f0c8c18353cd80aa20c25adc45716b54f2e1bb886ea79328c49e3cc8116dd4f1641c8830a7871cb438553c1833207a29dfc18f03d1367e3488d9e99830ca466053bd833207ba9ddc191039d4ee61c78886a76f16942ad53b580be0c2a9d9c24b0ef14ec604383089487290c42153af870246348cf4f65988e27c47b253ad864616940438f8ca7571d3c76753a9879e0f5414482b89ecb3d942a353a7930617029d2c69702fe)) (q (ReplayFast.packedGroup 6 0x33be2ad808719de2d1c7518b4a99df33bcb058ca5994a5982677cb3316922d044498cef268559a68de96512ce200f415282ad2cd21aac21084230ef23b842e9803d2cea0ee2b3bc57108ad59d614f82ad114618ccb39c52d103959c60ad966f82a61752b34d6552cd159b64f986c6acd70a64896562f94924d72b02cee72c0a224cb178a54acd300dcb2880092cd212242ad964d2b5159a601b800d0012109c01581072b51599e14f82ad2bf5595635a965aaca346f400696512caa1aac36c9665007a040c0ad85d71dc212ccb06566585b20aa4b31c2450341597e1da803cacab59448de800d07ee0e7421485d30e6e1d340ad803d0766597cb2a5661aa4e2112b2fc887069a1762b2ac7510e2a0e8c98196210c120b6487081a30bb20d34b05889314aa32ccb0b8845061a0c0ab05cb4b166e582cb2a565da4c22a12b2ad26115295946b2a87432ca1596e15682a50ef15946006842b073a00acb285621ac422d22870cee70c121c5487086c713de2edc61d8a3711262a549308b48a1c3438459b565993de2edc61d8a37112621145a45657853e0ab4451881cacab0034212802b09aa5946b28965382b6054c2eb56518012041c2ec564f80760ef2b26c11f020d592e61d92789bb72c4c59f8ddb15e159265a58b432a362cf28ded1bd2c8f00ec01c83b6ac8b12242ad564390721c4cb20c199106134f669e8842ac7f03840718125011d58f634c86eeac772c9456a8aa7206e29c2b1cc52f156d58de57e869915f558d6566852f159558ce24484790af958c64218b40ac1b1d0c21255d58c8e175a8dec03b05b246f41ac95d50d561b643a2872d2bcd575600695d50e9a109c26a960cac5b2b1cb168ee72c5f27cc71186c72c4d58b652a8892ac5727cc71196272c533b9cb11562796622c245978ae72c4b10e46f156238d8e1c4455481b1151d58665a08b331f7a2d1a751cfe71d455756aea96192be558865a08b3316762d1c93c8cef0e21587e5a48b4b1086582e5e28fc0a1c33b9cb05961d269643845a0561d96621eec5975619a37a03f401c800d0c8e2dc4255850709fe109c244848d0ea23a14b0c961b91821a0ab0cc02f02ee156c71d93151c1a06fc98056179fee212ab0ac03b2bf9583e5a48e8916055756b0795d52be5584e4218b3aabc72d245a58aaf1fee0e0491855d58e86191c3ee95e32ba958465a0951b1675580eb018aaeac1f0e74b06cb712be5582e4488a5513e632cc363960990862ccaafcd5f9167957d6afa8b4aac0f4d2c59a5605a6962cdab00cb3b151a5804597560396922a5459b960183624d2aaffc89314aa27cc659884316821c4459955fd858657ee465881cabf32c9459d95f787822c2aafacb49152a2cdc7e28df1155d57ce01d95f180720efaa8cc3252a3157be1928302abdb2d2c588861516555776aee8b08abd72c9430a8b0aabd31ac45f355e783da0682773cee716621a6459755e59626380c58155e38db21aac16c803b001a20c42e985d5107a12ac1ac842503421d2c0f655e1961e185459455df9a92224a37fc6ff0341577630a8b22abb720fc41855d98d264d2aaebc5d7069a221aaeac6d90d560b64006842509aa136c2eb851306b2116c38081a0aba728c4ae8c8431585335641c8cd4ab9f0e4c01755cd8906572e26d8424ab9320f42c155c781fa04ac1b255c58c8a00f2ae1c4e50eed570601784b31fb156fe16987790f363de4aded2ff28d556ee15483beab73054402b80aaab6f10e4297846d133e257a4fdc71713f64e22adac2db06cd331618c8cc4ab6705843308145017956c60ed95af8f7e1bbaad6c40713e2311c6e48b8197fe430c2a68b810a8d56ae5bd8884a4970b4c92555a9a37a569e77085d8ab4b4b241844c798abe017c63c55a3903a205c14d826d0e8a0b0aad0c82b1fb23de486a559f9c06151c2988b04a86f06eca1b4d638a56358aacec745297d55d62ce9574ab370b3c4a855998afa2adaacbc7e1116956569648830ab27017c0725591905e0c1aab2c6a503c65592ac7c6a50e121c4c39981e8ab1b163c989558b8b1e5614043855b09c23c4c8d59589838a0c2aac3c0a1007956160438934ab07027c2c355818d4a1ccc3855547889a551aabfc7810ef23f92abecf051d5d3e4e39b8f92aaf722e4a925579880e3b12abbc6391d59542e352950aaaeb1a943989486aae7040c01e557191e255be49280ee977b1f7c5de54698b1651a2ab6c55d1886022aa6ec73f29b9480631e9200a9bb1faca6e4d3f8fae34faab5c4bb0eed55a6229800eaacf0e041e755658e661c3aab1c6b12ab21c4aab0c4530e25557e14f881ca2af22045bd915697bf14440ad8bdeaabb48f415b8200a13b059484e555b8fe22202aacc7d90fb600f2aabc81f102e09e4161555589765252aa9c45500795546020809aaa9f0dc487a8c7f12f555363f388b4aa9700bc2118556aa932b9c5778dcb15d532f6640886c81770c84009884b197a02ea0fec321002607f2aa3c73f0c0155162808456aa871684a4c855aaa83007c2d880e0a8ff18d4a3f553f8faa54f615f881aaa7706640c98226aa730b5400755378a5e384aa9ac77b0eee067c12652158f86485289dd1ff2275489e3dd8699244d54ce0418304aa630e3c9dc830501062df21e0c6152a6221c41e08847145e28e461d89e91c7a336a1e0c6150782) (ReplayFast.packedGroup 6 0x5b6e27096daaabf0ab4aaf46758cea0ee2b6dd0ef2d92109a751c57f2816176a33ac3bd0cea1774b6d86472cfe3a8ab75c74d084d5ba606e832aadcf1a3c3898ee6adb70ef4b6d800b07d65afab6dd6df077a138421396db076d5b965998ad916822d1cb71c7832c5e2edc38856e1908628c464088711656479453b56df8072054cb6ecee10bb55b6e1de8675090a17a401d8037055a0a7c77085db020e5b6c39b8e36adb7227440e4675877a0e74b328d75001619d42ed8ea307715b668d58e9eadaf2be49ba8b32adab27dc5db8c55146e5b464218aff1c062c3ab64c00b2d7f19d42ed569596022c449ba8b469d47056c45188ab0c8e5a5233ac12302a6041a1decea30cea0ef4b5f86cd0db2596cb64841b2ce25b44b69d6bb001d5b465c685d504860d343bc96cf8ffa0a02b64d6bf0e865b3c0ad83bd0cea5afc366965b2d6a5b22b67d6b32d7d5b2e97f8308ad7f5b2cb3883bd2d9e5afcb5d86751d465b44209800eada343bc5ef96c0ad7f5b3c30496cb077a19d475183a307ee0ab41d982a52cb65afcb60868f105e041425990ef06ca539497f874d0e2a1d445619661145e30ec4499602ad9f3a8c33a83bd2d9b2ee49ac800ead970ef433a8ea3073a594c99485d32d7e5b26b6096c78a2200f2b60c77b06b21762b5fc2ad16ba003a1dec3bd1d4659c433a86cd2cb65afcb2d8c14ad7f3f5401e4c15982a00f286ad6b52d7e10921ded0d52ce20ef433a967121aa2dcc01e56578ba61754877964d2c89435675186752d8259c415696bd21aa1224242855b2c9a1754b2b83b8ad8b27cc3638abcad872ccc36389f12ba55b061ce96532d7a00f42e98fd50a224cac016948ead7f00b4a4a56bd855a3fc4a47562dab524e0e082800e9c4b389493c46759d4619d436c93832d7a58b2b45cbb92cfa174ab16d68b2c5a0efab5ec03b054a0a7c77093290bb2003c1a680fd08325ac2b5dc03d0a124ca2b45c3b3175a0eccb168bb92cfa5a2ab5cc2d71c7d30865a08aed16762a445878a750d321eec21c8c2098472d245788a95155e2cfc5898a79087233140098c22acdb2bac5478b39161a59b453956b78b0e15f42cd917aa44f14bc91356b589aa0fac21256b38ba613541f5960ca7074e0c1dc56b1850200bab57d10514ed59b621c910eacb32d245a08aed161e2cec93c84391c4a378a9c1d383115658b432386332cfe228caaf83b6ac5b00e47709652a0f30b1c83c50338d3240cc93c53838baa174c0a991cf1dc133be30496ae8ceb19d4b2c8ea32b520414b3e85d30c120d34443835701fa0d64b3883a307ee5ac41df92352b7600ec14f800f07d2104c20b83ed005e0a049c1865719de42f40d187152c595816b368a5499df068c30487152c0a182438a96a90e7233bab02d6052c4133be0d18cef03a14e0e317967f270657eab58c3b32d155abe1fb9684acfb0fac00756598cea59c4b2c95a911025934057848921de59f42e956ada82a2a62a32d465154d5aae5998b41168e2bb4a17cb0f16761e0ca1756a7966e2d2c5898af11f8a2cfcb52c4391a255a8eb52855aacb319d4b389659077a0ab414f96a300765a9cb5495a92c9a241ab54c66d0cde2072b53d67f0cae20744658ef12d4b5934ad4566bacd63f1ab51c03b2d433b842e9569f87d2115ab4ecb432d371eec59e5699acfe207442c88caacb356a40a996592d2f191c45588a30c6659fcb4ad55f00795a4e1918304acff121426d852cacb319d4ad481532c9a174c26a83eb2c8a109aaebc8110ea207441cd82808ceb59fc1ce96592bae220445186752ca60efab48cb0f0f764ccab47cb37168a1a4cb015659acfe19d4b2c839d2ca659943a6874f085210b401e83ed005a17642e9851106ae2134b46c2c310395966b4783a307ee1c54b43839d0ba5582e5e287108ceb59fc1ce96531d460e8c15683b3054a0a7c2ec85d3020a0d3407e8357001e221c33a50e186262b0a33ac3ed2cca0fdc33a8411005e0a040d1874d0e6e1d4487046758c121c5440e884d119618bc33786752b72586418696590e723b9cb10960b01be017c55a86092bbe2cdc5a58b131f8a14bc4675659861a007c98a8fa8ac3359647e0889314aa32cc4229618909b2134418567facfe5a32b47c39d2ca65a2ab46c39d2ca60ef41ce968b96e200f2b44c4392a6d5a1e3049685ac3e224c52a8a53196632044218b3316823b345a35683a55a221ab3fc39d2cfe174ab26c0532c995a06b0b8b32acff0a7c1569665103a59f645183b8acf7160c32b5675966e2c0c5788b4b167e3f146cf4fc19f822d2ab34cadb155a287c5494a3f885210b40058a3eaccb121426d842cacab4d2c55e55ff89b620728dec02b005a0e7a751d1bd2ce200f4b3495ff2caa3a8aaffc6ab0db25992751d669237a59c401e83b32b520d344438ee10ba6182416c829f055a0e8c1fb8ea32bd257fc38a874f2ce959e61c08aa4aceb2b145638893157a29544f99628abff0034aff9650accf06fc14056518e9a207426d8426abff216c4268fac9d4759a4ad4834d110e46f477085d32ce200f41d983a31d461c5456283f70c1257fc563560bac1632945a5560baa4e5984b2c8a2f19423f02751c7372cd246f4b289671007a1ac4b3283b32b520d344438ee10ba60a7c156800d07ee109c01684db103a599c33781a30c120e8c38a873903aa))) (q (q (ReplayFast.packedGroup 6 0x1f7c457973d90220aba4a4cad316662a941638371108625241a2573bae5e5c7cb9ccb3315f24dd4584572f968236649f8571f8f061c44b86cbb7146e58bc4218ad8a3b30d2433a90ef084e10a43aa802b09b61384a4b8b712412174c083803d0fbe0afc40e889b1c6d1be659a8aef167a2d1c58884392a4e3bb233ac73710721f5c8778427085222bc45a802b005a525c40886490c8e041c75b8009007a094c15786f910610ef6b7788711d9a36621a4d1d90e8219d48ec971f07da0ef4b9c94d30bba5b1cb6e83e907d65cbc1df874f053e5c3442696c506915cbe1d9972f17562f74282803cae7347641de84e12e671d34216572d8c62144ab8fd1d9077a1384a7356ebae3e54aab62c2d32e65539e3a096ea91432eac4508512a3b3476433a96c72dba539c36c83bd2d8a2e7c1c8970f172e0efab87c2a5053e0a02b62d4e70db219d48ec96c72dba0fa41f583bd09c25b142f1802f2e1e176c1ac834d0502204cb9656c5a9ce0ef4270867523b20fac1f496c72dba106cb6283b32e5e00f428185250bb6048c30356c787da0fac3be965b16ba0d642ed815b2d8d5b0e41e857c97570ecc5d554e7a3b20fb41f58675077a539ca699655077a539c2f383f70cea47641f583e90bba534c20996dd2d865b16465970d077d5b0e38a83b32e5e00f4409880f0a0633542ed87551dce0d641a6828103460714b619607ac0e5b149a58a472c43348455254e7a3b20fb41f58675077a539c5cf96212cab090c3be5621a9ce19d41de8b9f09c210b439b966523b20fa41f583f72dba0e44b978715077e0a9414f828103462b0c7739654a9cf0ef4270842d0e6e19d48ec83eb07d25994b97875109120fb41fb871529ce500c2ed85e306b200bc5c19620ae5b54bc140955f0ffa5a1e289803cac430d5c1a6835910620e8cb10883f1dce5cb455e829f0502068c3638bb7146e292456292611d9a2a3aa73c67523b20fac1f496652e5e0fb41fb815b2d0e596ca738b5cad0f0e8c38a9686ae5f0ecc1da803d0c8e1f7428951d9877a13848ec972b8e8a1d44213571f8c8200f2b6fc3bf2dbb056cb6f55d3907a543e97b8830a15342a45844389ac2e28c45178c8118762b144488893195621b4438946507122b0493c92bb0c362c9295dc7892a1d47661de971f0bce19d4b9586d90e5a108436685dd2ba6534c95d88cb2e1a47641df883f0072040c0ad972f2db94766b9691d9077d5c3601d970cae6f28c4b9ac9f12c515cc68bd857eae570ef427084270e6e12148a495d32e3e534c2f385550bba4aec33a88cb2abe5cacb96883f077e055c081815b2dbe5cc4418972f2e670b640e85731905e1ad4b79572f848620c43bc87fd06915cb61df815702b615fab95d4d32e4b0b4c97f96cb04de06fcb9455d3ae4a1d1433a83bd25765c7c1da97250842007c2ee85e902ee155427086d92d960cb407285e729a61c54b958aab168e237cae9572b8e2a19d41d9872d03da1b6436683a32dc20da497b88312e5622a4b3f881309fe5c6c140572b9062227445395a303425ca69c18364ae4b0ef4b8f85dd0cea17a41da81770766534c2f38555257613841fb9149084e1234b90972904f609bc3a8972505a60c141b283312b724ac2b94c3b507665b2cb924f958c8e1f9c7ca57258e2a1cdc3a88ac52e4a090c3e897278ef612e401e57259586210cb91ca3113e258a455e57218c863a12b65c2d32d955c7e1de971dadfe35d2b8dc3590bb55c660ab803cae2f2e7c1c8905a86930d541a48280ae2b227441852bb8a9e4aea33ac67507715bde6f08acca39f20fc9634675a39e19d436683bd2e261d04b7b514d86e2453469057138b9622ac3bb56f7a39e19d41de96bf2dee1774b7f57019a422aaab7bc3bd239e5afc33a9701084215542a785e72e261d14b8a422187461c541db94112dee053406e822101bd5c568e786750d9a596c1d18715003e5bdc196941101c15c4e1de91cf2d7e5c04a6985550cea1b348e786d90fa21de41388309105a4b1e4188fb7258d5afe00584bb2d7d5c467728adca39f473c1dc570f8c6219ac334955f00795a5e2f1802ea39f473c0ad9696ae1b59fcaaf570b960214bc588570795fa5c1c58156c995b22aac1bb91dea39f473c1f596c907795c2657f8ad916822c3c59d8aab0a5e380c34c82c72295477e57f8ad9152229d4555806d062a0b1c8ef5707a4f22beab82c12d025e0c22b27c0392c9d473e1dc83bd0cea1b34b8096df0bba1b64b8291cf2cfd5c16a6985e70bd25b7c1db803b055a0a9414f8ee1103a0a042ed889d07363a0c08357039d6e176ab80c675077a5bfe3a18d7eadfb3b94b7ccacb2c6a3a22b78cd3b1c0519d633a83bd2de2172cb5e96f8adf75ab49a556f982b60edab78d6f1077145368a6833eadef5bdc56d8b2b168e2ab453b836b23c95bdeb7b8ad114c62b6454c838123c95bde1b888711902574ab79c05d001d5bc61de86752db61214246848909c20fdc3e88b5d085617742aa85e729a642543e88bdd0e6e1d441d187152de60edca08814d01ba0cc40078a2b1f522b14b76897d148e58ecb7796f10d2221149a58a312d5a5bd64b38fa6ade71d443e88715054a0a7cb2d881d0d1e20bc35a800f2bae28ac18696ed148e2b1443883690612068cb7786c7176e28dc42296f192822b62b77c94115a55bb665988451585) (ReplayFast.packedGroup 6 0x54bcbd4c36915865e9e56297a5990a210ab59cab31b4e2afab19d6330c665acc057579f95f62bcc6d38adeac6702bcb198b732f3d5e8ebc3803caf4303ec0074e5f9cbe174abcfc6cd0e861f444a490d484a33b8401d802901f609440d0967cae5f3b84b3d8647116558ceb1980af0db21c543a1872d0e8a5ad421285b1003e1764bb4802b1d6e502c8de8177061203747d48ac52e5e50265619753108628c4623940914465e76b1c8ab4ac67190c41d85d32c665ad2bcdc03d1fba003a5e1cbc310895e661988a28af2f5e5425989490ef208f4bbe57958eee0a9c3be579386322982bc8c77b00760932bc7c7e91fe15e360dc81a0af172b6c73c8b4aaf1305dc95857878fd208f43bc57858202003aacbc8392b2d5e063f681e50e255de645a967b0ba55dce0e28302aedf18bc2be5619ac322b0aba0c30504320c22b93d7412b525d942ad567b8a163b823b7c271061102be057876f23b22e3cb3d972b0ea21354ba385d9130e221c30480e706d253b43bd822f158e2ac40c1c3a91f8e060c1a1567b815e5cf423c84890ede47645c789b7110e1fe4463967b083a5b268d596999dca2ac2b3dd1d908560e74015802d0ba617644c387772a6a3f0c02b882b007659eab04c5831c77014400749498d6a091c3bc476f929202bc1fb87151c7613846ba855529a653bc213972b090a1cdcb0480372d321ee4b6485cf0ede1dccbc192c72dea20b4007805d1452027419856f585aa06fcaf356c9ad92003c08085db0c120564bc282d700b95b2635a82410ef95a66465881d04da09d413b8779105e0c247728ac52d922b62b04c8cb29da207413682bd2e4d38ee4a480af1c765cac3a8802b005a135421497470bb25da44c38fc3001253b43bd824d0ab600ec15f96a92d31575e4c384b3006e473c2ea81590c6a0174aeb95fca39f03dc08097789c772524057973d0e6e11e424684890e2a5bd4b0487b9130e0e743b7855b1c765dbc30486350c8a473cbc2576f8baa047c029940b029215fc071883f258e022ab04d6f5015e5cf439b848509122524bb7841d2c12156abb7c03708560e7401685d30c6a57f2b7ac0af29da02bcb9e8737129211e4246848906925bd420e855b2ed212e4bc086b50eea5dbc01e81eb005e0af415756f5958a10ac1ce802b0ba61764bb487770c123adca05868f10561ad42c19773158e0cb4ba98fc901c229545298fa912ba5bd4b1a57859dca2b6456e977b9fee3a92b04c3f70e2a582431a977b2f073b9456c8ad314fe5ab456a8ff7108a2f146d157818ef2091cbbe977f847a00f2bbed76d005d5dee04480812ef3575c01757698ba65d942ec573da1de1d54b7dc7cf1c392526057894909c2452421384851f2a1f446ba94d3158a5bec32485cb1fe200f2b7dc0af09c20d24b9e87d11aea534cb95855507ee1c5492b882b105a1de4137827106122b0cb64cff72c2e28c44f889671f4e2b4c53f96ad1b462b524a4d7690ea2121424480af0fa2252441587770ef212cc1ce855b2c12226c40e829b288558262ea8b4d00a6575e84a800e92935da42448349015e1f444578949105e3ed43bc839d033a156c02a800e92930d2405792570c921f4445797690ea212242429609158a11e4b90848d0e2a20c434786b52ede46e4bbc832d262a252420e855b005e5934aeb87750bb125261fb839d0ef6176411780e72d923ea44238a3112e65d4c4a497672df55de6bb997778ab65dd6040800eaee710ac1ce802d237a17640e79771ac9a0c22bb7c02b0856156cbb6c07f001d5da61a480af2e7a1f4438a90ef084e10a4ba387550eee1dec2ec92090c66190c417822f01ce59342ad85b9237a5a4c5618843146225ccbb4576b96222cf46d38aeeaed35d4c5589767868a5d8e1b88ac4aea73be454b573d8e6e1ab494590ef1f6919d65868b272e76336a057d75f23b25d4cbb18489015e10ac016839d0bb200ac7e1800904a61cdc70a805b0cea1d441a481eb2bb60554320803d11021fe4b9e40afab5202bcbb2c1552c995d8ebaf91d92ea6182433a871521de109c21485d90056221c7e18eef00a602bcbb187391c6e15cc41f576394560c345638fc92dda2952bb0ca31145e27c461d87112d36223abaeca3113e25d52b0cd619108a28c451789f118765d72bafc3f70e2a5d6abaec88f2e765d2c3dd871116795d6e5619757aeae210abacd0e1152d5d5e51889f12eaa2b12916c0e5145648b40704fc1966e2d145a58fc116c23b32baacabd15823f947dd57538ba65d041ce575195b22ccc5a08aed15222d1c55586930f06364aba7cad315ae5ab434986c6ae9b1624661574b87522b4aba4c3a915a95d1e877842709c2174aba2cab11f920ea4af58ab719b649e4593574387522b6ab9dc3a915ad5a8e1988304ad0306c455646758cea2e3c8ecc5e71ae919d68ec8489090a582423c97210ea212341a48674ac1318cc460868329df17746ba46758cea1c54b0486490c8e3b84a77973f2d0153be56283f7105a5ceca7796a2ae772b141fb8d7508565cec2ec802b061a59348dc80e51f515a0656283f7077a20c452389f319665d0cb149680ae873a0ca9c5609958a0fdc38a940324ae20b4ba094ef8aaa3b9c1de8a4713e632ccb0487110d8e2d0454781a329de45aaba0c5d32cae00e4770563193e632cc3889630ae7f1adc0cf803d0336)) (q (ReplayFast.packedGroup 6 0x743aa898709b60b4c0dd983b26062dc43208511306a0c0c10f95fab06b1c5461b83691586549c7f28f90b0670b4cc19571d85a61b3436c84231fc24bfcb8e58279ba2156c0408089262602bc1a4983530721cdc87784272e8e261c26d800f0c62609c4089186b073156cc1a8081262660e48778755003a5d1c4c38631001e60ee16981bb007a09140f082bf06be0bf411158398ab60204044983785a61074c19583581020224169842330674bfc017971d86be08fc0074dd1ae3a3742bf9d7f30ba560c618480d5060530de5a38b4b167a2c445a18aef10861a6461b466f8c6219bcc12582f807607b2c01c6330ba537466e884290e9a600ac16ca31188e5f62c13c2d30d6200f40f38245055e1bec41858039ba202bc1a498030e2a609ac15c71116c2372ac0dcb4715262cf43dd981aafaf2d04547831d2fad60a65998a8b2c3a606ac13d329001e4ee498183f72eb5609601e96631fbe0a7440e5823ae725b543635821913620c2c0ed3a31715605e08186350bad37463a086d920ae3742b31d66300796056bca803c9ba31b6436680af0692600c99493b905a60fdc38a87430e8a109401684db302e6074c108dd10ba61904c0a87ef1fbe003ac0ac8cb2b4657f440e9815001d3746b078dd12fbd6086994981fa606003ac0ec0af05a60d24c0198170d9a5f9caed581b863a3a92c0bd0d90e86109426d86d90d9a02bc99488310ba62294323889b001e2074ad1803d302b0a740d0561b8c66586ac03c7d12b81600e16984d5073a4bfc36c835f19525b2c0828b4d047e59f2057c0af0e6a605405798032fd2601c3a694e721de00ac01684e13032163442985d30bb2261c7e18657001238dc01d87d330353ee601d8fb8ae8b605cba2581b849a1deac0cd7690ab5604e4168855302609ec1825817958a295452d89f311ce5f943888abcb02b02bcc01859f120e5fa4a77874d21de5da2c09c82d10aa0c1ac08d7692b523b84c07c0392c99601e1a49807015d60360d8928eb0172cbc5468a1f154d60265b086c2b00f20cc45e9257300b22bc324864718b1600e05797e90e9a10a2bf4c741015d5bfe1848303064e02328fac5d9130e3ada128c833117e47d2057c0af04a25fa42f396fea85750ac4a0580194625ffe64097f0affb431496657fb95b62d2c5888a931656185484057f9928234ac73c4c0d95ca2c1c5928b271512303455157e99586094405796ff0aaa1b6438a8745158a210c5188c811c1e5fa4bf8c87106e2348454c57e986120c2ca9cc2d72a715b2641d97211e62143c22c50d586e20e0454c4e99948e3fdc74c4251815e1cb456182512d9202bc86a88872fe25fa421191ab2fef1d14b4c48fb91f639e2bf4c7430e2a5ad4bf48ac6afeb2c0c9ba8b12afe715cc41857f19b9e4352b64c0af04a243543a28881110e1b344638fb509aa5b22bf7cff90de1435612880af0e2a43543968ac3157e2b1c56087bb10865fb65178c3b2fd739e455856b198762afc56087bb111e5ac455d57e99ba25f2abf3c62f0ba549f6592927d15a15f9656b8b43164e2a3c8968a72981b1a6418b8439181930de3dd8c371a155f8e1d48ac8afc3168498957dfafb6584c4218b4115da2bfc58797dd8f761a6499957db946228bc6238c3b111e5f643dd8b0b1c062beabeccb0d1c062bf2bebd3f116855f56449973b0f765d22be9c50d08b15f46186830aaf9f017c18457cd80ae003a6edcb49168a2cfc4218699146e28046ed57cb90865f2651797c798765f1644797c3957e5ed63dd8ac0ac1f3264b0756b18c2a2adab54d5e1169153ae6f08ad09933326458150d5ad5202bc36690d524be094436c94eaad5302bc36690d524be108c12886d92f7a59fc3a2872d006e07b4bde89870e861c5446597bf0f721ff43b996a90baa182432297b4ad530404b58800f07360b540d054ebad5259fca75979791965efab54d25f29d6497c4a48779007a003cbcb829b047a156cb548fe12f8303ec2ea57bfab461de2bdad7b52dee295468d8e231966210c5768b3b22662c3abdacb49152a210c18e97b5145d5bde73c96f715a15ef631a85d5239e05243fc87fb0d11435605787430d9a5ad486a87770efa1f4c4c38246ad63473c07b87732d615eee0429542a4bf12e492f57b9848e068292ec4b924b95ede568861515995ed67528b3f16262bc421c9130af67550c19857b1897218c42e94251971e0942bd7c5d50bb2191c77057ab868a0cfc09f80f0af470074197822284a343641285209953e380c54e50d98c9200e490485d509aa3b843e891ce84a30d24128863321b2174ab97c03d01f658cebc3802ea1b318cc460972f0fa222ca128d63304a22dccb3f80af0db21b343e8877921b25e8c2ea889b2b455e8e3e889492f425e8c7f050d984a202bc36687d12c662dcc4a484210e8a1b641a487151062495c7988609001e00fc16b803d2f0e2b147f0810f1586585c7fb8a31145e28e44b38d1713d22adc5598a7d15622aec54b843120ce0dc486c4251815e58cc2108745003e56a4b26855b0db21b341a482510c86191c2dc967f2f5620b444d88a52b722074bd78fe1057a00f2bd7c121023a0c24bd6c32d01b55eae3a2801f2c9a20c475b805b023a56e406d9539aa720cb2128c7450e5a56a436c86cd0e2a174cbbc8ee12e5e20b401d81ed04a23f84083800904aa) (q (ReplayFast.packedGroup 6 0x541cb6996110ba24bd41b3824304921dcc017812b001e575cb5d54e9a1b202bc1a48f3d29d1607eb9584d5307d3cf616c8f3ca9d3469c86c80af069253a2b69d42f001d53a6a7485d125ea0d82b16d1a721b202bc1a4962d29d21744b67d2f706c153a6994898729d158b636691a721b202bc1a4961109aa174437d96110ba24bd41b3962d04860564007802f2d1f04ac02e562dac2217441b382492da558462ec83530ef91bee16c86faa85f192416d810524665aea8d3c5d309aa5cac8d390d9015e2e3412185d50206174c25c8349285e0d7c68096c52d9d50be5dc8bd504f6003c35a8feb1fbe00f28d3c0af21b22e3412186cd0ef21b64b6790d9015e174c25c85d502062e3412186cd0ef24fdc36c8bb917aa607c00750d98dfe4364b16817d2c2202bc337834907ee1c54c258609189e17644c3942f10d65a3c0f887512e5610a42618887234e0da41a992df0ff22044c01803d09d21904563985116822cecb2c83ab075a4c34a8d58519dce210c5188a37145e28ec4f88a0118763284473962726961b0c133888f27db519414b984f0f761e4c1d693ecb09f2c9418983ad11fa2e2c4a9982982d24ea2c01c1e1055d5a3ea17984b0dfe4364b08866f0e2a221c30483f706d25a3cb008aab16822a44599980316755f6ebed8a8cac033b9cbbd982928ca4d2cb0081b12fb71eec547542f815e612c62789870c121bfc86c962d05b205f4b08834907ee1c54bed875130a20d7c122803d0c8218c4b0f9685186e50bc42197fd309d50be5a08aed285e2ccabfecee7108628c451b8a2f147227c45008c3b13d2589c44786c30e220a5c3c78b0d15d65ff45935851afb65cac016866f015e612c62798470bb1613e5188a37145e32cc6408a011a2e21bcb1387830f1e2ce45868aeb164e381c2188da722520134466584d966e2d14c158b4aafb74364b08866f015e612c62785d901fa261c30486ff2c5a0b64773834907ee1c543aa95f5309a0d7c7a789d5047e067cb31802f0c821074b18d8232e725f6cb4096311086291c7668b40b09b3b9cafa860907ee0da4c149843168260ac5a3584b8dfe02bcb1682d92c220d241fb8715308208fc1af836907226092c21d617146227c477398292c4660beb4086c6b04b2af45629821b0562b0286cd62d2c2202bc1a497af020643643a890ef16e200f43ef824503c20afc15750d9815e58b4b0886ff0cde0d243aa848521b22e3cbd780fd05b22eb43ef824506be0e8415e82af103a066cc1050d9815e0b641a49779308220ac11f943121b15fce5a08b4730562ccab08c6ff015e19bc1fb87150d9a1b64b16800905b21d143a1801f21b2609496f888706d20e441c98fe1308246e4b5a808f0bb2261c1a981a103ae60bc30482d90cae0cb4bf980e5158e5844b0b8a31146e311c5008abf1bb22aa457e8cfb14e5609637f86cd0db258b43a290d9015e0b644189843189e261cc12883eb09318c4afd582585b25f9c320967f11966092befc6090c825f7cb07584781fa0e8286cc0af05b220c486c98430c8e18cc44d9845acfe6092c21c2d90ba66104770823f0076579ac20c5d30baa135407e802eac5b58b4057583fa652003a37fc6ff0e5a5cf2c1ec10306cd5cf639b87392e791bfe057866f0e5a1cdc39c90ef084e56a4994802d03aa003c16c86b1307a221c41883530dfd60f639687150cde1ce41fb983b958260e4561516596ca14ec8b25839908628c44f88abd2bb23eecc1bc7832d0160d635893eab06714342888712b04f0b64358966303ce00f2c0fc23f03413126b368c492fb1600e0d8830f0f764624794573f84120abab40d681152559465608ab72c2b3dbc55954d19a2e3d1eb598ab69ba305ac53846fb84960d9a337c0af06920b4c6e8866f09c21554a6992ff1e8e5b2a337cdd1015e0b4c33786fb29a212242a9885f10a6109c1838831005a06543a781cea9a319bc39a8dd10ab6020498980af0cde1bec3a690ef084e5d1ca4b961529a2003ab0ac8370c8211648bd8582a9a319bc1fb80af1ba24ee437d94d126260d243a697470c1243bcb0a93030e9e109c016898705a61c5432b803b0a222b1cb28819f06be0da455e8ab726d260ac562536995d62ce45398a8f26d259b2b28c74f05a621341619650ac2b261c2ad808105a620cc3238831001e20cc981973ea9a33744337859f120e0224bf080af0df61d3421384db1192461a37dc2d30d9a1b64211883110aa4c02337c0af277237441fb96150912154cc1390ef084e5d1c994802d09b619bca68800f130e4ee416986b12fe620c49e285b90df6195c01d95fd03764f3aa68c2d30eaa607ca6887550c121c5418393cf061a087c2dc86432bf6587c3dc8ea5158519be6e89615091202bc2a998272e8e109c26d90ef130e4ee416983f70e2a5f84c0187392e7a5e64358866f03462b0cc198b352bb22d0ac19d75d1085600e1a48dd1015e58542448553304e0b4c2c490ef26525d1c3188609130e4ee41fb87150eaa600c41f8831001e06ec981803d0336067c183961f057e0c3456182af0f723a92c13c6d92e3b108cb655615815e4ee46e883490ab6022404098272e3a1cb4c1b90ef084e5d1c4c3802d09b645e439c82d310624f14ae986fb2c2a195ab8ecdd10ab6020400780af1ba20d249dc93130ab6022404098272e3a60cc26a85d3083a) (ReplayFast.packedGroup 6 0xb145628abd2c462ad455b939b13dd3ca646483f7082e00bc15e881d0f7205d4bf08ac52d4e58ac79457d7905a0d7ab42c3eb0bb203f412887350c5e18d4318803d11921d3c3a687410c120fb41fb87152d0a599434688531062575e16995d6aee32b14b15975f94aa5f12b42c8c90e6a1d3c006859f082e1a3401781eb10261fec7c155e18d262d0a15dc48507d60aec2e94fbd9f7a2b645a38b4116665784a86c78328593ef642197fb146228bc4f88c3b0cea5434b428fbd2bb95c7e5a18b2714e62aa46cc973b1f415c369569770ad071a4cc048dcaaa1b5d2c7de97429893543434242bb890a0fac00582bb189217644c39682ac931c54b24569187da0fa432086452cfe5a4401e564987ee587c677974b2e865cec34987832e1a1b0aae8d511145e5742a88cc3b1a2e33ec5788b13167e32646d3540990725442624d6490c66191c24283eb130e00f4321800d07da1bfc15d800b0bb23f0c0148253023a4ab4bb4834918925022b4dd71f1b325f5aa04c3f70e2a502456c8b4716822ccc3c1962f176e3eeaa04c3f70e2a5d5a624c7df001a0fdc38a86d9082a106c3968745189222bc408969a9893007c2d8882d061256e4562832d01c650246245649890a0aec1f583ed0dfe5924baf57d595ba2d2c1b8984cac931c543969648af035f2c56c942b168d59263048ac71586546e6a48cfbafaa223a15dc2bb29f61214b24841107d6176407e82bb2f0254149dc83ed0dfe261c1fb87152a361ce4443835125be33ec01d8f870cad33ee07e91b906d2007c005808f007a19042d895b9158203747d48cfb16662bb457f8a91161e2aac9488a7499f7210c5188c47157a5764c0f8a97036233ec52e581f953a06c454156918fb6207414e8712ac9312141f585d901fa0aeca829781085a1cdca8d5505910e105ca82551b890a0fac2ec80fd05765e049dc886b07da1bfc4c3860907ee1c5477396490986104420b875503e260dc1b49691007a0a0c96f981f16822d2459d8b3315da2bfc5558b290f76546c4478a5514b227cc4f48bff0e1a41bc0d588f512760772c0fc609303e2b1ac28d85915d55a46773860909d21904318985116822d2459d8aed2d222bfac28d8512fe960de44382bab0473a94befc7bb157d592624283eb0bb203f4b2482baaf031064b24d505110d489e41c9780857712141f585d901fa0fb437f92270c8618cc4c38647007a59fcbef83e900160d241fb87150fbe46e415d87370e7220e438982a32b725924c1193c4b05b338470158238b625ce400f82c505a6023c06e8fa930462d1c5a08aed15fe2a44555869307023882c11c843307260b2b24c739190e0fac2ec80fd07da105c017960b06a24f12b05d6492a5d0aeebef860907da0fdc38a8ee70576608c0d198370822582c5a38b111602210c2978a2f1a2e5daab05d7392c162d0459d8aed29822bfab05c8432c1623a2c1bc7df005e08ec15e881d306e0a0215dd7df0fbe0fb420984170eaa00bc15d881d2c6260de44d835110615f7e20c802f04761b643ef82bd103a0a0444d83512c595b4e97f835eac935b141af5227890a0fac1f686ff130e1764b6992270e5a5d7aafad617146227c4afa8ac10d263eecc1b86c6abeb60e4598522790221fe407e860906920fdc38a95f506d20d4cc2b97f3309a617c97f8411082e232cbef862f007a23a4157922703ae60acb24585f8e2a0fdc1b486093095615e40887f9001a0fdc38a841508361d14bef9761807a5a6e0f582aeabeb0d241fb871530ae57d4b0f82d306be08bcc2b8ee707ee1c54b4d8b4716822cec59987110f061eec4f78a070ec95a6e169835f30ae18241fb87152d36104420b88cb0c5e23a4bb09227965e2b9c584922715f15d86bb08842ad3700bc11d803d0c62232aafad85710221fe4407834907ee1c54afa8751309200f4b18802f082e587c30488cb0c5e5aac474969b1d3a6176a3287bb07022cf2c2dd61d1d395a6e74e969b2c3923a657588e930b15a6ec15969ab0b32bf459c8b0d2e7f14bc6d3563184765cfc14055f5b0ae3b9c304800d07ee1c543aa81d12bea1044209802f2a5e08ec01e86412c61615e1fb87150db2105420d84192fbe00bc01e823b2a5d5b4e24283eb07da1bfc2ec898707ee1c54b69975ab0ab00f41619852abff0a6caff58538a06144440e584bb09a5fccc0fd759302b5f0c75255ff84760a9caff802eada703f430483f70e2a1b6420a841b0e5a1d1420c802f2fbe00f411d82bd05024bfc1a8962d2da659fc40e87b9158e5dec56156d38c5e20fa92fd77b111e2d045768b3b161e436652a86991c46342a37fc98724be6052242c48521b212145d286feac5b1b344185405906622f478746ff8dfe02bc3378485280a313c2ec80fd1f3a539aa79d3691619501637f8485015e19bc1a48887280a5a2cc2082d929e550166279329130e58b4323800f05b2501401e562d989e261c30483f70e2a1d043a6874f0e6a60fc16c835f048a00f432095d7958a2afcaeb8ac6ac231efc5c555d7ac5653a652a91a7af6a223a37fc4850dfe43662e984d529cd1bfe1a480af2c221bfa1adc77d06b620c237fc4850e8202bc3a690ef307d12161a480af21b2469cb08981f29d20d2405790d9234e5844b1686ff0eaa1214aeb5611a606174437d55d7abae60fc75cc82f0ba23ae2aebd61109aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ca45a08b4916762bb467d86991d7629644f4906720de49bc3304dcb8e5a583c30487152f96308c5634cef87222f4a610cc23057612342f085ed173e0bc4b07960d0b9a13841a48c2098470aec24685e1173e191c32488b92cfe00f43ef945a984318241fb8715184210b439b875118462b0c4218a2f187633ecbfa4c239dce0e4465496032c022b0a610c00b0c120fdc38a84150e8a1cb42d891b92ba2007c1c88ca9011e0cb40728c231f523084c1194f2891b0aec27082f119de181c0978129025a00a4b07960d07d2003400585cd0c120d241fb87151b96190c3229511085a3f04244848d0e6e1d440e7969b2f065f44b0c569ba5de32a42c180a5158a0394186969b16822cec59997358f763932b4dd6171d4a28c4b9a961caa2333bc6e586412cfe583c32195c5057613841788607025e173430483490e2a1cb4a88978115ba53545a555118c860d8c14d82a72bf504e609c92cc9b970aec27082f119de181c0978129025a583cb0685cd06920fdc38a8dcb085a1cdc3a896952e725b54b4d8ca92c51372e00583f70e2a1b6420a87450e5a16c400f96951b9654441858fb12dcb03741985511ae12482673597f09b975a54b658ac3108628c46238c811a424822677c2bb09c2178c01786690cd64a44178960f07ee1c5415e881d0f7233bc6e59510ac9320fc74f55118c6618bc30496951f82223c529939b99020ef26e5c2f105761384677842d0ea24a4433586690bc600bc15e881d0fb60a9cb07862f0b9a0d241fb871523260d8c1c5939a99df583494882bb0cd619a427085e3005e0af440e87db054e583c319862f05e218241fb87150db210541408cef2d2a54445208e0e99df0aec27085e3005e583494882bd0cd619a440e82a70db20a043a284150fb61ee4b0786330c5e182438a838b24be2b1a178ccef0576179c2a7960d0836583c1f482f12e425922178d60f0576179c677960d08361774a6985550bd2153c20983ed07d20034005860907ee1c546e58647175a59fc3ef82bd103a46e444d883105ba3ec4b7282f101be5ff456156e5857a1c54b7287390e26007c15180dd05025ff40d18b4716822ccc1de8b6126855b9638a8755038a0c2c19196e52ffb210c5188c81077a2cac5198a76ad232aac5a38ad906ee5fca6e5c41b2c9133be1a482bb0b9a534c8c982d309c24bbc2ee85e70a9e583420d960f07d218241fb871519de5c84ae2823b06c60da4c2588cb2d2133be1a482bb0b9a534c8c982d30bce583420d85dd0aaa17a42a784132c1e0fdc38a8cef175a1f7c15e823b23720abc1b181d706d2372c39c820f04225fcc0728c859086321437c4dcb958260e45558b4716662a443c18dcb231a291a677d60d06920aec2e694d323260b4c27092ef0bba179c209841b2c1e0fb41f4800d0c120fdc38a961f19de612401b97fd0e726132bfed61f186e5aacbfe97a4b09b1c543aa81e90e261ee4bbd8b47168239345995849857617742f394d30cae612413b88cb30a5612628885030576179c1a485cd29a60d8c1369848ac1f58341f682bb0b960fdc38a8b5d24ba5e543dc95c5007a6134b0756d19f6a220ab07c6490c12583c4478a55138232ccb68584dac1a0aec2e583ed2f2a497401e86490bce2e0ca69826f04e2090cae284130aaa2d743dc86090e2a1f3cc1b830b061a45168a28b471d4a2d2a8a2d14515ba5356a6a8940a28b3f247528a5515da2cec8a28b0eb06f60dc5a38aad16960c4c7525837afe2291c5208cb31876210c4478b48ac1b0aec1a480af09c260dcb06842ab06f1734a699809b00a4bd48c9580585b208fc1b34485a5ee58b215dc48505760fac2e94fc39f862ab2beac5a726255d3e2cf8c48ac4702345144ba59dce2e92ae2c6412b894a463188635007947d616988309f872bbc5808a93166a42c453b4ba593e6388c36196268d971b2c7dd8aa88d973eec3658a8e909b2bac5478b0d15522bf49488a7285770aec5d2884c947f20ccc02484d890a0fac1f686ff109a28fc15d874d0e9e1cd43a08609001a002c1fb87152c4610b4015802d237a47d47e181cf2f5e59d4b7f974599f63b9452a89f32e9d588e1a4848507d60aec1f686ff147e213439a874f0e820fdc38a96230b4e163442c8853300a5a16ba297d4ac470aec24283eb07da1bfc42687412e4d3ca67728ada909b0aec5d282bb0e6a1d3c3a0848507da0fac1fb86ff109a214c41882d32c45213615d87410e9a3ca4216802d090a0fac4c398090bb203f41f686ff147e1cd43a783e906920fdcb4288370b0645ecb1182d3109a34dab11c715157a3b9c5629623176e2924b53cecd15815a1639a874f0e82003438a86570076093cc2a96a705a62132794c48507d6176407e8417005e0fb415d898730121bfc51f874f0e820fa41a483f72d0a3ca456358098c8e5feea02803cad0b20dcb758831057a08ecaffc3512d8a0a02794c88b0e6a1d3c3a687410c121c5432b977105a64bfc426835f04da614a51fc2bb1192220424283eb07da18d4318803d2f2a0aec79483eb0c6a1d343a095ff147e1762affc7410b3e5c9a794c4850c6a18c401e82bb11920fac2ec80fd2bfe0d2412883ed2f2a1cd43a0862f0e9e1d34304800d07ee1c54b4286731e5210b401681752d4e0b4c1938a2900be2ad455b852f0a9626f468b96b2ad4f0e841af939b9dce) (ReplayFast.packedGroup 6 0x1d14b16563187522b1ab16c01f2f5958668d59830ac1f210cb06c7bb187d49761eb97e907d60bc41f4925d294e08441fb96078e2a5832b00d6072d2949761eb97e907d60bc42ed800b0576048c083814904221384303802f082a0fa436c83f70e2a1d14b008f7316ba2e0c3dc87fb04e21a2c92e96952c0e2d24bfc8ad8a4bb138409186072816161c2ca882d260a497456256018bb6048c083803700720fdc3f796012c1b5a545619607a68e5be2b00c4e10246181c017940b0afe161c33c86770b2a20b440e9305158a09dc92ec3091c165fc26e8cdd116193e0e97f82d32dfd1ff641b943487af084417882bb09c20d243a087450e860f5cb5a842524ae00341f492ef24ba07ac0918103007a00bc3ef82bd1f050f5e36c821105e20aec27087432d6a109400583e90bb6048c081802f0ffa0f5c1c8905b101e1fe48a2952e8ffb1b64b6582d32602023406a962d018615fc41f43d784220aec27087432d6a0bc421285db0246181c366802f2caa040c1f4800d0e8a1b641a483f70e2a16f40f584850f721ff45628e0b10e20da414083d71a422a9a705ca471966382a1ebc25707ae08bc11d960109d200f2b01c9fd1402320451b96172e01580656196171462311c6408a0910e257d434c908d0ed212944d18ab50a9a046c47855f59a422aa2242c5db020612143378f830079575e5878ff729cd516ea2d89fd1402311c51b96171c062bfaa73cb0f1d262a7aa2dcdd11ede2bb49ba8ade9ba32d049ba8afc8cdf1494b96448590260af4b43421185e20d2410884851066495a242c21105e20aec2708741229254aca73800b0e9a1d3c00f90ef0bba179ca6985550bd2153c1a483f70e2a176c242866f2816041c0a48dd08cdf30843378ac698435b2c169826f2da519be55e8ab7158a58acbb88a470c2a3b34593448584221d043a690ef05e2176c07382bb09c24524a95874f003e4c94a7385dd0bce534c2aa85e90a9e1c545ae8b832f2a59543dc87d3045e09c4137803d2816052406e8485061219bc5958b1116961854610466f858a1214985866e9b971a44685466f90e2290461d89712dee0d1456e44859e525c44bf88d2b2ded084624282bb1b96179ca6985550bd20bc41a483f70e2a495c416866f001600341f584130bb61d541088107006e321412a945b038a0c241b497f32ba3210ca88ca3129e732041de8ac4a8b73b9c3aa82c107ee1c541cd96910502068cb034c858fa22d72108c34905e2121415d84e11b96452433783eb24ba534c20987550582153cb9092570bb656e441585e70aaa0fdc38a9655020600f43ef823b2c620abc1b481d7041e0844bf980e1190949763ee88b3101e144a337c48506920bc492b882d10560aec2708dcb0bce534c1fb8715015e19bcb9592ef020a173cb2a800f047e0d7c1b495f52fe5372e15d85e7083619bc21085dd069212142a796c9015e1b6436694d30aaa17a417884e107ee1c5492b8745105a4bbc00f95b9020a173c081965502ee0374007823f03420d7c0eb83691b96382eb0b8ac29b9728c451b8c811a8a2804b36887116222bbc59e84390d321bc2242c2bb0bce534c2f4854f05e213841fb87151b9612148a4857d1056382c1f58ea32caa5d6a8a2c23b2d0d382e6e582f10576153c2708485229215f4416882b0bce534c1a483f70e2a02bc97781050b9e003cb2a823f06be0da4c1244859b960aec2ee85e729a6153c17884e106921b3436c84210e8a106c0578e0b0bb604140818485105a003c11f81a103da232c01d98449c17173c99092ef0af9372e15d85e71b961774a69855509c20fdc38a8e0b08261d548a28ee71f8230dcb558843146228dc5178c81140230ec1de886d2c4e1e0c9a58b27161a068c6f08d212d9651928a2c3ed07d62d745c196550f7209c4137925d06160c3419191452d5259845188a2f190230ecbc596f710e20dc456e525db06e5aa44218a31145e320461d97f12dee2d2a705c2bb0bce372c2ee94d305e213841a483f70e2a02bc337972b1c163b9c7e0925d020a003c16c823f06be0da4bf998432c2e577451889f12c5260ba92ec5db300a464c16d967c9c17534c1218e0b105e1ad49c191929b970aec2f383490e2a1b342108745083602bc3378dcb1c1630dc242882d06be0da44388a471c4632ccb0b8b3b16922c3c57696251681382ea69877d0b9e60226e5c41b29a6138411f848527064bba611c7412e6528fe138877c85e30bc415d85cd0b961824270834907ee1c543a0874d0e9e1cd4a739149264a10b400f800b0a9e17a42aa94d30bce177451f8c23106e1914b758fef2f2a372c92e80a52372382a92ed7451f81372e11d8ac506c60da4c108abc947f22f451f4c2385760bc43a084e10e9a10b42ee85e729a615542f4854f29ce002c3a7801f0e6a17341a483f70e2a308c6e58fb12372374606e96849b971824aeb919298470aec178874109c21d3421685dd0bce534c2aa854f0e9e007c99294e70e6a182438a8b5d170649743dc82430cae05640a780dd158e3086b7b8a5514b2346c71189e9156e2acc61091331ba21982610cb2b091b50ac56842f198460d2415d85cd091a2e7c61095c519de0bc427087151b9610b43a88ac30c122b1c53e90811561372eb078c2306920aec2e6848d173e583461095c519de0a0c12b85e10c121c5420a872d1b96)) (q (ReplayFast.packedGroup 6 0x1aac36797050c0e00b49c18e0a8aeb15d45a48b4b1d672abc4eece5d108515d612a85748d9b585c5178cb318764caa2bacac31f3e3fdcb0b8a31146e28bc6598c81140230ec562932b302a57d443683a3157e22340a3869915661b343c48dd9085e10dc21982930b0e3acc965857505b24bdc37181cd07ea12bca064575941216f41af822f0ed2129415dc8dd1359095600f882b105a095437182bb0386382c2ba89dd1585382e2ed84d725fe15ee6548365054a093a2bac82b020a048c2e7810302ee15ec2ba8cff87ea003a2bdc82b001e0fd42bd80dd05fe038a4eec3312cc228c46408ac510e20da4182812d005e023426b8cfe857720ac371882d1f3e27744ea946a80cb01945dc87430e8a02bc38a8e0b2ace0aec169945aabaf583c5604ddbacb239ac7fb9617146228dc5178a3b1966311c5008c3b1a2e239c9959707167e2d1454a8ddb15e22d2c5898aaf1932578c9b98699183a076c5b791351b4e04ec47e934f11e10aee38a8ac72bae2cec57f8aed168e2d045559659161e14bc1d683ab057610e45238d1d26e64f8c5b755d78e2a585c5178c3b1fee32cc9958a371402605455f888d2ca1559e5dc882b105a1b8c2e985d501fa49740d189d505e20d7c1d196591fee21147358a31146e28bc6598c4711c635145008c3b1a2e5c1c9958b3f168a2a545788b4b16262abc64c95e30d32307499e90af1b4e2dbc21c913b02761e2c5c5532b9122519499592792a5a2cf2995d52d1685382e0328bb9015e5f9c2ea80fd1c160b4c995945ba59620c2995c82b0dc649760e581c3005e3ef6257800e9c1701942ea810301fa1d0cbf3932117721d14057871513ba161c2be859501492776415882d0dc62754178835f07462b1c56289dd15865d644228a31145e28ec6408c3b11ce2244a32934f16dd27765618ac72eb221145188a2f1476320461d88e7112232aca3293732ace2b045b7925925750bc613d83a080cb177c2f1802f04ae196c3a187450e2a0bc45808b3d16862a4c5a38b4b15de1a643dd981b063a21145188a37145e30dc6238a011876158c6f195b1224249e4219843722ea0eb446890b913ba019415942f18e2a02bc3a287430bbe178c01782f11c16391697f82d303964c0418486e3061a017c35486ab1c8a0e8cb2c8845146228bc6238c3b2e0e37e45898b0b24f22c32722d3831951382eaeb82bb148e57d44388ac72c066174b0a8abe857732cc15d9617167610e457642f18e2a02bc3a287430bbe178c017825505e24bfc16981cb10620c2435486ab1c76161c990834999fe003a178c715015e1d143a185df0bc600bc12a8349085e4c8415d8a4714aa21c4afa8e0b07460bc2705c679085e0aec523887106d257d42ed810506be20bc16c86e3001e07acb018275089e084415787b90d9a391459f46cd9bc62afa33cc5db020a08fc11d800f089e084215dce231966585c15d8b488693177c2f1802f0e8a02bc2be85870cf219dc2ca834902ae557c1df4349869220bc371917b13aa0f5e13d8362869345ec8c94255905620b437181c10396275413d836506be04142e78f550746095459e8b43168e2d2cb06961684ab0e8c00f82552cb239acb0b88712bea28bc61d82f185e2348455742f1b0ba224212ac3a310560cb4563800f07ea10bc2ba857b01c23ea4be1825485772cec6f18b4084ab580c56388911c162954afa8cb31bc6211459d40af81821cd406082f1069202bc41c9256842300f408185da815f0aec05785e70182138412a83d6815f030417882bb04aa1b34057973d09c245241f585db0246502c005810704220fdc38a83d70bba587c39c8fbc8d9b1b3406082bb09c209541a494d30aaa30841fb87152e7a1ce4c1d5145abea2d0a366c2550576138406083d78e6e10b212ac72d0181084641e8c6881831b3410883d705761384060842d0912452412a97212289477e57d937516154516216842b07ee1c5464288b90ea230048ef4ea387222e5a12ac21107ae0e7415d84e108560bc406085db001617b48a28107006e17848a4842d09123a8c5cf932b04aa2e0c13896d084ab10b43a8842b001a0fdc38a8ee704aa5b5492e8c01235654bc0d186c72e714976b7e9708a28b08441eb839d0576138417880c10bb6040c5cf8391085a59948a483490ea2451444151df9dce5b547198ab72dae4dd4c0f86c69c672cec5488b331c662aaa8a2c7f9228a582a060c2110576138461180c09ee71f7c45940c18576138410883d705e2500c2f1839d085a12248a483f701823a8cb0340c1842203041fb871515862ad49ba8ab6890b0e0455540c18576138410883d726560e7421582f12806178c0179655085a12248a4834907ee15fc2ed917b001a1c543a881eb15862af424287f91ac603046108ac52e6e585a36cc8370b0d0f5e1eb86cd857613841088c2287af0f5cbf483e907d6002c10882f105760d2492e85ed0bc2176ca05810702921b34a5384150b62002c1fb87150e8a321445c8b97003e22cc60083690f72023c06e91df156e4dd4a2d8afa8d9b084415d925d07ae5fa4b0c86d9001a0fac5cf800b0bda0bc42ed8107006e20fc3668f73170609c444146cd8db21b3412a84e12c925b64a978c00ac330aec27086d907ae5fa41f5841524ba002c2f682f10bb6041c0a4940b0bc20fa410885871d4620b42dd9619011e) (ReplayFast.packedGroup 6 0x58640e694d31f3e587e16c836506be03f41d98bd1005e0b0c3ee8521103958663a289d500ca09d413d81c107124d14b0a83b3076a003c01e87dd096a20742809042ac2b27540ef85cd0af132763a289d50c66436413a827b0af20ecc1da8c9d007915e61af882d24ad019605780650af21a9c371960d2c161a9c3a287f913aa1de2b05d71711012f2e1c88b9e8af32b1c56185790d9e20bc032874517960e3c92583030d561aa4007807906612f2e2bc80650e8a1c545e58609194b3fdcc0a4bcb8d561aa44178bcb194a2ee49654ca58bd6398c9654bcb807200ec007810517722e7c1df91928af32b1c5618745015e0194371960d13aa4b7c3a1801f0e2a582c00482d90382063c5cf8881110e203c3fc8811072600bc27384ab2c260e8c1a685d502b6182432b8bcb0ae615e419685572c7e3292b09c2d906ce0abcab9560b8e8a019405786e32c1a3fdc4ea8715039a09ec9a2960b0c1260529a2c2db268958369dc81cb173d582e05780650dc64b7c3a28715039a09ec82d880f0ff2003cb0b8a3714023fdcb05960d2c2e28bc61d83a32c1f5f0c448560d839a09d44ea81df02065d82b05c4b50a2610bc2279607167257acc1156079bc62b02b01d2ff06c157e60ad803c9a5b34b444855e3a9a6157a705c2d3020a382c5dc55db888a0fd29f4ce3b0ab949be2ea85d301fa12bc01743d7820a2ee48c983610bb6534c86c812f09ae181a032c065158d077e4ea83d7039901960ef80650d4e1d14057926f05a64fa432295daa4df1a9c8f88575147a49baa18d70b2ed549be5c1877d0ba200f40ad86fb25ea0d9a0efcac300ca1a9c3a180af0e2a077c37181cb24dd4fa635391f1257715d401e526f908628c4640926f1589077e03286a723e215d43a280af0e2a1a9c42186e313aa1de43be87b9187e0e8c25989d5007a040c0ef85d525764ae430351f18faa47c2937cb8d21b20b4c353857510e20da4874803d0206176c1b284b30ee614b4bcb50e9acb63d6a86cc5df2d2d3ace7cf836291ff50c40e646cda642161a2bac4b90fa61dda0efc10307ae51fa032c065158d04e6a6988710cc2095c09c414382c64b32032c0650c121d0c3a280af0e2a436447f93e90c12050c9378b3d151a2ba44218a31145e28e46408c3b13d2077c59285751e29077e3048843145e30ec4498a3912421774bf0855f14e2017c190801321d23acc05f414385be182436686310c6a49bc59e8a8d15d22ce457d8b0b2c2600f42978a31146e28bc51c82831946311c64088e31876345c4909135111e224c84d8143242a24240ef80ad1bf221c408d804100e1077e585909b0286240449d8a710642004c0ef909d056e2e2a47fd0d900ca18243a187450e2a23fc9f4cb3b15da2d0458787bb1d363dba47fc7150c1230dc421926f146228bc59c8aa7190230ec44788ff11254f9e2ee8556a4df210c51b8a2f140230ec68b888f112633dc3dd8aeb161a2a3c21884391c0e578c6d3525d8f1621b286cc7150e860194304862f15861b364218a31145e28e46598c81187627a4447889304aa0a5c3e087bb167a2ba45928f1b10da419c330878b24dd15d6449888f052e534c438866104ae4f9a12ac893111e0a5c5a18aeb164e4fa44364065958e497403287430e8a02bc12a857528d61b3478ac5570abe021c2dc45758e2a15d459d8aed16822c3c5948ca18f7643646f045758e2a30dc4218a31145e320461d857516722a9caf58ca1111e23fe3e183ad11fd15d64218a2f1a2e30ec51b8a010aea174c24e8f1515d62c345478b2719b6185421c86271c0e369c21895e38286208c29d97ee9e2b210c5188a090d321eec3b1878b1e2915d64218a3913d228bc61d8a31190232cca69886d04ae3c545758b0d164e336c30a8575218a189c89495678f8e23f278ac843145e30ec51b8a01146232043dd8de31bb249e43c48575111e0a4c54f8f6d22f9095603280af04aa3c54a35c2d3001204145dc80811c161794a06c1cb2d953c5636685d50ba63c542af46cda9a6072c366532b8bca5b2a12acac300ca49743a280af0e2a2afc4218a2f18762b0493c825507460b6c0828bb924bf464ca694255945e30ec51b8a011bc649e421783a325961b8c4ea92bb24be163c12a857ca57717541b1827b29a5497e8bd82550b0d497603280af0bba318c5dc85d30aae157c2d08e0d1e2b4b2c37181cb03863ef45a64eb39672210c5178c3b146232040b2887110da09a41e1889119564aea722c4331ff1376e25a800e91d312d401e4389805a503212ac82b105a1b8cb0b89d514623204562887110da0da4134835f07460e22032cac700ca09543a1871511d22cec57f8aed16822c3cb5497dc91d31c543a2874300ca095447482d3015e376c5dc956728b5376e38a87450e86019412a88431462320447482d3186e02bc4388369107e516c1698009020a176c2bd84d71c89303678a95a291d330dc4748eb3169123a66ed8c372bf223a45a096a90f76497a474d5f91fee585c5178c3b29ce15d444687bb11d115d66f08c0c84ab1d0c3a280af0e2a09545dc85d30baa127407e857524ba1b3696586e28aeb0ccc12ecac715863fdcb0b86cd146228dc55f8a0914026054446814715821a645598de31bb21da43b184370526061412e8237006a252a12ac0650e861d14057871504aa15d416988310d52))) (q (q (ReplayFast.packedGroup 6 0x7640ed87bb22ea24044a289931cf20f844c282d1004a08dc82a43e189f215941f0843e85a326944a282d08b23019455e44a580ca3b9c38a972d10d612945988b3915522a3c6f881b1062e1e0442280af1462259c49e8afd004306c418b8845146227c436384011be2133c51b8a0111c642bc51d88e7145e30ec4b385910f8a00841d68bf680430c5c47e8a0f0f260084a6f82cb03f52fde9a78793141e285447e88f924b20dfc1e7459183620c5c4228a3113e21b1c2008a371402238c8578317108a28dc50091210dda1bbc5178c3b14623a9444884f9028e45d47fc90b924a51296032972d1dce1d5438a84a5151a2a9c5978df103620c5c3c087870f0a21140578a3112ce24f457d8aa7151a0c5c4228a3112ce2cbc0d8980b0b222b5249ec5e70abe221c02f93308b2321145178c3b1462259c4f885910f8224f444983ad17ee01bc1bf82ee927b1f043e188451476239c5178c3b1462259c623888d127a496430d83cf164a0da42f08dcc8b2321145178c3b1462259c6238ea51122051c1d5859125be57aaba2c1492e6f04740ba45918c1224f430c8b250bc2231c29585910d0524f65c5897f05923692252c7bb2e5a01943aa87152ef6182425285e71e3e175440180af0aae157c2d28e0c894b585c51b8a011bb228bc61d927905261eecbbd8de309f228c4504896713e23fdc77385bd157a24f453d8a9d22ea44841d48dc9128a269485c898505a30b4400184a50ec61da43c3828c927b0a4c0a384f90e1a5cdc54188fd006a3724478893d00de4a4c0ee57378e1a0a4c27c83a91be206c4b9b573d8bba4b52b9cc845145e30ec51b8a011d4a1bb4448917507b226242055737a2ea1b1c3c28945134a0f6414684a517b55cce6408eccae5b019438a9708ae2f2a9c6e08b2eae2b21c47669678ae13585cb7eca3119022af456096eb9d9a2b12b6bc5890aad5b4604980bcad932b543dd8ad6ad7702042af406580ca2b1a885d6bb03962e7c88556bb84f61e7c35381c3235612cca4a56ab9cf22a62aebc6350ba902ee5058a5680cb02ec5a487a900ca5aacaeb86a70dc6072c0e18b9f292a442c25991aaabaf2b0c05d87a900ca1c545588abf0752575ab55c0bb1b9e1ea403297f69b9f1ea42f08dceac97176c09187a0abc716945ac527181060c2a51ec69b0dd912062c384810b01097609185da83fb5a44a6990cc81772b1c5618b49147a02ec3cb86a70dc6072c12e81c30e861d14a4a84bb0e2a07f441f8e959d06003a0feca7d063a2afc55883a903fa2aca1fec0892bc507f6a4a84b3005e12ec0d18ac5108a5bb45188a4714aa311c448889319561f1c30497a1001e5a442ea82d700fa436402e8871013e0de45308ab5157607f490281d907f928f651e8ac2949f23744dc8a4e92eb25d452a833f112208bc9384a3d84ba02ec3cb874516921c5451e4145828a3a5274cc381178528f6b0b8a2f18762ac43538e790f7228f43bc4e95827602f2527c46f08e2132c28e40bb81762b1a0b2c16517150ec62ee97e08177293c12e87430e8a2d2438a8ac3108628c451b8a2f140230ec5588a7d157e2b043dd8de31bb249e45598f6f086e10cc1d88ab71ff20b3c5118535008e013455a80bb2b0a29825a4c6d50181293e12e87450e2a293c5a48b4b152a2abc69083171d29293e74c8b3d168e2b6c5a18a93155a0ea418b8a4f24f13a6674c8b3b16825c0456c8a410752592a74cce992fe15a6e7c48364ad2f092c00756958eda0d92652c5cd0ae6155a36bc27306bd097603286d70f2e1d143a187ab19e21c5412e8ca52d964c049e3c08306613296304878115863fdc4228ca514622d2c9e38aae84bb03f412e82d32e0a1752b48d4d30ba9097638a80fd0666176c24e825cabab1aac354882f0e2a5752b0fce0721362beaaeac00f020a5ea41b04e939b4e32762978ab4981b1d1438a8ac515863fdc7498a96913f12fc9944579993a019405786e30af2070c44f83b3076a30348b6d6bb177130365b8803c913f02bc37185790386072c1698c9d0e86019444f92ff181a203c273916d1062226c2ea516da5fe12ac0e1810502060d4c8b64c0d80ca57541b38c0d09a61762aeac10502060d4c5b8916d8e8a07ac01e87df001e0abc257881322d9227e169857b020a03f45b8802f001e20c425783f5107611722bcc0af0dc632743a2806513aa15e40e682d9113e575417880fd2e2a0d9aaeac1cd13aa587c1d9834d17a20b0caea87dd09fe2072b0fc2d906ce586607e82f0913f0b64b0c961e8af31d144ea806504ea09ec0e0934503d62dc45e881df0af25a440aa889f1bb70abc01e4b719bb62dc2b48c9d503be0d7c2bc8155105a614cb42cf0f007958fe3238bc6ac2b0d842e69256993b1d0c03280af0e2a1b8c64e96150396070cbd4963eacff2bbc21c8b10acdb28c4b2ccc812ca321c4562563f85a615ec08285cf106220ec44e835f049e00ec007845d07e95856460874513aa58540e694d305b23e7cb0cd71506bd58563a289d504f60704b0a9345113a228c1d983b5001e20c401e8357096a176a64ec0af0dc61d140328c9d0396070cb0c92ff09ba3034b2883b3076a0b0cb1f881caca30b4c1b385cd020622ccb24c7df2c7f1f7401e561985a615ec07e85cd005e20c426e96190766229cb46561986be22cc3ef824e993b1d1403289d5193a) (ReplayFast.packedGroup 6 0x5f7654c8df114fd5916a6983fd01125912840c59d0d1a049448349df83e601943aa8025004224c438a80af27ce42045468b3d2fba3b945538ad503620c5c4228ea5146228bc3dc8c8112ce30ec44983a3306e0e044ef82eeafbb02bc38a95e314e20c844228a2f1876224c1d197392e914206012802127ce02bc0f980650eaa24c438a8e5da1022a4c5448ccd14ba578cb0b8e5d14f55dee64097e9075a21dc7b68b8aa1034204b0b977b146228bc3e287c71876224c1d68b65158a32044f897e921fe5f72840d5e3108628bc61d889307465ce4840983995a233345315837a9a621c412183691a015ce616992ff24054f9e057806527ce1d520f9c0650eaa0094010893103e62afa498c79b0966149c20e85e509cd07ce01280210c121c540f9879d29a65a445a68d550d2238bc2af41f380ca1d5401280210c1224c438a81f315262a246ee9157946228dc5178c812fd2280461d887727465ff20f9c7151a921c5442180af00ca1d5401280210c1224c438a973903e60ea455841f3863a32cc8ab81f31dca3ca4a968a9883e7150c3ab84612bc60c7451b8a01241a28c4c1b8b2b14ee26240f9583799025fa44a097fd15a1606e97f82d30746480ab9cc31d0e2a28dc500920d0d2228c44f88c81145e01943aa802500421824498854308c25fdc1d1888d028e1bb427c890113260f844a882c524064bfc56290ff2fd25ce4bfe8da303622a8abfbc0250042182444887b92fee534c1218779105e606c1b49650afef2ee4bfb8b8cb037534c121981b0ef524c62ce85dd18c64b5462497b126b2200c3fc811d029202bc0ba89490ab206be03d800e80432afc0d78065004a1d544988021157960bea838b92b04b3b94569402188c21c54bc180211506210c5188a2f147227c461d89e915121a444478cf70f8e0f1a010d7830f3202bc38a80211569606e2e7836480430c749308ea5146228dc5178a390f8e311c4718c3b13d20082c04c7990966149c2f584e6878f198432f925911fa26c428d8409099a1b0a010c89319ee1a443cc886b0eae11841d6802130120f1cc0d98238966608629384e6b03725fc54b55cfa4063ddcae7497fa356221a1e3c8fd11d60c745cf86611f7e095c1e3801712fe069c100493180ca2af44988a7cb02b33dc81e8892ae5b44ac81e55fd901e124a79ec053061124c679e81af00ca00943aa84610e2a49845188a37145e28e46408a01187627a4906893116022bdc43b97e919ee224c1d68b6511fa26c4b9649319196498418e8ea512621ee4016879b0966149cafe881d23f70a6c3bd4f3d863a47ea498c691146227c45178c3b0eae224c79e90ff126147ee03280250eaa06bc8fd520386c20d7c07e8990a3f72ad438a8691108a28c44f8852b24a61d5c8fd90ff1262455a8fdc715108a14ac9298f3d946e28049068691146228bc61d875719ee224c2c889319e7a0084556459199025fa499841af80ca00943aa859112622afc0d78a7c937722443e38b6511fa2e244a982b9240506be38a831d108a06bc55a4989947227a451889f102d64e2c33384cb29b107ce30d8a3714024834348861916ca26bc4c48a3113e228ec4738793171253645fe816908160f6437686f1111a07cc1e941af8e2a5e0c3cc846123f628c44f889bb0d2228dc5008a3b11ce238c623886b0eae00849a781af3013602455151fbaf0647eac04c3a307522b4416993b91eee2e7a8fdc71508c247ec55d493192622afa929c79b015e5fd2498ca7d0e2a210c498859100ca494c3aa575b8a36199a4f6c6b313d947ee51b8a01241a1a445188c470c2a186430d91fb2eb62402929c715146e28043488a3113e228ec4738a2f1876238c623846130122c049298b2ab01328c44f890ff2fd21c5451b8a01241a320455d97fd8c32186c5b297dda6e62e22498c715108601943aa8591004a5f7416f8931158948360ed87c727113cf61d1974305a64bfc1af8f3d06c2090c0e78b4d0611455e51d88e7146227c49064931956a28c4bf48a2f18761c5451b8a01274627c487f8c81188e196c2de97ad1956455cbd49259063a28c451b8a011476239c4984991848600ba498c9f121fe1c543488c81188e11849b983cf171223c41b8899120aa251c4c28931008a1522bfbc243212a2e0c00757f58f3612cc2ef84e6afdf28c46409372afd3320490957dd8e2a1a443ab97d1155a008458057d199665f2ea968a96af5b1a4451889f117ee28bc61d8a3714024e8c6408c47111a051c37684f92f53455c31557978f325e2c121839117064d1400786b505b23cf42ba91f106ca054c01e578b973e2e32bc1c5e126915e061d58890aee312cc273535b856e4d6abb0c4cf10d95d6e4c99054a7cf16749f34e2f8e2a0fdc71780c0ae5b2e2428d81690cc54e1e13793baa6634dcc9344025804a2b02929c31d0c36186430a81af11221f1c480899320aa25fc906d34f137506be18e861b0c3222341d5912123f624044dd81af04c609a4477820113ae005a8abc62916ca455c5c451fb8c3625fa8abd1fb10e1415600281d9087e1bc25fbc4090f1a1b0a012c025157d24f62f088c722ad129627a920c804b129403287550e2a16440128a7c8acb5ccc51840259dce118418e802485a327c46409386804b1eec16f85bd108a27ec7528a31146e28bc5008c3b1bc649e40a384f91412)) (q (ReplayFast.packedGroup 6 0x17520dac1b5043e08e21bdc937001d08e6032871528e506d661c80af043e1d5c30480210ea207c438a8239036a2cf45778b010d2237f44218a3113e20f5c133837b05be284a1bdcb0115de2cf43488dfd108628c44f883d704ce28dc5008973080e2b6c2de837b1656186430d8e891f4b209c29a893302fe06049c4888d0f8e0d1c19f88f7022a3e921bdcb0115de2cf43488dfd04ce16f432d97b08473534cb4885d309662d342af41b58e2a210c10f8c390e2a28c451b8a2f1902280461d81b5047221c4436826906f508e614880af0c125fd486c802f2f821824007947d126d06d661c821f004206d438a8d95047124de35a8575126e00f210cc12d2e0a0864182434383464ed2148c00d0d66555211ccad122ae2b520dac2df015e18243a881f10e2a5fd486c802f26b206d430480af2fea00bc08790d9145e30ec518897319021d5c2ea80e707524d741b888771cf21e341a1834105220624a308238926f1f544a441b5821e28c44f8860915922b2c56a84070d225fa49a594d904ce23e449b81b502fa5f040074c39843e019438a8c3928e72cd44218a3119025bba61ccc3915893f3e35984bb07ea38047ec4c3980ca182410f94732bf6095c01087151872210c5188a37145e32045008c3b06f721c4436878d2f7a186430d8fcf1a420decc0e8aa6af7b34845514fcf95323f3c56a4c398e2a07144218a311902383cb5c82c1005202bc3a8871530e21acc25d83f50aea3f64217845d0f725614bd48c392cc157ee01685dd18c64d64bde964d293551ce3049473158a1c544218a3119020e249ac8021058200b43a898710baa174c08084b929da57eac38ce0f30cb003c0dc8241050151ce12b821f0eae00843a881f10e2a51cc9048a13967a2bbc5808aad0d22101c6fe88431d1206ac5188a370a6a14cc46a8947188e3d946a28a1311d615343c9806d30c9618e00a8472a8e71c547359472af5b1acc25d89daa8e716f438a802103e21d4410f82570cb60b7cbd881c50582383cbd682810d6608f42ba9472af632cf45778b0115b61a442038dfd10864dd47448a31146e209c4b98a01126605fc0c09389111a13f43e38347028218aabd6c1c50cb60b0412b86090b7a383c1408241047a003c74785db097251ce01e81332f5251cc42157a992822b52a39d4732b7b25045655473946e28045178c3b274628c4623886d0f1a5ea4bd68caa9e7b25045644e8f85ae3cf210fc60900ca00843a88715043e1e043ce93e7108628c44f88c811d9627ee59a83d7967a2bbca398b0085cb049c344421f80ca0b9459a80210e2a210c5188a2f190230ec10f9620869312cc981421f966a1824c36985f043e57744388369171a3a3c1258249001e04142ed8c8f28a612cc096802e85cb182401087510e2a0b941a493e730be0f5c59e89dd154d0f5e30493e730be090c4fd860927ce617c1608243005a61b4007810505b60f5c9a285db04f612e4465852d2abe514c03d81ef2f453f3e7b6981c86931824c3685dd18c65ec45dc810330c6003a172c71500421d443048fcf108628c44f88c47190228dc50082e506922e32a3cc3a306cd0d26304986d28f2092c12495bd0c0e12cc1a455bd825a03f42ed84b9001e514e16d83d728a600f2a3cc60930da51e4ade8606a8f303f40978365268a51e2c37d45909661df2c36c6b3097615d48f88210b0d700bc97f812d06155226a44802e9d1f0b4ca2c835f09660e8c747877ab0d303f42ed55fb8a5a57eaadec4b30ef61f4c3ea8210a8b30b4cade802e85cb0e24c2f9359177251645748afb167a2a9c203854710e20b942a654598486003c35a82d9212a5e343dc94589f9f2afc30480210ea21c5410f8fcf30cf43645c64fcf8d220b047e749fb8d6a06e416c909503421ee40eb975913f5618e35a9861a3e200f27e7c2431706618c12b81f115de2c045568dfd080e6184189884303563a241b48a31146e209c4a389671eca35146d28fcf11d623c4c32c015099a11cac31d39f30c30a049a281b9001d087e057821f2feb14a4bfa421fb0c2085c10f9300b0bf0e2c160985eb0c30b4cb9c92ff30be00bc86c80fd06ca0a94b3783beb0bf090c0e28280ad370b4c97f969ab0bb0c6c8655859a0de615e32f8b8909da61564d995dab09b090c84a8b8313bd612e59d9735168155ae7f5800f0d6655aac24c10505b60f5c64783670c8a6116124803c9fd71ad416c8feab0870b6c1eb583b87564cc26fbc027171226e46fb57f78f8a10f43764df796ca146c6fb402180422b0ab33c51b0cbd576e5b2851b2793058c33149dfa68a003a0f9c78d1b3a2fda012d0ff16c221da010c0650eaa1c54012802103e62a2c4ef87810f321e747bc8b352c8a2a9418b93c91089277e0f980650eaa0094010893113be179cbc1897f305e60929f3d4d31719277e032871503e62a2c4ef8aa5062e21145188c811a422cd2840c2412ccd397635984bb2bb5277e38a806503e6009401093e7015e1d54af188431476239c5178c3b146232045458a6f06422c8c59a893121fa2b4cb9c83a32fee224a0f9c0650eaa0094010893103e6179c3cc89b7015e221c4bf855f118e04ac01783912d3107ce0328755004a0084498871503e6277c3c0879d100620147bc94d32102591472e8a8d167a4ebc5534e5d80ca1d54b2287150d223974b0b8bc51c5d) (q (ReplayFast.packedGroup 6 0x224c67b87bb0f8e2bac2c88afc923310e4a698257123229545298a591a36388c64089e9226615b443886610f8e04dc966491988721a4475d888f112648143e38ca511ee272c4f2891920ce19848728167207932964f88c811bae5ec249dcfeb2ad6003c3ce8f790976534c8d040c19586019455e87151a9203040da8fc8878f3f1c54c41398bba5f9c87796d681831c546a495fb12760f1c0da871501822cf43488843146228dc4f88a011c5e04e444788930f720e8c7f5800f020a0b6cc21984923260d847dc94d322da0564a2f83a0827312ec7e780fd0bd21762060d5fb12764cc41e381b500ca00843a88715111e224c3dc83a3108628c451b8a39190228044f48ca501825cb455f888f0f72224c1d18c81194a3fac14b86911a420e8c09c8a9f020a0b6c9948e07232612cc049945f005d5cb644787b911260e8c6408ca51fd6612400786b309764d6491b95c4a30344a41d688fc994b534c3ce983682732a8c0078139097646847e7493b878e00843a8806505a6355449d918129a61e6c259949701823c549819329194a5a6e7d9800eabf74cc41e381b500ca008438a83d7230235243a885dd01821c54afd969b16795b5e2ee96d6ad372ab42ee865b111e224c67b87c70aae16242d08843162229dc5188a37145e10e47038319075a259c6a28d170ace293c0268901086202c494988d4abf71c54be88842aa3f3204a36cd21152d030606090ef23423de28c0cd552301351e38a8d46a66300843a88ab2a303534cb9c9459005e0d641fe969b01810f1e3ab81b500ca00843a887150b7a0f1c59d8b3315da2d1c57f86911d764cc455591811396294c44788930f7251b4a3ecfc715b151b61d18aff168e2bb46cf973f0f022c3cc24956aa303101c34889f119022ffc5fb91811eda06ac47888f51346251c254898505962354219894ca6632d1c57f933128562b62998cb470ea22bb499889cb14a6223c44987b907465ce43cd956b2e7e612458753319aaa1c543a88aed0d223aec20389f1188e32045ff8bf70d86068c133933114aa296468d89e92e7e2c3ca368b2910e219842a6836900be0c2c0b5832314e951b63179866a663223c44987c726610f1e3ab81b500ca00843a881f10e2a0f1ca36951f2f7a1d5ca3686912bf651f4b9689dd15395cb63488ebb080e37f44218a31145e27c46238c812fd230ec6d688930f1e5f04b968a98a8fb2b2454d8843146228bc64097e9187651f47b69814a8db2ba45978afb167a2a9c4218a31146e28bc4f88c471902351461d91811eda223c4498297303623c450c87c909f613c4a36581b9bae208c89a551f8ea21c54a8f8ae7166a2be44218a31145e320461d8d17111e224c3dc83a31fd65cfc5849849001e1acc25d8ecb0eed547e3ab875103e21c54348951f2bf72bbc5808aad1bfa06cc509551f8ea21c544218a31146e28bc6408a0118764e8c67b88932bf6547c6908a9caf833db40d588f1128e2544bbdc2e30a9557eebbd8a9a878f06d438a83c72bf6210c5178c3b2e86224aafdc3c7036a0194be095fb157d5f0638a97bda4a62b4abd8d47d2e59547e4f886912a3e36b2afdd5fb078e06d438a8d490d223aec44788930f8e5ec47e38acaaf631a442c8c843146227c46d6878f1086164451855fb878e06d401087510e2a2b24929cd491f8d0f5e2949252878f1c5403280210ea20f1c5778b01108628e44f48a2f18762cd41eb8b3d0d2237f41338757036a3aec44797b10f8e2cac8338793141e23f48efd2590cc10f1e0108d55036a01943a887152bf60f1c5748afb080e210c5178c3b111e224c3dc83a31fd65ce401595c10d66003cc2491deabf71c544218a2f1876223c44987b907463facb9c802b0f36570405786b32fea003c591984907822c221e3c1b50e2a1a441e38ebb2f62210c5188a2f19663204bf48c3b1126223c14b95fb15ee3c6c43b9268af631c544218a31145e27c461d8e2f11265fd4c0d55fb8e2a1a4475d8843146228dc51789f1140230ec6d693a31126547e3c78590878f00840da87510e2a210c56f86910e2a28c451b8a2f147227c45008c3b13d238bc9d18cf711260e8cb9c97f5078e2b929d0c70d16c2460249dcd5527cd24ce203869103e6367c3c793a11276291c52089f31382388c4b88932a743101c3488a5514a627cc4e08e2312e624ce5ff89330a8d06d60da8ac2926724cc299817f03024e2444684fd2a3e05047d2421f900a1e7410f8f789703101c34886190c3607cc6cf93a10f1e291c4f989c117014e8634891811eda23c447e87c72ace27f452993a0aacf101c4f88c47170135563ce985e9277186430d912b2e5a23c4ab3889083bb090c9a29864836b0194010875103e21c542de81b51dce24ec597961d15ce0774598493b836a019477380210ea207c438a85bd1aaa2cf45a18aef2d3a07764218185946228dc5178a09140230ec6ec8de324f20a4c27c91750866051c48089a51276370c0c281dc9aab06d438a8d55108555561c581c505a60c0aa3ec78f06f221baa39c78328c34d745584d5594625ccc56043d79aaa0f5a9dad26f001d4e6e4218239a73628c20dac0650e2a06d43c08239166a455e5b18842847306d47bc879d0f02182403280210ea21c5411c94d32d22174c08f8c39a1de157a11cc843146227c4640886d07ad087e86c8689023a) (ReplayFast.packedGroup 6 0x27c461d88e707c21e4c59c8aa70e1a224c44783ab0f82613a3c9c8431476239c5178c3b1462259c4f88f4315520c4c63c929325120b2c449888f19ee0eb41d593ed16ca449ca6c43479dce07c41a38843157e18245178c3b07c228e44f48d17146227c47a18afd30a237f46d6862f0f02099c59393b920ce559c55443e195d23d0c57543478b7a17ac5cf85e104ae1e4a0c2d74b24f102d655f80b5030a1eecbf68e54830b04e456040b581821c5403280210ea204e405a8bb90baa174c78f810310061fe440888870722541c1a9834d24de12ac0079803007902d677381f10b7a17ac5cf85e10bce095c4218793157a28bc61d886b03e216f455f81851e86224c67b8aeb164e2bf456b80b5220506165178c3b146e28041a388ed146e28046a28a31080e37f47448185104e25cc5938ad707c2186430d82df1f491e4e4218a2f187628dc5008a3114123b9c1998793165e58745738b3116462244b1e86ed1e861864149843322ea25144d2828d851a370a3c9ca3913d228bc61d8a31188e32943c98f4315d62c9c57e9067080e37f4ab3854d0346283c5544ca5988e27c45748b3915f637242038dfd2ace15340d18aa7141f017cb654793946e28045178c3b068e1e4c476c18515f91e4e51b8a311a8a311c2038dfd0a9a3a240d1805f104e492c1f081858f7606121f0cc47080e15345938aa92ace01b4652851911da618a1a3caeb15ca2b7c93c8de31bb2185430c861b052623744ca843f07c206d62008e888273030443580210ea2019438a87570f3202bc09c8da916762ccc5768691036a3f3c56c83471d36295452c896913d2283c55582c70f262bfc443855f06d2017c87082e88f2727cc2038bff0f261b0a507c799015e25fc96b880f2ee11e4e13382c7035625744a3852f141e2c3c3c9862f20ce2ca274dcfcf28f90d1e2f38e9b15fd06d601087511b522bb40328b33027203043cc8715068e2bfc0da8ad91d3651f452989730baa174c07384b312fe2aac1d490789d37101c3ab886b173e178412b8b291f8e29545298a5913823d944f4854d20ce198408b907c9b5304e4060802100ca1c5474d8da92f7a3f3e3cc80af1c5e60bc015802d09665dc499493030ff6003c35995c09c5f2e7c2e585cd1f9d36a655f87150ea238bc3cc80af1b52221c440855f101e04ac4218a2f18765dc401783911f9136a63a890e50e2a36a43a887151c5e4d22872c7151c5e210c5178c3b0f3202bc44788930f720e8c87295cf0966139c4078880a1cb20bc3bc834f110d40f6a8388889c5f1e645cf85cb0b9a210c5178a39187627a47e788931c5e5d227e7c3910486595441783649d3704e4060802100ca1c5474d8843145e30ecbcb8fc715a53a6e55f87150ea20d1cbc18e9b108628bc61d888f0f72224c1d18fcf1b532ad44218a2f1876224c44787c719ee28e44f48691146227c47e38ac91b5a37f41338da89f9f4d645dc8e9d9fd6003a74dcabf108628e44f48a2f187606d4717c5e1173e095c447889319ee1f1cbf18fc71b532b44833906f24d104e609c8ac2994b27c44c291f70d8d04e603280c1004204e455e490b86d60c4c1e641398c1204e41a3c799015e179c2ea85d3110e4d64440855f09661fe45a691cf0722593209cc7150ea21e640578139068e5e0caf54347af061c543a88347121530de56682c7153d26ee56882c7154526be570861515c9242e4218691145e30ec51b8a010c121e643ab886b0ba626ec55984b311221bb49c48dcb12fe2ad41498a9f160e37f48ba81b3016b242c4d780b4868f5e0c3cc80af0ea21c541a38ab30c2a2bdc2039374827318243cc81390bce17542e985570abe12cc2c7897f1c1904e609c8abe8a83473c01e41398c121a444218a37140228bc61d856302722acc1a38541137718242e984b30f3225fc2ea80e710862acc34881b5146227c44b9875710d6223427e87c71376186c61b8dfd1b5a099c47b88dd16ca243c50b80b4986f17540738acb20f22a724ddcad120f22a8a1a3c8431566182434881b5146e28045178c3b0bda3f3c1a3854191221bb49c48147052613e455a84071bfa3a240bf921a868f2e7c16086910f321d5c2de87b9111a13f43e39095068e186c5cf82570d22210c51b8a3113e23514517886b0b7a23dc46e8b65121e285c05a8acb001e00fc4dd8a9d058e25442a083fb08661b0c23685190f2526ee5cf82570bd628ec4738a2f187607c48d581c505ae0c0c18683231376262453340b58d22210c51b8a3113e228e44f48d45188e101c6fe8dad1d1215343c985352172008c28c938b035611cc05a8070868f210c518897315a22bdc31584071bfa050474481a3104e0d041a3836928b907760739078836b1e64c36978b07220b040ee41398bc2231c78f40c180ca06d406081391666612c5a341398e2a01940108751036a030409c8c37194a587474d9626994b329459c8565108532962c88ca50872210c51b8a012c0d3296b9a8b0c8b235cd45754139818206d4010875100ca1c542c8985b0e2a019409c8ca51dce38bc5748b39164a210c5188a2f196627c46408c3b1e36375c6d493569c5f1c540328139194a3b9c6a4888f112633dc3dd87c715d62c9c4218a31196632048c08da98f1e37cc132886e8b23616c6528ee70b222ba459c8afb0f0636a2652d69d1d3916466a48ee7111e))))) (q (q (q (ReplayFast.packedGroup 6 0x345ca48800f00fa5e8400782d70baa0174304864301261be484d856d22822bea37cc93d1621082601087d104121de4b6086c100520a449dd86f91d1e002416a83311b353a3e00782d71d1d1be6360802900421f44b6082910056415498187150df2524649b8649239e175237cc0832f42003c2ea82d70c12190c02e809310862b145188a2f1902345c37c893d92822b32104d6c10d8200a41489055043e00843e8882b105e1ad45b9893d0ea2003c03e80fb0baa176402e86490c861dd401e82bf2206228c1578209302a02a249ec93d001e3a3e03e9798927b00a40e7875500421c54041893d0612003c09088430baa017451786090126345c55b86f9a1362ad2360d6c120aa02bc01086c1300e00bc41584b32ee2203ca4846c18e2a0084981821f1d1e210c5188c8120aa1f44ae7882b0d822dcc3a881c505824d4c2dd97212c02495c324803d047a0abc14081d706d221c437c56018746580401e970f06d25b82ae7c7d1212a5fb2360c75508c2006c01087d1212a095c38a9303043e210c51896c120aa02bc347882b105e1accae783a3001e00fc7f3966106625bb451b8a2f147228a44be88e31402345c02985d50c862adc3608ab4ab9f008492b88af1e623f2c40795ceac031924b374e8fad82415401093032c023a3cc03802f073e20bc25997692d253a3e3e89095038a60542ba87790eee5e1c1388e8eb02b0c8c359963d2b21580655a80210fa202bc82a8755304600bc84a82572d825804bf6c5750ef21ddcbc3827104de3a3e25d800f1d1e5f9e01e86490ba95ef6454956b0ba9580638a8021043e4c0c3aa88431476239c51c89e9145e345c51b8a0111c628c464089f108c21a3c415882f0d6624f4007803f00f228a41868ab70a5e1b0456283a324ae5ea4b7796550c1230745fb94ae8d83311c4f48c8113e22b14b0097a92dde5ef45fb84010d8225048fe929514fd5ef629797a92dde595460e8bf7128247f47e790af14fd5b0682a80210fa20b4cbde802b005203f4b9c945924660ed4b60824b22da5f4625d800eaf7b415401097c11aaa5ef2be0c0af0fa2601c017882b09665dc4b60880f115d5ef682a80af00421f443aa9823005e566e97f984ca0ab00849819054aa730e24c0395fb0c0d4c0e45c9302a0ab087c01087152a722c0482a8755108628c464089412b362b2abd5cf0f115e5e0eb1f965eaa73087c1c4802120aa1d54a9c959b05225e0c09797ab05aa086279ecf3d15dd5eae097800f05ae0862bcbc12f105e0862bc1c38905221c544218a311902311c3e898070c0e20ac41786b50966523c92b8f310b9a003c5588fcd00ba017c6fc89411621566e169959b025e0862acdc3890fa2601c303882b0d6a12cc3bd82492b360ed4a7896d7ac7e00f2acdd8071056566aa9cc389064654e414896d7025a04bc094830b0376086c07280db0b625cb604f800eadaf0e241489807073e20bc35a963d2d2554e61699539025a04bcb49553985a60c8c1c487d1300e181c41586b50d6612cc26e877b2a7258f49e75539842e086c40e94f124ae3cc432491b90b624c5282ac21f071200843e887512a724154b96812d025e5b5c3bc93bb2e6b0cc4185572d87120084c0386072e5a57ee41584b3292141563a8838900424154afd972d00560cc4c35572d901e1d4400d8389015e00843e898070c0e20ac35a86b309661deca7892571e623f2cae7c5b5092554e63a8821f0042573ca9c565592822b42a9cc38905221f44b2a812d025e3eacb6b8779277654e418456d7905e1ad4b46c1cf2e0959561c48291300e0e7c41786b5039e0c24b1ec079001d573e010821f0ea20e2482a95cf2bf70b4cb8283890fa2601c303882b0a4e3c3cb4655cf8ea2087c1c4905505a600843e89705300e181c41586b509661dec12494f12b37496ca619256a9e3228ca7885da927b190c007809f0901087e01087150c6623041eb821f11821f4431988ad105a20ac73b88b32926596c3bc84bb2ad6175449e8ab4aad7473c1ac83b6927b08bc1d1893d21b209c4121826f06060c24186805f108628c41598973104e14bcb1a833f06e22c42ab3c085276d546ebb4855e9bcb379493c4da5904e3692a45cb750bda51f65ce8884a09b14bc826545f84864d12a2ec2a3032e07ba826d04b20994fb62d28556a7230214483538986262a9a9abc3a906d60b1c4ba4f8981fa3e24a2c5349895612bc22f53318b560c8c04181731f194c0ea4592d6a4d3276c9f3521b849606828fbc125024e0c12799c82d1e664b228d0ca63128229da8c0c9f117fe06ccab351279dba2202881c81d21ee1dea872c5a5262541f647889472b36233283dc79b069141560e78195032261ba7e7c8f1171223f44d981632eb53e9616588d49ecb1a444788b8903f6263c46689b32bb6185c82a402180422b1a74dc001059a0604bd54da99ef224da699c2d906c9329614d881c85cb1784440880505ca2df2507c2a506c123b616389508f2708ec1af43e18bce36444db888116fa3b7409095a90abd0d1e9c88a30862f3de43ea8ff0827306c418b8df5018327c44b3907b130902d66998a3080cb385416d883080432b0c03281390182008438a80b50c12616c38a83470c12546a1a3c60910d61d440f88715068e179c96d92df100602bc9dc88870abe0da4a83805f0986210c5188a2f1476) (ReplayFast.packedGroup 6 0x3a743e8879d0f3208243608bad12793a76919882d1e1d24f64568b8d0bb620b47cf96948d83086c7bc837b01fa00843e8879d0bd24f9c5b985d90c9250bc25d803d0a730ecc74e437b86f6086c3cc878104121b021bdc37b04363de408780210fa2200cae787990f02082438a893d0c1214e43a89617146232047c4cec126ba2b12760cad315aa1a44bee4539908628c451789f112ce345c75c8b3d166a2b6c5778aad2ed62c443488df329b20c4c16394df0a7214ec0d5840516fd3ae65188c8126ba28c46408e8f96de2a6249ec5d501ee595c111437b84363de43cc878104121c542f4837a8d831c541bdc37b0ea21b021bdc843146232044f897f113f5088e1bd85d48437086c49e83e10445284e15f803c927b008445c8223958a1c54104822324110deeb26855e8447086c010822329a62e34a1786ff0c920dea110c2210c8e14b2119c02b005a24f2110c7d1115a22cc41594930aea437a10dc2330ea200843e88e8f0436088417a963f171e201e5cf85eb058259ca17ac2f5100d08862f089b6843700843e88e8f043608cc3a88209142608843238649007a0afc40e91030a5a08f4015893c84431f44ae787510b6222b4459882b29261de4b2d84b309765ef4a9c812d0441284e38a82330ea2082401087d11d1e573c4218a31043607c43ab863307ae22b4459882b105a524c3bc965b2eb212ecab583b7282251fc12b9095001e017402f8eb914262cd275ccc81188e539c6fc95bc8dff1acc25d86fe9d1f008438a821b117238ba72fcc05152d38be4218ddb946232366408ac5175f2504558421b80421f4410d88b9175e22cc7178b8e975f22e41d9978305ea22a4bc5421b841200843e8821b175e22bc459882b0c8e1924c304baf87660ed4bc1882b2575086e3e888c104362ebc64697c101fa16d41248bad171932363e88f9f1a0209245d687d11fd661b460ad843001d2ebe46083b3076a2274451893730da2ebc8b6800e975f3e7c00782db10620d260828ec1268908ce104802104660d24403cb9f171d0d2610487152c2e28c4640834907f91b06b0b8493946232041fed7f115890d2610482330eaa02bc0108349117260245cf903c8693082411980210fa20d24be080fd07fa124c32385410042124c32486470fa2228cc2285b58ef220bc1b343fd905615d48f897e6869300843e890d91f3e0ff41a497aa8a832f44457434980420ff43e88541005612cc1a498070ef620bca7896148a8300841fe802f01fa124c45185cb240620bc7da44938042495c6468bd087fb1f44415882d0aea1ddc5e884d7240508ce01087d1044608cc45c82f52c7e22b4457864907fa172c5c743fdad7a00f217ac0290fa220aca558271172d08ce01087550466088c3e8909503a20e6c1c482f507fa58fc45688af0c925c3c01e43fd8fa200b44158e5f0aea1de4bc384bb2f7a1b0401e42f580421d54119838904460e6c3e8909503a200b4a97823d05ea2eb492b966f18290bd63e8882b113615d49ac85410ba908ce3e88633118214ac456881d10562942111c02104371f4412187790ef612e45e8821990563ae492b420980421f44104821910063de43ce879b2b9e17a4044821f2c8a3e242ad86d121de109c3aa877f0bb2174c006948d024218cc45782470b7108661048715015e0864421821b043f00a41fe421b8ea202bc010821b005a12cc2f297c12a35086e01782c11aaa1f44981821b06d259b210dc1c5212a0a0411e81ef0436087c18482d72fa23f4a10fc08701020074007822305ea3eca10dc82b105a1ddc18484bb2ee90866104875512620864b22802e843300841048755015e24c43e890952b360864119821b115a58fc10f42338abe5aec5d74219905608cc10c421b80421f4484a80af0436496c92b821f8c92172cbc7803c84371d54af1802111465afc007833114550866415882d0ef209bca7c420f905a0c12104c71500424c0c10f87d10412200cae78843145e345c5188c8113e21e6c3ce8f79100a201c3c084930ea216c42da82191e7a27ec43783690436003416a81bb0d6a116c7ca820f115e22b43248ccf2f71083e0dd82d506124becbb4811f041e1db46ed421b9d1e573c37c93c7115e22b4a4686090c92587c049821b02f204c42e880fb0efe1acc007421b8646086c07053c7905a5d04747c07d175f5f44bb44247905a020cb4942198f3a3de440187d12f2e086445788ad2c7e19242e5877f048e523210cc12f105a086210dc21b061516d6169838d01fa5ce49199783115208645c644938e2a0084981821f0fa2082440195cf108628c4640879b0f3a3de440288070f021d5474795fb175e00342158ac510de0da49e3801b0b6a124a9e3c2d501060c2435a82d5270a4eec3bf84b9278e04844188ddb8baa19244548ddaa9231984b2a4bafab9e210c0e78baf003616d4a4884bb2ed217640909734a92310ac249c49316e6117a5d7c08329221acc25d877f0bb252340908baeabf74c0c096812f278f4f1c7d555cf8c8639daa48c083146228bc6408d17001e0b5c07d805d0baa024c04f86090df22b142b4935d2c694f1e1868845228328c482acc8110da2b12747c79b0f3a3de4169838d28b24eec97d93c7061124f6c0395fb005d1b0632488b28413415401093030fa21c54b6086c1005600a414882090ea2210c5188a2f1902)) (q (ReplayFast.packedGroup 6 0x1d043a68715117a20cc823821b2c7e22b43dc87df007a054c2ed849d17c2587c55b4be195aa2cbc59c8b3d0f062f945f0935cac3f3b9c562960b148e0ef2b05ce232c15585655a8ac5157a2acc7f284072d49582e6858ab29a7734ec6fc56018bce3c7aafdc7b30bd62202aeacbc900794bce97988b2a94b174ca5285daa127424c58755c38f6a070437152fb951a2a3c34c8a83150a4bec53d55bd95a22b2c54c927314c556b628584bea95300ac25f547f964e05ac5394e9f801a1aa474f546b8072002c25a81070bb5301e18f8a5e81e3301c0785469956a2a5c6d78a60a8632a943488aa6a5e7177496e4f9b8fce3e6a8e2d0d928fe174a6f5c50f2951015e02b8deb0bb6135c2ea4e3fa6b20e2425d93592c960a42717c9492e5e003a606c4b913b52ec634889508af32e6c138839e846712ccae14219907651a209cc8b907c10086561813900421c541198e2f181a191c32482191c7e47142bc8cf10fe203f401e83b317620da4bd34219843200f28e2c02110565a1271fc0211c5e200c45195d50af138be3d48e3e981b04e4119802125e6303471791c50af21fc45e888b2a38b38bc010882b0d521aac78791c49c5f008440185790d521aacaea8c15179d303638a8021027208cc9798c0d2c7e20ac2bc88430f024502606ce2f0042200c46085790d521aac606948d001d4bce35387d10f2e4bccc3687791b9e092c8e2c03d182b0ed460a5043977e00f2717c0211d2638bc71fc8b92c1538be0108e931c5e38fc2bc4e938f5a33c407e96909c7f008471786a90d563034a35800e9c5f1a9c3e887970ef2090c9f34dcf8d4e15d2119c1390e8600846e786470c9218cc11987a911722e3c5cb8b9f0bd609dc2968b4998b22072119c0211b9e04e43a186430c122d2438a8e3f108628bc68b8e2f2861088635387d10f2e08cc11097be9c7f2b143198643108628c4640864708ba482478a821f2a72172c67886e310e2410c41786ab06d238fc0074e2f908628c45178c811a2e3cf437c8e932f51373e09c87431692008471787a91b9e22e47988b8f172e437c5cf85eb04ee09ec29686e3103a20ac35487df24ae00f425f91c4ab37052401e556b82925932717c7151c5d54e60e594d31e294d1e9a38ab0aa3712ac01754f189ae176aa17c7d10f2e49a296ec5d50abe054cb2652698d4e596c3bc92a70dc53a765cf87b125b9086610c88031ef203f474e421984921f7c1d991f104321dea49dcbad0fbe0ecc49d942f23030b6c92f425d8972395412e8b72a0fb12e493442f58f320bd27b2c2a529ae172c4db4f3191721f443cc82f5115939567bc857493f71a444388a4713e62fdc52089711382101c5ff8d9f0a8e15343c788270a660d0419f8113030241f2104c83b1e6104e65618209004239544fd813923023d92a73cecd16214606a7d8d0d173d3d9638a8ea39eca210a104c20915813a3ec2c856693f704e4104871513f61d44b0b8a311d463a3c8c04ea39b8200826e8c4071ba127ee010813913f63706a7d8b9f0f623a8a4fdc7151b82210c518820913f5370638a8e5507c2210c1048ac129ce2cd455683131b81539e2b28abca78f4f1c573525f8b9a497a7b2cf651579524e00584bea91b2ee48b2c3891c153b062af8a29060e06fca694e8fac2e28c46408ec11d1d37064228a311902370456249fb9dce45944fd91819686237c5545165966a237c55249fb990227c47668b0115de27ec55687872b59395601088b904125bf472a4f6594623b0664096ea9d1f588459a493d946232045609715158904e60108e8f127a04e45bdc633100f178478f413980423a3c49e8209100e11843a891650c12190c38a88431462259c1f08ee71eca2dec7fb8139108628e44f48a2f1a2e28dc5008a3113e23b9c5698ad515ae2b445668acb2c6a3b0453f906f1b9230743c395b11f9d3d964218a3112ce0f847738b9f04ae34347fb8f6502732a5c163813915f2538458441399fee0b1c09c94e1291904e61638af302722a127b2cff7108628e44f48a2f1a2e28dc50088e31462311c4f88ee715a62b5456b8ad1159a5be4565963514fe2a6483784090802430c60e95b11ec94596403875100423a3c49e83e10e2a210c518896704123b9c78f8b9f1a1a3fdc8b29753156e4604a708af9153a523650f8a82a3035d4c5698acb14fe04e454c51659076573c240963f24ae1f7cb8c480780423a3c49e83e10e2a210c5178d1704123b9c3aa821b22ca1824323864918b2201c95d8b7b26064f1c8c097592ea6538455a53c7965e2be4b9f8b08a6072b7c5708a9b25f714bc4764b7b971e2dec7915181908628e44f48a3115e62c1c54f906723014aee56a8acd159258d46d34807973e1ec4403516580423a3c10d8755127a0f8438a8843146e28041048ee71e3e2e7c12b87b11a1a5d64ba990df100e1ee48b28b2f15ce342c5845165908628c451b8a0122ca53845868a9f2b5a2b828b2cafb15e6372c56f50df807200ec3ee83b7116540f6005800d07e63a7a7cac967058e0c4c1b59097130a49448b2421b8c8620ecae7963f24ae1f7c01e864302ae054c10d85da828b051400982b89d1f008445c893d8412544472a46cd95b62ab4360c36b06260b1c63c437ba6ba3a3a10dc83b09021b32104c21b0f3a00841bd82090c66619a104c0210436200c1bd8f7901fa) (q (ReplayFast.packedGroup 6 0x16f45588abb061a5e4419294470d225e5c72fcac701e30ea40788a77220a2ab2078c3a92ea65fc41b88a47148225a44ae8c3b12e214d493c920511220cfc1a08a971cbe1f1c12d900301e15e5e5808b0314ce2a74bf8925522295e4655a8ac7158a2af41d48d6706e227ec559578f90c620dcba7578b958e5dc45628c35156e513c8db57838d22101c858577196022c0cb9a8af292332b5459e8919167d5d3e55d8ab1158a2b1c55b97358c2a50aab39cac715662adcb398abcadd31394b74572f9ef2181cb74c4dd104121667728aca8b931c8454542e58042164417285c90bce21642ad85d50aae047c0578b7530210b96010859105ca22dc40380210e9e5ba2b90caa7153a2a9454f942115355bb671b8ed2add35bb42c8802105ca3b4445b9047055a20cc3a6887f1e62007c78f85eb0bda0edca08814d02a63b4c047972110be5ba2b90c86501b616ca769c00b2b5a176a172c0210e820b92689d05b2bf646aa172c0210b22344c46282e49a2700843a780210e9a008468988372dda1c546ce859b1da63b9456a4d1380421d3c010874d2dda344c56a8b3f165e2a3455395eb200d511e5698aa5166e2be45918a6f245f0ea48824ed39da66092858d14b0a8d3b4e3488ee5288e2b2c53f8ac92d5a298c20390b1104e3b4a689c5910042230c68982e585ca48ba689d6ed1a266092b7cca8112f22a6a76ccaaf15e22a5464c8ed89a275c447728d12addb0084b718590add72bf45868373164d5b8e4618d0d173e545ab70c31514c15b068608d0a830b061459b513d880e44f2b4ac8370baa174c99096b6ad0b0aa40f7567595b62c045a5966f965629dc5569743220959ae35a94a50db24d4c2879790ac174c8436c4c4b96062c4c6258a78ac0f582c55b46538d56194aab5c5dd2a1b167c2ab4d039a061bb2981c0a900b948b62038af099d309d413b8308998712cc2ef85d29343367c55945918b222afa48cd5eb2855164601085911a522b1c5628591004234a43a689a12ad624643a787410e9a2ac400f8ee516b22adc53e8a6115761854b354b59810e0c9c2d3922c9343008477d80210e9a2d6466187410e9e1c5434889a119d22b2cb1a8ac92d5a3b5a674c6910e9e1d346748a812606412454d4ce98e9e33a41b886911c4214bc8fed75321cf257452397f09c432a1454f830f058e3882674ca83153a2f868738a1e93432ac4010874f0b222d643a68cc30e2a2acc55b83a90d22232455a8c9d2cde1ee46748a7d0adf10e41d4869114c249fc4cc8997134227c46238c3b1806345c4738fa9004a375c8fe856f17c133a619385ad19d234dc41585790bc605cc3434ce9993a1a4455a8343880e33a4162895113de26f45ff83430a9533a620383050606017c0d18ce8a2e7063c0074c35abba50aa5acc0210e9a2d6461a8d130e2a26bc1d48abb06e253ac64e9172935f26bca1554eb86e20ea468f917393f62bca68fc4391a3d344e5668acb159259cc5684be18d2248345f08437171530d601087410b2234a43a7874d0e2a20dc6ce885f0b360e7c7728ac915325ab453197f122e6291a1cfc8371f6e344c99085db0ba6048c1c48f79073e073c61a94949b3b5a542c04d13906e3edca0186d92d6e27b4a5285d51c7612cc1c48607025e3eaa5f0c6ed0f8a2e2a5accefb00411646010874f0e821d3438a8ee717c2164442c8803119202bc6898ad5151a2cbc5928b3f16722ba459e878306e2364c9ae982b154e293420388e715f644b45ac8a709a272b142c88803015e0084464885917c21d043a7874d0e2a36742ae805f1a262a545788add166e2d147e28b2d1d9a25e45238aaf123e2d646ef8a789a27344c1de8a4118764f2e33a87bb2ded344ea95842f077a291c71196068b232f8401087410e9e1c5468996750b222b545468b2f164a2cfc59c8b3d0f064f2caf5950ca79720dc2c68865061a53ac553837703624f2c8c58a46a9d70c3469b94b114e116465628be10b222b1a48cccbb2d0a54aa2c8c71500421d343a0874f17c2344cb3a8abd1dce5b042c894eb15ae2c3459386151d76246477297d5161a185421c8a8f14e64da48e4840513de290487f97b12256336c4788a551a36388c2b6920d012e23f2a75c71500421d3468987412cea2af477396c10b221e0c3dd943b29d516464d78590a9d72b346858a0114ae53aab60d52b085e2b043c18de3197a27f2b3ac0210e821d3438a9675165e2ce457d8ae9167a1e0c2038b619d9a2d847dd5675958a3676010874117c21d34b3a94350e2a0ef45208c3b030a367457597e324f136766ce8ad71b325cec4fd4185830a2cc26cec4070e231e0c6ce8710ace718547084d138042344c2ee859f0d06155c40280ae9a2700843a0874d0e2a344c56a8b2f16722bec5748b3d080e5b8aa1acb0115962bf457c8b032c3e5b02689c0210e822f843a687152ce620dca1a842f156a2b1455e8d1315d62bc456496452d831e0ca1d4d13957a2b0420387831a261eec5635673ace62adab14c4072c515a9600580a4aad71774631859f2e9e55ac2ad56739dce59cc56397b515665d0c68589fd13e25d5455a84071579330e41b859319865a562be9685a6425292b39cee7158e5ed4559966f91c2342ab2bc5072949592e58987bb16195196a328aaeac8b2bac3dd8af0ac43587459b561f95fa1eec5814be18042) (ReplayFast.packedGroup 6 0x2ad4297897d157d5eae0e4832523334bf4114c22d04520afc0f7497d9f5225f4bd58ac11566209453e87bb0e42581a4bec3a906e225f45238a55079a4d7444882b10f024662bdac5ad064e21a2b9bc83304a222fc45682ad286a0eda912c6892e6e175a762c9191d8a03c2135c6a70f2e1b7436f96b504d53b161728ec5236e4892955c32910d14896955882b28a23d54adc9225119216b44348329003e03740b9817119e2041c36e800b2d6a35fc2e95451905617542ed90d92d6a4f2e3d686dca557232443085ad244b5d4c5588371156a489454b51b7919216a4295886110d21a2c341882b272605cc86c8bf319e209d44104ec5919220cc1288d2917ba58fc3ef97b492332b14762945112313b169559451236e03c417297711d8a2b445668add0c2a4f2c60c92ba9d8b0b9407894512e9e3b12bb8c6a70f2e1b7436f96b50396070ca4a574fae9e1a9cbb852aba36e514407882e515623b9495597bd8d4e1e5c36e86df2d6a071c0de9494af7320cc76788bd27c15ed61db81531d3d5eae4ae869915815e5e0e18bf0af235ad494fd795254e1df28dbc46128a22ad48db8ad115ba2b3430a96351f9229545298a591382346c64089e91c06159c438929f099610f41c194aeae9f2504523974f13821e5c36e83f72f17380c55b51b7a8a22aec4a08a4118762adc8db8ac6aee32504ba7ca4118764f2c563566b95a22b3456e97f10c2a2904b0acc3b1f914aaeba997f1216b291c5208c3b279632649558b449d8b5dc457b49338532585476289bb12653b16b3590b50d4e1e5c41186dd07ee3b12499c37112662a8ab35d7f1216a290434c8c3b0cea2d12b0aca6d14d25cd453c429995ee2bcc5818a9d14ce0ea488a829919b5269e19389a69d8b3b14bf8560bac8e22d2adbc131029a05e2a77c83103261b7aa75c329134d514645e9047106603c45ee87dd0fbe34a41db81531d3e50d645e904710660b944318bdd0fba34a40a996dd0baa176c26b84bf0d5220c417986e09d3f17542ed84d7097e3b4c74f40f181e22b12860c52f0d2243026b3c8c90b5221a4a1a939290b3101cc15456f885e1454248429196162a9c5468a7118a62ba2078c0f111920b9414888370b262182148cab1157e2af407888591ace2adc3488ab511920b94297856f064e5d4c4c289fd052250d6464852b1ac61a0c06b91af09320fa4a77456f8a5e23241728ecf0ade4e4e464852b0d161a0c09490d902ea00e401b93932777208440f879d0fdd359e0788859156a0b9455b88c90b5216b429793bb0adf2b1c9149753064a2acc53e8d670add4eee4648d2917ba1ee49149753064a359cb0a52298a5e1a444c289fd05230a44559485990b22ac2629c52f062b0c5462950c1a1820a4242ccabd01e20b9455a8abf119221a42c9886310662b1c42c8ab6a44b24cc530504d95aa2bec553941514e12e0657485af14e103c656280f1117a411c41982e510c60c341d18d2917020c9c55d83bd149a239c5588e5fa1ea29825c0c0f1117a411c419963f17ba1f7c1728ecf17821ee46948ee717020ef25e0c597007a054c0ab960b0bb52e06ba983b71702054c24e85da9703291c524895d14162e042978b0917ca2c325c0caf917ca2bf24fdcb4b162257b482640f1957e03c455d42b9a20a0ca453b40f193f60ae40788b811cbe2a5a5c0c837064e5a542ea859722f616024fdc91929d62aea499c31124490ae615c8aba90b314bc34889412ff250ac52387c50f8e18a44e0895d1202151c16682cf24510e7e2978fc72096294a15cc0f1073e2cf459f97492f52290461d8cdb05722c2a1cfc0f129d60ae6172883710ce165cb4a42918a5e1a444a78bb7080e1c646e595b70d861ee4a28425f80a6047c04640f1957e03c455d41858652219a078cab129d620dc172825f10ce0c342de81851dca216472f8329155e50c40784185a9d620dc172825f10ce15f41c4974f29660c949768d9d1e6611146ba91af10121ffc26e8607025a5c1495081a3277606543bc8ac5077a291c52089f318762b0453e81850e364d0a12fd4eb07125d3ca59885d0b2e166c12f8acb15b62b4c56494c11b3e2b5c3c0829117022a62148c291106e3edc00782d7060a20c471d960b2cd5097ea75859b0b2e16f412f944717025e5c7728a9b155e2ab40f88719126650aa12fcac7157a2b14ba78389296653ac42e85970752097c41b837112825fe45238a41138225c4131834101ce0ae47db85db264212ec36c8e3b001e0b5c95042b9ac8a1c644fd4263858a209c5e0830484bf53ac2cd85972e9e21745808af9160650d45338adf06e22504a1583a92ff20e7c0b58719148e293427e861b0f8e07c44f988e711fa0f444a982b904c6097c5fe54ebaf162ac285ad0b5169629e45579415858e458285acc35058e42d4bc84c35953e5cd455649af935e30d438c94ea9cbf0c342de88591cbe2b6cbf88381148e27044b4926d14c60ca4ba9941505cd397e42c830d1dca0ca4a2386911cbd2166565885906525e5a5c0cb8115962b6c53197f12f4f33849364b81af2e2e04b57cb4b2e865aba5c0c2c722c2299438c8a79170250aabc8cb112bda474c53b50b5afe2291c4ae852f21695e3e7088aeeae9f0b94bc7830d2e9e20dc430859b2f22447656a8b3d167e2c94ba48a71223a5ea2bc8d78f2e9e3bac41b88610b36)))) (q (q (ReplayFast.packedGroup 6 0x3ca456241f5af7a50f44198ab5058e182416f8cc92fba390c66081f516122d26570836b1c4107d6304943d058e2ad432386491c860b1c1b58b4916464f1c5738a8b137e272c4e789d308721c841878c4712ce351450088e705ce408489d86f1212e23c414381f5293e23f25a4c8bd243a17ac2f68b9f0a5a2df45cb8277169148766b482df110226dc97d878113de5be420386ca9c872c44b448aee999322f432486471066390c41982c706d64874583803d14d22ef41d18cc8a43b14bc90e52fb85be22044db878112f24beabf1c36b058e368450f8a5ca43b0dac16388ed12ca36845304e43858e2cac53b803d06d633243ef8e429e53230c3a08f29243a38fa660c8c319815f763a685af1d9d5f56005800d05b950f6a1e8ab0af831d3c40c543d956a2adc297943caf7f1e5c46087d11166205c3bb92690a565ad21d3c3a720f15ef60788ac280df01bc2a452e18a624b8294ac71b25295d0e16c9742914312d4450578980325e22a7ac00929e9372e38c8dcaab170c8cac557918a62171a8d2d2e523494ffe41d93feaee31f84ae786ad2516335c41d88ad0c9a00f4152877f2cb6136466794830e255dbe4638d0d1e1a545a85ec7e1106622fc45686330d5a18f4457815b199e42f401e82a50efe596c26c948283f71c6c0fd508589fa4212ba1d5e92bcd5c9eb938556a8a70414a2948a1876a2282b7ac82b2de9418e2979062ae6f1c949d74cc986223322b8fc02930cd4536163914ca9eb53d40864d1d887a347287ec5e121f915ee169857aac871ac4b21553185a654c2a63c02d298d5bb638b93a2a3230b4c8c8425d8c8e0972b6cc8b921bd483638d920c984300b461056bf8aaa6042b5bc8372d6d598e16c9662ab631a64ad8549d801a5272a53c643294d4e462d09390aacf17a4ab3431780520c5a29cc7e90a715aae2c4976eacef5afc9ac4bab82b62eaaa8cc2d52a31469613f91a49a7f20e469f566f8e2e2122a3bc83928ed518e2c79462a83f14aca0f4c17907a305a7edc6b51fb5570e35595c2894b131c25256418a1a59daa40c03b29014c162aa9304a0731a9481c52af87d64aba972c27f25c950f616391bfa37e34829fec3a702c648c285bc79f216d19760b1865d27f9505630b91d982c6198288ec3ab0f8e225a882c6151e85302e29d8d571462259c6dd8a3b11ce27c41b582c70626302ca6f81ab1ba624244a9982900e5373e3cb8dce9e6b291c78fd75312b93a7ebf18ae5153644145324c4b8d4e1e7c36e97910dbd25d677389848db320dc2c0943d0db12466283849881e3246407882e511863c7c24786a71c7d123e3cc88c3110626dc5cf82711706178487e8eeb04ee3e5c22f88190faa09ec8ec848f1eae16bc0f6886110d2125c415882d019603443be81a10b9e5bca247c8c3136e1e644418b9f2dc65d4c2f090fd1dd609dc40c87d5104209ec1b48ab12c623cd4772882b10321ee4410848f061a2ad454b8c4b12ea3a7c4e0882328d1123e434848f04593cd643188610656123c11381ef0d6a590278fc0f11186201c78f4f299186416c3d48e3f11021aa45cf827b04ee3244ae688209e3f03c4b7188c312320b9478f8f3521fa3ca455850fd8bd617b45cf8b7d110609dc8594f299eae3b9278fc0f12dc6230c1728f29106e3bac4318f1f065617ac2f68b9f05822df4859c8211f2e14b2794c0f12dc65d4c48c88c305ca2ac4b188f2920b61ea471f888110562e7c430827704f616cc410848319213ca6b7188c31e6a3b9479482989e6b230c78f4f299dce17b45cf8b7d0582220c40c8f9706d209ec3dc87ef055608941868a971d3f312c4488a5512d22574174852f00da29a248cc0f12dc620cc45b8ed1208e0ab41db8153123138feafd87a923512f06ba98ab1156a2a5c55d90b314c12466b1f8f311e3e176c74f85eb0bda5bb425f8b7d001a0fccb6c8b9681e30b9448c883718be03c215ccbc110c103c656282e501e2246441b8f351e52217471f88bd05720c9c18690fd157d38fe71f9262a1fb2ac45638abb2f7e41364a0925521f93ca656282e501e20ae448c883710c2165cbb88bc115622afcbde8ac685733ca479a80f105ca3b1482688bd0571413617280f11e523b1479a830d123220dc430859b17823d848268adb2cde2c02826cf61209a5aac5658af714ce2bf41b883a902d637925e0c8371cee411cb1f87df17813ca648c88370b2e15f422280f105ca218479a88bd24c60ae688e8adb16022cac5568b4b1e525d0c15c52638b021a9c3cb88310dbe01640c9800ea23b3cd488e83292d314476b558ab49ec350545814f35958a2aec55882e501e2246479a859b1c560074b8f92632e6e2cfcba48a71223a5ea41b8816b0636293454688e71ec15cde17280f1123238acb8f97712e6e5ef6bde8ac0af7f29ccbdec7bb2ff15cde9318ac69ec30f440e48f60ae3f246407882e51e6a166c715973724c63b14a0a96ab2cde2b6ab55d04d282a5fc45238a41149a270461d88e72e3e1eecb5597f924da298aa0acaaf16962b74a0a8a78ae6f246407882e51e6a166c7158b0115962bec57b8a9d14ce0dc40b5831124c62c0c76283a91bca2bf2931c91905ca20dc9314dd38a76374a97ec1c325f9246648c8ac49d8b5ef4135497d8b5a4aaa48cc91901e23b14b9b82e5119246dcbb897b515620074bd58ac7156e) (ReplayFast.packedGroup 6 0x42d432e8ab5295e2aec7948ac50e92388c4e08e0307ee20244888d21148230ec6f08af11ede2d12404c74929d616bc7ab80191056126c40486dca95f2ad485a865d1e522aec4e08ac524da47fc53c543f807a4aae324908f876a22c282dd08f16dd22de45b905b2bf6541a0b3c1670cc12f2e4408bcb110547fe6908d2b1bc130561da8c14a3fb00f429cc53905b604149194c1582061bec01b864922c230528ccc5af030b1d4c0c251618976084229cc7e9049214e435984bb0efd1976420839f0cba3a764618e9d25b544ee25c87d31f662fac00748d385b63df48c9940100b9197654b8ac5156e2ad485a8ac70a5e197459195dd23a234845378a471496270468d89e91c064f1c2b3865f07ee1d342d7856e8cbb14bc32e8b251a42291c52089c1230a30ec6518e032186336c20383ab11a5197632e8abaa1d7224c44783a30f723faa32ec6150a5e34845238a411496270468d9185187627a4861911d0cbe19743304f498e9a3d2285ac841073e3d964199405117a58fca618f64a14b12e4c348e5491a718542978d21148e292c4e089e9200a380c4699854a08325448278a412be940a601b81030baa176c26b8f9f0712181c1b2812d28a6408c25f800d049d408e25d96969ecb22f4a02965f208d3c7e2d4874710d1397e72f8ab09d8b23242d4852b10d24bb49884e5f957e2a5cb718ab7156a03c431986310c6a1824b188ac71126295401e8ac51a3650b4b9f8781091e2aca6a0cc47190235047014e438392466261ac8b91a1a2e7cad58b8e873f0e7c56149118d4e24424d7c5af14dd0e7e1cf8abe934313b4a57439f956226841cf89ae800f1a7434d869106e221c45238a4b1382346c4f48e031bf25cfc84d865f008247fc00349af81e2182461a89af2dc62ad43488e430e825d3c5624e43966a50ac59b49af935e3ca4a184c3581e2191c32486992d5e1a3c01e8e43158126861cf89a1154e2b545858afb164a03c430496e317be2cf24d0cab1073e268455a4263988e32044c28e0f04c52f7e2978941148e292c4e08d1b12ba27a47018df9222e0b3c166906f0cc223340b5890900e12686078860913422f7cb718aaf153e0f1c2978f1f14a92f7e30494d5158926be5578c35154526864d096e3152d268607886490c8e26bc4d08bdf1df65ee25efc0f1117a20ccbee874d10c60c3456286470c9222f44198bdf1e9600f25efc3a317be0edc14f8e5f0f0220624d0c8bd10663b145628f650fa222bc1db829f054a440c3c089a09ecb2b04a608ab29d8b22f441997dd0e9a218c1868ec50fa222bc1d183b7053e20643c08ac51cbf4d7452688e71cbd3b1656286b910660ef4526803d11ce3d2c1d18e5f9cbe2aea4d7d43f23fa2ab21f1cb2920462d1a1cfc14f1585062e7b28bbc829f5ef4304814f0c6a18c4319839f03162b5401e86910d322b4c56b8acb05be0f8c762418b831617844628f29136e3b9a0c5c6330c12062c59f942b1679062e304863303160b7c3488699135e3b1681490a50e823b14b9d8b0d20822baa852d74b16122b9c820c89318325cfa814cb37168a1d0476249af8c1218cc31886350d321a444d796af1e6a1e043cb942d16853cd6247803c935f00f459b8b4507c71e5c247439faf7a053c319860907c62bec5858ad5073e2cfa4a6c74f25550f8ebde814f0c6618c431a860907c62b34b1a803d15ba2b2c16f85bd129a17844628881110a09fc1cc8127135e2b243c08acb1e521e6456996c9284926be4628932929b0a0c4d78ac908725cfca9b8d1d1396346c16482cb188e295489a88931e860eb446e8b65135a234425483f9129926be56d82df091e1e0479a8b6e87c75ef40a786330c1226bc1f14e21a6fe21826a7c32b10d126be46285e1110a0b7c440827f0732049c3c082c71e521e6455a8933135e2c4c5708b092c960ea420387191132347e5d28a54935f14bc4af898512c2294cb9f8af12c8a0ea444c49338b52357a1f1d7bd029e18cc31886350c12062c1f18b1328562c421f1c52f058e44ec4af8951130a25845208a532e7e4d7401e878107c6123e464874d0a56353a1f1cfc715e107d615f97c083172c0ca158b00829f5ef430485bd03ea208c412814f164a2bec5858ad5091e0dacb448b3f2e923f1c4df8a5514a6346c4b983730ace0d0419f83e321a643ac0c59040891f053c5858afb0c122cf459288231a42291c88990231382346c2b384ed2051053e852869105be053c5698f292cd62b6a0a7d0a50d321a44412882305be053c7948ee7304a1d3c247414f85be347c772874f1266053c4d78ec5216a34845a149af966a2cdc4d78b2292670b7ca2389331c41347e5658af315ee2c0c77282990752053c68f8adea047208c16f97f12226291c4e08d1b2046159a852d6390c92191cb4488bd10661a6434888250d1e458401e87df1e960a7cb578741214a316e40f8c5b10315abe3488abcad1322f4419868f1e523b9c3e889b70f325c4c4575161807a2b145608e4322c229bab1cc6490c8e1a44347963715f200f4721c8331c863d2a0fac1f5157d3d2e45e87df115d053e2d780190ea63fb432b8159029e3d2aa1ec31114c107d60fa8ab0a5f71a9c721c7972cb507d6bde8ab50c1207d4721521d9566430455e513b96220e7c5a54e43858e2b1c7e48a552c722572710d6af165507d6a1e81f51993)) (q (ReplayFast.packedGroup 6 0x1b7aad5c57d0b020fbca57d17b0bb5522e13d81d4a2db15f499085d2a29709fc1d0507b89c610b2827d48b1795408e20c86dc9d1f452c6d74ccba70e0d7a64ec9c11b6122de2e987858bb6062607e8606813b2adc04e8ab481b30b44529409d90820e7c7b28785116e0364b71809d10820e7c16983330b7a2afc562852f1dce2aec0c48327157a3274a0c886d148e29044f989c11876380c8028df9080201146658a9514f201ac94a4ccba20a2b0264ec78315811e1645b80d92dc60274482878515f62bdc57c8b032c3e2bf458086151c99241641988bd13891e1655f80d92dc6027419288b710820e7c16983330b7a2aec0c4c52f1dce32740c48ac504c621b45298a4713e627046fc805f060e068c3628ac7139a1bac6f04189993a062459387831655062664e852f1dce0b7c0c48fc50f1a1e3c30a82631c22513c4e589e5223a3a3a0c4c52f169657b45a1969d1a3a223c82787870f0a29545298a591a3628244f483730ace41bc025843b11ea23c448289a30312370a64ec52f1dce2c8c59b8b352c4252bc6f0409d90820e7c06c885b1eca027242dc2d30d6a092cafd95bf0fa600f4081836520f64bfa04ec0d910820e7c169809d10565a6c90d8fb910820e7c06c82d3116e5b8c04e882b193a5a6cad594ed2436182408283bf007a45b48c983610a064b941618369103a206c55a874d10b6408c514805f199637e2ad5d21b05a63df4b28910ca43704141a491d30bb5327604e882b01b221041cf82d31aaa5a6c0828c9d1f7209242ed84b328b13276420839f01b20b4c45b96e3013a20acb4d8105064a1d3c3598c9d29da0efc01e916d2e72610c1b08d7525ca14843048fcb06d2206c55a921b2b22017cb1c521b8d1e0c0410a805d092a024c297909b1396098c811cb3d2f1e2cd264ec841073e036416996e3013a20acb4d8105064a3554811409d81b25b8c45b8841073e0b4cafd95ef193a0414b0691ff106200e404e95ab00fa5914428921b10aa517c65482c32e5e59c2b22c2d32bf6583401c8105013a56ac02f9645060534662978d18abdf21041cf80d92bf60b4cb7183251aaa3274082960d204700e404e90232b5657bcb28c05f2c8b0da455a96399bf227045239650ac1b04141df803d22da0d849728574a04704141698039013a56ac18093451efa408aad5c10500ba3f34a29409d80f2027402e4c9d90820e7c06c95fb001e3274ad555fb8faa0924adf55ab89760364b718841073e0b4cad58039130e08443048f7d06d24bfc27089ed085e159cb2c89caab5700f41df8e5500565ce2a44cc150079486e08282d325fe0bf4259805d1f9a176a8ffd387039e09ec9a251d389664bfa811c10505a62e34c2185db069612cca4448b790820e7c7b288b69e4f1eac7934f2f8d4e0b4c0e1921a916f21041cf80d9116e0b4c811874123fe474c79786ab25960414a6a91930f5a072c1c4838b2ce25c3c8b654d585a6382c0828fcd0af60bf402e4f2f85a6501c797800d03862fcc0159705071a03f4a2c8ca9048a0efc01c84bf2ca53cbea038f2f25d5501e01481cb17e54bae97f802f01fa15ea8e9d1ff01b2408c3a08841073e4bf4a03802d1e5e20ac35488670b66474c20f852703924bac7e58e0b001d501e16992ff26020c140e5825f0af53cbe3d58f2ea3ff2ad45638841073e036468987ab0e820c9c97e902305a63cbc347882b10ce269c8ff8abb0c2a501aa57c26314a5501e5608abf14fa2acc3dd8721266547fe3a081c92f56034c9e74f2f8dba135479751d3a60242d63d5841f1921408e420839f01b222dc16986a70e82373ca9b879723e21b7c0e181cb20465ce497f802f2d8e0efc7be800f00fa514a811c4b31e5f1064270983e9a270c9c4814c9f8e920c94a5f490385a64bfc98083050396020c01748b785a6344c1c788b71012240c43c85eb0bda2e7cb0696ff260204149a2885b193e08ecb6f86e492070e3c9dc8c890f661ed407e9459193e464412283bf02b61752404c6a70f3e583432ec6e3015e1b7a06ccab70cba21041cf8ab510122a9c48188b7167a0e044388a471382501c41987411d9e501445e88632c7e033406c803d0c920ed47974903964a14bc59f89031e522cf46908a411876328c66d82972169240e59f8b251e5247fc59e48098cba21041cf88090f723ca44819023295e2cb2811c7b90e821eec8388b270f2e373c36f91f10eee1de401e826f0206408cae082db20523df40ac968e920721041cf880923a6240aa57cbdd0c8e1924bfd51d390661ee4a0288bd17ba58fca614903956a20244818ac70f8a1f1c54b90b58c2a34848e98a471496270468d89e921860dcca0a89c89013202455d5041a326093a683c32b10c52026420839f1eca202452a94ae999343f496d4a3d887628f2404cd1b13822ad4297865d10820e7c4048715216a53545518aaf1e520dcc55680931bc237e49b0805f105e1aa43558d07001d240e664865c91b35f7419548099c46346c4e08ab50a5e1974420839f0666202485a94d515462abc53d87411e5218541b99121155a159c7018de1087637e41fb9361008254dc34788d912064102a6acabb216a1974a6a8cc8aa6f1d0448854d5870221c45208c3b295f378456348099a36270455a852f0cba42d4a578aa3155e18546d38e031bc22a6c1fb8a59101227a47148a5ea95f) (q (ReplayFast.packedGroup 6 0x40ca28886122c22f2c3f785e30cee33c440b5161aa6e37bc37d96b51afe594a681cb1116022cf45778b432d3a00f45498a770a5e10e434c82830e42004c6f18d031d52280c2778629133e293a87ecd1b15fa2ce4b9f8aea97334f2c5cc86dc9f47072c7c14f398206575a37dcdef0206610c37d800e9bdf00dc01c91609797040c2ea44df86523e8a15cc8c50bc237bc5e583932a0e137c5eb86890d06605c2d68174813b027441b80a30c8622f410d82b8845327f46f1419f906e165c79c40a3814603c4304809d033e5b8c11490fd0e82459287ed1650e9a007c5638ab321fa166c193921aa46f5ea459e521b9f9229644f48a53190229544e08ac5156a5bbca48840702be564c2a65165aca22b1c87ecfc914b227a45298c81158a2aec85ad1a102d65242114c19f2dc6027405180f10c8a190430488370e9e311485183250b2e00747218ac71f9208a445bd4f314a508a655a801d1c863f245298c811e7a29544f98fb70452068c45b8abb1f9229644f48a5319025cea45bcb3d166a1a44ba4419f813a028c07886410c1220dc45b88c3033e3bac85a90fd0e9e5a6285ac88511023bbc5be81210bb240f425f48b7916e5a64851c74f2cd522de7b0967504ab3f24bff8a52833f027405180f10c8a190446189b7173e172c18b803c8147067c3a6809d0b2e028c41b8e9d10ce095416992ed064e20c445b92730892111466495ef00ca2b1435b86090c8a00f40ca8e5d06d24bfc29390a307ee5d3c59f8a95168a2cdc38d982a9cbb0b4cb7f80fd141d332616988312222003c082921b0c8a52f401e805d14530bf450748b7864e0b4c2cb88370d4e194c35495ef001e19043228105007a283c97f82fb216909560cf809d0b2e20dc3a688671d3a028c195825514522b1456388b70c125f14b688a52916f165c41b874d10ce3a74a0185810afa032c22484452146149c25f88b694533a743a68597106e1c443208645145231fc00786a9082a41b263fc6ab27d528a616d8105013e00f402e807719e2283c7cf82f126523b846484a0f941e0d92388c5810afa027c22283f1a5964fac0074255813a067c2cb88370e9a219c051832b1d3a52bc88882550c12190432283f1001e2b1c6648ac487e31acc25d95c50faa48da1adc36918fd0956a0185811cba5cb20cfcac71d3a0d6c388809d0146095441b82d3106228a48b2809d106e019416988311d3a5a547a2838907e21adc0ca819f1b36516442e885f09ca13748e9c821102e0a8416143f187e60fc4b5b4a299452459630497c514b23f0e4f48abb1e7719840b58a6094531aac8b292ca86b7027412a883705a63a741ad91111f665cbc3208645158a2ad45598abf157a003c01e8d9f29da09243c0934523a61dea388c09d0146095441b8e9d0b360c9c43387150e8228a45628ab5157a2acc20396df0e222ce2514c2d322223eccb1e8a2884ab2b1c74e82551e762b1212acab51d3a09547e186092f8a56ae529904f99025a227e1c0a31d3a0274562859b003e20dcb4a857d0b020e24990809f0142176c07e8f5502ee00bc07284e509c20c3482787410db34b2c36e425581461b6455a809d06b609547e18fa9209d3f0e5808a771f862ab459a8a9315de209c18a46d984aa02741ad88372222028c56286d90c821914ad5830d209e2ad2ad5c59b106e44444338865007a200c12491f117064d4c007809f0b05413e55e8ab314fa2a5cb448d69080e06c41c09189148d1b6604e859b106e5a542be858107124c8404f80a129da003c2ed86b301fa570212ac8c3209d028e56380a3013a20dc3a782550b2e3114b358eeb11861b6279dd6971569028e04e88370e9e09542cb8c452cd6444477588c3158a028c30486410c8a0d24664d84905b6041401e83a3054a0d9444983691ca10d2600780a51e75028ead5800f17723e7c2c095ab001e028cc2482db06925834152934484ab2b1c3a78cc904aa027441b96c705a60c94b3588312e2601946cd81c503764bac35b802b07e60fc4046830506d22b14b5b86092e9f21c4be38a40ad6f5adc2ed5713803a0b4c4188fb71f665c4aba4c71917fd5cee436865f0f021454a9f803cae5f0b4c7d98fb71062486c0075713801e6124082921b191e1914667803d2df30afc11556df957a2acc7f28d9eada3320479456c7956a02743a7966b19925a5c562511185b24442b4dc1d304515a5e5308a972d1f5e9c6904cc991863322794c86d1a4257d43c18aa484ab2b1c04e874f2cd63ca441b82550b2e32bca5786d9abde182436c97c4abdf15f42c095ab089257baa57c8372a6e342420a92f684ab2afc04e874f2cd63ca400e97ab04aa1b6636c8a5484ab02741ad82549e8b15f42c09321295d0d6e41b86a72a6e1e5cb5a91f106b657142ed42559e52095436cc9c1158a2ad4530926d152d09567948a4704aa1824794809d106e5a541c48f9f2d1e0e8cc2192cb1e8a20c42c386d905b2003c2ed83e901fa33c436e568f912249e4afa969cad1351b45624255948e279c7a18254acd70ca483a5651864e41d2865d0cb14bd59163a497aa9d3f3a7c5645165813a4594b4a4f45a2f64b2c0528831006e055c7a25639849e0d8aaf7d17b283b176ca0e85d4a7f75b442c35273892e0fb49fd4e259c4a378a713ca97157649cc5304c7d952e2b0455f8a611e8631f471355bf838e) (ReplayFast.packedGroup 6 0x7d4948808d0e2a23245628ac702de19fc1618279102609dc1368d0106c62acc55a8b8d0cde2af420387832c56291cafa467f813a19fc292803c8cff027494888c9103a1e042128ab3156a46cc8a5867f06c619bc5c6ce5d0b5a1a0a337c5cf007a19bc2178abf15821eeca118abc8cff3dd45ec800d007a116c3374425ae3e3de20b7c1f504d6027496f9291308602344648103158e2acc55a867f0656029c0ae816f232a1094432467f813a4b7c37d81030e2a16b40b88c4921b2464c2ed82c5093a3b9c55f8ac10f76486c29796c0811b07d4135809d25be232433f808d077e00e40818b8d0fde37bc42d84292ce2003cbfa90d925fe517a5c6c2d32aae14a497f8365288a09cc86c8b8d0f6d023604e88c90cfe5ed416981f504d64b7cc218bd517a627fc01e85251f2e1f4c72e91b321b202346104bd385a63d8c40c92ff2e721edc8d9827d2dfd19fe0fa809d25be23245e98d4f0656218c416867f077e00e408185d50bb6436433b955727761fbc3b986d784ee0d9233fc82d17aa19fc4ff803d0a4a3e5c36b8e5c98a72c445808b3515de2ab45498c5314ed33965888b01167a2cd4a128aee97a707d400f809d25be23242d68861158a2f4c1d183bf0072040c0b881570baa03742ef85e321b2023c731945f1ef20da413b88190f724e649bf4bd3905a2f4c5eac2c304da09dc1af4bd3905a19fc4ff803d0a4a3e5c34186d7a1b24b9436b49ff80721bec3f7467faaae3d8c29295731a9907d604e88c90e9e25f400e867f0c6218d401e82bf03ea0c94434822b0cda0aac40f41f5813a4b7c464874f12fa19fc3188635007a0afc00e826b17aa0afc31a86310e9e4b7c46481f510c219b440f882127ee27fc11382d904fa074a0fac2bf0e9e20b44ff81f51ec63e8c416919506ce09248d9467f813a23243a7897d003a4b7c33f8037057e2f4c192822b045a56ec0f081c5308633928b0d0d924dd2f4e33f82bf006e0274464874f04d64b7c5e98bd5a46a207c4cdc51513352f4e33f82bf006e00ec04e88c90e9e25f400e826b25be45844308bd301fa5d148b28f7922962f549fb9143044e09f486c4bd5903e19dc912835f058a174c24e8bd515f62bf4b0f921ca2cb0afc04e88c90e9e25f400e81f510421ee43ea89ff0cee0b142e9849d22ca2bf490ecb0115f22f8c54e521b961a2a7c5848be3162145964648bd5956e487455f4bd397aa175486c92e517a52f5615f874f119207d441082a713fe19dc5ea8362a2c30afc3a7882d13fe07d47b18d4d1f4703f4017914b0f25353697785d493ff00dc01d82a727ee0d9c1af9619044d19fe04e88c90e9e25f496f867f05a60c9443489ff077e610c6cd81c50376339686c93b493ff00e408185d521b219dc16093ba8cff0274464874f12fa007496f867f077e00f42928e5d0bc643641608f9704e609f48a58227277a0d7a33fc74f013a232401c81030cfe05344ff87ef19ca35343448817103e09e486c4d4d8cee575a672c1030e9e4b7c4648f3910c2178c86c882d058220645e5c27322960d924ffc09d13fe1e748e2499b956e2b1455a8abf15662af454b952d0872101c38c899a93ff027433f809d0e9e09ac4ff82c1238927fe04e83a3119220643dc8ac711922adc55a8abf15662af491484390e3227fa33fc10311921d3c4be92df3086029c0ae816f232a2184212c67b2bad09ae04e88c90e82109431886350cfe09ac01e8bcb1a9a48d414f82a519ca20643d694589a9b3e8c07e825f19e2308401785291a9a33927d1c2d319520d9c97f829b19c92f2e31a874111920cac6a788630cda2f2c91a8d7f853e207a135c67f013a109431a86310e8223242d697b510c209ac415803d179648d414f881f19ca20643348cf101fa1764b5a84bf18fb00348364bcb905a20ac96f8bcb01fa2fcc17893dc979720b4415919506ce178c12285d92d6a41b233fc09d084a18d431888c90e8225f400e9645007a19fc15f8ce51afe03f42f18609158e2f2c91a95bb03ea08ac1138781061a068c63e85d9093a45825e5c09d084a1824464874112fa0074b2286350c6200f433f8ac7057e33946bf80fd0bc62f2c3c08fa3105620b42ec8367093a5ad415186e10456068c1868c7d22c32ad44128ab7157e2acc560973f0f761d8c50489ca9f471824464897d158e00f415f886110c619b4186881f054e4fdc1b38227058a068c63ecc7d15692f2e15f88c90e8225f441081f50cda0a9c910882d06cd19fe3cb86a723e110963a0809d25be23245e58425007614941df984322c219fc72e85df0bc643646788fa31f2e0cac13682772fae218a8b0c5250e8223244be8e5d0bc6436467882c11f2d397634497450ba9109604e8bcb084a458433f9165007a39742ef85e321b2398c7d14e5d91922ee490d8e5d0386072c9da52259772091411d93b4a4374bfc1c685292535459633f874125be2324195803d1a9e218c415882d28a203f46788bf30dba0bc44ea96b506be174c33b955e8cff007c3a092df119216b4bda8861105620b4a2880fd2b723d546788bf301ba1b7417889d52d6a0d7c2e99235077e0a7c33f881ea2c302743a088c912fa007401e82bf19ca35fc2f180fd0ba935fe15f874119e200bc0fa81c727ee089a212c8c92a6e1e5cb5a986d1afe109429486830b5a48925e5c741013a4b7c4648039006e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4081919306c20d9c0c881970e1e115c402812f0ba920161d08805064e2166053817b02b920167a48d9a8ce73a74c21809d0e6a20d4339800f109a20141f782110bb61f6c07e870b0c0e0a7427284dd103521362e985d5020603c4409c3ef001d19cec2186731ef2003c07e8c64900b3a741c4809d0e6a20d438787090fb64fdc12781030cf23aca33fc45116d119e61698be68ce71bec946803c8cdf111ca4e45b58d263b62216c70b03ce065cc1e803c811f3ea4047425195f22c2459b95dd20e503c638793f70e11031e28585070e11027604e80c70c6603c44198251117e58fc5e842a7864e2fea148c5db020a0d5ca2d416f91921d3c4be40c7813a023431780f1106e18bc2c985810ffa2324a5c886110ca45b499087410e9e43642ed86791e8a031c3458525100a204c9a995ff1061024616c961306be0d9c13b9846811b02744208091013a02342d488c90e9a14ac434829102de3b14bda863127250a461eb8635043b0534345416f82de027404685a90e9a2324430882d10d24b7c29582911ace18c431a9311085a1d3410e803d103e208415391b322960d7a148c74d119246dc31886351e6a1eb467890d901fa24cc093836082df0274046874d119214ac0b782911ace18d41ebd2351afe0efa148c74d236e18d4148416f813a02342d4874d1192218443492df0a5605bc1488d670c624c441eb842d9a9e035c49985df0b9a4bba1ebc74d043a00f43ea881e8523373c3cb8f3484d709cc9a241f58d321d920eac4af09cd05be31a86fa829f0b6c679408d813a21040468091829e397a047c84d1661023604e92df119209ac0fa808d011e0b4c04887d5054e0ab41508ee706be0da497f85290bbe2e34304816f0e2a16d20b7c8c92f6a2084563878103aa0f5a048c09d119209ac0fa808f011a0a0c96f809107460a7c152816f0e2a0a442168529100a4bfca2c82572e1e068c5628ac71dce2af45598ab517fe27bc4fb8bb7187631545248893156e32ac297862926e644d45c5442d813a4b7c046808f04d607d44648091054a0a7c0b782910e2a557c3c091b3085a18245638abd15662ad42038ba52ebd10b615282d3085a4d1450796ff04fa436434186890b9316b4ba2442da5fe0d3497284d90bad0f5e5a5969d19c90a46afd885b07ae1acc97f89de82df3d8c40c92ff28b24d14014866e812300ec22e809d085a0da497f852905221824048871502de3b9c2dac5b50b922c0c5788b3710b22d122e4cabd15662ad42038ab72f8a60ac87e8a548b6b2c445808b3d16962bbcb4e93328123027421692ff0a520b4c46497b5012110b61698ca906be03f408293872dfd0246563803b08ba00dc04e88c90cb6024440f88170c120a6c33f835f06d2340c0eacab3156a07546b485c9165d075655e8407156e60ac9b4408f811a027496f826b011e1ee43ea8ac51566075455a44259ad22af20eacabd156e2afc7f29424811f02340fa809d25be09ac46484250c1216d41d1829f05520a945628ac7011e224c52a8a5313e632040ea899b2abd075638a803b08ba1e0443783692cf24d140ea8ab32c522ad20eac3d7085a0752047c09d25be2b14304801f1192207c40c86730cda1e046a78861105a023c9a289ff86d21fc64498d2b10dd16d62128609011a00ec22e81f5003e027496f826b11921fc433985290cd219b42da803b1a9e21844168853011e002c44f408f9f6203747aa808f0256283a429c82d1056092479247f1884a1824046803b08ba07d404e92df04d623243f885b58e2a05bc5628ac715662ad4be2885314a905be12483d70cfe308c2da810502dd1fc640f881705360af433f91b30f6e452c26c84e306be4d1441782d919fd19fe3cd8f79085a03f4ada816e884b02340fa809d25be09ac46487f10e2a27fc562899b158e0e8caaf8781084a2acc55a88530cfd27fe3f88715011a00ec22e81f5013a4b7c1359843052259940b78ac5158e2acc55a8853148e3ca2429c9f31c4658a4b13429191922e3486c823b057a207415792e505211fc6046809d25be09ac4cd80908cff29545238b6f28ca22420eac037007627b43ce800f03aa1ad4b3142919e9e07aa0b7cfeb13da003a048c8c9103e0af486c8b8c811b07d4135809d25be2324948808d01220b4c0b787fb05220efcc218b8d0bbe178c97f8ccb1f050a463f880af0ff600e44ff845d0fde053442d83d713da475c97f800f28be43620b7c09d04d607d40489291011a05bc2948525007a4bfc16981031e720d942f190d9270e090c73196fe82df0b4c96f88c902de0a441df984317aa2e3440e85df0bc64364337c27d1f050a4616988c900720a440a691d70d16177c2f190d90b5a217c7318f83037e588a148c10305a62f54654919306ce20741c690d917b2605a0b7c85b07ae109497f881d30da0b0ca2f800e8123027496f9291011a23240b782910ff60efc01c814d0fde475c3458def0bc616b442980912222514c007429182de027496f826b03ea4a4404688c9158a0efc081814d0cfe475c345866f21b216b413c827704da0d947d4882f0ef22acc55a8abd109a5304148467f84d6027496f899a8cdf0274464868b103a16b43c08ab3156a2af46cf829082df027496f826b03ea4a44046871502de27fc562803d0fa62acc55a8abd080e58a44fb8c552f1505be04e92df04d6) (ReplayFast.packedGroup 6 0x1a4c6c94055917a0152820c16b14c507f60fe81c7045a09e4372503d8c8e1f9c25c907d0bb61acc9c14fdd82ee0494a664fad91e23e8e0d58dd29f071a9ca434f6580f61572657c5a3195d3d56ba98a4712d23d5454b4e158b4e0caa455d0ef11561dea045c9ed2d76003a02ac055106658fca9187d11a521924319808b0e9e284c62d408b9eca015469486332a46088441987d1115e0e8cb1f83e101160a9414f91030f021e747bc94d31156087c2ab85a720822b12455d0ef0da21dfa02ac8332c7e01522c8c5a723b5086e192955480ab3d9410d88ab0b4e3b3c1f080552986164210dc21b201522ae02a8833287e0154419808b1c2a24147d183b71156054c2ed903d2839385602a808b106638543a0886306563e0c7d1d4c311613e0e1db88ab2869385602a808b0f720f84a918ee7084a2b1485283bc811720cc5ee88af0c920eda02acf8310660a0c1f095231e1e1f7c7a58bdd2b9e0a7c3048c5b0e2a1d043a78ee7158a01542d38d372e4e1794296955f0f02022c5468ad515d22cbc6c98aa681173b9cbf88a47149627cc68d8e231f4627a455b90cf157901567c183e12a4620cc78787df2b9e3d2c14f8c5b0e9e1d04562871517ba18241d180371c2a20c47d68fdd0f0246cc75b8f2900aa022c53090fd261621ba87ecfa9149a239c55890f515753f7662d881d015e14b42af84d32ed13eb61f08ac5050643f27cec7812abd38561f0874f0e822b1438a82831c2a3e747ee8fad21fb1794296955f0f023b9c1de8a47149627cc68d8e2313d22adc55e90a5157e433e55986c307f610e455d8ac119ba369c3de93a50a7615b433088d5026e2402852ca472c0e2afa7d6c5570abe5da442f83f3001e12fc8de8fac9fbb38541f08ac507463f742f2852d2abe1e04820d7f1148e29344f988e7157a2a5cb1d90299c6a29f27eec55f2ed2022c1f994a89f473b9c4b496071f3f602c56a4f9d8da202ba7c1c5dd2ad618ccb504f5587020b9a7a7d2bd06c53cd62d1875310c13ca6bd7855e99ab191c66a4ed997f6031c2ed4eb385ae2f9a3f2c7e525a13a7622b80f096db20d45b64807918a201a731c0c707de03c272fc4bb281d39763f2877e9ca3176c2e9812328d537be04e883507ae37bc45e92aa97b3040c1da8649006e19ec16985d517b20e24b1c4def87ae027441a88bd280a5b5a6cfc00d007a115c3f68fdc9b370c9c510442d8d620b6401e8bd10fda10b26bfc7ed001e111c7d74d69a3ee05da6b3c3b328ed34ae3f584510e110f5e04e82b90ce61abc35886ad07ae040c0ad8ce499e74b9440d43d787ae3a7404e87350ce61ab435886af105e0ae441a9179020a33fc01d87db1f72283c44f8d2b0c02333c6794d2b8aee15c402e82fd10cd227e5e98f9f113d032e3528835089a165c939858310ce032c00d43d7813a20d415c87350b92232431883d71a5600f40a7829b1ae534ae04e91790ce5340e5cf8f9e99ff0efc33d4cf38546053a672c037001e0b6c33d4ccb9b0e00f2611ce51111d234e9c383648ce70ae4304809d106a1cd474e8bfb0ce60b646c3803d02b63df421683690f722b1c447965914a519ce04e883505721cd45fd8e9d0c1219e44698ec7085e19cc3228c2298cb2954624cd1b17dd308e82789cb17df2adcbce85668ce7277c339803c91a7027433c8e9d05722fbc01b86350206234c0078c2307de261c1c48f9f049e479a611c09d05723a7441a87350cf2182438487b9158e56ac4474bef906a1cd45fd89df17de003c01e9219029d2fbe41a873517f6002c01e8bef0fb619c446485c9103d2fee28685110e112fbe32b956901e1234e0ac815b11a519ee820836689bf16b426f46738fca09243bf814f2fa119c6150829d0e151726336867110c10ae604e86730b921ab435886af057220148bc42b9857200e401d800f077e610a2e4c673013a20d433d873511921f6429280c7103e205c13c90d90d121a0c2e485d693ef27cc36482e312b921361d680348cf719cc04e88350e6a2fbc33d800d1b0e00f4081941c8cf719cc04e88350e6a2fbc402800f22c221344fb821107de19ea4fbc8c90e6a20d415e8bfb1ae519ee04e88350e6a19cc5f78805109a27dc15c867911921c24078870f0f721f6c0818831278221840b7867b158a029c0ae83a3158e433c54b4bfb8cee21825f7c7cf174b619c5b4c2430f3a1de24fbd5690ff919ce04e8e9d0ce61ac43569179020a2ee440285db071200ec2558ba4900b04145b48bb88ce7027439a8673106a20146c395f1013a20d439a880505b23a7433989f713bd2f667cf85d497a700ac7ce4805813a1cd441a88050fb2031c38485db08a24e0a402ce9d0ce6027441a873513be055c0818805074619e44fb96dd0bb60b1416d849d001e0fbc384949d0e1e31a43dc8ab517a62b1c448921b157a2954529852f12ba47acaf04bd38e6a20d46b786dd040a1fcc43148059d3a027439a90a5013a20d440289de974b181c127812f26892e3611f836496d353c473149f7813a19e48144805820620124efc0f1199e2fbc3854805813a19e42ea85db1f3e135c25d8607001e04b416d8a0f28a502ee3b180bb112119ce04e87351d3a610c40291791a8619cc4cdc2d92bd1201674e9843013a1cd441a9179100a1f643848451001e0b645f348059d3a610c04e8735106a19cc00682d91b0e)) (q (ReplayFast.packedGroup 6 0x20e4216864302a2565c37b967719aa1b54396942f0a9e498a66ac42d02a25dc4356825d1182190c79895970dee59dc1d187e110720154ba38cd50bd2534c2f28f790a5a1de484a965b04da003c01e881b1d06053438a8739065a518c7d48e6316662d1c5488ad9301a2aaa731c8431be328c451d8c8111ce4684bf88b2b15b640dc5564cd5a5ba565a36ad5970d5a20e45b985d525ba054c36a89de8def1f8435686431ace41f48214151885a190c41c81510d4a1f5c39682091a86508c4ef4151885a190c3eb820902a200dca118739242d0546216864319aa1f5c1048df12db61794a69813902a201549de803d199e14b473186f7053e1abc8bc881b283a014c13e827f126a5ae4bd19434a77b190c41c91608def179473186af0dee12fca534e638412333c2f4864310721c4c229941d1d6e491a6f8ccd5085a1f5c10486430ba643bc96e4cd5885a1f5c02a81390c8620e46b38bbf007a11542c3857d0b1e3ad48bd94a1014a1754b4880090bca09ac8eb87150e724ef25f6cb35155a37c45494701820250720a8c64310725d3463196ab02a211542298bed23ee2f44104442d8e0210b42ee863318c62dcc9ac959702a6115c516cccf254510b638087e10d5a10b441c8a2d2b2e22b4b3b825d08ae4a8c3848ccf05521ce440181530ef25a4412081e8945b1c043f086ad085a20e402a86470c922eb451692d3287e398c66a543f8fc21ab4a1f84bb08ae4a8c66782a32516200c3bc543f8d5a39747da82a5251548a6a9388468e031f5c9148701085a508ca12c839116a4584a1286af13bd50d6ba893b52029509641c88b5076e458415484570c01508e41c8039236d2d6e8bc8b5b001d4a465598723157948a639692288dab1b540575229885a015409c9228a42f20e401c8153283a176c00686af07de485a914c7152ba22b0a82fc8bb2c011c06380872d24511c0609c80550c6619243238609085a1c0401e93392522534c12b905f27ee2bb4599872715214fde9378abca523192432387d70e0200f402a863302724ce441c8d9f085a398c22b8601053a4a4421392b709b6206a731c01f00161abc7318faf2ed217641f48559020e56e478a832d0b72047406d4701827201543198609085a1c5438094d304ae2eb482fc28327d6210c5768b0f16822ca45998b470d260ef45238a4b13e627a46eb86610cbe50540b4905ea7d728c451c8c8113d23cf41de8b2b1622198432f941502d24f7628c905ea76b259c64083bd1d3359a459a4701975a1c0474c92b7015d3a6641c86470c92367c380800f00aa18cc2168e992e4d1c0602a863302721ce4324842d00164e4c78a87012ea14e4e05795a92366041a380c71500aa18cc4218a3119021abc00587390fae20e432386491b3e10b478a8701115e3ec4154871307de5da42ec8559020e16e408e962c8e031abc39c81390fae192441c881111461c0438982a3158a55fc9b4d35d15a629fcb9b8a988e03002c1f787010bb20abc083802904a54ce641c87ed03ca1c2c881d1030c0148a641c86470c92367c35292290836335274cd3390abd2eae83c8ada885b10b435687e10a722eb483e965f2b2d10b641c8055085a1c543eb872d0e722eac6b392571d5a22b41da8803015e3a64a6985e50cfe4da435893930b9e003c9da93bd927a48729dac08123ad24f649e8842a74b2b14b539678a7271bdc4079686a6d31f5c41c8bab085a495c1da8d670e7200f49b485070e26590c0f4536990722eac21692570bb60d5c9e2467f8d5e19fc01e4e998ba617545dc80fd069a0d64474803d001e141c2559563005e45cca974bab885a20e432386491b3e3a64a6985cb17562eb48c0c3b32302003a5d5c7d70d5e2eac5d68c8704760af440182af015e1c041fa4e99907219243238d9f0c6610b474c8bad29f60154787800f10060b6c0829329015e283c25f8f1517a53a66a7d8633085a1ce4396883900aa2eac6438803015e3c5435788310abe0b1402f8e98a5a34ce42ab442d907210b497a90ef25a2191c3248ccb2d3e1f5c0788faf264a003c0829496a5eb1a9420d8c7f25ea20c2968cd672e8e43bc6958210885b20e42168d670fae22d41da803d1a564b442e98bb91e154b4601e94d3306a09aa90ecaed16822ccc5a38a9124e61a4c7668727243a291a135c00f020a176c27f85070c0207a4160881b04fe09aa695c8390d5e34aa785c839018e1ac45b8442d9072015432386490c6610b491487d71e1600f445c88a319e64a4294dc52d10354a4678a855f0aae017c2dc807b001e1abc41892d3058a3a62939cb4116661e0c5a34e9995862d3c55e8e9924df1c8c3928a809d33585c51889671d322ab4b4082ea9d333a6454b4cf3a9a617942e6823b057a14b46798362a45318cc32486471072015435293cb0dc203c4a9c81cd175a2fb4910c1e52b0148764f98cb30d8a585c0d88aaa80ab548c02a521b888e12428fbd4a5097e5074015940a99ab191c3248e9c80ab015441991f7117a1cd43eb8cd51d9d433e0f2860099ab335445688af0c920edc15490cf13bd47de02a8833117a58fc3eb92ab1e15476e0b483ce9e173c2c01e51d785a65b2c1c5826f06c946de45a8153283a176c8cac3ef1f5d459622b8708a2c31facb0551038d5e115a87ec833117a403a867c6010d5e5902852c7d717b93f767ee93149b27) (ReplayFast.packedGroup 6 0x1540108ed3264a56147a285512d960c140e2833080d3066c2f382f11076158ca69825707e2054444585bd1cc63674172854f0b1e007403497f1148e32cc4218847061a3fdc9c481fd20f901a659e8b2b15de2ab456d8a770e3a0dac1638313198a05ac6668bc3147228ec03489e911ce199c84b84ef0a3227843164e6380aa066c178883b0bca534c1f88151004245b47318ed39d2631fc66a800f0d52106c9e542f19da605441f882f105ca066c2f394d322da51169de8a4719665112a28c2c1038a08b2a22c847061a210c91494b7105e501c9f5d07d157d4ef6a6983bd10e2501c0e586ab0d520da4931d6b9001d45b60cd85e715893b4e0cd85e705e20544452c8a52fe2291c6598843108e4e2438e8ab2914b2cf45958b1115de2d0c5568adb0d321c746ab8439146228dc51d8a0111ce3dbc37887bf11490bc60cd85e529a617a402a82f10a9e155476982d325fe30848eb96cb060a0ed4adc81c502ee007cb724ed383360bc402a85e70bca534c1f881510042410c749841b127a39860078cd5820a201476985db09fe206c136827726890bc602a819b0bce1794a6985e907e205440108cd507660ed417892ff1cc23a4ca9c86e49cc339844239229061a4b8a730c257146228dc51c8c81140227a45628a0d20fa39845604ec9803a089a730c8711d9a21b41c28b0915ce2c8c01e8789282a3dbc2749610941b2ce47668b2e85e3054402a802107e2410c74993cb0dca1aa4178826f268a283266ac15100aa00841f8984319aa0b4c97f8c2106be021c11d826f04da08fc00e932729f133565a7884719aa20ac9e5904299ab22d43dc8cd5279631fca564cd5946e28045188c81127250d4b8a8c05961a2bac6e58b3092732cf45888aef168641f47b7419b87e205442e985d526423b240cd815100aa008449c83f10baa174c66a96bf21de59ec77084d5007213fc2ad85b9180a3984415882d280e1b5401782c301f6206c36d970c980b01540cd8cd507e2174c8778ee10272054401085d501ce3014730d6472ef12eae5d58aac980b20ac5a79753108e28c451b8c8112e628045628abf180a2a6c54c8a9f15521c74bb3935d0eb63dba602cb4f12ce3204558935d1cc2301266ac05502723c540a8802103363ca43668b4f047308e4423419b82a2015401083f10baa174c07e819b21de5a2cc208cf1127b1aac0e086de83370fc42e989390baa040c47480fd1772054402a8021033628345cc419b80aa04e478a83f10ba624e42ea810301fa2ee40a880212c9233541ab803d095613fc5b8802f127a0b040dc881f113a066a83ec7170e3a2b9a0cdc55f0aae20c4706819b01a6089a49ec4251279335602a83f10ba6175408180fd1772054401088b5105620b42af85571c1a0354069803d095613fc5b8802f047e33541af948b2bcd3e56644802f110e09ec36f493982a20fc42e993210baa24e4764c83b22da161c2c7917a9273054402a802102720fc42e9803b1dc200dc2ea8f1504461f7c01d83b301fa489445a882d06be452c1d08bd310e70af494d43f18c66191c1f885e50a5a534c2f4813900aa0544321864900423e5401e8aed161e2d045a38b3b0fbe0af449c84390d32316c40d8ad906e2228c3c08cf104e621cc59982af148e1c647644f9582a2015401086330c8e0fc42f2852d29a6095c2f481390c8618245d682830fbe0af449c881b19e24fac679d291108524e631986470fbe0ecc67943f180aa2b0c0a8805500420fc409c86430c6624e479496bf2b52106c21186490c8e00f431986470a5a190c304907d0f0233c436d80fb001e3e5409082d506113e561418f951d72211c1868ff703c20afc112507d8fbe205c40d889b057a00bc07d92cb29de003a7cacb3d16562c445778b4315b62ab421c871d0d32355c5188a37145e28ec500913111ce22943784f298abe155cbb485b9010a01ec509d2cb173124e61f8813900aa190c31986490c8e18240a88939050600f249cc93907ee56a40738ac514262cbc5848ae716622b4c21c871d06e2210c5188a2f190225cc68b913126ba369c3ad88270689284e5098b391bba1c5cbae4a138f06284c62ccddd178a5362509cae915aa0dc4391982a92733c5449c8f15169e600442349399dce2cf45958b1115de2d0c59a8adb155a1c7421c8ddd062628c45178a3b1dda44c447388a58f7a3e521f8c05507e22b0a36cc55f0aae16e4042807b19e21b620bfcb3b16661c64939843916821a645a38aab090a2dbcbf98a4707f627cc68d8e23231a4d0c6d386f102fe14ec49c43f182a2015401083f11426229444d882d105618cc3239069102e33c407e92171e51284e323863302a2015401083f11136229462d81390c9241f41fb8a1327790fc69318c4f2b524ca462c841b07e131661fb815100aa008409c8c5905a620c45d693250da21f7c26d881b057e4ef6212975698b303f41fb815100aa008409c86330c92191c5a78847146227c46408c59158a4ef4296802f175a0af440d8781286a53645b78aa4a86b5c5c59c53bd882e2f4c37b800ea4c7054402a80210c66190c83e8c7f0abe155c2dc808500f633c4a5686dca42f03f40958a0f175941f6319864300aa3c5409c9043958a398e5a788472da228c266ac2c1045a09f440d46f785b200f41228bd106bd1b5619194be885b2a9c1bb8b3c82a3))) (q (q (ReplayFast.packedGroup 6 0x176424e80690aae16943ef805502720ecc5078e63105a08bc15196e7158648a45188a09157a2b1456087830ecd48260dd8330a3fb09fc13e96b888f3192432388390fc25e6c5d6800f08f236128b6d2e529890dbe1b79488a29b16947b250e1807212e4a0750cd8e965472603d793180d422eba98b4f152e2ac499f8ac48d832b0c55886c1152d417e5558b47090a4384671503d90725de4b6e83b69fa71cc435293ca9f5b141c1f7941c84cf4fb41334fa383864ba27b9c3b30f253d3e91292409e530ed40819192885b10b456a4ed3a45228e44908b4f0e9608ac00880b09cc7053c7314eb9a5fe1bda74dc2d324bd3a0e2e694d3300a4602731c5570abe16947068f4e9b0b20e48bc8d849ca345e45084e339fee211c5188c8110da318c5f64e2f8d263e8c4764d9d87de3f2a662c4cb0cbd330e56d88ed1559318e5a186931669301632f8b2a9423111c1fa49ed8d1e4f14773493999024da23b7c02b083a1b622acc07b0b4a156236cc5572566157a0a8c73f044902c655d8cfd14c101a60a880690fa21b6405885dd18c6330c4608b7326b2277445692f310563014ba3415180d21f440a880b10db20b943b786a70f2e373c834877910e71b7c40d829b254d1dbe02a893900d202c47988b470fa21b6456c815105ca2ccc3b7803913ba28442f494d30bca2aacb808f790a5a291c40d89690582287c548476f80aa24e403480b11e622d1c3e886d915b2054417289ed0bd2534c2f28f7910e612e412e876f0ef620ac555822f24b60e8c8a6487390e600f24f6c06901621b644f64939816201a449c85dd18c62dcc9ac85d309661f4446089dd115a20ac4f089ed180b1e5c71749e196d24f9a49cc0b100d2054402a87d1004224e450889e10d4e1e5c6e78911280e3dfc6428e2f2d21284601c89dd0bd2534c2f28f79212a14b440d826d04ee09d45c1926293c324e436c80690fa202c44f685e929a63de44f0876fa12a00ec25c8e51001e1dec7e98081254e1dba4eed3590ba6175425980f71ef2473a49cc0690fa2054402a80210db224e435387971b9e41a436f877910364a9c15f89d4927324e436c89dd20fa48224f0c6d902a201540108069016227b42f494d31ef200f403487d10162278445a882b2f0d27b69ac974704452786b3b829f2e8e4b742f485e51ef24a6a4eec93902a22ba45538b2f0e46277249cc06901623cc456246d980d202c428cc7d127ce0dbc5b4882b17a222d222ec1cb21150fc63c0918e86df1f9c25c8beb2079099e86685d484432c1c6e58b228163015403486470c661f440a8802101622eb459d86d912762b6409c8b471272190c324860904ce3c541fb836f0dfe24dc00783f10d4e088444d8e8287e343bc213877b09b61462133c02116761b645768b0f08722b6422e8aab07e2099a36ccaed0e421c645488b33057e1a9c3cb906910350fc61fb8ad916762bb4010836f07e22924b8043f1976e35142368515103654fc14d8e330d4e1de21b7c7810f2e58bc5998bb70d221b0a133c2c715da2c3c21c89ed0db22ccc34887191c260fc43c082672c5e2edc6eb42678f023de4b17810f176e1b140d98fac8163054403480550c8e0084058864914220dbc421826700790dbe83e871d0e3e1a9c3cb918f1501099e5088ab30e3a01543218a371a8a28c464080690c92054409c836f07ee02c45088ac504ce1f4401089e128c21e0449b800f05ae020455b86090872381c23680930a2a017440d85d123f528460a88abe84cf054403480550c8618cc32387d1004224e41b783f708ba1bfc5088781157e41f44218a3113e2536455e40b186de0fdc03486470c661f440a88055004224e409c864308ba192430489e1198a099c0588c051536355c5188c811e79301638e920881632cac5778b11007a2b6c556871d0872381c1418d5706260dac1638bc3146e4ff40208d4508da11bc28b80b11391099e2de8ae916162c945538b3d15aa10b46028d570f0228c45178a3919663c6c49b896712e6345c4f4800f1b7610c4833803f04ce23c44928e9b1199331637f8a110f02301483e884314623ae44f894d9166930165538b3d1d72355a4f0c6490c8e47f21b7c0690c8e18cc3e8815100aa008449c81390c86192478a91fd06dd24e62f494d30bca172c7bc852d11d31dec136881a86df0084794836f20fa210c22e89ed0d9a3ae43c083f1926e0fc400745198536206a1f8d2d10abd0dbe55386c115a907f60e2822680d30fc40a880690bba174c99081fd10765aaa0fec05515860fc403485dd0ba6127482f815106de0b9428c83b1118207f429485251dc212fc10f92f307e600bc3dc94071dce48a45188a371412280449c88e917ca301459c48e9965e2b9c584871d1a1514661b783f100d217742e98c63118207f42928ee125e61f7cacd86870b4243321b7c3f100d2318c08185dd0ba623040fe85290a4a12fc47482f187663dca0fec8c118c61774b0d86890b425d120cdc3b72ef101a6034814580aa2b0a034c2f102a220ec1f881fd1b3a163c0cd82e500d2534c12b85e7288a20ec59e8b2b15de2d0c56d8a770d321c7418f884b02d628cc51b8a391476280449089e911ce199c27785190c5a1bb43dc87bf04120e8c1e783d306de2e244aa814516c918b6217846727f507f6178806905a6491c0cd85e525fe20eca6983f102a2) (ReplayFast.packedGroup 6 0x15c03f81cd2cf61f7c3ee8210839b01a402b841d00aa01fc49c81cd0bd2534c2aa822503ae1b6402a8069084210b20ebc13900d2075c1d9803d043256e405582db179633520ebd843041202aa0e6c07f00d2015c21083f700aa04e449c85d317723b842838f0b0a460e842d2849900322b145618b4f29c65c8c422405780ae01fc02a8069127207342f494d303ae33c449e93cb0dca1aa413a800f13da1f74291881a93db1c0401e46f7908e4e2437b8ddd154922a65948aab15b22d1c53a970124aa40da11cc13900aa09120ebc0550272075c5618b4f04711dbe7d685da847308e456246f79bba36dc53741d780fe075c02a806912723a4c13386e519ce534c2f281c10d523982216c139158648a45188c81274a10b20ebc0550272075a112c103076a4bbc45a41d7a0862b0a02bc055027201fc0348939007600dc0e685e929a6075c112800b00ae5074b2686d9048a33c437281a3038e3ea45628f552fe11b660bb85a5115108960eb81cd0bca17a401b803b00fe01540348939281e12fc1f98b9900aa01a449c87df007607342f2803700fe075ca0784bf0bd2041c7d682250272024412285a522dd024694d8090844b20e47d741d7839a534c15e807f0fbe015403489390272359c1d9823b116a0abc415882d03ae4f2c7b9836925ca206c28a8225085a2ca45558b4724e629d40b5905a885b59b491442258b4a2b0c5a792630032125c55e842f1cc5073603f826700d10246939848880ff015403480910c8e192401e807f0fbe313c0e686f7085a10843048139044a1b6237bc41d2b524ca4c0c80fb005e0af48fe8fe8844b02440e6808105ae015409c806900fe10843238649007a1f7c304893921ca534c21682bd22da52dc40d830d0edd073602a80690122191c324803d00fe0894004800b2302108430481390db208942f491b90272024400486470c9200f4005918129a60af403f85550a9e01a421087df0c86182402a89390dee1adc45480591062226c40f8515090e4c541868ac3039a211a37bc9ed0dee2a445558ad916662f845a346f79fee1bda4f6c2bd03ca25e4300827d08ea206a4bcc1e50032089a37bc2bd108e28c437b93b50a2a079400c881b04fa089a49cc737004112265558ad916662cec4bc8a90844b191c3248091007a01a403f841d2b5203ec01782bd00b6089402a81390842313c3ef94e5303227b424184891fd2207c3c082731146226c1578e3703ca2b0c2acd22917da24e4518407f812201a42ac874300fe0b5cb5d808129a645b4723407f80aa01a404885590e86191c324803d0fbe002c0048609027201fc2f494d3230233c415e86e51036071c28a8e51202607365188a39190227a4bf88c0480ff01a43a187df00160024112855f00fe5da467884bf0dca00b4293953d03991566048864300d2156416b96bb0102578c2e68e839f9a0172728cb291556444c5a345598c8e1924048803d0ab2002400591810c1204e40348055229a1b622acc6470122192401e822500aa01a4048855902720912112c00b0272041499482db07660d845e984be81232eb40348225083a104c21080910c92191c3218609027201543ef800f05aa3ae4b5f8e510bd2534c15e916d015e206c8dc8fb1090e4ac436c4e518c8e1924034841d0826003c75c96bf05aa0154ad490e5255a5c3490483049c8f072c3724d858fae1cdc30042258122087c0348225259633c473f476f8a2a1bdc4238b29168e197c72383bc8def28c451c8c8113d20ef460246d9958648a45188c8123420ef46668b2a885b0ecc74d4225812201a4af1805502720892122cabd158648a45188c81158251cc562422595865bf491440df8e2e2afa048cbad00d210b4209842100aa04e4321800f012217a4a6985cd0aaa09148dc80df065e08949da8a310d9b48a45614225857a1d440f081b9044909161d99804812310b40348413001e1f7c21083f700aa04e43248091048a4e4c6c283a195862b149148a3113e23204a1a8abd0e2e5d52122d5a91c1a1f7c03486490c8e04e437b80fd22960e8415e8fe90ab5024621695a900d2104c0078c4f0b4a0244c0c40df8b4a3ec406f92b100320cb2048c0690b4a1f7c32486470c8604e402a83b30dee03f4122914b074246e404880af057a078440d832d090e4c52216cbad0c8e01a421687432596521c67386e11e4e4f2c2d2878119e2534c2af8e0d257a176425f800d039a534c2af805f00aa04e436c975320be1b345a793091f211b6615f8e0d00be015409c80690766485c1b1832f058a0a8c769905e885b01a436c85cb0ede0154010864329a617a409c864723723944561876f057a1f7c2169511245122a6bc4832d01bd10b65a797530b4a157402f8e832536006424b842f1f964d44216800d03ae0b7411388311ea622a41574e83966a59e4968442d9cc63bb4216476fa2f21dba728c6d929a60af42e585cd0fbe190c09c806900aa0ecc11d925f1d063ec41b182af105e0b1472883f506d24b940eb8021085e206c23e847f2ada1574071805f061a4b447318aab168e49cc67152d1954a487c59a4e639dda2ce459e87831cc54ace1128f53055d4a6e9da94e31462585a931d4e32e11398e7c88b3c8edf28446ae81e7001d1b66323806900aa155c36c876f0abe169495e811f0bb212fc1f78e630d81490638b8abc9cc7)) (q (ReplayFast.packedGroup 6 0x261480a8ac2865f5d4c1158ad915ae2b345698ff70d2653820a8c8391b0e0afc0f2839b12f20cbc0a8439b8fbe3d4c0e982af04fa228c40c4239801601541d9810505b62ef444f8a0e8447015432186490c8e0744111808f80aa08ac11c86432ea60cb41b7808f07362ccc5528dbf14dd0e6e7d4869307365384561439b96922a7a1b7c01f0c8601542d886490c8e4c540bb811d024a00ac09495410bb2524c7d8423995b22b5c5698ac92d5a1a4c6fe422b95fe2b2c57c8a9d20762a0a111c83907662ef41968139011e314c55e87831c66487209cc01f0b624c540bb811d024a049caa0813906c1074639c9338827301647d840918d4a1cc407884472b29022e39f90ce80f72e7c2e68cee80d30fb42144057964a2bdc572973f160d015603480550c662304b9e40558122534c02b87d10bd23de484a97ad00f6022c03489310272015411181d1001e473c16b808100ba055c45a882b0af21de495396b88447015c03d813906dd015602b808b00aa04e428c8ac304232d3c249884683a3015c02a8069127201ec04887d129a617a47bc803d0a4612e4474414590721ab46b0409180ae2dcc03d808b0fa2277401e407b81160154034893900ae24c43e88139006e14e408380910bd2534c7bc817707425eb418b823d057a24dc347882b105e1a9c2e7881b001e22d41d1814500f6020402e80a92bc64eb4a5b83f7158a0c34561884729c628c44f88c812dde1b1c0d18e0f2d7101ee1cd8281034601ec0e841458b163a142c0847527d101ee0a285a500f63e34186819b108e2aac56c928f168d066e8278a30828b22a4054922900ba28c402f8967211502460a280690122015404585d500ae4d643e88939020e14e421083f7006e593449882390ab648a40cd8a3101f627c40078abd126e1e04a6c8abe820f00dc01d88392b2e1ab44ef409180ae14e401b822301172eb402b810700ae024402a8069127224c43e8813921ca022c21680290112087c2ad84210906205c783878106623eac562836915863f9c7c8408b812201a487280550c86015c49c89310fa2226c7db808b0826003c16b80810ab6066c07d8e8283373de401782bd1fd1022e7db85390c8601a42af96bb01165da46bf8d9c8123015c5d68091020f534c2e58316812301a402a893900ae24c43e88211085a559c02b87d100d224c402a8939042210b409c80910736041c20984210c9205e4197819b08f2003c49b8781157a2afc34884891e0e0afc0f08487045512262ac8488885b3de401782bd10310e867bc9632848b202c112c29b0ef108460a2864900d2015c0838413047205e409c809107360894451842100aa24e43e88245033611e400786b5042109160348057020e04e4048839b08420fdc4988f79005e08f4bc382810d1e1ab40d18abd157e1c5c9a54239a9ca559c6d4800e844b24c440582bd126e00bc007956702f2066a083c057020e534c2e5831717590846197839b0dee28c464089672116017c09885d10efe5e54151878125663e220cdc0fb21f5041e04880550d81024649d805680ff002c4f6405780ae0244a6985e500d2041c20985552e4a015409c8421048a01fc02b809129a61794034810708261554b928055027210842a7893903361f5cb3d87df0fba176ca52959b148a4eb41868ac5277a291c6598ac303af538c422419b80fe015c04894d30bca01a408384130aaa5c9402a89390336148cb2388b5105a45b4674881a833701fc02b809129a61794034810708261554b928055127250740cd80372dba508c0808149001e22d49d682d5037e5bd4a9083088337104c8fb941d0aaa534c2f481771d6e00f4958916d057a121c40d41078122534c2f4805700aa01a449c810719e2391a083c0550272041c03480572bc60912083c06900ae578c04885e529a6015449c813905a64bfc7948f73007a1f7416992ff1ee600f429181072d9645b413a881a820f154424d801b0582206c3c091410d99024602b807f00aa01a449c85d30baa43940488ee1007200ec0eb96bf0ab6122c108819b2d7e3b8401c8069083a108402a882d020e0cc41078a2b2559041e770803b0072041c07d967d03765c32083c02f020e07141608009264d08462e98ee1007640f20ebc05500ae01a403f80910272108420e82d32d16610497f81bf03ae0c0a048c05700d2439403f85d50ba6015449c81392d76087c04887df0fba55cc50982448123015c034821f00fe174c8728055127204e404892dd116a20ac5cc82448123015c034821f2d7601fc2e980551272284c03f805705a601a410f90e50ba6015449c81390122148c2558507092a00bc97f801b2ee6075e1868ac32dfa211a0e6cac12e662af2048c5d502062f3c2ea810305a601a417696bb21ca174c45a8839007a3d3c04892ff0036149c9a4849481230b4c9128f4f057e600c7de92fe80af01a402b842100fe04e402a81cd2d7e075c3eb967b0fbe1f742ed94a52b36024411c80192561075e0e6806900ae108411c805703ae17a40e696bf00d2104c03f8055042222d4b6e964723ee1b62108c0570a9e17a40e696bf00d2104c210807f00aa24e409c88390122006410880390a461b64b2b8498842350748fb86d902924ac20ebc1d700aa01a403f80570ba63b840e6842107ee04e4b23977910720e820ebc06900ae0734b5f93b6839b) (q (ReplayFast.packedGroup 6 0x1ce35688390fd2192432386431d8e3f44a1f40578fd222e40c540078c8e01543ef8007013a20cc7a588bd0e6a0aa414f8c770c02316c23e8d72800f190c55b809100aa01ec304805700e60b7c55a8abf011e2aec5628699000e2b5a047cabb158a2f7c558407380aa015c048864300f60e7c30480730a5e05fc5188a2f190248dc8a286992fe2330a02bc0910c86015403d839f186a2d3c4238ac100aa18243ef86430122008403d839f117230d4047852f00ae11845188a2f147227a40ea869903c204e468b9073087a14bc4f88283152e41bc34c88ed02862b4a0f0caa311da2b420eaca2f14622a9c56a82c711da25d43478e3e811f2bdc57e963715f62b2c54e8d57058e28c451c898513d2023c57c8139a0ee41aa047c2c706260dac6ab8a3112ce0ba46dd8a3b11ce27c45178717143e1c347178c0b12a6023a03dc05708c2190c048802100aa0a0c304807b02722d045948b0f16762bfc5a386990a5e0754555832f16663b345238a4b1382346c4f4900520e6197ca0a843d1e81075659d8b0f1a42291c5258d1b212627a40ea9072827301ec02b80910042190c09c8b0b161a2c446da8a9f065e0dbc584413980aa01ec1d9805708c2190c04880210c92182409c82d304460cbc1cd884710860c34a7182bf245202ac00c93f928a208b415181e125d60d7c015830123750e6e1cd8ee7050628c45178a3913e2320468b89e920e62b14506843d07c62c9c598906f0e2e2fdc43b985687c73204623973316464dcc7018871282a331498c439b95fa2bec5808af906df15946ee432f8446192432392cb1e4e501c75c92ea827305fc02a8609012201ec039805708c20a0c5188a2f1472311c68b89e920e6426c09c8e030cbe198466284ed0a3604dc5bb41d585960b24a0a91ac82871c5c6e4870d004e2e244dc95da827332042978b25164e2a8c595843b16de288c7b6878b0f120b2c1648b7e80e72bdc57e963715f62a7458083810626355c7c88a31145e28ec659878b0f12259c68b88e71e36236c47c88f1121e256c03989510ace0b2c164843b119901ce413853b1ba60b9c17481a500e6023e0b593a880af024402a8643011e30d402b839f02722c2c57086f90e3a39aa09cc5bd00aa18243218091011e30d402b839f02720b7c29781431086053c55f871d15d62b2457781d18d322f7a0a7cb250e3a2b920a1ca31145e320468b8f3d1b4e48da09ccaf715e62bf457d8acb15be2c041b8871d1c0e10e44218a31145e32cc64089731a2e44c478d886f2f3e1d6c3c58827068a45448944057811e30d40488643050618240a8805716522c3c59d8aed168e5cfc4e58d1b1902279c438941507064b3202bc08f186a024432182830c12015c5858b0715c22c4438e8843146228e464089e910e219841c1814280af054404782d30766015461a86430122008432486470c1214bc0e88057108e0c3497e8139029e0d7c1b392cb001e4bfc2e690690f5610640ea413987660a8c14d9229188204e202bc52f146228bc51c8c471902345c4f4985100ae41ccbb58e0310da197c6628f010f1626820e8c1d127d6210a11ccae904571c8c59741d1946228bc6408d1730a25dac76693c682a3015455a408f8c86024402a8151073e22940a8809100421f7c32388b918b60afc14f8bbd105638fc04741518122190c3048055156a01ec0a88b0f16762bb45a384851ebe5cfa0a8c07b0c86054454f81d11ab105460a8817f969e211a0a8c64702a208ac02a807b01222ad40108a31145e345c0bf422b905608e496541d1953e237c588417f8c8618242978d412ed5054603d864301220a0c3048151161e05fc5764151a08601ee1d9807b29f5024602a86430c92191c304883902a21ae439686a51b0e4b4c4ef80f1177a10bc0e880911afe08e4ba98ab50742404c5878aab07c60e6a0e8c64302a21cb441c86a500aa191c32489df177a03c421792d30c125a7c0e888311ade0b4c179836f156a0e8436641d18c8e190c32481510e5a20e435280f12d3e361c969906c82a320e402a86430c12054461a81d11272361c6bf8223157a2ad416f822b16822ca45878b4715b21a4c5ef422b85be20e43ef832f04550e865188a2f1902345c83986f8845708ac2178fd10d1e2b141de8a471966210c3928a892cba2f7c53f432f811610bc115cab720e653cc4e542238fbe0ecc082814f19520a6c97f852710364b9426c932883a3054461a80550c8e190c0e8822304562ccc5458ae7166a1ca49cd422b865e0e845768a910e4e08aa1d0d26f2ba10cbe57f8afd15962be45418b01063a0dc47c7422b95da2d1c939840716c22d02111cabd00aa190c32381d1156a088c5a08aeb24de3742111c83907662ef4321864703a2088c587965d1906539a111c0550c86054432381d1076620e45de8ab50c92367c3ef822b065e088c5768b47080e60b47664223a4de088a197d69f00d203c2115c0550c86054432383b310722ef455a8f0f0c92367c3ef8715100602bc1118aed24e6101cb6a8fba844714bc1698609108628c45178c811a2e426c8398093085e088c082805d1952017c1b48d3d080e5522111d179001e1c4c1fa82a30ba20d9a0a8c8390c8e190c02a82231272361c6bf823902a208acba9832f157a0e841f68b41155240ec54743ed8d260e6a1d0cb0f153e40ec542439b8a5e) (ReplayFast.packedGroup 6 0x2aec0b1930c86df015409c8143000e500c048803900e611543f5867f2c860976039800700aa003c5dc8389049e382c6819344842337acb2382088287024409c883b000e2f22048c14301221a9c108800700e604e441d803d04ba30541b783a32cee055c61984592b2a124c6f892288123015412e8139000e01cc41d803d02860dbc0a985d50bb612cc303810f182a59dc108815718661164249952724522afc230842f01222b4c27e871707f9024609c883b000e01cc01e814304ba0dbc0ab8c152cee084461984590926024491444fd947228c464091a113d22b445698adb216a2624776887709fa0a547e742118286001c0398139107600f412e8c152b2e1ab4b3b92c7042115960f18d3e892702848fc43fd95a63af456a425d800e3cc40a14233a0fa39b20a1c139000e01cc41d803d04d6082445881430ffe1fcc12e82e50466015424994a718d215f4b3d8093014247dc2dd952724520fcc24a8a311472004400d8c811242468405e8565231e0ff22b2c3bd02d62caa249c007027201cc41d803d04d608cc4588209028609743f982e50f7210bc2b28579088a47dca0e85810202166400792290ca6124a2bcc42f0aca4d4c67c86dc8acb2afc77392411cd9050e09c800700e600f40a1826b82ae054c3b78c3284bb01cc00380552cbe08cc01e810317b20034a0e4233827220ec0038bcc82732b0c1358139046609721f6c4b9105630343bf90e10012093212ed64724b620ac12e426b82720fb4353826b0466001c55b857905ca15941b796771562184c1868b4f25fa3a522b2c055000e0b9455a86a7105a2b146a08a31108e48a42b28b4e87db09ac119857907d9184e04888468af309ac119813900e6001c41c95970fc21ab401e88ad2cee50440a685791d8e1c2c22b8211156202444239229061a2d4c0f1963d1ea115e635687e10e6e1ce440184570ef24a8c1cdc19703d108ce09c8007046615e441588a7073612e4b8d877e8af304e4003839b097209742ed882f020a44ea1cdc233076a01cc01e423382720e6c415882d0af21f9c7cd8b7325ca08cc901457984d6001c09c80730df600f21cdc00702720dbe3e888b484d7001c798813882a3063c0f7413982722b0a0a1c839247504e602a8143027200840a88ac1156e2ad41cd8abf158a1a642978ab1128228d46da8a4714622a5c4e0895d108e48a46fc82c5061a2d4c36a805f039256420a8cab70272050c010800702a209ac5628db5152e0b4c1b78d411462211c91485658daa2d4a1b7c05525961aaca46426b957e2b14560836f157904e602a814300e6001c41c813922c22adc3eb88b5076e2ad4562826b1462544439686a51a8109ae41c88430e2a46da09cc1430aca04e429c8b4f0337066c4234139958a01cc3eb8839000e22d41da8715007a34ac55e8db50e4a2a5c53e8139001e09ac705456582862b044218a3119023a8cb4485398d4a20e48fa439f84de093a0a1c14300aa14e46e0839e8a732b0455b814302a2370429c8abe8ab32d3c2ac45398a721a6461a8559aea6538229ccc35169d10f621e861320e5122e4c28d4a8317017c92541398d62078c8f44107880e34f203dcaf716d62c8a039c00700aa01cc04e87ed17b901ce56181390fd201cc0038ab704124bec73b8107157e0bd45188c810316122c09c8073156e01ec51c89e91462320400387e9041239dc08382e510762b6c7658ad1053e00dc01d89372d7a206c0f090f70a2a3594333809f2081041e35681071006596a09cc48b0316001c09c82e5157e0e6c244818b0916376a09cc00700e6062c2458ab70fbe0824154803b107600dc09c91f71866113428c92912ba1146635293c28917001c0bf442d838a0c220f0c0371cbe003a0bfcead02fd062e03983b30fbe082455b4073958601cc0c5800703c20b942168abf158a2ac46ca84899086211c914871d061a2d3c5a98ab308f30064721442d80e607840c583ed957e2b14920934687c728c41d0cc81175d0e6ea88832f957e0bd66ee8abc83c301cc02a818b0076001c29c83b302a21f7c01088b51056078417a832f0dba3b842708784865f33c43d580fd1a990bd601d85d50ba603f47708b9883c30784111d241157d078629c8ee70a5e158c1418055108628c451b8a2f1472311c6408a011a2e27a40f08c1d04462c9cbec8b431662101c204941510ee23745c589b902d25d6a111c52f108628bc68b85391dce28c464081e1146e280460e8a3913d20a0c56283e326e6088c30b88f284475ccc59141e1941a2cf20eacbf3038e00ba039c18b0ac600dc01d8007107251dc6b387ed05520a7c09c807303c254440ea8ac283c351dc154803700761ab40838d5d287d0756421884724521c54186942527f22d4a0bfc7df004205fa0c5c143000e062c17287df02ff22e40bf829f214220620e9c19503a5062e00383b302ff1f7c45c88b28287001c756413980161abc389808f87de503a039c6a52a25015e39786a501e1001e5d6800700ae20cc7a58055013a1ab441987e90c92191c32182a9054a277c951877f0e76509a02bc0550c8601cc02b8609000e14e41cf8ab5156e2ac455f81390122210c42386e90626023a048c091146104e683989cb0123320403dc9411589015e00382f500ad01ce561800700e610bc41c80570d5a4b4c29c86430c1205441d08b53108d))))) (q (q (q (ReplayFast.packedGroup 6 0x402c7758bf091e7154c563835d86125b2cbf5836914a6296c64088e706b90ae621788f311920ae2479c6a50e6a023c0e186e105aa327c41a8d87001a218423b8bf12016551422b87a38fb2555a15cc08f0386415c3d487810e6a4bf4193830d0d4a2fcc16a9705106a361c00688bd10ba1fcc28c819705721e8c0448ef085735c1415c80890ab50d76437893a85731a9441a8bf12a162b1c55d82b90ce603d47f9835d0746319444942b992722b14a588a60811f24c44798453126223cc1f48e7d106a268435287350dba1fcc28c81e9006e33c46b788c3117a10bc50688c9011e44bc186832705f60bfc7dc817912ea0ae447c49758bfa2b1c09880e712f22ada479c6a50e6a20d406288f312e9023e4d088c9106a1cd44988a13141a16cc42e88bd00161a9473e86dd12ea007c67887ab0fe610bc0418d130a3207a401b8fb90156036c0af808f1fe631244f38a550cc23f245964a3589fa3caa509c415088e39f44ba4a0d9342232445e89310d4a1cd4a039039083600bc36e8c430112087c56387f30b1a21742d3855f1fe63494972842f04223f2452a8a591a3627a44ee856713db14dc55c49dd94d238a458349a18d4a24c441a87351bf625d443183e91ade25ee1798be692f32ae430f85370ace272c4c185c292eb1a946bd80c4927729dc549985d15b524e65668acb139a2b6a49bc03b058524c635289159d66003a47ccabb158e2b14530904d15610d761c6835c91e727143f9918e91d320d443088c91575237e192951911535dd418248a58702338a450d19328020d820bbc127029205da44fc0b92fe11bee83f8aba8173226c526409b8b1a20dc04d855b0aba1384213800b07d23fbc05281590af9026e37d8ac5013625a4be5409b8df6163441b8867061a017c4508ac7152e07c42b1889f05d20bbc55e82cb03662acc5308abb02d63e849d483ad0756254c48a88fd0136199488380b89143413c4bd489f87022b1244dc8e710151c4e2c1857d02b21c4a44bc75b29412166a8396ce90172aec54b8a61222a2ac23c2c58d00a21e143f347ed85b22e323f3c58d106e458c65d47858b1a1c4c3adc03902b233e4a954713a94202942ad800b0bf2109a37dc74f1186402a028c8370aba55b4028800b19765f4c2c146e98b4e3d9236cc8850f4e3c3221bc1cb005d10ce219843716cd1b0639192d88cff220c44083911e19195e8f0869f0f21194e8bf82c90f221a844c246518702487a324d2e52551191e41a873d10c5190e1f78633818e12fa30bc3cd079e0ad40b2461382b21482303c8dd132a14bc84d85671392000c2204579912e2b1a25ac50515fd122629384b50fb212222acc82f07e9124e3488df28823104401e84430925148632880070cad147e3258e848a0b152427ec5310a5e2c1225ac44b0927147c24a448989c6206a1fec00b01550e9615a83a522450fb659b8c991606008446743898a0a1444345436f8e8e168ca5d40e581120c9c2d394cf01c90d66161829b053e0d7a172d5870b010a4641a8dc684230b4c182930101125212104cd910fe6221a0f0c6a70f421b8c0e581c3292a135c01741898bce17c4567860f15a103ee3528f8680ab08dc3b34021960648b459b400780aa001c3198189158600840038633041203ec01d87e704220fb445640fb80420824003863304d60a4417280550fa222b4459882b105a5efc1ab91c521b2601c66783b70baa0a9414f965b01f6207c3c081e10a562afc0d0907d1086068c51889f117fa2af21abc79d14a22062148c0070c661f44456882b174909e60e586de84d720e4761421189721f9c003863317d6619c2ed97ad270505fe399918e80432b0c01080070c66082486f820902fe001c31982111ee209ac01e421184222b0212ec1c717e508461088021041205fc12e8ab700aa001c31982e5156a2ac455f86990ab209e4acd8a351462210c914871d1ac62aca13cc52f000e18cca0e85db07e6250451a8a471462257442392291bba0b145a986d515790976104825c804305fc104825d052200f40038633004214943ee8817103e09e486c86890ba6175408e951a869b1e243c588f485e316548bd4211841208445624291800e18cc1da8103255635342ef85d484bb001c3198c5c82ff05fc56142339ee20ab473b417f800e18cc104817f046609741728abf0fbe22cc14f8819103e1e04295829114623204a304291891241f4421417f82fe2b1212ec8390fda22b20bfc0070c6605fa119c209000e18cc178421196f6001a104c8c1000d01963a1852c800f001c03280550313429404e4143814e21640ae81290ba904e6b8296fe820b0fbc22b406580ca2b0a048c7ad103501ce6408973077a2eaa032c00702720244108809100ca373c09c806502860244039883b000e0a4463f84b504b90316352903e80cb024409c883b00ca1f9c25c8c8f24b62fac07e810506b2003c7bc8b8280e71f74104406581221f7409c8007107601cc2be8c33012200e41b78065014a03140668143041239dc0c482d9106206541839042831301540078b71096a22842ed8521031101ce1b78055028602442748139107601cc003842f0892143c283844f0a0208242e985db074600841c480fd06ae0d3412e860709ca206c15882c303e205f47738831032a2d444238a3714762afc50088e720fa08cc37883d3052a) (ReplayFast.packedGroup 6 0x2b24565963517410ae639a8835011e050c438836911be0b4c182805f010601e48bc881305722d02409cec70f9e3f6c4098fd8857320d46fc8d19137a10bc61d82b880f7158c5918b2d15ee23a403d942b1c062b444de89c11bde30ec4c08ca3148e2c5444985c110da21dc264983a91bf0bcc55d808f21fa0a440a185632f3a2914530414385e62aec897858d21fa050c55b821f8c2a2b1a0a1c29121fa2b14563939502863cec047883513ca278c6408c3b1f922af41698ecd10e22b041b48fb311bd050e897858d272a1cd441a90fd05e6023c5158143043d22de43883c31125087e5638abb15722adc7f98537043e346c2b3842f057229644f48f3a8573223c3dc91790e11087e4f38f3a828744bc39a829121fa0bcc0478143043e1ee43e782b90d5e2f9c16989a1158e22dc4484a8ba9ce2c2215cca2b0571087e515821f05730ae4007421f8b1a20d400686af1f5e1c2c1f48451043e2a2c2908be705a65c0a545c03703d1050e0478a2b225e16345128735106a050c8ca9177018e45920a1c08f144a43bc24e8a2b225e16349ca829121fa0bcc3dc87d90fb61f3c5bb83b91516017c2af85cf0b96050c01e4b77944a43bc1698ec10aa22dca545cac70b1a5bdc52a8a5314b6247c50488e72fca2ddc5f28b2314de2a2c8968ad296ef29dc5498b2b1bbe2bba5b9c2d317ce45e4b5d90ef26512dc65ee9557076a140c2904b498d5e0fa46be46338c66233c924859705220c3404788d32dc61cd4b2882f31576298455a83a5957214c40b589a1074a183c33089e7138f27042a38bf915790e9654a8add1ae22bc401080130a8e270c4e38c4711c6351449188e713ca422484e83a52aba56cc9ee48cf8e6a18ccb28801b011e29445a48ac5119e2c0c53c8b2102d614c45b0894110da2b744ba8b6b8d5a19e25b0cb03148e292c4e089e90a8e199c01085151c59233e39a965114c20bcc047816b156a1bec55c85310cc22794640898310da17043c088cf12f12d2639a82f30c6659446f78b48922b20d43568fb712292d267d488f895d72bdc03d8546919f1ab43e7901e8c670bcc55d8ab7011e233c6f782f31fe6234c57584fd16922ad455e8ac514c22ae46cd86331566336c6f0840720c60a5c1d684f11c0623f44e09129148e21da5a4c735106a023c5818a9514f2366c6b880211c063f044de8e191d8d18ce52c89e914a6320452a8d1b1382023c27e8735106a0c9c6cd801f0ad2159c3308093085e057c76380db00be18cc9228b0116832be47668afc95d7233c6f7808f11a60bcc27e8ff314a2291655b816b0cc2278c61d89e51902279c4e08abd156a2b1c5628ca3200a21dcc1d8cda91a70b4c46192db071e220c5be97050246234a467c2f32f3a233c6cd8a452dc62aec5308ab11fe62adc0b58ac719a2431a522d79d119e366c5288a4514f2298c534973514ed29461798aba948b26845228ac719b632345294a4596222c4c5668fa9209923a6583852f15ed233e179808f0e6a20d447483270522233c5068b4a919f291455d89a10c2a336c52a8d1b119e159a522cb0915e62b84abc86f891d30bcc0478735106a16cc92488e9225e0c345228b1114d22c4c8268acc948b2914467c42f1d8e233a522cab513422b145068a138c2a336c60c9072941b008456e95e519c22502179d76f05e51e8e30f907285e720d439a88c91bf60bcc00686af1afa0fbc3d187cf0e1607a490c877e92f7326400384fc8f47023c39a8835119221842cf85a91bf61e8c6f788ce8f47023c1f687a2919f0d7450647a3811e232439a883518be37ec43085a90b3e13f456287a3156a2af453e8ab312f228343938407119e0da498597ce8f470bcc41a873511921abc4bd886287db2af43498ac086bb4c2456242f38e6a20d446488610b5237ec62f83ed06ba0bcc35893de85e720d439a808f119237ec62f88610b520fb41ae87a30fae218c17f82f305f64e1c0d18ec70b3e073c6be802d19d209f434795ad10425dbc2e486770ba613f451a8a13156a5d8c5698ac914fe1c9c76b4a3586ca0d7c0a9923492630e8c1af89a08f471c2430086b103d24e1414e827d10310fb622b954500761e8a1aec735106a2324430859f0b5237ec62f97b5011e3b1c15c8d7d0d1e20bcbb7835d1bde28d452287b90fb21f6c498867b19fe0e8c0ab800f00ba017c55a8633248a26f461d889115e22a5459b89750e4e0fb2319c93b0c6524c612f9745061224c4972914302aa1962522c60103d20a7415482a31ec65b4a51ac7350fae50140f4860086bb5dbc41a8735119237ec15c8d7d105e1a3c76388610b3e16a462f808f14260da4184805f2ec62b4c5648acb14fe2b6c56b96350f060d72509c08f106a1cd44648dfb10c216a42cf8ec7141913f651a84fd15e5283655a8abd158229f45598ac512f21c9c2039682934358c455849799fca2b124bacfc5169524ee58b8b1f0f062c6a49ccaef080e2cd2319cb05146a2c5c57a8a87163618cc571493186125b2c1c588f38a52474a319c69306bb101c39388ce85730b54af4408f8e6a20d4352808f001a070c82b82b9018a1fcc430835d0b52167c5f8435d906a0ae406287d70e6a023c97e86a5001a070c82b87f3126221843d487970f721eac3198bf30f020c9c16a97050dc2327c55d88f3158e0d7412f8ac51c9e18242eb8ff49263)) (q (ReplayFast.packedGroup 6 0x2249fa4ae3996648a249cc93920322c7a148cc5b0522555a545c0a1013e332c0074a51907a1c24ac19178948b20f42bb815901e128fe970888e942f20dc7184a0d8b1a0c9c072808723c5263641a86a51af634924bbca55113124ee4169602922b4c4401c8fed120f1a0c345812902e923a641b88350b521d1c29588c91d8a3c7c01d92ed2aae143c24c479189421ef43b14653a5ca04bc35986528caf4b9409786b30dc6194e27083eb147e00ba170c41b0abe4b9437140039902311c298887110da151c134811b099e23c446d8027121e263450b8791000601c417086530cae2612001c003008a4daa3c8cc470a62151c2678983080e0fe43c8865300e2011402189850eba5e42329cc470a8e133c86186531199237e00180432f22456c467c4f5094d225630a860b158e204e0038ab88cf32d4c425448da0ba2962232c02f09ae155a1e8d3351a150ae68c5919e843f167c483407985e62aec03c821f0c12429456342918a5a00b4161421f80f2023c10f829105722cdc0b5866113ca32044a08ecd15ba2dac5a242b9843e0a440478007117a473415c8b05162e5dc47668b1a85731cd441a808f0042087c14891cd0fae22f4192886d0f02206440b85150cbe27944c182b90a620f4469486ad25162fec33895f887a321ac5a0900b15162c3215cc87106d217042e1849d01ce38741de82d306ca09b41ac429180f20084193808f0e6a29e45378a690522001c45e8a4714d63bac80589c114ca2ed4533421f80f2008419383250e6a087c53c8007117a1f5c53585370522291c5258d1b13d2159c32f842f0a2a1804aab829d103d0a46010832700f229e40478a6f10d63b348d08a7305a62ea210fc56300f2008419282f30e6a20d40b5866113ca32044a08ac7156222f43eb940516e222ba03cc86b00420c94047888b119e01e4528821f05222af210fc327064a0c34304860f0c2a3abc5828a69209a2b3416986792bd21ab4357800f043e0e2ca6a429194a20084193883514c205ac33089e513c6320461d8ecd05210ac601486028523224c4478fc915820e8c3dc82d30d5a3fac0a1cfb31d2901e61798abb011e0084192886b1116233c03c8143064e0bcc5b58a610df63f940b59396843f47fcb5c41438cf21abc16995e9001e2dcc04091ff265501e60108327061a0bcc55d814300f22ac20a1c08f0e6a20d443683bd0f023b1c35687cf261e245203cca4d11ce298444589a121e90086179808f0e6a44bc87e8291028601e40108abb043e3fcc15c96510b2e007455a83d10c1e29ac1588ace87a32c8453c8add0a6205ac5b08940843f43f45638291043e2b121b6c36d12ed087e0108ab10e6a023c179912f028601e455d86190c36087cb288597156a16f44a083a906e2291c52089c1187625c41588a6f14ca101c2a3854d1cf2209c29a835b8682421c19f42b1811e050c39a8941149a239c52589e9148230ec52389c113e60dc41d490fd05e644bc55d96510b2e007455a816b0cce0f4428a82b10c662af4559822d080e068c2a38e7910461ee498b86c8843f2adc17990fd00f2087c55d407b8a622baa010c07902860a4487e912f05e6023c1698def1fe6158c2cb8b6b00422cac1ad8af6804301ec15c886d148e27cc4e084650c1e35ac010901888cb2bd45718b171636429c203869300be1b240d1830685732d2c3078b1e80f725d4307893a80f3023c14881430e6a0bcc03d807915ee2c04579965114ce05ac33089e5190225045a08b6b159501e603d808f0522050c39a912f21fa0bcc15c8079165a35dc246835b85e6023c59181431bde2dac58a8b270a623b346708aea80f31cd404782f3225e43f4148814300f60ae403c8b132ca2165c53c802102d619844f389e5138232042a389410a622b746f78b2080f31cd404782f3225e43f4148814300f60ae41ad8c471382279452386610cbe21b426680790df2594485a40798e6a20d404782f3225e43f4148814300f60ae44e08a4710e209a41b489bd130230ec1698def060a01e4b288b6b127651fc29885c109421d64c1d889480f327045238c4713ca2c244ee94e7010601e4586917910250d6e39a808f05e644bc87e8291028601ec15c835b161211941698def2b3e1414203805f15c20c146cd83691c922772232d42b15990d6e39a8835011e0bcc89790fd0522050c03d82b92ca2165c1ad854d08ca017c5298c8110e20da418282d305aa0b5c1de95691d8d0d6e46f82d31bde23a42038a6f06b62c5a474ca6515c60d6e0b592450cc2017c4f2835b0609237e46f840714ca473479e48df94de4734b7744658a8e14c47e48def15710ae65958b4b162259442cb8a77127205ac33089e713c6270461d85471f8e14c456d8def163d01ee047829102861cd441a90fd05e6158c46f8d9b00f62cac5808b4b166a5c2c57789391c0626f44e18c471876345c4c08bb713ca3f1c839865f15b610bc2328def1d8e2c7c6318b43111e17043ac86c280f7237c6cd8563011e0a440a190fd00f62c0c010897b141a380c6f789bd13822c844c08a470b8221b424e87812df625d203dc08f05e643f40a188df1b3601ec05686e70572291c5208a4b1382346c61d89e91b72378466d8297156a43148398e031e02181a15cc735106a023c0a188df1b360ae41de8ec7085e50ac4744a2ba7ca272a474c56315a6) (ReplayFast.packedGroup 6 0x20647cb86770f7242cc2d785a308fa397c00380a31d8e1f6c387807f1062066416e407f800e01fc4d08609158e226c44c4bb991862204441812f105621845b6802f235609dc41088191f2e19dc85985a3265e11f472f800701463b1caac87db22f2443403f4b6d918604bc01685f50bf213748e98bcf138a0e62288c8c30e821ea42888b6d1056218c4408883025e09dc01784e109ba324410991d296db1ea43a088c3179526ae5dc88808a231ea43a088c3104214443d487411186208441588611102220c33b96e9025e42cc017848304f63242288cd89235113d6155829d103112962cb873b089a2db42888d60846f13d411b894b135600d431284a49d2b1d0c7934e9388361b8a741c7b927311a7634e8985030e1bc25cecb9d14cd37362f88dcc9cdf0c8c938448d891a3f1a4beca9f202e18540038aae918b23144be4e6b810643c2734c00d0d565e5a20cc4190dc5398e20c802e90f71a940e4817f191221ec9384e61872e32226fdc7491bf5397e440901d1105309e3528e6898030b0c40d47b58f6a0e541cb8c8918011ed645d87b498033c3494e41e1984e1e7c96b8c1f180204bc0f047b5910622143da8f0c80fb01f40074e518f6a09e2727cd8923a5392639486789c8f11d4ae5463f8c7a18fa721c5110a4138fe41988bf10c138de19395329c671a9c3cb90589c631cf4b35463f8c7e00f266cc4572a8a3362717c329272938b62ab8ee10bad38862cf88c91c4138662d18f829c171e5c35386dd0dbe4a7c4ea92af0a161de26f5c6a72222342483682db0836003a6efd2f520d901d605e80bf008201d263ed1e90e1e40bcb4f8c7c8dfb003400491730dfa1b7a664c835201d0ffe46883ff17112e863cc8ba115892f9e169836497432e843e88ac697431ee43c083a31a5915e65208c3b0af109f63bc850b0ef9054e169827d02a621763568be684fb20dc169803b0492283c1af82ad22f621741848305222220c45d081cf04fa1acc2c6802d1fe237bc25e44d98ef21dfc26c84bc974300ec16991111062160c0e7827d0d66332401684bd1fe121761698a0f106e014c7d99111001d054e169885d06060c149c3835f06ca054c6ef803c90bb20dc1698deb270e092c18488310d66003c71d805306c2217401e815b174234aa42ec837007221741df4deb906e0d7c1b28dbf02a645ec01e885d8c964ffc42e85809bbf20dc029811f04be04242c686412945376e2b3860b15710bf697f82fd0ab613842ae4dd1aa0e230c2fc92da9b9f169c193808701c1371e41b845517f654aa6e0c9f313822574bbd8bfe979f37bc2fe88c3179d36fe1b2835f02a60efa6cfd4150cbe03bc4d4c4eb13512f3e55d8ab51bde17f409c8d9f1b7e2ad46f785fd0272367c6d484fd0e9e0ca47ab8cc10c8e20cc9678ac72ce62adcb598bcf1a3653a26d4cab51b522aec6dfcab9152e298429891d09b3f18246f785fd1b3e20cc45688b1055a0ed4aea4d9f9b3e2b1a6d4c83723b9367e6f786fa9b3b167c6ac855b21925db26cdcfc9158d365668d89c109fa1414bcf4d8795062be457d86910e361b126bfd35f10d935ee29892450a8e44d40358063249934ce1258d32875f1f1c1d788908d37453c43642358d3608d25b5c421219906e60dc8b6b2f1935de2238491882612426b5c6af08a65b0c31b8d61ab922914b614d59a932552a64bc6df0dba072c64b4d53811217cc2ad4d4d807a07a4c19427d84fa073a078cbfb01e1340e3998d028ed71ab426c94830ed534f62c38581089a16ea695c15b1dd1340e35294be99df28c45178c81187621b4a6d8b108ed71dac3844247805646ac1234ce38f3614a440b4cd59ea6089a668c5ad2485332e22692272af9330e35691669933222c7f982df1f92226e44d8a5a99271ab47ec4c8f8c961934226808b00793236044802e9907167486d4c69945e30ec5188983267531966168fc898bb3bbc2134b4b8b5600645a54c53801655b2624c7a91a1d310604385a1227130d69338c1924e930cea6990e4982b13840978602800306ac000929305ce046c8164c0b9302290236ac32300321d2c0e486d525fa390c6b782d7082a003a602c72310852ff64118c81130621b43aec75d0b812fe6416886497ef223c14b889297db2d0454b4be5958e4ad455b4bd9af6a5f84043981329312f3e353879f1797220436e8bb989c246a25d8c53117612ebe44285f71c092a1e5438a1f162d2eb63bd8b9b103a0fcc29284bc97575abc4ae4ba9ac8e22bc28888b0974b00e408593028273230c09c4ba18b02165c9a94b9d880e29925ccc5370b852e3e41b8580971b155c2ad84e3169904e61c78885171a04e400385e707ad2e361c78883110a139461382d3001209cc702802f2322014ca634273805204b49504139871e220c44284e5184e0b4c95282731e2600bc09c812d03224a82497c2d3071e24bc98342338c7208ca5bdc78910d92dde662854696e7004c52746ef904a0b2416588d51ff224043e386ee96e30e3c73248e58e3a239473746d98e661a94387467f8db219fa5b5c26d044d2d865ba8886969714aca334b438e724a6236ccb9d0db12d061638c9282a31d348cc883502a10d361fc88d506992c862d4874d1aa52c6e3d48b8e960b0c9401041518b4e00647ab83291fba00e401b9311102a4fe40a8822c95eb04bc3024aeb96fa))) (q (q (ReplayFast.packedGroup 6 0xf216ec07f1186017444292db0f32218466095172ea60da428882dd0b3e03344b283ed12a10336ba980cd15690b76461805d25b6036c4d08863061a3304430951705ba168c5e042dd9186017496d80db1342218c1868cc12a2e0b745e0435990162b1a16ec07f1186017444292db2a2e3b743d78511053909ce77382dc81b7230c660805d2a2e4b6c03f8b7d110a049c76e87af0f32144413980db2a460a7216ecabf15762adc5598439112a384a14ec55f256e4c9476f427384e6450c5ee42738c7e17247834199977a18fc5e640db911621fc4bd88c31752144453d86770fae3b9c16e40cd94c2368454b405d80fe1ec43cc85111186360478980cd0fee0174419887f115e22b433b829f0a420b0c5e78ba880bb01fc5be812d0f623c4c5cf85110f32360497280db00ba2f3c0cc8273198223620cccbcf134213f4288882d106a0664773975312ba295410acb6d158d0176288807f0f321ec46c08b9f01b63c4c27e80cd101a2df409692e50f02230c02e82151f564bb41398857058600ec9888ba4842b3fcc27e821506b2218414e8a1a86b32adc7f98ee709fa2a5c4c289cb06b22be49e38e8f135d0d664a78bb706b2607c6c3435992be31544a78bb71b6242c420383591c6a2e021acca5d0b5e2a0214ec82d06b1085616283592ea50176288807f0f321ec46c08b9f01b63fcc78984fd019a1fdc5be812d0246230c41a8cc9249218cc161829f053a0a6c338860125721a3c41786af22ee10bc02e8e170126085461b856713a6248c77295bc842b468c10a4a6ba1762a9210aca9f15e629a48548e8e81b7230c41b827300fe1ec47898b9f0a221e646c08ac701b61bec6d440db918620dc430859b04e6341a066c07f0f623c4c5cf85110f32360446180db04e603346608bcf042a23646d486fb158d236654b8c99158d085603f87990f623c4c2888d81019a2f3c06d827311865d4c660888b10fe29ac4bd8a7b0cee1f5c77382148cef22bc0ad88ac819b036c13988c310c619dc46c80cc94f700f429087df17b9033633b887f019a01fc3d88f130a221e0455f8abd156a2adca108ab294d73e645e4467780fe1e6428880cd01b609cc46188610f623c4c6c086771a0e166c55a8abf2ce62aea33bc8c310c2218c2dac5af0655156656e82c7155d120e0ad88ae88bf29ec53f8a5d245e2a0a16dc5970ac62c9c5518a8915ca35e46c98ad0819b036c13988c310c601fc5be812902461ec47898b9f0a221e646c0832b10c2218c2cd8d2f019a13f4241882f058a117c4cd82db1afa003c217845118b61ee43eb95591fe6193c0ae83a30ab250cc60d90a88ab32a5459b8b03168a35c42da448389061abc418448390621ac470b800e88bf20bcbea8cd9205e1c2415593c084e7230c4308863061a01fc3d88f13173e14443cc8d8125ca2df43d78139138a34d422f888b10fe2ea44bd85b304e6130441782d505ae003c2418b491421120e77382c512be31544b08abb156e2ad4acf8ddb07ee10bc2ac445f8c663b9c22f85970cee120c1629705034610947738ab518e22af233bcab50a622c541d28a6a89072b1c37d8ee70ced117e7f984fd04e60b1433b4273ae0a09cc0ca883081b701fc5be812d0f623c4c5cf851125ca1ebc3c0882d106a20dc27e80db08be09cc71b830503322e94006801b10ae10ac8d7445f80fe1ec47898b9f106e14443cc8d81106620d44168b7d025a048c9728781155213f47f985111dce230c5e784832ea6257c4b08f4681b701fc3d88f13173e20dc27e85110f3220d45be87af0f02230c06d845f174b2ad455e8abf13ea2aca22fc07f0f623c4c5cf883709fa14443cc8d81106a3b9c4168b7d025a048c97287811186148c2418aa904e638dc182800d0036215c22f8496955320dc27e88331fe620d44168a1b06c20d941d1822f158e20d4773883316da295452989f314122af48849029155251943b24b6d906620dc7f9889915821eec8844a1b9dce5d4c33bc95d14aa366a241cbcf1eae066416ed753042b257c62a946883330c9418240db906e13f46c088331fe620d4416812d0252048c972907b1aea120c243800b001a21a4139937f01b62f3c4a68c99152d036e773832b01ba024c055815725de5d4c4d0889b12be254452a896112ca2264b7587bb1f3d01fe03f8835106620b45dc88c31102220c0978199005a2f5cb7485f50bf2137440b82a105ba04e48e9832510d22b1c06d8d6902f600e406787ef253e0c1a06dc833106e20d44168139118622042f585f51fe626843dc889914aa2adc68d89c1064a04e444085f90bd613f42fa8ff317ae220c09785690ace024c217903101b6017c6fc8ab481b70a84183929f037608543f7800f01b62e9216ec8c3025e474c5e78398833301fc41b883510662ee44618881110604bc1b48511005e46aca83827104f609dc4d09753104220647cb87b9033217c42f0852b09fa4dfc16e86771136295444c8a1b162e1a444c289fd1566372c55b4b179616187c58c4a1ba2ba2c5a44dd75312d22eac7cf467782de3b2216ec4f503de1fbc0068e808333230c40c87b91066268441b8511216606642ff8ff30b4621a4186937f1132295452d896911ce0b740a8880a85bb5d4c54b8abd143629f20ccc8351066230c1f080a280ff2ee44618881110604bc4308b6d005e46aca8382771042) (ReplayFast.packedGroup 6 0xa6454b8ac5156a5d4ca1e865100da3f94452465194e629945378a692a5a19443498783080e14bc4fb429980ba26bc4f6809d000e0f5c14c85a924850a66a239675077a291c5208c3b0cea1a4c3c189f913f60a6456549fb93f65a3c54f49fb98762704297895d137649b430a83c693f3299c5318a5f14d20b1ca0c49ed800e2b1a380c00b00721c024e9cc6316022b6c4fd8aac935f2c1404e42db905e0b5416d494f8b0246e406e4923906a4bc246cc4531f5d234e095827b06020e62323c3290c8d23161b28a0f049d230e15481ec90ff18e473b4857a6be3482414cdaf0a8e2e74537480d9192488a405d09d17462472403c4590a0200e448347858c961f7473b45b581ea0d9a1a4c00d001620dc2cb84450afa160c0ac83488a230e8c77143e18c1e3d0a1d2c1e3182d0b6e16b95691af909ce945826b01b7056c5d48520814710e47538da680bb201c02e874d0e9e007c39a85110f0a2034139880b16b20e942888abd101a01743a785110e9a007c3c2880b16b2036c304873504e6028c40382db156e0f846e587b91da20fb430f8ab887c3203402e874f0a221d3400f878510162d6413982db13fa259c2da880d00ba1d3c288874d003e1e144058b5901b6182439a8273100e230c30f860b07da2aec5ee85f12ab5028e051805d0e6a2bec139874d15d214443c2874f003e202c5ac882907c1202e40587849053028c02e873515f61e1416d874d0e9e007c2888b59162e036a3c2c78511865494406c0a315691e16051878504e62ad23c2c0a305b601743a687350a2220345748afb0f0a036c58b83e187c22cfa406c829100e01743a78a7d17da2ac22d9d783153504e680485c08147201c02e87350a22230c051883310fe04e42d98ba907c25dbc53d8abd0cee101c3dc8547137a300c55b8dcb157d16ce40680a310fe20cc2a1805d0e9a1d3c28888c325be234c2d9832b10c92036051887f106601743a78511101a4b7c46980db0c12495c5e483b514f5203609c80a3101a0f8643f880700ba1cd43a787150a22036cba9860917ba34a43dc8ee712a20f844b296c11f3d203609c80a310fe20cc40382db00ba1cd438a851111860a9c5d48a7b0cee1ee43e88ee7157a101c2a38ab7137a20346018dcb1631203655d860b26662afa09cd0e300b9028e02e874d1566028c16d8ab881472034bb7880d02720b6c2a1885700ba1d343a785111f52028a42bc80d105204e416d805d0e9a1cd44618a172ede3fcc5638857164a384458348578a862ed44de8c3b1a2e37a495d48298a222af2406c05d0e6a2afc28880db157a017440382db0e9e29f454b8ac70df64b7c5a08ab0900f0b6c40385311571201e55a82db100e1b2c405c5a700ba14444618837142e219406d8609197615f4061855b0aba17e48a44807918601743a687350a220b6c4f68ab72a4a1e12389c57d0b061c4c0ac94a10ab91b2e4f68ab681b7144406d8abc88bf09c413b8bac81b7017439a8abf08be21fc54b805d0e9e1d3455980db00ba1d3c53e81b105b62ae4348871504e63bd455a445f8a222af455b805d0e6a2afc22f827300ba0b6c3a78a9714fa2ac455c8537168116d65508a87159d117e55a805d0e9a2acc2888abd00ba1d3416d84fd0e6a101cacf94d11379036e06d8ab087db2abc59b8add152a2d0459f43e196122b3454f8a8516822c2a1d2cae715362b245408b4115d10b6e02e873511860f8404e429d9b2217c4893913884e7230c6e88d9081b72a5c53e9007158d03364f489dc814729841d28aba80ff00e401b87ee80bb0334461805d2a2e036c43188610b6a201c46180db10c2218c066807f00ba545c96d87990f021444051832b0b5a166c4bd8273155e2cdc5a28add15e2364c54a4273aea614444618ba914f619dc3eb82728147201c46180db10c60c3443080cd00fe017444283692a2e4b6c3cc87810a22222c40580a30b260b6c2cd83ed288e117c393829d153a2bf46c98aca853b101c36589f918c2239c14e8fa12fc6298a1f6ce9f15bd028e40588c301b601744429517019a01fc3cc8511100e222c4308b7d02424b6c3d78781101a16b4c1297531052028c1f6895115362b248248a808147028c27e482994d61a4c0198ad687db261452983ed156a1c9c89e480d9186036c431805d2a2e0334195480b9116230c02e92db1341201e06688c300ba545c06d88631c2a21822e4cb2319b62c221f6ca8919b62a1214ecaa321962a6210aca8f1502589454240db819a01fc5be88c300ba22140938edd2a2e4b6c3cc87810a2220cc41a88371342036c1f0855b0b46167c2af8425158e0fdc68f8b6c81b75d4c41a8ee71066268441b808d156e13f44ae8829129e29546308bb71f3e2b1c5b68933084a2acc55e86c52182607a066c07f0f32230c02e92db01b620cca8b97530a221ec44428edd053a20d47738837011a13f44ae8a55134203344628214819b01fc3cc88c300ba4b6c06d88332a2e5d4c28887b1110a3b7414e88351dce20dc04684fd105231841b480cc85bb50f454b429d906a156c2d1855f10ae169c00e92b7001a5a6a06dc8c300fe01744428edd2a2e4b6c3d7851101b63cd414e40db9186017496d95171982218c18680db13420b745e040a3814617642ea8509097e1abc76f42dd85ba230c43085930b3e13f44038635013a18c42e495591aa2)) (q (ReplayFast.packedGroup 6 0x31c63eb8bbe98c714c49b74c61aab2333c3004c558a6e4f542b34c539aea1a0a115d07d045503c660c8de0813f20f4ae4857d0142027c0784a8b88a6115441e8a8a8c5318a49bc4c3d8c7e22ca27ac51909ea4efa60dc847187a31ba266c65f0cc213346e24047808e414a60bc4e1084d302667b87c5247111ce203872310464d2c6d681b1036606ac4a388eb11e213342a6847300da00525f6c7c51861189631283ad11252f3e217928490af01b442b4bcb9a822792139d77104e52f167db97749783167c9214bb98c364f2214cc73b05312ede2d68d36975b56c42b64bab8b262e8a5d2c59f17471d046044b9f8d525dd2527c60b1cae4a1a324c7db0c924b5a2b6c4390a6e26644e5856b1826025c527404d9a36388c2b3856d19ba01348e34b818c2a291c52a8f6d0c4e2c645fb8b8a96db163441b90a318e61d3c62f889e91bf182465d45f78b4e219a060c1ab018245fa2fac7511e0d117e00387990fa226dc2fb8f0d0bea117c5d7440d881a3d6428d40318a62170c2e088df01de00c42534b5b8e4630145e28fba96b301ac1594b49908e28c4640976111492d069b98b7b11e260ec90a8890963f5fa4b768b8a96330eb478c4b158c36477a573c61b26a92b3e08d854c8007311c001924485d70b2c03382ea8183208c41380c0955320e475687390fae321c5d486770c7218fc33a8ccf1e0e1abc300852b2a890ffe35e86c50d8606ac1ff4aa18d5e1ac471d47a18f42325a54ec58b290d2a1e07996f288c7118c2a340a38d22028a30bc31b0c2d29ae8019084901701ac405415182de054252fc00d16911e460f88e4885431a643c841458fc20512122c2a10489297631a91c48c671f3c649410d960a18ca046c007011903e63f08e1c801f03e400740f381e6003a07fc0ff001d01de03b800e80b7016c007405980b2003a029c053001d00fe01f800e8017002c086410980160422053c00b014d00260048108814b00240524561810a17cc210856094432c7c595860b1621286e97b8d08941b1d2470c411d824e047469949fb80be49124fcc8331db527de847803c93bf4c7405349d38be636723f4c8bf1066411c45787e90c7d26beb23954c92eb187c55b496fa5fa01f4182496d8a5e34c4423492f8f0212ec3b692f706ce0d941d189fe924714bc65148a58a5e3a1c42346e9882a486a040c12d1e26179c040826f125d1a06392945685af5594ac740e5810a17a42ad40ab810e0c9c2d3801f01ca394c6e7814b0dd21a040558b5905ae108c8da8d39060d1a063408a168dd3373c19385a71ca6052c3749585015520168e182ee8fff170c2e0811307b62dfa3edc8850bf63812382c83526d9027e04f91788d030c9c2cd9313141a1a04729470199d60b9a339c6731b8e574c2298d608ceb056c4ef4579880e1c9c4b744a5a9a6155c2ad95a9083a2d32228c08723a90f5e1eb8b2480e71d3c039859f119221a40398329064a02e21ebc96d16590dee41b858d18e508367a18de30c1210bca95420b958a25e45308abb152e04040b58b6f149627a433041019576225455b408b811604043ed87d90949040604587b900e61cf441a89231c5e017456287d92ab2040433a820b0e1e1144817420b800e082c304820d148230ec4478ac6841b21b443895f512ea3934b3c420b83c6082c38085db2cfa55b2105c103135d0406045873d106a218491587ff02020834382849882031cf4039808b106a21843ff8d771002556471789230e1e04044188701001e55b423d953a82031cf4039808b106a218402e80070ffe35dcaac8ac50f72248c304815b02aa04044cd8ce4820326842bc97f0811701cc91589230e7a20d471783d70116201401e84a50e161c240f1820b088e003c080837b0bba18d4716437b801e001c02e8ac5114a11d440d87812366452c7ba934506f629344738358914b003c9e6855c900b112c300820d0b93148c24c44a5894a00f2045c3d700e61cf4915830d124638bc02e800700760794045954728f620bc8bc88a5158a3ee415f880507721724157847b19a9229610f956b0bba3834ad343d78e7a01cc33a83d700760794881947a8ceb248c717873d000e026c31785dd1e410f5e039873d106a48ac186805d124638bc00380b9158a0f5c41786af22f212941df85c921de109c2f29329303117262ae805f1c1a2284bf89753148230ec5638abd0cea2a5c3c188a4894b45e4358882f00ba001c562892302021c04304815b0cf6095456343d7861a1c2c38481e304160f5c01c845708a35a7c62943d7800e00f4add8bfb08a2003c78b98430f024adcba9855d00be229454b40b9843e55ac2ee8e0d2b5101ce04e80b90652288405c809d094a01cc39e803b03ca51ec30086af1c62115a039c00707ae027439e80b913a600f44fb8b052ea620d402e80730d1e38c42e48a552f3a2572039c0071a863b64073807293ef0ca42d6922a93a7001c04e88350172194439e83d700ba2c1456389af0c1256ac7e445c9958e5d4c4d086750b923f2434995ed2f3a439a039cac713422aec0398a5319b62ada4d7c0390e0245e476f8b5a894b02e404e8835000e0f5c02e87b902de2c14aac84a50ca3166c0509282894b2b1cbf58a5319020ef44e94299894a334a05cc00707ae02744d782990e7a20d402e8c5f1ec259d405c83bc853326bc00383d700ba) (q (ReplayFast.packedGroup 6 0x3e9a0b2c0410e9a38fa039c833117e31ccba94055a486010603982f30b5a298403990fd061a1cd402e804100aa2ac444585930b3e25ec2d485ad117e20cc0038ab515662a5c0cf83151579010603980550082164c2d485ad117e1c14b23832b0d4a1cbc3eb8d3f1a4a0814b4f8d6e80e7164c55b80551562222c2c9859f12f616a42d688bf02ca01cc4cc89cb13fa0174b5986091066001c55a8ab31572298455f84390c4218742b5809503b629f4390801308de0fe47fc8dff0de5076e0f88dfb0e920b740cf407382ca164c02a8ab10082222c2cf897b0b5216b455a8ab314c22afc03981db158101ce0038ab9144601ccba987b51589076e3cb86a72cb618fc6944165957a164c2cf85a9000e2afc0b28c4715662ad4203959e82cb0174445897b000e272cb5986091a522b045598719156a022c5624055808222fc41983b3076a18fc5e3803c8083010402a40b7adc22a5a02bcc7d016e00ec01b81e71d3a015c1f4906c816f1a8c63e408b880e1e0cacf8c511f7501ce6238c8114460b346bd8379224901563f48ac100e6015455f40738116164c2cf85a90b5a22fc32d869900ba2ac4445897b1066001c0398165016e0c3442f819f958a298455c8ab514fa31347794165aea6241453e40b78dce20cc4af89612d66182445987b910c61c543a796c1150101ce02e8833000e02dc5598a6115722ad43908073188e567c2038efb10c502de558888b12f6001c1868ac506e22acc5308ab9156a1c8400980731016311c6408a232b3e21d416782cd0699022e2c98ab6808322fca02804080ab22fca0480418c7e411a010cabd158205445308fe5011600841868041065629f402a8abb02d601e455f81651566548c5638cbd016d059655d8013197a24744f280bd012602dc56380071572293c33088df156d02de52989fd041a441455b405594fa006c02a40738026067a02acbc1157e167c464830d14c221ac02a874d1566004c03981db197a24744fe8a53041a2b1c00389f918d618e455c8ab121be0d74049952b19ee4d7422c982b0aba2924b52840500be282c7818133016e0a840b241db83b60ad40ff8cbd127d01ce0098abf0cb62adc0398ac7000e2ae465e819f93fa2eb2039c4391c4a0eac672405597822afc2cf88c90d26402c7678ab7158e1eec012943b00aa27f450089f11412295c9a186c30ec607d47a19279034e0a3c11b40558f76378c7b7842f16422aca020c021061a022c0a88a6115822af47f281f10e9e0c9454b8041157623245e080730b3e38848058abf15723b3c3dd973314a62f92020c3810d2605ac9d08b6f148e292452689f312d2462c50588e70d8653240d58fa127520f544a989550512250c46683ff07b60dd402a402181162af4560869302a229847f280210e9e010455f80d91576082c2c685a3033e2ada105c8671d9e20b441b8ac7156e44145298c8105a22dbc54b40d99192167c434404182a221ac5e0820b225d00865308fa914fa4ebc0208021152d010655f8ac101b22acc00993af152e08a455b88370b1a219445e88c9158e2aeca58816b15620b4c168891d133227f452980bd017e527c6ec8de31a6201047224229957e2acc56086930872067c55d88c90b3e49ac5fc8ac705a208a20cfcab3157e2b040b58a4f157235444f640d98e9a548c2d18a25158e219c4348abf275e20b441b88c90f762a5c55b8abb01b23782045cabd0116067c53e87270e362acc5128abe833f022c38a8abd158211aca9185a3144a067c5638869157e23243dd81011c9911ae0458715157a05444358ab30e3244249678abf10ce2324105c0210b1a082a045cabd02a229847f2830d0d920c9454b808b15661c6455f8bc1157605ac436905b148e292c235891f13d202f433080930c1232ec080408b82a22af43648325152e3f94a9185a3158e2dbc5208c3b01163bac63b8ab72f8a182430f81012e7a2ae2045cfe5064a2a5c5b78a4d11ce290461d84610702298456088c910a22aec7d0808b220a3d0c55b86092bde1bea045c3ab075a07c45608abd10822afc395808b140a2ae490a88fd09422f8a364c32b14fa1c6c03c8abe82a33f942d38abd15821a4c6b88d6102a20c34194832714fa2a5c1c08b6f0362291c4f989690d92390417741518e9a4e5483a8abf02a21c6c53e4d618e9a548c5638d6111922aec6b48f4920ea20b40a88ab714fa4ebc54b82d12212294c8824d6986520c9c6b44d618b4e25344348c9914fa0c9c55f871b1ac135c655e8fe5156635c4194832714fa2a5c39393ae9ae32acc55e8ac10d263f949ca8abf0e3235d445e88c9158e2aec3dd83d1156e428c6b84d75957a2acc9ca8abf0e32169c7f2894d1ae302ac6b4ca7d1ac34ebc54b4d518f760f4269cc74d0a5616a44108869289a245269ac5370c42025c2b4445186461142698c3ad1ed51bb61c293f08923111424842958de20a543764d1fa65a21c24fcc8bd280a1e144fc4d07805614a4270918699ef54ac1f4880699d702bcab5409b8e9e0dec851809a99cb10e46f18e25140628041d68cd9933e295c3138b7299ab25a468d82e7104e369a09bc60b146228bc51c8c811a2e27a44388269130614dc2b48ebf0cc226142e18137009623c419c956e99a71e2c7a1927922fa378a660d49925a92d7e29b8b5e9933169c63b4c93918231ce787863f1159) (ReplayFast.packedGroup 6 0x526473843b1813a0ec4ab5859f1a0e109a69ecf8506ce05547214d1580ba2b122bccab9157a29f42bc8ab2972b1f445ca4cf99876366a67bc9b31415292696485a5010e29224b7d2c912dd33d60448b7c99cb35246374cd38e7e32fe2268599013d32ee4578e772cb63c1265bc7d31fd51b8637086e5105e1aac3548cf100fa0c22649c58b22352f1e1b48bc698fb43740e38f1298eb232435387972a6e205c29292af0eed31ae43688710b82170c13484c9022a4afa1fec087275a2c8400c832302e24b241fe80e098a31aac3548820989b1cdc6b9829f190d30cebd096f292fb25f455140f58496090c07f80f5096200ba60cc0371b7d303e4d684a697f71e0c6f797ea97e31b841f48bf097f322c445683b50fba29ea5fac83903712f960ff855f0846106c8d595a4837323046498f0f0fba06e25f1c20b0abd2f1e3a581c9060620bc6ad92c8975b082c3704b9f86c22e46007802e9643021c9e881c52a852bd6209855690131e5c15a46f3a16e2024728879f0dba4a7c37984d52d6a3c4c4bf48099012442a571c77910320d5c14d82c2950f09c47864a4988261572515d7852bad09e63538278887f44840ec8cdd09f610fa512c6ad23d9282e9278660940b090c1b249f7a9a6226a4f6c59d196d274e36e86df084606f40e389d3005d266667887ad2f75261ebe6858692ef1a44584496b8d4e2e424b2c3e90a252556210855e8ceb2fec33a437799020ddc43840b785be02dc84f42b58d5a0ad249fc02d0052181248fc4151fad24764558820922b534c92f919322f632ea474c37127e123861fb93ee91bf1c7c54a48bfa5ee0d9212ed4d30bd2097205ad1ab06060c24186805f016a211a3f7c83d1a79197635387ef0cb9226e4c385210ba5216e30891d889e710fc27984f90b811a5e34b82cd12a11f6e42d94fd0fb5216ea3e888090a3236c47a892b11aa0f6c2a2411b8bba3ce208cc119023602fa410c1af0ab9202e00686b5043d20163c48cd28fef09ec095802e8fdf06f40e3802f2f425a423c1c783111d1fa690687c70756238220fc6a70dbe107c36e478392ea2ae23a4d2a700764aba23dc47b01b9107e4ea841f082a087a2b7ce0307ee197c2b790728e571d1c63a4705a8aa2a1a379c6a7216e1e7c94f86dd255e107c20a803b254e087a351c71b0cdf06c418783811a424ebc3808a470f1e0b2c1648969100a46222f7c66f259116a61938f4885fb0bf40a9456d86d2054a28ec327013a30cc0438d15236901863c6878f11ea0e04030925111a9142e2ad8557010a2dd4a8244f1a50e000c4e5448f8d5a574a05ec16b063602f21f6c52907d911be21c896b12ce280414a856c88571c8465f8da287db17bc8c3421f8ef21df428584bc81af3df401e40d18e9a2324295846f01a200b427191d281a311bc06884f10b521d3446488690a56087c499868301ae05c40b98fed164200f41f4848f19e210aa10fc46f01a216a43a688c909e25ed4295805d0082490ca5c8cb9013a20ac4168af50c0a00a40b991d30d16087c3cb86212aae0e243f7421f8052474c21591b3043e00347ea803b1f3257cc5ea421f8c1213f432c80371efa555c1f687b9043d143e01684e523a511bea0f88c90a5616a43a6886909e246bc06b868b0a1a182434680d12f6a010492194b9197202747e59351105a4dfc27e8659001a00dc0ad815520da555c3dc87ef043e11bc3cd92ee843f268444d897681a313c42d4874d119221a4295821f0aba03448d7421f919232e4415874d20162f0427885a910d214ac0208413083a143c59080d101ae087caa1868b0a3a188601d80370cb11476aab8389097a4eec3f787f704da1df2287d19d0076143caab44f18a5623243a685a900362c8424d83e91a0e13c42158bc120162452278c8c90e9a16a45d188e91a9d11be29588c9091e2f54410446b812e02545b343ff807600dc2908d6687ab28ac8394379963230649b343758d5e1ac4bba42298452216c1d18cf52d990d362c988370ffa160c31d96a4862b1cbc7fe42e197ea129a15ac7cf0ef10a9e03e96f285431c7c5118df4851f189447e921522bd0a2670688a0846f08740e591710aba0c1420d92c8843b0c1c10e830a84535ce442d84b30f3617942ec86ff2705087641782e1259107fe789839503fd082e3558b9e83ff17ec7898c89039607fc184882f1d264b220ffcf13039617ec64485550dc6570c5cf41f58c163f8c93241e78d6220c20edc83b1cee22bc1d98f04837318fc4fb419f95c629520b2c1e30371015697f8152808320cc0208ba300aa010445f8e3f02ca411c15687dd0ff6087401e416580aa1f7c31f4073855a5c6202ac8bf106601cc02a40c3ad4a116202ac16500aa22fc419804110ca0c9471f8715054e2af453e805d158a030c55a8021157a22fc020805500ba2b140038ab7054e29840b28ab3106621941928a7d00261b2c71f871518e62ac432d90bd157e22b434884390c12384c2b38ea9059e0b344e589cf13e235146eb8dd508e2234427889b30a39030e55b8a611566001c2038e030116270c5608d45217a49fc55f40738c7222b202ac055157e010471f874f157a059445f883300822194186807300aa31cc195819f000e20cc45f8c731572010443285310a6e2adc31c8c0f1d0a437c0618cf90aba2ad20cfc69100ba2b14558895112ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e43b98837156e1ee40308abb10662b1c6f08a53190221ac41685cf10e20da41b2835c8173035c046806d004220cc5638061106e0404416882b0ef21ddc25984bb017200bc84a826f04e2090c06c830904a903665639775035e227a05cc06d011a008441580d70eee12ec3bc80b722122af43488833158e018441b8ab7021e17a406c8ab101721e343c788f101c605f46e980f101122a5cba9895d26ad03c62af855b0b4643ba071c5e900520934bd08fb90ba90366416882b13c2092c309976d1865035e05b808d00da00844198ac700c220dc08087811ef217a444d80b9156203f449740b990662b1c0308837020250b205bc06d011a008441587d3016e15d472a8c0d09721e6c2f485d90ba62d3407e8b8d0abe3f542d1800d256d02de036808d00421f4c2749109157a1a444198ac700c22aec41b8101156e20ac55c86cb016e3f643bb810f0f0221b4a0b8a411876260466d8bf70b860cec027813f208902de0308abb157220dc365806d011a00843e984e9157a20cc5638101156e20b4415849d096e12b42e0869b1306258c3c68a531496336c43883a32f620da45588b69196e2e7a046c83700c204040368833158e2adc884882b06de2acc0468ac10f2e02dc2ba87d315721b2c3bb937d093a4e9c4e540b7811a2b043cb953700da0dbc559874100c22aec41b8ab7221220cc563882d105641a405c80b7193e04e413c80890bd2474c427855a81732ae44e8937d0f7203c205bc06d011a2b04a9b841b0f2e38cc3a0883300c220b441580b704ba534c77289d5127a09ecb948ab0816f01b40468ac12a6e106c21187971c6620cc03088371056226c05b8ee513aa2ac43bc94ed2ce2070205bc82d0cba071c0de86130ba200bcbb696f2811b018455d8837156e01b41b78ab3221220cc563882d10561a643dd910507a2294c3908a7d193e547a030c06d10662b1c41b8ab7221220b42cf88c901b20184046836f19e21e5c4cc8ab30be62b0405c84390ab61a6455c86cb0256049430f94750d1a384c310852501ae5d4a046c06101b22324036859f106620dc41680211ef21e742f98c430ab60214095812528ea1a3449985250fea4adc5138659115600343108f7d049901864648837106a01841ea8d3880c3018406c8a97119201b441b8ab7221220cc563882b156610e405b86dd0dbe274c1fb84230836275453e8721011a2b043dd8f6f13fa280c1bb899f156235b441586dd0846106c04686df1192167c4198837106a20b403f80e3293235642ad95c7024a0e22071c833105a09ec51a408d906e20d4415821f0ef20234a768a2b127a297205bcab300c22324036882b004202dc0718ce306ae00ba071d109157a1c640368021106e2adc21c80d9152e20cc56387b929da337c4fe8a0106ee295c08d8ab0816f167c4198837105a20ac01580290be6310c2ad842721de04ac08f8125001a1bfc5ae949506c20e240ad868680c3036454b865b00da20dc55b910910662b1c41587150e9e1d043a68ceb14fa2af40108ab315721b2c30f8061200e2ac40718b692f7602da071c83501c653b205bc82b2b422da4a4c950c80c3187c21c869114fa06c405b8a61002611bc21580a31c26472493d840507f60b2c4f7806125290366036859f10662b1c41b8ab7221220ac6a98139157a00843488f7901b21c543a68ceb15662ae4365861f26fa3aac4e587b913063f6424e85c081b301b42cf8d53105604e40108f79157a23245ec8a610cb620cc5638837156e442441a80d9064a34e41f686c914fa2acc01787e908720d5c3dc94ed19be04cc5018a0119b104e63a08cf1192d01b641b8833158e20d404e823f15662adc55c8ab509fa44241318a9702722af40368abb0f07513c0f9406d956a027455c88c907aa29840368d7f0f0234e21eac16f01a104e611f8ab30e9a20dc41a809d156a13f44159361106e2adc4198ac71572187c884882b256a3d0c3dc8ac12a6e1e5c1fb87771c06127409c4263847e2acc3a6883710662b1c41a809d156e2ae430f8ab5105a20aca158ab104c62af474a8c9f1a2603445308abb179638a2131d1090d2220dc4198ac7106a027411f8ab3156a2ae427e8ab703e6294ca27826315760c9406841f39a3a187c95a88931e862fdc31288dd135a07cc68c907307aa272c201c401147d07ce348861f0dd610ec0f984a70d3617043c78963149660ea11fc837156e20cc5638835013a2ae430f8ab509fa442421c8e112e7e08fc1ea89cb1a36100c640898314aa170c089861f10e221b47a1946e847f10e468c411b956e1e0c6f0811b1575070653e8837156e442443587b910662b1c41a836f15661c840e08abb020237841e88a551046346c7a341c1905a20ac2cf950d0ab6432421188a100a62d3411f81c11fbe5d0a1c4c3890cb21a1a071c5ad003e232441b805d00821ee4415803900fe05c46b380e310aa21a434586870fea023444c8e330dba2754957877c811b1774046489980822b1c55e8837156e2acc3dc8abf1b96280452b878290d320fc2d6801f02e22b1c41686090c6a056c0ac815501ba22844d0889914aa25a47118ab71566382c7cf8dcb1579038e0b888c90b5a038c6b088689acf05c446485ad064e5ed40718d618ff605643454d5b93e6368a6a8cfe51cb1353e5a988e89a932074aaf82c2991b5264646949a9a0f) (ReplayFast.packedGroup 6 0x32044388a5506660ce4bd490272ddd008e55d8ac70a86019c04e8ab90c1e50ac0478abb00ce2b1c2a1809d1572183c29884611562032c5238a41149630ec4c089e9111e224c5fb8abd0b82170c55f84f7027e1a445b2895d124e013c0778023022203364998662819721c406680ca80130c9c00440cd80c20e042d48a968197150c033809d15722aec563887106d2023c099860f133e0c9454b889321d60b4c1d1893106c2090c12f92a0811f032c55d808f00ce1d345638543013a2ae430780d7133e2a5c06683251f92223c44997c505a61ee41d195370f2e1a9c13c8f251fd20924161432594a629644f480d98cc205ac00140cd8a861d34563809d1572183c1928a5901b20332192c0611f923a34be240d78e9a2b1c2a1809d1572183c03085af134e2adc06c80d681972aec04780670e9a2b1c2a1809d1572183c06583252ca20cdc06bc0d72f890cdea8f8a52864b032c715830d10d62aec563854300ce027455c860f011e01841958a6111f238a416989e318760a6668497c48197023c03380cb2d2e2aec047806701963ea45638543013a2ae4307886b14c223e40b58e291c9627941b48c8102a604ca065c74d2ca22afc55e8a970d4629f2033c73b011e2b1c2a1806100ce1a9408680cb02022adc12a852f1a8237bc9b089cb1572223c7a687a281971a9439d80610e56113419b898d0e1e1fcc37e40678e76023c2a1806701960a62033c73b08c204043738ac70a8601840868ab7157a09542978def1572100c3d1842f1d8e3f94099869b152e35fc5238067230a40aa047c08f00c246644cf408f8a86023c04e810d152d023e54b8abb158e2ae4030808f0ea6150c0868c450b2e2afc2988abd0f062ada047cabb158e150c03094eb133e023c55c860f14c22a5c0b58325178e392a047c09d011e2a5a4cfc2df2d2d1d8e003885715710496092817a8463281c4a887630eca0b34251849f04622dfa4cdc8c91971100e4e58d1b188e295470184030a91036652a80d914b1266607f836092ef1024701493d94a6260c52a89c10a92044c2e149378c4a2fdc5b24933998e3d02055c74d01550e6e151839a852301043eb90a50a420a42326c8bd0e6a1f5c63b893317ba1e14326857118c124ce45e8c86925f001c1d9824925721dec26b8602925b00dc1da867a87d71aa41f586dc85ab0b549b248ff93360184352872f1bbd22863ce8278913f01845fc422195ca0884592444f889e3cb21a3c34710891fb62fc8f130bce541ca7a87ec913710846288e7e901717e478985e70482202a44cc7510a4e126a44bc3a9263d222604281291f19114600c83231cd611422e4c44b0b9121a61c1938d1f21215639b87d7189a555a429c85318790026169830506064e1c5f38c1904be047c00481092c79213e1c0861519aa2e0206cc9c11a36036241bc74f0fb11bfe97386ff1de120d6464859f00c220ce3a788608fb3018419485f68fa7275447f47a187021e4e0b58e4a8edf0a7c62d475b84d619d49454521807600dc2904719825a0e5c182417182e2512406e431b925a3abc61287370fb22912170caeb1b9902fe3d78888817b05ac18d80bd2aa202fa131c3db098e0b8413146ff912e1f9a364c99312011a1e2108497093614049a894868cbb1d6c3f34659ac962c2a148c8bd17ba0a4428195568c270b4c5f592ff25410aee15d84a68be7479c32a45d18e9617ec6448c7c8b6b02242bacb7d110d086632582188adf00ec3ee8c00856300b4158451d8392484227ec6a70f41079e16a81e689d30c8cac4446f910e0a047894465a8925bca215d70f0f25107e3578a10881f17e43d7841d30410876043832303920872202d1d3216624dc29641fd884607f21fdc06117490fb65308ab31b7a29f21ead2850fae10bc06243c791a61b8a1c4c74321b90dfe1e38aae86df0214098415982b2362a19dcb231c5229ba19ac16b063e32c44254263898e103a11fc6a90d5658f20fec7ab0dc9070697f8a0e837b1c540fe93f682fb57143b7952a8273538c99b41339fca21b208dc78b0f1223c2078cb29161e5aa430580071639038eb96858081b327a42b740d78f2e107a05cc027181d02de1bf91da811b3d7457d406d92ee2c2a030cd15106e2adc8848833158e20ac0368061157604040468abd00421a4405b80b915721b2c06b849d255e17044ec898312c6346c4ae8a5314964a1c66d8de110e22acc19a87b90b462ac45b48c4308c9035e0308abb01722ae441b86cb016e44240468abd0d2201b40108833158e040455b882b01ae2ac406c8243049200f409980e31fb200bc3dc84c31bc2308c52a8a5312ba32044c1886d0b861e3c02781152ae1038e036808d0042035c55880d90496090c41680e310e20da41c08a9701124a82071c061157602e455c88370d9620cc563806d156e44244168a471482346c61d8981250e483c559812f0256168c2ad40d9905a20ac3be877f1ef22e842da94ec81af01844198ac7106e0404a1540b9816e0234036802110662b1c0308abb10d620dc55b882b01ae02e43dc8de114a6320406c889b0efa534c438824306b90366036808d01720084a76882d0ee60364b3880e3307a2ac2071c08d017220dc55b8abd0f7244240308abb10662b1c6f08a551c46372c5598a5913d2294c0808835105a0ddc54b851d1e750366036808d0042)) (q (ReplayFast.packedGroup 6 0x32c5588ab30a622af45308a7d157e1a5c87f8d7a82a7015c004806111922edc4e28fe500aa3f940e880610012015c4648bb705e607cc520815283e727042a1809d157214c40658ab115662af434b878f1af629820a9c057001201844648bb7138a21ac438836902a60d720e8c057001201844648bb7138a291c438813306d2054c984419580ae002417980410a86027455c806111922edc4e280cb158e04340ca81d114aa2fdc5fd87c7162d052e033813f00ae002417988c900c2150c04e8ab90a622edc4e280cb0186022c086878101ad04fe02b800905e60104464806110c2150c04e8bb7158e1ee43fd80c317f6065452a40c3818618ec345814b171d030e01e8637120d019e02b8009119201841798543013a2ae45db8041158e00dc03387b929da04cc5208c3b111e4ad43048ab70b26317c3fd890680cf00dc01d805700120bcc03088c9176e032c09f859300ce18243fe80c30b01019e004804100ae2b1c030806723ea3f22033c543013a2ae4298805700c2294c4c185c323ea019c558413f827e07b606580610012015c4648bb70a860bcc04e80410c420a0c01b8ab9138a04340e881db0a2a241a0e8c0090082015c17980cb119201844e284250a86027455c8ac7032a291c52a887117f609a455e878d03a2101cacf89c31a8a11b49b9862509f62e2a0edc0090082015c17980cb119201844e284250a86027455c8ac710be06545238a5510e20da455e853103a20d0c3488abe83a314c457481f315c1065655c85310196271a09fc54300ae0024179809d157214c403088c9176e2714065808b021a1e041128818821b14c42a1886d1afe291c4f989c10a8e2af45ce84010812101c031806b15024a54574408b884a3f945598abd13ea022c59c40d78ef2510c40e40578012018446480572446164c06b40578012232454b80570196150c2d68cd1129a02742128abf157a2ae43488531070221c45598a47080e3702047c0611019015e00480611756043455c85310196150c0048041158e04fc02b8ab70c3e5acc4e58d1b1902260c52a808e827f002403084df01ad043600480cb0a860274086872f00c2317c02bc6a50e5e018402b410d8012150c6f78ab1013a032c0208ac71192332409f87b9021a39e209fc6a50e5e0184ac08d25040a2fc2086ca5306ee2a5a06bca9714c234845238c9d156d032e00480611335010e0f581ed11860aac7f540098196010c0048061117a241406b97dd0e9a3bac00d813f05a6227c787810d1efa056c97f838b115e34f429391d30fa2093c271800d1f96125209fc0cb001222f406b8eeb02020b7c0218abb156204fc69487d1117a01845d4848314f504fe5608abf03a22ada086c061117a3c3c44f874d14f6390c291955681af002445e80cb0a86018406b810d27ae1d049f0410d808600240658905000e043406b81010012032c45e8043000e150c0308d290fa222bc0ad8a7b0a1204fc3c0879d1ef21e6c0ca8fb71faa184c02f8d951a4d065635a86b300fa184cb23413f9a52140c2848061117a1f4445789050ef6614c1368d48821b3b9c7f2857881af00240658905117a285c7d489f91562001c55c8abb108221ac530835d02d6553c2888e4a81972a5c0658009032a035c065800927b2454a06bc0d70196010c0048007157214c409f810d032b27e477c413f917a001c55c80610d1e3b9c69487d10c123c140ed8cbb115e0a9486a87810efe21d424e914e821b00240038ab90a6246fa06bc0cb008600240038ab90a622a9c55288bd13f23bacba985b281972adc0658043157d032e06b80cb020200240038ab9021a045621c8c54821b0024bee8ab281af032c05680430012001c55c8abb154e13c4bee8a9a81972a5c53087630011010e00480071572010c03c8a9710ae2982021c009117a191c69780090e6a3b3c2cd8290804714c45238a41149627044c089e90a92170c714906f008601c2004c54300122ae46f78ab1013a2b1c0868ee504aa5fc486a83a90202291c5209399214625a44b882dd14d62a5a004c02314b227a452a89c114a614c40048abb0a8e1d045638c8110da183c29889830b82132443882690b8604543c086b907ee23c46358c910dba24945fe81950d52257401f833901de4d54001402395762b1c30785310012032c011854707ee54dcbe240239576008c00480cb158e183c298854300c21cbc352888f0f723494385842f17e2063c06b87811cf60c5206bcac70c1e2fdc44788930a6221b434d89cd148e290427b89810b8604fc06b8b648223010c08980ee81af1ee43738ac70c1e14c42a1806115662adc46c8547285200fc1fc810d0ebe23448c18a9681972b1c3078531137a27044c08a47011f21b443882690b8604542e084c91126223c5fb813f09ee2e2a004c02315662af455d8ac70046032c55c808f149627a45208971148e27042a18def13422ac400484071b725fac90285470a9a209c29a837106b5032e0048ac70c1e2af45598bb5188e27044f28a47116e1982004ca531902023c0048ab8811f150c438809d1bde043486a40098a862b1c5298c8102661d5c438886d04d2260c52a89c10a62183c2e085c30992045495f8bb5070250ac54d8ab1021a150c5638a531902183c2de887106d229644f48a5513822ed457483811c52513c54d8a6515c2428c004406794a6) (ReplayFast.packedGroup 6 0x2afc0338abb10ca0c34445807f909e3b9455b8ab1222201fc55c80af05762e0c410407f8e2a01fa063cc990149019e05285a700c234dc54b88610e6a019a052cab50012345204ec0610b4e218402e8ac5018e232404e8abd030a0aba04ec327152e0e044388a41187632040038ac70b4e03941948a7d19e20a245598ee51562027447f8ac1157e5f1439080a50201031e02e8ac500122ad441b8a7d0b4e2ae403085f710c23b3c186832711922b1c54b86fb28da291c52089691876260408980c703622af2063c1a5034601745628e3315825f14352905717e61e040878381285a308c3e080c682270e04380928f05de209c16485c30b82308c08984f7018d0abe559805d158a002455a85a700c217dc1938a97070221844648ecf158e0c3441b8a7d03621c9c15c878f0f1a0abc55c86fb28da1c045238a41104e0b241658969231226043ff82ee855f01745628009156a169c7678ac700c217dc1868327152e0e044308ab3106e29f439381b105721e343c787810d7200844648abb055e2afc4278ee5156e2ac4328911129da0aec5c1891c8577092412195c527cd0abe661839b05690aae0049523156906160048ab500c2168c0c28a7d157a348c1868327152e51b41c081b1148e1c044f98969058a0544177805f0556217455f42ab836238e46d142a98d5a47d2148c8230d1e32044c193708513169444d425d8e5a19d212ad8532db108961da83b3007a1f743cc825517921424112877a84ab1e644158779044b0d2c441420d924e04420f9c83b0f0a3c420f6c0070f321f4433b8cbb007a1acc6c196bc83d711346c241db8e5a415c3eb883909e90746436887126e609a426792be832b08fcac8406780ce34520bec74308421674295816f0936071c00d416f8b3a526486d41539b6e0c645188a391f223e2c640933d13d20e1c3e187c116f637da0a5c083047e2fca09fc49f0b81043651c89e9145e30ec58a41058e2e4d3c91e849281ff05a472540c79a4229044c08893075a2fdc1c089371202249c84185c30222031a061c2890ab6030c2ae40c7a43e0b2c077408b958e019c16f800900c22ad406380d10c1204042be80510dfe0fa4270842701161bea068c0670195031e03380c70202032e6908fc31495031e4358067158e0e0416f8b6d01962b1c43580610ea62db41a492f7018e0e8caf983bb01a21294af786090fe21e047f281c721b9034601e86550b0252848bd855b0aba305450740cb86924bdc0308a0d2222031cb4295f3077600f4a7682bf0492032c3a9806129964694113881b08fe121cb04855c81975ca450785f32f9a1602063c2890ab6157448a80c389c2180c0918bba814b27f4529820c813b01843a08dea8117106c3a787d9003a2b1c0308b6d0dfe1f9c97b8a1b04ba534c8bd89150da60b040be82a9044d019e55f8067014a0b7c2cf808f01862ae404e808b01a210940208ac700ff0e0455e8a7d156606c403f8d208187167c03088c910c233ac9c88f78814b019c2cf8061014a232441940a5814a0104563808b1fca2dbc5208c3b148e388c4f9806701a210940618e35151e083410a40c396620834b1340a581163f945b78a47165e0274546918d01a2109204ec0670b3e0b7c0b7808e81170fec033407f861e1a445238a4113e625a47118c3b0d2a0b9c60486250ddd019e0048ab480af187c3488c031a2e26048e4920d2fee4d9c2e0843b0575015606381048013015c2a1800900822b1c03082f3013a2ae4298805517461d042c9806726c22fec3dc8c752f8a187cb258b1680cf015c00488c900aa1d0403088630a86032c7348ba3176e27141798041105e1a9c3548067011601fc05280c314525bca061c25f001e33c40a984372d95029601e83bf19fe2f540078cf11f2d01fe01b807f2aae14a4ae692ff1b7e03fc370826f0af5022e004804100ae0bcc03080551746164c2a1809d15720744563406780aa1a9c41780090082015c17980611746164c46487410a86032c734809d15722edc56380932b7202a401b81570cf62ac44d08c350cb25fe202ac0610012015c4648bb705e6032c02a80670b26030c04580a5007218ec9a987fc8187160c2c0863726a5022e02b800905e6010446480670b260154417854300c22edc065886b158e45ec086808b007600dc9a994a12d4a15f418486b70c120da44388a41187633e4449824928f1022e2c988c901861494045410d9192164c0308bb722f60bcc4e281eb10ca317c417809d00820bec9c381cf06ca00a413a893f0772461c3fd8525055e022e9a9803d069a5152033c0cb00c2002402b88c9176e150c179809d15722714435810d0f02019c430819503da145409f881d058600a449f918680cf0024065805705e6232403089c5176e150c04e8ab9021a1e0402a853101161acc0a581db00761f540a98819097a47ea02ac06700aa052e004804100ae0bcc2c98543013a2ae4298806111922edc4e280cb158e022c086878103b6054c0a581d1956225d4a154153805a23ca0a5c2d300c227142a18ac725fe36fc9c382432d960b0c02f8819248a1ee44de8c3b17f5015606580570012232403089c505e610945db814b0a2a14a40ca81d113e6054c0f980551dce2af46d58ab283e700242a1805705e6027455c88c9029614a40308515032a07444f9815310da29044e08bb7138a))) (q (q (ReplayFast.packedGroup 6 0x2d7a033c589156e167455984390dce29840048ac300420c7c00386cb157259844728a31146e28bc04b8c811402345c34e96b3182618240208abd28da008453e87d11182344445640418d22337414a930c8043002456181f100422af435387d10f2e1de473f839b15661ca402e8abf00ce20ec55b8439008229842dc80131182382451b8d4508e21454ad1404180ce20ec55b8021157a1f440f886a70f2e1de41cd805d157e00245618e7f15661ca40038ab90b422aec020928680cf008455e87d103e21a9c3cb87790736017455f8009158639fc5598729000e019c55b86cb00f204046d3804192c228e40204079918222b433695a280cf00245618021157a1a9c3cb8e7f15661ca40269247158a5e9498580619b6a2a5a02ec8390a31014635688390eb5013e639835c8043002456181f10042158c2c7858b0b1229847f38ab31576004c7048a311472320449089e9009a2b1443688712b661e3c3c681191712245c05e404d90761f4445c87db27fe07b4457402183e2001c55c800915862adc365802108c216942ce8a611fce2aec080916b146228bc4b38d1724ca376c04a804d2af622e43ed8a97143e2ac2026ca311306320455d8ac510da17043c683e5026d008600386cb156e1f440048ac30e4a07c455c802114c2168455d8101008228bc68b92851e8e10bc35692a307362e543bf8779158a12743c0869a8083002433c8ac280432acc55b800915861c940038ab9015a38242dc8a37145e196c4608d451402345c69a80210c1218741358abf0d2210e414a8b728043230400386cb156e3d1c2b3883925162fd4135842f02b62ea4516400980ce298403f8a7d00122afc0528051157a1a4438d804d158e001c0208ab91576017456280610b1a168c55b81010d962acc21c92870146004c70989cb139e076401089f1130635143ab8dd70b82170c6ea9101094e013c8124061809a2b1c0038ab900822aec02e8ac500a2002455f807f014a019c5308061055605ac55988bd0042293c91188651a522adc17e860906ba392a026cd1500c201340048abf00a221ac4648cb9156602942cf8865061a008455e888b00fe29f438d869100ce2984047802500f21acc8fa8ab1134250acbfc835d1282347c3e28a47149a04ec4f988e71bae185a03cc04d0012014403380a50b3e023c03088c919720ec455c80790c12187c403959880f301fc53e8009157e014455e87e9009a019c052859f011e01844648cb91566219432d80210e361a445308ebb28562ac417e8ab70d9610e41bc91c9132e2dca026c051014a002455f8021157a01fc53e871b00ce29840308abb009a2acc2d1874d10ce3ea419580250fd205ac8268ab105fa2adc08086910cc2392c4f389e513c60e147118c8118765fdc9098b191715013655d8051014a002455f8021157a01fc53e806714c20184230804d156e16347d4904d156201e43048f450df501e60338a6102d601fc004805101a2392c2b68a96809b004c38d8691087222541e891c91d761f1c4f789e3132e43fc6ea804d22522b9c47e4051814a002455f807f14fa019c5308079158e022c559872100a22adc21c809b157604048e48997221e0fdca9b8ca11581026e1fd80a480a31d04052806700fe018463d832b014a0024033807f00f2022c028865d0fce362c04986ff260a108c0308c7b061a2b1c55f8a610136072c8b683092d9609e41b489a1158237940b58c5f1575026e033807f0012029403c808b158e2984a4c94d315761bec0b583ed220e1982028c06118f61634028855d05fe2eb2045c01b00c21d1c4f585a308421a1c24b832b088a5654105911a80f3029403c9523156501e602e8ac500822aec0038ab90d7202942a18009157e01fc53e806714c2004c3908741117a402c55b86cb020210e494389cb139e260c6a285c12202443c131872108724a1c4e58c810d323aa43ac886c801301fc033806100ba1cd45628009156a2f0403c832b18f6040402e8067152e2b140048ab51782032a03fc06714c201fc0458abb0136040402e8b05158a1e8454b409b80fe026c3268ac68137222c0458abb00fe1cf40338a6100ba2c145628a9700120e040b58ab50b1a2db404d86a50ce61bec725409b80ba2b140048ab5011601fc04d8a250041022e03f8d1500122f0455a407f814a01fc41a8aba80ff0294033805d158a01fc2c6809d152e4eac045409d80fe0dec052407f80ce29840b5807f00ba2b1432d80a500c2040455b866113ce279468d8c812d6632bca36407f80ba2b1432d80a500ce018403f81010b1a02740458ea119d90276052865b00fe04042c693aa80ff01fc55b80a500ce29840b5805d158a392c1c0837b152d01fe0338a6102d6017456280a5157e158c3658e4b0cc2001c1ae838113c62b1c54b8c3b234e086ca69822880cf01fc0338a9680ff027405280ab0e9e0272033c09d0e9e02743a0941314fa0b7c04e871500ce02942d38061157a01740d88ac5275e1e043c7878d12f222f446487350e9a2b1c55d8abf00fe2aca04ec0a50b4e018404e886680cf02942d3806110c2438c68a80a50b4e01844308741018e2afc05285a700c234dc54b859114fa2af40a88067158e001c5f08d2915722ac430481f3022a2ada033cabd014a169c03088610e2a34dc54b859114fa4ebc3c6878f0f02031c23081510362) (ReplayFast.packedGroup 6 0x162c2ad42ef8cbe159c27684cc85bb1ee415dc7970d4e1de473f87772896568a15cc6b5276504668d682cb02310abe38b86910626537c08281b3059622349a588d107b2337a155c8690cc25ff4141d38b10d909661d492c50796249c5c4825921f109e610586d32e39099e0ff842317c5098e41792c905ee106212ed1c11d1108c6043969284531ac42b24225910e0da463c421f8d4a20e4756825d031d086e3548e9283f31f6c43c81f8840f221c0fccd0104863c4a0f6c8af17ae2e9a0d8c7d111721e645cb8225115e541c1c9882b17ae3f620d2d44b1035067635a86b30eea1424283898717cd06662fd87ec831f22e46434185a4ba2d020b0d2ff08461b8c180855e82a70c2418281c92f6501e657a807882a314ac4608854826b2bd4bbb411f8a1606ba08cc53b130904564c8821e81eb092412180f5007a12b4a408b9082271e345c440f399165dda072c69118122c7a068c5a508a24392065c1c9032a1b52063d40723a502f645c87a9172e4b6c270950681570c8c3a58478814b0dac163831314aa294c52d8969196625cc4738dbb05d2211419f9079079e48fc1e681f9022e0a1409a8958813b211c5178ca316922e2a04dc44d0b0d013e39886a519ce1e5c05284211cfa1cc435294870b4a168c6b781a319ce1e043d48cf10156013c416809b017a0d8404e8ac4817b048c08f8954813b2b0c603809c81371cc43528ce70f52013c41c882d19e240e4052809b084239f4a4385a52aea2a747e98d6f0f020e8c06389552eda111c50880bd18c213040ad8266817b593ca4080bc818f17a47f98ac510da290461d8893158d013e39886a519ce029467894870b46108473e87a92072026c2d29575153a3f4c6b7878125a6032c063844b088e11f432189df2eda03cc4fb89550252013c3eb864f158605746038847074633ba027c5190406207c02788ca8197029439884211ade1a9467380c50db21fd410340c7aab2542a055c12b25ca2552052c7310d4a521c2d285a32aea2a742108d6f19ce1e0423087a9207233c43cb80ab038606440c781931aba029405ec0bd0abe4b948cb40bd9c1a1fdc1b240af8c123fcca698266814b3b94b8897b7014902ae39886a519ce33c4a4385a50b46108483685ef0112157c97296a2814b2b6456e8a9915b62b5c5668a6302a62b4204ece5915564a3c56c409b8d562daa03fc7cf103501e62ab855b083a5df2027c04f0b4a167403c4067999a2982027c00715720084560888b00122b0c55980670cb616842c48a61156e1b2c460804f0f72026c4b88d171a6a01fc052809d05061efc31f8e67157d027668b90bf180600d450e87cd0e3a10e404e86f0814b2adc00386cb217e1ee434788250d261a8434f86990ec22af455f872d10722fd43848ab1085e15ac235829706ba0cfa03fc5f100fe2c6c4a88693157902764a88187261a38246178b72809f019c2d0804f013728bc04bc0090d99013e00380670b121b2c55b8ab31572008456080091586300c4b88981012e2afc41c8bf51562013c7568199269a01fc30483a306d21342027c009158600845608ab300ce162455b8c03012e2afc2d08a61063e013a04bc71d1edd013e56288c100122b0c41c87d7190e2fd402788ad02b60edc7c8866d1f39023e4c282cf0461022ea04863e80cf002403385b914c22aec55980210116023c5624095ab664f8a047c00715720024561883b14c22b0418f922902d633346da8a31146e28e451d86090c1a184454b8c81140224844f488e7128221b443881331d6221a45588789070a4c2c31691f5171203ec3478b65157e1c7414a408b9076002456188b92af607cc54b8ab11b6e28ec4739037074622c45de8f0480cf0084560858f0202001c3658ab715762acc55c8009158601345188a2f1902345c9428f47085e20e40338a7d0e721f5c0628709157a1a3c391808a80cf2acc0048ac3146232043948067157a1a4c045cecd09162b1403fd57b117253fcba940679072001c55c8a2f1a2e0f52028ca3113063204436875d026d01365598009158601343c88a7c809b00245618067156500860048ac3004229f402685a10b4a163c55d8ab3020201444b08a3900cf30146ab8abd043a2a5a028c00715721b2c55b92851e8e10bc41c87391d8d01360108a7d00122b0c53080511576019c55f807f156616e4045882f0d4e1acc55e8c05146228e451d8cb3190227a4473804d158a21b443887810f1e0da404786091e0a198432f91290506058428b88fc811f1f4441d8009158622d41d1831f28da05ac7588bc52e8249dc1e9408b94fa022c0478abc80b3491c41d88b50ef20d543bc877724d20674990841b00b2161a047c83b000e1f443a289110f2e106c4e88a1b0c9626ba045c00915861c746028a31190220ec0048ac3009a2b14bd2946d23ea0d7203fc05100f329842c58101157600246668ac280cf014455d8a61004229f40038ab900122b0c41c87e10d5a019c665873f156e1c24385842f088e078c9428961147236dc54b92c90285019e356805114c2008453e80090b725dc441c800915861ce445c8d4325a60c7c562803d108e31c41f14051804229f40048ac30b3a2acc033871d00a1019e0108a7d00ce014655f873911820142033ca6100122b0c2c4831f156e001c55c8067158a545445d867f0f3e1924ba98abd0d22)) (q (ReplayFast.packedGroup 6 0x35320d8c34d1a8600f20bacf0511463d6a09dc799172e22e44db813b0f3206c43e88007025e0e6413b827104aa52ac3598d8329ad04ee3cc88b903621f44686888325ae46ac0f684d7291d047641c8272822b1c8c9b740f586b65632067d1370cbd03263c681368187260c2e18c81052221c419c898481670a543e5404181662b141f18059118201046438abf157a1c5c6a587d100820e041d040b39182117a020c04101662fd455f40b380821f444609647157e01de00386ad04d6056c31f8ccf054a4a8c72e83ef09b101060048ac300b2490403b8bd115621f4402c88c1074601dc5e8845f008221fc373852b158a0d749f88d4f012e02a63a880190b564c42020c87f000e2ae40598009008202b455e8ac306ba1b2c5588ab3156e1a4483e8849246210e45af8a3b01522394776813b059e239c30e8287139102ce0048007157201040569759158a2af456186cb0d2241f45a98843091628c4162800316422ad2020c041012f0024a938ac2808300240618ab7157a2b0c1ae8ab114c22acc04b869120fa48c421c8a37145e02a45af88e5027602cc7768d4514021a5c30e82cf008237547fc40c3801214dc5878b11159a41f4a9388e8815328bc5598d171b4e2ada03bc0090fa2230443f8059007218f429290df115a20b403b86830d1202a406181750b6e51c4015855f293643bc4b240c38fa2230431e88ad105a20ac86f81730192033c7ed8f791fb20ec425b96f2815300e42d580a902ea5d14a38811d2de612dc221851280ef1f44460863d21be22b44158b69105a4b7c292803910fe0164a4c80c3025a04a4091812f0d1634cc07a87770a261e0403b8d6308860ca203bc009025e04b42db80772d265a3203bc00900ee41f437397592e4221245188c811a422b1207ac0090a4a18f446090df25be1f44456882b16d252640618123105a04bc1b28d33025a21fc01d803900b2001c55c84b70eda5bcc40e881701ae02a438a8751042e4f3c0568ac300125d644248a31188e2ad4001893881871f44003860509ae3f6203bc009161e2bb457f94211665016602c88c10d4e1f443cb877707aa001cad18525255e01dc97d803d076a50ba03bc00900b223043e8879707aa568c29286a70eee001c29484bd10fe12741c088b3187a1824336823d07f60d0c38a87451586222c4bd800715722d4c42493a7146101661f683d504921f443cb86a70eee01641da803d096e13fcad1889d2a1d016600483ed01860f543e8879705721a9c3bb80f500b201dc48886e30e861d1400f81df19520bec97f838d0602135c8ea82f70b6101de1f680c303620f543e8879705721a9c3bb80f507c601640038ab9190a4abc26a92f7022a1424aa6893b06c201dc1b496f3169e211c0498a31145e320468b887103a30e1c59540c387da06c41f180590d4e1f443cb8777093a1ae40038ab911161d5c061897b245228c46238c8113061704510901103a2151a061c00906aa20b41ea87d10f2e0fb415c86a70eee03d40d88059000e39fc15d85b9113a0cdc1b080c309aa4bfa1aac0090fa21e5c1f686a716d201641aa8e7f0b720d0c50d43558fa20fb41ea8403116a0d54684413182620452201c007111601644bd83e30d4e1f443cb8777093a2ae430485090b824abc4ec8d4712210fee3cb86a707f50fb635387d10f2e1ddc1ea800707da1d0c1fdc6df0e9224421f6c6a70fa21e5c3bb83d5289621cc38a87d10d4e1e5c3bb805928960f8c24e83d52b4622e41f680071572210c5188c811306170429b86f887db001c55c8a21108628c464083d9acaa250480d405987c61a9c3e887970eee12741ea8007107632ec45c805907da512c1ec83fb00760a9412292af116a206c30487150806163c19b4403800e2ae44218a311902260c55885c10a62250458043fb8fa21e5c1ea86a70eee0f6441d80071e0a22d41fd92af285d0fee41d87d1116a1e5c1ea86a70eee591c1ecc83b177e0ae4124803d1e0a0f6202cc7d10d4e20ec1ea83fb116a01641aa924680b320ec3e883fb116a4bec3cb86a70eee0f5495386df0dc640343a180592d690fee3cb87d10d4e20ec65d88b907c61ddc1ea80070c123c143258249048a4abc1fd874312210feea25881b0e2a210c5188c8123422b14519965487f30744acf43ed8e86001c1f684d309fe0fac25e43ed8b32206c14d826d0586006424c849b08924aba1f2c009000e2ae4587853701e217021f1c00915850f6625b85072e5a161a1eac79712d50f460038ab9108e28bc68b8fff1b6a2a7a1e5c0071572456c58043bba5ee26621d8c77901ea1dda1cfc0772de50e1e9328b108703230442981b886f7333453b43798a8e152403591c086ef0e2c11d8be686b75614270823127a2562c97f94b486232ac46f88311180e211a188c009165229d45558b470622553a0acd2c91e6611140ac8c10832306441cf434d8d5a0924946876b1cb90d2e1ed84c71b3d0d2697b87712a1d0d0e3bb8b5d0962310c01743378aae3c2427284d70eed0cae25e92af09ae157a194c0a92de5084697f8210864f188c49b416382c60eb41e7432584160bf218cca2f187626846378ac680f33c4c03c411f823e156a18ad0e91b7d0c3e18991f285030b0414040bd9cca02f43a283691e6d0bf62af8be508461b6c4bf42f79fd60b4c792879702c21ddc07a8ca885e7) (q (ReplayFast.packedGroup 6 0x156c2ae841d0c062224094830d01ba024c0e88db512fa0f42059c0c31b6a2a7c5519287153501260038ab900b2010409d80f9007601a402687d1259201241f180b301a208c483e83692f4a030eb3f81ec8167001c55c87d1008204ec02c804d007603e403483e305be150c445806d80da2cac510837a80db1d5c0368b23160e29b438b86911bba14dc18f97a5146228dc51788e9266e0e141c189831402345c568878d11e2307469a82b9124a268c50c803f01de02cc25385c680db030c584806d14d21c5c6ee831f02d63334bd28a3714722624308860d070a0e0c500892113d223d44788667121a23f489b8075023b119c14a40c38a6e182c6668a6f0d22028e6ee8175146204dc65e40498012001c55c80690a8601245948b4716662c3c0788a91001214dc34880a3007e047415c89cb01862b62051c53702ea009407f88f1124a028c21d92851396346c640898313ce25042e1941501dd028e47a898b0e3614dc94b88d503b2028c20581451b464c8c60940ff870a03fa0bac78d197a1a6c4f290ec828b4a5c47a91371316197c2058d5b13cd04767ff85370096434c4af89630b8502ce21d80b314790126a718843146227c451c89e9145e345c51b8a0111c6260c0038ab900d204745958b351622288454986610d2214dc9428c1d24ca505432f831d02d217042e1843b009213140fd411d8012538c964800715725e941b4811d028a0ae4bba9798828b538c4218a31190259541ec817882635dd40cb411da592021c9d893870ef21dec35a832b039e12b4158855f21ca109a034c009164a2cec59e8b2f161614dc3058db5199a2a9c53892c900d22a34a71831d24c24cdcbd28a31145e1e3c3c683851306345c47881370b86434c8f0406980122cec068823115d20da411597a4807705d40a287d1009a04c40f983e301f204ec02c806900761acc642844e80d30b4c5df883b17a200f445a92330c12039c08e83cb166a2764659815a807700243e8804d02620ae441d80410c9600ec29185011d0a161cb9685ba80771f44020804d0262051401d8007027617f432582b910760164034851f0b0211242838e3b0852139c0cd40698c96001c020813b0bfa00ec09881451aaa1f4402682b910760164a878069005e01f40cdd2ff05a65b2c18297410426206a034c4ad09ce144c23b806882eb04c402c87d1009a0ae40a282d310763ecc5e28041027605d40108197aeee305c2ae4175977e0ae42c58219026a24bc01e414580120f8c09d9759033504c61358059027603e41f1813102b628c4640835d10e104c659a8ad304e6250208ec00715723c140ba824924660da43bd80e710e2127460585c48077002441d80f9009a04ec02c87d1000e2ae408e803b006e252409888b50c1205141248d010ef21dec1b4882f0d66127425e9233005a2f4c0738053039e564418685c513b2258c6598a4b03ae21c45a3414581f204ec02c814482f3538c6668fe714ee23a45314145958a0f8ca718d4f156104c6004811d007601343e88037129220ec07c813b0082016400383a30766596c14f96bd105e1acc25e91bd09a6557c40d88a30eaa1204b968e3b06620c14188411d801220ec07c80590fa23c1445a811d026200f40ab814509021d520a2c83b0fa23c1445a811d026200f40ab804d000e0514a41802d09a630020a2c83b0fa222d45e880f9009a1ddc3bd948f26a609b46b2881a8263002407c804d00b21f4422485070a021d543bd881b04da15ba08ec00910761f4478288b5009a010408e813105722f447428587028a1accbe6972d02f2144c29180210b7505e60a2882f009a1f4427f877510361b5c2b74145809a1f443bb8b69028904c641d87d10261051627f856e823b1f447828e7701f2013409d804100b2203c08e82b9107604c678288b51a560eda08ec0090eaa1c5441d8f05116a001c2408e851a5616642c58179007a17f428984b72f9a38ec1db83e3158a12dc2568db52f4a2a5c1b4819d026103e602687d1000e20e408e82b9251a03e45df9553032e06c207cc04d0fa2047415c86ad251a03e441c814500aa451c0cbc73903d24a8a0a2c04d023a4a343e882b901f21ab441c813b000e4fcc39b8fd1028a111c5e8948325ee0eec0a18bd280ab0154384411d809a03e43e886ad0ef220e4003811d215a0a8c0cb802d29064b04763429192ce5ffc74c425580122d1c56c83e51816250208ec009009a03e43568839027601646ae92a31a7e330c1f785070e2a115c12a8b4716662b645488941148e25a450f811d1555095612a88431462320408e97f084ab2b6c59a8aef152630145188967143e2ab408ed2c9248d013602080070f3a013412a8839023a200c3b58cc3215a2fa212ac0090f0204ec02c8255158509ce5238cb3065d01363c080590fa2001c1f1804d10762efc0f9880304d6085c0d8c6ad036109ae09d8ac4809b0f8c3c0813b00b201343568254809b0f8c3c0813b00b2013412acac5042f2d8c197415b9bba2afa026c0410f0204ec3e88007157220e41ff815b0e1210bc0268bd1116a182410b8f67156d085e82a89ca809b1f44003883900820ffc0ad8709085e0f8c3c0813b00b22ae49f9804d03db2cac5888aef250a258451c8c05166901364368a471a3632cc9148101009a2fba0adc8390fa21ce440188ad0a8222bc0ad850917d6) (ReplayFast.packedGroup 6 0x106c36e44818d4a1cccadf4479898611e484642798e8a072468782790dc911fe182830304be064223ec087248e09e449a40ab825202ac20c4479845e541c1af44719876328c010446d84365dd20c8cbe7141e0642233cd3119562d9222fc0370322306222bcb65134a1a4c5ed8dc3000a0f7c6f186f50e364c321bbc83d27720b4c0f38831074a0dec357802f07a208ac1bb963d1542113c07744518e6e32fa216c83d10621abc0f3972d2f9a2a841ec80f9074a0dec8d5842d005d113e1ad832b007911360aa810a88970f94bb283ec8893313c770980f07b1110e62784d521de59ec1ec897f1fd2048477f44418d621abc0d7443f8b4a32d221bc6b12ba510a629083d8867b1fac19e408b9176022a19ec0c50a02053c39694070add022e41c808b116101de3f088391176480403b928a813313b429b8441132a246c04c90d30b850a1e5048983104e20943b3833d0b8d06c634c82872b5d05f634c87bd186105be0b781b119e20a220b7c17d02de1eb41c4408f9462023c5174425a89200f2028c537146201443c48cbc88332d4c1f141078e46041a206c17306861a1217dc71b05f5000616480008093209c02441598b1605621d8c2b907610a4614880d085b720b416d42d7a4420b5a0ecc83d03b1102e2de8602880716f42ff400b8b7a002a084c5bd02110ff62de84c087f716f425e410b8b7a042a1fcc5bd0c9d0fb62ec8ab887cb174c55c43d98baa2ae21ead78515710f469c18ab887975e8455c43c98b962ae21ddc5e515710ece2f48ab8874b17b455c43a18b9e2ae207bc0f715710e7e2e68ab881fb03f455c410382062ae21c3c5e715710e062578ab886f717ac55c435b8c8a2ae21aac63515710d363188ab8869718bc55c43438bc62ae219cc5e115710cde2ef8ab88663177455c432d89722ae2195c64115710ca62558ab8862312ec55c42fd89662ae217dc005087d0bde2cc871085b3150c41442b191822aa2058c097016105665248158854b14c449e429d918e0a720eac74503a90a8e0ff82fc852b132c206413f8a6204fa148c5ab07f909ce26e850e84d70c8c43d42558e6e1222115c02d23ad086639b85c883db1a9c37941d98d5e55820e8c58b092106c62d28560833b1cc4374419b875621320ccc6ad0fc9032e19180ca80bb1f5c02e41978bf245a20bfc2d9033105e635883a482eb20f446c4153800e2b1a0a7c6a502fd02ce0a780b2828b0fa472341418bae2ae209dc5db157104deb96839e801300240a9412980125d62078c00901e103e6004979881df00243f740dd8012446206cc0092c59033e0048f1481930024a7c40c38012363205cc009066102ce0048b2881470024196406d8012232a034c0090b7101660048b0e809b00245554041801220fa01dc0091665008e0048754804334c45fb88fc800f00243ab888b000e2ae43e88059008204ec02680f9007600844bd806900462ca45a38b3316762c3c0788aff0166384407f817507ee01b47014023911625ec0038ab9158a008c57d901115ee2bcc04680a315f1008e0118b23160e2c9438b8ddd0d225e949ba848b146228dc5178371070a0e0c20084091306280468b88f1183a24944d184a70091008e01190010c16183408a8b0b0e2e3774bd28e89146228e41c283830812000c4f491371d61008e6da8ccd0006279451886610cbe211c1e48871148e290401189c113022424acf85c1134633141ed905081670024445897b000e2ae45948b4716662cec58780f115fe05d407f8e1115da1d44036959f080202cc4f389e51a3632044c18c1310ee02e41f240b38012197c714851514ea000c00c89cb179e1252036c9bd188e270468b89e5148e304c32f8877226d01a6004888b12f6001c55c875700da2ca45a38b3316762c3c078806915fe2a440ba869101fe384438d866f004a23c447a8bdf124a268c4868ab1057200fc05989bd188e300c68b89e5183a033a059c00915fe03c459484b52b3e01c42008e29206a00c2036c0071572222ca718843146228dc5178a3913e2311c4c188e31402345c4f4806d16562cd45888a21167a2c041e58a9310b64a14609897720de434c18e843b03f501b6a718843146228e44f48c81188e1d5c059806d164a2c2c57d860b01b102ce1fc8af880db538cbd28383070a0da44218a31018632044a0886d1b6a260c623897b0f1a1a44478848b124a0b14024849d0eee1dec35a86b3270e0c2402f963d0a0a01b2024c5c10b8e0504a2040218fa2010409d804d00921acc642800700420cda034c0090d661ddc25b849d001a001c55c8b4716662cec58783e504aa1a4429b89d912c60ec45e8895d14960b149054049801200ec07c804d0276010402c87d1000e2ae4034804901662b0c0038ab90eae538c17a8a31147227c44c1829113d20ccc15c803f01862cac59a8b1114425a0433086910a6e17042e186c702d20d2a061ca31190221b44388d212cf22a7c5519431019102ce024800715720164020813b01f200ec0348543009a1f4444580b301861bdc5188c81158a348403640c380122ca45a380f1090a1e4c53a40b387c6001c55c8059008204ec07c803b00d20bd45178d170092001c55c8059008204ec07c803b00d201343e880b30032169406e87770d6a06bc06140dd8ea2037426a889881bb12f427f89188187169400c80071572))))) (q (q (q (ReplayFast.packedGroup 6 0x2cda0f7c00d01020c041048f230ab6157c209847725920c2418280b90376081430080411bcd02c61f68c4f07b1020600681ef060202c42da838707c613c40408ac703a2089c52a8cb3108a2af438b8ded14e107461ba831a8103363c2aa83870112065c017858b05a605fc040842b01925dd43a8844503a2148c1fe803d07ea3df4415857c844f0f1c93e8b2683df0b8405841bd8a6e091c30f83a3090d033e583850f13b902c61f192292ede28bc51c8c3b13d216d41c380b115762684287824707b902c6bb785b5070e363c2a885f91e26017c00682d302fe0204136842b2eea03243a880cf03de089c0088a39124202c2067cd77083e148c1fe40a7889611242ab400daaf6033c789800d0f4e07fc2fc85fb070e17c41f184f1014e021c28093f7003e05ec18c95850b1e4c948778427253e06f49d880a1105a253a18cc9a10443212c5178c3b097105ee1698f77048608ac60c95f302120fec27a40a7819e00342f881ff070e0f8c27883251342211c5178a39187627a455d822118de0f72005c5f1070e0fe478985fb037a05ec0ff8325014e0ee4005815c837b1acca768fd9295612dcbbf400daaf6003201cc3b50211003606781ff0bf217ec78983870be20f8c278800d010e14049fb80392b0a109c0de8abb063221120dec2d32d96117c1154039a7ee212c5188a2f130630ec283822b1842039c1d18247165a2c4c2878b98803b0dd4418400d819e07fc2fc8f13001a00742a78555084e06941f4882d0e25007600680cf0be207fc2fc8f13070e0f8c278801d02ca069496480390a29069618481bf0a4900e61f783fd0072142475a416583fe17e4789817f0a51007627883e3019e17c41c381ff001a3c4c2a881a50a2a007441e83750e26114c9649775037e032439c8164834b033c27883e30be20e1c0ff8d8f003a3c4c169826d01020694237884728ba28bc0de8c3b15760884be28a3314f108863078ac6801b033c2f885fb02f607fc2fc8f13070e0f8c27883f90442147c2aa8427001a029c1f4852913420ee4005815d2ab215042878525105a3ebc38a8a3309fd149629283088a83145c596452985a65b2c292c1c501f1147e27883e3019e17c41c381ff044201a400e855d034a142a110c847146e28bc51c8a011a2e27a4110850f13ba146629b96b28a1f182c3078b1284430f5c110450b908e28bc61d8506834b0b4c0d24507934212e61238ac6834b0dd44188d8f1e2617c40bf826d01025dd40648739044e1c1c38181a507e9033e5c9957b019d0f1e3078cfa819f5dbc067424798de499c58340cf86020f8c4438781019e2cdc5788b4516b60fdc1e340cf8a1e0c04443888516fa022428c87f310061ec43c083e309e2033c12383f721de142c4238507145e30ec28884b919f51466034855a8a1f0b8428745179576268460d4515908e28bc61d8ac70a23268463783d72fd5143e1f1830109e222144438781078e2df43d788030fe60fdc877842702ea142c28785071342211c5178c3b19f631bc25c45078a0e1252287cb3718b22cfa283c60f0a0d142e5918c591649141e61697c4878f33d42af4267a3560e3c3d9842304ce0f1c2af40f381e600ba282c2fd0895140e7d98bc506110c963cc880b0c9221f478982d31aaa032404080f8848f021c989855f256e00341f48faf105a091c0e7983086031ea40ff897f05460c94443802b005a0c047f044ff94da339453c44f5a9da535a22fc45f021113c61f1809708323104ac5830d09ea0a4427884fb09fd14061ca84e889ff55ec56344fb99e628bc55b8abb156230ec86344f5871e4b8a278c097043a1062272c14726ed0d1e36e86e30e2a068c1a344df8c222d9226ec88129fa220a26cc02f1e26156c095888689ab1cb48d444d3986e0d04566441f8826107a13fc881110a09fc1f28f1d07b1134619683e4899300347ed8beb00560fea061c68f01861de2263c82f0d6a1acc45444c585fa1df2260c3ed07ca055475b44bf81fa12f47ed83d0897b0c44359877689771ac474b445588aa12ea1b2c82f0d660f441b242e58b2a4a3417240e38b2a44fc24e883d01c512ee2818a50895f1ab43f184ae897318241f244b389661dda25ac77716d212ce17e802e85cb44fc172409f907a027c5458580895f0cb43bb44ad8d4a350a255c02f01fa0f6202ac05513b60d0c1f244a5865a0d341f2449f9ab20214683449d8b2a35aa1b7c0fd06dd126617e83e4892b03f41f644938a6e4ad45fb862925f242fc364449187a20f62063cd0f0a561d0c0634489875618aa243c5c301ce32a223acbf7051d0fbe357845307e90d0e19b8343005d0fae07e82bd9cc60f42136c26d057a36fa19ec3ef1da90ab644388d30abd0a062e090350cc104deac2841b2592163cac2931309c2102cb828123038604da0f4c3050612072405c40c5829e1a9441c872d20ae01743eb86dd038607a4062833d0ce2206c23a906884771a943968a5f0db9024634c84870e8a12140488609089e3d0c15f8a5314120e7c15683a506f621f401781c704760a02156c88707da541c24e83eb09a61da497b881b045e0ab41b3439f873e0f4444386a92046541a048c745090a024407e83d10d520fac36e81d509c20f92048c74507b204ec1d2837b07d612fcad6802f09fe0b040484487aa06220c1bd9506890b1aac77b44838d52) (ReplayFast.packedGroup 6 0x91a069c0cf001601a406e8129108e28bc61d817b146225cc0ac8fc880d301a406c8ac680d30e1c06780f9001626dc3cc88871dde049c1cc8eff04e209ec0aa855f0aae112c034831101a603540d786b517361fe4116969881b30f8c07c80cf070e0034034800b0252211c5178c3b01b2157c87791ef07c9036600580f902520e1c0068553010a2df47e4838712fa5edc1638224819f03640678ac707c60e1c789839101f2002c0948c2d0412091c3dc83a303f1033e56383e301b20e1c789825701f2002c0ff80cf015a04a461682470412223414b8847147227a45608ab3157606943e0810d20ce19845b281171711033e0948c2d048e08244468297108e28e44f48a2f1a2e28c44c1833300d2033c2ae8537217e13941fb85c316ca249c088817683ff03641c380f9001604a46168247074617e42fd805f03fe02b40d2c129185a091c104888d108e28e44f481a51c7a2aea0ffce0d273a216206cc0f9001603643cc88872a0e0e4c1f181bf07f22b1c0948847145e30ec0df824704120e8c3dc8feb04424bdc0ff855b0abe01a487784db115618cc124835308b65bcc289842483ff3fac0d781fe84431acc258877683ff01a40928e0d273a45642ab815d21de136c45586330492116cb4341bf85fa0fb40c1c4bf020653b206cc3e3158e03e406c81830ab6157c03483f7015a03e40058129108e28bc61d82470412223451889f1152e2b0455e869315661c8c3638fbb0f02221c1b481a505c62d7c55b418381f2002c0948847145e30ec06c82470412223402f8183015a02142ba8369034b2af40df87231565060e02f80f900160364034855707ee05de0948847147228bc61d82470412223414b89e91462259c54b8abd15762b049448ab30f8213345ad40d9801603e40948847145e060c5be8575034a156c2af806921de02c4a8283e502ee040c1e896410c12390c61d95b901b25f140e8c73903a1069607c81830aea541c1c8836916fa4b6c005805f034a02b411090ef016254141f28103035e1824290803d1c86143409481bf0e2a07fc9fb4221834a155c06a80d3015a017c0948101037e1c549fb9381102a20042739147070206bc0ffd3eb03a3078c30041bf908e28bc68b8c3b1462259c56095df1d4a2fdc3e08a9705d2209c1658ab7075a27242b441a580d238340588556830703f4058855f0aae0214034417b954a2a6c54f8a990e46187c9294165908e28bc61d8cfb0c3e2b34585964b1cf10376563804d00b22ac406e82c7112d056630f8acd21520dac1d488ed0b7e134a095ca9f0c3e0dfa093c12b0242157c87783ec81f317c407c934d253a22ec5be812702b216746af415987c603e496f800b0be22c6c94e934d1dba1ebc55e87810abe526c1fb86d11dbe316441c8abe82ab43bc992877c8293447c1f240798ab638340a4812b07224f6c03c414996c234cc01480788217383405840f98be2231c96f810b01f20f8a085c589053903e64d0800b0252211c5178c3b158e224c304827f0103499c55b401d82560484058855e801755ec0054011965a0ea4568400b801646ac2fc801107c656340408395071e13c44d0801d05e61e942fc82fd07ca0fb4290815529da54d200ec00b071e26848d585f900220f8cac6808109e20bcc00591ab0bf200441f1808704ce0e3c278801d0abe1ebc22183e50c12211c67c8a2e81033104008401d8bf20034282855a802355ec00591ab071e0f8c27880112ede00740cb840f0a160bf200ed76f00160e3c1f1801d158e26849148a2f187631bc55d401daede004400591ab0f4a0e3c4d085f904ce0e5c1b483e309e20bf422584c107ca0fb42af855b0c12055407384db00d213d49bd844f045e03e4a9f8715108e28ec4738abb0292060c82083ce8023002c1c789a123560da41f184f12ede00440cb8847145e28ec61d88e7157600748f28a78803b336c8798a6880235dbc005838f134246ac2fc826706d20f8c278801d0a82020428b801081030cd427f401d89e20f8c005838f235617e4133976f01021ebc1dc84c3072e0e541b4800d021620f40538253003a157c22180b1082e13041f283d501f2113caac82bf1709007617c801c82174fac4238a3b11ce28bc61d8a3112e6268455d810b02930cd453c410baf8a224430d96c9079a0f3c0b48258814f20f40f3408180d2211c5178c3b0a0e0032008caf10e462cda006c0a70ab5002eabd800b001a29241188081010e0a8c18493870b4a19241f184f103de05942f883871e2617ec2fc8879037e15740bd8413056a538c110972d2de61134085857f029211ea005c08102ca07fc789800d0022069441692c902b255ec0054011aaf602040b2864910f2202cbba85510aaa017c0ff83870be200341f184f100160744192844513420dd418c8301002257f424b43759646306c59b4319958e1c5c5928efd14e10c064d08845145e28e461d8921157631bc67e8a7882cb2e4c040d57b001a0f8c2788081010e1694524976f04624ec41809387034605941c38f13037e15741fb841303de0bccb968c2515762b1ca718ee718de581455e42f3958e0b86616824683df0e8c98389a082cb0204872800c81030034040830103de3c4c0b2858b0aba104c96481a482cb07bc040976f070e0f8c27881650a1507be040800d05e607ba104d2b5111e183c58342058e2e)) (q (ReplayFast.packedGroup 6 0x20ac2c781d517e626847728715066a298a02cc129108e28c451b8a2f1476259c4b98a011876345c473806902c63f1c56a8ac9159a447438e8e070872369c8998431104614ec3e286f1139249442354011801600ec00087a9070e221c777807901f204a459689bb15a200441128033014a224420d972b1f8e41c47ca860902420f6201dcac70016000409480c300b2211c5178c3b0f52183c449888f01aa0e8c3dc86a7007643ac3bc8b692a0e0e4c1a780d281ab035402c80c307c22b0206ac0af157d034e7f08f7f0e8a1f4a067c2c91f49030e03c80010f5202bc0058129070e221c1b49507084608942af82c500be0d1c423882b0d521aac51784911876182414c8ac6815f002c07c81290002386c0d18079018602bc0678c571b75033e0948add15a2183c63240c380021cb43d484831c3640e4027800b2a0e4bdc4438f1302fe120413a826f01f61f4c60c8f172be63182057c72d0f52120c70d90390d4a013c1c388871f2a09ec00e812109b20ad43e783d92c8242b4300407980162a5a026c0eb074d000600083e2801b22e475687d700421ce466b8f05191e0afc62d4001957a0004003800d00165d4c02680f90252000454b8abb00f2211c5188967061e204c29e853f0a8628ec4738ab106d636ec50f82e90356420c46b8957121e4ea4023c169008d01e67739206809b0134006800b00025d4c41c80f902522a5c45c8c870fae364466b8677076e0da47778ccf03d60764213852d18f2363caaf404d800203e40068021907222e464380db1d590036a808001958e0f8c00580f900020084026800d00f202bc0948543018629545298a5b12d232cc4b988e7108a37b406782c707520dac6dd907912160ba419f818101da0a14074890912862334830825a819f2b4c531916b0e2e29fc6698ad48187002c07c80010042013400680791f9102be0948c2d06fd01e609486090c1e3abc4dd8b2315a22a8c0088b250e2e1a444228a3112e626142df9078801b01e4000804d0b160e1c2ad802123de29544b48cb3001604a4422805f00020e1c17684130042162c0068ded015e39cc5698a6322d61c5c0d78a7f02f22b52057caa50e2e28945534079800201341c382ed0826162c2ad8021001a065c00583d901ce59340298b4d01ee1ad412085752ea62684a5583690f7223ec558404d801603e40948021000211844238a31145e30ec68b80790256091c104974b00220a5c44689831f8e189456692850a6e45fc042804d092501e600580f90252211c5188021145e30ec4b983871f9201a6304897d2f6e0f641d481dc80430084563403b9126223c1d187b9040d00861f1800b025230b401080590c1e000401d81972a0e162c0058c6f111e0e8c3dc80af03f201a403c40af832e5f1418d8c251f261abc8bd88588077008407c803b157502161ef85c0807703e40058129108e28bc61d824704120a5c4468d171462260c0008461152e2af455b85371ed213948bf8ca3006a287401d8757009a1f2201dd1a7158214dc01d8492809b1a4408c403b89461702010c00100160e1c02680690042162c176810b0ab5008607c8001009a00ec010805880d3169421f855b2a0e02142ba4021801604a44238a3913d228bc61d800108c2223c56087c1070e00844d8966709861984a83815f02d615d41b78a60809b0e1c3cc804d110d016607c8aba809b06fca83403b870e002c30483d901fa15d41c89507083a02ba000cac707c6002c07c8001007604a463281290c1e26ec5918ad115460044067836b108a28c45178a3b12e630ec473834112160f3c07685bf258a1af4825403b87c62af400089a1001600ec1c3804d0c12016454d8ac9014a3f1a02cc00b000200ec1c3804d0c1204a402c975306b630145178c3b06fe53b43cc84bd110e31741124059870e00347e4858f033d000656383e3000203e43cc80590076002c09480690b1e019c061871520fa08e43e78175091d033e591872315c9030e3ed88451d4a28bc3dc8c3b0572224c08f83a310fa07e2034c00b01f204a4000879900b2211c5178c3b00d2224c44790eb07461ee410395070986088401f8abb02522a5c55e8ab314c2211c51d88e7147227a45178c3b02ce1c8c0b58665004224dc47886bd03664e346f9400187c6002c0948c2d00b201a444787b917ee03e4005803b0252030c55d80ad0a862b04be28a97157a2acc3e086930e4630145188a3913e2259c4f4870d20ce0004067893507ee04343618901210631a2067c83d00be110404295d310622df40ec8175058a1374408873905d25b141cd836908dd030e034800b01f2016455d8129108e28e45178c3b13d228c44f88ac1152e2af4559872320ce1c3423a8a6102ce23c2034c0f900b2019e3078aba80b32b1c01d800b070e01341ad844f00ce01641f14067870e092427a879905fa542202cc00b025200ec1c3804d06560d6c3048847145e30ec02c855b0abe15cc87780b1092a15d45be839106a2541441883d103a6609cbe2405981f200ec0058387009a18240948847145e30ec55d805920ca02142ba9507082e06bc21b97c480b3002c1c3804d0c12019a026c14907b20f942c78e0d187100ee5638069019e002c07c80d30f320354026805900762ac407882c706d60ea47e3931f14a639d406140d580d2033c07c800b0252211c5178c3b1342) (q (ReplayFast.packedGroup 6 0x2ec52a8a5314b227044c189e90a8e02fe2e0865f07b61284234829480e32b040538001002a012c55a8ded0a621a4c06e8847180a0c4c05d8a5514a6296415289c112ba260c4f48549007e170432f80450942146c0388913137102ee298888f112618947e387c1078a24dc330892713ce27944e080b793061524088915a814f012c00a8a2f1876223c5188983188e00043128fc7014e2be459885310f8203542a440a7945e30ec02580330c4a005400080a715fa2c9c2988f3f2851029e5178c3b17ee223c5188983051e1f044d880d3027e0374049ca3913d228c46238bb52ccd012e02580150125026e200934a81275f24197404b957a034c06e80150096024c602922908a22aca049cac1006628e44f4906f145e30ec51b8d451462311c4f8804b00021a4c7e480a7152e024c530845115661c8c2398dfd020e0b8c2454093a39628e2025c6e70002012c6f68c0524c2211c4219229156629f4186812906262b0438a8ab72f3a00643499451286e024c4d08ab11f92284c52a8a591382346c4ae89e9200a0b3c166906f2056026c05d87870d7e23d49a0854a81370dcc3e087c30c0e2ee409e836d226d024ea98838f05a615ec1bd8b4d0609012e5608a3913d241bc5188c47145e345c61d89f10d26223c5fb8d31156e1f04bce8373130a401402580bf139236b40b580cc802b005430780dc802b005406e8001012604a455a8abd108e28ec4738a2f187628dc5008a3101362afc54b871701b1026e4238a3b11ce28c4a3297df16721c5c05b4093802a037430d86192f86024c56083ab157e07bc55e8ddd045e28c451b8a091402115a049cabd187e056a00acabd01d2037430d86190c1200cc00080150136034c5608129108e28bc61d8891075623f40948847147224845188967188e27c454b806f01261144559872300f3372403c40939c4e024c07740d380022ad204dc0330002029cbf58a551966211c914841919a633ca00ac0e901ba186c30c86090002223400a8129156a2b04446861b0c321f0c90a89530d26211c51d88e7147227a45188c4713e2034c391872500d205ac559845114c100565608001156a1ee490a88eb01360c7c18e8419012e005439c8cbf14a233cc559842f146e1c8c203899c81371f0c90a869300022ad43dc883d108e28c451c8a3b13e2311c4f488e701a61c54391817515664b24216809a81a726c46e480eb11e2034c6e2851b079e101c56740eb8f0e48f436240a7814e0ddc1c78b7d01fa4642074c033020103760198aba81b70dec24c406f9b4a01ba06cc6911cda259c62389f1018222449b1917521720abc037900522f902de3e387c50c36223406080b7020a42aa06ad15b041a24da069cdc50ccd02fe30a878708e223c2052c2c706d645546dd408196121c5c58540798e1a23c2019c3e300f200cc05280d32ede1e6446392df0d4e307c44080bf1dde020478640d380f2034c052976f00024b7cba980d5157a2ad45d88abe81ab04a461540d380661e643e786ad0ef202fe46389b7150e2eba019cac700f200cc05292df1342000455a8ac1157e14c434c927914aa2574bb79752814b231c19c834b04fd00ce96f80790066029470d976f0346211c5188967152e36ec558403380660004bb781292ea6161455e8ab515822acc34986c0806720f4463976f06720d2c01983d9017e0cf406996c2817f3bbc05f40d385e2161a040c27b04fa1df432b83fa80f301e4bb78129108e4b7c56389a1145e30ec04088c7067226da061c73901ad01e60528079158d0296bb7812880f301e496f89a10002211c5188a2f12ce25cc61d970711265facb64976f02ca0294a32407980f21ea4463872d0d4a26ac61340b392ea5f12057c10306aa0f62052c36b14d501e6563976f0252211c5178a3112e64b7c61d8fc9014a18244638078814b056454b4079867209fa034c3d304c20f3a02cc4ed09de25b2026c40116cd011e41e82a8807f14c4802403b96ea12ca019c34b06720f9200ec1cb031500465188abd2cde2afa005c83917a21fac639400187c60044000800b163639943d48f1304f60e22005c0f9002200cc000800b003a20ec45c8b1b1cca1e1478985f904f609dc296821b103a11643ef8f05007a34ac5e6400b8016004407c8129108e28bc68b80331576204c55b860b0a3100ce00086a50022007445c903909a900763d480008023000407c800b0f5200ec008842105120e2415685d12e223b940c49838802300ec03c80010f5202bc00580f90252150c008801d165a2bc456e97110ab22cfc38e836b03e21d142428e5b1786120c01f8a31146e28ec4b38973046a28044738dbb009a068c85b8b45144606c40be8901006a243446a895b008e06a48cd401d801604a4615800b01f2000400e860f2c29007609489bb15a202cc1b58033108a1d145188a2f12ce30ec1738227034642da008c03b00f200043d480af001603e409486b9070e221c1b48eef0022211c5188a37147601644b389731402239c5788add2e22156459f871d1b76425c0f88745044a068c85b801d01622d1401780e7036205f412b8345120206040db4059801603e4057807900760e1c00087a9110e0da400880591dde28bc51d8c3b11ce01a4304835b089e33eca7686a70ef208f426c858f06b101a6777836907b20f940909321005e502c2c3857f04f6) (ReplayFast.packedGroup 6 0xfdc3d4851d08322adc305928528363c0488b8059052900fe0198b710029008600a80330f6a008429c80148077005401987b5157500ce00a8007157a005445c803315825dbc0698015102614c408a869311722ac40238a31145e28e4623898500761a5c4f4803f0a8e0b3c3c386bf08022aec12e88d102d233da023c015108e377420c800d157d00ee4098531188e1a4c4c282cf0a8e100416688d5136a0a1c2508abb007e045451c809313d218240808a0b1cee05a43dc808e8067545c1c782d318ce2df4b82812303210076298860f003a0ea46f4848d2bbe016c52984cb08d2260c2e083db09d6129c5bc851a803b183c298801d14aa294c52c89c1130627a45bb85490a8e17048ad885b0cbe0f6c4d48110803b183c298862518de2fdc447801d078a365c27b8280802b0f8c5638047002a00ec3ab8033000204a44238a2f18762ad431285311576183ca148de90039011e1f18ac7013600ec00a804700660cccb1881ed0e2a019caef409b802a011c682841900761d5c0198001108e28bc61d8ab50c4a14c455d860f003a50a2023c03b002a1e6401980010136011c1f18ac7156a14c455d8abd1e7e183c6f48abf14a61f3c35689830149026e04d83e2814b407c2e0409b958e04a43ab80670123211c5178ab5157a2aec2988f3f021a50a2023c3e315622b1c16980150f324ee401d80330002011c18687190806135c319809a808f00541c7803b00660004048804701372ad455e8abb1e7e2afa048c847185a28c455b8983037900ee1f18001002a1e6401d80a5012200cc5588ee50e8a42dc24281c718961a9c36e84151d2a07541e5809b0c122b1c0948ffa81231a9c3cc81e103da1d0c7da82fd2d6a25fc22e8090807700ec1f140a5802a1e6405280150f32060ca838d33014e02d4656824906ca596a05ad50706c6090c0488886814f1e640c19507013604ec1218311117d02961bd81be8137036c1ec8091874a00ba01dcac7002a1d5c019803b0122026c4d081291576211c5178c3b146225cc4b397eb1a6232ac55f87c716ca2ac44a280a5152d026e00a8091000200cc01d8129108e28bc61d8a3112ce311c55d8d31156a029c55f83ab152e4f4c4808b65157a01bc38b8691018242e485589850366026c06740a78f32224444987b90c1212f415c8491074a0dec01784b52a0e090c1b24091806600ec09488471476239c5178c3b146225cc00a87990eae1b9c3e786ad0ef208bc04889a12ea65fac0538d3129ee0a2c558890b152d029e5688c291545024600a87990f9e1ab43bb82fd097a060c94682b9096a4bdca838361195a0e94248403b807600540488abf05ea28c45178c3b1f9200cc000803b002a024455a89a115762afc55897eb2d5e1e64304861526c6119c05387b9097a4b2430c861b11ba265447e8953130a036c8d5897f074a00bc55e815b217228dc51d8a0111ce02dc53e81c516a202d205bc2fb034e37f205ac25703e2071403480b508123712053c827059e0b3455e88d10e2e06d2048c79903060e3c9dc8be7074a0dec4c8403b802a1e6401987cf0d5a12bc5d984bd0ef20bf496491ab12fe0e941e483a1007612d4120826f047a0ee4184803d2c7a38ec092815c802b00541f14017930614c42e080170946033c494401d8c1e31bc1938625124e005c4f28a310cc20f1442340178a62311c05b4015802e00543d480330002007456389a10d722ad4048851114a629644c189e9158214c455d860f00b602fcaef4091984e0fdc55d805b8a62387c637401d958e005c00a801d145e30ec5188c470066000455a805b1576183cbe2405b8a62024400a401d8f52211c914830d02521064a98890309c2147200bcac1158e007406680170d3200540538129108e28bc61d8fc90c122afc3d4872d184e03ec41e84ad1dc2016a053c6990d1e1ea46878abf0e5a029a00ec0150f52034c00b8823003a04a44238a31188e1a6405d8abe819b2b1c00b868f01a600543d48033000203343968c2707ee26ac06a8847245204a4135841881ab208c74340bb904602463d48e7b184d0076169838f27722d541d2837b056600740174017958e000401980bb157603540948847145e30ecbe2861b0c3228ec4738a371402238c5188967188e005406980cd0f522a5c55f806f0f764d8cbf58901012223bc53e871f1bc64484855837d204206b415b82cb0402275c219801681ab02ec00a80ab145e30ecbe280bb002a0354055c847245202ac55f8e5b1565035601980bb1576186400a87a90d7221ac5188a09157e1eec93c97eb0746066c0f782d3277211e450a822f074a0dec3b2802f04ae1e52066c1012f8a295468d8cb3108e48a40558ab72f3a5aca05dc0d3002a1ea40198e1b0e5a1a9461381a307ee037405d8129108e28c45178c3b1a2e033407d883d095a064c770805b0c120d6c22786751f925564910839f03bd016e70d81930d4a1ea41f2813b074a0dec02d81d5047503364b38c47025234c4080888f17ee2adc54b87c106e6325417589c881771ea461383f70e5a053c0538419114a2ada053c2db01f501e6964963d060d005600a83e280e327c403c870d188e1a4c0608947130a0b2c8e0854b05c65762025c5350a6628dc5008a3113e223c494b898f128e2ffc17d4015958e029c0258015006600040388b2315f22cc442388430a62)))) (q (q (ReplayFast.packedGroup 6 0x1de457182fd065a0194ad1410b82c6291c5208d1b1876042cb7b81652bee2c920b2c7170dd609420b1d7a90e2e5bba07ac0f500c1057e54a832114f103160308781029e031446081da82bb01b4727840482b701843998e7d039213f420d8089259246c2038c52f00e1056656f87291505055654a872915e100467f289f1190221bc6cc837115a61a4c00841519fca4cda0a6cac91596318c569409995be2c0c04c8af28293028c55b407d80c23de441e87cf0d5a1ce49698d43097605d4961803d00fa1c1209fc60928e901fe3e787390d5a12bc3bb8779097a451c0e88b4303ca42b401e82c106ae0f5403f867d07b104de03086a5280d04d6030852b0b56032c191801928a2126c27180be825f018429587370b560c8c00c8b4b286e0864223812f2c7a05c2097d5592a7a00f2027c0610a561cdc2ce8d772592013c0889775293233a48b6807e809f018435692c9009e078c0dd89ed03420904646412d80c2021c2d2911a8257018419188c10a561d442d58b4b003217d424d83e928a218fc6608c5281c7038c55f412995762adc9438ab2824f5674030412580ce299a08fca7300a229a2009c17d2b62004a08cc0671569045e01090d11561044e03087970d4e12f4aca40dd91ee05b443440b580c22a741058c92811f037457487291519013638b869114025fdc1678629271e0ebc047804d01690446030859d026904363c08fe529da2072079c061038a06eca4c80f28217081459f410785be0182082c34b068612642554103919e00c207cc243068502be05784a5007900361988c83001903de4028cbc81e31d0c2c58c930842329c096849b0a4e036204accf11f0200ba009c01301290146305805081db02b4076409d813a005a077c4cf07064afa076c06f156903ae0f296f881d309dc13640a98a5602a206dc0db0429038e38f8a7c81bb1c7c06dc71d15010036198858906960032061c7cf15c5005e08d886c802b01b415d87b90faa223c44886090c1e0e8c00a80b701164bbc00b8348812b025443640a58f9e1ab49468777014a512c0614001800204da06cc0010815035e000835c81ab0004a5940d3800246f2036c00100d9033e0008b00819b000459e40c180022bba05fc0010f6d02f60008a9281771e3c08940b787761e6c0df40698e2e21145178c3b146e28049d18a312fd21a444f88c81016e28ec47380bb24b20eb4bf78b8700d102ee38b86ed01c902de3c7886f04ca1b1205ac827059e18a48d688dd16ca3da44d688d109520f9a042c60f0a6e021494240a5814a205a055c3ab0319029e3c08fe50d5a1f3c3bc877715c61cdca258ca501ad024e35687cf0ef21cdc295809310360914a2140a5a8961dda051cd17187614dc30f92b5194618a45fb8d96810b0214249409b9a2e30ec29b809b09ca499a04ec625242a5e04147409b9876026490a92b48133345c61d853724ce4ad43148435052e365a049c52b0e6e205a047cde31bb249e414991ac811703f47bc818280cf019c421406180c20f8a03bc83d0f9e1ce40cc84bb01c50186030802080e3211c5178d17187618a404e406f908e019e0018a3080b31c8c56f403b839a28c2010c0011589007e2278014802f0c4409d401589a20f64081803c80232b4c5658dad159100361f283d926425cc2005c5311ef500061f1800b002a399458d812f06d21ea4003800d00422a5c189881311160004008865b0806211c2618eef146228bc51c833300b2311c4b38d1713d225ec55a806f10b6424455f801714460b9c05e8b0d151e4a1421d90d6802f2b0408080168023002c00a8b1b0f5239940038021152e0c4c40980d30a62004400f8abb15823c3434c82a104f642c453e83f72421007e010975325be2aea008cabf001b002c10f801480170f8c00a8007002a204c0008021152e002c006801101a614c4094884714623b9c4c280592ea5004655a8129157a2aec5608abf156e04046ab8717137e01c4518400d802a204c00880d30a6220e4010800b02522a5c45c818f0fae3ab402c800d0f0a19dcba980a3199e07ac9fb801f109228c462389852dce15c42bb909905b10046000800b156a000400a888b12f61b9c01081291026211c5188a2f1472311c4c18d1713d22aec01d8ab680170f8c00a80070016008400a8a97062622ec40980011dce004431c95290466019cba983b7029a2ad429889851462212463693ea80cf005402c801180163b9c0108015152e0c4c445800112f64b7cba989850021002e00a9577002a204c033853100ee002c01097530116591c41c8a97062622ec3eb8ead056219dc3048151199e4fdc4248a31145e261468b90a91d165b9a033c01500160084ba9888b0002019cabb897a80cf000457c801500ee2bf40058021152e0c4c34082b11505002e45d800b0115016645c81f2808f183426f403f85a602e423f402180420f8a01dc85b0067151c2a4860b250a4994a0d81f5222e118c04c402180660084423922910860c3420c87150392052cac88c48804300fc0238015004220ec40980d30a6200cc5188c470a8e15241fb805f007622e47328b1b0f521e1428e83972356098c13988310e861b3c3548459060e02e4b9696f3089a161a023c01500661ed43d480c480770b547308fa2804300ec01080151026034c29880330d7202ac5188a2f1472311c68b89e90a8e) (ReplayFast.packedGroup 6 0x3e45f34023803a02b4008806d00524fdc03e802322ae019c3c08fe5011a2c0a011c01d00524fdc0368011108628c4640802310da04cc3c080a48047018400e802900462d4c036801105a636cc1b493b1270e0d7c6df8a352be61dba03ec01d00522b1c5a980d71aa100a6563806d003a01f45a98029014e1cdc72c87811fca1ab406140a7815a538c08c4085870a0392014cb5308c200a43738451108e28c451789831876345c55d8085156d00a65a9801103ae28c45178a39190230ec68b89e900520b841048297111a2aec55b886d157a14dc43b82ee8053018404381f72b0a107409992ff01b25b2c01481231a66073a03ec06d003a2d4c02a80a71cb101565a994e31aa2004405080be809b058c542401d8042013400e80552522034a02ac01d009a034c03087510a5616ac00c849b07ee01f400882d31642015480c8c4714620cba069c06100220b4c59080af815a046204fca310123000c55a401d80c2013419180ad00220b4c00e8091166e2bc439197a500ce0da48da8b0281230074948801d009a024403680ad0022455c01d80670f020236052808c81230184191801105a646d41b492912f4900760268ac700c2034423080af013e14c455e871701be334c55d860f003a3f9465e869b1582272c52984a309262ada00ec7570c1e007404840af815a019c04f404d8042034c0269291015d016602c8af8815f004401d80a980c20b4c6aa808b068602061f680af05fa0702026c06100220b4c0698b21064600643a8807d0b5614ac9988b4b28a2126c01783e906860e7407a810b01523f2c02684912b7206ec070830300be0da456380611fca1d4400c85ab0a56126c1fb807d00220b4c59080ff00aa0204297854b19c221ba085c34b07c903fe03e8ee70ea200642d5852b09360fdc5a5842f108628c44f886c3165e587473640f580c21d44191801928a24cc4017807d020a022c02680a881a7034c56380eb81ae01fa01dc03b1085035e00880a1252202fa050c0610116028205fc061108628bc61d801101160b4c9cf8be7141e32a41d18cad077e224409d81570f7202fa06ad291148502369f58843146228bc61d8a371402320457c8adf15ee023457d887724262fb469893a3163e5ff407f40d3958e1d44036809b00b6334c55b83c11575026e030801101160284030801101160b4c04d8be7141e32a465683bf0276055c3b980bf8eea0c443b68099096902861258d330d6a4bfc3cd84c4813f01840688ab481370184008836925fe149c008808b0f360bf440b813b0f7218246114011822e004404b403388da0182008c11716a60184019821d022e0c340e481950022204c3a28d0f00422fcc5ab87811cde0fdc1b48ab510ea50e45234033822e2d4c00880070066008403fcfe5004201de4368165148d00ce03080210022001c0958fe501a221b45238a411496270468d898113d201dc3738cd30022204c00581010b862adc7ff813d157600cc55a40778042016e7f2821680ab2bec38b8af8809b0cdc1a683290281005e2c48d588023018408b830d009a2d4c04b89a1158e008439c805b002204dc681814f1cfa072441692c90f0233c41f4814b061605cc16b836901aa1fc430491428023018408b804d13422b1c02d807716a6025c0108739013601f418f830d2522005c42195df14621824640801100fe1ab43c08f7910de020c1b487cf041e015204dc06116421684043882d2592550c2ae84e907d20da47418fae80ef018408b8b53012e01f439c8021061a165424e807701ea4b24681801114a63f24304809e80fb018439c9331025e3de409a405b80c2045c0108ac713422d4c026806d0136016c08084fb1f92053c52987811979016e030809b022e2d4c39c8021012e0c3441e807d1a06053c73e81c925fa4b243c083e902960c2c02d858706d218243f8407d80fa1ee43e78fe51a5901f6030883d0e7205d425d92c92c7a01f4069969280fb1ce4050881f102e0b0403e80be81431154296409b80c2045c5a987390042025c1868cd30196006408080eb286e51447e4824d14a6320443683bd0f020ad204cc2a700c1016e41e80a115165cb4aac8fae802f0134373814d108628c45178c812256000c5798adf0132026c00b404d80c2045c1868b53012e2684563802100b6035c085804d0e8a34140e48195231e2d5ca038bf31582052c18581270f0204841b480d5058a1fc4058800b0c3e40cc585404d865e2ac455f8ab7157a5e7455a8a31146e28bc3488697130a30ec68b804c821701840108ac7012e2d4c590821d010e0a442d092c92fc2550c9f5855d09d20fdc1b4865327322b04c15962081af018408b8021158e268404b8b53061a04047e495df14a61c5464080d7021621b40e4819507e1035e0308117012e2d4c10e80d109f5016e03081170042025c5a9830d00b6165406b8745039206548c7940702960c2c5f9878106d203540b9813f0fe1035e06b802081eb01842ca8b21043a021cac69585105a4b2468383e90afa0b0427486090c7619ac334810d13fd016e01080d700c2045c07a809716a60c343a28d05039206545ab940702962fcc18583f71576048406a80b100b62ad206bc0d7157e2af438b97a481eb018408b809716a6087407a80d10b1e561441692c907d215f43048fc914aa05966598cf282c70f0454440658eee)) (q (ReplayFast.packedGroup 6 0x8c5a98029108e204c560806f16160144592406f803204b400880a7004600045a98029108e28bc68b8129102500a60088001014e00640118b53005201860628e588053004400c8001014e04fc0118b53102602b4014806f014900fe01f80608287064403040c7818e01820a0c27900c104fe23e8060827b140c0304135898e0182099c1e900c104c60a18060825f3414030412b82c20182004c00900c1049e0f3806082435d04030411985aa018208bc96f00c1044e3708060821b2284030410b84160182083c23700c1040627e806081ff5dd403040fd9aa6018203ac10700e903e664b806081eb2f9c03040ed829e0182074c93b00c1039e108806081cb3cbc03040e39aaa0182070c57b00c1037eb6580608193032403040dda5fe018206ad30100c103468c88060811302240304087810e0182041c08300c102ce181806081630c2403040af860a0182053c2d300c1024e1c5806080f30e34030407785fe0182033c1cb00c101960e18060807b0724030402980c20004409801100320b4c23e80ae80330084000801100322fd4003802916a63f9409c402980c200040038011003200745fa8813015a0c8c09593eb00c20044169884300ce28c457c82d115f9007603081b911820b4c04397e12a8645b46108ce917a2229c64d4019804201840088001000e204c44582d31fca007401483ff00ca25ec436915700ee39645208715061a2d4c0808981045200642e1945101ce231449692ff007a1044a6e8255040601e2032c001000e3f940328b531cb10196030801105a60344118836901a900a600e8001000e3f942288076803b0004003805a800300840008ac6801f018403682d30d4e022c8f88065062a113c3b9813a80030184007801105a6007401180ad00021c540478137005202cc5a98e69108e28c404880a70686309c03e83eb016100a6030801d00220b4c011800f0002023c3528715026e05743c087ab12060c3472c40018022007405680290002024c08c80b380c21a94396940705a6021c81c92ff0011024e030801d00021a943969407001e0044169802302ba1e043d58903061a4cda000c06100520044169801d004600045a98845145e30ec0578093008202cc065c06105a61a9c0218f2f0285024e0308595010e561424f842328190006030802900220b4c00e802300da2d4c4228a2f187602bc00096b105ba0822014c061001e0044169801d004600a4352872d280e029c82b8c2702ba070c04983432d6a01f405884950579029e030879719e20e3407e808305aa4642014c061001e0044169801d004602b406580290cb6024c4218a2f1876010406d8ac1014e49e455f40db9d1a018206ccb0b01b214bc31440a7908628c451b8a01190228bc1d680d901b60c7405340d998762c2c57d8b390a5e328c0c240a7875a0eac4218a311476239c51b8a01190228bc06c9373014e2b84b258b0d1d4a05f431540d995be2bccb0f96371a15032e0308011001e0b4c00e802316a621145178c3b0052032c44887b92c1e1a9c5b481048197196c5a98845145e30ec51b8a010ac600441d18abf01962b04be28ab302fa051c24440cb80c20b4c0459193020900a6030801105a600740118b53108a28ec4738a2f187628c4640806d005232ac44887b901960f5cbed8d3126b62d0456040cb8f2e1a9c032402996a6211451c89e9145e30ec5188c8107560eb49b98abb1cb236e49f888fd04d20f0c14188f08047018419181c9032a049a007c0610022007401485ab0a56003c06580e30045003e030874301961a9409b819d1d2a4bfc017808305aa003c06c87cf0af5036603086a51d2a4bfc3a181370af6034e03087970d4e47c44508c00814b2a0c38f8afa80470184011801d01962d4c096809f815a027c4224023958e0184008801d0052029406c80410a5616ac32d80cb16a61d0c09680ad05a6211c5188a2f14762ad46408c3b11ce4dcc069889111261ee43048113081a008c67886a90d56206c1e880e905860a7c14d836681b31d0c35281370046035e1a1807c81a70eac1d68ab7014f248c06e8070814b018429585ab0e860d2c20682f710563a54a03802e80530184008801d0052032c5a9812d01d90236544871f164900a6030806d01960b4c01487970d4e0284045891f00ca58f423294ec80530184036874301960b4c01186a90d5608fc1e8822b2de615eca24972d25fe33fc1398428804701843a18e95280e4bfc01780fd01060b542bd401d80422b1c03080a5003a02349fb8b53108a28bc61d8a37140228c46408023015a004401493f1266e04cc1b4878104d2029c35687cf076232a41d195f324ce034c0338af281a720f417240a7815a029c0338af8814f02b4033808595f61894042402980c24fdc5a9884514623204008802927e10296030801d011a4fdc5a98845146232040118011010e1684052806105a65264099838b22da33a412190811b7e0c5409883f3062d024e03083312fc10236011801d01262b1c5a980a7011a3962053cb5329c6075c5188a37145e04e45008c3b157a2d4c9f882690c4a0e140728abe814b5f840304093804600745a9884714623204052886d02661e0404940a580c22d4c4238a3119020044a7197a5005304cc1b4808b005201f603082d300f902363c080931fc90206541872515f101f604580808053) (q (ReplayFast.packedGroup 6 0x8400080110012025c0078813000a029c4248a31188e4e7c099805f248a2ad2007c00f00220014021939f002200140048001017200b440980a7026603240448065002a050c01c8052802b204c053835f06c2093c02980370211003e0038009804200ac004400d813a003c57e4009958e00340028009002a001400880a701f621145178c3b1462320456080ab156e2c6455a93731246005a00ac0010022029c3968043002740e409b80b901ba00bc04480ae80132b1c002800d00220024404872d025e1f3c1cd891101a605143004009800a21140068001145e30ec0088013017200b435280110e5a1e5c00a810101120022009c15b0f0203b2007c87110da03bc80c400d801a003c0098ac7108a28c42a18a2f1a2e30ec64080d9158221145178c3b015628c46409373146e280434c927918120eb400b4013801e0014008804101b5003e0068845000a003c0098ac6802f23f408d9336802721145178c3b146232049b98ac101562afc5178c3b146e280407b8a30801f28c46408c4700020044053800f10e20da44fd8132801f1e5c35391f1025e022c013800f003e113c09d84d701b9003655a800d006600140008011008602e40168ab7158e01044228a2f1876001400897c50c12004c30f9499003231fc3548490802721145178c3b002e004caf540178002082401d8efd07ad004e4228a2f1876004c51c80111476239c4f48a37140228c45048c8106664d8c0228b07164e0f5c58c86270d32376451e8cbd006a23743c5894b135a0a32009c00114e229cc534910514d900360198845147227a44908a37140228c464080050002004455a8043001a006c05c802d002e03c40238012802f162407e8016805b00b403380d4801b0014000800d158e011e55d8abf0002211451c8a3b11ce27a45178c3b146232045308045a6c605ac1554043807a1d140a081fd19e2022406f4013967e29e454a8b45165a2bc43768012807729c453983e114d900ce0028011025e00ec55a80050f2e04bc4228a2f1876000400880b9008603940198015158d00ce2c480fd0066041a00ac011002a2aea019c03300ce005a00ec01d0abd00ee02080ca806314c45ac402781ae024c053808b140a035a002c021000a00040038fe500b9001601d80050eae01bc0138ab480531ab43e78b6929321674088821909910096356801100021cdc06180b9008d00160118011014e001400587570dce00040a99661029228ba011c011004600a2005c6ad107a049c09840058016001c002400b8016001600280011fce0542005c757000a00040188025008a002c0248843004e28c45178a6715f22bec5418af32fd2015a024c001000a2c0c54a8b37167e29e40af8b132de234ec8b58691081210040358063146228dc517929713e2238c5008d170d8a42bc9408c1301762d92022c0110116011403e804b0685011600280011fce075c51889f1147227a45178d17146e28044718c81188e00c4012804916062a5459b8b3f14f22cb458995e51a764dcc348843d282a2624a708401008a07ea012c0310eae00140008fe703ae28c451b8a2f140230ec012813927e209a40138b03010a2be2012c01101160094082804b8126090c07a4025800a00047f381d7146228e44f48c810ac600c40248b03152a2cdc59f8a79165a00943488fbf02d626249b9804b0cce045427791368093001402a40478f36039a014c0a7016e022c06e802901e900c6002800101723f9c00880a702724fc43c08369026a43a46df8029a70e0322002c05b000e0012013c53100220ccc42197a51d1228c41c28383188e32044c1924510da133c01388db135a24ac2a283db0205001601d802900ea1d5c0f8801100a201a40008843146228dc50089831902311c51780110666002c9228871008e04949b983830a8e21b403184cf10a24afc01388db000a1a748f589ad125600c427c804880eb158c3ab802903e200040379661146228dc6238c8113062804028853110e221b41348003248a40649b98063099e4afc1bc88f5022a47ac35d8401030e264c27986f1157d01460008a6716062be40288afa8093129c024406f802201a605080bf158d00a6014915680bb025c99b40299fca001c0144051863e01a2014c001012e00a2015c001012d00a60148fe50eae07c44228a2f0056011c02e8ac6808f2c2c0518b3e805700a455f80111fca211451c89e9124228dc50080e30f02150c0f88001014e017459b8a790f1e1e34348806f00564fc41b48385017623d4486804700a22cb2023c9b302d628cc03a8a0b0cce0474023406f8f1a000453c87810022029c06e802f021e022405d80b1015e048468389b3042601b459690b302d61184505405d80d22af2028c5891a0e03cc0598011014e01dc09e882b062a092c07f84170962088470083f480533f94011c0110002029c05480e3016e022c06e802f06c202241d995b68013029c0049499025500761dd83b301be019c0174019814e20c2000c0210022029c00c80230002001c01488c103722fd44158051011e0072028c5ab0a56031c74a8cf101ba020c0b981190d1a048c068401d80020044014801d014e00640118b53013e204a014c0110002029c00c802316a6204c0568847146202440148011014e00640118001010e014402e83ff20724efc06f4051803200440008007014e) (ReplayFast.packedGroup 5 0x7c60084003800b001200047f38061001e0014005815500023f9c0098009000e00540018847145e30ec5188c81001a004405380fb007e0da4560937310de02ac3c58071156d0056000800b1fce002400388471462320400780050e2a04dc3528ecb02b9004e006800b02b20012007c00f000e00243528e9500220374006800b000200fa007c00700160062006c007001600240028715000200440538012800f002c000800d000e3f9c6a8400d801600047f38d510016001456393f700120004512800d01023f9c0018847009a28e439289e92bba0cea006c00b000a4fdc004800100360044011802900da0092005c00b001203b43c08001012e3962005c00b0002001c006400b802a003c0008009001600140a98097245228c4623801d144a016400b8efd000601ea00ec75700121b9c0009229145e028c04b8ab514d23bf40018aba801f003c00ac0010019003e00287150022054c01380eb00da026a005c00f002a002c03f4017800a0004537872314c9002e0048011014e002c00b4015801e000404b8d510002054c00a8efd14c1005e00080090dce00143ab8153245228bc0518abd0e462b8200ac009009e2aea007c0010046003604b8d50801300140088009001a033438f871d017a03040218017019d0036008800d0002003c0038015007e3a449144015801e001400080111fce002438a80a7002a04cc7488846801f0034409800f0a6200240088001012e029c0164017801a204c29880090022000404b803d014e00ac98d80b0801f0044004804315690036010800f00121ae40028001003e3f9c0478017003200744238db3146228bc1c28c47190230ec006401d803a001200cc0050e2a000400886a7021a1e5c74a891f01ba00bc05c8116802f001400f800f011e00047f380090062004400280a5011e002405388471462311c640887110da0da43c080170032001438a80010022029c02f825f0a9a050c1fb8112806300440028715014e1a9c08687970116028401380db1d2a247c8f8806d01d200bc1618ae301323e5c039402da4520acc518805f1902383c099402b800a1c54008809300f2025200fc001001e002401e80050e2a004405392291462311c6408ab510e20da405888e10225007646f8b3e8033046405883d100ce038200bc6a9123d003e0078009000a1c54000801100863f9c04780b5084205bc0468847002a00742878ccd023d0056044810b19e203e2007c009000a1c540008011014e040403c80890265000e4238a311902311c00280110eae009c001901910e221b401884cf0d7e51ba004c223000b))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441008 : (runProg 6 (evenMask 217) (s2441008,get4 s2441008 0) p2441008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h27 h32 h44 h46 h58 h59 h61 h64 h91 h105 h120 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2441008 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2894 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z977,Z3789,Z977,Z977⟩,Z1701,Z2378⟩,⟨⟨Z457,(R (R Z3205 u122 122) u125 125),Z457,Z457⟩,⟨Z1105,Z4036,Z1105,Z1105⟩,Z1833,Z2477⟩,⟨⟨Z619,Z3385,Z619,Z619⟩,⟨Z1312,Z4121,Z1312,Z1312⟩,(R u71 Z1991 71),Z2630⟩,⟨⟨(R u1 Z798 1),Z3620,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1494 32),(R Z2219 u105 105),Z2753⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2911 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z997,Z3833,Z997,Z997⟩,Z1733,Z2395⟩,⟨⟨Z507,Z3246,Z507,Z507⟩,⟨(R u71 Z1146 71),Z4054,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1866,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z667 70),Z3437,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1395,Z4139,Z1395,Z1395⟩,(R u120 Z2040 120),Z2657⟩,⟨⟨Z840,Z3660,Z840,Z840⟩,(R Z1533 u96 96),Z2262,Z2785⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3052,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1037,Z3873,Z1037,Z1037⟩,(R Z1769 u3 3),Z2419⟩,⟨⟨Z554,(R u120 Z3298 120),Z554,Z554⟩,⟨(R u120 Z1202 120),(R (R Z4072 u27 27) u91 91),(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1902 u69 69),Z2560⟩,⟨⟨(R u7 Z701 7),Z3512,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1451 u61 61),Z4159,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2086,(R u120 Z2684 120)⟩,⟨⟨Z878,Z3710,Z878,Z878⟩,(R u32 Z1588 32),(R (R Z2297 u46 46) u61 61),Z2820⟩⟩,⟨⟨⟨Z424,(R Z3099 u122 122),Z424,Z424⟩,⟨(R u6 Z1071 6),(R (R Z4017 u27 27) u91 91),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1799,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z577,Z3333,Z577,Z577⟩,⟨Z1275,Z4103,Z1275,Z1275⟩,(R u70 Z1949 70),(R Z2591 u122 122)⟩,⟨⟨Z746,Z3557,Z746,Z746⟩,(R Z1477 u125 125),(R Z2169 u122 122),Z2713⟩,⟨⟨Z925,Z3757,Z925,Z925⟩,(R u1 Z1655 1),Z2358,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2899 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z3803,Z981,Z981⟩,Z1710,Z2382⟩,⟨⟨Z466,(R Z3210 u122 122),Z466,Z466⟩,⟨(R u7 Z1118 7),Z4040,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1839,Z2485⟩,⟨⟨(R Z628 u69 69),Z3412,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1320 u122 122),Z4125,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1999 71),Z2641⟩,⟨⟨(R u1 Z809 1),Z3633,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1500,Z2250,Z2761⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z3840,Z1001,Z1001⟩,(R Z1743 u66 66),Z2401⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3256,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u71 Z1153 71),Z4058,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1876 u5 5),(R u121 Z2522 121)⟩,⟨⟨(R u70 Z674 70),Z3445,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1421,Z4144,Z1421,Z1421⟩,(R u120 Z2051 120),Z2667⟩,⟨⟨Z850,Z3666,Z850,Z850⟩,(R u32 Z1538 32),Z2266,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1045,Z3877,Z1045,Z1045⟩,Z1777,Z2424⟩,⟨⟨Z560,(R u120 Z3307 120),Z560,Z560⟩,⟨(R u57 Z1225 57),Z4078,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1915 6),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z714 71),Z3522,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1455,Z4166,Z1455,Z1455⟩,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2688⟩,⟨⟨Z886,Z3716,Z886,Z886⟩,(R u32 Z1599 32),(R Z2302 u61 61),(R Z2829 u56 56)⟩⟩,⟨⟨⟨Z433,(R Z3104 u122 122),Z433,Z433⟩,⟨(R u6 Z1077 6),Z4022,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1811,Z2463⟩,⟨⟨Z590,Z3341,Z590,Z590⟩,⟨(R Z1292 u58 58),Z4107,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1958,Z2597⟩,⟨⟨(R u32 Z755 32),Z3566,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1481,(R (R Z2193 u44 44) u59 59),(R Z2726 u61 61)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3762,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R u65 Z1670 65),Z2362,Z2847⟩⟩⟩,⟨⟨⟨⟨Z141,(R u120 Z2903 120),Z141,Z141⟩,⟨Z987,Z3811,Z987,Z987⟩,Z1720,Z2386⟩,⟨⟨(R Z473 u66 66),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1126 7),Z4045,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1846,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z635 6),Z3418,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u32 Z1387 32),Z4130,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u71 Z2004 71),Z2645⟩,⟨⟨(R u65 Z824 65),Z3644,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,Z2254,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,Z3859,Z1013,Z1013⟩,Z1748,Z2410⟩,⟨⟨Z529,(R Z3260 u125 125),Z529,Z529⟩,⟨Z1163,(R (R Z4063 u27 27) u91 91),Z1163,Z1163⟩,Z1884,(R u121 Z2529 121)⟩,⟨⟨Z682,Z3483,Z682,Z682⟩,⟨(R (R Z1426 u91 91) u96 96),Z4148,(R (R Z1426 u91 91) u96 96),(R (R Z1426 u91 91) u96 96)⟩,(R u57 Z2070 57),Z2676⟩,⟨⟨Z860,Z3689,Z860,Z860⟩,Z1550,Z2270,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3085,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1054 u69 69),Z3881,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1784,Z2430⟩,⟨⟨Z567,Z3319,Z567,Z567⟩,⟨(R Z1237 u27 27),Z4082,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R Z1926 u46 46),Z2573⟩,⟨⟨(R u71 Z723 71),Z3542,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1460,Z2156,(R u120 Z2692 120)⟩,⟨⟨(R Z895 u66 66),Z3722,(R Z895 u66 66),(R Z895 u66 66)⟩,(R (R u32 Z1611 32) u64 64),Z2317,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1091 70),Z4026,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1824 u44 44),Z2469⟩,⟨⟨(R Z602 u5 5),Z3372,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1296,Z4112,Z1296,Z1296⟩,(R u7 Z1968 7),(R Z2618 u59 59)⟩,⟨⟨Z772,Z3589,Z772,Z772⟩,(R u32 Z1485 32),Z2201,Z2739⟩,⟨⟨Z951,Z3776,Z951,Z951⟩,(R u65 Z1682 65),Z2367,(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨⟨Z187,(R u120 Z2907 120),Z187,Z187⟩,⟨Z992,Z3818,Z992,Z992⟩,Z1725,Z2390⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R (R Z3237 u59 59) u61 61),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1132,Z4049,Z1132,Z1132⟩,Z1850,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z647 6),Z3427,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1391,Z4134,Z1391,Z1391⟩,Z2022,Z2650⟩,⟨⟨(R u65 Z832 65),Z3653,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1528 u96 96),Z2258,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u121 Z3036 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z3863,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1754,Z2414⟩,⟨⟨(R Z550 u44 44),(R u120 Z3292 120),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1186 u8 8) u56 56),(R (R Z4068 u27 27) u91 91),(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,Z1892,Z2541⟩,⟨⟨(R u7 Z694 7),Z3500,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1434,Z4153,Z1434,Z1434⟩,(R u57 Z2078 57),(R u120 Z2680 120)⟩,⟨⟨Z872,Z3696,Z872,Z872⟩,(R (R Z1582 u91 91) u96 96),Z2274,Z2806⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3095,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1060 6),Z3885,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1795 u67 67),Z2434⟩,⟨⟨Z572,Z3325,Z572,Z572⟩,⟨(R u121 Z1260 121),Z4087,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1941 70),Z2583⟩,⟨⟨(R u71 Z730 71),Z3548,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,(R Z2165 u105 105),Z2703⟩,⟨⟨Z902,Z3737,Z902,Z902⟩,(R u1 Z1644 1),(R (R Z2327 u105 105) u125 125),(R u120 Z2838 120)⟩⟩,⟨⟨⟨Z450,Z3198,Z450,Z450⟩,⟨(R u70 Z1099 70),Z4031,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1828,Z2473⟩,⟨⟨Z612,Z3378,Z612,Z612⟩,⟨Z1301,Z4116,Z1301,Z1301⟩,(R u7 Z1976 7),Z2624⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3613,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1490,Z2215,(R Z2748 u125 125)⟩,⟨⟨Z964,Z3783,Z964,Z964⟩,Z1695,Z2372,(R u120 Z2890 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2896 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z978,Z3791,Z978,Z978⟩,Z1704,Z2379⟩,⟨⟨Z459,(R (R Z3206 u122 122) u125 125),Z459,Z459⟩,⟨Z1110,Z4037,Z1110,Z1110⟩,Z1836,Z2482⟩,⟨⟨Z622,Z3386,Z622,Z622⟩,⟨(R Z1317 u122 122),Z4122,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1993 71),Z2638⟩,⟨⟨(R u1 Z802 1),Z3623,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1496 32),(R Z2220 u105 105),Z2758⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2926 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z998,Z3835,Z998,Z998⟩,Z1736,Z2396⟩,⟨⟨Z513,Z3247,Z513,Z513⟩,⟨(R u71 Z1148 71),Z4055,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1869,Z2511⟩,⟨⟨(R u70 Z668 70),Z3439,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1415,Z4140,Z1415,Z1415⟩,(R u120 Z2043 120),Z2661⟩,⟨⟨Z845,Z3661,Z845,Z845⟩,Z1534,Z2263,Z2786⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1039,Z3874,Z1039,Z1039⟩,Z1773,Z2420⟩,⟨⟨Z556,(R u120 Z3301 120),Z556,Z556⟩,⟨(R (R Z1210 u72 72) u96 96),(R (R Z4074 u27 27) u91 91),(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,Z1905,(R Z2562 u58 58)⟩,⟨⟨(R u7 Z703 7),Z3517,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1452 u61 61),Z4160,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2117,(R u120 Z2685 120)⟩,⟨⟨Z880,Z3712,Z880,Z880⟩,(R u32 Z1590 32),(R (R Z2299 u46 46) u61 61),Z2821⟩⟩,⟨⟨⟨Z425,(R Z3100 u122 122),Z425,Z425⟩,⟨(R u6 Z1073 6),Z4018,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1800,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z578,Z3335,Z578,Z578⟩,⟨Z1277,Z4104,Z1277,Z1277⟩,(R u70 Z1950 70),(R Z2592 u122 122)⟩,⟨⟨(R u32 Z749 32),Z3560,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1478 u125 125),Z2170,(R Z2721 u61 61)⟩,⟨⟨Z928,Z3758,Z928,Z928⟩,(R u1 Z1656 1),Z2359,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2900 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z3806,Z982,Z982⟩,(R Z1715 u2 2),Z2383⟩,⟨⟨(R Z468 u66 66),Z3211,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1120 7),Z4041,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1840,Z2486⟩,⟨⟨(R Z630 u69 69),Z3413,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1321 u122 122),Z4126,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2000 71),Z2642⟩,⟨⟨(R u1 Z811 1),Z3635,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1512,Z2251,Z2762⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z2936 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,Z3841,Z1002,Z1002⟩,(R Z1744 u66 66),Z2404⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3257,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R u71 Z1155 71),Z4060,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z676 70),Z3446,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1422 u91 91) u96 96),Z4145,(R (R Z1422 u91 91) u96 96),(R (R Z1422 u91 91) u96 96)⟩,(R u120 Z2054 120),(R Z2672 u56 56)⟩,⟨⟨Z854,Z3668,Z854,Z854⟩,(R u32 Z1543 32),Z2267,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1048,Z3878,Z1048,Z1048⟩,Z1778,Z2425⟩,⟨⟨Z561,(R Z3313 u96 96),Z561,Z561⟩,⟨(R u57 Z1226 57),Z4079,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1918 6),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3524,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1456,Z4167,Z1456,Z1456⟩,(R (R Z2141 u44 44) u58 58),Z2689⟩,⟨⟨Z889,Z3718,Z889,Z889⟩,(R u32 Z1601 32),Z2304,(R Z2830 u56 56)⟩⟩,⟨⟨⟨Z434,Z3158,Z434,Z434⟩,⟨Z1079,Z4023,Z1079,Z1079⟩,Z1818,Z2464⟩,⟨⟨Z596,Z3351,Z596,Z596⟩,⟨(R Z1293 u58 58),Z4108,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1962 7),Z2600⟩,⟨⟨(R u32 Z758 32),Z3568,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1482 32),(R (R Z2194 u44 44) u59 59),Z2729⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3763,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R u65 Z1673 65),Z2363,Z2849⟩⟩⟩,⟨⟨⟨⟨Z161,(R u120 Z2904 120),Z161,Z161⟩,⟨Z988,Z3813,Z988,Z988⟩,Z1721,Z2387⟩,⟨⟨Z474,(R (R (R Z3234 u59 59) u61 61) u64 64),Z474,Z474⟩,⟨(R u7 Z1127 7),Z4046,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1847,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z638 6),Z3420,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u32 Z1388 32),Z4131,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2005,Z2646⟩,⟨⟨(R u65 Z826 65),Z3645,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1517,Z2255,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u121 Z3026 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1019,Z3860,Z1019,Z1019⟩,Z1749,Z2411⟩,⟨⟨Z532,(R Z3261 u125 125),Z532,Z532⟩,⟨Z1164,(R (R Z4065 u27 27) u91 91),Z1164,Z1164⟩,Z1886,(R u121 Z2531 121)⟩,⟨⟨Z686,Z3488,Z686,Z686⟩,⟨Z1428,Z4150,Z1428,Z1428⟩,(R u57 Z2072 57),Z2677⟩,⟨⟨Z863,Z3690,Z863,Z863⟩,Z1575,Z2271,Z2796⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3086,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1055 u69 69),Z3882,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1786,Z2431⟩,⟨⟨Z568,Z3320,Z568,Z568⟩,⟨(R u121 Z1249 121),Z4083,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1935 70),Z2577⟩,⟨⟨(R u71 Z726 71),Z3545,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,Z2158,Z2693⟩,⟨⟨(R Z896 u66 66),Z3724,(R Z896 u66 66),(R Z896 u66 66)⟩,(R (R u32 Z1612 32) u64 64),(R (R Z2323 u105 105) u125 125),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1093 70),Z4027,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1825 u44 44),Z2470⟩,⟨⟨Z607,Z3373,Z607,Z607⟩,⟨Z1297,Z4113,Z1297,Z1297⟩,(R u7 Z1971 7),(R Z2619 u59 59)⟩,⟨⟨Z778,Z3591,Z778,Z778⟩,Z1486,Z2202,Z2742⟩,⟨⟨Z952,Z3778,Z952,Z952⟩,(R u65 Z1685 65),Z2368,(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u120 Z2908 120),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z993,Z3823,Z993,Z993⟩,Z1727,Z2392⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3243,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1139 71),Z4051,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1851,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z650 6),Z3430,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u32 Z1392 32),Z4135,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R (R Z2034 u8 8) u56 56),Z2651⟩,⟨⟨(R u65 Z834 65),Z3654,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1529 u96 96),Z2259,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u121 Z3037 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3864,Z1032,Z1032⟩,Z1760,Z2415⟩,⟨⟨(R Z551 u44 44),Z3293,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1190,(R (R Z4069 u27 27) u91 91),Z1190,Z1190⟩,Z1895,Z2547⟩,⟨⟨(R u7 Z695 7),Z3501,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1440,Z4155,Z1440,Z1440⟩,(R u57 Z2080 57),Z2681⟩,⟨⟨Z873,Z3703,Z873,Z873⟩,(R (R Z1583 u91 91) u96 96),Z2275,Z2817⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3096,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1063 6),Z3886,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1796 u67 67),Z2435⟩,⟨⟨Z574,Z3327,Z574,Z574⟩,⟨(R u121 Z1261 121),Z4088,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1944 70),Z2586⟩,⟨⟨(R u71 Z732 71),Z3550,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1471,(R (R Z2166 u105 105) u122 122),Z2704⟩,⟨⟨Z905,Z3739,Z905,Z905⟩,(R u1 Z1647 1),(R (R Z2328 u105 105) u125 125),(R u120 Z2839 120)⟩⟩,⟨⟨⟨Z451,Z3199,Z451,Z451⟩,⟨(R u70 Z1100 70),Z4032,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1829,Z2474⟩,⟨⟨Z613,Z3380,Z613,Z613⟩,⟨Z1306,Z4117,Z1306,Z1306⟩,(R u7 Z1977 7),Z2625⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3615,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1491,Z2216,(R Z2750 u125 125)⟩,⟨⟨Z973,Z3784,Z973,Z973⟩,Z1696,Z2374,(R u120 Z2891 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2897 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z979,Z3793,Z979,Z979⟩,Z1705,Z2380⟩,⟨⟨Z460,(R (R Z3207 u122 122) u125 125),Z460,Z460⟩,⟨(R u7 Z1113 7),Z4038,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1837,Z2483⟩,⟨⟨Z625,Z3388,Z625,Z625⟩,⟨(R Z1318 u122 122),Z4123,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1994 71),Z2639⟩,⟨⟨(R u1 Z804 1),Z3627,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1497 32),Z2221,Z2759⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z2927 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z999,Z3837,Z999,Z999⟩,(R Z1741 u66 66),Z2398⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3254,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u71 Z1150 71),Z4056,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1874 u5 5),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z670 70),Z3441,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1416,Z4141,Z1416,Z1416⟩,(R u120 Z2045 120),Z2662⟩,⟨⟨Z847,Z3663,Z847,Z847⟩,(R u32 Z1536 32),Z2264,Z2787⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1041,Z3875,Z1041,Z1041⟩,Z1774,Z2421⟩,⟨⟨Z557,Z3302,Z557,Z557⟩,⟨Z1216,(R (R Z4075 u27 27) u91 91),Z1216,Z1216⟩,(R u6 Z1909 6),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z704 7),Z3519,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1453 u61 61),Z4161,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2126,(R u120 Z2686 120)⟩,⟨⟨Z882,Z3713,Z882,Z882⟩,(R u32 Z1593 32),(R (R Z2300 u46 46) u61 61),Z2823⟩⟩,⟨⟨⟨Z428,(R Z3101 u122 122),Z428,Z428⟩,⟨(R u6 Z1074 6),Z4020,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1805,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z579,Z3337,Z579,Z579⟩,⟨Z1286,Z4105,Z1286,Z1286⟩,(R u70 Z1951 70),(R Z2593 u122 122)⟩,⟨⟨(R u32 Z751 32),Z3563,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1479 u125 125),Z2181,(R Z2722 u61 61)⟩,⟨⟨Z931,Z3759,Z931,Z931⟩,(R u1 Z1659 1),Z2360,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2901 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,Z3809,Z985,Z985⟩,(R Z1716 u2 2),Z2384⟩,⟨⟨(R Z469 u66 66),Z3231,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1122 7),Z4042,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1841,Z2487⟩,⟨⟨(R Z631 u69 69),Z3415,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1375,Z4127,Z1375,Z1375⟩,(R u71 Z2002 71),Z2643⟩,⟨⟨Z814,Z3641,Z814,Z814⟩,Z1513,Z2252,Z2770⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z2938 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,Z3854,Z1003,Z1003⟩,(R Z1745 u66 66),Z2408⟩,⟨⟨Z527,(R Z3258 u125 125),Z527,Z527⟩,⟨(R u71 Z1156 71),Z4061,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1881,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z677 70),Z3469,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1423 u91 91) u96 96),Z4146,(R (R Z1423 u91 91) u96 96),(R (R Z1423 u91 91) u96 96)⟩,(R Z2059 u72 72),(R u120 Z2674 120)⟩,⟨⟨Z856,Z3670,Z856,Z856⟩,(R u32 Z1544 32),Z2268,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3083,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1051 u69 69),Z3879,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1780,Z2427⟩,⟨⟨Z563,Z3317,Z563,Z563⟩,⟨(R u57 Z1234 57),Z4080,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1921 6),Z2570⟩,⟨⟨(R u71 Z720 71),Z3531,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u120 Z2690 120)⟩,⟨⟨(R Z892 u66 66),Z3719,(R Z892 u66 66),(R Z892 u66 66)⟩,(R (R u32 Z1609 32) u64 64),Z2306,(R Z2831 u56 56)⟩⟩,⟨⟨⟨Z437,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z437,Z437⟩,⟨(R u70 Z1086 70),Z4024,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1820 u44 44),Z2466⟩,⟨⟨Z599,Z3352,Z599,Z599⟩,⟨(R Z1294 u58 58),Z4110,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1965 7),(R Z2615 u59 59)⟩,⟨⟨(R Z761 u8 8),Z3569,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u32 Z1483 32),(R (R Z2195 u44 44) u59 59),Z2736⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3773,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u65 Z1676 65),Z2365,Z2850⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u120 Z2905 120),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z989,Z3816,Z989,Z989⟩,Z1722,Z2388⟩,⟨⟨Z478,(R (R Z3235 u61 61) u64 64),Z478,Z478⟩,⟨(R u7 Z1129 7),Z4047,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1848,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z641 6),Z3422,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1389,Z4132,Z1389,Z1389⟩,Z2011,Z2647⟩,⟨⟨(R u65 Z828 65),Z3651,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1525,Z2256,(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u121 Z3027 121),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1022,Z3861,Z1022,Z1022⟩,Z1751,Z2412⟩,⟨⟨Z538,(R Z3263 u125 125),Z538,Z538⟩,⟨(R u32 Z1168 32),(R (R Z4066 u27 27) u91 91),(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1889,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z688 7),Z3491,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1429,Z4151,Z1429,Z1429⟩,(R u57 Z2074 57),(R u120 Z2678 120)⟩,⟨⟨(R Z866 u2 2),Z3691,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1576,Z2272,Z2797⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3087,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1056 u69 69),Z3883,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1789,Z2432⟩,⟨⟨Z569,Z3321,Z569,Z569⟩,⟨(R u121 Z1251 121),Z4084,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1938 70),Z2579⟩,⟨⟨(R u71 Z727 71),Z3546,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1465,Z2161,Z2697⟩,⟨⟨(R Z897 u66 66),Z3733,(R Z897 u66 66),(R Z897 u66 66)⟩,(R (R u32 Z1613 32) u64 64),(R (R Z2325 u105 105) u125 125),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R Z446 u2 2),(R (R (R Z3183 u46 46) u58 58) u61 61),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1095 70),Z4029,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1826,Z2471⟩,⟨⟨Z609,Z3375,Z609,Z609⟩,⟨Z1298,Z4114,Z1298,Z1298⟩,(R u7 Z1973 7),(R Z2620 u59 59)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3593,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1487,Z2204,Z2745⟩,⟨⟨Z954,Z3780,Z954,Z954⟩,(R Z1687 u105 105),Z2369,(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u120 Z2909 120),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z994,Z3824,Z994,Z994⟩,Z1730,Z2393⟩,⟨⟨Z501,Z3244,Z501,Z501⟩,⟨(R u71 Z1142 71),Z4052,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z661 70),Z3433,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u32 Z1393 32),Z4137,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R (R Z2035 u8 8) u56 56),Z2655⟩,⟨⟨(R u65 Z835 65),Z3656,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1530 u96 96),Z2260,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u121 Z3039 121),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1034,Z3866,Z1034,Z1034⟩,Z1763,Z2416⟩,⟨⟨(R Z552 u44 44),(R u120 Z3295 120),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u120 Z1193 120),(R (R Z4070 u27 27) u91 91),(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1900 u69 69),Z2551⟩,⟨⟨(R u7 Z697 7),Z3505,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1445,Z4156,Z1445,Z1445⟩,(R u57 Z2081 57),Z2682⟩,⟨⟨Z875,Z3707,Z875,Z875⟩,(R Z1584 u96 96),Z2276,Z2818⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3097,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1067 6),Z4015,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1797 u67 67),Z2444⟩,⟨⟨Z575,Z3328,Z575,Z575⟩,⟨(R Z1263 u91 91),Z4089,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u70 Z1946 70),(R Z2588 u122 122)⟩,⟨⟨Z735,Z3553,Z735,Z735⟩,Z1475,(R (R Z2167 u105 105) u122 122),Z2706⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3754,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u1 Z1650 1),Z2356,(R u120 Z2840 120)⟩⟩,⟨⟨⟨Z453,Z3200,Z453,Z453⟩,⟨(R u70 Z1102 70),(R (R Z4033 u27 27) u91 91),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1830,Z2475⟩,⟨⟨Z616,Z3382,Z616,Z616⟩,⟨Z1307,Z4118,Z1307,Z1307⟩,(R u7 Z1978 7),Z2627⟩,⟨⟨Z792,Z3616,Z792,Z792⟩,(R u32 Z1492 32),(R Z2217 u105 105),(R Z2751 u125 125)⟩,⟨⟨Z975,Z3786,Z975,Z975⟩,Z1698,Z2376,(R u120 Z2892 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u120 Z2898 120),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z980,Z3801,Z980,Z980⟩,Z1707,Z2381⟩,⟨⟨Z463,(R (R Z3209 u122 122) u125 125),Z463,Z463⟩,⟨(R u7 Z1116 7),Z4039,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1838,Z2484⟩,⟨⟨(R Z627 u69 69),Z3390,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1319 u122 122),Z4124,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1997 71),Z2640⟩,⟨⟨(R u1 Z806 1),Z3632,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,(R Z2222 u105 105),Z2760⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 Z2928 57),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1000,Z3839,Z1000,Z1000⟩,(R Z1742 u66 66),Z2399⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3255,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u71 Z1152 71),Z4057,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1875 u5 5),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z673 70),Z3443,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1417,Z4142,Z1417,Z1417⟩,(R u120 Z2049 120),Z2663⟩,⟨⟨Z849,Z3665,Z849,Z849⟩,(R u32 Z1537 32),Z2265,Z2788⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1043,Z3876,Z1043,Z1043⟩,Z1775,Z2422⟩,⟨⟨Z559,(R u120 Z3304 120),Z559,Z559⟩,⟨(R u57 Z1223 57),(R (R Z4076 u27 27) u91 91),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1912 6),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z706 7),Z3521,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1454 u61 61),Z4165,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2687⟩,⟨⟨Z884,Z3715,Z884,Z884⟩,(R u32 Z1595 32),(R (R Z2301 u46 46) u61 61),Z2824⟩⟩,⟨⟨⟨Z431,(R Z3102 u122 122),Z431,Z431⟩,⟨(R u6 Z1076 6),Z4021,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1806,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z580,Z3339,Z580,Z580⟩,⟨(R Z1291 u58 58),Z4106,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1952,Z2594⟩,⟨⟨Z752,Z3564,Z752,Z752⟩,(R Z1480 u125 125),(R (R Z2191 u44 44) u59 59),(R Z2725 u61 61)⟩,⟨⟨Z937,Z3760,Z937,Z937⟩,Z1661,Z2361,Z2846⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u120 Z2902 120),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z986,Z3810,Z986,Z986⟩,(R Z1718 u2 2),Z2385⟩,⟨⟨(R Z472 u66 66),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1124 7),Z4043,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1843,Z2488⟩,⟨⟨Z633,Z3417,Z633,Z633⟩,⟨(R u32 Z1386 32),Z4129,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u71 Z2003 71),Z2644⟩,⟨⟨(R u65 Z821 65),Z3642,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1514,Z2253,Z2771⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u121 Z2943 121),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1004,Z3858,Z1004,Z1004⟩,Z1746,Z2409⟩,⟨⟨Z528,(R Z3259 u125 125),Z528,Z528⟩,⟨Z1158,Z4062,Z1158,Z1158⟩,Z1883,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z679 70),Z3472,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1424 u91 91) u96 96),Z4147,(R (R Z1424 u91 91) u96 96),(R (R Z1424 u91 91) u96 96)⟩,(R u57 Z2067 57),Z2675⟩,⟨⟨Z858,Z3677,Z858,Z858⟩,Z1549,Z2269,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3084,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1053 u69 69),Z3880,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1783,Z2429⟩,⟨⟨Z566,Z3318,Z566,Z566⟩,⟨(R u57 Z1235 57),Z4081,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1924 6),Z2571⟩,⟨⟨(R u71 Z721 71),Z3534,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1459,Z2154,(R u120 Z2691 120)⟩,⟨⟨(R Z894 u66 66),Z3721,(R Z894 u66 66),(R Z894 u66 66)⟩,(R (R u32 Z1610 32) u64 64),Z2311,(R u120 Z2833 120)⟩⟩,⟨⟨⟨Z440,(R (R (R Z3180 u58 58) u61 61) u64 64),Z440,Z440⟩,⟨(R u70 Z1089 70),Z4025,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1823 u44 44),Z2467⟩,⟨⟨(R Z601 u5 5),Z3353,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1295 u58 58),Z4111,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1967 7),(R Z2616 u59 59)⟩,⟨⟨Z769,Z3570,Z769,Z769⟩,(R u32 Z1484 32),(R Z2196 u59 59),Z2738⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3775,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u65 Z1679 65),Z2366,Z2858⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u120 Z2906 120),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z990,Z3817,Z990,Z990⟩,Z1724,Z2389⟩,⟨⟨Z481,(R (R Z3236 u59 59) u64 64),Z481,Z481⟩,⟨(R u7 Z1130 7),(R (R Z4048 u27 27) u91 91),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1849,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z644 6),Z3424,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1390,Z4133,Z1390,Z1390⟩,Z2016,Z2649⟩,⟨⟨(R u65 Z830 65),Z3652,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,Z2257,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u121 Z3028 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z3862,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1752,Z2413⟩,⟨⟨Z548,Z3291,Z548,Z548⟩,⟨(R u32 Z1174 32),(R (R Z4067 u27 27) u91 91),(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1890,Z2537⟩,⟨⟨(R u7 Z691 7),Z3495,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1431,Z4152,Z1431,Z1431⟩,(R u57 Z2076 57),(R u120 Z2679 120)⟩,⟨⟨(R Z868 u2 2),Z3692,(R Z868 u2 2),(R Z868 u2 2)⟩,(R (R Z1581 u91 91) u96 96),Z2273,Z2804⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3088,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z3884,Z1057,Z1057⟩,(R Z1794 u67 67),Z2433⟩,⟨⟨Z570,Z3323,Z570,Z570⟩,⟨(R u121 Z1252 121),Z4085,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1940 70),Z2580⟩,⟨⟨(R u71 Z729 71),Z3547,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1466,(R (R Z2164 u105 105) u122 122),Z2700⟩,⟨⟨Z898,Z3735,Z898,Z898⟩,Z1640,(R Z2326 u125 125),(R u120 Z2837 120)⟩⟩,⟨⟨⟨Z448,(R (R (R Z3184 u46 46) u58 58) u64 64),Z448,Z448⟩,⟨(R u70 Z1097 70),Z4030,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1827,Z2472⟩,⟨⟨Z610,Z3376,Z610,Z610⟩,⟨Z1300,Z4115,Z1300,Z1300⟩,(R u7 Z1974 7),Z2623⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3596,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1488,Z2214,(R Z2747 u125 125)⟩,⟨⟨Z963,Z3782,Z963,Z963⟩,Z1693,Z2371,(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u120 Z2910 120),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z995,Z3830,Z995,Z995⟩,Z1731,Z2394⟩,⟨⟨Z504,Z3245,Z504,Z504⟩,⟨(R u71 Z1144 71),Z4053,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1860,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z664 70),Z3434,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u32 Z1394 32),Z4138,(R u32 Z1394 32),(R u32 Z1394 32)⟩,Z2038,Z2656⟩,⟨⟨(R u65 Z837 65),Z3658,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1531 u96 96),Z2261,Z2784⟩⟩,⟨⟨⟨Z368,(R Z3050 u91 91),Z368,Z368⟩,⟨Z1035,Z3868,Z1035,Z1035⟩,(R Z1768 u3 3),Z2418⟩,⟨⟨(R Z553 u44 44),Z3296,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u120 Z1196 120),(R (R Z4071 u27 27) u91 91),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1901 u69 69),Z2553⟩,⟨⟨(R u7 Z700 7),Z3509,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1450 u61 61),Z4157,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2083 57),Z2683⟩,⟨⟨Z876,Z3708,Z876,Z876⟩,(R (R Z1585 u91 91) u96 96),Z2289,Z2819⟩⟩,⟨⟨⟨Z421,Z3098,Z421,Z421⟩,⟨(R u6 Z1069 6),Z4016,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1798 u67 67),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z576,Z3331,Z576,Z576⟩,⟨Z1269,Z4102,Z1269,Z1269⟩,(R u70 Z1947 70),(R Z2589 u122 122)⟩,⟨⟨Z739,Z3555,Z739,Z739⟩,(R Z1476 u125 125),(R (R Z2168 u105 105) u122 122),Z2712⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3756,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u1 Z1653 1),Z2357,(R u120 Z2841 120)⟩⟩,⟨⟨⟨Z454,Z3204,Z454,Z454⟩,⟨(R u70 Z1103 70),Z4034,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1832,Z2476⟩,⟨⟨Z618,Z3384,Z618,Z618⟩,⟨Z1309,Z4120,Z1309,Z1309⟩,(R u71 Z1988 71),Z2629⟩,⟨⟨(R u1 Z795 1),Z3619,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1493 32),(R Z2218 u105 105),(R Z2752 u125 125)⟩,⟨⟨Z976,Z3787,Z976,Z976⟩,Z1699,Z2377,(R u120 Z2893 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441008 ok2441008)
