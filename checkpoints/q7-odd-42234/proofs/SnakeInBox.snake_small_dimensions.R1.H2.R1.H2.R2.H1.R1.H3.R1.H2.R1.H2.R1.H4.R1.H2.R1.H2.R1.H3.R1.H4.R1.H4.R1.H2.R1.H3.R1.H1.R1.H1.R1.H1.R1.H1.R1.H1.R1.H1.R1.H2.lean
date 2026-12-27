import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178765) (lf 286739) (lf 286739)) (node (lf 3288703013) (lf 131955757547606) (lf 3288703013) (lf 3288703013)) (lf 1035945575462789314) (lf 9076870068535266164902)) (node (node (lf 47830836387863) (lf 3547567) (lf 47830836387863) (lf 47830836387863)) (lf 31339638464533) (lf 14966972619) (lf 130307900350669)) (node (node (lf 6375596055) (lf 3375473) (lf 6375596055) (lf 6375596055)) (lf 35738221977645) (lf 136903762043033) (lf 141303419363561)) (node (node (lf 1026919682362613922) (lf 128654940913716) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 106115557105825) (lf 123710025179345) (lf 8523735135))) (node (node (node (lf 630813) (lf 3227927) (lf 630813) (lf 630813)) (node (lf 1433647) (lf 139653278580836) (lf 1433647) (lf 1433647)) (lf 128107668906181) (lf 136904835899561)) (node (node (lf 88520954929301) (lf 3162443) (lf 88520954929301) (lf 88520954929301)) (lf 1515577) (lf 123709085573321) (lf 9298240007367613317292)) (node (node (lf 10625612834976808796184) (lf 3195259) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115557138605) (lf 9150593986187708924056) (lf 2023651)) (node (node (lf 126455515504802) (lf 2064508) (lf 126455515504802) (lf 126455515504802)) (lf 15235326147) (lf 15369789603) (lf 1153061708313116862))) (node (node (node (lf 10134659219) (lf 3309861) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 13893198019) (lf 130307900137643)) (node (node (lf 7969822186296669536392) (lf 3490135) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 1531274456545656852) (lf 140203907735787)) (node (node (lf 11208532131) (lf 116558433779736) (lf 11208532131) (lf 11208532131)) (lf 69823350956091) (lf 69825498701911) (lf 25233924152)) (node (node (lf 101716168319113) (lf 117660629778496) (lf 101716168319113) (lf 101716168319113)) (lf 117111747289283) (lf 130307497681093) (lf 141304224686273))) (node (node (node (lf 86321931657363) (lf 3375413) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 15906513101) (lf 59930565189677)) (node (node (lf 4093878293) (lf 3424613) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 122610110881943) (lf 9372026984762366017710)) (node (node (lf 55528894308389) (lf 125355600674856) (lf 55528894308389) (lf 55528894308389)) (lf 1144019321196232862) (lf 17114587351) (lf 1024107)) (node (node (lf 10994736874783114616866) (lf 136352864600136) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47834057990211) (lf 131407277777123) (lf 3227907)))) (node (node (node (node (lf 1597587) (lf 3293453) (lf 1597587) (lf 1597587)) (node (lf 7315365933) (lf 125359358771296) (lf 7315365933) (lf 7315365933)) (lf 1477224663142154308) (lf 128108608659657)) (node (node (lf 87421443301523) (lf 3293509) (lf 87421443301523) (lf 87421443301523)) (lf 1387139475112755220) (lf 16040845519) (lf 139104396091621)) (node (node (lf 14966595743) (lf 3482023) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 136903762026697) (lf 132507057856689)) (node (node (lf 25841275035683) (lf 139650057355316) (lf 25841275035683) (lf 25841275035683)) (lf 7121298999747529801888) (lf 123710025113761) (lf 1720444884026638398))) (node (node (node (lf 1679533) (lf 3473689) (lf 1679533) (lf 1679533)) (node (lf 3154468903) (lf 138553901154406) (lf 3154468903) (lf 3154468903)) (lf 8560262142083443769540) (lf 132506789159081)) (node (node (lf 88520954912905) (lf 3211601) (lf 88520954912905) (lf 88520954912905)) (lf 31339638497305) (lf 132505178579145) (lf 62129856929871)) (node (node (lf 123705863938201) (lf 3416479) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472861) (lf 14899822746) (lf 17114800375)) (node (node (lf 10920724719606218145800) (lf 116560715481146) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1613893) (lf 15772442819) (lf 141304359002337))) (node (node (node (lf 12013723795) (lf 3309863) (lf 12013723795) (lf 12013723795)) (lf 62125695688745) (lf 1679437) (lf 1071986469458690250)) (node (node (lf 1270046982769180699) (lf 3342685) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 136901614182553) (lf 14497259668) (lf 132507192058063)) (node (node (lf 11476983971) (lf 131951596797976) (lf 11476983971) (lf 11476983971)) (lf 11732696719070832476190) (lf 69825364418591) (lf 136905775456441)) (node (node (lf 128105521225897) (lf 128655746220096) (lf 128105521225897) (lf 128105521225897)) (lf 125907840344261) (lf 130307497435301) (lf 141303956119745))) (node (node (node (lf 117108525670547) (lf 3506485) (lf 117108525670547) (lf 117108525670547)) (lf 864788446912544936) (lf 5436465223) (lf 68727060930637)) (node (node (lf 10537361557) (lf 3359079) (lf 10537361557) (lf 10537361557)) (lf 855787295844221098) (lf 1108007568621101254) (lf 1974385)) (node (node (lf 95119098552483) (lf 136350717116456) (lf 95119098552483) (lf 95119098552483)) (lf 11806208975238779568176) (lf 140202699579599) (lf 876603)) (node (node (lf 129204227498147) (lf 123159530176596) (lf 129204227498147) (lf 129204227498147)) (lf 12027736546106405347394) (lf 131407277777095) (lf 3350935)))) (node (node (node (node (lf 40134926082057) (lf 3244303) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218155) (lf 136354475212896) (lf 15906218155) (lf 15906218155)) (lf 119310502125765) (lf 132506789404841)) (node (node (lf 117658348617879) (lf 3227975) (lf 117658348617879) (lf 117658348617879)) (lf 99517816152213) (lf 53331750395977) (lf 139104396091565)) (node (node (lf 12819095703) (lf 3408249) (lf 12819095703) (lf 12819095703)) (lf 106115557187757) (lf 123709622395033) (lf 141303419314353)) (node (node (lf 1324083581899038754) (lf 1736788) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 9445602264933327044768) (lf 1013431976446263456) (lf 141304358887647))) (node (node (node (lf 148439304618014) (lf 3178785) (lf 148439304618014) (lf 148439304618014)) (node (lf 11879702699) (lf 138554169589866) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443769480) (lf 8855486620552901755048)) (node (node (lf 119309428007061) (lf 3424597) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023593) (lf 1080978823360118984) (lf 62129856897071)) (node (node (lf 1008894837821505688) (lf 3359103) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 9298023808194401697964) (lf 68725987057749) (lf 17114783959)) (node (node (lf 92919941079177) (lf 126456320278586) (lf 92919941079177) (lf 92919941079177)) (lf 46734412161093) (lf 59930162274341) (lf 141304358969537))) (node (node (node (lf 29138736029715) (lf 3522857) (lf 29138736029715) (lf 29138736029715)) (lf 11215908654132681343016) (lf 7315529805) (lf 1071985919098699946)) (node (node (lf 10671579283) (lf 3408225) (lf 10671579283) (lf 10671579283)) (lf 1116994424494424216) (lf 1761367) (lf 140203773485287)) (node (node (lf 15235113123) (lf 98967321215016) (lf 15235113123) (lf 15235113123)) (lf 140200686117039) (lf 17114603743) (lf 141303956054201)) (node (node (lf 8560118009301034123428) (lf 139650862661696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1026932878649893058) (lf 1062975421309026468) (lf 9482770506747171569856))) (node (node (node (lf 117110136316053) (lf 3309885) (lf 117110136316053) (lf 117110136316053)) (lf 1080969475564863656) (lf 6375989319) (lf 110016382146554406048989228)) (node (node (lf 12684861589) (lf 3506535) (lf 12684861589) (lf 12684861589)) (lf 855786745484361882) (lf 1108007568553853078) (lf 62129722499121)) (node (node (lf 125905692565667) (lf 102266661453876) (lf 125905692565667) (lf 125905692565667)) (lf 11806208974138999439392) (lf 53332690051153) (lf 141304224653501)) (node (node (lf 129205167055019) (lf 131955623329876) (lf 129205167055019) (lf 129205167055019)) (lf 118211393167559) (lf 131407143526599) (lf 3514795)))) (node (node (node (node (lf 110512261243017) (lf 3522835) (lf 110512261243017) (lf 110512261243017)) (node (lf 12684992677) (lf 128658162139236) (lf 12684992677) (lf 12684992677)) (lf 128107668906183) (lf 136905372803301)) (node (node (lf 18143619768329) (lf 3424585) (lf 18143619768329) (lf 18143619768329)) (lf 846777897163571348) (lf 12396644407632502292552) (lf 9298240007368016167084)) (node (node (lf 53330676293663) (lf 3506553) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665309) (lf 8265118743802991411352) (lf 8892402629997261095088)) (node (node (lf 127005338427555) (lf 1884262) (lf 127005338427555) (lf 127005338427555)) (lf 5033730115) (lf 1153045214162190496) (lf 140204310257855))) (node (node (node (lf 13825851550) (lf 3457315) (lf 13825851550) (lf 13825851550)) (node (lf 11745452199) (lf 139654083887216) (lf 11745452199) (lf 11745452199)) (lf 1486246156383649867) (lf 1925227)) (node (node (lf 119309428007049) (lf 3359063) (lf 119309428007049) (lf 119309428007049)) (lf 106115288703129) (lf 51132995510293) (lf 61030076833839)) (node (node (lf 2617548835) (lf 98966247473176) (lf 2617548835) (lf 2617548835)) (lf 9298023808193998979228) (lf 12839492374438441746460) (lf 3080313)) (node (node (lf 101716168335497) (lf 138550948364346) (lf 101716168335497) (lf 101716168335497)) (lf 11953940561512800755778) (lf 1603340847750348836) (lf 141304224751857))) (node (node (node (lf 46732801155093) (lf 3309867) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849709) (lf 14027432139) (lf 62129722712141)) (node (node (lf 1286173) (lf 3514795) (lf 1286173) (lf 1286173)) (lf 11584834534455803985946) (lf 188022327394326) (lf 140203773485231)) (node (node (lf 55528088969251) (lf 109962437656616) (lf 55528088969251) (lf 55528088969251)) (lf 864796144299262110) (lf 123710025162911) (lf 1153058410315055288)) (node (node (lf 8560118009301034107016) (lf 125357748158536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1630279) (lf 196819964190790) (lf 3162371))) (node (node (node (lf 954862087519248530) (lf 3440961) (lf 954862087519248530) (lf 954862087519248530)) (lf 12550824099) (lf 14027448519) (lf 139104396091627)) (node (node (lf 4228128799) (lf 3178861) (lf 4228128799) (lf 4228128799)) (lf 68723839311931) (lf 123709622509769) (lf 1657386792661942320)) (node (node (lf 125906229469349) (lf 117659824472116) (lf 125906229469349) (lf 125906229469349)) (lf 141300197744825) (lf 1585320401457348640) (lf 140754468831420)) (node (node (lf 1053944578930204834) (lf 123159664394326) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127008023044291) (lf 9076870068535266394310) (lf 3211529))))) (node (node (node (node (node (lf 548899) (lf 3195149) (lf 548899) (lf 548899)) (node (lf 7315267629) (lf 136353804124246) (lf 7315267629) (lf 7315267629)) (lf 1035945575865450695) (lf 9076870067985174806694)) (node (node (lf 47830836371475) (lf 3490115) (lf 47830836371475) (lf 47830836371475)) (lf 33538661720085) (lf 16040714443) (lf 130307900350637)) (node (node (lf 6375858207) (lf 3408241) (lf 6375858207) (lf 6375858207)) (lf 35738221977629) (lf 123709622493385) (lf 132507192074449)) (node (node (lf 1026919682631049378) (lf 131953475846196) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 141300197728433) (lf 141302345490649) (lf 8523735103))) (node (node (node (lf 147339658756124) (lf 3277079) (lf 147339658756124) (lf 147339658756124)) (node (lf 3288719403) (lf 128658296356966) (lf 3288719403) (lf 3288719403)) (lf 119310502109321) (lf 128108474212521)) (node (node (lf 119307280507029) (lf 3195211) (lf 119307280507029) (lf 119307280507029)) (lf 35737953542185) (lf 132505178595529) (lf 1957999)) (node (node (lf 106113677910169) (lf 3219847) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138589) (lf 14966939803) (lf 2023603)) (node (node (lf 1384489) (lf 2080894) (lf 1384489) (lf 1384489)) (lf 13624729795) (lf 15772475619) (lf 1148553160883421374))) (node (node (node (lf 10403094675) (lf 3162407) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 15772278987) (lf 131407411962059)) (node (node (lf 7969822190145161576584) (lf 3539287) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288604825) (lf 119311307415701) (lf 132507192090831)) (node (node (lf 11476967587) (lf 125354526933016) (lf 11476967587) (lf 11476967587)) (lf 69823350956079) (lf 53332690001951) (lf 141303956300009)) (node (node (lf 128105521160357) (lf 123158187999296) (lf 128105521160357) (lf 128105521160357)) (lf 125907840311491) (lf 130307766132933) (lf 141304224555201))) (node (node (node (lf 99516071190675) (lf 3391797) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833321) (lf 15906480325) (lf 68727060930661)) (node (node (lf 6241361941) (lf 3457381) (lf 6241361941) (lf 6241361941)) (lf 105015911276699) (lf 135804250415255) (lf 8855513644349823500462)) (node (node (lf 55528894341157) (lf 126455112319016) (lf 55528894341157) (lf 55528894341157)) (lf 1581121) (lf 14967038111) (lf 1024059)) (node (node (lf 102816082665643) (lf 138551887888456) (lf 102816082665643) (lf 102816082665643)) (lf 56630687883331) (lf 128108608643271) (lf 3260675)))) (node (node (node (node (lf 1597603) (lf 3326221) (lf 1597603) (lf 1597603)) (node (lf 11879686315) (lf 126458870415456) (lf 11879686315) (lf 11879686315)) (lf 1477220814650114056) (lf 128108608659625)) (node (node (lf 118207768879251) (lf 3342661) (lf 118207768879251) (lf 118207768879251)) (lf 11363464596172608667668) (lf 8781650092566125297862) (lf 132507057823949)) (node (node (lf 10671579287) (lf 3506545) (lf 10671579287) (lf 10671579287)) (lf 95509714830349899919622172) (lf 119311307448473) (lf 141303419347153)) (node (node (lf 56627600613411) (lf 1523770) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933595545776) (lf 141302345490593) (lf 141304358953199))) (node (node (node (lf 13691617436) (lf 3490073) (lf 13691617436) (lf 13691617436)) (node (lf 4228243495) (lf 139653412798566) (lf 4228243495) (lf 4228243495)) (lf 7969930299079227113608) (lf 136904835670185)) (node (node (lf 119307817394325) (lf 3342673) (lf 119307817394325) (lf 119307817394325)) (lf 66524279119913) (lf 132506252353741) (lf 62129856929839)) (node (node (lf 123708011454621) (lf 3441021) (lf 123708011454621) (lf 123708011454621)) (lf 139100905971885) (lf 1654938) (lf 16712130791)) (node (node (lf 10920724719606218129416) (lf 117660227125306) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 46734143692867) (lf 15772442787) (lf 141304359002305))) (node (node (node (lf 12013756563) (lf 3408169) (lf 12013756563) (lf 12013756563)) (lf 62126769446959) (lf 5167996997) (lf 1071986469458690218)) (node (node (lf 10671595675) (lf 3162463) (lf 10671595675) (lf 10671595675)) (lf 864792845361676440) (lf 118761551593620) (lf 132507192058031)) (node (node (lf 12013854883) (lf 136349643374616) (lf 12013854883) (lf 12013854883)) (lf 106115691405487) (lf 12913153249393488019486) (lf 136905775325369)) (node (node (lf 128104984289417) (lf 131954281152576) (lf 128104984289417) (lf 128104984289417)) (lf 125908377215173) (lf 1062977070778040516) (lf 141303419248833))) (node (node (node (lf 117110136283283) (lf 3522869) (lf 117110136283283) (lf 117110136283283)) (lf 1080961229026328744) (lf 6376005711) (lf 68727060930605)) (node (node (lf 12684861595) (lf 3408231) (lf 12684861595) (lf 12684861595)) (lf 855787295844221082) (lf 999917878962077846) (lf 62129856946257)) (node (node (lf 99517145063587) (lf 138549740404776) (lf 99517145063587) (lf 99517145063587)) (lf 11806208975238779568160) (lf 140202699579551) (lf 1702429936700964922)) (node (node (lf 129205167038635) (lf 125358553464916) (lf 129205167038635) (lf 129205167038635)) (lf 113812943986883) (lf 131407277777063) (lf 3416479)))) (node (node (node (node (lf 145138219417609) (lf 3260687) (lf 145138219417609) (lf 145138219417609)) (node (lf 11879686309) (lf 138553498501216) (lf 11879686309) (lf 11879686309)) (lf 128106595147973) (lf 136904835915977)) (node (node (lf 117658348609682) (lf 3342663) (lf 117658348609682) (lf 117658348609682)) (lf 103916265447573) (lf 62127843418185) (lf 139104127590605)) (node (node (lf 14966579351) (lf 3424633) (lf 14966579351) (lf 14966579351)) (lf 106115557187741) (lf 136904298930329) (lf 132506789224625)) (node (node (lf 96218610196643) (lf 1753174) (lf 96218610196643) (lf 96218610196643)) (lf 9445602263833815416992) (lf 1153045214564909216) (lf 141304358756543))) (node (node (node (lf 1433759) (lf 3211553) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 139653681234026) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443753096) (lf 9150634525732254580904)) (node (node (lf 101715631349897) (lf 3473749) (lf 101715631349897) (lf 101715631349897)) (lf 66524816023577) (lf 1080987069898670284) (lf 69826572574799)) (node (node (lf 1008911880453079196) (lf 3383707) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 9298023808194401697948) (lf 53332555767837) (lf 16577781975)) (node (node (lf 128104447402149) (lf 128655343566906) (lf 128104447402149) (lf 128104447402149)) (lf 55531042054213) (lf 195720318328900) (lf 141304358904033))) (node (node (node (lf 46731190509587) (lf 3162411) (lf 46731190509587) (lf 46731190509587)) (lf 11216124826914795126824) (lf 6241755205) (lf 1941613)) (node (node (lf 12550660251) (lf 3440993) (lf 12550660251) (lf 12550660251)) (lf 1116998273120665752) (lf 52232641372183) (lf 131407411994831)) (node (node (lf 8338730055520019054755) (lf 1376296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200686117023) (lf 15101321375) (lf 136904835801273)) (node (node (lf 8560081976655523119240) (lf 116561655005256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1026937276696404162) (lf 1062977070777794724) (lf 9482770506746634698944))) (node (node (node (lf 117110136348821) (lf 3277119) (lf 117110136348821) (lf 117110136348821)) (lf 12550840499) (lf 7449731143) (lf 110016824881924623630434348)) (node (node (lf 846764701413228692) (lf 3539303) (lf 846764701413228692) (lf 846764701413228692)) (lf 1548349) (lf 119311441764553) (lf 1657386792662171728)) (node (node (lf 125906229436579) (lf 105565196386356) (lf 125906229436579) (lf 125906229436579)) (lf 106115691421857) (lf 53332689952801) (lf 17181941996)) (node (node (lf 129205167022243) (lf 136353669906516) (lf 129205167022243) (lf 129205167022243)) (lf 127007486189767) (lf 135805726941351) (lf 3547567)))) (node (node (node (node (lf 11275534473) (lf 3195157) (lf 11275534473) (lf 11275534473)) (node (lf 15906218149) (lf 131956697071716) (lf 15906218149) (lf 15906218149)) (lf 119311039013061) (lf 132506789388489)) (node (node (lf 10330428900450345598996) (lf 3457353) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 828761849185206420) (lf 12396716465226540220488) (lf 8855504637150434525356)) (node (node (lf 53328528777241) (lf 3539321) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021045) (lf 9150593986187843240088) (lf 9445818464107209818288)) (node (node (lf 95668787273890) (lf 1917034) (lf 95668787273890) (lf 95668787273890)) (lf 1450199766641705027) (lf 15504023779) (lf 1153061708850118878))) (node (node (node (lf 1204243) (lf 3178789) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 138555109113976) (lf 12819226795) (lf 12819226795)) (lf 13893214411) (lf 13355938164705535279146)) (node (node (lf 6789122479188201341064) (lf 3408215) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184565) (lf 186923151433796) (lf 69826438291535)) (node (node (lf 2885984291) (lf 1245208) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 12839492372788570325020) (lf 25233924152)) (node (node (lf 128105521160359) (lf 139650460008506) (lf 128105521160359) (lf 128105521160359)) (lf 112713432342723) (lf 1603340847750348836) (lf 141304224751841))) (node (node (node (lf 46732801187861) (lf 3178801) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783081) (lf 13758980293) (lf 62129722712109)) (node (node (lf 2214830101) (lf 3539297) (lf 2214830101) (lf 2214830101)) (lf 105016045559963) (lf 1540282755446259734) (lf 140203773452495)) (node (node (lf 55528894275619) (lf 116559507521576) (lf 55528894275619) (lf 55528894275619)) (lf 1144019871287689390) (lf 140202833862863) (lf 1121531562716496056)) (node (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (lf 47833655337027) (lf 196819964190758) (lf 3187075))) (node (node (node (lf 954862087519273109) (lf 3473729) (lf 954862087519273109) (lf 954862087519273109)) (lf 12550824083) (lf 14966989007) (lf 132507057873101)) (node (node (lf 6375612447) (lf 3309933) (lf 6375612447) (lf 6375612447)) (lf 33539064504365) (lf 136904298930391) (lf 1657386792527724592)) (node (node (lf 125906229502117) (lf 123157382692916) (lf 125906229502117) (lf 125906229502117)) (lf 106115691323553) (lf 12986944728738600452128) (lf 16980476092)) (node (node (lf 1417261) (lf 125358687682646) (lf 1417261) (lf 1417261)) (lf 127008023109831) (lf 9076870068535266394278) (lf 3227913))))) (node (node (node (node (node (lf 141841429446674) (lf 3244301) (lf 141841429446674) (lf 141841429446674)) (node (lf 4094009381) (lf 138552827412566) (lf 4094009381) (lf 4094009381)) (lf 1035945575865442498) (lf 132506789404901)) (node (node (lf 1252017190694215698) (lf 3178821) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1387141674337476644) (lf 14966972615) (lf 139104127639757)) (node (node (lf 10805829787) (lf 3441009) (lf 10805829787) (lf 10805829787)) (lf 68723839311925) (lf 136904298930389) (lf 141303419347177)) (node (node (lf 1026919682631073957) (lf 136351522422836) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 141300197728417) (lf 123710025179297) (lf 8523604031))) (node (node (node (lf 1417373) (lf 3375385) (lf 1417373) (lf 1417373)) (node (lf 3288719399) (lf 131956831289446) (lf 3288719399) (lf 3288719399)) (lf 128106595131529) (lf 136905372803273)) (node (node (lf 119307817394327) (lf 3342667) (lf 119307817394327) (lf 119307817394327)) (lf 35737953542169) (lf 132506252353743) (lf 62129856929895)) (node (node (lf 123708011454623) (lf 3277179) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472885) (lf 1818826) (lf 1859763)) (node (node (lf 26940786663461) (lf 105565599039546) (lf 26940786663461) (lf 26940786663461)) (lf 15235342531) (lf 15504007363) (lf 141304359002361))) (node (node (node (lf 12013707411) (lf 3211559) (lf 12013707411) (lf 12013707411)) (lf 8781505959783715651750) (lf 15772246211) (lf 131407411765419)) (node (node (lf 7969822190145161560200) (lf 3178845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184553) (lf 14497259716) (lf 132507192090799)) (node (node (lf 12013838499) (lf 126454038577176) (lf 12013838499) (lf 12013838499)) (lf 69823350956063) (lf 69825498701903) (lf 141303956299961)) (node (node (lf 128104447385737) (lf 125357211287616) (lf 128104447385737) (lf 128104447385737)) (lf 125908377182403) (lf 130307766132901) (lf 141303956250849))) (node (node (node (lf 117108257235091) (lf 3424565) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607917) (lf 1062963875027697860) (lf 62129722662989)) (node (node (lf 6241624093) (lf 3506533) (lf 6241624093) (lf 6241624093)) (lf 105015911211163) (lf 122609976533143) (lf 9372026984762365821102)) (node (node (lf 10773132750418941878306) (lf 128654135607336) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738356260913) (lf 17114587343) (lf 1040491)) (node (node (lf 129204361732267) (lf 139651399532616) (lf 129204361732267) (lf 129204361732267)) (lf 56630687948871) (lf 128108608643239) (lf 3285391)))) (node (node (node (node (lf 13020446866) (lf 3162383) (lf 13020446866) (lf 13020446866)) (node (lf 11611234469) (lf 128657893703776) (lf 11611234469) (lf 11611234469)) (lf 1477224663142154248) (lf 136905372803303)) (node (node (lf 118208171548823) (lf 3162439) (lf 118208171548823) (lf 118208171548823)) (lf 101716973740197) (lf 1712209) (lf 132507057823917)) (node (node (lf 12819095707) (lf 3252619) (lf 12819095707) (lf 12819095707)) (lf 95509714816837451367415836) (lf 136903762026649) (lf 141303419347121)) (node (node (lf 56628003282983) (lf 1572928) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595545760) (lf 141302345441489) (lf 141304358953183))) (node (node (node (lf 385055) (lf 3522841) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 131957099724906) (lf 7449468967) (lf 7449468967)) (lf 8560226109437932765320) (lf 9150666052579048063176)) (node (node (lf 101715094446217) (lf 3375445) (lf 101715094446217) (lf 101715094446217)) (lf 66524279119897) (lf 132506252353737) (lf 69826572574823)) (node (node (lf 123708011454617) (lf 3473789) (lf 123708011454617) (lf 123708011454617)) (lf 139100905971869) (lf 14899822746) (lf 16712130775)) (node (node (lf 97318121824421) (lf 123157785346106) (lf 97318121824421) (lf 97318121824421)) (lf 46734412128323) (lf 8634112179769926238370) (lf 141304358969585))) (node (node (node (lf 801725406134829203) (lf 3424553) (lf 801725406134829203) (lf 801725406134829203)) (lf 62126769446957) (lf 5436448837) (lf 1071986469458493610)) (node (node (lf 10537361555) (lf 3318163) (lf 10537361555) (lf 10537361555)) (lf 1116998273120764072) (lf 14295793812) (lf 140203907735759)) (node (node (lf 15235080355) (lf 138548666662936) (lf 15235080355) (lf 15235080355)) (lf 106115691405471) (lf 15101321431) (lf 141303956185305)) (node (node (lf 128105521160329) (lf 136352327729216) (lf 128105521160329) (lf 128105521160329)) (lf 125908377247941) (lf 1062977070778040484) (lf 9482770506747171700960))) (node (node (node (lf 99516339658901) (lf 3391803) (lf 99516339658901) (lf 99516339658901)) (lf 1080969475564880044) (lf 5302214727) (lf 68726792429645)) (node (node (lf 10805813397) (lf 3424615) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 1108007568621101206) (lf 62129856946225)) (node (node (lf 125905424130211) (lf 139649252048936) (lf 125905424130211) (lf 125905424130211)) (lf 11806208975238779502624) (lf 9371954918370892693662) (lf 2072701)) (node (node (lf 102816082649251) (lf 126458065109076) (lf 102816082649251) (lf 102816082649251)) (lf 118210990497987) (lf 135805324288167) (lf 3449251)))) (node (node (node (node (lf 145140366901257) (lf 3293455) (lf 145140366901257) (lf 145140366901257)) (node (lf 12685025453) (lf 139653010145376) (lf 12685025453) (lf 12685025453)) (lf 119311039013063) (lf 136904835915945)) (node (node (lf 1253401) (lf 3375433) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 62128917192781) (lf 139104127590573)) (node (node (lf 14966841503) (lf 3449251) (lf 14966841503) (lf 14966841503)) (lf 139101174472891) (lf 136903761928345) (lf 9445818464107210014928)) (node (node (lf 127004935774371) (lf 1835104) (lf 127004935774371) (lf 127004935774371)) (lf 1597507) (lf 1153045214564843680) (lf 140204310388959))) (node (node (node (lf 1695903) (lf 3277089) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 136355548954736) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 9150666052579047833768)) (node (node (lf 119307817394313) (lf 3490133) (lf 119307817394313) (lf 119307817394313)) (lf 66524279021593) (lf 1080987069898670280) (lf 69826572574767)) (node (node (lf 1008911880453079192) (lf 3441023) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 9298023808194401632412) (lf 68725987057741) (lf 1144050661371723990)) (node (node (lf 101716705222823) (lf 131953878499386) (lf 101716705222823) (lf 101716705222823)) (lf 55531042086981) (lf 195720318328868) (lf 141304358904001))) (node (node (node (lf 46732801122323) (lf 3195179) (lf 46732801122323) (lf 46732801122323)) (lf 97318524526761) (lf 7315497029) (lf 62129722712165)) (node (node (lf 12550627475) (lf 3473761) (lf 12550627475) (lf 12550627475)) (lf 1531963) (lf 188022797295686) (lf 131407411994799)) (node (node (lf 1351717) (lf 102265856147496) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 123710025162959) (lf 1153058410315186392)) (node (node (lf 8560118005452542083208) (lf 117661166649416) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1026937276964839618) (lf 1892455) (lf 9482770504547611443392))) (node (node (node (lf 810733705035423890) (lf 3350935) (lf 810733705035423890) (lf 810733705035423890)) (lf 12148170915) (lf 7449862223) (lf 110016824868412175078228012)) (node (node (lf 1302559) (lf 3391851) (lf 1302559) (lf 1302559)) (lf 35738222026805) (lf 136903762043093) (lf 1657386792662171696)) (node (node (lf 99517413531813) (lf 109963242962996) (lf 99517413531813) (lf 99517413531813)) (lf 141300197744829) (lf 53332555735073) (lf 140754468831420)) (node (node (lf 837765199746654370) (lf 138552693194836) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023060679) (lf 131407143297191) (lf 3383707)))) (node (node (node (node (lf 13423018121) (lf 3326229) (lf 13423018121) (lf 13423018121)) (node (lf 15906349229) (lf 136354743648356) (lf 15906349229) (lf 15906349229)) (lf 128107132035269) (lf 132506789388457)) (node (node (lf 10330428900450345598984) (lf 3490121) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 846776247694688404) (lf 114912858317001) (lf 9298240007368015970476)) (node (node (lf 53330676293661) (lf 3162491) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021037) (lf 9150562459341049888920) (lf 9445818464106941382832)) (node (node (lf 126455112851618) (lf 1966192) (lf 126455112851618) (lf 126455112851618)) (lf 13356277955) (lf 15772459235) (lf 1153061708850118846))) (node (node (node (lf 1543675923) (lf 3195173) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 139654620758136) (lf 16040452267) (lf 16040452267)) (lf 13758980291) (lf 131407546245323)) (node (node (lf 7969714099905612644488) (lf 3424599) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973658265) (lf 186923151433748) (lf 69826438291503)) (node (node (lf 2886000675) (lf 102264782405656) (lf 2886000675) (lf 2886000675)) (lf 35738356244527) (lf 1826911) (lf 25233924152)) (node (node (lf 97318121808009) (lf 109964048269376) (lf 97318121808009) (lf 97318121808009)) (lf 117111478853827) (lf 130307766132963) (lf 141304224751809))) (node (node (node (lf 10182836931263069331474) (lf 3211569) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 132503030849705) (lf 15906480331) (lf 68726792478821)) (node (node (lf 4093911069) (lf 3375461) (lf 4093911069) (lf 4093911069)) (lf 103916399648939) (lf 122610110881991) (lf 140203773452463)) (node (node (lf 29140078370853) (lf 117659019165736) (lf 29140078370853) (lf 29140078370853)) (lf 1144019871287689374) (lf 140202833862815) (lf 1153058409375531192)) (node (node (lf 32438613270563) (lf 128656283091016) (lf 32438613270563) (lf 32438613270563)) (lf 47834058006599) (lf 196819494158374) (lf 3195139))) (node (node (node (lf 1237015) (lf 3506497) (lf 1237015) (lf 1237015)) (lf 837768498751226002) (lf 16040730831) (lf 132507057873069)) (node (node (lf 6375596059) (lf 3342701) (lf 6375596059) (lf 6375596059)) (lf 33539064504349) (lf 136903762043081) (lf 132507192107241)) (node (node (lf 810742502202319010) (lf 125356405981236) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115557171361) (lf 1585320401457250336) (lf 140754468831420)) (node (node (lf 3288703019) (lf 126458199326806) (lf 3288703019) (lf 3288703019)) (lf 963883583378350274) (lf 8781695141208057757862) (lf 3293449))))) (node (node (node (node (node (lf 1335443) (lf 3260685) (lf 1335443) (lf 1335443)) (node (lf 7315234853) (lf 139652339056726) (lf 7315234853) (lf 7315234853)) (lf 1646665) (lf 136904835916005)) (node (node (lf 1252047977422446610) (lf 3227973) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 1387141674337476628) (lf 16040714439) (lf 139104127639725)) (node (node (lf 12819112095) (lf 3457393) (lf 12819112095) (lf 12819112095)) (lf 68723839311917) (lf 123709622493337) (lf 132507057856721)) (node (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (lf 141300197630113) (lf 141302345490641) (lf 69826438225983))) (node (node (node (lf 1679517) (lf 3424537) (lf 1679517) (lf 1679517)) (node (lf 7449485359) (lf 136354877866086) (lf 7449485359) (lf 7449485359)) (lf 128107668971721) (lf 136905372803241)) (node (node (lf 119309428007063) (lf 3178833) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023605) (lf 123709085556937) (lf 69826572574827)) (node (node (lf 106113677893785) (lf 3391869) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472877) (lf 1818778) (lf 16510632114)) (node (node (lf 10920724719606218145828) (lf 109963645616186) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1017924579749298371) (lf 15504007331) (lf 141304359002353))) (node (node (node (lf 10403111059) (lf 3227943) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 1053955576194228418) (lf 129207851638955)) (node (node (lf 1269787) (lf 3277149) (lf 1269787) (lf 1269787)) (lf 136902151184537) (lf 118761551593620) (lf 140203907735783)) (node (node (lf 15235063971) (lf 128653061865496) (lf 15235063971) (lf 15235063971)) (lf 11732417495893935505438) (lf 69825498701855) (lf 136905775456473)) (node (node (lf 101716705222793) (lf 126456722931776) (lf 101716705222793) (lf 101716705222793)) (lf 117111747322053) (lf 128108474179749) (lf 141303956250817))) (node (node (node (lf 99516339626131) (lf 3473717) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607913) (lf 1695823) (lf 62129722662957)) (node (node (lf 10805813403) (lf 3539301) (lf 10805813403) (lf 10805813403)) (lf 102816351084699) (lf 135804116066455) (lf 9372026984762097385646)) (node (node (lf 10773348923201055662114) (lf 131952670539816) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738356162593) (lf 17114587295) (lf 1040443)) (node (node (lf 102815948431523) (lf 117661971955796) (lf 102815948431523) (lf 102815948431523)) (lf 12027664488512367419458) (lf 135805726957799) (lf 3326211)))) (node (node (node (node (lf 1122313) (lf 3211535) (lf 1122313) (lf 1122313)) (node (lf 12684992683) (lf 131956428636256) (lf 12684992683) (lf 12684992683)) (lf 1477224663142137864) (lf 132506789404873)) (node (node (lf 86871620378770) (lf 3211591) (lf 86871620378770) (lf 86871620378770)) (lf 103915996995749) (lf 62128917192783) (lf 139104396091597)) (node (node (lf 14966579355) (lf 3375481) (lf 14966579355) (lf 14966579355)) (lf 106115557187765) (lf 136904298930377) (lf 141303419314385)) (node (node (lf 56628003266595) (lf 1638472) (lf 56628003266595) (lf 56628003266595)) (lf 9445602264933595480224) (lf 1153045214564909264) (lf 141304358953151))) (node (node (node (lf 647215) (lf 3277083) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 136355146301546) (lf 7449600047) (lf 7449600047)) (lf 8560262138234951729288) (lf 9150666052579048063144)) (node (node (lf 119307280490633) (lf 3391829) (lf 119307280490633) (lf 119307280490633)) (lf 35737953443865) (lf 1008921229322191048) (lf 62129856897103)) (node (node (lf 864779649745649816) (lf 3506557) (lf 864779649745649816) (lf 864779649745649816)) (lf 7084401006900703232156) (lf 53332555767885) (lf 17114783975)) (node (node (lf 101716168335525) (lf 125356808634426) (lf 101716168335525) (lf 101716168335525)) (lf 55531042021443) (lf 1876069) (lf 141304358969569))) (node (node (node (lf 1220629) (lf 3457321) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 6241787981) (lf 1062978719843958954)) (node (node (lf 12550643867) (lf 3375457) (lf 12550643867) (lf 12550643867)) (lf 1116998273120764056) (lf 118761551593620) (lf 140203907735727)) (node (node (lf 12013887651) (lf 139648178307096) (lf 12013887651) (lf 12013887651)) (lf 140200686117051) (lf 15101321423) (lf 141303956185273)) (node (node (lf 6789194545579406164104) (lf 138551351017536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 954875284611965122) (lf 1044961022799544484) (lf 9482770506747171700928))) (node (node (node (lf 117108525703317) (lf 3277117) (lf 117108525703317) (lf 117108525703317)) (lf 1080969475564880040) (lf 6375989323) (lf 68726792429613)) (node (node (lf 12684894365) (lf 3457383) (lf 12684894365) (lf 12684894365)) (lf 846779546229620890) (lf 1108004270018969750) (lf 62129856716849)) (node (node (lf 99517413499043) (lf 1474612) (lf 99517413499043) (lf 99517413499043)) (lf 11806208975238511067168) (lf 1843297) (lf 1711436585126035516)) (node (node (lf 129204361715875) (lf 128657088397396) (lf 129204361715875) (lf 129204361715875)) (lf 127007083520195) (lf 128108608413863) (lf 3482023)))) (node (node (node (node (lf 145140367032329) (lf 3326223) (lf 145140367032329) (lf 145140367032329)) (node (lf 15906250925) (lf 126459138850916) (lf 15906250925) (lf 15906250925)) (lf 128107132035271) (lf 128108608430249)) (node (node (lf 18143619768341) (lf 3408201) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163571364) (lf 62128917192777) (lf 9298240007368016167116)) (node (node (lf 1318945) (lf 3473785) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 9150593986187843240136) (lf 9445818464107210014896)) (node (node (lf 127005338443943) (lf 1867876) (lf 127005338443943) (lf 127005338443943)) (lf 4765294659) (lf 9445746397715736690848) (lf 140204310388927))) (node (node (node (lf 1695919) (lf 3391779) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 138554572243056) (lf 16040468655) (lf 16040468655)) (lf 1486230763086635074) (lf 9150666052578913616040)) (node (node (lf 119309428072601) (lf 3539285) (lf 119309428072601) (lf 119309428072601)) (lf 106115288703145) (lf 1744981) (lf 69826438324327)) (node (node (lf 1335331) (lf 92369177608216) (lf 1335331) (lf 1335331)) (lf 9298010295745849426076) (lf 68725718556749) (lf 2039929)) (node (node (lf 128104984289447) (lf 136351925076026) (lf 128104984289447) (lf 128104984289447)) (lf 11953868503918762827842) (lf 195719848296484) (lf 141304358772929))) (node (node (node (lf 29139004497941) (lf 3244331) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783085) (lf 7315628109) (lf 68727060930667)) (node (node (lf 837756402579759250) (lf 3490145) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228358203) (lf 188022797295638) (lf 140203773485263)) (node (node (lf 29139809902627) (lf 105564391079976) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866527) (lf 140202833862871) (lf 1153058410315186360)) (node (node (lf 8560118009301034123400) (lf 123158724870216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1026937276964864197) (lf 61029808136231) (lf 9482761497348356702400))) (node (node (node (lf 954848893111279762) (lf 3408193) (lf 954848893111279762) (lf 954848893111279762)) (lf 12148170899) (lf 14027448523) (lf 132507057873125)) (node (node (lf 2214846487) (lf 3441003) (lf 2214846487) (lf 2214846487)) (lf 35738222026797) (lf 119311441764505) (lf 13577312605488510795824)) (node (node (lf 125905692598437) (lf 116560312827956) (lf 125905692598437) (lf 125905692598437)) (lf 106115691389089) (lf 1585320401457348688) (lf 17181941948)) (node (node (lf 1053937981860438178) (lf 139652204838996) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007486173379) (lf 135805189808295) (lf 3178761)))) (node (node (node (node (lf 13423149193) (lf 3211543) (lf 13423149193) (lf 13423149193)) (node (lf 8707709976289488486564) (lf 138553766936676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455598217) (lf 136904835899593)) (node (node (lf 10330428900450345582600) (lf 3539273) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 846777897163456660) (lf 132505178595533) (lf 9298226494919463764140)) (node (node (lf 53330676293657) (lf 3187075) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021021) (lf 9150593986187843141784) (lf 9445818463007429755056)) (node (node (lf 126455515512999) (lf 2031736) (lf 126455515512999) (lf 126455515512999)) (lf 13624713411) (lf 15369789635) (lf 1153061708849987774))) (node (node (node (lf 1234000593027235859) (lf 3227941) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12819226791) (lf 139654889193596) (lf 12819226791) (lf 12819226791)) (lf 15772262603) (lf 130307900334283)) (node (node (lf 7969822190145161576596) (lf 3473751) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280873) (lf 186922681532436) (lf 132507192090855)) (node (node (lf 1306066984232058915) (lf 109961363914776) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 35738356244511) (lf 53332690001999) (lf 25233924152)) (node (node (lf 128104984289445) (lf 116561118134336) (lf 128104984289445) (lf 128104984289445)) (lf 125907571876035) (lf 128108474425541) (lf 141304224686305))) (node (node (node (lf 10182981046451145187346) (lf 3309873) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 132504104607919) (lf 14027432133) (lf 59930565189709)) (node (node (lf 6241394717) (lf 3391845) (lf 6241394717) (lf 6241394717)) (lf 103916399648923) (lf 135804653084887) (lf 9372026984762366017742)) (node (node (lf 55528357437477) (lf 123156577386536) (lf 55528357437477) (lf 55528357437477)) (lf 1144019871287591070) (lf 14967038159) (lf 1040509)) (node (node (lf 10994520702001000833058) (lf 131954818023496) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687899719) (lf 1612349146650951718) (lf 3219847))) (node (node (node (lf 47830433718291) (lf 3522881) (lf 47830433718291) (lf 47830433718291)) (lf 1482805) (lf 13893198023) (lf 139104127639781)) (node (node (lf 4228112407) (lf 3285391) (lf 4228112407) (lf 4228112407)) (lf 68723570860085) (lf 119311441666201) (lf 132507192107217)) (node (node (lf 1026915284316102818) (lf 126455917625396) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 141300197728441) (lf 1585320401323032608) (lf 2089087)) (node (node (lf 7315234859) (lf 128657222615126) (lf 7315234859) (lf 7315234859)) (lf 1035941177416278210) (lf 9076843046387410583718) (lf 3326217))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24cc4804c1f8dce192260ec6a50bb1306e19d879c97df0f645f74c1986761bd4351879c982f01ac14e4c15859a01c41694c1397fa1c9a608c1610b69303e32985b2981b300c605c7ed0e7130261fa861309fa10c2603c4fd0eb5301602c82889807125c2bb48ed922a23b2600c161050a2c0c56f4bff8b4619223fac3df092e135445c87f5119e15da053c0b1014e01325fec007001216b25fdc3a5074210b25ddcbbb0e79244e159811f0e7a15e43f6c7ed12252a2e54584bc97f305842db4bf7849e06a25facb7b121d2fce12786f497e3051c3934bef8d4617625f6c3d908592e4e5c98ade97d70bcc3bd4be9857e1d5a5f3cb930b692f963a08aa90b692be63988af897c71e9c3b9487f85661cfa3f9c7f310fd2f86223852a926324c43fa88dd0b692f7e24b86f297bb125c37d4bdb87be17725ecc6b70bb51f962278023100e1f94463853a97af1efc3b94bd5875213325e9c6530ef5197e32f83b50b652f463dc8772979f19542d947dd92461f725e6c11d101f203c0184a69804629a44214a5f9266297a5e5c059097d298e53188e897930a9c17a8284900320040114bc780b212f25e2c3b30b652f0e5c985b297830ab439e47db961e16ca3ecc7db0fb12efe1ef84d4977b1ce402c8bbb97762462497c92f17771fc425e4bb980b20a1a5dbc3b30b66238c25d4bb5960616d2450c91f11410cce1cf845b07a90cc6199802506612ea63e08ba8976701240474b1386522c4a5d8c6cb033217ea5d7cbaf0d261dca5d7cb270ee52eb6365871c974f1dcc3498695174d2eae2cd85ce97531dcc348868f174f00ac5d2c3290eed2e8e1548011013d2e8650384f513ed2e7e161812d01852e76288859697370c9414c486387e617e2425c84b10c52b2e3658aca9733183c2fd4b9784ce0e2a5cac2a70e792e4e55487389723097438e4b8f8e3e08dc38a4b8d82d622be0c981d48fd712fc45787eb1717244439c4b89926a2e1e59e87389137242444d4b85961224425c1c6ad16e92e06160875896ff1fd445c84d48def194c37b484b9252212a5becb03051522f648a88bc95172a2c26a4b7b926622e25bcc24f03552dde57088dc868f00c41a38873902623fc4394b7587be17625b9c59d0e4d2c6615b8b189197247c465481784e60c3c14b47e980621fa440b46ef86de1bbc2be4b71892e15f25b7c8e9126622525b6c7250c952dae457892911a12da62ba840e96cf0e741ff4b6586361dea5b1c0d505e12d86345802a96bf0c943bb48518fe62142426c91510992d761e585ca96871a3c5a14b5b8d5a17625acc6ad0bb52d5e2b48b558db61e6a5a9c3f50bf12d4611f80388fdb1fb44694b4f8c1a1d525a6c3d90bb12d2e5a3887696930aec3ac4b479252218a5a2c89711bf24a446f4b438d2200aa415c8d910552d063968ad8967f18943aa4b3d8fda244a59dc35f04760bba59cc913122a21e259bc62b160d2cd613982ea9667198c2da4b31888a14aa597c26707212cb618d82ea909f0a542e844a58d9a129438d47ef8fde213a595c55f1653110c2964b278d2a00aa592c61516470b143ab4b218d8e1e72493c929124d2c7e27a875a963b0aec3ab4b1b8ac613c258cc26707252c5e572828490d71fcc4354b1592221cf2589c32700552c4639f89111252218c14447f18fe222d2587c4bf11c7238c48488b2961b23644344b0b912e2c2649488ae960f0afc3ad4b058b6e2c0e54b8866960324cc4984aff8bb22bf6570890e95f7244c48a890495f315842784847921a211a57bc7ab0ee52b9e1fa8ae695eb181c3aa489d8fe22272579c67f0ee92bc6284875495df0f9426a84750bb12bb615d87c70ead2bae1fa85fe912324344484ae987ca1352573c4f309dd155e3db84f90aae165a572c73f154f2a9c4314ae385fe0a12570c93311d12b7e1d985b695bb0a7456dc323064200aa56cc4f509d92b5e2e785cd08c61a340154ad58b9e173423183ce95a7121c5634ad18dba121c01c4acf83e61942566c1950c2a17fa565c6c900712b263958726958f090c01c4ac58e521eb43cd4ac388ba08440154ac195621e8a55bc59f156d2afe0f682f0957b11742954abb88ba1dca55cc2df0a4d2ade2d0800c956b034c01c4ab383c60bb2558c35706aa00e2557c5a70e4d2ab62d0872695571b343d3879a9553237c553c929122123be48488ee949f293c0024aa582aa1742551c0490e4d2a8639883570ad61e8a54fc2eb153b04542934a9b801a2a6606a8526952f1fbc4714a95876612ea545ca8b11712a4e2b38a918aca00e2547c72f151b168c3934a8b8fea22b2544c5d10b9618840be4a6b800a058c5354a87863e2972542c279150709ec0064a818c96194410e8a7f88ba00aa53ec43f005529ee06a800c901f203c401c0230fbf1f7c4014a79848200e253bc6a50bb529d63ed80550fb31f640024a738b5211143274a718b5229be2d5800c94db0014535c0230fb229a648f880094cf1ca43d2879a94c329844064a659172298e3fa890f0e71298648f88a694bf23a42ec4a5d8d0e1a140154a5b888629662b2852494af09cc18782ea94ab0fd42744a5387d6294622083a6949f00c43ee8923101d2936407803094970e841cf8648899701c42654a47948e290a524c2a71319291e5228179131a0ac44a94a4585420a5c521c98d054e25ba520c0e90055) (ReplayFast.packedGroup 6 0x5741424d71849e23026b7c24f0df135b6516849713b92dfe5bf890e9ad70ea40aa8baa9ad30f7c6234d67849e0a8c1b44d65890e0ff26b1c59b0c0e1cac2fc4d61878a0e9a6afc65b100535764848aa71729356e30687569aaf1cac6ab4d5985420a1a6aac50d1aa9355e3098754800b0ee4002888a9aab0b1c3ac4d538e521e7a6a8c7730eee353e1948a5c9a9b04846a5c7e71069352629783b5097520c641881209a8f351c15882a712a1351e4ab82ab12e5351639d8d4392a60aac4b7490985ea24226a0c1e50c9934fe2b48d3d8ad600e269dc47b090a10c269cc00d074a13ba69bc1f316c134d624a848f101d34ce3b0899a9a63106c2108718856b254c15a893a9a5f266c32e89969a5b04240984d2b8d1a00ac1e685d09a5308f412081529a4f06643014d25997e1922691c0370902194446681f49a43183c2fc4d1f8ec61d844d94d1d890a12041d34d1b9292251463f893e9a33044c0484d1788f612d268ac4850809343e6878a330cba2882689c7651335344608780d69a1f16cc5104d0d8cba16ca67accf5145a197450d4d0b89121b9c684c0330ad9341e2d58d0584ea1c9a681c7010e0a1922680c7630ebe26ea67fc5a90e4d33f61e3842a99f7044c0494cf98b4a17e267bc953055e24ea67ac6570cc62862679c59d078a11142668649119a14ac3408a4099d308e401c4925932e24944b74923800e09dc4914baf8c9223343504acd850e25ba494c5d11147050c451492582c22b8a491c06b12430a6c14c821902fd247e222843f07a2131248ec509121b184c3ad49098546058414248ff888a0e9a46cc61f0eb5233632482110ca1230608f82af06e1228e106817c9107057c2da48818f862eba43ac72b159921b61188ce8804721d4011400590ea00123ffc8750ffd207643a881c8063233401847fd919a1ff2403c8ff100d1f9e47f87e68fc723fc3f147e1921a1f8241fc90d107d208648688208ff724343fd48159246205242ac9231145214e4918854907b248c41e481b9246206a409c91f1025210e48f88529073247c421480b9252202a41bc92910d900fe440803e905b2204416439b91b20e6a40cc8d9118104fe484813e8ed724943b5481592421daa409c91d0ed50e6e441839a827f20e409f480b906e04fa01fc819007d00c640a8030900f204c01840239016008a402c80500451f9e4038022800b1f9c00247e38fc600123f0c7e100092b3e2d58ace9827012c6094cc38b3a330a678c6a516e932c61648cb096431cbc5904b238c422c8a653c2c9194d2cb61398b2c9763169c5d84acd8b4e2b32656c20d19590d76396835c99df0aec40b4ae78e662b9a633c45b18cd33b6310875a99d705ac0ba81f699d3082c1364ce7823e0a941b54ce580520ce2671c01901853386221852499bf157c2924cdd8282068266dc4430c913366244847b0e39335e18a877699ab110c2d186d30c91334e221848a99a306c42164ccf80320312666c18707b217fa5a9c73316a52456320852a90cb24544324ccb84f60baa47ac92911e93326073838c964b1cac5924cc78e5e1e72662c7290f39330e340864908b6172a660c10f05d532fe33d867d005532f60f582e8901b20340184cbb842207da404c023119a20225c3cb87120932e638b84610e3932de0848390996b249c45d487390e600c23eec7dd0009222646688888fbf094401187df10b92db65b682e8910f24344434cb3809e0a1a658c62b0a2a1d72657c04301d201e2656c143030532ae00c80ba9953052c0a482e8994f006428a80c2994b1b443d1493392661ce2651c45d0d39328621f852494c329840184c9f83e60ba264ec27305d1301e3968c0699371cb43ad4c998ac21e8a64bc10501ce04c264ac6f502aa091c0e74c938c4e1d5a648c6210ead308637988e9984223a2499c90f117324cc45c84d6991f249c4814c8d8792172a5b0c2f105d203ac5404699806220343fb468d8d1a2d8234bc69700521a62446c91f1119322e1a0898c9913009c012869a990f1ddc56cc5270a4a08740758abb00550d76088811515b10d6e1ae803306b5136e1ef873917ea136a642c23d03ed320e29f857d08d21352640c02700520cba63fc4970d4a195c3794c7d8e762bf42ee4c7b85360a5c078807698f311842574c778d9e31d61aa879c98e70974367871c967f1cb427e8b3e98e313d42644c6f822213c2636c00918d7002c6224c6981d614aa406c91f1019319e1cf844698cb17645bb85b298c703c45a14c618f461e6c1a787d698bf00c4042881311fe208a471c4bb11c616da62ec3b308122c2c25d4c5b8e521eb43aa4c59849e1bea458c9151161238648a88e0904f24544134c578f621d6262ac2cb0eb5191e323852c9133245444c4c4989e63122629c64705e1314602580d6989f1ccc00483f9011e13c2626c2c30711312e24b811f0afd31263998a5498531e9c3638c28988f13542ec88ef117d311613e87269887241c43d4b4f8e562d3a620c24f0caa2f7261fc6070bf530f65fa8740920f24244834c3b87be30e624b8408986f1ce45c2cb85097530d639884e8986709dc3934b0d8b3605e430585ce916b22d4586828698631cc43cd4c2f8caa16d2408c811006130b657f8738985718142e54c298e5e1e6a613c57f11af236446b4c258cc616ca611c7950c91233e5bd88ce9843)) (q (ReplayFast.packedGroup 6 0x1ebc3ac4ef38f4e1e7a778c53109753bbe3de87569ddb1494775c4890c913ba636b85650f453b9e3d187010f3d3b8e1158ee29dcb04e41424a6994d20642771c22506d11bc637883709dc31eb45a74edf86360a7276ec24f1c1d35ce1808d729db70d541744ed984020da201fc055007d3b5e36087d69dab18442fd4ed38f4a0ce2712ce2500253b46121835e9d9f07c41aa82f09b2b0c0c6ca4b398e7a2ce41b548c78fce231c29c4ecd8c2a1d6a765c30500b214c445a4b6980b22da2764c19b0bf53b1e0cd86029d8b2fd426c4ec3861621be3f3886e972f1f045cb4399873210da1f4c89107d10dde1bb859281f3150c07c4ec18ace149275fc34f062a0ba275ec23704d5366619f8d98954f0ab455340dd86de03741b4444f889a113c25d40df81ca0dac06f80db0979039607280e109793aee2a8879e9d731f0c3bb4eb780aa0a1a75ac16306020a12759c1f10c953ac61558eac9d5f04b41c84ead82c22f92755c115021e0bb2754c11f06d621e459e887e96d305845b482889d4f07540ec823304d93a960b08ade9d470b243ac4ea1849e069a74fc61307f93a761a787b10f3d3a6e6e3816302b63a6602d83b5075e29b274bc133020a3a442934e95822e15e2749c4810a553a4608481328cdf19bc183876e9d1f058c2da4e8d8d061a040154e8b80e20a6234fc027004a1a7a744cb6f0819293e1f183e5149d3a1e195832d00553a1623187729d0731a43bb8e818ee60c7418f8463005539fe067852a9cfb0e742024e7b895a166273cc72305d60bc410783389cef0bac10782f09ceb1bcc739cafb0e7508a60828590827b08a409e81de99772cd4177823b197539c60bc85cc9cd305847344e559caa16ca737c279001939b65f98e6b91be240a734c8e10b69399e084812e9ccb03c40154a6b82b629aa6c4c5a31b11398e15c88169cc3042c0474e5f8b4a39762d3800c80a301441434e5b8c46396600c842e8b8b17142e384649caf13bc2428b669cab0ea42624c2b879a30aa5ebc68917ad394e0278ae484cb099438d4e51975226fa727c7bf0eed2a9e02c8bc1154e0a1a726c0550fc1392e41688c296ff2dfc39d4bb9854a2ee2724c21d065d391e209839d07a12bd63958af49c8b164c2cc847b0961390e4768b74985f05846174e418caa266a71fc5590aaa00e2593c693164d38f61d98bce8ef3194c3bc4e3b9aa2344a204c3b1081138e62a685929c6f12646c5c02311552bce1da86651b1522065798329110137862cd8de09c6b140c6e44e339a8e1cea718c2af023e0dba717c6670de938b60c585da9c570e7c714c45b07a137563048dd49c4f0f7c2044e258ff62012711c49707be135470ace15081138862bb80fb0afd387e24a84550de50f6e1ed84d49c3b047407185789c0f381c2664e1b8796386627984c491b3145446c4e178b9a174430f83ce9c2b2dec44a4c9b89ea181c64d4db1854a36c2709c50119352436395890c9c23184c5a9488f911e0f9a486c5151219383e24b86f894ab13f452a491d8e5624726b3c2f51acd3836688852a9c1714246e44e0998e2381e6f485269c0b37b42924e038cee172a700c8a30c9d37fe2998dfd80b612f26fdc6050b361a242e64d4b8af215dc07b8121092a352a6fcc34105ea339a6fbc4971806037c2be4df58d4e283a249c4930cb21bca6f9c5ab0e4d2f4e1798bd29be300442054def9bd214aa6f6c10f0a5520d60908807106937ae2be844f0af137a6074804300e9379e066800c9bcb26343e0899c9bc729743bd4de18c122d4a6efc67f0ef537766c38a4c8bbf061c48b88ef0bbd376e03480f29bb3142c6e44dd788b212ba6eac59b16b920c640680db1061040e081853f14992b9657282869ba7219c44d84089ba300f426b4dcf8b3a17426a6cd4d0af9373621f84ae9b532cf46d44dcb8796174a6e4c3cb098932ce65984c881f303e42bc4dc780aa12f2239c47309a9321e3b98777190e2b626e2c72b0c05370e1da880e9b83260c356897e97772604353898280a720345268d87177612ec1da83af1002014c3ee4dbf8a82135a6deca0f0d4e28326ddcd87178d2da6434882b0fe2219c44d805900220ecc54a8b69174536e62ce85cc9b6f166c6b183f915a936d60a481f49b671d9c4d14db185ea36726d0c5151b4122d645a84bc9b5f0ecc25f4227844e08b40d343ad8e7a244458483ac9b5b203452688011b0e0ed426043ad901a204452688011b0e0eb43f08dab80aa2eea1d6c3ad097536a639e899e9b4f13f46ab4da594361a9c50c4da393921a9c4e54da18c3e1d526cfc6f50de6092469a4d9d80b2339c5a582869b3716ac0f4864a9b330bd46cbc11906d50bf617e8d9580b60a1a6bbc5cf0b9605046bb4d938b3a1a0c2e84d918022103a6c7c665092a1bca6c5c1610b75321e1948b131576118c2958d8b09991f962bc87e50af92b663bb8ad90ee531a63bb8773043a321c634867f0d2600ac07580f10a5613346c6c48118cd31a63bb8773043a321c63480f100562aec2958d8b80863442634c21d09921334284846307a200ac1cf8c689b131afc2fc4d878a6614bc4014d8585560bea6c1c3d916b52c0e5818288892314bc2484d818ce6008c47e4d7f89ea1cb43aa4d7d823e02726bdc18d0316293a248c4910aed35e62e785cb1aef086c0be4d75849e0da217dc2fb1ae7) (ReplayFast.packedGroup 6 0x10fc294505f8906149282ec739133d416e27690598082023a82bc35505d208f43d14cc1822a330282ac7230e4a17fc67c90538482066a828c009000e0f540148182a09f1324266850307a1413651b875f1471412e3278649047a07d2717c24d1c5d411e32490470c991e5e39087970c9141263608d250c9a1e74823c5ab208b08ec0fa4f319e621dca821c7bd1aa1410610d802a9d9b1cac766503f91e220642a08bbe98af1ca462b503d887e40ee01580cb0a4d40e639586150bf52bae30b8aeaa06f1b743d150058216401281ac0ed025d40ce08a902ca06318242fd502f819e0bba5b4c62916d140b60868526907705940c88839107540ae0968596a05310a421690278032146a812c6cd0f35408e1a98fe6a04304542ca501f8592333a80ecdb312e1406e7d988d0a03306540ea501789f613a280ac03b0fb1404e2428b50a0230864174500f8a9e00e2806c44507f931961d983df18c9402e4d7816112a924964928952a0130a8c4a95007936a198c4d75005808e035a7f1c79f1fc61e6a61cc3b31871400e4f6897f1416271c76589449e3f260c78f897ea00314947ffc47708b212ca7fec3330a493fee04684ec81370164152809a9ff304cc09a80ed003203027fbc0f106713fd62b48ff38dae1e6a7f8c6d90f3938561ef83b3092e38545df4fef84861b8a7f6c4051fd710bc218845f07a93fa63b08a189fcf0d4401c4fe5846a075a7f1c11115a53f861d4842e9b6f00640ec4b698032075a338c2830ce10aa61548b689a73181c6db46e18cc23a3a300c7211a7117f630085fc8dbf1b7c01b86e09b6f37846db4d73854635ca615c68b1855348e2448d2296af1cc45ab4f2d8d963cb2693c5a71a4d3d662d58f589deb1ca477a4f0b8da23c2a7c5c729134535862cf8d609b6b08e46da4ca988fe3e2a2e0c5c119513c3e0a18f0e9cc3011c7304479885e11e4219486390c600e25c2c531170a1d027efca3f1b7e28127eec3cb09993f6e13c87269fb304645e64fd78f7a1dca7eacc670a493f4e1538305162d2e1e5c386f29843125c3528c2119e13f464828c589f9f1d4c05e4fcd800e01d27e5c6b11bb93f260388fc7857a0a6a7e2c2b7052d3f0e39787269f83052c0cd4fbf83363ef60a587269f7705040cd4fb98c0e1cac3ad4d558e521ec46aa4fb7828605fa186c86f06192d365a6842a8d331a640094fb58a1613227d9cb0909753ec600380789f5f0af42858071199d3eb636087b5069e1e725afc7ab16bd3eae3d583589f5304e42da4fa78caa1bd25ccc72f0d8e2e627d2c3150ef53b0e22a8ec29f471954444c15517cd217e444885e9f43237c2d94f9f9aaa2d2403a4f9d801201d27cdc011055e047c12784970afa234c46a884d1132241c0d58d910b622f727ccc3b5186d3e5e3fc80149d970a947654f95828205fa7c9c2b10e753e4633388009f1f19e43bd4f8d83b2075c0a081829f170e8c1ff45378cf21dca116c22d14990ec629b83b109753c761258f1c9f1319ac12686f48a93181c3ab44758102152426b447388ea11ca5bcc011055e2de27c3c07705393e1623584750de53e0e2228524983330641b44f81849e0dc2378c65517cd1bb6378857c874b0e941ff436d8dda0db27bfc3a508091f8610183688737201440087e111420e6a7bec739155216da7bdc33b19cd3de606a82ee9eef0bfc1434f75816201ea7b9caa91ca93dc6032851e9b17362c24d4f6f87420f527b6c0d50a553dae24b83b30de639ac2d94f6996f62efa5dbc531176d3d9e1d083d099530e8478c42499952066a0c4c249031206a27b2c2c30185180639086009ec7030c062804101253d8603884c89ebf10c473e84329ebb00c442481909eb7099c38b4bb582c22ed44844c9d86363272752c72f1d4938a65258e288ce31d844938b090a6212ec6e3805b0ce21dba7acc1f30c9d3d4614d829701e23d427abc273052e3d5618b831900553d4e13a85a105360a5c2e685cf01e2118c7a8c21d00553d3e08a80389e9b18545834f4b857e0b0400d4f498a323d1e00d842c9e8b090c1b080350dc93d0e127873b15f61bd27a0c5a10ba13cfe2b18f3d81a2149a79dc4f509893ce63af89a29e6f09cc7454f3580821322799c7770ee60c7c5a14f3194ba0cb43bb4f2f895a140c2c74f2d8c223cae0cb85fa8ad71eac5ab8f29007215ac1a9879e9e531eac36e83510f3931266248ae70226023a793c27504ee003247ec3ef001919c6103843908aa008c47e86709e4b1cec5548bce9d273a4c2934b6b80b63c8c5b584bc9e0b12542978f049e47047429985789e4303c403a4f1f8d4a260278ec24d101d0c260b183089e370e5c26a4dbb80b2047c145809f1b761fe400b4e9b9d3612f2531ca6319e13c6623183d09e2f1a946b44f158a1601d2789c50b01793aa61598ea89e2303ac06b4f0f841a07d2786c0ed071d3c2e2d1872f0c053c2614c829d057e05fa783c549068a1e22782c5410aed3c0e3d4877294d70c143b74439876a0ebc535439b95de0f8c21c839a9e03136423884d682b316d44418158844f063411385da9dff1f0c6a84a6d82be05660ac8a6c9dfb05841444efb8a1e355a439c05910e53be62d186d51d653a96368879c961f1e9c3ce430986122c5a439c3b3161e3a92145c30102c60a2a1a4c8730691026e08f809a9def092c69a4ef58a0a))) (q (q (ReplayFast.packedGroup 6 0x1e268fcd1f134145ce4f88983179625228b4c48b006e00d452c8360a2bb2c4c3bd5151977e27fa89cd13913d5453e3bd83750ee53dce2b28528891700dc13c8f731d260b9424585a10b8e1874302915489173dcc005848b0c4a0f4422d9172a28f0b6c8b4448b89163a4c16d877b1ee60ea48a791510902451a745c2b91d1545467b9848b1d260b6c8a7852508860ea43bd9142a29f3a4c06780350016159452c843b08fe11dc1e88421084a18a461a914f0f66163a8a7c02b069e04cc2648c151ec637a40b78f5689173dcc005848b0c4a18641e9448b9ee645e42d086050916453c2af9150a29f3dcc8bc800b0c360f3c22d86050c3a171c2d08279006e4574294448b8c361594366914f091545e61999172a2ef1d94517516fa2de26228bac03722a945ce7ac852b0a4a0b6c2b29168a2e33df450f516f947a25b451081611ef945a63bd91588fa309a43e8871a9ee73a4c16d877b1ee645a4240916d9eb24562850c2bf214145ae15f8296a2d33a4c16d877b1ee614942219158a2cf28fc502854114254596505854113f9458e51c8a010a82283a8b0c5a715913c5e78b8a069a37346c4a3515f944a0f7c4ef4f1793ca28e45198f17145545761729154a2b71d9450c5159a2a626828abc5b3132d45560cf8152a2a71d7c3b08a32a2a309e489d514f8b8e168413c803700161c9c29285270e6610ec17283cf229b054c311819e9a1f44846879123130d343e6878738a2971954758514992ce286c51a8eb11305451e7ac9143a28644c2687c91111be343a8a2c5ed02a5450e6878a97122e1ce48a0ca2f0eca28f289fc77b0ee60c543ea513d8a62265289dc7350e4d44e62988a08a26f2a5c48b905ca26b0a5c14e82bd00ed44ce2f68726a26328fc3b28a30a25b1d944f74d0f8ebe343a856c9fb14022f3c4ff4f7384f215948968f730e522ab42b2912d1ee61ca41a782791d260b9416d80cf0a4a1c9c21d8483028e3d9c3cd862b215944be3b089fea25b449421d9090a24b14a416d877a955f18b43978aae9ee709e47b985a10b8e449474983cb079a0b9416d80cf1f8618d40a9802b036e087a892cf730b8e16842b28279006e44945aa912d0c46067c0a982e50a4d44b600583cf2257116c2925129931e26744cd899918fe2652893c761130144962d082790f1f1e3c393448b8b8e168413c800b079e116c22f852909160b9420085ef02a53dce7b982db1d253dce2b28f7316aa18bc3168ffd0aca09e474983c705ca033c292802b090605a43cd821f0e4206dc0a9503599ea237c3b085b314312d563978b549ee71594292834f0fae159401a800b075210ec221847706660f4428184c90b2240d4038912112de3dcc891ca37139e28c450f82a71e493dce67a8761139228647b98b94a24328bc88fc7611475447618f802aa237106c22f83cea23309cc6f451178e6613ba88ac5630071444e015843f1a494446139864b0cf632fc817cf55205d443e0858047012544360138029066d1cfe39f85daa21709ec178510982f20adc14f46b9831a1ae42ed510788be1662882c66317cd440e133861103ad3ece1d98fb29dbf09cc76f51019d26319c29550ff9e4e0a7287ece53099943ee3bb87730cfe2c9c87cc0eb01e243de749852b18ce133287ac71b0e2a08c4105861d04d140661dd842d08b20e9a57ec16b20311cfe57e873e973b12b45ce50f39e4e1c9a878c725053543be2cd85f90c06182c0cd50ed8b36182c0b68ad4a1d70ac41278e72a1d30fec1fc80391e7e397c682800ca1cf13dc7b050e582ea0a7a871c08d0071389608e811f1c4939ce7398bdca1c3180c2fe859b0c6d437e2cd860b0bf535d61588d74a1bb194c3258d2ea1b70ccc21650938b36424a86ccc2f0caa39b2587c6cf161d435e0988390a1ab160c26250d384b6073a76ac6c71da943462228648a19f0fe400650cd8b4e2b2c30150cb91222012864cb130ef9431e3b9909d1c9d2b1e2448115158d431636a86d30071430e41f8804a1831114825408787f600e201ec03d010d09b60eb81d5042609b285fc9e3217b1d844ee426b842609aa85dc507099142e60b9829aa16f1b7401c50b5803e145c060503d8aa640f2859c275001942c6326864902a207d2204c44f081142be1a9879c9d8b3b1439c50ad806e00ac22190ab04de1a5c10f50ab8e221c1410f50a98a4e14940678a7c96970da45a58284967f1f1c59f50a78e5a13d42744cbd863a32f2852c93b05662632733c5991cce163a851c16d0b9d38c61278e30a14305ac14b509f8eee1dcc84ec68f1d0d35962fd8d650bfd426e00d842a83df07bc01c50998c0617ec30483fca12f1b743ce509586260c4401550938c12218a848c77b211f0c7c846c31d0055422e3bb877321130c7c59350878f4e3cca842c297182a0a72841c7bf1e651f8610487e09db3081476c50818f3a1e7c11e8489007141fe1729044a0fb0a8414d8d42a0f71b0c3628038a0f329c4324864f047a1b0c01c507780ca3ed283ac285051216dc0708455100941ce0b185b504120a12838c60f0d920fcc2fe506f82d60032836c219030541ae2d2800c9067159c01c481b88c61332090c4e51a31017625e85791ba2036c04b812100ba206c4194d8b8aee38746c5506994ba192a833c4e909e213fc04750658056418e21e8524a0c30c7c18e82db0056) (ReplayFast.packedGroup 6 0x44de1d489a1226e265c69785b2a46726dc50e8a2f12d228ec4e689850cba2ed2918c9af238e16da917ce2b0a4948b60b08986a457097c38d4c9795b63a2c64b838ea4533ff4913c5251c5200d463341518b5a054401c814d0d9e1e743888244a44b28744f59139186d2e164f78b851419488e3c68c1298fb278c5148a3b140a0f7c8528c7c8bcb07e412285e50e4d488691086ad0d4e288a910ca250d6e28b2891c2732245487e11d8235043d2b1e2458ac713d627c45e789ee958f122c5638c37145e2f3c51a521d8bce1c9a90dc73309d148661aa8a90a42f1d7c4d05215944228e46128a3ea42727fc2a08a0ca4231ccc907ca850e4d448e13c818099a7159436b8cd29f4333d4891873b0ec224447d08a18986b158461a51d584e64752906d19503d6192c32784430dcd482e7ac800ca413266c32b899ca40f079c00652058f7a2e9a901c1150e66157c5a880390486180a859cc332165348e01a8d22a2d345a44c152019462278c5028a2919e228da884cadb221147fe61b89a8a3fb054c00651fb8f562e9a815c7b7205547e66198d07001947de17f82f912e547d6026800ca3e7351c67b89cca3e31d8c4c551ef8ec626ba8f6cadb0531348e01b8360958f27ac61b8a1c8917239454b87f1122e1ce425d89f286eb27d461b8a3a86b7122c1ba835b1a4616fc8ca8ac7078a40cc8f4ca9b23cb46dc0064ac786ea348c2df919506b6122c8f28115236e2b1c1df800c958f47941ad837523ae2b1a8eacf550539348e8ea903306b6479469191b706ea122c8f491eb877a00328f4ce2b158d348e8ea835b06ea122c12183550476465469191b50e4a035421f8e2b05de1084264806900560c748f3cf3913414796245837506b62a6482351d586b60dd41998525158f2b1c8da51d38c4a184c37351b58c9a0b942954d238486292c006435b86ea0d6c2df9195091646d408a8d23007146d61ba835b0b7e46548d1d02d231f338401c50479f0600321adc35b20660d841ba903306b63dbe52d80389c5314942938e2b235a46021adc48b06ea3dbc81983a9048644945258e29087e003421084c9235a149c823835aa3171f248da435ba31645741ad518d947a1d7c51d514f91c216dc4cb504780d608d411d83510f261dcc8ea8155030218ac8c68a1d226e16da7b7c333231e449401c85251a4612247b78029208d44961218d41208d0dd624583750b8e47348a791d323461dcc3bd831d063e0c54015845b224a1e4c1af51e394f644028d1c48b229e468c8ac51e19532343429251d3806e08ec11a8c671eda14ac00682db019e0f0c8e951b7807212047b651a386aa2a4c1aa91cd153234348db514fa346453c68f51df936e47763b18a3a982f09dc60b4df193ba259451189ff1be2251a8edc9a323b31d9c4c54bbb89e213a42808e6086f32eec4c4437786f20dda8ebc45b073e0f3a8d1d1a306b5475603580690662474e10f802aa3a31d9c51f4df187be37c28d1d1a30f261dcc68f51cf938226f44e38cf11395473601a8c67231d472e6d989baa3931d944e451a38a4e14940868c671e6b00dc1ac437586ea122c88080d51a1a0b6c3bd903322b20d548db4d0d873e00321bacd0d2066347c3bd91010ee646b41ba84c9084238ac8d1852495cf3cd457340a9815213228e3d00b12e12d165a28d90a38b01ac00651c3882646fa8e0c5810b061c6a8dfc39d07f946f64c1897d12ea25444bd89731f3624e28d7c9b3135e26dc79289b4a33b0af414c4fa5883a117c2574d0d8666463c8d7919d1a1a44943b987931f4a1ef41af4fa5a35e0ccc686919d237a3e9489287730f26463c80787d4a37b46bc1998d0d224a1dcc3c9919d231e1f041af51bb96f61d948dcc9dd22a345445114ec78c2a1cac7634d0da33a46e48ac4aa9955234328ced1af06660d548ce4a499492267a3a1c7430e4d46e6199918f236f296401c51af9a3e453c8d751b586e616628d7c3330a4a347c8d7835aa3673c443bd51b1a3621d9c3b289b2a36326ec3b48a32a35f1e4c3b951ad808646228d1c79306b546460aa918d9efa265a8a3c02700520cd2706c413073a0f4a245c48b206600e48d18e0d091640cc01c8355228e4402706c48b206600e411d82431c1a16843258c67220246448c651ab89ba0ff28d2c24f138933d667a91a5143d383670691a38b564652706c0331c1a002c003910101ae4624013918107a13836245800b1c1a468c2d085c7156246ac01c80d3022a14a4633843f03e60f3c32586090c361b9a8d5c279047e46a60f68152a34f0d5c01c51a39c1a122c19991a30a4946768ce9158a34b28c432a8a36a347045401c8355233a45b28d0c99f233f429439d519d8ef60b6c29551938eca28b2706c00b000e464c2df83d50666009c7068524a327122c8c98c67232a00e408a9195205a00e28cdcdb31a8a26da8cccd010ece26e28cbc9b713522a9c49e5195848608ec3255193a31a149456386490a564646075877b1a3d46368c6918f822a0434294518d800e035c295518b9a02461a8c4c0e901ad461e6d989b8a30b36cc4db518382d6054a5edca0714562f6c4f25181884213228beca1f22fa28da8bfc5b3135d45f65e78a30a2f733c4474c8e918fd45a64bf8979130233c44ba4fbd8e5e3ef4301448b891600dc01a916908860d8468f8af706b145e606080c301da)) (q (ReplayFast.packedGroup 6 0x95c10f4cdf8886337a943c1ef18794a0e0f781529dd7110c7755281935a15044d5527f93120a9c4e8527995ca25ba938c3df14bd466e0758c509e0716fc3934ce999d2154c8cd852699d3110c2a78524987b192c53c91fc836f06dc2df924b23f61dcc3bd8be31e0630f493c8e2301d6314439387310f1a149422d8e870e5e49d42108425079633a2711c5270a5615946334ce985e625bc07591ad221e04cc93f4c3d836e492c3bd82f30ee63c0c5f191fb0b7e0d6c1d48a5b250614f42b385610f1a1e448e1872724ae19243258ce908b6083c743802b001a03c407780492502388c51289df146a28045df92351879388e93889e11422289c7118a02a4e348d49385281884210941e59280a507296c0db924b0ef60bcc7818be323f616fc1ad83a90a4e329429280eb08b640140158e870c8a00e4082928307fe2be44cf9235133a49c69388740a50b007416781cea507108421283cb195e4a064b7927f817a26444cf8aa7127549f64d687691419389e39c89171136389c4ce527b8df2080c37952798ace00d47ea4ec18ace00d4760852708b6319c3609254a4ef00e40668645005549d64cf9273931e26744cc899b14c6264a938c9171136389e4c789951326125c7134cc981d6332285bc565216d49be16680baa4db263c5df89989c4f263c7138998a4d727b44f38bbf13a53c360788f0ca4d3019c56e5267a4ae379c2dd802aa4b301643f552298db22a4a8ffc76323fd488e4fc853113cd469636c80389847308c2925187a29e00e28b8cc6724b615943d050c39efa16cc3339051a1860592612c7eb01c630da2c5d1a512c108a601c8d27001906de0db92590b1600d47028c67087e38ac3bd8b13084210743b98c250faa154c1148526984b06dc2c58e05066638ac21084c9009e00d4633843f0ef60bcc2128e870ace149c082810b1bd225bc06182a10bcb2b944cf458b8b1641448ed458b8b1606dc92c83a90bca18b42108425082630943bd83c709921dcc71482f322ba46b429e87d51d261e4492b899f001a41dc8b84c2587520f5419980270a4a14ac91c90050a7a30943bd8af705e604cc05e899f22e31ce448c891b0fe6235c48888df214a26744ca8997131a24ec2d990c5823e1bb22f2c58b24b20d6c66a9267230e18dc714842108264314674856c8b1706dc91485e50aa2153c2a68c670a5648e48b883d50b16009c91180d6a2e348ec2c187728b170f541e9802700521084212861718a2035c80280070ee61dec3e1858b065e02f416989208bcb06dc91492590bca18b4210923b07aa0ccc013852b22e22aba911c735182545c68b880d6a33327ac79289eea2e3488c3b945e58bca2abe68989a28bcb06dc914925906b615942b0872f18ce14ac91c85e50ef613243b98af701d6108428f879118a200e41e88637155e1c9c0cb8029190207e415e8245037e43c22f2d1c30e5e0f541e98039004e00a430b8f290dba31441388d270bc9401e2988a0a836f49640db9051231a0ea4803514f8c9208f43275139855a24ea828c551245e14942938421083a0ccc2c881051c5106de92c83a9036e4634803c7391222237c8cc9214984b0f541998027005214ac70290051a22001c825872109de342c2b68b8b8c9a00dc0fa41b7836e477a2ddc645007106de92c91370b76461c31684210826107466981b706b610946128b8b11be26744cb89a10cc639527b2d257001930962b383a907aa0ccc01380290a5648e46888c510072001c36c904b0c9a1c846da908104621f5c8ef873912222c247b29051039e0b0c61289f5130e2f2c4a64f65856e0a6414d82f302aa3df48b8914f227224ac7b241b7a4b244dc2dd9187036e18b47fe83c70842401a928c16902a5466e01986e724a9401e2928443099238a492880330dcd309639c891111be30927b2c76f0ec6401a612cf650ec630944d74f658ec626d2322c6d903ca192a0dbd1370a4e14942dd918724b218b42108ffd078e10941ad83a9099238a49288a410086041408586a30c8a190c00681691eca1c8c3c58153030e06ec0db80c30722477c39c90a51222237c8cd873f1451466e8cd89970e7e198c512519b8ec645fa7b2c10b020a47e43cf8de91eca1f5a8c3c61719aa168c715922f0c9214ac36a810f007133a66748ca58e5e32922ddd13724b218dc31784210826499c1e3835b0752461c67485bb0b4613248fc806b00e6179c9274ce98b46335475285670f223c2c674864aa30f44dc29392590c6e18bc2109267078e0ea42649251008600342f386d11a0e16ee8cd91871b66244480389af238e237c2dd50c58b463354399921b0ac600e4862864b0c0607946da52678b4633541ea83330052193c70281ef2095499636e81970c05498e3d1925b0a49498667a83a9066614942a89121158e1ce448888df22fa16cc89c525f84b60e2a0e1c29903860a7292ec54d0e69489e91d9226a4b7120c6335259a4962f8c8ed40418082003292bc5ab03de192a92ac0cb01a2493a929d2470055493e927802aa473149491c852a97ff38ac31986bf17fd49462938a410086493e6cd800ca49b1324022800ca49747c44d05249a35a0a72923c0690019491639c890f16f648fc3b19243934e49064d58bbf136148fe5028a29177e278a91ec16112a548ee88084c92473043c8d6523787c6135291aca4912dd) (q (ReplayFast.packedGroup 6 0x340db80b706b62d947b084c900e601ac28e879508b60f1c00e86331c0a1f3c89b8f5914b245623cac2730f2914763e782730b7e171c1e68d2b1eaa14723e7c2730f9e398a63dc0b7099201ac0398f61036e0d6c63d8f872236183c71583d1245e381422f800d0a9e4b1c01c871104be399a88dc35b036e02dc7c384c918f601ac88d8e2b0c6e48bc702854f001a09cc2d3816b032a374a7c3c4c918f601ac7b08f87223638ac319801d245e38142a7800d226f09cc0b5803903da064c12e82e90526073a88dc4c9217301ac0398d6784e6359a7c3cc7b00d601cc1398e638c5a359e1e3879498f701ac03987cf84e60f343cacf550056147690382e8816f0d6c0db8d6704e62d947b687950842446c1e983cf0b7e171c01380291cc6137c63d86070c0a182c28b851d04e24afc7e187cf001a09cc05b85950a9e4b1a05bc0ab016e42e263dc1b704e60d6c6b3879508420f4c2df84df18f6145c3a3872689bf137c2924c7b8f2a10841e985c7036e0d6c6b38f6d04e63e1c3a9851318f53e1e1ad81b71ace3db43ca842107a6171c2df911b226e48a495b800d04e64a9428e92d1257e4b3c7c352d1853a02c414b52cf8a9e160c6944f87a54a09cc29482e11f0d4a7601b819e9f0f054c0c3929d133e1ce448b88ef1f0e266a95bc5510a4944de7b6920b254a49d23cac1b706b6359c7b68b6507521e541ea83d3004e44dc312862b0c264adc0068f5925a20bcc187892d99ea4b2c2d98a9711be24b448192cf12d628a451b8a31139e1a945f952d184e60ba40a192aea59f1d843b792cd932a14c44f752cb9fd2287a964c91116124a9a963c2730b4e00e40cc81ed243b487412252c59df200e289bc795036e0d6c6b38f6d001a2d947ac91369a5300e46e98d2904661c6a961d2250b6e3df424589f3147614c450852c18f1a1c9a912d225143d4afe06985530a51385e02787ea8f2b06dc1ad8d671eda09cc2df85c70f2a188430f8e1719de007c01392b70e4e1494702872d0e923a447b18c7aa57309cc95c52bd8ec2288a95bcf6d16ca3aec88647958b7e06dc1ad8d6716ca09cc3ca92b704e616fc7e19158a5771a9c4ce52b78c9246a62f38b729ba746a401c47958b8e06dc1ad8d671eda2d941398dd30c360f3c0138e630f2a4564914cf6d24153e1e5ec89989cc709cc1878e631f0d1e56760861b079e117c2e385bf036e3db439385250f2a15943c6800d0e3643d401c823302a5451e36091129ba706dc5b2835b1ace3db46e9910da416456275ec649229e1b9a6e9c1b706b6359c7b68b651ba60f3c01383a925563af490590b3a2421ce448889171612226c953876118753af61ad8d671eda18d42e38273226a16fc2a8852905c2193c93a4dd38b8e09cc1e48f5523aa0ba459a92071481359e139845b06663d542e382e9166a475406a8a4103ce3432684c0371a112e2e292852b1c0a342c688856d000e2e2c6094c1fa47213225bec24500712d264ce89531ace2632582d2392202319c01a91ac91c7453c7768c1e836f476c0db835b0e522c1447186070c2638ac1e883d3004e314491c8727099217845be4b05836e1e943b948e386b606dc39488e31692374c2108b050f623af26e9c7291c560f4491780270a56159c2b292391a2200e42648c130db22df63a6879c960b2d241ad81b711c642cc6e983a90c562df458289b896fb06dc1ad88e3169218ac21090b31ba613240278763135e25548e389b512e22694599830505462df2859c7290f5a3b9c3ce85670aca1b3c01c4dd39ba638ac1e88631004e451c15f8c5124720a626e9c4210e52489c2648d0723892d260db88e306b61ca42df8727169242cc3d887531ba63144664852aa1671ca43d8835b1d7b1e743cf85650ace132491c91a522e12d260db872911c616fc30c86210e4e0d6c75d90b30c3e0ea45a48dd318a214ac066827d029e193c68f4b49a55613240278b49134e25544dc89ad136226d44b889ab134a0f7c24b83051d792d264d0899d169226626e9c7290e9a1e7c3ce922922e12d268fb804f132a25bc4c98dd312b2255c1ef849720122d226e9c98d0546263c14383df092e374a75ec2a31693374c14348e386b606dc75d872907524adc1ea83d30666009c01484210c4a18ac47187b116921e7c3ce910d0ace3af41c5838f058e04c2471d2bd25764afc4d791c711c626a295fd2bf0ec627d295fc763143e25ac4c3816111c54af675d929b25764af44f589f513e2256c4df89770cc62ed295ed2bd0a622c1650f896b139e261c0b08b0512114af63b18a12a577451c0138c5100524ae491c829d028e3c2295cc7290e4d4ade0db87290b7e171c30f8e1723ae009c6288726a00f401c4f65223a446281295ac9a1256744f44c852b1946e14c45075007a00e28a2957c29d052e0b0403b4c518a5638146284ebb8e521ebc75d50b78ace42da956cb7513c54aae3988c351932121c1ff4c3b9452281451b8a131876278a26fc4df0e4d06de0db91daa553141c7b052a79462283477889ee970b2e1451852a58a9a14927e2cadb1f894a8e8028526a5431d9c4da529f913a242a94eca3d0e72245c4778bdaa53726e44d6853113514a5e0899296a533042c2785297821614a294ac0cd0a4d4a4e3b3875f13714a4636a8038a51f03cc015528d80de1322945c06f21753bb62218eeca513) (ReplayFast.packedGroup 6 0x34a46e98c9f0dbd374e1ad81b7029a061469485ed029a0d6c0db8185170a34a67ac852302a1327e2f68c538e4a148c6294c3d88b617b25fcc279193d2e162918a8305d5137e2f5852302a22a0c17881eb03e200ac078800d09be46da537cebd0a462a141754a3d9eda381483c46df8bd6116c29181510bd6148c54182f10dbe07ac089800d005603c402646df8bd6148c17881f123c917ae29582e10c9d054613c815089bf044c02644138ace09ec06a8ecf236d06160a681b706b6149429390a9088607ac0c281eb01a62a6455c821914de30f20c2ca8505d105362098185029a17ac0db80b706b61b7c29e8d8d0a5638145c284df0c521dec5d48e8105c21c043888d0f0072157c51e91410e7246ec4874a3d947a49fc5fc4d0f832609125fcc73b121e2dec4f28a2b0a7a2efc50344df970a06dc0a684df016e1dec1d4831522de45dc719891111be1d9450c898117f225925c2c14d22b11b7e0db85eb04f20d6c5ff81e705d20c7420ecd331341104e0a691590ef606dc1ad80b7030a137c2f5814d0826363429580cf0c5a38148ac831d00560f1c18a82e105e6109421086df0c5e0ea489f800700f2153c2a680390326443c12281c922f204bc4a1441384f20ea45ff81e705d20c741888d0e829b17ac26f81b706b6388c0698413029a18a47158a5900721b3c0f6819304ba09120a6c413036e17ac26f8185016e0d6c319841d170a2f8c71180cf04f22a4c36781ed05d2335419c8259048a1c6c0a692c099ab1b3c3da922a970b06dc13c835b24c62ffc39081e720223352209c1b71c46033c06985eb04f2001c26f8185016e0d6c1d4862f0c5a10842128413186a34a42b28551007207b417482f3170a0c7475f802b02660f1c03c8943a21e25bc91a80bd133e1cec4888b0922e6466455389471e4a250a5c2c2791c46034c6948565007207b41748193019e0ea493083c7005605a412a8311039e0a845c2896e9a5309e41d48bff03ce0ba418e831112de48d45c2cfa1133d137e0c281b7016e16fc2e385eb000e09e45c2861d0c36007c66a8d291752420c3bd82f3063a0c7c6958bff1d22475c03c852b1c0a0b840a98187253a09e42b682cd09be03144d191771a8a245c477899917b226044f78aa7128d34a60c285bf0b8e17ac5c2861d22b233560db82790e4e3b0466a85650aa21e347d28d2899ab09e42928bff18ce079c8ba4b85836e16fc2f582790e4e06145c29159227e1dec18e925d17ff1494293845b019e00aa5c2c1b70b7e17ac13c87270b8e061405b83a91c46034c5ff85250aca15443c68dd300721dcc0c98635079632bc89089a120fa1d845c24bff9c46033c2df82790e4e1cc42e3845b18ce00ac01b81e722aa188c93a45eba3c606da2f3ce55005506160db835b030a335477c85eb17fe179c13c81f31d1700e406982f097ff183c3088bfe8bcf17ac0db85e70c2e38ac2f645e7830a17ac0db85a306b618dc2108a9b1cc61c8c2f385ed0c96116c199852303d600ac26480f105d5398e0068df184f61c9a2f5c1850b4606dc1ad85eb04f246a469b4d678aa600e22f5c185036e3be466a835b0bd617b422d85231ace1c8c17582f1041e00ac0788039022647d26b3ca8316e517b67b6800c8bd72a6c0db4185836e02dc2f685eb0c1e184471583d122023db40148185001a09e42d38d670ef61c9c17091449acf17b42f580b70c220ea44cd899f192f1ce448888df132e3df42d9865d182917ae2f681b706b60ea42f5910101a603546b3800d1be2185c9178c97227e450a706c4850912180a64bc1950b4e09e42a78039192e07b40df921c9be3169c13c9101019e18dc1e3802b03ce0ba410c91331be1359e39792630ac215948e180390dba08a22f5c5ed036e02dc1ea83d30666383401486171eda381429281850bd600346b38279192d359e2a7913f22b1325e2d38dd3033200e22f5c72f0aca17ac3928c968bd700342d38dd30bd608a22f6c1b70b7e171c6b39101079a0354067802b1cde1c9c2f68df10019395618e877a9be3079c0a94d678c1206dc2df85c723ae3db42958c971cde1c9c2f691590ef60b848fe4c979cde3f0a63dc99d185e254a585cdf116164a9a5b7cc3b16de48020d9c1b304893056916896a8fa3287c4b58eb1130d1d265ba898e8a3b4ac44f8420b945a27247c0896482a307cc17840b7816e06dc139820b0a3a054421084c30ea61d1c715829b0e4e3db40a3800c82a306dc05b820b04e613240358749016e1324035815100191f3e73084ee82a3082c0db80b716ca14741ad84c9217248bc715815122d91e563b089a082a314f470284c900d609cc39492ab0aca1c9c006872916ca3d640a889a119ea265c72a88dd16f61d848dc4749a2c2003228ec2730b7e171c1e687270e923d5a105c1b716ca02dc10584210986147471583d1245e3db4014845f0f2a1f3c0068e0516ca09cc2d384df0e4e3f0c28f85e70ada00dc60a87d102d63f1a3e8c7d10c6d3056139830f1d151f3e1398633241641bc3198fc70a3e15848ac4795816e06dc1058421098614747158f6d16ca4adc886451d8b8e0f348ea420b816e13240398c7b06b606dc5b2851d041601ac6b38e2b0752003413985a71eb23f0c8a1420b80e609cc2df85c7079a18143058fc31eae3d540158c150f9a0ba459a820b192d147605b84c900d6))))) (q (q (q (ReplayFast.packedGroup 6 0x127a0dbc61d1146137c109821902e229bc0ce844115623f1c7bc81b7021e1e445be4441888229620dbc8a31f8e0ba47bc810f0e4606dc63b8038a04b159481251458f1e0ba28a1c6cd0f41127e13c82ef05d2033c1aa834f156200ac13486cd093e1c6a7bcc2e90e463b9a26fc0b709be2abc2ce85d116ca1dcc7bc9143228a377c18f802b087e48a28a2c2191bbd3de62ce861d0e02228c3254f4fa3761d949094dcf84f20bc41228ab494df09ec7bc49298eca288a26fd1590b3a24a46e78eeb09be46547a744df9dd63af4222843f09be29ba6e7c0b7125245646e7859d153245140b890a8a28b02dc0069143888a0e9c32484871d7945061f683a6a26f2a6455b51338a4e1494067843d005544be54c90638a4e033c0159063001944a612386f913393c562668f150989294e529800ca23702dc2e8510d8b2a109c2c94fc791463f1c0be4929a21a45642ce861d016e24a4139911b0ac644ea494c59d1d6642cc4948a730c9e148c01c811502a22a0c178510da2b2167405b910d0ba205ec854511b8b3a3acc88ad0b30071443688691589d671b14759510d8c3a02dc2ce85d12166228c32586c521eb00e485ec0d30a4d42e665484f0a167110c3618648a12f131426680710a3d1106220800ca11b110401c507d990a43d283ccb3505de08ec0fb506f874e003281ac2650055404655b8726a007086419c4fc784320bb27d2c03901a614b2707c9e5142a383c51c4c8b9916268a7d0c01f24dd0dd68ff83749f3f3d5413992ae9f031cb480b4f03888a0032760ca2f186e27ba525c6c1149534a6303861307ad331684a82ec987b256c4f789eb137e43644bb4b6f9f362532559c20f04892aa62b28567161600e2496c1191499179e18e8ab286b72edc54940b7816e00241cf83a10bce1d1c1ad85248e8f1dec3b9852b1c0a1d0c16f8f1086b702dc1cf83a1029a0d6c68f46e78abe44522e3c4890dc90f062a78d6686b734a405b839f0a56033c70286e70a7a0e840a685e706b60ea461e8e910e8e15942b080390782171c496862b0c2a2dbc81a8ec0925b171c67a83a100120ea45548421084a0eec309802b259624b40f185b305e60ba447288df04e6448c3f88903221e01e44d0821f017a400c123899d0dea1a949534aa98c62007c585874d0e9e1d0c7b18273237a34cc4f189f512d6287c50982a91299171e39483a90b8e0efc303862107863c0c00f802b05be0b9c5b7821f046e33143a6874f1ec62aa21e0c3a1073a0ea41e283bd078233d40158f810c2a2dbc4cb85b31f0f237c760c903225134468e789c8987b34a405b839f0a56033c70286e70a7a0e840a685e706b60ea43a385650ac21ec466280391d822c2c3518c3d0c562dbc89792bd188e0f7c85e4c3d9a22002c0c08631077630f2760c273061e0aec7604d29816e0e7c1d0814d06b634a42f34f8183c618c4395872705be448c10f8eed846e08cc6e24ec185d208c41c54e7993ba25944c089ef10e6251a688c5c7078630f684a8c3d00551b9e2f38bd1016e0e7c1d0814d0dce347a664ccc91a211b9e2f38bd1016e0e7c1d085e71c0a1b9c2b281850071374e7868f9e9a533aec8ac45e7816e0e7c2f3852492873c4492445e7816e0e7c00485e7128614ac70291b296171cbc84b4aa98ec22c2a4a1c0b70bce0e7c1d0814d1a3d179e05b839f0a56033c5548b650012374c03c85e707420534702839d00160d6c1d48d290aca15842a88039210e3b0439786dd1e5249943018e910c6e060411c8233084210941dd89431cf200aa760d0870c5a18bc1dd802b063a09543be879117093afe4bb816112b5374e3bd83c1211934a605b839f0742053455745e78786179a554c0b7073e0e840a6852b019e38141ce87470aca15842a880391f4a374c5549261077a18b464bc637176f1cbc9324aa9816e0e7c29580cf074205343a385610aa238142b280391f4a374c1ce800906b60ea466a86cf1d222aa430786110e5e180c11c910f176e3f0c28b9225003e09cc03c80bd23e6325c51d89e113e625a44c289cd060a300264bc739192e4b225dbc61116420e7c29580cf07420f040158bb705be3f0a5dbcd2921552aa66e9853d07420ea476092c302aa3afc1dd8aa914761ce44878b7b247d2aa69128aa9145e27844f98bb714212aa639c8aa914c93afe367802b03c6096438d8ebf043d3b066e986cf07420ef41e086330056095438d8b851d7f1e3416f87269ba70e841ce83a90b8e0efc1e283c30056078c6e990b31f861cbc36e860b05be4384119821e9cf30bcc10f4dd383c6171c36782590e36087c3c682df1e0534a689182e8993f0c4461ec1e3251129964ee8a6522a12ede32e8bb6970b078c0d9821e8e8f02dc1cf83a10dcf05348ac41b788f6122438d414d9c0a3bb48c340b7816e05340db87730f4a2aba2dfd03f16e906de05b841c830b1ca43d68c76816f06dc0c280b71532149429390a91572034c10c8443001a16ac94340b7830a06dc1ad8d29016e0c7c18e8c3d005502de0c2835b036e34a42f685bf06b606dc69480b708b6148c62983331c56425421084c9150603c473c87268b7f0d6c0db8d29029a02dc2df861f0bd6475c541845b0a462dcc84a87471cf203c42644185836e0d6c5fc818515351b7e37391d30c0e38aa0c2c35b036e2fe45c285ec829b05340db835b030a) (ReplayFast.packedGroup 6 0x4b4e3b389aea4df1d9c4d850618c5249bc31c876d0dd246ec39c89111232237c46b8767132a41844d389a907662f145c9849125a5418633c87730ef61c048308f8315324b5669b800ca2cb267c26f9217031645944cb52d185ea0a9c1b451658a7a4594937c679016e149c292877b1f061dcc266843f0e02290492a831d235945963148679016e49bc96891bb22c94b4639c891711de244458488df0c721db431486e923764b443c0899516ea279c1d98b93178a3524969cc2525854b464ea854113ad4b3e0828038a4df14f433c926f0a4e149426284cd087e13dc8f28de8a593495401c526f8a7a1ce44888b0911be18e43b686e924de1d9c4d389a907662e4c54a8bc5184a4b1e22b92c3840e3602937c679244a42a418e826324dd434669b90d1001a32fc2228e7ea38313142668073197e00ac728826323814b0667f800ca57b42541a052b78ebe28a28e7c4ab04ce0adc3e58adb071512ae25591cea42719f4909526f83d629bc93752b19dca0642955ce2b09994a9e2ca80e70a4d4a262d590b32511430600585a921814a76006928980721b1492b4d258f962c625f7c5a9088a0e9c5f78d24a50f3c84266527f8ec626b2937c00d24cb05a40f4821ea4c7004c2075261858604b41c9525d8ec626c2924c7cb024a2c6291fc763134d474e13b91d2a45b287c4f18bc513e948ae21f8f58a45340bc21f864ea44b16a422290b31d663e92817c273205e00aa90eceb30071484e18b826303d605d410f457b8aee200c23488a90af546260f58d9b14e64622868cd37001a16a4868520981aa09ec54c8b2b05e2481e2b191ff83e200e269bc5ab04f234da35dc6bb07ca17620c5c18b133d15ee526849b023215ea8c4ca6f001945062d484452281062e26f86331a26062c7c792170cf202dc3bd84cd01e200ac18e91daa30325c475889549f273f1c03991809f1f19ec21f84a9078e1192728c5271f0645bc2669255231123e6032800c831726640c584df1a2618cc90b88f9132d39368478f8e91f319e405b91ff237623e44ad895f0e7224445848d491c9a25447288ba912ad394639c891911ae24445a388df0cf21db431c86e91e460a9c839880911f619cc2d985b5087201545f5828691f346ec33c80b723fe1db431c86e911f239344bb8ebf1ca23ac41588f931222237c5a382851ae616dc18184551b01393633c91e491f3265433c86390dd21ce448888df16122d1c6a488f91c99432623485d89c9b1db437491e52192351c4b9907302c2393475848f98eda18e447c91fca3ff19e48c350c98f8243228fed1e512dd44761a08cbd22394796743877aa3a7010c14e5187887e12a42325035997e40d2101cadb04e6080c52b48918ebe27d23f0cf5504e60d06175820385d2033c8e9418b89be344c3199187242e26644a9820303161cea101c2b1175226320c5c991122e23bc8f2891111be46ec33c84070dd2062c0af85b7075e080c8fe85410a8a151c408889107ce1e042ec42039222237c441891711de246c3f987ef16121db431c88f90fc2080c1a0897a831746ec0c551fd9752270a1a0c34116ca26b28e7c67b016e473a47fc49b0afd062e203818b132917762d488fe8317245c47791e512222c242a085450a8e17740c58810a3cb063435e85daa3c7115c2d951d5895a1f2c8ea867d04c94756015812b2219474e0f5802aa39f19ec8d951bd8cf242a40f5831d14e629bc00685ab04f22fe48598eb305de043401c51bb8f7e14da8d9c43f08c9062e448818aa353140c26251998752303c05b4d9790060c346cb8a4c918308347db42038562151c2a28787068638b42ee88111106057c10182090ff606ac46080148bbb151c029418b8006062c1f385dc8cdb0ed433685b2a18f1efc863446f88de0e628c3c4df132d41d623180b6973b1f2c0968b9c9c9b0aac33988fb1012016c14448f982c20aac39d891111be16dc7588455122e23bc3f7822712361fcc5a38e4d0d7623e41a287e10ce623ec6ca880891f30aac40688f920e619ca726c16105561cec48888df0b6e0ebc48b88ef168e3ac47168d7320ea3934144517781ce04ba8bac4c5099a142c6f4517387da003235bc9b10d6e26ca8b7c06b0999137e26f89a2a097412c6ef44df89be47628b6ca4f0bb1412e10c867f0b3a05cc743843f209545463b38970a2870a848a182b49aeb26744a98d751319137e8f384df0cfe344a8a2c54d09f213aa265c50b0995450e036829ea0fb48244d0441989e210642764fc780e613327bccde70a4d170e2e180b69ee729bc7374a6588ba14923c7ce9300711b3603682d28b8b033c29341b7836e278a22cc4471ed9084e3ca8a64836f274c29889d6833b137c05b85d1036e05cc0ce835506ae084c134d1b71531084e2208038833b02dc2e881b702e605ec139861b09be084c7aa830f04d21c3c232819d0e4e1e34293419d9eaa10ec0b980d501a60b840ce426989be09a4178907d08b214aa134c0d501a60b84220819d8c3a067401c86cf001a091421e87130b89084e139907901aa033c220802b001a1c9c21e83a70e62100a0dbc0b70ba2187426f88a3036e05f413c821304d21ed480180cf0f1e0bc2134c17d11463de41aa834f05b62ac41348f730d9a11dc38d4f79828209e417880cf01a6400c24f80390aca450a24fc6cf04be0912109c279228a)) (q (ReplayFast.packedGroup 6 0x27c429cc3b50872008c29c8dc6884b260c6e08939084a25ec39c8be71222245c46f890711de1bd46c78b5904023ea48284425880e15bc72089770a0646a477f842512e64b0c43f4e418e722f9c488891711be241c47785b30dea1bcc5ad83b504022e2e2348e368f9f4b7c5c5899089f322241e091e709be062c31680b709f21f3c89f91b08f9f46a496f877b05e61f3c553912c97172ef43e7c765128d13e605b91e709be062c31684f90f9e009c014843f24d646cc24e8ebd0e4244fc5c547cf89be062c31691e70782222405b915d0f9e49ac67447cf99d246a43bd82f3211e45443b3919689f302dc44491e709be062c31684f922ba10fc8d988e30a56105c21387210f9d13e626f818b0c5a479c44484f919d31f543b944f9816e4504935854d09f233a429391770b22105c8a24e39992a00326a7c971055a24f264ac1eb14dd24a6852873e9113267c4cc89291c72137c0c5862f0c5a222416180190e72245c48388ef16b2061c7208c94925338e426f818b0c5e18b48f3888905860064494842708421ce448b890711de2d640c38c950ca61dec8d98b12992b1ab464a8be69253137c0c5862f0c5a479c44489291cea0c5458983270652353c21f80b708ca105c24e8ebd0e422e2c295900509dd39d671c84df031618bc316801924de194c9694e39831626725cac08b001924a616180190f8604b4288910d1c72154c7b14889933e26640c589290faa48ac17984df0c5e18b41e088892326488400c91e725b2194c10e8c89065e00ac55d84631eda4b7c5f38f1502b6058c8e48b95054e244448b890f12364b0c39f8e75161223bc58087f309fe3b8c5ad876513fe11a450689ef1e0e014a96cc18b12524b6a5a6c50b098924a6444892909be062c3168511245618bc1e08889232600648f392d90caa27244c08b951222245c46f88ef169a1d9c253908f136548ae0c591e725ba48aa96fc76513014b76444926f1252194c0c5888925b2464a444c889133d49be3bd91e69113479c444926f150e4762937c18b24de4b6e3ea877323cd49be96d888923ce4b743298a8724dd4b7626f818b0c5a22248f380b724d6423c8ec52db91120f048f384df031618b44e58983054e1cec48888df23324b6c3ea92dd0ee54b6e96d92dd950e4a8296dd26b211e4a82444d1e703162224915c7d50eed22261e091e709be062c316862f1112378c3bd8653245649be93792d989be062c31685110c5e0064969c73925871ab4488891711be241c47786f3091a2d32915c129004a144400c90a90a9a154c3bb85871ec60a8439d8911122e237c4778999169b1ab48cc8b4c91131db44e58983054e1cec48888df1612378c3bd86530b6a16cc0b192a1025203642b780cf01e6013c03789f1076a231c25e4817938e0a9c4bf43c1933e479c26f818b0c5e0f0419282b724561dec4448817236148ae8f383c1064a137c0c5862f056e1dec3298be702aa0c9414b829f04ea48aa444c653111148ae192877b0d0a29743438915223b019c7819238922b033c48a902e8783479c0c5922b09be062c31683c1255246a48cc8a97122e467a1e0d1e709be062c31783c1223a0c6c8ec511d8ef6194c6448be702aa47641399135000e035465d43c189be062c31691e72586476c013802504e6447481790a904760f02963c43b087a1012961ca5d016e1dec7988e870ee249ae25391b2a4931dec8ce806d14b948ae3ea8f31236248a618d8776a28b39848a251cf82ea00aa882c8cd21510a0e33185310e7244144888b09124e12f4141876ea37b2fe400651b7891a1be2869c19321a514e64648538a2cb03b40778298a1ef1d7c5024bf597ea2efa6ebc71b1bae19327b0c50b1ec1426e33d922aa0c305fc0a38143245123fe830877691532004401880d1152046447f50618e0a1dea0c5c18b13453ece65f92889eb309e41774d2584760baa687c0b708c92fbe0f182e885c3099c25591cf1a4a49245a8812b05c200aa381c7770a6e1dcc5a18c6301d643da2c2c585025a426a248d09506960e3a170c2b702ea073a16ecbfd1be1062e4cf84df05ba485c0c582e122b646c4314849117523ccc38280b716ca1dec179876513922604339c2a721f9124639c86e90a7a243c381891911ae2dec48888df0eda1d944f791b917262f142a68207141a124433947038eca2772170c2dd2362485c0c58a990a4e149456c80d30e0a1c04388877b063a423c17082db226610ec0068d0f007119ce3398fb311f614cc40442dd933e459490b818b09be418416e92d30cf202dc7268027005210fc8d98f6d1eb21c0c00685a922250b7631482dd13b649bc33c80b70c721db43748b65237a25fc50587391222246446f8b0911ae2fbc4f68ba90ef6271c26682f3054e394a5f7c49125850b7633c80b705ba2ea43bd8773099a0bcc38780f123664794015831d22a21d9c87e82a713490b7631c876d0c521ba416e8767134e26a439c83b3172624446128c3711be4b1c5e242dd8cf202dc39c8911122e243c46f8b0911de2dec96c926b0ac64a245f782dd0d8a1b9a5f7c027087e2fbc2f642dd85ba44748da8445001a46dc0f8908f14dd4b668de89950c721db43748d492586263a96bc5a900194b0e54a8bc515be14cc96142dd8e4a192c16e877aa37b19e43df84ab211e1df2830d165242e062c26f9061237a) (q (ReplayFast.packedGroup 6 0x2dc0338fc70c5202dc0108147005210fc8968396828f1b0401592132382425c2b08e5080cf01743198f8f00ce3e4c01540678042017431980b71f1e1b0483f8f8f0d82133452d916f1ca248e42b384452539017601086c100ba1c143848cbf0cfa19ec03382e10646051c15b8b19071603b41a88bc103771c8c14c41478d820b840dd8f9502fe051c7db8651088600e41a8849e83770b840dd81c38f3a40947f341bb8e462b740748f0d0f32149a033c0211d560734360805d0e0a080c39c890f16f6244449388df0cf619f465f87070e12194c03386290a2e1c4c91686cd05e6070c005827502d616ac2008cd303761e743cd856716a24a0a0ddc16b04ea0a747a8923901d206ec320820e8387447410187cf03861e743cd90450a7a159c26b807d038a04d40798523019a2a1e96b8650838b0af40e280c083871c8c88e81c292831c8c036919c838b071414f471384e6033c3f08ecf1cea1e64854406780423aac02e806724951b363b787632535083e29385670f322df2101c5611861019e33d867d197e09cc18c902f1f6e3d44366829c80bb073401086c100ba1ed41709289040618a4133871b00ce009c52d84ae80cf1b043da82e100ce0dd4190820f02622c621bad147171600aa170c3530573159c3d042038042073402e80b70c66461c56d82030572006c033802521821b040bf82e10c9641141ba800d0e4649a2170c7b50e4240944a042b9804a0ae4036812720a1080e02e80b70c66461c56d80210f6a1b0481a87130946080c4a0802b15b61b0439087230c96191410682e100ee2b724a0c7b5215e0cd67f3879c84070ae41c9838b02463f9a033c34f1f5a080c390843f184501760108eab0d82443402e8027004a430439c890f16f60cd400680671bce003413b8527009a14f42b0807d09ae1f3e0ac8a04866b4a242b392550a4d05663b189aa80bb443405b802100ba451c0158721087e46cc387904880bb008475581cd00ba443436087cf0e42056452d862902ea098c1d28521186a0cd4773856700720794122818713161d8c63e433586760cd401c921f05e62a1c4f489bf1d522502543c73912222c24543913d13412a1e7108a951c811f3e3608d9b0f9d05663198407003600843608d9b03f63aac0e687391222443405b86e90e421c942d483750676003401d82b5233e0b4c6d48917121e246449088790fde23bc5bd80430a4e15844c9815913210dd60108ee70f3a326468a870f150d0cd62b3902c80bb44340108eab00ba083c8a3802b066a1c9421f92392339083e3608d9b02ea362c859864b0c92191410783749b170af42d4888921e101764c880210d8202dc31991870056366c0fd910d00ba1f3e859864b0c921914107820d06eb111400682e1a3a6089e01c85670a4d03e63cc87ce80bb00840e68eab0c661ce448d87f31232235c4878b7b122e23bc3f789111612237c203827f0dd21c8439285a905c2003401d806312420a844c9815913420cec89e8ee7097a49748f7927f01f214f4577866d09ae362c02e41599612235c46f89a1227a0dd48f78227131a19b41d785b10ec6037c0ac8954844f49748f7927f131a2bbc336876301be22a41138954a21b00843608273221a009c01280cf0fc240bc7678357236a07cc1348f02a21b00848969213221944b605b86c1228e00ac390843f236646d4387879ca21b02dc01086c10c66461c015907f9eaa4622828c7b516320a7c1c6817f06a64a22755c7a71e6139d681291a69c8347bc50f4e21a47e278a5e0d02500712e2e390843f20912a1e28d842a9113018c006487f8f2641fc29642e18ac200340458418839b008436085510f6612ac3d0879b0e421c8c44490b3232a192c43f834f15b647547878633052e073417048898e0e4a9c65f487f8f661b042a888718f361c843d08797232a192c22287cf8a4e495417283588a7301bc7da44f991de241c35885db044a1bd226fc6b10dd63884526449990fe2212212c0550871008601089a287831ddc3b9831b1d0e118c22e8397a4721332010c4df0042265a145ca870eed062e2da84390b650086010899e82370a2c463402180422662028c73b12222c2446f8be50b66058c29c402189be062c317862d080e0f0444484f90ca6068c028922125be464c3e784b700421ce202bc4c9084a1312010c911122e246443884990eca237c477882b0042251c2d98b5b055a046c02b8397013e0edc00b88a78ffe222a3e7c7392442068c43884990f9e14cc89644999222245c5c588df120e23bc01085b50dea1bcc5ad8b5902b608942348499114e21fe41c8190884b37a4880405189be062c317862d080e479c1e0888909f2194c0d18a5d01b21094028873910e31ab448889171716237c48388ef0b6a16cc37a8e1f16b2056c0b1822514d1014643f818b09be18b431781a323ce0f0444484f90ca6297406c842512922f0448888df233216cc02884cd1c3237a407885271d2614ac2b686411d564a82028c65312922f9c0b18bc112222d1c1568a5d01b21db44f892a1076a10e416a8a87101201443bb88710faa0d8c185487f8316137c316862f0346479c1e0888909f2194c52e80d9084a101c2b7887f0e722e2e3568911122e237c48388ef0b6a16cc3798b5b02c611345c5487f8ade1db44a482ad0e76244446f8b09233216d42d991a902c6) (ReplayFast.packedGroup 6 0x4ee17a92d10276088c16c416792222d1c91a877f0eda18e43b5891b0fe620dc46f87a302ce094e819835882cf0cec1108527018e263409dc7e712de3b6496882f506d62b9416c80db0276078442c88571086202441f885b02ce094c33285b3076a26423f3cbc912dd1dae5a38b0911be26bc4d689a912e226943b582a71a9241cc6ca87e699a7149c07c8f830a4a032c21f8c7d94ba4952611d05f1fdd2e2e243848320dd2df601a80330dc52c6601a8f3495bb499c29349418dae336a47fd03d0a49233679e800c915305dc6c9487187e230d23ccc51d036e488c8038cf106e91c6e4a9899b0d4a367a389c44311991066293810b08310ade15b816b053d1c0613a91828dfb0adc8f645c584c20e22107c10b0a4d06763d3870280cf1b3c1a887a080bb267c02e861b0042083c380819d0a7a15942b385610426019c01c419d80ba083c01087130b8a1c6c89b819d0dfa2ac43d045c58042017410787130e36409439085c503391c6e382871a8f2f2a8401c471ba26e06722e2c5c50d191c4e2ce86c10cee192c0f590a88e1f1674859420f80ba00843808021041e017430d85610a7a4912384d0fd12dd083e02e8021041e1c063448be2841f008410787010f421b0468f47019a3e01742e18021041e3b9c39087050ba21c043258649041a050c2228f79228d083e010805d0b86347c3608677041d1c1e1588bc91b0a366417e8157075919ce29384cd021a46b2107c59d232a192c78785d080cf019c3828cbf019e083a033c1f10d9e0d5475980670c99198654986cf06aa104c868464788864412319c67917c5100665f90b283871cc464c405d933e01745d4840080bb017401081c3210e1e522ddc7611409017602e899a895f16ec4ec44a58012111a213c3f105ba419a1bad2cd14610ae63b08986838700841ba84270386154456c41c380420dd4213805d0572101c31484a50a7a158439c8911168e1c0c37484af0c66351c39c891911ae243c5bd891711de24445a388df135e26c44d989a5135a26ac4d481c312aa25c49188f230cbe2bbc33086b91dfa12e445446338c661da450c46338ed226044e4896502c22f2215cc02106ea1ce44878b7b00ba0ae4252853d095712ac8dc45bb942e2efc4fd44af97c6427447f44ab8ed2490a252c37515b2109a24fd08d088d100620089a0884f017468f440180ba34ca15cc5610e62080c8128ee70d9e00e42b08111021a0ae4296437580ba00843d38d1e866b273c4dc898705c30bd433942b98e62106485c426585860e42107cecf0e4631da02ec05d197e083c06780210d8219f48548a5b0a56159c20984450072089e1aa92d4841f017433c924a83eb070c0e2c7631341070e8c089ae83671d8c4d3890f16f6490207cce29028d017602e81c500421b0402e87b505c203e405b826514b6051c2a881b30072335421384c4836700843da86c10c66089c133871a828f070c293405d81f206cc38181470042017407c81b303ea159c2a8856504ca1b0405b82b90c5200e4944818106620534006820f08020dd2107c3310d82083c90f879c857318cc257871b04ba00e20fac021036609943608870836703e405b805d00421b043d3870f028e0cc415c863303ea15942b38793251205348d98039001a06cc0158069099906ce388833503ca06ca0fac1470e1e03e405b80210d823e0c29391b303e90ae601087a700ba051c19887b301f202dc31482b90aca159c9448181029a00e47c7800d066a00ac200c0cd00d2131c079850b02690cd60f290aa857303e47c78147016e00843608f830a4e07d692a81c3a35a133207cc0210d82070c314814701f21ed4133871b04ca07d4113c2270aca12ba132c02700520dd2113c6c10f361e843908797216637320fac6c10f6a154425290230f4103e601086c103ea051c0e18629044e03e42b285670072097438d8dd7095e0794013837481f31b043cd87a10e421e5c3259195087e03e2113c0210d8207d42a884ab10e103e622280f8829b16a4222814c83eb00840a387a72495051e01086c1028e07d43ce87a10e4215942b3921c83eb0d541ab8e750e4244520a3c6c1028e07d489680cf093e07c454990a883eb0d541ab8793251248948f441cd81aa191c53741c380ba008431981cd038a2ea436087b505c2089c0e187b506ea430436082e12512080c39087230c96351482281f51bce243c48c87a119aa097c0068b7b11ae14f42a8848d1e1a013403e826509ae2812132d2b30aee49fa113c6c10f6a0b8413284a3066a1c842dd41c580421b041a78fad038a1c843918649228e10fc1898340839b00845f1805d039a26843b191c712e23f4c4d241cd80ba073401086c1225a033c11382b90aca100401082b90ace1594360879323fe127e325872505e1089e39090b31d66089a200cab10f390ae60108ee716522ac20e6c02117c600840e286c11b36060419881cd041e40943cd879d0ace487c01c420f8d8200a43908c232166192c322844501f20ae401c41cd8042071419886c11b36060401490ab03ca073454991a31dcd073636087210f1a42cc7c192c90a4d071601081478d8207ac325864d08862ac4033c72118a63b9a02ec0210d8201740338705197e19f433d820300e63f1c7c989150992170471583d10c66194429585250016411407585510f3a250428f406780ba)))) (q (q (ReplayFast.packedGroup 6 0x266a6ebccb1132a265c70a898e983714dc4c88993131a267449d91a3132923a61648c908a6f262c6d991f10a6e47244d04537884a47c44c888e9248a14f48f889910e5215942b387ad0a6e281401c8a1f13c61b3c1d98bbf0f3a22ec11a823b1a3e237c6078dd691d31eb42b385650e52306c47448619ed2218260dc7ad0a6f14dc42b48e99426273c4a6803905ea23a43678c1aa48b189428a8c5aa483371c0c5523b88c212ca91bc26102ee36da918c3c9005537f66a48e8f1006361c6fe4e8f8cce3a3a5a5c2f516953ab61518eaca45b03449164f4385623d0a901c3f924053eb63748fac9feb1cc47fa52278da2080a6ddc2a51b752d2e1518b4a9947167c65150e9a44e13126cec73321d1245648a802a91d30a946ce45d58baa23a2366c76d0d9948b64a09276a4573d844b745858b12161236fc4830dbd41e61399078a44b48ec2624fbd8b4e3ef25b5c53316d532ee1398cbaa287450c6a152038b4a480a5ddc72d177543b600590eca0ab002c82a52238ac214922b5c72f0ad5089e36c82269f5b17547d6441388262a6290cc1152431428613a90a09dab1cbc76a50318b3640c281bc72f206d2bae3998aea974f1f0c5d350178a9a405a033c7b500cd11be2a881668897112c23751ab890a46aa1ccc44b07313ca63978f289857166c61548818f8622028cdc2df2335487e4018801149a41cc3ec4db7858636da70fc801075a1f642a1923689bf387c1dc40538cce000439c891b0fe6246446b890f16f6245c48389111612374425c854309be014c19e824b243b1be42b9836e96730cfc08c8b38a3ff123c2bb4db98cfe36e28f7c76913dd47b602d8533116947a62a181190af141ce358818f0bb53b8e3588ee30bb510968a3899e873701546a4907302b610941cd46bd86861af43c4470f8cee1c3a8ccc59d0cfe172c8cc85cca28f47648a351c18b3a19fc82585cca28f47044d14e0f859214543ad8721228e19fc2e585cd07921c0234cca07145628cc4e88a151472279435283df19e2125c78b8e8911da14fc2a189051c1e093c1258698a28f14542928fff228d4346532877b01d60cba532c45d0d35106653287770ee608748688418a3c733dc4c651d59436260c4a489df0552259a85cd0b91441474e32a8f6aa3931ee48da51c1a22a492a8dac6890ee5300650c89dd18022592651c5cb19460e9a8d9cf5302f207640ea825b03413d4e0b98f52a03f145480f51778b2a45dc29451a385ea047c02c82a51b622ee445a833f067a21844348b4716f6235c43b8c8306e229341268d86a33b31641268e24a333475c8cbd14f1e1e193a46cc2c111b1462658c87a2a30f40b43d15183859223628c0d02d06b145ee2879144a02f1cb427d84ed202e1ebc7f151518e523ce28a3c33308520e8c23f8404a28b1f14256858ea283409481145019452140428a8adea27b284c3af8a14a26f010c0748076a25b26c43b18a28a23b32bc05d413ba49604ec8ed91158f4a2b6262ec3df092e31725a5c24f132e05845a5510d92fa19544c051058eb202ec28c50d18eee2c4c55d8524a17326244f2896d0552253a859c7bd1aa246c284ecdb3136129963dd87770ee62994743507fa3664792837c447004e4a8a828c7b9213d412684e877691d3260c4bd897522d223a44c050458ce6354a81ac0c5009e12f2803c23f03413fbe51b86ad147d3f9e3a489929f971a5c7dbc0b709893eb691086a514653e9e28484c49f2714142624eb393de3acc4e94f358bba47e2759c9e922f6279a744ce890bb130ee020892095bf284c5028a3713c60ecc1ef84971c2a30ec62e853f0a86225c44a88df15c22b7c2d98b75040e3f2a755c141001936a66d48e758e5a2eec2934e29823e027a710c3a91e75379e511876114513776004808e9b9b13a46d4cca90a49367e21d85248e9323b43a44c238e6230c4611879e9b27125c51386a514062dd41ef88f111da311c44e88d7120a150c29f840d0df2124c93d8e25049637742bf48cd9f0623326c5c05b084932663988b19193104ee09d899e979326045e489c89b0b120c223484f899a3f1c593884f0ef5336e593877b0ba208641974cd58016167c6224cd38f562b6263ec9af0de226d209dc13b1153215c4c5485b93fa1a9450048578ed2266a41fcc890ef51f9e74d86f08f5325f478f8fa713051dae142896e8e03377c293821901d600aa09dd24b00ba04ec317802123f6167433f85c30ba205548258e33131626344888b470fcd04ee92580210276170c33f859d115247ec2e881791bbe106619780eb0a4d04ee92580210276059e3d48ad88277492c01082fd0042059c351805d0c5a068c31c924b0eda1dfc56c85271f0614943c580c70c8610fc31e8727016e1dec8f2804b05e63c4407a8419001a48d409b873b122245d43b592350c7226344b7873b12222d1c48d87f3122e23bc41b88df15ca04ec4c8833d00aa26648b68992876b26444b78bc71275059e925802102ce0bf63d58d5085af479421f86488447114c8f141678e72008492581a302ce149c7c18a5b0a4a10fc8f28a5d0c7e190406580cd001a00e40c9870082cf246c3f98911106e2d1c46f80212496334c31c876d0efe1dac91a81670e421494221843f088a149c11180cb18f9088e4b780c70c72088c4c882d705fa2b9402a89970316194c9334223931a) (ReplayFast.packedGroup 6 0x23dc519865510a904f620387f50e36068c09e893a8feb23b47d685d907b2344c470862b080e068c519813d0caa253c2d980190a2a3f823edcc1b13391c6e31581091c1d082e7368c108207265c4b785010e6e07143d287730516194c60d898d132a040c4c9413d9162209c4328dba8207264416a8adf10f2234c47b8905133a26643d287f502061c6c412848f092a15d42b885330eee0bcc10586a50dea311c12683e3004620244528859086e18ec09e85db11d6237c12581df0002062a105c9650546082a38dc72923d240243ed830106061c6a412cc590de61a944b247db98320934125824f1b862592081c7a5116614bc299877705e6040c4ee87db0d4a092c37a47f58f4a2ddc3fa47db8a6614bc4ee86a50dea1bcc126848f0ae2214a081c1a30e52101c3158cb10eae0a8460c824d049624ec02c811f19ce200c3fc8103002e15f44cd809f0fb6209404088b891671ca462e91e9116632c463289dc916747a46ac88b3152e13e47478e03023e28a42bf4e03928e370e35287db0de535665e3894718cb1a9437a86f3049a092c3ed4b778a7a31943518a6695bf238445888651bfe1e9439485b3076616d456f84b90eee0bcc4c78b7720120a1a5bbc62b1ab21d5a56fcdc7087128a608f91e90af234d429e83031ef61e7a280c737038a14044c3875f13123f5c8934501983614047019217147d140660d8737038a0b546e18a05142628a44fa89cf143e28dc56f8fd7146233d428086a511ee24146c788558dea1bcc126824b091e1f6c2a18b6b10a7311c404802307c6216445284370c76077c09e80010bb62ddc0c547db891e1a945268d3510a6215402d8b6b1bfe1f6c22588ad0c762b8409e8a769fd300e472cc3571e1d14064768865104e22c44708407143e28a451b8a13146245f46178c1d075225ac6dd83d90c5625342808e589b871cdc0e28dc31fd23f5e52d8fa595623c3c767c039044f089c13d80d51d9d370e60d89910e6e07144ce86631b8624ac4ca87610a621dbc53582f31392296c5588bf91f1600e40f88a6f044d3e2e01985671dde2a6a6e1c9950a6222c44708dff1b8e370a787c0330ace034c54c8151001a3bbe2228fa4844f1b640f882270b5211143284eb982a2003224cc5db093239ee5ba85d91b1e0f8c1db4e2f988e0f944698905126a3c1435e8f07101a38bc4004e038ebe44f44fb89d1144228e429883050cc61dbc49588e11162485474d8b329b87198c0c54cd98ace42f260dc737038a306c664c7b91e6532de13d8cc11cee3fdc0264c1b9342306c79c4c579b160a1260dc737038a2fc63948833830a1eb481288330f5a06148d38d52912322444fb41318262262a5f1c7c50a1e12b43ae8f4b1ebd04c64b791470aa204c43dd8f31236104c68a3855102612e3e3da8b8f204a2a4c8118c1a971f1ed48a0879e970705e47a98900969719fc825911b238124060ec81d504660682430c7a720922f8a0e2c1c5133d215e2ce8e02838b262c4308db3038a1e944b78f3110ad218605a899e8d6f1eec2c2c67f0ee512c6510867f1465109606680f286fb2e3c01c40b5884a02d42a8909d084a02d42a8854f0aa614f425889ab135226ec01c85850f924a4c90290431fae2ea475c89af0d6e194c10e8b1318ca2994231846106fa269a2c2c221137626a413f89a525261eec3b98777043a0cbc06c80ef0b0a269c5df88bf11de21845c189b490c3194c4d491c90cf226bc35b8c648b0b194c3dd89bb0a1e304c2cc89b5091a1ab48d8867f135e1bcc482890111c223b458085b31d1e1aec7838dc28963109405a85510a9e14f40e290b309610df62a7850f0b32462c1be875d0c561614295840500123322258c7bb0ee61ddc10e82f304fe320419780ef18ae264465b84b10b32144c5a5876713ca21845f84cb78f76143c32987672362274433f8a21176a25b43158f8b0ea931e6165875c98af1eec3b986792361304e2878e7a97e327445dc894e971f1f1431284ad171d2e963e382c504ce33642b68115196d14de33f8db91e1e192a1c7cff100710c9e38e8c790e2d02d64cc84250a6e262c05a8db282631d8c8e840b58f62159c2b2872924ce14f493480b5135626d44d6803906a21e7436c8131058e347c9028c57135e145470a89a682631ec439483510f3a1b6468f838f174a04c205ad2670aca159c3d887290a7a09fc60982c724de00e41a8879d14f208dc1c8838b024e49ac9028fd71dde2c4c1938c5708ba145405a8c510c62073c5f88182a4df49bc01c82c718ae145439490430f620d443ce86a3188e0f7c3b489dca4df0b1c3d887290ec6408c62b879d0a2a1a8c62383df13c53fc61a88ff098271ec42b38565038a2e946968039071f3f5c82192050f621ca41a8879d046e0e3c589845d0a56304c788526b8ec62812934c7b10e5226a401c83510f3a1b648f7526793162ea40e2525d80721ca41a88f698f5a306e367879c8a6f262c29b8db296971d9c50341098a2a00643158d3b0ada044c0848ca68a6f109429b899123e214f42b2856718362d2c4c94dd78d4a474a5a5c98d16961ca44d087a51b4226744c783df188e1a8c352879d133619fc1ac859d23291fd65df88bd11a622fc44d890707be125c3fa852f0ee610342be8653233a2f725a5c72913421e944ce8dd70072265c4a98b4b176a0cec32a879d0db2)) (q (ReplayFast.packedGroup 6 0x1d7c4e88729031e1d844e4418f8b3a062455885650dae1c4c221879b159e21fc3284189844e3ba429a407f938614044e887650a8227240188d69137900c633f859d0c3e00562e583c9212100060008994800b39dc0fb40018e6e071408180310a0200040028905002a254435c898717e6449c32985d6802b1cdc0e2810300621404002892b120a234c4c8801507be26842988a6b23d235a45ba8ecb0a7e23ac4788b09103237fc1d88ef11b8e12f426c80a707560214338881f1046200c3ee880703fe063c4054015820600c40008005120a234c43c89910e6e071403f853123d23b2c4a980150fea263c922899c802b3b2c298830506ce3e24151824f23da22d437c837100aa15cc69a88031002311c77187f907c623cc00a87d910a2062203fc501134100c64b7807f23ce00040028991020600c445941a98ca6234c43c85750ef60bcc37640318eda24d448288d30062229c48288d310f22dac49d82a5023e214c2be8deb0102123c78e86f517a60dc2018c5af012a254c4d182a317e6093c2a087651e0e1af478286f916d6123c018880d11f619d46b9884b02b900064b78103132200144828737038a00040d4807f035614041ef8dff16ea23c444e8819134210245df8ecb0a7e150c05387f4835301fc39488e90f5a06a40d5d271115906a66ff83df16ea23c444e881908122efc29f8543133a029e24b81a880ff16fc4d140019322040c0d18005126a24ac48288d30e6e071403f8095014e06ac4568ae116f6268c2a08dbf1e0e135435e83e5000106ae39b81c50206264400288d3120a24ac49a807f014e268c2a08f070d7a311c1f28811110e06ac25f804f126e263a0d5c0050a82311c1f1875f120a040c2d783a909be06ac8c989df0e3628da000c031100e176c42488230322000404241a99e3a1be2053c6210e5214048c189e3036e29ac3b0865313ba167411389410b9a00e40b68f8a80ff068c0d4893b00b20a9408f80a7115a22dc570882d10d620cc04d809f00fe005c3fb87d90bb604e460240a79276047c1528059034616bc1dc88bf118623bc4168833014d0ee644b81a30b5e24ec02c82a5023e2f1c5e5852f075206ac64183b911e220ac04f8017114a1fe478d8d870ae249ec8b143b98b5e20cc1dc888b1346150423a86bd0fd106ae8e48619226106a6280893b1d962682002c98d000a25ba053cbc71796027c29788a4800b26544c880a70e9222f408188f7117216bc00288b11bfe23b4419884d12a606a4151824f1c5a14bc3f1815d14ea12fa0aec7f7100200540ae81aa8fc723b443285af10660ee44458d73004506a647689531c5a093c15188bd116221342d784bb1b8e20cc44a87d90fc604643fb8823002a02140d48f011af5001645e88b111da209c02c82a5023e2f1c04d8bcb013e14bc03f8833000a2efc5d1854112d900164528e2d000923de3a488bd1172040c4c880a70dd21d2447b892d0592188447688bd131e268c38d80190a2a36fc4cd807d17b2329c7fc8187006609b249bc2c90032042428a8527221e0302496c7d31962263a47bc1a311da22f441388b10b5e24ec02c82a5023e2f1c5e5809f0a5e20cc45288b9977e229e2a089a2914b005c45383b88e931d244b748958fb2221400284df092a309c48547498e6e071408185011342029c0818991132a22c42988dc71de223b43a483671066390c2d780051c5a254a419c3e30bb11d26394883323061d22419c8b107691fd6394883312911ae63948894814f26544c880a702061ae445989a08d7322c43b68ef10752454c82686198c32215a053c737038a1ca444a8737038a040c28087f511da264435c88a5014e2652452ca37248a4ab2053c8b11de20ea44ce87290c32316c3d690250eae2294392859f0b42003406a80a6914b173c2e58d7911461a345588279019e0bc235cc737038a040c39487f513221ae44198a0e8d7314044d0872911da22c42988ecb1de2371c4a48937075218640c287ad1c5a215c812894700721ae407a916c8feb1fd40818991132a2294459d1c9133922964d0862111623bc41d4915910ae413244bcecb0ebe253a3fac99102061cdc0e285010fe922564198982904b00e440ac56706ae1e7a3fac72911da1fd48c188e90f5a457c2ec47f593422654458853107691f6e37a8c4306e1175e2ce822712823fa229acf0f007114063d2908a86cf19a424a85350de6323c535410392de265c081898c827b24d448288d3027a15f2081c99302062662116c1190af904f63c483670df1040e4ca87db1322040c2808737038a04f411685410d5a2dac70a87f51c5d08b611684070bad1fd64a982a3049e20922ebc76d05aa25b4151824f104a21e448287f50c72175c29f8543112a1ac440a8a4c912b093c151820b0df2194c2b98beb06e1175e151824f104a234c0b08b6b112a1ac435785d718222bcc74786eb100624b42be45d791ba239c5bd885109aa175c0d3489596d60a8c1278825120a082c6c786671027204c400482582c22384458884d10ca3bf46fe81ab00b23e5a09ec9910fb6040c09e88a5104a08b64f28e1510aa14fc2a18897112a237c5848ae11bfa2f6c1168b74914b22644c7885587be30e209ec9910fb6306c0818501027a268c412c5410d5a2092429c09b1c96135a3facfad0fea1504412cb6b1c5d1fd64828fad1b1e) (q (ReplayFast.packedGroup 6 0xb2470946b98b6a16dc32983a920fd1ac631082bf170507360e691da8d33282450789d71c7a2832345c76713491a06712857c8cf736cc4d2467194261d8450646698a6a264230ccc3d13e117ae21783a11fd5175e5068a2d13ba251c7cd89648b7f48844cb857592de266c4c6899d21b2254a29ac535133515ce3bd8465211d14d64cb8999132a26746eb898e89b3265c4cd86551339026e4b7898d132a026c49d41cd839a2aba258c7470ef611d621e908e88970e8c29244378b961dec1e1908e839b3ce40e64401846e075a19cc21d06710ed610e83b48763118c1eb41cd800226841d8872514e203542008b2b05de481c0e644098c561d52145c28b0ee5100623a908e87631cb4393826984f209ec0068445029a39fc52e419fa56e28aa000c0010e6e07140cf8269083a0db63d88cd684d3067c8ac80010e6e07140d5c7bd19ad067e39b81c51fae000482191e680ff033c7464001932601fc39b81c517e2000403f9051033e4562084c43708962ba203fc19f0e6e0714000807f021210720bfca370ec228b2084c31b0f4a1dda03fc19f22b2268c03f810900021cdc0e2831b132a067c4cb800704e62d943298c89255e05540a18c9d067624c41344109833e45640cf807f0e6e07140008273063606ac5fe810902fd09a62a0836c8213067c03f81ab0b5a1cdc0e28001063609cc15f916b053205540ba907916ca44cc89b86530a7a3424084809519d61a6464e922106761e247a7893511ba22f42da84ae83571cdc0e280010636067c13981ab01aa29bc3939079197608343ba8745052d06ae39b81c500020c6c0cf807f04e606ac0bfc269019e4abc0bf821b16c90db6910878884d309cc83c82ef005200944608f9e83571cdc0e2831b04e645ac0ba81b720f22d94231845d01a614941d8800c833f1cdc0e28001033e09a45f881aa84d309cc2d581f306da4444361803901a60bbc84d8f548357000439b81c504e606ac39092c10632342439b81c5000209cc0d58721258209a418c811518a63db218cc0d5039a0ee429641ab8002067c03f8737038a09cc1b684090356035413482a5080212c418c9033166912c67ab8475887e3db2204c737038a00040cf836d04e60afc90981ab04d210248b58f570cf610fc2f5440981aa09cc2008409052a3304854440981aa013468c8a988803018c044804c83571cdc0e28001033e0db40d5800c86db1b140f8911083571114000819f0e6e0714702803906be100401387e0833f067c39b8fd70389067e39b81c50002067c2d485ab0356479a18cc0d504e63d54149843f009a346429642a5918205fc10c8a6e83570c6c71c81aa833f01fc39b81c5000209cc15281f306da054c18c819f047e09045b043198e6e0714139916b062e0c645408d0b21510db639b81c5000201fc152836d227a07cc0aa816b02de4184817865308ba2b3c685852901a63b445fc82f3134210243af876f0a6227da204c92b11c21d7c2da8a2086db07cc00382730636327485082ef019e2974957920d20c10a9639b81c5000209cc152840906da0a5c14e82c1226e0bbc59a81f120660d7a1b6cf55062e10fc1b6800d01aa0ed42968eeb1d79102639b81c504e610240bf88c10436086490682e888131cdc0e2827302ea0db400680d5076a42a4775856d1d7a33041dcc43f1ea90ed655e86a086db11141b686a108c63e0c70283b19a3a15b21b6c44511c50a96139831b1e620a9414b87450e4d0a9613982a502fe086c9068cbc854b05d40d5cb650d0a245203fc737038a06ac5f8807e831f159c54d417b8d16323203fc1ab0e6e0714000807f031e0ed42cf85a102f60ee430f836d156e0a9413990f1052e013c179907d07610ee62d0859f0e6e07140008729156e0ee420482a585820a940148f6d1532120422344098b3e1cdc0e290f11eae1d6c031851915320f2468a85d308c23d221dcc0d50e5209cc15f8c91153215942b3879300720bc4118823903a105ee1da85a10e6e071400081ab031e01fc55b899502f61ca439b81c504e6035454c90790a7a159c14a804d00fa024426b88d9117e22f447788d324021e642bb87611ad90ed639b81c500024ae40d543ab804e0eaa1d8c9951bce0ec4298892f0edd0ec651b89e3184228c21d5c0250d390db64f689f11d6627d21b3cc211379063e394818e854b09cc54c80d51a3241e4149804c83ff00940bd8ad6836f3d5401580cf20f106ae0008737038a01fc8f341038b3a1a0421f88e280ff140403f831b16ca2c9c3498695019e40bc5968cbb03da2a741af407f8cfe2d92000c99300022662018c36906de0bcc2ba86f70ef500064ca8737038a040c000803100fe273c0d5872917e2063c4e586a5139106ae3af89d080ff1cdc0e28103000200c4351899100fe26840d581b70aca159c01c8185133906de562899c835725bc3528531035622c47788ecb1b8e0ea40db859d133506de0d588bd11621abc3588729036e135c26c854307be293c1da898f026e187c8c18d78836f0c1462f811923d203fc46888db124e1fcc1b68a6a83571abc35888d3125647a453586eb0cd619a45e6857e80ff3ce439b81c5020600044d080318d464724280807f147248842ce867f006101fe28086a30b5e1a943568fad09621674018c0310c92192c8eb81eb03e62a22000c1030e6e0714000807f139e) (ReplayFast.packedGroup 6 0x17d62fa871887c30f843ec48ed804e3392475c4430da62b3a44acac900011d761e18b5115a617ea05ac75d016a225400048e984861b9245ad2bb0ae92256395872705c6149a05ac0b515320004306872b1cbe22d436485f907ee225400648b58002183439588b511872ec487a48b595320004306872b038f149429380d3038e0f0a320ca0d145a190450c482d87ee2942411c27922c20002124c7bd164902d605a80010eba208c29280370e56120c1be843b08fe185484a82491b89208e05a8a990002149429380d3105a00e445a8822916f1d7c51848b5909206ac395913307460c44312887905d2181c8918697193d20b605a8a991f0642a418891bc816b000441680b4916709e48b0489584f22b22416ca990a4e397c395872704f2433c5dd40b580021c7c05a4823801a2a148b040b5816a20b43f0c037006a423429240b580022a6472f80b48d4f208c96240b580021cac3f080b50c2618941f7920e8c4b17fc2fc82410dc902d605a844b07f902d631280b50fc233d43e980010e5620b489987270a4e00941398e9701a6443c657803910f2007c82a86a71f9e441243cc72b0c2a065c2ff482d80021cac90747e1953200044118f83001a1f169488d368c4b18943aec71f00011b166de8a148c4b000439586c50c2618920a4c5fb0332052474546c580021cac3ae87c5016a007c54c80010e561c9c56c85270c4a09cc55c874d019e443c3a780790ef6030432986a78d8a22e43f089f10d4e27da3f0c7e11bea28523f0d0b90d4e4752362c619132a1b148ea47c580021c7c00086150e56189639385250a4e1894542475d8e4e42a455c86870ef51c7e54c8e5e8e37267426c86c5932226544c78f6b132d190661c89dc8c4b0e8c06983c38bfe29e42fc410387fa21d400640b580021cac2cd8607016a1d1c393827b001a433c2ff85f90e3641540cb8483088a1b9205ac0010c0e166c39583b90002181c39581030fa61d5c54c859b016a36841e182cb0b7f09cc56443c395320004303859b0e56149c0698039032e1d1c29285ff038f0e8c00640b58002181c395875715ea166c28c82c111d202d40058d790e4e0f0c0e344378016478205ac59b07fa02d456a41038002181c2cd872b02060ee6292837d890611fc2fc43398bf6121c2ff4319916e42242e541038002040c303859b002b149c0678b270029040e00086070e56040a0e3c3cf237e4152081c59b1532149c0678b270b9a172c21b91bf016b3aac2ff4001816a00042a891471d761ebc0e3850f02062ac20e3c001016a15448a38bf1000202d42a89147038e1ca43d78ebb1d3a21e42a8879b06ae2ac4241847d22ed071e00080b50aa2451c75d87290f5e1e6c5588483026314b406a82e32021041e01490a8816b0004059854d105a451a059c0010e6e02cc05a41038942163a059c0b30356479a059c0010262143c08187c50c4a12b408380b317c6153c8a241078772154c083859681670c6400081310a1e040c31287c50eaa1c8c3ae9083095a0df48bd854f0aa63d7c0598625038e00e438e871f047a1a7c19c82e886fb1f148bd854f0aa60df434680cf182603bc1754319800204c408186250f8a12b418c917b0aa60ee6768889506bd0c6600081310a1e040c31287c50eba12b4461917b0a9e3d7c18c80b398f202cc60943198c4a071c01c86c50e39040e2df87e1155e0004428810306320ee47aa86a1004a325445943b9887e4afc7b68ed106be2b3c11d8a86863309cc47585ab0b52003406a83190a9e154c01c8ed104760ee43a241038b3a040c4758683205e07c432092bf06bd1f8647685bf0fc222d418d91e68fc316fc55781030fc123b62df80010262143c31582bf0eba1eec8f348eba32a48341af85532151236621e8464909b3dcc3a245bf8262000446c91e7109a000409887bb051632c42df89a291b3479c28787bb0eee0c7c84784a71ccd234645f800c80ff153c03f48c38aa6208a45fc27b16c501fe221807e916f173c6bc88a3116d04c60008737026202d245cce79143122de13c82e8916b09cc59a82e9019e035446092ae9167086c7cf48b193ea287c4f1898712d621cc4a641318262000484191e6915b086c0c148a793de22963b089f4912f00cc01b823d14f20bc417481d3019e400a44ac2350e3921fe0058d7890932a640f681e320c504c60008737109202d605a813090cb0b1492f4849909214f44328d131e2d21e62898ea30c621d52432c00110a2479a429c76513de30044c048518f760a2a426c00123ce1eec845484b904e29fc2e5407f9f062a64905807f0a512126000882d8ede479a413c5cf0436172a411c80b01a62a6475c480b806600d477747f7859233b23b7c7bb0eee1dcc66b831f211e118455d85950b1e4afc289812e8003000439681cd0ac2451c3fb84fd186a13b41ec83f107da3f8c3d287ad101600e41aa822703862a64351800d04f21d1c82b8cf505e6379c2ec88eb124e26843b7876106e9202e01a8aa106ae3c3c5be47f7800207342b08da88feb09ec06a8039009a1d140788f748fc71c4c00647dd966628823bac2c50f8e324a3a4c1a103ad048613987270e26003406a83190ac6048401c804d05261d123a3c5a11fb51d1669282ee87730ee4326471b977614b2389c2791be51bde0c18900896710c4217845f09651bb624b89948d87)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21c0cd853d0ac2159404886150c0e184c2f18575001209ec06a8039054a1d141aa822716161e943a783b50536018c0bfc17f259619042ebc7610bae2722320c9cf12d6278c5b78a128bc7002c01c83fd0dba349a2bac07b0336158404980010122184c30a801f0c0e159401c8355044e003458585a50f4a1d343a785bf22f21386458876111710de64ac816112e9024603d819b0aca158429e808700021cac0a48379001209ec06a80390e8a1b741aa8227161622fc3d28239076a17f41ec83fd09c2024445344e185822432048c0d504f60244026804f0f2a27fc1ba8a8a8293169c13c803915621b740a443f7832e35e21bcc08700f6066c2b084e101261594000872b00721b741aa800d19f21e742d283a30bf616fc0cb801f0a560de40678caf017a3a441fb44e180f6066c2b280010e5600e4242c6dd001a0fbc67c419b80f6000422c8a99033612142d3827900721d0c5aa4491a2ca04ca242c0010c0e2a6472f8a99000201ec22c8039000200347fe882c88b30d5481b419b9046066a1fbc751017502f60678caf026602f21bcc51918a9066e03d80010e56397c00680b50eba40dc01c40b58db60fdc2fc408780f63aec00085510f5e2d54558407b800202d404385a50b4e168c03d80d3022a124203dc00100f6183404385a7016a1cac1bc84590f8e1dd457687570eaa0b1c72f819b0abe13843fa419b8ada342428c819b20e111661bc807b1992000430680870b46169c2d28725016a1cac72f80d50ede00dc3658d090e8a0ed422c85fd16a2162222cc4e509ba0134149875a876b23b422c407b80f6000404385a311e101ee000807b010e0de472f80d50b46169c39280b50ede34243a280010c26021c2cd8e5f0bc618542d180b50a7a1cac8ac831b211e3db455d874d09de022c4d1915b0aea368c45a85d686f302d42a78001010e1c9472f80d500721d1400080870b4645643dd908f020f2aec7b6407b8002021c2cd85a30b4e169439280b50e56041c1da83d9090a003401c856d01aa0fd427284dd0e8a01343ad82f3052603c4150807b05921f141bc86c50d0619044828d131472274451989e5188225b2320c8e1113231ec32047c58c32214c50a8a39146627948e98a20876b000404385a30b4e169439280b5076a00dc00680d50edf0d7c00241078002021c2d185a70b4a02d42a6854f020e0ff41dac3b516a223a42fe43b5876a00e42fe800d0b1308e445f43b58b8e08f4468410780021cac05a80870b02153c2d185a70b4a1c9428787550eb61eec006803901aa3db43a28d8d088e10cc7a588ec810f02d4043855300020ed430681070ac62e9408a80d300661cac47b86bf02a23b22248c0331129021e000872b016a0ed430684b1010e2ec401c4087820e00041da860d0f8e1cac05a84b1078612442b683f90eba021c405800c892312c46b386cb04be2eb465c858909210ed605a83b5020e045406988f702a21dbc006827b257a10fc702476f91ee111470283b5820e23dc82180b500021dbc3e28607076a21cc475803890e7000405a810711ee410c3b787c50c0e0ed401c90430c0e0ed430a872b10e51f1639584b1078624ac2b6476f8002410c395854f0ede181c1da80388edf153c3ae87c50a9e1dbc6b348f7820e23c60d5915890e7066c7064107816a000439581070c1a33242588873176200e4069811502a24562439c0010e5602d4083860d096233242df88730d7e060488980cf11e223da496c4d5132523de3ae876f007121ce0838cc922b1202e1dc88be8963121424485f8820f000445980010e56202c6f88107096200cc069800d16621b9447b88731d8d23de4058107096200043958df1001a21cc31246418c8227ba461c4d5140112c600080b50e5637c439388c3001a00e4496856d219e480c48a84b105da23dc84744b180021cac6f8852309620e9c2318d28925b1eec3bb908f233623de21e852a91871cac00688c307861eec1d18777233614aa405c001116600042df8107016a202c3039159076a23dc01c492b87f248421dacef90daa07c43288523088a0ed44264915847208f46e248c38ada433c1e1480b9016041c05a80010e56230c48a856d07861d7490490ce922b230c00085bf016a23de06988f191e20034479c4451c0923c60898115196d021e2b680870785230e4058107016a00043958625118600cc68483b90eba22fc86748c3820e02d401c80d3022a21cc44aca85000b0014178487387463812405c001020e02d439585530eba359c557876f8daa07c432888bf1e051c7e11b82330bf516062c085870ea90ee611c823d0bf5041e05a80010e5600dc7068485091217e430a8fbe816b000438f80010e56041c05a860d07711a9e4c189f1143625244b3887313bd19f61d98bc7127d02d60008107016a33843b7872b0cfa181c34b80b7105a483a33ec001020e1cac1dc410780021cac083860d11860004083860d0d4d06060f5867d0c95041e41180b50ede00040838a99001a202c30a86070b7e060434b88f1112a149c06982e7007244cc292821f07463bb2478cab91129202e00086a78e562a640e346839b4a2882083c82300021a0c30380b50ede041c3538a99252200342228bae8d4f202c54d4683816a1dbc000872b020e42a4478875d15321a9c0068683088a00e436a8bae91e30004395880b1cc5) (ReplayFast.packedGroup 6 0x6244338ef506da1ca4715869d0a1a130c702817f0a4a15948df86410eae31a4405464190ce225439485e30a7a1e943a6899d0786190439289210eeb20744c6417f80d238ac0c488670d3a22cc8f08a59237e05fa34ec7290eb21d6c3d2880a82ff06244598e2b0e523db454986dd06aa0034554874d19f101a60c488670e5201a40bf859b0c0e209c2e587570f4a133434e845d247105fe0c4886702fe01a439486730eea1e7a468c6db2311233e2d283fc90cf1ca43d68d5a82ff062443385650ace22540348ef502fd22d61d1852a8c83190450f48b1823a34d20bfc53d06da22c4634817e91630db43d2817e816b00342d2872680d3062439488b300d2166c3038fb90e4e16fc3ab850d04f635e4703879121be11042b38197007101a643380b5098a06242b28567112a22cc03485bf124641aa034cd190ace15940c4836d0e5222c413d80d5007201343a286dd06aa01a43ce8e771da522c60c488b30ace1ca45498355161600343a685a50122225e6f784cc912b1ca430a8ecd0eae1e4401c8197207221ce2fe85a5235502d6433801d016a06244398e06904b1a0c41240b5831211641b687290c2a1d5c3d6826d032a2a6400685a5016a071a439c5bf10d7248c72f48678a1a13123fbc11f12791f1673e84b2831306243d287c513411f1e28687f68f8b1f1439487c71a6521962b286d70886191c29685a914f51f1e389818f8f8e089c0c780390b52159436b86468f8f00d47c5418f844e063c006803901aa1f1a40ec995131e25bc4cb8953092e198c7348fd0880300e453c84008feb2c641ac8b511fc91f6e40e88c88487272c4e4865704851f160c487a524951dd63d28d1e8d8b142459b4237919e15f20c4c729046e1b140c4877524321e6a3bac6d715611ac628682ca8bbb1774338d16f0019170671585c10ca108de39487f5046d0d9e2868ea28487272c1b389c8846f08dc3948825046e00e42b38d53239a19ca11bc243046e1c0c3948c771a3d18c62e080b684873e4c2a88fd4846f00cc39482370f3a080c1aa8b510486143430fc4c9071f2c142624243846a0d5419d886518d20db439487c517fa0e3c4d0898b0486187c4ce899b0bab1a944cc4243803a188464886b103a60a842ea91f702aa2b8c4338b47120e23bc43b8d110ce2339c68d42378e5208dc28682430baf3a0c26242438a1a1d5475182431b423f2a121c6310b86131211bc23d04861ca43ed8823046e14241c78fcb0ea908de39485d700661a8c1218a79046e08f43ed879f0ac2100c00e87290e4e208c3cf856106da26843ba886504e609e42ea800d10e61a5c4cb886b016e13141d387530a46073c83682ec90d7208c67a801d0eae074c15081550306009403a84cd075216e446e88e715c221ac6888305050921ce31083c5104e328a432c82324951dd630f827304f21dd40068d61078a148c26688539e420bb22ebc243047a1f6c41187290f3e15841b685d70812090c11e87db10462adc34b836d0e521e7c2b087250bae007425a924b05d20bc4291885317d2343c7aa4853846e090c44b8f21016e13322ebcf7f00362adc34b85d70a123edc259482387821ddc74192868baf14f44d08ab70bae265a3edc8bf0d891f163938743808a012c36544098a121022365ce2309991b16634924a8bab17544bf461f931626844ce899b0cae0d9c17c8cf70c3d0d9e4e389c306ce270230fc99b0cae187c4a289631416271c127811f0fb5187e4cd89951fce241463f898e86db1ec41b6861f0d0715945aa461f8f620db41bb868300710dde1a88b0a86db1ec439487f506ee0db434187b10e5200e41a88ff1210222fc68f438f8c3e2bc21bbc7b10e521fd4429838f06da0ddc36286831aaa1ec4394803906a21f143cf879d0036158435182371efe1b2c00685a10e8614242598dd310451d0e31888648d970e3c3d887291aaa1a0c362885300720d443cf85610f3a08dc35183770f8a0db42cf86cb0e86219658e877486db1ec41b68c8690a729c41c743778a0a154475d83771de90e3e34187b10e520e3c01c87f58aca417c3cd438f8e521ec4341838f0fea1c9c13c8c69028a09d400386c51aaa0d4475d879f0f3a1f142b086a3046e214c41187550a121dd42e685cf075645c462848539e1a01d23facff1007215947f9438f8e521c9c1c7804b1d261ca43d88683071e1c9c02587f504f631a40228c330d8a355401c852706a215842a8879d0f8a1a8c41187550a121dd48808d78904713342e1880b8d2e02da3facff100721f1e2b28b28871f11041c747af8fc200321c7c7290d061ec41c786831aaa1ebc1628ef500721f1616287b10e520d44432825b0f3e0e440778d2c8f5f1ca439386c50d0635543d8803906a2003475d879f0f3a158435182370d961d0c58e827d06da1dd41e28d788eeb26844ce899719ea1dd44af896312ca2564610895c8eeb1dd42ea8f8718211dd64ed8a23141625fc3b7c497185e39ac37947438c62170c26684c51e1a1d4c86b46cb877a3e9a362c6830f621ca4812925c8d071ec42b383531aa515d636a8f2a88330ff41e143cf8e562952152cad51af205f401483ce83371eec3aa41858f761062048c37d07460f0a043c6d50ca101ee03d8cd900f6000439580870f5a06145e04087810e01ec000872b0f620d3c74e8b0b1521021e03d80010e56)) (q (ReplayFast.packedGroup 6 0x1b740068f290bfa00ec0328187032e1334365801f221e0ea41e880cd08923a4405d82a1133e46bc3a08911122e243c48c88df16f6235c8568995133a226c483898f1806125c20783db1bee15f429d88c51192173c3ec802303ba081c09f45cf8df646742c58bcf13910e5e16d85670aca004c39787c7078602441ce839685b715942b382db007111d632a8b8685b71cbc2b285670bc61544009806905b616942cd863121d20034173cf7109990b6e39785650ace178c2a8801300d248943938103176e18dc15c874300190ae600483c5212e09f2081d1ab073a0e8c1cb40138026168c36882271526191c8d38ca480271cbc08180130d8e0ae422c8ee70f360d5c16d42e58b4a20b401c42db8a4a149c54c80cf05b60b948468039001a11fc21d90cd00563aac85542b98e5e159c2b285e30aa2040c00982b91526421c0348c77001a1ed4382827b01aa3db405b8745088e425c47642b98026421c2a881030c221814363872f00d248645498b210f6a1c4438280b7212e169439384cd009e05f429183a30c0608e42e782ed0c820bcc6a1899b21fa0ae20bec5a5074e14ac2f782e70489004e397801302fa166c3a3872f0e4e09ec22c852708822ad20bec013245e05f40098a9906b739bc12bce5d1f8505f600984590b4a20b487a401395261cbc009859b0e4e09cc13d80690206182c2a885670aca178c68b86dd06aa2c2c00683c5099a131428f80b100de02ac1ad87d704ae05f42e88475133d095e1888257071111d632984750a4610f45618cc488eb09cc6a28917120e0e9c29585ef05ce091412390bf133a1bb437d435b964e1dec23a85728027159408180690c6e004c8e1863106b5004e54980690e5e159c2b285e30aa2004c00680d50d963dc4262401380d215441aa8b0b212e040c31b81970dba068c68b853d0e5e0e542d28bb707b20e8c29580cf0eea3ca426287270ae6147c1738653012a091412382550d36112434087391486245c48387fb0026286c4ec8e7314111fee4e589c317ba26f2009c7391222243c5bd89171136241c46f84b7101643f41818013141a27745ee8a2c802716cc37088050ff6221c00983b7081a1bb4461480b92f6260c5ee89748d0327845178a11146a28744e68985092e2f74482890b11c2226446b86e10d0210323bac6970fae119484a825b170a00aa081c72f0206202c3ba922e9017166c1e287471cc51dd6081872f0aca159c6c68149237e0f0c2d285ec8ea700e42928a990cbb1cbc32e469d8b361d1c413872722662a0a081c10308b21cbc29385251532034c01c865d86fa169c220417f82463132081c72f00d215942b385510292062408186c702fe00e43da87a7060b425c26684c5009e147c032800d0b4a3cb42e786411486265c18289c90cba273a320ca2f143a197451d45cf8b9e27344e289731d62255a2e7c99f1486265c182cd4512222d1c1828987182a0a22182c96f060a2b920c4c5510ace159439780690b36209c2e783c3212e05f45498ad1032e437a081c103069e1cbc2b28567029201a42a885670e5e1334262851f016202ac0328a93001a169404887270e3e14ac8cd83888207131403485510a3e040c84b872f0aca159c0a4855100d2133403286411a2e1cbc3c88039001a169404885fb0ae6065c3299149031227344e289c912ae452c4b941898312106650e89d9141243ac4b041898832254c1278189120a2f744f08eb112e917065178a0d181a277220cca1112f63ac44af418991c22cf42da8d4502c22612081c72f0aca159c2a887d70c8101a639480690a12062430981030b461b4454785f90bf60fbc0a5924c820701a408185091f4e2c14264436d924a262a081c0690a1206244598103153247ac262410382060624459872900d2142430985650ace00e424280d522021312034c18906da1ca403490170ac22d0485383fb07f23f8c3d287ad083214042d186d1151e3294793835d16a21d7481c860713421dd44ce4501a0de149220cc1890ac2429c1fc88b3153501a60c4836d00d2168c36881030a0215942b38419007246fc48a8d630b82192a280c6d10b461ca465288d11f060ff478585f91f7a08fc763441980d2040c0c48a8f0e5215942b385e3099a48e40228f028207062454787290e26089c13d8865001a2a4c777406983120db439480690d3a166c30387270a021d4c1e287c711a2149c8df8419009617fc01981031f811f1e2b2856708311d4e2e7828d028a13343a7c04504f9140639481890b361c9c30388b30a0216fc13d800d078a173c2e58d79035e1f1c2668ed5075601d234ec18906da1ca43a988730d3a48bc034869d0e9e1d4c715818906da1ca42b28567183e1d4401c86dd10151d4e0c487531dc21a7491780690d3a1d3c0c488b31c5615942b391bf1eda20523a7c74f016e3a0c34b48158e5241ac1e1475383121a7471580690e521d443a98683102a3db48df8e5f078521ce3d6860d0d8e202c62d469d8d3a1312412c1970bf91a7634e806903120db439487510ea61a0c40586dd0072159c822480b8d061e6c3ce856706b208fc439875c8d3b1a7440584c4903b04741b5480b8312116403487290ea2209234ec069098a159c2b281890e521d44320d0b702ff31d401c406983121ca4034817f0b36181c1e287272202012c006814b067246fc2ff417f80d2) (q (ReplayFast.packedGroup 6 0x334c2928099087e032c466802b14ba1dec1ac82f31c56290c384418f80ca071c854840d069e0c445fc818e881b071c03290a90406056403487d7038e103436b8fe8881b071c03290a9040601a463087a10e420d5c323803884071a1c72a415982b2004c03281c7044e04ec36c803300d2080c0e1835101321f5a0acc1c700ca00cc11380131c4e0ea40a34099828e48bc1e687011b7101960348099038e2a4c11389b700ca0bf48ee409980ca01a42a880130ace159404c805d0b9d02662b385650072071c11080650ac21544388865d04660d8c29e8099247e14f42b085510e22071c032865d06c608cc110815901331ce448c88d7122e23bc44d8a1313c6281451b8b7507be136c6fb84970d5e10342be80f7013220d2388c0650026159c2b281c70072089c119912c80cb071c032819d134219748f846ed8ca61b2e39c83359222237c8ab415982b22fd439c406580d2267c2a8856100d201940d9c1b3212d019603285610aa206ce00986ca80cb071c009856100ca197429e873903660cd2032c1c700ca43ec28fc7730eee297407580f1255614aa032c1c70cba15442b0801300d21bb421f80650a3e1314264891f0b3a377c2e180f10cad01960e380130ac215443c8865d0dda10fc22286cb099a01940378a5d249d1bb691c84cd0d970ea4713465d844e2a4a318c069133d098e131817503b11736521873d1222245c49388ef240245a45358fd30ca62a9467a43598b4205c42e641c787b6004c0e385251952149c31883588caf2c9c015877b04321732318c7311b9a13c427b8e6086b301a41ac45e98e72245c48c88d7120e244446f89db1446282c5128a17092e19546068df708ea1bec2be82230d52178608c8f1c8b9f00e436787b504be0c9a263c35b0019071e0e383db833a10721e0c26303b2086c38c435b84f200e40f68ab105d1090e12189ce86b3004c93a4305945e28d451d8657027d0b6e3b9877707820ae66448e4884671eac64341c7802601a42b09274831328bc51a8a1d0caa04fe4f08a03145e284451a8c21144d040e39c8911122e237c47785b3142e286c53b8a188027004c08181890ac204fc65285a30e5e296c2938673021a170c3ae41898da2168c2b084590c8e1e5a081c13f0026158439781030db61b740c4859b0e4e1494293925b0bc2012c0a390cf25310626397859b0e4e15843a3827b04e6433c00684f1078a00e40468e06820704fc009810303861cbc2cd87270ac2149429384c70ce6043402580390b86197209fc13f0026158439785250a4e38ac0a38f3f0216397c58d84ed07f2003427b872704ea381a09fc013027e15840c486db1532397c3978527038e034c0a441898ac211645508752827f004c2b0872f0a4a149c7158103027e17a494c80f8827f158416d41038ac2149c29284591532034c846835a802704fc00985510a4e296c7c18ca5021a0ff45a88f0a8027040c09f8013031232947c186d10b461cbc52d867307fa170c2fc4189827e2a3c368872f0aca159c0c48cf307fa08a42e180450999040e09f8013020648bc3398ca4820704fc36885a300261cbc03485650ace2a4c08182e71e5a021c1ed87c6810f1b442d18087088a0ff47858b5104723a94382864a810f168c0438d0304763a92081c5650ace04fc2d18a93002601a4081872f192e0f0a081c3fd073a040c262413f80261cbc09f823305720d6418281670b9d0d6639786c706b21e6a182c3050e5e0ae4119813f0b9f14942cd837d18ce172c1d5884a860b0ae42cd8233027e004c397806923f614942e7837d18cd0ae609f8013060a0ae21acc7b50c621cbc3d188d106b216943ae469f9a8e2c521acc72f0f460d64468823f07fa17f2318c72f230d0ae6034813f0026149471590970572347a2f7c261071206bc10f42b98a4a38ac293872f18522b643d584cd028e434402180350052111c00585a5188908ce11985c30e5e166c393813f002601a42928527009619cc3d185e1001a0c1415c45e1801605146c2845d0ba1173e2939097028e032c66d44c78a4a00dc0198c67028d08ce09f80130e5e08cc3638ee70f361c1405b867287a31e6c1a887d6846704fc0098233060b059c68f42db8e5e0b6a119c0130466347a16dc6730f4508ce034813f0a4a38ac84b852700261cbc56c84cd0f5603e4339804321a200d43d180290bc231ac223413f827e08cc3028188846704fc2b385650d8e0b6c01c82e700d215440ce81dd0e5e178c00983db07fa17f4119830507a23c6422f871887b7007c00485a5012233e491c852b073a131c06b910f212e0b3428f80e701750b9e3da837685b72a4c16d82e71e3202da173c72f0aca159c2f182db001a01a42a8801305ce43a216dc0690aa204fc0ce86110ace004c397800907b6425c16d8b8f24650f6e05b91010d3e035a16dc0690aa204fc2d280090c221b1c39785650ace178c009909705b60ddc3ce8cfb047e180c1d192390a56131c06b851f01ce3e8216dc5a50c22067436385670e5e1ed4388879305b6180c11c89a121ba0e5e3b189a5135e2554756897085b700241d185ef0a56091406b802503f104fe16d8189027d077639786dd032e17ec46785fc83131cbc2b285670bc6166c0c483c50f8d04fe0098a931a3e01a42a88013244a147c3b68565072e16941fe82db0e5e159c2f1853d096e) (ReplayFast.packedGroup 6 0x290c36586530ef60bcc83689010bca25ba022c0130e5e168c54780450992104421085f880eb005c2658ce100d2004c03284cb0cba0f1c1de801701ae052c72c800d207600948ef81d500ea05a20eac017002601940a580d71cb2132c32e80690a160f4417f4169878e40ec09d83cb07521ce4488891711be2d1c477912d042a1a8c2ed8187134207540b484230991075615a836c82d305a40e981d504c20b3a17fc13b07960ea428587c50032267c17f804f1f690bfe4cb8d451222237c6a1896f0b6e2b948e382ff182908566cd86530b6639020a5c0d700d2004c03283cb077a0ea400b8fa5001a16ac01c81ef0db2163c32540d780d2004c03283cb099619741e383bd002e2b642938cd301ae034c065800d027600ac52e85ab0ef64954179821504321e2c393814b093e0b3c0e891f312de267c2f2c73912222d1c142923d132d127e7da922b009e29242f240d78996149c0328013078e0f2c1d4801700d2035c075849e81af00ac10180d68cbb004c1e383bd0796005c3978ca50b461b4452d90330eba391c114458f8ca61b2c8ef44cb80d2004c00b80650ace15948d284ca893f265c3bd8653093d132e1de83cb0752267c00686ed24ad127e5e1899e87a31cc47fd412f87a21e8a032c12f002e004c0348a5b1f061494293843f1ffe01947b08fc722de38640158317156a19cc0068ca50b5609d40b781e9027610148aa81531f8a10b40c381b91ea23944351843b933e24a44cc43178066089c06b4065825e0192170c027004a2ebc35084451ec9079e31190a2825f079c097924a84df44e44b741ed948625bc4c58f771341079e2b385651d9e005a097c01700d2133432e9239087e04bc7e38a5d23c904be17e80a9933e262c4b782e11319005e00980170aa2140c2938e3502ce149434b81e718ce02dc01a84a108fe163c2c884310f6e039c054812e83cf005c0e3d1a9002506d613b8298802f005c45441718c12166c413406580ca004a081c2c319c501965a68e06802f019400b810300260f2c0f68a9904e6149429384cd01a606d40148317036605c424f41b59482117489781731e81005e318810300ca005c0e3869700260f1c7aa83bd04e601a429291e117fe191c223848303ce05bc63082e9043e3d5c390834f036a09ba0e3c1030026005c1e38f55075209cc0328cd316ca2ffc329821b148a0cd43a041b386aa2fba00bc0170d2e01a403281030366004c26582730a4a149c8b78fff01a610ec01483170c8e42340068d85088e079c0b78c6108fe3d5c10f8721038e06d60da92508c8f212476d443b8a4e034c2928fff099a004c70c916f099609cc0348a4108764b1c0e39063156200e41ad819302d6212418781530fae1c843cf401780d201940818013099609cc13f84070a4e334c18d8b65099a149406990a50ca62994108821b009e1d040fd82e9210a24641aa81a3105642344cb867117ce04dc0b288410ffa005a1fbc6a509f2077c31d41b384e63f0c2d385a50ce1040e032810300260f2c0d94171806e004c1e58ab714a6209c0b881e704f245320f6c01307961cbc304869c8207040c31841b38a4e2a640678f148207019429380cf0a4a2a6400980691e2a0ea48f08bff18ce496c0f38279006e11fc7de81b318c233d439081ed24a2061c08141ed99ea09e46a291551222055446f85b9259506ce0098a990a4e033c78a83a90366334c8478a430ef61cec329833480cb18c403281ed07ee10722fdc59b1f850fde00983cb22de2adc42741ed883a019400983cb099a37242858de90a56159487d878d07ee07b4223800919a907b634981ec87ef159c2b28039133a266c0098065079613346e4850b1bd247ec02783f704f61d141798a43233e24445a38acc87ef01940098dc90a160f2c2668de90a5610d42b390fb0f221e343a383f70f2617ec0ed91fb1e421dec3298a430e82244447a85d50c7517ee45f85fa87ef18242cd903107ee424a032c0650c6118be7aa835a88db290c39d439988da0e622fdc4c5099a142c6f488528b9f1cbc188452d9cbe08ca26dc15517ce265a032c0651151131e3b4898a88a70e8c68a444d88a611342bb43118c2e065c24285a70bf508ce1f783a683db08cc0f1cc810ef5071e3178f468367009c1e38f1480cb159c2b280650071060672f8fc280cb10740328355002601a457b877316ca1dec3c6908f063a0c7c1e38f15000e0b7483b88bf030621b411c82cf233e244446f899b132e056463d896e82b3185c0e8406586aa004c2038069096e194c34b8c8900ca3d841398b5f193a0c6c59681e303da0354015800d08920e5440d804f132e2f9c0ac8155034642120acd0a50e822464415891111be16cc1db888b0ffe005e00b8099932a24ec714898c80cb159c2b2801300ca0264223908f1eda131a04cc3c708ba45d4295406580120ef478a401380d2267c009806502b2059c925401380ca071c009806901321b0402e818f0302167433b870f10ae330c5258adc831f3e0c2928527087e032c65f9254830302640c08065245e051a0c0c1c700ca1b04854831103021c8456041599fae071a04cc065038e004c0ac8099036600d40c7440d838630c41a987d683673dbc0e34099813201a40d943ff81a214b2188c6d708862b3c432418f9f06149c1ff810b15f102660c7924b0026019409d81c70a4e)))) (q (q (ReplayFast.packedGroup 6 0x1c9c2b08279001a10f4848865300d102f62b0856508061f5c0098523019e1c9c13c82df001a1dec1d38b270761024602f83550aca15840488009117e0ff411c85fc812315942b085670bc6017c0ee801f06aa1e743eb80130a2e345c29e800d1cbe041404891bf0a56024c05e83190ae622e4353865300cb01944f08a11139a28744b48f9b1295019639c891111be26444c684191c7a0de4378405f86aa004c2b0805f0fae331c3ce8305048618b42e187210e72173448b88ef0f31017e02f872f0f1a422c316405f8ace15942b0805f0bc609e4556862c80bf0d543b68d17002615842b2853d00ca02dc84880290892119446c852307fa0034885827b10da08e43a282f30e4e017c31a80a9834649cc4f08a2f146a28444e68d9313e502564f389f113a633c44f6405f8b3643840c1805f13c228bc51a8a11139a28744f984971c7a19541d988e511be227446b8903081e15f48ce86fa80bf09ec39c891111be243c5bd803b250a290c04a80a9025e013c026807d00be12e426b90ac80bf038c02f87db0a7504be39c891111be264426c8ae512ea2f144be40c38d3227a2054ca430e72243c5bd8911161202a4027804d00fa135c4f389d5152a27ea054c739122201d65a38b09097a0a1c4bb406586aa1e743b8806501aa332a032c3550f3a1dc4009800d00ea2c9c032862d0052179c10b81b307ae148c0be40758ca60d542b08c89019e16f429582ed074608e43018069a4e604fa033c4bd009e3a5407940658ca615841aa853d164e00ac31b862d14ca112423181a31cbe06041d3817d07b2091c34080458e72005e4878b7b1259004e0098017008a15443d98f2e808b011452d806700ca005c360818f0071019e318801300d2005c0328527008a3e0c3608067044e0f2c1d48033235a3e3c0b384c9233e030c48880cd11be00344cb8c0f251101ae01980370e5e32942d1875c80d301141138033028e01960348013002e035c02280651526005c3da80131f1e1b0412f835102a61c7478684cd08361322032ca93008a089c03280690026005c06b8f8f0d8206747b0806b02a601cc7e384c907520f2c20d87150e3a31cc329823505a61e744d087231ea205544cf919f12221d8c46f85b9135d01ae03280131ec201a42b08045002e035c7c786c10f1a341c05483bd001a09dc03584c90186033403a40c3997e00ac12c8d308153341c1138561002613348b785dd2472121422940659526005c009806901ae01147c786c100ca054c29c8017008a1b040098f8f00d2035c0328153033a04bc19880a9077a0f2c2b38135059e052c00692890ca6030c639825d0326107c0eb4153997e00ac12c871680cb18c42b38013002e011405483bd02ce04d40ce812f0662054c3c983cb00d2035c3608169029600342d5806482d3004c00b804501520674097833107960ea47c78cbf005607948c8821e82cf41dc29c8fb30019054e7c7870d04b24a24015800d0a7204d40a54065859e0cc439c8911168e07b402780f30a4619448a782390ca601940fa414b819a376a054c12f00d202a2097c0170cc20112085c0191e2504163978cf881f3065c00c81d281af183c02e40c3933e0e5c3e840759a320132032c1d1195a0912022c3db002f01142a880130a4e140c00b80430991005e00b80450aa2149421f8069002638d40b385271f06296c2818075255246a41d48065001a041468385930f161edc92a8653133e0cd48cf406580ca00e203ac017008a154429380131c6a059c52d8f8300ca140c03a83a9007200340828591083e01142a88167002e296c72c80130a06149c08285930f6e0cc42c8848d00d238d48ef810b11fe149421f8f83209e37a452180c30e760b34488891711be241c10a86a30c7a44a49324075838e0112032c0330db20c5c00685ab05c1011600b816901f2011479e918e808b004c03283cb078e011407c801702d201d406b80690db2052c390812e81af035c3504075800e233403a40f980d2004c032816901f201141e383bd002e0ad40dc86a303aa003481d85ab04ea07a40b7815322aa061c7e28fc908750756032804502d20ad48c78016837301940228169056a005c00983bd078e075467080f900d200e472c800d2076103409d85ab04ea00940f4816f15020a5c14e815322aa130c0dc87c4856b005c00983bd078e075467083cb0066089c36c800d24ae09d4350821b1286149a0eac01300d2334c8f28e871ec22974006807304ea0a7414c816b05a505a6022801300ca0f1c00b85610aca159c265827700d600e436c90771a32013429180cd0056350406bc21d0436305a03ac06b00260bf48f28e8720ee04d42128a5c808b035c0228017231e011479e807481af01a403283a900260f2c06b8045002e01d47eb91df078e1b6409787210dda052e916852681f3004c1e383cb002e1cbc65285a30da2296c819814a81af011403a8007002601941e583a9002e01a42938cd3119a104c83b80f90096010c54784c90846035a0a5cb510eba391c301404580ca0ea400983cb002e15942b38039044e011403491df133a1b2c4cb86631341011600b856500ea159c01c86d90a7a001c032801300d20bf483b8045133e0f2c1d48a43233e1b2c4888653168e1dec05b82f301ae052c2118cb28297246c3f9891911ae260c4bd8939218a25ca06bc2cf133e) (ReplayFast.packedGroup 6 0x4c032927d0a7a1ce44878b7b09aa25bc29e8b7b09ae088426389c9144626cc15382f507ca468c59c8ae500aa317a06dc769136101968f789a880bf25bc4cd85611326004c2b080170a7a017c2038065131a1ce4488890f16f614f426b807d09aa0f6447a8355054e1d844cc86a51342422c3c680db0e4e2adc06a8745009a0bcc72940db8e4a2a141df83a7086a148c21e908f21220bb432981db0c7502f6009899080cb088408480bd01b61ce448c890f16f6245c4778911168e2c2446f806513de28344ff89c91432288c4d98bc91bfe0a9c17a839b15c9019639c891711de241c48888df00ca04bc3b489ae825f1ce448b88ef12222c2446f86f1179e30bc370815b1d3649f43b48d87136221140c88a76821308844ce80758e72246446b890f16f6245c47789071222237c03a8977130225ec78f910d12e625fc4be89790f52176c6c7883314be3c8c1f284d7049a3c747d4880101061f6203ac2d50e72244458488df0efe01d44f78a0d14320a0c6ff8e8f1a92204a03ac739122e23bc483891111be01944cb87391232235c48b88ef1222237c5e786e10cbe0ebc03489fd13f2216c4e08c1d08ea3c8c2478801111a0f9a034c6f102b61ce448888df0caa197c3708bcf05aa243c5bd88f51612135426b8d8b132a37fc21c88010106210c4508dad03be1aa4034406593d2279c4df89eb13da0a9c32a8c110de23c94352815b0931005e4cf80650dba1cbc02f80130ac2159c2b2853d00ea1824818859b032e0f0c71983d9002d01d603a80bd945a1da44da40758a7a1ce436e8075015202f406dc9810ed225c205ec73912361fcc4878b7b12222d1c5848221017a27fc4e48a1913662f246ff84d5054e0bd40ad81631a9220044018d9915ca293402a83e0817b1ce44878b7b044202f430b81970bfa0f6426a80cd8ed226aa05ec91b0fe6245c4838911168e351c05e89af138a25845b58d9905f61c1c69a86a91add02f63788769201501d639c891b0fe6246446b891111be08844f489ef137e25dc4f589a900ea1b841538d990af222c42bb406580be02f4032899e817b1cbc2b385650c120524242827b0bf5019600986dd00be101c2b082210a7a1ce4488890f1232237c5848b4716f6235c03289f1141e28b44e589831436230c6a48dff054e1b841ec857b019a04144b34065802614f42b08739121e2dec4888b4706aa1cbc36e879d0fae017c0328075015202f44ff89c91302286426a83d901b62594082c6171049036e15380cd82c23bf425c8f7c817b004c29e856100ea14cc39c890f16f6244446f83550dba1cbc2b38565017a0524242803b117e08e42fe83d9019a135485640cd89aa041205ec0130a7a158403a85330a5e1cbc36e84070c2e02f46a38739121e2dec48b87ef12222c2446f90ad179e135c26a897d12c2162c25f807d07b22f2c0ae804f00aa033406a827b009903366938e5f001a180c1ca81870fb2055c0d340bd8c2e004c29e856100ea0d5439786dd075202f425c8d47030203543a282f324f102a64878b7b1222237c4fc80a90c2e065c26a83d90bf901d639c890f16f6244446f86dd0e5e101c4f389ef137e25dc4f582a71e4a30bc11186f102b63c6c4ad83b7062240544424065802614f42b087391232235c4878b7b12222c241aa872f0dba017c2b38565158e01940a48485007622fc11c85fd07b201d4066857901b613544ff40db897a135406d810592f227ec21c86f0819b283450487e712f501d64878b7b09aa279a032c05f0e5e1b741aa879d0fae004c56383a9017a14f439c891911ae243c5bd891111be185c6a38065015215e4226899b0026158429e8181007603543a282f300ea033406d897d12a21bc41d78a6c819b01d458b804f009a01f426b8d8b13f502f6392827b04f200341f7852d0c06148c21e8239211e0bb2054ca0d141225ec617895e80cb1ce448c88d713d218644f58ebf0aee1bac5f3405f8026158429e805f00ca071439c890f16f612aa048c9df178a286a032c05f1a3e15942b0872f0ace1b7402f806501221e4c11f80a90c16166c3bb90e10e4e466c45a83fc81531ddc15c877280cb1b742b285610e5e159c2f181dd00ca166c2fc91bf1af101962b0856503ba159c009853d003e145c16680a91ec60192054c13301de20fa032c6a71172265c32a8064812315942b0872f0ace178c02f80910b86166c66d8727004e09f4004804b17c102462b285610e5e159c2f186dd00be004c31b8197012202a40cb87271cbe16943bd8c81088e14ac066832f04aa2aca054c637032e1b743298c891d2202a4122821103f102a631b8517048e07240e58f63133e1ce45218911122e237c58489070ff6265c4c5880b0b660bd44c88ae5097219f2048c7250c060ff41d180090a563144788883e80bf158402f86dd24e901a631d83990b65017e2b0805f0e5e49d202fc355002615842b2805f012201a400480d5117e3db42238e2308ba0b742e980a9114501a61aa879d012201a42b080910aca0d543ce87d71a2e004c2b3853d0e4a2adc0c487391222245c487891911be23d44778b7b11ae030c6889169237212bc2f480951e4602f4847877101c615cc46c8523157e0032071c3a107a502f6370865f1002228442182d50ef60d6c329800d0b6616d45e2839502b627544ef810907ed01a63eb80bd0a56)) (q (ReplayFast.packedGroup 6 0x4c2b082270a7a007c3eb8ea5047e4654785865307b203e439c8a03139a26dc51d84d505f232d4366401f933e1ce44ce890f16f6005c2b0853d003e08fc78583d91259007e00b85611d4a264c00b890f16f6168c39786d9044e159c2b2853d09aa0f647858bb7030e08e4834864b0ca2009433f8771088a3e543938229228609dc4c689170fde24445a3801f132e25bc4848952803f25548e38ea0802f004c00b801f00021ec41bb401f933e158400f89ff002e16ec03280cc803f007c009801706a214f402f8ba90d9e1ed412f805d19721c5c38e848d012a0a8439e89190f2a235c50683750aed02561c58391212a2b6c10e80ef066d017e00f8013002e088429e805f012a0d8c3ca8a0d14460dd439c8911121e24645848b7b11ae12f426b84d50af2025c1f280f7106102564cd8017098e01963d58cd680bf0d8c00989e913de27c44f6805f23f6229202fc6a513d61ce432a86f11222245c46f890711de2f3c37a8a771cf608040d2885f04a1007e2b080171e5202b400b8f291a3e005c79491210e7202f400980171e521b74173872f0ac20d4429e890f16f613541ec8d27003e017c24285890bf9017e29e890f16f613541ec810509ae2444584891911ae0d8c304869719ea02dc02f91490fa21d844c080a90a6228644b28dff05560c245de8d4a80bf349c1398a5701aa030a00fc795145a0dd42e040178aca004c00b86cf003e00043948f690f5a183411f8235169e17f419384151759007e2b0801f132501562988f2323d2038a00fc01f0162347a00fc01f0ac2004c05881c5002e2184521873d1336004c29e8017003e02c43d3886100ca017c20386e91222243c48c88d701b6035c02a91b516f613541f288df044225bc7918769012a26ba06bc769135902c600b90872242005c8438561015a004c00b908700be101c00f805d0dd214f405880d70e72229c1108911121e246446f892716f6235c26a89a10ec228344e48a1906ea3c8c336866f0af5038e183880e81af039c2b38565156e05ec0ff862f036d02c623680130a7a005c3749087114e017c20382211222243c48c8b0916f6235c26a84d7132a02c42988ef10aee15e42268469093603dc53040b1802e421c4d040958cbe1b8401188031156293424d822c80bf005c02f8861012a4482056c5bb13fd025602f801710c2158400f853d0425017e02f8d1f00be005c00f805d0d9e15943d3832704ba46d4058405f802e421c20e401f802e159c2b2872f012a18142cd8bb10eba2c3c00f805f090a02b468f401f8ac2005c04a86050e5e166c2b285670eba2c3c1e183d91e5a14f48df80d70e4e2eac139828d003e03e48d040d78aca15842b38017012a1814397859b078646fc5d88f2d1af102563978017012a218407180d7176212140738d1e81f3243c5bd84d50f9d039e367835501aa22fc59a82311eaa12a438c845d1ed9038e00b809510c2347c4cb8013002e0d543978b0f1322038c4ee837507663b02071c0170e5e0d5458785610b76004c2b080950aca005c1aa872f161e26442b385e30d9e03e407180e7223d038e8df80e3078503e60098561012a159400b83550e5e2c3c4c88c770ace178c3678705016e039c50889e1147619041d98531091616ca073c2730a7a1ce44878b7b09ae135403e83d901860354026804f0fd60ecc85f40c39cbe003430183a70472148c17840958e5e005c2b2809501ae2ec424280ad0186262c4cb80e70ed22722073c769145e26046ae896481871cbc5d8825d032e030c07c82cf02b1030e3678cad0306091410d87930e2d02b6004835501aa09ec58783b50e8902560098561002e159c2b28095015a02c600980b101860b3400f87691171007e00f85610026145c2b385651ec604cc07380ed004e42d429584a519f5030e4db89af134e471c5c940b193e626fc4d489eb12ee35744ad40ad8e5e0d5458782cd09c2007c28b8f630266039c07680ef216a04bc17540958c22077200bc99b002e004c03d84c680ef1e944d040558ed2269200bc99f1336015400b876913160d5403b878d21161e5203bc56704e61c9c55b80d5117e2cb43eb908080ab158402a80130a7a1ce448889171232237c48388ef11ae01dc4fe89e713f227fc500885b138227ec8568dd71e46307423a8d8f0caa0ebc24786f507ce09348654077933626744cb80550026158439c890f16f614f426a83d91222088403388df0de22f3c0aa83a9098e015400b876113420c6c03b878d0eed01de1aa82730aca004c18d8b2d1dbe0b7414b877b019e01dc05880ad247610aa033c7391232235c4878b7b122e23bc483891111be030c68884af0bd246e404a84d51e46197c8af86550d4a29dc5f986f51f5209345344055933e266c4ce85611326263400b8055017a1ce44878b7b0a7a1cbc36e84d507b22444584891911ae245c48385670aca04d42cd805f0786180c39385c316a209dc58582290fae0e9c291843d23ca3a1c3298b2701b22654033852f131e125c1ee8bdd0bc215f209ac739121e2dec26b84d507b2244448c88d7122e241c46f86dd132a3c8c3b48221135e31f432a8e3d179e197c4d383af020a25545368c5902be020c69a412f809233ea02fc59b0c120f0c1f790f280ab1b74397835504e61e743eb8b2d01aa060200bc99f133a158402f8017019a27fa00bc05f002e) (q (ReplayFast.packedGroup 6 0x3e0c30190690c96011400683d901b2194c33f813713260fd468385270e72031c48888df00a202444f8405194861ce4488891b0fe6246446b89171136241c41b80b1132201444e189bd18722712028c0a900a202e417a8d9905b20eb469a81e11f0a21642bb852f101102e64ba8c3912f90146504805112f502c64d489ad135e30e44d340a79336131c033c0b1017202f400b8067015a029c521873d122e23bc06687311532036c3a3800d226600a434a909081cf263476e898e81b70d540e186a3002e089c54c873108b200cc2ec83d920ce14d2066c015132503261798ae48173005c22c8998802b02e400a924a81871ce44888b0901ca2004104820517cd02e600a80b1844e107200ac0b1002e02b400a88a905fa2632058c017015a00544c680a786aa1eac18a879f0e46191a040c739122e241c4888b0911be1bc432a865f02721bd40d2820104a21f7c42e8dff107a059200fc73912222c2446f8a23142e25fc0588068802b007c00b8015027602040538097806600dc36c859d0cfe330c32290c115b902064ce82210026134400f80bd002a005c09d81c5014e1b644ca805d13321ce44888b0912361fcc48b889b06c600cc01b80810a8614fc4c589971a9221544c780af0676025c15082b1214a254c00c87f4815f004c3d185250e463ffc1998445087e1014743805f0852146c05780b905310206110801309a2007c05e81c5002e265439c890f16f62444584891911ae245c48388df0276135c26a8f2307b20f8c1f2899724da35240408a4d1e3a200c33385b311061bec1d48953091a40a2040c1190102020c2be893b091a1ae40aa8a6d12a60af400c88af1201025e04b8a4c80bb1ce4488891b0fe6243c5bd8b471332265402e853f019901761b184d500ba262a053c99b098e005600a899e80cf09cc18d8646802b019c1aa801706c6030c11e88bf156e327435180bd044e0b5400f82210e72244448b891b1612241c47780db014e20cc0738a0f1306150c29f85db16ea37fc40385d913be20bc2698015019200fc6bd896681cf1ce448b890711de20cc4878b7b0b5e08845ba8aef132a038e2a187e9149a222c26f8c370ae249ec6c340a78442288c5058a2512fe150c29f8dff014e276c00a896317e635bc32d8d34814f124c05340db844e266c4ce84d1017a1ce448c88d7003e089c1aa8917132a3c8c00b806706c6030c351823d193a22fc55b8a43120e2cf41109275002a254c5f98d6f0cb606a48f48d348187422c1aa80370f461c843918a990c8e0c7c3b8831d10922ffc83285d1001a05046e7816d04e1019e05e8355044e0d8c00f80130442030c11e8c9d00ce035e39c891711de244446f8b09121e2dec0588aef132a2674066c5430e72244458488df149a265c6fe896e8163288c50b865f0161030e39c89111612246c48b88ef120e237c113835506c6088400b80130f461c8c54c8647211e0c6c18f831d0a4e21242249065018e003409b8067016226542a1899b133a088460e8a7709a6293c0c3803f048a091c3d440b19446282c50b897f0a8614fc3708dff101d019e268822100ce101c08440ad8f4e2b6202fcfff21b500563118014803f3ca44c6872f0dba005c81b823f08b201dc05e8c29132a017c00f899e812b244448d8b090fe6352404b401f8a7e150c01b84d10e5e1b7411f801f06763ca41108095133a262c4cb8a4d0e72244448d8b090fe6352404b82a11486429413b8063151e0a6c7d1899a812f037c04b40a985ee0da40fe82d8812f3c7440182f706d1025601b84d10e5e1b7411f801f06760884019800d0bc6173c39c891112362c243f9898b132e35d45268d4901ca0bdc40140778b4a112c301405f817a134400b9037047e30a436e84590e5e00dc02f8009003e267c4ce8739121e2dec26a83d91e1604d44cd405fa06e08fc36e872f1cbe180c1ec84d51032246482e40458b4600ee94a9068803f166c84c40179526017c009853d0ac215942b38221002e089c36c801f00021ca42d180451ed23a943d887a5017a1d8c4d689b5134a26ac94d807707b2135445d88bd1612249c46991ff007501de4da8d63078626bc30989a70766406c601405f802e007c0098001008a01dc75240558b4618542ba4045802600042d187290db2159c2b28561047e08ec3ae8f0b0ca2184c806401f802e007c17e82272495007e00b8227003e492a01dc9ad136a26e494d8f231de247a42bb844d1a6a015433586cc803f005c3198017003e02f402f87250b5216ac006898d0026158400b8227038a1ce44878b7b1232235c48d87f312222d1c0228993002614f42b08221002e089c0e2898b0076159c26b899500fa3c8c04b899907ca49b44ce809505420ac4852849112a6018c6554095812a046419f8b3901020dbc179893b049e49244a94097933201761f2805c80bf02f400f805e812b293462f8913023e14bc6c38f1d05ee0dc2043c67f223636e202fc98d008a15844c983d9002614f42b08221002e089c0e28739121e2dec4c5891b0fe624445a388df0db226544cc83e500ba3cc45a5878d132e0b5c32985b307523cd202ec4d7148625bc17a8aa7050e36646e88c5e808b004c29e8561002e089c02281c4803f007c4cf801700ba0f6431982270ac214f407c873880bb168c39786d90ace15942b08d891a42021a00fc0170b46) (ReplayFast.packedGroup 6 0x4e00f80130aa2338400f8fa5002d00ee3058e70802f47c400b401f9a66005e4d0846f0025005609182648027004c00f807b002a005c000803b194a1ca4368879b0f624602029c61517d100ee00f8013007601ec68f403b802e445400fc01f133d00c62cd86050bf1007e0188a5b083a00ec8fd8031003e005c029905f1931014e01d8031003e1cc400b803500ba014c54c906680a7007c00b8731006200ec02e8af9002a1d1c02980690116110202ec731090e11fc09881c280a71cc41fd86db21dd00ee0188a5b007600c400f8731002e2aac01a801500a6417c6118fab0385014e01d8031006a007c398801700a6109c03440538062007c02984ff10e1014e00b8031003e1cc4555803b002619a201dc01f002e1cc401883fb15f21a0c3d5803511a200ec54c808e80770fec57c808b00ee019a018c01f0076019400b80150e6200e472c805d00620d4c0e186a301020f6402940818e722bfc89640698e62004c2908dcc8063019400f8017002a1cc401c803b205a00c2032c015007240cc01d80170026007c0e1873105fa005401c806524462c6c222807d011a01a48cf89191056026c4c8406580ba007c0e186a307b20192034d1f91a0e190c0414065985a266202ec017002a00ec01c9033194900ee00b8015007240b420e8015003e070c00b87311de61b8c3cf87ab0d4600ec01c801300ba14042938af909da4b3c06880cb07ea17c486785211a0a01e47d080a90e35017600a801f0386005c3988ef30dc600e41fc8053841e2c6a00fc01f133d01465848b4718ae12ea018c7a31dae1e7a00fc01f00ca492a00fc017003e33844c9801f002e019402e86d1027600c48fd859d169636e452181550e7a24445a38ddf05e61daa018c01f05fa007c00b863300ba1b4400a8065017a1ce44878b7b122e23bc09d86a3131a26544cc899d131600e44cb806916ea176c07a898f030e17641ec8051067a13e48398225031a254c01882a101224292018c91b0fe64b4433389111612352448b88ef1066243c5bd8069120e237c04a80df0062487c86180530979014600b801f1f06265439c89111612265c6a480f5133a246c3f98a4d1022203442380c300a20ac404040518026254c0c88051026e020e1ff800c8103093c7a183710cce0474401405d80ba007c17e801500ca094a02ec01f002e0bf431980650026005465287a30a4a04ec3908445080a264429b8739122e246c44d87f3133226344ca899d1316265c42a898f015e014402e896f067a2d22032c01f002e005485e8f6e808b33746db401f883a007c0228ba9133901160098045003e47ec03281c506c6020c4cd8739122e23bc37486a514ee26544c884d9132e13e40404083810626c2048c01904d9020e3b48a22803f267c4cd84c7003e421c4ce401f803e266a034c3e5014d007e2638993003e0114034898d063609cc52380130e82244448b88ef121e2dec4c8899512361fcc4838b090b5e09fc16a876d0efe26643528b7510662bbc05680df010600b4771809100e9020e3a089111612246c3f980df122e241c48c88d701c6020c08c8096810737ac1b7824d1b2d01a600f8045131a1ba418d827300d2291426c84da80d31ce4488891711de241c46f86e904fe26643528a7709b2265c5f284f917e61bd47d4824d1075007e4c680451486005c39e891711de243c00f80bd132a2dec2d7890705aa00543bf90f508ce01a4056896f0e7a2444584891b0fe6037c48b890708ce23bc4cc8833010601d432c865b1e3a487c0188daa81071cf44888b0912361fcc06f84671232235c4878b7b005a150c08c84d71bd60dbc041824d1532387c09b8440815b2664531883314ee08ac07184d701fe0d2204bca4d00ea19646af40758dea1bcc2278f1c80d301142ea401f802601144c8898d0026290c4ca876d002a005c87a846700d2007c4cb8a430e7a245c483891111be1ba432a8e3d0dea092c06b8074803f08bc352801e80d3265c39e891b0fe6244458480df11be0b54378865f012e3b64016854300d2365a054c59b0c16149c0658b2703c6195a053c53f09a9011602288a8812f1cf448d87f30de23b6448888df0cbe243c5bd8917120e2c2406f809710061aac2398a4c812f195423a8ef70de9024632c865b061901de13c87ae80d7169c0ca8338808b005400b80450a4e0d5c06a82e30072019e3f08256808b1cbc00b87a30db600ee00b90f5002b005c0098015000201ec39490370dba08ec5628a670f36011401d85a300d6465432886070e9a117435084ed0a4e00948024045802e004c00a80010dba1ca481b823f00ee00dc01d806b1d3e3c2a01dc013002a000436e801700f6299c68f4015933e019c9258091002e00dc03380ad014e0bf436c80150276025c06681c3067602f439880130152411c01d8045224a3ffc21f83330162005c09d8995131a02e48f28a4281731ce448c882b0e6202e427f893b1b6247f205cc4ed086601f4045800f1afa24ea058c73100260e946e6852101162be2054c0170db2070c11d87310276025c17e8033006e16ac92b90690ca603646838a43131a1cec4888b4711be25bc4cb82f51d6e062a048c067131501461998fff00be409c21440458c7e149201dc6d90f4608ec01d4015802e02b405386d905fa18e43b68067002a0884009872f206e168c19d823f0476))))) (q (q (q (ReplayFast.packedGroup 6 0x25489e87391222243c5848b7b097a13542989166814701b405e80a3006e008428585110a2a0064054406d808e0b0c0368127195502f600c80330042142c28885150153025c0228097048e099c0098891231a44f439c819f1222245c3f58b09120e0ea425e842d0a3a14c42468fef0df101161618019008a075a051c02109fe142c2888515058600640548063007202e4053825b012e02b40eb8a79014612a438c8463085902a601085150152025c01c804700320b0c05d825b015e0a546db40a18586006413180a1005502a600c82c3019a008405580b9014e144427f80ad0a16145400c80970142028e02f852481430064254842d00e30eec0064021808e0b0c00c80c1173e0284081807100c6048c01080a3019a02f405480db0026073404b80d681b7028c023810302460064161861701a200e206bcf5f085e12cc22f8263005502a602380190586030403180210206048c05180cd015102f68b984ea8147008405080a304c2367c01540a38146011c00c8b9f058603040388013039a025c03180a103ae36dc0a0800d02f205d41f585eb203200aa051c0a10032185c1f98431093a00ac0ba82611b6d008600c8021014634ea010c0470206048c00c82c30182018c5cf80ad019a45cc00c82c3008e040c09180cd173e030403180a1004202f2066c16b21a600e205ec0190586011c44480c0804302b40058601222e13bc398872d0042240480c91ce816305d41308db70147185c05140ad802615b2052c013039a41940108175120101de91d877a808f01dc02380a38c56025a050c2c300da026e0938cce812f004c010408982d609d41929134808f01dc02382c30032025c01a808d024646cc7d7808900163fb2044c0470586025c0918ccf00da01dc00c8041011210bc1d19296812f01dc023807d0586006404b8ccf012202b405c812d166e026c01c83f11a76121c049800704ee2e6c48081a102aa075c133838706f61e8405e409b808e02b403b82c30032096c6db81d702d6026c0459172812f01dc02382c3003201c4031806d0142025c0208089085e0fb40494097801605ac7a988af0072024c1f88fea811301041dd8adb005609840584077808e0b0c00c861715fa034403b803907e602b4218842f00e2018c020847d077e17ac5a9809280ef185c161801915fa011c04481110246003466783ef00da10c4217845f15b6171401540478586006404b861715fa011c01a80cd00ee2b6a023c0190586025c30b80d10026028c04880a509fe142c288851500720fcc0238adb01ae0a7c0d685ff0e4a1bf206bcadb0c2e034401c83f3016a024c004827717360f541c9842d09461f32023c0970c2e006402380c681a3065c12d81d680ef02240068e5f00ed033605180970c2e0244161801915fa029414f80af00720224088800d1cbe0e241f781ad0bfd031e1f980c3893a10b2023c0a3012e02d430b82c300322bf428583bb001a011c199852a816b44241e48b0c812f004c16180a309fe144428a807d012e0a7c192830f016902e631191b2816b44f48c68739121e2dec6808fde812f0b0c03e85150a22028c27f80b90186025c05a40c38e4a43c45cd815502f202f205cc0a501460b0c00c82670c522da46db814102f202c456d8323012e12a45fd800d0b5a020465f907b0e31025e0b5817902aa13fc05185110a2a01f405c800d012e0eec06180bc812f05ac05c800d09fe028c00c8325012604440bf81bf012e4062061c0190c5212a404b842c817305e40aa84ff0a16028c288851500fa0b0c00c8277173602f431484a9012e02e205ec095227a463439c8911121e237c5bd84d71fbe36fc3ee9162817305ac0bc842d06660eec231800d04ee2e6c05c82670e32075c12081a08173238c8ac40b589fe443c0ba80a3014a2b6c94740b18e9202be01b803304b6075c5a88388815b0b0c00c8ccf086210bc093845f014f2b6c872802a812f0b0c00c809701160fc41f6808d001a2e3401c40978586006404b81d71b6e050404dc1a1006e00cc04d409787b201f40538383070e0adc80f809704ee33ec054c44b0019029e03e8091058600645f4809704ee09d44808093051e0444091838c812f0b0c5cd918d1d8a025687b8a0681230064161809103ae025c16181bb003202440eb83810176096c391829b02d61bf45cd87210e5e025401c808900ee003204ac3f30bfa1b4c8ac409185861c8c14d816b03760c3c37e8b9b0e4200640d68091203e333c28880950e5e065c2f985f720320034040836100720e4424e87cd085a118c698409185861c8c14d81ad02d606ec37e8019025a048c1c28cb1014e030427f8091058606ec191872106420c3c6da85f31502007a053c019014a029c0cb85f70072127421840a7834200dc1208cb90966139c04dc4050012024a04ac2c30032407c04a4097858606ec00c8383070232c404ac0bb199e138c048c0130e69020e16180190c2e2bf40418091001a1c8439183ef20321bf2048c2c30032185c57e8083001a16941f785f90bfe090404882c3003209cc80c8adb053e05d40d6802b024e02ec1c4811106c1024616180190c2e2bf405a8083858609dc5cd8299147e0c3c68040818112048c655407787de4062034c59b0c12172a033c27305323d5c039904080cb130c0748de914ba41fa02ec0e5050d007e68980179346) (ReplayFast.packedGroup 6 0x1cb413987451cc2010c14c80db09ea01ea06dc03704e61c9c27785a90241010e13987450e5a010c67f87e2808309cc02082970532230417482ef021a059401c404182721cb4139815d118207cc14e87270b520034020804305d6059c01c811501b604c20b3c72d006a059c1af415d8e5a0ba4177815d021a398401c81678ad23fd43a884ec82cb1cb489b84f50abe416a09cc27319de0c3c46082e902720d2c66f803882bf0a4c264415d85de0ba4086835e82b3237c584924082af2d5c5588b571aa62c2c69e415383e63d620a5c26d006610020a4c3cb03cd04fe01c819903de1b5412240b9a22e02e490d413b89620f0a09cc34d05d104de2fc8b8b0c4904d60df839282630454637412f8f7a2c7208ec7c3024a40841c640cb819614aa08cc7c316260e32084d239223214aa060c51100320302082c2c3165d03de3f7889b17ee333420540e5896e1eec0728eff0f761ddc17980f710d21fc402c8daf131d03e627d819a81ef2ee44c640e58a1e355c00040e380ce476a06dc4ed09fa0e92033c07b16ca48a418d80db164e1a4c03980671dbe1d442e484ce81b7038c5b292290f7209cc18d80e501b603dc015869b00e607cc78440f788c61312074c07314b9036e91487b90f7a21b406d827306361d443a68509052e019c00e814311821a140fb823903ad039691480e316ca1e943de87bb04e60c6c64e82ef021a0394033845d08c6149479d8d0906bd039613982ef0ea2131426484631481038e5b292290f4a1a1c55740db86360b0479b807a81af34ec25940cd962e16d47be828901c2082476140c78e5e030e305859b0bfd030625686290861009601281eb20d102f61ef903f16b502e639984e502260f0a05ac3b3092e2d1471e40b184d60e22055c4971f36364444f88990fe6241471887871db902a6395859b1ac6414c2ff40a78a82005a052cd6307f237842cd86071a7205040d782a481471d7c00987630ec226ec51985a30b7d0256645898a8113485c51f807180f647c2035d1e700d301ac04a86c309ea1cb40518069160e3cec715809080db13bc274811300e101ae04a86c301121e9427a872d01462c1c0368f3b079a0f14638806b168202940bb816d24a502966dc8d8d012101ae020905902da01ac0ca80331b721b9486f40a389ea131404a86c30e5a13d4583808901462d0404083c70f7a1e9427a84c90122158c6f48d8d23b609a48478b3b0681028e27a872d012a2c1c36184c91c12044c82c40a1932a25bc49d898d1bf2262a040c4f50102131204ac08900da18843158615012a028479d8c7100de41d401540a18f4a1eec27a80a31a2628e450a8a2113ca028451540a3804a29747db40a1892e28cc7d686550de624144708e210b65025627a84c50c2a18ac040c081010502466f784c8810713d43968082811313d439684091afe0d9c30a84c50102020e72b8b40810313d4038803502262d9c8534071a0b21322036c6270f7235fa034cae71891018e3328f9080c31cac000405f9e621dec19287d4809b0e8c1be8446808f48dc918402187de0efc216401580320b0c0688267220636dc01c8123002a086c1068219206617ba00ac0190042099c16191031b6e065402381230056060c0268eab07de0efc216805f002a0e4c08880f10175017e3858068809b0b0c0308080808f009c01484a903060f2434685f5085900861618019008e01b4026861701a22bf4058802b0042099c8818db700be00e409180bb00c602841f78eaa80bf12a406386c908c61c62010c0210a16022403680b10056011c02680190586185c068851100e209dc0318081007202d465583f3018e017c231809103ae02541878db50106193468f40838032013430b82c301a201c403180810072028c0aa80b50042145404486db0da6020c89088b722b61bc44ce4095858601c403181b481230e0414c407180da02c4015804d0586006430b8afd00e223f402682c30032185c57e800d0042006402686170a161444586805f0b4a08ca044c06d016200ac02682c30032185c57e80d101220294031800d07de0eec216404d8042145404b804d064a01b401084ff0a1614541618019012a098412d802b014a018c0558089001a02445fd80a9014e44ec3d583530719029e1488900814b0c9402382c300322e6c65582b704ee048c0604095809a0c94036802109fe142c2888047058600640eb8db702d602545cd8cab0376011413b8123017a003468480a4812b36dc0b582c30032075c0268325004202ac05781a081230c94230877a809b025402782c3008e008428a85110a1613fc00c80b91956045c04b80a302aa013450f8a3b13ea284c39c801312323df48b388d7097215e2026c095009e024413b80470026013406a8d008123008428a8097008e0b0c04a804f1956048c03680a70032028c0b5809103ae096c060c00d01530eec05480388123011c1618095009e32ac091806d014e006400683bb01222d44054c3eb0185024600680210a2a144402382c3012a013c65581230122028c0d680a9017a01b427f838b008a1f34684844b014102f601084ff0a22011401b8241047e02b43d140a9812a013c05181ad008e0b0c6558123004213fc2888373070a011401b8241015a1e848f340a3808e0b0c655829f070236da04ac02109fe142c288851501460f640098891231a)) (q (ReplayFast.packedGroup 6 0x65e0998b5c832b09840154193819e05ba0c7c28b18d106362228a84831318747ad41878efe3ce20bac5a302e9061670280ad0a49060e39c8afb0df5025e6ea809716b9032e07880cb088a47d20c0c2191cc902e605c872682bf262c0098db28083057c020409d823e0abc04e417f8bae00020bec90b02f70abc008811f092e20ac44e809f1b22013c5ea41798f4a1d520bbc0172576266a005c607001505d635f864a82df05bc3a2878e82df034c54f416d964e01cc19684cd0b920f1487f40658b420192073c0e712a505ae6d9807b1315059e1fc90f28277035400b814b23b1022e399911709d20234045813a82cb04e43d04105825a1f2c0824147897a12ec6e38e98821b1eec77d40d78e5613f46d383f50f92035c00d82c51d9902960528c3e807700ec09040f78a12355a05dc2af0022166c3f780f71ad62de2043c513170101962cf91c480bf081c463405d84463e6200ec05b00b9003e3b3877f23624a4c00789ad1dfe00743bd877300be01942ce8087079a1c040498583099101963bd82f30ee6053477f89a5021a48e405d843f054e0192086d04f0992160c65040bb809e48e4572843f00cb47944b8405f899a131486a85070b1a0194293401d9dfe269432981330d0e29744d7810d251624f4159873b1222237c2d983a9099a13140a380f10b061dda007d2930ece1dfc8d8875f0e6e15bc007801d099a13140279239087e3ffc03285270a7a0594329813314ba02ec4d780d901e23f1c5f3877712e2353c39c8ae50faa058c48c836311ae0c2c226886e803b46c439b83a90176017c3bd8773016e05ac4b88d4f05e61f5458b8b13070605541e383cd003a07648e340bb8ca604cc5e189ae801f15bc94989b50efe46c439b8167099a3ed426483a9134e13dc39c84971356244448b890f1232150446f889b16f6235c5b8840f09ae045c007807d017605ac329813322fd05ae3bd877306fe1f520b3c06f2472297421f8165a2ba33a20aec4fd0e5a2cdc00d8da71812184c1fa80d70b0e3e020abc01311c5053e7938c3a82972144002408f8d6e001203cd043000900260048078800f001c04740f9872603e41c641378aea041a099c013134619fc90b412580263ce2084c12d0a221642083c0390da6218a07cc23504d502a639585488117022c72f400b80160fe405440bd80d202f206ac01323cd02f627a872d1afe1d6c16287d2814f2654053899281671cac7a6409381e2086414a832e800b004c8ac91b100c2019c03d84b7035602cc3dd899501f2024c27a850d0e9a142400280bd0eca28e45d08a2b1e2e279429e8c210a4a2a6470386531a1a38ac1ac8bfe817b28b451989ff144627746b692210a82390c09e4093802645648d881ab01f2019c05987bb132a01ec03084c509920ea4880804f019e03540698de90266041c084806905923b344d18765145a27fc51180bd13ba024c6534109801a042450c896502c216dc1518b02821300343b2896d14722884151865502c22c0c2d94107879a2c9c84840f993921d944e8400d93021d944c44005802646c403d915900ce015c00991b100f64564459872b01661eec03084f50e9a001400685a50e4e03e41ce8d0d086e381409d40f9801a169400984cd026e0e8c08440058026035413d8a991d2634242b69033000902ce03d85d70eee143484781071045020e3d29226809704942ac8592809300ec3038001007619fc396806121f62dcc3d28f3b0c0e16741e28083009200340a7808f0c9e192c01986de807700ec3968db9009602cc27a8b730173051492640b38b3a19fc2e58db92332475c0338e008097167433f85cb1b720f141cf8164807700ec0348000807701a4396859b007637c4025800d21da0654575404b807602cc034872d0c42166c361806107f233e405c887902ba012a059c7a502ad012e05986e5006a313a01dc59b0e5a059c31086c300d201840258d6310f221d405c801d233200ec05984f118da2a8c006404b80c201a4396862101f21b0c1fa859b07f22b540aa817900960fec61f801d02960a844c8816b127630144b7416b80262d1c43b80a080970fd4034859b0c420fe456a90ed001a1cb40d78ced09ba1cb4393804b0a4d02ce69f85c680c3018430687b90e060002030c7b901662f445a187770652427c7998653239201840098989144226ec4e88bb512d901863dc80610eee427c5e8867902d61dfc3aa8b4301d63ccc347816d0a2605ba0b6c7b900c202cc84f875717a22d0c3bb8329059505ae05987b9213e01843ab8bd116861ddc19486b10ea901863dc870300c102ce5e887b90eee318c84f8691239205ac394872b0e5a02cc39584c90a1213343a5850d003a3c6400586f682d71ee45e8877718c6427c799868f239205b4204816a82db05b45e88b430f721ddc79980130cf2427c075868f02df073429585270902111c2d28c6c82db1ee43aa8f330a0a06142a980010a9e16045658b910071028605089a282d7133478c8f6718d902e627e861307ea0f3c24480b882d31ce43f68b708077166c15f81790076076410b81791d4d035e06b84e88273156c09c41678f7a2c8a0b2c59d00f6465a0aec60700f6466209cc55d007104c64268745029e2a0a090c3390bfe35948df887e821b40f470240db8f761dca021c6af21921bca020c273008601042d18ac88087) (q (ReplayFast.packedGroup 6 0x25201ec14b00a600f44c884f500b2012c005898f0002254c019899d000e2634094893b02ae15bc0bd810d024a015443e84d9134238c40208179012900f60258033133a00044a981291276002c4c78011000e263402984d1007603d404489a1010e019c4ca898b00d220a443d88d5007a35c4625881f05ee361a034c00b131e00cc4ce8089010e265424b81291276001c4c6800112a6093c0088157120e1fbc44d80bb17ba2de420785b1132d01660258033133a002c4c78007131a014c0008953025224ec0ab8b1f0eae1d6c4c884fb011226544d087a500ce268c04a80ab1c62265c05d887a809700cc4ce800112a604a449d800b131e004400391e3131a014c0ab896f05962c7c3ad899109f601644ca8099055220a405d89968067001c02980010252055c030860d1342022405181a11321002e0038053000204a43098c070596002c03080a31341002e09480070002184c0298c0702ba0b2a003c0530252001c3098b3f01ad001e01d80070f7a02444d0400780a6001c030860d134235fc038400780a600ec01980350002055c00389970c0e166c00580a91afe2c7456a808f13220a94044814513422dcc2b586e4800f014c025800700d1012e01d8053009626544c7800112a604a449d896f05522644048806a809713ec3e4804a80a704ec00980830dd200040948157024a26840b580530c0e015409780b300d5014e09289a11346014c05a40bd8dd2000409481a30f7a38ea05ac9a101061ba40008129016601ac0d140b3923a069c07b4091819647c2041c03b133a01844d080a3010636cc065898a810700ec000812902ae1eb443386c7215e0b2a034c991011201a2035c96f133a00044a9898f025224ec00881571342021c3de8d51132a266c0bb81ad132e181c2cd8d7f024235dc1d483cd037e2c4c3bc403b812200ea003c1570576000409484f51936001c4358166807704ec000812902ae04944d0806b132200ec309891d0a1205e407182ca80a7019c8ec403b80d62644029899d0002254c01d8997132a2634094893b02ae263c0d18f9b09ea14f408684ed09b22ecc546406b8076265c0298125134226544c6899d0002254c094893b00d6263c0d1807b816a02ac4cd8083134501ae0ab8613000a168c08380370daa1c7c1dc875d0786384409f906907de027c7bc403b824a268400086070076001202ac607000204944d0803b02ee2674705898d025224ec4ca800112a6263c0be80e680a7018406a40018002014c4ce801323b6032c002861502ae01542d18d89241e0e7417240538002055c09289a10166263c02984090f4a476c0ab81370009014e00081251342055c035896f00a6019c3d291da80d726440008125134209244c6806b132604ec4ca8129127601ec8d1898a816704ec4ca81291276000409289a10492263408f806b014e18540ab8407092e15f446d87f3017a14640598179029d02f609289a1031e000409289a102ae1e944d187650ece266c4c585a3241e05bc3b8814c80d7005c3bf80bd133a01844d0808900d6264205ec77f0276000430a86e9017a264404489a102be09244c6415f8efe00040ab815f12de001402a86e71b3a39d20afc13b132a04a449d83630002185437480bd132201ec4c580951b61053e03d80a0800300040a5c13b132900060008091824a01a603c89a0800300040ab80690296102436280d50ade1e944d185090252001404884c9088637a429380ad019647620a5c129127601a44c9856f014e263408f8999131e035403081ab133901a6000806901a904a605f80d50a1a13240ab8005034a053447c871302bd043624b817b12163162072cb470d3d036e0048b94817f01ec0af408980260222052c117017d023e0ab859b0149022625b876d0111021e4d0808712de1eec7988004810f268404789a1021a1eec0c78997000a264404380e51275021e3dd81570a261d64163808700c200140a5877701b6320452e81291c8904364d0810d02fd001e27491170226001a06ec0dd1c6d001e0038ddd029d06fe24b8bdf253e103a0ddc31502df378c0678e7f031a05ba0dcc7391266245c487876711de2c045bd8aef16b206de3c4822b01fe0d1a0dac4f7034a0bf477f9043227e13dc0da409b80de026a0dad28d183e378c21f8b12836728845198f25147106be15581ae81370b0c04d4137819604da0d7c161162102ae1d980aa835b19543b741ab892e08dc5df409f806e00cc056409d9f9a133201ec11f055e027401e809e822b045480941a9901223ec33a418f831e00120d1c1a31329069e3de82ca834b4a3452e41a3932e26344ce893b12a6029c7cd898e83430b2c58f41518c36372a079c06f01e5032e00f88f301a6149c00f8a85022a044c70280d305d639dc21f8151019600aa0cfcd43133d064e181881c81d3479407484c882af1ca44d191d922a226840ab831f0e46064a0abd1511342067c030872b0e42001452e8156833f45444d08005087e0676101802a826f185c2d18136816300dc69180b08117185c1fa84ff011505fe00085050f7605fa0cdc6291eb50666053892c826713341e683c51d0e43fa05cc26705862da201dc5850cfe36e42d1872b0f4a04cc451803b14e602e40b5413380ce470201dc67f1b72168c451864b0daa3eec39585a30cfe172c2ff84110075025e2ce8133012d) (ReplayFast.packedGroup 6 0x1ce44878b7b1326185c00c82a1132201540248dbe802f013400a826f000e265400989a300c2006400082a100ce26440228739121e2dec00b86170116264c0cc80551b7e0f64024c42d00fa0ea470b8caa802f004c026826f000e2654000806100ce00544ce89a3132e1ce448c88d7121e2c0448b88ef120e244446f80d9003225bc1568363054226643568e8f16b62d646c783d90092264c05389330f1203fc1158016809313fc0628caf0a560ccc7ff842a808b004c4d187650ebe266c6ef89a0802b0134137806100920a8400080150d12035200ac065008a18a405c801904ce07640a081890e321f0425184a9134200540159007024e0e2418991f080930004030804d04de011415086290172006413381d90282265c7c6906d195a22b40244045817218a41338241008a1b2400a4049809202e400c82670c5207640a081550782128c00a9007009a26845f38d2f16da47c2024c0b90032099c31481d902821ba41b18de5172e0e4c0cd900702462b2a003c0610032013400082a1025a144402d8083018a0124253800700e2268c3db806b071a09840789095066d01c602680830942016c0248061003200042888b9f025a0a84043808d00e200e2043c06100020a8400c8511173e04b47b18113221e149a041c26f000214440438083134501c612d8070810f09bc000806d027240aa041c511025a485c3e1859880e30e443e192168093144415080610032000409680c5173e04447b180710106155c21581091346155471f921716a2096c3e191070091020e03080010542129c25080392046096c4d18b510093075c0e78181242e1f0c024407180c2006428882a1000204b45cf81111ec60fc4272803916a2408c12d89a303ae105c90b87c30b2d016e1378061000201c45ce80c1022a02e2011c26f132613fc0308019080e25bc15087391222245c48c88df161223bc46b8e8f010e020c2bf848d08d61254044805b050205640118f7d0dd6224c1d783e70bb1022626083a9002610ac6c189a281071ce44888b0904de0a8404140878af2020e08b903480ab0184137856f00023ffc02a8035024612d400c8ded04de1344041910f0a51020e150808880ab15bc7ff899d04de0a842688083010e11ec0478055131e004c29489a3195e15040528168811f021c23d848d0ade3ffc041806104de006460582a10026268c2a0857d022e022688e8528810f15bc26880ad2001020e268910f0a550206029877680f71dec04984cc80f3167c1e285ca80e309bc082806080db01843db835104b601ae1508eaf04dd01a637a84510df1011e3118046802b185c00a40678a16026a032c623246d014640b80508003000491a40618002067a02cc001227d0156000851680a700043ea40518002289a026c001133d012e00090a5133d012609a80f880830194010403d854e3ad201dc30303260a1c3c28e1c806737fc6a48bc507662e4c54a820724b205846c38d810ff2125c931403182c23ac40d7828501c2018a010c4cd02660f342e491e480371dec17990fc802f34d46a64011968e365458488df00ba002c00884bd1d3601445f383011b01004625c811a801730dc2db8163118d001e3e18b1302320e2c0958194800b372428480970c12166c1e580071fba00140059247002e212c2f6400b802e18242cd8dc90a160f2c0038b0d02e200447ee8de9000a2eac1f782331f3a0084018800b0362321424182ed018e23a200bc017000e0f2c58680050c12166c0088fdd0e9e37242858de90e4e1cbc7a28031248e006a018c0070c120f2c5d583ef004206c42fe4017800e0f2c58680051fba1d3c304859b1b92142c1e58007161a3f746f487270e5e005c00dc84b0a55005e00386090b362d741e580111fba00146e485091c6a2eac1d5800b248e03b43bb80210faa07040de8388802318242cd8b5d0d1200443979158802318242cd8c2b1c6a386c00883f3009a0612008c0070c120f2c5d5859b16ba00c406186ff19a1002e0788fdc800f18242cd8dc90a160f2c5d58b5d000e30ac33b800b02e6050c0a08145173246c42668de903020bba005c6090b362d74003868d07963f1c6bc40078c12166c6e4850b00360f2c5d58b5d0042002c59384cd248e05147e186090b36386c6e4850916ba002c59383cb099a01cc0cf867f0d26142c00d80211c6a2eac0aa801112de1f548458006802301cc1689247028a228c07681811bd20bbc05884470309002e008800b002d008671a83cb0c12166c5ae8021046611dc91d40178c120f2c5d581730b362d741d584cd109608cc8e240118c12166c6e4850b07962d746bc800b07560272005c6090b36065a003c04f230a039414440058b420522000c017000e26640c389a100c22674356800b132e02fc00089530252055c03c8005131a004428484c5078e03a44b782cb04161d6c32980b68023061c4d08061133a021c00580bf000e04a404080bc8017035405f8e0b00261db4043899500c226744c78497025224ec00089530022001c4cc89a30d5a0014744804907be264a003c00112a604a449d8053000e2634005898f0066267401e8607132e00ec4c880891342021c03d8994807700f430389970016263c000895300662674003898d00a600ec094893b02ae13d41ae813b132a05ec0868f9b10fa136429e806d1c62168c65283f92422)))) (q (q (ReplayFast.packedGroup 6 0x265c39c89111612237c4c7856f0eda0ecc25d805d172600645e2400994ba002200dc525087e1114847802b1536033c0a94019984a017a00ac59d0cfe01fc3bd8015087e423a007c54d254a149c21f80cf033900160268013000a006c33d4005801e00cc344801b000a0f2c03d8150800b006c00f80010e76472c00f8021000a006c00780330d121dec01a80231902246c3f980370ac61b9c454907b0b3a192c0f2801909ee028201bc2f30a4e14940758ca9200a13ac27b80951b663aa449e402380021cf44878b7b006e1d9c921401b8046003c0198689003e00043bd908f079a006a002c00f00660014007868918564242002c6050d1201e46fd8c2b0b3600143bd8657043243e4075801902ea1afc29391ab1b6a17f2019c021001e014c87d400f8026003a013c30300c5003e4d1804d004e00ec279801f000200cc30f84c9009e003c3b3867912e203243bd403b803e0084000873d12361fcc48c88d7121e2dec4888b470066009c25b876d115200dc80e800f132a1d9c33c89ab134a26bc3bd84d7007600f4179807d0fca2c5c1438117023e402c027810b127900de3b392808067268c0108d13051600cc029403580422652013d1db004e2abc019c6790ef6423c014c43f1479009e013802100a6147c16d40278042014c1458aae8043004c02689a30042007c0038d13004642ec027806f0192378a011c01f12dd0086011850300421efc2568e670b3203bc7274021809a00a40118503003e131426483bd1bd214ac29384430aa600e40138021026100a60118503003e015a011c0232376420c4544023809a007c55780230052377a011c01f004600a6010802680472abc3bb8de30046009e00789a2804739fc0678e2b21aa149a010d08f00662aec7408896803f004c00f8e870046439c010832b0636009c79880530d0a10fc292852b013e043c83d90b08047004c010801f06360254179804d006a1cf448d87f3132a008c34587670fee0daa010c027003e3a1c18d843f24720082013c01f063622a2011c9d11d52253a010c4cd00463a1200fc0130042378c039877b0cf23cc400f803700a50086009801f004e00dc010804d0ef6133432983a9077a3c9c14e815500522f9c8ad40378a061322013c073004e02045a1877a804f007c281838f006a01345b2816d2106007c28184c50752344c0d9401f8026007c6ef877b1e6219e40298de300e6009c264402997862882010c7770042014a013c4cd0b0648ba010c68923ca0084020877b004e00a414a8d2a806b004c4d182a10096476418d8f368067008c6f4852b0a4e116c86a4023899213342c1912a803300ac26480f10ef5005e660900e802b453c01c85530a49002653e8648800f03540038009133a00041b18de52369002600386e90012004c4d1876513361d7c4d0867f0ece01644c54009809a09bc000812d000e0a8400a89a300da2e9c4d0873902721edc48b8763120e262c1a7838d0722059412380090d4646da00ac0d50002001c4408d1280130e0c2ca4007809a09bc0008007025a00544ce800900c20a8406a87c324c2091c12d877d0ca6060c246811d201e1652003c0d50eda0134003898f002a26744b789950e72245c44d89111612237c00989a30012265c13780010eca266c00b80a7036a00cc4c84017809a1ce43b2876d1232235c48b889b12222c2446f8b710ece045c019898b1322378c06780f2802b03545d48000800f001c004c013134600043b3875f13160c544d04007809a00544ce826f000e004c4d180610032005c04584ff13321ab48f3802300120ea461683d900ee10aa004c015002601341378061002e022c4ce80010012048c093899913461ab401a91e7132e011401b8990808b01341378061002e022c4cc8015133a00040048123024e004c4d186ad006a265c4b78f7d05021faa011c015009a09bc0308017000e13fc00c83f1004610ac7ff847b0a49008e00a8013009a09bc03080170116267400080090246049c4cc89a30d5a00d48f389970752008c01bc1b509b22f0a011c001009a09bc0048127000e265400989a3002e01840458999002a267409186ad006a00dc01581fb08ce265c268840713220f540118d87072a223c616403787e200dc13784ff00c2006424e8cfd08560ccc3738524806b09bc27f8061003200041508623008e396c23c83d90072096c0eb85df0e71005e026826f000e029c4c980010012049c0918117002a26744ca80131346018400c836305421ce448b890f123223bc58088d70eca15e42be899b091a123c00b89990c2e034401c83f31bc610c428592b4802f01343568b590ece06dc4994009809a00544ce826f000e004c4d1800106c600d44cc86ad0012264c05381b88013005c026826f00c2006400082a109fe040c06280091c323ec406d4009854201341378061003213fc062800102060054009804523ce005c4d18049001206d4689400980120f52024c3c707763ec45ca4045806a005c026826f00c2006400082a10c46011c057804509fe040c23c90e2808b0184311804d002a267400989a313321ab41378007132a00644c980a71bb201545f68c46806b0134137800700c2022c39c890f16f600d41ec8198806b013413780610116185c00a800700320a84022850b1ec600d4259404580260134137800700c2022c00a89951346) (ReplayFast.packedGroup 4 0x64203856f0e72244448b890f1236237c5a3890711de2c0401189790002365400489fd0bb21cfc001802f008611c423480630f1235bc37c883906ca4ac2001c73f11de17643f98021005a0d143c480fd020203ec01f836f0316093c0318839111a064400183e680431cfc01086bd09f2152c465806280472dec5808b471612237c783805d00020064203856f0eda25bc7478d95100a008c46388211e022ef46e38084804b002c00f8aaf0032101c2b7800513d6279c00d897700021cec4888917121e246c46f890711de2c043f98e8f1e0e00244f6873f0d7600841a1824b0df201a406e40218e7624445a388df101a00c47ae8fa9004e3b92005c01f155e0064356801b0042002c0048a1680171acc35684070ade1db439c89111236237c58487f30f021e0c00489fd1b82014406f8e8f16fe01740058805075e0fa2010c005001227b200fcaaf0c7215bc002876d13e2286c00d898300021cf4008891080372abc00bc31b04e62d946f18687019e006c3a280168033006402640098b46008400f85530a9e00940048039063e033c0f88745031a194200cc0191345007e36a86d31ace007a015c005132100665578019002a4762011c0751e3a199c71b86f88043168c00f80250035007e36a86d30072034c294843f0c7a424200cc0051322)) (q (ReplayFast.packedGroup 3 0x268c35a86b3000a001c000896f1d1e1e043c1805d1fb21bba003caaf0006014c7984005932a000e02680052376000a002c00317ae268c0048005000e1db42b780030dd2263439e89110eca00344f78011143100268638003934647640018015155d000e4d191d90006003c55740039346476402682d5155e15bc002876d000626fc4e589c50e72244446f8b09168e005c00089731d1e033400e805d02b6231c0a34003955e18e43b6801f0016009400d800313f625f4000873d1222245c4878b09168e241c4778b011e0e002450b801d0d7601d400c81a90602081c58b401988aa115c25d400380360094005801f155e) (q (ReplayFast.packedGroup 2 0x60268aaf0006014c2c2898d1712265c003800500562674557800300a6268c79887391232235c48888df167a00043c4813d1e4625bc1a283431d1e34d2000c739122e241c6c780010f0a151c2a2873912361fcc48b890712222c244b78dff1e3a4872003c99d00561ce448889191236235c3f9899711be) (ReplayFast.packedGroup 0 0xd50026268c68991d90376004c8ed8001155e19e40148aaf1c9a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h64 h91 h105 h110 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u109 := (R (R (R Z4068 u27 27) u45 45) u91 91)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u6 Z1069 6),Z4128,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1796 u67 67),Z2645⟩,⟨⟨Z481,Z3620,Z481,Z481⟩,Z1283,(R u71 Z1999 71),Z2785⟩,⟨⟨(R u7 Z704 7),Z3826,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1492,Z2259,Z2890⟩,⟨⟨(R Z895 u66 66),Z4058,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1627,Z2466,(R u61 Z3225 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3425,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1110,Z4152,Z1110,Z1110⟩,Z1839,Z2688⟩,⟨⟨Z554,Z3661,Z554,Z554⟩,Z1375,Z2042,Z2805⟩,⟨⟨(R Z760 u8 8),Z3867,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1518,Z2275,(R u121 Z2936 121)⟩,⟨⟨(R (R Z950 u67 67) u91 91),(R (R Z4075 u27 27) u91 91),(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u65 Z1676 65),(R u121 Z2523 121),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3495,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1155 71),(R u109 Z1889 109),Z2736⟩,⟨⟨Z577,Z3722,Z577,Z577⟩,Z1417,(R (R Z2143 u44 44) u58 58),Z2834⟩,⟨⟨(R u65 Z821 65),Z4021,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1538,Z2388,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z991,Z4092,Z991,Z991⟩,Z1724,Z2573,Z3305⟩⟩,⟨⟨⟨Z448,Z3563,Z448,Z448⟩,Z1200,(R u70 Z1947 70),Z2760⟩,⟨⟨(R u6 Z650 6),Z3778,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,Z2203,Z2854⟩,⟨⟨Z860,Z4041,Z860,Z860⟩,(R Z1586 u91 91),(R u109 Z2420 109),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R Z1027 u5 5),Z4110,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1757,Z2621,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3378,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1077 6),Z4140,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1820 u44 44) u52 52),Z2676⟩,⟨⟨Z501,Z3639,Z501,Z501⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z2004 71),Z2790⟩,⟨⟨(R u71 Z721 71),Z3830,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1499,Z2263,Z2898⟩,⟨⟨Z899,Z4062,Z899,Z899⟩,Z1634,Z2470,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3436,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1122 7),Z4156,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1846,Z2692⟩,⟨⟨Z564,Z3690,Z564,Z564⟩,Z1389,Z2049,Z2809⟩,⟨⟨Z778,Z3875,Z778,Z778⟩,Z1523,(R (R (R u109 Z2326 109) u110 110) u125 125),(R u121 Z3026 121)⟩,⟨⟨(R Z976 u52 52),Z4079,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1693,(R u121 Z2531 121),Z3293⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3505,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1170,Z1905,(R Z2747 u125 125)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3749,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,Z1421,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2838⟩,⟨⟨(R u65 Z830 65),Z4028,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1560 u27 27),Z2401,Z3087⟩,⟨⟨Z995,Z4097,Z995,Z995⟩,Z1731,Z2586,Z3309⟩⟩,⟨⟨⟨Z454,Z3569,Z454,Z454⟩,(R Z1210 u72 72),(R u7 Z1965 7),Z2767⟩,⟨⟨(R u70 Z664 70),Z3784,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1476 u125 125),(R Z2217 u105 105),Z2859⟩,⟨⟨Z872,Z4045,Z872,Z872⟩,(R Z1609 u64 64),Z2425,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z1037,Z4115,Z1037,Z1037⟩,(R Z1769 u3 3),Z2626,Z3328⟩⟩⟩,⟨⟨⟨⟨Z161,Z3385,Z161,Z161⟩,⟨(R u70 Z1093 70),Z4144,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1827,Z2680⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3645,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1303,Z2022,Z2794⟩,⟨⟨(R u71 Z729 71),Z3859,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1509,Z2267,Z2903⟩,⟨⟨(R (R Z919 u3 3) u27 27),(R (R Z4066 u27 27) u91 91),(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1638,(R Z2483 u110 110),Z3245⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3469,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u71 Z1139 71),Z4160,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1850,Z2696⟩,⟨⟨Z569,Z3710,Z569,Z569⟩,Z1393,(R Z2060 u72 72),Z2813⟩,⟨⟨(R Z787 u72 72),Z3880,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1529,Z2341,(R u121 Z3037 121)⟩,⟨⟨Z980,Z4084,Z980,Z980⟩,Z1704,Z2560,Z3297⟩⟩,⟨⟨⟨Z424,Z3515,Z424,Z424⟩,(R Z1184 u8 8),(R u6 Z1921 6),(R Z2752 u125 125)⟩,⟨⟨(R u109 Z619 109),Z3759,(R u109 Z619 109),(R u109 Z619 109)⟩,(R Z1425 u91 91),Z2170,Z2843⟩,⟨⟨(R u65 Z837 65),Z4032,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1569,(R u109 Z2411 109),Z3097⟩,⟨⟨Z999,Z4101,Z999,Z999⟩,(R Z1742 u66 66),(R Z2592 u122 122),Z3313⟩⟩,⟨⟨⟨Z463,Z3603,Z463,Z463⟩,(R Z1215 u72 72),(R u7 Z1976 7),Z2776⟩,⟨⟨(R u70 Z676 70),Z3791,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1480 u125 125),(R Z2222 u105 105),Z2875⟩,⟨⟨Z878,Z4049,Z878,Z878⟩,(R Z1613 u64 64),Z2437,Z3199⟩,⟨⟨Z1045,Z4119,Z1045,Z1045⟩,Z1777,Z2632,Z3337⟩⟩⟩,⟨⟨⟨⟨Z187,Z3410,Z187,Z187⟩,⟨(R u70 Z1100 70),Z4148,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1833,Z2684⟩,⟨⟨Z532,Z3654,Z532,Z532⟩,(R Z1318 u122 122),(R Z2033 u8 8),Z2801⟩,⟨⟨Z749,Z3863,Z749,Z749⟩,Z1513,Z2271,Z2908⟩,⟨⟨Z937,(R (R Z4071 u27 27) u91 91),Z937,Z937⟩,(R u1 Z1647 1),(R Z2487 u110 110),Z3256⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3483,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z1148 71),Z4164,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1876 u5 5) u45 45),Z2700⟩,⟨⟨Z573,Z3716,Z573,Z573⟩,Z1413,Z2135,Z2819⟩,⟨⟨(R u1 Z795 1),Z4016,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1533,(R Z2353 u45 45),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z985,Z4088,Z985,Z985⟩,(R Z1716 u2 2),(R (R Z2566 u49 49) u58 58),Z3301⟩⟩,⟨⟨⟨Z437,Z3524,Z437,Z437⟩,Z1193,(R u70 Z1935 70),Z2756⟩,⟨⟨Z633,Z3763,Z633,Z633⟩,(R Z1449 u25 25),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2847⟩,⟨⟨Z849,Z4036,Z849,Z849⟩,(R Z1581 u91 91),Z2415,(R Z3101 u122 122)⟩,⟨⟨Z1003,Z4106,Z1003,Z1003⟩,Z1746,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3317⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3616,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 Z1260 121),(R u71 Z1991 71),Z2781⟩,⟨⟨(R u7 Z694 7),Z3810,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1485,Z2254,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z886,Z4053,Z886,Z886⟩,Z1620,(R (R Z2458 u44 44) u64 64),(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R Z1055 u69 69),Z4124,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1786,Z2641,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3373,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1073 6),Z4129,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1797 u67 67),Z2646⟩,⟨⟨Z487,Z3629,Z487,Z487⟩,Z1286,(R u71 Z2000 71),Z2786⟩,⟨⟨(R u7 Z706 7),Z3827,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1493,Z2260,Z2891⟩,⟨⟨(R Z896 u66 66),Z4059,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1628,Z2467,(R u61 Z3226 61)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3427,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u7 Z1113 7),Z4153,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1840,Z2689⟩,⟨⟨Z557,Z3663,Z557,Z557⟩,Z1386,Z2043,Z2806⟩,⟨⟨Z771,Z3868,Z771,Z771⟩,Z1519,(R u109 Z2317 109),(R u121 Z2938 121)⟩,⟨⟨Z951,(R (R Z4076 u27 27) u91 91),Z951,Z951⟩,(R u65 Z1679 65),(R u121 Z2525 121),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3498,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1156 71),(R u109 Z1892 109),Z2738⟩,⟨⟨Z578,Z3724,Z578,Z578⟩,Z1418,Z2158,Z2835⟩,⟨⟨(R u65 Z824 65),Z4025,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1543,Z2389,Z3083⟩,⟨⟨Z992,Z4094,Z992,Z992⟩,Z1725,Z2579,Z3306⟩⟩,⟨⟨⟨Z450,Z3564,Z450,Z450⟩,Z1202,(R u70 Z1950 70),Z2764⟩,⟨⟨(R u6 Z651 6),Z3780,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1466,Z2206,Z2855⟩,⟨⟨Z863,Z4042,Z863,Z863⟩,Z1587,(R u109 Z2421 109),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z1032,Z4111,Z1032,Z1032⟩,Z1760,Z2623,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3380,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1086 70),Z4141,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1823 u44 44) u52 52),Z2677⟩,⟨⟨Z504,Z3641,Z504,Z504⟩,(R Z1295 u58 58),Z2005,Z2791⟩,⟨⟨(R u71 Z723 71),Z3831,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1505,Z2264,Z2899⟩,⟨⟨Z902,(R (R Z4063 u27 27) u91 91),Z902,Z902⟩,Z1635,Z2471,Z3242⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3437,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z1127 7),Z4157,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1847,Z2693⟩,⟨⟨Z566,Z3696,Z566,Z566⟩,Z1390,Z2051,Z2810⟩,⟨⟨Z781,Z3876,Z781,Z781⟩,Z1525,(R (R (R u109 (R Z2327 u105 105) 109) u110 110) u125 125),(R u121 Z3027 121)⟩,⟨⟨(R Z977 u52 52),Z4080,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1695,(R u121 Z2532 121),Z3294⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3509,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1172,(R u6 Z1912 6),(R Z2748 u125 125)⟩,⟨⟨(R u109 Z610 109),Z3750,(R u109 Z610 109),(R u109 Z610 109)⟩,(R Z1422 u91 91),(R (R Z2167 u105 105) u122 122),Z2839⟩,⟨⟨(R u65 Z832 65),Z4029,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1562,(R Z2404 u45 45),Z3088⟩,⟨⟨Z996,Z4098,Z996,Z996⟩,Z1733,(R Z2588 u122 122),Z3310⟩⟩,⟨⟨⟨Z457,Z3570,Z457,Z457⟩,(R Z1212 u72 72),(R u7 Z1967 7),Z2768⟩,⟨⟨(R u70 Z667 70),Z3786,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1477 u125 125),(R Z2218 u105 105),Z2862⟩,⟨⟨Z873,Z4046,Z873,Z873⟩,(R Z1610 u64 64),Z2427,(R u61 (R Z3129 u45 45) 61)⟩,⟨⟨Z1039,Z4116,Z1039,Z1039⟩,Z1773,Z2627,Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3386,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u70 Z1095 70),Z4145,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1828,Z2681⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3651,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1307,Z2023,Z2796⟩,⟨⟨(R u71 Z730 71),Z3860,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1510,Z2268,Z2904⟩,⟨⟨Z925,(R (R Z4067 u27 27) u91 91),Z925,Z925⟩,Z1639,(R Z2484 u110 110),Z3247⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3470,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1142 71),Z4161,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1851,Z2697⟩,⟨⟨Z570,Z3712,Z570,Z570⟩,Z1394,(R Z2061 u72 72),Z2814⟩,⟨⟨(R Z789 u72 72),Z3881,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1530,Z2342,(R u121 Z3039 121)⟩,⟨⟨Z981,Z4085,Z981,Z981⟩,Z1707,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3298⟩⟩,⟨⟨⟨Z428,Z3517,Z428,Z428⟩,(R Z1186 u8 8),(R u6 Z1923 6),Z2753⟩,⟨⟨(R u109 Z622 109),Z3760,(R u109 Z622 109),(R u109 Z622 109)⟩,(R Z1426 u91 91),Z2188,Z2844⟩,⟨⟨Z840,(R (R Z4033 u27 27) u91 91),Z840,Z840⟩,Z1570,(R u109 Z2412 109),Z3098⟩,⟨⟨Z1000,Z4102,Z1000,Z1000⟩,(R Z1743 u66 66),(R Z2593 u122 122),Z3314⟩⟩,⟨⟨⟨Z466,Z3610,Z466,Z466⟩,(R u121 Z1249 121),(R u7 Z1977 7),Z2777⟩,⟨⟨(R Z682 u110 110),Z3792,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1481,Z2251,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z880,Z4050,Z880,Z880⟩,Z1616,Z2444,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z1048,Z4120,Z1048,Z1048⟩,Z1778,Z2638,Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3413,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1102 70),Z4149,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1836,Z2685⟩,⟨⟨(R Z550 u44 44),Z3656,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1319 u122 122),(R Z2034 u8 8),Z2802⟩,⟨⟨Z752,Z3864,Z752,Z752⟩,Z1514,Z2272,Z2909⟩,⟨⟨(R (R Z945 u67 67) u91 91),(R (R Z4072 u27 27) u91 91),(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R (R Z1661 u41 41) u49 49),(R u121 Z2516 121),(R Z3258 u125 125)⟩⟩,⟨⟨⟨Z368,Z3488,Z368,Z368⟩,⟨(R u71 Z1150 71),Z4165,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u109 Z1880 109),(R Z2723 u49 49)⟩,⟨⟨Z574,Z3718,Z574,Z574⟩,Z1414,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2823⟩,⟨⟨(R u1 Z798 1),(R (R Z4017 u27 27) u91 91),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,(R Z2354 u45 45),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z986,Z4089,Z986,Z986⟩,Z1720,(R (R Z2567 u52 52) u58 58),Z3302⟩⟩,⟨⟨⟨Z440,Z3545,Z440,Z440⟩,Z1194,(R u70 Z1938 70),Z2757⟩,⟨⟨(R u6 Z644 6),Z3764,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1457,(R (R Z2195 u44 44) u59 59),Z2849⟩,⟨⟨Z854,Z4037,Z854,Z854⟩,(R Z1582 u91 91),Z2416,(R Z3102 u122 122)⟩,⟨⟨Z1004,Z4107,Z1004,Z1004⟩,Z1748,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3318⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3617,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1261 121),(R u71 Z1993 71),Z2782⟩,⟨⟨(R u7 Z695 7),Z3816,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1486,Z2255,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z889,Z4055,Z889,Z889⟩,Z1621,(R Z2459 u64 64),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z1057,Z4125,Z1057,Z1057⟩,Z1789,Z2642,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3375,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z1074 6),Z4130,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1798 u67 67),Z2674⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3632,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z2002 71),Z2787⟩,⟨⟨(R u71 Z714 71),Z3828,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1494,Z2261,Z2896⟩,⟨⟨(R Z897 u66 66),Z4060,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1629,Z2468,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3432,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1116 7),Z4154,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1841,Z2690⟩,⟨⟨Z560,Z3670,Z560,Z560⟩,Z1387,Z2045,Z2807⟩,⟨⟨Z775,Z3870,Z775,Z775⟩,Z1520,(R (R (R u109 (R Z2323 u105 105) 109) u110 110) u125 125),(R u121 Z2943 121)⟩,⟨⟨Z952,Z4077,Z952,Z952⟩,(R u65 Z1682 65),(R u121 Z2528 121),Z3291⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3500,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1158,(R u109 Z1895 109),Z2742⟩,⟨⟨Z579,Z3742,Z579,Z579⟩,Z1419,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2836⟩,⟨⟨(R u65 Z826 65),Z4026,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1544,Z2390,Z3085⟩,⟨⟨Z993,Z4095,Z993,Z993⟩,Z1727,Z2580,Z3307⟩⟩,⟨⟨⟨Z451,Z3566,Z451,Z451⟩,Z1204,(R Z1952 u110 110),Z2765⟩,⟨⟨(R u6 Z653 6),Z3782,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1468,Z2214,Z2856⟩,⟨⟨(R Z866 u2 2),Z4043,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1589,(R u109 Z2422 109),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z1034,Z4112,Z1034,Z1034⟩,Z1763,Z2624,Z3324⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3382,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z1089 70),Z4142,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1824 u44 44) u52 52),Z2678⟩,⟨⟨Z507,Z3642,Z507,Z507⟩,Z1297,Z2011,Z2792⟩,⟨⟨(R u71 Z726 71),Z3854,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1506,Z2265,Z2900⟩,⟨⟨Z905,(R (R Z4064 u27 27) u91 91),Z905,Z905⟩,Z1636,Z2478,Z3243⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3439,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1129 7),Z4158,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1848,Z2694⟩,⟨⟨Z567,Z3707,Z567,Z567⟩,Z1391,Z2054,Z2811⟩,⟨⟨Z784,Z3877,Z784,Z784⟩,Z1526,(R (R u109 (R Z2328 u105 105) 109) u125 125),(R u121 Z3028 121)⟩,⟨⟨Z978,Z4082,Z978,Z978⟩,Z1698,Z2537,Z3295⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3510,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1178,(R u6 Z1918 6),(R Z2750 u125 125)⟩,⟨⟨(R u109 Z613 109),Z3756,(R u109 Z613 109),(R u109 Z613 109)⟩,(R Z1423 u91 91),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2840⟩,⟨⟨(R u65 Z834 65),Z4030,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1563,(R u109 Z2409 109),Z3095⟩,⟨⟨Z997,Z4099,Z997,Z997⟩,Z1736,(R Z2589 u122 122),Z3311⟩⟩,⟨⟨⟨Z459,Z3591,Z459,Z459⟩,(R Z1213 u72 72),(R u7 Z1971 7),Z2770⟩,⟨⟨(R u70 Z670 70),Z3787,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1478 u125 125),(R Z2219 u105 105),Z2863⟩,⟨⟨Z875,Z4047,Z875,Z875⟩,(R Z1611 u64 64),Z2433,Z3158⟩,⟨⟨Z1041,Z4117,Z1041,Z1041⟩,Z1774,Z2629,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3388,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u70 Z1097 70),Z4146,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1830,Z2682⟩,⟨⟨Z527,Z3652,Z527,Z527⟩,Z1312,Z2025,Z2797⟩,⟨⟨(R u71 Z732 71),Z3861,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1511,Z2269,Z2906⟩,⟨⟨Z928,(R (R Z4069 u27 27) u91 91),Z928,Z928⟩,Z1640,(R Z2485 u110 110),Z3254⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3472,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1144 71),Z4162,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,Z2698⟩,⟨⟨Z571,Z3713,Z571,Z571⟩,Z1395,(R Z2062 u72 72),Z2815⟩,⟨⟨(R Z790 u72 72),Z3883,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1531,Z2343,(R Z3050 u91 91)⟩,⟨⟨Z982,Z4086,Z982,Z982⟩,Z1710,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3299⟩⟩,⟨⟨⟨Z431,Z3519,Z431,Z431⟩,Z1190,(R u6 Z1924 6),Z2754⟩,⟨⟨(R u109 Z625 109),Z3761,(R u109 Z625 109),(R u109 Z625 109)⟩,Z1428,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2845⟩,⟨⟨Z845,Z4034,Z845,Z845⟩,Z1575,Z2413,(R Z3099 u122 122)⟩,⟨⟨Z1001,Z4103,Z1001,Z1001⟩,(R Z1744 u66 66),Z2594,Z3315⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3613,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1251 121),(R u7 Z1978 7),Z2778⟩,⟨⟨Z686,Z3803,Z686,Z686⟩,Z1482,Z2252,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z882,Z4051,Z882,Z882⟩,Z1617,Z2450,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z1051 u69 69),Z4121,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1780,Z2639,Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3420,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1103 70),Z4150,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1837,Z2686⟩,⟨⟨(R Z552 u44 44),Z3658,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1320 u122 122),Z2038,Z2803⟩,⟨⟨Z755,Z3865,Z755,Z755⟩,Z1516,Z2273,Z2910⟩,⟨⟨(R (R Z948 u67 67) u91 91),(R (R Z4073 u27 27) u91 91),(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R u65 Z1670 65),(R u121 Z2519 121),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3489,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1152 71),Z4166,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u109 Z1883 109),Z2729⟩,⟨⟨Z575,Z3719,Z575,Z575⟩,Z1415,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2824⟩,⟨⟨(R u1 Z804 1),Z4018,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1536,Z2382,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z989,Z4090,Z989,Z989⟩,Z1721,Z2568,Z3303⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3546,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1196,(R u70 Z1941 70),Z2758⟩,⟨⟨(R u6 Z647 6),Z3775,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1459,Z2201,Z2850⟩,⟨⟨Z856,Z4038,Z856,Z856⟩,(R Z1583 u91 91),Z2418,(R Z3104 u122 122)⟩,⟨⟨Z1009,Z4108,Z1009,Z1009⟩,Z1751,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3319⟩⟩,⟨⟨⟨Z474,Z3618,Z474,Z474⟩,(R Z1263 u91 91),(R u71 Z1994 71),Z2783⟩,⟨⟨(R u7 Z701 7),Z3817,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1487,Z2257,Z2886⟩,⟨⟨(R Z892 u66 66),Z4056,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1625,(R (R Z2460 u44 44) u64 64),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u6 Z1060 6),Z4126,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1794 u67 67),Z2643,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3376,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1076 6),Z4131,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1799,Z2675⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3635,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z2003 71),Z2788⟩,⟨⟨(R u71 Z720 71),Z3829,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1496,Z2262,Z2897⟩,⟨⟨Z898,Z4061,Z898,Z898⟩,Z1633,Z2469,Z3231⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3434,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1120 7),Z4155,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1842,Z2691⟩,⟨⟨Z563,Z3689,Z563,Z563⟩,Z1388,Z2048,Z2808⟩,⟨⟨Z777,Z3874,Z777,Z777⟩,Z1522,(R (R (R u109 (R Z2325 u105 105) 109) u110 110) u125 125),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨(R Z973 u52 52),Z4078,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1687 u105 105),(R u121 Z2529 121),Z3292⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3501,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1163,(R Z1901 u69 69),Z2745⟩,⟨⟨Z580,Z3746,Z580,Z580⟩,Z1420,(R (R Z2165 u105 105) u110 110),Z2837⟩,⟨⟨(R u65 Z828 65),Z4027,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1555 u27 27),Z2392,Z3086⟩,⟨⟨Z994,Z4096,Z994,Z994⟩,Z1730,Z2583,Z3308⟩⟩,⟨⟨⟨Z453,Z3568,Z453,Z453⟩,Z1207,Z1958,Z2766⟩,⟨⟨(R u70 Z661 70),Z3783,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1471,Z2216,Z2857⟩,⟨⟨(R Z868 u2 2),Z4044,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1595,(R u109 Z2424 109),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z1035,Z4113,Z1035,Z1035⟩,(R Z1768 u3 3),Z2625,Z3327⟩⟩⟩,⟨⟨⟨⟨Z141,Z3384,Z141,Z141⟩,⟨(R u70 Z1091 70),Z4143,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1825 u44 44) u52 52),Z2679⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3644,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1300,Z2019,Z2793⟩,⟨⟨(R u71 Z727 71),Z3858,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1508,Z2266,Z2902⟩,⟨⟨Z911,(R (R Z4065 u27 27) u91 91),Z911,Z911⟩,Z1637,(R Z2482 u110 110),Z3244⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3446,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1130 7),Z4159,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1849,Z2695⟩,⟨⟨Z568,Z3708,Z568,Z568⟩,Z1392,(R Z2059 u72 72),Z2812⟩,⟨⟨(R Z786 u72 72),Z3878,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1528,Z2340,(R u121 Z3036 121)⟩,⟨⟨Z979,Z4083,Z979,Z979⟩,Z1701,Z2541,Z3296⟩⟩,⟨⟨⟨Z421,Z3512,Z421,Z421⟩,Z1181,(R u6 Z1920 6),(R Z2751 u125 125)⟩,⟨⟨(R u109 Z616 109),Z3758,(R u109 Z616 109),(R u109 Z616 109)⟩,(R Z1424 u91 91),(R (R Z2169 u110 110) u122 122),Z2841⟩,⟨⟨(R u65 Z835 65),Z4031,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1564,(R u109 Z2410 109),Z3096⟩,⟨⟨Z998,Z4100,Z998,Z998⟩,(R Z1741 u66 66),(R Z2591 u122 122),Z3312⟩⟩,⟨⟨⟨Z460,Z3602,Z460,Z460⟩,(R Z1214 u72 72),(R u7 Z1973 7),Z2771⟩,⟨⟨(R u70 Z673 70),Z3789,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1479 u125 125),(R Z2220 u105 105),Z2869⟩,⟨⟨Z876,(R (R Z4048 u27 27) u91 91),Z876,Z876⟩,(R Z1612 u64 64),Z2435,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z1043,Z4118,Z1043,Z1043⟩,Z1775,Z2630,Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3390,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R u70 Z1099 70),Z4147,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1831,Z2683⟩,⟨⟨Z528,Z3653,Z528,Z528⟩,(R Z1317 u122 122),Z2028,Z2800⟩,⟨⟨Z739,Z3862,Z739,Z739⟩,Z1512,Z2270,Z2907⟩,⟨⟨Z931,(R (R Z4070 u27 27) u91 91),Z931,Z931⟩,(R u1 Z1644 1),Z2486,Z3255⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3479,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1146 71),Z4163,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1874 u5 5) u45 45),Z2699⟩,⟨⟨Z572,Z3715,Z572,Z572⟩,Z1412,Z2117,Z2817⟩,⟨⟨Z792,Z4015,Z792,Z792⟩,Z1532,Z2346,Z3052⟩,⟨⟨Z984,Z4087,Z984,Z984⟩,(R Z1715 u2 2),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3300⟩⟩,⟨⟨⟨Z433,Z3521,Z433,Z433⟩,Z1191,(R u6 Z1925 6),Z2755⟩,⟨⟨(R Z627 u69 69),Z3762,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u61 Z1432 61),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2846⟩,⟨⟨Z847,Z4035,Z847,Z847⟩,Z1576,Z2414,(R Z3100 u122 122)⟩,⟨⟨Z1002,Z4105,Z1002,Z1002⟩,(R Z1745 u66 66),Z2613,Z3316⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3615,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1252 121),(R u71 Z1988 71),Z2780⟩,⟨⟨(R u7 Z691 7),Z3805,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1483,Z2253,(R Z2883 u64 64)⟩,⟨⟨Z884,Z4052,Z884,Z884⟩,Z1619,(R (R Z2456 u44 44) u64 64),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z1053 u69 69),Z4122,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1784,Z2640,Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3424,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1105,Z4151,Z1105,Z1105⟩,Z1838,Z2687⟩,⟨⟨(R Z553 u44 44),Z3660,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1321 u122 122),Z2040,Z2804⟩,⟨⟨Z758,Z3866,Z758,Z758⟩,Z1517,Z2274,Z2911⟩,⟨⟨(R (R Z949 u67 67) u91 91),(R (R Z4074 u27 27) u91 91),(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u65 Z1673 65),(R u121 Z2522 121),(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3491,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1153 71),Z4167,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u109 Z1886 109),Z2732⟩,⟨⟨Z576,Z3721,Z576,Z576⟩,Z1416,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2833⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4020,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1537,Z2387,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z990,Z4091,Z990,Z990⟩,Z1722,Z2570,Z3304⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3550,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1198,(R u70 Z1944 70),Z2759⟩,⟨⟨(R u6 Z648 6),Z3776,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1460,Z2202,Z2853⟩,⟨⟨Z858,Z4040,Z858,Z858⟩,(R Z1585 u91 91),(R u109 Z2419 109),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R Z1025 u5 5),Z4109,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1754,(R (R Z2619 u52 52) u59 59),Z3320⟩⟩,⟨⟨⟨Z478,Z3619,Z478,Z478⟩,Z1269,(R u71 Z1997 71),Z2784⟩,⟨⟨(R u7 Z703 7),Z3823,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1488,Z2258,Z2888⟩,⟨⟨(R Z894 u66 66),Z4057,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1626,(R (R Z2461 u44 44) u64 64),Z3211⟩,⟨⟨(R u6 Z1067 6),Z4127,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1795 u67 67),Z2644,Z3359⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
