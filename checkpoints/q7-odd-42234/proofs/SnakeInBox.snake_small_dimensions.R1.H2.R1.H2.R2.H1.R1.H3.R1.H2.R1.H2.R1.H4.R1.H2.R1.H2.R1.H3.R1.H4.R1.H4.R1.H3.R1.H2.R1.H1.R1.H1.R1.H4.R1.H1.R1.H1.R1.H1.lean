import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2475526 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 17114783935) (lf 548869) (lf 548869)) (node (lf 57727649128485) (lf 16644186232) (lf 57727649128485) (lf 57727649128485)) (lf 105015911309471) (lf 1827037)) (node (node (lf 1712273) (lf 3227943) (lf 1712273) (lf 1712273)) (node (lf 3288719403) (lf 131953878499386) (lf 3288719403) (lf 3288719403)) (lf 927851487757353094) (lf 66527500754985)) (node (node (lf 50031738707987) (lf 3318163) (lf 50031738707987) (lf 50031738707987)) (node (lf 1098981675319459988) (lf 138554572243056) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 8707854109071898132676) (lf 68727060930605)) (node (node (lf 7084274890716363292816) (lf 1572997) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 94905178124558541550665754) (lf 5839167561) (lf 16175177961))) (node (node (node (lf 172037) (lf 2072817) (lf 172037) (lf 172037)) (node (lf 101716168319113) (lf 138548666662936) (lf 101716168319113) (lf 101716168319113)) (lf 106115691323553) (lf 7181459491)) (node (node (lf 1220629) (lf 3375413) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 13422477384) (lf 12819226795) (lf 12819226795)) (lf 128107132035269) (lf 136904835915977)) (node (node (lf 2214830107) (lf 3391851) (lf 2214830107) (lf 2214830107)) (lf 1107989974287311014) (lf 14966972619) (lf 9298240007368016167116)) (node (node (lf 55528894308389) (lf 16644087928) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860077) (lf 104576584816600607743361050) (lf 16510779602))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 100067638165556) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 130307497435301)) (node (node (lf 47832447000599) (lf 3277117) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751766697) (lf 17046683732) (lf 106114751766697) (lf 106114751766697)) (lf 113813212455107) (lf 9150634525732254580904)) (node (node (lf 14832345237) (lf 3375481) (lf 14832345237) (lf 14832345237)) (lf 11511308765289750265880) (lf 16174948553) (lf 69826438291503)) (node (node (lf 8412526040113757855876) (lf 688135) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557138589) (lf 999919527894007962) (lf 206716307046456))) (node (node (node (lf 647215) (lf 3391763) (lf 647215) (lf 647215)) (node (lf 7315234859) (lf 12214501430) (lf 7315234859) (lf 7315234859)) (lf 918844288368394372) (lf 128108608413863)) (node (node (lf 84122774184073) (lf 3457359) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538661834773) (lf 126459138850916) (lf 33538661834773) (lf 33538661834773)) (lf 7315497035) (lf 130857723322538)) (node (node (lf 10671579287) (lf 3383707) (lf 10671579287) (lf 10671579287)) (lf 136901614280857) (lf 51132995625029) (lf 9372026984762365821102)) (node (node (lf 127005338443943) (lf 12080021521) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705583) (lf 1826911) (lf 8255135803)))) (node (node (node (node (lf 9518817198302440767492) (lf 140204310388927) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347790445215167578120) (lf 98966247473176) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551833775) (lf 1810641)) (node (node (lf 3422724115) (lf 3522857) (lf 3422724115) (lf 3422724115)) (node (lf 3154468903) (lf 13423345736) (lf 3154468903) (lf 3154468903)) (lf 1646665) (lf 62129454227497)) (node (node (lf 87421711769747) (lf 3195235) (lf 87421711769747) (lf 87421711769747)) (node (lf 30239992635415) (lf 139654889193596) (lf 30239992635415) (lf 30239992635415)) (lf 6376005711) (lf 132507057873125)) (node (node (lf 2886000675) (lf 1089620) (lf 2886000675) (lf 2886000675)) (lf 105016045559963) (lf 5839069209) (lf 132506789224625))) (node (node (node (lf 1220741) (lf 2040001) (lf 1220741) (lf 1220741)) (node (lf 128104984289417) (lf 102265856147496) (lf 128104984289417) (lf 128104984289417)) (lf 12953559201) (lf 59930162520101)) (node (node (lf 46732801155093) (lf 3522869) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 131954818023496) (lf 16040583343) (lf 16040583343)) (lf 8560226109437932765320) (lf 132506789388489)) (node (node (lf 2214830101) (lf 3285391) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 16040845519) (lf 1957999)) (node (node (lf 99517145063587) (lf 17046741118) (lf 99517145063587) (lf 99517145063587)) (lf 11658617006051033448476) (lf 122610379350171) (lf 16980549861))) (node (node (node (lf 7379454313395251101828) (lf 3195149) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082649251) (lf 12080283700) (lf 102816082649251) (lf 102816082649251)) (lf 1613893) (lf 1099005867796758692)) (node (node (lf 84022336846697872777953286) (lf 3350935) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855301943827497287824) (lf 15704342614) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129206375243971) (lf 59930565173291)) (node (node (lf 4228128799) (lf 3473785) (lf 4228128799) (lf 4228128799)) (lf 136901614297269) (lf 6107603027) (lf 140203907735759)) (node (node (lf 56628003282983) (lf 15301927012) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971885) (lf 68725718605853) (lf 16712114409))) (node (node (node (lf 1695879) (lf 3277077) (lf 1695879) (lf 1695879)) (node (lf 7315365933) (lf 128655075131446) (lf 7315365933) (lf 7315365933)) (lf 1026932878649892996) (lf 1071984270166769830)) (node (node (lf 101715631349897) (lf 3391829) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363464596172608782372) (lf 138553766936676) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755205) (lf 1941613)) (node (node (lf 14966579351) (lf 3506559) (lf 14966579351) (lf 14966579351)) (lf 136901614182553) (lf 6241820693) (lf 62129856946257)) (node (node (lf 127005875298467) (lf 12482723857) (lf 127005875298467) (lf 127005875298467)) (lf 11732412989545260630046) (lf 69825364451407) (lf 1711436586065690684)))) (node (node (node (node (lf 1204359) (lf 2089213) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 109961363914776) (lf 92919941079177) (lf 92919941079177)) (lf 9371810785588751548574) (lf 6913040483)) (node (node (lf 82814444134824463330082835) (lf 3309867) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468967) (lf 15302393956) (lf 7449468967) (lf 7449468967)) (lf 44535120453641) (lf 66528037642281)) (node (node (lf 120407060603027) (lf 3424613) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579116744491030) (lf 6375989319) (lf 130307900350669)) (node (node (lf 11476967587) (lf 15301910628) (lf 11476967587) (lf 11476967587)) (lf 104466222637210) (lf 1549304248285069336) (lf 1007667))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 8560118005452542083208) (lf 11274993704) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 13134550210374361710628)) (node (node (lf 99516071190675) (lf 3522871) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695672361) (lf 704596) (lf 62125695672361) (lf 62125695672361)) (lf 1663051) (lf 128108474212521)) (node (node (lf 85837127663781805736280084) (lf 3457393) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339772715033) (lf 62127843418185) (lf 62129856897103)) (node (node (lf 99517413531813) (lf 12214255623) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187741) (lf 122610245066955) (lf 17114800375))) (node (node (node (lf 9887797121271134814212) (lf 3326221) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 837765199746654370) (lf 128654940913716) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042054213) (lf 13208364209916567371846)) (node (node (lf 100615985488019) (lf 3227973) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187619) (lf 17046683734) (lf 3557187619) (lf 3557187619)) (lf 129207314800843) (lf 109411845445267746617638954)) (node (node (lf 6375596059) (lf 3375485) (lf 6375596059) (lf 6375596059)) (lf 101717107875993) (lf 5839151171) (lf 131407411994799)) (node (node (lf 56628540203047) (lf 15704580202) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808194401697948) (lf 14832853197) (lf 8523849851))) (node (node (node (lf 927837191354318982) (lf 3195163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218155) (lf 139650191573046) (lf 15906218155) (lf 15906218155)) (lf 56630687883331) (lf 62129454243941)) (node (node (lf 828746454143238280) (lf 3178841) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916265447589) (lf 136354877866086) (lf 103916265447589) (lf 103916265447589)) (lf 13758980293) (lf 68726792478821)) (node (node (lf 10805829789) (lf 11275378728) (lf 10805829789) (lf 10805829789)) (lf 1531963) (lf 5839151175) (lf 13577312605488510992464)) (node (node (lf 8486322021408760414342) (lf 688145) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691405487) (lf 12913148743045081579550) (lf 2089087)))) (node (node (node (node (lf 1597587) (lf 17114734785) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 126454038577176) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421881) (lf 7181492323)) (node (node (lf 10403111059) (lf 3211569) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 16644571256) (lf 11879702695) (lf 11879702695)) (lf 114912455614661) (lf 128108608659657)) (node (node (lf 120409073901723) (lf 3408231) (lf 120409073901723) (lf 120409073901723)) (lf 105015642742935) (lf 14027448523) (lf 132507057823949)) (node (node (lf 29139809902627) (lf 15704563818) (lf 29139809902627) (lf 29139809902627)) (lf 1548349) (lf 52233044189211) (lf 1666398938913718322))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 58827831861283) (lf 131952670539816) (lf 58827831861283) (lf 58827831861283)) (lf 5570617411) (lf 130307766132901)) (node (node (lf 810731505810817156) (lf 3391803) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106114751783085) (lf 15704342612) (lf 106114751783085) (lf 106114751783085)) (lf 58829979639883) (lf 136904835670185)) (node (node (lf 14832345243) (lf 3424627) (lf 14832345243) (lf 14832345243)) (lf 66524279119913) (lf 14027448521) (lf 69826438324327)) (node (node (lf 6641602578041397330052) (lf 1572871) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100906021045) (lf 999920078253867210) (lf 17114783927))) (node (node (node (lf 918828892453732484) (lf 3260687) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 139650057355316) (lf 1417261) (lf 1417261)) (lf 112713432342723) (lf 13208364209366475784230)) (node (node (lf 819742003734659206) (lf 3162443) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959840803) (lf 131956025983066) (lf 3959840803) (lf 3959840803)) (lf 1679437) (lf 131407546245291)) (node (node (lf 86441664369572614550798358) (lf 3473789) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115288703129) (lf 14698569923) (lf 140203773452463)) (node (node (lf 96218610196643) (lf 16912449543) (lf 96218610196643) (lf 96218610196643)) (lf 1564735) (lf 139103053766813) (lf 8523833451))) (node (node (node (lf 663569) (lf 3211553) (lf 663569) (lf 663569)) (node (lf 15906218149) (lf 12482953274) (lf 15906218149) (lf 15906218149)) (lf 113812943986883) (lf 66528037642343)) (node (node (lf 50031738724379) (lf 3440987) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163456660) (lf 136355146301546) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906513101) (lf 68727060930661)) (node (node (lf 106113677893785) (lf 12214902838) (lf 106113677893785) (lf 106113677893785)) (lf 33539064487963) (lf 52232641470487) (lf 13577312604388730732592)) (node (node (lf 26940786663461) (lf 15435874321) (lf 26940786663461) (lf 26940786663461)) (lf 106115691372703) (lf 17114587343) (lf 1720444884831944766))))) (node (node (node (node (node (lf 286727) (lf 17114718431) (lf 286727) (lf 286727)) (node (lf 57728185999397) (lf 16912449553) (lf 57728185999397) (lf 57728185999397)) (lf 140200551866551) (lf 14967087265)) (node (node (lf 1204243) (lf 3309863) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 136351925076026) (lf 3288719399) (lf 3288719399)) (lf 1035937878814244998) (lf 57731273269289)) (node (node (lf 10404224882845128286226) (lf 3342687) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 139654083887216) (lf 1499191) (lf 1499191)) (lf 1695823) (lf 68726792429645)) (node (node (lf 2617548835) (lf 13422362629) (lf 2617548835) (lf 2617548835)) (lf 94905178115550791936065562) (lf 8120885333) (lf 16175177905))) (node (node (node (lf 303109) (lf 2072769) (lf 303109) (lf 303109)) (node (lf 128105521160357) (lf 139648178307096) (lf 128105521160357) (lf 128105521160357)) (lf 12953575585) (lf 106993846205060452603936802)) (node (node (lf 29138736029715) (lf 3391797) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 125357748158536) (lf 16040452267) (lf 16040452267)) (lf 128106595131529) (lf 136904835915945)) (node (node (lf 1946378261) (lf 3441003) (lf 1946378261) (lf 1946378261)) (lf 1107989974287310998) (lf 16040714443) (lf 9298240007368016167084)) (node (node (lf 55528894341157) (lf 16912449541) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860061) (lf 104576584825607806998102042) (lf 16980582645))) (node (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (node (lf 102815948431523) (lf 102266661453876) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 1099008067021611204)) (node (node (lf 30238650327059) (lf 3211583) (lf 30238650327059) (lf 30238650327059)) (node (lf 132504104607913) (lf 14630469718) (lf 132504104607913) (lf 132504104607913)) (lf 120410416455883) (lf 9150666052579047833768)) (node (node (lf 14832607389) (lf 3408249) (lf 14832607389) (lf 14832607389)) (lf 106115288719541) (lf 8855378520966094717072) (lf 132507192090855)) (node (node (lf 1368103) (lf 1106004) (lf 1368103) (lf 1368103)) (lf 139101174472885) (lf 1810525) (lf 16712130793))) (node (node (node (lf 9961593105864873607174) (lf 3490067) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094042157) (lf 12214517814) (lf 4094042157) (lf 4094042157)) (lf 8412634141899923931268) (lf 131407143297191)) (node (node (lf 88520954929289) (lf 3178833) (lf 88520954929289) (lf 88520954929289)) (node (lf 33538930286629) (lf 128658162139236) (lf 33538930286629) (lf 33538930286629)) (lf 5436448837) (lf 1071986469458493610)) (node (node (lf 12819095707) (lf 3408255) (lf 12819095707) (lf 12819095707)) (lf 106115288604825) (lf 51132995624981) (lf 9372026984762097385646)) (node (node (lf 127005875314855) (lf 12080783412) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705567) (lf 52232909938767) (lf 2072701)))) (node (node (node (node (lf 1204357) (lf 140204310257855) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678582280) (lf 100065759117336) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551833759) (lf 14832771233)) (node (node (lf 5570207763) (lf 3162411) (lf 5570207763) (lf 5570207763)) (node (lf 4228243499) (lf 1572948) (lf 4228243499) (lf 4228243499)) (lf 44535120453701) (lf 66527500738633)) (node (node (lf 102815008792731) (lf 3309923) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835947558) (lf 7449747535) (lf 132507057873101)) (node (node (lf 6644097059) (lf 704517) (lf 6644097059) (lf 6644097059)) (lf 103916399583387) (lf 8120885273) (lf 8892402629997261095088))) (node (node (node (lf 1351813) (lf 1974465) (lf 1351813) (lf 1351813)) (node (lf 6789194545579406164104) (lf 12886278184) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12953526433) (lf 55531981545509)) (node (node (lf 46732801187861) (lf 3359031) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 136352864600136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044945627757707400) (lf 132506789388457)) (node (node (lf 4093878293) (lf 3375473) (lf 4093878293) (lf 4093878293)) (lf 31339772813353) (lf 8781650092566125297862) (lf 62129856929895)) (node (node (lf 125905424130211) (lf 10201653272) (lf 125905424130211) (lf 125905424130211)) (lf 11658900734477227884572) (lf 121510733439179) (lf 16980549813))) (node (node (node (lf 368669) (lf 3244301) (lf 368669) (lf 368669)) (node (lf 129204361715875) (lf 12080300084) (lf 129204361715875) (lf 129204361715875)) (lf 55530505150531) (lf 1099008066820014244)) (node (node (lf 87421443301523) (lf 3547567) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855301943827363070096) (lf 16107044950) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129207314784459) (lf 61030076801067)) (node (node (lf 6375612447) (lf 3539321) (lf 6375612447) (lf 6375612447)) (lf 106115288719529) (lf 5704933443) (lf 140203907735727)) (node (node (lf 56628540153895) (lf 15435874311) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971869) (lf 68725718556749) (lf 136905641238713))) (node (node (node (lf 1433759) (lf 3211543) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 131953610063926) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 1108013067185733798)) (node (node (lf 6789122479188201341064) (lf 3424597) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608782356) (lf 139653278580836) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315497029) (lf 62129722712165)) (node (node (lf 14966841503) (lf 3539327) (lf 14966841503) (lf 14966841503)) (lf 9150449853405433594024) (lf 5704818709) (lf 62129856946225)) (node (node (lf 127005875364007) (lf 1572881) (lf 127005875364007) (lf 127005875364007)) (lf 11732696719070832541726) (lf 69825364451359) (lf 1711436586065559612)))) (node (node (node (node (lf 1335431) (lf 2089209) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 10201235480) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588751483038) (lf 7181475939)) (node (node (lf 10134659219) (lf 3326251) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 15436611686) (lf 7449600047) (lf 7449600047)) (lf 5436416069) (lf 62129453998121)) (node (node (lf 120409073885339) (lf 3457381) (lf 120409073885339) (lf 120409073885339)) (lf 135802505339063) (lf 7449731143) (lf 130307900350637)) (node (node (lf 11476983971) (lf 15435874309) (lf 11476983971) (lf 11476983971)) (lf 855787295844155546) (lf 1549304248150851608) (lf 811091))) (node (node (node (lf 319495) (lf 3195139) (lf 319495) (lf 319495)) (node (lf 8560118009301034123400) (lf 125355600674856) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 13134568226422339960868)) (node (node (lf 99516339626131) (lf 3178809) (lf 99516339626131) (lf 99516339626131)) (node (lf 11215841098488869093392) (lf 14630469716) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 50033081294923) (lf 136905372803273)) (node (node (lf 10805813403) (lf 3482023) (lf 10805813403) (lf 10805813403)) (lf 66524279136297) (lf 12396576851988690042896) (lf 62129856897071)) (node (node (lf 125905692598437) (lf 12214919222) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472891) (lf 122610245066907) (lf 16712130791))) (node (node (node (lf 1417373) (lf 3162383) (lf 1417373) (lf 1417373)) (node (lf 1053937981860438178) (lf 131953475846196) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042086981) (lf 13208364209916567371814)) (node (node (lf 711652314142883974) (lf 3162439) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187603) (lf 125358956118106) (lf 3557187603) (lf 3557187603)) (lf 129207314768067) (lf 109412288176133265261412394)) (node (node (lf 4228112407) (lf 3391869) (lf 4228112407) (lf 4228112407)) (lf 136901614297257) (lf 5839151123) (lf 140203773485263)) (node (node (lf 88858040197222780681601030) (lf 16107233392) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9298023808194401632412) (lf 16980353243) (lf 8389615723))) (node (node (node (lf 139273) (lf 3277083) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 12886425658) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 66527500755045)) (node (node (lf 828750302635278472) (lf 3293529) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103916265447573) (lf 138553901154406) (lf 103916265447573) (lf 103916265447573)) (lf 14832738507) (lf 59930565189677)) (node (node (lf 106113677910169) (lf 12080021509) (lf 106113677910169) (lf 106113677910169)) (lf 34638710399019) (lf 6376054855) (lf 13577312605488510992432)) (node (node (lf 8486322024707362447494) (lf 1187924) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691405471) (lf 14967070927) (lf 69826438225983)))) (node (node (node (node (lf 1597603) (lf 2089153) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 128653061865496) (lf 128104447402121) (lf 128104447402121)) (lf 12953575613) (lf 6913024067)) (node (node (lf 14161207443) (lf 3244337) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 16913006716) (lf 12819243183) (lf 12819243183)) (lf 128106595147973) (lf 128108608659625)) (node (node (lf 120409073868947) (lf 3424615) (lf 120409073868947) (lf 120409073868947)) (lf 135802505322647) (lf 14966989007) (lf 132507057823917)) (node (node (lf 55528894275619) (lf 16107044869) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504365) (lf 51133398278171) (lf 2023669))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 10994520702001000833058) (lf 136350717116456) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644359235) (lf 134705812644037)) (node (node (lf 810733704834072708) (lf 3440955) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030849709) (lf 16107044948) (lf 132503030849709) (lf 132503030849709)) (lf 58829979607107) (lf 9150666052579048063176)) (node (node (lf 10805813397) (lf 3473779) (lf 10805813397) (lf 10805813397)) (lf 66524279119897) (lf 16174948559) (lf 69826438324303)) (node (node (lf 8412490009117514285188) (lf 1572999) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021037) (lf 999920078253867162) (lf 16577781943))) (node (node (node (lf 647175) (lf 3293455) (lf 647175) (lf 647175)) (node (lf 3288703019) (lf 102266795671606) (lf 3288703019) (lf 3288703019)) (lf 125907571876035) (lf 135805726957799)) (node (node (lf 1253401) (lf 3195211) (lf 1253401) (lf 1253401)) (node (lf 3959840787) (lf 136354072559706) (lf 3959840787) (lf 3959840787)) (lf 5436448843) (lf 130307900137643)) (node (node (lf 10805829787) (lf 3506557) (lf 10805829787) (lf 10805829787)) (lf 136902151184565) (lf 14698569875) (lf 9372026984762366017742)) (node (node (lf 100616656707747) (lf 16912539772) (lf 100616656707747) (lf 100616656707747)) (lf 34638576148527) (lf 16980353229) (lf 8523833435))) (node (node (node (lf 1187977) (lf 3227941) (lf 1187977) (lf 1187977)) (node (lf 15906349229) (lf 125356808634426) (lf 15906349229) (lf 15906349229)) (lf 127007083520195) (lf 62129454243913)) (node (node (lf 32437673615379) (lf 3277149) (lf 32437673615379) (lf 32437673615379)) (node (lf 1098981675520925860) (lf 138554169589866) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14832738501) (lf 62129722662989)) (node (node (lf 10805813401) (lf 12482723845) (lf 10805813401) (lf 10805813401)) (lf 34638576115755) (lf 47834326425623) (lf 16175194345)) (node (node (lf 31338833174565) (lf 15704342545) (lf 31338833174565) (lf 31338833174565)) (lf 140200686117047) (lf 140202699612367) (lf 1720444884026638398))))) (node (node (node (node (node (lf 286739) (lf 17114718399) (lf 286739) (lf 286739)) (node (lf 57728186064937) (lf 17046683665) (lf 57728186064937) (lf 57728186064937)) (lf 140200551866543) (lf 1827025)) (node (node (lf 1543675923) (lf 3424553) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 138550948364346) (lf 4228259887) (lf 4228259887)) (lf 1035941177416278150) (lf 66528037642341)) (node (node (lf 10404368998033204142098) (lf 3514795) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638441930791) (lf 138555109113976) (lf 34638441930791) (lf 34638441930791)) (lf 5436465227) (lf 68726792429613)) (node (node (lf 2885984291) (lf 13422862408) (lf 2885984291) (lf 2885984291)) (lf 94905178124557991190806554) (lf 5839167513) (lf 16175145169))) (node (node (node (lf 565253) (lf 2040049) (lf 565253) (lf 565253)) (node (lf 128104447385737) (lf 98967321215016) (lf 128104447385737) (lf 128104447385737)) (lf 12953559225) (lf 1876069)) (node (node (lf 29139004465171) (lf 3424565) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226791) (lf 126457259802696) (lf 12819226791) (lf 12819226791)) (lf 1044949476249747652) (lf 128108608430249)) (node (node (lf 4093878299) (lf 3457387) (lf 4093878299) (lf 4093878299)) (lf 1107986675685179542) (lf 14966972615) (lf 9298240007368015970476)) (node (node (lf 88255274378863047984037892) (lf 16912523388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570810925) (lf 122610379350227) (lf 16712114405))) (node (node (node (lf 6198790635083801870468) (lf 3178761) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204227498147) (lf 12886376500) (lf 129204227498147) (lf 129204227498147)) (lf 14161633475) (lf 1099008067021611172)) (node (node (lf 47832446984211) (lf 3277119) (lf 47832446984211) (lf 47832446984211)) (node (lf 8855234388183685070992) (lf 15301640278) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206509478091) (lf 9150666052578913616040)) (node (node (lf 8117414157133615939732) (lf 3424633) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974313) (lf 1728595) (lf 132507192090831)) (node (node (lf 56627600613411) (lf 704519) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472877) (lf 68725718605909) (lf 16712130745))) (node (node (node (lf 1302663) (lf 3522835) (lf 1302663) (lf 1302663)) (node (lf 4094009381) (lf 125356540198966) (lf 4094009381) (lf 4094009381)) (lf 1026930679425286276) (lf 1108016365787996358)) (node (node (lf 101715631349911) (lf 3211601) (lf 101715631349911) (lf 101715631349911)) (node (lf 33538930286613) (lf 131956697071716) (lf 33538930286613) (lf 33538930286613)) (lf 6241787981) (lf 129758144315562)) (node (node (lf 14966579355) (lf 3441023) (lf 14966579355) (lf 14966579355)) (lf 136902151184553) (lf 46734814781461) (lf 1974385)) (node (node (lf 100617059360931) (lf 12214255633) (lf 100617059360931) (lf 100617059360931)) (lf 69823216672815) (lf 69825364451415) (lf 68726792364093)))) (node (node (node (node (lf 1335429) (lf 140203773386943) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678565896) (lf 102264782405656) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7084410014100092207262) (lf 1712289)) (node (node (lf 1812127763) (lf 3195179) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 1572950) (lf 7449468971) (lf 7449468971)) (lf 4899528773) (lf 66527500738601)) (node (node (lf 120407194837147) (lf 3375461) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579666835947542) (lf 5302214727) (lf 132507057873069)) (node (node (lf 6644129827) (lf 1089622) (lf 6644129827) (lf 6644129827)) (lf 105015911211163) (lf 8120868937) (lf 1007715))) (node (node (node (lf 1613957) (lf 1144052860462170304) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123428) (lf 109962437656616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12953460897) (lf 13134568226422340206660)) (node (node (lf 83418980732527781374738436) (lf 3408183) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 138551887888456) (lf 1450033) (lf 1450033)) (lf 1044949476249747592) (lf 136904835899593)) (node (node (lf 6241361941) (lf 3408241) (lf 6241361941) (lf 6241361941)) (lf 31339772813337) (lf 1712209) (lf 69826572574827)) (node (node (lf 125905692565667) (lf 11275395112) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187765) (lf 121510733439131) (lf 16443547829))) (node (node (node (lf 630813) (lf 3260685) (lf 630813) (lf 630813)) (node (lf 129205167055019) (lf 125356405981236) (lf 129205167055019) (lf 129205167055019)) (lf 55531042021443) (lf 1892455)) (node (node (lf 100615582834835) (lf 3178821) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691421747) (lf 16643981398) (lf 3691421747) (lf 3691421747)) (lf 120410416439491) (lf 109412288176133265261609034)) (node (node (lf 2080595991) (lf 3187075) (lf 2080595991) (lf 2080595991)) (lf 106115288719513) (lf 5704933395) (lf 140203773485287)) (node (node (lf 56628003266595) (lf 15436144742) (lf 56628003266595) (lf 56628003266595)) (lf 7084401006900703232156) (lf 68725718556701) (lf 16712016057))) (node (node (node (lf 1695903) (lf 3277079) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 136351656640566) (lf 11611234469) (lf 11611234469)) (lf 56630151028807) (lf 1108016365720617126)) (node (node (lf 720660063086346376) (lf 3359063) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11363446580124630417428) (lf 128658296356966) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315628109) (lf 68727060930667)) (node (node (lf 8191210140627843104918) (lf 57349) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405433495704) (lf 12544200348022960848916) (lf 62129722695761)) (node (node (lf 6715398561535624495238) (lf 1573009) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11732696719070832476190) (lf 69825364418639) (lf 16980484317)))) (node (node (node (node (lf 1597575) (lf 17114800321) (lf 1597575) (lf 1597575)) (node (lf 97318121824393) (lf 10201251864) (lf 97318121824393) (lf 97318121824393)) (lf 9371810785588483047582) (lf 6778806339)) (node (node (lf 10403094675) (lf 3457327) (lf 10403094675) (lf 10403094675)) (node (lf 91277957943850287122169894) (lf 15705047146) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 44535120437257) (lf 132506789404901)) (node (node (lf 102815008776339) (lf 3539301) (lf 102815008776339) (lf 102815008776339)) (lf 135802102669479) (lf 7449862223) (lf 139104127639757)) (node (node (lf 93469629776035) (lf 15436128358) (lf 93469629776035) (lf 93469629776035)) (lf 103366643761306) (lf 1794139) (lf 811059))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 8560118009301034107016) (lf 126455112319016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644342851) (lf 134706081112293)) (node (node (lf 99516339658901) (lf 3227961) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124826914660876304) (lf 15301640276) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 50032947060803) (lf 136905372803241)) (node (node (lf 10537361557) (lf 3359091) (lf 10537361557) (lf 10537361557)) (lf 66524279136281) (lf 114912858317001) (lf 69826572574799)) (node (node (lf 125906229469349) (lf 12482723847) (lf 125906229469349) (lf 125906229469349)) (lf 103916399665325) (lf 122610245001371) (lf 16712130743))) (node (node (node (lf 1679517) (lf 3211535) (lf 1679517) (lf 1679517)) (node (lf 1053944578930204834) (lf 136351522422836) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 97926090784102505085681668) (lf 13208337187768711561254)) (node (node (lf 819738705199775878) (lf 3211591) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3959873587) (lf 126458467762266) (lf 3959873587) (lf 3959873587)) (lf 981897982156300482) (lf 109412288176132714901618730)) (node (node (lf 6375596055) (lf 3416479) (lf 6375596055) (lf 6375596055)) (lf 136901614297241) (lf 6107586627) (lf 140203773485231)) (node (node (lf 88859811084653856798556166) (lf 16643981319) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298010295745849426076) (lf 14832853149) (lf 8389615707))) (node (node (node (lf 270353) (lf 3490077) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 109963645616186) (lf 12685025453) (lf 12685025453)) (lf 98530627489893313900199942) (lf 57731273498697)) (node (node (lf 828750302635262088) (lf 3359067) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 103915996881045) (lf 139653412798566) (lf 103915996881045) (lf 103915996881045)) (lf 15906480331) (lf 68726792478797)) (node (node (lf 10805829785) (lf 12080685108) (lf 10805829785) (lf 10805829785)) (lf 34638710399003) (lf 5839052823) (lf 13577312605488510795824)) (node (node (lf 8486322024707295297670) (lf 704529) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200686117051) (lf 17114587355) (lf 1720444884832075870)))) (node (node (node (node (lf 873787397950718084) (lf 2072825) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318121808009) (lf 131951596797976) (lf 97318121808009) (lf 97318121808009)) (lf 106115691389105) (lf 6913024035)) (node (node (lf 14161240211) (lf 3309873) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 17047224446) (lf 16040468655) (lf 16040468655)) (lf 110514274869385) (lf 132506789404873)) (node (node (lf 837756402579759250) (lf 3457383) (lf 837756402579759250) (lf 837756402579759250)) (lf 135801968320663) (lf 16040730831) (lf 139104127590605)) (node (node (lf 29140078370853) (lf 16107217008) (lf 29140078370853) (lf 29140078370853)) (lf 33539064504349) (lf 104576584825608357357961290) (lf 2007251))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 10994736874783114616866) (lf 138549740404776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644392003) (lf 128108474179749)) (node (node (lf 810733705035423876) (lf 3522875) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 106114751783081) (lf 16643981396) (lf 106114751783081) (lf 106114751783081)) (lf 12175256455500821782594) (lf 9150666052579048063144)) (node (node (lf 12684894365) (lf 3539315) (lf 12684894365) (lf 12684894365)) (lf 66524279021593) (lf 14027432137) (lf 69826438324271)) (node (node (lf 8412526037914533249156) (lf 13422362631) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021021) (lf 999920078253801626) (lf 1144050661371723958))) (node (node (node (lf 385055) (lf 3326223) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 12886392886) (lf 3020251173) (lf 3020251173)) (lf 125907840311491) (lf 131407277777063)) (node (node (lf 1677893641) (lf 3244363) (lf 1677893641) (lf 1677893641)) (node (lf 1482805) (lf 138553095848026) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 131407411765419)) (node (node (lf 10805829783) (lf 3539325) (lf 10805829783) (lf 10805829783)) (lf 101716973658265) (lf 119860928987282) (lf 9372026984762366017710)) (node (node (lf 127004935774371) (lf 17046683655) (lf 127004935774371) (lf 127004935774371)) (lf 34638576148511) (lf 16980353181) (lf 8523833403))) (node (node (node (lf 1319057) (lf 3309861) (lf 1319057) (lf 1319057)) (node (lf 8707709976289488486564) (lf 126456320278586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486189767) (lf 62129454243881)) (node (node (lf 50029859659795) (lf 3342685) (lf 50029859659795) (lf 50029859659795)) (node (lf 1098981675520925844) (lf 139653681234026) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 15906480325) (lf 62129722662957)) (node (node (lf 12953329821) (lf 12483338298) (lf 12953329821) (lf 12953329821)) (lf 34638576115739) (lf 52232641372183) (lf 132507192074449)) (node (node (lf 31339370061863) (lf 16107044881) (lf 31339370061863) (lf 31339370061863)) (lf 140200686117039) (lf 140202699612319) (lf 14093884496544365527102))))) (node (node (node (node (node (lf 548883) (lf 17114587327) (lf 548883) (lf 548883)) (node (lf 89464347826477860678582308) (lf 92369177608216) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866527) (lf 1826977)) (node (node (lf 1812111379) (lf 3457321) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 139650460008506) (lf 7449485359) (lf 7449485359)) (lf 1035941177349128326) (lf 62129454227529)) (node (node (lf 10404369013426501156891) (lf 3162467) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 34638441930775) (lf 139654620758136) (lf 34638441930775) (lf 34638441930775)) (lf 5436465223) (lf 110016382146554406048989228)) (node (node (lf 6644080675) (lf 688133) (lf 6644080675) (lf 6644080675)) (lf 105016045559979) (lf 8120885321) (lf 16175145137))) (node (node (node (lf 1122437) (lf 16712081601) (lf 1122437) (lf 1122437)) (node (lf 128105521225897) (lf 100066832859176) (lf 128105521225897) (lf 128105521225897)) (lf 12953559217) (lf 57731139264549)) (node (node (lf 46732801122323) (lf 3473717) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 128656283091016) (lf 16040452263) (lf 16040452263)) (lf 936859236700815496) (lf 136905372803301)) (node (node (lf 6241361947) (lf 3342701) (lf 6241361947) (lf 6241361947)) (lf 1107989974220062870) (lf 16040714439) (lf 9298240007367613317292)) (node (node (lf 95119098552483) (lf 17046683653) (lf 95119098552483) (lf 95119098552483)) (lf 68723570810909) (lf 122610379350219) (lf 16712114357))) (node (node (node (lf 7379382255801213173892) (lf 3178765) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167038635) (lf 109963242962996) (lf 129205167038635) (lf 129205167038635)) (lf 945866985711370435) (lf 1062977070777794724)) (node (node (lf 47832447049751) (lf 3309887) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855301943827497320592) (lf 15435874390) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410282221763) (lf 1925227)) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (lf 101717107974297) (lf 5839167571) (lf 132507192090799)) (node (node (lf 30239724216359) (lf 1106006) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472861) (lf 68725718605901) (lf 136905775456441))) (node (node (node (lf 1433735) (lf 3195157) (lf 1433735) (lf 1433735)) (node (lf 7315234853) (lf 126456051843126) (lf 7315234853) (lf 7315234853)) (lf 1026932878448541828) (lf 1108016365787996326)) (node (node (lf 88520954912905) (lf 3342673) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339638464533) (lf 136354743648356) (lf 31339638464533) (lf 31339638464533)) (lf 7315529805) (lf 130857655943338)) (node (node (lf 12819095703) (lf 3473791) (lf 12819095703) (lf 12819095703)) (lf 136902151184537) (lf 6241820741) (lf 62129856946281)) (node (node (lf 127005338427555) (lf 12215001142) (lf 127005338427555) (lf 127005338427555)) (lf 69823216672799) (lf 52232909938719) (lf 1711436586065690716)))) (node (node (node (node (lf 1597573) (lf 1148553160883421374) (lf 1597573) (lf 1597573)) (node (lf 97318121824421) (lf 12886147096) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751548590) (lf 122060556337312)) (node (node (lf 5570256915) (lf 3244331) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 14631305306) (lf 4228243495) (lf 4228243495)) (lf 5436416071) (lf 66528037642313)) (node (node (lf 102814874558611) (lf 3391845) (lf 102814874558611) (lf 102814874558611)) (lf 11437233557518980268054) (lf 7449731147) (lf 139104127639781)) (node (node (lf 11208532131) (lf 15301640197) (lf 11208532131) (lf 11208532131)) (lf 104466222637226) (lf 8120868889) (lf 1007699))) (node (node (node (lf 73735) (lf 3162371) (lf 73735) (lf 73735)) (node (lf 8560081976655523119240) (lf 11274977320) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7121298999747529801888) (lf 13134568226422340206628)) (node (node (lf 86321931657363) (lf 3424567) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695688745) (lf 139651399532616) (lf 62125695688745) (lf 62125695688745)) (lf 1044949476249731208) (lf 136904835899561)) (node (node (lf 6241624093) (lf 3441009) (lf 6241624093) (lf 6241624093)) (lf 66524279136309) (lf 62127843434569) (lf 69826572574823)) (node (node (lf 125906229436579) (lf 12080701492) (lf 125906229436579) (lf 125906229436579)) (lf 106115557187757) (lf 121510733373595) (lf 1135043461982748852))) (node (node (node (lf 630829) (lf 3293453) (lf 630829) (lf 630829)) (node (lf 129205167022243) (lf 126455917625396) (lf 129205167022243) (lf 129205167022243)) (lf 55530505183301) (lf 56631493189671)) (node (node (lf 100615985504407) (lf 3195205) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959857203) (lf 16912449622) (lf 3959857203) (lf 3959857203)) (lf 129206509461699) (lf 109412288176133265261609002)) (node (node (lf 4228112411) (lf 3219847) (lf 4228112411) (lf 4228112411)) (lf 136902151184567) (lf 6107619411) (lf 131407411994831)) (node (node (lf 56628540137507) (lf 15704342535) (lf 56628540137507) (lf 56628540137507)) (lf 9298023808194401697964) (lf 12839352759550854397980) (lf 1121531563521933496))) (node (node (node (lf 1695919) (lf 3162395) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 138550679928886) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 1908841)) (node (node (lf 828750302635278484) (lf 3424599) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11363464594523139899412) (lf 131956831289446) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432139) (lf 62129722712141)) (node (node (lf 1297054836638056464) (lf 10201636888) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 9150449853405299277976) (lf 6376054867) (lf 62129722499121)) (node (node (lf 8486285992611741450374) (lf 13422362641) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691405495) (lf 69825364418591) (lf 1139544861982818492)))) (node (node (node (node (lf 1335443) (lf 2089201) (lf 1335443) (lf 1335443)) (node (lf 128104984289447) (lf 125354526933016) (lf 128104984289447) (lf 128104984289447)) (lf 9371806279240076607646) (lf 6778806307)) (node (node (lf 14161191059) (lf 3178801) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 16107700336) (lf 11879702699) (lf 11879702699)) (lf 5436416009) (lf 136904835916005)) (node (node (lf 120407194820755) (lf 3359079) (lf 120407194820755) (lf 120407194820755)) (lf 135802102669463) (lf 100949364644900102929465414) (lf 139104127639725)) (node (node (lf 1351717) (lf 15704342533) (lf 1351717) (lf 1351717)) (lf 104466155389082) (lf 52233044189259) (lf 679987))) (node (node (node (lf 1122439) (lf 3227907) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 128654135607336) (lf 1400875) (lf 1400875)) (lf 5033746499) (lf 130307766132933)) (node (node (lf 702645114753925252) (lf 3359035) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 97318524526761) (lf 15435874388) (lf 97318524526761) (lf 97318524526761)) (lf 50033081278531) (lf 132506789159081)) (node (node (lf 12684861595) (lf 3391859) (lf 12684861595) (lf 12684861595)) (lf 31339638497305) (lf 14027448525) (lf 69826572574767)) (node (node (lf 125906229502117) (lf 12483354682) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665309) (lf 120410684874907) (lf 17114783975))) (node (node (node (lf 1679533) (lf 3244303) (lf 1679533) (lf 1679533)) (node (lf 1053944579064422562) (lf 138550545711156) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97926681079912863791333380) (lf 13208364209916567142438)) (node (node (lf 819742003801809030) (lf 3227975) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3691405347) (lf 128657491050586) (lf 3691405347) (lf 3691405347)) (lf 1053955576194228418) (lf 131407546245323)) (node (node (lf 6375858207) (lf 3441021) (lf 6375858207) (lf 6375858207)) (lf 106115288703145) (lf 6107586579) (lf 140203773452495)) (node (node (lf 88859811120685952352403462) (lf 16644104312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9298023808193998979228) (lf 139103053766861) (lf 8389615675))) (node (node (node (lf 401425) (lf 3408159) (lf 401425) (lf 401425)) (node (lf 12684992677) (lf 12482936890) (lf 12684992677) (lf 12684992677)) (lf 98531217785703672605851654) (lf 57731273498665)) (node (node (lf 1269787) (lf 3391835) (lf 1269787) (lf 1269787)) (node (lf 134702322458773) (lf 131957099724906) (lf 134702322458773) (lf 134702322458773)) (lf 14027432133) (lf 68726792478765)) (node (node (lf 12953329823) (lf 12214255621) (lf 12953329823) (lf 12953329823)) (lf 33539064487979) (lf 52232641470535) (lf 13577312605488242360368)) (node (node (lf 1384489) (lf 1187926) (lf 1384489) (lf 1384489)) (lf 106115691372719) (lf 14967070879) (lf 1720444884832075838)))) (node (node (node (node (lf 73733) (lf 16980582593) (lf 73733) (lf 73733)) (node (lf 128104984289445) (lf 136349643374616) (lf 128104984289445) (lf 128104984289445)) (lf 12953575609) (lf 7181459523)) (node (node (lf 945840594210685075) (lf 3326257) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11745452199) (lf 13422461000) (lf 11745452199) (lf 11745452199)) (lf 128107132035271) (lf 132506789404841)) (node (node (lf 1286173) (lf 3359083) (lf 1286173) (lf 1286173)) (lf 855785096552431766) (lf 13893198023) (lf 139104127590573)) (node (node (lf 55528357437477) (lf 16643981317) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860085) (lf 104576584825608357357961242) (lf 2023635))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736881380184383522) (lf 139649252048936) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 13356277955) (lf 134706081079493)) (node (node (lf 1237015) (lf 3178813) (lf 1237015) (lf 1237015)) (node (lf 132504104607919) (lf 16912449620) (lf 132504104607919) (lf 132504104607919)) (lf 12175328513094859710530) (lf 8855486620552901755048)) (node (node (lf 12684861589) (lf 3252619) (lf 12684861589) (lf 12684861589)) (lf 11511025036863824265240) (lf 132505178579145) (lf 69826438291535)) (node (node (lf 8412526040113556504708) (lf 13422878792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557138605) (lf 990912328639266970) (lf 2039929))) (node (node (node (lf 647199) (lf 3358995) (lf 647199) (lf 647199)) (node (lf 4094009387) (lf 109963377180726) (lf 4094009387) (lf 4094009387)) (lf 125907840344261) (lf 135805324288167)) (node (node (lf 88520954929301) (lf 3342667) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661834789) (lf 139652607492186) (lf 33538661834789) (lf 33538661834789)) (lf 6241755211) (lf 130857723322570)) (node (node (lf 12819112095) (lf 3359103) (lf 12819112095) (lf 12819112095)) (lf 136901614280873) (lf 6241820755) (lf 8855513644349823500462)) (node (node (lf 100617059377319) (lf 17046757502) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705591) (lf 1135028616763637916) (lf 8255266875))) (node (node (node (lf 1450129) (lf 3211559) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 128655343566906) (lf 1433647) (lf 1433647)) (lf 127007486173379) (lf 66527500755017)) (node (node (lf 50031738740763) (lf 3211615) (lf 50031738740763) (lf 50031738740763)) (node (lf 1098979476296204436) (lf 136355548954736) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15906611405) (lf 68727060930637)) (node (node (lf 12953329817) (lf 1572869) (lf 12953329817) (lf 12953329817)) (lf 94905178124558541550665770) (lf 12617996332616565440534) (lf 132507192074417)) (node (node (lf 31339370061861) (lf 16643981329) (lf 31339370061861) (lf 31339370061861)) (lf 105015911309487) (lf 1144036915530023070) (lf 17114783967))))))
set_option maxRecDepth 524288 in
private def p2475526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18443978abd1562161c2c58823153e284c55f80430fa21be448b8bbf08d615cc3fa896512ce251c4998911126218b43b884490a5a129a48bc919122e25544b0890f125618bc3b98197055a08aa642cc85190f20a455e4c239846245a642c34b0642076c0ef8bbb138627cc4c48ab10b0e162c54f8a13019a010c632817f003a03d403884790a7212b410b842f19070eb41d880ba9903153c5594c7f86962e4e1d68b9298fb043c1c84c7b8ee61fa463cc95312591c8e1cb838f026e2d0238dc329065e29241d6842e8e331c6c38c47218e42015c391409d813a1e8263bc7d316c1234e4a688d298eb18bc319861508a931ce308872f0ca531c60f1832098df0b541ef838098db2cb452e4c6b83d20c9a208c47d0cd5103e208806b081d2ee63dd8bb8989b0f9c2f787f8984f309c5964bfb8f762fea3c8c7910f2a31343fb45dd969e0ba22edc5db0bba0162634c05500ae0f325bec6730f822df432a4c6785fe0bec09f80b698cb0fe4067832296cb2d940168648926f24dc3cc48bf807622fa631c2cf059a296a630c5bb0b7a111426b4c5f8c22184c5764853929a214a616c44109ad2f6e3288bdb0c5927de61689f690db018c0648859125221b262ec2cf05d1316e201832698b303cc07a809301b1315e3e986f10fcd31563e887e691d7251c4754c53928e2442626cc4d12cd31463e886f9177e30a43f34c4f8c321ce460748b1919622c2626cb4d0ca1312e3ec87f698931eb43d04c478c221be44184c4581320e42621cb850fe9310660387f4987f1ca43fb4c3d8d2e199a61dcb850f8130e64b38777186f24cc4984c358dd630ca2aec01700361572619c6130c5d2c9e1868b270615215e42b806298631f4c37687e697f3006408d8bf8985f206c1eb4c2d8b0627ca615c7d7073e1faa4a2cb170df22512614cb6b12a1309e3b88c2592be308e4b0892a98431d8c36f4c1f97ba1faa60ecbdd0fe9306e4a287c098331cac60bc6190ca130560d08b6883f307e43b94c038fb2300a609c6970ec5304623a8b7196e2018a607c1cb0ca520ee0e587990ca620ec49b4c0d8616302e4b28c09928e22ba603c9651237251c48d4c05869a03ca601c72d0fe930065e1862e908f014425e8843108d2ffe5a8862e97fb07a43364bfb83d219aa5fcc4d70b812fde39c8650963f2c7c4884bf588de19525f9c7390ca52fc63e986f10fd1224e30986eb0d0a18b2419c94f1065215642a80629073224c25e883911bd2c864238050928b2c844a2483188a218b2417c831105d236605482ea8e2f1c5c25e4843929a23621e8c44109e2119a1e7c3d100a60f3a1e3c7d10fd62544421895f16590f161e383c497df13e427b864297db13ec2304beb89f6119a2ebc5d90bad2fa61b1817f01e52f9e23e866497cb268c411897e97c7262c5f0c583130d2f7e3f38bdd97062542477c94711dd23b64b088ec97b72dac4864bd993262de44c74bd780c60fa4462c859125223125eac46f0ca12f4e3d681b50d561c24322450b8a12142a5e8c3ad05f52f3e481885d80c620e442e4bcd873e0e025e5cbc30fe92f2639f87f4978f0b341764bc586921f3a444c11b072d1c6638c8058908321044444885928e22125e1cb8312192de6012802316f12f0658f88a4977f1cbc3088650977b184439786710ca52eee1f783229773078c3334bb7933e2ed6414897e917f0a94038450b8a161fd21d5c8bf07552ece4aa88a2976325544874baf96361cbc5c34bad8e5e1fda5d5c7390cb120f641e894490df25344374ba98d722e225d3c7f90a2a1fda438c94f10e12e961d9839097472e143fc4ba18e6a1fd25cfc84312be1fe25cec7ad036a1ac4322488792922d34329483f907e221a5cdc71f00b12e663f58b979286254e4aa8952972b2ccc450483b907624625bbcb77110d2e4e0da87ad05f52e4626985c0971f210445443c5878a01625c6c94312aa228c1764b8b9076243c31848e992aa23a25c4c7a706be1f3a5c3c7f7170b25045c1c96112bd2e0622d801c96ff1be44c74b7d96d625025bdc945128e24ba5bcc6110c612dde4998948910324fc4404b7586fe22de42188b696e7008c01082ec96e3215c46bc93f11ad2d3e5a788a296df1ed41a4832496db0b3c1cf82e896d7258448b4b698c2218ba5b3c28104752d96324864509fa11825acc52716b12d8e12786e696c3184c37586ce96bf0774351866a96bb1e9c5adc7b30f41247e4b0891e96b30aa40384b578c261b525aac249072d2d4e27a85be96a3243c5a7c95512852c9e06380c5164d2d36499891c9697046c2dd4b4987e60e42489c83f12252d1e060830c968b1edc3d04835906a029c41980089687192c32186af0371175e2eb80588e2b0ef438a4b418dc21b9c13d84f500b12cfe152819490ab215459ec051109320d44244b3b8e56194a417c82f00112ce626986e4966f0024028882f129a211a59ac30b12822cce4b088aa96631a14317471791b2253447147158e2e1c5402c4b2f875a0e42596c3df0fed2cae3ce8479165313342234b27839e0744592c00900c620cc4a78854964721540314b218fce2c7e41e8956963b110436f4b1b8cf21f0258cc1e30cd52c5e34287c0962b293c33c8a52961f2c345878a5c96272adc33c8aba961f2c3c19981b514552c4652f858714c52c3e19482fb161b2974585c32f1489) (ReplayFast.packedGroup 6 0x35606a8a9f08222adc0ae87b3193e2af20aec0d5153e05741088719157908460ae80d5153e084455a83650cde3242108c68b0d0e0842208c15d0cf619fc108cabb104e2af2087c9331249035606a83b113e626241d7805902ba20540878c890732109421383b3157e20a448b8a61157a10a438d8211156a117c1d68a49059a19bc40d853d1582104446588a9191e198c25244118fa225744b587eb0fea170c161c5e10c1d084655e868518fd03564158c8910522af40ae8abb0d0a2ad4087866f138627cc4c4881b1046035445782bd058210443cd82c312be0e3c10881ab195510465c08391071e1b643b0825303ba104236cc6d90e9e093c323807108b632624afc2c30422257a06ac91713860d8c6468c4501a9084638986d90e221d3c108839292bf0b0c4af8648970306ac1078ca10cd5229602180f48587190c32288a508be06cc02c421180e2042c02c410f82ba08441618abb021e2a7c3478c8692bf117c392410f90522af410882c3157605743428ab512be26244e1866f084e0b0415e89f3196a0e441c7879b104632cc129810f0356117c324495f84220b0c0ae8b13190d2296321864508b606ac63e801c842305744148abd04222a7c38cc68f18fd084648b8a6110522af440a815d13e6262440d8b81075a0ecc1d88429075e292438d80591056084229fc9471149084655e853f15822afc3e882cd073219bc55d86850a7a2ad422f821115721bb43f4895712a2251c4b088a512be0ba43fa81970bc2191c27f860e8423117c29e8cb10e221e6c3238667042212ba29fc66f13e6262455b8b130ce614fc55a87190f152e064148abd184a22ba087c0590e4a043c3218b810c8932d633381e1196922be41488ae996f17945594c8990522af40ae882b162524864aa8920902b205463f4c8584820aaa40ac72902ba19bc4e189f31312322415e82c1084e2054560872f0e5a2adc55c8c85157a1a3c3428a9f156a32ce659871100b232d43cf8391071e043c12786db003a328422d8446996b199c33288a3194132ce370824f194219a4332820f0f361912642c66f138627cc4c487b30cce1994451820f19422a7c3438ab50f4a321421f8648994311f423d8ca0991305743b3866f122e29844f9898919120e641d683b3076210a41d78a49157e0164166881b15821cb43e88ab90fd2255c4a388a5190e1a3c342871b05d22a7c55a81970e22117c3234cb18e221b7c2788642991320a45588abd19620d8c6444cb182ba20a455e868f153e22be48b89c3115e323240ac76502ba19bc4e189f3102a2af4589868f0f6e2a7c40786670cca078423e8071195f05941c8470d8a9e2ac2385c70b0e1a0162656c247071d214e4298062995709c41294c1788de305a654c3a70fd5329e1498291061505764148abd02ba329664f8a9e994704b41754ca180e232641c8484f80a224044274c9f8b0e2ac264ec83d0f81326e0a0860e9933045400e4c978dd2192a64ac7d319271bb43f44c85803a02741c84c8398062f746184c738fa21fa2419c833001105760ae8365157a30961b18b899426162c558484985660144424889891a324fc4684931849a0e3a48ec399071d233e4a788ce9223025409a80ba915706440df48a383260e3a40fcc250ee51bee3d38bd0842f010c079415d82ba20a4646415d922e270c10b815d0df6109c62289308df71e6c48b8a611726292416686b1138627cc4c48911157e22bc1cc83b1075e016422f8bef0c8619243748711032e2ae43e987e912ae251c45282e9065a284c02184ae82bb245c4e1815d085a109c62286fb01a9057648b8a61042e2e4c52482cd0d6202fc4e18c91157a0cbc3e08943128225544b088a311560c3c0e18233191e010c217815d01ad085e10b84271386245c62280d5085a1bee0218c9318b1085e55a821710362b0437d8ab7123a1ecc40f491d957a2ac44c48c89008605fc07a842f0126320a488c3b3115f10bc622815d01b1207e55a80bf122e29844e18989104e207c55d8abf0fa21be44888a1301aa035c00b809902ba2cbc2178a4907320ebc166832d0fd206fc4ab822d128e070c457830e9223010c11a82331712063c0df827704da0e3a37dcc7f156a2ac43978829157a208c55f86f91912245c530804302fe321438d8b16842f1a9435c86b7156e2aec37d821712222472498cc9301b11bee37d891d90362b0237dc6b9157a2ac464486b9157a1adc55d86a5156e245c53089f1130e010c0bf871b0df61f02487c1cf0c3a194a462c7310e66018c46283ec91371ce43fa46fd849e0e3a37dc72f0c2212240fb8943129232144aa89330df61bf44878931123a31cc5df81c303a211ac11581970c6211242188455094e2344296893f0eee226c1594c9382c20e42648c7a50f9d323e1cc842705d2065c1164c858c22250c4a489551266243c498891d0c5e1dcc3298197055a070c1154917990a1ed455e8ab1122e161c54f4917990a245c3da8c8d957a2ac42c58a131917010c5f44917869632143da8abd15621eec55b831d122e19bc589867f05862a7c11980431913162c5094917922e31fe4158aba922f321418e891718fe2ad25c0c1ab170131fe63f8c85063a1ed455e8ab1069626242c3858b153e284c35880cd02fe010c11980f5084e02ec09a8390922f32143dc8ac10f762adc1a587b51223)) (q (ReplayFast.packedGroup 6 0x8f2676c0ab05dd33ae1678cc305d633a6053810499cf2d344314ce5847a0e0a671c7b30cd93386529872f149d337e528872d14a5337630b86151065336e2a5854d106533660c9825090db0f8c43642918a8e2b42143c2870522081a66bc4510c6533563978a9299a72a4464786a70e5e2a5a668cae50e5a2b8a667ca95199b1cb454b4ccb8c262b22664c1c313a108063b882010ee9331e2a5861f10e933162a3887499870b3c1ce80ab05d5330600a801100751b5636784e10da932fe438888d047a0e0c65ec087020932ee34a864499732ec465ac1a10c6532ce29088ae993f327c1c04cb18e861992650c72d0565327e43b896a841b0b3c106456585da1e4c2b2863099331cbc1594c918a9615344174c8f95221a5c54945578aae00224e5c9f913962152646c555119532260e481c51649310e62187c0990f19243218279037108361cd819d05d1060e106820b0306075a63fc5570aaa03fc5924c7d90862c82638c3df061931ae30c873918cb232c4b187f498b3149c2324c518d2e1ecc3324c4787c60f8442a4b7182022cda23bc03507c21fd42898b7108ed311616788ca90db0f844364c2d934a30964658962982b185430b8b2497f328ac19c8a4497e72fcc199833914812fce512832f144d2fb63ee89c897d70b54185451b8a3614942564bdb94561a2454b4bbf849e1c8a5d5cbab144e0cf45054bab866a0ccc5034ba594d21bc45324b9385460a9c0ca4b5f83ce19b2385c70b0dbd277e03785210dce251c12849db8fae1f4c53f49d782d2035a4e9c5250901274630c8bf29393272453949cd87be29724e4c9a514b926ce4d989c795fa1bc457549c3934a29ac6018a68937f2bf45818af513771cac36649b782ca04724d9cafd13522baa4d7cc5f135b1bc431649ab921223d44d4c6130c5926364c68af70de22b924d2c3df0ff126863bd87810dbd26763eb87d1150d26660b480d2932b05a406c49918d121a44573407b80f601224c6c6ed0df22b8a4c2c9a1140201624c0ca3b15062954573896f873e1f5c37c896f17821fa24bec055023925e601e803b0cd915ee2bd830e92eb1b7c4a38726927f064449f49718d221f024b7c1a116d9258617f82fd04ee06ea4aac6a10f9d253e2698446929b1ab43e749478dbe09c4373493f84da06e249ec671177d00764ce801c9277263449d4939931224e249bc981126d24d64bc8934926726944994929934224a2485c9a9121524264cc8908920f2614483490592ea2412480c96f120123de4ca88f691eb264447a48f392e223ca464c97d1191150e3dd8c6a80e30fbc5d240378f662d7a013c027006d00ae01585428093009c0244045804e0112023c027008d007e039802f003d005600a80708027004c0384011802201c200ec9d3003924ee4e3801c9273270c00e49379376007249ac9b3003924ce4ed801c9253275c00e490b93be0072484c9d10039241e4df801c920b26bc00e49019356007247bc9cd003923d64e4801c91e726b400e48c9936e0072033c06700390196032801c807b00f400e403b8076007201bc037003901a6034801c807300e400e40519192014244fc8c9113d018e480806291c32404479484d9252213241bc929106d002649f8008916b24fc45a487b927e21ea311c94f0c45236e4a788da911b253c4464867929e219a430c94d10c1222e4a6888a90eb251c43a48cb92aa24da048c955012122f64aa88f69173255445c486592c22192428c96110a122564b088f490b7232c42d4877919622f2098c9050261216648288588a2f24cc28b429592660a523ccc93d0f3121d649c879890cb24d43cc486392761e62311c9090c452186483862290bf242c311451791c2145a14ac8950529056643b8158826321d4098409190c2024242dc86501212166431809090a3217c048406390b6018a426c85900c5014642880509097212c0284837909a0142004c83700112e063388c50918b1cbc4624b7d8c222f6a5a1c7a516852d9e33d8c4696b3156c5fc4b2d8c222df24f9c6191755257e1b48216924b1eec63848ab869a3192299c7bb18910ad633b8c1482df01dc15a407580ea05ba056c02101590ace3ee8b2c834b01dc15940c980460692018c0310191075601981d483a700cc0e941d78066075a23ac03508e911de01a847688af009422b4455804a1152020c0790a65007e00f80408df71f443fb454384da22aa243c35b0df512161ab8b92805b00b45f64483805a2faa240c03d090d119601e8480859700f424142c5807a121205cc02d08c9012601b8048810302042a14029805202e205bc029016d02ee01480ba80ff01fc16242c980fe0b220c0c07f059501f603e8180808b00dc0224047806e011a12dc25b16cd245e01e8b5881a700e406940d78072035a0f9c03b03e507b601d81ec81b300e406c4461805a118205ec02901790b1e03f82c6838300ac0e041f1807607c20fac03b03e907be01d81ee88cf00b42334463805a118a234c02d08d106fe01581be837700ac0dd41bd805606f20dcc02b037124460148910915f13c461643d1805a0f42454c05707ad03564148abd01aa0fbc1f9841f08462ac44e185870b162a7c509804318b1209e26885b8902b1344372471b8a6a129a38cc79d0b711b662458770882313443a786de86cb010c256421189a214aa0aec6af1921) (ReplayFast.packedGroup 6 0x1841578c39051233dc020820b0b8a00fc6bc41838306188e19c8acc83070f841cf87dd059e2ddc5b9820d030625944b1883d12a622e44b88c2b0fd227fc68686ff0dda25bc680418396ee0f841ef83e30fba1fd4601872f030601ce3b4807283072b34094c7350e5e08341678b7307c20f7c1cf87dd0d2225c44a1894912a620fc61587e91a1a1bfc3b5884b188e00be440802f030500c66a28d77073e1f74167887f06720cdc195899f13aa27fc50f817f02521fe44b2896311de254c45c8c2b0fd234fc1bf83810dd21bfc37c86ed046e049c59e8b2115f221ac437888b006223ec04686e10a8e15fc372852310ea0e6e21d818d10c208f4326827f0ec500c6477854f01fe040443a8031031a15fc21d882e825321fc19c89ff13aa267c0948cf5157904a61f0887f06720cdc50f89ff13aa28044cf832b06520e7c3ee82cf157a151c024896512c6259c4778953117230dc61587e91a7e10d42e685cb0dda1cd441b884f10e622442b485c505de0b3c101819903fe08f43bb83830a0e02342bf40498a8e1f7416787f518061cbc39a839b0142029c07a886d0092122421a895711de21d42bf843b025110d63ee8c2b1a7e341a1cdcc71073e1f74167839b05de06640d08d071856255c47588750ada10d43114d078b9a172c6234b978b8e1724623487f873e1f741678b7705d612d43fc896512c620f44a98971185615a455e44b590fe341c2a78769096a25944b1883d12a625c4615896f8b8a2af23b4c9ff13e225c42e28b96896b1f743fa873516da066410682cf073e0bac5b9896f18e21da44b88abd1986029c2e28c47106630ac25a8d0992a222542ce47698fba1fd439a8c71111a1cbc60183e107c60b3c1cf82eb16e6250c4a48953119630ac3f48623087634342e387690116346a683c3e1041a0b3c5b9839f0fba341c4b28963107a254c45c897118561fa44ff8abd0b9a172c3768d009a0f0f841ef83e310fe1f743fa8c031a121cbc039487f93aa160c4e0407396da066410689ff00e625c40eb89431a0e21fa684c7dd0fea1cd460183e107c62db40cc820d059e0e7c1758b7318e2341c4a18971157a330c6848cbf185635ee43b895c9a0f0b3c1cf82eb12a622e46158d0d197d2dde1cf87dd059e22845c788b7170625744a587f90fea300c61587e91a7e25c4394873515f21ba437f899f13aa27fc62381271a0d01ce039807713fe1a444b88b77041535e608080f9015935de57f8d479a8e2b2a6bac547145d35ce24d843f08c535c63ee8b2318e230e26b7c58115592f3e5e785f09a8b35146b4cd691adb207454d4d6b8886147c2324d699052351261ac1a11869359e3fa8c030e5e2bb26b2c8931ac72f0c6014d6186e61fda6afc91310c5357603c80770eed2e6e3ee83e1108b1cdc3fb471d8e3a2e6a00fc845003d33b630c88ca873b0b3c1ce8cec9ab71bac3164d599532355e5448d558b1a2a2a6a9cacf0b0e2ab26a8c4cb0101353e5678aad0b0e2c126a2cd451a95353619c8a989a972a646a4ca8d0b062a2a6a3c583157535164118d43960a35065678583157d30e639b82af187134fe1d08d3d8e021fa20fccbbd0df207e45b44c3998721fda69dc1cb17d534e630e81c50ca534de22084f108c534d64678b3d033e31d2699c28504151b260c686c89a630f8c1f0885311c6172c2e68c471a4e1c0415886931a5f01043ba4cf3834233cc66e4d098b9617346238569073534064278891073e0b3c6804cf5873e1f744508b8f170625743fa8c2b0fd21cd42e585cd0e02311a66dcb230e5a3422146c2cf12a222dc1bf828d0702255c29f8d2500c62134591889110e633d42a68cdb020a06646764d2d8f4a191432586ad08c1236619b88d897832f041754d238f6a2532680cb6d1a02348a695c005010e0e6c11e4d2983fe1dda693c2b10e021dca692c02100460bba23bc66f0cfa33e43e741298fba1fe41f189a508ee21b42bf4121846e1ca439b823d1122213c37089fa8097012c167812902420bbc691c383033208f267cc7b30f6a299a4a6c7a512990e6e167839b19f1344e68985b89a431c243214b97972e30aa68fc93f0dc934762ad87a09a372cf45908b23105e1cd425b85169a332be43098ae68ddf14c437787709a2f167c26f85a29a2b12fc2d14d1382ca16fa688c1e5064134361678d0c9a1f1ea438787ee9a1b0e746514d0b96463426446823c9a0f0e0c11b86e09a0b0e843f4826106fd31c61f183e11645305616a8c708a1f255c4a888950b3e1674080837d0a1e305443a49e393c6004400a80131209053625a859c811722e4045408d829a02340824d038c2219dc3184d01829e33da045c08701160e0c465828b0d912dd6167839f18561fa42768b7511f6049c096838105d614fc45d48fb8b9e20dc47d4cff802623ca67ec01312512dd61678b7499f72c7c3f446cb909a1b2c4348005015933e60ce82ee8d931b2411e46cb909a2c8c4348cbf015a022c04388750d960e0a67bc2cf041a0bac41b808710e6041267ac2cf12ae254429f8875116e0e041bf818d0d9608f4025819d020a33ce05382ee99d70b3c1cf8cf1174e25944b1853f12a622e4661820d18560e042e58ceb10de2c82678c2cf073e2134429887319e230ac3f485cb0b9a2c845bac20d04c22dd44504cf1859e255c4a8853f116e33ac1c04cef8d96))) (q (q (ReplayFast.packedGroup 6 0x41400388610cfa195c6b8848f0081048e29f8199031a0bbc2b1887481bb017c0308d2b020902961958121024e022c590891b0fba0b3c23b88fb0cfa1cbc69c8202807f14fc167839f05d62db40cc8197024e34944428837109e2cf4434889111ca08f402e80610e6e0abc1448cf70b8a35e40a680a50cde1ddc105803f00810296322839a805f022c0398121024602943ee895117061fd439a82cf073e255c29f8d2518a60f841f18b23005e068434486f919e618ba017c1230fba25445c187f50e5e00bc1ef843b01b902963ee895117061fd439a872f1806256461b802f066e0f841ef83e3073e11dc34486f90242029403c80770ef102964ab8c530d12068431786150f2632d429f82cf05de34944a88895116e256461b8b23014a219c46d850f1af213a468a40a598a61a240d0862f0c2a185c65a853f059e0bbc69288851646215c4678cdd110202940eb86cb009e0ac422a8779092a082223bc14d01b9048e017832907c20f7c1cf87dd059e30ac3f48d3f0dfe1be43768121176a022c09185c9172e17144278b210e6a053444887f508ee03744b28963123622e469c823d0706080e080859b105e186c43a412387be1f741cf87e90df2022c5da81210dda1bfc69f8c2b005e0f841f181230b9a341c67a8837109e21cc448820308771e941cdc8291521080e3ee87350fea259c61b89631172259448d8329059e11dc06e8d39047a0e0c08280a705de07ec0ff86570a0e1dda091c08b176a048419487dd059e23ec0968127029a11dc06e872f0fea25944b1853f123622e41778d390706048c68540dd99f203720a6c7a51569037619480dc824707fc0cc8203066e1efc3ee82cf0e6a1fd44b18967117230dc1c18777047a14bc44888e10b2503763e78829191d00be1f083e3073e1f741678121176a022c017895712a214fc45b889517062db4175820d0fea300c0cc87351646223411e83830246021c59e8cbf1066171c63f814c811720a44f5402f8fba0e7c3f486ed0dfe30ac69f83df176a04841f082cf005e311c41b884b109e1cd4434888111221fd44b2896312ce221429f88b916da0bac68081990116171400480ad0aaa12dc43a843b0c36145c0eb876d0ede03741054121905226e2017c3e107be0f8c3ee82cf1a1a049c45388a1107e22dc5c183830fea1cbc39a876b0ece048411e8891111e00bc031412183320624103407390522a5a018cd45006235dc0398121096a0e6c6bb807313fe27542f0839f0fba2b342f785ed106a25445c187f7051a2af241acd4d066e287c0bf89ff13aa267c1cf87dd059e30ac3f48d3f0b861bfc307852d157a173441b8b3d10e62c8c6b88b9b040625944b1853f11720bbc6748380896b04846bb807313fe27544cf839f0fba0b3c25a85e90bd616644ab89510a7e22dc5c18b6d041a0dfc5cd87f70332336a2ccc5eb0bd20e7c3ee82cf185634fc2cc85c70b920e0459e8877164625ac5cd44b59aee01cc4ff89d5133e12d44a88129157912d66bb807313fe27544cf839f0fba30ac3f48b750dfe173409488a1096a17bc56644b5873e1f741678ceb19ee327c5cd4129873e1f7416788b717060e045cd8ba702a233c2090cd7700e604a409089570a7e2b342f28d7700e60cdc50f812112a222dc4ac8c3712ae2a640bf87f313fe27544cf85e1073e1f741678acd0bda12d455e854710ca20d410286ff0e0221b6623839d040634a241ac54713aa27fc6388adb11d60f841f1899f0fba0b3c296860f0baa17444c282590ed2138c311856d198e188441a476987c20f8c42988e30b020102311c871059e0134271856d014e32fc082818d070508163b882050ee912d64ff89d5133e34c455e41838df21dc2090c7dd024104a66bb80730fba04a45c7895d024330ac69f89ff13aa267c55e81211a0d04a6039839f16da0664094895103060e6e2f28acc830722dc16782eb041a0f841f189ff13aa267c3ee8abd1986029c56685ed0a8e31c44328cbf0c3e20ca094c20d13fe27544cf839f0fba30ac3f48d0d0dfe311c090c5ed159901ce1cf87dd059e0ce43488971128625244a08953176622e461b8b8318561fa469f8d2505d22e6c68686e90dfe1bb40cc807306fe04843fb40739a1a0b3c1cf8d250fba1fcc6ae8b211a02222c2cc8ce480930b3c1cf856905d500c66a280310fba353454b8b77153227ac4b8894117061fe409487f4806335141cf87dd059e00c46bb80490ff225944b1853f11de20f44a988b91a4a30ac3f48d3f06fe0e0437486ff0df21bb411b812700e60ce44ff8af916421b84372886f11162af429185c5011a2b342a38875073615fa039c127059e0e7c6928b6d12e206644ff8b2111162af411e85c500ba33da024c79b073e1f8c3ee82cf07b20f7c039832906720cdc4cf8a0113aa27fc5368a1f064605fc05f8acd0f5e2af43128cf50a8e01244b2896311de21d44a9857f18561fa469f8435087611cc2e685cb0ad21bb459082ef03322182039cb7700e612d4566407387c20f7c1f187dd12e225045c187f518061cbc0398128806335141cf87dd059e35dc01881830ff225944b188850a7e20f44a988b918561fa469f837f07021ba437f86ed0c461da2435c96f15b51da609382cf073e34943ee837116da0bac4b88197033227fc4c08b3d164220dc472888b10d2191411e866f00ba) (ReplayFast.packedGroup 6 0x2e9c5e748678d42219a2c9c1cb0b252d3e5e087e896771cb463b473b8e76214a596c50b008105561f3830d02aa1fe24c2c703196a13a43f34981810e040a4b7c3a51a7925ae2e587e691832e54175441985fe106418043a9906e23041d446dd8232170436e839692b7160c49c450f8d12143a481c8651281221e0e58333110e25c2478c771091e1942470c3ad071d236639586191075235614e807e919f077c1fb831e918b0f9465387f6914f093437048858d1a06845ff87c090ff185430b882e90db1f443978c7a90cf00740fc88f690c3002c006800f105224da41ac46f18311dbe333866d0d4211923b6c453089a2cda3b5c86512a11da60d18c328db31c4c38880588d97072c30d830f018a0022311c47108e62c921e4c3c9079601622ccc43f0901164e48c86528b230e441378396856b0b343388611056a072c4868b6b1666194c187830b02a623122b5c77116f61f02144c15b0c1d08ee14481890475145e3d681b50c89143e3098d5f1869138e0208d3511c912de629853f0c5e1e5417444b586921ed45b783210126100406944979abe18b222ac1b50e261c4417d82ff027e016221dc79d0b7617040a184f300b110d630b82d110e910c61d287050fd10e7630b82d1119507e63e886f90c2219c439781f90fee1fd40ab839d086219445be8b811232246c01284e91762254c4978b690fd235743b88773025e09944278b210a16227442981a5006607fc596812113a910c639787d103f21fd433886110df210d4288843b125e24b462989530c5a1f9c218845511aa15cc23a445589d2233c2b38454892b0d24190420d806a083221dc7d10e5e07e43fa8511086a00d43fb839d02ae19c430886f91aba1dc442988e3087618b448989590fce11de272804088771444271804083f31cbc33886110fa21be44b2896312ce314c48d8953186e2da43168b79177a07e43f387e91aba1dcc13284e9050604bc42444358e5e19c430887d10df210d43fa896512ce314c61b86d90c5910d639784350e5e19c437c843b091e1dc221dc0350e5e19c430887d10df224bc496892b18a6254c5c18b690c5a2de43f387e90fee0994227812f073a083659e820c886b19c46ae892f18a62d9c4f8439d8e5e19c437c828f050a2ef46118772851b0d645e8425d8eae203a106c5110417055c5914209861a0a3c18742058d62010c25542038c322cea100c68d0f8106760098015007106662f48bc8831b0664094819d031a075e2c18a8c833b20ac54c4199951606364158128830f17a43fa414d8bca2b12098c5490b3d04a6001804882472d3c17540dd830a097411e4049945620a4024405b85de33a41c1404b8d0a28ca024c007147500c60c380c8805f28c42c38a2c800f28bc2c18a3080073514018802f00e6012c5da808b00060ca41958049073e1f74167800703421a2437c87e912ae314c29f86330ad60bba003c00306520cdc19580490f7e0e7c3ee82cf0242001c4ab895912a2221461b88b717060dfc1c08b9b0fee2e9c0a8872d0e5e0a34591885310ae17942a4888d11e2220443a818d047a075c0ce8701056216443498209092e1de2003c003065604841948049073e1f741678c2b0fd234fc2cc85cb0b9a1bb441b8051167a2c8443988e701ba17bc2f6854716461cdc1578b9b12ca258c4b3891b10ea22e461b837f0702048c1448105000e218433e87770cae11bc0204049976a022c090839f0fba0b3c02d896317361fdc5d3804903421a2437c87e912ae2544629853f116e18bc177837f0702063430a8151010e2c92024c14d0091016e1cf87dd059e254c45c8c2b0fd234fc2cc83810dfe049c47d40498e5e33e44148cd30f9d000e0458131176a0e7c3ee82cf00b606640988bb5000622840244003985617343ee8d3f0b96213c448839f0fd21bb42e282cf116e2e0c094837f1736000c11e404982620124615405b8fba017c02d80610bd233aa098cbb501160e7c3ee82cf026208040ccc95712a214fc45b8b8316da08341bf838117361fdc0cc81510e5a08f4448812100c508063ee8b7513821662098c7dd0bd22e9c5ee8b74809700bc039803f059e0e7c10589570a7e34944a88b83116e256461b895b04020f843df87dd0242022c10286ff0e021bb4101839d0bd231c4623888d0156012c07c8130873b1efc100820b12ae256461b8951116e2e0c090808b040a1c0437f82cf073e14fc69287f301ba17b421a886c8407022c09087f3040634c2102c2cf073e14fc69283370fe60f841f187dd040a142c638885311c623c421a85e5087601043498c7b1a4e07fc1ce8b3c887714c42c8443587c60f8442e890310ae0b3c1cf853f1a4a1fcc6988c7111d61f742f8854710ea1da427184350ada331c31080a7001110d6027862284031fcc1f087bf073e1f741678bb50242022c105895712b2254429f8c37116e2e0c46c8cc316da0bac1068199014e10d410086ff0dda311c2f48d00886b0f841f187dd0a1631c44298c47106623c42988cc70b22179465f420b811604845da8435040717b406ec829151902964148a8e807f20a4545402f873e1f741678073005e1fe44b2896312ce14fc48d8953117230dc6928c2b0fd234fc1bf83810dd21bfc37c86ed024e022c41b884f167a2c8401f88731122239409080a50b8a0374091823d1922017439b828910ea)) (q (ReplayFast.packedGroup 6 0x156449987d1121539167228b090faa2b7a722c7d10fb62b72721cb010fa22c0a720c6e50dbe0a8c1284e3f93da004c0088015119138f615082509c431e747104e3b93da132c02c85d5021a16ea71cc7b30d46199a71bc1ab172538d6035806f08ca006406947598eb2203a33ac1610ce938ce2e28c549c63044c1ca4e2f848e1b82716c335148138360b58e0c9c4f389c5234e2b9496160c5244e2990362912713c587149538962c18a4a930316842ce81511301388e0b3809e9c4317542dd4e1f92c60aca36ec79d0db938761ef82d50621386e0658064983b1f4460e8c549c3307e45294e17846e1b3a70ac1dd0461384e0f586668ffb232c4b187fc9c2309dc1c74b7d88de1ce45be4e0f93da134c26581130236016459f80669c1b17cc4f14e0b8f4e38264148a44935b184c4d64e0794860b545204e0589e6135a3b5c76b0fcd380e2e085b902720472700ca810df229ea33ac099023919c633a867115512d9e5298a49149e2d9c5234dff93da00440ce4ce78c22194433b8671147130666738c189bfb077c1904dfb93da09343914b4786a60e5c0c981ee918323045a34df993da004c00a8011126537de2408df5895612b427b84669b23059c48b4d05808608d2660c2a7135f27b466042b58df20ad20c6c2dd0319236633e88d8800707dc00141298fe204a23b4c6c7135d1bce37987688ebb27b409a80588eb71d6c037875c89c701e4271418d83ee0632001c7f10005221e34088868c4700d4311412985ba04a2644c7d71a0931ae3ec8c6a939700cc64449c38fba270a260c4c11b21221619c88849327264c4e54bed86e22fb2636c7dd18d934fe3eb8d3e93bf14a44ef4bf78c322fda6eec7d71bb937ce33d88349063184c418420b80f2082a0ccc7db033125563d98954934b1f744d24c6f8fba31ba67ac74d19e9233e1a588ce8d9309843644cd9853e336267cc19119f137c64f680130022005447b4def93da004c0088015126d2f9e5f38dec99db02646764ded93da004400a801312f122fe4f688be9983004c6604deb8f6a0d544a64de987be2faa6f3c7ad002e06bc6334de587321772051c0a305d936fe6bf8dbe9bc71ffc2dc4de18fae0e7c5a74ddf86ba0bfa6eec39f0fd1376e0da835705f537660c881ba9baf1eac1dc87ee9bab093c3704dd3922625243e04dd1813216ea6e7c2cd061d37363a086fb051e371a6e5cbb10c59372660f87f69b8f18443294dc5838206526e1c35501a537060c781ba9b7f1cdc3bb4a018b92171c59e49f7802e04724f6c9ed105227dc5004dbd8b9a1faa6ddc4490ad936e607a80f3012602ea6dbc3550f9d36d62ce87e709621ba436f4db38ab21e826d8c73707ca1bea6d7c34b12492d2e2ad8b4a9b5b1d0437d4dab816e0c02284c5090a2a1dc26d4c4d30b712c6634d8b189b4f0bfc0498c669b4b0c9c10c83229b47046c1ca4da18de218ba6cec6f91b3a18b2418c6871061367e08d85be9b3b244c4ac87e69b370b546734d9987ca1cdc3fd4d9781ea03cc04980d89b2b1eec3d04d93895a16642574d918e2211746c7c6df0a4e111a107c3ef041e04d4597420f86860bf43d6805307de0d0c17e82f90f360c841c78391032604cc0dd820f085d34d634d8d348af71e5c2bd4c39864a30e41914d8d803202da6c5c24f0dc9360e17f82fb027e360a6c4c2fb1b0f0ed41db80589b0b1eb417f82fb0c8a192409f84fd1b0709ec02c4b3f8dae09e459f87228eab09343aa86e09b030e542da86e49aff0a144224d7d8fce1fac37f83a3164135e61c88397028609bc02c4d7186be0d8402248318dd620c26afc7a50c9535362ad85591269155e27f814300b115562aa85569a7b078433349e793ce004c0088015126934d634f87269a6300940118632924f1eec333866508f607a401e470780a2249c3834999962e2d44449409b81362662695c79f06420c940b380d28053025c0144d29958e34ec53c443b85fe025c633400b801610ea1e4c00b07910676005819c8e3b002c38e46d980161b6222ac00b08a933060058cc0977f002c5df40678016019a385c00b0e15019600580648073002c01c4069801601a201dc00b007500f6005803c92f3002c4bc45db8016176a391c00b0e45319e0058c66878b002c1e245d78016175a5a1c00b1685016600580589683002c5a0471580161c52692c14302720e4a15ac32b0569346e2c389069a2b1f6c2f287f49a1713c426a4d0784ea0b1a680c137023933e6136825099e7002c67945dd865e0b342ee87c0841714241054cf78f7619b267ac7b70cd933ce394872f12f223da678c18903a9316e29e850093130724143865290c30d2c1f78924801f002c01d8039059a0b3c49a88c90f72316a006c34b063d002e007800d001621844c448a78ea2229a676c16101a533ae2f28c0299d317b45e44ce583f200725c0c1ef054e2e0266dc7391895334e39486e099871f6c2f287f8931324a44c48cbf8b0624ea653c61b0c3a002264fc5b9029714a436f41498292052c3fc4c7f8ef6203a63bc34d01a530e615281ee986b0d340bf842e98671f5c3f4417782ee183a611c72b0ee52ffe1dc830097a31f4c6764bbd8b8a1f543f5485b814e216a5dac87b01912e56288865097030a7c3704b7b849a1b9a5bcc2a908292dde1268405072d2dd6129839496db1cb46254b698ff2) (q (ReplayFast.packedGroup 6 0x29ea400c8010f413bde3d081950f7207ca1c3c38700de01b400d8ef70c7a3bfc26185190a4234b478b84130847108c3074f179036352a78ac58315313c4e07880f3027602ea788c6190ca53c3e55d854715953c3655c8619156d3c2e5828b0115f628f45378af31e131cac783c619110d3c1653c858914193bfe1c385f31dfd3c0e1df834305f53c0653c854714ed3bfe036801b002e3bee77d85bc9dfb2c2457d8a0115e53bee08e805502661184250860e9def0e1c03683d1002e006c2338055023a3bda20dc41b0fdd3be62fd85bc9def17cc2de4ef398be314c48d86311de53bd662f8ef09de72b8c5628ae1154611bc5fb4ef18c621da452881a1146d3bbe5f987c09ddb2be457389ad16093bae3e887d915f53ba657c8ae715e22c1466d8bc30ed13b1637d8ec195c61ce457043878be60e1c76086a90ef63b12760c5f300360e1c1e8877b1d813b9e5848b07147e2bac4e3888514b13b56037806d05f60c0405b828d068e105275fc35f05f50eae57489d914062bcc51e8a6f14ae0b341d542b5940a277451f8aeb15ea296415a8a70870f3afc1c386ad0be63b5276fcedf15a13b965818aef14022bda771caad159e16245104ee195de11bc5544edf955e16245114edd83e606521c3cebf070e006c23383d1017213dc24d86a10be63b5a76dc7d91401317e62f8ae30c322b8276cc7d10fa62bf275fc5f31d7d3b2e5678abf0b0a288275fcecb070e3b5424d84a10d323afc76bcd8b0eb614aa76ac63d070e006c2308ec509e2362c2de875b071a19740ca4ebf8c1e108c75f4ed3978618b2765c5f3070e006c23384f71d96183c211882c9da317cc2dc4ecf85f60c041ae80b69d9b2c045848b0515f635945744ec3956a2b0455c8abb1aca2af2449cacd158a2b2c4498ac8870f01bc00d84030bf63b2c1c38ec30d5a18f434b86af03e60654230838d09e216f2765cec70986395c75d4ec78b7216f43ce83890fdd0e1e761863d0c7617ec1fa840300de201440087a10a8a3b1424d84a10d321ac422f860f0a5607cc2688195070e090c02c813b02f60c047638a9b1d9629b45788af914762bfc16687d311b13b2e5458ec98b1e283a763ca091496162c52a4ec58c7a006c23084f109ee16f4295838d059619840ca4b0b96162952761c5fb003620141e88ec188ce02e427b849b0a552c2e5208a5314a2293458589989d7f130c00d8eb90b760e2475d882d1d7b1f243e187a09d771fbc31d84669d731e7423386ad1cb220b275bc5f702be183a75ac329065e0c944f34eb384c623ea758c4e511f5339667288f48e170164265870a9c6331e47184eaf82c2026406c4ead95e6171456a4eab81ea057403d4da98ab236a2754c6ed0fa61cac30c86790ca23a9e367892112313a360098e8c9833186460c4bff8f562ffa752c059077e39c2751c1a91c293a86531858314c11d363a6880e9d3f06c417c4e9d8d36199a5b8c0f916e13a6e066836e9d330e7c6ee8d7b07013a5e1a6831e9d2b011c1154e9383be0c7a748ccc10cd53a3e1f783909d1b004400a890a9d1714a40b582a900253a261fc88bf06860fdc6ff83249d0f1d443a78dfe9d0b21ec4254e179c2e0e3a741c0150022004c49d4e818d2228d2139c233046209cc1634dfd868a37f273fc055027639f6040860e9cf72a8c5568bf1154d39e633381eb17cd39de3d681b71b06192a73ac07b01e138ee2fb8e3a9ce70d8c0bf80ee8e7b0a6403f473b8e7a1cea738c0b505f939be2c18ac49cdb1e1c3c0827c877f0f041df80589cd716ec2dc811309960162593cc0910ea186c5934e698dce251c66c4e678ab2156c47b4cad877632b262cc6b9172f0d4c3e74335941e0cd452e4a018e7231044e847e18cce3164335437792ca258c490887506ee1b3a0c3c7e1128625044a98b83173628045cb8735030d2e5e1f18d3f0fc22e5c4298d7c940325045c18b9b1286254c69f87e10ff22e9c2f58853164628046be4e658496004a481c6191205398e33686670d321192730c1e903b61b0a72fc7850c1d39761d883af00b1396e34c8be69cb31fbc72bc3bd1cab0eec02c471596c61b8438a827b09ea1c9a2fcc79f0eae203c292866c84bb1e7c2fc825c9ca70fbc1904e5184860e3a727c32905fe2fca59fc6df0dca0a8c3a2898893db27b459f455793da155a6b8c9ed1ae135e64f68d789b0727b46c14d8993da36226c2c9ed1b09002e4f6800a879327b41e4419d93da067238ec9ed0e391b664f686d888ab27b422a4bbf93da2efa385c9ed0e15004e4f68012802327b4008401593da00522edc9ed0bb51c8e4f68722878b27b41e245d793da175a022c9ed0089011e4f68046922f27b448b405993da01625a0c9ed16811c564f687149c9b09a41d44e4b9c1629543d68ae6966b1a040e58b350f8136864f6838f0722091c08980589b2327b44d78011002a004c01e86689b0f1844339862c9207240c58d4cff8c2636820dfc277037d33f64f6801519f9145e4f681b50f5a145c32484fd1b0532be2c18ad098f327b46c34b8f8d4212924c4c9ed002a33fa48ac9ed0f760c943358d910ccd210663c87708cef05ac657451387be2a6c2438a8487570cac0e586770c220684318890d122a2dac5998841171e371c32a830b061e262410382e905da144c0a982630256214c1d54e49854e07b2723ce450ab6) (ReplayFast.packedGroup 6 0x3c7c1ec84491e563bcc79f8ebe9de711243378ef30bc217cc00a801119fa279c05c8cf70d6e0ccc4c44f2b87a23c7c1f78f2a9e7f17842f98e8d1e7b00540088cfd121223d46b2801c9e573bcc2f98dee9de70f4475fcb4b0b7215647a18a1b927226ae49485831d05100e1e88f1f089219bc2018f4f13ce00540088df9017224e448488f50de23a0c4d5890d16d6160c67e86b30d421ae400e89891be224460e58202866b28cc1b883d11e3e1ad41c383d9089219bc15482a507e21014150829b07fe3d342df85b902360e2408985e100ce0cd46eb87ef12221e6c3d1866d18be20847908ec30d76181c7578d5b09461f6407686bf9592161450d43ab961a2a6219ac6b5089219bc19a845900b209f40cb83ab0d7e1a8435c8f3e8d7f178479e43ab9db21acc34e8f2a866b178433783351e7a338c3378f510d7e3b641d587f90f4e3afc4b281971de53d4657e8b0313662b4457a8aaf121a2dac6f94f3d9db23b0c54e8d5b0ff2259462988930b06346219ac5e10cde3af43038cf7066a1a7c6ab8ee89e4b160c776c58d15410cd6194807b1b2e0cd454c4cf79db23c944d987f912ca20f43e08eec94670e1c51983d11e3e3cf420b841319ee25f47a18ed099ef0f442df879f0ab2156c01c803b19ed3cf61e88f4f12fa3cf27a7c5fb0b723d0e2ac855b00d13cf62fa85bc92fb0054008897d08cd33de20f8324946728cc41183d1070e3d342df85b91466201c035840f19ee1ed43d1809d1a021fba67bc3d1070e3d3451985b9100e103c76085e1054a0aa41ec84490cde20847618cf718be356e77f87f912ca314c449858315ce2be46ad8afe9dff2b442c18b0699ef1ad467b4ec19d821f743ec8a7e9d832a1c3ef8afc946701ac1e883871e9a16fc7a285b90bc20f64224866f1d82201c51983f71dfe3cd635086b91e793bfe4ed806b1e8a128c2f0829b054a0f64224866f083e3bfc35e8f35032e08aa77fc06b1e8a1a942248ecd07ee276c78d82a505521ad41ec866f0cda1e6c4b08f210ff225944b18c53107a254c7778eff14a93c865838f4314b13c6e04a8f1a94670f447a685bf0b72201c0358f450bc20f64224866f105a1a8435c8c5f1e42276c3fc896518a628ca4edc9db150a1f7c57d4f3785aa151c46c4ec180d63d1425182a508921a7435b86b3105619bc1ec88071dd23cdc2f0840f1d822a7479587f90c0e065c4b2883d0f820ca47a7832501e61e6c4b0809518cd3d3e04c80d31e3603d27a6c5590ab6019a519ca331e972ba457d8d5b16013d264c687e89deb07e457f4ee7954e163455c49b393662c22760cee918be2fe477387c1128625045d88b830fee3b0477a8a9a9e8b02e4234801912f93b4e25084f708d12e7e2c18ab887a7015402b83d28d6b126c21f80b88757317c76c866f07561ad45198ae916122bec58087f90dd63b4a519c98d153a1fe44b28c530c5a2a421d5ced907562a743fc8a3312ca314c77a43359db20cd47a28b08866b0cd47938f2512822e7c4d94f4792ca20f47774f4597463c9a790ca9d07ee3c827a1caeb15fa2c0c538832f13313d060bf8d969e471bb46ee4eb7955e161c56847fb931a3c8c5744387870e006c75b87fb0c7a371478a8013023205ac2de88af0996093c23086e10d321aa43b14f15854a3bae12481949b8b101420380128ff73adc1c3801b07b21124337846707a202e402a80571b16128c24d8eeb02d6004c45f824907e210141ff8f150ff61ae43598f3f1bae371279fc5e11e7b3b6462f8f2114661fe44b28c530c5a2634791cafb0dd62c023fdc16b00260ffc20283f1049222fc2f08d8b002e0f643378f231bae02ec0ca81970382088c35b80d901e23b0c54e87fb1e4e3cce5668f298b0a287a793c3350f811fee62f894312822ec45c186311d821fea791c3d91b163b64795819703293c6619482fa9e2b09242f0866f0d3a1a843528ec3032a07040cb8dd71db23c643fc896518a63c544494f1995d62bf458386131e653bae6c583d90cde3b1c2de85b902320e343cf8013117e0aa41f8840507fe06545af81971dd61ae43598f2118be28cc3188f23121a2bec78c8af2946728cc5708ae314ca336c6038c4e9e4718c44868b83152607e466d8af69e4328fc5848af515fa2c0c53889b3039624345b582029dd73b643378f1c9db33b647754f1d98be3ca4318890d17062dac54e87f9151a3c9c2b98ab917ee2ada75bc3871e421284791863d1e3a22bc79c8eb700253cee4ce87dd1509281e5038b3514153ce615482a10dc13cb651f8b0714b20ce451f8af5160e2cd45384f23870e3c8424d801b0892119c1e88f1f00aa3c740cb80170cde004c08e82a90b7a1b7c2f08f230b7e1e743cf8b5f1e7220a4207881d1e6e317c1ec83f7153a1fe44b28c531e593ce679c87ef1042208c35e81a918d13ce60cb83d90cde3cd479bc99d1dd73bac5844f3598be3ba47948f338bc218c44868f3197061fe4797ccaf15813ba67748b069e5b18c45484f2b98be17843378f290c6224345c187f915393ca655a8ac515d63c9e2c18ee89e4b24344898b8312921fe43e08b069e47005c08e88070b793c8600d80b908c218f42788f1d9e3a3c7e0b581630b793c7600988bf05420652204c40b0812004a78dc13502393c665c18cda97eb2b4457a8bf5155d2f361678bcc9dff26346ee8a29196a))))) (q (q (q (ReplayFast.packedGroup 6 0xcd47cc8f390c7a209c1c38da916963c8c7be89aa90173e6431d83351f3e203440586df0b621e827cfc827080e0cd47cc8f390c7a0e1c6d48b4b1e4626ae49c8069099634b44d54f9d98f20c0215ac2b516053e6e568858b14453e664138335070e0f4478f8cbf1e463e6436f880d0a52005405c806908361acc35087629f330aa458e80669e4716f41c686e49b3f00446cf4c138d4e304a413c3351e463ce41c3882702d6277c00a8f5f0d5a05ac008801508353e4e0088f8319f9209e19a8f231e720e1c6d48f5f0d5a3df420d855b104e00427bec16300ca156c2dd4f5f9ece3d7c2304f23870e3c8c19a4ef595ce2c1c5828ef515e13c8e1e88f1f1e463df47a189df0b713df61e8801508ce3d7e02b8e409e470aa436f4d9f80d224a4205c5871d050cd61c383350c7a102c6cf8f5f0c760f643378f230d4e1a5c35786ad1ece32fc7be8f931f32156400a85f31dc13e6649a890b1212007447988f71f2f24447cacc0719b53e4e1f787b50f423e1e2ac89369efb0fd47a78dee9e470e1c19a863d0816367c7af8f230a4230e420d4f2396963b842ac841a9dc32d2c79f85b89b3f01bc150829b1e9a22bc65f85bf00ce0e24089845d1dc114860088521197d346e2ac845d0f420c4c6c44cbf8ab6367a211cd1b1275106e4948413997e24e2205c3350c76102c20d8412882f2a0c57c8b0515fe3c8c52a44138826102c7af83350c7a18ec1c383d90846105c0378f4d115e3df435386970d5e16fc07b8f1b08323e1a7c8cafb14de2bcc6278a3c9f1f324c55d4f8d9e9a1e827c3c9db1f0e3e2e7c58f3714953e2e631812914fe3c0452d8a7d145223645404f3794a6290c5208a511492289479b8a4e9f0f276c5438b0914b2201c74cc2cf1d313df62098f5f0846105c03788af070e3d3420583350c7a18ec1ec866f1efa16e42df85e11e3610644158f871f121a6c3de4f899dde34a27c3c9db128625044a98b830ff22a1c5848a59100e37727bec41308460cd41c38f7c9f0b0be478d85be9efb3d7c20b8f4d1ef538365438a7105aa3cb2211c41308163d7c19a863d0c760e1c1ec866f07ee3df43cf87b50f76108c7c286b108be1aa47818e0c8847108c2dc4f7d881620a47be4f859eca3e0e2f980150022256e4ad8e829c1b17cc7068e8d025238fa7c0c7611bd93dfe49d8d1b12513df620583871efa15642ad8929127200ec01c83250b1e0d344804f7d866a3dee31d87a09ef33c946524f758b062a7a7b5cf6d1581337e66f8a589ecf13c422084609a532a0c583812914a9104e2058335070e0ff41fd8f5f0c76104c4004c2594c634a4518441393b615142ac855b1e86353448488c912720b5420986a70d2e1abc00e8df111b22622209ce830b0633f2205cf5f066a18f431d838707b219bc2058ec1081e104c0378f4d115e3d9c2f08c250fde16fc1cc813701ee3c6c08e80190f423af418982ff18d23d5423087f90d6225944b1883d11723cc47aecbf90f813cc65418a55059e0e02770c27d00b130967af840b082601bc45783871e9a103c76083350c7a18ec1ec866f1dc21ed43dd83130b7e3c6c17f8f551eba3dac6124ee19ece17847af840b08260a9420783350c7a18ec1ec8f310d4e1a5c35786ad1dc23dd27bbca85161204a452b4f7595163db47b9858115113dce53c812914953b865b78349017e0bec1cc8ee11ee32afc6b7cd6f159d3b867608a8b1eda1fe44b2896311de254c3f587e90abe3b843768f6f954e16045644ee195963b842bf4f6d955e16045684f319ece17847af840b08260a94154806f1d820cd41ec866f1e6228cc3368f55184a1fe44b2883d0f823dae5fc8f698d62355a798c40b1ece0e1c7af8413054a0aa4037840f066a18f431d83d90cde28cc3368f31068e0bfc058806708b6355c7b24f319ebe104c15482a500de28cc336840f1d8218f431d83d90cde3da41948f310d5220b2798c5e11eca1f0479889409ed3369c1924f679ebe102c209806f115e0e1c7a685b89ecb2c1c57c8aab159a2bc466d846f180e2fda403cafd0dda2c0a205c8070815284e2c48a129ec729e42c58a0c9ec32a545468a89152637cc54b4f5f80da22bc78f4f5d93b63d546128f5b8f823d664a08f5797061032612cabd15062be45668af114aa0b3c2a38619184a336a7aaceff1581103654a8cdb1525102e1c3840b1eaa15642ad8f4d00ca10327aac5bb0b72058c457806f0819102e19a863d0c760e1c20587b90f4215642ad803b004e00e479f83250b7a3c6c08e8055026e04cc2308d2d06021ac4076836e9ea717d42dc4f3f915e11040344f3d95a22abc2c38b06884722bc28c84229e6b2b9c57c8b0515562b345788b7d8de22df2795ca71065e2962519c49b14653b1e54a8ebf8e722a4a519c43f08c9026604c80d290cf1ce457947cb94fe29ec54189991501100e40d840c866b100c40e8a3307a2100c76388070bc20cd41c384490f963b0c76388070bc23c7c2f98f3d1dfd1f2e4108403866a28cc1e88f1f070e0f642018ebf1e56219c3e58c390bc211243378f3501711f2e2018ebf10ce0f4478f87cb187317cc00a47cb87a202e435086b90f96156c733893319ca242a3e5c7b50b7e1e8408d87cb007230e2433c3d1169616e42ac80b91266242c43388f49e570e1c51983351d7e1acc05c8ef38ab23af275fc40307a2) (ReplayFast.packedGroup 6 0x68452b46038022047220fc483083b0f447a9440595522b2c2c48a1c85370a6c397872d15d90cd65778aa91596305c57b429b95de1ce457b40bd85363bcc05e43138be614aa14dc33509f602f414d863d1a590bde3da87a08537120c19a424598be255c4ac8c53021e18b45718ae515c21f4c4dd40bd866a174c12282f708b618f431d80bd0ab210145038441066a13ec337841f10023b641898fb11f8e006406c85d500b215641ec866f0d3601ec301829b002a10542f985c1071a09f476a841d1e26202214dc2a1053609f2301c5d507b20e2463c85c101763bbc2f0860301da2e8c7cd48099dde3e6c4a08b830fee3b9c2018e3e8627110421f8559140e116c2ea801907b20ffc6ca8d1b002a1e843ad8f65017617cc189831b0a56182c0778403194920062ac880088431bb454b441f85ee18f405e824508820cd427d85d500b218042ac85c1071a0e24736440787fe2dd217bc0bd048a0bdc202c4410ab21b9479c8b1d071a17040b58fac85ef0cd42e980bd048a1564503833509f611a42518ed3080e10fc22085c307b2112433787fb0c02175402c84051db20bdc62f882710162bcc5808b0912c62eb217bc66f080a3b6448985590b820e241c6801907b21a9440480d9105a0fc420f80150a561ca432d87a10f5e108417b80f117561f045c38f9a88430be413e80b7084203ca489cae715f2184c7cc480987de20b2202c5590b820e241c6866f080a0054295872910121d5c3d086bd18be1ebc0d8827d055a1fec4898f97956a2b14796c58315cd244e31689131762256449687731602315c57b4dcb94ca0cbc5264dc5848e1b92203c4070ba60cd2203c33509f611a434e80bd048a110421f8ed3080e15641ec84490cde3edc2e085d5071a0e2402c8b391db239b40cb882b1e3936e62958014880f101420380150bf61d242954ccb8d561adc2314a0782d63e7a4efcccb158926ae5388a59059a3cb23a9caf915562bc457f8acd160a30c46148df2842317ec3a9821085c31fec54d87c10fa6250c6e58ae2848b0cd405e84fb089219bc241802d0c7618f425186990d621aa412285d500b20b84406cf39048e0ff637086e5070f13443b142e18ba617542e183d91db220344d588051e162fcc777838712862504474895317063ecc3f583fd083e0b840bf8db885c30b842b6858f0f2e277a170c2e10152277e5038a1893570f641f78a9903af2fe43e089411706075c1fe480d8ba6362420f882c900b2c1c57c8a3b15e22bfc7cb8a6c87eb29a43768a6a870f2a6477789431282254c5c187e7081a201a122c335090600b4250849b0c7602f420283f5080e17d4400855b0b5620142958a991b8a256a05ec33509f626ac31e80bd1e720e1c6968244870f006c1c389df02d60052122c80d017a26ac79c833509f63f042d5802d0dbe1b9434c86a90ec63d0c1228fb49f830cd440689ab0c7a18ec27d802d0d321ac435485d31f823f1e3de87a09f833f047e2c4091a523f0e2c18f7315a13f06781882c9f7f169c36f85290ec5203605e89ab0c7a0cd427d880d070e34b47df480d8b4e203436f4fbf817a26ac31d833509f60e1c2ea80591002156c2d586e5048a106a7deca83185629527ddc63b16890e1e2ac83869f730ccc59a43878032134c1c340bd817a3ede30083349f6b175402c4f9380ce3e4a05ec335017a00642ac8441070d0ff655c83fd15813ece5298c3114a130166948eb7180a3dcc0948a490b02291a7d8cabd1f5f2b3479bc581155538fe3968aba9c1b0c0417d8347016d106620c83bf016e30961ac82fa980b29dc53a858114f1103e4a88b831ed63b9c79283fd99b62ada1fdcafb155a2b3c5798df3160102f64d5863d0c760cd427d866f005a34b4251849b09421a6435886a907f6174c76084fb07b202f4207841f07fa0efc17d43fd9f16383205ec4fb07fa05044168f03017602f4049817f18092c3e0ca806687fb1d6c41683f707f22c3c2d583fc961f1e84189831b083203c46948403081329dc56081291491100e2c7858314290ff620c852b1c7e278c0948e8c87f7174c27d8d2d0b860f6422485d507fa02841fd84030a8a206c54c8f0b13b610241cc8a95161e34ec3e08957128630c4474856d1575100e7cf8f1b0b8222bc037840287f702844ed85c308920fec3dc87a10a8a156c05d80b7068e0bec1cc84099a861fac4ab88eb0ada2a2a1fec4fb0baa01644ed85c307b2102478583fd0a8a3ec472787c11f5e25041cc8b33060230942c18f369f632a0c57c8a3b15e229b457f82d511b10ff67cf8f0b0806276c1ec82a105360ff413e8399079e3ebc19482fe9f5f1fac69d895688131ee43d0855b0b56106c20488050a553cde79b839f14ed3eb62948014902b091440a80129f570e7c5224fa9813e01927d3c7d70c22367269dcc09107a1f045418a3b15e234ec5364fa5877e0bf27d1c3bf1f430d0c17e480b8ff6202a7cfc06d02c622bc2e04f9995ce2c146ce8afe93570cd430089aa9e470b5424b4ec590522a6a609cab90b062b224d5c335090615641e88019070f0e1c2e0482798be1f9c4ab895118a62e0c4d9862d1d89202e5d889530fce3d2a1c3c13902c6047219ac3351f323ce44138387135605ac290880b0d5a116c20d480b935605ac41383351f323ce4290880b070e3d9c36f8529002a241c6098d9e9357)) (q (ReplayFast.packedGroup 6 0x156c20d4f5f9cca2c3a08bcf171f26045c4d64543807200ec00641179f2602f43dd84111ece3d7c1e686e50a86045c0b485bc829713440a54cd599aa2a5a7cdc34505f53e4e78b809d0c7a18ec358845f105a3c0c69486b108be18f431d8f031ec53e260198656935b3d9c2308f5f0dbe1b947e48055002e26b403687629ec73f0c2044e95869600440ef88cf057a033474a4ed189a23b42587c6e119822c3c3b14c778f3e2f2c63b897c82ef17dc0bb4f299e2e20b2779c5bb0b7e17ec4574e9386fe053c082497d8f3e0c9c4d7897d007537b64078f990b791f2e3e58b8988062e226adc38307020a2c11e4c698fae3bca5f6c46f0cad26566498a9492fb1e7c0f2832690132e4c7a6449780a604440338250883f05e407643cd9ece3d7c7e4801286db17ec7c9409d890602742ad8ed307a2119c02a8a07013a119c02b805507a2156c241836d0dbe1b944d68e4086db107c04e83d10906156c2338055023a16f42f080b909461e7435a87ef0f3e125c05e84490cde17d430388230be63b0c634836d0d7a317c1e6834517950db62f0855b0f3e25847c08cc11e9a2e4c40482f11b2e0db24bcc2d514d925866f68b5f12f10276241809d1a2634dc25085f7051216ea091c1230f81027604e848308ce0f4402a80570b7e265408e436d86da1f2e5668f2915790db61b689411e4d0db65c18f6317da3e6a049c0930071027620f8483092e02f4224866f104e17842fa85f3115e16fc5d184671d8625f41b6805500ae1af462f811d013a1e6c301cbad079b3b0477f8d5b0c060f7c5418a7b14fe3594540409d8cea1fbc04e88230f7a0f341a28e9286db1784224866f08ce02e4761897d00aa015c25186a5023a19d400b836d0f563f2c77f8f891a5225045f98b8313861f2a1b6c7ef1b2a208c30383cd01da0db44b0460394ca29a45368d6514d5107e301841f0ab6120c2338ed307a2015402b86df0dca39044d68a078bee271a4d6c11d1cca14a42de441f8906107c2fb880b0b761284144441f892e180c20f8a070be626b467283d11f931b7c15186e4935b26b43014a0b865e0cec5054fa79f4e1cbc53589a515013e9e53e89a514cd33960088df91be2004c6728e8c9e5b00446fc8df1002623d400e86f91b0d3b3603587629c9f2a0c5738b0515e23e9c57f4dfd8df2377267accf50e9b1edc3a64cf5882217f44018cf50f6e1b8414f8dec935b1044241846707a2015c3728d131cca3902301c497017a112433789db0ff6180c2ad848308ce02e476983d10d6a015402b89ad0d4a317c4e385e10bea3cb24d6c55b0f3e276c33786bd138e17842fa85f70be63e047618f4d16be079c77f872917261fd40e089651012314c71f85831125180e24b80bd1c9e120c3018fc9140e17842fb85f3115e26b42df4bad9f9a2eb24d6c4491d9a1e6c4ed866f01721ebc761897d0d4a3bfc6fe8c5f0536356c4d687f49f93120c7e44fcd83be0c8419383510131180e24b86c509461af472780bd0cde3f24224846707a201542dc85bf1746344c33a85e11d863bfc2f986031f9638fc67b832901e22eaa7e5c79b1a353f263cd85f51f3f203c7cc85b89c9f125c72784831f3d3f062c38aae9f6f29940fc8a6a9f672a4c7d6ca9115362f0e0fc8a96935b2f0c4d64f9f883e119c05c83d100aa1a942dc85bf1a2626dc33a809d0be6180c3de88cf10593cb67618eff05361fd44b28c53112618b47964e4f892e107c7274f998a4622ba727c6bd089219bc241846707a2015402b85b90b7e2e8c2f089b7002e36540dd8f551c7e393c67b4f538bee3c8e2f980129e3b0bfc180842507a5125e24b83d113413bce1cf8382966b0f7c59a4e9b9cca1b82703c6b70171045e0b08117064e064c0324d03864e0c8474d803898c72d446814ba38b7205942df46c19a6e1b043a186de932b005c72048679e360c022bdcc631c0d125e05e84490cde205c2bd879d0a8a1e7c2ad848308ce02e476983d109461a7435b8821092d20263cf832706420d1c04d449798be015476089c70bc2219c4ca849715062b9c57c8b0514da1bc47914497892e3b044048ba319ee3bbc19480f302fe0f4c54d89c905f625940cb8c53135a3c72433c5e11daa17dc2f98bcb10ce2a644948cfd069a0794069832690cf0ca4415886697970c8c190803903ca37fa4e3c5bd051204724d9c35901e515ee410857a8cab0f7c530416582ca3c6a2bdc8170cde281c05c869d0d6e2f2a24bcc5f1d822bac5438b0715a22c244d989c715ea28fc53882d5121a072c199849716d62ccc2bd86549797112476a85e11d823bcc5738af9160a2bc43b4873917953bce22484830bee17cc76a88af08ce16fc02b80550bc226dc78d8017037620ac1e98ee990ce0ca417c8bf890cf3b043e08a951522250c4a08bb117061da443387f49dab20ac54e4a15942a161c5084e3f95062b9c57c8b0514da1bc44d28bc3135133de67b87c116ea250c5d889ac9a3707ac1934bad802206744d7832690133b044048ba3174b2eac3e04ba3928625045d88b8315c626b43fc4b8787be29b25baca8507be29ba4d6cae107be26b258ecaeb15fa2c244d98b1f18ad2b8e5428af315f629bc39c82b2935b26b453d4ae195c229924d6c9ad14fd2b865348ba51351281e241882787a216e2405cd3708c613ec2dc4809950629b41ef8ee89003) (ReplayFast.packedGroup 6 0x362c20d40e7813a02f41e98b6b013602e4251846700ae01546eb86b51da632fc224866f0d7a039c6128d8b03521d6c189875e96d704647e7475f9dd6076467240e7997e375c2fa85b90b7a183c3cf81191036203c03e80e716d606a47a68f4f0ebd2dae62f87fb06ba1ca440482c70456070c7cb862d121a2dac6e38ef995e2144e55b8583158d08467378ab481cf08447e48d8b1435026e04e80bd07a632fc312863b0c7a039c35386970d5a34b402a805709ee026c08b4487871609246f68ef91e11026e1cc8487197e375c4098f9d01360bdc2df838b1fed026e16588130eb60c4c1cc8487197e3ffc2fb85b301360e5c28981c31dd640067a682529fff121c1cc88130f3e0b2c3ad8313197e16f408c838b0f9a2f2c7fbc5130386065449b45138cde2a7414d8ed9152a3fdc7ff8c4b152e144c6498c8f12ae246c1014fff92ca258c48d895307f627446498aee9fef299c5358a6f040630a66148c9281cf18f431d809d017a0f4c65f8dd701ce1a642308055051a3fdc65d4a338c7a28cc7fd4cbb8c7618f465d882c9dd73bac0094ffd92163bac7464ffb8f3e25844048f809ff31f446214ff784ba2d12784c5fd002509763db85f504ba16f43ac81191bdd039e04e80bd07a6039c31d863d0d52118402a8cbf051a35626d5caa50b0e2b1a146c3ad051a36aa073c09d1bae02f41e98cbf1e121b0c24280e710593e766c580691bbf1b7c7e4876281cf027405e83d3197e3c24230805509ee015c05e83d3197e1b0c31e863b1d9e0e642428dd70cde17d42dc85bd0c1e1e7c08c838b00fa203c372835d1bbe202407382c70456070c7ce8ff5078a353a7facaa915fe161c56543c58fa6324c4ab891b07893e767738af89e7f2c445364f098c7a18ec358845f18f23e741c7839102261d747068247048624a4479890911ee0074784893487a713c41e88c790c7618f41c783911f3a046c3ae824704863cfa04ec09d103a0f4a7f8c16101a53096033806900ca339253dc1f914f5271e0f5832087a7027441483d3013a26b405c86b90d6630947c543d3813a26b405c86a10d721acc7698c25017a20a424183d108ce015c02a83d303021e9c7f881bb0322063c00b86e5140e271c3ad85f3055633924d6c9ad103a02727f9cc2918613e2e7ed8a9c98433f2464f8c20935b027435686970d4e18f461280bd1a5a00b44d684f70d5a3d9c016863d0c7620a402a89db0d5a1abc34b86a70cde0f4c7f88ff30f421ed47c54ff38d4e1a5c3ad89db0d5a1abc337855b05960c4c7c589c7140e026a7c5cf8b0511026e3cf8bcb12fa0d5404d4ff1822e0c042ad8ba29fdf2a245468589141d3096409809c822f0c0417d8361016d027608b809d184a1a640164c25822e027461286a900593c664e88af89a7726743f54c259e2e045c27d809d184a00b45788b0715fe1cbc541863d0c7619bc3588d2915320efc7818a6d07be0acc4b28f191a75309678b8117013a00b427d863d0c761ac47b18d49077e30945c44fed85f23fae1ac87ca9f1f3e3c53b4fe99f5629ca7f3c81b15313f960678dfe9fc7206c6a44c9d92ae2fe464e4fe18fce108454a43c584062a4a08bc117078a3f7e4118a989fbb19d407743c59e2e027408b863b0fde0f144118d569fb73e145394fd992823f5e5c18fd598da29ca7e9ca750b0e29e27c9c7dd195f33543fa43c58d62117c35483c9078a34a42048caf1f0a3e3e2c18a789f0b04a45224caf995e10225facf91180e2b8a431c0c118290a265438afd15ea28fc538829105aa072c30c8bf510c5045e04e81170d520a227afc01108453a567638c42851320ac6ac4177935e37fc18f411782ee045c78b809d017a0a2474a4f1d8dda1dca4e4cf8506521f044a08b831392178443385bc9d2b20b474a89db0cde118427b8f1d0d363cf477d8ee717120d8c0bf8d970c1e08a42f0842f13860e644b289631236254c1fd8f251f1d3c7674a8fb11d2a276c33785951ed63c742f089c312c6259c4a98c371e4a3b9c4f88987157e346c55d49c393863d7c53f4f1d8c7618f474a84611ece16f478d8f1d18093a5634c86b1119e117c4ed863d0c7620b47c583bf1d2a309406b4b8795062e1c4024e958d32276c35888cf1f16128c3e5817f1365233e5818b0715fa2bd451f8f0914e10a2678b8177022e027431e80bd1f260a2434d82cb0eb63d9c230805509ee352c467867506263a5463b85be919f13dc7b388cf001a0c4c4d74fd18ab625f2144c1171e2e027405e863d02ee3e4c1444eb3950204a45294d1b8dda324c618872d0ee61dc409784e51d6510ae53f812914a10a26416846109ee01547b386c30f760a2433a85bd0be628cc7c081eb0cda20242df42898f760a247c085f3064610ac30742898f76346a0bbc09d02ee045c35482889f9f17dc2de4bf5969a2fd2144c06d115e118427b82889f971e7c68942898bee0a242de416182d205820bbcf1702ed3bee5418b871ec905860b085bc82ef05dc77d846085230a445604177894205da7afcc031501367e00883cd9b3e241a08bc09d022e1aa47b389a0822f3c5c04e81170d32104423083cd1df713dc0bbc1771059045e78b81171359327e2688c9e85730ae413e4b3585aa0ccc59a4117822e3bec04e8f171e5318ec7e34efb9e5212840bb809d1e2e18f42ad8fc31ebe13442f98efa9f87))) (q (q (ReplayFast.packedGroup 6 0x118a46cc5e111b224e61e88cbe91b324a4482801d121623cc4998cf310231f44405c339188520065a58929120a007447988f512660ce465c89708cbf104405e8cf50936119220ec09b001e027405e863b083a2efc32d87a0883b003c04d809d114e18ec6ca86990d3601ec208802d083a343c1d983bb06d639ac30385f70a423a0c6cb89390b0a240220ec00f01360274453863b1b2a3eec34d8411005a02f4337841d0bc2118c27885b507220e5c1378059076204fc6f781691f51118e65f86df1252242c499872917e63fe220ec00f0d323d9c2dc409b801e026c04e841d0d3a202c69b8d130cde00b434f8cbf1002118c02b81c10cbd20062248929120a23d448488f30c26068419c8dd30c611ad6601872d103d1986121838f077617e61d7882c883b026c007809d005a112423380b907a21ad402b86a5197e344c2dc81c10bc210742fc865f8be617ee77581e7002517e649488f5003a24246b2890a883b1edc2fd841d1dd619744b0441d9252241401d803900ce107447a44878486065204dc6990d3601ec04e800f0c76365434a863d005a11847b38055197e16fc68985b901762d143d0865f01361fbc411860707160dac07a8195120224e42c2893a813717842f98ed91b2a19bc3d0865f1dd63ff4494801d12122fcc3968c42801f003c40e86610ab6121c007809b01721acc612846700ae00b435c81c100aa1ad41e88ed3013a02f45b585f910011986409800e890f003c2ad809d0d5a3d9c2438d8b1f2d121e007881d001e18f469684f700ae015404d86ad05963d9c353809d005a02f4337848710261982401c2cd11b119863ad866090030e4445185b31dae3baa330cb6b06263bac45185f990520f5a243c55b0f3e1514482803b120e00e44998e6712760074484832708de1f4c6a6825d859a306204dc6970d4202e2007c00f10421e7404e800f0fde097404d83d10ab6121c36f86e51f3a200c2fc448784ba026c35e809d0d6a0f44769855b0f3e00b405e8449090e19843ad8b6b0626039c009802b043e1d7e10982aa8cc3204400744879252241401d803900ce23d40348065083b00744848eb51331003e05e809d0136003c2338057005a02e435b81c100aa1ad41e88ed31d723f0a163c8011479003e12e809b0172128c35a83d11da6156c016809d017a19bc35e800f184a3e743ad8b6b06263394073824903b208ae10f82aa801f0f442ad875f0f3e119c02b80550892286c0078c5f0a8a1074073806f0bf63f9c307881b00fa0f5c16388a304560ca41a887c11616250c54d82e11762232c1668ae0883b00ac617838e801f156c3cf85451252241401d803900ce24cc0348e67003a003c4848eb50fa6240a12ec09b08ce015c35a83d11da602e42ad879f0f3a027401680bd0cde1a7435281c104ba1fbc1cc83b3083a2dac24384111b16229c4c48929120a00ec47a8d03034217746a6448796d6156c3cf8ccd0cc23fea20ec46700ae00b405c86a503821ad41e8855b013a02f467a8487126d097604d846700ae00b405c86a503821a7435a83d11da6156c04e80bd04ba1d7c20e4cb98df232e44a1441d8ab61e7c666841d1ff617cc3078ea710593336033806900ca3e0212ec09b07a2027405e825c908f250c4a48953124230dc4234cbb999a2a72519cc171511026e2ad809b0d323e5c04d8ded0d32118427b8f670d2a18f42ad809d017a362c2438b6b197628cc2f9860f1d4f05fc3e54847992630c4376812f0ee61b3c36982630c3e211a2fcc38b0b79121e3cf8a1b090e228c2fc8eea9bdb156c34c8f970f3a02743f7869908c213dc7b386950c7a156c05e8d8b090e2dac51986618be616f41c581950cc2197418944878f3e121c1cb81950b661974407409b8c7a156c04d8ded1d4e3e5e49c89070b0224ea753c09d1ece118427b805700aa0b2c01680bd1d4e3ae675c8f7f90560f5a75ccb6b11463bac3bd83129d4f3d9c04e8d8b16d600b423084f700ae015416580bd0d86039c2f983131dae1ca440d83d7071e08dc6ab8b0515562b345788aff15f21f4c30c8df30dda3a9a72cc9210d9d37b604d846109ee0b2c7b3863d0ab60274410881116d61b0c7ce875b06262d560738f7e81371e7404e845f1cb2156c20d86a908be1ac431e802d013a02f43378ded013617cc2fb85b316aa004a04dc4a1013a02f43078eb9085205f404d4e51848601626f6c79f0bea203c40d87291bda362c2de811300b2090c1c781950732070c6a18a9917f21f044a1894912a62d3454a87d319263c445774ded9f3216dc38cc24f072d0f4e54886f11529026e7288058805b027405e809b09f6120c0168c790c7618f4356838f07220c0408d875d0486106a073c01303b23baa04dc09d017a0f4c337809b08ce02e476986b500ae039c35986b90d421c6250dc1190bfa37b238cccbf1bae204c5b58c251b16317c76c875b06263394124838f07320eb454e818105362a4c15581c30ca62a6c48c89531e911076036806b02323f2c3b08397032619b2073c09b0172039c233805700aa02746eb80bd07a632fc50d841d1f2e0eb41c7871900ce094a38cc3ad071e2dac65f88a303223bac14685f30e313e5e34e882c883b107412ec81b04b9286e04e80bd07a62dac65f84111b16229c50d4f4f8ed22c7c5f84f098026079477540e781ce371e4158d4a8ebf) (ReplayFast.packedGroup 6 0x69c34a869d0d3e09141cc838b058e0eb42f98015055607ac2318a98858f11042ac85bf0d3a1a54089846900ae3dfa122c1a70d3e1a7434a877b022610fc00d8019017a11243378245071e200402b81bb04a60a7c336879b05f60a341948a990f82250c5d88a91152a26a43788d52848b15643d78d9500f620ac303836b1b2e1f2a0d3c7870ef6044c2f080bd089219bc2fe839907160c7412281a718f211642f980151dce0aac40881c31e9e0b1a0d3c66f08920e641e287870ef602f40d38e5d08b21ffa0d3c2450bc2069c20e85f3002a077c155431d8f0e1dec2ac801b0032116c355845d1ef617cc63c801501760aac0f88315063a39d43e545fd817a3d541c782370bfa317c76c84490cde20645828af915e22b9c3b486f10e72243448f86ce90330e3c2fe84490cde200422c8ee710223c9455f8ab1153e2df455b48119546161c56248018eaa01623ffc82b1a923cd23afc2410ebe09f23aac241187117f631e845d0be6016400a82411cd9118e2318a5d0bbb0ccc51544638f82250c4a98d551cf510761e282451db20eac74a436d8ab2344c64f8fc900290b8676c8c5f078a0a6c3fa896512c6314c4a98f491e950b1e76c8efc845729645278a0114a100ae17b8edc801f00ac0078ebc813720a46f7402b8056026c007809d005a02f4337822b058e1074015800f193e026c16380bd013a118c11542c7858e0274015836d001e0b82278c5dd12690b861e885fc858f0db4015809d017a1bf4703809b06da08ac015800f013a00b405e866f058e3aec27889a0858f11243aa82e110320b1a1b6c22b0056026c007802d013a02f43378c9f06da1aac231841d8bfa13c472b85f5082317f42da87190bc20e5c123824d00b204fc208841d0a411046494890511ee0074485893308221cbc7fc44638bea1dfa1b6c63d045600ac007809d005a02f433784631a1e0db43ff824f114606523ffc5f50eab17843aa8cbf1a261b7c59f8929120a242c499872910210db60158463001e327c31e822b0136027405e836d0eff377c3aac5b50721118e015800f013a118c3548f670bfb16fc1c586e488c718f4115802b0136003c04e80bd0d86117c72b8c9f06da377c2da8397048e01641d8882c883b05a404f436d8bfa0b8420e836c85c317f408d8b770a4108ae015809b001e027401680bd089216e42dd8e6b11b213c426882470456118c665838f048e04645a583af04ee2c3c08c8755002633f46f882e1003a2c347968b511635118e115802d005602740078e6b048e16ec08c85b909a2026c05e84490cde0e3c5a583af04ee0b1c20ecbbf1726004a163c929120a23d447b88f31eba0684631422b801e16e4231809d0056003c73582470dc218f42dc84d1013608ac13e877f053a1d8c40d82c8845700ac04e800f0b7213442dd81191cd6091c3708cc10c7a2d2c1d78487126d00ae1158821005508ae007809d045632cc689841d017a200401582c71996015c016809d001e08ac65985bf02263dfa1e2caeb15fa3d3c58442c78ffe00b404e800f045632cc689802b0136107405e866f058e0e3c451893f17150b1e224839910562a440d38af91e9e2c12115c7ff001e209a0d3cf5d12862ec462f8a911de20b1c318402b8ffe069c04e841d001e00b405e83c51966344c115838f114600ac5c5422b817a027404d87ff083a069c00783c51966344c2df875b0d7a0e2c49c85f300261ef40ec822b1e1124e604e800f017a00b404d87ff083a069c1e28cb30b7e1aec689838b09461d6c35e80170be6004c5d681d91d5e0aac1138f130f9520061c782491e45198614d87f4878b198458541a7902e0274007841d0ffe026c01680bd0cde1af42fa81a685c31ee45d6424595f22c147a78ae6834f317c22485b91f3e2c2c25887b90486069c243838f03860e641dd83af0ff60eac1e282e1153609147a447ff813618ec31e841d10021aac3ff86a9013a003c3d0802d017a19bc49c8cb31a261ef42f98f0892732c2c1218487071e070c1d78a991d6e2a545fc87c112922d344e88daa8fff027400787a10ffe16e458588af048601bc77b4801813a18ec007841d0f4218f404d802d017a200449c87ef07762c2c2f985f71e121ef249cc63b0f4218f449c86b115c22c2c6598d13168a2e2e2f98eea968b39843de4b0b8b7216ec278811300b12b863378243090e0e3c0e18e6107320ebc1e28a1b87561f044a48b4d14360a6c5498f111529286e57a8afd19763c4249cced90cde1b0c22f89390bc232cc2df811300b2090c1c783af153a0a6c54c899997f2310a49cc5bb022601642fcc2430bf20e3a400c09d0c76003c20e87a10136378c77981130c7618f427888af00b201bc1218ef708c71ac47b343c595f22bfc1e28b04883b026c007809d005a02f43378ee10bc232cc65f8929120a23dc48484110bea242c39c87d91885104601c803b06520cbc18f89348137027405e809b0822229c20e865f08c6093c00986c182320e5a32fc69d0d3e1b02231c09b0cbe107404e802d017a19bc23188d90bc22664400893893331e6c32d87ef195a1b7c1de84f100b124e622489391252241400e890b11e623d467981a106721f0462189430f1a2e2a46cc00f013a16e473584f107763aea231c41d08c6200635280b888c7026c32f841d013a00b4224866f1002178446c87bb07a2)) (q (ReplayFast.packedGroup 6 0x18b472e8a90801b003c2e9800d1026003c27d841f0c7a00b44d685590882116c00686030d5e006c00c85c30cde170409c8675023a0164036806b1bbe07bc12b88291d820b2413e83cf16de2a741dd8bf4801b003c2e9800c8577273454e400d805a26b422d800d0437206c6ac40eb94622b1c5648a6303963c42006c02d135a11042ac841f0b8200640078139023a056c035806d09f6016433a845b003618f431d85c3017a371c3618ddf04ae1d4c6a482c104fa0efc7e380bb001a0d2c10d80eb0f9500b60168813057510ae2d6859085773c5c01642758e922b22016c2bb0c7a18ec20f800f09f602f401686af0d5a34b47b380190ab210fc17b85c10272046402c8dc50936174c09c801901761d6c02c807b0b8619bc75782751cba0ae400a852b0a5a182c076842b080a0ab477186b30eee1de414d88068d6724b44a98c31154e1a7e56484a18b022ae224dcc79022d09d63ad801b03e2006405d849b0a56005412082ab04ea0e3a24dc07b0b86182c0768ee31db20eee7f082bf92ae069e48d8f60805b003c2e9800f09f602f401680590226050c1c8402d8576107c00780bd057e126c25086bb0eb600b4359852a805b02f400782bb057e116c35d8ed9005a1ac4029863d083e13ec2e1866f16b2350c1dd82b90d3e04640d380648d3f33f429dc01312b50eee54c8c9d1fc10afe00784fb0576107c05e8f6708c237143ad85910232356421f8053057e0054304852a8577107c00784fb017a1a9c35586a907763d9c2308c7f003610fc3dc8d790d8a07c409c8119002a01643a582bb19090eee31e841f001e13ec3548f6708c200642ac843f0b8204e408c80590f0e14ec1dd87850ef61a7c73647878c7a18ec63c8e0d1e511d5651781cb14c114ee3548f67001e13ec20f84610ab2170409c80591b8a1aac31e866f1a8620ac29d87290ed21d545788583156d1d563aa8b4d12923d7479b8abc8ed32b347768ab08eab1d2460b8f7515551d265cf8af88a773b6400784fb083e15642e0813900b2046421f85c3017a19bc3a4853b002a0904155827d03860e643f58957123620f47ae8af11e322c1a29dc53b06251d263c482bb1b711bc65678aad17aa2bca362c7490f0a14aa35dcdc50d6716bc2c842e185c22a5234fc2411b71196e34b86a108d1180e35386b308d117f651c8aef14d6072c772445d9cba0e4a215c7cd085d107e300800e834f090c1cb400f801e156475e81a6883b1ed424a43c58be617dc00a43b395762b2c2c28a1c862b1fec4b28c5315220b1e16389a914a10c063768a94858f26a465a8a36857f18f422e82b99cba0ae402c4255877e095418082fb021a0d6405b42559a02219a0d3c00f088215640d385b8844f2d344a48f5d1531069e00784410ab2006405e81a7044e16fc689836d1a021fbc3cd863b0f5617d42248d130b7e3d1441085e11d863b042f0866f104617cc77f841d04aa1a94759842b0e5a266212ac66f18be180c35e42278bea003c22085590b7e069c1b68ba31a2602f411382bf105a00644db813300a634042f0801b089219bc12a86c50376128c7618eff083a3f14163834305f1095633785e10be6005415e842f06520d5c1a582551e410afe05e800f034e11041b682270ab216fc00c89b700a6344c6808ba30bc2006c224866f10560afc34e86b7153a06ec7748a98857f02f400781a70ab211041b685bf003226dc113805508d1095667b8e3e844f006c00c84410ab216fc4db805304aa04cc6898d010cde18ec31e845b044e0afc34d83151e7a276c6898fc50a66272454c431597463fb47e242c793863abc4b2841f107a2e9215fc75b0d8617cc00a882d057a10bc10c82aa844f116c00d8019088215642df89b700a609540998d131a0217cc00a82271ab1091676387f4844f1aac34a82bf085e1dec15581f1062a3dea0d3c5f5034e02f4007801b087e11041b682c700ae15642df8113048a11641e286bb0bfa0ecc1c584490bc23b0c3628dd7003202ec689866f0be600540f08eff083a089c3cd8fcd0cda0eac3948c430fb22a52113c66f0bc2107435d86c503c21e84303865b0556089c114858f01ea28522fec7ef0f360e3c129829f054619b2231ca49034228ba163c00f088215642df8113034e344c05e805907760b1a20ecaf915ce2bfc375841c878b20840d342e18fb23afc62142458c76117472a87ee834f17d4007844106da15642df81131a261784224866f034e09141e287fb1d86118c17084590bfa2a72170c66f078a17cc00a80bd00b211a412086a5153a0b8463c838e88c7044c1e285f3002a156405e8463071639741d684590f5e1b143d081e1057a196c15544638cde112408983c50be600542f08ec30ff602f4231805908b23d542fecf250839118e120838e85c3156400d81bd0f5e3654170441d95f22b9c57f8d6313510f162ac80bd0cde18ec31e869b08ba365402c83c518f20b1a1e2cf5505c30b8454c83af057230e2170c5e11dde25045c1831d05c20dae1d782b8863b2a546018a9685c3006c7c142b984820ae2122c1a7001e11041b685590b7e044c68985e1017a112433782450d761164170805907320b1e3aa838e848b003c220836d034e1d6c2ac85bf0226344c05e845b08ba1b0c2f98059002a0adc12082ab03be3ca20d3c00f08820db42ac8d130b7e02f4337877b0f0e) (q (ReplayFast.packedGroup 6 0x182c009419d8226016408c8255033a17e4483806908150866089805904a606762fc8066813306e435880bd001e19bc0d98ae10b22192c08d81190f361e7404c8399075e09d410c803b1a9e070c76c819d03be05dc26685b90b86095c3f542759db219bc6a982b9033b0eac3e0894312a6265454b40998f3a1e6c2c8811902363b64337838f046e09041358d5304ea36941c9819d0072070c26685b90b86026461a8fe104af255c48d825684eb3b6413a85a99e4a03521c9c5910232046c15ccda506420d44069427585360eac3e0894312422a5c54a8a930c321bb4367425582362d2c2c8840c837319bc05e86c3001e06e42f082550c9624fc08e8397071e044c2d485b50436316c72e42559db219844b1892112a6047414d825515e22bfc5828af90c32324c37683991c2d09563cd866112ca20f448d829b18863bbc194832103863b941158339146a080c51b41b98cde02f408e800f03720464005864b127e0e5a005c5910015047614d8ed9023a0e4c54c41b984aa19bc05e8275127e0e3c1cb8137043601640dc818f127e1b0c3ad82b90026109c15542b9801e196a13ac93f05363b6413b827515320e4c1c74275823a0e3a12ac0bd0d863b64007866f0c961e7413a8af115fe2c1457c8a990726095415c800b022601643058eeb0386228c10183991851197e4a98c928c17130c2d242b9875e228c24342558f3a0954005811b0226182c494425580ae014c2c882b90236095431d439387b20fbc40242758d860a6c76c800f0cde04741c9800b0226016413a865b1dd63c240e188a31e163bbc50d83991286254c3f585c30a7a10a6214860e8cb714d4261840d0a0109d614d811d00161e7432d82748017002c1c8465b8236044c033860b80b217e626385a5881a16e213ac27504a622221c9c66f0d86003c02b805307260ae441643939db20a6c08e8591023617e413ac79b03de09546f880151bfe262400e8909064e186444389e684ab2cac034411d87b209543fb83ef1e8d02f600786ab017a0dbc1c982751d1a17dc1b783931d1a182c1b783931d1a04642d28719023a192c3ce86dd0b760e442c881430e1516961ec8401135509d605e839306de09d42d285f70c75047649f811d0371169613a80bd07261aa4355800f0cde196c3d6864b036e06bc0f7865f02d605a433b83b718f20bc438584cb063e1df428087bd0b4a1e8232fc39306de197a33ac3591d49196e2fb836f0726196c127865f802a367a32dcb390dc21b9439485b50c7a05ac1cb463d8bc2004c6fc801113c61f4440588f284eb1aa413a8fb08c171eb432581b7035e182a233c16708cd18ee0088cfc84eb02f4354800f04ea1eb432581b7035e1eb41c9836f0c06182e30585590ab60192305c1190f4239ac2e087bd099610046bc44678282027a13ac0bd07260dbc35486ab001e19bc233879d04ea180c08c85bb081a091c2c886e107b21ca42514603802600547af44678c96119c13a44fb881a39aa233c93f0dc21ca425183d90d82119a251c941170625245a687f70df61e343784467927e004c1dd441f9e7224c2206c5d11f690e4e79c8392877738440dc43938e8e37ea1b7c4d10e8a1b7a05ec0bd05c31aa479e42c987de3a5a05ec0bd0bc23b64354866f1ef22bc45558af9159a1ce46208c1684eb001c3e08f2506722922137c4cd002909567ac8f5c844f17042798c7903af0e441ca82a104a502f641581d716961aa4355800f0cde089c05e86a9001e355c072c7ad0f42192c2ac81af125102f633780bd07b23cf47d8866f1eba25245a6825501ca070c12bcdab13a23b9a072c321064e0dbc0728e5e84ab3d744a08b8317f210344a48b4d05c22a4c3f980eb14662a52113cb4b0f361e7c32585b90b76044c11381b7035e01642638936844f24fc10d838f07b202f210dc27707ad075e415866f001e1aac35485d10baa01640eb87ad036e192a0ebc769152a3cf41138ebf14662a4a08ec277072502f60eb8f64805b2bc45fb8af8801f003c27d800d0cb6003c2e980bd001a107c016874d0f6e203c7cc875718fe1d6400785c3023a086c337844913b63f8c489421b813a120a08ec00d005a1a6410d409d8ab2005408c85c0805b003c2e9800d083e003c27d80bd005a095404e80190ab211042e08139023a01640ad82571672197c137826b08d21a947e2882d1fd610ba12bc4fb0ab211042e081390cea006408e815b0b863b04224866f08d2128c34e86a5122620b47b189b30f950956016800f09f600342e184490cde0f44234869d1a86175402c8dc504ae09d458e87fb18aa255c62988931352160c55a402d801a1a5434d86990c7a18ec20f800f09f6170c3378f6708c200642ac85c1027200b46028fb104aa3522016c0590ab200646ca8dc51a863ec46a4828d1dde250c4a98ee718623fd2006c00f0ba600b4409800f09f60034016860310520ade7d98a9c805b003400785c3089219bc01682b7102e206c6a48e4e856f003c27d800d005a175402c83d10b8611243378dc5102e206c6a18d4904af244c3e98af8805b003c27d800d08ce156420f85d507a2170423484a3005a19d46e386bd105a2fa43e5402d801e13ec00684670ab2107c2ea805907a217047698d730b8602f4224866f0232371462f8dc71dea1af43fd875b1a822c7462a852b12ae005462982b70ebe) (ReplayFast.packedGroup 6 0x1062073c29b0fed02661408ed900161ba433782f501321ac408e83ef07261c9426c84f509fe13e4073899f13aa27fc5788aff160e2c1457c8a3b14aa2af45668547044e17846b386b5140231ac4b2896305620714169891b12a600b461884710b9a2cda113ccbf07de16e43cf8559044e0fec49440e78016026417a866f05021ac408e83ef07261c9427f84f509f23b64374837108161784073829b0cc2310c4b38c37000e0ce4529822b03fa1dca205ccbf07de16f42dc81190f3e156463b8f43044e0fee21488a2844f0c9c190834d1fe1047676c86e9119e04741c9872509b213d427f82270b7217842fe866112ca246c41e8eef15e22be451d891114d9089e78585950a8a089c5788aff15f228ec52a880314d9089e14d8bf31dde310c4a189491282089c4a98921169a2ccc3f480eb073204bc5f085ed071e08dc1fd89e114a6211c52843fb874a0fec4fd89cf15da28dc5348af71096243c44382cd0d950fee36986cf087a186425e89f918f90e4e1d7825784e20e3a04cc281072602642f08aff160e2be460189651236095a04cc0990d850e4e14086c30eb6002c31c83930e4a13d427f84f9197e16f42dc81190ab20b2c2958b5487270bd4005866f075e09c41c9838f07b23d921c9c2f5050216a436142f5850220b2073cb0901ce2962140c7810015089e4a1894912a62d343f38f908297160c560400b82963f7c005420388020ffc009414b8016208c6a440bd8ba61fba005c00f0cde02f4005839305ea080c1e6890b0ab6046c140814b1bbe132c1138f3902d63a321e6c55904b50bd617a814b1bbe132c2da83cd044f089c63c8390879b3ce40b5863a8727362c12782750996134437081ad00b21d8c0898f390e310bd617a85590ab624a217ac25b050224a2101c00b017a003c10187ad0c9606dc0d7839304b613ec0a58ddf0996169c63c841f0cee148420d4203801602f433782030296377c2d384d3044e3ce40b58df10a42004c00e872f0c7a1ac41e642278296377c26985b10b4e132c208877e8407002c05e800f0cde089c4a48203169a1e3472187d115e61cbc32981c305ea15642ad8e471f3a093c26885b708150bd612d82811f3a24cc26584d1049e0bd40ca4227801602f433787c1044e15642ad8f9d09a216dc20983fa844f02f433787c10016003c12d82811f3a134411383fb035a13ea1fdc90500ca019c19c86030d6223ca113cf9d09a2192c3cd8275120a0194033803900763ad2101c00b017a003c4a08b83044e080c2ac855b1f3a13442db83fb0827093c205c7190dc23ce43b143fb8ab2156c7ce85b709a21e7c0cb866f120a019c01c88f7003a1d8c39786e10fee24fc1ec8da5072237946a64203801e02f4005822704b60a047ce82030996134412782f5835a1b8473580590ec63ce46924281823609545a585c1101a3ce426584d100b2119c0084203801e096c03480670ec6080c3704227844e192a12dc4d3088e1b7c2938dde844f09d43ce825b044d09d66c5824f032a134437082a70ec5096e3ce89411706046c12a85c107b23ce426887f700220fcc66a4227844e13446c78068844f377c2698065161e080e12384fa8017002c7aa40e795fa2bd4581872b0c32201c4d38a050cde039c4a989211862324c4b789bf0d9e04bc26f884f1122227411d8203169a246c4a4892f0f821dcc19c82810349039e3378919125a250c32887710f82123c19c8aaf0d6228fa072cbdf0fed002e00587ad017a0a6c76c8371001e19bc2ca864b036a03942f0866112ca258c4b3891b124230dc0738af114762bfc5828af9005a34e437686190d6a1b34367877104b6141426d84371071039e00787ad0c9606bc07385590ab63d340328f8281cf02f400787ad0c9606d436181af036e1e8420680e70236075c17a81b9813e1ef406687ca81cf003c07381d70b7e06e463c40e7801e044c2da8c5b00b10396005800f0f5a192c0d781b71db202f4337827515fe2c1457c86ed01ce1e7c2ad80e481cf2c1415c892901ce0ae449485c3044e16bc3f3844712ae11ac48d802c84eb06d436181af036e09d41c9c5590ab6104a13ac2750573046c1138b4a84eb10342dd85b9022601640dcc4c709de00f401384a6801706e435880bd05363b64007866f04ea002c1ec87f712ca258c48d89531eca0ae41c9864b035610345a583fb0ab2108a1fdc40d169616ec2dc81130232016426384c300ce180a1c9c79d081a16ec2dc811300b213bc3e58f61071b05fc30742b98366192c3ce8ee7057216ec2e183fb1e4a30c455d42b987120e3413e82c11ec109d676c85e10cc2259448d809904af2bc45558aff15f206766f98acc813316a46a4400b8372003c04c819d001606ac2068b4b125208662ac80e78b7616e408984c700b1002e325879d001609540898119081a01642dc84c70986039c494419d81322bc457c8619017a2bfc58286ed03721ac414d8ed9001e06cc57085910c96046c08c879d125206741c783af1531067611b82410d9e18ec08784cd12b216e42e187e6813306e43378099033a065c0d58219072e0e3c08d81130732086c02c82570ab217e212bc9050a8613c210cc2531e9a095410c85bb0b8213cc6bc421984a63d3410c419d813206e4358800f0c961e740058113023201640ce8275032a076412b42758226016408c824904af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc5c0a1428d836a1eb422a864a8287103c19e828d01323cec017800d0cde1b0c0a187c10652001c5c48d410846150c0bb831f036e06bc79c8e3d1c820e1e1c386e08a871eb42a1431f879a05dc0f281af063e119e06680388847144c6a3872f0f82108c609896512ce1bb448d8c370ee607f44e844238a26039c3308d4707c60f842ca8c130dda128c1fa85730ade3aa41bd8c1887eb27d44e28bce82ef1eb4325414389123cec2118d4112822e0c3d6800d02861ca41fa83cd0c961b8436f81b7035e33e4265805902ee019c7c980b31f4505de3d6864b036e1ca436f84cb00b206bc1e685e102ee1cbc2068e6708ce23da1fac7ad0c721c447818cd482ef1eb41e6864b0dc21b7c0db81af19f2132c206801d1e9a0fd20a1c94117061eb4006866f0fee1fd41ec83e107c617842af857d0dd20f3432581b7035e390426584d100b205dc088855b0285157e2f087ad001a2a5c1a185430f5a0f340f2864b06420c7c0db81af0f3e10346e8801c884725045c18949169a250c337829b01ce19841f083e30846268c5018af3147a2bec69c861917ee2b3c2bb862305b6232a211c941170619841f183e10536252461b84890cde108c6ae857d0dda157c576457d9286254c69f8949186e35744a08b8318e631543b885090746139459688e311ca214c4b68b3c8abf250c4a98d3f07c60f844a08b830dfe1bb44e78997159233a44298c471afa173455c4423853625245a689430cde27f44cd8a3915de2bdc69c8bf7159615dc31182db17a1103e04c8f8e87eb119c02c428d867a1eb404c8f3b005e0034337840f09121ac41fa828d08461f041948bab0afa157c52e457d801a1eb433787c1065217742afc4970a8718e43888d82892f1eb43258497036e06bc2688e408a2b02d417c44978f5a192c6ef81b709963a92211cf3b07ea25045c1842315e62c0464c8a6e884725045c184231f4e14543f9849714d61cbc53344978e5225045998b83128622e44a982d51912125c37486d918aa047c2a1872f0e6e28d455b83330b9605544c9454394723ee4577449785aa25045998943117220f43d683cd0c961b8436f8419036e06bc11b8cf909960e641c28f4d00ce016407b80b3013e0bf405f83291829108e4a08b8312922d3461b894312a60acc3fb87f5144e26c44bb89e514d6299c1f08d271a72108c6398c550ee214241d184e5188d108e5338a6b13ca25dc4d887ad0dd21bfc1e6864b036e06bc72089350996020c02c811f10960834004836f8c361942146ca8514fa2a045148a5b051a1cbc44387c10f2a25244a08b4d17062ccc1b743f58b2a0a6c5fa8423092e1f042a1896312a60fd46398c550afa29a45338a610c32157c1bb457d85aa0ccc51a8a37145e157c5e843f587ea0ccc51c86ed146d150e14d866101ce0acc1f083e314d226c44f28a6b14ce0fd453084a309e3160c5e744a38a121444497891b17ed125e14d8943129225044a98921186e2e0c33080e7056629a44d8897713ca29ac53383f50c32324c2848372884729f45408a2914fe3c1c52d440f867a0264017800d0cde1b0c0da840f1fa61eb40da864b08461f04194845488471eb44a08b8308aa0d5c66a8c6c881f1eb464b8f3b1fa60a6c2078af315f62ab45808ae314de309c4b2891b091e2fda207c5951e763f4c14d8f3f07be0acc4b38ee7081e3c9461b8abb13e2261c68d43fd84c608320f2cb81084607941fe44298b0610221b7c9b513d229f45148a5b0e5e221c0e58db102aa1fd430d830f0cae15f42888c10867b02640178fc5062f1ac47bc42f585c216340dc42e1948e0cbc52f41b994920cbc530402f85c20bd43848099001a00bc3d6864b036e06bc72084cb09a6016418b89290ab6044405981b90f410c5e006802f0f5a0bd4384864b036e02640d786a90d5619bc21480070f5a06bc0db87091c82132c269831706520cf41b7855b0e123904265805901660444624809f063603342788a1086df24dc7528900862f06dc38481af1c82132c02c84d30f5a3cec3e0894117060dbc25187f90e5217843708cf9092e3d3403381438b7631240598143013e0c5c17e436f8e123904265805909a61eb41b783d902ee0444059855b013e312427883171f4a2a22278c7091c820dbc3d684f1189105de032817689e3132c02c84d31c7605dc08880b3013e0c5c17e858707822a320bbc93700ce0d0c0bb44299c82134c21487bd09b613c459a8d1d11e513c673387a089b735343d04467822216ea214c8c90ab63f1a017c6a9005e3ec220cc8bb12ca0dfc3fb823719a500be04c86a90d563f4c20c802e8847064c5c0441b873e0b3c1bf4419831a389a209c61d0d95104619c833d1411102e0e48d3285eb1aa479e86a91a9e02644ed86a90cde0bd44cf89d513fe2bc457c8aab15061ce430c8f65159a305c48c8b4d12a624844b38ce906e62a0c4ff89d5133e34ec63984ed0dee311c2e68abc86e70e841d183730daa311a1fdc34315310bd63548f7885632c44199802e851b28a41998a5a850311b41f18bce801b18dc006422b873e0f1a0e2ce5d1d1d026600580990db21c4c3888281022620b472e840d038a32fc2df8559072a093c20d42278b7a071636d8394823b32bc3e88a9a81330264140800b0c6a18e4416811d0e4a015427a84ff197e0a3208ec3ad00ae014c13883931b46) (ReplayFast.packedGroup 6 0x1284017c6191be624645a689531242259c6498d610d9d00b6376869e801b197c1cd86ad001a1e9c36a802d080a1dec5678aad0db216240178a20880b197c36a839b0d5a00343d3802d0ef61b640178edf0cbe1ab43b4802d0f4e00343bd86d9005e10143978713081a1ba44ce866f09b629d452f8c27151214b40be860e89b71ab40178f050e5e1ab401786af0cde136c1ef82d5184e0acc03c852d0a5e2594307817d151a28ac545897f1372283c2a38331164d136e3d38a5d09b60d6c6f3402f86c202d40bd8eaa805b197c3b486af0d5a01ec00687a70f3e1f1c017802d0a86192c0d78e4109a2132c301805900d6019c09d80b30222365c06b809e8ef7192c0db81af1c8213447c686038ec6180a3b4c6af001a1e9c3da83491892150c2ad85590c9607940d7803916dd1d7e2288aae87370e6c762865e8eb3204c32f474d95822abc2288f5087371d341cd865e8eaf2b2c55d858115511d3632f88130e991d4e42087e68e9b197c36a88290bfb2a5c0fc8a9c8b2728e453585fd0b251d2e53d8a808dbb1ed436e47498baa02ea38fc58114251c2e0c7803a8de335d451846dd8f4e1e8236ac8250cbd195632a8a768d9728b45538a9f14ea297c2a38d9b189d1b161958a548d8706cc13e46bd9236195a32fc00b1036197c54c44e9998a2b321b9c4e906e51aee2938523088e01a2359c6d90dae1754359453b802a004429d46b3821a16f2355c17b0c1d1a7630d84568d2b18644dd467789a2251a32fcfe3001503ce0af816701e517f678785fd14d5196e160842e8c7b1f5c74c463789e61702305ca770eaa2fac530441b8fae106a301c6e119f2192a2fec2d5119517e67d58c3286db134c1b645dd8f360bf22ecc559129d175e29e84a68ba70104473889f034916a61238da28017002c4118d4a8b4f0a7c0c981f48afb1f74622400b8afa2b440058dc702963bd22bec57d0016371c1088ef48afb002c6e3857d0a263bd22c7ca190b162b1a2becdc70aca002c77a85830abd15de1278194827704ec09e82fc8acb2aec0fc8abe8abf2b2c0fc8ace8a2b12c42804497837606441e4445585420e4221cc91f1219108e5d88bb30aca232a207c017016d101e3ec889a87f71c141d08c72879b132c6c543cb84aa388c00843c9877a132c37243bd9c6201621bbc5ab1b890a1e2c189f4850b31e46d04207850e1bec142828f040d0dce276862c867b163c510431f8ba21402146c95317621c0c6c384e918a90a064158a8a844b0e9c6de422384da37620adc4530e0618b20a1c5110aee10e423a407d82b604cc03e40f5834233fa05ec96306ee197a038ce89064500b602b8e76801700b44118a9d001a00b4038870f0f52192c00580bd035606cc11282231c82175c2658d0f00b204fc09e80f50f9502f6006802d00e21c3c3d4864b0286002c411870f017a3f6c13b870f035e0f242658e4080e300b44118a9900e200b41408d490f520d0c1e182fb0c7206dc2eb87ee850300b44118f690286002c01688231fb501c60168fdf0286002c016800d0cde01c414081b5063e0a3438e431f836a1ea432540bd8f5202f2140c0710286002c016866f05021c7431c828d8796208c14d8fd512ca20f43e08f2706521452140c29b0f52174c3f783c31fb229742ee87c084b72a041598a6a80e300b40a1800b053619bc41183ab18763f52005c02d00161c7431c807117fe02d43e5417780da17dc6304071805a002c38e83bd0bb2044c0a1870f0e3e1ba433780710d62096c1ca8391046e0a841ec8401080e3d9400985f30b7a12c40bb87d9182505de14d817712c624843698c1284b73f7c12d82810fb22bb2140c29b04b61e343ec8aa714a229a419787c112922d345ea8ac884b7096c41183aa84b71f045c2817680e300b4005871d077a044c0a1870f05361ba4337807115e22be43ec8619072a0e4411b83d90d9e336c0cec10f12cd01c60ce807107222fe41ec8f5a833b0a6c777894912822d345c181770f1a1f6451b8a69181e2bb20bbc0e707b20e420a1c821005b00b47aa40998b9a172c590402d828600b43588fb0805f134c12d8da90b8204e436c402d851a02640a18a83005e04a452a83fb028600bc04c8a83025229543128e4b005a00342a183cd02ee06dc0d78e411252132c02c80b305fa0f0454c402d851a050c578802f15fe2c1404c8f3b0cde165457c831f0d622aac01687ad036a0d1417d839918520672016caab15f22bc457f872f150627fc4ea841712ae254448d8b83005a37cc33087f717360a0218fc02f02862c1414680991e762a0c0948a550c4a392c51d86c315fe2be43768af10c321cbc3378a9906860c7c4b18953124230c464986cd0b860e641bb84b105fa15145d1431f959a122457f8af90dda2bc430c872f13fe27544cf86610fee2e6c67485ef10ba2af44738547062e24644968d39005a1dc43118b2d05b6172c3b5431792a624841b98c92851b050c578802f15fe1cbc04c8a831e7600343378a6d07be0acc4b289631236254c45c890f062e1ac418f8efb15320d5c146431f95062c1457f89ff133e105c52a8fbd1a7e1b1c6ee8bcd083613b43748127046e1b84372884f09a222443b1827f04790c5e0a18a6d15e200bc57f872f0cde026454182b312ca30241ef8b87147604a454c81cb14aa2fac1948331143e00342a184968287)) (q (ReplayFast.packedGroup 6 0x3e4c4b188b912a625944778c090f2a322430e861b12fe26e44f58a5d152e1064062882f0012233c2e585cd109510663c9857f0c9e3872130c57b005e17844128f9312ca246c20c87b506922534130869f95121604546426195622aec1308a9e883300bc2f0857b15162a342a3841914b9180e3b48c490e9a02da2fcca93103a17e22fec7d70fba2c222fcc8251f5a15ea2cccbc3152115ee01785f5153910663ee82d518590f3e358851680b708d4118829903e9003651588d914b9002e2ca82dd001a17840138abd159a267c4ff8af11506151c16785f70be617d431d8b0700161f7402d8823160a0e7c4158aff0e5e0f1c09487f514da0af41a5896512c6077c116853f12a6065c1e78fbc80b72a64013c00d00b603ac4148026868318443014027903a2a4c2f085f515161e5416e86110c32009c1a08f6b0252180c35787a51ade3e4c4b1895312ca14fc16e839f185617e43748645032e0f3e2b482ee8683180c3d286a70bfa3dba013c5e10bea0b741e787950be6209454e8f93025225944b186b90a7e254c30386010c0a0d043d28a9b05ba0e7c2fc86e90c86191422f859908b6065c0d981ab095a0bbc02c8027014204440a243418c222a4202dc39b001a17d42f0805b14f23c045438a77103a0d02130c72f04c10d0634f8a8510160b744128a810e961cbc3d286ad0fea259443a857b0e9a2002130c67b17a9016e00685f50bc220a45458a8d0a8e209454e877b1f250036017800d15e2237402d882b15fe2a0c2ca861115ce18644118b05073e2be430e861b0f1a0b3c5668abd0a8e27544ff899f05ba206c5838d290e5e000c1e38f3301b609843748ddd12ae254429f8b8319d22e6c3fb83e318e2215c41988b5014e0d04175426184c216542a389ff133e0f1c5368f371b5205fc1a580430c1e22945f48539019e024c6ff8e371d35098620682c10366201c79b405b91ba208c01788dd15060b3c5668abd0a8e2bc458287d7073e21943cc887512a2228443b82610832206c58387e90dd2016a479c2c10366201a20cc2dd082d098641588dc80b72594541839f0fae0b3c4ea89ff133e0b742ca87e91f7a089467484190b96311c63883e304ce0984438805a86cb15041b248dd805e2a6205ec6ed0179233e69f88ce8f6f0b343db48d98cfa2442410c2d3104100b63b2802c8fbf1eec5fe420f876e083a18bc7d1062d138e69884e2817b1f7c05e44198fba1062015cb5b0055233e3eb8d7c8797046c1e548c996d6281a460cd3118e906363f8818c913b1f7461340b78f3a02da08bc7a7022d226e00a8ce48e2b093c38a4887828239fa433c6db1c1d216e12789ec908f19cc6e6400385ba000a0e6c61d03991ace2fb86b2908305ac7be48398ab23f42413c2cf1bc120862a6885a805b193401648198f76271a40bc2cf18d114862908b4a90231f5c5e6480f8f762c62405c7f11e7511062208d0a8aaf09ec2ab480786c634120e6c733039a194a402c7311645200e0438d5a805f207401748018b0a28323ffc7a50f411a0e3ff86830cf628e23ffcaa90cfa28b23f7c7b9036a08d411882bd03e900be414802e8f9b06d47cd47b9835e36123dbc0a9065a23023c2c73917a2258c62543c78e5e0f7c3fb89631172254c4b2839f078e17342e58784805f00bc54d45fd8f6e1ee2017c5fd0f4a003401787cd0f6a2f123e6ca73001a17f40178813104a2a4c54b8a8d14ba2a7466a82b312ca302448d835f145619f40e58e1d0f8f15d432b435f86be145a017c5fd0f4a00343e3874d151a00bc506858514ed00be409800d0bfa1e943e3874d151a20940178a490b0a2822017c7a50f6a1d343e6802f15811f365cb81288f8f20944098a73133a16547d58a93152e2a2c4bf89eb151a29745228a9d19aa151c4e68c6d078e25944b185cd0b96254c45c878592de3774590886f11161e123dcc7090c8619147b38d1e8f6f1c2432186451ece06cc0d58e408f533f2467c86e48f130d844a6478786d225322fec829153620a42fe8a908f0b302416a8c6f10ea0dfc04686c903a238723c0c6090f0212ba1e8c79f0b7216ec1e88eaf0086257c30684ae8bfb2a4c41288130bf91e06256843f09051dfe1968a0e8efb2a342c28a0e8acb159455a477b8afa258a3acc27700b102de2ad85591a561c2c6334095812a04d405b475786d21f3a3a6c7b51b6d003632f881d00191cae5528581156d1b562c08ac6801b003432f839b90522a4a006c65f1026003432f839b0d5e1b54377c8291f151b2e7c28a9c8d3f160453a46039546160456245939d662c0a2c4c74d15d5152e580872f1611136e0368ecc89432d9c526446d89fe1c9a144cac115a200be2c28a22805b0a6c3958afc801b1d6432f839b0d5a3dc400689db0cbe0e6c35786ad0daa19bc2ca802d051200bc5508aa70c321b2a017c02f01d720a4539402f853611b426d802f159203ac60384a0805f00bc24a44db8dda12564148a9488db2a0457b86190b2500b6016840590522a72016c7b513b60a6c3ab802d130626f44f78a9f14ea2a8455385470c321bb405e87f719d20f6418b849512323322016c9db0eae0a6c016840514f2262c4e28ab114622b2430c84a112ca258c4b380bd1236248461b854d0a962fdc69c86950dde002423688dd097912863fa87f71736128c1f183f4880b10142c08a76880b) (ReplayFast.packedGroup 6 0x20740b08def0be6095424384d102ba175415f840c890f1804303860308b6117c320848700d1180e30186488c0f1914301c93f071d180630086490c861da410d460188b6117c03485990c8a121e24387248b3324fc2c4c6030435157e397887682c317dc08c888702ea0582250cdeb0d5a010c1b484a100d6365c303825501b23c4a250c27303ea06ac4518d0704690076412801c871709241c590010b7d0e2663c83890aae13d42de411787220e3c089811b0446045a24dc7d10ff22f746394419864e33b41cb434184f2126a0bbc11916962dac0bb85650dc10b163e88dc8845f151c46588ad061e03045074219805e0e5a0d3c06b00de0a8c6608397071e08bc089821a805f2d2c12482410432019a00ec7bf003a009e013802e803b20a40d3860100390afe12386d90dc9069e00e85e10abe0afc162801d0bee17cc2f0881d113609841268d6f1eda09741a08585034e0d8420c8c79077a362413c8d808833015c26583c90dce1ba45bc891d0b110d0620c8261023a09743e889650a8e314c25082cd10ea0d0454942bf803a178415f855f9ed620742af42bf8f6a0afa162c01d0bc220741628f6b0abf3b642af42c5858a1ed43cf881d003a17dc2f083cd11423d9c2da8997082a3ce422a86e907323dac2c4c11d12c6254c6398f708abf1e4433042c5803a17841628f6b0f222402162c01d0bee0afc3d085590ab616cc2d8893716c62de438c42bf803a17dc2f982f71a3a36cc2d98994803b20a400e42918ce2190c27a805884eb1f44072425d8abe2b1a0d3ca19143a07e450b415d9b522d2c7ce880b0b79007640e815d003a1ed40d382611ade16243cf825d0ba21034123827516f21054406899310ce25d213acda11af2155c2d786e484bb2d2c2dc8ed11cd60b14009885b083e09dc13a41a7803a1ed43cf815d103a16640d38019023609545a585c1082a174403784d6834f20740ae801d0f3e1ed42cc8ed9057e16e435d87c3034e2bd45688291155e2c0c57e8a7104ba29623e1c01b035e1f0c5b241a789622a6c76c829b15262a5c54a86190dda1b340d389228d77207400e87b502ba1e7c2cc82bf0d7624da15fc5c3057d097633d846f04b9241e0db849a857f2a6c54b8a95057e30c235dc79f1dc208643e186708b33166420a8f390e2613ea2ccc3cd04aa36841428599126e1c6408986d9043634b22ccc4d31b5210342ab8dc4803b207400e89828b1302042c4447192a22e0c66a87f6858b30942698da90ba211a44ba85d90d760b12165c3970492064c2bd8dc308e102062cc8a92803b0574165840d120e007420a87a11e9a06b478a401d903a020448383d9059610342e882f70ab2156c2d6801d048606b41ca85571a59241e165840d08561e82165c081059620741ec8ed9153a0a6c3fb8791834e259200ec5590a8a399c4848907003a24ec499890b005a1e14237867b0f210b2e3d0855905962d2c040875b02ba207449b897d022616dc4cc838f0486092402c80130a6e0c4a4ccc39915362a5c54a82bf192925f62de8591072e3d9c12481910026357c261872488c32f2c4be835519d9020604085d5081a1b641bb87a081032d2c6d487a10102044c2db86d91f3902063d083cd1b5211845a5815d0b7a13440408995132e105479c84550db204f609e860e932f1c641428591072e1b6c5a14995932a080c49b49958e3200e44be415d903a04640ae879f0b7617042e185d1081a35e47b387c30ce209846b789931db21fec15f87e6932720341238557072919c632482790c85162657a85890ce22baa277c11909de2daa0aec81d02ba260a4c4c15f00da3c7c6a8860e93071a7c130441994e2106453348878bea046412a871900c917d6035806d0be905767f7806d02ea260c0ae807b131203cc0b3836101da221c05d8b4b0ba22d624c4c175023205860b68591081a0584277c60f09de05da0aec36902b9260e036806b0ec60f34040860f0baa103436c8e2e883b046403584010af60e5c2c882550722033c20682191fe201942b2819302ee107402a83d692db293c52c8a571c3229324adc05500a61c9a4a7c26f0b8124e627f8724926b06fc1c7493183be08ca22ac455072924a64d782728d071a0c5778a350d262a92489c5c11c0a16ea488c91b19ce2a4a482cf9517ed24065498407152923de5498a2b152a072c76d48f587fe100444d41c184ee070246ec7e30fa2307c08e48d9853a08ca45ac27b07ad1e6613d87989143308440585be90ef30343fb46af97821faa1e6c3cd0d5d202e08986d88d5f1c4426586af1e86377a400c36712990f3638883cc84c3098455b47998e4e11b45a9476980aa1da23bdc7a70c8a192427e849b0ed3014c39247578ab63e1a179c1af0aed0ae615c811b13ae075c179809e8e9731e402c811303ad1c7e3d383610d4d1abe38884cb1f92377c6108fbf0982170408d8f9c86bf1abc1af46a798f2362417e81b7016a0162327c59104a511c63da832086df11c41b7460382260e5a2fcc6b90ead17d6269809c8af71ed41918b47064d1596269824f00c9157e2af8ac488333edc53742618aca2b02017c82914e6382c52285f9103a2a4c01785f504c2186441284190f6a0d244a6857b151216043018ac88af71ed41a4894d15622a7c78687690e9a1c7a20cc261104a00bc2bd8a8b151a17d454d82bb0bc2))) (q (q (ReplayFast.packedGroup 6 0x2a5c4a986f918e500de0af816707b2009c01b807b077226243a480ec87733b8c54e87d10fee258c54b895318e61be455a8ac5149a29943db8a1681c7009c3d9827105fe057c3ce801b002e038c3598d8b0c8a190c2d5818f0c1e126433543b3849e1ecc13882ff02320e540af879d00362d8c33286670e2a16ac232818f0c920b1624c860e84e3221c138421980fa093c40e80270f6613ec029821907b20bfc1f981190b760b141ca4219910e086413c85fa80fb009c03e86a1076615642ad8f9687673af403ec81d004e1ecc180807d09f60ee424383f307650ee617f8255043200ec38984d3002a1d444ba43b3804e1ecc40e830109f6014c12385f5090e019442083d90b520b162e1839916821ca454d82c515390c7e08d831f16950e2e02a88a886cf0d9c4aa438789a21d3c5b143418a46147c3ef424384860e5218fc63716b10c262ac855b19990c062ac855b00750bfe04088bf122e199a165c45507950ae61548760833b1f640ce42b78e5a1f643758613033b1b340ce8c4a807700ec01e866a855716e42dd81190102110c01e42a188fa2e3a144c47f16510a1610d85fa84af335c553421984aa221c4538015002600f412b40b98cd619941538760805f009c3d98ccd01721e840c08761043200bc40481130b6e0e3c280875884e32efc3a8801284af3a444b042278e5a2ae20f2c66703ce064c3608d9083031ecc671896103261b02040c66b1982199201bc6a30f66119401b808082ef1a5c3d9877b035e33320b0c47b08b61762071c46501c62d920aec5230a3e199208bc6670a4e19aa071c70b0cd50206232803b0cd5009e4098829104a009a03ec0570ba239aa015c04306d23c4a013c01d0f4a038c00e87a3153500763df8027105220940b0802b02ba045c040801d103a06043b4807d18f21c9448382711b4501f600e802b00fa057408b80810302207454e8a9b1db21ab41ec85d10a7a117c27a84a5197e11ac0f2879f0b7217840bb41818d5a089a0bbc0e712ca258c477891b14ba2a4c0bb81cb030227cc57b41818cfa23da0bbca310de228dc2bf89f306122f42040c81d02ee02040c08c790e4e014c2d48340830317442658b6b16f2105415086e682ef0f340408713081a0ef412686db16d61052040cf39101a02041e48415081a156c2b28b6a822f01f40158177022e0ee415b417782ba01f4015801d0d5a20740bb875b1db2089c12b853d08be12bc02281811539095e63c82570e49089e3228643035e06dc22f874a8303089c3cf86ad0e3e0d8402a80570ba214f422f87b903020a4432184a503e216e437489d30bc20f14155823705361fd44b1892115262a54137c6190d9d089e3568789129a079400b855b0236164415c41e5903a1e843ab81af0ef505de1e6828482bb01f4015801d103a1ed41a4841d129a05741ec83ff11ea17cc29c81770eb61fec76c826f15362a741a480e712c6254c7a48c550732170c17d82fd0a42183c38584b501be2dba0bbc5f306921ed436e8db309a2156c05b8f431f3a093c1c482fb072a0bf40c785ad16de037c307415d8f6a00741a4894d103a0c84191811718f20ed42e8853d1b82369c17f80cd01be183c2f9889b1796079422c84c70e420c7a040cf39101a105420685f71cd501f60158d6d153a0d7c040402b82c201f401583d9003a1ab440e815d15362a743e881770512039c2e18963152e0ad44a9841500de0a8418087e90732368c301801b1e2a120422a81ad0226016429e81ef88be12920bbc3d90fa205dc79c86e90db2044c0f7845482ef1f441e683d9082a01b42fb81190ec605dc3748713081a089c0f7c39903dd057600e807d005605742cc42b58bee057c277428981ce258c4a98a95084231520f7c47118e505de2fb880d081a05da0aec04306d203cc20a806f056901f640e82b7003a07bc40e838b008a00ac1ff84010f6a0f64356815d1db20a2454e804501ce258c4a982cb18aa170c6f785f30a7212b4307851f00fa16f2165c2cb0dda0eca165c6bf15710a265798b0916022bec6fc8a3d0a7219f4256846b120905766d98d1d05121c4c2068def0be613440ae42898c8a3e7449f838683df00746f58161903a0ada071c081153900ae0b0802b103a0a22015c0e300d601bc015816106e2007440e81ef056b1ae402183691b2618346cb426f8a7211e4137831281c7038c40e816105133b2c040828881c700ac0b08371003a207407181ef9536020415a40e38d72010c1b487810f9e09cc1e88f5303e900ae0b0801d0f6a00ac03580e303de347406941ef80d601bc41c82f683cb01ac03787b5049a36cc1cb811b08c21e82071c7b506aa34447a682f680570e2c3da80e3103a107444d85f30a720954069857b064e044c03e81ef1146063c0c983d70c1e10ac01540e387161ed43a68355103a0c84191841d03de26bc451818f0326033416585f30a720e6401581130b5a22d430781e5001e038c3fd8a911db22a74253829b08d62a6c3f4891112ad10762fb841c82c305842ccc77d151512863b488b4890f17dc443438b8f6a31620b0c81d003a1ab42508161090e01bc30085990032046c22a8591072e0f5c02a840d09ae0e2a2ccc60304920e3c1cb8599022622d4322460180de09346fd82a70c02222430146018c021bf2301cc8708b6019a300c5991dd5121e6f581f30d5a) (ReplayFast.packedGroup 6 0x28e19d82d301450b7e5d88cff03361bcc4a9861318ae2fc41b982df074e232c425855511f50b1e34c8642856b1ecc34b81171cc50aae541882714a90aa61508f2e84e309c455e42a190263c5a14fc58316362b1a14cc0410ee1094637f896a848313443cf86770dce090400b8250851304140c28382813334fc04c88ce850b201c0c781f484fb298c1978a4a84ef29ac1978a5284db04141c1425384da094a124c1e31d39069e2c189c48097012c57f824915c9012e4c8804b1475064e0c98aff15ca1a2c5544193834e064c55542719556114457341a78d0a069a040c697010103a635180e884330d5c15e81e1043107960f28aa50d1e2bba12bcab115762a7c41a8ab684ab1e0c14b86e084931a3451c424180da1344701422d941638b450441b3836608b2117c6990ce1085e1b18216844f06bc3254221971a1f020dec1bd0da5086e23d844684331a9411641e58cf219fc55441c186ba145a0dec78d0da1069e3478aa283271a1c573418183c23a720bbc4430cc905ae232866482bf1a246ce413d9252330446c40e98ea234f2071c1e306a62454492409d8ea21b9a01ec36112a900464098010805f1f4460f87f4802320a4412801080571494294866480232074017800f004e1ecc00885590b6600ac01e806b02d60e5c38c81930ec21dba01ec7b3002609241cb82ff05521a842328b5e80570044017800f1e9a0272008c02f001e178401387b316ba00445ad87a5007a19bc35186a101c604640b587190055038e01387b3001e00bc5ae801116b61e9401e86a10d4619bc2f0801301c600aa01ec03d00d604640b587190ec2079201ec2ff002617ec12480e30b12069a008c02700221a5c017800f007a0274071c8a70ea2093437385b50f32115204ec5f71bdd00f6007802700221a8434b86a30cde2d742f0802b95222a2c54e802b063900ee37c8a90806f193c1cb4011804e00bc00787b30bee020417f801100761ffc01b403b8ea20934373888909a600f2008c5f7078a004401d4037804e1ecc017800f0bee0bfc0408b5d1f02011c444803d087e11ec22180e3006e06f439087fb1db2003c2f0809d15361f9c7a485c3073216fc13e811300b2181428040e3853a0a64333409d92ae25446298b83063a2b045818afd15d620c45574047853e0a8c3334037801e009c2fb87b3005e3e0417f808116ba078471c82a3111200f423d82a3126a011a017c5f3001f2094414800e80570c542288a88801f009c00786a10171003e015879d001e006c00b8027005e00dc037806d103a1ecc08b81dd03d2063c0c98415072e228c2d6809d02ee1284322409d813a02e634f8a8a813b1ecc23e85390f9e37d430780e9008900ae414802a80f7089c55d402b804e2d6c3e48027005e003c5ad87a51c16006c01b881d0f66045c0ae81dd03d216e424180e30a720a82007c829004e00bc7a18b5d006e20743d9802b0d2e1c840078289199a1e8401386a10d2e1a8c337881d1c1609545a583d90b862a2c03d8f6d02be2a2c3fd8ed915361f9c4ab895118a62e0c163824108a20684516407b8ff63b6454d87e712a22e0c3fb8a9c80572074013802f1e862d7401b8ed900de01b43d9811702ba16e42e085c30ba2046c034847f088e112401581ed05ee1e9454d87fb00f61f9a015c7b303c603643d081e303863b6470587a508d200ac5488a8b151a2a5452e8613059a1dfc117407b92ae314c5488bdb058d00de1c384d10e9e19dc7a185a4805f2094414809d003600dc01380b90d421194017807b0bf601ac08c8761072a064c671407b831e064409e8ce2805f027400d802701721a842328037103a1a5c3fd86a30cde005c76c8399005e17ec035876103020f645458a9b0fd2255c629807b18f2174415a407b80f6057c667875f058d00be1cc8219013a006c01380b90d42119440e80370d2e1c843fd866f0f3a005c76c818f04ee338c2068729057200bc2968a9b0fd2256461b8771152d02e604e8037004e1ecc05c81a70bf601ac08c8761072a064c33341a7831e0644333813d85720e3a05cc2190f3a009c3d9809d003600dc05c84650f9e005c40e813d034e31e41db82f11ae2174429e85fb119222bc25741a787321ecc0d381c10bf601ac3b081e507b22a6c03d81ad999e2a720d3c1dd1c721d8414e8b93057208840d3413d8036005c40e802702ee12843228643035a086c24c840d0279086604e8037004e3af410c424195161fdc0af8cff04ad086600d89130232004c1248b5d103a1ecc17f838f1052006c1c584d70b7217042ea81190509027601b80270f660c2475e8037103a009c3d9830101720c7c01e82ab087e110c23d840d013a01ac17f821904e220a440e80270f66103412085d506020e3c01387b30cce2d7410d87a11c16011c071832706420d5471a4047853a069c1168369008d09c63d2867084332d743d981eb03c201f439081bd06d61e840718e0a82bf334457540e39db22a2c54b8a8d0a8e2a4452e8581059a2a9c2878a2c80fb1e946434037804e1ecc03e80170036038c3508465006e004c3a88960806f009c03e80e30d421a5c351881d04e2080c127801b002e04641f9839507321c54394865d006e06541c483b5092d038e013881d00fa09c412787b304320bfc1f98119072a0e641d9872901c60f6454d807b95222a743e887f712c6)) (q (ReplayFast.packedGroup 6 0x2744a98b4d07ba0f6c04c88530e6215ac283865680ef01dc53682d507be027203bc72f163619e44a189491282096c6218953169a2e0c03b8d7f04a234fc32b86fb056625dc10640d7813e25ec4f48a83150a2a1c58d86790e5e250c4a489411886096c4a98b4d170635fc3f482510cae0ff437d409f8bfa2674542409d861622c44a58b1b0abe2c1a00dca7715762b042348a61156e17f416a855e80271c2409c800f013e027426886db0036004c0f382a1032a06bc0d58fc48037027436b84d1013e006c389840d0db21c44384810d02e217dc71d8e210f3e398c0c780d716ca1924162866481af1a6473e409d813e04e4389840d001e027406b86e719b2044403685f30482396c1c541118036004c7e58e6281af027c3a786b300250276125809c813f04e404f806502c20e2a04fc70f054204e4389840d001e1b64374855b022216ec76885bf0bc217dc36b809b013e1e6c3d686351c260ad204fc7130db204e4387800f0e221ba4088840d0ab616ec2fb82a10bc234743dd82b50166027c06b817b0cea051415d839905962c1424d8b06859717841508d4109363cba15acd43072e0ad42c18a55160e2a0c1658a6c856b29dc5248ac108d20ad21cbca4b15a2298c53c82cb87be0ad61cf849a82731e9409c855b16b6009a09cc713081a04e40328da909a60f1401387b30d2e011c04e413982721e9400786d9021a009c3d986970f4216dc165874f1cd2045a09cc7a50e26103436c82b50f3e009c34b83970b7a134436b816b187a314409c818f002619240b882c4872f17dc2f985b10597026c732809c856b1c4c20685bf1da238ec36b809b004e04e600d81e70569003e00882a11eaa003c2fb85f30db2044c389840d01360b2c38785e10272350a165c2cb1e9a16fa165c7191d162d8a09cc6e90db60e5c1ca83d90732126a007c6d9022604e41e482a10e1e1c2400787111cba20b209cc6d902260f2c38983cd027201942ab81410ab60b2a09cc3cd1e8613442e08139023601642608064890f026c3a78be689071e4c3c787e70ac218b2240ccfb0c6511ae2358a5c88ff0a8420244798542207476c42a5854a07ca238c825152d11ae3bf8a4488d3195456040d1813e019201cc0d10071119656385e515a905360a68ad2872713fc2ab839284d710bc230826b071d118603f8297071d1166269806488a3301c607444b816a0d1c17e444781660192222c55d0f410d861b08e708887006c2228e408877006c3f0442d826e1c62215c01b002e1c2c32e864488431d143a3809a883b005c5fd89270a4e1d8220acd090fcd1006308861703a90ffe419844b16790fce37085230dc9058e1ca838f02c610521ebc72f1a290f462ae8b5a87270e441c9813900b10f366d48b4b00c90f2e2ac8b908793093c1ca43c38e820f843fb43bd8c36323209ec27300d604f21dcc6f91c650ede74386df114e131404d427984f206ea1dac69b0a2d0ece3ce843a84b725244a08c3717061dcc12d8b0287170e2c6528abc87173c947d743899a62263a1c3c79b05f50e0e3a787510135084e33282130cd90dce1f9809a86d7156c2ac806486bb1cb457f4355938a27d44c58acf15a229e4565818715850d4e56085c515bd0c7e582802f160d0c7655a868515750c6e135807e861f29e416a8a6285272e0c59989a50af230520e0c5490ed5054e35881c080d31fd414987f880cf29c468a8a6280cb01a40338065013503065e4873f0a22195a00fc9411666072c1998949169a1a043298795061e0c2c0a9861b0cae34e441f858701820314311882f003e102a18ac5a109c21f9a04dc09b0a7618ea184c7b318a2392433542ff86ae145a178cb990f8105de1508a0482d705dc0ae816a850b0f641c782ba83bf0a140ef8ab085770aec539428583be320210fca9b0b8a2a2a0faca7115ea072c6e74179836e01620b9c1a10d121be425b40e38c42232a06fc6a301c503660ae84d6819b2ee440783f9122d005622c801508f20c52065c36300860a14119405b9916010c1b1805b02e603340bc80b501be036435c86b70d62032c17840d987861eac06c8e0d012606c410f8059085e116418d8e8908f21c6a0bcc36302fe22920b9c36300863d0402d86b90d621adc06583630086059c0b988a5016a0c7402b8179093e07d42ed82f19036098477a82318b0609720fac1690c1d05e60b3831d02f2024c22c85d682f3059c18e81690d62006c0bc41df8a92151c56141798a7a129c241860e81b306a41e187ab1d9d016e06583630086036403680cf0fde016c00d8df680b70d8c06c8173114a02d406580cf008601b46c9805b036214f402c40d981960d8c02180d9114a05e40ef8dff08f20bfc00b80cd03ea10b411941df82f2032c1b18043057a201c11981a903be0bc206cc0cb06c6010c05880b501be08c40498309095611e46ff80d9057a24c2184c09308b20efc02c82c10611032e1b180430d4a0c640658dff08fa05e425680b10a3a2ee406c40cb8d4a0d8c0218ea30196059c0b98065114a11ec05a84ad095613dc18ec3bf0cb6016218cc1e1057a08ca18ac53509510c261808233085e0c640fa430180de01ac15e8233117e10ba0bcc3630086229425684ab02f213dc1df8e9f00b10bc60fa806f00d60bc212ec25d15a10bfe01c823181b2076e0d481db04610bc6240801901b1) (q (ReplayFast.packedGroup 6 0x5c619782cd02a90586166832f074e328c178415194ee29e40758583150504ee0f18daf0696245209cc167002d04ce2f68ba08223066c088839c82530a344238854819b1a6c0668dae82370a84760411585a6029c17641118f1e1e4c3cb842282133374317862d03360ffa072c15102ae3cc206bcddd1af6106a068c1b708be19d2032c03900ca0342069c72d062d02ee3ca8412816f1f741e140b1853a095200ec2a1003901960848064815f0454032409d815e019204bc0b100c9020e08d8064806b025c03240338106019200cc0190175005e00b80d28037087c54740138f5a3622007c8290b31002e00d870f1026003c38986d90e221c240058f7715360d3c1f781c51cba04cc230842e8017003c704847f00361ed44098709006600d41cd800b129a0d3c54b400b8f4a002c38786e9016e348c1a780131bd6011404e40b78a8a0bda04ec72f0d5a37ac7228d23069e283c54780a90b8a38cc3a989570a5a23ac6dd84ae806b006c0198deb0f6a204c00787110e121024545834f038a33b45dd4033807e1c24341847f00361c3c00588131c8a1ba405285c51c66255c4ac8951123630dc5c1803500e61cbc0198d15146100ce3978032806b1b545524033860635743b982af0736066409480e50fea055c1f488c700c600d47c4401b90521c3c0058813001e1c24374801b0d062a5c0198a9d1536391466a8a8f043e0392019ce45013a2a6c54e8a93151e1cbc5458a2b14ba2a2410f8e3303961d4c4ab848b0d79006e38488130e1e003c00586e90066112454b801b013b2a6c5228e45153a2a4c3978a8f151626e44bf8a2b14ba027410f8e330cfa0f9416681cb065630743b5875312ae187430d820b11d63024419856d010a373a00dc7090e1e204c54b800b1c8a1ba400d40338e122a5c384870f001e204c36c86e9001600cc3d286ad190e19240c880b707b210b414240b78dd21c3c0058e45003500ce2c98a9d15363fa415d8e4508121fa40198ead12a21cbc7eb409d951e1524545400f902620a400787110e3e166203cc5e51519006e54e8a930e5e1fdc4b1895315362a3c7198a8a801f003c387800b0f4a1c24374835f0036150c3e7401b9c8a0ca41ad834905762a7454d803300ee006c2e28a8e80371d5400d40779d5a2ada019ccd501c9003e387800b1c8a1e9436c87090dd21ed401985c30aae050417e835b05762a740398a9b001e039439784648067002c36c870f0e121ba43e287a502760d7c41487b505762a7454d800f0bc21194307852d00e61cbc7ea8967186e1dc4009c67d1455003e24d839906c21662005c1390e1235dc019832902720a84009865f0e1e1c4c206800f013e1b6408f87110dd2189403b8b0513aa2c1c4cf89ff15062af45788acd00161cbc2a38a551c962a641df80790a2e28ec059809d0fea258c4b3896912a630dc69f877303fa2d3412887e71096195c329856906de34e459e800908e615d43ca8b2301f62162059cb9b055e207a03cc67d0cf628ec1e78aaa80ef04e4009870f001e1b6438987110a260a84206809f0b2a0aa4374807900ee350203cc72f0cf225644a88c3717061dc43fa87cb0a5a178435540779f1e1ba43f38d3f1bba01dc2e58a8b14921eb433a87ca80ef047c03b8be100f2160c4f840798b0623ea03bcab1151a292c3d68675080500ce09c82a100261c3c384800f013e165436c811f0dd201dc0198d77016601e4567898b15a227d45668ac714f22c6c33c872f128625244a08c4312a630dc5c1850904a234fc62387f68167027c55e8a77157e2b044c389f1156e2c4c58d872f0ad6250c4a98d3f1d621f9a03cc6e90e121c3c36c811f0542003c09c801300ee00cc6bb865f0e26103404f87110c4a151c2c18b05160e267c4ff8a8315e2002c3978a551c962a640be83bf00f202743fa896512c6259c4778953186e16041288d3f167a226447280b3008211cc2bf87cb017e02d41ac80ee81671dc43ba867d034902764ff899f05422c1c2f085ef0bda36a4429809912a22e0c1598a6d0686044203cc1c903a228ec53681b51e0501de09c87091aee004c09c8ef900261c3c38482a10272003c2ca86d9023e1ba403b8abd14ee2afc560898713e22c4c58d872f128615ac4a98c551a7e3ac203bc13905421c3c007809f0db2047c374807712f627a45418a85150e2c6c33c872f128625244a08c4312a630dc5a68b830fd209443b986570df6098c6bf820c80ef1ba4384870f0db2047c2ca82a1001e04e400980770cbe1c4c206809f0e22027403c8b071636250c4a987e91bba0e6454e8a590f5a02ca03cc6e90e121c3c2ca82a1001e027c09c8013013a1b6408f80770cbe1c4c20687110c4a1cbc03c87f712ca258c41e895316361fa46ee8a990732295472580b3868619d43dc82fd016e02cc22c8ba280f304e415080130dd21c243878595001e027c04e872f0db2047c03b865f0e261034388862500f22a6406b895117061fd42f08da9001629547258343077e04463dc844705f9035e31287e91bba0e6452a8e4b08961f2a03cc3e107c61cbc58d86791292310c2b58c37169a142403c8657006a13c204ecb0913b2280c582854b163619e44a48941188630dc5c185090fee2e6c1f184f080ef027c06b8077161229bc5ba82d5013901de03b89dd160e05dc4d38a71163619e416a89431292) (ReplayFast.packedGroup 6 0x10dc0ce40e9905203a20afc427046608d40ee81be81d31a8c3d980e90cca1ca406f88130f4632c454b80ed0f4a10142cc813d12c6254c0ba815f008612b46fa86090c0a36a2074c59901d202e20bac7a31c161e940af801101d63dc46fe8a9082bf2a6c00d803b8076315209ec15f00223f52074c3690d46010c23d847d01d21d0c331813c81d31ecc35180e9090e199c0ee8e1b02ea257a0a0c649087e2d92067c17f06961ac46458043114a23cc067803d00b204fc0a08301013614e428d838c830b0ce410041279afe0692082c1b70f5a1912047c4d306da3714206405d8542049c0188ed5160500c64a987d7011e07dc02e82250061023e04789530fae0e7c14e87eb17660b745fc818d0501017614e8a8a8063254c14e8ddd0fae0e7c3f584ed04da099c011808b11720b3c41b803110e6232c08283e31372095402e8005051104164a987d7073e1fac13688b9083620440c2859b00b9023e143829d1531017613689531bba099c3eb839f0fd613b40458023109e2244425887b106e21cc45c82cf01922fc46ad808f020a01740a78322853b20ac4a98ddd0fae0e7c3f584ed04da008c093808b059e000c14e822500623c3c465429d824e2aea140cd0d0fae0b3c045826d0046254c1cf87eb1bba13b401888cb04ce2ecc175856311f6270412ac26d12a6377413387d7073e1fac276802301160bf412a418d850e0632136cbb3059e0e7c17789530fae1fac2b48281024e0e7c5d98c5d050e2bfc19d8a1d152e0b3c17782a106e20b742c980a1065205fc56588a5050e0ad4093c95301160a1c093899f05421d9455e8099111621bc3eb8225160e0c2c1cf87eb1bba22e45d982cf00060cac1778563014e0b14465826d0701049e185895305421d946ee86f90fae25bc1cf8c950fd622e414e83491582000c1958127102e0c5c0c28bb5111d0cae01189531bba1be43eb839f0fd613b44b78c95011622e41678837109e00c4439887d1122232c0648317011e0caa1a4c29d0046254c6ee86f90fae0e7c3f584ed12de325404588b917660b3c1128099109e21bc445887d062e0b14175833901920014195c1851d250b164a987d7044a0e7c3f58ddd11720b3c2b180a7119604140a782c4853b254c3eb839f05421fac6ee84ed12de325404588b917660b3c16e8c5d05de0ca419c833b004204b40038837109e212c439886911220a742b180a711960b141ec826d13ba3cac4928ca715e909b61f083e30d9209b2162c41b10220b14364430b92a61f5c1cf828705421d943f58ddd09da25bc64a808b11722ecc1678595177a17244358ac1130e270441b884f109621a4448800305fa3174177833b05390bf64a987d7073e1fac2e48ddd09da022c45c82cf05fa0c2a191c0dd08350c5e3eb839f059e0e0440b828b01b90c2e01888ca861327544cf8b2485fb166c2aa8185102d00c61338e8500610b1602e8104850f20a41438953058a37f423842c5804e1ecc3268bb312a60e7c1b88a91191e1e944128a971bba32543748a95058a19140cb87a918ba3d9c194894c850f029401f8953073e2ef2045c9f1050e022c4ff40318c5200c217bcb3d09c213ac4c0856c83770bf417c87ad03750b6679582d685530aa416bc405160d0a1608c8b4884b7185c16c886484af1eec40c8fe5064507b60bd8c3483cf1bd40f3415d8c2a04045b88cdd09662c8a007c15d050a003a0afc0790fe90576414800b1f6610120adc70305ae056a0a6c25d029a11942f281f915b901a62cf86f918aa25445c1895711d61fd43fc80690e6a053c59188db02ba137422684be82bb057c2b6808719b903b67228011013d002e414800a81032f74719407980f22a3a005c00b0b3101f656b85c5157100f629e845f095d00ae65b8ab08017207435687a5001a00ac01e800b004e1914321845f08b61c7c12d87a919f201bc220402b903a003435682f70f6601f429c802b02ba11f43a7852a80fb1e9417b8deb103a1ecc00686ad010230f403e840506161e94008844508822dec0f6408185ee1ab46f5881d001a1e94040847b0f661d4404d817504ae00443d0855d006a321c70d849d01d902063d987a5061219ac628808108561acc1e842f7903a003435687a50016009c3228643127e117c22d825b8dc21b9429184d480ef17142f2802e80d701bc03585fe801b00fc006807710521014039803f001a37ac3d282f704b600f4547801106173e14075425b804e096a17bc787031f1ecc0138a8e80ef1e9456e802700221ecc01e85f91eed00362a4840500e606b46f58479092a063c76286ed0b8a30c44a88b8319d60bdc00680771496019c30c82cd10c900366f580730f4a17e4400800c85ef1e941b38a8c831f01cc6f5828506be3b142e28829001901f6324818f00f906b6414881303590b5e58f8c548597152c57942c58d2e190a15acaa90b0e2bfa14ec0ad000a200a146c7db0e6a17a462142858f4e00f212dc01b001b2a4c54a8ff30019095e36580ea84ab1724425424b8e662012120c399073e0e3c075420d956e2ae454f867b04ad076e0ca83d281e3010c0ed854106ca12bc21f809708ce03c20f3c6f7080e336c1068bf6836b1724654419590562632071c2d701c505ee1fb83f9013501de3d980270f622bd457980770536119460e417797921cfc5ca4149922a0c8203ac14900e9))))) (q (q (q (ReplayFast.packedGroup 6 0x7c60f881f3054a0a9c5df433b804a00842b640af815e0e420e3c737038e21da199c2b50c610cc6020805111cd0c9605380ab06490cae29883008647338468a422186721a340d08220860b0d44452428b8b062b0a078c6b701e102ce39b80b285071cd4121427387ca2112137c93f07750926198886318163282120c1a5097d074e3a786e6834b236c121418983ba10ea0bcc1791e05007627e86411e05000633c81750c321cbc00e8189180600044918921123624b447841898cf225944b3891b186e23c20bac6190fb21cbc25187f512ca258c48d89210ca2143434a401d8fb219e43978175034a300c000810f1242256449687e708ee1dc2000c679003a09040ab82351102080446f82430fb21cbc34a826f0002255c4ac891b107a30dc4e887c10ee60c140c481fd03a5000663987e7025e097c26f85970272000425e41a58cf2258c4b38953124230dc3f386950ee2137c02041758cf200743ec872f11c6239c0ba889f0fea310c76d86b512c607f44a98921034a31cc12f826e848319e400e86190fb21cbc3fb8275120a2ebc0ce896512c6259c26f850d1236254c4908c3713a231cc13787730ee2097c0fe848f0ba505d630c88d30466055c2f7890502ea11d200ec6190fb21cbc120896716da35fc145801d1e3909063978c37169a1dcc14189d083bf1cbc4a48941186e2e0c6bf8772806706b4019418f8f76092205cc12f04d1025e57c8a51065e29a203cc1db0fcd00ce1ae8af8803b3964496401b97e628ec3628a6c801f002411a400d90522a2c0c780b9003a1ec420287b50f6600cc1ec807905762a3440e8a9b0036003c5228585141e209466a8fb311ba3074356800b001a0e6412086e900860da420f85a704e500ce40e87b1080a2a342f2897f0fb60c8c05c801d03be025c3d9879b1536006c0078a45059a209454b8cd51f66237460e87fd0d5a002c1d383a50dd21bfc30e861b0c86191405a825908b606ac019400f81721ec420287b3104a3ecc1af800e864b096405a43238f662a4a18dc23301690c263958ac6829b09742f2814d15b1022e045830882bb022c38341218242022c0ae431781163ac20f3c08b03cd0c4e090808b16d1092e090808b04950426045812102110c3e090808b17ad04a604581210251007e090808b003d0c2e090808b0ed90b7e045812105bd026604580988603022c42442fd81160f1a17bc08b0751034e045812101a50b16090808b16e10ad6090887e853b0484045873a830f022c0908186852f04842aa42938116233a105c121041502ee09080ba8513022c311428582423242140c12119b909b60458121188d09a604588fa84cf048441940098242002212cc121105d090e090808b164508d6090808b10ad08ce045812110a50806090808b10b906fe090808b1099018e090808b00c506ee0458836832b022c4274051811601420a5c08b109504e60458b3c816b022c590409f8116272a00ec7b30f36007204bc7b510522972047c32502720c8203fc979150500ae40d802a80fb025c0dd406b852e0c6a015cea1037e016c0bf808f104601f402b84d90a7a20ac05a838d0bc201ac03f8e4506b20b7412a8941013e2e0c1b883ad1a8210bc01583d90ff20d4a015c25512822e0c4a188bd12a600aa05ac82b104601f426c808f1d4206fc02d82dd0f7e170c12a89431282027c4a988bd17060dc46a1802b805601342c18234809b28c43488aca80573914797808b03be0bc43f3804d130e00ac5598e4d024a167a026c08b02420bc42c1898b15862b2c7268db1024a0134098407d811e05fc0df805b10560efc1ac82551286254c04f81a7016a01f45588ac315962b3c077c3b9158902d67228adf16122b045818aeb0b8a251203ec58304aa25045c18e45157e2aec0158ab3156a33ac3fa87f9128a01f439483d90e4610bc126831a813f25045c183550296160c2348cc31565023e0bf82670402208c4158ea1037e016c12a894117062ccc047809f016a0aa4626830f02a9023e0bf82670466016c0df8ea1040220ac1df882304b2026c29c860f081a09544a1895306b2069c07781950b5e090c23e83130e9e3b640478d40848708c4130419584860dac4a7809681df0be407782231d5e0e52047c40d0b86026c3f386e9032a134440a808f06ee020c2e04259877e051c14280b584aa25044a1809f1f1e022c0908b33170622e42ca835905aa3cbc60a88c507be37a405a82b28467099c4118ea1037e0d640bf8201077e08cc415805b013e3cbc045812106b20efc119827f04aa25045998b83128622e42ca8f8f05aa30546f483df0566055405ac0bf174e2da4077884d00c60a4c05a88731122219402c818b04b233bc046c37f070a0494046426786b217cc2fb809b105605fc2f08ea1037e016c797825512822e0c4d28267075a0542133c2331f1d095612a8a3112e22b2a12ac5830f8208d65178691157508ce1f8838f052e10ba100c53d0ba2183a0dfc1bf06663a82034c08b024217142a487d10df210543f38951170622546018068837f016c00341a78f5a1a9a0c6cbef094904864e08121034e2752095cba9001d013604585e90bd61f044a189531c662ef413485c50a9222f447487d510ae2c8c46888db031a013409581250ada16842c68433097e315c22b418d811621c42a488bd11d20bda0bac739120a) (ReplayFast.packedGroup 6 0x6e40a0800b0db205ac02186b10a72229428d8c9a828306e41e380cb065e0e5c4118a57045a05fc16c845704ee1b1c3b4814103a208b400d8397079a05ae2c682e081970b6422b83c700360e5c194836106a20b34196834f02fe032c38e86d906ba002c019816b069206e40a081b303a3016449c85370c1d06ce30c86e900ae0b0423c82750f0a06742e185c50a8a0e520b5c2d908ae1b64019800b0e3a0d741528397078e0d44196834f02fe0b341b086e900360ca434d81d100ae0b040d9847903861fdc13a896512c630244a98311192a0e9c1e38351176e0b640dc85cb02d60d520e8c6d900161c741ae8457072e0f1c1a8832d069e05fc1b082d900b224e429b81b90282183a0b5c547059a031418387f712ca258c663895301c609644b780b4822f179408b41418bc2100c08bc5c51905032e1cb83c706a20cb41a7817f08ae0d8416c806d0dd2006c194805500a6032c411872506ba0d546cb82ad008608a410e821506b6045c1a4872f0cf621b43b9839f125602245c1857707ae11d208bc74f022e19a43cd814081970e5c4118329072e0f1c02a8351065a0d3c0bf82d908f2014c08f845706c22edc374801b03ee0a94392835d019619bc3588d3506b60d2439787f712ca258c4b3891b12a630dc4b787730ee214c418081d10cae11bc1aa40cb86520e5c1e3805506a20cb41a7817f05b211e408f8bb700de006c0fb835502d6032c1a4835b0cf61cbc23787f712ca258c4b3891b12a630dc32b896f0ee61dc40e8832a82d70d540b5840300220d4a0b5c74f06aa014c1cb83c706a20cb41a7817f00da006c1948d97008611fc4b18cc307fe0fe423b816a88ff1d3c1cb83c706a20cb41a7817f12a6017462a80890b86183c28c8b6308ea00440dc447987b20f7c2178e5d011111de3cf841683130fe436f416b82d606244a3836b081e105a23ac40f06d611c61fc846b8806105a232c49303051186411839688b3206c1cb445790560e5a19cc67d0cf20da2024c3390091113621d835488930d7441182a6888b0d6c220c58106a510fe04184148837015c029841a881f0ff41ff805883af025420781d6872304641c8443b8b020d6a21bc32d069d10ce153882b084a208c1ae442d83fa1dda06cc39d082a13cc06c442b846e2382113c7ad044d0e56258841680e70e5422a8072866f0cdc1a74165882e0594052442795962b243768ace884b0d9c3768360884717142a48953117a36d220fc7bb03d2052217ec77309ce1dda0b7c7d105f9049e093816e81d703fc075426b87de09aa000c6ed00010afe02982be883716542ef40a58b7e029220bc5b9014910562dd80a48107020c0524413899a0292206c5af0149043608680a48227044c052411982320292204c5b7014910162fb80a4880717cc05243ff8baa02921fec5d101490fe626880a487ef130c05243e189a602921eec4cb01490dae1b580a487b71f8c15287ea868f1f8c152894485bf1f4c16f41c787ca071a0afc42502bd0426698810884d70d3413542458faa105208dc11b048903b606380ec841b083455d432597c62eda185c021064903c61a380f0804b0094185414d82f6053200ec63f003905e63d6817887a71eb46ed413b8d4a04ea1e7c345079d01c61a1807087a30d1428b43cd8d6223ca1e5c58f069101360268354878f3a841b241058e26041218ec31d06a509f613e8354878b352415342e185c20d6a1e1cdcb067506e60dc835287772c4c1a943b9962a0d421d5c583176d081622d8204875316f4052439d8b8202921cdc6790ca5025e3ee87f88063269401889628017002c04b439780160eaa00dc00b0035012e005804a80ff002c03f408b8016022a1c5c00b1a31039600580e4863f002c18f41938016064a155c00b055509c600582708703002c274437f80163bd21bbc00b082d0dce0058d2886db002c4494369801628ea1b3c00b15f10d960058a6c86c3002c57f435f80161eba1aec00b16090d6e0058aaa86ab002c566435380162af21a8c00b14a90d3e0058a1e8697002c3de434980162bc219dc00b15cd0c560058fe68553002c3e542a780162a62137c6470c861eb413742a580160a846a187d10551094e0058d4283231f6c2d14121801620b2075c617024101ce0c88252807f123c2bf400b80e63b14005803e811303ac541400d81120032145c2d300110236678808c8513194c32b861b08e90a1e147830e83e70f946d641ad86860c820d5c7ed08d905361a68256827b055c14783f48217042c1c8412b87e20dca094c703027104765cd82330131037e30881770251029605280df15b503b6062828881d3187400440df85162aca042c1ab0d36385201dc5c7007501ce3f18d6880771f5447c89570629009e0bf8347075a0fbc415826a80230204661400d810a0c32005c00b10521a7a005c813002220a4006882500161e942fc877c802320943f18813025620a452287e3102604ac00888291fd2101407580ed001a0a1c3778963007617e40748027029a3e4a01dca0f152e0b3c0548813080a1f8c0768fb31522037c37c846b169d004641487e31026209400880a50b8a03b4202800d03e601cc01d8951170616642fc80e9029a0472074c40501be03a40d6813c83e7204c20288250022029403985c50a9200ec4ab88eb06762a3454885e500d228aa095c00d0255)) (q (ReplayFast.packedGroup 6 0xe5c415800a8037017470f400b81ba002c22c82d6801703741a980dd0196006c10e84610fe200f41bf83550d4a00d41c5800b06ba0d841528043078e0d4416683970652047c08b887512ae05fc09383771b2e057c1c8403d81ba00d4005846106ba0d84065801b043a0f1c1cb832903721ac41e6804306a22edc1aa81170a8e05fc01e8085114a365c02c834901e604fc0b7810c806b03740a18035045a0d5201ac1430b86059c2f080dd08c20d741b087f1054a032c00d821d008600fc1e3839706520f0c1bf86f90d4a0d542f2817f1916049c4528d971d5e057c20a865b07221e7c22180350112077408583df0cce258c61f414382ce0374230835d06c20a9410e8351176e032c1e3801b03ee0e5c194814307861be462a835512a217942f685ef02fe322c5c188a5017e09cc0508243046a22041a9887118aa255c604853f11d6254416685470ed615b414084010c56214470e82ef024a041a0a1c16708c2087406e803f01960f1c00d8397065206e4042862506ba0d84152848906a22edc19483490e5e08ac044814303a20f5c1aa4143859a25944b1891b12a625bc11282510fd602d40a582e511a623440b581430f260a140e7865882d723ac43a869d0ad9059e06e846106ba0d843f880cb0036087402183c7072e0ca41aa817f1916365c0b3816902d6170c307853d045a0f0c1bf86f90d4a057c32d8059021606e44b185c5134a0274044422d843a032c06e846106ba0d841a88bb7007e0f1c00d8397065202141a481b90a8e17140b781d1011105ae10e80cb0036010c194839702fe365c06e846106ba0d843f882a506a200fc1e3816b0df20cec042834909b606e4397822b0fea02244b1842303a105ae06e835508c20d741b0821d078e0d44166803f0196006c1cb832918aa30744a887290e5e2e0c1a489a5010a02241e1816b015d08a61238dc50256103422e421d83720374226420b84e61fd410587f6842b001408142058bca0d520f0c2c1075e091c36141d182fe062409581b3075e196a0d9c17f081e066c1ee8e5d013a01620cdcfc91b16026c1b58405082d06261fc82bf1b1611d20c0c0610be102be4538dd50dbe0fe41f083dd0256026c72e80ae82db1cdc14141378e9e0622093c04301e6365a042c17f010903760dc858304f900fe1cb80cb105600fa065c3c7045a10dc1a840b9818e0314045403f872e037422c82d9003607dc1e380cb07860d4409b83551046064c1ad82cd06c22edc37482a506ba1c840fc816d01722e0c59988ed189a04cc1398233046a090c44b888103020b8c0cd81a318e60754093895712b231ec61b8779007e21d42a88553011500fe3c98281018a0c443f9803e83030a941b081330466225c121835d03260d6c5db86e904e2120431983a5074e2ec40938139125a14c43bc40b9921a25442188c550fd20b8c3198cd7089e02e20b6c35d054a0b341b08bb702d6171c2e4816d121a254449584310fd20b8c31984650e6e0c04249877882db17942a78b8311da330c62681331b320c1c119857f016a12341d281a3090105ae2f2854f0d8e0d7415283610fce30743b5824512a21ca439b87350c2a12c45c18975189a136412041419042099a09bc3971036006c06e80cb072e0ca441180a506fd047e2a3835481c318443978c6481bb032c1e3839700360ca41978e2905ea11844b680a5808605fc6458d9701e605a405285570cb611b2052c6a50c1e057c29e865b0e4d027608983c9028a0dac04e83e10149021602188a5042e0214049847b0409032e06581b881af0dac20a40cb878e032c1978e2481970e5c415846106ba1164152836105b20f1c1a8832d069e032c374801b072e0ca40bf80d701360af40708963023e10bc1ec8b6d01ba1b641b3411f86520e5c374835108c20a9422c835d078e0cb41a7817f0196035c04d801b057a03844b1836105b209ec08f808907aa0f7c06e411f88b2118416c86e906ba155c194839706a20a941e3832d069e05fc06580d70136006c15e80e112c60d841d88e5d0db213e408f800a81c3254c02e87e901120e641f8842e81bb1fe43fb85e10e521cbc1a4869b03020c640f083550f3e010c33485e51ad60ffc20b40d7878e0d44196834f072e05fc230835d08b20a941b082d9059a032c374801b03ee051c06e80e1073231cc4ab895118122e0c0a087110db2397409b808907be035c04b8b9b19322e9c2f0823502da220405f8cf10621050622c846105b21ba41ae80e1073231cc4a88b8304f6155c1e38351065a0d3c1cb817f06c2002c3928c0309f20b0a070c39700360f1c0658351065a0d3c22c82d906c21184152835d01ba05fc37483290cb6038436c8059001624e427c811f12c6254c1bb83911c660d4a08fc2c3180503861cb8329078e0d44196834f02fe006c065845905b20d8423082a506ba0374374810b12c60d5407082b31a2a04361c8808882170d444a9805d01120e4471981b881c3047c0a38bb70e5e1cdc39a8349048603844b1895300ba25bc62a80890272171c1c840e186aa03841ef810b011103863fc8cc30bc20ffc0868415028a05b41b580e1010903760a382cd0dd20f64095808900ba0e7c6ee863d01ae258c24d895716da2e9c5cd853f06ce06fc12186d910e6223408f80dd06aa0bbc2f28cbc81970e5c40d8329072e006c065822d02fe) (q (ReplayFast.packedGroup 6 0xa8c09941df8546077a17ec28b12b501e6151807884b70a8c12d42f58546306a178c2a3175d05c6151817085df0a8c1894177854605da165c28b05950586151816085cf0a8c1de42e585461ff2171c28b063d030615180c085c30a8c178421f8516087a12ec28b04b90946151825081cf0a8c07342df854621da16dc28b0ed10986145826085b30a8c1c042258546089216ac2a30cc10b46145837e85930a8c62142c385162dd2160c2a31e910afe1458f76857b0a8c48142b98546260215ac2a30ed50556151815485670a8c4b742ad854633a2155c2a31a2d04c6151813084e30a8c6634269854621d2132c2a31195094e1518c7a84770a8c626423185461fd2110c2a30fed04861458120842f0a8c2cf420785461672102c2a30b45080e1458afa83ab0a2c53741a38516295a0d0c28b157d065e1458b0083270a2c579418385162c220b9c28b155905661458ace82530a8c1c2412785462d8208ac28b15d10436145872082170a8c3f3410985461b3a07fc2a30fd103d61458a3c81cb0a2c54240bf8546101c76d896304763962055c705025102a615187050fd209943174087854636fa012c2a30dfe171c60d4019851606140438019062a0dfa00cc0190016021c0c280250096064c09d82a6804b0064054881b004a02a604382a6804b0a2c043800b030a0d7c01280a906a604ec22640a980161eec19483731ca636540f4836a804b0a2c1af808706760d441a9818506c2002c16b802512ae23ac629835d0df215242e280a902760d6c1388cd705ce15b2054c28b05ae0d841ae8bb701430da403ac20500d10096145835d0df238cc0854019810e0c540c2808700320b5c1a98351054e0a8c19d83610096064c012896300ea255c29f88ad176e0d542a3813302760d94166815504e621d4121862703a901d614582a306ba2edc1128dfd024e0a9c044886106aa0d94626813304e6090a012c28b05460d745db895317660174112843104a2022415380b510c20d541b28547059a232c15a86270229006604382a705160a8c00c8963125a22b404382d706760d740c283610df20d4c1a88bb706be065c4ab8c5311d6060c0128365059a0554139812d021a04e408485cb08a61534053856c804b0a2c1af808706760d441a9818506c20064456892d12c6065c4a888b712ae0b5c1ae86f9004a03d41558373014202a41a7817f060a1132012c28b0546152403a835d06a21be40c1853f18a610d4012407585160d7437c8351074e02ac0b982ab10c20da2012c28b0546258c496835d0df20d44012836910c20224155839f1736028405480a7069e04247398879021a02fc03a80e507c603fc0ac4025834232d408a8024832f0a2c15182d706ba1be45db82251c66042c0938365059a0554139810c83070e940d184b6824f0a8c218825102710436151824302da142c0c140f58516314c1ae886101ea0da41cc817282170a2c151835d0df237f43f4808907320fbc07a810b071e24341b38237123e2cea00cc28b0546021c16b833b06ba06141b086f906a60d441af8bb112a6017424187e70fd238cc04482a70b860e6407a8365059a159c4658cb507160da41a98355055216040bf836306b6049c452809d042e1bf400c809281eb0a2c1ae886102160da407a8366814b0a8c2a480e8810f0a2c0c280a51516021c40d8260810f029455a8a49030a2aec545831d010e2ac42c3810d153d021e14582a3157e292454586f9130e0d1c58b8943129225045d88953117a017416f883f170610c43f48a77074e035440d8a2f08c62b044c28885040e09a409c80b50f261e5430a82b5051a090c4218221097e021c2f585a282930a2c54d40a5814a0f12085cd9506d61bf4127810b0405029640d80a480c30a8c0308d7f038102961458185014a08c2088c16d0ee5037e15180de80eb0a8c03a40a59ef2389408680a51cdd0436005813b0091029614585831c4a061412982a91a8e262c37c8685162e0d1c08889430b8a159c5188bb100ba04341b686a506c629e40cb88070292029409b82c10365056e2e5815a825b0a8c1d385cd01561aba091c2a3074e0bc40968122830b20ac1e2411185461a340d0818512862ec44a98bb3022210c41128985022a02d40128332854b0a2c19e42a3854a0a2e41183c4850f3004317843904f90a0e40d8ad085030a0412bc17b04ad0a0611183f3021609e20e1c0bf03860b2213ec7d916da1cb41ec842b16c102363ee8c991bd2305416a83df0119062e1f0839c810b0d8c04240038006062c6f4427b8a921c3213bc43318460d9a074c3bd01d2232a133c3450769091620f836a84830eac4c5422d8232101420a409f813e0e6a115c53d08be08aa0f1c157050d075608a828082931eec35281e30291062e0c581d483830bf40e0422b87ba140210ec613166107760898058839f101404d41c186621dda0dcc15707e905be220835482d72ae455d8ceb1561059e1b5843e82bf0b44145411f823e330c3ed8baf158d050e52c8323149504fe0cf88c0801f0b6c1bd8b57097612e4007411f9606330c565410d9ba618ca085c34103a502b6209846a811f07a4047400d801a02b2079c79706fa167a00bc3ef0f7607a41908327069a005a06ec7ad0f99032e1ee86e4808717140e0403f85721d8415188e0807b0eb409b8035914e04ac1c8809a8017) (ReplayFast.packedGroup 6 0xf1c00f8025009900360c28023010e05fc00687bb069a09544a1894112a62e0c0338bbb04d622ac1cc8e5d177a03fc0b586e9076d021e7158f2f065e021c0bf8023001a00640c28255128625244a08953176630dc5c18b33056600841e382cd02e209cc033809f0266090c19b8a2f0d22048c09c84d90dfe397417a85c309ca1dc4394807b015e027436c409f830a09544a08b8304e62ccc0b88949186e250c4a9804d15620bbc19b83d902da082c12182c90ee2140c2f086e9060e06cc6e2805707c2059a033c18500cd021e0c28023001a0124033cf73030a10a2024c34d0f7605fc5dd814d04d6394c72e81e907fa119c1b580ac8047008c15440259a2a0c643b383210271008e0068019010a3de200fc2cd0f82048c4a1894112a62ecc5c18b33056600841398171051a009418d400d801a068440d808706e2061400681970346019c024833312822e0c4a48b4d003203d40c9867917ca0b2c0c182c90442055c0ac85e50266007c0f1802303a9021e0c2800d00ce206c15f4067903600640338185001a065c0c9867903462f94165818302b2021c00581d516360bc416482cd1292055c1f285ed0bca2d3411a81d106de243c00482030aa60af2043c00d02b2027c00c40238046080a033c00d00ce0034072808702b206140cb8193013e002c16182f0813f033c0b94087801a056440d8193022a18440d182cf030a065c1658183010e03842be8573123224f2043c115032615c42b7893d180e08c2033c81b030500360068e2a80c30a4c10b810104b1017e06782a8801b0034016c00b0092006415480cf1ef100360c2800d1c520ee43e089411706050c0068a4f065e38a452c82f1030a0ee467082c902ae1f040008a5112e60a9400c8a4b0bda008c520801f144a0744154402392822e0c1ec8371060609fc18781df0dd2008a006c00d0a25008e0c48ddf01360f7408c81c4801b0a941b880190c4a0cbc33c8b1b128625244a08953176622f45a68b8316660acc0308025036a021c0168021016a052c04f88430046153c1b7815f01d20af4132805f0182003405d881b00cd003600280210296057c0dd8869032a21f409c88c3144e03242c180a3018a00345e340c18b060352011c371010e0a0a006c00d04120fb2010c02100462f1c4bb409f80c20a9419780190c4a0dc40438283005a2c6c4a18953036a19e401282b312822ccc09c824b013e206c5388a3f018e07d204fc32f1636250c152881b013d00b600c862506e2021c58d894312a606d433c8025056625044768949169a30dc45e830310362b444d3854f027202d40a588c31116210c0608a3f005a0dbc69c815f00120af411f805f07d605842f18243055e072414a41618a9e269c33c858701fa11cc2c586570afe070c51140fd84860abc0e0405f8a9e017c2f380fd097e0812016c729005a092c2f383131581030658d894312a606d41598679004a006440d89a7029604e42a78949169a2ecc31281f7013e0dbc0af80e9000a028c51180cf1f81027e394802d0496179c18980d4810f2c6c4a18953036a19e401282b312822e0c4a48b4d107e30dc45e8bb300021cbc17883d7051a08c40ab898b027202d40ca814b1186090c437884310fa36c40ef81cd051e021c14b839b01921e5430d82e905da12fc3f282b880c30a847978161065e2c6c4a18bb3054a0dc439782f100c20c0c1668b73000e007c0608ab080c30dc4003832512822e0c397823102ae25245a6894312a619e4030822502462ac43ca82d3055a0dbc04f406192822e0c397823102ae250c4a982b312922d3461b8061066e04e455886ff055a077c18740618e5e08c40ab88c303020fa41478bed00c10586150832f054a3cbc0fb8b1b1286254c15989411706252461b8bb30cf21cbc1788229059a07cc0b08b7306021bfc12882f5062e1dc2114c94117061cbc118894312a60dc406a8241066e160c0c04167875e08a437e816681830bc433c872f0592055c58d894312a60acc4a08b8312922d3461b8bb304a2089419e82cd07ca2dcc1fa83310396030219ec97703020cde1598251044a04e20c0c157118623fc0c083e8854b0cbc0c282a512e638a41dc8a4f14b2290c3e08ce105e2250c4a082c907c6254c5c18a4b0bda047452442a5865e144c58d894300ba29e42c182a486130c2406783ca810f19e439782f1059217ac1f480870392018420584910cad0cce4b88b1b14690cc633c872f1b620c02116c22d08e2026a13fc37104fe37ec1878729044107461b1817f03a21c4c36c840f0762027204bc5ef07c6025a197c1851a8d028e0ca814b10fa03240518008860304e4180820b0eed07760ee81c4806f104419b8350802b0e3c01b8e5d02320054041432d8746172469d431f8e1210843c542a5863e2922040c0810461068615281a083cf1f0417a82e1129225041d18b4d170602dc0f341738b0e05ca195c7bb1cf10c9e22f845b1cba071418e81131ca2020a191c7c10b061a0451843218b8e042a18fc1a100ba29da0f1ccdb080e078c4e8431d87de0e3a18ccd15047605b2151c5eb012d0a7614e823307ca0882074c2a301d1082e151820a84e70a8c13940f3854603ca021c2a30085038615180e0801f0a8c007428b8516106a0dac2a303690c4e1518422860f0a2c21340e38546038a0e3c2a3038d0c16151883a8267)))) (q (q (ReplayFast.packedGroup 6 0x28e2003c01b02423cbc00d8a930006006c00382bb001a00647ab89411ef20aa40a983231515006600180070696006c0068bd3006e1ca47ea8965181220f41918018806f000c38487ad0dbe1e841b581af044e19143548f66800f144c7bc80370d02001c00180f1055100de0068037008e3de201bc7c112822e0c4a48b4d003600dc54a811b0ae62fda023c0030a821aa43d6870900ce3484082864508b601640d7844706d611d4032809b01620c7a01bc01b0f8225244a08b4d1706046c54a861913a2336c0bb813c8037006c6a2402980061eb403383bf02f23c0c7d083ff026a06bc06b401b9e5e000c7c7882b005200dc00d87c1006a079200dc94100362e0c1ef811e806f00a44158f8f001a00dc3e08255061219e46a34037864a061c6a3402980523de4001803580560aa200bc3fd00aa005a014c003105600343d683430052015402983c107fe112c7d080dd1bce1d74223825506d625045c1802d805a0f840b2402d85aa178420a4029800600347c7882b02f213641fe802903ca1f044a189491282254c61b8b4d064a00b400bc01707ba00c436c8dde806301b420189f7075100b65c181e505360cd410682d501ce34fc005826d0b060c1c284402987fa019c29e829b0052178411882c912ca0eec41e8583053e2b2a014c38d0551006e4bb818714d5006655b84690c15005e02b86d907ba3902006cd451e5e0844289800d0c2219cc3e08943129225045d88953169a2e0c5ec80a91f1e2a3404b80df00162a2a006cd450422144c79781f91056351a005c5cd07460f6a002c2dd00070f1440d80050006002c0068019002e00dc0668368802f00640068355030a0014001800b019a0dcc024801b06a5001640d82a9001a001400ac16f06b500160bf800d069206141b082d70e5e0014001800b0892033c1b4833906e609ac1aa83991cba0d4c03b853d001a0d240c2836105ae1cbc002800308920ff4033860f084a0d9c2f0825303fa3b6a002c00d030a206c16840039036061400682d706c20d445db8449005a193400c8625000600541b883550bca0d4c08b836700360d941668005025a005a00dc00d05ae06142248361022e0d9c2f2837106061eec1f7804d0e521cdc39a8dfb0626258c661830f0b02051c72d835a802f1b1c2e285490c9a020411886ff0e0225944b18195037609a445e831310e604c41038383087a051c10a885e800b0b3409685c50a921cd439b872d0e520c4c456896302aa05b40318871066e255c4a88269112a04c41038103087a001442f4015800600640168185001a0b5c1a8844906e6022402e896306aa179468a80310e52063c1b24003801a0d541a9843b001a0d4c014836906aa00b400c818505ae000c019801b06e20d9c1b083510892005c2f785ed002a0d9416681c7025a00d200ac6990f760fbc0248045002a07ac0238418802b0c9c1f78699083a0054655826e802f00341aa83530a8e00a40168019030a0b5c001803300360dc41b3836106a22edc2248c03190625944b185cd0b9630244a982b3192a02d40a5839910de005c1b282cd01c609c42b48009018a0244186814f020d005e34c87bb07de0c9c18e8391127e011c00b8cab0c8d00a60068355005a00641a98029087500d62a382cd176e11241218871066e041c4ab895d04e209a431080b9028100a604282a88037061400682d706a211241b98089003603341b24003803200b4001805f1cba00a40c480348053017c72e87130db2103c0be8113028a02740144003801a0d5400c802d0c9a061416b836106a211241b9808903ee0b3c02e88ad12c6025c5cd813300c606fc4418873019a0d940188c15000602342bc8269117500b60c2800d05ae0d841a88bb708920d24397835306aa151c0278089005a0f5c08b85e50b8a258c1b3808105c622f437486ff0e020e9c103804d016a12c41b288431bbe0b3428182e7097d00b6006835306aa00b421d405f87fa1c441ee8189033500b60068351030a0d8416b8353009e0d541a4872f05a21124016842506ce027c1b2805f010e0da419c8133046208840f185ef061e246c157892f04ed027e1a4861906aa151c5db8449059a04b45e882d9056a31ac4b189570b9617bc2f6829d056602d202fc00d00be0d92016c489001a0d440c2836105ae0d4c027808906aa151c1a4872f05a22edc224802d06d20ce4033808b06ca0b340e581c7025a0c1416f861d07ce027c497895712ca349c19b813301f9027e604891b1b9e03b432b408b9cba0774123831c80cf0ff40334087830a00341b0834906720da41a882d706a6013c04483550e5e2edc224896512c614fc48d89531a720dbc159822504a20c2c0a5815f05d616141cc834f02fe09aa016c1d1005a103c0338e5d00b205f40898145005300a422a822c80cf1c44115404f86aa0d245db8449059e01741cf8963012e2e6c099811d12ae14fc16c82eb0c361874053808a809b11242e282d704620b8c4b18399117a3a3c07b8130805b1c4c0f0400d903635140068e2a8047008c2e480f9042d0096027813e804704e42e382ab01e60ad407582068043100c29c838c801b00b4006401f87c60a8a006c2a900460614043800d14a629645258a250bca25c434882c912861ca466f831314910036797808700460614197800d04aa250c4a0895317662e0c15981b50042) (ReplayFast.packedGroup 6 0x3400e83670692029c19c817506d218641a983550a8e12243978089017a02cc0738007012e080406984d911ce24b414c4017800206146a280bf05a2029c1a4801d06ce18641a983550a8e0b5c3978027004a022405e8016803b061405f800106920b441aa82d700ce021402783690672015c0338085009e008c0148025010e022c0228639003a1814257400d830a351405f800106920b441aa82d70dd21094033800d06d20ce4045805786ca0d2c0e5809d00ae027a04ec001017e0d94397808900fe32641ef89651812246c3e38310811702140118063015202bc0128087011601e43d483e10139031e05f83250e5e15240988125000a0dd416283790c360b92060c0230146190c22f807a817f061400083608157351419285cd0176065444880ab017d02ee6a283250b96173409c40ab8bde17b4121408f88a208c203bc0011a8a0c9419d800b07f602d2037c8e31a5d015e1b5808f049e07c40ec805700ca01bc0b140578e22032a009c0570076004a01ec0ab017600f41168393081e01dc09540bb80860dac12783c90dfa10240e9812a8003000415440ab87e209340554003850e000a05bc27d000502c61338002807f00fc001403d807a000a013c0270005007600e8002815f05e400140ab91c2000a054cfa10005029e1e78002814b069c001407d80fa000a051c105000501c60388002813f3124001409d888e000a009c0130005026e1c3800280b7016c00140918432000a047c2f30005001600282f6811b177400140879e06000a042c3bf000501ee33a800280f3379c001406f98f2000a036c20f000501a63dc800280cb121400140638686000a030cb2f0005017617d800280a70be40014043875a000a01dc1b7000500d60d88002806306a4001402d86ae000a015c3590005008e3d6800280030f14001800100ca009c0114001878a206c000800f830a0482000c0010551001e001836b0f5a05e41df805307fe3e843ae802d088d0006001805d000e000401582b0800335140078025000e0ca400082571ef214dc34c847d03dd007e1fe840307ee0ea200ccf1b1fb900060008f2e802f14f400b83fd05aa17841c640018006061402e800f065e00640128f790a7a117c24484d900ae1eb400383291f1e144c0008c13002e1c443258227006200ec2c18a311316007c4b18953177a0e640f6807d00d6235401a401f8e5e02dc0cc801f023a08d4100895712b2235c473891b186e0a24020842c807709ec39784d9130e28bc5588d150bca25944b1891b12a622f41b78d391a7e0b1403081910b861452018c4c50f51009600187ad02f2014c33a401980323a02007c2a90006003c011c02b1ef1003e797800f1a89006e00d83f900ee0bf40d5803108e9003e002806d000e0ca412b8503060601740bf80db030a012c7bc8d471f1e122429c847d00c6255c4ac895118a630dc0878b83112a00ec5cd806f04f6007c11982431166233419f80230b062b1437c806904b61784307828b004a304c4ef8b6d0e5a003c02140258006095c3a787df0a56133c26283bf00f9008e13d8b9b00762ad455886f9004a17940118cc280df3de429c8d470a0601bc02c860f0b86103c03b80791826160c64181b916d901e60258a2f156a1be455c807b1e3a07fc10e40778e9e0fe44a3406380da001c19482571ef214e42448f8f030a351c281806f02fe01740258d3f00ee0cb4042898700c625944b38c53186e01e2042c58301dd01e601d8a2f156a1be462a85c70296138c468877903fe2302031c32d1736007c08e8243156a02ac031407780b2183c2e1807918aa1ba400d406d830a09742c1826080cb000c02d8f7880c70fec62a832d0b8e04e202fc0030d620bfa02ec0031ef2016c15440598806073a003c0071a89013e1e980028093000c34d82fe800f001c7bc403b96fe0e2201ac4c90dc5006e0018343009204dc12b400785420614090881b000600d400180070076006c00e82a900061eb411783430d32095c33a847d031900ee0018035000e061400d804f0dd204ec02587c105ea250c2e28bb1071200ea027c00300360614003804f006a043434c8058809f000c00d804f0f5a1c4c3888675055101660018343048a14ca027c003006a000c0c2801b05fa001c37487bb068604ec02587c105ea250c2e1895301fe0e64027802104f20dac17c8d8d02ca024c1fc8070809f000c1a1828104ae0bec17c83f90f3a059200dc01b055100ee560803b14ed0136001836b03520eca024c00306861eec09b817b00e206b440c8ced03d2011e04d836b007205a40c540218f76023a00dc003030a001c015835900b61eec4558257003600dc02581db00421f0417a85c502a2261c560803b830e2aea01bc0030f5a1a6416380d10c890086001802b000e0d6412b818500b6012c0ed82f50b86008200dc06f000e1eec0c28383090e095472d866f064a04dc6a3801b05ea1714560818714ed006e70086f9030e2baa003c3c51036001a006cb9d0005001e003801b0291001e00d812100362a7400d8a93000e006c0068037000629cc4bf8a951516087c0f3867f0d022a2451581531d9100de0018765000e006c00686250d8e2f4c539897f151628ac10f85490d020b8417a87c107420e8c4a18941107a05745c1803b0332007c05b810106f2029411a4019800619bc340867907a2)) (q (ReplayFast.packedGroup 5 0x2c6a28325001a02fc000800f030a0e2c19d801106ca0b5c0198ca107be258c05e8275056e254c49084df05820fec09383a300a202d411c88fd050a173a008c1850242061400380150162008c00887bb0086018c03683ef002e02a40098bbb03d21cf4049842f02fe363200bc0070f76018c729401580020a9c0068d45017e003c00082d7002a001c0c287bb00c6004472981e907de01b40218861063a3a3c0358223010630d46c68052802300346a280bf001e000400882d7002b0d4c7198951170633ac1aa401180020a9c00882a9000e018c3dd80251156095c0bf80550032007a008c00b000202241c58353030a002c00080bf1a8a0c94007800d05ae00cc1aa8547017a04cc04b8b6d023a255c4ac8269021e0dec084400f801600041b3400d801635140c280010849002e00082a7000e0004006800b06aa0d4c2c2834f0056029438880370875003600082a710360004153800105ae0224006836507be003c1a9844d00023514003835300161a641aa80110dd20304154400f80020d5422280070016008c34c8067014601ec154400d80020054000800700161a64153806300d200343a782570551003600387bb0cca0cac23e847b007201c2005c001062a02fc1928d4500020d4c00582d70676005c050400b801e001c01e800106a6113400080bf064a35141a982d70676005c1b4800f00ea06140008d45064a02fc244835301120b5c19d86f9002e012c1b486c706aa151c059801b06ca01fc1ef800d12ca258c4b38c0904d2254c45c8c370c2a185c128807700160fec4458259027208f406281291c3a0c3407d81fd022100360c28d45064a000405f83df002e012c19d86f906d202cc2a3823b026608cc08e800d11c625644a88c53181209a461b825b0c2a02e470e830d03fa07ec3bc863308a6010200dc185000e1eec031801b02f6095c0388819004233b40234017802e000400a401780020a9c02d82a8801b02fc6a2832512ae259411d811c800f0004153881b000200540c280011a8a02fc0068365000e0d2416b872f05a20d4c2e2805f06d20ce41aa85e51a2a0204047802f12c61c0437f861d117a031a006c1850002351405f800706920b5c39782d1014e0d4c1b483390b8a0d542f28d15010200bc4b289630e021bfc48d88bd1a72031a003c185000202fc6a2834905ae1cbc168835306aa151c006801d06ce18640038365002e022403283690672313c48c8b4d1236254c4b3892f04a2042c1398d270155005e6a280bf0c321cbc05e8c98800f00040c2801d05a2008c0318017000e010c036801303ae02a2003c001030a351419280bf05a2018c00b807905ae) (q (ReplayFast.packedGroup 4 0x25644a8810f1706312c1ec838f046e06f4084861f00221364154802b014900160c2800b00023514192800f017e00341a9800706aa0dc416b8033192a30c4128812f000a097c1318009037a042430f801112ce30dc3ba85050e2e0102008c001017e00441b282d704e604cc11d81a5097900260c2800b0002003c05f800d00220d9416b8033021e24844b3892d026608ec14e806e800f061400580011a8a02fc006800f064a000c008836505ae00cc044807f19420f7c4b2896312ce09d46048953186e34fc64a83a306a602ec13885cb0132052c421801306d2001c1ad8693113a02cc78e852f097a090c0ce86210012030c70e81fd1829001e6a2800f017e00040058185000e000c00882d706ca0224650896312a632541cc801306d2008c34c835504920d3c015803700ba01a416d864100760dac03e82910435004e024800680070004153800b000206146a2800d001e02fc009808907160cec16b8353002a0da4025815b0006067c00b895912a2043c5c180b6802f0004007800b030a3514192833b18ae0b042e68004802b00041aa801301120d4c21d8007030a002c016804300b6013400a8035006201cc2078083012a02b423d808d007e084a00ac007001600b402d804d0d4a010c048809b00a6016404a839d00c20364209812a8027) (ReplayFast.packedGroup 1 0x82a71036000405f800f1a8a0b5c0018353022e0d52001c185024200041aa83530b020614005800d001e0004001800706aa010c16b8033000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475526 : (runProg 6 (evenMask 217) (s2475526,get4 s2475526 0) p2475526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  intro h32 h44 h58 h59 h89 h106 h107 h112 h113 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475526 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 Z3244 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z964,Z4010,Z964,Z964⟩,Z1572,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3501,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1113 7),Z4086,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1794 u107 107),Z2656⟩,⟨⟨Z599,Z3756,Z599,Z599⟩,⟨(R Z1320 u89 89),Z4163,(R Z1320 u89 89),(R Z1320 u89 89)⟩,Z1952,Z2768⟩,⟨⟨Z786,(R Z3914 u32 32),Z786,Z786⟩,Z1451,(R u44 Z2225 44),(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u128 (R u112 Z3304 112) 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z991,Z4030,Z991,Z991⟩,Z1621,(R u57 Z2506 57)⟩,⟨⟨Z421,Z3563,Z421,Z421⟩,⟨(R u71 Z1150 71),(R Z4103 u107 107),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1837,Z2681⟩,⟨⟨(R u6 Z635 6),Z3803,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1370 u89 89),(R u71 Z1999 71),Z2800⟩,⟨⟨Z860,Z3934,Z860,Z860⟩,Z1490,Z2301,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u125 125)⟩⟩,⟨⟨⟨Z163,Z3339,Z163,Z163⟩,⟨Z1032,Z4048,Z1032,Z1032⟩,(R u65 Z1673 65),Z2586⟩,⟨⟨Z484,Z3602,Z484,Z484⟩,⟨Z1200,(R Z4122 u106 106),Z1200,Z1200⟩,Z1879,Z2697⟩,⟨⟨(R u70 Z677 70),Z3858,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1400 u32 32),(R u112 Z2054 112),Z2824⟩,⟨⟨Z897,(R Z3957 u106 106),Z897,Z897⟩,Z1519,(R Z2328 u125 125),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3403,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1067 6),(R Z4066 u106 106),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1741 u106 106),Z2630⟩,⟨⟨Z555,Z3684,Z555,Z555⟩,⟨Z1275,Z4147,Z1275,Z1275⟩,(R u6 Z1915 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3881,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1417,Z2122,Z2856⟩,⟨⟨Z931,Z3983,Z931,Z931⟩,Z1549,Z2382,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3255,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z974,Z4016,Z974,Z974⟩,Z1578,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u1 Z376 1),Z3515,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1122 7),(R Z4090 u32 32),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1799,Z2660⟩,⟨⟨Z607,Z3767,Z607,Z607⟩,⟨Z1336,Z4167,Z1336,Z1336⟩,(R u7 Z1967 7),Z2780⟩,⟨⟨(R u1 Z804 1),(R Z3918 u106 106),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1457,(R u44 Z2232 44),Z2904⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 (R u112 Z3309 112) 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z996,Z4034,Z996,Z996⟩,(R u128 Z1629 128),Z2548⟩,⟨⟨Z437,Z3570,Z437,Z437⟩,⟨(R u71 Z1156 71),Z4109,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1848,Z2685⟩,⟨⟨(R u6 Z644 6),Z3823,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,(R u71 Z2004 71),Z2806⟩,⟨⟨Z873,Z3938,Z873,Z873⟩,(R Z1502 u32 32),Z2306,(R u121 Z2977 121)⟩⟩,⟨⟨⟨Z190,Z3373,Z190,Z190⟩,⟨Z1041,(R Z4052 u106 106),Z1041,Z1041⟩,Z1693,(R Z2591 u113 113)⟩,⟨⟨Z495,Z3613,Z495,Z495⟩,⟨Z1214,(R Z4127 u107 107),Z1214,Z1214⟩,Z1884,Z2707⟩,⟨⟨(R u7 Z694 7),Z3862,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1405,(R u57 Z2070 57),Z2840⟩,⟨⟨Z905,Z3966,Z905,Z905⟩,Z1525,Z2339,(R u128 Z3089 128)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3417,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1077 6),Z4072,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1745 u106 106),(R Z2643 u113 113)⟩,⟨⟨Z570,Z3708,Z570,Z570⟩,⟨(R Z1291 u58 58),Z4151,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1923 6),Z2753⟩,⟨⟨(R u71 Z730 71),Z3885,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1421,(R u44 Z2130 44),Z2862⟩,⟨⟨Z939,Z3987,Z939,Z939⟩,(R Z1555 u32 32),Z2396,(R (R Z3180 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R u112 Z3293 112) 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z4020,Z980,Z980⟩,Z1583,(R u57 Z2490 57)⟩,⟨⟨Z391,Z3524,Z391,Z391⟩,⟨(R u7 Z1129 7),(R Z4095 u32 32),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1806,Z2665⟩,⟨⟨Z613,Z3778,Z613,Z613⟩,(R Z1348 u59 59),(R u7 Z1976 7),Z2785⟩,⟨⟨(R u65 Z824 65),Z3926,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1477 u89 89) u125 125),(R (R u44 Z2248 44) u48 48),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3318,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1001,(R Z4038 u107 107),Z1001,Z1001⟩,(R u1 Z1644 1),(R Z2565 u58 58)⟩,⟨⟨Z450,Z3579,Z450,Z450⟩,⟨Z1176,(R (R Z4113 u106 106) u107 107),Z1176,Z1176⟩,Z1852,Z2689⟩,⟨⟨Z656,Z3829,Z656,Z656⟩,Z1383,Z2023,Z2812⟩,⟨⟨Z882,Z3949,Z882,Z882⟩,Z1510,Z2313,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3380,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1051 u69 69),Z4058,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1707,(R Z2615 u59 59)⟩,⟨⟨Z512,Z3635,Z512,Z512⟩,⟨(R u57 Z1225 57),(R Z4131 u107 107),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1892,Z2723⟩,⟨⟨(R u7 Z701 7),Z3873,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1409,(R u57 Z2078 57),Z2845⟩,⟨⟨Z916,Z3970,Z916,Z916⟩,Z1530,(R u112 Z2357 112),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3443,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1093 70),Z4076,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1760,Z2648⟩,⟨⟨(R Z577 u108 108),Z3725,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1306,Z4155,Z1306,Z1306⟩,(R u70 Z1938 70),Z2758⟩,⟨⟨(R u112 Z769 112),Z3906,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1428,(R u44 Z2172 44),(R Z2880 u64 64)⟩,⟨⟨Z948,(R Z3993 u106 106),Z948,Z948⟩,Z1562,(R Z2404 u48 48),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z3299 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,Z4026,Z986,Z986⟩,Z1614,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z405 65),Z3546,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),(R Z4099 u32 32),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1826,Z2676⟩,⟨⟨Z622,Z3786,Z622,Z622⟩,Z1365,(R u71 Z1988 71),Z2791⟩,⟨⟨Z847,Z3930,Z847,Z847⟩,Z1481,Z2280,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3328,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1022,Z4044,Z1022,Z1022⟩,(R u1 Z1655 1),Z2580⟩,⟨⟨(R Z471 u106 106),Z3591,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨Z1191,(R Z4118 u106 106),Z1191,Z1191⟩,Z1866,Z2693⟩,⟨⟨(R u70 Z668 70),Z3837,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1390,(R u112 Z2042 112),Z2817⟩,⟨⟨Z892,(R Z3953 u32 32),Z892,Z892⟩,Z1514,(R Z2323 u125 125),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3386,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,Z4062,Z1057,Z1057⟩,Z1720,(R Z2620 u59 59)⟩,⟨⟨(R Z526 u107 107),Z3661,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u57 Z1234 57),Z4136,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1905,Z2730⟩,⟨⟨Z709,Z3877,Z709,Z709⟩,Z1413,(R u121 Z2107 121),Z2850⟩,⟨⟨Z925,Z3975,Z925,Z925⟩,Z1534,Z2365,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3470,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1102 70),(R Z4080 u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1773,Z2652⟩,⟨⟨Z590,Z3737,Z590,Z590⟩,⟨(R Z1316 u89 89),Z4159,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1947 70),Z2764⟩,⟨⟨Z777,Z3910,Z777,Z777⟩,Z1434,Z2183,(R Z2885 u64 64)⟩,⟨⟨Z952,Z4003,Z952,Z952⟩,Z1566,(R u112 Z2416 112),(R (R Z3234 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3245 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z966,Z4011,Z966,Z966⟩,Z1573,(R u112 Z2465 112)⟩,⟨⟨Z368,Z3505,Z368,Z368⟩,⟨(R u7 Z1116 7),Z4087,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1796 u107 107),Z2657⟩,⟨⟨(R Z601 u5 5),Z3757,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,Z4164,Z1322,Z1322⟩,Z1958,Z2770⟩,⟨⟨(R u1 Z795 1),Z3915,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1453,(R u44 Z2226 44),(R u128 Z2900 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 (R u112 Z3306 112) 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z992,Z4031,Z992,Z992⟩,(R u128 Z1623 128),Z2511⟩,⟨⟨Z424,Z3564,Z424,Z424⟩,⟨(R u71 Z1152 71),Z4106,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1841,Z2682⟩,⟨⟨(R u6 Z638 6),Z3805,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1371 u89 89),(R u71 Z2000 71),Z2801⟩,⟨⟨Z863,Z3935,Z863,Z863⟩,Z1491,Z2302,(R u121 Z2973 121)⟩⟩,⟨⟨⟨Z187,Z3341,Z187,Z187⟩,⟨Z1035,Z4049,Z1035,Z1035⟩,(R u65 Z1679 65),(R Z2588 u113 113)⟩,⟨⟨Z486,Z3608,Z486,Z486⟩,⟨Z1207,(R Z4123 u107 107),Z1207,Z1207⟩,Z1880,Z2698⟩,⟨⟨(R u70 Z679 70),Z3859,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1402,Z2060,Z2833⟩,⟨⟨Z898,(R Z3958 u106 106),Z898,Z898⟩,Z1520,Z2329,(R u128 Z3083 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3408,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1071 6),(R Z4067 u107 107),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1742,Z2639⟩,⟨⟨Z558,Z3689,Z558,Z558⟩,⟨Z1280,Z4148,Z1280,Z1280⟩,(R u6 Z1918 6),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3882,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1418,Z2124,Z2857⟩,⟨⟨Z933,Z3984,Z933,Z933⟩,Z1550,Z2393,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3256,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,Z4017,Z976,Z976⟩,Z1579,(R u112 Z2476 112)⟩,⟨⟨(R u1 Z377 1),Z3517,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1124 7),(R (R Z4091 u32 32) u106 106),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1800,Z2661⟩,⟨⟨Z609,Z3773,Z609,Z609⟩,(R Z1344 u59 59),(R u7 Z1968 7),Z2782⟩,⟨⟨(R u1 Z808 1),(R Z3919 u107 107),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1462,(R u44 Z2233 44),Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 (R u112 Z3310 112) 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z998,(R Z4035 u32 32),Z998,Z998⟩,(R u128 Z1632 128),Z2551⟩,⟨⟨Z440,Z3572,Z440,Z440⟩,⟨Z1158,Z4110,Z1158,Z1158⟩,(R Z1849 u108 108),Z2686⟩,⟨⟨(R u6 Z650 6),Z3826,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1377,Z2005,Z2807⟩,⟨⟨Z875,Z3944,Z875,Z875⟩,(R Z1505 u32 32),Z2307,(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3375,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1043,(R Z4053 u107 107),Z1043,Z1043⟩,Z1699,(R Z2592 u113 113)⟩,⟨⟨Z501,Z3620,Z501,Z501⟩,⟨Z1215,(R Z4128 u107 107),Z1215,Z1215⟩,Z1886,Z2713⟩,⟨⟨(R u7 Z695 7),Z3864,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1406,(R u57 Z2072 57),Z2841⟩,⟨⟨Z907,Z3967,Z907,Z907⟩,Z1526,Z2346,Z3093⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3424,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z4073,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,(R Z2644 u113 113)⟩,⟨⟨Z574,Z3710,Z574,Z574⟩,⟨(R Z1292 u58 58),Z4152,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1924 6),Z2754⟩,⟨⟨(R u71 Z732 71),Z3886,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1423,(R u44 Z2132 44),Z2863⟩,⟨⟨Z942,(R Z3989 u32 32),Z942,Z942⟩,(R Z1557 u32 32),Z2398,(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R u112 Z3296 112) 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z981,(R Z4021 u106 106),Z981,Z981⟩,Z1584,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z396 65),Z3525,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1130 7),(R Z4096 u32 32),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u44 Z1810 44),Z2666⟩,⟨⟨Z616,Z3780,Z616,Z616⟩,Z1355,(R u7 Z1977 7),Z2786⟩,⟨⟨(R u65 Z830 65),Z3927,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1478 u125 125),(R (R u44 Z2249 44) u48 48),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3319,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1002,Z4041,Z1002,Z1002⟩,(R u1 Z1647 1),(R Z2567 u58 58)⟩,⟨⟨Z453,Z3581,Z453,Z453⟩,⟨(R Z1184 u32 32),(R Z4114 u106 106),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1854,Z2690⟩,⟨⟨(R u70 Z661 70),Z3830,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1384,(R Z2033 u48 48),Z2813⟩,⟨⟨Z884,Z3950,Z884,Z884⟩,Z1511,Z2315,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3382,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1053 u69 69),Z4059,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1710,(R Z2616 u59 59)⟩,⟨⟨(R Z522 u107 107),Z3642,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u57 Z1226 57),Z4133,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1895,Z2724⟩,⟨⟨(R u7 Z703 7),Z3874,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1410,(R u57 Z2080 57),Z2846⟩,⟨⟨Z919,Z3972,Z919,Z919⟩,Z1531,(R u112 Z2358 112),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3446,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),(R Z4077 u32 32),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,Z2649⟩,⟨⟨(R Z578 u108 108),Z3730,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1307,Z4156,Z1307,Z1307⟩,(R u70 Z1940 70),Z2760⟩,⟨⟨Z771,Z3907,Z771,Z771⟩,Z1430,(R u44 Z2175 44),(R Z2881 u64 64)⟩,⟨⟨Z949,(R Z3994 u106 106),Z949,Z949⟩,Z1563,(R u112 Z2410 112),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 (R u112 Z3300 112) 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z987,Z4027,Z987,Z987⟩,(R u128 Z1617 128),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z409 65),Z3547,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1144 71),(R Z4100 u32 32),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1828,Z2677⟩,⟨⟨Z625,Z3787,Z625,Z625⟩,Z1367,(R u71 Z1993 71),Z2792⟩,⟨⟨Z854,Z3931,Z854,Z854⟩,Z1486,Z2283,(R u121 Z2930 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3331,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1025 u5 5),Z4045,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1656 1),Z2581⟩,⟨⟨(R Z472 u106 106),Z3593,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1193,(R Z4119 u106 106),Z1193,Z1193⟩,Z1869,Z2694⟩,⟨⟨(R u70 Z670 70),Z3839,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1391,(R u112 Z2045 112),Z2820⟩,⟨⟨Z894,(R Z3954 u32 32),Z894,Z894⟩,Z1516,(R Z2325 u125 125),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3388,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1060 6),Z4063,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1722,Z2625⟩,⟨⟨Z527,Z3663,Z527,Z527⟩,⟨(R u57 Z1235 57),Z4137,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1909 6),Z2736⟩,⟨⟨(R u71 Z714 71),Z3878,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1414,(R u121 Z2109 121),Z2853⟩,⟨⟨Z926,Z3976,Z926,Z926⟩,Z1545,(R u112 Z2369 112),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3491,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1103 70),Z4083,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1775,Z2653⟩,⟨⟨Z592,Z3746,Z592,Z592⟩,⟨(R Z1317 u89 89),Z4160,(R Z1317 u89 89),(R Z1317 u89 89)⟩,(R u70 Z1949 70),Z2765⟩,⟨⟨(R u112 Z778 112),Z3911,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1439,Z2185,(R u128 Z2890 128)⟩,⟨⟨Z953,Z4005,Z953,Z953⟩,Z1567,Z2422,(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3246 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,Z4013,Z969,Z969⟩,Z1575,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R u1 Z370 1),Z3510,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1118 7),Z4088,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1797 u107 107),Z2658⟩,⟨⟨(R Z602 u5 5),Z3763,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1327,Z4165,Z1327,Z1327⟩,(R u7 Z1962 7),Z2771⟩,⟨⟨(R u1 Z798 1),Z3916,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1454,(R u44 Z2227 44),(R u128 Z2902 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 (R u112 Z3307 112) 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z993,Z4032,Z993,Z993⟩,(R u128 Z1626 128),Z2541⟩,⟨⟨Z427,Z3566,Z427,Z427⟩,⟨(R u71 Z1153 71),Z4107,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1846 u108 108),Z2683⟩,⟨⟨(R u6 Z641 6),Z3806,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1372 u89 89),(R u71 Z2002 71),Z2803⟩,⟨⟨Z868,Z3936,Z868,Z868⟩,Z1499,Z2303,(R u121 Z2974 121)⟩⟩,⟨⟨⟨Z188,Z3351,Z188,Z188⟩,⟨Z1037,(R Z4050 u32 32),Z1037,Z1037⟩,(R u65 Z1684 65),(R Z2589 u113 113)⟩,⟨⟨Z490,Z3610,Z490,Z490⟩,⟨Z1212,(R Z4125 u107 107),Z1212,Z1212⟩,Z1881,Z2699⟩,⟨⟨Z682,Z3860,Z682,Z682⟩,Z1403,Z2064,Z2835⟩,⟨⟨Z902,(R Z3959 u107 107),Z902,Z902⟩,Z1522,Z2335,(R u128 Z3085 128)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3410,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1074 6),Z4070,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1743 u106 106),(R Z2641 u113 113)⟩,⟨⟨Z559,Z3690,Z559,Z559⟩,⟨Z1281,Z4149,Z1281,Z1281⟩,(R u6 Z1920 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3883,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1419,Z2126,Z2859⟩,⟨⟨Z935,Z3985,Z935,Z935⟩,Z1552,Z2394,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3257,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z977,Z4018,Z977,Z977⟩,Z1581,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨(R u1 Z379 1),Z3519,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1126 7),(R (R Z4092 u32 32) u107 107),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u44 Z1801 44),Z2662⟩,⟨⟨Z610,Z3775,Z610,Z610⟩,(R Z1345 u59 59),(R u7 Z1971 7),Z2783⟩,⟨⟨(R u1 Z811 1),(R Z3920 u107 107),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1468,(R u44 Z2237 44),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z3312 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z999,Z4036,Z999,Z999⟩,(R u128 Z1633 128),(R Z2562 u58 58)⟩,⟨⟨Z443,Z3574,Z443,Z443⟩,⟨Z1163,Z4111,Z1163,Z1163⟩,(R Z1850 u108 108),Z2687⟩,⟨⟨(R u6 Z651 6),Z3827,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1378,Z2011,Z2808⟩,⟨⟨Z878,Z3946,Z878,Z878⟩,Z1508,Z2309,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3376,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1045,Z4056,Z1045,Z1045⟩,Z1701,Z2594⟩,⟨⟨Z503,Z3632,Z503,Z503⟩,⟨(R u57 Z1220 57),(R Z4129 u107 107),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1889,Z2721⟩,⟨⟨(R u7 Z697 7),Z3866,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1407,(R u57 Z2074 57),Z2843⟩,⟨⟨Z911,Z3968,Z911,Z911⟩,Z1528,Z2348,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3427,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4074,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1752,(R Z2646 u113 113)⟩,⟨⟨(R Z575 u108 108),Z3716,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1293 u58 58),Z4153,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1925 6),Z2755⟩,⟨⟨Z735,Z3895,Z735,Z735⟩,Z1426,(R Z2142 u58 58),Z2871⟩,⟨⟨Z945,(R Z3990 u32 32),Z945,Z945⟩,(R Z1558 u32 32),Z2399,(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3297 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z983,(R Z4022 u107 107),Z983,Z983⟩,Z1585,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z399 65),Z3540,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1132,(R Z4097 u32 32),Z1132,Z1132⟩,Z1812,Z2674⟩,⟨⟨Z618,Z3783,Z618,Z618⟩,Z1357,(R u7 Z1978 7),Z2787⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3928,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1479 u89 89) u125 125),Z2276,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3320,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1003,Z4042,Z1003,Z1003⟩,(R u1 Z1650 1),Z2578⟩,⟨⟨Z459,Z3583,Z459,Z459⟩,⟨(R Z1189 u32 32),(R Z4116 u106 106),(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1857,Z2691⟩,⟨⟨(R u70 Z664 70),Z3833,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1385,Z2038,Z2814⟩,⟨⟨Z886,Z3951,Z886,Z886⟩,Z1512,Z2317,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3384,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1055 u69 69),Z4060,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1715,(R Z2618 u59 59)⟩,⟨⟨(R Z524 u107 107),Z3644,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u57 Z1229 57),Z4134,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1900 u69 69),Z2726⟩,⟨⟨(R u7 Z704 7),Z3875,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1411,(R u57 Z2081 57),Z2847⟩,⟨⟨Z921,Z3973,Z921,Z921⟩,Z1532,(R u112 Z2359 112),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3456,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4078,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1768,Z2650⟩,⟨⟨(R Z579 u108 108),Z3733,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1312,Z4157,Z1312,Z1312⟩,(R u70 Z1941 70),Z2761⟩,⟨⟨(R u112 Z772 112),Z3908,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1431,(R u44 Z2179 44),(R Z2883 u64 64)⟩,⟨⟨Z950,(R Z3995 u107 107),Z950,Z950⟩,Z1564,(R u112 Z2411 112),(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 (R u112 Z3302 112) 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z989,Z4028,Z989,Z989⟩,Z1618,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z412 65),Z3550,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1146 71),(R Z4101 u32 32),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1829,Z2679⟩,⟨⟨(R Z627 u69 69),Z3789,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1368,(R u71 Z1994 71),Z2796⟩,⟨⟨Z856,Z3932,Z856,Z856⟩,Z1487,Z2297,(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3333,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1027 u5 5),Z4046,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1659 1),Z2583⟩,⟨⟨(R Z473 u106 106),Z3596,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1194,(R Z4120 u106 106),Z1194,Z1194⟩,(R Z1874 u5 5),Z2695⟩,⟨⟨(R u70 Z673 70),Z3841,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1395,(R u112 Z2048 112),Z2821⟩,⟨⟨Z895,Z3955,Z895,Z895⟩,Z1517,(R Z2326 u125 125),(R Z3050 u107 107)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3390,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1063 6),(R Z4064 u32 32),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1725,Z2627⟩,⟨⟨(R u44 Z542 44),Z3665,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1269,Z4138,Z1269,Z1269⟩,(R u6 Z1912 6),Z2742⟩,⟨⟨(R u71 Z717 71),Z3879,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1415,(R (R Z2112 u106 106) u107 107),Z2854⟩,⟨⟨Z928,Z3977,Z928,Z928⟩,Z1546,(R u112 Z2371 112),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3495,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1105,Z4084,Z1105,Z1105⟩,Z1778,Z2654⟩,⟨⟨Z593,Z3749,Z593,Z593⟩,⟨(R Z1318 u89 89),Z4161,(R Z1318 u89 89),(R Z1318 u89 89)⟩,(R u70 Z1950 70),Z2766⟩,⟨⟨(R u112 Z781 112),Z3912,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1440,Z2188,Z2891⟩,⟨⟨Z956,Z4007,Z956,Z956⟩,Z1569,Z2424,(R Z3237 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3247 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,Z4015,Z973,Z973⟩,Z1576,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨(R u1 Z373 1),Z3512,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1120 7),Z4089,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1798 u107 107),Z2659⟩,⟨⟨(R Z604 u5 5),Z3765,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1328,Z4166,Z1328,Z1328⟩,(R u7 Z1965 7),Z2776⟩,⟨⟨(R u1 Z802 1),(R Z3917 u106 106),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1456,(R u44 Z2231 44),(R u128 Z2903 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 Z3308 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z995,Z4033,Z995,Z995⟩,(R u128 Z1628 128),Z2545⟩,⟨⟨Z431,Z3568,Z431,Z431⟩,⟨(R u71 Z1155 71),Z4108,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1847 u108 108),Z2684⟩,⟨⟨(R u6 Z642 6),Z3817,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1374 u89 89),(R u71 Z2003 71),Z2805⟩,⟨⟨Z872,Z3937,Z872,Z872⟩,Z1500,Z2304,(R u121 Z2976 121)⟩⟩,⟨⟨⟨Z189,Z3372,Z189,Z189⟩,⟨Z1039,Z4051,Z1039,Z1039⟩,(R Z1687 u113 113),(R Z2590 u113 113)⟩,⟨⟨Z493,Z3611,Z493,Z493⟩,⟨Z1213,(R Z4126 u107 107),Z1213,Z1213⟩,Z1883,Z2700⟩,⟨⟨Z686,Z3861,Z686,Z686⟩,Z1404,(R u57 Z2067 57),Z2836⟩,⟨⟨Z903,(R Z3960 u107 107),Z903,Z903⟩,Z1523,Z2337,Z3087⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3413,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1076 6),Z4071,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1744 u106 106),(R Z2642 u113 113)⟩,⟨⟨Z564,Z3696,Z564,Z564⟩,⟨Z1283,Z4150,Z1283,Z1283⟩,(R u6 Z1921 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z729 71),Z3884,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1420,(R u44 Z2128 44),Z2860⟩,⟨⟨Z937,Z3986,Z937,Z937⟩,Z1553,Z2395,(R (R Z3179 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3263 u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z978,(R Z4019 u32 32),Z978,Z978⟩,Z1582,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u1 Z386 1),Z3521,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1127 7),(R Z4093 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u44 Z1804 44),Z2664⟩,⟨⟨Z612,Z3776,Z612,Z612⟩,(R Z1346 u59 59),(R u7 Z1974 7),Z2784⟩,⟨⟨(R u65 Z821 65),Z3925,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1476 u89 89) u125 125),(R u44 Z2239 44),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3317,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1000,(R Z4037 u106 106),Z1000,Z1000⟩,Z1634,(R Z2563 u58 58)⟩,⟨⟨Z448,Z3575,Z448,Z448⟩,⟨Z1170,Z4112,Z1170,Z1170⟩,(R Z1851 u108 108),Z2688⟩,⟨⟨(R u6 Z653 6),Z3828,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1379,Z2017,Z2811⟩,⟨⟨Z880,Z3948,Z880,Z880⟩,Z1509,Z2311,(R Z2998 u106 106)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3378,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1048,Z4057,Z1048,Z1048⟩,Z1705,Z2610⟩,⟨⟨Z506,Z3633,Z506,Z506⟩,⟨(R u57 Z1223 57),(R Z4130 u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1890,Z2722⟩,⟨⟨(R u7 Z700 7),Z3868,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1408,(R u57 Z2076 57),Z2844⟩,⟨⟨Z913,Z3969,Z913,Z913⟩,Z1529,(R Z2351 u48 48),(R Z3102 u108 108)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3441,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z4075,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,Z2647⟩,⟨⟨(R Z576 u108 108),Z3719,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1294 u58 58),Z4154,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1935 70),Z2756⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3904,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1427,(R u44 Z2171 44),Z2875⟩,⟨⟨Z947,Z3991,Z947,Z947⟩,Z1561,Z2401,(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 (R u112 Z3298 112) 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,Z4025,Z984,Z984⟩,Z1586,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z403 65),Z3545,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1139 71),(R Z4098 u32 32),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u44 Z1817 44),Z2675⟩,⟨⟨Z619,Z3784,Z619,Z619⟩,Z1358,Z1979,Z2788⟩,⟨⟨Z845,Z3929,Z845,Z845⟩,(R (R Z1480 u89 89) u125 125),Z2278,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3321,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1004,Z4043,Z1004,Z1004⟩,(R u1 Z1653 1),Z2579⟩,⟨⟨(R Z469 u106 106),Z3589,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1190,(R Z4117 u106 106),Z1190,Z1190⟩,Z1863,Z2692⟩,⟨⟨(R u70 Z667 70),Z3835,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1389,(R u112 Z2039 112),Z2815⟩,⟨⟨Z889,Z3952,Z889,Z889⟩,Z1513,Z2320,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3385,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1056 u69 69),Z4061,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1716,(R Z2619 u59 59)⟩,⟨⟨(R Z525 u107 107),Z3645,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u57 Z1231 57),Z4135,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1901 u69 69),Z2729⟩,⟨⟨(R u7 Z706 7),Z3876,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1412,(R u57 Z2083 57),Z2849⟩,⟨⟨Z924,Z3974,Z924,Z924⟩,Z1533,Z2363,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3462,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1100 70),(R Z4079 u106 106),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1769,Z2651⟩,⟨⟨Z580,Z3735,Z580,Z580⟩,⟨Z1315,Z4158,Z1315,Z1315⟩,(R u70 Z1944 70),Z2762⟩,⟨⟨(R u112 Z775 112),Z3909,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1433,Z2181,(R Z2884 u64 64)⟩,⟨⟨Z951,(R Z3996 u107 107),Z951,Z951⟩,Z1565,(R u112 Z2412 112),(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 Z3303 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z990,Z4029,Z990,Z990⟩,(R u128 Z1620 128),(R u57 Z2505 57)⟩,⟨⟨(R Z417 u89 89),Z3551,(R Z417 u89 89),(R Z417 u89 89)⟩,⟨(R u71 Z1148 71),(R Z4102 u106 106),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1831,Z2680⟩,⟨⟨Z633,Z3801,Z633,Z633⟩,(R Z1369 u89 89),(R u71 Z1997 71),Z2797⟩,⟨⟨Z858,Z3933,Z858,Z858⟩,Z1488,Z2299,(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z161,Z3335,Z161,Z161⟩,⟨(R Z1029 u5 5),Z4047,(R Z1029 u5 5),(R Z1029 u5 5)⟩,(R u65 Z1670 65),Z2584⟩,⟨⟨Z474,Z3598,Z474,Z474⟩,⟨Z1198,(R Z4121 u106 106),Z1198,Z1198⟩,(R Z1875 u5 5),Z2696⟩,⟨⟨(R u70 Z676 70),Z3854,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1396 u32 32),Z2049,Z2823⟩,⟨⟨Z896,Z3956,Z896,Z896⟩,Z1518,(R Z2327 u125 125),Z3052⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3401,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1065 6),Z4065,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1731,Z2629⟩,⟨⟨Z554,Z3670,Z554,Z554⟩,⟨Z1274,Z4139,Z1274,Z1274⟩,(R u6 Z1914 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z720 71),Z3880,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1416,(R u44 Z2118 44),Z2855⟩,⟨⟨Z929,Z3978,Z929,Z929⟩,Z1547,(R Z2380 u106 106),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3500,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1110,Z4085,Z1110,Z1110⟩,Z1784,Z2655⟩,⟨⟨Z596,Z3752,Z596,Z596⟩,⟨(R Z1319 u89 89),Z4162,(R Z1319 u89 89),(R Z1319 u89 89)⟩,(R u70 Z1951 70),Z2767⟩,⟨⟨(R u112 Z784 112),(R Z3913 u32 32),(R u112 Z784 112),(R u112 Z784 112)⟩,Z1450,(R Z2196 u59 59),Z2892⟩,⟨⟨Z962,Z4009,Z962,Z962⟩,Z1571,(R Z2434 u107 107),(R u128 Z3243 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475526 ok2475526)
