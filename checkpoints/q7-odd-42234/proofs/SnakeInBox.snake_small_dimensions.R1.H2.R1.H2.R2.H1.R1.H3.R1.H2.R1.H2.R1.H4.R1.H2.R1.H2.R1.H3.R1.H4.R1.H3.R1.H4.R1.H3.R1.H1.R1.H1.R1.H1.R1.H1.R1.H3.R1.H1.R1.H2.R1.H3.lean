import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2465411 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391851) (lf 286725) (lf 286725)) (node (lf 58827831894059) (lf 138554169589866) (lf 58827831894059) (lf 58827831894059)) (lf 936859236700815496) (lf 68727060930605)) (node (node (lf 1695919) (lf 15301910628) (lf 1695919) (lf 1695919)) (lf 3959873587) (lf 16040714439) (lf 13577312605488510795824)) (node (node (lf 828750302635262088) (lf 786449) (lf 828750302635262088) (lf 828750302635262088)) (lf 11584834534455804051482) (lf 121510733373595) (lf 3227907)) (node (node (lf 2214846493) (lf 12483084346) (lf 2214846493) (lf 2214846493)) (lf 860289795624386718) (lf 6778806307) (lf 3408183))) (node (node (node (lf 303109) (lf 3506547) (lf 303109) (lf 303109)) (lf 3288703013) (lf 129207314784459) (lf 132507057823917)) (node (node (lf 10109040946669330530323) (lf 10200743943) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 101167217803412) (lf 1794261) (lf 141303956185273)) (node (node (lf 120409073868947) (lf 98966247473176) (lf 120409073868947) (lf 120409073868947)) (lf 4094124061) (lf 68725987057693) (lf 3260685)) (node (node (lf 6644097059) (lf 139651399532616) (lf 6644097059) (lf 6644097059)) (lf 13356277955) (lf 129757943210180) (lf 3547567))) (node (node (node (lf 79791760533807327459983364) (lf 3473789) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719399) (lf 6241755205) (lf 69826572574823)) (node (node (lf 117110136283283) (lf 786439) (lf 117110136283283) (lf 117110136283283)) (lf 104465886920854) (lf 6376054855) (lf 141304224522429)) (node (node (lf 85837127663781805736280084) (lf 102266661453876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021045) (lf 53332690034775) (lf 3162395)) (node (node (lf 99517413499043) (lf 16107044950) (lf 99517413499043) (lf 99517413499043)) (lf 125908377182403) (lf 131957033566408) (lf 3342673))) (node (node (node (lf 1679533) (lf 12080685108) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 5436465223) (lf 132507192090799)) (node (node (lf 100615582834835) (lf 10200743953) (lf 100615582834835) (lf 100615582834835)) (lf 466969) (lf 8120967241) (lf 140754603065566)) (node (node (lf 2080595991) (lf 12214517814) (lf 2080595991) (lf 2080595991)) (lf 4228309023) (lf 140202699612319) (lf 3522857)) (node (node (lf 88859811120685952352403462) (lf 16643981408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 56630687948871) (lf 1071986469458493610) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (node (lf 102815948431523) (lf 139654083887216) (lf 102815948431523) (lf 102815948431523)) (lf 1044949476249731208) (lf 110016824868412175078228012)) (node (node (lf 270353) (lf 15704563818) (lf 270353) (lf 270353)) (lf 3959840787) (lf 62127843434569) (lf 141303419363561)) (node (node (lf 50029725442067) (lf 835601) (lf 50029725442067) (lf 50029725442067)) (lf 105016045559979) (lf 1810525) (lf 3350935)) (node (node (lf 6509830173) (lf 138550948364346) (lf 6509830173) (lf 6509830173)) (lf 4228358193) (lf 7181459523) (lf 3359035))) (node (node (node (lf 1351813) (lf 3408249) (lf 1351813) (lf 1351813)) (lf 7315365933) (lf 981897982156300482) (lf 139104127590573)) (node (node (lf 10403111059) (lf 12214255623) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 1794195) (lf 16712007864)) (node (node (lf 981886983952621714) (lf 116558433779736) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570860085) (lf 105181121531399715324264476) (lf 3211535)) (node (node (lf 11476967587) (lf 125358553464916) (lf 11476967587) (lf 11476967587)) (lf 1630403) (lf 1062977070777794724) (lf 3293509))) (node (node (node (lf 368657) (lf 3383707) (lf 368657) (lf 368657)) (lf 4228243499) (lf 13758980293) (lf 69826572574767)) (node (node (lf 117110136348821) (lf 835591) (lf 117110136348821) (lf 117110136348821)) (lf 31339772813337) (lf 5839167561) (lf 139104060407996)) (node (node (lf 14832345243) (lf 119858847760436) (lf 14832345243) (lf 14832345243)) (lf 139100905971869) (lf 69825498701911) (lf 3440925)) (node (node (lf 810742502000967812) (lf 14630518874) (lf 810742502000967812) (lf 810742502000967812)) (lf 125908377247941) (lf 61030211084331) (lf 3424599))) (node (node (node (lf 647185) (lf 12483338298) (lf 647185) (lf 647185)) (lf 401455) (lf 7449731147) (lf 140203773485231)) (node (node (lf 819742003734659206) (lf 12214255633) (lf 819742003734659206) (lf 819742003734659206)) (lf 136901614297269) (lf 1794139) (lf 141304359002361)) (node (node (lf 86441664369572614550798358) (lf 12214648886) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216705591) (lf 139652943691934) (lf 3260715)) (node (node (lf 100067236438150) (lf 128658162139236) (lf 100067236438150) (lf 100067236438150)) (lf 1646665) (lf 62129722712165) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3441009) (lf 1597575) (lf 1597575)) (lf 129204361715875) (lf 58829979623499) (lf 132507057873069)) (node (node (lf 1319057) (lf 16644087928) (lf 1319057) (lf 1319057)) (lf 11363464596172608782356) (lf 101553310987325458780586000) (lf 8892402629997261095088)) (node (node (lf 50031738707987) (lf 16107044881) (lf 50031738707987) (lf 50031738707987)) (lf 104466222637226) (lf 53332555816989) (lf 3547567)) (node (node (lf 88521290481808) (lf 119860189937736) (lf 88521290481808) (lf 88521290481808)) (lf 1441185969377509408) (lf 1603340847750594628) (lf 3277117))) (node (node (node (lf 319495) (lf 3506553) (lf 319495) (lf 319495)) (lf 12684992683) (lf 1679437) (lf 9298240007368015970476)) (node (node (lf 29138736029715) (lf 13422362631) (lf 29138736029715) (lf 29138736029715)) (lf 11437260579666835849238) (lf 6241820693) (lf 208915598770268)) (node (node (lf 4093878299) (lf 125354526933016) (lf 4093878299) (lf 4093878299)) (lf 8389107765) (lf 139103053717709) (lf 3326223)) (node (node (lf 3557072931) (lf 136353669906516) (lf 3557072931) (lf 3557072931)) (lf 55531042021443) (lf 1612345298024710182) (lf 3424585))) (node (node (node (lf 9887797121271134814212) (lf 3506559) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449600047) (lf 14832771277) (lf 69826438324303)) (node (node (lf 1237015) (lf 16107044871) (lf 1237015) (lf 1237015)) (lf 8120639543) (lf 8120967255) (lf 210015244632126)) (node (node (lf 12684861589) (lf 128654940913716) (lf 12684861589) (lf 12684861589)) (lf 1135011022429847708) (lf 69825364451415) (lf 3277089)) (node (node (lf 3691307043) (lf 131956025983066) (lf 3691307043) (lf 3691307043)) (lf 8412670172895966150788) (lf 13355938164705535475786) (lf 3391835))) (node (node (node (lf 1302673) (lf 14228168788) (lf 1302673) (lf 1302673)) (lf 7583703085) (lf 14027448523) (lf 1144046262788145326)) (node (node (lf 84626873552489231146975240) (lf 13422362641) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136351858475188) (lf 1558297154291458122) (lf 141304291885304)) (node (node (lf 14966595743) (lf 138550679928886) (lf 14966595743) (lf 14966595743)) (lf 96114251522628260181950494) (lf 6510321745) (lf 3277107)) (node (node (lf 10920724719606016802824) (lf 139653278580836) (lf 10920724719606016802824) (lf 10920724719606016802824)) (lf 4899528713) (lf 59930565189709) (lf 3539301)))) (node (node (node (node (lf 873787397950718084) (lf 3359091) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 12175328513094859710530) (lf 139104127639757)) (node (node (lf 1543675923) (lf 17046741118) (lf 1543675923) (lf 1543675923)) (lf 103916265447589) (lf 941365585509941392) (lf 811059)) (node (node (lf 102814874558611) (lf 16912449553) (lf 102814874558611) (lf 102814874558611)) (lf 104466155389082) (lf 68725718605901) (lf 3227913)) (node (node (lf 3422855203) (lf 128656283091016) (lf 3422855203) (lf 3422855203)) (lf 5033730115) (lf 130307766132933) (lf 3408193))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (lf 15906218149) (lf 7315497035) (lf 62129856929895)) (node (node (lf 46732801187861) (lf 704519) (lf 46732801187861) (lf 46732801187861)) (lf 105015642742935) (lf 14832803989) (lf 1711436585126035516)) (node (node (lf 6241394717) (lf 136349643374616) (lf 6241394717) (lf 6241394717)) (lf 68723570810909) (lf 1135028616763703452) (lf 3227925)) (node (node (lf 6778363941) (lf 786518) (lf 6778363941) (lf 6778363941)) (lf 97926090784102505085681668) (lf 132506789388489) (lf 3342667))) (node (node (node (lf 1286277) (lf 1187973) (lf 1286277) (lf 1286277)) (lf 16040468655) (lf 15906611405) (lf 110621361578709332567638062)) (node (node (lf 30238650327059) (lf 16912449543) (lf 30238650327059) (lf 30238650327059)) (lf 3825639449) (lf 8120885273) (lf 1720444884026638398)) (node (node (lf 1302559) (lf 139650057355316) (lf 1302559) (lf 1302559)) (lf 4228341807) (lf 69825364418639) (lf 3375401)) (node (node (lf 6912663591) (lf 15301640288) (lf 6912663591) (lf 6912663591)) (lf 56629748359235) (lf 131407546245323) (lf 3342685))) (node (node (node (lf 1433735) (lf 14630821978) (lf 1433735) (lf 1433735)) (lf 3691421747) (lf 13893198023) (lf 62129856716849)) (node (node (lf 101715094446217) (lf 704529) (lf 101715094446217) (lf 101715094446217)) (lf 33539064487979) (lf 1558297154224209946) (lf 3162371)) (node (node (lf 12819095703) (lf 12482953274) (lf 12819095703) (lf 12819095703)) (lf 140200551866543) (lf 12986944728738600452128) (lf 3473717)) (node (node (lf 1333096279248781320) (lf 16912449638) (lf 1333096279248781320) (lf 1333096279248781320)) (lf 128106595147973) (lf 68727060930661) (lf 3457383))))) (node (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 58827831861283) (lf 139653681234026) (lf 58827831861283) (lf 58827831861283)) (lf 8560226109437932765320) (lf 68726792429645)) (node (node (lf 927837191354318982) (lf 835589) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691405347) (lf 16040845519) (lf 1657386792661942320)) (node (node (lf 1269787) (lf 1187936) (lf 1269787) (lf 1269787)) (lf 11584834534455803985946) (lf 14967070875) (lf 3260675)) (node (node (lf 2214846489) (lf 128655343566906) (lf 2214846489) (lf 2214846489)) (lf 1144019321196232862) (lf 7181492323) (lf 3424567))) (node (node (node (lf 565253) (lf 3539315) (lf 565253) (lf 565253)) (lf 7315267629) (lf 129206509461699) (lf 139104396091597)) (node (node (lf 10134659219) (lf 10201653272) (lf 10134659219) (lf 10134659219)) (lf 103366241058964) (lf 1745091) (lf 17181909224)) (node (node (lf 837756402579759250) (lf 100065759117336) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107771) (lf 68725718556749) (lf 3293453)) (node (node (lf 3422904355) (lf 14227783764) (lf 3422904355) (lf 3422904355)) (lf 13624713411) (lf 129757943210148) (lf 3424579))) (node (node (node (lf 684626317392527492) (lf 3506557) (lf 684626317392527492) (lf 684626317392527492)) (lf 4228259887) (lf 7315497029) (lf 62129856897103)) (node (node (lf 99516339658901) (lf 1106016) (lf 99516339658901) (lf 99516339658901)) (lf 1515577) (lf 5839052823) (lf 140754468831452)) (node (node (lf 10805813403) (lf 109963242962996) (lf 10805813403) (lf 10805813403)) (lf 139100906021037) (lf 53332690034767) (lf 3195163)) (node (node (lf 125905692565667) (lf 16643981398) (lf 125905692565667) (lf 125905692565667)) (lf 117111747322053) (lf 136355549880520) (lf 3424597))) (node (node (node (lf 918828892453732484) (lf 12214255621) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452263) (lf 6376005711) (lf 140203907735759)) (node (node (lf 100615985504407) (lf 10201735192) (lf 100615985504407) (lf 100615985504407)) (lf 991289) (lf 6510157849) (lf 140754603065534)) (node (node (lf 4228112411) (lf 119858981978166) (lf 4228112411) (lf 4228112411)) (lf 8523341879) (lf 139652943790286) (lf 3162411)) (node (node (lf 100617059360931) (lf 16912449632) (lf 100617059360931) (lf 100617059360931)) (lf 98530627489893313900199942) (lf 129758144315562) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (node (lf 129204227498147) (lf 138555109113976) (lf 129204227498147) (lf 129204227498147)) (lf 1663051) (lf 132507057873125)) (node (node (lf 401425) (lf 16107044869) (lf 401425) (lf 401425)) (lf 92484965266054652776169490) (lf 62128917192783) (lf 141303419347153)) (node (node (lf 50031738724379) (lf 1187942) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559963) (lf 53332555817045) (lf 3416479)) (node (node (lf 6509830169) (lf 139650460008506) (lf 6509830169) (lf 6509830169)) (lf 1441185969646010416) (lf 1876069) (lf 3391803))) (node (node (node (lf 1613957) (lf 3424633) (lf 1613957) (lf 1613957)) (lf 90673421238059478307651620) (lf 1053955576194228418) (lf 9298240007368016167116)) (node (node (lf 1237139) (lf 12214919222) (lf 1237139) (lf 1237139)) (lf 11437260579666835947558) (lf 119860996096146) (lf 140754200363192)) (node (node (lf 1286173) (lf 10201251864) (lf 1286173) (lf 1286173)) (lf 68723570860077) (lf 139103053766869) (lf 3244303)) (node (node (lf 11476983971) (lf 14227914836) (lf 11476983971) (lf 11476983971)) (lf 1663171) (lf 61029808365607) (lf 3342661))) (node (node (node (lf 630801) (lf 3408255) (lf 630801) (lf 630801)) (lf 7449468971) (lf 14832738507) (lf 69826438324327)) (node (node (lf 6641530511650192507012) (lf 1106022) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524279136309) (lf 8120885333) (lf 2089087)) (node (node (lf 10805813397) (lf 12080382004) (lf 10805813397) (lf 10805813397)) (lf 851282596235411612) (lf 69825498701903) (lf 3490079)) (node (node (lf 1026915284114751620) (lf 125358956118106) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 7822338331541218279556) (lf 59930565173291) (lf 3473751))) (node (node (node (lf 385055) (lf 13422362629) (lf 385055) (lf 385055)) (lf 7583703087) (lf 6375989319) (lf 1144046262788374734)) (node (node (lf 1253401) (lf 12215001142) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 52233044189259) (lf 141304359002353)) (node (node (lf 10805829787) (lf 128655075131446) (lf 10805829787) (lf 10805829787)) (lf 69823216705583) (lf 53332690051153) (lf 3309867)) (node (node (lf 3288653861) (lf 131956697071716) (lf 3288653861) (lf 3288653861)) (lf 44535120453701) (lf 68727060930667) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 58829979639883) (lf 139104127639781)) (node (node (lf 1450129) (lf 16912449541) (lf 1450129) (lf 1450129)) (lf 11363446580124630417428) (lf 101553901283135817486237712) (lf 9445818464107209818288)) (node (node (lf 10404224882845128286226) (lf 16107315312) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104466222637210) (lf 51133398294605) (lf 3383707)) (node (node (lf 1335331) (lf 13422559304) (lf 1335331) (lf 1335331)) (lf 1441184869865881632) (lf 1603340847750594596) (lf 3277119))) (node (node (node (lf 581639) (lf 3539321) (lf 581639) (lf 581639)) (lf 15906218155) (lf 5436448843) (lf 9298226494919463764140)) (node (node (lf 46732801122323) (lf 13422878792) (lf 46732801122323) (lf 46732801122323)) (lf 11437260579116744491030) (lf 51132995510293) (lf 208915598770236)) (node (node (lf 6241361947) (lf 10201382936) (lf 6241361947) (lf 6241361947)) (lf 8389107757) (lf 139103053717661) (lf 3358995)) (node (node (lf 6778298403) (lf 138552693194836) (lf 6778298403) (lf 6778298403)) (lf 55530505183301) (lf 1612349146650951718) (lf 3162443))) (node (node (node (lf 1286289) (lf 3539327) (lf 1286289) (lf 1286289)) (lf 91277957943850287122169894) (lf 15906513101) (lf 69826438324271)) (node (node (lf 47830433718291) (lf 16107233392) (lf 47830433718291) (lf 47830433718291)) (lf 3825655833) (lf 6510272537) (lf 210015244501054)) (node (node (lf 14832345237) (lf 131953475846196) (lf 14832345237) (lf 14832345237)) (lf 1135011022027194524) (lf 52232909938719) (lf 3195173)) (node (node (lf 6912532515) (lf 136354072559706) (lf 6912532515) (lf 6912532515)) (lf 8412670172896167501956) (lf 13355938164705535475754) (lf 3440987))) (node (node (node (lf 1433745) (lf 704517) (lf 1433745) (lf 1433745)) (lf 7583703085) (lf 14027448519) (lf 1974385)) (node (node (lf 84122774184073) (lf 13422960712) (lf 84122774184073) (lf 84122774184073)) (lf 136351858475160) (lf 1558297154291458074) (lf 141304291885296)) (node (node (lf 10671579287) (lf 139650191573046) (lf 10671579287) (lf 10671579287)) (lf 105015911309487) (lf 6510321697) (lf 3375413)) (node (node (lf 1333096279248781348) (lf 15704342630) (lf 1333096279248781348) (lf 1333096279248781348)) (lf 5436416069) (lf 59930565189677) (lf 3359079)))) (node (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 120410416455883) (lf 139104127639725)) (node (node (lf 1812111379) (lf 139271) (lf 1812111379) (lf 1812111379)) (lf 103915996881045) (lf 1080978823360118928) (lf 24831082546)) (node (node (lf 120409073885339) (lf 16912621692) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 68725718605853) (lf 3178765)) (node (node (lf 6644080675) (lf 131954818023496) (lf 6644080675) (lf 6644080675)) (lf 5033746499) (lf 130307766132901) (lf 3440961))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (lf 15906349229) (lf 5436448837) (lf 69826572574827)) (node (node (lf 83418980732527781374738436) (lf 1106006) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 104465954168998) (lf 14295802005) (lf 1711436585126035516)) (node (node (lf 4093878293) (lf 138548666662936) (lf 4093878293) (lf 4093878293)) (lf 95509714816837451367415836) (lf 1135028616763637916) (lf 3277077)) (node (node (lf 6778429477) (lf 15301640278) (lf 6778429477) (lf 6778429477)) (lf 97926681079912863791333380) (lf 136904835899593) (lf 3178833))) (node (node (node (lf 1679493) (lf 10200743941) (lf 1679493) (lf 1679493)) (lf 11745452199) (lf 8707854109071898132676) (lf 110621361574202983892762670)) (node (node (lf 47832446984211) (lf 16912539772) (lf 47832446984211) (lf 47832446984211)) (lf 8120639541) (lf 6510256201) (lf 141304358887615)) (node (node (lf 2214846491) (lf 102266795671606) (lf 2214846491) (lf 2214846491)) (lf 4228341791) (lf 69825364418591) (lf 3408169)) (node (node (lf 56628003266595) (lf 835680) (lf 56628003266595) (lf 56628003266595)) (lf 56630151028807) (lf 131407546245291) (lf 3318163))) (node (node (node (lf 1695879) (lf 786437) (lf 1695879) (lf 1695879)) (lf 3959857203) (lf 14966972619) (lf 1657386792662171728)) (node (node (lf 720660063086346376) (lf 1187926) (lf 720660063086346376) (lf 720660063086346376)) (lf 33539064422427) (lf 122610379350219) (lf 3187075)) (node (node (lf 14966579351) (lf 119859250413626) (lf 14966579351) (lf 14966579351)) (lf 140200551866527) (lf 6913040483) (lf 3506485)) (node (node (lf 1333096279248764936) (lf 17046683750) (lf 1333096279248764936) (lf 1333096279248764936)) (lf 128107132035269) (lf 62129722662989) (lf 3506535))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309933) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10994520702001000833058) (lf 136355548954736) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1044945627757707400) (lf 68726792429613)) (node (node (lf 1187857) (lf 1089638) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 8781650092566125297862) (lf 1657386792527724592)) (node (node (lf 50029859676187) (lf 15301640209) (lf 50029859676187) (lf 50029859676187)) (lf 11584825526706189451290) (lf 14698504347) (lf 3293443)) (node (node (lf 6509830175) (lf 131953878499386) (lf 6509830175) (lf 6509830175)) (lf 1144019320927797406) (lf 6913024067) (lf 3473719))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (lf 4094009381) (lf 129207314800843) (lf 139104396091565)) (node (node (lf 10403094675) (lf 12080021511) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 1745043) (lf 140754200363192)) (node (node (lf 981871590655615122) (lf 102264782405656) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504365) (lf 68725718556701) (lf 3326221)) (node (node (lf 6644129827) (lf 119860995244116) (lf 6644129827) (lf 6644129827)) (lf 1614019) (lf 127558718357668) (lf 3178821))) (node (node (node (lf 900799099506311300) (lf 3539325) (lf 900799099506311300) (lf 900799099506311300)) (lf 7449485359) (lf 7315628109) (lf 62129856897071)) (node (node (lf 117108525703317) (lf 15301640199) (lf 117108525703317) (lf 117108525703317)) (lf 3825655861) (lf 1540282755446259734) (lf 140754468831420)) (node (node (lf 10537361557) (lf 116560312827956) (lf 10537361557) (lf 10537361557)) (lf 139100906021021) (lf 69825498701915) (lf 3244315)) (node (node (lf 125906229436579) (lf 16912449622) (lf 125906229436579) (lf 125906229436579)) (lf 125907840344261) (lf 1925227) (lf 3359063))) (node (node (node (lf 253969) (lf 12214902838) (lf 253969) (lf 253969)) (lf 16040583343) (lf 7449747535) (lf 140203907735727)) (node (node (lf 711652314142883974) (lf 12080021521) (lf 711652314142883974) (lf 711652314142883974)) (lf 8120639513) (lf 8120967193) (lf 140754602934462)) (node (node (lf 6375596059) (lf 12214599734) (lf 6375596059) (lf 6375596059)) (lf 8523341871) (lf 122610177917086) (lf 3195179)) (node (node (lf 95668720124038) (lf 17046683744) (lf 95668720124038) (lf 95668720124038)) (lf 109964519030918) (lf 130857655943338) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 129205167038635) (lf 139654620758136) (lf 129205167038635) (lf 129205167038635)) (lf 50033081294923) (lf 139104396091627)) (node (node (lf 663569) (lf 16107217008) (lf 663569) (lf 663569)) (lf 1482805) (lf 62128917192781) (lf 9445818464107210014928)) (node (node (lf 50029859659795) (lf 15704342545) (lf 50029859659795) (lf 50029859659795)) (lf 103916399583387) (lf 53332555817037) (lf 3449251)) (node (node (lf 87046200935750735069642768) (lf 116561655005256) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1441185969646010400) (lf 59930162520101) (lf 3440955))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (lf 11879686315) (lf 1053962173263995074) (lf 9298240007368016167084)) (node (node (lf 1269907) (lf 12482723847) (lf 1269907) (lf 1269907)) (lf 11437260579666835947542) (lf 1744981) (lf 2072701)) (node (node (lf 2214830107) (lf 119856968712216) (lf 2214830107) (lf 2214830107)) (lf 4094074925) (lf 139103053766861) (lf 3260687)) (node (node (lf 93469629776035) (lf 128657088397396) (lf 93469629776035) (lf 93469629776035)) (lf 1613893) (lf 1612349146651181126) (lf 3211591))) (node (node (node (lf 368669) (lf 3441023) (lf 368669) (lf 368669)) (lf 4228243495) (lf 15906480331) (lf 61030076833871)) (node (node (lf 7822122132367603810436) (lf 15704342535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 466999) (lf 5839167513) (lf 69826438225983)) (node (node (lf 12684894365) (lf 125356405981236) (lf 12684894365) (lf 12684894365)) (lf 1135011022429913260) (lf 69825498701855) (lf 3522847)) (node (node (lf 1026919682631049348) (lf 14630568026) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 8412634141899923931268) (lf 59930564976683) (lf 3490135))) (node (node (node (lf 647215) (lf 13422862408) (lf 647215) (lf 647215)) (lf 7583703087) (lf 7449731143) (lf 1144046262788374702)) (node (node (lf 18143619751945) (lf 12482723857) (lf 18143619751945) (lf 18143619751945)) (lf 136901614280857) (lf 52233044189211) (lf 141304358969585)) (node (node (lf 10805829783) (lf 131953610063926) (lf 10805829783) (lf 10805829783)) (lf 69823216705567) (lf 6510338081) (lf 3457325)) (node (node (lf 3825524773) (lf 136354743648356) (lf 3825524773) (lf 3825524773)) (lf 40136939708425) (lf 62129722712109) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 58829979607107) (lf 130307900350669)) (node (node (lf 1712273) (lf 16912523388) (lf 1712273) (lf 1712273)) (lf 11363464594523139899412) (lf 132505178595529) (lf 9445818464106941382832)) (node (node (lf 10404368998033204142098) (lf 16643981329) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855787295844155546) (lf 68725718605909) (lf 3178761)) (node (node (lf 2617548835) (lf 125357748158536) (lf 2617548835) (lf 2617548835)) (lf 1597507) (lf 1603336999258325028) (lf 3350935))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (lf 12685025453) (lf 5167996997) (lf 9298240007367613317292)) (node (node (lf 29139004497941) (lf 14227767303) (lf 29139004497941) (lf 29139004497941)) (lf 105015777091751) (lf 1531274456545656852) (lf 208915598639164)) (node (node (lf 2214830101) (lf 128653061865496) (lf 2214830101) (lf 2214830101)) (lf 8389107741) (lf 1135028616763703500) (lf 3490067)) (node (node (lf 55528894275619) (lf 139652204838996) (lf 55528894275619) (lf 55528894275619)) (lf 55531042054213) (lf 13208364209366475784230) (lf 3195211))) (node (node (node (lf 1417361) (lf 1105925) (lf 1417361) (lf 1417361)) (lf 11879702699) (lf 14832738501) (lf 69826438291535)) (node (node (lf 30238650343447) (lf 16643981319) (lf 30238650343447) (lf 30238650343447)) (lf 8120639543) (lf 8120885321) (lf 1720444884026638398)) (node (node (lf 14832607389) (lf 136351522422836) (lf 14832607389) (lf 14832607389)) (lf 1564735) (lf 69825364451407) (lf 3211559)) (node (node (lf 3691372583) (lf 138553095848026) (lf 3691372583) (lf 3691372583)) (lf 1630279) (lf 13355929156955920744490) (lf 3490139))) (node (node (node (lf 1695889) (lf 1089622) (lf 1695889) (lf 1695889)) (lf 925745) (lf 14966989007) (lf 62129856946257)) (node (node (lf 101715094462613) (lf 14227767313) (lf 101715094462613) (lf 101715094462613)) (lf 136351858458776) (lf 12765570287955624935450) (lf 141304291852528)) (node (node (lf 12819095707) (lf 109963645616186) (lf 12819095707) (lf 12819095707)) (lf 105015911309471) (lf 53332555735073) (lf 3391797)) (node (node (lf 1333091880531165192) (lf 16107044966) (lf 1333091880531165192) (lf 1333091880531165192)) (lf 44535120437257) (lf 68726792478797) (lf 3408231)))) (node (node (node (node (lf 73733) (lf 3424627) (lf 73733) (lf 73733)) (lf 3288703019) (lf 129206509478091) (lf 139104396091621)) (node (node (lf 1812127763) (lf 1187847) (lf 1812127763) (lf 1812127763)) (lf 103366442524836) (lf 1080978823360086160) (lf 2039929)) (node (node (lf 102815008776339) (lf 17046683665) (lf 102815008776339) (lf 102815008776339)) (lf 4094124085) (lf 68725987057749) (lf 3195149)) (node (node (lf 2886000675) (lf 136352864600136) (lf 2886000675) (lf 2886000675)) (lf 6644392003) (lf 128108474179749) (lf 3473729))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 6241787981) (lf 62129856929871)) (node (node (lf 99516071190675) (lf 14630469639) (lf 99516071190675) (lf 99516071190675)) (lf 104465954168982) (lf 121510330671253) (lf 141304224653533)) (node (node (lf 6241361941) (lf 139648178307096) (lf 6241361941) (lf 6241361941)) (lf 103916399665325) (lf 1135028616360984732) (lf 3277079)) (node (node (lf 55528894341157) (lf 835670) (lf 55528894341157) (lf 55528894341157)) (lf 117111478853827) (lf 136905372803273) (lf 3211601))) (node (node (node (lf 1417373) (lf 10201636888) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 1695823) (lf 140203907735787)) (node (node (lf 47832447049751) (lf 17046683655) (lf 47832447049751) (lf 47832447049751)) (lf 3825639449) (lf 8120967253) (lf 141304358756543)) (node (node (lf 4228128799) (lf 109963377180726) (lf 4228128799) (lf 4228128799)) (lf 8523341883) (lf 105784551419033653416149022) (lf 3424553)) (node (node (lf 56628540137507) (lf 15704342624) (lf 56628540137507) (lf 56628540137507)) (lf 56630687899719) (lf 130857723322570) (lf 3342687))) (node (node (node (lf 1433759) (lf 1089632) (lf 1433759) (lf 1433759)) (lf 3557187619) (lf 16040714443) (lf 1657386792662171696)) (node (node (lf 828746454143238280) (lf 14630469649) (lf 828746454143238280) (lf 828746454143238280)) (lf 32439015923739) (lf 14832853195) (lf 3195139)) (node (node (lf 14966841503) (lf 12483035194) (lf 14966841503) (lf 14966841503)) (lf 140200551833775) (lf 7181475939) (lf 3522869)) (node (node (lf 1400875) (lf 131957099724906) (lf 1400875) (lf 1400875)) (lf 128106595131529) (lf 62129722662957) (lf 3539303))))) (node (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 10994736874783114616866) (lf 138554572243056) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1044949476249747592) (lf 110016382146554406048989228)) (node (node (lf 139273) (lf 15704342533) (lf 139273) (lf 139273)) (lf 3959840803) (lf 1712209) (lf 132507192107241)) (node (node (lf 32437539397651) (lf 15302008932) (lf 32437539397651) (lf 32437539397651)) (lf 11584834533905444192282) (lf 999920078253801626) (lf 3326211)) (node (node (lf 2214830105) (lf 136351925076026) (lf 2214830105) (lf 2214830105)) (lf 4228358201) (lf 6913024035) (lf 3522871))) (node (node (node (lf 1220741) (lf 3375481) (lf 1220741) (lf 1220741)) (lf 7315234853) (lf 129207314768067) (lf 139104127590605)) (node (node (lf 1220755) (lf 12080701492) (lf 1220755) (lf 1220755)) (lf 30239992635415) (lf 1794243) (lf 17181909176)) (node (node (lf 981886983818403986) (lf 109961363914776) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064504349) (lf 105180088500219139439820828) (lf 3162383)) (node (node (lf 11208532131) (lf 14227865684) (lf 11208532131) (lf 11208532131)) (lf 13624729795) (lf 129757741613220) (lf 3195205))) (node (node (node (lf 237585) (lf 3359103) (lf 237585) (lf 237585)) (lf 3154468903) (lf 14027432139) (lf 69826572574799)) (node (node (lf 117110136316053) (lf 15301927012) (lf 117110136316053) (lf 117110136316053)) (lf 3825655861) (lf 6510272597) (lf 140754468700348)) (node (node (lf 12684861595) (lf 12080300084) (lf 12684861595) (lf 12684861595)) (lf 139100905971885) (lf 53332690034719) (lf 3277083)) (node (node (lf 125906229502117) (lf 17046683734) (lf 125906229502117) (lf 125906229502117)) (lf 125908377215173) (lf 61030211084363) (lf 3408215))) (node (node (node (lf 385041) (lf 12482723845) (lf 385041) (lf 385041)) (lf 1450033) (lf 5302214727) (lf 140203773485263)) (node (node (lf 819738705199775878) (lf 12080783412) (lf 819738705199775878) (lf 819738705199775878)) (lf 101717107974297) (lf 8120770585) (lf 140203706269886)) (node (node (lf 6375858207) (lf 125356540198966) (lf 6375858207) (lf 6375858207)) (lf 8523341855) (lf 139652943790238) (lf 3244331)) (node (node (lf 100066766635142) (lf 15301656676) (lf 100066766635142) (lf 100066766635142)) (lf 113263053914246) (lf 1941613) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 102816082649251) (lf 139654889193596) (lf 102816082649251) (lf 102816082649251)) (lf 50032947060803) (lf 132507057873101)) (node (node (lf 1187977) (lf 16643981317) (lf 1187977) (lf 1187977)) (lf 11363464596172608782372) (lf 62128917192777) (lf 9445818464107210014896)) (node (node (lf 50031738740763) (lf 15704662122) (lf 50031738740763) (lf 50031738740763)) (lf 105015911211163) (lf 68725987057755) (lf 3482023)) (node (node (lf 88521290514576) (lf 13422477384) (lf 88521290514576) (lf 88521290514576)) (lf 1441185969645944864) (lf 55531981545509) (lf 3522875))) (node (node (node (lf 188423) (lf 3473785) (lf 188423) (lf 188423)) (lf 11611234469) (lf 1053962173398212802) (lf 8855504637150434525356)) (node (node (lf 1220629) (lf 12483354682) (lf 1220629) (lf 1220629)) (lf 11437233557518980268054) (lf 6241820741) (lf 68726792364093)) (node (node (lf 1946378261) (lf 10201333784) (lf 1946378261) (lf 1946378261)) (lf 4094074909) (lf 139103053766813) (lf 3293455)) (node (node (lf 1351717) (lf 131955623329876) (lf 1351717) (lf 1351717)) (lf 55530236715075) (lf 1612349146651181094) (lf 3342663))) (node (node (node (lf 630813) (lf 3473791) (lf 630813) (lf 630813)) (lf 7449468967) (lf 14027432133) (lf 61030076833839)) (node (node (lf 7822230220957683957892) (lf 15704580202) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3825655833) (lf 6510272585) (lf 210015244632158)) (node (node (lf 14832378013) (lf 12080431156) (lf 14832378013) (lf 14832378013)) (lf 1135011022429913244) (lf 52232909938767) (lf 3178785)) (node (node (lf 1368103) (lf 128657491050586) (lf 1368103) (lf 1368103)) (lf 8412670170696942895236) (lf 61030076801067) (lf 3359067))) (node (node (node (lf 9961593105864873607174) (lf 14227767301) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 401453) (lf 7449862223) (lf 1080995317913600174)) (node (node (lf 1677893641) (lf 12483436602) (lf 1677893641) (lf 1677893641)) (lf 101717040857240) (lf 51133398212635) (lf 141304224751857)) (node (node (lf 12819112095) (lf 136351656640566) (lf 12819112095) (lf 12819112095)) (lf 69823216672799) (lf 53332689952801) (lf 3522863)) (node (node (lf 3288637449) (lf 138553766936676) (lf 3288637449) (lf 3288637449)) (lf 5436416071) (lf 68726792478821) (lf 3457381)))) (node (node (node (node (lf 1597603) (lf 3539313) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 12175256455500821782594) (lf 130307900350637)) (node (node (lf 1204243) (lf 17046683653) (lf 1204243) (lf 1204243)) (lf 11363464596172608667668) (lf 132505178579145) (lf 9445818463007429755056)) (node (node (lf 102815008792731) (lf 16644186232) (lf 102815008792731) (lf 102815008792731)) (lf 103366643761306) (lf 51133398294557) (lf 3211529)) (node (node (lf 2885984291) (lf 13422608456) (lf 2885984291) (lf 2885984291)) (lf 4765294659) (lf 1603340847750348836) (lf 3375425))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (lf 12684992677) (lf 6241755211) (lf 1957999)) (node (node (lf 46732801155093) (lf 14228185172) (lf 46732801155093) (lf 46732801155093)) (lf 101717107859607) (lf 14832804037) (lf 1711436585126035516)) (node (node (lf 4093911069) (lf 131951596797976) (lf 4093911069) (lf 4093911069)) (lf 68723570810925) (lf 995415378645057692) (lf 3178773)) (node (node (lf 3557138469) (lf 14630469718) (lf 3557138469) (lf 3557138469)) (lf 55531042086981) (lf 136905372803301) (lf 3244363))) (node (node (node (lf 1679505) (lf 1187845) (lf 1679505) (lf 1679505)) (lf 12819243183) (lf 15906480325) (lf 69826438291503)) (node (node (lf 47832447000599) (lf 16644104312) (lf 47832447000599) (lf 47832447000599)) (lf 466997) (lf 5839069209) (lf 1720444884026638398)) (node (node (lf 8117414157133615939732) (lf 138550545711156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228341815) (lf 69825364451359) (lf 3227943)) (node (node (lf 6912598055) (lf 139652607492186) (lf 6912598055) (lf 6912598055)) (lf 43435608825923) (lf 13355938164155175485482) (lf 3277149))) (node (node (node (lf 1302663) (lf 14630469637) (lf 1302663) (lf 1302663)) (lf 97318457409680) (lf 16040730831) (lf 62129856946225)) (node (node (lf 101715094462601) (lf 14228267092) (lf 101715094462601) (lf 101715094462601)) (lf 1531963) (lf 1558296054712582170) (lf 141304157634800)) (node (node (lf 14966579355) (lf 116560715481146) (lf 14966579355) (lf 14966579355)) (lf 140200551866551) (lf 6510223393) (lf 3424565)) (node (node (lf 1333096278577676296) (lf 16643981414) (lf 1333096278577676296) (lf 1333096278577676296)) (lf 12101424440460528091144) (lf 68726792478765) (lf 3424615)))) (node (node (node (node (lf 172037) (lf 3473779) (lf 172037) (lf 172037)) (lf 7315234859) (lf 129206375243971) (lf 132507057823949)) (node (node (lf 3422773267) (lf 1187975) (lf 3422773267) (lf 3422773267)) (lf 103366442524820) (lf 1080978823225868432) (lf 25233924152)) (node (node (lf 120409073901723) (lf 17046839422) (lf 120409073901723) (lf 120409073901723)) (lf 4094124077) (lf 68725987057741) (lf 3244301)) (node (node (lf 3422871587) (lf 138551887888456) (lf 3422871587) (lf 3422871587)) (lf 11880144576919061954627) (lf 130307497435301) (lf 3522881))) (node (node (node (lf 4899151881) (lf 3441021) (lf 4899151881) (lf 4899151881)) (lf 3288719403) (lf 7315529805) (lf 62129856929839)) (node (node (lf 117108257235091) (lf 14630838362) (lf 117108257235091) (lf 117108257235091)) (lf 101167352037526) (lf 120960574849172) (lf 141304224653501)) (node (node (lf 6241624093) (lf 100067638165556) (lf 6241624093) (lf 6241624093)) (lf 103916399665309) (lf 1826911) (lf 3424537)) (node (node (lf 88255274414894044026257412) (lf 15704342614) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 125907571876035) (lf 136355549880548) (lf 3244369))) (node (node (node (lf 1679517) (lf 12080021509) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 5436465227) (lf 132507192090831)) (node (node (lf 84022336846697872777953286) (lf 17046757502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8120639541) (lf 6510256153) (lf 140203773386943)) (node (node (lf 6375612447) (lf 116560447045686) (lf 6375612447) (lf 6375612447)) (lf 4228309039) (lf 140202699612367) (lf 3457321)) (node (node (lf 56628540203047) (lf 16107044960) (lf 56628540203047) (lf 56628540203047)) (lf 56630687883331) (lf 130857723322538) (lf 3375457))) (node (node (node (lf 1695903) (lf 15301640197) (lf 1695903) (lf 1695903)) (lf 3557187603) (lf 14966972615) (lf 13577312605488510795824)) (node (node (lf 828750302635278472) (lf 14630920282) (lf 828750302635278472) (lf 828750302635278472)) (lf 11584834534455804051498) (lf 14832853147) (lf 3219847)) (node (node (lf 1318945) (lf 125356808634426) (lf 1318945) (lf 1318945)) (lf 140200551833759) (lf 6778806339) (lf 3359031)) (node (node (lf 58827831877675) (lf 136355146301546) (lf 58827831877675) (lf 58827831877675)) (lf 1044949476249747652) (lf 68727060930637) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p2465411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c445cac2ab172721343c1c82d0f052e462d78b8f909a2e3641687f694df06ec1478a8f14dd2e2e320890a97130c741804b37966e0aac40d883d0f012e1e38988190d352e1618d86b4970709d40fc4b8191f623dc5bfc4c712052df6038805316f702b409240a780a6216405380ce96f301cc038834115a60e025bbc2750cf92dd6361891a96e718ec3674b718952048a5b7c8490ee52db618d86c896d729442c94b698afa164a5b3c35d15292d9637586c496c71bac3614b6190a61e7e1c687118e221e7a5afc8470e262d763f4859296b7192c2d64b598c762d525abc83f0e1a1fb42c94b558a921b3a5a9ca1b16712d460f5867c969f1ae450dca1b0fd92d36174829c9697123c3424b498c9616ba5a3c2ab03d60e2a5a2c3b30b212d0e06b8b4186ae0ab259fc51d0d612cf62f386c8967707642d84b398bde1aca59bc2810d352cd62f485908dfb20dc37e4b3383160e4a38ec71d00dd28b61ee848f0cf628b44064b3184f20ab2597c5d70ba610e420b4b2d830a0d841c840b5816a0a42595c31d0719287616d882b84f60c74147471b8e36014237dca1d10551be637d86f8965317bc3584b2786621ad2592c0b705212c8e1da8b218b222c7e50e87ec963b0eac58a84fd0d8507fe0ff820309e613c40858111082a104451946d586ba1b523d9c8350f650d3e1d1844907a10d361a7805d06990ade0d382b705412c6e36386c50a662b1a58cc57b13ed2c5e229844f0b412c5652b8428961b11541e54a4388aa0f423bac52f14850aa61548774961720bc34f4b01897a102254dca9b0ee92b6e44385ef10fd2b6611b806295371c2c42dc8290d3d215617686a683e30bb4352401b83e20b5c00d47eb8d6207d654688388037217c0f8888f10e60b0c3548adb10b6034442b88550042007400d82cd10c62aa453d81cf1536222c13a81f50eb61c2c3f58acf10d6011407e80c7099221ba567c5bb16012a6e56d885b01a2215c42a801b0b7a011407f80fd029605bc0c741f1911e07c454d4acd8cba297254dc6a715b6216c566885f0042007c175886304f20a4c3ba870b0eb6008400e8b0c94f3179c34041f1911e21cc43d81f1099e21ac35485bd0b76222c43f888315da2b6458542a9907a1d6a0f8cacd10be2b6c42d8021003e0bac431827905261dd4385875b0f3207c444b836314f22a6a0f8c021003a1bb4445827503e20aa43748acf07152c4e2a48b1186c61b4a587c82d0f911f1642487c4959b21cc56d885b05da034443d86a9099e21ac5668883039e076453d8862961b29e40fb4b0b8042007413a81fa95fb29cc3f44acd8b762b344418afd10fd2c2639688070f252c1e2c18b0587ba16b2567c33111251cc62318ace8e1301bc3848730960715042794b0191062bb443f4aff85d21aa256dcadb10e52bf656c8aec95f7187c03147618e221d8257cc6550d9d2bde416875c95eb2a343f44af395d21ad2578c54b0dad2bbe2f386b295db008c0108a8895d70f1c2d04ac78c462b1a574ca1b0eed2b9e3208ae58af616b2571c57b0b612b862bd86410b5d2b7e1bb831295bb15243694adb89a621ea56ccac90eb51f7e3678a8d0fbd2b5e130808295ab16dc3514ad385d21a9a568cacb0f312b3e23286ce959b008400e81f695272a4c34f4acb907a1dd2564c83d0fd52b1e3128062958b28c43ac4ac394fe1b42560cabb0da52afe3bf88490f2d2af6386882a8e8320d43a04abb908e1c4c413869e95731c34415869e956f1b4c23786d08e5301bc08a87290e8720dc3a14ab58bf229b2559c7730e262ac642386d2955f0d041894aad908e1c4c406867c955720bc3fc85ae95530ba415e475f86461ad2387c70f0ebd2a9e34d877310922062552c62900c52a8e38988470d9d2a8641e883a953f143c54ec70b10761ad254dc021003e09e414982ab153328c43b94a978e161fd254ac5450da51df6388877c952720a441e877505252a462ca8a8f8fde1de2546c849108d2a2e28786b4951315ec2ca4757904a1d5a543c2ff0f131c4c3c44a858042007c1494a83878e1022540c6130d8929fe416884c94fb160c34d4a4f949e1dd253dc2e9057d29e60ec888294ef1d1c3b4c8070ed129d613d8329051d29ce42487f294e311540314a6f876a1652536c57b0b2529ae0aa853b089611642f14a578896295a534c7b3106a1e92533c5a50b46115c1e54a5f8902297a532c2150bc9298e2be85e90ba5298641c87ff90921ffa52fc2650105297637686e094b707cc3f98a5990921d6252bc44d0d8529563318a538dd61b82528c7eb149f20f44144a4d8f0a1fe640a87f8949706bc2d347ef8e1e1fba524c0d70559291e0ec82aa948b07242d34a2d8e2628b2521c52d00c529061a28a2a947f177c2f2823b089a018a51ec1cf147706bc0d6471d8e521bfe02886ff0e3928e631c89da946f18e42d74a358df602cc37cc6f9000928ce00280510df220d438d4a3190921dfa517c727106a1eea516c7f30b5928ae30d861900c528a61b486d0944f17e4512c3310d65288e1da89929443001403786fd106e1ca250fc72900dd28763588a1b8e1a20fa50cc69b0d3e20644248826942f0e8c2ee4a15878e135626a89b909c2263a26ac4d109aa264a168c2d105b624fa509c9bb09a22762508ca111426268c26889a69427137426589b8942326c44e184c713c1) (ReplayFast.packedGroup 6 0xd4a62ec4cf131929f65de86d0903720f440d8a7c98b710942ee43eb87d619ea62ccadd1345200e40a880298af0a3c3bbc82d0eed200641e880098ab18542ee84490b41314e0a4831298a305dc1894c4f8c1e18440314c4d94561b12625c20d06211c9e393806e989308cc10c4c478a420ce619c86b4988b094412782aa86df0dbc2a686d2988704f4148472380a21f6c3914c418bd61aca409c50f13491f8e40988150fc5306660c867a987f2dcc0fa8bdc96132c2403746fd8dfa00123d4c7db0f5130f62878bdc98770c6c1884c398c822d523d3c8370f4d30de2f489ac986b06ac1884c338a1e1ac2618c1f50d6530be31b86e6985b096c18c4c2b83ba161c2d74c298c961b3a517ca2f00dd309e10a8310984b17ac4d64c2387aa121c2004c218bf2306a5ddc67b0fe72eec3f94c1f931a133c4d34c1d89a6269a60dc67d18331acc60bcaa1101d2bee18c8311028e28fa316c6130bbd18863108afa8c5718ac030862c982b164c2cb857f0771304e5e085ae8fef20b43fb85ae9823017c02e862e95872b0c3fb4c0f93be27944be827506ba0e2a5bdc311062e0dd45bd4a4f949e0a3a606c5330a62018a605c05f00c20d2a604c17d0705301e24786390bd619ea602c2a1053a05440664c038646260a533ca6700561692600c45309312ffe1668bfd85022fee1ab82aa97df206c34d4ad780722b5a5ecc66506f21b8a5ebc5b70b512f4e13d827912b52ece0dd8bb3175110ae28383ab08552f1e2bd857d13e52a5e1ee869b152e16b2393c8350e4d2ece547828e95fb0e8c215473d8b5a2bf42c840df80de037c39688070e792eae13d828e97030ddc160453d8dd21b82077c0ef0a7a14ac5c04ba78dda1a8a1dec5bd077914f607784a10a792e7613a86848a7b014c02b853c8f8720b43e147ed905a1fb239fc82d0e7d2de62db86a88e2717e43898ae68f6320b43d84b6f8b06192c5cd47878f421e1a58ec5f90d611dfe1aa86d081df014c02b8537120603bc5ec8916877b0254047889f00ea101c20483bd07cd12f604a80930c6e192c349860d121d03be5fd8bd7120e2f4c02a8053097a03bc48f86e50d4e1a8c37082c3163a2f1c343890b0d8a0c6c5bc834b11ce0ddc0dd88eb04f207641478b6f0efd2c7603980750dc219bc31b8b9d0bce2c725cec90b12261a8c48385c1173a20b44088b76973b1fb43fb8ba911ce2b4c5ce88ea94ff2fdc3ce40ef97f6240c47f8545097a2f5c48380ef122629fc485857b0d9e213441687f7173623ac35382eb0d462ecc4714a7f812a024c31b86930c1a242c325890e908f1a6c3678a7f103903be47f8545120e2e9c18d80ef11d60d8c588884d108e20b442487f70f2e2eac35588fb1216133c3208b9d11e52eae161875d84ea0e2a077cad30d4e239c16182eb11c6062c13a81bb07261e6c416875d0eee07ec0778296974f23fc2a286c50bce2eac5be8ba69757242c32086d31747213c580c81510262dda25ec4bd11f51f265738b8f0da512f65f78bfb120623fc374891f0a8a1bbc48986c1012a02440478509174621344258847105a20f442487c90fa21e5c2798103174e133c47984bd07aa131406884d311c603fc07d86a1160112f604a8091011e100420384bd04ea0e44350810117552e8e47f854517452fbe5fd890311fe1ba448f85450dde244c5eb88fb17fa2fbc16180950122023c20084bd02020b844714bfd920e0f5448586410e1a2b9a5fdc05300ae14ea5fcc8e317a2239a5f8cab90ebd2fb61aa82ba97af014c02b8bd70a752a0e2dd8a8297d319044894ba786aa0d745d34bd797b62f5c47f8bd317d2244c5f6890f17e216ec479890b0c72240c2478bfb0dc2244c2dd88f3091e2fe25fdc6e917f3247c2a286cf04ea213c3418bf7902a204a5f8c05300ae240c29b8bf717e223ea5fbc903012a023c20488f317eb133c47d4bf3905a1fdc5cd4bf1878e2fbe26788f297db01d402b86130bba2f8e1d5842897af2f4c039807517da2f2448b8be317ae19c458ec05500a601d437486c50dca2de41a58309163a178a5f1c07300ea2f8a5f6c05300ae18745f48917120614dc27088f317d716e45754be98c3a025404986ef0b6e1a5a5f3c35d0da12f961ee8ae496d317a45b44be38c2619ba255c013002e12aa5f0c69905551cae395806e97bf18745b247e58fce1f925eec5eb0d612f6e5e4891697b3134447d4a6194c2174a5ebc07500e619ba5eac2d705212f4e5c0807500e212842b24bd18122023c1768bb8979f23ec2698902979b0ca435a4bc9979223ea41dc2db0d3d1c2e385883b164d2a0e04a808f15051c4e3f9871310721ac25e5c90f0cba1a4a5e4c4d112052f1e32e890b0b06243a52cc70b10761ac240cc69b03ee296440c4bc595721ad25e1c57b16752f065398838977f1ad40dd88450efa0a3a5dec847177721244064bb9818e04025dbc1f50d692ed635881f50d9d1bee37d869e95732ae441f4bb38b7a138c47947e195421f825d8c6390b0616b25d7c279051d0bce1aa82f30cf91dfe3bf87f3055616bc5d6c35505e718dc37142f185e2031c1794bab8316238a5d4c1bb14d92ac6389835515612e9e18988ee974b1904367470d8fee1c3442686ce97472e2c3674ba18ce217725cfc0b705252e762dd89070af62e6e0ec85ae9733076434d85af152f2a5c40d4b9786c6)) (q (ReplayFast.packedGroup 6 0x270c16f8abb18f9336e66f89be99af32646758c7d109a2af441d8cdb19ad20ee41d89e099b71344429871119b61dbc565827b095a223c46a835d05ae0c74630829106020bfc5d5838b021604440cb81b704d202ec39b87630df216241034ceb84f633a63c58cda99af13444e94a139932335c4ec894d13e209ec50989ed18fa213442987770f061c441ae82d7063a31845d5838b03d60aac44686a699cf27a42c189e684d709ac3414cd993d2192c4f34cd799b2335a672c9e31416338626889c499af32646708cd7116d338e32589f699af335c64c8ab309a2283266bcc9919ad336664c8cd919c3271c559894699bf192c4de4cd999b2252c2698921129e15ec66a8959127e337663e8281194d336e4258c7c99b309ec55988790ee62e1c2bd89fa99af2acc4f24cd585d61a9a669c64b129d33460888a32999f1ce438f48ff93b226ec2a089ca8f2b23fc008800d001e1e52666cca91351332e5c3877310f1332613a8836998f15ec4a74cc584f61e2a661c4c71391330626389d8997f26cc65ec9e31977131c4e24cb98eda1ffc0ff85d2996f25f44bb8cb5898e25e2659cc9d022532c617586a4995f2514656c94b1957131c4a34ca993b2131c4dd4ca78f16212a652c57b13b5328e26389b68f6f1c043db4ca190521e2c2bd89bc993f25242a0894695670d745598878993b1d0c50f4c9b85a21a7a43cc31d10f1326664c8c9b139215444dc4c9b8a8a15244db4c9993ca271c2a089d6992f0a041554c9593c2143c4e9447f88ea11fc2034c93842a2bea648c48d09161c72647c96b0bde259a646c1770249322e4f2850f13ad32263108063190f0f242d34c8584be098c0d64c83842a313c2ef4c81989e17725a4c583169131fe4ee850f139d31d663a8c7d86ba1b4a639cc7318f7280c2f789f098e331c44b68b7312d531e631c85d098e7280c63989f098ef2f1c2f7859098eb2c444ad4c738afa164246dc8db13fa17bc4f54c7186d21b4a637c93d13ca138c4d04c6d93e227ec5e1897298d701f43384c69890619c403e85688acf00a401382a08ac7159c03f856298cf05ec07248cb93c224e4271899c9177232c45d4c6582f603a251cca3913b92fbe047804491bf0b84166892291b717ac2fc89e891af2764272893091a7276428789ca919f143c4dc48cb919626e426c892e905b20b435886b30652252c287894891971344272892a918f201c268882091871e5428788069113004c44448bf979a1ac42fc894c917727844e184d3127122de4a5894709a22552459c3290bf2227c457cae90d6522ae2ee88590c69229e2d3883d835220f2451c92105d624fa44fc1bb14e922562ee88590c6a115c22c84be911b259c175893091130304440c2a1053e08dc0e5482d905a1ac243cc27b05ae06ec147486d86ae0b341c548698b761aa242cc5dd04661792424c18b05c20e4a41ec22f039120de1408357059a07641558835957e0e2a416c97d0a1e25ea412c2cd03b207e42698040904706e453647e38af21f8c3424019911a0062410c8751045207e4388820903b219440f4815912a2072403c87d10291f9e44888068fb722643f347d591121f6a3e8c86d0fa91f3e43087d08f9b21743e747b5910a1f323d1c8810f691e8643487a28f2b21e43d0408390b21e5201ac025006901160128044808700940214041810e00b402040118022020a007c00f0105003600680828033234c00c482391760062410c8b70031207e4558018903b236c00c481591860062403c8d700311f9e46f80188fb7233c00c47d5916600623e8c8a700311f3e45180188f9b232c00c47b5918e00623d1c8af00311e8645f80188f2b227c00c407980f2006203bc077003100ee01d8018807300e400c4035806a006203dc07b003100de01b801880a31e5402840058f2a0012037c7db00dd1c163ed87048e43201c3904707900e1c1a381c8070e051c0641287008e73209439c4719904a1c623c7c8370f691d9641b87648ea720dc3a94763906a1d8a399c82d0e650e7e416839e8f1720f45f74771907a1f423b7c83d0f151c9642487248edb21243e742538f42094a0b4c7a102d11d363d0878e8e5b1f9c39640a18fce02823a5c7e70fa91d263f387cc84572054115469b90461a6a39ac8210d351cce40e869a8e5f207c34d439f8f460e7a145c7710515094e3b7825284571db411541698e9a05a2396c74b02d105063a4814081431cd405047258e660282037c72f00dd1c86396806e80a31c94028471f8e3e0142383c72100a1001638380048e0b1c1400247038e060012380c70100091cf62bd873c98c718e4583418d8112063205dc01f017506fe01081be83c300c40f043e380660f8a1ddc02307750ee601183b8892302342484041803a0102249c08d0925300604a8c00961b00ac5864a438056290a24ec09509390f9e01d83e687cb00ec1f243cf80560f3a022c0350089127e04a849e8933025424c449b812a126a065c0270195033601380cc819f009c0674277812609da0c8c0910321010e01a804294bf00ec52f40e5806e0392073c03701cd07a601c81e881d300dc07443cb80560f2a0e6c0290399063e048818e83cf00e40f341e5807207921e8c02b07a10f3601583cc87a700ac1e941cb8052072a0e4c02903912bf62248afc869f00ac1a74c6183160b641c64c5f80c2) (ReplayFast.packedGroup 6 0x24046ac806b1372156c0d286d29ab313a46ad82d7120221ec13d83291aba35643684d5d8cae276a6adc4e91ab50696426884b0e662a843b78bcd0d660bfc29185250b96069410f87230ed6081a6adc8c110f6240416b8d5a8b9f09ec41f88390eee1ccc3c4830105fe06942e78207009a06dc08a80b30529356e13d83291aae2adc6acc84d10961ddc550876f1a8a0c945e683010a4608fc3a0871a9aaf09ec19487210e4e1d1c6ab8bcd0d66148c292871b150f0c9410f8a870ee5355e13d883f10721ddc3c4823f06011da613d83290a3a2f3441c8789151a0c0417f86d10da6153441f84e906520b5c125877704f62eac192823f03621d1c39987690b9e081a11fc27b1a8a0a440598114843b087411f8cad1aab12844a24d538a92251a6a8c4df1241353e4a98d278c82253a681c6c70d8a18a43ba46cd8b0215fc37e423f843a08fc4f186cd0942269a366c9e51202230427482f706ba0c7416b86cd0aba21e45d589d9035e349c36888530e22340c6074d279a4e168c309861d1472277a3eec64b13b9157616b831d06ba09ec3b98acb0f122a343cc830105fe1b44369838d02ca092c237812d0e4e1c243a787dd031a13342ae4d2f93be18ec4ee423f9a5e08fc65d4d4d8356085a11fcd2f043a08fc6a44d4b863a352a6a4c4c7138d2d761ab897294ef2e1c5ae4885810e022c0fd482b848a093c0f9423f847e1b362568a1086db1d143a387010ed21624103423f85ae353411f82f71a9e29dc2a486cd06da20ac3cd88850d8e0c6c2b6838c910b35242f3827b0a5e0c745d98d53110a2b1a1b6c2f70c6e09ec36286c30636302c2978bab06961dcc565823504621e646a9836d1aa226ea6a9c38b04ea27026a8c68f0d2616f424c84710bc22f1c5c34a77847e20ac4268c7c876b0ed42cb423f847e06ec63e85490a9a352453b4d4f80a60154077834b0d8d35264dd86130c3a270431d89be94ef0bdc36286c30a5e0d2c362823506361b342a481bb0c6e29dc5658799071626ec13a836d138129de3628235063606dc0d881bb0c6e09ec2748d45052202cc4dd836d138209d431d864907161e643b7830105fe228608a8a77040d0db62db868e847f08fc1b68d48847f13a4450854b047d35366a68be7109a20ae3bb882a9a9b2f9c6a6854b0a9a08fe1ae884d0eee35140dd84e91a9e214c388831d071a0e2c0448275047e231430e88d09a9f21343bb8d4510961dbc0db81b104f613a4362831b05220c0417f80b3022a1d1c3a1876910a61c444268b8d071a0e2c044826903d6287c1038b491191353636788530e2235341b68d469a9b13a436788a1909a212c3b788530e221ddc6a2827b150a1e0c1ae831d156631841c58bab05220c0417f827504d209bc0f581b10166045464b87450e8e1da410385890e0222a445088c511a20bac2db86a48b1316243994d4b816e318456882909a93214c3888d47863a06141c64d4584f60c9c64ec0b9052108fe429871110961dbc426877704f60d7418e830105fe0a441c5809b022a08fc64e4d438022003401c4d41852204bc1804d3f807e07e269ec5d30872175a69dc7430eca081c182809b022934e632589f89a6f17ec246867a9a5309ec1ae831d1a5134d60dd8d3395362eaa698c1bb0b2d34be697821c99eb214c388884b0ede21343bb827b06ba0c7467a4d2f99ee34b625089b499ef128467b8549134534ae12587289a530a44180838b18c20e3404d812d04d202ec39c872a99ef09ec274835d063a0b5c67b86d295770b7c55d4d278b6e34964ed864113bd348e26f893c864b09ec1924d2189be24b254cca9910f12b061ae82e31581347e171869e9a3b081c3b4873a9a372424464871c9a3316f45044d17909221b449e82eb12e5138627089909a2b16243c54d1383ae074c51041c98b4a168411c81c8864b0c94688c1b7051d343e13a88489427184c5098c0d0d8533e64fe848f1331284e31486c5046e08c42d385df0bc60f0423e8b14843b284c10e8cbf142233e4685c9e51a0f271c26389b499f71e343e981ff05fd33e664c8cfb1346251c4dc827b1a0e342c67c89be9a0f16ec26d898e99f7341c67d89451a1b131c4a54cfb9a16326413d8d0d098e33ea686c9ab108e26b25a3c2c304f60bdc175896318ea0d7418e884d10a61ddc3c18711168e2eaa685c6130d861b142d084551a13055429b4d078b76335e66b89a70992264a66bc4c718b908765098cd7043a278c4e284cf19fa267a682c71110a5087610e89e5138e133c67e89a0843b326417b821d1296251c26784d3128624842dd86ab129e0b0c17588a303b231d41ae8b93192d087664c82f7043a0d7418e82d70da6213442987770e222eac60781af1a071874680c5b70b4533ee4ee884713b5087664c821d18fa214c388835d063a0b5c1c5827519f5087626784d3043a264467ec5bb0d45087613d84ad06ba0c7456e884d1096214c3bb87330ede1c4417f8301034a042c0888cfd1a021aac161838b052208fc10e80bb0e761da42c182069a0316dc2dd899b19ff09d416b838a99fb1a8c2dd899699f72b544e04cf9908e26f267bc84d1096214c3bb876f0e2233d6148830118c20e34096809b02b6045405d87390e89211e2c1864b108d335e45b8cd719e72834678c9e519df13444e34ced934209d45a54ceb8b0627ea66bcc9919ae))) (q (q (ReplayFast.packedGroup 6 0xc0417f86d3156e1b440d881650496287c31d83068b9f2a843c040b5816a0ca413d8cf506ba35c462c851d179a20e43c48a8d06021b4c56e8ab70da205942e74c599ae20b5c62c45cf917223e413d88390f120bfc125806f0e421dac3a385ce9b13168c2d385bb0795361e5748bcc9b0b16f43544b2585ba2c926c1c51d134533d605a8c43095a0d746b88cf50da5360613886010cf935f604586829acb133c4c84d47961e131269dc9911a57133c4db4d1b8a1e2f32559c08d1921228626789968ec7220c68d421f899e266a0ffc2d9043d02d603681a5016a07fc11fccbb136507fe13d86ef047e07fc1ae831d05ae09d41c5879b0f321e5c3bb876f151a0a445d5832506021b4c3688ab7025e06c40b285450c9218ec45e88fd1a76287a0ffc27b135e2744468888b122235942a2850b06ba0c744258ab30ede1dc44f582ff03fe13c40fe89fd0816184c2f1423f89d21d8c426884b10a61dbc3888d7b047d0db63d683e2847f1ddc13d89af11a2222c1ae831d05ae351c1c5829117560c0417f832504d2026c0d8836d047d1d8e274827b0ec631f42a6835d063a0b5c13a86d10716192431d879b0f321ddc3b7832505222eac18082ff013604bc0d888a08ec70d7456e89c08e6f123c34140b584f612b425080b511b2224c4ea854506ba0c7416b86d3109a212c42987770ede1c445d58291064a0bfc1808d7d071606c4085811104d21cda05ac4ad00da069437780b51a56213442588530eee1c443b18d7b86ba33fe18e8cfe8ec71dbc13d88d111160d7418e82d7071a0e2c1488bab06020bfc192818904d2026c0d8873781761cdc3b186f91a2a081a695c35d1a5535965b389d0816b069403680b510a61c446be4d5b88e6126a05ac2dd0dde0d7413d86d30da22adc2a2854d117a23f44e8831d1afa3594324879b0e421ddc3a380b5052202c408a4d4b933e133c4e24d2990d202bc5f781009077182c2d0406d9a96213455e806d107534762d38abb907a178a036ca111a9635ec55d89d31ab627dc16b891511aa12b4429871110961dbc4268b8d0eee09ec192835d063a351c694830105fe0e2c5d5829100da042c08881b103d602ec5a48d1c9aef14446bb4d7f93fe15f44f64d7d86ba0c746304abb9576352a6bdcd4b095a13a467ac2d719e935e60ec89da9aef042c279443789e610dc27c4d4b9a9631f26bac77109f135ce39087509ad7078c15d4d6584f60c7463083010ede1e626b1c6411399352e5088c4389423262193c27b064d2d1e30986c8864f0c9c621432b888a1bfa183c765040d0ace30985a6816b09ec19380b4843f09ec6a5421d83fa177a0d2c21d034a25644a5821f1292143c1598d6510950ace4a58b671291087e0d2821d12b2252c2748b471ac6213442588530f062e34550876f1aca35ac49f828106d2087c1598946843f0cac359821f05fd0ace1b482810a42147c47288a510be1bfc38d87410ec6253c0ec82b3169203746b68307098635cc32b85b29ae7287c1038655185535ae3888cd512421a9c1618cee9acb2a843af4d63834a25644a58d5318f9357e302882299df0d743eb4b47834a22da56ac44709311f5e191818b0719103e473800d0022003c3e741a5843a06945a387d70652322c5e688390f1209ec67789d70602042c0888769108a1c443b6883f157a1ddc4f28bab064a0a4444f81b113e21a7c5068c9915aa247446e889701761cdc39d86f90e0e103c2784cef93ca33bc5068d6b127a350626989c695ab212413a8ad514112d1e16b8b46902714744094b47834a09ec10e8329168e27241ae8d410ee61df43c48a8d108a0c0436984ed179935061ae832917560c940d88d41105b2724480887b118209ec19482f7105a2f34222851b0e3e3264369884d10961ccc3b7830102221c042c289da9a8320e45468d2b99321b4a5a3c1a5043a0d746a08d7110ee22f447e8d630d3e274c5a387730efa2a344228d650da52d1e6b888fd117a21dc6a0827b06520bdc5d5832503622d1c4968d2b0da621344258aa10ede20b45e6830105fe11143918d490e661dac0358d5e968f35c45a38839151a2b744db4b479ae223f445e88771a8235945a386a69ae3143c2a28bcd03ea1b4a44dc4190f72014444d80049adf2ae45e647d7858e0b7c16e8973141a335449e41a5834a1f5c6964d6d82c2027408a4d6b99aa2d7267bc9a1150f133c4e347d7834a13a410e8cf706ba0b5c394c90110f6230413d83290a4e20fc41c87770f122a3414883010da21b4c55b812f013635740b287288a4f09ec1948bcd0d6611145438527026604f418082910eee1e32293c5270e0e1f5a6b4ca9b052133de0d28cf69acf003c3f34d4184f60ca4623883f10721ddc3c48d4098b333d462c4d2b8a96153413d83291aca20fc41c87770f122a34148830105fe1b440588d2a9acb152c2a6827b06522f34359851f150e1bfc3918a1f100a3594368884d10961ddc3b78d490601359613d83290ca6092c32482ff0c0e1e343bb889e950f09ec5434ccf999e02ea6b1c27b065220a44138aa115961dbc5468bcd188e0c04369851f0a9a352263bc5c518ed358650d86b299c7338c4ff4d5f8b96081a2d4c3c70b51356e07588ba9ab32eac19281b11465352613d832505221c1c04d8747022906960d287699a9227920d2c27b043a0ca41ae876910f6) (ReplayFast.packedGroup 6 0x377e31c8583173137761aa853f0dcd2bc63238af09bb70e4409b838a9bb318dc36b4c4584da311433e4dd78016002400381d90f69375610985de9ba7231c3f34dd186c60aaa6e7c4b3052537360dd8b6b96d61a7a6d7cdab1b5e063a6e5c57f0b021be26e4c27503b235cc2d74dc784ea07ca6e2c1d903e5370e19882750c82306a52cca59101d36fe6df80189b832fdc5a548af915e0a42436c27510d936fe0b387b49b7b06ec13a8ba30f360e2a6ddc10101fa36e60b6818e9b6f17e400c4db5901e2a8435d4db3876e0ec45194db1970e20e26d7c16f0dc936b637486a69b5705c40c746178c2e18540314da983b2161415780db0e01369e1768da5818e0a7a6d1c3a908e60f9a6d0c3df07c228826cfc3470692018a538c6c50d860d1c1a48a7095b31b1436185a302aa2b626cec9e509be26d26cdc83f0d6536661d083e69b2f1e2c3c04d95862608c418c4d93907e289a6c8c27906622eca123c32319910676123819d04093126189831704ba31226c7c33105ae06ec5d14d8d8afa18ec2c88d8b96ee35f6564880e9a0f15f46838b68816b124405a87bc9ae30ab46ae83610e4d303e35986b1066a0ccc21e8c0e97471fb43bb8aed8b261f0634c828e8dab2e8c36a47a785d20b9c45d473d86ee0c42389c435077112be683859087d7240c007800d100d0ece2c0827d0e65069619b86050d65059e2fc857b0c82069436781670b5a1cf438987f5171a008c2208ac91542204453686b30c9219ec09f822500a21cc42b587c107e612420b3c641034a1b3c2bd85f9076611ac0b38811101e1fb455085910d620e5c1f587ad09820f8a1f5c4410f4e12bc1dc424385d20aea0b3c641034a1b3c23583b300661b4412181670af617e4324867b0e4e1c243dd87af07d616443f788410d6210f42b5849087d711ac1cb843b07c6152424841a58c82213442787ed171a2fdc0d243b38c8215ec2fc83b30d9e213442787ed17ee0fac2c843b387ba23e432085f907660fbc33d43b3806619042bd85f91022203c40687ed15422a34536859115da1ac435986d1044a0ecc09f82430dfe35c2121c6410bf209341218ae11ae71fcc33e4d7188d635be0b38a1e9abb0ab412682ae9ab302c413f8290946f160c51b4d57801e004401b4d558aaa2be269ac2df1a6900ae013802b097d33de67b88409aa702cc3804d498bf219ea258c4b10521351641c876d09e134b6136838a9a4f21e44dd4d178ef21fbc5b448a585ae22925b4c1bb16d1344e3678b730c8227ca683c7ef0e5d33de5fb867a99eb06ec0fb4649811a35f21b5c36b0c921b42552c627154933c644281bb120932462be8b8698b31c9c38a8040981f124402887c08a2713e427881110216144c5194a35946a1c6a5a8c3b70bf634c242dc2df10b522961ae88a51a0a1b4a452c31d0eb9041e43c89ca808b01144ac894b020e354c1ae894b114a1b4a543c2e119dd22964258aa10ebe143c4a4851d1aa907b60f6838a912f17fc358485f8d5a1bca293c6010d65069657085f916a229b2083c04512b2252c0d289570a4e1bbc4a98d5304ea0d744a586d3109e2fdc44b8a87020d0c862848b6c820f0b0c4a5835d04ea1b4c4298711109e2fdc425876f109a2e343f688e5114a217c4a18869129e253432087290f9215ec69b8ae116ee1a0c0f685fd15120e5c0838185071e0c8438d86f905121cca083c48b03ae32446898321020e0a24180489786ba1b4c4278bf704ea225c543c48f1a4e1a0a44bc35d0da6214c3888275072206141c5831f064220b44278bf7109a2bdc47288a510be349c341848d19221bfc38b804103f2075c4a7482d85c2062c1c847e183b2325a394c58703a616ba2aec3a308920f32293c045116d02d63d386ff03723052022c06d008a0b5c05a45238fc215e205ac9e5016a27c4291889e816b279405a85238efa21145e68c8b0a3a34b205ac9e51a0e02d45068a75035e0c1c26ec9a1150e2792192c6ff030a09a450f43078b760f1c2d240b585be35bc4f284dd136a1284645404580da069450780b513ca01146218d06808b1bbc504827505ae0c7448e8897008a27c40dd88790ef22b2c5fb870f0f3207ec42483930312271c2bb84cf0d0a01042fd85fd0e321c7a022cd070dde282413a831d008a2b2c3cc8d1710d233da022c6ef141209d416b831d04f60a4405784a113ae0c1c28480450f321e5c3b88d77095a247446e88970649011648f88490726345c49e817f020221a4022432585ae0c745d581b104f60a4413a876d170e13cc2788111073a3564381848d08721cec3f1818b01750c1e25f89c7078e056e26789a0816b01b45068cf100db09ec0d2806d016a230443d8901060e278c1948c5906ba0b5c19289a702b61b4c55b86d11aba303c291883f107221143bb87890e223514180838d02ca35cc0c6452392020b5c19488c1179a1acc28a85e70aba21e453a89d9035e34020adc2d7065209ec426884b10a61ddc550876f0e2235145e68301071a1454291815b1a910c9616b835d095a1ca425682d706ba240443d86d3109a212c3bb8aa114ea0c9429381b109d220b262cc0b5034a01b418386f2981f0ca413d82dd164a1dcc3be8789108a0c045e681650a2a355a394c72909d23262183c901118209ec17b86ef13be0d7418e82d7181e1e6c3cc87970eee1dbc54683251756)) (q (ReplayFast.packedGroup 6 0x1540418121042d3a462a28b109d1f18343614e8d898e23ea525c5e714953a2e27585d08a4b0cd429286b49d130eb425a4e878122023c029810101fe028c0674e8585d61aa2538c26d14e13a0e139867c9d0303445544e7f838a0a8a73ec3230d6539ee231846f0cf529261b18a489cf309d4179c2f3071539de13a83929ceb179c5bb4e738542028c6024e7184460e2a737c5e70cee1b2418d838a9cdb15d41c94e6b82420c5a734c5ef0b25399e30186b09ccb17e44894e638f7a124a590c5f9164139862a4870c9cbf203c5bb4e5d980e14744078aa117b9396e5618b9a9cb314745914bcb812a024c2f385ef1795395e1638bb29cab1e2c3c08a489ca7329c7054e51815603a2145c7030515393e2038d99081139361f383a70bb9392e1a083109c9317a42e84e4792b6262c5b789828013002415f4e45842a178a71ec2a1053a054471e4e43853a390619e833f00c538fe150829d0b4616940a884571c7b08ec0314e3b8e12202a71cc2ed008538de25484a7103938d622c815500c532ce1a186c4826713e42788163026632ca719c6c70d860d145634e3194560d243634b458fda1ddc3e08594956f180c5a2424591d6003c00680111039057e3688ab702be091450f4bfb93122fec4b84e2f804600842cb4e2d80b60a0c380458d8b1a1f02715c0c101920492714c0ab18cd1f36471800f002200343e64e2784f20b141554e2585760afc0bc80e49b4710246d184049c4718e44a84e218fc20aac15681d901ae24ca70fc94f127e254c66489408fc326f43f0897894e309cc38e4007800e29c26cfc0071b3d355e0038d56954b001c5524617800e185a626c00718992b660038ad89a07001c6814d43800e350a644c0071911284e0038a129907001c6414c93800e324a03cc00700f132060038c8080ef001c03b4037800e00da03dc00700f500e600380388077001c01d4c0d800e3032310c0070c412bee0038afa989f001c6274c05800e301258dc00716352b1e0038ac68eeb001c3ba4a45800e2912031c00700c528fe0038a3e9457001c5154a41800e29026c8c2c71b21387622b83cc9c3715443674de3889210a26e9c22f042d35be31286c4949f052409242cb859609e4527869e87e7118c6b7419f800e0eb4243803b006a0fcc0cf4b819ba6001c0418a2b0692184c30d8b810dd21b1c6e0c1531b0f072c1514b81800e00dc01c8a7b103a020c51583490c1a186430d86130bce1f6c1b18b8103960a725c0c0070692006401d803500f60bb43e681cb04ea0a8c06483d1100e126c200882d0fa237043ce455b8ab60d9c36b489186621aea42eca6d1046217243ec1d7105616ba43ac1b910bb06cc5194025800e00e401b827904f620745c087a0801706d413e82928013378c15e40078016002400388c710ea009444840299b0e29d2012c02910fa134c42e82eb0049386637586e29c2f05cc0724e1582e60492709c32d037a0a5a584cb0906e1384613781b903e5383618e827b176515662ac8af8880707941318e0c80b3192c3684027890e100a012c059004e00946dd4e0b8aa21b4a6f8c6670abe1b9a0afc15d02be1b4a6f4c6e70d121b926f1c26103c9375e15d82c105d60392632c2750662306a438c38b10cb1acc430caa10f31093613f878a833f10043e8416b849a05aa0cac19f032a0a3a0b5c2410715016e142878a805702645194029800e0024005816b10c2219401582810f4200a440a8de900b500a601380290acf0d04151405b8016002400386ad00b621f4003800b0012159c0b58861004e00a4438883f157a1a7c4488dd7054121c60b58861004e00a46f1402b82d62184432802700160024003802918ca0d5c3d082a306360d0440a8de90d6a05ac4308007001600244328c6506ae1e84013802905460d04015887110fa0a842b3883f157a1a7c4488dd785da137c3e64c6598ca159e0b588610586159a632c16b10c2009c0058009000e00a463287830f0e1e6c419869f11220a8415182ed06361f341c6818b10f9319643282ab1bae219244cc5150d6905ae4328c6511320d8c7058df110a61c440b54e0b90ea21f4632889910ca1e0c6fbc84d162537c6432887518ca2264589887c8e6f09d439b416b90ca37dc42e8279058a01640138025055a03440b580fa9a230cb46884daf865a0a3c110c221071505ae0bf818f02de05ac7054c65800e002c0048df1103e21d443e8c6509a21f9a632cdf710ba01640138025000e00ac3748daf18c9382e43282c500160024003838d16560c6c7054e0f84260c62385c70b0f31383612d85de9c170c4c3d04e0984ca0e12703c21306f20c62702c33106c609e4162884d10a6380e3bb87830e220a3c15581eb1c030cc41c54c6581f603a463281790dc937fe10c83169bfb09e4162836101ba0ab264ec32f193937ee0bf80fa96570b141ab8b2a9bf305b40744df7800e002c004882109a621f26fac2910eee20fc5934df3898e208202dc81f0057016402d802b094214ea6f8c875098e21f26f7c731092137b63d28715008202dc1dc45278136044a19bc3370a4d37a60058009000e21f46f488c29bd7151436984f306aa040c18947918e0e1e426f4c00b0012001c28e84a1103d379e2348399082d2e165c283129bcb1e1c1574de3970a0a8a6f0c7f916152aae5c3882685ab076416a8aab0d3d) (q (ReplayFast.packedGroup 6 0x3aae28e8b289d53014c51585de9d4f0de4188825f0dcd31460be8c5087130b1c0ec857b037616543f487f114621d843be82ab03e60e241474bd184ea20b449d82ed07160c6c6ed891911b2224c2bd81d9053a06bc0f9875b0eb22b245398a3114da16542d882ab0bf617f41cb8bd10e3d3a9636b8b8f0c650ef632083bd15c13a8e1b186d6842f178c2ee825f042d1e86029800f001a00443d04e3180a614b42978d9f189930e60298e310d8511e63fc884f18710e9e23c83a708513a8600b842304313a7e00a80e49c5b05cc7164e9d8bd6254274dc11b062d2aae34f857d15553a661bf837d081d149e27b84f102ca149a74ac6630dc13a4e35881f5162108b611682769d1b061455946d98f16212c36c41a38346081a743c95919a7334c4a84e7983ea31f2739c64b010939964a08281127d2d061628b409cb736c43584b8b930a25fc4c08b8b12b539660dd897e9ca325041918e1e9c9b05e41c04e49930a17e44bf4e2d8152048a711c2cf06ae1f5a6abc053001a355a70bc57b0b2138364d589af1bcb15ec5904dd392a6388c4a74dcd95ca2762409c813134e14544e4447188e2111c24d4dbd863206ac0f24da186fa19a43714d8d84ca19ba6a6c053001e004400688149a8726ec4e08bb3866217e416b8bb29a23098c481c05312052fd62f785f9137e19744e04bdb851a0112524c5e91b1901b6146806c8cdb0b3c524466b80a6051403145398cd6020433645358a6a017c29c40b5811a02d25e8c6991c592c8e2bd8b22979f0b5c6de4bc98d96011243ac02110e92eee0198da080db1b2c0364baf85be37325bac57d1c912d6e16b8e0c963f0b5c6884af98b062d6a1f9c08d07e51c4e1cc871295af096c6a64a838352374a52cc053001e003400887b4923f0b5c45949178152385a483c05315ad240e0078d4291e709d456587991091239e175886880a7239c4798053120e240c5e4891715063a3248dc29f05760c6c1aa838a9227004c0e28c04921f0cc4485c2c5175d23ee287875e91ef1ba435148eb807e0b840fd48e3891e18e45dd8c62915f0ddc15d40cb8026032a077cc051ce6004c00440a78b6e2e9a04ac329115d0246191886c811f152c57c407586521aca039c3631c4d01c66f287fc80ab2a84512405380e601c403a8053123e2f3c4718bdb16ea0244374891b00aa2f4420780a700ea01cc0388bcf11c62f6c02a8bd1081e014c48f8e5b0121015e2bd8e5880ab2f6c029891f01221ba448d890311ee14745ba8b1f17b6014c48f80910dd2246c48188f70a3a2dd452c8bdb00a6247c04886ed122609d4374808f0b16015402b863516ea240c04a807516962ddc4798637121615ec31c8591121e0eb47268400814f363c41f409180ea01cc0388e65081e024448d8b7517b62f3c47180a719aa1a9c4758bf5058609e40578331115d029e048891b00ea01cc0388e65081e2dd45e788e3120623dc743851d05860cc444881bb174620fa048cbdb179e238c42a8bdb179e238c048808f00e2029c66a8e5101f5029e5ed8053123e39e407786c300e201d405386a309421a1c47d4e7980ea01cc03889131cca103c029891f01de1b1c18d8b7503763a4c1618ba30f36204473c4e938d4e2f6a732cbdb179e21544714bcb97ee2e725bac0ef0bce39945e58b749ccb2f6c029891f0dd21bb4732891a9cb71ba4376891b144e244a71dc1a903951e461a086c886771e4419d4bf58122023c0388bf49baf08542ef4d91818e0a8a5fcc3311b1e366a585c7ef16152fd607d8be9894a03a25e5c053123e17e45e58912971717e46c84b7f84f20aba5bec3330d6523ee2b286e091df38ec32d43cd897e128c1e648e797ea240a1decb8f0dad014e02983bd17b51d563aa81e0877b240c47d84cf098e23cc47b890b077a2fa244ec54d10af0d9c369405380a62f6a319c57b0b5d014e481863306ba23bc1aa80531d191a460e681ac81071514367405380a601c425084a509462df404183190356375a319c903121615ec5e4891711f6152436b884d10a61fb45c68711099e16b41ea88f311f6242c2bd8903012a023c5bf88f7077a244c20083ad0b2a09d40dd882d17f112f62f7857d1672164c18d81af0539014e4758053010a242a049c5fd0e3502161b1857b1cb5014e04288eb059a014c4268abd0d3e245c485864112261bbc25e4053921601c40398075120623ac7488795010a18dc16683630d960e14320864b03b2244c48784bd0c1a1bbc2ee85df122e109c34f8053104e28c47138c9711ce2abc477408591d60b341b189030d960254049891b0c662e2c2fc89131d361a4434986f10d4216f448588f30af6076474a86550cae02144268e92810b0d8c44e8091011e021442b8783171a374415885b105060a1406883d901fe1c0447180d50e553a5672d890a94fb18ec53e4b8b91d60d8c74a8913171629f653e8b769d2b01c40398075120623ac48d8e970f2a18cc1b186cb012a024c74d86910d263a6437846339236162c02a80570c6623ac03880730d960e1474a4e998b7a242c479857b1cb2128447b4e9580e201cc03a89030bce3a5c3ca8e991d3a1acc74a88389d3b0c6c1918c2711dd3a6e31b86d1121621342bd8bf29d1b3a3447b4e998952129c0414e978a1e1fac7484e95951a3a4e58988fa80a701c40298e93002608540914e9380e6) (ReplayFast.packedGroup 6 0xa644a382db1536287214cc4a5094620840e08c0d034e06bc46789bb142a27040768979094226dc47c88b910e612b4171831f0d3e09d40d78829105e20cc5648bf70e1e1c4414c86c90bce164c5bb86850b2e29b44dc857f0afa20ac232848f0876196c1dc87a910110a6613a831b05320a6c436891b12c10c7e171827506ba1a7c5608829105e209c41985570aaa2b245fb8a8d0e220dac368838b1bb61c9c737831f0e361a1421d8596942b12840768979142a188c563853317ea251c6cf86c70dd6326456089c697eb233c4dd80ed152a25e250ac8cf137603b44bc84a50946208450a8c0d097228f44a38a9585b609ec650869e947b07041a382a2942b12844db80ed12f22d8c4e3835d13722a544268abd1a3d0b9616182e50542031c49548cf81da25e425284a31042233c0e2894705be06bc0e18c0d142a1b2418d8d32942b071450a89469433160c50c48cf81da25e41658947119e285630989bf137a160c75e48cf942a169a165c2cb068e0d2464342cb8546322425c8aa50d9103b668f8827151a03b45fa4141862e05d409240ed81da05044dd8d1f10521dc425284a3104212844db82cb147a3b540318c2f06220c4c10781030292045c764800f138a198c373853f119e13ca617c141137603b416584a1094a128c4108a3d1daa018c68f88291596209c1aa837712c230bc0d781c51d86251c764890b06622712617ca31094a128c4108c2f042a26fc644894704f22e1c2c189bc991303241514c2f862e06b40a281cf1dad28f60a089bb01da0b2c68f8827146220a456584a50946208418d8e41128e30bc1aa8377061225844858a3d1c4d30be18d8141137603b41658d1f105e1fe44148aa1094a128c25089b7185e0d144e288cf0d6930be410862100c63b3c0e18231137e06b418c89bd039e32342c18c2f0b5d0b2e25284a31042128402f8061191206bc0d381a9038a39c44a3831b059625841bb82c11c2a0c62076cd1f10522a8425089b719be271476380ec9daf0a8c71389469dab01741048e7186220c5c1bd812481db128425284a310420b8c68f882915422b2c417870f10661c440a089bb1382337c4e280ed0b4e168c1e38e709d9f08542ef8e450cce10a2738c69d0b8503b64db88f910e606bc0e28947066e289413a8331164e17fc0fd838b07260a5c287851b0e0e057407687510319337e4e081411376347c4198711105e2fdc4148acb05c6129425188210942337c4dc8ecf035e069c0e181c5181a251c13a8e710d920c6c1a2838b1092242c1aa892b12c20c6416080e3024939c62f386131ce219f2767cecf1da7169c1e484b70d923b461a2834300c53b3e2f3861316ee39c673889be9d971b1c36183451549337e25284a3104208540d48209137e303464383450d92179c7388b7699b7104438e4c8780c62a946434c6b80fe31aa0a0c1411a3e209c5468bf5938e12844db84a5094620844dc8c99152a1b3c1aa86371926336a0a0cbf5138a050458ac6eb1d922c6c139c343181905065fa89c519be347c41787f9094a128c41084a1138205042f385e9137e177c72286370cd2199c4de8b15001e18cc36d81cf06220c6472581ad063605cc4a381af05820b2c4b041419382337c5fa89c51a3e20bc5fb8abd094226dc45c8873094a3b2c188831906360d141a1810300c632340928c0d0dce056431b89b90cf619f4247827304da263c55983c3031214440a08ecd815e12fa765c9c119be2fd44e28d1f10661c444178bf710521dc417183551d960c6c3ae4ecb894a128c410837b1382162c25089b7149e0c5c36486c70206049460886db14ca26e420584f709f215ac5ce4bf599be347c4148aa115921294251882109422fd44e085f90d661ac418d8509062e0c440ba8125028a289c4a382a3187706bc2cb83ad097d2fd676586630cca2fd400786b306f630ea765c9b71d9626fc2ef8ec78bce3b1a66fcd1f10522a8425284a3104212844db8215137e337c4e28ecb8bde3b1e61989b899bf337c4e384a50946208410a89bf041207f468f88291002303476489c11d8e298a764c6eb1c653b1e25284a3104208544df857d1a3e209c5c38cdf138e1a7425284a3104208544df81a91d8e0ddc184896104f2251c178c29d05e20a8a763c6370dc61bac762c9c11ce318e44de4cdf894a128c4108215137e347c4138a8d19be1b2c62186ce94c315f459c85ef14c108a61148e70844308941104e35824a018c0ba834304120c42029c0531c6938e60298e389c7b014c71e4e4380a6390a719c0531c6538fe0298e3e800f014c0034d9f80a6367a552c0531549185e0298616989b014c6264ad980a62b62681c0531a0532260298c889427014c5094c8380a6320a649c053192532060298c80801f014c007400d80a60032008c053002130360298c0c8c43014c3104afb80a62bea627c053189d2c6e0298b1a958f014c563477580a61dd2021c0530085297e0298a5e80c7014c0314a3f80a628fa515c053145529060298a40949f0c5c52783109d87004c0d48317149f05d45274ec18c1a178275fc14d1b493af613d82db143139a62be8e689d770b646ac4eb980a6367c3628eb784720a8a6b3c0530022359a75ac53f0dc92c8e2f78b229d671b8c68882c09d63014c60686309d5f0d8c5044d799af22592720c0531c813ab611b815506a1))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc616d82c512dd3cbe25384a900f53ca64ec84c713513c6e25384a900f12cd64f78a01166a281a78bc8db0d6515a603e80810ad10fee0b38a0487a70fec22783d287f3017c030835087430fe41d083ce95eb0cc44a64a3b86463c5a265c8db147627ba12ac4a104aa005c57a84cb0b3a1a44772800f023e05f42838afd084208541e585df0b7219c2772c26118e7083c0d6469186f20dec00744cb95ea095400b8355075a0f441a783cf00c23914772817d001e241c107837906e6132c2de86910a7e339c6398f2d0da621343f6859111b628ee50085e9140d132e0be800f06f2083c48384cb0d231e4434844cb86aa391451d84ca9dcb39141aa8ee50a0e047c187800f120e0de41b981ad035e28442de8c7319ce3cb42ca8f290fd2280478d89f89e5b279c4f4896700b23cae5c78b6e9e5316543f48a8d1dfe059c02c89fc9dff3bfc4fa4c73941e27ec5018a0912e631cc0ec87e914e628da793c9ad12be26a44d789ab0c76021257ac2551e4e2bd42dd8a109e471b4c3688dab0c823b6a774c26504ba177a57ac2551e4e0fec00b83d1069e3c9402f8f2300c2004c09185071dd215a2265cce70a7e132c2ca87e90fde2a3441786d31a3e2832265c9a9137627c42658af49dd3004c0918507001e095c13286dd0d26073477485be9e4f005c1e783cb0b3a1124791cf231e4b05f40ba85069e47003c483825d03593c861bf837d001d3c264a78947129625644a984791e113c7e26a8f1d933a270c26789e09e372a3402c425589420952631cc630fe6301a784c94f128e2544631894284ab005c784859d04aa106c7854f19930233fc4a74f1784ea18e42f58c1a9e2b03f407f814b019d3c4e2c185ae9e0f26b42c189aa85ab18e42c182d484ab0954040807f1e0e0e0a788c97512f23c3e26b89249e1b26b438689aa9e0f3c242ce825500fe005c0098f070246017c785cd8914213c2612a808100fe005c00983d1069e017c0918f0707053bc677889a89e0f157c28342558942095277dc9e91376279c4ca83dd15f12bd64ff89ed13ee282c02c8af518ed095612a8017142216f42db83ce84ab128412a4ef393de27e44b88957071309e41c44ee3941e27142a489e29dbf3bcc4dd4edb93b615244de4dab941227042a489de84ab3b8c76d8017002609542dd83cb1dbe2fbc02f8efb0f221b0c6d580cf0d423c160808c1c9e0316cc4cc83dd137d3bf64fd89db137a27cc4998b591a0a1ea276eca0913ea1c344fe4bcf933e271426b893a84ab3b8c76d801706aa0eb41e8834f079e01842278e4507fa0fe429c8ef70a7e339c76e8efd0f221b240e6831b061206b40e78255179e3c04781c9e90e1a279a780c3bd1dff29244f94bcf93ea27f44f5864b1d4909561e78a0913e209545e789589dfb281c50789c5140227bc4f185e90b222bd45ac4edd99ce14fc3568edc99cf2f1c6734efb983a020403f83850de6335276ec8db06aa3b7468586d3109a1fb45c6859113d2279c5b789669dbb3be43798edd15a6253c4ac816712993b7676e8ef91096344c6854ef99dde26ba77bce450a72121276fcedb002e0f2c76f84491c8a14e277ac57d175d3bce2a489d89de314744ec4eef93823bb626389de9db7020400b83770abe3b8c76d85bb0b3a07a425081ad07960c3c22485069db7128400b855f1dc60ddc04083d1069e01842838edb061e1b6c0f481ad039a3ba642a8c1d9dd23bb460e89289ddb131c775c4cd125d3ba64dc89a31dcf137c4954ee58a0e0c2c3644ee38b7e28441e385c29dc309e46ef4edf802e0f2c224844f07ca121276ec8db00a93b6e25083d1079e113c1fc84849db30d140314ed788b21772640c0630842320276ac5df0c1e313c74dce411d353b3e0bc817306313b1e0b980a901d13b0e4fc8515139907de0dd82d703ed37866f086329adf075c32785ae97eb003c5fa4d19868e35ba12ac5e713e20d3c1e885dd089e280c20385e91a3108b6349825504593af603e807f0cdd3a36746839099a3042c6684e1585c61d72699c6eb0aa9337e07082f499432da42f48d8a991b0cbc1c94c8786fa0dfc00842e585ca0bfa625c331071930be20584f097eb003400887da95af0c8c2f58ac184ea306a54fc011001a003c41047d786461f5c54f87989573199c3734aa7980a033402e81ca952b2a846194a1d838a0a823efc3770dcd16ae3ef857889ef2f6437186631aad0cae061829e8447145427b41eb86620e2c0f5828e80570d8c2d585850055057e198879b107e2134700838d144a2c9c111815f02720caa42cc5e510b22b5a50ac4a709521ed248dc38b15a20a3a467c2eb008520261a18c4a8aab2c6c2aa82ac8fc316f45d342ad8d8a1b0c2988d9e80570cc416282790da2213442588530eee1e0c550871105560ab45938a251b5e0a440ca813d088a00aa386c64b0e1a2d223d4c2751059196e36386c30aab188c6cf436b90f215ec553431f8fc2258214cc1c50b4d03b61718299138a03b44bc8323094226dc4dc8ab915150846108800e85cb07f40d642998532233c4dd80ed12f22a544a382e501da25e446789bb142a270414c8a95128e1a7c419871106d60c6c18f82a113721d741ab896105ce343c495431f81da25e446789bb152a251c34e831e86d703b414c8979119e26ec54a89470d3a0a8c18fc0c711750a660768979035e) (ReplayFast.packedGroup 6 0x12847ff83cf0b7a0ff41e8806100be048c11f825515fa073425084a9019e37cc77f86a11dfb063c7824ef793ea391c77e4503862630d42818ef70f693bfe37286e30abe32143374eaf9d5e25b2723c36312d1344e7ec89ae98e720042e94b0d86623102521ce7713f9207610a8318847f128411f42d592ce0d8c796423f8246095411f845514862c3472085bb0b720c4c09082d4847f048c12a823f09521e441d6881d07a20f3c02f8a110b7a37cc7228d130636339c2658c730b221fbc5648841101e3c5c4fc8a07140238b631c8b769a270c440d48fd4990314744d64c7399ce132c4f389ef13d627a4778863904ea3d5c7f34afd823e158457e4b5396a631da638c9bd137e39cc4b04a49935626b4739895e903b3f8450847e78c722b023dacc73001d19ae32e8c8085ab16741e28e411eaa0c44189811b0cd63dbc10682090fce1f543da801905aa207211fc449069e39042ce831106263d54090866b041a08247a041239ffe08fc7b286c90246302c7c44123894208fc7ff8f651eee1b241a48d9f08920d1c18d86c30dde3fdc12a83ad079e344c800812319ce3c3477f8e2d18e221345c687331c8e0a044b58a4912d93c367c88f2c9c5b36ac804897d19922592689caa9048638b40e785070a7e31a442c8ce71dba342c7c58f0d1a2621345c685af1f62402e26389bca01336ac2a489bb149226fa803c9f913de281c4b890058c8202127fdcffb141d048e7d085dd042e178c2548f5300fe048a801cb931c4d40064c589fb141233244b94fff89423f8a7fec96b199227ca7fdc98b13f6282412389729ff312a47ea4ff7847e3ddc37484a10d861b1422a8a430eea08dc6c44ff593c627147f9c4d312752e2e5c589409fe327d44f388b3129d3fbe4f38879129d3fb61ab82cd0f061e6c5e845cf97fe173c3af4feb848e259a7f4c9931372135c4974fd79336277c26789c09ebf133c4de4e0d899e3796271892a99773ccc4cc4b359286251c26b8920847f128411f4a9186ae25a248fc77314622ffa11fc2551eee0eb47f183d1079e0d3c2de8a91047e32dc48f89a91c1a26ca48fc91f1976131c4dd89bd1bca270248fc91f13bd08fe548806109523f5c0e581a9034e178c6738f570fea090c7a38f5f047d2a467e28b35152226a44d989ab135e3f964a285f916b52a467d18fd9123e14744f789570af606ec5488878923f278c4ec891f12952cd67e2806109523f5c0d781cb0352178c6738b35135226cc4d385950646286c7a64b3599ce132c7d18fd91fca14745008b3504ea18e45648fe7901e19f27f2c9e313b228e4191827518413f8e7bb8fe18b763ce666b898f1e72268a7efcfa31355360e6c189c49fbb278c7edc24712c93f66503851d13bd3e8e7d189f89faf017c1fc8fd585460a7417680cc9fa72ffc4af4e799cf21d7a7e8c64117cd2ffe0ec8bfe9f9f1ad47e6c323066225027e5cd0517cd03d615d80f505813f062f5867c98e331c47e089829f93261403689529f8f02a401b4e9d9d3a254a5aecb5d13153f164c4897d0a3a25da7e1c17b02e6141a7e0cb73130908b611685de9f7f276c7decb0513252bf63738afd0a0d09266878928840f0c141808249040d3eee73b89c09f7325e46c18bcc9f6f0f7459d4fb592f2258418fc357063d3ece0f182c0983f307c4d14fb193ba28dc4ed4faf930e27dc502824712dd360e6c189b89f5b0d5c4b64fab86ae257a7d4c28112dd3e9e140878a9f4b028c01b4fa38a3a276a091c1230422120c2834fa18bba097c2f14f9f80ea252a57ec47d15f93e761b1895a9f3708442ef4f998416178a732c0850489337e16082bb19be00da5e9cbd31cc93e5e16082bb05ce38a27cac2bd057600dc0f18d5686d30da44af4f938576069c4404df9820222246fc80fc9f230d744bf4f8f8376255a7b2c52b1485300e7b286b51652300a7c6c4d7126d3e2e7c586410c7627ca7c5c9f50c9627f27c4c4a107a137fe1b98dfe9f0f08342f14f859dd208347c1c5df0bc610943384f8192d617ac4b64f7f8eea0d0c6814f7d8bd618e46324f7b808a3de64be8975099e25e27bbc4a11421394672889568dbf218435a44fb89f61b7c2ee4f75930e2f344aa4f7393ca348c4da4f7185da307272ec98f137226fc4de8e5d1381095625382549edf0a8c14e82e701993db60a981550545095625082549eb725e406b89249e17099437042559eb6167478582549ed725dc4da806d12893c2e22a8f0a9ed30b9c1504f67863a3d827b2c75f12fd3d8e3798ad29eb712847ad4f61931225c44fc8cc9140d3d7e26586b11eae20fc3cc87ed0b2225fc4b3809113d53d7607d82ee918f004400788c699c333844f14f5789963d5a7adcf5904a93bfe77f89e69eb3129c5214f5795922a843588b349eab39041514f538b7a19c27a8c4a900ed231e00688c687f727b45068a0b07f627da7a7c061042d35ce79982750c7217ac6b94f4d8d6a14744d68c41135d391e72389809793261c5e48a0c9e9711241d183ca9e93260432089849e8f277c4ed89dd1e6625927a2c98712aa09ec18042558942095425384a91be7207c6f98806971309ec5c44f4381020e027a0cafd074601ea79fce59128134e669c8a009e7b26544dd84d712613cee00680189e73136c4dc4f37806e002279ac4a9094e36fe40a87db1b7e1e8a799c1d9146d)) (q (ReplayFast.packedGroup 6 0x132c77c902d2182131c4df8ec51581430651c8ac0a05b40b44d650bf85022572210c421196d42f6263897ca177199c3d04421999a42942bd8421211e2ca42fc8e7d107e1e0c85d8fb5059a258285dc57b0e660a0476bc4c712c92ca64b68ed71651423e4d7824712bd10867bb90a52176342c17484a7095210844e09081104217e441f8ac10fda18dc55a86e7035e3c8414e83f9211d108685e84a709523bb42fc84c70842201a85ec4a7095226bc40f85f908432b0431b86e708420dfc7908425211e017c5b850bba14a42ea6dfc2e910aa12a425380ef1c4a069c6df50bb999a41b483781671dd942e655f8bfe9bf3031c1768df8a16f2e4c15850b5899e25f201cc1a7007142ce263898ea16326e43358964a15f40f43fa884b169201640e7835504850da61b48976a15b271c32589bea157266432589a099b333644f850a9935a192c4da50a589424292853c989133e19ac4b850a59eee428e2de8f38a0ef2634335895e9b6b189c83b48ab864636d45bb44fd8eea13f430d8f98884313f421088aaa143147472d41c38c52070c2d3509f96ee261284ec9f521372ffc4b6509993e62ffc4b55097954a1b242d38237069542564ee818b12692dd64dd89c11d8a2dd2848c9a9212226aa7a1c07f1e85424e1be86e6a12318e45ba4dc59302261413a8dc4998f331c4a64c5b8cce316a833c58320cd37166e2895a98f3160c63c4bc1978218ca847c4251155423651f823106a13e9e35886b5064639226dbc00d001e36dc3d14ed79f4e25b2210c4211dad17562ea89f68cd70f7424ccbff149a2cea116c65d0c1619ac24c822ca11725dc7ec8c9712bd18963ba86251965008e5648aa11002008a82ec6eb20b9395e14083291cad379e594821d86462a843b78e7d05fe179c10e4b298f022ffa2eacbff12dd13de4d189b91d562712112c37709ee3aca06ec0dd1775008e5948c77167217bc734802308820c6c09f822506221c6c0fe87b30ba6379c2ea50899356268c5f2898c9de31b843438b6299030df43714c0398063f147788c810bde39f2843cbff12cd42161bc8c9300f1126682e855f093119ae02f80610cd5417632e86e0a037267c80d905ca1071b8c74a8f20a10327146c1875f12f141fe1bd869100221ede006881e84831fe45fb86450c66090433e44178f6e105a5b0cb6100b141f6515852f20f7290436350798a5a3b4436250778a5a1b0a751c5491d4541d651586c89c6338c461c507382ce277a838c21503593f465038fd1131141be4d78167136541b64e0816713892b563498ad50bc141ae307905aa0af072c0d49056951f1654547890aa0d30974189506784f62e1a832c12308b52dc65b88506a0c700441f5506192f209ec4a3505f92fa09ec4a54f9ba022003c3308f9aa0bb1d7c4ba505b8842391282cc81f0a3a201a82bce9b0842178a74dce9b00c5414e3de9052985b30b40f250558caa0f842d65053943e124c828c1850af12cfe301904114362cfa827cd5f14361532826c04103f513962728924a0970224045839088c311842d64ed9892e116a5becb7d10123b62824cd9f0d9141163dd849296fb0c4c188811b208915363028b7c8a97152c2a68a1f0dfe148419a86b4a08f075c32b8632a08b08340315043806600c42d84e678a3e399a71dc22f1c7541061db86030b2140fe25089aaa07b2b2455084bc817302e481dc32f052d40e63d583b8a06f06ec73450359736259a819d033038e1dd45a35033846e184c0e28d9f0842085a818c7750d9133e64fe89dd19f219ea514c985145225b2817c803109d40b631c8ac186462b02815c0e1006d40a62cd86151c79409e2c285ac9f07100c81381e31f05292e5658aa100ea292c53a50278356100a812c32904f60bfa811c72b1b53161c6d44187830e1c72810c5990245407e36986cf1d5e1904723501d9f161b425eccbd91419406e4cf898d0a3a264a80cc2791f6e250a74ac55f1d293e2611b8f851f122d1a7bfcf7f0d85405e1ba8373001d2dbe0ec8b6f04f229346e850158f22071c3ba5013907a177a3f5c7eb0da1359e0068d669bab19846ea5011884a197c2ee4fff93ba2dbc4b24f5986260c5c12e8218824712847ff8f5902450d3e1a7900f86622552806c35d16b940264de89bf12c207647895001934e123c4c64ff793ba377c4b24fe79c823f527ecc1d912bd3f0e78985b307ba26626a5cd4b13c53ec6267899e9f231ddc4874f899f0e14046ca4f6f8462178a7abc84b07413d0666a8c1c9e5b26b44d48ca112893c5e26789d89e2b25d44cb8bff12b93c3610483188247129c0914f0592ca14744af4c819902277277fc9af1382133449b48a18d9e192c4504efd86ae25fa77bc51d1cf137ce0dd894496e71b4c4508b731d5d2f661b1896e95fb2c444b34aad88ea120c34948a1962225aa3e7c4c7135d140e45089bc87a31bb45ec43cf8dda197437143a19f161b3a1a7c9ff14162d4c4f64255823e0c6211fcb730c762ab2091c123047e09541d684a109523ffc1a783a11c8a3e843e78039006e1e8c03d8077142a0b041c4824487433ffc25083d1047e3ddc1e783fd00be0d3c25483a10d861a842818fc31e2a3072281c0cf1df90f4e77b89fa874312847bb8afd1ffe0f44030823f079e07342de805f07420d3c1e984a9024609546df83530626047c2814afd9eee) (ReplayFast.packedGroup 6 0x184c81985a29fa71e0c7e94027875a00f41ea80269fd7131c5144fe59e4a30725b7c2d716dd3c9e79389b49f4334640224f7189a6248205bc0b7019e23da7b5cdb50c3a2b627b2cbff12e13d765ff89649e572c944974f2591ce3ce271fc1c51c7d3c660ec82cd17c32f845cd4ef98c1616842d18f4b157502de65f90d9016e3ce2533c4a9094e3cac5334eeb838a299a771cfa11506178a05bc0cf016e366645f8c1c816f02dc5ba44b185da21a205bccb7096202dc5a1c869150f0bac60e44b1950e02dc067908f10d20b0c5a18d991c7239445e983231dc61e045508acb09623f3a771d09b1f6a131c7ed4b43962e126c23b8b429b33101c2048d9909022d0e7a186e6917f0bb435446a585d21a922ecc281059e2d0a05bc5d9117e26244fc89b313c6281c77580b712ae0ba4176897112760d5c85c87a8816f281c4f18989063a02dc49d82eb1ec102de18e827b0586062c05b829115961e6473b4ccb9fb6277a45fc8bf1ee23baa45fc5d91dd622fc1618ff1130122fe45f8ee313b122fe77888bf13d626ec266893105d63faa45fcef10af622fc1758ccb17a617e485048bf8af6147477c89531282251c45f90d7107d3be628e84df124a09ec7394ef19fca26a2771c9df20be2ecc4a545d98bb22a1e0678ba68b9f0b0c17482ed0b9e2a1a677c9e313b2276c83989e4996b402c4d5466da0de26a22e7c51d0cda173c4b9466d8a3a1d7c41f88450f061c446778bff1245176677582c30bb232d44f1887b118224044ec897d13ca26e42bd835d0cda252c82f8cc58e66057a336c2e905da2594336892e996b32d44c489ef141e3b8c2bd8c7d109a212c3998cc50502255c1748970996b3dc4778851d008a32d2336c2810f161e0433645d99fbe1762778cef112ee26a44d1894504f60d742bd8ca715b93bc64c589b513e2256413d851d164e15ec6d84c058952129c7128039180939360528145019932d665a8e4c9dd7033c3544e1f928e387c4ab4e4d9c9a25da739cdb11f9d2a1e4d989b51f5624a48458abf150d39364d989b51346387e2a48e78945327644f289dd1ce625922ecc98113f227ec76d8e78884325dc4d489a30af641da0ffceeb137103be4ec897d132615ec85840cf89423ddc7f084211eee28a406786e903fe433c372853d04ca0e040ba80ef0dd214f436185d90a0d03be7bb842114521ba435382c301de033c0ff8a5f0dca433c5e983550a5e313418d8e1f1c9a3cfc86f4e4d9c3e297c5e98b711e322b465688fee96e3332413a896714df06ec48d4a5f930a27d44f589531532426a0ffca2908423ddc29e86e9019e170407786e506fe335452f804303fe363423e847716e2129c7b284008f4325fc4a08ca113051a1e4dd8947194226fa1f5c94d0bd225420ffc6e506fe09941aa90bb0cce3a646438f2107d600343e681ff103d033e07784211eee28a429e86e90dca09942de905d0d0e29545f78ef116ca14bc18d87a1070239340b784a9019e3d7435347a199ce3a641bf8c871e42355c3d0800d103e002413d87a30fa20b0c53740ef88423ddc51486e91a3238c429e86e51b1a11f45b8852d10aa433c17480ee96e31ba437286c318222dc2296c52d0eea367c11c86c494533ddc7f08a2884931c441244edf9a0636d46cf4913a0420ba425484a71e6e07144898a1d0b4e030c5524b81932613244dc44799346269c23c9088945328a45bacf6b008a42f44bc4a29945243625b8cf2516e128a67bb84211a322e045ba8edf14123e2c5144b7597023ddc2108ef901e734648669005183a342c68c88550b820ba46738be7109a212c4278b8d10022fdc2d685af07aa073c53d90e704ea2ddc34185e7090e048c20080f3053e1b046cf845b081617a48488cc116e9439e4d690e5937e131c4ee500592f2262c4bf897d1306152413a85e9047d29f62f48a7c9df33ddc2108d191df12e067bb84211a3238c43508ef917023b7e76f898b12fe40144ad4edf9dbe430e4ec89e5200a259276fcedf2186271c80289609dbf27c476f896721c70a040ec90e1859a2e5a861d0c303b22ffc3c287f915c2342a861c4c712bd2e067188d190952129c8618b810c3228ac35f8e3d053e069c0618e249a331bbc68c87750cb510862508420a1bf09d448d50dd898e276a86dc4db132d108621090d99356309680589da884312842104ac1984a2b0241ac8351c4d42ee37286e11b420dfc85d44219eee3f842508420a1ab363c6c950a5932a3c5e78b89ba9ecf3d9c4c44e5792ee251472b895e9f8b3bb44d74421884242946a14ccb8af626144a9827b1995350e65f8ccd1fca43542fc8d431f8a25046c7883f1121350e2fc8e7d107e435c4a3827b1a85435e2bd8733098e417a86ac9851a26254c0dd82d700513f964d78fe512ed434e5038641141d434622c86348843128421050cf8dca1b847a18d8c9fd73fac4bf50cd9f1618e45014fe385d23f8a631c9ad18c6263279dc00f1e75318e4d38c6313453f8e81090290b4e12a42538f2b838a3cda514c9fd12da3cac51444219fc61082865c9a72193133c4d14f83a0420ba481484a9094e169c7c181c5006e29ea863cfa5110143166ab8a7a99ef33dc35850c39f0629ec121817921833ba41c14421884232fa85fc2e91e422aa41218f95034e038c0774421884232da816c057217e4282210d0a50842))) (q (q (ReplayFast.packedGroup 6 0x27044e2846f1149092612e8249070211be17484a9094e3e54483837d21890e062638ccb13c5092612489b284bb15ec79440f38af602dc29f80f30ad2302412e8d190b9e0adc2db83bd16560e021decce913890e0626389e521c6259215bc9ef13e23bdc4ec425d928a0e043db8cc681e7160c05b855f0ac213ec079825d014e15ec34c8ce713de259c77e865d1bcd03ce6638951144e103a077d0d9196e02dc29f8221077a03bc237856918121a040798947138e27041218c7d0c82073c5c840f3816e11bc2b48c0901de31a4776804505d2090c55481e5002606ac15b8c6701862b4c35486f312263aa4079468184420ef4077846f016e14fc34089c712c2407c426878317fd1a0611083bd08de02dc29f868113ca25946bc828121c11a0626383bc88df03bc23786e90d02240c3748695128d240e37486811a1a1a56174885518091a063408947138225847188edf137e26ec31c85e91b911a06263894b12ca277c71882811fed11be05b80ef0abe15842378681128e1a5454f4681816e15842af8d0d05d2131c340906288df32f4594846f114b091c4b0446f898e332a077c0b701de3e841c0846f05d2247a237c53f08de283c871897088df40342378733109a1b4c685466b9f62278a237c28112e63c1473c438192b2252c4ab851d1c3d03be0778d19195903be05b85610abe11bc12e80ef0fc22e9c2db89bb12ce19ac4ca425d84ae355c4818a7a84af0df445240ef8dda1f8407790a7138903be2c580ef0a3a2c8c32e86e30702095c12e8ad50bce40b2591c58b180620fc3c1909916463c52237c94b081e255c452851d1d322f4c73943bd816e14fc110894508de15a44da8c7d109a173c68c8c09077a26a47f08fd316570ba41218e3f03c90ef62b48c09135e26d41ae853f077a2cac0e78242965726d41ae89af0a7e299e7ec83bc8b9f26d405b853f18fa21342e786f30cda432c4c685bb0d4a3f4a2e7c9b3134e173c48fd0a30d5111be05b855f0ac22dc423789b31a321ba44d78e311dbe26b44d486390bd2247c1be824304c61b8a48fcdc912bd11be05b85610abe2dc4237891e8493092484782e91fc621a45334249935e0c8c4d38c631e9a2e241248844923f02dc2b0855f16e2423c34ac2e90d030df46b58f1a88df268c452837d0fc241da110c22114210c7e4f88613140500ae0158dd0845b010c7274221a1160c7c86c8cb717b615842af85830af63cac11086e908de26ec4df822d153d11be37485830af61a3c26389d913ba08b630986691dd21b8a110c22d1e5632dc2c385850b061a6414684e9183a1a5443988b91372420418e883f1072211448f87770f061e24388896112162d045958357058a08840c4868108dd1a5660e8f6b0af6131c4ec8f2519951a3e2639062845b3cac2b0855f0dda160c2bd822d0cca229412b8ca90b6e33f434a8c010d1d08b6376800d0022003c3ea822d0f4513ee37687b719ce1974747860d09f61b8a795c5610abe15ec4bb8f0713522dc43348c1d1e5626cc37486131f713cae5b88f2b144f289c452431f863e43627dcc6e309f61b0a6a1d063098e2a7a5b8c00d00223ee248fc9b91346136c4c788e71a85229637686650dc50c7e18f8cb68843247c43c431f851a01148458421114a0c7c2af8561183a2dc44e089c50dd23f6c66a89609fb70c746644b7196e23dac3748fda96e30a345b88d431ffb1ba466a47d1801a004400787d096e30c747b586e92036332418e827b048a259c5b88b5b06aa17a437186691ff9406e1468a5e9ed7131c4f148a58a7e26bc7b588a513693dae18f89b30dd23dac7edccfd1e713dae60e86e91ed53ee6007881e9ed709ec66a8fab16e13bc631c89ac8843108465b4a278c163ba2210c42117b51ede37785b71ed510863f08f38863f32dc2108ef10f6e289c7ed8fb9137220fc3c184db131e239c434896105860c7a7edc27b0d5a2f345c389df1072132480d88e71fb5289e13d8bcd170e277c4ec8839144d3bc6210828d183a3bc4795cb891e71395e229849a9adb003c7908fb29713239c8474421996e14fc13d842117121ccc5e6884d18fa2792674c6ad1b0639e44e34b8984f614fc67489b488432e242af8561051a1084376822d04f62e1c5e6877310f227623dbc32304f62e1c5e687731e551086376865d0dc61edc1c08257084208b667e822c884326a46b685bd084135b634785e71cad1ede32e8da12106321c3db4b89851a0114053827b0d5a36c4601468197121c02237c7450ece35b4103446388de118c34050918e361be45c4c0b317a90d6e1ad8b88a11702dc50850898bfa06f45364bd1859a2f425b8c31d16e13c8e3658f22824f004c09350198ce64332509c4a114252dc616b8b7090bb38bc42e40b59c5e02d2412c4cf1049303e0468c0e96e71b2c5b9402b806200aa60ace2f182920d616288349c6b1a6480c41279c6a049a75cc0611d71076e2c381da9b6f00446db4d6f8b0635ba04ac27b01292d0613c8b40a10b19a48424eb188b23ac2806c2f720193a860408ea09bc70e8c6f140538476014a839c6ff0e36287c0ed86f8979b09ec28e8db1179941be2b78390a0bb02240458392a067184c2d141db8c8a076c2d750218c86287a808c3650cae1b5a805c64f03be3c4a802c54918513666305901096eb026c10340b7819e366405b8b749fe3) (ReplayFast.packedGroup 6 0x95431b831f0d02252c11089e5084e277c1e886ed14ba3a542b09062884f278c1988901118221ec31b84270c8a190c51c8a25107e20e43bb87830ab225941bb84a9094e324c403455984f20b146fe8b8705221cac2c285871aa5088631b86410c96277c4ee860b1b3237542ee85df0442418a282c32d15650c7e31b87b708f20c7c5048f8b0c26141218fc4790f6e18dc2c586390c82406418f85058a0a17742ef8f4b041a085452245058c2611e42dd90330b420f147c48ed12061095612a884d107e204413780250d02252c05b850513ca11e44f18a25084e1a92282c901118221ec05b855b0da215641aa8365143e21f44f184a9164e289429284450bce1bfc2fb84a713ba201c7228505103921f62ad85591182240436883650e4e1eec3db89df16ee09d4341843f099237ba41dcd95043120861988d0e84db0d7c13683908d2b19cc26f869484ab09bc12a8d0c8cff2684473897284ab09bc12a8783004a1a044f2867f0992208233fc2d712ca35e433f48219686264a355c3df204d09561378d0d016e009423c826f1ed6095405b826f098e3194213c5e70bd627740908c5b084e418a352c9df07a21bb474a84cd20c51a5649b83d10dda3a5426687cc84ab09bc6868255171a1e0c012868110f6230448089e513be16dc3db89e30056259460e88e71df2264c58389dc8d03131c13746078b6e20ea12ac025171a09bc60e84c713be16dc37687e119623be46bc8fc2805709e4162802b04a913362b0837b0dc909be01280b71356251413786070f36204441f884d0d0219044da8479099a26cc44889a706620b5c13a8e6d17391a064d3826f04ea2ddc3419001183a239c4af84cd1d4626d2266c4790999181e05b8025135609bc4a28af70f06181c4d586430c8a09d466b8c1d01d60b5c45a88f507d2239c4af8fd91bfa31640fc4607804a02dc4d58607136a432c4c68783128a2d0c16b895f1fb219fe13c8dd08c0f09bc4a28479099a31944d944cd9366179c2f589ad0242316c266862516e1147e3008c1a88f31ba46818db51da110962ff848d0a3e19ec20bcc17112109be4a289a7135e1edc4d983b3136a1524137883f109a2c9c5aa90a9094e0ef4254905884df26bc1d9826f0c6e42a43058d991baa17742ef8b71044312a4110426f934e26bc1d989b50f6e26cc19882f709d22d544258853154220043888b27144a311c28f8e0512be2e342a488f510de162c2678417131a09bc47388491251105e39180510ed620143dc86070b061c3457c9055033a0f7c59743b387a21bb474a84cd16e215843724025995e11e40128ca880831c8c38d88050df2182413f8846804b11e41d989b909b600941d989c1137a105c4e38641137211e421280b700821e6c408884d0d0e0b5c13a84330d06179c253867f06aa41bc36b467f96fa19b682d80b989522082020c9c1137a271c32088b911f221cc3f68af70eee2e3484482d7037609d45a88729151207ec1d880b90dfe1c6c38b86f9008209fc5cf43b388f243743368479004a105c33f887b118224044f28641099209d421985fb0bfa0ecc408884d0d06156c791855909220d9451743b383760b5c2bd87ed15ee1ddc39983b3151207ec13f83b10df21c6c6f6903a8cff131c23c466d804a3bb423cc025082e268c4d5886f11ea22d44d389a9136a26bc2a4864108f20fa46f982d704ea10cc2fe85690f36204442686830ab640445598189191915a632084330bfa17ec13a82d70af61fb457b8b8d0b2a21f457390550e520e5c1dc87a50f561c9c37c805106ce09fc197891a8867362c5d44417999a32bc21280b70dd219b483e85e7004a13a42b489db137221ec46089df1472277413a8b691a0e1fa4564827d04fe29cc3ff880f176231e433f83e107be10cc20b45698ad227044df8ec50d0d15a626389ab0ad226ba336d0790d8515a64d686391e5910966578425197d109e1bd8624884b009421385691951048621281211c0d189608f881d0b9d15a60128427184a3bbc2fc8569107e28922e7c4a71ea115a62fc84fb8fda2ea2213c9a908de26ba212c6690426421421385e4856f109433382b6899b0de483f446f8bf24352012c0b7004a1bbc3128e328703109432f84a714ca01ea15bca651e5d07d66de82c0804b32bc65f80251a1607d41c0887311f222e44de89b9137615ec26f892b04aa0adc4b0438183ea00946858cc121ba15ec263887b1182240412a838112c90ef636986cf06aa18dc6494381899a24bc15bc2eb123d095613c8363058a33120fac0251a1602dc4d189ab134e26a42bd81f5056e129c1c0884b1542289459385e7095241647cd821506ea09521c0cadd16aa0d5431b84a91926207a15bc9a3134e257c13c8ca7162509761758d84804b02dc1e886ed1d2a00942b08b71153e13243f087d0804b1bb41e886e506f6103c0128d4c83eb269c85489ad06622d540fa8b388493350c5b84221884e085403b40258dda0f443728acd0d220dec673800d002200943d187d520b217bc72d421d8b761aaa079d06d137503be33689b4816f284486c8cb701de160c2bd822101e6092402280b7199a3f847f890e51e0d02de05b8c690af614fc37985cf077a0adc10e8fe10d4908762c18699201a131c4f289dd13c631f410e884a849303cc65782490dd238c476f8ce6849302dc2b0855f0492)) (q (ReplayFast.packedGroup 6 0x3d944c44525935a277426f893484ef41a418b42598d2e1a3412c8276899b13344ca44f79ffe276a266c997215602144ae44798bde2542227c8a11c8e1b4a203c407080a113c24d442ba13e19ec2478fdc87d742744c243cb86d2299c4d443b392fa269c497894b063a2c921c0c929059e257a1b7c12112890ade39b8974847728044ab8ca1140d08760ee89f283e33cb44d741dd93ea07062f48b7682470fac4a94121858a2cc208fc7f31e65046e11b81cc817308ec1a940b7972a1b4202dce3b062100961aa8ea480473b844b84019816e009400c80230796270402d89bb03ba26fc1c084cb1d8a13dc580884080b7006405b8023004a048c0ee89c51346397401bc4b11839008e00c89b9137a268c01289c7004626fc8568037138a08744dd906d1d5617bc41c8057151a263c368836312c20ba46c24037803226f401189bf215a271c05b80251a32048c4e089bb18e217a41a0858305d20a740d785930fd21ffc30f8a6306aa07f472540238032271c4dc89bd134622e447c8873004a02dc0118d83138a016c4dd906d0af6059c01b8961209e02141668b3f0caa195c05c884b10a22a843f285250a961bfc26d905281730d8c1b78b11143e152c37f884503120cd43cf4037816e047c01b405b8032271c05b8025004607c44b082cd06c6016c08f84a70171016e4de81d913823c8c320884d0f062e345f040239a32016c215805b1a32046a00cc0b7004a006409080231a3207044d589a7135226b44d983b3136a292480282e9207a212a0e0c023016e07041e886ed1d2a133434741c1803200940118d1902420adc23c8feb13ce27ec4f981c112d111e65078d3908f10ade01280231a32048400c90dd05d2330426389e513ba42bc4f141c19fbe3b6c2f78e92804700640908ce7016e009427481c10702132c15b89ab11ea26a44d789ad136618e46e48b7712be203c1bb8022856f0adc776452d940225c431c8dc889ff21844244477a12a290a20dc9e713de1f9c4f442b7856e048400c80b7004a07041c084cb19ce43742638a391b92259215bc121003202dc01281c1070218ac1748377115e0adc00980170356069c85f83191c86157c20d84ff0fbe1aa423b9064856f009400c82b68a0f0a14380438186821ba436286c718221dd429682331cd63f520e0c0190a0e162400c812119ce02dc01283410b9e07043c883810bce27ec5048973203237220e0c0130a5e1dd40e08fd4870300642c48025016e0d042e785610242156c0098ce70f22179c6088fd5035e06a4725835516be0e022e7c589004a02dc1a0812100320ba414e81a91c960d542e78624870315241c04625935226bc4da8a7d1359187e546901c8b9f131c68589d913be29f44ee4589804a048400c82b71e4e131c2b0c9db2186277a2adc2d513e10e067c586d6856f0ba400484a7218d048605b802502420adc08fc21507023b5432f800f023e0c5c8358e40856f12a405b82b7024111e64fc89ef141e02144b843818cc2084c76a42b7894e0e0403c80770491048605b847902420adc2ad85cf20c6131c5b8455b8242003c34886248a0f33bc26380ee88f3006405b802508f2085408d86f30a0e06b46df81e904c2098c57d40ef81de26aa283c0b7004a006423c811b0de633bc10a81af038236fc82b8e9b0bce43442268a650c6e31a4283811f1c12309c18d855b0d6620fc41c87ed151a2d544fd8a6d13e1156e8038a0e8237085400983411c960c5c08d8a2b1faa3e1482b4479816e009479a842b806e0d042158567053a0bb472684a7155e12a478d8077070910ae0e582391f0a202200cc21d014e0062110c639085500667f280b7004a08741108123095200640e28fe10b46169422b8fe700ba18c200cc4a9094e00643ea8e37102a35cc50a4221824211e40f482210ab30714838447985d23f8c71f8036843b307410e80b7004a0c7c30f85b70b420f1479c403785d212a400484a7006d087605b80250246087211fc275047d10ae79984278fe62dda10ecc1d0de60bb410e8f38863f0bb4137ce411c860a7c0e380c300c5088625384a9103e131c40341f185d212a42538c0503e216dc71f8f3683e31bcc7c181f082473b7c1a0847900b6048c11086bd0a5e40547fc422186821e4455286270c52046c74d8aaf1892083c1c2817d00fe10aa091c05b06820ba44898e3f053a4054552811b1891016e30990150b4e048c2d14025816e009411089a3128e016c23c8d83138a0cc4137896103ba1ad441f8b8d063e0f2e1e886ed1d2a133454f431f937e26f479989c083bb04840ee837b056e2a7a137c479138a26e41bb81dd04de16dc3768cb10d2909be4dc8e5d11ce3b9a0eec1211be2189454f405b8442268c4a389b9137a00944e3805b1b0627145938331107e1ddc26f892b03ba18dc8568641138216dc303860b18aa168c50b83cb035e239c485896083bb27146c18b2710722a34368836304dd016e11089c7004a268c4a389bd117223e443980b705ee1edc18f842706c609e41628559137e160c02c884d1096214c3bb87830b12200402d8711193a389c6d781df03ba1c043b3871f040a34f22acc6130ab23dfc3608775041a3e1c7c28501062915663098b47094e19b4768442784420094137cfe512c10886137822121b90956284838b07220c6c2ba8a790d9108861378025016e) (q (ReplayFast.packedGroup 6 0xd407f814b0d42101a0a5c673118e0044007800d19fa1e8c52c857b029635346db8d350f2a418c4618c33164221040cf8bca8297052c4638a590022003c00680ff19fa1e8c2bd8a9f20c61594269853d0f9a18dc66a82ed048a103c13a81bb14b5052e4638a590022003c0068cfd0f462a7c5fa864120c6134c3e68cd51cc903fe5228011001e003401a8d5701fe03f40a5818e9ce718745b14505965a09b4282839297f726d428e8a0e946b2fec4c4828112e1074616b827503760d8c5888279172e213448d81d10fda1ddc399832d065e2d44149857f1469325e4bc8c970f06213456e4e6d882619342e843a380a605542d3845507463dbc0314e6b9a6a23f2730c5411a6a258a098c18902620e4a041c96912e619040414b059cc22c1229dc05d0a7539764b2892f0bb225f2645cc8b141d247e4dc89c50a1e26da051c8810146247a71fc317062205d47044b5d96ba40347ce4c8f991e25c264bcc971eb60ac263dcc7b141d38de4e589d50bde273a718c36312c5388e25880c705da12fc35483fd1bf1241e5888363120e213270fc9650a8a258a6dcc94b12ca0d8c0904101820203f425f814f1b71024e2fd80929c0f05b40c84e05838e018a701c3c7097e02bc2d28c07835e0a5a44ac1bb0bf22e8a1edcc0713f50f661ec83db14411f3e202840908e62c5c24d42ad9352272c28589d8843f204c4ea89e30a1626ca0b4c053055900e610f8a070a1e162c0b489fd05d615047018013002e1f3c6d38cd5018e0c6c15086b5007220e415d876d0de613c436d840b1129380e2c582eb1102031c3e7421f90aa087c6f8c7cf1bdf369c06386c11b3e12f61e184be82d3380c564857d1be2164c701885515420bac56484bd140e1ba42c587711bde15f40d781b9053a05a42188d9e9c07380c5048ffd140e143c2c585c5099615f414682a50a82222c468891113ea30cc72d883f10721fb43b685930b22357c27884f3036610d41cc8cd1013e0a2a701c5c51c0537be28885411bdd380e2a08f569be30ba42c585c5099617c42f985410afa1dc442a86e902d214446f7cd7709e626140818341062e38ec14e416985d2222c48885c50e361c7c50485411116234448883a11f163b744fa884d10a6073c0e981d7171a0aec15f90550d560d5406887270e02061408681689bcf2ddc6eacbbd17cd061e1c5838d04d2061a2b2cd350ac914de22c85369b8b03bc67784c701e6271a6dfcdbf060e07143edc4a3094a1f6a2cec0c905d22bfc150829f0b3a055425f4dbf98de36f65f78db581920bb475f810094b70b340ec8a5b1735366614f8e43019208e40314d8b895a0062385c33104ea1c2c1c54d8386620d8c593815f1c0621126b9c78302bd085e30b85a7038e071410b844b00c516d60e785b49acf40644fd4ac1958226ba6a9c1512119350e0088f3a9a7b19a48494d3986ee1b92607cc0f173932063328c809a6b128400c8f769a5f3e4441f4d19936625dc4af89af0646024468bc8610d6d2b0656089b29a1b3db47ea4d0394fe1ea2678c737132d0dbe1b7895e8a97152c4ed4ce98ade1a0a66bcf3f1b89321e1bf8c87001a3cda665cddb1d1909ae31f826a9813038c60445ed8bda3a0a511c9a714462762663c97d06ae2592662c73712b9330613a904c81bf00bc06f4cbd863a34d2658c967172224fa5fecbfd12f932b618d890a994f27744ec8b691295231e4638d66991b18845f54c7986fa3eca1a7c34f141531a667888e498c7421c4bf4c5f8bf2254a5becb7d13d52cce4be8b3312490b4679882d112a9316e75e81750dcd316641f8b8d1e65315637b86e2986341246cf8eb6984b26e45f289d898130b9c15e4c0593e626fc7db899898070b8c6b44c0194fe21b25fecbfd12c92f867cf897c976f252c4a98b4b12852ec64ff89ed0bde282a5cfca0513d627f477a8952972b06ec4aa4b919a2e21e25c4c18907190cf67aa833d045e0c5a532ca65140d2df64ec8275109224c25b8c92109c6250a5afccc7164225325aac48f16a92d5e198862a96ab2e744fa4b4389a6249a20dcaf508352d0649989db167f134c4de4b31926e277c597c4d313812cae3f68ab4965318e4592c9351647134c4df4b01924e134c4c74afb89ae264a57cc4cf12e92b5610f89c0957f3ed42678f14955f133c4b04aa789a6271253cc4d312c1299e267892694cb24dc4b689df130a0fac55f8e22948b1f34517ca9f09a6418a516c4cf20c5289e5168f8c942b3fbc4c0407187ba076416980d700e22cea48fcaa71101244e228849a920f1e0c0904903976e1b3a452ce3b062d22861b18970907720ec18c423b847627ba43ec6871381184610686110bbd20d602f8c5e903f082418b48158ba240bc3684809929a09e44b348079a5e27923ffc61b0d911aee2658ce70d762d5c20d47f3a156265a3f3c5830ba51f564fd8a0912e62564198827503b220d23dbc9f9141e25c44ab90d3059a09e43cfc1d9016d1dd613c8ca68ecf0764352c641016d1a5661886d28d1f245c18c468d841a185c2f146818ee6242a336c96112ba135c49140f381e626f232ac933126e059c498464b8b4a08e42d0462b84f20b146fa441b8996106c4f546258d42102230fc05f00ba18d22e7d0a91355162644388cd121a1c722b0c87f118a241438e42c985922e7a2afcb9318e9152e7ae897c8a5f) (ReplayFast.packedGroup 6 0x2f4c2108995132e3c542bd8d968843096478b8c9f0fa22f0c4bc894712c210844de4bc3993e1f445e980a504b21bbc5e1894f1302273450a8a91063a1dcc3c4876d170e0bfc67381fd1d1e18342f18509185d2f0e64f87d1178624fc008895a9787327c3e88ccf07ba2f0a680c949020e25ea667c7f90af62f4c3974c9fa1462fd2637c95913e2262c00889fa98c726ec4bc8947002226f2624c995128625d40088996986f26a44bb89ab002225123e8c6ef0fa22c6a5fac6ef0d452fce1ae897a97971b8c0be86e08ccb00342b2866514b92b665ad89468d2f05f43714451937a15444e6424997a61ddc1248a1484b31bbc2db861d0d2e1b0c3628155046a018c22882588d2f18742db86ef0d2e2c5c56c4bb784ea19cc5db4b598bd22ddc408880d151a1fb4650858b0b8a329c5ac8946976b096c0f24ba5802607925d0c35d16ce34144164b378c6e28fa29bc6c70a6e1b1222acd35193d0e8e22a83a295771ba467e4a9f802e3baa540cbff139929663618d090d89293e01e8400833f030c0cf421784ea296a0cfc2e7053d001e0cf861318722a040038155042d291637486e50dc63af451ec4830ac928be1aa86e2945b381414e432b85da0caa513c60b1a010e8e3098a810d860554031823707463622454cabb003210a423e90128c33375439b44558c321b0c52b84550161217e250828d1152283c48b860b10bd245e2d085a31dc620f4463cde308fa177a454c61320661684771883d1bc611f431647db89421f6c46182c31151230e10a85a110fe378c72248a98662179c30586171412289442287110eba0d5461381471039217e42f86a28cc31aa435385bd0de5197e32f86610019002e709829300160a5c13f832f1b6522966a286b088c3190c230867a80f701fc03d488985022cda02ac055109521fe2ef847d0bc520862ef85e5089a10a23bac7751621201e1b98e0e8fa33b4437785311c6503f617680c701f91f3649e8d4113c91e8e18b831102ea0e123cac6411c351dee69089c88d7b0dec1bc800c8d1b15145da42c984f20b2231dc2e9001201f40bc81e5048518d610a83168c5f143c6a28c328c4b245c072816d02ad08e611c81ca8bb308e431a459f8a8a269a254ce2f10fd129e25484a700ed159e4c089690bb224ca2adc9c5123e24ac4a38b2710c22082099c283050a1c0420a8132827706d4001800b051e04ec66744cd8eda20e2207c02f00622dfc45444078d9e094436943d3891e143c67b43cd8dc628321b5c677072509be1bf800c84931e0c399857b18c5091677889ae847f3d0c37184830dc908ce60684b91479071e094819102ad01ee040838480f301ec03c414185d20a7a03dc4a500f501e603c8c1c819b134c49e40a58942006203dc079183a02943c8807b154a03242b3859f097d01ee06680a50f2201ec37783410282071c11980630c5e032410a8d86846701ec03c845708a6128402186250489071e03d87910bce1bbc3748079038e128412286a115fe31bc2ad8ce707a63e2c63884cd144e28a20e3ca2b0c3203241e6414180f602943c886ef0dd20d04725831702ea050414f84a11c55050618b817505d238e435083850102395c25184a11c9e38ac70e84be819b02943c8805d046612840a040a580f601e41a086bd047e293c0528c0d045e12e415140a59a1a06a41178077014a054c0e3829f0d420e942d040a5819a018c14f8d8708aa1a842d0407b86821b1c052807b047f14ac00c40a586821b143638459033e004c0e38c4d00c631240528eb8838f01746e0407b86821b143638459033e293c1198c0d00c634340a981a91b0d01e61a082ed1b4a0a7414f8019018602f40a0822f00c601e436284590d8d01e61a082ed053e030c6d28019017a050414e81a9045e1ba40e3807900fa0864515807700c601fc377841f174101e60928277070a0c4a03bc07b00f201dc0064141868205020e3c6e906820bb46d28d0b06820bb414f80c3053a369400c80bd04921ba464c823f038e38ea124c3411c960c5c1ba8124838f0d04176829f017a030c6d28019053a09bc0e281c7154a1e44225800901c604941898dff06aa37642ee423f85da0d046d28fe5109e2fdc17683411b4a0064374829d053e326437780c3047e277c12485090f22179c515880716ed092600c89c910961dc4124423f86820bb43778da5003208fc4e889c1007227aa11fc2ed0682369400c86e9193208fc1b583899946269211fc84f17ee0d04176829f0186369400c85090f22179c515823f139e18ec5bb423f85da0d046d2854506820bb414f80c30712142428587910bce28ac11f89ac871315141a082ed053a0dac1c48e0b06aa38ec72543898a8a2e944de436b90961dc41a082ed053a09262798103114909161a0829d053e222471d80c902830504725419f86821b143638a81154a18a40a48f6d038a3d620a5c5f9186503fe61b89a881a718dc39b40b18c263472050c1d90da202dc426869917e500ee3688d051c0100d613d811101a602c46ac80a10ef5004613d836a801f09e45c38839164d0036008800f001a231c51787cd006a0bac79b4035801a003c00888c704922a7c1228a2f0f9a052c6a1803b006a03fc176840f20c6133c3e885bd080a0eb41e387a3071229620c7c68d00c5052e0a587d1145a2a7a0a5c673118e003c008800d0076)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe8222cc54111f505b62518531181a186c7cc820b10fe10a207ecbef01fa0bb45dc816d17d110362518076864b031c7b442a99a8e2132099c50f0d1903864ef803915a902160ec82c719e9016e69a89d10a1e277a01cc0e113ea00e44b68d3513a210344f5857b00b6142428a89af1c46254c198868080b727d420689eb01c200e44b6832506be0d841aa80851a6a274415481d905ee149c4a982ed08b226bc09988990636016c14e41338af60d5469a89d10d962444468888b107e20e45c687330eda18cc571863708da1b9c384872b0a7e202c09986588a4f0b345df440d807225b4192835f06c2038469a89d1059a0aa417b89f51222234444584b112a6277c19882790a1e18ac5938af3107e20e40d781b703620c1c3bb876d135e327405987330b0a424438087450e561034293432581c227d401c896d03b21ab419289530662389c3c08aa11596242c0d781bb13d60c1c6898b26864b03840428d3513a200e44b682a913ea2444468888b05da12c44f589df0a1e0c947208e43053e0cac35d43259a6a017c218832506360a7c14e86bb817a38ec73843258af6076416686b5107e21143f68b8d0e22357c5cd8ae3071a0e2c23681890649116617684b10d5a36940638e230636390444082a108b2112c0d78e450d7502164fa803912da076416680e1122223444458a091d5e021442384b112a5211e6b98e26810b00e475780e10d5a28244fa896d03b20b34488888b13d6021432b80a513a203cc06ec57b1c16394c4268283050a1e0c5c682b101ba2b8a0afc2cd04f2057a01cc03912a6038447389eb13ea277c42388fb9a6a2742423c1bb05ae0cc448888d11116143c5938af3107e20e413e827f0fda1ddc6c78b450eda357c14b86030eaa15044e0475589e613c40978399146500e647389eb138202944e8803913bd0aa669a89d10552239c4f5875512a6277c01c89c08eab261415488e713d6110e00889f48553277c1f58781154234d44e880e111f62612070c0e11381074e16b8b1f05523842070ca0701c2254c42a8df113bd03867e2828d095a315c4f5875505d633543748a091b5606ec7e480e103a61ba450489f5094601dc22182150bce1afc536831115621fa2070c01301c20022221c077042a21fc2ef8671202e35aa0e9c1bb14120fa44fa88d1111627f47c58edd0742211c0e9884d04fe1fb45c68a6d15121aac221800520711d5662b828d13ea25b46338a5f0eaa31be6268343148230343614c4d8d8e14cc6264c6792da09e44fa8c5713d615ec3748a091d5e394c25089d098af27d44738abb12da3abc5048dab03b2400c369434986920a7a0afc1bb02bd1a0613c81bb170e1a0253bc279037629da624c33104f22bca5dfc33104f22efa579caf3051d057e0af833118ad2fd626789be8fbb276c3ee89e4975b134c49947d194061f445044b6f9ac2165a59dc36312b128564b28e6112c123ae67689e49033017c60890488fa3268447189fa8cdf0dec00646299d9630343148cb281530ddc69c86e309063af43378eb304be1cf418c8345015204923aac03512a627f41668279103607645b785830f021fd45048a470b5e1ba45d646ef8e6e2662130c26103d11b3610a81ad0b3621fa050c9591a9e0d8c050469b84f20b5c6c1466d9fa227e2210c95112a629f44a642dd85c20b5c49042af92ca277477089de84b3199c334800c83ef277c4ed89dd12963b844b240718826336a01acbf50b7a00d43e88f38806b01c437782af006a25e466a8f0e806b029412c8421006a272c4e68011129100d615784210dde01c466a82a504b2318c336888313ce23244998fef129e00fc0dd82dd0ef21df418e827b0e1e1a6c01a81f711d6160436682690ea91e1e13d87348cdb0964157842118c61bbc0388cd509ae24c4008892088431bbc5698070855f01c45fa85bd04b21bbc5698c4880e32fd42de8bef04b201c464f87d11bf2312464f8bf504b216f45f780711bf2108405288ff193e2fd412c85bd17de01c46fc84210a7e1f4415780a50dde2cec3368be50c6e14f46378551199d19b664f8bf504b216f45f780711bf21f4405287f50ffa2b2c3c38d01193e2fd412c85bd17de01c46fc84210fa215042a542af9a3a2fd44d587d10b7a265c12c807117de37e43368d1d17ea26ac03880a50b7a2fbc12c8df908a21082038c0710dde0abc68e8555135501c615786ef0aaa0abc03c8d1d17ea16f412c89a9131a257c49489770af60a0403889a2855f34745fa85bd18ce0abc3e8898d1356257c49489451be63f642bd82dd007e09e440c42af814a2fd42de82af132e1084228866d942a27ea157cbf50b7a19b45fa85bd18ce15ec5e981d91a42263c4a1892701ae0b1c6cb82ae9a43319c2bd8bd31a42248403889469a43319c2bd8bd303760b1c6908011124934860ec803f1031321e3b0869a98cf2fd42de82591e792e9615e82bb174a319a52ecf21190d285612c842117a614fc52e8acd0c6e339c5c38c630ee62a5c50a488986ae222268ecbf50b7a3422686c4ad183934262568f389a0b133c4e44ccf9396258c4e689d7129209e40ec82cd07da37422cfc59f13492f0e4de870d137d2cee4dd898f12c226f44bc8bff07da15544a3436986d226d21f6c7850ff21c3c3c08ac90af6076459d81bb03ee0fb4544442197ea16f412c8c9f0fa2) (ReplayFast.packedGroup 6 0x9fc0598292896f17f42fd8677165a376c38e44a78dd21b8a252d04320e5123600f8754830f0b840c34481858a211a23ac57b0a5902a669a80a888c31b2c80f441b8d3236a220bc57b08c1103e01a8a4487d71ab420d43c18af637221d9c2d70e150e9e0bb8c5a82db417c1d941258b0639b2060c16d09fa129a03bc0c100ed046608c8076823b047403b40bf817e01da05ec0bd00ed02b60568076815702ac03b4097812e01da00ac0150249004e009812481cb004c0724315935625dc1228ac085df071c43f41c989b224ea0e3c613004233920dbc08100fa159469e41ad81c22cc20c8c16f02e337944c7416f89a6299a073c6cf18fa3d22010c60b0c260084073816f028634d410885e70de6335467e8f7b1fea2cc464c84a3094a01dc1de884b109e2a845fb868c82df3f94073414f81c224da0a1c0e7004208444ac84dd0c26283c2dd814310d21f6c42f414391ce3dca094c7671399039e3098d350042084430585e701ce053c7578129029a050c512884117ee23aa0a1c6130042179c3058d350422053c0a6812902863aba0a7c7b70faa053c44588d1122227d4070895312da0b740ec8846829f1f540a7893f1b8625a20a7c2cd029e02844a7414f944a0cc441c8695151a1964368414d9142283a0a1cdc31c8d04a659d893e81cf182c3098021012b1bcc67e403f92d221b44c04021804200fc7f04021812a00fc1088d350c2e04ac309860b0bce1aa416182ef01c2039c10f8cbf004204a40a18891186625220a1c143195625120a1c84117ee20fc3c180210662103c0a184c712be06dc5ce82791bfa31145594143908a1c444208bf71f7615dc5ce41299182252c48089db12ca26e459382790e16319441f8e5b06c20d7c32187832045039e10f80e71296278c624896481cf087c0738129197e30cc41f8777098e25844878946825325244ea89631a5e2242073c9b3128a31244af40959fca00fe305861301ce03ec1088d350c2e179c25284a300ee00fc2cc84b709761aa4175855b16620534094809502030ddc6494095869a189404a837f038d025637382c110b211ec6f1403f81ce03ec5f78617007e03141758100807f128c25280e70c2a182c07d849f042234d430b86130bce02542cd84a307ca129403b82dd0ab605345988129028603946b6814f06aa0ddc7e6803f0d4e0ad40d681fd02de1acc41c8789099e0faa0b7c94b12fa417c297403f86ee0d5416e86a10dba389424281cf081605bc4c9892f17c200fc41f8af7170505be7e686b3108a1c440b785410f5224b20b7c62f1ac9053e37186a10579050e03e837f0dc61b9c3508ba4825304ac31b86690cce3c840068159029e04a47e682dd1ee230640a18c1b011a123c246848b004222c4538414f822e207204ac0770c16084469a86170c2a184c2f386a30b4a0b742ad81af034e06a40a680950c6e19a433386db001a0b047678fcd02523dc40a1c6b3107e21043bb8bf71756427a094c9df18ca252a04ac5e5085201fc23d81910fbe0d3409481430a12055c057814f0a1e252c04a897c829f252404a897a829b3fcc4f14143979e2cd40148f1081f7239c074c5bb078e010c6d140e7842234d430b86150c16039c2dd8869078e0bbc0e485a5094603140d484bf00a6052431a847507fe0e9c1f384810bc9039e1088d350c2e184c30585e701ce038407489c51372251c48f898f091e105c5ce40e98c16184c30b8d350422039c0628bef0bce050c07d8ec701d20d340b78157107e39442848f671f9a1ada074cec7094a128c03b80e902f220720a1c60b0c26185c69a821101ce03142f3814f029a050c25f83c1094a01dc31a8e511ece3f34359883f02df1e0c78a84cf0a95039e2f382dd0ab62f3c073859d032205340a1816f02e21b9c2ed83150d4a3f346cd40e78156039a2adc9c10ab626e2346ca25176d16765f7859d1686264a2cec4cf09ae24bc07dc0c501f514be81283290f1a1d343bb884505221ae40578509097d0fae4a1902512e908b611689c086d30d5c3eb4247940e277c4c289371f5a1f5c4e8422d92c227144de824712f108461b486150b3a0fac1088e41045a14bc0e2855919263b940f4422d8cd2199c2ed800d06f60c42108c3eb0b3a0da411690290d42185469a823f17c61a3429786e30dc217940be8210845b0fac2ce86170c26182c2f386a9058608b429781c5153e322418d8f611b361a963c18abf0a951a3633485db03d214bc24dc1c5035908b61f5859d06d21854305847509363d0c116466d936626944bb89290fae269a24dc60b0c2a0da42ce847507d6010c24d847f1c9d126e1f5804306d22ae47274475893611d47a18ab887d70bb41f5436986d21676174902915fd10ae2a8836312c10da61b486151c8210ac18f852f983a1036252840c885708540e28c271dca1e8a1b4c3691a6a185c309860b0b3a36fc2f38b5d0de633f46de852f1e462994426884f0c821e0c5fb842b1e2914be4fa8981139a24cc4ed827517410da63098d350c16179c1b483eba0521aa21b4c2c305d22d747fd852f07d619b41b485150d190da67ec83688d1b27444bd86411bcd19b676189aa87d71ac43f5883f108a1e0c38883eb0c82260404889688cb31904228463381c23bfa297c9f90a5e2e4c336436992ee26bc4da836912be26ac14086a48c570c6c603446d8a8a)) (q (ReplayFast.packedGroup 6 0x1f5467387d713d227cc69a89cf1472052c41f88450fda1c442c98ba9035e25443ed8b4d063609d44248935064a26b426389be8fb727cc2dd89e91a6a273c0a5883f10822fdc5c68af718fe339c59083ad12d607642d883d5059a2e7413a81f9090e293a3ebc5bb09961f5431c863f13ce34d44e68a39029620fc42088450fda2fdc38890371cd2374c0d781b90fae25a44648883059a09d45ce8b2d1566062419a8e768faf26f426389ab064a2eb23eac9f9140e18e450047b79ace2822134ca69083100ee16b826906ca194c01d46ef8176000c5ba44738f2a2e3c57042b7878e16ec204840508e60ada292ca4d148d028636580a081bb076482380dc87d7137c0a740b39efa19cc4d687b707660b5c19889cf113221143888a4302ba2f144ff884117ee20fc3bb828d08de0fac41c88cd121a221c29289dd03121624473896b04f22d5c4878b1f170e02cc0d885850fa9162613a89990dde2d2c32186450bfe18042c447d58662424437e875508491ede28a89d11efa273a3d0ca0f13e211bc504479f90c202423b3c14502e502864a7893f059a02820a6c14d0f6d1d5632290208e9b17e473e470b937a26fc4e285ef15b10e8e2f588aa800f001c1d146bb83b22222349cb770cb32ef470d45998cc619bc372458f88f2163c4b385991b0a03ac1768bf9114516662c7896708f203f45fc893e8b1f11e41758cd51b0a1bb46738bef0aee15c42c78e871296253c4ac8b05128d163e23c8a25107e2e345fc8efb13e115c64ca8bf9128511e635688db0cb216643128bb10d2615c438586ad0c4a2ec435d8c7b0d2615c42c785ef121a233456d83630e9a057c23c474d8d5a18945d886930ae219642cc88db0b7a22fa385c5bd1d0a323a35dc6ad0c4a2ec432c85990fc2236a349c59b09a61672133c39304ce1a4a352c5b1049e16b2346c2e71b4919662cd84cf0b3918962cd84d10b390ce628d83388b1f1a7431282eb0b1d189635689e7191e07643568bb113ce27a432c862505d60bb4404881a8cb31ab45d886250fea1e044f38ce701d6236c175888d05da40d423c863719b2389c3768a2e8c4b1ab45d8858f91b6279c67386ad0d4e3614376859918f633642c7859d8b3a27622d2c5f70bde15822cec5ef13b9166e4df85ef137516664cc85ef1329163e58289ba8aef031c6da8dba88f311e44a64571926a17bc49841738ae205cc00945719f8e05cc00a45578aae215a2adc58f1b9d1526579852f835e0c1a296c2e9057629ec0bc8e9e89cb05e4072448d948e1a645cd4027804e32da09bc5bb15d5009e7bc813701f6009a15bce5715d504de01382b7091a04dc43483c70b7638e43e7448d93020adc4c2895b128212344c584c38c821392246c95b12820b1c5e982b7130a26040ec80271a6a25ec24686e9131225f47e682750a1e2a2c5798b57107e21140d780af0f061c441838b7f16660e4c5f780d11bf51236013897919fa42d44ba42b7804e16dc5d3895b056e2504166897d16ba262c013898103b2123443482ed192d123615b813712810ade01a89891302256c0ec898b12b6219c47688ad16ba1202013c97d056e34d44bd897f004e00d437689890a1e123466a885512b6149c4a0448d856e1234013413781fa3c42013c985130225fc65b852f124a009c3538cd510aa0b0c296895b12823cfc66b81370eb631345658cac804f14bc4928985130225fc15b8d3512f632dc37480271312256c0a58b8b03b20b3441f8af7170600f46fc4169989a05a461c448d8fc23c4215bc97d056e256c4bc897f1302262c2a481d9091a2e3457184c30ae112364c582b712f237dc4ad42b792f2262c15b898112fa152401a898912fe413c2ad897b091a0ba43308af8891b26244be850f12fe23b445689411e7e3f347e78bf905ae2bcc41f88390c0609fc13e8777168a1db424682968ae326044ad81d913162d7463a82cd216d0ade15b897b0ab7128465b42b7931626044be8545130a19044bf886711da22b415b884d1096213c5c6877117ee34dc84f8275208e17f42f4868312f2122c2b886ab09e213cc20c87b900a20414384452f89a625e2296c9830c7225fc2f487a107820ba44ad44e585ae09e41b1879e867715ec53b42b78a8a039a09bc98508de2622013c97f130a09d409b802712820adc4c48e4916ee306c408831b0fda2af455a8d1f035e2d344c342b79282261413a8867115a1ba44be89871a3e0b8c6f0882f1066073c0eb8bf70e22427c34185fd19960d5427282ba804f261413a897f0af60b5c72c84331c922624374897d130e16fc68f8829105e2b245fb870f0ff2165434182b703f6009c2d641379a6a25ec36582a5130a25fc2bd886711da22b432186450a5a261c68f883110661f94388852f063604dc1978331175e024c4c485e70cea1c9c364897d0a12151c8284137930a190c322852d12fe15ec4a088ad11da261415286cb130e347c41987110a5e0c6c41887e510522a84171863704ea34d44bd886712fa1bdc0a5855b16d6179c2fd85fd0cea1b2419d8509026e376c6ee85788ab722b447682a50d96347c41987110a5e0c6c0d7829d09cb0b9c272452f85c609d470a839302ba2c22296c639130618dc69a897b12fe1ba44be8989029620fc23787ed12822ad417481af169a354c15042cb8596071420641bd8bfa0cb40de8aec89fb) (ReplayFast.packedGroup 6 0x16ec01b818b1f160fa447380e116e6213c4298bf70e22050c0ad804112be25141b182c704ea0952020c0e10a16273c020894882b703844ee82af134d050e2dd80370032062c4738c99010a2dcc429871110961dc442687830eee03847c583e902b6050c4ee82af8082252a0c5d0330c2620f42d088c70bc5056e47380e10032326401b808516e6213442588530eee1e0c5c687710e22062c0a1c95f11ea26b443788b5128a268c4d28363058e09e47138dfd04ea13c458f81d51bb601c205bc045004d02164f284dd010a02dc0ad8131136a050c2588d22828702dc26e80850b76056c0a185a30b420efc1e281311151050e04280b70286056a098c5bb012a184c57540b789ba02142dd80b712b2342c1e388691b7e38e4310840917ae125c70240b7806a283c04284dd07d202dc6ce893d0cfe09e415740b7806a283c066897304f202da066c869078e33f42dd88cf08121a2c09b408589ba27c406689591a161df401a85bd141e021474280430b7a256401a8a0f06620b5c0dd8da3075a2d1441f81310d69021619889f113f615ec0dd8973121e2a3c3bc83ad0e1e1fe40428c6d007a0f54202477d9a1627c44fd857b019a25640ad87a109421df43f887fd1752179c3ea80270c7e25cc5cd86371bae103231fc3430d92046c1a2840d042a28fc43f863e868714cc60683430fad1f5606680448efb27c4066895913f6342c26e815b0f42282425082d703761d843be8dc710f2073c0ec802712e631bc3ea8533181a1b043ebc20d16f51f563ea831b1da20a5c1e18ecc8fab1b2430d81cd20e210323e6c7d5029503360668973059a27ec0ec89f10af613743e687d700f2222401347d785da1982066c4dd05d219844e382e909ba27943538d0b1bde03323eacb2b107d1966251840d042a19e443f86588fa305d40094769881a085451f86348cf3177c2f1847d0851196641a83da8c7f321433845898aa2240a2a4c5f918c914be32c868287b70c441ba837300190abe2dd8ba7055e12c44ac42af8b762e9c4f28035058a0cc41578607144e0f1c0d78bfb15e50abe19889e5006a280c05b8bfb0d6a20fc6758732816f02dc098c4a1191502de19882c50a910106052815b0082264447383da808312b479282af02b6162c35680b30a1615145b9884d1096213c4298777171a1dc45fb871109e613c405b881b1e66104420a858320862ddc13e88e910c609d416b85ed0262010205bc883121223244b48e4704f20b1c05b827503aa2cb46d78c9d00e10abe4c988e7055e276a1edc96304f20b1c71881288317131c804415b82b6280c5048a0f031621045fb89e50a5e0f6c4d0452f8a5e25645018a09031620fc3f68b69012a27c2297c18b10822fdc5018a09016614bc4f885e90b1114be0c5884117ee2824059852f13421cdc4f2458996ee2822297c5bb031620fc5c68a03141227ec7998aff12e5056e3b4815a83df010c15b418b94121da40ad8a0f140617ac0f7818b13c907be3b4815b012a1da44da8a0902b6283c4f289f1029612844eb418b8fa2271a0adc9b50f9a27ec4f289c702b6280c05983e91412160c13a818b13e219fc2978a5a831717a421983c112b225cc6f78ad281673e2c0d68d6701661f540f788f6816718fc0d686391f16359c51c8d350cf207bc3eb8dd303160cc45938935107e1ddc05986a905d616244b5846f121614bc3f540b3835a34d43eb80b31ba51f5e0d6863903de1f5c45f89348faf06b431c8b23147118fe0d68a390c7e1ede59f89328c7f18fc0f788bf1ba518fe0d689f30bd618fc7c58d67147234d433c863706622c9c23783b305ae20fc4208839108a1fac1aa877717ee1db43888e77031206143db88e716aa1f5a3dbc8c91212220c69a89cd12d209e458f86e700e214fc2784679947231fc2878639139912de5938b0d18fd062e4a88b2705b2210c42287e50e2218dc198818b18960e4c1aa86790dce14fc2bc433b965e053a138c5831cb509161388601169507be7c581ef0c6e1edc374853d094e2f2c2218565067627d44f989691e8601e46e98279096e0914683880a896f01e46e989f313ea18a468387ea86771edc31b81ef0dd22f2c29e85650886129c1aa8f4300f2374c0d6863912d609e41628a4703de18dc3db84a708861ba45e5853d0aca3d0c03c8dd306aa06b431c896b058a26fc4868887119a28e4322845d0f061e6c2678999101612dc19d47d78fae266a418ccb112d5110e3db81ef0dd2335422142458fae28e465a84db0489110e221880b1fae1f5c51c8b291ebd202e2dd87eb93ce27a431c89ea888707bc31b84a706ee009c374835515a6374c16e827b088627f40dd8275063a246a221cb9108851f6e17685768b1309d4593833105ae21044228bf70e220e4c0c481850b111c2609a876283df07bc38487d70fb618e45fa8a388fb71f5c7af8a388faf265c31c89988e1307bc326c14f1336138c4ef41ef8b76339c3ea84cb0fae27ac07089fd13ea010c327864d1a6a27440f7896d03b2277c287814f122223441f486b1031620fc42187ed171a1f942c884d315c60eb41ea839707c610043d784870e12151c2bc41ef8fae277c3ea8d3513a2143c2dd89fd029e27ac26586b117f2062c170883f108a254c3f6873f0e220ba473481af05420a74057831b10920e340f783551d0203c23ebc5bb0996))) (q (q (ReplayFast.packedGroup 6 0x23ba282c02f0a091c9e01780471b65061e0178047030d0746023802f03a11c8e0178cca81bf011c06f44a5808e12922b4c047005e15a2015c02f008e00aa390c02f008e29c238fc02f008e414a38ec02f008e334238dc02f1b951c1e017804719711c16017804710e90fce01783f28e07011c017885c883700bc20d4701808e00bc6b84513805e011c28946ff808e2eea37ec02f15651be60178704800b00bc00246ef805e1c0a324c02f0df91896023802f19f5172e01787008b4b00bc37c458d805e011c50f4577805e011c3954561808e00bc3934507805e011c390406f805e011c03744e7808e1c1a272c0470e450146023805089c3011c38f44dd808e1bfa236c0470e3511565c78be4883f1fd480443f792c23b5c4af437f808e00bc4398947138a1a6c4b0434d8a120b8c0e286fb0bce0c9c23c428b805e0a2a193c1a9064e125a182c9ed1cd227fa16dce450896125a154cb4f1cd104c615f84e50575047653d824306fe039208ccfa9130d045e2f2847b104103c64d28541134d00ce3128c32805f232401788b8806328fc10a908c805f34d445e8031005e00cc07888d5022e236408c84c50f8e1f2c3b887f915c616c42d988c50b0618dc4668021118217742878c2e82331504460411781e2235408b86a3006a234469a88bd005e00cc37488dd19320aa43ca4117918200cc0188117118a2b8c3fd874901e2235401784c50a82029445e411781e223542dd88c1099e22c2078c4d11181028e1418506811b0ba405180088117268c28589b881131dec4d2408788aa252a034c215041a047408b841f00c5019e03e807f07b61e8a032c9d1006a274a016c5f913b10076023801d005a1c72025c11900c5011e4808047069a2452023c047120101265f787da808f011c16d88f0808f021c48c80f1123a1ba469a8e6b120200d4488808b011202340988637016614f429f804711ea142c3f185e714b2295c2ee4047810e2464078891d026218dc2538355006a02cc374808b00d2019c032804b008e012467e8c6f02d23134353856111da239418d82c304f629ba098c087123203c448e86e900ca019c0248069008e012c3b18035122219244088af7171a33f42b0857b173623a466a88e115a60b8463440f192020194033804900d2011c0258763010e246401a89110d961904324880d151a03c44828255094204c423688fc81e30194033804900d2011c0258763010e246401a89110c8219244068a8d10222e3457b858b0af62b845cd81cf11d203c447282d718d103c63bf8242810f021c47c80f112222404735808b0112023428785410fc6179c2fc8905026e131c47a40f1860a23c2043c3f711ca021c16182e111c236144788bef0aee1372043c3f711ca021c82e904b06360c8c1aa88ed01e223a41b1891d0dda1b943718c51147903c65a68243034e0794040825b07b5021e1fb879b15ee1cfc472806500ce0124034804700961d8c0458087011222140fc81af039e076447482e914f60a8406880af01e223846c280c711e2137647a84c911f10fde14682d7066241743cd8af718d20fdc486833105ae41743cd8af7144e06bc44243f786620b5c82e879915421e6c3d8877715ee1ab40328067009201a4023804b0ec6021c04684dd0bce169459384e111e222140d78bd7075a0fdc1ee88f889c314242db8e030fa9137619882d710ca41721a6c4d111f10c9e22585e2860b240416dc4cf11f1089e02d885a82fb05f428d85190e4505f635a86b1066a180c39141578af626ea08ac8d5111e288203acde30b4d016e02d8d3515420ca435a88d300ea272400f8c950d5a087c16f8a4b078e138203acd35003e2a8419486b5192a016c46986ad043e0b7c1948aa1151621ec46086b50a3612b403a84450f421dbc565827b14ea0a4411387230e3e1dac39c878b0336292c1e38993022a139c37741158ede34542e58cd10609016e69a801f15420ca403a86b5192a2b2c194827b05b616343c5401f80b6007c550807508f234d43b785e700da04542fc89d91a36272a036c6ed159a1974371835502fa40940fe85e108f6199202dcd3500da2a8419486ad09b9007e5508d3500b616dc00f811593be346c4e8401f803e2a84194806d010a1ad428486ad1a6a087c2518075088a179c17b828d069a1e843b78acb04f6310419b8c7f081a06dc0c9811505860bac5428291064e292c057872307921dac33c820703fa06ac105810305fe018c1aa81571c0e0b0208ac40d1a6a045443f867914ba0f2415d81a70b4d04560fe81ab17da0bfa02dcacb1542016a00fcacb1542007c02dc6a9058601d453a85e7035e168a00fc7a10ede2b2c550832904f616dc69a80750d6a179c222805b18820cdc5ea86b518fe1ab410f850909460bdc00f80af027a12fc3918707079210343b587470cf2064c10381fd01360bfc6638163151604523eac019043d1e865508e6b1a3624023bec08519e511ae0428a0c87c70f8c233846b09e116062c08287170d1a2e83d86c28cff1c7c38c8cc089bb322c35a8a0e892f005c33c42af8d9e0abc368442ba08e195c1b28ac282cf059c4ea43c584aa37121dfc9af187e26b2011ca0712ae008c50042c78b7600840ad42af885638c212ac0410129056e2d185a1107a0f141df8678828721344278b8d17ee35bc2f6871c8083307400c8c99010a) (ReplayFast.packedGroup 6 0x2754374801f139602240b48c6f189a2524013831b03760b5c083827b123624b41ab8cd512c5022603689d104ea01944e4816713aa1ba404486c70a6e054c164894900f2050414f802712c60bb41ab892d105a1e6c3c18a808593059c4ea80650dd202243638537029204ac36285e7134a01b44e88275003e272c43b81bb05ae023418e832d004e2b7c4b182f30fda2bdc3bb8b51076a0b2433f42f382ce275403286e901121b1c29b8149003e272c03689d1139209d436285e703760b5c046831d004e2b7c4b1832d025621dc3cd8811165a2ddc5ce86fd0c8a2732046cba30f3620441794089863601b44e8827500ca059c4ea86e9003e2734044894900f22154013883712c612ac0464089803e272c032816713aa1ba44e6857b063601b44e881bb0866258c66a808888670b5c13a827914b6246c1aa88048713258c79989cc82cf27241c4801f139601b44e8846f1292059c35684830fb6031c1768bef0d520ff46d382a1097e38ec53543cf89fe1aca0b3c06d13a2007c4e585f91392273c059816712922ddc40784332079059e03680b313a2007c2a489ca80db007c4e5803513aa059c4a4845102ce252416b801f139606ec01a89d500ca1bb432e86e300da009c1bb896304f2243c3b989cd14620f3a036c2d7113e2fe43b985e70f1201b20b3c1670b7a264403286ed136e135c42a892c82cf2e9c032c0651391057e2fc827510e104a618d833f166e306a069c29f053a38ec18b80671c9a0514009801501790196042869d025201944ea81671292034c0af44519c6e2fe20afc01f139621dc4b18e3102bd034e34e812900ca34ec33082eb01a5059e34e812900ca059c17486611a75059e34e812900ca059c330843385da034e069892c82cf328c4d2888901fa24b2094c085003e272c0b38ca3134a04a44b1846108a2007c4e58079129219cc04289cd0c8210cc5ac85e70c7e273a230c2e105ae24b44a48cd51bde0122228c08517e6009c13a801f139621dc4e6864108562f9c427885317ee1c445bb86830bfa1c8a094c085054a0b340944409865e1bf21e8cb9d1afa34c20f7c7190aed059e0b389cc803f22340f780850dda007c4a48451132216ec258804307a20f1c3e744058c9616842048405162e18c2202c5a10812101430a8d5a87a311444c889c9003e252425883d1125911464e4801f1292114442b84e281f7103401088c2803f26dc4e48461111a07bc04286e913aa0cc400f896301f620fc3bb890b035e27241838d6481f722340f780850dd2275419889c90d6a289410f85e7026e3592069c4d3136d007e4db8cc3134a007c1e38d051321007e66189a5003e24b444580fb1321007e4e6828d111a07bc04286ed13a2272437489d511ce26447be89cf036e00842cc85a7004e2a0c00f85df101e034a0f7c9cd11221d544e885b7090607bc4ea88571d0a130c4a4489187122722228c451136d1d560f7888d0d9619cc379417d8b76217a094c9cd0c82258c71881d9025205f43684483890624b22ccc0210cb1130e43b89631c62076424044838eaa26da0f7c1ef00f22fcc4e489b715ba214c38880270d3a01943d4892d0962264430c869d1ac601920f7c9cd0d9626dc4a489c9006a1a7403284c3099e258c4c8825511ce07ba1e8c4df1349095e1e885990dc108961bb86e30906095c112817b02ee07d2271c4e31259221e69c8acd110d223667e89911a562722445c4d7136d22262718990820f0c744798106910f368437083830dc9221636186c502aa302c1a58a590462128c33c40079426001a43ac08100fa1592433cf131e0121964968541125d0e0e1c1866704dd21861748a1c8d1f1a3c554407780ee18ec74f485f878e368a067c0cf1931217671d85e4879f07645238dd106aa0f3c042485b842a103208fc94f12a2374c08f8fc090b309bc36d86dd0909215e17687d68f5f1ebc20c48058c6e19042538084870731ac1c1460989ca201430445258a4a3cca423c9910a82264a405cdef10a903e61e388690b76368c07c84be8ff7103c37480350f6236345e547f7998a25b2038c35900e11fae3208692846708cc20647e383b20df229dc0610a751f5e0638a1d08191f564dd8a7d137d116622c89c08f9724bc4dc896501ae36e23d8c565001a3c2c37241c3897e30340e1840c8c4714c431183c31db11ebe3c7858c8f5b2cbc49b40f981f2010a1bece9117263742137c37d04dd0a6614c840c8f473b8c2d345a98b7216a23d0c4790d6119be5058b3913d9009615f82bd039e00922fbc6690cce19ba0dac7af0f5a42240da8051021219222fac5f70bea11b23bfc9e11386150469a89d28ef7282c64a8df512a91d5626989c888c3131c4d242b1878a3ce20e8cc1d010a3264230884d0e663ce4070808504aa0284158857b03a10dbe6dc84c706c60dba2b3c56713791bbe1ce86ef0e8d1d261978b8882af055c4de45a58b4a11b239fc9eb006a27ba228c4c913490b4e2b0846c83a3220c22881d113550ac64f384c3129905f642686990fed028e06b82d3056100be01780a2808f011c0be4115808e045233fc0470cfd050e01780470285037602380dc8e7300bc023875480e3011c017807082bf011c017815e890300bc02384808d3700bc023869a8127011c049413b808e04ea1ecc02f008e0f62005c047005e002a395c047005e)) (q (ReplayFast.packedGroup 6 0x17e400f82f30d6221045fb8b770c6e1b9c1aa827508c6211438888390f1217142a9815f01e2013419a8ddb071e0b340968a150fbe009c18183010496068c3b2858c82bf015c0528c990dda0b7c47f85f905e61ac44208bf7173a1fb421d8e1704ad03c6052801f0aa6150402b8c990dda0b7c47f85f905e61ac44208bf7173a09d42318b770fda38bc0af80f1099212443dd87bd0ac213741258333037208aa0afc0a5003e150464c853f00ae1bb416f88ff0bf20bcc358884117ee2ddc31b86e706aa2e7413a846308de021c3f68e2f0f0612b417280b502be0fa41708bef0fb62192179c0a5003e015c64c86ed05be23fc23780870bf21fb471787830d5a14fc2848813123e146428d82f30c6e1b9c1aa82e502be0b0c1708865018e1aa43ed85c1064f0ff425f42e5814a007c2a7855319320c6c19982a308da28542b08da7049e0b92179c0a5003e1ab448f854f0aa6146c28c881300ae326437682df08de021c13a8c2106360ccc151846d142a15846d381d506be0b96051886481af015c0528c990dda0b7c00f80b3045a17ac06b88ff16ee15f44078aa110023a2c35842df88b2277a06bc22d00ae029464c86ed01661e0c00f86ad0bd60b7c409891f0a1e13ac28c851b01ae319404340d7814a21ec42b886505c2029400f854f0aa608b42f5827500ae326437680b316ee306c4078333054620042368a150ba2158406b86991ab90b7e11685eb17ba21045fb8e2d04ad0b260a38172855326e43e689c085470c6c1918141004e0ddc56f87671551095e4ed82271379015e02b86a2845b27744df82278a82033e69a801e80af0a8c06786ad0a7e34d400f8541044e009c11685bd0b6e2b344de898f17de26ec2cd870b00ae268c3ed8de4845b033c1138d35003e143c2a0853f08b2009c36586ad045a221c22183a3137d089e69a801f0a8214fc4de86e50dc234e41bd863712c21ec4331866708b226fc2f583d3131e16ec1e089ba819f14fc067822704ae0a8a113c2270547029464c422793be14fc37286e11a720dec31b87b10cce2774105c5eb02cf277c2138f46819f14fc06780270646276c0b389db0a7e160c4ee8acd110e082c4ef416782ce277c191853f14762774443820b999228520b3cd35064626e429f8acd0b7a16dc4ee899311fe0f7424c8b531446135c2c78864820f264c61289da817f08bc606406d8d3a135450888bb020e13440b388b705be01b44ec83c7017e070c34f882915960f1c05780c5154a12e42d3862b0d9102fe34e8a1109aa041c268806d13b20f1c05f89df02ce22dc16f88bb19c2089c34f897d10522a84565820b054609e44b280c5015e0f1c2508a250bce169c0d7883d052e0c6c5bd42a3878e082c06280af0d3e20a45658293035e169c30b89db14322772105c69f10522a8425f85090942103437d8bdd0bce277419385a680db041c268869d02ce22dc16f869f105201b4652878a80db1a74508810709a202fc4ef81670b1622dc16f8b0b194e06ec34c85930bf2338482f8595075a128413c896510f60d0c03684be817f1a7450884a30d3a284402c80bf024e33842f3850902ce22dc16f86fa824f14cc56340bf80b2142434e8167020e134450880bf20be049c0a9c53301ea1032093c69d02ce22dc16f8ce106622f1207ac531181a14ac7688127103d02fe34e8167116e041c26884d5142202fc4ee82df17d62aac4ec40bf80b21a7450880f5017e103207ac0590d3a059c45b810709a2284426a8ce1081a0b7c5f589d903762a6c147889f063625f431a8c271c8a052428087d0817f14c4606852b0416125a02cc69d117628440a980bf0d3a22ec50880c5015e059c45b810709a2135402c896504f2022464689d881130b7c04440598d3a059c45b82df020e134445d8a1113b61a7c41480c5015e016482f897d103635a419489dd063641d4670405989aa1a7450880591a6a059c45b82df11761a7c4148acb154202bc1bb8ec901ea338461a831b052e1acc35a81bb0bce2fac46940598d3a059c45b82df020e134426a88bb13b61a7c4138a8d105e1fe450880c519e601144be805906aa03d40e78b4913ba313c64183bd17d618dc2608dcc80b3016436889dd0c6e320a0a9c69d020e134450884d5097e0f1c4ec8ca50d3a059c45b810709a2284426a84bf078e27640dd83ad05be054a0b3c69d142222ec063810709a2059c3d3868d1ed21f5c440831b035e12844ec82a3097e14240298233064e33842ce82a913b90a8e08384d10d3a284426a88bb02ce12843d387d713b2128c0638f691c7606bc346831b075a0f0c6cf8ce105ca2dba0b3c69d142222ec06384d5020e13441718167094212fc20684a3075a0f1c1e189d9059233846cf86c90546179c0d7869f14a2165a164c9d905c61a7c4148ac9059206bc71d859705cb179c33c859c8593209c51888290ede25941518f5506362ff4663897d039e0a0417241678d3a22ec50880c7094208cc2068ce10a120b8c5e2831b069a0a8a0a9cb0b0b29041e34e80ed142102260dd8a9280db347c417870f10522b2c56482e30d3a22ec07584d507d2284405780c7116e06ec0de8293052e1a64197867f0bf62eba032c0050f55007e0b389d50112273c03689d1003e272c03280b3194225242f482750cfa20445c686e915a60e22044c06d13a209d403289c902ce) (q (ReplayFast.packedGroup 6 0x16ec2de806f099627e44f78a0700ae11d2037cff51a6a007c4e2806f1a96015c4b882cd0b7a281c13a89f903b216ec4f7857b13c6224c04c81510c8619140c385b107be04dc3cd879715ee371c41281af03661c5438b82a10c92158405780d9050a043439241379a9627e42de8a0713c616ec4f7805712e202640af813700de2f441aa8c931102031c65f4187859a1ff43b08711104a2cb40f74151859a09d42bd8b9b0ffa2e343b08711102220945e88b2d02a1057e4e28d4b0b7a281c13a805712e227e42dd89ef0af6278c31b86690cce2e6c00687fd171a05643b08711102220945e881518d061c541af848b0ac104de4b882cd03b2009c7f68a34813325c41668a0704ea27e40ec89ef0af6278c44989571f1e09e452d8dc703a6190c3ad87590e1e3bcc5648acb14e628c43ce8ba912160a4c2d88b7f165a17ec197839701321292037cd4b00ae25c416685bd13f207642dd89ef0af6281c7fa82ed12ae3e3c13c8c871b8d015e6a589f90b7627bc2bd85bd140e09d402b86a1026e280405984cb00de38b4408880f101a205c3f68b8d10021c4451b87e7039e090c4578b870b260d5401382f903d904de6a589f900ae1a842dd89ef0b7a06dc06b8957026e00440134137836e34d41bb88af03ca12ac61a881d0cb2051c05c40d79a6a035c5a682a1010e05441bb88af155207940b9881c81af38ec05182430db617942ef844d0bb1028e0d381e4810f34d45a682a102a20fe484683511c7a199c1188be30bc501be059823a80af33547fa404d8d5a14fc02b80a51932007c37682df04ea0134408883f01ae204c48f850f0a32146c2a9854f10f604dc47f846f0bf22ddc60780870d6618dc1f48333054611b450a80fd11be1b9c2b081d510ca0d540518ac500dd04de09b80a5003e035c287887b0d5a247c2a785531026146c28c804d107e1e6c02b8c990dda0b7c13a808706620b5c25b8337144a0e2c23685e70ac20d7c1ac8a150cb2009a09bc0a5003e035c287887b0d5a247c2a785531026146c28c804d107e015c64c86ed05be09d442b804310ca0b8409b86b306660a8c2368a150ac207541af80a30f0a1c3c03785bb078e101209bc0a50d5a035c48f881310ae2194170801f0a1e21ec2a785530a361464026879b00ae326437682df04ea17ac30086af045a11b41c5856106aa0d7c1ac8a15004e216c34740d7809a20fc408879b00ae029464c86ed05be09d400f8b27010e035c11385470a8621cc35886b50c0217fc19a82a308da137450a82570ac20b3439c8ce904d9035e05289b901ae211c00f805719321bb416f804d107e2c9c04388970a9e154c43d879b0d621ad430083350546139c2368a150ea21584166826d09ae063206bc0a500ae326437682df009a20fc09b8b27010e12c406b4137963a23fa06bc04d107e16ec35885e715d63072037cd3f108d013602b80a519321bb416f801f0a7e1e0c078815f0a82154c43d825700de1ce431b86e706aa035c1d98087009a0c8c19983350546009c26e8a151af210c4051831f10c9013602b80a519321bb416f801f0a7e01bc31b86e706aa035c1d9808701e2057c2a7855304ae19142b0874f0e72150443d804d026e013c54e8799030e081a09bc04d04ea137409b85ff1a2d013613a804d0c02345c09b40d7814a326406b80f10a7e008403786370bbe07f43738355003e057c2a7855300ae1bb416f82570c8a15843a787390a8221ec13a881309da146428d84dd066604dc3cc876f0606216c013413787160e3c170818c80df057c0528c9901ae03c412b8021003e150443d854f0aa62e3402b86ed05be09d403788130a32146c09b884707ba16cc0eb856108da0ccc28f406f80de057c07880a5037e0b84103c8650962215c79c41bf80de02940af80d701e232645c6878300ae1bb416f8275037e081c151822b1429081e36f838a837f007c2a0887b0a9e154c64c853f06aa2ae43738257004219a40df800d142a090c31d81a70956218425d85a680df029400f815f0a8221ec2a7855301ae17145c6878300ae326437682df04ea1b2c043833105ae0ecc5938841107221145fb87890e22095c5bb83930d5618042ff8729037e01bc0eb84c10b6501be2bb85610a0e01bc2e5846d0f261dac13f812d040e0dc20dfcb9b06be068e20d857682bf015c0528c990dda0b7c13a86ad1372247c0af86370346021c19882d7164e21044228bf70e221a0c2b783928347068c02b80a519321bb416f815f137a18dc00f89b90a86151c356891f01e2162c5c68af704ea0a34125833305460e1c50a81d918560d7c0f981bf0ea61632125c2750dbe212449584b1131e1cdc60b86b48347035c0528c9902be19a4333800d00ae1bb416f89bd0db618dc356891f13722e343c183b31e32021c50a8c09054624ac36f8d0e82bf057c0d1422b891a095a0d1c057014a326437682df0d5a247c29f86e706aa26e413a86df0ada0e3a0afc057014a326437682df003e1ab448f80d70a7e1b9c1aa83b3010e26e4078827506360c8c1518027142a3a9c1bd82cd001a15b41c88799154230cc2f385df0bba216c20e831f183903c60528c9900ae1bb416f82750a7e23fc23785f9010e0bcc3588841108a2fdc3888b77173a18dc373835501e226e42b7838f07220a8c1668a1481e3029464c80d70a7e015c37682df11fe) (ReplayFast.packedGroup 6 0xa9464d882915962c7c4198711105e2fdc55082d70a1209d44f98b0d13f208b43418b9d04d618f42228d35139a39bc4ed851106c21d8a116c28d13ea0a9464d88330e220b5c13a8883044a276a115c9e713ee09e414689f5054a326c4148acb163e20cc388877105ae220c1138e151cee21b4601835f06c204d427384dd0ec61d1c22f805707e634d427c89cc844f0c6c1988b4713f102d6441827505ae276c112879d17ee1e6c3bb8509037602d4485890f16ee035618d8b3d13f102d633a8465037610f413c82d704ea220c3f68af70eee1e0c5d185931a6207ec4158293163e04fc2bf855b07ea37b405a86fd0cfe035438042258aea0e4c09f8504826f0b5c0dd81d506be371c5628e26807f276c01f89ab001e27e455d90da807f2d0401f8857129e27d44ed8abb0dd218a45098cd5130202cc4b4831d180233c201fc9db0a06276c69a89cd13f2143c42b894f164e2114388833113ea16ec4738137007d082e4f3800f13561a9c2c782ed0a4e253a103caa5018a070a0f7cb2710721db43698367066202643a184f300ae081a022c28d05ba021435683310942103400f8045004e07bc36986cf0aae0ef41aa87dd0a1e2c9c41c876d09e237ac279846902060264786874306a6015c09582079bea07fe13f811283df0a343568045004e128400f8085109a212c3c18b8d15422c9c5128509123e143c2f389db0f96196463f84790fba160c07c8fbc83db29e449141e7842a309c41a849683a7060c1b38b60838f0cc441f884d164e1acc0e3851b0be9071e2ab8d550ac106fe4a3846f137506660f381e904c2098c649415781662f043d0412d838a28742d380af1d1103663e88316809f117c2348cf6805f2b3c435400f9a12003c01784b11a1900be6868d35009e04b400f802f01c2131c4b089bd10e626ec0ab80d8809f013c3f08d08831b1bb411f86970cc905362dd80e102be02cc0a68f8118c9053613c8b27066221045798bf7035e39d42d140d98a3a052c26d85f90f9a20fc4208aa11cb62c840cc8b8d17ee090414283b1076e0014324841701b21ee42c686390a8e1064317400f829a04b4017851d098e25844a38157001d05360a68947025a258413c89bd005e1474593883f09b61ccc4c7858302be26fa0a6c4c7005d04b6096804f029a013469a801f005e147418d818d036a3f3457a8adf020613cc3b681ad1072052a0dacd35054504b6096818d805e136c26f84c702c724ac473898e825b00bc0a683eb030e34d400f804d005e14740a6889910721db42798b87013e04b4278883f0fda0a9426389bd10e626ec15485f91c2e41040dc81b307321c74145412d809e34d400f804d005e053414681ad030e2f340138377025a058a0c3c4c702ad058e28e889910721db427984f1107e2e343f682bb039e136c2638157137a21cc4dd8ae320821f341cd81b507c504b6175812c829b013c37684ad1e8104b616e8d35003e00bc28e812d107e211438883eb1aa20cc444a8b7c825b30cc35a8b2718be2bd2069c6ed0299013e02786ad095a034c17486611e7104a636986cf06aa18dc6698c930c16181c2ef8a17015a084c05581f481a700bc069804f0252136c26f894304ba2482094c02f0a3a02146c5801f0a8a39e401385450a3a1ab45938331107e20e448187c3151a1db436984070aae13c42798deb06aa11a408188350ac216346ca87a50e861e3c0318057025612d408984db073210d413f83bb19221062069c6ad095a0ac202bc09b025e044a027c04f005e136c859404f805e021428e84ad0032007c2a28e79030e00bc0948673010a12b400c801f0a8a0fa428e802701a620fc41c8843151a1db43f286cf0da6101c57e84f109e6391c23481630af616343998743013e044c027812d00ae15e2069c187005e02142568019003e1ab428e889906363434263837f05da034a0c3c02f095a307404286ad0a3a12c4263837e82a32c9c49f4129895a1ab41e2402f8252252c5c0802f02a2277c4ed815f1efa27720afcd35058d056e4ef89dd0166082a094c02f170212c40ff402f82a2277c25686ad13b217e400c89db19de204c0ad802f12ca0ba415182750d62308441f863714721fb455a81af169a021c19f812900622ed4457402f895a00644ec89db102600ba0adc9d902b6276a017c15113be15ec2fc8b8107d221ec3588b211cb620fc42083b1076e00bc5c68bf70f7e105c2488b9c82b705444ef85f91296364c27d894a82a305444f287e117010546256801910262e042de887b1a1a3a146c2896505da1a6c4a5414d844a34e2011c023197d02662ab84070b1901ce29690c680af1cc402b406f8e36165202bc5612089008e7fa802300ae33543798057138a3a142de866a80af01bc02b8023141e01cc07e85bd200d01ce4b889f903b2008c507805713de255c0a680730b7a0fb44cf406f92e21aa4176895704f20b0c0118a0f13c601bc25089d480af271402b866a80df1f8c4fc405780ae239c7fa405793f2008c50789711fea12c443489570586076413c89e306fa02944ea40239a6a352c04c805700de1bb47fa84b10046071c0ad41379a6a03e407d853b1d622baa011c137004627e204ccd4b0fc2015c09b815112761aa4176809882a32a9c4f1413780ae278c4e28e851fe503663fa880f15ca30ac20b864906d901be35180579a96))))) (q (q (q (ReplayFast.packedGroup 6 0xd541a28c11062605243644153814a339c3c5827900ea1a7413d81eb015211ac64c8035074221345c6827d04ea054c1c580cb06ca067c5738f2883db06141b3838c82a71a74054846b19ce00d405980a504ea0e2c1aa8365024e067c2da82c08197339c05280a9193200d434e846b0742212c400884f17ee054c03c840d01b23b4418d88530e2202cc0fe81ab06120aec16182eb16fa032c23b84bf14c60f0c0f640d9806a02cc05286c90bce03640fe85d316ee27f206cc0d9062102a601a86e9015107b601a864c8197032c20641eb804e261a0f0c415082216920efc32f052106f626e8e62833f093437f419585ce367c0cf8a2c80df1974375806f0dc503d629980f482bb051c009415187b216b209fc4890c8619ea09ece4107920a6209bc2e70fad04d61ed812f85920c62034c48104f207aa025c213041a01a4006841d1d42012a093c31106320d140b940fb84be098c403831105920b0206ac2c90621007e00f806d13a5033e69a89cc811b178c2ef8c6b08fa3442044c23f0ff5020e01a82b680eb25940f68075010624fa03ac075011a1a841fb80c70942215c4b1896701fa25a42de880b12da0a844b881af0f9a2592041c075011a1a841fb808910d216dc4b6896912ca033c37489730c8233144068a8d0105033e4b6895d12ca123c16b886312e20cc469a89630a1e2c9c420884517ee1c443fb8245173a0dac00e85ff03121372044c08d12ce033c4b8846f12da16f4044408d87ee023435440cf806a170403a8967037600d44b682750dd225cc4b282d707ee25a406780838106128400f40cf8af61904426884f0fda2bdc5c68bf70b2a07ec5738683075a00f4611407587ee2154351893f00ea25742de8cfd12da259c06a846f12e231bc06740d592da25ac0598ca0819f0fdc250807512ba25a467e896710aa24fc35185bd12da256c4188b5b0bce2212046c4a1011902d6026844e811b0bb449f80b512e202344b6846f12ce09d44b183310586259428786b5107e210457b8bf7019e0adc01e8307035e07ea067c96d04ea25746628b4b0166179c07d8916816b00d44b286a911ee0bb449f80cf12c225a44b689730c82133c4ae886301061a4c42685e7016a259c0dd84c70ad102d6575825480532c9c5748028811b00d44b889630d522e9c16182ed12e624fc4b28e1f0a1e054441f88390eee2a343b68029011a06ec4b3408d835e289c2274029866200a414b84f309e2240c097846903dd02264ae8075955e2592038c55500ea261c69a89d3063627842848533024e303410d8235046208dc0448eb513ee02d44ff8583011a0354640800d02b2255413d888f0f0e1ccc3a586251aee01c427840d58aaa27dc4aa827b1c3218dc06a899d152e270a06ac5a912aa27b454c85d48113303411885330aaa01d418d8089016b1974754408d955a2952044c9ff06aa14244fb858312aa261c13d8d3513a6223c399877f0c4901d61398ec880df0dec1bc800d0cc6183452a847b0bc20c24362405183be0d7c155401d8cee1ce41c5815d0725002e005803513f2276c287801f1f4640fa005c9e703760b5c44189f504ea01bc00e843d001627dc34f8829105e20cc5648acb0e1e1c440de8dc703f6022409f80510f5601d45d78d310d3215fc1fa855b077101d616b81bb087a1a7c4148acb10661c4456481bd105e1c3c6e3808908de179c19089f8801727d416b850913b615ac2ba807513f6002c2f385f90cea27e4364831b1cee2a8c3cb400b891e15d421e827503760b5c441808d027e0cb402887ab00161e6c408839116ee09441b386fc801706ec16b87ed0eee305469884b30015023673b8ba30f3501d64ed89f504ea06ec16b85091a6a273428789f90dd21b0c36385e70636023200ec9f504ea279c0dd82d70a12007403a877915962fdc38788290d062e7434f882b0bce17e422285fd13ee27e436186c91cde1ba418d89fb1cee191c1b381390ec501d600e806f13ea09d44f381bb05ae142403a868507a220441d687ed0b261a642ad82931d9a26aa03ac1bb05ae14242f385f9088a17f44fc807510222bdc6e386c9063602260b5808880eb09d40dd82d70a121a0c5ce85e7088a17f403a89f70d3e20bc3878dc710562db4044c8831cee0a5c0ca813503c21d5c27040758bce1b0c3648e6f0dd20c6c12889fb1cee0a5c32383670e1100764fa827513ce06ec16b85090f361e743cb8af70eee2af45fb8a8d1b8e07ec34f8683173a093c4fb85e70bf211142fe89f913b61b0c36486e9063627ec14b8647027a227400e406f93ce27d40dd8509016a01bc3cd879d0eee2fdc485890f01aa2e72037c9f500de279c05a89db04ea0b5c2848b2d00ea1de45fb8683173a179c2fc89f90d8639bc374836313f501d64fa806f13ce02d44ed827904ea06ec2848b1f1216243c18d813f13f21b2436385e70dd21a141e889fb101a11041b18137151a2bc43b1406f84f20a9416b828d0a1227d413a888313ee326c414882f10662b245658bf70e222c7c03a89e7037611bc044890b13f20c6c0378b3d173901be09e843d044a014423687d90a5213f4259806e80eb0a344fa89f7054a326c4198711105e2fdc4148acb0a12162c11682271c2a242c1b1835f06c206bc03a843d045501d669a85c504ea1a0c5ce86370e56179c22e80750bb908b613c828d13ea) (ReplayFast.packedGroup 6 0x28ac0428c431c8a0abc2058d75109500ee010840d094200ec010840d184e390425080a90016025422b84bf0536066483840958042103440e84a11c8a309c0a3801300fe378c054807d001612fc14d81e920e100ee40e8c27028e0252014c02119261032010c40d00760c3c25084a30fa2017c33c8175001600a4410811700f62b3404580208077128401d840d042a18d405c84971bae3ba443f8691106a00d433840cb8e6e250a05cc40d0c6a29042f3831b042a005c01d84a106aa02e406586910cce045c56680218042187a065c023009a1a5404240a9842a014c16d408b8dd231ba01dc4a1003e01e401184a306aa002c20686350636390419f87690c6e0994014807f06f60214368884d10962e3455087710076391409e840b0892111c02684f10a1e0f9c0838f5307fd00ee577802280530964704400b80521284005802900761ba463780a88077022c01d800b06ee14ec065815501b2090c55481731859032e1bb873d15be05240b98bb50581022e01d800b01a60ddc01480f50a76022c06580d915be0e9c0a4801281b305541a940cb80160ddc12180451551022e613821514d500ee005837703f6022c01d8101184e207410a8259028e3b3c55480958172079a045c029081a002c069837701160b0463c8c3503ea051c1d380128117002c0698377008a22bc17580e51d7a05ec3ef4045835604bc61a403b881a00a2005c029081a00ec0118079006a00a407a800b008a310c07c8095042a0bbc045862c812b008c01a80b31e1200d404283a1109a2e344298711109e2fdc32680cd012a33c406582eb0e6e0b5c13a81d705762664435868306aa17b439140cd93ba276c4dc85831f7d032e5bb85e70e6e09d4364892706362122022c00b005200ec01180f500f200d4042801f011a02cc0cf854500890236838811b0ffe0732022c00b0076008c042803501960114066808c808b213c5fb884b100200a407a80790d92011430d81cd20e103361a2830b02e60b02065c3bd07410236005803b004601e40468635023641c2046c03b004601e401a808501660e840cf884b109e214c4008bf70e22011418d8345011a0c641aa842118c20b5c3ae814e811b032c014404599ce00a407a80350d92304406c400b8076008c03c8035003e021401481cf0356310c0228099077a0234425884f0bce29043b88bf7184e18d415c82b5020613cc27c840b0bca18dc005802516ee1cfa005c00b129d02660118035010a02cc1d08f031dba2f0c427847317ee087204acedd10ce33c2022c03b0052008c2b181ab034e03d400b80351d96011407c8ed30a720f9435f862707b6127c2168484808b00a4010840d042a023201dc6ad010a00ec0228cef0de6335432a84d301e5011601d8029054a02542c784790d5a007c022884d10962e345508c330fba041c07782e90cc1011602686ad010a1b3c3ee804505d2198470687f2808b021436780451d0d02563568029012a196404a801f0bce03bc41c8a8d0052021402683bd0819025601482e9012a183c7208d98812b00a4206885b10fe405c09a8aa880771ab4014803b004219642068099038a289a01dc6ad007602543568085003e03342a283a10a1e1bcc66a8f63021103364ef89dd13b617ac3f589b88077007c01485b71d0a033407d87dd13ba276c2c18085125e264c43d8aff05ba252c198803b03a6071c3bb8b8d1d761ca40a840fb803e143c2db8e8515fe03ec084c84b15422c9c5b840fb8b6e2bfc042801f0a8a00a47428045025103be61986b30662252a058c94b17f2276204cc0290042216c206808d0935022e0588670805330741758099010a022c0118019005212ac00789a30b3e007c00480d101c640ac1d583a501de197c30886070bba26a40e585e70c1e2fe471e894481df008c00789ab010a26bc07782750f2a190412a884d0a5e263458783ef0989026600c808b0046003c01480d3135e0ddc25581b703ca307c121815f128a11bc4d440298116008c00780290132034c4d740998032003c4d389ad003e17ac61e884117ee38b44d5402985ee00640458023001e02142cf89ad10de007c10f83bf005225141748d85183d00a6593833105ae20e44818a8d0eda19440f784f309e200a404c8109082a06c4324408b806a01e404580b301f602a479c8255033d03ee0458035016601e407d81f10152268c01a804118b903ee04580fb006a02cc03c84db183a03ac26381630d0d03ee01a863281630dcc07d408b81163a1460e40ab98a614da045c0190956022c54380088117006425580350162170405583a9074a022c09382eb119e1a8474f84010d1601fc489408b803212ac05583750116335474f41278032049c15d821303c9022e00c801f0dd2021464c84ab01560e5401a80b10b820fa42e2807906aa0dd41b98f231d3e0034426884b109e214c01c845d0fda1dc45fb8acf21b219040c581bb09e613e421b851701160ab420c86930f66024a0ddc64108ba0d542e28103044a07f418481bb09e2142404586c90bce1a4a112c87f14820c5a0ddcb8d04ea1ca45bb843908321ee43c78005021a16340eb8252831725144d489a3037615a2058c079003212ac003818b0c261a8420182bf01560eac1d280b083f71ba434580a8833f277c4ec894b194227720a9cce70f161a7413d81eb006a09d416b838b02a6)) (q (ReplayFast.packedGroup 6 0xee01c80350046008400d858b08f200a45e3800b00ea0fa41ee8d35003e00ec01e87f5099e35e4571403d8b1611e45e38ac91542206c63b8ab70f420a141d7851b0e0500ee4ee8c05152a1fd201cc021016600a400d8bc70b16002c03a8039099601e40918279173100e601080b30016059c19d80290036002c1e080748053006c01089f3005202cc4fa85e913b6033c0ee8ca1101e253c54a8094806f0d8c53e4029804227cc00d8035004617bc005807513b600a4042802b9d2e0272014c035004626f400d858b004234d400f86ed175a143c105401b8d3a006c235802913ce029c01f40298d3a006c23580290fc24294014869d0036029c235402980521a7400d846b1a6a007c010800b016600ac0118037137e26e44e085eb152a107a01bc69d003611ac69a801f005200ac01180210016056c269814f099e00e413a800b00ea0b3434e801b08d634d400f80290056008c28780370042215c08f8f7d029a266201bc021001601d44f4847913b227ac54a87f51e6500ae010800b00ea01e420786e906aa18a40d689e9129a202401d40298d3a006c2358029005600dc654800f004601e40058021035a02cc03a8abb007900de015869d003611ac0148021001601d44d689af006e01e4207894506aa09e401dc2c50a4900de69a89a7004226b400f800b00ea015c011402b8d3a006c23580350046003c05389a8805326ac4f3800f005200fa00dc00b0d9600ac0118035014a01e400d803b0056008c03c8035001601d413c80a080370084015800b00ea0d8c01180351e4621345c680b32012002c03a802b004600dc1628363006a3c8c4278bf7014a06b43658c99003e0bdc34e808b0a12006c01080b313ce276c07c8cf080371a7417b800b00ea00840158023014a007c1b180351e46212c3658c99006e022c2848279109e2fdc059801b103627a407c8cf8806f01e401a800b0141006e03c8035001602842f38021014a007c005807506c600d479188530e22212c4268b8d0f0606b43658c9901660bdc34e81211bfa022c00d85090d920c6c1c681530ae603e4066402b801601d41b1809b109a214c3bb8783171a1c44054802b006e025c13c82c5150a01a204bc02108f2179c005807506c6253c4a38e9d17d60b3471a8a46806f026c4268783015200ac010847910ae03a401080a908f2026c42687830056215c01b800b013621345c68783015200ac010847909ee215c3db8b8d0016008427b86cb099e42b404b40379602264a015c02108f2003c005807510de26ac0158945006e307a054c00b00ea0d8c04d884b154221345c6800f004202a40558019134a21bc4d689ab13463c1c35886b31ca630ac40a851b06660a140f040ab8042002c16a809b10962a8451280a9109a2e3404b8b8d0f06002c03a83631e32253a04bc00b0042215c0749009019a134c5a18097160e24ca054c00f0d9600842e787dd152a0276250801e8137002c01080b4812f27a442b8934812b01e4011405798b230f2020c0351576010201ec1f7007a032c39b82791bbe266201ec1d904ea0b344088af7171a07e42d983f1197500e601080b30f5a00e42f58b2480731eb454a8e5e805300d401140218052008c007802110de006400f821f001601d417b804d134600e44a28279164e0cc41628b57107e20e457987830e661db46fe819b09e613c404d86ef00ad00e601080290046003c00c89a71346134c49484ab05da00e405e803d110100e60108019003e00a410f8023009a003c04b831b0d6a20e43b684f1081621045fb883f15ee390419f89a70016268c269892905da025429a83a9074a00e44d4803d90d2307a01cc00f134e268c2698929007a177422d8c1f0c6e19742438d49007100f603a8c4f08a626bc267898d135610047ec803d059a2e0a04bc0210052008c0078019134e087c02689a309a624a417684ab012a007c195829f053a02f41d283ab012e20e43b684f302060c5c189820d0bee018c2ee86150471025e04a80290046003c01089a7003214d400f8c330bce3e1c2ee80630cce197422d89af093a052c43489a8812b00a4011800f0042269c4378019003e087c2e2800b00ea0bdc042859f1d2e2c44426884b161e2a843b886b5164e0c6c1998335128a12ac4d184f309e2134c081843912520c4c13b846d05da0e143a087b3053e056405e8113072a036c20c8467098900a6010802921b1022e13c82c51622241c3ba8b97109a212c00d81a10eee1dc427984f1013a05841ce85cb0e8a015c0ef81128053008400c802900f2002c657803500ea09e401d86e90d8a0c6c01a807504f200ec3748007012a022c4d44095800e32a403a808b8af61a02014c02101521a2c309803500f2290451585090016052400c80ab062e176c04a86bd08ba14f429f81ad0256179c00f85c500ea43640148395199a022c2bd82850e661cbc25787d3048213cc278810d086a1eba014c00b00ea008401a807901521a2c2848029148228ac309814900320c5c2ed80950a7a14fc86c812b0bce007c04b808b999a15ec04587ed0e6612a470b8a6d050637cc411872681171f4c278808b0af62e1c25787e9073210d438140a980421ba403c8035012b006400580750076022e13c8cae8077074403a40298042006425540218016008401486370942007c2068c27103a051c081803b0116) (q (ReplayFast.packedGroup 6 0x7a004c02b000e002c013800913ce24cc01c807515220b3c01d803500460da4067403b93e602cc4fa8d03038100e6004893305d2279c01580070016009c01c802308f20c8c1e782750cc21f844fa4039805627cc0038035016627d401d81dc8013029400f802b19ce001c005802700720ba460e8ad315fe16f400486e90046132c28781b50d6e20fc41c88450fda1db438884a916fa164c2c881af05422d3406483510436103407884f309e2064c1cc84350e39002601580b305d2339c003800b010a1514073884d171a16bc0e78a7b048605e40728008807729fc01d403980ea002c013835711be002c0138075050200ac52387850ff20104673803501662e6a00dc0230036003c1c0402b807200ac60e40398056002c034804302fa00e41748ad315fe00242de8131034e06ac0f182a1169a032451f83831552039463586e901ad00e6034802b008605f4020802b11be002c01a81690dd202145ae80391e450106003800b0046010469a801f0fc2143c039883f1f4d01ce03a800b004e1e0c5ff8566808301340204069800e00ac0c84041810a002c5ae88df008100e65c980388083157c01c402b85da00ac02087db0d4e1ba45f7805b818e0bb435487db00160ff46d282a11d5a12fa020c02b1a6a007c176800700163ce46c2886901c2215437490d90046087c00789a90bf21f3468c81af010d00b600790c9131900ae003800b004e021401688570032007c2a28041005a021442b84b1000e002c013803501c2016c4d586410055016e0058007010a00b425888570422006401a801f0a8a039c4258771109a1e0c3e182ed0a16136c09684f11e2a102c7a78194808301a4011402d810a0bb40058041014a3264039805b005a12ac51584030c76430412140738016009c011808b00d3087c73c40418016009c04282ed0082008c0268c7510962a840348d8501fa006410f875e80d31bcc42a4041801601d40138085000e00d402d80e10032326466e8187079626aa016c0c3069100ae4d786191319009601180070a1e237c03a800b004e091c3cf875e8037008c007800b004e3eac33640078016009c00d80eb005600b44ef89b900820ba403a8e5d0f061e6c0488023000e00ac02082e9005a002c00d80eb137239743c1884d198e0092020c01b005a0104005802701d6252c02189db00ae0adc0af816d13ba419c3b940418016009c4a589db00222762016c03500460134020884d005a1f8400d80eb00ad00b6005802d004d010601a8023001e269c00d82e10eee002c013802b01d626e43c18e5d05d2252c53a81af10f227641838056805b31f4042402b803600ac4dc802d13be00d43308afa805b00ac042800b004e0d743398f23005a002c013802b010a09d44ec89b906ba006c17080eb109a214c57b87770f061c4443c8e5d0716252c18d8141169a06bc0f981cf14f614b40988fa4805b00ac04289b90016009c1ae801b05c221ec2c589db16f2277c6928f2304ea21344278853171a2fdc3888b770d060e2c1c88ddb045210fc19181830c12160c82a8142805726e400d802b10d22bea015c9db0056002c013801b05c203ac4ec857b0022252c03480230d7601d4020800903c61a9c37680d7005900264408077001101a63748ad3000d00ae4d3800f0055010653d811d00e500b64ef800b004e27740598ad6805736b401140259e460212003c00b004e006c03a82cf0502331c4ed89b90dd200a400389d90af6395200dc01b011200944a5801b006a053c0058027010a00ac4ed4025805a006c01280411e71009601689a70032007c0058027003600d40a789db125e0bb413a887b10aa2764374857b010a430c1ae864117ce29f4215884d109621444dc8c99171a1ccc3b8852f0fd61f2401286ab0e524154144843f0bfa034438e85130dfe226c0c0872c805b006c497802d00b7202c024402d803600d40a7800b004e1a744a589db00560224235402b805635ea00dc9db125e008c00789a70016009c00d805b0f02152c1758e850116252c0168993009a2f6c3768069029d00b62de8869029e00b4058408b9d0a002c3ed80c7064a2fbc0a08ead064d016e497800f134e002c0138aa100b6252c17687db10ae1aa45f789d90b7a1d340a7401b8016009c66a885500350226497800b01121e047fe854a81132b2c374800b004e3ff4014800710aa276443c894a80d326e41ee894b0016009c011805b0f021e643e384c501a201a203cc57b1b621d32034c00b004e152c67f82eb06aa0af202bc1911fd100f63748006807709d400580270d3a1ea4424835506ba0c6c191824308d62d3401180a304c6129a01cc00b004e01d41408e20805719047e5402980161ba4044402180162b3432e818c8037152c4a5805b0f01002e01480190036162c0058021005600e401d89ab1fb2263401e8023043e1f840ab403d804200d403c80b303e100ee010801b0b16003c011803500f202cc0cf84c710f900e60148019003e008400d8bc70b16002c03a808506c6292463885510da6394c007884d004602643c18079054e0dba015c3e91e7200a600d858b0042002c34e8039006a008c23c8029137231c42358bf90fc2251c4c780fd1bc900a601c80350046008400d858b08f200a40058075007600f4042802b145100f601a80230042162c23c800b0fc2264c2b880fd02dd) (ReplayFast.packedGroup 6 0x560038a108023227420385608013001c5088011005e1974004806d000e1774211840b002e34d45058025006632543a580210d7a210c5c24009800e004401780150cba34d4004806d141627b44aa8c950a4e00d44b78dd7036e0ddc0f28cde8013005401780110cba001c69a806d1416325445d800906361ad441c876d004a102c2ee40098d1a002471d85de806b001c01a895512ae25041718bf0806b001c01a8fcf107e1ddc55e8d1f13da21e44c34035800e282c4c48cbd13dd00ce0038d351416261c64a8025099a1d7a008c0071176001c69a8015005e179c019803500da004201ac06d000e282c4f689f7192a04642bd8e5a802300444c3403380da001c00a89ed1632001c0178a0b002a179c69a8c95003e278461988390eda20fc3f689ed0c1e1dfc279810300662b7c7208955175227da019c007005e282c00a85e71a6a325472d801f13c230cc41f87ed13da183c4b7827912aa39044fb800714da06bc1788a10805f18345b286eb1d1e00bc037865d02aa0d2c1188ea8805f1834375865d0d8a30e46cf844b0bb900ae20584f4802b01b40038029002a2842014c0071e3900960038d35003e1dfc5058c9509e100460038f1f000e03ac69a801f0cba278415289c30efe284400a89ed0022294c37386e1141609bc64a83231516117424a883f10722c3c5c6876d09e213cc205810f022221641ea89f70af6131435280de8023001c69a8011015e03140638c4f12aa0c7413d82d70ef61bac747807116c90046003801513da19744f086cb004a0f344fb826f002211ec4aa885d0649009600389ed1a6a007c37586dd14160c8c545883f0eee21e44aa82e71f260c9200ac60b17d5003e1bb8d35001e01f401282c118f2096c1888319015a051c00a4025801e34d40408377007204d2007c00706ee00f4189831b004a34d4017802b03fa0114014800f141627b45d880350d6618dc41f87df0fda0c147cb8b94801f34d41bb8025005e0114457803d06260c6c01581fd0052003c1738e290fbe18dc01d84aa801f001c69a8377004a00bc02288af007a0c4c161802b03fa06a4104801701b20bd407187b500660164007403d9a6a0ddc012802f005606a401481730292017c0a28f55095612fc1d6806d000e0d3a019c007005234d400f86370cc6132c5cf803319ce1a7c41488010ba627a45d78950807703b40e488d709b2298449a4035800e282c4ff8a6113d900be41d802f01a900ce0038a0b13fe27b44f08955187a286c81b4025800e0ddc15e82c30582073c0148d35003e079467381ab186a009418c831b02ee1f7c31b803313fe27dc609866e8067339c34f8829105e2a843fc85af13f200cc4ed402986ee00a41608035186a2ed439e403586ee00a416080350356096c186883a806b00d41bb831900520b0401d83a71a2215943ef403b86ee34d403f8081004a079201ac3770632051c014862106ee0b0401d81e504c600d201dc37706320b0469a81a7004a05dc6f485a280530ddc69a8029025e0c42014cd3506ee00a4017803984be00d643a87de805f20ec10c805d02e500a61bb8d350056083c014402b9d9e0092014c3771a6a011445780290fbe34e400388bb14223c7c07b885f0d121bda014c0071a6a0ddc02288af02f6003451e80e501ee003c78f85b908fd009e0038ce4804b0c440ae8318804709fc0f040218bbe012c2ee400f800e3152005c007111e261c4ff811102160782004c2f1000f009400380210012002c013802b035a253c5488cff007e2b42003c021035a001c0178022800f00ac03a800b004e00840d680070dd200a4626831b1991001e00580250012001c007803518c6131c61b400f9a6a007c0078022806b00ac01e8028805f00ac03a80090016009c7e68cc8801f00ac03a800b004e0d5c0108009000e003c28789af07662512015c009001600ac0178035134600e44c688e7186d00e62678006806b001c01a84db005e03ac005800902c6318a01ac4c7000d00be60e802b80420024005802700563a1466a80e1004a34d400f86e9004600bc4a7803f05ae22cc4f3402f800e008c287804d0012002c7e6802700420384175875f108a1c440179061128e06fc13a82d7072637d40bf8d28805f001c287800b004e1d7c41c876d10822fdc41f87ed099e35dc27984f1005e043c088803504f61ccc2c285870b96192439c84251b02138201ac0070a1e00244a185bb129a2d7c3e6843507321c12016c71d09f100ae015800700123dc401580430016009c02b817d005a24cc0088930805b134c003402b8086008400480070016009c4a3892b13820c7468780570f3605f43bb8d2680430084012c009001602da010c0350046001c69a801f0a1e1bb43f0800900163f340538025004211e435c8249107d00960038cd5032100662a28e788013001c00482ed003200d46c28023004a00b200cc00900720064405805a8033002401c82ed10d221540158ce701c2001c00580270032007c01d800f00461ba4042854519ba01d404c81cf04860d5426387d48077006400f800905da00e44348855005602cc07080070016009c18a80ff0dd202142a286d480733ce4012c0490011006e69a801e8013001c0048171000e05bc004c00900360ba4434401b8012009401a80e90032006a012c043001200ac012808300520952012cd35004a)))) (q (q (ReplayFast.packedGroup 6 0x1c8421a84f0802f0d64696400d8006002c2068077001a007c10a8017162a040439e86671da229041f383c31c8a11c401083fe803f03d40cc808c801b002c58a800300ea01b40178059009600d431c8ca08017000c036807d0efa310c206809d000601b401e802f001a31bc1de821500b6212c306800b0ee2391443f804d0816405c27c8103103900360018c4300da00bc01e800100b200d461484fb1099002e0378774800701b4005800302d200341a08d9f0d820b2c35f801f00e6031c25e401f81060c9406384bf0aba3b8a006c00d0015000e001800b181a0d1c006c68d00e5000e00080590016017c03980c70d1a0b2c6cf8041097a010c00180370095000e0178d3308d6000c02f400b801a002c0b482cb015e016c03980a7018e017c020801f1b3e12f404a401f818e1b2c02f804b0b8a00bc02686c90bce364425f81af075a09d42cb87f115921d84388880f1b8e2cb45ce8b7703aa0764245872a801b002c0b4804d1a66183402f846b001a031c01d8509003e30343608e910a8a213442587830ee200ac04881ea805708340548e3f020600ac760403b818e412425e8076801708cc005846b1a660b2c0008059103201cc063803b097a0184031403b8082017c699804b008600de47180348017002c165802f0096016401b804c801701341b182cb012e017c0058509003e3034748854510961dc402084d31ca600ec279809b018e040c054400b809a017c0208b13109a1fb4269803b018e0004165802f0cb6002c35f8c3b1b21002e02f804109a600ec06382cb005e412425e800a815f01b4057807705c200ec19280c70d1a08dc6cf8c0d097902d628a8e5a80e3133c02f402d988e1484291402989920102000c0590bce0004017802908d600d42c180710166012c0228639002a00b40218013009a01ee1e3804b006a169c0d78216801b00ec006805e80270f1c03982cb0386031400984b9212d01c60388014805b00b402f4071800200bc2f3805f0082133c5f5804280d71bac739807117bd00a602c8029006a160c399884d014230a2016c4cf008100a60398001005e179c05b803f00d600a4016807b0027006c1bb840d1da603d40d381a90d920b0418c834501c6004a014c029016e00fc000802f0bce2fac059805b008a18a4165807c8157017c04ac4cf008501ee0f5827b059600f2035c0b7007e000401785e7009a09e401e82cb0059019e13c81eb001e0132016c0450166008e5f58076801b134c0204001816e00fc000809c8017010c001c059006a001c22a90048003162c04a803f00b202e42f985f100be179c005802d0006008c055823d001a11ac2a283650dae212c3b8803f10a61c4442681eb00b215f401d8001016a1e441a08d91181a08bc0334001807607ac01f805900ba0002011c05f08d615141b286d710961dc44298711109a07ac01f857d00ba02ac01d807b000302ec01e82d70eee15f4000874909ce1d1c011806a81770d04346407b807600fc235807b016a1e441a08d91017e392a05ac04d0a8a1dd401e40ab81d601ca011c0230e6501ae03584f903fe1cca001c02d0b16025401f800b03d6017c05c846b0a8a01642f985f10afa01742f380ab08261b3c426884b0eee20042eb80b50a121444364879109ce139418d803d0e761dac102800304fa065c147829505b202ea05ac05908261514367884b0ee213c2055c02d007e002c0f5805f017211ac2a2858b012a01642f985f10bd2179c01a8c2910a61c4405585451852212c3b8805d017a16ac4268b8d016a06f424987bb0ac2041427940bd8312061416940b587de2b92055c05d0a121444364879109ba0c6c01e858d05ae07b2016c0b9000e11aa005c05f017211ac05e80b908d60d7417b805f0a8a162c04a80590be617c42be805d0bce1dbc3b880c9005a1734005850909de1b2418d8302805b02e4235835d00be151402e80590be217cc06486d7109a20043b8876f05ee162c04a80b50afa179c2eb84f10402080c2848511005a13e436484dd072a043c17e82fb0b1a0304061845d1b3e010c055862281931dc42a286510ca6171c064851109ba163408784f8801713cc00586d88193194432985c709ea043c08582d2818717c42f984dd0afa0bfc18085cd0402080c087871d0b1a0ebc1eb839e818311ac0f5835d0afa00f413d80c10ede0bfc2e486d8818311ac0f5805f017b212c5b340b98b1602d404a85e70dd602dc01f8b1b00e22d8a05bc4ad0029002e0f58287001502d602c804b0bd200ba059c0590bd6012a058c50d0a221c82057c2e3059a0132000c27d000101860308c30802713a400940ad89d210a2055c4e9085d007e295801e8003000409d40198a1e0062054c0610679029e060840c800f001c6714071800e01c2052c00705a10286003877e8137001c08c4099800e045204bc0071afd02560038bb08123001c2ea408b800e2f62044c007201d021e00383fa810b001c7a24083800e232a040c0071ee901fe0038fae80fb001c5e44077800e3c7a03ac007116d01ce00388ba80df001c58c4069800e0bd202fc00713c10176003888e80b7001c37a4059800e27fa026c00712dd012e0038a048093001c3784045800e282a021c0071339010600389c2807f001c4d8403d800e255201dc007127100e600385c2806b001c4fb402f800e27b2010c0070b7d) (ReplayFast.packedGroup 5 0x10c1ee80170b0a161c2e580db003a242c3b98a310f8a1c042a784c4803b06bc01c85a2802f1ccc54b879b003900460368033003600ac03a80230006012c01a804d04f22ecc0178a250166179c00883c715d6229c251840d03321b342f186bd015a0114188401180da000c015802300fd003631c85eb0fce402c6158204800701d416b80150066006c0368041006a008c025802b011201d402f80110a1e00dc04084cf001a07ac001883f108220e4422804304f6102c5fb87890eda1c441e3873300422c0c00b87a30b0a161c08885e7005a026201bc00f06ee006c251840d0202309c40e8667008a051c056818e803b0dac00e813909b900ce3be806d002a00d4011804b0c82017c0158089014200cc481400d807a00ac01180b300b2003413840338a1e0272011c06d007a0b5c011807500da006c015805f0a1e00240008059001a09c401a4029805200fa011c015002201b4015803d08d6017c01a80410066182c011403380b2000402a9004805b143c73d804f0c5d004e0b284f0802301b402f802f0022006c015802d0096052c41c803d002a12b4009804b006a171402f801b0056052c41c876d10822fdc41f8b8d0fda17e470b8417008200942678435073209a4389402d80da0044004809700be0024000802b007a006c287800d1cb50046036803b006e01b4015808908d6017c01e802f00ba028402080350af60044426884b10a62e34550871120aa00cc0f6858d06ca195c0b58ea480232fe430186050bce227404790110d9e004405e858d0c6e11b4019802d108a121c3888266806706947338c4709b9000e0018032804b000c012400f8006003a018c0030061009e0018026808b000c41a403b8006021a01bc003009100ae0018044803f30a4386884b033a31ca009c097170e0036001827b00cd002e110803480070054001800b00da00f402f801f00d601dc1e3800d0c26284c15988a7035e177c31b82590cd21b6c16b81590146004c02682bb0582038c0344013809609d401a805d04f201ec0ec81f30eb61d6457b8acb146220443e08b1f00a21024341400d806a012c00080591c5a20445c68f33009a004c0068072803f01b4001807d001601dc314805b0c3a2faa006c3c7040d002e001800b00ea0034036802f03d600d400f800900022d6a00fc06d005e00d42bd800300ea00340f5831d04f6006c02f805d00960104050878b0e6a1ccc39787f5101e1d2c3c687ef1aee0084844801f06b21a9432281db010a0f7c69b871c803f15ec3c587f5003d0086087835a803f1bf400f85fb012613742b0873907c22b9200fc57b0e6a1d2c3c5880f0fea12bc20b86850162)) (q (ReplayFast.packedGroup 4 0x20e43b6883f171a160c339800f009a010405080251cb6133c208841505060a143248d6f0e3d003e013803700da001c0048001003600d402c805f0a1e1ac44208803024a20e43b6802f0b06003c0f58041014200945818707082a160408781110c9e0262003c015004e01b400d846b000e01b400c804100da182c5f580aa800f0004003813300bd006600a806d004e00dc020846b0036154400c82f7006a00bc2bd802100b200040038c2910962a842a680470ed6007a010c06d004e00bc235804100be143c0398021004600cc31b831b0b11008e036802f00560084019802d004600c2010c06d006e11ac1618021009a022c5898b8f01b9006600a802700da07ac235805f0032027201bc06d00b9000e09b80028023004414540339b4a000a016c881000500ae063800280470cfc001402185ce000a00ec00303321564206401780060f1c06384bf081a0a640298e7e80230a34001c01500ea000c036804d04f200d4011804b00ba00ac0528041176600bc008883f10821ddc3c1873317ee243c0288dfd035e005c021801d027e068a00ec02f0bce007200bcdfd04f2014402e802b078e169c2f38c650836190c2bb401180da01d4001802b0046012c01a804d04f2006c0208bb3005e022402e80a5066e289459383390bce17fc270846d0022) (q (ReplayFast.packedGroup 3 0x26400884190c7217b40064011804e14540098222801f12b40368027000e00dc00d8041006a00bc2bd85f90006013402f801101421f3428788a50366396c590871307320a14032400980da009c003802f000600d40f5809b00f1000e0368009008600a4004800f0006015a004c0150012003a008c06d00e1003e003806d004e00dc00d805f0a1e0a9401a802f0f9a17e40a5857b10722c843b681b9036601040128b03086a0e6472d871d013e0042004c01700e5001e000806d00950006036805f00020104267804300e6005c00a4001804e00dc03680070012000400d803500b2017c28786b11082200c09288430fca) (ReplayFast.packedGroup 2 0x540028027000201b400380590166000c005804c800b01b40138001000a000c00e807e800b00dc0368027000e000c0268035005e17e42bd801b00120bdc007803f0a2a02d459086b1050a0a0c1d883b7107e210441c86f9000a2e345fb880304821db43b587b9082e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465411 : (runProg 6 (evenMask 217) (s2465411,get4 s2465411 0) p2465411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  intro h20 h32 h44 h52 h58 h59 h61 h64 h84 h105 h107 h112 h115 h122 h125
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465411 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1019,Z4160,Z1019,Z1019⟩,(R Z1847 u108 108),Z2768⟩,⟨⟨(R u71 Z313 71),Z3926,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1229 57),(R u71 Z2003 71),(R Z2883 u64 64)⟩,⟨⟨(R Z579 u108 108),(R Z3999 u112 112),(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1451 u61 61),Z2311,Z3321⟩,⟨⟨(R u32 Z742 32),(R Z4084 u115 115),(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1581 u96 96),(R u57 Z2497 57),Z3574⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3840,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1069 6),Z1886,Z2792⟩,⟨⟨(R Z391 u41 41),Z3943,(R Z391 u41 41),(R Z391 u41 41)⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2096 105) 121),Z3096⟩,⟨⟨Z625,Z4016,Z625,Z625⟩,(R u32 Z1484 32),Z2345,Z3376⟩,⟨⟨(R u1 Z808 1),Z4112,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u65 Z1670 65),(R (R Z2588 u113 113) u122 122),Z3620⟩⟩,⟨⟨⟨Z163,Z3877,Z163,Z163⟩,(R u7 Z1116 7),(R u6 Z1923 6),Z2811⟩,⟨⟨Z457,(R Z3963 u112 112),Z457,Z457⟩,(R (R Z1374 u89 89) u123 123),(R u44 Z2175 44),Z3200⟩,⟨⟨Z656,Z4049,Z656,Z656⟩,Z1514,Z2383,Z3441⟩,⟨⟨Z876,(R Z4128 u107 107),Z876,Z876⟩,Z1727,(R (R Z2696 u84 84) u115 115),Z3696⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3908,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),(R u7 Z1965 7),Z2836⟩,⟨⟨Z503,Z3979,Z503,Z503⟩,(R u32 (R u20 Z1392 20) 32),(R u44 Z2240 44),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z697 7),(R Z4067 u107 107),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1540 32),Z2424,Z3515⟩,⟨⟨Z924,(R Z4144 u112 112),Z924,Z924⟩,Z1763,(R Z2750 u125 125),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1035,Z4164,Z1035,Z1035⟩,(R Z1851 u108 108),Z2778⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3930,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1235 57),Z2017,Z2890⟩,⟨⟨Z587,(R Z4003 u115 115),Z587,Z587⟩,Z1456,Z2329,Z3328⟩,⟨⟨(R u32 Z755 32),Z4088,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1589 32),(R u57 Z2505 57),Z3589⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3859,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1077 6),(R Z1900 u69 69),Z2797⟩,⟨⟨(R u65 Z405 65),Z3949,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1339,(R u121 (R u105 Z2109 105) 121),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z632 u69 69),Z4021,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1488,Z2355,Z3384⟩,⟨⟨(R u65 Z824 65),Z4116,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u105 (R u65 Z1681 65) 105),(R Z2593 u122 122),Z3639⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3881,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1124 7),(R u70 Z1938 70),Z2815⟩,⟨⟨Z466,(R Z3967 u115 115),Z466,Z466⟩,Z1378,(R u44 Z2225 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4054,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1526,Z2388,Z3454⟩,⟨⟨(R Z892 u84 84),(R Z4132 u112 112),(R Z892 u84 84),(R Z892 u84 84)⟩,Z1736,Z2704,Z3719⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3912,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u32 (R u20 Z1168 20) 32),(R u7 Z1974 7),Z2847⟩,⟨⟨(R Z526 u107 107),Z3985,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1405,Z2276,Z3291⟩,⟨⟨Z709,(R Z4071 u115 115),Z709,Z709⟩,Z1547,(R (R Z2433 u107 107) u112 112),Z3522⟩,⟨⟨(R (R Z949 u84 84) u115 115),Z4148,(R (R Z949 u84 84) u115 115),(R (R Z949 u84 84) u115 115)⟩,Z1799,Z2754,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3828,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,Z1860,Z2783⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3934,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1292 u58 58),Z2033,Z2908⟩,⟨⟨Z599,Z4007,Z599,Z599⟩,(R (R Z1476 u89 89) u125 125),Z2333,Z3339⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4104,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R (R u32 Z1612 32) u64 64),(R (R Z2562 u52 52) u58 58),Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1091 70),Z1905,Z2803⟩,⟨⟨Z424,Z3955,Z424,Z424⟩,(R Z1347 u59 59),(R u44 Z2130 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z641 6),Z4025,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1494 32),Z2372,Z3390⟩,⟨⟨(R u20 Z847 20),Z4120,(R u20 Z847 20),(R u20 Z847 20)⟩,Z1701,(R (R Z2618 u52 52) u59 59),Z3654⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3885,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1130 7),(R u70 Z1946 70),Z2820⟩,⟨⟨Z474,Z3971,Z474,Z474⟩,(R u32 Z1382 32),(R u44 Z2229 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4058,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1531 u96 96),Z2394,Z3472⟩,⟨⟨(R u20 Z900 20),Z4136,(R u20 Z900 20),(R u20 Z900 20)⟩,Z1744,(R Z2721 u61 61),Z3735⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3918,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u20 Z1176 20),(R u71 Z1988 71),(R Z2857 u115 115)⟩,⟨⟨Z548,Z3991,Z548,Z548⟩,(R (R Z1423 u84 84) u96 96),(R (R Z2297 u41 41) u61 61),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u71 Z721 71),Z4075,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1560,(R u44 Z2446 44),Z3559⟩,⟨⟨(R u20 Z972 20),Z4152,(R u20 Z972 20),(R u20 Z972 20)⟩,(R u44 Z1808 44),Z2759,Z3783⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3833,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1053 u69 69),(R Z1875 u5 5),Z2787⟩,⟨⟨(R u1 Z370 1),Z3938,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1306,(R Z2059 u112 112),(R u57 Z2927 57)⟩,⟨⟨Z612,Z4011,Z612,Z612⟩,(R (R Z1480 u89 89) u125 125),Z2337,Z3353⟩,⟨⟨(R u1 Z800 1),Z4108,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1647 1),Z2579,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1102 70),(R u6 Z1915 6),Z2807⟩,⟨⟨Z440,(R Z3959 u107 107),Z440,Z440⟩,Z1365,(R u105 Z2150 105),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u6 Z648 6),Z4029,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1500,(R Z2378 u112 112),Z3415⟩,⟨⟨(R u20 Z858 20),(R (R Z4124 u107 107) u112 112),(R u20 Z858 20),(R u20 Z858 20)⟩,Z1715,Z2685,Z3670⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3902,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1146 71),(R u70 Z1951 70),Z2830⟩,⟨⟨Z486,Z3975,Z486,Z486⟩,(R u32 Z1387 32),(R u44 Z2233 44),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z686,Z4062,Z686,Z686⟩,(R u32 Z1536 32),Z2399,Z3508⟩,⟨⟨(R u20 Z907 20),(R Z4140 u112 112),(R u20 Z907 20),(R u20 Z907 20)⟩,Z1749,Z2729,Z3749⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3922,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1220 57),(R u71 Z1997 71),Z2869⟩,⟨⟨Z567,(R Z3995 u107 107),Z567,Z567⟩,Z1433,(R (R Z2302 u41 41) u61 61),Z3317⟩,⟨⟨(R u71 Z729 71),(R Z4080 u107 107),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1575,(R Z2459 u64 64),Z3568⟩,⟨⟨(R (R u20 Z976 20) u52 52),(R Z4156 u115 115),(R (R u20 Z976 20) u52 52),(R (R u20 Z976 20) u52 52)⟩,Z1828,Z2764,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1022,Z4161,Z1022,Z1022⟩,Z1848,Z2770⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3927 u115 115),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1231 57),(R u71 Z2004 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z580,(R Z4000 u112 112),Z580,Z580⟩,(R Z1452 u61 61),(R u105 Z2315 105),Z3323⟩,⟨⟨(R u32 Z745 32),Z4085,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1584 u96 96),(R u57 Z2499 57),Z3575⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3841,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1073 6),Z1890,Z2793⟩,⟨⟨(R u65 Z396 65),Z3944,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1320 u89 89) u122 122),(R u121 (R u105 Z2098 105) 121),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z627 u69 69),Z4017,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1485 32),Z2346,Z3378⟩,⟨⟨(R u1 Z809 1),(R Z4113 u107 107),(R u1 Z809 1),(R u1 Z809 1)⟩,(R u65 Z1673 65),(R (R Z2589 u113 113) u122 122),Z3625⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3878,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u7 Z1118 7),(R u6 Z1924 6),Z2812⟩,⟨⟨Z459,(R Z3964 u112 112),Z459,Z459⟩,Z1375,(R u44 Z2179 44),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4051,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1516,Z2384,Z3443⟩,⟨⟨Z878,(R Z4129 u107 107),Z878,Z878⟩,Z1730,(R (R Z2698 u84 84) u115 115),Z3710⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3909,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1155 71),(R u7 Z1967 7),Z2840⟩,⟨⟨Z506,Z3980,Z506,Z506⟩,(R u32 (R u20 Z1393 20) 32),(R u44 Z2241 44),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4068,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1541 32),(R (R Z2429 u107 107) u112 112),Z3517⟩,⟨⟨Z935,(R Z4145 u112 112),Z935,Z935⟩,Z1768,(R (R Z2751 u113 113) u125 125),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1037,Z4165,Z1037,Z1037⟩,Z1852,Z2780⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3931,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1237,Z2019,Z2899⟩,⟨⟨Z590,(R Z4004 u115 115),Z590,Z590⟩,Z1457,Z2330,Z3331⟩,⟨⟨(R u32 Z758 32),Z4089,(R u32 Z758 32),(R u32 Z758 32)⟩,(R (R u32 Z1609 32) u64 64),Z2541,Z3591⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3860,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1079,(R Z1901 u69 69),Z2800⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3950,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R Z1344 u59 59),(R (R u105 Z2112 105) u107 107),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z633,(R Z4022 u107 107),Z633,Z633⟩,Z1490,Z2361,Z3385⟩,⟨⟨(R u65 Z830 65),(R Z4117 u115 115),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u105 (R u65 Z1684 65) 105),Z2607,Z3641⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3882,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1126 7),(R u70 Z1940 70),Z2817⟩,⟨⟨Z468,(R Z3968 u115 115),Z468,Z468⟩,Z1379,(R u44 Z2226 44),Z3211⟩,⟨⟨(R u70 Z670 70),(R Z4055 u112 112),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1528 u96 96),Z2390,Z3465⟩,⟨⟨(R Z894 u84 84),Z4133,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1741,Z2707,Z3721⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3915,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u20 Z1170 20),(R u7 Z1976 7),(R Z2853 u115 115)⟩,⟨⟨Z527,Z3986,Z527,Z527⟩,Z1411,Z2278,Z3292⟩,⟨⟨(R u71 Z714 71),Z4072,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1549,Z2437,Z3524⟩,⟨⟨(R u20 Z952 20),Z4149,(R u20 Z952 20),(R u20 Z952 20)⟩,Z1800,Z2755,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,Z1866,Z2784⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3935,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1293 u58 58),Z2034,Z2909⟩,⟨⟨(R Z601 u5 5),Z4008,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1477 u89 89) u125 125),Z2334,Z3341⟩,⟨⟨Z792,(R Z4105 u112 112),Z792,Z792⟩,(R (R u32 Z1613 32) u64 64),(R (R Z2563 u52 52) u58 58),Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1093 70),(R u6 Z1909 6),Z2804⟩,⟨⟨Z431,Z3956,Z431,Z431⟩,(R Z1348 u59 59),Z2135,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z642 6),(R Z4026 u115 115),(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1496 32),Z2374,Z3401⟩,⟨⟨(R u20 Z849 20),Z4121,(R u20 Z849 20),(R u20 Z849 20)⟩,Z1705,(R (R Z2619 u52 52) u59 59),Z3661⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3886,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1132,(R u70 Z1947 70),Z2821⟩,⟨⟨Z478,Z3972,Z478,Z478⟩,(R u20 Z1383 20),(R u44 Z2230 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4059,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1533 u96 96),Z2395,Z3489⟩,⟨⟨(R u20 Z902 20),Z4137,(R u20 Z902 20),(R u20 Z902 20)⟩,Z1745,(R Z2722 u61 61),Z3737⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3919 u107 107),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1178 32),(R u71 Z1991 71),Z2859⟩,⟨⟨Z555,Z3992,Z555,Z555⟩,(R (R Z1426 u84 84) u96 96),(R (R Z2299 u41 41) u61 61),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u71 Z723 71),Z4076,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1571,(R u44 Z2448 44),Z3563⟩,⟨⟨(R (R u20 Z973 20) u52 52),(R Z4153 u115 115),(R (R u20 Z973 20) u52 52),(R (R u20 Z973 20) u52 52)⟩,(R u44 Z1810 44),Z2760,Z3784⟩⟩⟩,⟨⟨⟨⟨Z35,Z3835,Z35,Z35⟩,Z1057,Z1880,Z2788⟩,⟨⟨(R u1 Z373 1),Z3939,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1312,(R Z2061 u112 112),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z616,Z4012,Z616,Z616⟩,Z1481,Z2339,Z3372⟩,⟨⟨(R u1 Z802 1),Z4109,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1653 1),Z2580,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1103 70),(R u6 Z1918 6),Z2808⟩,⟨⟨Z443,(R Z3960 u107 107),Z443,Z443⟩,(R (R Z1370 u89 89) u123 123),(R u105 Z2152 105),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4030,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1506,(R Z2379 u112 112),Z3417⟩,⟨⟨(R u20 Z860 20),(R Z4125 u107 107),(R u20 Z860 20),(R u20 Z860 20)⟩,Z1716,Z2687,Z3689⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3903,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1148 71),Z1952,Z2832⟩,⟨⟨Z490,Z3976,Z490,Z490⟩,(R u32 Z1388 32),(R u44 Z2234 44),Z3246⟩,⟨⟨(R u7 Z688 7),Z4063,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1537 32),Z2401,Z3509⟩,⟨⟨Z911,(R (R Z4141 u112 112) u115 115),Z911,Z911⟩,Z1752,Z2730,Z3756⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3923 u112 112),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1223 57),(R u71 Z1999 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z575 u108 108),(R Z3996 u107 107),(R Z575 u108 108),(R Z575 u108 108)⟩,Z1436,Z2304,Z3318⟩,⟨⟨(R u71 Z730 71),Z4081,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1576,(R u57 Z2490 57),Z3569⟩,⟨⟨(R (R u20 Z977 20) u52 52),(R Z4157 u115 115),(R (R u20 Z977 20) u52 52),(R (R u20 Z977 20) u52 52)⟩,Z1837,Z2765,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3816,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1025 u5 5),Z4162,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1849 u108 108),Z2771⟩,⟨⟨Z315,(R Z3928 u115 115),Z315,Z315⟩,(R u57 Z1232 57),Z2005,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z584,Z4001,Z584,Z584⟩,(R Z1453 u61 61),(R u105 Z2320 105),Z3325⟩,⟨⟨(R u32 Z749 32),Z4086,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1585 u96 96),(R u57 Z2502 57),Z3577⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3854,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1074 6),Z1892,Z2794⟩,⟨⟨(R u65 Z399 65),Z3947,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1322,(R u121 (R u105 Z2100 105) 121),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z628 u69 69),Z4018,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1486,Z2348,Z3380⟩,⟨⟨(R u1 Z811 1),Z4114,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u105 (R u65 Z1675 65) 105),(R (R Z2591 u113 113) u122 122),Z3632⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3879,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u7 Z1120 7),(R u6 Z1925 6),Z2813⟩,⟨⟨Z460,Z3965,Z460,Z460⟩,(R u32 Z1376 32),(R (R Z2196 u41 41) u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4052,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1517,Z2385,Z3445⟩,⟨⟨Z880,(R Z4130 u107 107),Z880,Z880⟩,Z1731,Z2700,Z3716⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3910,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1156 71),(R u7 Z1968 7),Z2841⟩,⟨⟨(R Z522 u107 107),Z3983,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u32 Z1394 32),(R u44 Z2242 44),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z701 7),(R Z4069 u112 112),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1543 32),(R (R Z2430 u107 107) u112 112),Z3519⟩,⟨⟨(R (R Z947 u84 84) u115 115),(R Z4146 u112 112),(R (R Z947 u84 84) u115 115),(R (R Z947 u84 84) u115 115)⟩,(R (R Z1796 u107 107) u115 115),(R (R Z2752 u113 113) u125 125),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1039,Z4166,Z1039,Z1039⟩,Z1854,Z2781⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3932,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1269,Z2025,Z2906⟩,⟨⟨Z593,Z4005,Z593,Z593⟩,Z1462,Z2331,Z3333⟩,⟨⟨Z761,Z4102,Z761,Z761⟩,(R (R u32 Z1610 32) u64 64),Z2548,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1086 70),(R Z1903 u69 69),Z2801⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3951,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R Z1345 u59 59),Z2117,Z3158⟩,⟨⟨(R u6 Z635 6),Z4023,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1492 32),Z2363,Z3386⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4118,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1693,(R (R Z2615 u52 52) u59 59),Z3644⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3883,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1127 7),(R u70 Z1941 70),Z2818⟩,⟨⟨Z469,Z3969,Z469,Z469⟩,(R u32 (R u20 Z1380 20) 32),(R u44 Z2227 44),Z3231⟩,⟨⟨(R u70 Z673 70),Z4056,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1529 u96 96),Z2392,Z3467⟩,⟨⟨(R Z897 u84 84),(R Z4134 u115 115),(R Z897 u84 84),(R Z897 u84 84)⟩,Z1742,Z2710,Z3722⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3916,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u32 Z1172 32),(R u7 Z1977 7),(R Z2854 u115 115)⟩,⟨⟨Z538,Z3987,Z538,Z538⟩,Z1417,Z2280,Z3295⟩,⟨⟨(R u71 Z717 71),Z4073,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1550,(R u44 Z2442 44),Z3531⟩,⟨⟨(R u20 Z953 20),Z4150,(R u20 Z953 20),(R u20 Z953 20)⟩,Z1803,Z2757,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,Z1869,Z2785⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3936,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1294 u58 58),Z2043,Z2910⟩,⟨⟨(R Z602 u5 5),Z4009,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1478 u125 125),Z2335,Z3351⟩,⟨⟨(R u1 Z795 1),Z4106,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1640,(R (R Z2565 u52 52) u58 58),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1097 70),(R u6 Z1912 6),Z2805⟩,⟨⟨Z433,Z3957,Z433,Z433⟩,Z1353,(R (R Z2142 u41 41) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4027,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1497 32),(R Z2376 u112 112),Z3408⟩,⟨⟨Z854,Z4122,Z854,Z854⟩,Z1707,(R Z2620 u59 59),Z3663⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3896,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1139 71),(R u70 Z1949 70),Z2823⟩,⟨⟨Z480,Z3973,Z480,Z480⟩,(R u20 Z1384 20),(R u44 Z2231 44),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4060,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1534,Z2396,Z3500⟩,⟨⟨(R u20 Z903 20),Z4138,(R u20 Z903 20),(R u20 Z903 20)⟩,Z1746,(R Z2725 u61 61),Z3739⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3920 u107 107),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 (R u20 Z1181 20) 32),(R u71 Z1993 71),Z2862⟩,⟨⟨Z556,Z3993,Z556,Z556⟩,(R (R Z1427 u84 84) u96 96),(R Z2300 u61 61),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u71 Z726 71),Z4078,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1572,Z2450,Z3564⟩,⟨⟨(R (R u20 Z974 20) u52 52),(R Z4154 u115 115),(R (R u20 Z974 20) u52 52),(R (R u20 Z974 20) u52 52)⟩,Z1812,Z2761,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3837,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1060 6),Z1881,Z2790⟩,⟨⟨(R u1 Z379 1),Z3940,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1317 u89 89) u122 122),(R Z2062 u112 112),Z3052⟩,⟨⟨Z618,Z4013,Z618,Z618⟩,(R u32 Z1482 32),Z2341,Z3373⟩,⟨⟨(R u1 Z804 1),Z4110,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1659 1),Z2583,Z3617⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,Z1110,(R u6 Z1920 6),Z2809⟩,⟨⟨Z450,Z3961,Z450,Z450⟩,(R (R Z1371 u89 89) u123 123),Z2161,Z3198⟩,⟨⟨(R u6 Z651 6),Z4031,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1512,(R Z2381 u112 112),Z3427⟩,⟨⟨Z863,(R (R Z4126 u107 107) u115 115),Z863,Z863⟩,Z1721,Z2690,Z3690⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3904,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),Z1958,Z2834⟩,⟨⟨Z493,Z3977,Z493,Z493⟩,(R u20 Z1389 20),(R u44 Z2235 44),Z3247⟩,⟨⟨(R u7 Z694 7),Z4065,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1538 32),Z2404,Z3510⟩,⟨⟨Z913,(R Z4142 u112 112),Z913,Z913⟩,Z1754,(R (R Z2747 u113 113) u125 125),Z3757⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3924 u112 112),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1225 57),(R u71 Z2000 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z577 u108 108),Z3997,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1445,(R u105 Z2307 105),Z3319⟩,⟨⟨(R u71 Z732 71),(R Z4082 u112 112),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1578,(R u57 Z2493 57),Z3570⟩,⟨⟨Z1004,Z4158,Z1004,Z1004⟩,Z1841,Z2766,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1027 u5 5),Z4163,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1850 u108 108),Z2776⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3929,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1234 57),Z2011,Z2886⟩,⟨⟨Z586,Z4002,Z586,Z586⟩,(R Z1454 u61 61),(R Z2326 u125 125),Z3327⟩,⟨⟨(R u32 Z751 32),Z4087,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1588 32),(R u57 Z2503 57),Z3579⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3858,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1076 6),Z1895,Z2796⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3948,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1336,(R u121 (R u105 Z2107 105) 121),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z631 u69 69),Z4020,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1487,Z2351,Z3382⟩,⟨⟨(R u65 Z821 65),(R Z4115 u112 112),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1679 65),(R (R Z2592 u113 113) u122 122),Z3633⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3880,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1122 7),(R u70 Z1935 70),Z2814⟩,⟨⟨Z463,Z3966,Z463,Z463⟩,(R u20 Z1377 20),(R u44 Z2224 44),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z667 70),(R Z4053 u107 107),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1525,Z2386,Z3446⟩,⟨⟨Z889,(R Z4131 u107 107),Z889,Z889⟩,Z1733,Z2703,Z3718⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3911,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1163,(R u7 Z1971 7),Z2846⟩,⟨⟨(R Z524 u107 107),Z3984,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1404,(R u44 Z2243 44),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z706 7),Z4070,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1544 32),(R (R Z2431 u107 107) u112 112),Z3521⟩,⟨⟨(R (R Z948 u84 84) u115 115),(R Z4147 u115 115),(R (R Z948 u84 84) u115 115),(R (R Z948 u84 84) u115 115)⟩,(R (R Z1798 u107 107) u115 115),Z2753,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1041,Z4167,Z1041,Z1041⟩,Z1857,Z2782⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3933,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1291 u58 58),Z2028,Z2907⟩,⟨⟨Z596,Z4006,Z596,Z596⟩,Z1468,Z2332,Z3335⟩,⟨⟨(R (R Z789 u96 96) u112 112),(R Z4103 u107 107),(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R (R u32 Z1611 32) u64 64),Z2551,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1089 70),(R Z1904 u69 69),Z2802⟩,⟨⟨Z421,Z3952,Z421,Z421⟩,(R Z1346 u59 59),(R u44 Z2128 44),Z3178⟩,⟨⟨(R u6 Z638 6),(R Z4024 u112 112),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1493 32),Z2365,Z3388⟩,⟨⟨Z845,Z4119,Z845,Z845⟩,Z1696,(R (R Z2616 u52 52) u59 59),Z3651⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3884,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1129 7),(R u70 Z1944 70),Z2819⟩,⟨⟨Z472,Z3970,Z472,Z472⟩,(R u32 Z1381 32),(R u44 Z2228 44),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z674 70),(R Z4057 u115 115),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1530 u96 96),Z2393,Z3469⟩,⟨⟨Z898,Z4135,Z898,Z898⟩,Z1743,Z2713,Z3733⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3917,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 (R u20 Z1174 20) 32),(R u7 Z1978 7),(R Z2855 u115 115)⟩,⟨⟨(R u44 Z542 44),Z3988,(R u44 Z542 44),(R u44 Z542 44)⟩,(R (R Z1422 u84 84) u96 96),Z2285,Z3301⟩,⟨⟨(R u71 Z720 71),Z4074,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1553,Z2444,Z3543⟩,⟨⟨(R u20 Z963 20),Z4151,(R u20 Z963 20),(R u20 Z963 20)⟩,(R u44 Z1804 44),Z2758,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3832,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),(R Z1874 u5 5),Z2786⟩,⟨⟨Z368,Z3937,Z368,Z368⟩,(R Z1295 u58 58),Z2049,Z2911⟩,⟨⟨Z609,Z4010,Z609,Z609⟩,(R (R Z1479 u89 89) u125 125),Z2336,Z3352⟩,⟨⟨(R u1 Z798 1),(R Z4107 u115 115),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1644 1),(R (R Z2567 u52 52) u58 58),Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1100 70),(R u6 Z1914 6),Z2806⟩,⟨⟨Z437,Z3958,Z437,Z437⟩,Z1356,(R u105 Z2148 105),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4028,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1499,(R Z2377 u112 112),Z3412⟩,⟨⟨(R u20 Z856 20),(R Z4123 u107 107),(R u20 Z856 20),(R u20 Z856 20)⟩,Z1710,Z2684,Z3665⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3900,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1144 71),(R u70 Z1950 70),Z2824⟩,⟨⟨Z484,Z3974,Z484,Z484⟩,(R u32 (R u20 Z1386 20) 32),(R u44 Z2232 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z682,Z4061,Z682,Z682⟩,(R u32 Z1535 32),Z2398,Z3501⟩,⟨⟨(R u20 Z905 20),Z4139,(R u20 Z905 20),(R u20 Z905 20)⟩,Z1747,(R Z2726 u61 61),Z3746⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3921,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1210 u84 84) u96 96),(R u71 Z1994 71),Z2863⟩,⟨⟨Z561,Z3994,Z561,Z561⟩,Z1428,(R (R Z2301 u41 41) u61 61),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u71 Z727 71),Z4079,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1573,(R u44 Z2453 44),Z3566⟩,⟨⟨(R (R u20 Z975 20) u52 52),(R Z4155 u115 115),(R (R u20 Z975 20) u52 52),(R (R u20 Z975 20) u52 52)⟩,(R Z1822 u52 52),Z2762,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3839,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1067 6),Z1884,Z2791⟩,⟨⟨(R u1 Z385 1),Z3942,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1318 u89 89) u122 122),(R Z2063 u112 112),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z622,Z4014,Z622,Z622⟩,(R u32 Z1483 32),Z2343,Z3375⟩,⟨⟨(R u1 Z806 1),Z4111,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1661 u41 41),Z2586,Z3619⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3876,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u7 Z1113 7),(R u6 Z1921 6),Z2810⟩,⟨⟨Z451,Z3962,Z451,Z451⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2169 u108 108) u122 122),Z3199⟩,⟨⟨(R u6 Z653 6),Z4048,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1513,Z2382,Z3434⟩,⟨⟨Z870,(R Z4127 u107 107),Z870,Z870⟩,Z1722,(R (R Z2695 u84 84) u115 115),Z3691⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3907,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),(R u7 Z1962 7),Z2835⟩,⟨⟨Z495,Z3978,Z495,Z495⟩,(R u20 Z1390 20),(R u44 Z2236 44),Z3257⟩,⟨⟨(R u7 Z695 7),Z4066,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1539 32),Z2422,Z3512⟩,⟨⟨Z916,(R Z4143 u112 112),Z916,Z916⟩,Z1760,(R (R Z2748 u113 113) u125 125),Z3758⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3925,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1226 57),(R u71 Z2002 71),(R Z2882 u52 52)⟩,⟨⟨(R Z578 u108 108),Z3998,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1450 u61 61),(R u105 Z2309 105),Z3320⟩,⟨⟨Z739,Z4083,Z739,Z739⟩,Z1579,(R u57 Z2496 57),Z3572⟩,⟨⟨Z1013,Z4159,Z1013,Z1013⟩,(R Z1846 u108 108),Z2767,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465411 ok2465411)
