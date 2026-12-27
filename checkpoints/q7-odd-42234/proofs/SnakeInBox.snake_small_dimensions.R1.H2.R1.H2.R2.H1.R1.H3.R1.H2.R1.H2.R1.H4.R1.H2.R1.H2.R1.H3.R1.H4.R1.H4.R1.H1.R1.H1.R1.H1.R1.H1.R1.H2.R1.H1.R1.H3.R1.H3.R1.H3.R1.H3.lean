import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2471442 : Store4 := (node (node (node (node (node (lf 155655) (lf 1532083) (lf 6913040483) (lf 3391835)) (node (lf 1450129) (lf 1548349) (lf 16712081641) (lf 15435874311)) (node (lf 10805813403) (lf 125908377247941) (lf 141303419347121) (lf 126456722931776)) (node (lf 15503532199) (lf 16174948559) (lf 3227907) (lf 15503532199))) (node (node (lf 303109) (lf 846777897163571364) (lf 8634112179769926238370) (lf 3359083)) (node (lf 99516071190675) (lf 139100906021045) (lf 1062978719843958954) (lf 14630469649)) (node (lf 10671579287) (lf 1044949476048404616) (lf 2056371) (lf 131956697071716)) (node (lf 1400875) (lf 120960574963908) (lf 3260687) (lf 1400875))) (node (node (lf 6198790635083801870468) (lf 12953526453) (lf 1062977070778040484) (lf 3391869)) (node (lf 711652314142883974) (lf 174826644258846) (lf 132507057873125) (lf 15302066276)) (node (lf 11476983971) (lf 981897982156300482) (lf 140754200363192) (lf 11476983971)) (node (lf 11611234469) (lf 121510733373595) (lf 3195179) (lf 11611234469))) (node (node (lf 253959) (lf 106115288604825) (lf 57731273498665) (lf 15436128358)) (node (lf 102815008792731) (lf 14161584323) (lf 9298240007368016167116) (lf 126455917625396)) (node (lf 125906229436579) (lf 15906611405) (lf 1153060609606910172) (lf 125906229436579)) (node (lf 132503030849709) (lf 8389369885) (lf 3473729) (lf 132503030849709)))) (node (node (node (lf 1204357) (lf 12550824083) (lf 7181492323) (lf 3318163)) (node (lf 3422773267) (lf 68723570860085) (lf 9150666052579048063144) (lf 16107044871)) (node (lf 10805813397) (lf 12027736546106338197510) (lf 1153054011597390000) (lf 138551351017536)) (node (lf 15503581351) (lf 745555) (lf 3547567) (lf 15503581351))) (node (node (lf 1351813) (lf 846777897163456660) (lf 13134568226422340206628) (lf 3408241)) (node (lf 117110136283283) (lf 106115557138589) (lf 1941613) (lf 15704342545)) (node (lf 4362346527) (lf 1663051) (lf 1126035161941164210) (lf 131956831289446)) (node (lf 129204227498147) (lf 120960574849172) (lf 3227925) (lf 129204227498147))) (node (node (lf 368669) (lf 12953526441) (lf 1892455) (lf 3506557)) (node (lf 720660063086346376) (lf 141300197728441) (lf 139104127639781) (lf 2031768)) (node (lf 8338730055520019054755) (lf 5167996997) (lf 16846250203) (lf 8338730055520019054755)) (node (lf 15906250925) (lf 9224371956933029675210) (lf 3391797) (lf 15906250925))) (node (node (lf 1433735) (lf 1531963) (lf 136904835916005) (lf 16107217008)) (node (lf 102815008776339) (lf 15235342531) (lf 7584178279) (lf 138550545711156)) (node (lf 125906229502117) (lf 14027448523) (lf 1153060608667254972) (lf 125906229502117)) (node (lf 132504104607917) (lf 139103053766861) (lf 3195205) (lf 132504104607917)))) (node (node (node (lf 1335431) (lf 33538661834773) (lf 15772459235) (lf 3490145)) (node (lf 12013707411) (lf 68723570810925) (lf 7181459531) (lf 1245201)) (node (lf 14832345237) (lf 127007486173379) (lf 679987) (lf 16107864176)) (node (lf 57728185999397) (lf 6107586579) (lf 3195149) (lf 57728185999397))) (node (node (lf 319495) (lf 135252279705766) (lf 130307766132963) (lf 3359091)) (node (lf 117110136348821) (lf 139100905971885) (lf 59930565189709) (lf 2031761)) (node (lf 106113677893785) (lf 12175328513094859710530) (lf 141303956300009) (lf 16644915306)) (node (lf 129205167055019) (lf 1558296054712647754) (lf 3195163) (lf 129205167055019))) (node (node (lf 1286277) (lf 16711622825) (lf 127008828350631) (lf 12080685108)) (node (lf 1269787) (lf 1153027620096835744) (lf 139104127639725) (lf 125355600674856)) (node (lf 55528357437477) (lf 13758980293) (lf 208915598770268) (lf 55528357437477)) (node (lf 8707709976289488486564) (lf 9224362949183415074970) (lf 3359035) (lf 8707709976289488486564))) (node (node (lf 1695919) (lf 103916399648923) (lf 132506789404841) (lf 1245319)) (node (lf 837756402579759250) (lf 1459208065340948484) (lf 876647) (lf 125356808634426)) (node (lf 8412526040113757855876) (lf 14966972619) (lf 141303956250817) (lf 8412526040113757855876)) (node (lf 8855301943827497287824) (lf 995415378645057692) (lf 3162443) (lf 8855301943827497287824)))) (node (node (node (lf 1597603) (lf 11363464594523139899412) (lf 15504007363) (lf 3424613)) (node (lf 14161240211) (lf 106115557187741) (lf 130307900137643) (lf 12080783412)) (node (lf 253979) (lf 15638077637) (lf 2023635) (lf 131956025983066)) (node (lf 97318121824421) (lf 14698569923) (lf 3326221) (lf 97318121824421))) (node (node (lf 1368199) (lf 135251876954262) (lf 130307766132933) (lf 3449251)) (node (lf 87421443301523) (lf 9298023808193998979228) (lf 68727060930661) (lf 12483493946)) (node (lf 6644080675) (lf 129207314784459) (lf 140754200477928) (lf 16913465468)) (node (lf 1417261) (lf 122610379350219) (lf 3227943) (lf 1417261))) (node (node (lf 1679533) (lf 136902151184565) (lf 9076843046387410583718) (lf 1736837)) (node (lf 50031738707987) (lf 5033730115) (lf 139104396091597) (lf 102266661453876)) (node (lf 99517145063587) (lf 14832771277) (lf 141304224653533) (lf 99517145063587)) (node (lf 96768768688294) (lf 8389369947) (lf 3277119) (lf 96768768688294))) (node (node (lf 401425) (lf 1126003273486450842) (lf 136905372803301) (lf 12886007872)) (node (lf 2214830107) (lf 125908377182403) (lf 1974385) (lf 16644522042)) (node (lf 11342766243) (lf 7583965263) (lf 141303889133760) (lf 11342766243)) (node (lf 1482931) (lf 14967062686) (lf 3211601) (lf 1482931))))) (node (node (node (node (lf 286727) (lf 1466531) (lf 7181475939) (lf 3440987)) (node (lf 1712273) (lf 35738222026805) (lf 136905372803241) (lf 15436144742)) (node (lf 10537361557) (lf 8412670172895966150788) (lf 141303419314353) (lf 128655746220096)) (node (lf 11745419427) (lf 16174948557) (lf 3350935) (lf 11745419427))) (node (node (lf 565253) (lf 846777897163571348) (lf 1876069) (lf 3457387)) (node (lf 117108257235091) (lf 139100906021037) (lf 1126029664986939562) (lf 15301640209)) (node (lf 14966579355) (lf 127556637982856) (lf 1859795) (lf 16644866148)) (node (lf 1342130966025822242) (lf 120960574963860) (lf 3293455) (lf 1342130966025822242))) (node (node (lf 237585) (lf 12416622761) (lf 1044961022799544484) (lf 3416479)) (node (lf 88520954929301) (lf 1581121) (lf 139104396091627) (lf 15436284006)) (node (lf 12013854883) (lf 1053955576194228418) (lf 16980599019) (lf 12013854883)) (node (lf 12684992683) (lf 138003542139035) (lf 3309867) (lf 12684992683))) (node (node (lf 1216014782356914182) (lf 136902151184553) (lf 62129454227497) (lf 15704342533)) (node (lf 120407194837147) (lf 15235326147) (lf 9298240007368016167084) (lf 128654940913716)) (node (lf 99517413531813) (lf 8707854109071898132676) (lf 1153060609606910140) (lf 99517413531813)) (node (lf 106114751783081) (lf 121510733455565) (lf 3522881) (lf 106114751783081)))) (node (node (node (lf 1335429) (lf 1482805) (lf 6913024067) (lf 3375457)) (node (lf 5570256915) (lf 35738221977629) (lf 1925227) (lf 16107233392)) (node (lf 12684894365) (lf 13893165251) (lf 1153054011328954544) (lf 14631469146)) (node (lf 8486285992611741450374) (lf 680003) (lf 3383707) (lf 8486285992611741450374))) (node (node (lf 1613957) (lf 12416606375) (lf 13134550210374361710628) (lf 3441009)) (node (lf 99516339658901) (lf 139101174472885) (lf 62129722712165) (lf 16107044881)) (node (lf 4362346525) (lf 50032947060803) (lf 16712130791) (lf 16644882534)) (node (lf 129205167038635) (lf 188021991850006) (lf 3277077) (lf 129205167038635))) (node (node (lf 630813) (lf 12953526425) (lf 7047274567) (lf 3539325)) (node (lf 828746454143238280) (lf 869298094524989600) (lf 130307900350669) (lf 16912679036)) (node (lf 1351717) (lf 7315529805) (lf 16846250171) (lf 1351717)) (node (lf 12684992677) (lf 8191345281055680184474) (lf 3424565) (lf 12684992677))) (node (node (lf 1695879) (lf 3959840795) (lf 15638257893) (lf 2031621)) (node (lf 120407194820755) (lf 14161633475) (lf 925803) (lf 105565599039546)) (node (lf 6641602578041397330052) (lf 14027448519) (lf 141304224751857) (lf 6641602578041397330052)) (node (lf 132504104607913) (lf 139103053766813) (lf 3227973) (lf 132504104607913)))) (node (node (node (lf 1597575) (lf 11363464596172608782372) (lf 15369789635) (lf 3514795)) (node (lf 10403111059) (lf 68723570810909) (lf 7181459499) (lf 1245329)) (node (lf 14832607389) (lf 1035941177349128326) (lf 203416228479026) (lf 2031828)) (node (lf 89462576903014139050622984) (lf 14698586323) (lf 3244301) (lf 89462576903014139050622984))) (node (node (lf 581639) (lf 135252279705750) (lf 128108474425541) (lf 3391859)) (node (lf 6641530511650192507012) (lf 139100905971869) (lf 59930565189677) (lf 16912449553)) (node (lf 725166411895472272) (lf 129206509478091) (lf 141303956299961) (lf 138554169589866)) (node (lf 129205167022243) (lf 1558296054712647706) (lf 3277083) (lf 129205167022243))) (node (node (lf 1679493) (lf 16711622809) (lf 1108013067185963206) (lf 12482723845)) (node (lf 50029725442067) (lf 1153027619828400288) (lf 139104396091621) (lf 126455112319016)) (node (lf 55528894308389) (lf 14832738507) (lf 208915598770236) (lf 55528894308389)) (node (lf 11879702699) (lf 9224371956382669815962) (lf 3391803) (lf 11879702699))) (node (node (lf 927837191354318982) (lf 103916399583387) (lf 16712016103) (lf 12080701492)) (node (lf 981871590655615122) (lf 13758931139) (lf 876623) (lf 126456320278586)) (node (lf 1368103) (lf 14966972615) (lf 141304157634800) (lf 1368103)) (node (lf 3959857203) (lf 1135028616763637916) (lf 3195211) (lf 3959857203)))) (node (node (node (lf 873787397950718084) (lf 11363464596172608667668) (lf 15504007331) (lf 3457381)) (node (lf 7748434236364146507923) (lf 139101174472891) (lf 129207851638955) (lf 12482723857)) (node (lf 10805829787) (lf 14027366537) (lf 2023603) (lf 16644784218)) (node (lf 128105521160359) (lf 14698569875) (lf 3162383) (lf 128105521160359))) (node (node (lf 1630343) (lf 1515577) (lf 128108474179749) (lf 3187075)) (node (lf 10268893331) (lf 532539) (lf 68727060930605) (lf 12886147136)) (node (lf 11208532131) (lf 129206509461699) (lf 1153058410315186360) (lf 11208532131)) (node (lf 3020251173) (lf 138003676373211) (lf 3408169) (lf 3020251173))) (node (node (lf 918828892453732484) (lf 101716973658265) (lf 1108013067185733798) (lf 14630469637)) (node (lf 10404224882845128286226) (lf 6644392003) (lf 139104396091565) (lf 105565196386356)) (node (lf 125905424130211) (lf 15906513101) (lf 141304224653501) (lf 125905424130211)) (node (lf 1450033) (lf 6241869853) (lf 3350935) (lf 1450033))) (node (node (lf 663569) (lf 1126003273486385306) (lf 16175145189) (lf 1736839)) (node (lf 1946378261) (lf 14295867589) (lf 13577312604388730732592) (lf 138550948364346)) (node (lf 127004935774371) (lf 7583965261) (lf 3162371) (lf 127004935774371)) (node (lf 12550840499) (lf 14966964382) (lf 3342673) (lf 12550840499))))) (node (node (node (node (lf 286739) (lf 1466515) (lf 6778806339) (lf 3490139)) (node (lf 1812111379) (lf 68723839311931) (lf 16175145129) (lf 15704342535)) (node (lf 12684861595) (lf 6912794691) (lf 1153054011597586608) (lf 131954281152576)) (node (lf 127005338427555) (lf 1080978823360118928) (lf 3449251) (lf 127005338427555))) (node (node (lf 1122437) (lf 828761849185206420) (lf 59930162520101) (lf 3285391)) (node (lf 99516339626131) (lf 139100906021021) (lf 9224435015574619766954) (lf 15435874321)) (node (lf 14966579351) (lf 127557309087880) (lf 1859763) (lf 138553766936676)) (node (lf 102816082665643) (lf 117112082825364) (lf 3326223) (lf 102816082665643))) (node (node (lf 368657) (lf 12416622745) (lf 1062975421309026468) (lf 3441021)) (node (lf 101715094462613) (lf 4362543137) (lf 132507057873101) (lf 15704719466)) (node (lf 15235080355) (lf 1053962173263995074) (lf 16980599003) (lf 15235080355)) (node (lf 15906218155) (lf 122610245066907) (lf 3178801) (lf 15906218155))) (node (node (lf 1695889) (lf 136902151184537) (lf 1621357445551800360) (lf 15704563818)) (node (lf 102814874558611) (lf 13624729795) (lf 8855504637150434525356) (lf 131953475846196)) (node (lf 125905692598437) (lf 663631) (lf 1153060609606779068) (lf 125905692598437)) (node (lf 132503030849705) (lf 139103053766869) (lf 3547567) (lf 132503030849705)))) (node (node (node (lf 1597573) (lf 33538930286643) (lf 6913024035) (lf 3408225)) (node (lf 10134659219) (lf 68723839311925) (lf 7315742795) (lf 2031623)) (node (lf 14832378013) (lf 15503777987) (lf 9445818463007429755056) (lf 15436775526)) (node (lf 1384489) (lf 679955) (lf 3211529) (lf 1384489))) (node (node (lf 73735) (lf 12416508055) (lf 13134568224772871192612) (lf 3457393)) (node (lf 117108525703317) (lf 139101174472877) (lf 68727060930667) (lf 16107315312)) (node (lf 10625612834976808796176) (lf 58829979607107) (lf 2040055) (lf 138553901154406)) (node (lf 102816082649251) (lf 1794139) (lf 3227927) (lf 102816082649251))) (node (node (lf 630829) (lf 16711688377) (lf 13208337187768711561254) (lf 3383707)) (node (lf 828750302635278472) (lf 1153027620096901296) (lf 130307900350637) (lf 102265856147496)) (node (lf 29139809902627) (lf 7315628109) (lf 16846119099) (lf 29139809902627)) (node (lf 15906218149) (lf 9224371956933029675162) (lf 3473717) (lf 15906218149))) (node (node (lf 1433759) (lf 11584825526706189451290) (lf 136905372803303) (lf 2031749)) (node (lf 120409073901723) (lf 8338874188302428700867) (lf 925799) (lf 14228602938)) (node (lf 8412490009117514285188) (lf 14966989007) (lf 141304224751809) (lf 8412490009117514285188)) (node (lf 7084346957107568115856) (lf 139103053717709) (lf 3342661) (lf 7084346957107568115856)))) (node (node (node (lf 1335443) (lf 11363464596172608782356) (lf 15369789603) (lf 3375461)) (node (lf 14161207443) (lf 106115557187765) (lf 13355929156955920744490) (lf 11274616849)) (node (lf 1302559) (lf 14027382981) (lf 2056439) (lf 16913170556)) (node (lf 89464347790445215167578120) (lf 14295916739) (lf 3260685) (lf 89464347790445215167578120))) (node (node (lf 1122439) (lf 1107986675349635222) (lf 128108474425509) (lf 3424627)) (node (lf 7822122132367603810436) (lf 7084401006900703232156) (lf 68726792478797) (lf 11275534376)) (node (lf 864779649745649808) (lf 120410282221763) (lf 136905775456441) (lf 16644964464)) (node (lf 837765199746654370) (lf 1558296054712582170) (lf 3277089) (lf 837765199746654370))) (node (node (lf 1417373) (lf 106115288703145) (lf 1108013067185963174) (lf 12483338298)) (node (lf 50031738724379) (lf 1597507) (lf 132507057823949) (lf 131952670539816)) (node (lf 55528894341157) (lf 15906480331) (lf 208915598639164) (lf 55528894341157)) (node (lf 11879702695) (lf 1810525) (lf 3506491) (lf 11879702695))) (node (node (lf 139273) (lf 102816351084699) (lf 136904835915945) (lf 12482723847)) (node (lf 981886983818403986) (lf 14295802051) (lf 843855) (lf 128655343566906)) (node (lf 1324080283297005574) (lf 999913480378728646) (lf 141304157634752) (lf 1324080283297005574)) (node (lf 3557187619) (lf 1135028616360984732) (lf 3342667) (lf 3557187619)))) (node (node (node (lf 73733) (lf 101716973740181) (lf 15772442819) (lf 3424615)) (node (lf 1220629) (lf 103916399665325) (lf 1126029664987136202) (lf 12885426193)) (node (lf 10805829783) (lf 127557309087940) (lf 2056419) (lf 126459138850916)) (node (lf 8560118005452542083208) (lf 121510330785941) (lf 3211535) (lf 8560118005452542083208))) (node (node (lf 1188959098322862084) (lf 35737953542185) (lf 130307497435301) (lf 3219847)) (node (lf 10671562903) (lf 532511) (lf 68726792429645) (lf 1736856)) (node (lf 11476967587) (lf 129207314800843) (lf 140754200477880) (lf 11476967587)) (node (lf 7315234853) (lf 122610379350171) (lf 3424553) (lf 7315234853))) (node (node (lf 253969) (lf 136901614280873) (lf 1108012517094375590) (lf 15301640197)) (node (lf 10404368998033204142098) (lf 13356277955) (lf 139104127590605) (lf 14228553780)) (node (lf 99517413499043) (lf 14832738501) (lf 141304224522429) (lf 99517413499043)) (node (lf 11216124826914660876304) (lf 68725718605853) (lf 3408193) (lf 11216124826914660876304))) (node (node (lf 1187977) (lf 9224218816401005428890) (lf 16712016101) (lf 14630469639)) (node (lf 2214830101) (lf 15369609413) (lf 141303419347177) (lf 14228652096)) (node (lf 11745435815) (lf 12396716465226540220432) (lf 3195139) (lf 11745435815)) (node (lf 12148170915) (lf 193520221159456) (lf 3424599) (lf 12148170915))))) (node (node (node (node (lf 9518817198302440767492) (lf 12550824099) (lf 6778806307) (lf 3539291)) (node (lf 5570207763) (lf 33539064504349) (lf 16712016041) (lf 15704580202)) (node (lf 14832345243) (lf 6912860231) (lf 1085497268139327664) (lf 16644571200)) (node (lf 15503515811) (lf 1728595) (lf 3482023) (lf 15503515811))) (node (node (lf 1220741) (lf 846776247694688404) (lf 13134568226422340206660) (lf 3309935)) (node (lf 117108525670547) (lf 106115557138605) (lf 1126029114627145898) (lf 15436226662)) (node (lf 1318945) (lf 127557309071496) (lf 1728691) (lf 128658296356966)) (node (lf 102815948431523) (lf 990909030104334484) (lf 3195157) (lf 102815948431523))) (node (node (lf 630801) (lf 16711622837) (lf 1062977070777794724) (lf 3473789)) (node (lf 101715094446217) (lf 11806208974138999439392) (lf 132507057873069) (lf 16107372656)) (node (lf 15235113123) (lf 1679437) (lf 16980598971) (lf 15235113123)) (node (lf 11879686309) (lf 122610245001371) (lf 3211569) (lf 11879686309))) (node (node (lf 1302663) (lf 136901614182553) (lf 132506789404901) (lf 16107044869)) (node (lf 120409073885339) (lf 14161600707) (lf 9298240007367613317292) (lf 16644472884)) (node (lf 125906229469349) (lf 647243) (lf 1139548160517701820) (lf 125906229469349)) (node (lf 106114751766697) (lf 121510733455517) (lf 3178821) (lf 106114751766697)))) (node (node (node (lf 1204359) (lf 33538661834789) (lf 15504023779) (lf 3440993)) (node (lf 10403094675) (lf 68723839311917) (lf 7315742763) (lf 2031751)) (node (lf 12684861589) (lf 15503843527) (lf 811059) (lf 15705210986)) (node (lf 31339370061861) (lf 6107586627) (lf 3178765) (lf 31339370061861))) (node (node (lf 188423) (lf 101167016493206) (lf 13134568226422339960868) (lf 3482023)) (node (lf 117110136316053) (lf 139101174472861) (lf 68726792478821) (lf 2031633)) (node (lf 106113677910169) (lf 12175256455500821782594) (lf 2023655) (lf 131957099724906)) (node (lf 129204361715875) (lf 51133398278171) (lf 3277079) (lf 129204361715875))) (node (node (lf 9887797121271134814212) (lf 12416524441) (lf 135805324288167) (lf 1245317)) (node (lf 828750302635262088) (lf 1153027620096901280) (lf 139104127639757) (lf 105564391079976)) (node (lf 55528894275619) (lf 14027432139) (lf 2072701) (lf 55528894275619)) (node (lf 15906349229) (lf 9224371956933029609626) (lf 3211577) (lf 15906349229))) (node (node (lf 1695903) (lf 103916399648939) (lf 16175145191) (lf 1245191)) (node (lf 120409073868947) (lf 1613893) (lf 925775) (lf 119859250413626)) (node (lf 8412526037914533249156) (lf 13893198023) (lf 141304224686273) (lf 8412526037914533249156)) (node (lf 8855234388183685070992) (lf 139103053717661) (lf 3227975) (lf 8855234388183685070992)))) (node (node (node (lf 1597587) (lf 11363446580124630417428) (lf 15772475619) (lf 3391845)) (node (lf 12013756563) (lf 106115557187757) (lf 130307900334251) (lf 12080021521)) (node (lf 270367) (lf 15637995717) (lf 2023651) (lf 126458467762266)) (node (lf 89464347826477860678565896) (lf 14295916691) (lf 3293453) (lf 89464347826477860678565896))) (node (node (lf 1237127) (lf 135252279607446) (lf 125909316706469) (lf 3252619)) (node (lf 1252017190627065862) (lf 9298023808194401632412) (lf 68726792478765) (lf 12080840756)) (node (lf 2885984291) (lf 129206375243971) (lf 141303956185273) (lf 138554572243056)) (node (lf 1053937981860438178) (lf 122610379350227) (lf 3227941) (lf 1053937981860438178))) (node (node (lf 1679517) (lf 106115288703129) (lf 1044962122311188646) (lf 12885991488)) (node (lf 50031738740763) (lf 4765294659) (lf 132507057823917) (lf 16644374568)) (node (lf 88255274378863047984037892) (lf 14027432133) (lf 139105067180253) (lf 88255274378863047984037892)) (node (lf 11745452199) (lf 6241869901) (lf 3522875) (lf 11745452199))) (node (node (lf 270353) (lf 1126003273486450858) (lf 15638257833) (lf 12483354682)) (node (lf 1286173) (lf 15369543875) (lf 1648379043383132238) (lf 131953878499386)) (node (lf 96218610196643) (lf 1712209) (lf 141304157569216) (lf 96218610196643)) (node (lf 3557187603) (lf 14967062734) (lf 3178833) (lf 3557187603)))) (node (node (node (lf 172037) (lf 103915996995733) (lf 15772442787) (lf 3178857)) (node (lf 1243008891726479364) (lf 103916399665309) (lf 1126029664987136170) (lf 1736721)) (node (lf 14966595743) (lf 114362498449544) (lf 2056403) (lf 128658162139236)) (node (lf 8560118009301034123400) (lf 121510330671253) (lf 3244303) (lf 8560118009301034123400))) (node (node (lf 11342651529) (lf 171528109367336) (lf 1062977070778040516) (lf 3375485)) (node (lf 10671546515) (lf 483359) (lf 68726792429613) (lf 14630977626)) (node (lf 15235063971) (lf 129207314768067) (lf 136905708339384) (lf 15235063971)) (node (lf 11879686315) (lf 121510733439131) (lf 3457321) (lf 11879686315))) (node (node (lf 647185) (lf 136901614280857) (lf 1908841) (lf 15435874309)) (node (lf 87421711769747) (lf 13624713411) (lf 139104127590573) (lf 119858847760436)) (node (lf 125905692565667) (lf 15906480325) (lf 139104127525053) (lf 125905692565667)) (node (lf 11216124835161333661712) (lf 8389369933) (lf 3440961) (lf 11216124835161333661712))) (node (node (lf 1319057) (lf 1126002723126591642) (lf 15638241449) (lf 15301640199)) (node (lf 6241361941) (lf 15369674949) (lf 141303419347153) (lf 119859653066816)) (node (lf 127005338443943) (lf 14027448525) (lf 3219847) (lf 127005338443943)) (node (lf 12148170899) (lf 1859683) (lf 3359067) (lf 12148170899))))))
set_option maxRecDepth 524288 in
private def p2471442 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ca007c00f00e5006e345801a8c6719ec00d46318cf2006a312c68f0035184e343801a8c1319cc00d46058ce2006a300c6830035176e33b801a80d301a400d406780ce006a01dc03b003500e601c801a80d701ac00d4037806e006a027c5db009d018e30480628b2b18942ca45818c4a1602003c637000d16de31b85b68b5b18dc2d645a98c6e16a22f9c63d0be5170631e85c08b4f18f42d345138c72144a2ffc6430c65179632186008ba7190c2e945998c9a16622ebc64d0bfd168e2f285d68b43184c30245138c6a144a2ccc6310a25018e2d180628b2b1684031404f8b32013a2c9c593009d16062ca804e800f16040034767883e152c3b344e18a96138204cc0970131178e1cd85e28f8315bc3e047ad8a961eb23fcc5470ac91f761018812819b099c06647c58a5e20d23c5c52f10291d861258806870b07ec3c543098a5e1fe2178c4610fb9077e03c81de83bb105c253417580f20772096c0770259027e00f809e82af00840ab40b7805e02da018c03102e900f601983088047008c178401d803a00f21bec07b06f90c4e290876083e315b441041ef80561f120f6c03b062505c604183848167009c05940b5804e02d2040c08103dd04ce04081ec808302040f84035806a010203fc07f0265030601b80c0805300a40b8413580fe04d20c5c03903151d4e2a48752860700ac181416d805205b20b7c02902dd05ae014816a823701fc08d463b86a218ea3e5c02b0f9520d610088149067044c1fa8059057120a626185628a170db428548218a8e2082317c33d082e1272311c62f0c45172e01f80ce8b3b12641e845918c72172a0b2c1650881040608082ce896b0a4c27980630b3a18f42c88829096e12d40274831824609e2417c4c5098e016a416c7510ac520ae0d5827685270f8414985549053154c2a8829305220f7c0274597809e18242cb4827895a154a412c3d90e15208e08f82d28afb15f400347ad8f5a09da2f5c6370bd517a631e85e890430a6c2b1481f8e1a207627687108287050c0a0827690370f642a84819838209da3d4c1b304ed046e08d81010265138e17e843e89c309fc13b81050ead135e26b87a88843138402c84e281330264210442f885210bc20282f0902f152424f4815830208c2409c1870471204602b805509c9203e1e481cf020a1d8c02d4237861e1162117c2370a3608ba3ccc52f0f3120361f783ed00b50b2616482309017015c02c82b490130894110810f0169201e05e82328c6718cc289480588f2111a175c3cd079e0bac1a148038802100c393463b85be0d0a2d7c063016e168431285ae8b3718ec2cd8062900307cc10947ff895e154213ac2750a51186631c86188ffb14f429f84810aed126e24d827e8ff7081407847f9881e1fde0fc85288fb314ac3ec47f588e614fa3f9c40f0a5e114a316c62f0c591fc60ff85288fdf11ec3cf47ed880610a22cfc59f00c51fae233843e8c23184c30845e3802e03bc2f147e9851215523f3c6410c191f9629f824d0aed1f8e10082768fbf02743ef47e18152089a3efc2ef0749108621085288fbb054c3b647db840209e230ec6390c391f6623985388faf07e413c4421802a005c21047d582a6086a3cbc52d0f2d1f4e28e85150fa3061c22e45e386860f4a2c4c5890bc51f3e3e685858b0a18623e6c4af0aa515f631e857c8eab1d54031458f8b1e013a3a3c28d0aa9189e21387470c3113de03184f70b46182431345f18c7617c23e5c2df06a20c0a3e4c39307991e162b787c90ef613643c247c98aca158c1f787928ef70abc3bd47c7849208c23e2c35d06051efe15684dd09be1efa3e1c40f08851f0615684db09b21efe3ad805b0f7b0abc2b242ad8ac2158c156875b87d61d6a3ddc1eb05991ee60fc82248f6f0c3c22940cd807e03323dac1f904651ece12f853c8bfb105c22945d98c7217f22d2c52d0a750b0603182c10b4218942ec458380c6160c2d247b18a5a14f23d7c38907651eb6292849e8f57091c29f47a989aa016a3d3c2ab0ac916f631c85bc8f4b09443d1c4870a7d1e863cd85548f3f0bfc21f479d89b214323c9c4d90f251e6e2c285ca889b10042264799830211523cbc2470a791e5612c853c8b93190c2e446178c86185a3c9c4db00b51e4624085388f1f0bec1d045b18c7a16c23c6c45f0a7d1e2e15082788f13080411945bf8a5a07e412382328b0f161c2df478789be016a3c2c3ed0ac1190632186408f0715141e6478183f20904119477f867e0f4a3a0c30d0e811df6243853a8ef70ab402d477987b215522dcc6370b7117462b6824d0a75162e2c585d08eef080411c4775849a14f22f7c6370bdd1dce0fc852d048e08d23b8c1f30512084a3b7c35d00b51db620084288ed70a9c02d476386a61d8a2f3c5f10c76179a3b4c44308820d7c26b805a8ecf06cc25347658a5614a2310c64d0c411d8e1aa85608ec3149c13883cc8e971d2c003475f822609e23aec0ef0799186e2c3861a8eb70fa402d4759854a1d423abc49f094e073c1aa805a8eab16742bfc04f0afe16423a9c41d067e12922bdc007009e15ec31d858e8ea31344267805a8e83149428d87408e9f12e43a6c28d0aa51d2e031857d0c7a16723a4c59d00c51d1e2a885858b0a19123a2c2e305be12723a1c24f01991d060c084588e7f0564112473d815e0e9239dc2ff0741) (q (ReplayFast.packedGroup 6 0x1cc40938417105e0b2c0e1881683bf1b5c01e828903e60f541ef83e103be19142c8834683bf0e4c39d87230d5e1a343358553107212fc2a4857f0b8e13d4395852f082e0de200ec7130d5e1a3433586d7051207cc00e871b10861fa4322863f0b22175c3b882150cc2053404e872303be0e1c2cc83b107660b6c42245a38736081429445958e62100c39143d78406107c294403d8e2607cc0c78269057e0aec39c866b0cda1ac434686af0e0e15bc39a84eb09de13b439885c70e56150c20b852f0d92092c302871b0712168c01e81b9101a0de42938397072a08c40c3861286f314a41d0820504060bd4309403d871216542da859f0bde16b41bc857f0c1e18341eb85d90a2617941d883b305b6036401e80b7816e0eaa2d1c54303e603dc1ed828701aa1d441d9849f0c0e06842d1826c8c0b14bc20b854307260f943168529040a080c30286648c5b14bc20b854307260f9429483c9040a080c19f86648c0b20d419f83fb0bf7048c1e8412d825a16542da437986f215fc09683d707f917b6081808f0165173626485668b8f0afc3a4418f831e171c15d852d0eea1b6a0a8c4bf02a1171e0c786e68b07191431f85d707660ec406c826b06ce1934289440d8d32003c00980110c09063e42887b1031e0afc0f9871b108619ac34686af0fd2191431f85d90bae0e2428983b107660d9c16d80d90e92167c43e857d0bde10341d5450d85fe1f0a249c10d019d0d2e0088612831f0aec0c786cf10921b5a0cbc26d029e068a0c7c8510f6209a42e382bb057e07cc14487130cd619b4358868d0d5e1c1c44486450c8e18fc32486190b2218b42c58611068e0f541f183e7031e016c02581970b0617b42fd82d30846054c10c80fd07fa0df434384b9085d0b4e389872309260bfc04e8219029621b439884eb09e21cd4395847b0f85063e1ea82bb0e0e1c4c15f8269031e0b4a1a3c3930e76173439142d38d5e1a34358866d0cd60f8c1f3805b037215fc0cb8748831f0d1c02687130b220aec38386af0d1a1ac433682bf075a07cc13483e700b6065c2ca81910b6a0864096815307fa0d2c0c7419789e613bc3988735098e19c20c8c595032e16ac002809e831f1c1c11d87230926027410c8191031e14341fe84fb024e1cd40f482d28a1b1abc34686b10cda19ac1bb83790e6a135c23d81e90a19222e278872a91131c4c1c982bb0e0e1abc346866b057e0a2413487e90526154c1ea83df09521cec3918839097e12e42bf87350e9219c627a872b0a5e11bc20b850508aa205c0ea81e9030e06d22e6c153043202741d145c790a200722c6c52d0c79007614481f3003a19142c88215013a1984249c7130e460e4c0efc2ff0749065e2ca87490b5621bc04f8087010a144c249826c803b1abc346866b0fd20f7c1ea82890aa60a4c15d82bf04d212d438983930e621cec391867102a6198425f85cd0afe161c2c685c70e9200740ef84f5032e064c395845f110f05cc2978885882e1152441c52b08b9101620384050af92206208844090ff05040da487d857e16ba43dc8750ea20ab243cc07500f2065a156c545055921de276870490eb15141f587bc8353107c0d4881690e7004c007803890e3115442cc443087e04ec42c486f8b6217040d1826d010a0372435c40f098221aa436c411099a1112435c467088121a6275873490cf1cdc276872c901f15142b28561101e0f3237ec2bb0df921961b8863a90c70e4c1f283a287230e4400348618d4a1a043aa485f871e17fa42ec41110b713043f74859839a05aa387c70f09d61c4242bc70d10ab13c4387470985761c22410c52b08a51ec613487b110a2208439c4853857e1d52410c2bb0d921c1c358866d10a613ac27887350e561e14297851d0a42092c1198231104202ec0c3830d0075214e33686b1055e1cc2428c2bb0a5a14f4126884f84a61aea423c52d108d213615d86da909709343fa48498a5a1dd2157c543055e0fbc1f687510ef6158a423c2530a791ec638986ed05761bf43d886bc908b035c06c857d06ce1d22157c5430ac215941578750881b103401e47b184ca1ec2326c405080e1d2a141c2830c99210e1ec871a90830db41b98324907f06cc270437986f60de43aa483d81620aa4111483b8602111241cc7230f9a1cc241bc1b3105e127a41ac07106e2129c31c81b4904311bc229481586e607b2409c12301e1201e40184af084d12b6256872f095e1c823eec06d07f50fe620f81fd0a510fde1fc806f07ed1f06035806707f51db627e849c8dbf0e5420e85288d1f0494060468b8832114a343c4630e4512b625684b90e3d1a0e33686b100b519c636b86f90dce19c43914677883a107c00d46358c6a19dc2a8467b874a04441d0467983fe0e5c29446778aa60a241ec86de8ce706fc24f4659802a07fc32c4671851212e433086698f36154a332c03b0072117231bc13d0c6d19860a987708cb302a432ac2250446072c0b646358c6a1542326c1f3047a054c1094643867e0bb231ec47d0a7d18e624e81c5094d18de0e0816a8c6b0f64377415182a21db22f1c54d0bc518ce2a287c0803719a400d46318cb218ca312c6570c61184e33686248c13199430946058ca21822300c64f0c09176e3308600870b19542ed40738a5e1f7201ac547070900b60128034803b01d4016801c8027004c03940118022) (ReplayFast.packedGroup 6 0x1ab424086610c9a0c9245ac16d044122ce0148148916307e42f448af827605b2456c4c30ac122ae129853e91530e6429448a784921e2a452c39b01de15341e648a3867e0f22170c2e10a512286112808d1011227e2b787a685d30ba40f6419b8472066c119489d81de09f2214c4af0851226e25e85508bf317e41be46278972189a44cc2e30605225e07783d088b7145c22d48958a5e14a2287c0af0745085e215850f042d224e1208222912314b424182510a75223e15081fb04ed22362a581b3094921ee1128221021e21ea444c1fb04420a7614e829f00b521f60fe8415044a08842208443021e0d7c43dc1cf00b521ce28a851b04f209fc08981c300b521be1b0811300b50e461c7839090db07ec333485b8a8e15942b082a50f2521462a18751056615922f9c6190b2217cc215484d82fe1152425c52f08aa114c186818700751a661c986990f91180634980110026003c30048458a4e146411842e7864e0b9c1914657821e02ca004c0090cad170600485c08cb7002432d45b5801216d2248c009092119f6004867c85b7002416d42af80120aba407c009101d210e004887a855b0024156483f801221ca41bc009106d20e6004883e80d3002403447c180121f02033c00900cd00de004803680d700240354039801200e201dc009007519960048664901b002440644d78012135a270c00909c120be004882e90130024404479380121e4a3c2c0090f091efe00487be8ef700243bd4633801218ca3adc0090eb51da6004876880b7002402d475780121d5a3a8c0090ea11d660048758906b044c083827a905b0d441a047f585760e123f6c1c1036900ae004802a8fd3070411347718a42088a336c01b09d61822327c0090986006c01c803b09da176c20b852f08b900ae27686650bb50096111822704ba05b2006c009006e00e43b9400b84921f12004c00d00160024318802b004a19b20c8c1910ee100ae015866c804b193c12980248e07152c20b8702851f12fc14785528a070484060405380a6062a028c2cf0596140c2b94027857a1d52012c051004e0094067402b909215b401547e78aa61eee32085dc8f63062c11c478d8542089a26ec1b104fd014e0eb849e80570144015802700a60e9426e839307e515062b884810a811e1e279859a8eeb0e4c1d3476f8766034413c476b8ade1eea3a5c2d9065d1c2623b87988e0706c424f46e989e2176a334c6690429033e06780cb023a04d236ac4730da7006c27685da8d9f11cc22a46a58b3218fa34cc37107a11a0e0aa87ec8cfb1334265805a8ce3097c333c0af04451986240832685cf0b9c1b581ec860f0c14183874a8cb70ac4159805a8caf158c2b082b105661dba328c6450aa5193616e81ec8c6b145428d827904fe070c15c462d84f2070c13f4605851a08f40a985fb8c32164421485f38a1e084a2f7c34900450a4614884bf0aa517a612382308b9b106420d86088b8320f43b545b58022004c01b45838e3a13c438f44dd804e00ac1d441bb826e06ec0d141398272055a25dc4eb09da1c9a248c4dd0f0d10be43c81530d450dee15d870685b7150c416418f847a1c1a00ec18f003a0b6c1bd85711099101e295846d0a7d0dee0c7837b0a9e15dc00e86e505b6093429686990ca213ac27686e30dc2105c239845508a6061c0c4830d061e124401c438b88f610443cf437b803a063c37482db0ada21321bcc46908810b6e00e86e684571f9c1fe40498a86173200ec049003a063c15d86cf0ae21b5415d86cf049a13b40dc86d283231e6c3f4412d8f360852024c1910a9e00740c780490aee0aec35d80fd8a5a094c07cc4810a7d0136296853e8093064407c8049006600bc33e83d90fd20e2432285d90755012607e84ed09de0afc275801d032203e412682c3051207cc11586450c7e19242c8858b0bae18441bc804d0716171c2e085f305b6012409642db87fa0dec1c4851307620b6c198438b80f601dc1fe437987b20132115c2690fd20a4c31a83df07b212ec32d86a110a503f60c7801d032215c434486c704ca0de207cc01d031e06442b8824d04561a24276852d0fea1a02024c04903e603f407c821904da05340d1422b849a15c41bc83ad09d613bc276804d857e0a240f981b90cbe1a9429685c70b3618f42f4878d0e3a054c25c822b0c8a18fc30c85910b1610bc2148219009a012c203886e86f314b429f845f0d56199c15f81f30fea18f4394872109ea054c20085c70b3617a411586450c32144c178842b071612f4011422b85121fa4149855307be12fc2c74191803a063c115837903221c22248c873040a02fc11943798ada1bf21a3c2530fe90b4e10282030c4908ae1158709003a08ac0c781918ae21cdc12681908457063c00e852d0ad615b415d86570e0a13ac38184ed0a861c043fa84170a5a14dc22a822b030e14a436f83970071077e295884a837314ac3fa41918a5a13b43fa872c807b17ec1e4401d8e2600f40c7854f0d5e1a34335857303e6007438d88430fd20afc31f85d7071216641d8858307fe1244391885b0e61049e260843e803b0eb436b803d031e153c2ba801d04761abc346857309f20a240f982bf03be1fa4322863f0c9216442c58611068e0f8c1f3868303720b4c0a98219024e166c0c885f7009603f41be83fc824f07a4358866d06ca13d427983fd0e56))) (q (q (ReplayFast.packedGroup 6 0xe7c05888130d3126360f783030f960f4402b805910262364091801507f601c40c5893f045e090418348938f0212141dd86c9060e143c389419b8a2a14840cd478186f61e0424288d705f6261c18382a9048226241cf82228f030dec290878106ba07bc1cf848511260c1a3c0c37b0e26121417d83a3060e14543c08949015200da4c5c3e503dd26261e4895d00de18ea4c3c203040a184a4c2c4bb1271260e2a68981840222e24bfc201112925f60d584a492eb149420f897492db07ec4b6497b8e621cac274873487730ee447b47bf8ada1efa4bcc2270442091405a49778222044c113494383f2250a36ec6ed11921b7236dc1f912bd0a1614482850db525d604d806692e70aa411149718aee1e5a449c2a9112525be39187390c4e1cd24b6c29d044d25761c9895d07990dee1bd86f892d7159c4b4c2a3054a0bf402d49678a9a1d744b183c892cb003c1b888978a9a0e6c44b492b8df21cc439c873512561b9a3f0c1ff0fc10296052809a92c718ec16f806a91b7236c36c49618dea13ac37b46a58d4a1b824afc2410ca921262b8884892bb03c41d1495992b215341e880ef0f81256e298852892b30e6c3e0495787320e6c03540f1811e03c24aac399073601a24a9c4ad0aa5254639584ed0e691c960ae81d0879f12b41e78724929f06b40a443cf8e6612ac39b43078dae0c1c37c43cb8796147c1e7494d803a252e37984ed0ded252610189430162057402d40f1820603c24a3c01d0df525162a2877b0acd250e15489418482088212bc2570ccd222e4458730927f04cc2ba85089077097441d493d84ba08823b2c41b0ec924ee275872692731ca4401c4f10e5d1026401871f08121c722edc41b02ba0524227c44f0a511736152805a805700ac27684eb0b9a176a49bc1fb0a9a127c262882f11c30a7447044a3824209fa250c4a30a3a128241bc54b106d228e2a4839911451d761cd875c926b0ac426d85628f1b07ec3c6469987261a6431d83d091bb056446e49338a4a0892498c163045124be3e58320920f103c483492d8406019a495c289104d1d0623b874092530cfc47b49278b6e164a46ac1110169090e0fc824311a9249640480b500aa05b2491c45503122312490c1c70101247e0b4887b0889155e1b085570ada247c16882cd021a099402d81c5023609ea48fc3610aae072402d8107106a09e40e982070102130c0db491d84c60b3416781e7021a016a48dc543094612740a381b49233092c3c44235830214bc11a42a985520a9c02d4915922a0f3248bc3930f9224561e480e70672016a31cc51f0a46129c31c887e9227094c128802c9057152c151882a922305e401c490f8a8e14a2486c2ab0a36145411085630f4e07341b084e49217056c2214909848e06e241dc159044113662b2856109b2196a0d7c1af00210e761ce82b1056620ea1cec5270a3e089c484839d0922159a484c5270162089a14bc299052e016a483c46b1189241615282a300b520ee291805b092220ea481c05b054621be0d3827680cb0194437487380ca21ca43dc06510f52226032888890b7019442d487d80ca21f2004c0650011196e032865a89230194248467d80ca19f2157c065055d203e032880e855b0194156483780ca20da41cc065107100460328010801f0194007401380ca004a406c0651019135e03284d689c30194270482f80ca20ba3c9c0650f251e1603287848f7f01943df477b80ca1dea319c0650c651d6e032875a8ed301943b4402d80ca00b202dc06500b51d5e03287568ea301943a8475980ca1d62480c065107e003c009801111ff00ec22b48fd80ca0f9c1f1805a91f7149c1ca8397044a056401b45c1848a02bc2e04429880610a247cc0650cb6158c0e6822686970194009834a91ef152424e48f58a2e1464476429d80ca0a722e0c0650cce08942e081cb02260ada479c1cf039a08a218ec473063923c60328751093d23be10280150ee6091c046865485b701941f483eb0cb60b6a428c06510a21582421c0650ada210a476c06505fe1cec21f84430cf60d840e6805a91d70dbc172834091d3006419d81b691cf14ac23a845491cb005c06048d982422362471c46b08a92386073827c91bf13b437248dd82f60672371c18908a91a9627886e289ef175c1d8836709ed1546352855091b71bc40a986cc91b3024c07845b580ca003c2da4369869e0f4c1e4810706b20fd21a7c369069e05c246bc7cb07a60f24083835d07e923560be823091a7043c15c48d184a209fc0a0818a919f0c8c1928357060520fe032883e919b00e401b82389197082c18348078916201a341c4b30d05116e032810300b5115e22d8456860f063400e403380660c1a464c20b0039218632f886082a311840a8488f8a8e223a446c41f111918be2a4862e8bdf0b642f7487f83ae21fa3f6c13d0fd9173620b85cc918f0c8c1b58326918b1edc46145038126140a461c065001e004c0088664907f004441f47f98a5a22da14dc29b0ff123060fc8230917f081c29448bd83f2228411948bb848e088245cc52d0a5119a61448668916f094c31e46b18512154a356c13d02d91a9e15085668d2706cc24f4605851a1814328466182f208c2326c175058d0d1e12482ca8167005c05940838ada2122032c6930d620194353807d8a5a0d1a032c6b1010601f4032844909da) (ReplayFast.packedGroup 6 0xac30484270866170404c854d11ee0f1c13c83cf0a36006a304c47b0c1109be13788168c3715341e882730949182621985c10056109c04c82fd045b153447b83c7045a0f3e10383ce845b08b42a6801b0a3609fc0d5805b021e1f041fd81250135170601580990a9a109c48a81ab0f5a15343ae83130c26107c41c402b8056222a2c1c2810b061cc43d88738818b0514062444f8a9a0f241e6835101ce016a18bc897062d00ae04c854d089e18bc381846f0056081c0d980110a6303b413f402b889e11ac04c8417084e1534298802b0a3623dc40b83510f960f1c0d5805b0746043c13c402b8a9a006e00d82090a51006e015801a8a6315343ae8612889f11bc21380990a9a1c4c34c80ef0cda106c103854d0d32039c17d805b034e09dc0e5844f034e0522274c51b040e1992213c0990a32149c1c9839b084e1f2c274888d119913a64498481087711cc4c2442788fa224a0bbc5270a4605da1e7c1b304fd07be04c854d03f607bc1e7835d073e23f414e881912d910260fd829504ad0f3e0f78099079e11bc04c81ef07260e8c05480b103f6153417d829d00b609dc0d581a70cd90f3e1c983a3015202c40fd854d05f60a7402d82770356069c18bc6e90c1107be04c854d062e0d740f7829d0fae03bc21d4177802205dc2e0431781320c5c44b854d0d4e0bbc22f85310606015c389848108e61b4c44687dd050210241e787cf084e186c32389530e5a1cdc27487328fbb07ec13b813d0f8d1f3e38e872109d21c7a3d8c7cf100d17064a780108a63026418b8897087710ec0fd854d05fa0a743eb80e712f10c5e0fd854d06a21f2c14e843b04ee1f5c4b680ef08b606ac0d38962813303ac31d80990a8a262c2b085670a6214dc2b687b110160c0c1c98863062e26542e0837107f6122409282328f6302642a2863b131603ac2b382b30cb60d442b0856b0a6211cc3d885bf0bd223641e8863913090266075847301d6120404c472580e21f720d4c5210f6102660758487129a1fa404c82fb01d6121c31d8259055219640d4839f11fa08a40ae86d283531fa404c82fb055203ac12c83930746143c0d480b101e2016c29082210382071c165872500fd1fa60758487129a25c407541a981320bec1c983a30162016c05485c103521f023e9c1890461176e1e18232813303ac31d847309020c0c02b87cb03de1f4c28b851d0a460f241e885db0132204a3e9c7cb11ee261231dc47d01d503c61c989950d3218ec03780f08f7307e412387b90a5204fc32a47c7844e088412f80b48f63149c1e8803d0ff51e061f28712850b155414286d90e8e1baa0cdc28503361b623b6c0bd0b69031611880c504711c0641f85b5045d19e637b88c90dc9189e0498036835f06bc40b422d8a920cf424e40eb81d60bfc38941e1823203720d1c1a304d9066e14686ea8203041408040eb81d60e4c3e585230336151424e822c81d708b40cd898b0a8a03ac0f082fb0ac225142bc43c3811a00da116c0eb130a066c4c5854501d611dc2b085670af20aac15a419b833615241e18523072608b20ecc17d03b1176e2a481ef06061f2c02b805913210f0e07583c308ee25422e0c98d07451226102892c88bb12e435843c3833603ac244845d0b820e7c47e8489082e152418383c30c2607fc40b81c30fd117060cd80eb0912117417d85c1060e0e8c05480b10f8206a402d45c1833615241e680eb091211741d1895d011e0484039806688bb105c3fa422d8f9612720cdc89301d60bbc22f822d03360f5423b840912dd066e387819b062d100e0b1822083371c3c23b83a312c20aec1ff85150a42066c3e3808d12210ffe43b8700845b03ac177845f0e2608b418b83d5073e23f41ff801d128e1bc437a86f70806189a1ffc45f09120f0c4b7861307fe14bc33c43c383fa176c0ae845c862f262434c8781074508b615a8713062e12243b6839f078608b222ec1c3044d08b628a85210a3a11742e08659045a026a3b6c3a30152170628a851d0fa6199215ac01d12c103ae2e080eb13161db424282b48edb15242918393115a1f2c3b642b58b8211bc2a480eb131618cc2b381e105f6218c32d8995131a043c15a833d0352070c47885170a4a0fec03681250f6107864c5854906061f2c02c83c9007a078448d40eb8b8203ac29183930feb1f2c47b40eb81d61fd42428307090a17041ae81ef11fa0e7c0d48975102e14944af49758382250a392c0b101520aa402d872500cd1fd62e085490fea00f419c84850f960e8c18380b10152264a312c28904d9078603883fa81d71704312835d03de0e7c47e831903c215d407581a90a12019c0df8817017e25d20f0c5750a1206fc0f084a1067a263a312c4850c491f262a4803d067201b407587c9024a026c4c3893e81d7038c0758993930e016a312c5c113260bec1d18625060d1fd62e0854913260e8c4ca833d07f62572312c0b10152016c0d487f50c4926561e4878107a1264e2a483030f96015c02c83c913230f4409187fb11b21274250851710fe08e24c7c00f069526362a483cd12ba116c04789878352019a2e0c5c111270e4c3894183846608c401b81830b6917062e0837b8c660dea3c0c12301e117063c08893063211bc242898d05f626444c78987060e170428749918df20dec120801c931f261c18386590f821a3c117813b044a)) (q (ReplayFast.packedGroup 6 0x16760d583128b3304941fd402b8056254227ec7510acd0f1e1e384c38e0a0ffe15d86f6878f0ffc27682bb0de50e06073859d00a10b6e2a282db10a1052647988fc827f06cc0a4410b8212042c1114087810e027a04cc16d027e04f404c437b83e616620d2c1a504ed00ae242802a851f080c33041ad8d061614148410f87260e8204cc54900a20ce4252405183f6238402d402b80a200ac26d875b09fa216c1bd40519116014437c802b098e20bc00e86090e2501464458739005612a436b83c70e461cac263882f0e261824373861b05e20144383402b8e56026401586330e0e0a3c015800909861732015c02b111501462c2874c80570144183802b078e01440d6871280570144389854900121c1c15d86f90402184c392802b07f603b4418862d11fa0ae40878774805715d419e8381005612840df893e8c270e4c2a482a506c6184c2fbc41d12510d8e20f82071071045e08b83fc80a300243898363069617dc37c82bb0e0e0aa40fc8241107a0144111807f023a2524036862e8bef0d8c2fb428f85761be20a8c1510b0a0a3a317c18b045d186e2a480e705321f6a304c8fd0bb70e4c05883a2835b0d8c2a4829708f6176c0d686e90a4a082448b88f7067e1f022fbc1fb053a11ea1b1c4c506720e0c17d83e306c5176e2a481ad11f9130e261833907060fa41b145cd840211ec41585cc8b83196c2b3447b8a9211ea1bec5f706f911ee13c827701ce11ea2c1c41d0c8511ee0d5805a889f0f7c44d443983821ab2219c1530851109e02c891e877f02a43ba43bd877a0efa1e3c47b12a10efe0b4875b00910ef626484110cb60ce424e43bb817600da1dcc71306961b221dbc1f9088a089428b8413082a176a1a5c3930e79014e0298816868f0e6c3f840538282014a075c43901d50c6614b87da862f0a8c3ad431384122272181c6a702d21d6a152c20905490bbe49486d284e703bc139875c854b03bc3ae862d04f20f4c47e811306a60fd2139c3d306a60a743eb426f8826105401b409989e21cc2004c0eb08e6002200dc399002603b41e9400980361e0407580090a92153404c82f508de1c3a004c00904de09cc04c839905ea235a139c01b00120bbc1c988fd06060f0431682a50a4a09ca181c2ef072603ac00483d301de25fc171841b0c250bbe137801b06ba0bba139c1ab04e509be23580eb86260c5c00480eb00360d7413783030732121c24087cb0a8a0f4c1f588990632236447b85bf05690c66075801b06ba09bc1818399062e0c4c2a2889913010c4e18b8481062615244c2431781d61c4a189c01b06ba03ac13782ef86060e6400488d6855b1c1c14686e684df09bc17b863a84eb153429383bf0c5909be23e854d0012006c1ae826f00b6039c089883504f2149c103820907a6258c19f833d0362019c1a5426f803610cc23d826f12f503ae07582f5013103ae00d80eb130a23f413a81ab0ea503ae24080ea828725b40fd81c1028509d62a688fd04de149420f862d01de1b4a137c54d12fa06ac13740eb84ea153417a80ea84eb0bd400d83e505fe23f41c9800905de117c04c8275054a03bc3098207034e160c13b42a587a609c4316820912c509d647e81ab04e6149420f866d0c5906b614b81ab0dd205bc0d642738a9a23f4252826f878218b4137827a835b07a414b81d080130c5c189801b077a0eec1db81ad0eb609cc171848707720a9415a800903f2256a116c56d055906b618b831300360eec1ae81ad0e4a09d4181889907ea00642438055077206dc41a822c84e7006c1de83bb04e6026218bc481062709d438942a5840218b20d6c2f7035909d617a81ad803602641ae83bd10e60eec1db8275060606b423d846b0412081c3694275877a0eec47e827384e218243164271840e069c13f422d803214b4239818b116225320d7c52d1161006e00d82df05c623dc0d7843b090206ba0f7c1eb068d06be00d82f50e25050e14e8276818b21a4398402b86da142200dc01b084e02642a681ef035e050c015875d0792259c189822d0f960e8c4c086570a2e0312116c433130106b62198528805702642a684270036050c0d7886507a209c40d68765005626120d6c865045a09ca0a1c1af0036109c04c854d0286259c227820710dd050e2a68865007a12041398207028609dc0d6814700220dcc441898484e7219444b86d4845b11b418b41af8036109c04c854d04ea08b43ae83c9079a03b4139833d054a107c0d742a589020c6440b422d84ea0264399822d054a0a8c02d835112b108b6015827501321ccc213822d112e186c18cc4170da508b61168099084e15340f78351078e126c3e58297074609bc08786350a5109d621380990a9a09d448a81ab0f5909d601580990a9a1ba400d84270632225c1e886d30a56105c13a84a4863315341e3827908e60824369422d88fa006a015c481003700ac21380990a9a170400d862f045a126c1e882730941006e242862f013200ac2e087330036109c18c872c8e67153444683c7079d1cb639685170a4a126c44b88cc893714942a683c709351cb630d83510f96241430d83c70a9a09bc13f81ab0362016c14c810f0c261f244b2462f805602642a6862f0dd3081c3d4462f81321534317852504f219b607786128c5f170401580990a9a23dc1e382790c1308243e0422d8c360d44116401b88f6) (ReplayFast.packedGroup 6 0x73421f429d8cc61a14354875484e7197433f86a30ea909be0f2824382fa067a10fc415117d072e2b5821f10b60fac3c94199864a0c8c1ab817082cf0c8c17188ce82cb0fac3ad849102c904b60e58028824f184c10f4125825a1552028c81f10920142091c91d0aad026619e895707a10146028885680cb10e4447405180a6048c0288065083e06cc49b40658246059c029854d04de145c291864304de048c0288167083a148c28b805303f6153404c824304ba10740328933078616fa032c125001e15340778523067a0f4c1b6848304ba10740fd80650626088c24b83c30a0e06643b94065824a003c2a680ef067a0f4c1b686f5090601942838199035d049605f85be813304940348067024d01460b380530246014428b8523083a107c00685770cc21a0a006c2a10132167400640998eb61734267838080a3059c029812304de06cc139857700a21a0c02981fb0a9a24f414f875680a3014c091816704de06cc0ac815d013201441aa876684e706cc447426f80a6048c2a681fb0a5a168c0c1800c82cf048c0b3830284c701540b4876882cf11e402981fb0a9a091c296842107f2148c209826305fa059c21b802d0466140c13787d704e60a7440a838306410bf644484d505fa2012131c479048e10841fc852d03f6098c11943f98a5a091c0fd854d1302168c1198399006d0c0e0298123060615dc3a54303854207ec2a6824704420c0c24880e70fad0f062a6841109920c0c2228009088109ee1e0827a862f18b40db42db840208c2131c0bb04dd0136243804c8247048c40f421f8a9a158418b8562843b121c16d412380a61534091856b10b60fa41f589050f26158a092c54d067a060c3b3806a8247048c029854d0e1a215419e852d04021d9c0c1806b112e03bc41982788247014c2a6821d07f61c9409181250a5a080411988d104710876029854d0e1a2154296820103061b841b18630830710744544127907e16d411c405380a61c4a066c411024d014e39e821f0e1a098c4248427043a014c1fc80cd030626121fcc21d03f214b4029872504b20bbc4c2854903060fe429485bf083a04942da83c30a0622841b8863507a21fb41b084a0843b1a9c421821c84c7014c36c826311bd1d2e23e831e8cc309743be42438486198239ec73d0e25142e27686c684c7120400e857104c607ac285882307f51cf6386821f103a047c376454184ca150208fc20b0ae2224400e40cd807e121c42083fb024a047c066473386b605c2396c3830f390e062a483808e5314b43dc40f5802a03d2274c20909d1155e2ab81f08dc31534152455f8a5e1b821c0c38100b503d648180f489d3149427445578abe155a387c05911f1006e2a6801a828701640a140f1873e03c2334c1f30cd116762a5859c8dfb14bc3e940518a9a0142312c1f30c491bd64b288a48dd307f441d46e188361f4236ec40f11c51b4e2a188f08d5b107c41b463b882a18ea087c3e5021d0c4e2a683128d4f15143df46598a961ba21e7c54b079d193e29687a48c7301c447445cd8a8e1a9a1a4c3490e950b7e16f882c80cb073c03245a580ee01e41634535899222021dec0850345099e2a2841109920ef4220404d84ce0132273c52d115510d6081878288630d5421f44278a5a22dc12c852d05de26142a484110fed10860b0887c876f104c21f431f8a5a091c29d40538e1a014c40e42ef83f20e6c1cc88450cae2022081c08f020602d216dc2670a7d014e0298571043f1bf437640538056169412382510db900ae015847d0056121c10f805309da0074379421f8056121c029802b090219e2029c02b090e014a10ec21d0a8a08b42b6825910ea0aac3d3890d0eb61ecc048c1cd11e6024411040eb89d61bd2029c02b01d6014c10e898480a700ac07582db0a6e15140fc86610a460e6c1cc80530c9e133c31c887a843b15142b589350eb61362075c0eb08fa00aa075c0eb0de600ac10e82ef0dc10876015848701d619b4394821f043a24ea048c09101690bbe24388c8843f1c34075c02b090e19b407584ed0cf1087633683930056152410e800905f60bd427381cf039a1f8436981fd07f214d443d421d8cda1524015839306960e841d2802d07c623f4054821d0a2e146c29a821f044221ec0e185cd1252129418f833d03d9087e0e6815d05dd08761c983a501520e8447e854907f21b4c20e86df067e24a410e821f07a6072429e811b059615da075c6ad072600ac12381f9084203ac1db842711fa0e821dbc43508620eda210c02b0d5a19b40fc82470a5a0e4c387842100121e941a583a1074a1e5c32c83e30aee252411980c10bd307e4296806d031617a2387c3930a92121c33046ad805611f435646d587861952029c1f90a5a152402985e88d5b19b40158487030613b44014183830615dc341c5490a5a198412387b307360e6445e884502761b4a0c1c2590a9214b4330839b07321b4c0c188bd0c7304ec422418387320e6c0fc852d04b21d840c1833d03f214b431c85e88cdb120401546618a5a190a32bc13b0071060e0fc81828c87091c1fc81f90f7214a4119841d078518ee26f815f08890ade3ab81c3056d18d612a89728c670924244823083cf079c16542a587360a92317c51b0445160e1cc85828c3726543ba46138ea20fac2a287590ac918261d1810f0bda1a622e6c34f0939)))) (q (q (q (ReplayFast.packedGroup 6 0x143a09ec87f094d023e47e861a80cb11fc3cf4025804a023c03282a1072e02a43f08169101a0e8a047c547054207ec110813c801b019400b801500360e4c1ab88a5112e0efc0068864804b019400a81fb0542151c01a808f02860092032c22103f60a842a38065027b091c11181030fad019609e85cd00ca1244058878d087a0ea2032c1c1027a17340e2856b03f60a84447806500b6139405881b3004901960e2822106be0d6c08781b7005a019429b8326838304f42e682a100b20c5a09ec1c5044207ec15085470ab209dc09e880d038222ea09ec3f9027a070412f82f702220c9411184130a6e14cc170843e85ef097c05a805b044600941ae8537076d071617b81c486af0f9400d42f78542151c2b1856506c20bdc0fd8015064a016c3eb808f0e1d0c9602a81110049071615085470ac615941b082f703f609dc0e2880d00b60fe4088813d0049097e035806900ce003a110c52d03f60a8412f8223014202ac436801b0a8e08cc05e80f30fad01960fd82a100ca08820dbc1fb0542151c12e86e90806088c21b80a90162133c3eb80f300da06dc4474317848e10da17bc2a10a8e158c2b28491020e1f5a009c4b9103500462a182f6801f003c00880130a5a16d441f8773081a1c0412888c90eee0e12187c5b5107e263c3008253045d0c2e02a81ab0da50bde2b7882885e714f429f84830aed0b2629687aa84c717ec32841af848e101a046c655011a0c5a052c1f9048e06bc2df81870daa005c347409588ce08d41e683d106e2166201dc03b08da091c210403b881e11b401d8017109500ee236840f0a5600ec05281ff0a5202542df40a5881e11b4295803b0a3e0b2413180bf0149098e207846d04c6135c271805a859311b4207852b0076091c20781ff08da14ac37e88c4814b07fc06f80a4848718b44698278834f081c0d342258806016a10ec4d30fdd027617f873b0752148c04e84430296086a0f3c15308c612e42fd41e38ae21e420bfc8250e29059e296821d02ce07e4129852d02fe005400c87110ce2211c05782250cae0b242bb417f884607e41298655015e1c420b3c1670e5e07e4129852d084601343d9856d0e0a0aec37b836310560a8445a416789160a6c4c2415982ca0d0a05cc64f017200fc13080cb015e1c4a061c1310b9502e60fc81590172030c242881e82b3098405788fb074a18d41ae850e818702f4130803f0186121c0b385b5061602ec0ac416784c200fc0f140c384c200fc05080ab018605fc1e1816706460c2c2da81e383c6090a0bfc01902b1059e1e182f303cd02e6130803f08ee23740bf80b90b6a0c3c2438323015e0f0c17b81670f3102e623b8261007e237405c812f00ce172c18680ab064a0c8c1ab81e78552079c02d417f82fe078c0cf448784c200fc2e58325064604c41ab82a91262016a0acc03702b205e40ce44678a421e2a22cc47d11e910de0fd8223111202c40e6805a88631be433486e681e315140784427898e19cc28240dd81ba068a1fcc9770f8d0fd6207846708a50f2e06e813704d90f1620d865486d307e405e836887831cd434386d6869f0d3c497402f805e16ba1c1c41708ea21321c0c1c70a0d075e0eb827684df093c01f826e83cb1a5c217869483b307940ec437388fe242a17ec46b081e0bf21a4c5ef0bce0d22176c30d05d90db6405856686d30914119415f882a057c220434b8e621c8c257873886430b943454149883214a209ac5030471043611e86b4821304d4084810d074500261c9850f015e097c0a4825f0696002429f431d88fa14e218bc9250ca90a6e12f81b88037014414d841708361064292801b0a9a1c943e080ef04f90c4e0368067041209f2175c3fb054b0dcc229429b80361534028852b1306149c1e2829b04fe0504367429b93060144295847300e109f618b827e83ab075c22a41cb8356131c24f41a7834e09f20c2c47300a101c61cc839b0075006e03881cb0dc20144236852b030a1edc00d4185883200e620d803911fd006e028846d0a56006c10381848037072c370805108da1534295803b07320a9414d82e500360f4c073845507ea07541b083590a0d00ee01c803b08b10a962a683c908a60b9401d429b80a211b4410427b861e0c7210fc36f0abd056e2b6829a824f081c3b240718a9a014409380710a4a106420d806b01de0a94452862d0eb501c6093807100de014429584731189049e093854d00a2056c370821f0a46106420d88d706d20baa10fc15b0dc20144295847308a60c34274827a82b7049c028815b0832106c20b821f07d2262c0b885e305d700ec18e421f80a2105c20d84190a46153445283c912ce00ec1a7831c82b71534028815b00a214ac4528473043e149c1cc827b8cca06162a68455030a05042988900843f153429483c9043e13a213ac2510f89087e1728452824f014409386e108d2103c4254177861a0bdc2c1412780a214ac093806f00e2241a0b2c36f08a5056e3ad827512fd049e0288469081e14ac0ad81650782049a0b2c469081e14ac0b2875b05fa09d417b84e9121d05962a6817701ce12444b5843e824f153409384c90a6a0bac2ae863704f612920adc40f0a9a0594175817701da039c461849102b610fc10f896685d713240248969087d05de1e582eb06a210c20adc06d00e225540ad81768607142c36142fd8886) (ReplayFast.packedGroup 6 0x32a087c0a90f15041625b84af04e5005e36284af0d81005600b81210029005e3138121002d040e0a7842a81e711cc29587e50fb101f60c38230804f1ae403e802681e304ec0b540278dda193c01387f901e20bfc23e802d05920c9c191836b01e613fc174879e81e70bfc39981710f3e111c02c83e681e3116418e40918826019a013c94b0a5a078c296894b017e03c44a586f3017e1bac29686fb0de211840a8802701221bba013c94b0de61bb405f86fb0726009c33682c8804f1bac378815108c20634329869b0cea1b6446d819b0c0a08f425e80270b2217cc3ef821a804f191414984f5004d03c636680ef84a20bca048c09101d7091c3fe4091831a1bec1ec86eb0de21a6c33a86d911b6066c1428605047a01a4322863f097a14440fb81f50b2217cc2eb8091043503a60fe822681770e740b0809881370bd41d04037806e02ec04d40e5830e038e04c85288123007c04840df816a0c4a067c12302b502a63a0809681330e5404c40978406025a033c0a900cd030607280668177037c03340b581d2019a051c0a300cd02860508066814b03bc0334099872e019a04bc20500cd005e00b80f2802b00540794095802a0302047c03f0e85014e02686c6801f19f40078053011e01441ab85da811f014c0078549082214ac2348347011e09642108096811f003c0298469099213042bb831e80a7003c38982ff0771003e2088053001e0e4c2668095011e152429785a307ae019a007c713012a1bb400e84c10992014c20884cd012a11a429580990706003c0bb852b030218cc1b940998a920cf409e823680a7026404a80528133133447e83930e75023e1c98549067e0be4047409782ee019a04ac0950cfa132c10080e70a920d8c04b847b0226026204bc0e70a920804184830f1062044c13f849901c6225c0e240958cfa039c1e785490cfa039c19284c90dc2019a046c207041101c62a5898080130e4c1328143001202bc153862e809b1fe4390804d02ce1b92026c07d009a082c03882650a5a2534100808d1272152c38886df06c6019a038c0710a9e024e129852d0ff902461d983b101f60b642bd40718e6e024437280710e210246382822107fd01c6105807d0a5a094c42387a50cf2080404689390402151c29686df00ce01c40d9855b04ed023605d823280e319dc349806680d31e841094057872623f41d083a30d320bec22d403d815e033a01cc5250f15003600680390eb600f403482b100ae058c12e893d045207fc46a4057801a0144239803d005a003401c875b00e201a41588057017e0144295854503f214a405a8729014a23bc0818451069e0f4a038c03907d21d6c00680510a561514234840f09be10fc0af80710a52023404882dd08a50246038815900ce025c1e9408d8e4a0a94187845305ba1222034c069017e003400d84c301d603c4034800d00a20aec128878b0e820b4a034c03907d21d6c116856d0ef6072412682cc80af149c1cc839b07f205740334039807200f6006807d00a100e600680510072024401e852b002e01a41cd8015048e16fc0468093012900f601c839b001a01442a28057007a0f242958473037e0fea02bc057001a006c01c8017017e01442a2810506860dbc15a84750302115a082c35506d9024601c800d00a214ac2a2840f0b45015e01c839b001a01442a2822d0ada1594407877b0ec60d7c1ad803d04f60fea01cc039001a014405a8057012211a41c2409188d202d4295854500e200f417583c880af02fc0068051016a00e400d854500ae02444088567020a0f441cc806702f60ad2048c00d003602fc02b8051016a00e404882b4816b106420d8066812300340288475003606a429585450a5205ec0384057807202fc00680510a56006c2a28057016a06a40488185021d015e02b88110b81043e0338399029102462a2800d05de014201cc00d00a214ac00d85450122159c116810f0072015c19a880b016a019c0348127030b097439f4127801a0144295810f007215140488567003608b4177880a821f00340c24091817e0034028852b0a8a0d5401c847508d2139440881cf0aca14dc04880f1817e003400d82b480730c8401c8158801b003408780f110c500360068435017e15141c982e3024e2612171c54507ca0e4c1d088630146019c1718980886b0f941c985450c11103611e874f051a079c322410d8d76043435b417b82f6239a05fc481017d102e11982310d1e00540c5409b8136019a05fc52d0ad614e201bc0bf006d101e17c84448807105c44a42df8a8613f2055c0ab0925059624e816505bd0f9e20a816a8787103c3f541fd83fa07fc03343bf8b421752104c20900cd0ede3dd82c6870b005442543738a5611dc12885770a750d0624f84a706aa0d02184c54b09b90bbe12382ef06121ca4052843486e30d4c4754123852e15b4091435787ce0142053c0a700cd042e45188a500cd01fe085807e864b0e643bf4317902e23ac25042f78816217a170c397072a019c29182ff06e50a861cb839500ce0584286425f89d61b120b6c1cd02d9095620b835511d6114a112c39b038b0e6403340698a4a07f40ff866480cf019c034406b84aa20f4154822480d301ac034830e81c7152407183d0838314bc0c08471110906fe29f8913108102060df8080836f147c1d083a305f602c402d414391fa)) (q (ReplayFast.packedGroup 6 0x1d4000874881bb01d4000859e819b000403a859a80c701d40008062809f000402740a98002164a04ec0010afd022e000858e8103000403a84b480f7074c040407580ea1a3203cc52f0ec2248a03ac0750d0211cc29588ab0cdd01de3ab81b3056d01d6346807509ce19ba03ac68d09da120434440618a461054209815e80bf06cc0d580b501c20cdc02d405d817e15bc157871280a30aac2b140478e3202fc38d40018d5e00043278694808b106c0af404381220e9c18082f90cb603a201dc0c100b5006e20b8708802b02a4453400180021aba007c1f905562502000c05d008a017c02180470002218400786b3017e13b4355400f8002003c355805d008a017c021804709da2182007c00f10921a72007c00f0d2e14b412380f8801f0174022805f0086011c0008861031a082c11e828d0b4a177c2de800f04e611840f2400f851a08f42d285dd0c82177c2c8854f00021d1c1ea8479013a01440bf40018d5e0004022804700ba017c021801504e6003c0a5829d0076018423186ab017e1acc08287d9017e1acc2b881af0d3a006c34b4061808a017c023804300ba0a7443c85bb0c2e10a435980bf00a500ee11d81b8802b005423587f2802b0054022805f008e010c02e8001053a13ac35540158a5e11ac007840f031a1abc01d845510b204ec21e8315070205aa007c6af001e1acc05f86ab0002000a007c00f00021a5c022805f008e010c02e829d002a006c34e852b03c6014a00dc28d047a1f9c2d2401580be01740238043095204142078378801f1abc0008003035e1aaa001c4f900a50006357800105361a42000c0610d6601e402f805d008e010c03d804500021aac00182730972118c27d80610d661a5c00086ab008a011c02e805f0086000c13981530d5e14ac231807900ea18ac31485bd023e10bc0ca869b047605cc16d4003819a018435986970006105c03c807700360054140800f0882070c254867d08aa21fc14c869d0aa608f41db4015802a003e06686970006105c0c68441001e095406e84a6802b000c20b8455082e000c0ea80cd028200542a587db082e114c045867d01820384188830e8117152c223849d05ba0d4405288ea802b05040da84cd08810006066800110d61a8a000c0010d2e005400dc52b0d5d005603086b3000622140b980ff002a1a74146808a802b01843598003110a05cc07f85bb023e1a6c100854b082e1f6c357801b049a15c43c481010029022e2c385e1047a1692000c001019a1a5c02f805d008e010c022886b04e6070c001852f110a21fc00180610d660a04297888502e603fc2dd86410d5e154c25480730d3d000634b80610d66000c20b805f00ba011c0218045011609cc0008137110e03fa09bc5bb023e138434d4001808a011c02e805f0086000c045827300c21acc28d85210bfa22140ee82e502e6023407f869b000216ea07fc15300f201d40c9823d0d3a1abc2a08690819b000c20b818d0c6e03fc0b78029027601640e6831708ad022e260808b019903fe34b818d0c6e03fc00184170d5e14ac43840ff887a063420b849f01bb152c464869a8117105c24f8817094214541a888eb0bf9018603086a300060634357854302b214ac20b84c9087e150c133816480c3000c357852b00c208ec29f406180061abc29585d10d3a018401282bb0d35018600186af0a56174434e80610d56118c2118543082e063403c807b0d2e07942dd85870b7a17242f0862b0506169427d869b050212a4185856708a612743ad837080c302fc357400388e61aba000c641051215541f086410d620a242aa834d01fe06f4010811f0ba607cc2c085930b2e16cc2db85c31192063409c85ff000204dc00180050279000e07f86410d6206f41448555069a047c01085970b86164c2db85810b66174c0f981570f9a022c0d140018002018400181570ef21f3406e413d857e0f2a09bc0ff0c821ac40de82890aaa0d34010811f026e04f207fc2bb0c820a242aa86b1069a17240f98219003e03fc08f81490afe173c0b38800829305740a4871282cf232c11f414982ce190435884a90292057425b838b0e6105260f986410d62005c24585c9051208640ae87230c820a242aa80ff0d620d3400f811f0ba607cc148814882cf059c0ae8734829316042cb85ab0b8605220b3c2690416153c320815d09f21ac425484b902ce24ac3918307082201920b3c15d0e25022e04581e0826f1904144855507ba1ac41a6811f0ba607cc09b81390bfd04de1d78391026e189209cc1bd124e04e20aec64f1191047e08f82bb0d39047e34f86af0c82047c35582890ef21ac441386a1095212e435483930a921a8c20885f702b904e6212813881670bd405983a482c707e44a040b1816212420b0c52f0dfa1db4119415f81460e920aec097117105662088535099218dc24f40718a9601c4349809880a7014c4c2852b087614fc129825e82171524296820103060e4c2a4852d00e20f5c08580a509360f420a8c5ed0485052604f80050779006e2a6801b0a560e4c2944091901a0ac41f7880d092205a404882270a4a101c0fe4091901a05a41f78491073e111431d80908287153413f413d87ba164a039c417040201c42a58703013222340d9821f061e128c03940178a9e12b41a580fd002d049e16381db0a1100f612d803c8247091433341218146) (ReplayFast.packedGroup 6 0x216002866a810700143834073800a15e2037c0050e610166002873480af00142b94055800a15d2029c0050e71013600286e680830014364403d800a1caa01dc0050e4500ae002871280530af40664027800a00f43644021811a02d2006c49f00761272004c1b103b1001601080410a5a09340f1863d0372020c0048003000a0154026400580120104126852d0c7a00140138171037200740fc81e3005200640af813b028a05044a18059046602540378053068200340db4009808209342968005004e05c40dc801d03f214fc004802b0e4a102a02ac093000a009c1c483d909da13bc32f871d0972004c31f804b8bae0ecc08080d904d604142a84041800a009c0b3852d0f5612044848005078d00b629280a0805307e4296865502ba08ca012c41d0939007e24e8745066e19ec02d400d86c20d4c25040058a5a080401080050a9a0e4c00686df02160f5c00f88fc801b0014006802104a6153401282010a5a0e4c2948147028a04d40a14025801a091c1298021000a0e4c2a6805700aa02cc100801f814a18b2006c64f000a0034100854d004214b41c985290372015c02c87fd05b60a5c0904005800a024c01080bf0052007c06d8052803f0014049801f0052008410080cf004a02fc327816f01360444151854709a206ac0e881a5008100a600280930a8e00842968201003e038c207858d08fa05aa00fc0050126008410080a7003e03c4016401f8c9e007c0108201000a024c0538025017e014c025812d0052015416f404b883e03da00fc005030e0d8c0888092800b0014424800500060f64296824d0f120b0c010820104d2014c1c4854b0dbe05f431f85550502196431387da800b00142a7801f0aee211c181401f800a008400f80fd0a9e14b4075800307b2012c352407186ea0c3a00fc021003e153c03980710a46152c2968201090222ac0834073905e00842a5852d04021b7c1b180e30182125c13f401f8a9e056a002c02101e2077c01082010a5a034c23680050a96221420b80e4800b000c0398909103618fc32285910a5a034c23688ab0c9e09a42eb810d07b200141c4817c800b1adc1ec828d003e021407986d10e3e0e2400240f382a61ad2074c2010a96100a069c54f01e501ce01084a900e6005a010c6bd04a606e4129852d01f2207a002c747047a18fc2eb84f3000a0ecc1d8808502ee034c196814d01d1007e00f80210435044605f898481b709d40bd40cb804e1be204dc80d0135010e1d38043060210f42e040c3813a17e2001c0030e3502f620f8692800f07dc00340b98f0a147410e401185560042055c2411181029e1f780c28137026404d80a680bf092c1008160807706c40d5805f061e0ccc31c803a80ff12f404e406d848207e4165807f023a01b43da822f0a5e0442047c11b03dd00f605c803d019501de055808f01b600fc05e8077072a066400a81ec81b7121406d408f825e023a07bc207027d03c6235840f11da146417082ff05fa11ac3e182a101e21b72053c09907420e8c17d80a700b500c6018844c810b1d1c3cd828d00d2064410d851103ea0ecc1d880fb06ce0212077c1f90805036e03b826f061d027e1658501059d012e0c0854f041603bc00e802701ee0434001804b0a960804083404b8e8e192430882bd0976052406d8005009604ac0bc400582ee169c3a386450b220a34042800503ea027c10a40db89ea13cc39340858e8e18fc2eb82bd051a05dc06e85b1023e0ecc04280da820f05441d18107074903de105810d0a9e060414683870a3e149c1c980990006007401382bd07b21d1c31f85d707621dbc1d9836701a205dc13885b10572021407b80db824a07dc06d40ef8a9e14b4077410786ba0fcc083875e8303153c296884f0ff9028620d841901420f120bec5d702f905fe2eb84f507660464000417d87620ecc08c83670001021604280fb01b505e60b983fc816b02d413c4177857a0382049c0930d9505ce1b280cd06f904860a281d70315024e049852d115611cc4248866822304ec0c540f580b60aa40888770815702b405540c387da20341f28547120a03d40d3406185fe01843f740ab84c2030a01ec03f04b602ac01e40bd807e093c03b830f02fa05cc02d82fb064e0d641d0408f817a023a03bc03f049e01dc02d88c705ea05cc0bc83bb024105ce0ce81c7033d01de17d837f064d011e20f80768007000c38c852d03c6000c023852d0ffa094c35f415b8a5a03aa079c5770fb1000e00184ed0e2e13e407940038a5a000c2b6815b004e1e540b3c64f0039000e0b3864f0e1605cc001817702f7080401285470a5a105c03980e309a2061c0d988b282ef13b438b41738dfe0aec01341718a5a1e8a0b5c91302b1059e3fc86be82b71c6c067c15b03e20d84067416582220acc111403181ba16e4018415f840608c20aec0670bd223920acc2ff06460c9c1b582e905ce23b2016c2ff0b1a1cec23e82e707520b84016415782320eca091c1f90245032e057825b007e143c47d80ca8297106417640c78f2615a440681e9059900b6063802c818b014c06241498cbe13c4331413d8e721f343914075819a022a000c07500020b02017c001005d04e603a80010f0d04de03a800109ed047e03a839080670004019410580ea1012080c0750002171a07fc00100ea214a074c0750af9001e03a800681c3))) (q (q (ReplayFast.packedGroup 6 0xd4011863f06c60264027807107c201fe1c4817e8047014c01a8085052601fc25e84bf09f201e41ec80230aa9013e257826909f20b0c1b18099009e01c2031c4f100c5013e03f83d9097a12fc27a80c3009e0384305811680d3183c03440258c8a18642198024808f175c0ab8136801f003c0234087801e033a02ec00f0485015e007805680ab003c02a4053801e014a027c5d7097a12fc1ec804f00fe17d4070811900ba05fa011c0a900461834034c4f50186045c07040238bd6100430b806905ee17fc0118103023d01a62f285c90c2e02ec108820f0bde085a031c00f080201340298085019607cc14484f5057e037403180e10b52170c03485530182098c322863f0376144c2c5862501f6021a034c28903e612fc03f829307c218fc09280690b1603ec0cb407f897e01fa03cc0f700e303ac0288011063101761c783d906620ed2028c0eb0222131407e404987b205fa010c46f093e109c28281d30265005e2548021002d011600a80d28087003c02984b908ba154c0658281013603a432c80f8804b0054049401181ce20bc012400f808a010c2b78049055600440fc800f0482014428a805d09a605a42b480f506ba0f0c002405d808a090400782ab0ade034405582cd03d222ba028c05d008a15bc064889f00a205941b0813480bb0114155856f107a031a024c043008a012405c802a80930114021805d009a00ec0668043008a0124065854700f1012602483890086011402e80d1012600d41bd861505e200f403880798f0a00aa038c51d0a4201e40204049817e010e02c809b00e202c4022800f02d209040fc82ab0a860124021809101a902c602c809b00e20344022800f055601642a180b1025101c602c809b01a2029c038802a81a30344022824903d615bc242872d0ef61daa068c05901a204a205fc0450ade03cc05f84db0f2603543de40b1848207e405880de81230114155854309921044024849d02ca0d4c09a40438122011415580430acd03b623b8076816302c40b040df848207e403686fd124102c620b8439093e02c40b640d1802a011204ac095023a03b41874037806e0fea064c0f309b224d406a4045808a00aa056c52f01ca114c462830d01bd028e0508041021e024a04dc4eb00dd001e0fa800680e70cec0904045810604f4022809906c601bc0688045013214642918187028611bc22a4045808a01c61b182011056026a022c547000a08044bf84190836042c06f812d0082042403980a30776011409780c9063601c2039c5470f1e0e8c48280ad00e5042e08581450f1e24120a2c10b0a8e01cc073827881fb03f4012800280e308044bf852f0836037c1dd823903121144038410f849e043a0a1c3630189028e051897e82830d8c04c40b1843e0772039c56500e6159a021c0b1008501ce3c980728277146414780988263144413583b282430bd40a54095820a048200cc019011a14bc0c382310472092c04a412f86a604ba095c49509e60cba012c0e7004a1ab40524025812e0404012412989da00f205ec0fd093900863818417012e02f424e8105020203f418782970041043614983e10455027e26b81310532027a01fc47f01e200fc0ac41078a5e248a01ac035005503fe0758128806b00d401d80f10009035608680d481af029413f40d5820e016a05fc0f30ac61584083877a80a315bc0284035884604ec05f806f095200ac01a856f0f0a151c065812b0ad220340f480d503e6035a06ac423027600d401580bf0ade12a4037812b0ad220340f480d501af013412082cc81ab108c09d80bf006a01bc095802b0f0a151c06584b30962021406a828709e603fa06ac56f095215a41ea87850a8e032c07984b309620214279848f01ae0efc06a412b80561e142a380cb01e612cc258808505020aac02681f309e6123c06a85d50b4204aa06ac0d504d904ae27984b30962035c1ed80fe806b108c05f802b006a04ac09f40a3883610640514129840204a2095c201021603dc0798129800a25fc20d8419014a09f4392811c81a313c401e4075825604a403a403580de12cc25884ab006a12340418085057a04e404583db02560ed42f2860d02f100d6037848d000a108c05f81410196020c09d84b3096212ac04280d1057a00d409c804d0072171404583db02560a2c07d83890762180c30385910b121f543264039809a08ec050803901250506134813e81af13cc24683b501ab035c06a8074827f020c09ec2bb019504ee0378059095600ea016c41b083207e412283bb046a103c016407d8a5e01f200fc41d003d02ee28883b0801b02f400640438176010a022c419008904d61d683f0825f0eb41a2412d875a0fda001c3d1000504861e48002823b0f3400140a5814a000a088c3e3000504361f5800281cf039c00140ed81da000a085c3e50005041e1f48002820b0cf40014101867e000a07ec339000503e6112800281ef0e4c00140f38a8a000a075c54d0005025e2a48002803f0e5400f407988de01e2006c54b0019010e0488042806f025c01b40458a460112072c52f0dc5038e242826e81b7152c0e54027804e00aa05ec54b017900e623880390f310366278806e800b001444540d3800a0f02067c0050279033600285948183001421840bf800a0d2a05ac005055902ce0028950814f001418340a1800a063a049c0050dad) (ReplayFast.packedGroup 5 0x4411d8007003a032c04f80610055001e01f802a800700f401d802b009a02140298011002e0284041809301c60aec06580d90802004427c82bd09ea0d8c07080dd058a000c00c83d90712191431f86490a26175c308800707620ff41958172802f00ec015804d010a014c0088017003a032c06c82c3080213e403c807f07b20e2402484bd097e18fc14980190aaa01a41068512802f121403b401180560004078802b0002002e01e885d01b10026278806f0822130403240018076000400480b30106014c0268059081a024c00d80c4801300ac01d800100aa008c004845f00a602d4041804d010a0af415d80cb00421d34322863f0c3216442ec800b00de0334279813901ba187c2d680110126054c21682130a2207dc00382d7016d004622484f9031a1192005c44909f2122c20b836301ca005c0014009807a1184049840100a602d4041804d010a13d415e82bb0016032c002844b0e9a0d8c00486450c7e17642eb800307b20e243d785130756022401740038132152c100805100220174316827900b6044c04a80030202041401b40238002015402980b50106013401d8085004600f402a808300a60aec06580210c0a024c3e2824f008100862548035082e152c0e080208047100427c84f5057a002c01480dd0c0a1d3413185c50c8a192c0aa814f02ea18742c48031058e0c140198075000e0e341ef8550801712f425f84a9057a13d4014807501c2022c00c810d0c960ddc2c481268003002c000804501650066148844f05260272000c02b00a6002c011844900c6032c006801f00de13cc01286450c8e18fc30c86230bae033403780cb08be0b0c026803b00a600540008093022a04640a98019085a010c1ec87ae808708040758349015a125420c81a101ad009601580530892018c065800d003e01bc01d87ff10360f5407b80fe804700ec01e84610126117c03b80408017013401d802300b202cc012809b00ae010c322854b082e0164029800b0402024c27081e700f60a0416682d10fb6092c08d404380a6016425c881b0085009600a80a68047013401d80530056008c22480630196003400f806f004a011e029803b089e01340158449001a007c03781ad010a0a4c04585f1103603ac0438281019a020408a801504021f6c00c809304ee029421981a105aa1854310812a803f13e4245804f0c7e0d8c04c8071002f0f641c48046801b014c2548035002e105c2a583d90712036c006849d06520ec42d086490aaa0a0413c801f0119018e00a801c80470134029803d00c6008c06c807f84d20b0c027863f06c6026403883d900fd013e40d8078804709a41618053010a)) (q (ReplayFast.packedGroup 4 0xc015854b0019000e015800300a6032c1ec803d00761004020803f05020e243bc86450c7e0054289400d806e006c3ed808f004d000e015803d001a03dc0108025005a00c4278806f0006145c0088033006a016c0f480448023025c008403181ee00c401c811100650036012800c804f006c3f18439008500060138000808b01b4000404382c6000201fc123000100e62878000806f1024000403592860002019c2a9000100c612b8000805f199c000402d907a0002014c655000100961208000804702bc000402183f2000200fc1fb0001007614f800080370a540004019848a000200bc00108de14bc0168369020d00562eb8130802320bc05e400d800207e4035811102761e3a003c0f70002025c0774003800207e404b83d70dbe019c36d40018006001c02680a3000100260a080e8800701040158001000e14bc001823b00b203b405384eb05b61e2402f806f030e026403983ba800300ac00380f10001001e05980038006004401c801100060104297823b000e0024065820100be246403e83bb06220fd2004c0630005001e0088003002a024c026804100a614bc224823b005600ec0a980630196017c16d8919030e0eec00684190622007c229806f08be10a42c280468007010401e804d0022000c00380a10126002401540078006) (ReplayFast.packedGroup 2 0x84eb00de00ac00180f10056000c004802b000a032c0008053010a0e2401d84b900260f6431f84ef0095001600380038252000602c8041002e00ac005802b001a000c00280010082152c00f8023003200bc014801d001d003609f8003800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471442 : (runProg 6 (evenMask 217) (s2471442,get4 s2471442 0) p2471442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h43 h44 h48 h58 h59 h61 h63 h64 h91 h100 h107 h112 h122 h127 h191
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u42 := (R u48 (R u44 (R u43 Z2224 43) 44) 48)
  have u60 := (R u48 (R u44 (R u43 Z2229 43) 44) 48)
  have u12 := (R u48 (R u44 (R u43 Z2230 43) 44) 48)
  have u47 := (R u63 (R u48 (R u43 Z2388 43) 48) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u55 := (R (R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64) u191 191)
  have u31 := (R (R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64) u191 191)
  have u5 := Z3893
  have u69 := Z3894
  have u23 := (R u55 (R u31 (R u7 Z1130 7) 31) 55)
  have u95 := (R u31 Z1534 31)
  have u119 := (R u55 Z2806 55)
  have good : Claims4 f s2471442 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 (R u91 Z1255 91) 121),(R u57 Z2490 57),Z3735⟩,⟨(R u71 (R u70 Z344 70) 71),Z1481,(R u100 Z2690 100),Z3967⟩,⟨(R u70 Z661 70),Z1736,Z2900,Z4096⟩,⟨(R u91 Z933 91),(R u100 Z2043 100),Z3321,(R u91 Z933 91)⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1317 u122 122),Z2537,Z3801⟩,⟨Z450,Z1514,(R Z2749 u119 119),Z3997⟩,⟨(R u71 Z723 71),(R u100 Z1848 100),(R u121 Z2941 121),Z4149⟩,⟨Z1004,(R (R Z2164 u108 108) u122 122),Z3386,Z1004⟩⟩,⟨⟨Z188,(R u91 Z1402 91),(R Z2589 u122 122),Z3874⟩,⟨(R Z522 u107 107),(R u31 (R (R Z1555 u23 23) u27 27) 31),Z2780,(R Z4025 u12 12)⟩,⟨(R u65 Z830 65),(R Z1900 u69 69),(R (R Z3104 u108 108) u122 122),(R u65 Z830 65)⟩,⟨(R u70 Z1089 70),Z2311,Z3519,(R u70 Z1089 70)⟩⟩,⟨⟨(R u7 Z292 7),Z1418,Z2651,Z3928⟩,⟨Z609,(R u65 Z1675 65),Z2800,Z4057⟩,⟨Z880,(R u70 Z1951 70),(R Z3205 u122 122),Z880⟩,⟨Z1193,(R u48 Z2345 48),Z3617,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1261 121),(R u57 Z2499 57),Z3756⟩,⟨(R u1 Z385 1),Z1488,Z2695,Z3971⟩,⟨(R u70 Z670 70),(R Z1769 u36 36),(R Z2909 u119 119),Z4100⟩,⟨(R u91 Z942 91),(R u57 (R u43 Z2076 43) 57),Z3339,(R u91 Z942 91)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1321 u122 122),(R Z2563 u58 58),Z3827⟩,⟨Z457,Z1519,Z2753,Z4005⟩,⟨(R u48 Z749 48),Z1852,(R (R u121 Z2945 121) u122 122),Z4154⟩,⟨Z1037,(R (R Z2169 u108 108) u122 122),Z3415,Z1037⟩⟩,⟨⟨(R u6 Z261 6),(R u91 Z1406 91),Z2594,Z3878⟩,⟨(R Z575 u108 108),Z1626,Z2784,(R (R Z4029 u12 12) u60 60)⟩,⟨Z840,(R u6 Z1912 6),(R u121 Z3148 121),Z840⟩,⟨(R u70 Z1099 70),Z2323,Z3564,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 Z309 71),Z1428,Z2675,Z3932⟩,⟨Z618,(R u65 Z1682 65),(R u55 Z2807 55),Z4061⟩,⟨Z889,(R u71 Z1988 71),(R Z3210 u122 122),Z889⟩,⟨Z1204,Z2363,Z3633,Z1204⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1275,(R u121 Z2519 121),Z3762⟩,⟨(R u65 Z402 65),Z1499,(R u55 Z2712 55),(R Z3979 u12 12)⟩,⟨(R u70 Z677 70),Z1784,(R u57 Z2928 57),(R Z4119 u42 42)⟩,⟨Z966,(R u57 Z2083 57),Z3373,Z966⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u91 Z1370 91) u95 95),Z2568,Z3833⟩,⟨Z466,Z1525,Z2759,(R Z4010 u60 60)⟩,⟨Z777,(R Z1875 u5 5),Z3083,(R Z4159 u60 60)⟩,⟨Z1045,(R (R Z2297 u47 47) u61 61),Z3443,Z1045⟩⟩,⟨⟨(R u70 Z274 70),(R u91 Z1410 91),Z2636,Z3908⟩,⟨Z580,(R Z1637 u95 95),Z2788,Z4041⟩,⟨Z858,(R u70 Z1938 70),(R (R (R Z3179 u58 58) u61 61) u64 64),Z858⟩,⟨Z1105,Z2327,Z3589,Z1105⟩⟩,⟨⟨(R u71 Z313 71),Z1460,Z2680,(R Z3944 u12 12)⟩,⟨(R Z627 u69 69),(R (R Z1715 u36 36) u42 42),(R u63 (R u55 Z2817 55) 63),Z4083⟩,⟨Z897,(R u71 Z1999 71),Z3308,Z897⟩,⟨Z1214,(R Z2377 u112 112),Z3661,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1294 u58 58),(R u121 Z2528 121),Z3778⟩,⟨(R u65 Z412 65),Z1510,Z2736,Z3984⟩,⟨(R u31 (R u7 Z700 7) 31),(R u100 Z1837 100),(R u121 Z2937 121),Z4136⟩,⟨Z978,(R u121 Z2107 121),Z3380,Z978⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u91 Z1374 91) u95 95),Z2579,Z3861⟩,⟨Z501,Z1533,Z2764,(R Z4018 u12 12)⟩,⟨(R u1 Z802 1),Z1886,(R (R Z3099 u108 108) u122 122),(R Z4165 u60 60)⟩,⟨Z1057,Z2304,Z3501,Z1057⟩⟩,⟨⟨(R u70 Z279 70),Z1414,Z2644,(R Z3918 u42 42)⟩,⟨Z599,(R u1 Z1647 1),Z2793,Z4049⟩,⟨Z873,(R u70 Z1946 70),Z3198,Z873⟩,⟨(R (R Z1158 u95 95) u119 119),(R u48 Z2332 48),Z3610,(R (R Z1158 u95 95) u119 119)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1477 u95 95),Z2684,Z3954⟩,⟨(R u6 Z635 6),Z1727,Z2859,(R Z4087 u60 60)⟩,⟨(R u91 Z926 91),(R u48 Z2019 48),(R (R Z3315 u112 112) u127 127),(R u91 Z926 91)⟩,⟨(R u121 (R u91 Z1246 91) 121),(R (R (R Z2431 u107 107) u112 112) u127 127),Z3690,(R u121 (R u91 Z1246 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 (R u91 Z1257 91) 121),(R u57 Z2493 57),Z3737⟩,⟨(R u71 (R u70 Z345 70) 71),Z1482,Z2691,Z3968⟩,⟨(R u70 Z664 70),Z1744,Z2903,Z4097⟩,⟨(R u91 Z935 91),(R u100 Z2049 100),Z3328,(R u91 Z935 91)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1318 u122 122),Z2541,Z3806⟩,⟨Z451,Z1516,(R Z2750 u119 119),Z4001⟩,⟨(R u71 Z727 71),(R (R u100 Z1849 100) u108 108),(R u121 Z2942 121),(R Z4150 u60 60)⟩,⟨(R (R Z1027 u5 5) u23 23),(R (R Z2166 u108 108) u122 122),Z3388,(R (R Z1027 u5 5) u23 23)⟩⟩,⟨⟨(R u6 Z255 6),(R u91 Z1403 91),(R Z2591 u122 122),Z3875⟩,⟨Z554,Z1587,Z2781,(R Z4026 u12 12)⟩,⟨(R u65 Z832 65),(R Z1901 u69 69),(R u121 Z3136 121),(R u65 Z832 65)⟩,⟨(R u70 Z1091 70),Z2312,Z3524,(R u70 Z1091 70)⟩⟩,⟨⟨(R (R u7 (R Z298 u5 5) 7) u23 23),Z1419,Z2660,Z3929⟩,⟨Z610,(R u65 Z1676 65),Z2801,Z4058⟩,⟨Z882,Z1952,(R Z3206 u122 122),Z882⟩,⟨Z1194,Z2360,Z3619,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1269,(R u57 Z2502 57),Z3758⟩,⟨(R u1 Z386 1),Z1493,Z2700,Z3972⟩,⟨(R u70 Z673 70),(R u100 Z1773 100),(R Z2910 u119 119),(R Z4114 u42 42)⟩,⟨Z947,(R u57 (R u43 Z2078 43) 57),Z3341,Z947⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u91 Z1350 91),(R Z2565 u58 58),Z3828⟩,⟨Z459,Z1520,Z2754,Z4007⟩,⟨(R u48 Z755 48),Z1857,(R u121 Z3027 121),(R Z4155 u60 60)⟩,⟨Z1039,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3417,Z1039⟩⟩,⟨⟨(R u6 Z262 6),(R u91 Z1407 91),(R u55 Z2600 55),Z3879⟩,⟨(R Z577 u108 108),(R Z1634 u95 95),Z2785,(R Z4030 u12 12)⟩,⟨Z845,(R u6 Z1921 6),(R u121 Z3149 121),Z845⟩,⟨(R u70 Z1100 70),Z2324,Z3566,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z310 71),(R u31 Z1440 31),(R u100 Z2676 100),(R Z3933 u60 60)⟩,⟨Z619,(R u65 Z1684 65),(R u63 (R u55 Z2808 55) 63),Z4077⟩,⟨Z892,(R u71 Z1991 71),Z3301,Z892⟩,⟨Z1207,Z2365,Z3635,Z1207⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1291 u58 58),(R u121 Z2522 121),Z3763⟩,⟨(R u65 Z405 65),Z1500,(R u55 Z2713 55),(R Z3980 u12 12)⟩,⟨(R u70 Z679 70),(R Z1798 u107 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R Z4120 u42 42) u60 60)⟩,⟨Z972,(R u121 Z2096 121),Z3375,Z972⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u91 Z1371 91) u95 95),Z2570,Z3835⟩,⟨Z468,Z1526,Z2760,Z4011⟩,⟨(R Z787 u112 112),Z1881,Z3085,Z4160⟩,⟨Z1048,(R (R Z2299 u47 47) u61 61),Z3446,Z1048⟩⟩,⟨⟨(R u70 Z276 70),(R u91 Z1411 91),(R Z2641 u119 119),Z3911⟩,⟨Z587,(R Z1638 u95 95),Z2790,Z4042⟩,⟨Z860,(R u70 Z1940 70),(R (R (R Z3180 u58 58) u61 61) u64 64),Z860⟩,⟨(R u71 Z1139 71),Z2328,Z3591,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1462,(R u100 Z2681 100),Z3948⟩,⟨(R Z628 u69 69),(R u100 Z1720 100),(R u63 (R u55 Z2820 55) 63),Z4084⟩,⟨Z898,(R u71 Z2002 71),(R (R Z3311 u112 112) u127 127),Z898⟩,⟨(R u57 Z1223 57),(R Z2379 u112 112),Z3663,(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1295 u58 58),(R u121 Z2529 121),Z3780⟩,⟨Z417,Z1511,Z2745,Z3987⟩,⟨(R u71 Z714 71),(R u100 Z1838 100),(R u121 Z2938 121),(R Z4137 u60 60)⟩,⟨Z986,(R u121 Z2109 121),Z3382,Z986⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1375,Z2583,Z3866⟩,⟨(R u91 Z503 91),(R u63 (R u31 Z1538 31) 63),Z2768,(R Z4019 u12 12)⟩,⟨(R u65 Z821 65),Z1890,(R Z3100 u122 122),(R u65 Z821 65)⟩,⟨(R u6 Z1063 6),Z2305,Z3509,(R u6 Z1063 6)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1415,(R Z2645 u119 119),Z3921⟩,⟨(R Z601 u5 5),(R u1 Z1659 1),Z2794,Z4050⟩,⟨Z875,(R u70 Z1947 70),Z3199,Z875⟩,⟨Z1163,(R u48 Z2333 48),Z3613,Z1163⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1478 u95 95),(R u100 Z2685 100),(R Z3958 u42 42)⟩,⟨(R u6 Z638 6),(R u100 Z1730 100),(R Z2885 u64 64),Z4088⟩,⟨Z928,(R u48 Z2025 48),Z3317,Z928⟩,⟨(R u121 Z1249 121),(R (R (R Z2433 u107 107) u112 112) u127 127),Z3696,(R u121 Z1249 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 (R u91 Z1258 91) 121),(R u57 Z2496 57),Z3739⟩,⟨(R u1 Z373 1),Z1485,(R u100 Z2692 100),Z3969⟩,⟨(R u70 Z667 70),(R u43 Z1760 43),(R Z2907 u119 119),Z4098⟩,⟨Z937,(R Z2061 u112 112),Z3333,Z937⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1319 u122 122),Z2548,Z3823⟩,⟨Z453,Z1517,Z2751,Z4003⟩,⟨(R u71 Z730 71),(R (R u100 Z1850 100) u108 108),(R u121 Z2943 121),Z4151⟩,⟨Z1032,(R (R Z2167 u108 108) u122 122),Z3390,Z1032⟩⟩,⟨⟨(R u6 Z256 6),(R u91 Z1404 91),(R Z2592 u122 122),Z3876⟩,⟨Z556,(R u31 Z1593 31),Z2782,(R Z4027 u12 12)⟩,⟨(R u65 Z834 65),(R Z1903 u69 69),(R u121 Z3137 121),(R u65 Z834 65)⟩,⟨(R u70 Z1093 70),Z2315,Z3545,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z303 71),Z1420,(R (R Z2672 u36 36) u60 60),Z3930⟩,⟨Z612,(R u65 Z1679 65),Z2802,Z4059⟩,⟨Z884,(R u55 (R u7 Z1968 7) 55),(R Z3207 u122 122),Z884⟩,⟨Z1196,Z2361,Z3620,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1270,(R u57 Z2503 57),Z3759⟩,⟨(R u65 Z396 65),Z1494,(R u55 Z2703 55),(R Z3973 u60 60)⟩,⟨(R u70 Z674 70),(R u100 Z1775 100),Z2911,(R Z4117 u42 42)⟩,⟨Z951,(R u57 (R u43 Z2080 43) 57),Z3352,Z951⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u91 Z1356 91),(R Z2566 u58 58),Z3829⟩,⟨Z460,Z1522,Z2755,Z4008⟩,⟨(R Z760 u12 12),Z1869,(R u121 (R u91 Z3029 91) 121),Z4156⟩,⟨Z1041,Z2276,Z3425,Z1041⟩⟩,⟨⟨(R u6 Z263 6),(R u91 Z1408 91),(R Z2618 u59 59),Z3881⟩,⟨(R Z578 u108 108),(R Z1635 u95 95),Z2786,Z4034⟩,⟨Z847,(R u6 Z1925 6),(R u121 Z3150 121),Z847⟩,⟨(R u70 Z1102 70),Z2325,Z3568,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1453 u61 61),Z2678,(R Z3934 u60 60)⟩,⟨Z622,Z1687,(R u63 (R u55 Z2811 55) 63),(R Z4079 u42 42)⟩,⟨Z894,(R u71 Z1993 71),Z3303,Z894⟩,⟨Z1210,Z2372,Z3641,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1292 u58 58),(R u121 Z2523 121),Z3775⟩,⟨(R u65 Z409 65),Z1508,(R Z2725 u61 61),Z3981⟩,⟨Z686,(R u100 Z1826 100),(R u121 Z2935 121),(R Z4121 u42 42)⟩,⟨Z974,(R u121 Z2098 121),Z3376,Z974⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u91 Z1372 91),Z2571,Z3837⟩,⟨Z469,Z1528,Z2761,(R Z4015 u12 12)⟩,⟨(R Z789 u112 112),Z1883,Z3087,(R Z4162 u60 60)⟩,⟨(R Z1051 u69 69),(R (R Z2300 u47 47) u61 61),Z3472,(R Z1051 u69 69)⟩⟩,⟨⟨(R u70 Z277 70),Z1412,(R Z2642 u119 119),Z3912⟩,⟨Z590,Z1640,Z2791,Z4044⟩,⟨Z863,(R u70 Z1941 70),(R (R (R Z3181 u58 58) u61 61) u64 64),Z863⟩,⟨(R u71 Z1142 71),Z2329,Z3595,(R u71 Z1142 71)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1471,Z2682,Z3951⟩,⟨(R Z631 u69 69),(R u100 Z1721 100),(R u63 (R u55 Z2823 55) 63),Z4085⟩,⟨(R (R Z919 u23 23) u27 27),(R Z2005 u119 119),(R (R Z3313 u112 112) u127 127),(R (R Z919 u23 23) u27 27)⟩,⟨(R u57 Z1225 57),(R Z2381 u112 112),Z3670,(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1298,(R u121 Z2531 121),Z3787⟩,⟨Z421,Z1512,(R Z2747 u119 119),Z3989⟩,⟨(R u71 Z717 71),(R (R u100 Z1846 100) u108 108),(R u121 Z2939 121),Z4147⟩,⟨Z1001,Z2150,Z3384,Z1001⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1386,Z2586,Z3868⟩,⟨(R u91 Z506 91),(R u63 (R u31 Z1544 31) 63),Z2770,(R (R Z4021 u12 12) u42 42)⟩,⟨(R u65 Z824 65),Z1892,(R (R Z3101 u108 108) u122 122),(R u65 Z824 65)⟩,⟨(R u6 Z1076 6),Z2306,Z3510,(R u6 Z1076 6)⟩⟩,⟨⟨(R u7 Z285 7),Z1416,(R Z2646 u119 119),Z3925⟩,⟨(R Z602 u5 5),(R u65 Z1670 65),Z2796,(R Z4052 u42 42)⟩,⟨Z876,(R u70 Z1949 70),Z3200,Z876⟩,⟨(R Z1186 u23 23),Z2339,Z3615,(R Z1186 u23 23)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1479,(R u100 Z2687 100),Z3961⟩,⟨(R u6 Z644 6),(R u100 Z1731 100),Z2896,(R Z4091 u42 42)⟩,⟨(R u91 Z929 91),(R Z2034 u36 36),Z3319,(R u91 Z929 91)⟩,⟨(R u121 Z1251 121),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3719,(R u121 Z1251 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1260 121),(R u57 Z2497 57),Z3741⟩,⟨(R u1 Z377 1),Z1487,(R u100 Z2693 100),Z3970⟩,⟨(R u70 Z668 70),(R u43 Z1763 43),(R Z2908 u119 119),(R Z4099 u60 60)⟩,⟨(R u91 Z939 91),Z2064,Z3335,(R u91 Z939 91)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R Z1320 u122 122),(R Z2562 u58 58),Z3824⟩,⟨Z454,Z1518,(R Z2752 u119 119),Z4004⟩,⟨Z739,(R (R u100 Z1851 100) u108 108),(R u121 Z2944 121),Z4153⟩,⟨Z1035,(R Z2168 u122 122),Z3413,Z1035⟩⟩,⟨⟨(R u6 Z257 6),(R u91 Z1405 91),(R Z2593 u122 122),Z3877⟩,⟨Z567,(R Z1613 u64 64),Z2783,(R Z4028 u12 12)⟩,⟨(R u65 Z837 65),Z1905,(R u121 Z3138 121),(R u65 Z837 65)⟩,⟨(R u70 Z1095 70),Z2317,Z3546,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 Z308 71),Z1421,Z2674,Z3931⟩,⟨Z616,(R u65 Z1681 65),Z2805,(R Z4060 u60 60)⟩,⟨Z886,(R u55 (R u7 Z1974 7) 55),(R Z3209 u122 122),Z886⟩,⟨Z1200,Z2362,Z3632,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1274,(R u121 Z2516 121),Z3760⟩,⟨(R u65 Z399 65),Z1496,(R u55 Z2704 55),(R Z3974 u60 60)⟩,⟨(R u70 Z676 70),(R u100 Z1778 100),(R u57 Z2927 57),(R Z4118 u42 42)⟩,⟨Z962,(R u57 Z2081 57),Z3372,Z962⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u91 Z1369 91) u95 95),(R Z2567 u58 58),Z3830⟩,⟨Z463,Z1523,Z2758,(R Z4009 u60 60)⟩,⟨Z771,(R Z1874 u5 5),(R u121 (R u91 Z3040 91) 121),Z4158⟩,⟨Z1043,Z2283,Z3427,Z1043⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u91 Z1409 91),Z2629,(R Z3904 u12 12)⟩,⟨(R Z579 u108 108),(R Z1636 u95 95),Z2787,Z4035⟩,⟨Z854,(R u70 Z1935 70),Z3158,Z854⟩,⟨(R u70 Z1103 70),Z2326,Z3582,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z312 71),Z1459,(R u100 Z2679 100),(R Z3943 u12 12)⟩,⟨Z625,Z1693,(R u63 (R u55 Z2814 55) 63),Z4081⟩,⟨Z895,(R u71 Z1997 71),Z3305,Z895⟩,⟨Z1212,Z2374,Z3645,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1293 u58 58),(R u121 Z2525 121),Z3776⟩,⟨(R u65 Z411 65),Z1509,Z2733,Z3983⟩,⟨(R u31 (R u7 Z694 7) 31),(R u100 Z1828 100),(R u121 Z2936 121),Z4134⟩,⟨Z977,(R u121 Z2100 121),Z3378,Z977⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u91 Z1373 91) u95 95),Z2577,Z3854⟩,⟨(R (R Z495 u12 12) u27 27),Z1531,Z2762,(R Z4016 u12 12)⟩,⟨(R u1 Z798 1),Z1884,Z3096,Z4163⟩,⟨(R Z1053 u69 69),Z2303,Z3491,(R Z1053 u69 69)⟩⟩,⟨⟨(R u70 Z278 70),Z1413,(R Z2643 u119 119),Z3914⟩,⟨Z596,(R u1 Z1644 1),Z2792,(R Z4045 u60 60)⟩,⟨Z868,(R u70 Z1944 70),Z3192,Z868⟩,⟨(R u71 Z1148 71),(R u48 Z2331 48),Z3596,(R u71 Z1148 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1476 u95 95),(R u100 Z2683 100),Z3952⟩,⟨Z633,(R u100 Z1722 100),(R u55 (R Z2829 u23 23) 55),Z4086⟩,⟨Z925,Z2011,(R (R Z3314 u112 112) u127 127),Z925⟩,⟨(R u57 Z1226 57),(R (R (R Z2429 u107 107) u112 112) u127 127),Z3689,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1301,(R u121 Z2532 121),Z3793⟩,⟨(R (R Z443 u12 12) u42 42),Z1513,(R Z2748 u119 119),(R Z3993 u42 42)⟩,⟨(R u71 Z721 71),(R (R u100 Z1847 100) u108 108),(R u121 Z2940 121),Z4148⟩,⟨Z1002,Z2161,Z3385,Z1002⟩⟩,⟨⟨(R u100 Z187 100),(R (R (R Z1400 u12 12) u27 27) u60 60),(R Z2588 u122 122),Z3873⟩,⟨(R u91 Z512 91),(R u63 (R u31 Z1550 31) 63),Z2771,(R Z4023 u12 12)⟩,⟨(R u65 Z828 65),Z1895,(R (R Z3102 u108 108) u122 122),(R u65 Z828 65)⟩,⟨(R u70 Z1086 70),Z2309,Z3512,(R u70 Z1086 70)⟩⟩,⟨⟨(R u7 Z287 7),Z1417,Z2647,Z3927⟩,⟨Z607,(R u65 Z1673 65),Z2797,Z4054⟩,⟨Z878,(R u70 Z1950 70),Z3204,Z878⟩,⟨(R Z1187 u23 23),(R u48 Z2343 48),Z3616,(R Z1187 u23 23)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1480 u95 95),(R u100 Z2689 100),Z3965⟩,⟨(R u6 Z651 6),(R u100 Z1733 100),Z2899,Z4093⟩,⟨Z931,(R u100 Z2038 100),Z3320,Z931⟩,⟨(R u121 Z1252 121),Z2488,Z3733,(R u121 Z1252 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471442 ok2471442)
