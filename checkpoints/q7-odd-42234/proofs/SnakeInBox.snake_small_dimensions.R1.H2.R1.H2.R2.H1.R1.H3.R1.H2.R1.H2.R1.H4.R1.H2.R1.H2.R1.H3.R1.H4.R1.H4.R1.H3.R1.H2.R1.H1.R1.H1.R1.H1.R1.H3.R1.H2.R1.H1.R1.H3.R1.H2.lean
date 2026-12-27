import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2458313 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17114718399) (lf 286725) (lf 286725)) (node (lf 3422904355) (lf 16912449541) (lf 3422904355) (lf 3422904355)) (lf 33539064504365) (lf 122060287959190)) (node (node (lf 385055) (lf 3162407) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 16912449553) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1441185969645944864) (lf 122610245099727)) (node (node (lf 7822122132367603810436) (lf 3539273) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318457409680) (lf 116561655005256) (lf 97318457409680) (lf 97318457409680)) (lf 44535120453701) (lf 1071983720075411622)) (node (node (lf 120409073868947) (lf 3482023) (lf 120409073868947) (lf 120409073868947)) (lf 828762948696850582) (lf 7449731147) (lf 16980484269))) (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 12482723847) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021021) (lf 1117012018962530456)) (node (node (lf 401425) (lf 3178801) (lf 401425) (lf 401425)) (node (lf 3020251173) (lf 138548666662936) (lf 3020251173) (lf 3020251173)) (lf 15235375299) (lf 193520355377184)) (node (node (lf 100615985504407) (lf 3473749) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550856883) (lf 139652204838996) (lf 12550856883) (lf 12550856883)) (lf 972891882211803272) (lf 1925227)) (node (node (lf 14832345243) (lf 3375485) (lf 14832345243) (lf 14832345243)) (lf 8120639541) (lf 5436465229) (lf 16040943791))) (node (node (node (lf 1122439) (lf 3244303) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 16643981319) (lf 56627600613411) (lf 56627600613411)) (lf 8523341871) (lf 999920078253801626)) (node (node (lf 10134659219) (lf 3506487) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 102266661453876) (lf 12684992677) (lf 12684992677)) (lf 125908377182403) (lf 15772475619)) (node (node (lf 10330428900450345598984) (lf 3375457) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11363464596172608667668) (lf 136354743648356) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314768067) (lf 131407411962059)) (node (node (lf 4228112407) (lf 1089543) (lf 4228112407) (lf 4228112407)) (lf 136351858458776) (lf 6107586627) (lf 1941713))) (node (node (node (lf 9887797121271134814212) (lf 3408153) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 13422362641) (lf 26940786663433) (lf 26940786663433)) (lf 140200551833759) (lf 6376087639)) (node (node (lf 46732801187861) (lf 3440961) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 125356540198966) (lf 11879702695) (lf 11879702695)) (lf 98531217785703672605851654) (lf 129757741858980)) (node (node (lf 50031738724379) (lf 3211625) (lf 50031738724379) (lf 50031738724379)) (lf 93694038668630720082395158) (lf 14832738507) (lf 68726792429613)) (node (node (lf 2214846489) (lf 13422362629) (lf 2214846489) (lf 2214846489)) (lf 103916399583387) (lf 118761551593620) (lf 25502392380)))) (node (node (node (node (lf 286739) (lf 2089213) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 139271) (lf 11476967587) (lf 11476967587)) (lf 4094074925) (lf 119311441764553)) (node (node (lf 1433745) (lf 3408169) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 10200875032) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 140202699612319)) (node (node (lf 30238247673875) (lf 3260747) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187619) (lf 126457259802696) (lf 3557187619) (lf 3557187619)) (lf 12101424440460528091144) (lf 8121016421)) (node (node (lf 981886983818403986) (lf 3506547) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825655861) (lf 14027448523) (lf 1957999))) (node (node (node (lf 172037) (lf 3514795) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 14227767303) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022429913260) (lf 50033349713947)) (node (node (lf 1450129) (lf 3309873) (lf 1450129) (lf 1450129)) (node (lf 4094042157) (lf 12482723880) (lf 4094042157) (lf 4094042157)) (lf 46734412128323) (lf 7181475939)) (node (node (lf 118208171532435) (lf 3408215) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 128657222615126) (lf 12550824083) (lf 12550824083)) (lf 58829979639883) (lf 59930565173323)) (node (node (lf 12684861589) (lf 3473789) (lf 12684861589) (lf 12684861589)) (lf 3825541145) (lf 114912858317001) (lf 17114718415))) (node (node (node (lf 1122313) (lf 3424531) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 17046683655) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705591) (lf 139103053766869)) (node (node (lf 12013723795) (lf 3359035) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 119858847760436) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 15772442787)) (node (node (lf 101715094462601) (lf 3514795) (lf 101715094462601) (lf 101715094462601)) (node (lf 99517816152213) (lf 136354877866086) (lf 99517816152213) (lf 99517816152213)) (lf 1053962173263995074) (lf 1071986469458690250)) (node (node (lf 10805829783) (lf 1089553) (lf 10805829783) (lf 10805829783)) (lf 34638576115739) (lf 186922681647172) (lf 811059))) (node (node (node (lf 1286277) (lf 3162395) (lf 1286277) (lf 1286277)) (node (lf 3288670245) (lf 14362001425) (lf 3288670245) (lf 3288670245)) (lf 1144019321196232862) (lf 6376054863)) (node (node (lf 83418980840616371656237060) (lf 3547567) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12819226795) (lf 138550679928886) (lf 12819226795) (lf 12819226795)) (lf 127007486189767) (lf 1892455)) (node (node (lf 10404368998033204142098) (lf 3441003) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579666835849238) (lf 15906513101) (lf 16980484331)) (node (node (lf 270365) (lf 14362001413) (lf 270365) (lf 270365)) (lf 102816351084699) (lf 47834326425623) (lf 16980484285)))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 10200743943) (lf 12013854883) (lf 12013854883)) (lf 8389107741) (lf 119311441666201)) (node (node (lf 1695879) (lf 3162411) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 109961363914776) (lf 102816082649251) (lf 102816082649251)) (lf 6644359235) (lf 1004422578034032798)) (node (node (lf 47832446984211) (lf 3211601) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405331) (lf 139651399532616) (lf 3691405331) (lf 3691405331)) (lf 119311039013063) (lf 8121016361)) (node (node (lf 4093878299) (lf 3408249) (lf 4093878299) (lf 4093878299)) (lf 3825655849) (lf 13893198023) (lf 69826438324303))) (node (node (node (lf 1220741) (lf 3178765) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 14630469639) (lf 125906229436579) (lf 125906229436579)) (lf 1564735) (lf 1558295504352788506)) (node (node (lf 1812111379) (lf 3391797) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 14630469672) (lf 7315365933) (lf 7315365933)) (lf 55531042054213) (lf 6913024067)) (node (node (lf 7895918115861830975622) (lf 3539287) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339638579221) (lf 125358956118106) (lf 31339638579221) (lf 31339638579221)) (lf 120410416455883) (lf 13355938164705535475786)) (node (node (lf 1302559) (lf 3383707) (lf 1302559) (lf 1302559)) (lf 94300641405253634983526424) (lf 941365585509941392) (lf 131407411994799))) (node (node (node (lf 7379382255801213173892) (lf 3227925) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360931) (lf 327697) (lf 100617059360931) (lf 100617059360931)) (lf 69823216672799) (lf 139103053717709)) (node (node (lf 15944596496403) (lf 3506491) (lf 15944596496403) (lf 15944596496403)) (node (lf 7449485359) (lf 136351522422836) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 7315693605)) (node (node (lf 7969714099905612644488) (lf 3424613) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996881045) (lf 138554169589866) (lf 103915996881045) (lf 103915996881045)) (lf 5167996997) (lf 1071985919098699946)) (node (node (lf 12819095707) (lf 327685) (lf 12819095707) (lf 12819095707)) (lf 11584834534455804051482) (lf 186922681532436) (lf 1851570))) (node (node (node (lf 1679517) (lf 3391773) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 15301640209) (lf 1400875) (lf 1400875)) (lf 4228358177) (lf 8523603999)) (node (node (lf 99516339626131) (lf 3227973) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 117660227125306) (lf 16040583343) (lf 16040583343)) (lf 127008023044291) (lf 61029808365607)) (node (node (lf 102815008792731) (lf 3195245) (lf 102815008792731) (lf 102815008792731)) (lf 105015777091735) (lf 8707854109071898132676) (lf 130307900350669)) (node (node (lf 88521290481808) (lf 15301640197) (lf 88521290481808) (lf 88521290481808)) (lf 855787295844155546) (lf 1540282755446358038) (lf 69826438225983)))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 12080021511) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399665325) (lf 136903762026649)) (node (node (lf 927837191354318982) (lf 3309867) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 125354526933016) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624713411) (lf 6376005665)) (node (node (lf 84023517546408279781031942) (lf 3342673) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282405043) (lf 126458065109076) (lf 12282405043) (lf 12282405043)) (lf 7969930299079227113608) (lf 6778593321)) (node (node (lf 10478020867438799962132) (lf 3506553) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 66524279136297) (lf 16040714439) (lf 13503516619794991923246))) (node (node (node (lf 73735) (lf 3293453) (lf 73735) (lf 73735)) (node (lf 1026919682161262724) (lf 15435874311) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 8523341883) (lf 121510733373595)) (node (node (lf 3422740499) (lf 3359031) (lf 3422740499) (lf 3422740499)) (node (lf 12684992683) (lf 16643981352) (lf 12684992683) (lf 12684992683)) (lf 117111478853827) (lf 15504023779)) (node (node (lf 1253401) (lf 3490139) (lf 1253401) (lf 1253401)) (node (lf 11363464596172608782372) (lf 138553095848026) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129207314784459) (lf 131407546245323)) (node (node (lf 6375612447) (lf 3506559) (lf 6375612447) (lf 6375612447)) (lf 136901614280857) (lf 5704933395) (lf 140203773452463))) (node (node (node (lf 630801) (lf 3211543) (lf 630801) (lf 630801)) (node (lf 819750800901554310) (lf 12214255633) (lf 819750800901554310) (lf 819750800901554310)) (lf 140200551866551) (lf 1135028616763703452)) (node (node (lf 46732801122323) (lf 3277119) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 109963377180726) (lf 7449468967) (lf 7449468967)) (lf 47834057990211) (lf 130307497681093)) (node (node (lf 7969822190145161560200) (lf 3408231) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 846776247694688404) (lf 139654889193596) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315497029) (lf 59930565189677)) (node (node (lf 14966841503) (lf 12214255621) (lf 14966841503) (lf 14966841503)) (lf 105016045559979) (lf 121510330671253) (lf 16711876792))) (node (node (node (lf 385041) (lf 3457315) (lf 385041) (lf 385041)) (node (lf 58827026554915) (lf 15704342545) (lf 58827026554915) (lf 58827026554915)) (lf 4094042145) (lf 69825364451359)) (node (node (lf 117108525703317) (lf 3227975) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719401) (lf 128655343566906) (lf 3288719401) (lf 3288719401)) (lf 8486466154191170060422) (lf 127008828350631)) (node (node (lf 120409073885339) (lf 3211631) (lf 120409073885339) (lf 120409073885339)) (lf 100617327796375) (lf 6376005711) (lf 16980484325)) (node (node (lf 2885984291) (lf 15704342533) (lf 2885984291) (lf 2885984291)) (lf 4094124085) (lf 122610110881991) (lf 1720444884026638398))))) (node (node (node (node (node (lf 155655) (lf 17114587327) (lf 155655) (lf 155655)) (node (lf 6644129827) (lf 16912523388) (lf 6644129827) (lf 6644129827)) (lf 33539064504349) (lf 118761685827734)) (node (node (lf 647199) (lf 3227943) (lf 647199) (lf 647199)) (node (lf 10994736881380318609451) (lf 16912621692) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1441185969377509408) (lf 140202699612375)) (node (node (lf 7822230220957683957892) (lf 3162443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466419) (lf 117661166649416) (lf 1466419) (lf 1466419)) (lf 4899528773) (lf 127008761233574)) (node (node (lf 837756402579759250) (lf 3359091) (lf 837756402579759250) (lf 837756402579759250)) (lf 855785096552431766) (lf 6375989319) (lf 139104127590605))) (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 12483354682) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 1117012018962432152)) (node (node (lf 663569) (lf 3211569) (lf 663569) (lf 663569)) (node (lf 4094009387) (lf 139648178307096) (lf 4094009387) (lf 4094009387)) (lf 1017924579749298371) (lf 23622975520)) (node (node (lf 118208171548823) (lf 3490133) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388643) (lf 119861129461846) (lf 12282388643) (lf 12282388643)) (lf 1663051) (lf 61030211084387)) (node (node (lf 10805813397) (lf 3391869) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 5436465225) (lf 17114718439))) (node (node (node (lf 1237127) (lf 3260687) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 16644104312) (lf 30239724216359) (lf 30239724216359)) (lf 8523341855) (lf 120960977551514)) (node (node (lf 10403094675) (lf 3522871) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 109963242962996) (lf 15906218149) (lf 15906218149)) (lf 117111747322053) (lf 15504007363)) (node (node (lf 10330428900450345582600) (lf 3408225) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 101716973740197) (lf 138553766936676) (lf 101716973740197) (lf 101716973740197)) (lf 981897982156300482) (lf 131407411962027)) (node (node (lf 6375596055) (lf 1106053) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 6107586579) (lf 1941681))) (node (node (node (lf 1286289) (lf 3424537) (lf 1286289) (lf 1286289)) (node (lf 3288670247) (lf 13422960712) (lf 3288670247) (lf 3288670247)) (lf 860289795624386718) (lf 6376087631)) (node (node (lf 83417800140907063963435012) (lf 3473729) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 126456051843126) (lf 12819243183) (lf 12819243183)) (lf 118210990497987) (lf 125909249589412)) (node (node (lf 50031738740763) (lf 3342697) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579666835947558) (lf 15906480331) (lf 13429720636300764741676)) (node (node (lf 2214846489) (lf 13422862408) (lf 2214846489) (lf 2214846489)) (lf 105015911276715) (lf 120960574849172) (lf 208915598770236)))) (node (node (node (node (lf 548883) (lf 2089209) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 1187847) (lf 12013838499) (lf 12013838499)) (lf 4094074909) (lf 136903762043093)) (node (node (lf 1695889) (lf 3424553) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 98966247473176) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 140202699579599)) (node (node (lf 47830433718291) (lf 3342667) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187603) (lf 128656283091016) (lf 3557187603) (lf 3557187603)) (lf 114912455614661) (lf 6913040457)) (node (node (lf 1286173) (lf 3539315) (lf 1286173) (lf 1286173)) (lf 31339772813353) (lf 14027448519) (lf 69826438324327))) (node (node (node (lf 303109) (lf 3547567) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 14228185172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1135011022429913244) (lf 1558297154224275530)) (node (node (lf 1712273) (lf 3227955) (lf 1712273) (lf 1712273)) (node (lf 7315267629) (lf 13422362664) (lf 7315267629) (lf 7315267629)) (lf 55531042021443) (lf 6778806339)) (node (node (lf 118209782145171) (lf 3424599) (lf 118209782145171) (lf 118209782145171)) (node (lf 6863008549520194945170) (lf 136353804124246) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 58829979607107) (lf 59930564976683)) (node (node (lf 14832345237) (lf 3506557) (lf 14832345237) (lf 14832345237)) (lf 8120639529) (lf 14027448525) (lf 17114718383))) (node (node (node (lf 40134926082057) (lf 3522835) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540203047) (lf 17046757502) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705583) (lf 121510733455517)) (node (node (lf 12013756563) (lf 3391803) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 125356405981236) (lf 3288719403) (lf 3288719403)) (lf 7822338331541218279556) (lf 8634112179769926238370)) (node (node (lf 119309428007063) (lf 3539297) (lf 119309428007063) (lf 119309428007063)) (node (lf 103916265447589) (lf 138553901154406) (lf 103916265447589) (lf 103916265447589)) (lf 1053962173398212802) (lf 1071986469458690218)) (node (node (lf 12819112095) (lf 1187973) (lf 12819112095) (lf 12819112095)) (lf 34638576050203) (lf 186922681647124) (lf 679987))) (node (node (node (lf 1417349) (lf 3195163) (lf 1417349) (lf 1417349)) (node (lf 2751766537) (lf 14362484822) (lf 2751766537) (lf 2751766537)) (lf 1144019320927797406) (lf 8523604055)) (node (node (lf 86321931657363) (lf 3391811) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 139650191573046) (lf 16040452267) (lf 16040452267)) (lf 127008023060679) (lf 7449927779)) (node (node (lf 10404369013426501156891) (lf 3457387) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11437260579116744491030) (lf 14832738501) (lf 15906726093)) (node (node (lf 270361) (lf 14362386518) (lf 270361) (lf 270361)) (lf 7010609527555859234970) (lf 52232641372183) (lf 16980353213)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 10201653272) (lf 15235080355) (lf 15235080355)) (lf 68723570810925) (lf 136903762043033)) (node (node (lf 1433759) (lf 3195179) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 116558433779736) (lf 129204361715875) (lf 129204361715875)) (lf 6644392003) (lf 1144036915530088606)) (node (node (lf 47832447049751) (lf 3244369) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959840803) (lf 117661971955796) (lf 3959840803) (lf 3959840803)) (lf 119311039013061) (lf 6912811049)) (node (node (lf 2214830101) (lf 3424633) (lf 2214830101) (lf 2214830101)) (lf 3825655833) (lf 14966972619) (lf 69826438324271))) (node (node (node (lf 1351813) (lf 3195149) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 14630838362) (lf 125906229502117) (lf 125906229502117)) (lf 4228341815) (lf 12765570287405265141786)) (node (node (lf 3422724115) (lf 3424565) (lf 3422724115) (lf 3422724115)) (node (lf 90673421238059478307651620) (lf 15301640232) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55531042086981) (lf 6913024035)) (node (node (lf 7896026202252887867526) (lf 3359067) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33538661834789) (lf 126458467762266) (lf 33538661834789) (lf 33538661834789)) (lf 129206509478091) (lf 13355938164705535475754)) (node (node (lf 2214846491) (lf 3408255) (lf 2214846491) (lf 2214846491)) (lf 101717107974297) (lf 5839167571) (lf 140203773485263))) (node (node (node (lf 900799099506311300) (lf 3277077) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 127005338427555) (lf 1187880) (lf 127005338427555) (lf 127005338427555)) (lf 96114251522628260181950494) (lf 139103053717661)) (node (node (lf 29138736029715) (lf 3522875) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 138550545711156) (lf 3154468903) (lf 3154468903)) (lf 47833655337027) (lf 6778560549)) (node (node (lf 7969822190145161576596) (lf 3457381) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846777897163571364) (lf 139653681234026) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315497035) (lf 1941613)) (node (node (lf 14966579355) (lf 1089576) (lf 14966579355) (lf 14966579355)) (lf 11584834534455803985946) (lf 121510599237829) (lf 2039929))) (node (node (node (lf 1679533) (lf 3440925) (lf 1679533) (lf 1679533)) (node (lf 32438747504683) (lf 15302008932) (lf 32438747504683) (lf 32438747504683)) (lf 4228325409) (lf 69825364451415)) (node (node (lf 117108525670547) (lf 3342661) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 119859250413626) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023109831) (lf 13208364209366475784230)) (node (node (lf 120407194837147) (lf 3244397) (lf 120407194837147) (lf 120407194837147)) (lf 101717107859607) (lf 1695823) (lf 130307900350637)) (node (node (lf 88521156264080) (lf 15301910628) (lf 88521156264080) (lf 88521156264080)) (lf 846779546229620890) (lf 1540278906820018198) (lf 210015244632158)))) (node (node (node (node (lf 1597575) (lf 3260675) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 12080701492) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 136903761928345)) (node (node (lf 1187857) (lf 3440941) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 126454038577176) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235326147) (lf 23623090256)) (node (node (lf 87421443301523) (lf 3375445) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550840499) (lf 128657088397396) (lf 12550840499) (lf 12550840499)) (lf 936859236700815496) (lf 8120770601)) (node (node (lf 10805813403) (lf 3539321) (lf 10805813403) (lf 10805813403)) (lf 66524279136281) (lf 16040845519) (lf 16040943847))) (node (node (node (lf 188423) (lf 3326221) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 15436144742) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228309039) (lf 122610245001371)) (node (node (lf 5570224147) (lf 3408183) (lf 5570224147) (lf 5570224147)) (node (lf 15906218155) (lf 16912449576) (lf 15906218155) (lf 15906218155)) (lf 125907571876035) (lf 15772459235)) (node (node (lf 18143619768341) (lf 3539291) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363464596172608782356) (lf 139652607492186) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410416439491) (lf 131407546245291)) (node (node (lf 2080595991) (lf 3539327) (lf 2080595991) (lf 2080595991)) (lf 101717040857240) (lf 6107619411) (lf 9372022478413690945710))) (node (node (node (lf 368669) (lf 3227927) (lf 368669) (lf 368669)) (node (lf 1035923583015338118) (lf 12215001142) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 140200551866543) (lf 1135028616763637916)) (node (node (lf 29139004497941) (lf 3350935) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 116560447045686) (lf 7449600047) (lf 7449600047)) (lf 56630687883331) (lf 125909316706469)) (node (node (lf 1269787) (lf 3424615) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 12249124497688531386436) (lf 68726792478797)) (node (node (lf 8191210140627843104918) (lf 12214902838) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559963) (lf 120960776315076) (lf 2072701))) (node (node (node (lf 647185) (lf 3522851) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 15704662122) (lf 58827831894059) (lf 58827831894059)) (lf 11806195463340117327904) (lf 69825364418639)) (node (node (lf 117110136316053) (lf 3342663) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288703017) (lf 136351925076026) (lf 3288703017) (lf 3288703017)) (lf 8486466157489772093574) (lf 131407143297191)) (node (node (lf 102815008776339) (lf 3285391) (lf 102815008776339) (lf 102815008776339)) (lf 105015642742935) (lf 7449747535) (lf 15906676941)) (node (node (lf 2886000675) (lf 15704563818) (lf 2886000675) (lf 2886000675)) (lf 4094124077) (lf 122610110881943) (lf 1720444884026638398))))) (node (node (node (node (node (lf 286727) (lf 140203706269886) (lf 286727) (lf 286727)) (node (lf 87650737709102135901454371) (lf 17046683653) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860085) (lf 999917878962077846)) (node (node (lf 9961593105864873607174) (lf 3309863) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 96218878664867) (lf 17046683665) (lf 96218878664867) (lf 96218878664867)) (lf 1441184869865881632) (lf 122610245099679)) (node (node (lf 7822230220957885309060) (lf 3195211) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3691421747) (lf 119860189937736) (lf 3691421747) (lf 3691421747)) (lf 5436416071) (lf 130857387475110)) (node (node (lf 981871590655615122) (lf 3391859) (lf 981871590655615122) (lf 981871590655615122)) (lf 855784546461073558) (lf 7449731143) (lf 139104127590573))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 13422362631) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 1117012018828214424)) (node (node (lf 1187977) (lf 3244337) (lf 1187977) (lf 1187977)) (node (lf 7315234859) (lf 12080021544) (lf 7315234859) (lf 7315234859)) (lf 1613893) (lf 1859683)) (node (node (lf 118209782161559) (lf 3539285) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388627) (lf 125358687682646) (lf 12282388627) (lf 12282388627)) (lf 58829979623499) (lf 61030211084363)) (node (node (lf 12684894365) (lf 3416479) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 5436448841) (lf 16040911055))) (node (node (node (lf 1368199) (lf 3293455) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 16912449543) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148527) (lf 122060489179290)) (node (node (lf 12013707411) (lf 3211577) (lf 12013707411) (lf 12013707411)) (node (lf 15906349229) (lf 116560312827956) (lf 15906349229) (lf 15906349229)) (lf 125907840344261) (lf 15504007331)) (node (node (lf 101715094462613) (lf 3440993) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973740181) (lf 139653278580836) (lf 101716973740181) (lf 101716973740181)) (lf 1053955576194228418) (lf 131407411765419)) (node (node (lf 6375858207) (lf 139269) (lf 6375858207) (lf 6375858207)) (lf 33539064487979) (lf 1744981) (lf 130857723101360))) (node (node (node (lf 1417361) (lf 3490073) (lf 1417361) (lf 1417361)) (node (lf 3825541159) (lf 14227767313) (lf 3825541159) (lf 3825541159)) (lf 1144019321196298414) (lf 8523604059)) (node (node (lf 83418980732527781374738436) (lf 3506497) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 128655075131446) (lf 16040468655) (lf 16040468655)) (lf 127007083520195) (lf 1062975421309026468)) (node (node (lf 50031738707987) (lf 3359083) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579666835947542) (lf 14027432133) (lf 13429788191944442740780)) (node (node (lf 270367) (lf 14227767301) (lf 270367) (lf 270367)) (lf 105015911276699) (lf 990910679573102740) (lf 208915598770236)))) (node (node (node (node (lf 548899) (lf 2072825) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1105937) (lf 15235063971) (lf 15235063971)) (lf 8389107765) (lf 119311441764505)) (node (node (lf 1302663) (lf 3457321) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 100065759117336) (lf 129204227498147) (lf 129204227498147)) (lf 6644342851) (lf 140202699579551)) (node (node (lf 47830836387863) (lf 3457357) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959873587) (lf 136352864600136) (lf 3959873587) (lf 3959873587)) (lf 119310502125765) (lf 6913040425)) (node (node (lf 2214830107) (lf 3252619) (lf 2214830107) (lf 2214830107)) (lf 31339772813337) (lf 14966989007) (lf 61030076833871))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 14362001415) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022429847708) (lf 1558297154224275482)) (node (node (lf 1204243) (lf 3277107) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 14227767336) (lf 4094009381) (lf 4094009381)) (lf 46734412161093) (lf 6778806307)) (node (node (lf 118209782210711) (lf 3473751) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 138552827412566) (lf 1482805) (lf 1482805)) (lf 12175256455500821782594) (lf 61030076801099)) (node (node (lf 14832607389) (lf 3539325) (lf 14832607389) (lf 14832607389)) (lf 8120639513) (lf 14027448521) (lf 140203773485287))) (node (node (node (lf 79791760533807327459983364) (lf 3178773) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 10200743953) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705567) (lf 139103053766861)) (node (node (lf 801725406134829203) (lf 3440955) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3288719399) (lf 126455917625396) (lf 3288719399) (lf 3288719399)) (lf 8412634141899923931268) (lf 1876069)) (node (node (lf 119309428007061) (lf 3375461) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916265447573) (lf 139653412798566) (lf 103916265447573) (lf 103916265447573)) (lf 1679437) (lf 1071986469458493610)) (node (node (lf 14966595743) (lf 10200743941) (lf 14966595743) (lf 14966595743)) (lf 94902964506261946789871642) (lf 1531270608053633044) (lf 203416228479026))) (node (node (node (lf 1679493) (lf 3244315) (lf 1679493) (lf 1679493)) (node (lf 3288670217) (lf 14630469649) (lf 3288670217) (lf 3288670217)) (lf 4228358201) (lf 6376054815)) (node (node (lf 99516071190675) (lf 3178821) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 109963645616186) (lf 12819226791) (lf 12819226791)) (lf 118211393151171) (lf 7449927751)) (node (node (lf 10404369013426501148690) (lf 3539307) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015777091763) (lf 15906480325) (lf 15906726061)) (node (node (lf 88521357631641) (lf 14630469637) (lf 88521357631641) (lf 88521357631641)) (lf 855787295844221098) (lf 1540282755446358086) (lf 139104060407996)))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 327687) (lf 12013887651) (lf 12013887651)) (lf 68723570810909) (lf 136903762026697)) (node (node (lf 1695903) (lf 3244331) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 117657945423896) (lf 129205167055019) (lf 129205167055019)) (lf 97322144410151951708749891) (lf 1144036915530023070)) (node (node (lf 84022336846697872777953286) (lf 3260753) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840787) (lf 119860995244116) (lf 3959840787) (lf 3959840787)) (lf 114912455598217) (lf 8121000009)) (node (node (lf 4093911069) (lf 3449251) (lf 4093911069) (lf 4093911069)) (lf 8120639543) (lf 16040714443) (lf 69826438291535))) (node (node (node (lf 1613957) (lf 3244301) (lf 1613957) (lf 1613957)) (node (lf 810742502000967812) (lf 15301640199) (lf 810742502000967812) (lf 810742502000967812)) (lf 4228341807) (lf 122610379350219)) (node (node (lf 5570207763) (lf 3506485) (lf 5570207763) (lf 5570207763)) (node (lf 11879686315) (lf 15435874344) (lf 11879686315) (lf 11879686315)) (lf 97926090784102505085681668) (lf 7181459523)) (node (node (lf 7896026205551489900678) (lf 3391835) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 33538661834773) (lf 128657491050586) (lf 33538661834773) (lf 33538661834773)) (lf 120410282221763) (lf 13355929156955920744490)) (node (node (lf 2214846487) (lf 3441023) (lf 2214846487) (lf 2214846487)) (lf 136901614297269) (lf 6107603027) (lf 140203773485231))) (node (node (node (lf 237585) (lf 3326229) (lf 237585) (lf 237585)) (node (lf 127005875298467) (lf 12080021521) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309487) (lf 1135028616763703500)) (node (node (lf 46730922074131) (lf 3178813) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468971) (lf 139650057355316) (lf 7449468971) (lf 7449468971)) (lf 47834058006599) (lf 59930162274341)) (node (node (lf 7969822186296669536392) (lf 3506533) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 846777897163571348) (lf 138555109113976) (lf 846777897163571348) (lf 846777897163571348)) (lf 5436448837) (lf 68726792478821)) (node (node (lf 12819095703) (lf 12080021509) (lf 12819095703) (lf 12819095703)) (lf 11584825526706189451290) (lf 121510599237781) (lf 25233924152))) (node (node (node (lf 918828892453732484) (lf 3522845) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827026571307) (lf 15435874321) (lf 58827026571307) (lf 58827026571307)) (lf 4228259873) (lf 52232909938719)) (node (node (lf 117110136283283) (lf 3162439) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 125356808634426) (lf 1450033) (lf 1450033)) (lf 7896134315035445444742) (lf 131407143526599)) (node (node (lf 102814874558611) (lf 3309933) (lf 102814874558611) (lf 102814874558611)) (lf 105015642841255) (lf 5436465227) (lf 139104127639757)) (node (node (lf 1335331) (lf 15435874309) (lf 1335331) (lf 1335331)) (lf 855786745484361882) (lf 1540282755446259734) (lf 210015244632126)))) (node (node (node (node (lf 1335443) (lf 3293443) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 12214255623) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 1117012018962530504)) (node (node (lf 139273) (lf 3457325) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 128653061865496) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 23623090208)) (node (node (lf 100615582834835) (lf 3391829) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170915) (lf 136353669906516) (lf 12148170915) (lf 12148170915)) (lf 972888033719779464) (lf 1621361843396739112)) (node (node (lf 10537361557) (lf 3187075) (lf 10537361557) (lf 10537361557)) (lf 3825639465) (lf 8781650092566125297862) (lf 17114718443))) (node (node (node (lf 319495) (lf 3162383) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 15704342535) (lf 1368103) (lf 1368103)) (lf 4228309023) (lf 122060556427466)) (node (node (lf 3422773267) (lf 3424567) (lf 3422773267) (lf 3422773267)) (node (lf 11879686309) (lf 17046683688) (lf 11879686309) (lf 11879686309)) (lf 117111747289283) (lf 15369789635)) (node (node (lf 10330428900450345598996) (lf 3318163) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11363446580124630417428) (lf 126459138850916) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206509461699) (lf 130307900334251)) (node (node (lf 4228112411) (lf 57349) (lf 4228112411) (lf 4228112411)) (lf 136351858475188) (lf 5839151171) (lf 1958125))) (node (node (node (lf 630813) (lf 3277079) (lf 630813) (lf 630813)) (node (lf 1035927981061849222) (lf 12482723857) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 140200551866527) (lf 1135028616360984732)) (node (node (lf 46731190542357) (lf 3375425) (lf 46731190542357) (lf 46731190542357)) (node (lf 91277957943850287122169894) (lf 117659958689846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 56630687948871) (lf 130307497435301)) (node (node (lf 32437673631771) (lf 3457383) (lf 32437673631771) (lf 32437673631771)) (lf 1499191) (lf 14027432139) (lf 68726792478765)) (node (node (lf 1318945) (lf 12482723845) (lf 1318945) (lf 1318945)) (lf 103916399648939) (lf 990910679573102740) (lf 25502392428))) (node (node (node (lf 385031) (lf 3178789) (lf 385031) (lf 385031)) (node (lf 58827831861283) (lf 16643981329) (lf 58827831861283) (lf 58827831861283)) (lf 1441185969646010416) (lf 69825364418591)) (node (node (lf 117110136348821) (lf 3424585) (lf 117110136348821) (lf 117110136348821)) (node (lf 11215841098488869093392) (lf 138550948364346) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8486466157489704943750) (lf 130857387704518)) (node (node (lf 120407194820755) (lf 3309935) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552530086) (lf 5302214727) (lf 15906676909)) (node (node (lf 3422871587) (lf 16643981317) (lf 3422871587) (lf 3422871587)) (lf 4094124061) (lf 122609976533143) (lf 1720444884026638398))))) (node (node (node (node (node (lf 548871) (lf 17114833145) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 17046741118) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 122060220711062)) (node (node (lf 1302673) (lf 3375401) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 17046839422) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 140202699612367)) (node (node (lf 1237015) (lf 3244363) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 125357748158536) (lf 3959857203) (lf 3959857203)) (lf 5436416069) (lf 1071983720075411622)) (node (node (lf 981886983952629915) (lf 3424627) (lf 981886983952629915) (lf 981886983952629915)) (lf 1515577) (lf 7449862223) (lf 9298226494919463764140))) (node (node (node (lf 73733) (lf 3482023) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 13422878792) (lf 55528894308389) (lf 55528894308389)) (lf 851282596235411612) (lf 1794139)) (node (node (lf 1319057) (lf 3260721) (lf 1319057) (lf 1319057)) (node (lf 3288703013) (lf 12214255656) (lf 3288703013) (lf 3288703013)) (lf 46734143692867) (lf 6913040483)) (node (node (lf 100615985488019) (lf 3359063) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824099) (lf 126458199326806) (lf 12550824099) (lf 12550824099)) (lf 58829174300739) (lf 61030211084331)) (node (node (lf 14832378013) (lf 3441021) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 12396576851988690042896) (lf 16040911023))) (node (node (node (lf 1630343) (lf 3326223) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 16912539772) (lf 56628540153895) (lf 56628540153895)) (lf 34638576148511) (lf 121510733455565)) (node (node (lf 10403111059) (lf 3326265) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 117659824472116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377215173) (lf 15772442819)) (node (node (lf 119307280507029) (lf 3490145) (lf 119307280507029) (lf 119307280507029)) (node (lf 103915996995733) (lf 128658296356966) (lf 103915996995733) (lf 103915996995733)) (lf 1053962173398221003) (lf 129207851638955)) (node (node (lf 10805829787) (lf 1187845) (lf 10805829787) (lf 10805829787)) (lf 33539064487963) (lf 46734814781461) (lf 811091))) (node (node (node (lf 1679505) (lf 3522841) (lf 1679505) (lf 1679505)) (node (lf 26940786647049) (lf 14228267092) (lf 26940786647049) (lf 26940786647049)) (lf 1144019321196298398) (lf 6376087583)) (node (node (lf 83418980840616371454885892) (lf 3522881) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11745452199) (lf 136351656640566) (lf 11745452199) (lf 11745452199)) (lf 118211393167559) (lf 129757741613220)) (node (node (lf 10404224882845128286226) (lf 3391851) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437233557518980268054) (lf 14832771277) (lf 15906726117)) (node (node (lf 2214830105) (lf 14228168788) (lf 2214830105) (lf 2214830105)) (lf 105015911211163) (lf 1761367) (lf 16980484317)))) (node (node (node (node (lf 9518817198302440767492) (lf 17047716088) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 1187975) (lf 11476983971) (lf 11476983971)) (lf 8389107757) (lf 136903762043081)) (node (node (lf 1433735) (lf 3506473) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 102264782405656) (lf 129205167038635) (lf 129205167038635)) (lf 5033746499) (lf 1144036915530088654)) (node (node (lf 47832447000599) (lf 3178833) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405347) (lf 138551887888456) (lf 3691405347) (lf 3691405347)) (lf 110514274869385) (lf 8121016393)) (node (node (lf 1946378261) (lf 3375481) (lf 1946378261) (lf 1946378261)) (lf 66524279136309) (lf 16040730831) (lf 61030076833839))) (node (node (node (lf 1122437) (lf 3178761) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 14362402902) (lf 125905692565667) (lf 125905692565667)) (lf 1135011022027194524) (lf 1558297154224209946)) (node (node (lf 1543675923) (lf 3375413) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 14362001448) (lf 7315234853) (lf 7315234853)) (lf 55530505183301) (lf 7181492323)) (node (node (lf 6715326495144419672198) (lf 3490135) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339638579237) (lf 139652339056726) (lf 31339638579237) (lf 31339638579237)) (lf 12175328513094859710530) (lf 61030076801067)) (node (node (lf 8117414157133615939732) (lf 3359103) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279021593) (lf 14027432137) (lf 131407411994831))) (node (node (node (lf 684626317392527492) (lf 3195157) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88859811120685952352403462) (lf 10201735192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216672815) (lf 139103053766813)) (node (node (lf 1220629) (lf 3473723) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 128654940913716) (lf 4228259887) (lf 4228259887)) (lf 8412670172895966150788) (lf 59930162520133)) (node (node (lf 6789122479188201341064) (lf 3391845) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973625493) (lf 136355146301546) (lf 101716973625493) (lf 101716973625493)) (lf 5436448843) (lf 1062978719843958954)) (node (node (lf 10671579287) (lf 10201636888) (lf 10671579287) (lf 10671579287)) (lf 11584834534455804051498) (lf 1531270608053633044) (lf 1859763))) (node (node (node (lf 1417373) (lf 3277083) (lf 1417373) (lf 1417373)) (node (lf 89462576903014139050622984) (lf 14630920282) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4228358193) (lf 8523604047)) (node (node (lf 117108257235091) (lf 3195205) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 116560715481146) (lf 16040452263) (lf 16040452263)) (lf 127007486173379) (lf 61029808365639)) (node (node (lf 87421711769747) (lf 3178861) (lf 87421711769747) (lf 87421711769747)) (lf 105015777091751) (lf 15906611405) (lf 139104127639781)) (node (node (lf 88521290514576) (lf 14630821978) (lf 88521290514576) (lf 88521290514576)) (lf 855787295844221082) (lf 12617996332616565440534) (lf 2089087)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 1105960) (lf 15235113123) (lf 15235113123)) (lf 95509714816837451367415836) (lf 119311307448473)) (node (node (lf 1695919) (lf 3260715) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 119856968712216) (lf 129205167022243) (lf 129205167022243)) (lf 13356277955) (lf 1144036915261587614)) (node (node (lf 84023517438318590189256710) (lf 3293521) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 92484965266054652776169490) (lf 125358553464916) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 972891882211819716) (lf 8120999977)) (node (node (lf 4093878293) (lf 3473785) (lf 4093878293) (lf 4093878293)) (lf 31339772715033) (lf 14966972615) (lf 69826438291503))) (node (node (node (lf 1105927) (lf 3260685) (lf 1105927) (lf 1105927)) (node (lf 1026915284114751620) (lf 15301927012) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 4228341791) (lf 122610379350171)) (node (node (lf 1812127763) (lf 3522869) (lf 1812127763) (lf 1812127763)) (node (lf 11611234469) (lf 15704342568) (lf 11611234469) (lf 11611234469)) (lf 97926681079912863791333380) (lf 7181459491)) (node (node (lf 7896026205551422750854) (lf 3440987) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 29140480991253) (lf 136354072559706) (lf 29140480991253) (lf 29140480991253)) (lf 129206375243971) (lf 13355938164155175485482)) (node (node (lf 4228128799) (lf 3473791) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 5704933443) (lf 140203773452495))) (node (node (node (lf 368657) (lf 3162391) (lf 368657) (lf 368657)) (node (lf 127005875364007) (lf 12080783412) (lf 127005875364007) (lf 127005875364007)) (lf 105015911309471) (lf 995415378645057692)) (node (node (lf 29139004465171) (lf 3277117) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243495) (lf 102266795671606) (lf 4228243495) (lf 4228243495)) (lf 56630687899719) (lf 13134568224772871192612)) (node (node (lf 7969822190145161576584) (lf 3359079) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 828761849185206420) (lf 139654620758136) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315529805) (lf 59930565189709)) (node (node (lf 14966579351) (lf 12080685108) (lf 14966579351) (lf 14966579351)) (lf 11584834533905444192282) (lf 119311307415701) (lf 16711884985))) (node (node (node (lf 253969) (lf 3359011) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 15436226662) (lf 58827831877675) (lf 58827831877675)) (lf 4094107681) (lf 69825364451407)) (node (node (lf 99516339658901) (lf 3211591) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719405) (lf 126456320278586) (lf 3288719405) (lf 3288719405)) (lf 8486430125394151096454) (lf 131407143526567)) (node (node (lf 120407060603027) (lf 3342701) (lf 120407060603027) (lf 120407060603027)) (lf 105015642841239) (lf 5436465223) (lf 139104127639725)) (node (node (lf 2617548835) (lf 15436128358) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 12617996332616565440534) (lf 210015244501054)))) (node (node (node (node (lf 1597587) (lf 3326211) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 12214919222) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021037) (lf 977398781112287384)) (node (node (lf 270353) (lf 3440943) (lf 270353) (lf 270353)) (node (lf 3288703019) (lf 136349643374616) (lf 3288703019) (lf 3288703019)) (lf 15235342531) (lf 193520355377184)) (node (node (lf 118207768879251) (lf 3424597) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 138552693194836) (lf 12148170899) (lf 12148170899)) (lf 972891882211819656) (lf 1621361843262521384)) (node (node (lf 12684861595) (lf 3219847) (lf 12684861595) (lf 12684861595)) (lf 3825639449) (lf 1712209) (lf 16040943823))) (node (node (node (lf 581639) (lf 3211535) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 15704580202) (lf 30239321546787) (lf 30239321546787)) (lf 8523341879) (lf 122060556427418)) (node (node (lf 82814444134824463330082835) (lf 3473719) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12685025453) (lf 100067638165556) (lf 12685025453) (lf 12685025453)) (lf 125907840311491) (lf 15369789603)) (node (node (lf 10330428896601853558792) (lf 3342687) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11363464594523139899412) (lf 128658162139236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314800843) (lf 130307900137643)) (node (node (lf 6375596059) (lf 1105925) (lf 6375596059) (lf 6375596059)) (lf 136351858475160) (lf 5839151123) (lf 1958097))) (node (node (node (lf 630829) (lf 3375385) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 12483436602) (lf 26940786663461) (lf 26940786663461)) (lf 140200551833775) (lf 1826911)) (node (node (lf 46732801155093) (lf 3408193) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 119858981978166) (lf 11879702699) (lf 11879702699)) (lf 98530627489893313900199942) (lf 129757741859012)) (node (node (lf 50029725442067) (lf 3539303) (lf 50029725442067) (lf 50029725442067)) (lf 34638307581975) (lf 13758980293) (lf 68726792429645)) (node (node (lf 2214846493) (lf 12483338298) (lf 2214846493) (lf 2214846493)) (lf 103916399648923) (lf 120960776315028) (lf 208915598770236))) (node (node (node (lf 647175) (lf 3227941) (lf 647175) (lf 647175)) (node (lf 10994520702001000833058) (lf 16644186232) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1441185969646010400) (lf 105785658223678075989245982)) (node (node (lf 6641530511650192507012) (lf 3457353) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 139650460008506) (lf 11879702701) (lf 11879702701)) (lf 1646665) (lf 130857387704486)) (node (node (lf 120409073901723) (lf 3342703) (lf 120409073901723) (lf 120409073901723)) (lf 855785096552530070) (lf 6375989323) (lf 16980484301)) (node (node (lf 6644097059) (lf 16644087928) (lf 6644097059) (lf 6644097059)) (lf 8389107771) (lf 122060287959238) (lf 17114718431))))))
set_option maxRecDepth 524288 in
private def p2458313 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c2068a01101228143358c8b0fe617b40e0844108de1c442c289c497e7326c0838bf299e71d4c36f4cf18cc21a72677c4d10e0d33b63d186fe99d710cc674c23d06c5339e2248c8a99cb27e43aa89f099c30b4424149e198162642423cc9b18d227344e888470faa2644411891d19c227a462589e50c2e2782670cc9b18d2273430889e0908f326c63489cd13a21f544c88823123a211c4f48c4b13ca03ec67089e18e362782671c43f0fe93386491871713e1337e3528cdd847a1bfa491c4c70bc1211e64d8107108e180a414c9230dae20a44aa4cdb8d821bf266cc23d070132c641689270bd9326e64d8cb1073a2742661c7dd1983301c4d04cb193fa326c1c389d518d227343ec8613198627a264dc9fd1982275464d8cb099af20b44d78c8a99ab19ac6684cad805a00ac01488b1123a32b264dc40d005600a464d4cd3881a1f82668c43f0fed333e26b866b199b322c665cbed0bd933264ca892a998f2e942f64cc59362249a660ccc11987330c4058a04998731a44e683b9020e330c3ec861913ca312c5cf8c8a998710c421f8c4513b133064f48c69139a32fe1dc8cbd8c261f6246cc84312f623624e2c9c504dd32ee35d87d0997306040664c19805600a41828c18996f1aec63bc7670dc12fce388871b17e531a663b8c6913f931c62bc8c7097e72fcc4fa4c7f805a00a42e848478e2227d438d84eb13c120860428821108d31de63b8c7e995310141e84c7f9952043c0838c7e996716ec330862c98ff276465987d703d6009c014814310c62094470885f105a26bc65b8c4506fe27541908c7f07f2277265bc43108fe322c502880708b228041ff89dc996707ac6594cb58f9e1d2a659c9d91946275463f840d196320345004ca998ee32a263dcc7b0ba132be48e89a5128532b619e87cb0b9932ae24b84f6995327a4083802d0052009c0f5814310c2218c4118825123a25146548bdd0ba22792654c65f0d39329e3ca87f2994b208c48e85d099470ed43ec4ca183020fd264fc77b00e932763b387c4911726544454c9b8682326664987e0992f31d41a04c95898e1b7a635c77f18d5324e5b788b299230c841f74c8f96de247a646c32108b20fba645c66b0fed31a60f58c6899131ae4643c4eb0df931a61d68029004e31a2642c69d19071fcc640cc07128131fe0158029004e050c1a08c6d10c131f6176809898f7247c3518c79904a251263bc3a913a12e7e5cf89ae98eb31b446f4c738cde1a84638c57b0fe531be432882913321f52636c9a51161253e4d2894e98d71e0403a4c698faa050c633c99918cb25244324c638f161bca630c4c30bb5317e45c89b111b93176412899290d326744344c5b932626544704c5983b211aa62bc7f70b0e1fd262ac31b07dd20fe0428169107e21ae4cf886a98a71f5460487f698a317b42c287f2989f20b44d787f6989b10741f74c4b805a00a46234c49899201d2623c5b30b99311618c83b506fd310e1ff87e09883209c4464c3f8d0214fc3224c3d897a176a61dc78500e930e62788606986f264461ac9a5134530ce4c88c319046268c3f04c2f980e22ba616c60b0fb12fa6016802917d130ae5c488ae985319943fb4c278cbe1802612c6850c0d308e3c486fe98432ffc3fa4c1f931e1f5260ec5410c8922de41588b69837305448e4c19867a305e4588c159046304e4c887d497ff30243ea48c9915e20b44648bfe982320a44914c0f867a303649189491169302e4d2891c9813263c603c9b1135d30163e7835298071a0c3034c01864a0c8c01149c5938a00044de8085049e2104441c98d11052ffe1fc83ce97fb20b44644bfb86061f325fcc7a30e092fde1838bf5805600a419e4bf393c22fc62758be697df131c2904bed925626544da48f9931a23e25f5c4dd0bd92fa62da85cc97cf18243014bbf977e22c25f2c319076a0e025f1c4eb0c1e180a44bc86f12f6225a5f0c307080a0ce24abc9b112ad2f7e0d6865b0ac215bc3a74bdd8c16180209dc305135e26d44168825115e237445e833b08fe04ec1b24bdb859609fa5ecc48b0aa214b425b8903133a23b25ebc6e30dc215b43be807497ab1b8c370856d09952f262cc8bc897a70a5c3a84bd18f361d425e7c6a90eaa1cc25e6c6a90eaa2df43988bcb934225964d8896497930bc404c4bc78d8a008a5e2c6a90e6d2f0e1ef863e97831afc3e84bbf934a26425dec11302222dda4aec98112b92eee06785ca97730ce410d86e4976f11743468804976b06b41f74bb387de2ec60ec863e975f060431f4bad89a216725d5c10f06c92ea625885c8974f091c1b14ba5973e249a5d1c6c10fa12e8640a800e973f20b448d4b9d846a1b925c6c00f04522e325cdc64d00e92e66193832900452e5e3a58751058a158c03a4b95907e20ce030881710652046408800e97271b1c2a0874e97231b1c3648022971f003c5c6c061102226744184b8b931e2e264d888b8970b2e1441e4b8792062e164ce890e8eeb1ddc3ba8074970714fc5c0c6870c792dfe22487f496fb10343ef4b7b89d617fa5bcc53b09452dde124824b16eb003c0428815133e20fa5b9c83f01092dc63ee8b6f904a269a5b6c49b09321d225b5c1250c052da637c838496cf03d42f04b6581f617825b1c3950fa92d861ca8b5f87562a9a5aec39507422afa5adc031018606740c1808700e9) (ReplayFast.packedGroup 6 0x1b043a44ddd80c6272c092812b0201376e03380630cb9247604580870d2e019c031891d0cb937661ca8a5a9baf0fe41e84dd580ca272c105823493c324bc4a488c0923b278432f891c9ba7007400f86ca9b5724a44d28984923b24746d54dd192861a726e7c5b309ae2e9625885ed174a17226e6c0ab014a022c5078067139613f4267851a923b299c53587d30c3a24746e3c7d50756294a48ec5b3015602944c78991105a208c493891d102717b440985c8978f283c4e586c3178d36fe3848a7293c3299c5358dc714fe36fc32f80a7014a372c527815702a20e1c06787d513c2358a6e5c3ad03d61f546e4c69d18f331e44c94dc78116021c03380630d2e201c32e4cc7998e358a6e2c227068136fe533865f0116021c03380630d2e19746d5810714d616cc05580a50be2249c416891b0b9212946df4dc394c6370638d8a529b7f294c38d8dbd8a42298a6ddccc5131d36e608785f09b6f147c5314db59236043c41689270be136ce2188c4514b535e605580a900ce01946bc4db18f121f126d7c5b30b9136b64038a829b4b134428d4d798fe61e246b6cd6d0f8920a6324863c904f10c43fb46d388f629ec06786d3149e209c6d28a82904f1aa43aa882714ce186430b8d7714fd209e4138a7f0fba269c412891f1ac635e45354827904e186c5358a63096220a46b146d3819e1b4c6d28a831afe29fc53d86a908f6209c53587dd1346269c41188251286247c4a886d71ac6299c30a8a630a0e1a6c405866b150d358e2d985ca904f182c6b1882714cd078e0f186a09b57201c53f4da984aa1c1a6d3c2550e05347605580a50e3234726d2cd7f1b47203453f4da1875a1f52369c6d3027229ec045806700c6272c3a987551506203453f83ad03d61f544c98825128a1fb42ea86570d3a040432f801f0186367e2a286449b3b10e46144d998872365e0f5847e8da71b4c4a9cd7f14fd248660b83408da7033c23d8a7b0d521b4c535860b1ac6299c6cb88278dae254c41389210ba1365e6b88a7a9b0f1b2c3e84d679376239e23f882b9056239a6b2c5450c851b4e1fb880d019e29ec36680ab0152019c0328a830f0e1d543698a670c2a298c6bd89a1105a26bc3858a770f8a35643c48a8717f719ac3f946d38b6635942e5447b94f6086c369882310c222ec46f8d7f14fe365c529822714ae2fec18d835706a6033c1fb841d1b3a2a0c53587551ace293c1d48d89020e043c52d837f086207ac23d4d678c32186c5338a630b6612c42e68d65991e1f8a5fdc6a90436294c1138a5700ca018c52f8d99019e36745358d67149e186430d814714ce298c2d984b10b9a246c41689831ad22fec52d835306fe35942164d6794a6297c6cc80cf1b3a29ac10d8089010e019403183a91b12361c083810f06a6296c2168d6706fd11ee1d4814304ce11ea6cec60f0c26298c5278d9b83d6012c1d481429b33086c05380a506ae0d6c181831907ee296c1c8843306ca0d8c083825f029e11ec0f58a4e9b2f35fc3eb8a7e9b2b0c341b24b6f96de25426c9c3b506320d4a6c8c809150d363e1b18d8d84be11f26c5c5bd102136260f5813c9b0f0c0c18c8a5b1b0b043c6c1c43306c9360618c8a5a9aff1c5c52946d394a61b4c38b8a7e9afb1d543ee4d7b8eaa1f7a6bcc6111aef1c545314d758b6e16e45c74d6f863a0c7c01146d394a6089c52b8985123a086c36987d71ade29ac3078d749adf29ec6b78a670c2a35d638c8a629ae722e44d8885e9ae31d546b54d6f8d5216cc5fd85cd019e0d5a6b6c80d0f0d35ae4068a829ad30c343e64d658112021c6b24d67900e11a26b2c807083a11a26b1c60f0c16298c2588a669ac310c41c24815933e20525d0c1eb0909205e40b84ab1741357e0f48b95972a0212156c2ad054f0a9c23e4d5d89a217ca6adc10f0be5356605580a900ce01943d188090f0e1f126abc2ad054e12126aac30506c9354e39b87330aa614b26a8c75516f9353e3c58ce29a9b079421e84829a97036c19d4c4781be311a6a4c1eb0d41351e1fc847e9a8b041c3034d4383d605026a0c3a1060e0fe419c483190620182693c65f0cca349a69fc40d074234f63f08d3b986e1f5269ccb71132534de4c88d359046268c6694d33870e1f52698c60f0c3629ac5278d2f8b6634b606f85ca9a570ebc5294d29874e1f52693c63d14dd349621883ec90271344252851a9023204c4084d2389ae17b2690c9991822172a68fc0df0675347628d8a629a3702143cc8845127a25f2481c99d120510ae24c855f099d10a6215806f08513466103837306ad345e35386a916921e6c5a74d158fc2268441689af16fd344e064812e8ad315a42b286de9a231e9c687c2530dfd2236279888c9a1b15ac2654d0b89e2342437e86070f4e1e9409680989a13008427886fd0e061e9c12c4d078ad6133a682cb111a071c645a24d01806600d44f187130e3227dc4f98cff8d721b8a67ec3a319f7012c0a14cf9965e182c5904cf799ea2c2438c8ab499eb1c2c656c70d155530563328b3697e7180428886069737193c5cd49c589d21bf247fc60d0c05211e1d087d488df326c423846e9163260447f484787562742237cc9b108e275423789e5182a32b2446c7a50df911be64d884713aa30640158029004e27445f989e90faa263c4c88997105a208c4138927135e22c4446833d0682)) (q (ReplayFast.packedGroup 6 0xed407f8a530bc232ac5f7870d14e523f64ca88fc86f329ac1bc8c209bbb18245bd4dc7832a1a72610ce511c3d21964d388bd06c90de6535837910ca296a461c8e9118521967288a871b461e2421f839518410de6535891d06f2181c300886509e230043e886f51b452196699891d141e022c432861109ee127c734486594ee394469986490fa60224045862509c630046d187d10f761aec6df43799a6619245338a6b1396283c083812b1bba049452783790fd636841d681eb13322524432813d01be295c18c8dc686f329ac095837914d604943e98d330c9224742ff8625025602ac0528a770e12146c53984bb1ced39464048e509cef272c507802318022f0273ac01f018e367a728c06300ce197405580a91ca229dc3d187c51cea1b0437e876709d635dc5394e759ab21ae473a4e518e121c3c5398a630c12394273ac7d1123a022404387a3100a1bfc411837508c539ce3a383f49ce30e645294e6f810e018c736c0cb030539a624e86451cd21f42735c7d11803272c5078c009cd3021c0318321064a060a1bccbc70fa20de43814e678d72398a732c01f09e204bc3034e6386321f42730c9cb141e13c45e3802306461f4272dc4b10ba137ce4e58a0f1ade1f426e3c7d106b2127c10680229b6f07ac3514d339a6629cc72d8a7f1be624744e580671cc236dc53585ff09e213ac2668dbc9b6f396c53f8dc714de19842dd8d3314e637cc05580a51b4620243c48a870fe626d44ca892b0bda134438a8db69cc3396c53f8d3314e6397e3848a769cbb02ac0528a0f0116147c29084b909f9302660487f286570cac3e84e5b901a371a729c7dd1ca6269a72cc151149d395e05580a90ea61d543e2879b14f534ce03180671a66196a728c70f1ca130ce1fb8c329cab1e243fa4e53932a24ac2f64e5197de298a648c431087e10e46484d339a66368a727c5bb1a452fbe05580a517dd39360ac8a4e9c970c7c3e84d3380c6019c3bc8d330f361aec53b880d14fe195c38786df098e298a699c7790f1237cc53780a7014a018c0338e4b0d721e8c36f8a87101a29fc32b86650bb21fcc4da89af132a26c44c989410d3a07ac5278d3302b1392e044808b10121eea724c4390fe9391e4d2827111960f3a722c10f072636e421f89e106c938ee1fc830706752ef61b28bbd06c5210642080849be729bc03180670cae196c71d8d910c1a29ac30b8a630b7619846f989b5135e26544d8892b128217b4282c5050d3538ee71d8d909c8719846f34e3b949e19946f38947129226e43328df29b4b36942f64e1799021a72412c949128d208e03380630cb62a0c717845914b610c448e8a0f00ce018c4e5865d1c761f441818b9906360f9452b8645081a0e2424c87e11346269c411882511be2644459847f067607ac0678a4f0bc2186470b4e3b9c5e116452d880b14fe0e543ea8a830f9e283c4e589911046268c7218a7b0fba1f843aa83f714e638ec35f86bd07e606040114e439322208c4d187cf1506247450789cb1722060432287471c520fca71fc01f0302367a717c80b1c5e247453f8809150638fc720c79d100938fe71d83ed06420c6c52d8a571c7b0e5471b4e3b8112019414d8217042a1f425e5cbcb0e6538e61df83549c6f34ec6694e358a822e4c1f486449c67130436f4e2f80ca018c3f58e2f063610ba717c80b1c5e296c3f58a8307ee29fc718c3951a7938be3f58a8307ee247440287d1101629fc3d187e11346208c4c88d330112283c1be821304b538b605380a50772186470d4e2b99320ce2713c9a70fc138960f58db91c4e1a72711c4050fc1371e03380630cb5360618d8cba9a6f0c6c3e8491d9c4a2a0c7118d810116021c401880b0d2229fc31b891d14b60e543ea89911046268c69b8c4314be38a462a4d379c5a2a0a48ec65f1c4a388c4058a7f1b96293c48e8dc715060e1c1d987d51a6e295a6e3ca831b96293c6e389911046268c7158e2d99a6295a715c31901f60d54714c3f70fc1389e66289409c4b360448e808b010e19243484e239b02022c04386969c43021c5078145018204ba709c7e1044e38064d688b7067136067098e011b02197c04580870d2a18dc541882d94b62a1c044808708d633444d7882d13421f841fb840d07fe295c62a8a5e9c3f1f4c4074e1d8156029438b8521098e29ca70dc0fb02b1386666087e09c2f1f5453f4e1599821fca709ce011b02384c4074dbd8156029438a8dbc9c27247430587d91c022a1c6c08a830cbe022c043806500c60ed42178a57081a1f844d0882d135e1fdc218843914be0c8434a863707dd38462068e0f8d3a38363f08e0b986a250a704c0a7014a0494703c3b702ad2f4e3648bd29c0b0c1419c4e0381ea0d62700c06300ce1a0c404865a9bff049447f4dfd88e21a726fdc3bd01f60efa6fbcdd30fa124760338063123a37dc34186569bef376c6c0c65f1bee36026fcc74307e937de6d1879b14ee203453f8df58e22294a648ca5f1922296a6c0ca7b150e36046f9c7f30f12368e05580a90fce1f126c0c721135e20b44c78da30faa36046bfcd7f14e5360605580a9011602243bc87c50f761ae41d083950fa2360452b4df1928237be41689af19a137b6275860f0a3d37ae30787d89bd3293c6f3c1eb0d39379606f833c9bc726d445ec9951179256e4ca895a9bc326e460885c89bbf) (ReplayFast.packedGroup 6 0xf4126424f807a093a26fc03f09bd138601f84e0896f00b425b4bd9805a2f6225ac02d09690136013804c81d300a407445a78146169a071c02901c5376e3098e089957011c6554d0d806a3432683c0351a0d13f602384fc89eb011c27a44f9808e13e227dc04709f513de02384f680a7010402945b1815616c207fc03101fd04060188100820700c4081430181520c020f8c0a703e1013e020804e83e7029c0f94051808201425edc29f17b52f260238bc8825f010c0974131808604c209ac043026904ce021813284b3011412c4137808604da265c03509950416018810483df029c0f7425d808a097212dc04504b5133e01a84ce899b00d4266423b806608ea11bc033046d08e60198238846b00cc11a49278abe376a215c035085522e608787d5131e26c445c892706d20d9411e87cb1abb35743824f0783d60e7c23f4f05835a1974781c073085d3c064da8c8a9dff13cc3834efd8e0608f477dc3631bc61fd277cc4970e0525ae4c0896a9def34ec6bd4ef597fe2fea779c339116726544594ef18ce62c524b3c9a512cd264e4ca89930fa93bbe3b887490abe1b7a4d1c7d513462642776c1d307dd3bae3b5876d00e93ba614783ec907b20f40424ee785760a6a772c4150fc13b8e16d82d906c53b862288edf8ce21fda76ec0db082a0cea41cc061127a20e276dc6731db316ec2f649e1860a043c1c6836713c217d276bcc351251236646c8084902b20540074eb39d661a8265accb507d923c64c688f09dab0b3c16683629da7033c19d4ed18f9636e2477c911133e23ba767c211041e0fb2766c7891d97134437e4ec9821e2a4a4d1c9a513461f7a763c78910093b163328ec38f161fca760c5a7170b2e140424ebf8cbe17fa75ec4e30bfd3aee34188049d73217c0a04eb784e20fd275ac5bb16293ace2cf851e9d6316b428d4eaf898a1b7a5cbc3f507da067c5cb4c9f8efa327a756c085107a228247ac99d11e93aae186844907a13aa612a838488cf07540ec8bdc88cb119c04984649d4f269c4a28dc70fc1369e3628da69d4b13d42c585990f893a8e22b8bc89d430bac14d4e9f8ca6194403a4e9d8cca372a74dc6690d4215dc2f64e9980e201cc2134e9783b211a274ac35706a606a40804e9387fe2be25eacbd51d2300d43714e8f87220c34746c43306c526164c287cc98fb011463e4e8b806200d42f04ba98b6a2ea2744c2bf084d3a1e183830515ad3a1630585de9d03290c04c4e5983aa181a6d5c6a70d522d1a6b4cd691b5636e241ec99d1079376e24c85449b472cdc30a8b0492571f346d585ec923f00c401a85e290271fbc407437986da29fc53983791a6602ac052864914ce16cc38a8a631012368c54387890cd61fcc4da8995123e24ac4094dbf9b7e29fa6d9c085022a210c4bd885c9af310c44024d6f860e0ce24d7c4590709251e1f2818286db20346ed837906da29dc4d786190c2a293c53184d71506202c543866b03d61a744a28943128e26544d289491256268c4dc85f519a6322c66881071b66295a5ccc305175526be698837906da376c5cc8a770bce397453184d7150602ac05480a7014a022404587ef0cd635bc3e287890f762fec35d89b5135e1b7c4ca89b10bb224ac4a085f50d3a041c0f58e589adf1d4c3b38a7b0f16330c5fd4b998bce2e645394d3190162a1a64ec7530fb92e6653b870b1cba298a416c3f70fc50db6699836d0c9232746bc86c106f224743e8882d0a82191473787e71c6920b653386c10bce272c507808b00ce133c6008a5b105a295c74285b301560294290851b0c3634c42688a4f1236043c4d889270be520b64e58a0f1add0db66bc86c11a660de448e80631396283c0338a830cba1f447408b99180239bc74386150fb20db4543866b10593a1e36085e7141e022c742c4f51d071e6c37e4e818d8215043228e6f07d22f4264ecd79104702ac054879b19390db66bc86c10fa2247404480870f5a2014411836d08c539fe30a8bee9cfb265448f85c89cf7323c2e44e2f932a247a6f4c3e90fa12dc62e48b71123d35e61bc806300ce2034541880b0cba2a1c3358d79136626bc4d289b1134625046698a571c5a37a26bcc80b150e19ac6458cd51af210e452d86b91a27297c610c3210fa125464ca8950972326d4431c99510c50de61bc8a7f101a2e441bc8a7f14d6018c033860b0cb92e466108a5b150629ac48e8601020e344c52b8b911c5e297c21988649c5f34cc52d891d14d6180408385ff1396283c5cc849d0c8a0f947178a871c3f10fc4324b919a660de453f8c21123a29ac3008ddb1a2617fc05580a90112021c03280631396283c04580671cee047c3e88e1f178e2e4424f818309ee2fbc3c388231cf31eec3e24e1f9c3e1f4273bc3bb0fb1344e6998ddb06f229fc48e8a6b0c0230840448087141e022c0338e2d149e04bc68980c71cee2a1c3e88e750c8a1d04402882308c539de30080c714b6022c0338e790862112473b8a5e9cf3180406381071506296c3f78089010e022c033846b03d60e4c73b8a5f07fe0c3423f8c5f06c939de71f83f50fa239a63a3864490cb0c14669838910c9398620680df073e334c4d38995123e22cc19d8e518f96172a610ca6b06f229fc48e806300ce19743058bdd0bfe04ac6104e1f9722127c6cf4c218c16382473087d914ee018c4e58a0f0116))) (q (q (ReplayFast.packedGroup 6 0x3f1632f810717b93f0e2e1881894eb29d451c8b949f831c6c5834fbf8096350a7dec99d137e2a8c1db8aea9f77140434d4fb98c1a3ede09286009f6b1ad47d9c5c111953ec61fc833a9f5f18342ed4fad90623eae2d2869a9f530e943ea4fa78dc61b7c7d2c2c3046915a62b485b09f4704941bf440188023e8611183389f3f170c2e0816316e93db62d989b5137238bc6648f6d10ed3e7665785c8996332c44c74f9b904a1a6a7ccc2590042081c5ea4f9797da1fca7cacc8b1e0e3e4e41589ba9f23168c5ca4f8f861a0e441b14f8d86760f44783847f031a02c40d98f8b82d203947c4c85110d93e1e22483649f0b1abc3c588cb13661fca7c1c59909e93e0635c86fc9eff1de43704f7d8982128a7bdc6b90dbd3de62c585b09eef1f3c1bf4f7581ca0ace40d8852844b08941fd82fb04ee0aca7b9c165171d3dc642888349edf028c04f86a094df29bc00d80170032245a7b6c8250bda23d434d4f6b896e003c47948f5892215dc2e585c901b214042aa88f49ed30c1c4654f67989616cc315857d1eb13d9640c886c9ec706d405b818d02cd0ace3ac82b291eb12dc47688f510221acc2704f6190b621027afcf111ebb232c4d94f598d5a1aac353803f0b92358c25880d91eb13d6e01f857d1eb3138400788fa9eaf12cc2e44f55959219845634f538872272c617cc2f0fed3d464358b729e9f2dcc42780e29e9b16ec2f84f4b87560e8455249cb87f2272a7a3cf471e9319943358b229e8f2cbc3308b3a9e8b0c341b14f4385121d327a0c68b0d1a006a79fc58d0b2e147a79ecf25093e180a79dc297172d144e28987c49e73260c49a898712f62d8c61b8d7a9e6f043c2fa4f359e6a2a9c1d78a8c9e6b0e6c1cc8a889e672b943aa8ae09e632d1438b8abc9e5f327c03a84c90dc93cb612987069e570a5c775874a9e533bac3a44f27812e164c3a8899f05313c9602380430c053c8e0eb81349e43165c27e4f1f9e263c7621c87f69e372d4c3aa8b449e33074c0c14f178da629ca78ac3ff1af53c4e6688ad69d2300cc7484f1188921fda787caf715c60c3422483ce9e1b024c34b4f0b806600c41ab4f098d921a4e18e87d08d1f1a4c04a868e9a17024404686969a131b1c3e84a4b83ae04c2523c4c30a31290e25c8518947f075c09b4a3b8d861bf251bc35506b60c7411b421f814a014a102c30d0d5208fc10f827d06ce081445f4a33945e2a9c1c98a88945f0ea41c88a8c94572a5c0878ade944f283c32d85da941f17840d585da923b24743238a0e944704ac1bf4a0d803a0c7c5064a1f99261f7a50dc047008a1c1a2f4c5e906cd26561048994942f2a2c1db8abe9427089c5f04a0f8c6a192c4cf8074941b03d4501c35706aa27be160823693970c1c1ce89c3844e0ce24dfc433072211f24d8c5410945269630a87d8933f1d2415d8750933b07ac1d48484932b0adc11a498d8d86342a4c5c6c31a11008e4f580229313279c4c4498793b6261a4c2ca031309260e4ff89829303281c4c0497b93f625ea4b8c9e312e125264eb8948927b273c49e493993ee24e249ac9f3126924ce4e98932925f277c497491793de245a04cc9cb013124564e58914921b27244864041805e010201bc9c1006d236e01288da80a700bc029404f805e013a028c02f00a1013604e8039009902664e180988037006c04c40198032026200bc0170131008e5178022931328ac0114987943e008a4c2ca470045260e52180229303292c011497b947e008a4b8ca270045252650d8022927b284c01149399476008a49aca37004524ce50b8022925f288c01149179466008a48aca0f004524365068022811f023c011408d811a008a023c047004501160228022808301040114037806e008a46dc9bf0045024604880228087010c011406191b60182007c8db001d231e46d88c690ab236c42a4085927a021240ec93d1039242649e8916906f25ec41b481f92f6207a40dc97b103524164bd891491d725ec48448a792f6229a439c98d10e520664c6881890ff263443f485b931a216a428c98d10a123a64cf897091a7267c4824893933e224a427c99f109d22464ce8890910326744404857933a215a43bc99510ed02fe4ca80be919726944c24495934a12520ccc9a5033122b64d28934915726944654875936221d2424c9b11091227e4d88932909723a4425484591d2211241dc8e91075227647488d290cf23a4433489b929224e243dc949125d156e4c0855a856726041594205930208123e6c98b0f9921e64c487cc90ef261c3e6487593061f322adc90d0ab512564758494862f22b418b487391560c5a16ec89f05b90ace44e82b290e3226c159420590f20812425c87b0409212643b8204833321c40cc484590ea0662421c873033102fe42480be9077212c05f4085908a021241bc8430109018641d8060906b20d4030481f906e0182007c81f001d207640e800e9037206c00748199032003a45cc39b117104ee1c6813a9ddf1b0c7194d0b8036342a684c01b1a112dde01e8b769d4b011c7524df7819637da732c01b1cc93aa635d8eee9cbb185472e4d1986463462631c6af18c53a8e0238ea29c130c8c7544c4d86363132688c6c51a2130661c78c18822f00ec08b4bd18d822f4217ec0a105f9039601480e481cf00a4073422b805608aa08cc03b0231045601d8114849b) (ReplayFast.packedGroup 6 0x34b45b9833d03ee40ca800c66f0ce240041d190bf0746189c06f90b9200e2b9c2249024a00f19bc33890b708964052800c66f0ce242cc800866b0cde19c4313902715ce11241c58b7f07f2401a813c3071f52263c5c484391f6200ec01e836b14393ec61d28fa9132231b481348fd91fa3c7418390bb15722ab41d38d2901be26446368fb0a1831dbc37250bb8cde19c41d190bb217f29945148b1d1fb234a285ec3070806352a85dc3a3087240961839024a02b037c1d1866f0ce20c1c69490b7132201f46369015067942e6051809f013a1a8c0a18863128942de06f83a3060e34a482b89911332302c6368c6517ee0cf410e9039007600e409f48fd91fa2ae45568f1d142a274452883070ce219bc21c87f51e960fe480687d51322302c63688ab1a823fac1e781f905420b5481648fd91fa3c7285ac2710e9523f6338866f11fa42ce5328a29163a42c61d28fd90fa923f621c87f511fa4006051809f14fa3ff63518c791f5123f67fe88b311fa0e747f548fd9ffa31747d48a9f16aa22cc335865f060e0fe41ce89cb1ade0cec5a0821b0ef223f27fec7890cd6197c18388cd2002100c85783cf07a22d5454f8b2b04e2056c092863f0c8a180430387e70c9a12742c8861109ee3ff42a2500191c2233433786710c4e0c1c1fc839d08fa0f4417c900114822dcc4358169208e303482250019f5226446369000a15f0e943ea8bbf1fd5415e1d290569f0f0c347c350ad8872427a855c0f3035d42a62ab8b94a14f0f3c1e9831502d142961b281070c01428e38b87110e362b2c5669099158542862ae85b0a13f0ffc6cb509da092184c55f830d184d426e52b8017003600644a450998d723252843c665210d425e66087f6941314bc48580611412003a84ac1bb016e05a2284c5a309aa1422849c1c50cd22dca848cd3b1c45305e60b833aa11f0064499508d96ba0e9c83a8a88a11702c407250898032260a836cae720da2a7a7f2c307080a3f9260ccc1913b13f9677289a7134222cc5fe8fe4a107420c843c7f71366421661a8e22a10728a45328627060e19ac711907f162630d45498613184d42067728c931db941fe3378671060e101471189a7134222cc5fe8c0706760f441e787f520fb034c41f507b9ee2039283cc9ab20ef209434e50758cbe19ac7dc8aaea0e702bc2df85f0a0e31e2c5a4506f8b461a82836c65f0cd63ee4595506b8c16186454a50698052009c634813ea0cf2b6c54990491625419626386e6a0c704940aa5061898e176a82fcd6f080208745c7505d8b7e02dc2f8505b8982176a82cc30708020cec40f80b110de05a282bcc171f9d41560db869ca0a70c1c4d389a1116621dc5fe83d1079e080c397828100b6088c0b480d9067d41464348830a09f0c1c4d389a111662ff482383d0a09b1cbc140504b81c20cfa824c6131f6d411e1838feb067603640b450458b7203642e54c518cf63142821c5850bd9410633d8ccb194d40163379004a07f1aa4567503d83d62a2a81dc6110c02041c0928d95157d40e641e8b73207240cc690503981ba035441884a9102940de35686ab102940d63358ff0a06716dc2dc8814a0631294371502f8d723e042788bd4a05b20f44208819095220c2815c20f053140a64578c6d180e322c3fb8b2d0cbe184c3008c27024a2ba2613c8bb13660d943fb8107184d404e5c48bfd180e0d8c3fb87f51dc208fc3379012a04f40546a0502587f23fda811c5b3165d40862198aeaa03f21b443788190952207a80ec323064a260280dc125203318442758602a02f09542798fe6a01f1f544c88c0b201d40563ea898f180e1fdc33786710fea26446368feb1156302c10e802b060e403480985b70b921234465501390362064437884102d20b541eb5011907a20c425985d0a01f20f4420883109522064806c5b901b23482254c5b709521722805cc5d1199401e1838a4114fa401c4578b8917fa0d94804cf61016e0f42803c3071fd60cec06c90069b1f263c4cd8b891056363a803ca4114fa3d8480388ba9ec30d947718f61022d401e45583d1107e0f3a47ec2271c5e23f462e87d5148229f45a08b2b024a181c30084d10c222c3413588770b8f172435284a50dc909ae0158fcd0b8e16941358508a00b31c434d5003936a22cc4dd882b08720fe423e900184d235ba7ffca5b149e376c5354ffd8d821d2a44bc169112e0a027fdc60f0a413fe62db86b510ed3fde06f8f0718ea0cea7fac7751fe71b24146874a9fe316cc2f84fef821e2a22453c0b102d221bc45382fc9fdb16cc43b4feb860e100c7f4c0e106753d464dd882b136622ac4da88b3060e10e41fc83d1079e0cec23e80b102d20b2c7a84fe78036005c0224fdb95763f6c5aa4fe58676063c1e84fe38e66154c39b4fa58dc61b7c1038fa49fc321ac449828107aa02c40b44c778d7231da7efc6bb0ee61b927eec6b90dc13f6e1d28b1f08723e3464587f7165a197c388871b169637745874fd99322266c63688ab10563f56183843907f23f527c6c9bb105626cc45589b511660c1c21c83f91f193f5e0c7883f85aa20fa7eac33b07a211f4783847f0162063417c80e510a221027c5c0b11f153f4e2c989269a4334843ea4fd1913a26ea7e7c3a508030c1c2004fcd843a088c6ba4fcb8126096a7e4c4b11cf9303e06f8c0f1a593f1e2db85b91021)) (q (ReplayFast.packedGroup 6 0xfe418383a518da0cec0678d41043a086c7e788ab0ef217145428a49140a0f0c7a38b2f0c4e19247fe863d0c7e178c3f686170a46056c0cf84a516223dfc5a983d11fc210d406b9093102a134c2de86b509293dfe35d8f7e9fc3056c33683c307a210d4849884f1fc2039439080ad124e02540c1426787f20c1c55e8b57074a0cec0678d41043a292450283c3027207ac783899d01a60f042188433086e099c5758141020e41fc2f3811906fe216480e8487102941fe32f8f470c923ff42f184c70c4523f61b58abd16ae0e945ac87d5132231b42e28a49140a41fc55188fd21722cec85b8b2ea173183455e8b57074a0fe438b8b45060e0cec06787d50bc226642638825043e1a740ee815902a204941de50b787f20e9418388470b7626444c7887518da22b46628d41067642dc2f6821d20e612447ba48fd95460e941fc83072172183447e80cf06762efc7d450b987f20e941838993128a2a8c2e28a49140a2cbc4238991131e31b46628d4106760874067907311fa185c588908301ca2134408908789a6437a841c1e90d3941fe1fc8d291322266c636882b1a8209a44ce5075819e178a833c6090bb53e36057811696b718342ef48fd8c92177a1b5c8fd060e2d6c202836b14a228547c68aad1c46269c4d088b317fa301c21c908707a20f3c3fb8c8b18ae1fd40df82d50cbe2abc5b9886b208e40941c48a8920922a9a7c6c36b16b623f421c90871f1a1fdc645865f155e2f740839053151241d44328aa6a0a70e7c84f8fe5a10a237a7c6c5c51f1a0e1c1cf8a891f1718643ec49bf986a22ea1b5cb5b080a23f41838f8b0872421c83f8fe51c46269c4d089ad117a2ff4603882b07a21fdc6458c570fea06fc32f836b20a602844df90c49fcb41fc8438b15073a3e347f287f71916420c32f9066a0ff101418390b90746421c83f8f8d0fed0dae01d803d142228b41b590491439414e18389a117fa0f3c16a83d1134e22cc86c8085106e2dcc44c886f20a616e48198169043a412a85cd0e32103324c711507f874642e41839081210e28a483f50e38746347a862ca4d14b2412453450b994ca037c85c4f8b96b6101418385c5218a1994338843921c60e747f28e23134e26844598bfd06763e2c1e850e39c460e8c870c9ad1056427a862c5c50872421c86287f6a1bf16f42f650dd986a309a86cc02900560cfa814ce231c161a6a812c39f20493d4e30d8f51876e1f625adcb5b11fa203455d4b5b91fa0c1c5ad880d148a2a0458f843907f20e748128aa11ea61994338866f0cd62cb481490d90c263fac5748f5116fe309c455883e9ea70e7421c902515420fe45008a45060e3d4c3fb89b5137622cc45e882b1ade11f412f8f451eda2ba459690db876e32f27fac5b30bd93f5630d87d89c0f04943098e0696f7183c5bd4b5b860e17145ad8ff5148a280459c866508720fe41ce87f7136a26cc4dd88b3115620ac6b7833b08020f3c1e890c908fa08740b0816505f23f5285ec89f128141f61d190bd080220ca7fac80d11f93f56072884d112220447da828096b723f42e2862708722d6c8628a81148a171418387f71916315c32f8671165a182c5ee81071fea2a847dc8ae907160d946139029171222ac46e8fd49feb1fdc3388c570fea2a045228627060e0e8c1fc90c9204e238446f88b3115642f419d907d079d2d6e21c86270b8a2d6c86287f496b723f431385c507861e2486d90c50c92247c3fb8c8b0cbe41ac31e863f0bbe176c2af84991f6203e40778b5b0306019404a808d1fea249a86dc6490c4e171486290270fee056c32f863ea1b3197c3359049165942c6858863c91fb23f4868c7db101d400e3b386de91fb23f48688ab9073a400a86bc6e521ab26543a750d3932a1b82801c8fd21a2400c55c50d1a00226d2867c3250fa1433635c8f7ea1972d3c3548b40a19310e4863c3f91e0d43161ce8f8ca1870c8c85fc6c90fa142ee1918bc0a16f058431648fd91fa3c72677c23d19dd42ce0e980cca163074c32150a584ae1c1a7ecc5230e91336e5948cdb164d3ec60ce80c301fd23f647e83070786197c3328fb115722d5459b86490c7e056c21c90271fb142360ce85e2a04f0c1c1fc8f0707a23f6e45588de9fb3199459b866b1656197c8368a9f071618347fe8c6d184d3ec633288fd0b8a3f6c7d883a70faa264445586650cbe23f41838fd91562192431f815b0872375a7eccfb1074e1f544c8866f0ce2199447e85c50872409c5188a6d1fb1409e455865f060e192431f815b1bad40565828ddd16653ff6324891f0bb6177c31f863d019e067406181830932157c19d8095010e0fdc2a287750fd93ec647e866f0ce219942e28ffd1f6228c48588ab09f6319ac32f83071f622aec5508b2d074a3ea47dc860d131e2ba45c4844921493ec67fe865f0c9218fc0ad8fb09ffb028c04f8ffd14a13ec6335865f1f6242345578a890faa3ee44c88aa711560fe47554fb18cd6197c18383a51f52263c5c48fb1007600f45088a2d06ce3ee450e4fb1874a3ea433786710b8a3f6241fc30706760f441e780d9037e20fa47ec8fd1e3a19945188a6d15622c5459b84391f61401e3b787eca00331744e8cf4b0fa923f647e8f1d060e19c4337866b200229444e88a1515722ab45538b5d0faa11245bf900d1322263c6058c6d17123d847a28ee301be) (ReplayFast.packedGroup 6 0x54036913b901a261289cc1eb1a5e44de657869ca25b201c4c2494786ea1c1a036c9eb00da19ac898491f881a1a8c70587e480db247c034806d0fb6196c32e8e8b0c2a005400880130c3224f44f1912d13e6251c3858938a26b26ac895c8251bcd251e4f989eb002a004c0088947140e44ac3c48bfb136630d43ee87550f3625ea895c9eb0f9e01a400a801300221bfc37e823d09a213d404a85970b2219140c1831b064225244f089da928f1f3c034801500221e8c37e84f5012a1a1c2c88805128e191248fc0150026004448f898522560c844ef80130022005418c89491886269c459912d13e6272c4e95133896612ac5c7512b8022004c00a891f130a27ac4ed912b1342301c66a91319016281a896c7cf1d2144ae00a80130022310c497831b19a62522894c7e11ecf21d44d0491fa252201c50389eb002a004c008891f1ece252248fc91f13ce276c2d9866b060639144e78031005e0c6c1dc8f1f136a26e466488251fe2041c893814e9ecf201c50389eb123e279c89489db0b6619ac1818e45139e01a4018802f002a004c0088f67122e44ac896912f829e1f5c0a8512d947e04dc0e7863ea25707bc0e391230c7d3d9e33585b31382009466a8f6d136a26cc7178cc910ee22b47b385eca253201c50380150026004418c832112920dac4ef512783ba1a72892c5930c85448e0e681eea24319ac78f43af875e1f523b9c761081e1f923b8c7730ee201d288fc0fb06a94476038806f0f0d446e1fb8358a233136c26e8b74a22f108c2128074a22b230c3e6510f8582443a889c1790c85444624b84fca21f067c217510d83420fca885c3ef05720fd2169c2d303f609fa884cc5507e60ba47735107876a2f941be80c108ae04c2882c45907d9440e2a884b4a2031ab487fc30910ed2e361108b8c9d071b0474150fd88261d843ef50fb8d5a0c2446550f9876a0df2878c03f106643c287bc33b181a172a87ac1cf025d43ce36186c512f543c62c190ef838a2dca876c36505ae0d9a875c5bd09a617ca624c5df0bc206b462450e98986419a873c0190036010a33bc677194d43963cd86fea1c700c401a85e4a1b3180c2cb8caaa1a7132436f50c58cee1fca85cc5b50c5942de06080fea15f428c1e74bbf81be34a45df833aa14707e41508280a13b16cc2f8907f9b761f5283ec14120f3219c4985059936a33247f850579342227c315504f913a26b2825c16502c20392608cc1110f1347e1cf8d1ea08f16cc5564c3b8f0630ea81dc03f007617ca81cc6af11953f3e030891881af0c1c201904a80a7014c56a8aa501ae3f3c21c90310cbe19ac5638c43135a30d4415901d1516412484e8391157d40c621c87f7204f26cc80fcc35188540761d490ac880f101c3f05013928a3a9c7d64ffd894a36ba7f0ce0b0fb93f3e86880d780a62b4c40680d69f9b0ea47dec1eb0905035e0298aa515a21c6c06b4fa9861a0d947b085b9015e348206bc05315a23d2c0298ac315a22b543ea898f1712301c06b8a8b08721fdc645865f20762b1a136c2471e89035e0298ad115a6035c56287d5133620ac4cc8c65131e301c4c88c0b15aa295450c89d5154a10e474e81eb1b321fdc62b8c8b09060ff41fd867105f240e44208009001a0c4c42d9013023209b40a04d8fa1a61d2a509c5db11fb12642af84cc81af014c5688aa501ae1c5c56540d780a62b447a5805315a22b5455280d70801171e31f84959f62178a06bcad101ae1f9c85140d795a22ffc06b44018e362b0a06bc4c720ce2b1c21c8c8a80a70dac55e80d7073a2af40298b452102284a029d08100a50e9635f822f0dc1014e55e83a516ae23f45908e23134e22f41838405157a438c5518be10436014c32f84951c5e0c1c2e485c710ed014e5028abd17c2087471189a71c5e3fac542840114921014183833b01b2407c4d6882b21c62a8c06790291b1e07947d4847d00a610d430d902d0b462c427d4c9a1113e269c71782f908ea40b482785750b6a18aa47ec8fd157a0e945ab8405060e0cec06788b1162217145428a49140a3ea430c8cf91546198433686691dba07ac7de85a51c46382c3514fbda0fa41645b98435204d3ea65f08405060e0cec0678abd1c4626b4415826900a523f655e83a516ae1014183833b019e22c4588840111fa186455181eb1b1f41e471148fd819e101455e8a85149228147119029135626b42d285a3104a20ac841869d00a620cc0f282f916e522c630a8922874b0e9484840d786d62d6440680d68b8f1a9481844958b662cbc30990490c022bac0838d8280a72af4543899d090a3ef455181dd02b23f54029426b83d6039206bc36b157a2d5c06b87171689035e1b58b59157a2d5c06b8fa9132e22c44c88c6d18162c84857898f074a0c1c24a865f0ef20fe46a090e30676086c55185c70ef2086c5908a85149216cc59786e10d7a1afc4c0811f0c0e1804268861104d62c4224ac36b157a2d5c7d48999104a26444558c6d1816263c5908a05060e0e941fc833b01b242bc54290571492350410e901f04361de434e869b03ca12542e3c5c710e912566a0821d07f242bc82b83a5060e16d47e690470b420f4421a900e84cf16d42e440d786d62af45ab83a516b20c1c1fc8717168a1f544c88999133631b4632882b1a8223f432f82671546035c7dc8aeb0866363a06bcaa30cbe)))) (q (q (q (ReplayFast.packedGroup 6 0x71c19d83f707dd351e4ed8015002600444c183890faa266c415898f171209844e78305065a01a4018802f06ca041c1de814f13bf07740f781cb038e4652150c9db04c2273c1c480150026004421983f9054226244ef861913061f544c7899b171220ac7a2919b08f9277e008801500260a8474589888543276c219809913d609844e78305071200c40178015002600442d982a11266277c4c28865234e041c8cc8d4693bf0a848d8832d00d601a41e1842707f2276c219809913d609844e78389006200bc3ea8c5b131e07745c4919702a10a8600a80130022277c42389ff054222ec61a8e3c854309844e7809913d6277c42389ff0c36278c4ed8433060a0e2400a801300223d141b28111225a16cc1fc89c91382009471189a7134226b471788b310ee2ff4415916d1b5e35bc0ff83cf095a129c1508b8e9c7b201c711898493bf276c1c483f9132231b46b78433131e2e247a2899b105611f412f89d2813309844e789db071200540098011236e279c8e0861313061f544cd882b0132277c2198fa91a8e281c0ee91b28133026471e81c704c2273c8e086130132048c1968031005e46d271ec261139e02648db89e7238238f422e900d140d38f619689db00da01ac03483ef085e464413089cf13b60e241828015002600448e0861313061f544cd882b131e2e248ca836503ba38f28e1c06d00d6004c1fa879d053546564ed838900da0054009801108fe351c1fb9194a38309844e78099024601a4017803102a2448c30051678c1a178204cc261139e00540098011013246dc4c4500d93b610fc1308389201902664ed8099140e10fc1308389201a0044009801522ce26144ed8099140e10fc03481ef04c2273c1828389006200bc0a8810706ca230c4cd91bb901a4552806c5e7139e0c144e489c1002a004c008861313061f54806898f180e2e2477087f518ae3d828b3c9db0132281c21f806903de38f4432409984c2273c04c8011002a004c4ed8305071201b43e886a52376184c306898313ce1f548b39170a37701b43e88035006217848dd89e6a37f0fbc403842ea37702648b391baa37b0a541fa51bb8022005400989db060a46e44d38cd3101226128dcc6a510ed46de3068e8aa36b0ef40a74099901202628d9c9db060a0e248d98e3d06c946ce00a80130022230c4cd880b22a946c640389fe9c7b09844e7832d006200bc0838151029e184c1de409980d207bc13089cf13b60cb40358015002600444c2842f013246c43098e3d130546c613089cf13b60c141c48031005e0054009801102a2041c405898306ca3636461899b16c50d861828389134e26b445988bd10560ce46c68360a2c71edc8b1409993b601b40358015002600442188433125e0fb404c8804a35f34d446f4883910609328d6c2950ea146ae178846aa3530a5422d83f4a34f103401988e111be22cc43b8c3506721a945be82270ea61b844f951a5881a10fc1828389136a26ec45988bd10560ce41b191a384be4686206847ca33f0a6c1f9519d860a0e2421e811306c93fa62058fe8a1532704012835f03ee42a28cdc26313a5316e3ea8c5b08fd19ee33d84d50bd946660ee81509a8f0e242198d4681330bac04c87b30535465e4ed85e7060a0e240368015002600440838137039e0d940ea8433232b0fbc4975193839204da854d0eb10293fde25588188fcb30dc5b14261802a004c0088ff71306276c182838903d634a44c7899913362e24632882b0fca26148c98363090624cc130814301be26248bf89171b96199485451938022004c00a87e5130a276c8c8c43f215320245034edd8cc236e23f2c015002600447fb898313b634a44cd882b133220944c88c6d186a07ac1828389081a3b7419c8f071aae10ec21e81eb139227040128dcb0fca1a8c2bc90a89fef276c7fb843f2261463e20680df23114636334906e9fef00440098015101a261420681eb13b60c141c48ff708fe2624470918b117a2eac4f5518b8c163a2a878c40921e1462619d88b3230f269c6695185971225028b9c2590e0d34963c8883c905f00d4019871122e512d61388d24809b23b4417804d01be12d2228c45106ca070c3fb51838162059a8c0c7d51b7617ca8bfc035006219242f1517d8cca1fdc316843122f7056c1f748d7903e235a7d4c449139227043ea898f180e2e24645844d0fea315c7d45179891614b282ac66d20a945de08985f0a2eb181c30484f6a2e733fc4fb517190ea263a8b3c015002600442da85b322cd3b7e218865f100911362268edea2df15546d7516da2da11fc0c98d62a2db065c6b1516b8c2218028b4c7890ff5459e0118683122d45961ff87dea2c71ee404c5161880a268a8afcd390fa945764c38439064224ba227c44f1dc61fd2748c2950e9501b600a8013002201b44c187cf1d2227cc38b89d2a2b710fc1b15157986a455c3ee51598f36321a8abcc0b11961b3c2e451558faa260a8a9c1d903a60fc28a8c10703ba053a8a7c1eb08fe238462e8da0a29b2f8c680514b8f9e452637e91478e061e9c12c514382b2055409181ee8d571aac3568810a0c700c4017906280db1f3c74889f300da00d40178015002600448a1860f0a3a13ac49c91458e1a24ca8a1c015002600446808932943f287c19d51418772273a89fc15902aa07240f7513d8ed21d22036c0110026) (ReplayFast.packedGroup 6 0xcc373842f0ea61d9c3718cff16fa27ec3528939135226843c5896b180e392439987f5096a24ba150c82f05413386012806d006200cc1da835693c71f7c4efcc3511bd20be00a8013002220bc49949db8616232a16bc25b07090b3616b82cc83fb07f40fb8338859b0b3423e49c98d764302012c9d3002a004400989c913e600944178982939300540098011004a27064c187171265123618885b91195098635185790b4d05ae2538b8e804b05ac01289d700da00c401987d706ad05ae0088013002a00944eb89db02d60c3449789c1130a0984036803100661234503843f06ae0d641fb87e1134e26b462e882b0faa11fc4ff81eb228112360088013002a00944eb89db02d60c3449789c1091a26124e0c06d006200cc460c41d06b11236130848d004a275c03680310066446c3f0416b804a275c4ed806d006200540098011006605ac219892f06b20fdc20e89850fc2276c0b5843f140e0984246c9a718ba1f54150c80b13fd05ae0b58261804a275c03683871e1505ae01289d700da00c400a8013002200cc0b588bd118623844cd87d504c105ae00a8013002205ac4708c5d22aa276c1b18365020e00944eb806d00620054009801100660d5c1dc8933127a091c08789f7229a008a130c9ff06ae0d641dc83f71b2e24f20b5c9db06ca041c01289d700da00c4017801500260044019835907ee11fc0ee815103d624f204cc6a50fa1016e2da85ca804b276c02d8a07087e009404c8e3d137620ac4ef4099813227ac02d8a071a8e276a012c09913d6016c503866b13b610fc13089cf060a0e244e489c1006200bc012816b091a211c4ff86190c36279c4f185b3054222ec46088bd181631b443d882511c226d48b68ff10cf63eac15387fb020e044c419814f16e6077467042a193b60c1413089cf02d6016c50382a1087e0e240348031005e0d94083814f03ba07bc0e38e3d137620ac8ca4e3d93b602644f5805b19aa281a246c9db00b6281c04c848d13d5351e45e8883936a3352246c98f06bf301c66a42a186be072c13089cf005e00c40ea82a086bf026413089cf00d200c4017801103de04dc150c151029e05ae3eb89db00b6281c21f8d4680b7026413089cf065a00c4017801500260044150892f00b605ac246845d06bd12361968011002a004c150892f00b605ac13089cf006200bc897848d0126004400a8013054224bc04c8a3f039e470c402448d865a004400a8013054224bc02d816b013209844e78031005e0d7e09b912e82d701b4035806903de072c0e391be80b7004400a8013054224bc4ed809913d609844e78389065a01b40358069006200bc4c187d5131e26644cd8b89104a20ac02d89df086205ac4c4835f02a207740f781c70d3a43ac1f7435f80b6004400a801302d62624871898313b602644f583890faa263c5c4832d00d601a48cb87eb085d05ae008801500260a844c189db013227ac1c487d5131e2e244cd882b00b6277c4418cc5132231b460583051392270401285b31fd20d7c1b38ff10be605ac8498d6301b236bc85484ad21e20ce21afc09913d6004400a8013054224bc4c189db07121f544c78b89133620ac02d89df110626644128261139e00c4017810702220d7c0a8848d224d277e4ed8261139e0c141c48069006200bc1b2810713be0542441c9db04c2273c1828389006200bc21d8ed521da120c083919880b7276c04c89eb002a004c008898307121f544cc8825131e33145c48261139e0c14196805b13ce274c1de88831c7a10ec121c24306c538f64ed8389060a02644f587d5132231b441d8fe9131e2e248ce8999104a302c008801500260a8449789c9138200945b9900f1066002411f916f06c60d9c246869a910716cc018802f0cd23a6c8a88ff0907710247d042a788120a9c19c448d88621f544cb895d1322302c03689c9138201ac00a80130022197c33085eb2126245c6d7848d13ee20148b187b90f5a05fc14d83f4891b2704012883b0d66123440a483b9d8e1bca0b5c9db07120c1404c89eb0faa26446368fe90b66263c5c4919d1336331460589c9138200941b38ff10be61984849866910d621040b588f9107636bc2448b7709c120ee06c883a80b7276c04c89eb002a004c008898307121f544c78b89233a331413089cf060a27244e0861713c6351c21d8e3d00b600242df811106ce17c42f9866909ae220c420405b8faa266c4158999104a264463689c91382016c8498b730b461a6a02dc5c513922704427900d231a3ab402d500d83d211c4072833a80b7213c2e289c9002a004c012801100b6039419d840d08122614419917f0b4a245c33086a080b7016c20582fd090938f64ed8011002a004c6a3843b013227ac4c183890faa263c5c4919d133220946628261139e0cb44e489c1006200bc1de8e3d21262dcc26a918d22a217d271ec32d077a004400a8013054224bc6a384310b8a276c04c89eb13060e243ea8999104a09844e7806d00d601a4018802f109e40340838e3d029e07bc0e383ef210643ae217866122fe245a806c011002a004c6a3843113b602644f5898307121f544c78cc517120c144e0802506ce43ac123823f13ee20542df85f10cbe3ea63d188049c7b276c04c89eb07121f544c88c6d0022005400982a1125e09844e7830500da01a4018802f020e04440a780e503de)) (q (ReplayFast.packedGroup 6 0x2a0c54387bb0f8a1e2c3a986d90a421f7427b89a1180e2fec3f98ebf14d547960c08642a3c7126c26651e1893643c28efc5bb1eba3b1a8eec0c90fa1476e4c88b62a3b30c3c11f915a862f206c18b51d796e6103c41951d589ea1bf2765cecb0bd9393625286de9b8705640ab80c1026d33ce2528cf30fb935fe6e18d7f0156029c0528bef0a3e148453384d1094a16cc8ea892910f6302c4cc85cd0faa033c1c38d2b1c9947562d9866b0bd9474e07d85dea223147c8888520a3a312743a451cf883a473618d83ec8bd31f2c2f451cb870212d41bf51c9803e04028e3cfdb079d471614b874ea3770d5c1a981a92375470e18d83532383106420d8074a37f0c7435f835706a61b8437181a90ada46ee1628074a36f19ac3f985ed0b0a13828d9c3270652261a8d8c3b9009d469e30f804f0a35466e85c9199913626e28cbc6bf0dc9465630585daa32315bc0d680749f8717047e1518b89d62fc464387051476047c3628044a06f22b431590b90fee16040de80b1031e0b6c41b884116e621bc40c903702ce0c4c46541959f561a6c34e85a3032a2e528bfca5b0032005c00d8986a2c71af435f8986a2bb37745f881d7025d4556354875904ee1cd41e9889d12d945463fa8c57036e0b445b9514f95fa3a34574514b8dfe452c37e514d8f363a0c37f914b89ca09540235145891a0c3c40c514180c225dc3b15125a24a18fa89dc0e1210632bc6b148eb8a5e23ac4375131949e006400d8017127944be182838906c544b60d480fea22f09b41b18365048e043c54d426d964e09b457850df8912437a008c011222d439e00890e69877004461d477180221dc2624c0111891405e00890169fcf00447f34f2f80223cba795c0111e553cee0088f3a811f00440474d0b8022342a794c0111e512476008891c811b004404640438022010a048c0110121011600880449e4b004479240478022011a50dc01114353cf60088f3c9d3f004474f4c9f8022327a5cbc011172d3bae0088eea9d2b004474a4c6b802231aa5cdc01117352f5e0088bd6973b00445ce4075802201d23bac0110ee9449e3c48730a23706b40d083f091ff23fc406898291ff004402280470f9e1c0c49c88ff0e1224d2878c56d099923fe3bc88fea1df19cc3f950818c2e03fa745c61702a127ae00889ea9a03157c2a14b8d9322211a4f5c60b1e4923fe008808d0086011c0488b8d0fda202440683f71302260c68089eb1d161a5c47f893d201b0eb48a74e8b8c7e2f0c721c19f030527ae00889151302340402389170cca1fdc4da8c5d108e252418c89eb229624d438489389a0310fc8ae4b8d802224540468043008e024401b890d11b63a7c324829d122e20245c6880d13021a5449a89830cca181c4f58023129216ec4238991131e26644568c07104a18b431587f7200a1a6c34e81bd0a9e11040c68b94971b00445c689490c92245c18187cf011a011402180470122202440689810d2a260c33286070742008c3ea85bb1322263c4658c070d4e1fcc49c8ce18f121c1a5c6c649122e0c6c18c8809130e2604332880d1e3e260c4f9c9b5072a264a4f5c0110f9e1de44f58e9f0ca608cc5eb49eb80221fb488b83470992178a4ebc2b70531273e2bc90ee93831b043d687068e0308dc1ac45838cd61a6a035c4b309562e32019c011008a011c38489390d821e6c380402f8be6160c2f8402584420c2419e4015821e04f2009d08117c1004601989f3004a00540098011005e01ac4e783b71381274e36087b11d2101ae01989f3002a004c008802f004a01ac4eb83b5138101ae00880150026274c4c4813919c201ac4c289eb18ba46ea4fbc1cf026127ae4a28011002a004c4e98989027201ac4c2917f122e27dc8c58e4313d527de09c832d078200ba035c32d201a27dc017806b1a02269c5be4d0199c20054009801118ba455400a8013002224cc68086151d1501ae01989f3002a004c00887530eaa25ec360879b004a01ac00a83c123163a0c37f825706021f1475285111d15274e06f803313e60cb409c802f19c20054009801113a6089c1e090f1124a22dc1a0840d227543c6670802f065a04e41e080150022004c018913aa1d710241148340a1c7135c860c5bb0cc217b2854c12d21271a14300506389ee181a46cc4d10a39114e46c8452a01b004400a8013006645144f94f0b931e301c6144ead81be016a6a3c12d0709105620a80db068101b62dd806c99b31e2c3fa4a078b3e0bd43e249ff8b3e146a017c0150026004401789fe93cf041c66c406d8ce617c2034cc351c5100be89880110026005489d801300220054036894900d2279c6708cd3134e26ac7178cc9104a00bc0118d47127a00c68c787cb1a5900be018802f0cd634bc81a869d22a2273a034c0150026004403689491d5a462c03489eb127a3c2c50381eb0cd6203470889849f43041c218837e9e17202c7564ed588862e52763c6730fed3ab600a8011002627fe4ff89829c7b16ec33085f080d301a4018802f0c3244fa6a3c0250c26418a670c013002200541c3806d12920e74499406d80da3c2a4ffc9d300661c5c4f949fb8b6617ca417c63d0b361d22150c7b30d0e20120dbc1b703721fda01acd3b16f900ce01a803305421de437344b585da096a150c2a1140e00440098015130a20bc4ff8ce1129201b40358069006a) (ReplayFast.packedGroup 6 0x26ec415826304ca0224043808b0fb2480c1dc909b087e46822f4ca53247e29dc3c38a731cfe202c543835d1c420de4044808b0bd21e247c086ff04b2008427a8cd10c1626d445e92429c430db432f866b14d63a1430587d91c422f722f4ca5310162a1c3f989b5117a332492186190c16293c53583970bd23cda921c80b150e0224043808b0fb2480c1dc909b248310fc897523f8f0e29cc388871314fe39fc531523d986a459291dc21104b143463f790d0a47308443e845e98bd236e2901c80b150e0e1c529878714e639fc5318a4f00960db40448087011607ac91c8a57076a296c91d885f180e47ec668920314dd48ee1b681430282033c0878e8514d548e652781eb070e1e1c5398e7f14c6294c025836d16fa269c4318143019e177a91bc3b90fb148d63098136a467041c71e5231841208da917c41d0fd9235e46b8416a45b185c2ef522b81f6178a914c2970e95489e07d83589b2b10cc6ca522583d60c6c18c8a5f14b60ffc1c984331d7e1f7a911c47f090a0b3c17e522191460bf24a9c7d71d291e1e3c389529a630c141b347878f0e34c290fcf3714d5487600f80fe9fc338643fa4f199fc21a723c3c7870fde3c6490dc3790fa1394e33585b31ca5486676b87dca42f110c645521585560ac424252138aae1a8a908c2a905f9483e1d98352a0df19bc837520d8ce2482e22187f69bb7376c044808700c6022c19083250632297c84d80ff087240947428a66a40b0e7c01852018cca1fca87cc31921f1473610382369e330c8418c805314bd1e1e4a9880d14a602ac0548a830f0e47343aa8f1914f547363c38a8314a6296c21f80890fde021c235920514ae480453d86a924161fd44d98c3512ce1f7c39983f707fe09c48e68a5ea41702ac0548db0a403294c3c380ab01523c6690087c48f0f2a0c52d8a5307221b3403280670ea61e1c78c915f14fd482661a87dca40f0be441e4f1994b6294c3a992051e32295a902c391044e0c14700c40d1c022df278cc0870112022c3a991fd1e3229ba901c65f1a3948063cd870d14ed3c663de91ff06da0de4031801f0a8218f43a886431bd23c628ffc3791be547f666191fb8cca33428fcc49d09ed220e6648882a3ef2ffc3f951f5860a0cea67dccfb05f947ce2dd86731a4547c600e8182a3df1fdc8f3c1c10be1410e20887e0895b12b42e44fcf814e0294031815902ae03040814f17872a0da273cc5230ea61d22737c1071889397e10783f49beb043433e85f09bb3161c8214c51998a301c6284dbd9416026c220844316e5369622087970fe936464da89b31c5e30d467985c89aff037c6bbccd31a4f323c02d4d1d86f218fc3e8831b1cdd3246207847c978f10fc5d546f58a8218f223dc0df149d0de623d8df514e61bd453f806723d236f4033808b1a3a29dc36086c30a8a32445418df506f22f1c6938d90978f35fc5278df51a3a29dc3608f171bb22f1c53986f514fe369480c8d769b4b1bd453f8df51a3a29dc3608f171afe293c6ec87d5131e3314033847b23d2299c05580a514d618742d98da4978f347453b8bc708f6299c37a8a7f020e047c84e8a6a9bb3347453b8bc70dea376453f4d7f9a3a29dc0338df508f647a437a80ab014a04e4310862509d6146a68ecdf51a3935c61ab80c11d2935b624f84f689fb127c27e4d2b87020dfc10984b48da70aac23e447b88f6019c6fa86d323c61bd453f8a73015602946958a6b0a3e13ac72f4d2b8dea29fc23d8d7f150e32444048a8288f7019c6fa86d323c6129437a8a7f14e6324454186a50c12185c5358a4f1ada11ec69587d51322263c4a78c070dae1d4c6c880ab015219ac6d887f29adb1bd453f8df51ada29ca369cc91150637d41bc85e314e6176c6b886d29a6719246994e5da03e264272bc18107e5376605380a5070e053c08e8dd8992332446fac6f514fe1ae46fa8a7699231f6c6484dcd880a0cea6dfc75f0fb935c637a8a7f1adb1b0472f4d59986a3b92648ca730dea29fc3848a771922203a68ec6f51b7d324636086b91ab11eee7e785a68e8324442d346f58dea29cc35c86bb1922298c05580a50d7a022c3a0860f09fa146c36c87ba99231bd453986b914ee1c4c52947bb815602a4044808b0f8a202c3dd46f58d9a1d040338c910c2a298c8f1870b0dea29da648c6cd0e8202ac052806723d21bd453b870b14c6183c64846f58d9a1b046b686f51a3a294a6b6c0ab015201940338d6c9923373424f851a8e830db46b88a670bb602ac05480890116202c3a08a730d721aec36c8e788e83202c543880d15060db46b88a670bbe1f641c38741178e395c648474180ce0db46b88a670bb6126c36684cd0fb20e1c4058a87101a2a0c2ef80ab01520224032808b1cba1d0464889150d921e1c73c4c9195060224043806500c6022c06180ef01ea293c84d842f03d610345be8c911d7f277c23f4741815602a4043808b0ea61d543e28a7b0e821b2448a80c30182190c34a86009ae30db405580a500ce171475f8a7323d220344058521150e298c8f38d710e1629da8f6ccd123d707ac70b4d71950629cc05580a900ca019c3608a7b0f0e35c43e287dd0f1238528f4c49b099d479e04480870116019c32f866b14d617fc30086651a4e127c53785450c7e1b2406389149d7f1aec53d86b914ee1af405580a9014a0224045880d1016))) (q (q (ReplayFast.packedGroup 6 0x16448fc4a4f8db247824ebc20913ad27de06390f48f0f1b04879447b8a3a162c29043798062006400b801b12710db64e280a68693031c4fb40a78062005c00d80191435029607780cc811700c463e408980323f9a043cb1f16b240d45964067804208d2018c0a506f2029c53f836d14be293c0188a8700ce29ac6ed87d08063029c53f80311b59019e3c38a7300622a0c0538a7f0116022404383492136019c5318e7f14ce029452f8a4f100e2a1c055c66b2271029e05380a501160224043834921360de4423899118da350468940a786f21e1c539821b0dc6019c53180a5097639aa052c08b0112021c1a4909b00ce298c52d838914ae29fc05287d51322302c23d8a67015618445358ffd0116022404383492136296c1c48a5714fe02943ea806714c611ec53380ab0c2229ac3c38a7306f21b7c3a980a688f7022c04480870692426c52d838914ae29fc3ea899118da0c140188a8300ce298c3c38a7306f2131c69986e3043641d419e40ab8692295c527808b0112021c84d8a5b071229fc3ea899118da0c143c38a7306f2037c6f2821b0dc6129465240a594ae1e1c539806714c62fbc05580a50a4212940458089010e0d2484d8a5b071229fc53387d513220ef46528fcf08f5295e0188d6a80c7219c492403181160224043834921361e1c539837900c610343a986e1043600c452d8c99013500c6031875314ae299c1bc878714e61b8410d8031149e022c04480870692426c52f8d3f14fd297e0338f5314c500c60458089010e0d2484d840d073e037c1a08c0d0061295e0338a630f0e29cc1bc8c9494a731b46b748238cd217b21a4ca530692208c1c88a5a938f306c2e445a188923d121a4c34914d6019c5318379015602944e3851b09c637ca1a4c78714e6019c53183790b422a0c52b8a67098e486c69986e30692178a52bc5a11506295c53f878714e6019c5318379015602942d987d5131e33144e386df0a3613442f687e71a39271e3c38a7300ce271c53145a194ae29fc3ea89911816018c3a9806714c61e1c53983790dbe16842638a6694af208c52d878714e6019c531836d1cfe299c52b8a6b0b66297c7ea8a4f101a2a0c68e8db50b41297e3c38a7306f2203454180630ea61b841a1921a94af1e1c539806714c602ac052860f0a42271e25d91fe90470c6490d45a18f0e29cc1bc80630ea60d867268dae8153103404dc3891c09019e04d89b300ce294c1d48e01149d026e6e08a7f0b42202c54380a901561f143c483791c921fd452f843f06c1019e529871314ee480c54180630f0e29cc4118a7b0eba1d6c6e08a7f0b42202c5438c3519a6295c05480ab0f8a1e2404d89c70fc2310c1fb841114be20cc18d8e01149e07ac033885f10c6301c4a287f520de36f2700cdc114fe480c5418c3519a6295c6218a5f06361f841fb8c0b1c02129471683b914ce0d5406785d080cf026c4e392031506018c3c38a73104629ec3ae875b103e214c6e08a7f14ae294c2d083790dc208c470084ff0112019c02581430282033c057835501ce0ed42e282591df2132a901c80d1b8229fa7ffc3270fa1357e0f28d5e9ce332042c14e218cca1a6a70ec75b172938063c38a7306f2168436f4d1d8112021c045865f0cc234745374def864211641be4dd597da322a600c319024a0ecc1c04a0b803a03fa2d0c78714e61d4c3bc85a0922b0c6474a8d71003a472a2d0c06315050d866108a5a84c7007c0c140a780c62a0c4c88c0b1b5e12943c38a7306f21de436f4063a4360224043808b00c629fc053909b04c6297c1908a5b071e457a131c08b0112021c0318a7f014e426c8b0808b0112021c1d0909a814f0c6452d87dd134e317473887d480cb101450f40638606098c5338089010e022c031801d003e031419480c9063e0c9452f909b14b610143f189a71166019452780df071a0cea032c78714e60de405380a500ca054430d823517a9018e031831b0fba26846038319244a293c1dc87d91016184c543912114d5018e5298063149e098c533808b0112021c84d83030746463a031c08b0112021c84d8b7d134e38bc459826300c6040c6ea808b0112021c84d8a530606299c03387db0cba1e1c5398379014e02946008a5b071637bc2068b7d10763fa419c833b043a03641b081510c2629ac7fe86e286c326ac4128a5b1416026c04389c7020e052c09b8361087610f42198a5f064e2454243881510222dcc41885a10d360224043808b0cbe198c2ff8a6f093a18f26f7c0630206029c05280871bdd300609c808b0112021c84d8a0b0136271c1ae8c01076e0c847ff84871faa297c2d98d6314c6101482280e1095a0e7482f4def9f9e48d40a74ca79a6a24a25c8c66f194d17a618283891c010ebe6f789a084cb10143ef426394a6098c53f871b14c6387430b8a4f1a720eba131ca53247e29dc4058a8704c6296c13287d9076e480a132ca5306f218643058a4f075207ac13282551cd6294c3c38a731cfe298c527804b14d60db41bc8087003e13040988fa70bc63114067843102862e4464542658c1618643c38a731cfe0de4043808b0e0613d400f8021098204c45f28fa684c7294c91f8a7710162a1c1bc835d1c4217a411e86ff0e061e2426887f3136a332413186190c16487c527426394a648fc53b880b150e0d7471083790bd208f437f87890fe6) (ReplayFast.packedGroup 6 0x21a40b3531787ea0b9c1c252458c12491298ac45f08c2006a07fc5e1141e03fa970c21b002513b600d84ed25c14a7e3db929ea62715043a4531189e2011a971c12d25c54c3e6a3838524a24b8c97593050085351e2308d46a61b103423f530b843e0542984c4f31d46115422b929ca60f35ac381530589e21c1a981cbf102564baa521cddd0c1216345215301802e006c4c052ff8256181a97ec7b10f5e393297dc7a50f4e393297cc68d025a1bec30352f78a82497a97ac4f109e6005c02352f384aa1b1400c87b71dfd4bc600d80170032008a977c257202e181a08cc0af02314bb61ff909f1862237a975c6c50d86010a974ce95020201bc11b52e78dfe095c1b652e584ae117c1be52e38f6e1ee472652e19e82181a96fc21f0c3a055296ec45910094b6e641869ea5b30c7c18e8980a5af16cc49542998e9a1d2410b82989a4b1e4c69252d381ee0d52236c66b25a61f8423687d5131e2664603882508ef37f4645446d8cd611b423b92d59c2e322a969c66b134e26844d58c5d180e20943ea8c8b08e61a72963c5b51a4121f67429195035215b403a425f8c7e18f40bc853900e9093620682cd08fa0ce4153825f049a21f411546f1887e1bc496352d1917a21dc3588bbca59f11f4966cc7506714b2e1db804ea593182c2ff4ee9883e3ba27cec4b11f3a40aa963c7f5258b34d44d94f838dfe3e0c381514da29a2682149c29300314b0e38b8aaea58326446368d40a57f202402952bd8fda4aee21092b9883e01d295bc52517294ad621f8adc9bf70d4c6fd835897971aa46bd875517954ace3888aaea5630eac5574d1b8fea315c68d46d385621b4a8ecc39123b14abe4d988ab1d554ab60c2807503a2107c14583eca5571e7c3d08016a55303bc91652a7a54a2acc3888b3ca54b1c2438b8ab4a3232d0c38b8aba806300c48c851b1806246c28ddc0312375470e01891c2a34f00c48d351bf806246fa008c031002130ee0188c3a8ee300c43b84c498062312280bc031202d3cbe0188f2e9e5700c47954f3b80623cea794c0311e5100660188018802f00c400b401b8062006a7a0c0311e813a7e0188e9e993f00c464f4ea380623a8a5cbc031172d3bae0188eea931b00c44c64c6b806231aa5cdc03117352f5e0188bd6809f00c40274051806201425e4c031179101d601880748eeb00c43ba51718b6645c43ea52a38b6e16e45bb52a18f4a4a7e2748704a53b00c40448017003600640238704a5371e8c67686fd09d2022a94cc7690e994a5e018864b0c8e01d294ac0fb2527069c2ef529187664a0607d928082bb20d40ae8840a51f1af435f8982a51b0b0c1ac50898062006c844528b81a60cea740c0310d0e1a2474052898ada15bc2f152878bfa3c8a12ec6bf0d720972942c43f06c94a0e5ff8ec6a38300c48e05281a23e0d5c160927f835a10b293ec2c505860d6a93dc69b21061eea93cc0310eea1d2a93bc5ff0c0e1844097508f8062006c8475275806200443bc8eae9b6b00c41c087031b6a1bfa939c59524e31914601863d24df068477c526d8c0249ae060812ea4d3116c1f682eb10093bb60ec8eeca4cf1f3c3818a3b05de0962932cc991069498e3238642a4c310fc3fd525f8e9e1d241758298a4bb00c400c8017003624ba92dc7490e9a1b241748298a4b306ac1aa52578062131c83086df0dc6283c2b782c300e942ce3e781d7216549562c8849d0a85494e010853d053549460958384a49f0ca41938948a49b007c098524b8f72201277cc1cf1df149260ec81d10c7d491e0bc83f2a48b139c2ff52438f162b3a666c5b3199922065688395157d0ace15980e290fb220443e523f88c2117c84d5235894e3262912c9a71c5e36ba90fc1d50199486e3358dcf0b6626d44d989b91c5e332461a88251b5e358c2f687dd0fc2160c259819709ba1d843dd52038236023270ace150fb947fe0298ac0a3f30ebc3ee51e1856a0c028e2c0bd02cd463e7248cc122c945366038e48a28b095c37f51198f124412883c8cb13661ff2882ce151af9440e16083eca1eb45946608f1ca1e7301c44f87f70fe618ac16d85811a35439e78e8ac0a1a70c347f3507595820c3455f502f8ac21512815c6610d35360e1c48d829ffb16cc7f3cf670fb93f3e57a8aa90e1a2bda7becaf5044e2aa27adc1d508c53d66322863d0342060a796c06f0cb93c9e0f5839302813be606381829cff2afc5458ac11cd70e4c219909e9c9b00c400b90e6885710ac322863d034215ac32e4e2d83d644dc6964e0581be0e7c6c44e01835210ba6f9c3f5041e096a6edc5b312561f3426e84db11862ef26e0c0310032006c00b8984899f147428f8565099d36f68128aa09b6b07545e44dad950e2a226b7cb250e1a2aba6b5c2ef011134ce09686009a3b2a1c54a408980620222689c0310d1a3d0400c801722fe0114021838491eb1f1c47a4ca58b663d625dfc3a7177d0dae196836a978f0e4c5e34b99871a2e62511c32514451966018819d00e9195632a80710cb132663e4914480d700ac0354c7d807e446260dc32d00a50dae3f7836a981b0c848834bef991240ba53ac9f514e92a1e1cf918e90770e7441d4a838ef6434a53fc48f1eb529ee2cd8f2694ef1b048a649cf8146273a539c6c51e5929ae36491c494cf122c8814a638642441252fc6bd1ef9296e173902a94af)) (q (ReplayFast.packedGroup 6 0x3e12a55c179085d52a631e863f0abe05e403a54a7887e2b92a52c17f07e9528e20f87eca9430ca43e8549f8b2e166c3834219864e1b1410c8253003152763868abca9372d34a4ccabd0e262c42a00d4011575525e21f8ae2a92b0a5c1fa549389924f02a48cb4f291f1c5c55b548d887e2b9a10cc2190031522e3ce934aa91340d459346418c8204c2786c0971e19521ea1285dea6bb4d745a1548584ae0df2a41d43d23955206a12933f124e51fe04a936ca8fb3a3c4df8c42a8f70c641da93a10fa208345015479876e0dfaa3bc35906a60ee40805475961a2d5c5959353191651ce5f68d22a8e32644a37cc3528d945368a68c429d1f091c747546d8fc20ffc6698ac0a8d70ffc2068ac0a8d30484726530fa61e1f42a33c10f1f0d519657c8b51156e407454e546386fa05141c2546188722bb2a2fc7f728be500a1c1c0891c9a0e0aa2fc78b281151762cb84f6a8b7031c0215021a0422bfa320c1d70c814d4e9a98b568c83073c3205023a0462c829f3ce4927cd20be29f882ea8b310e4a2bc66b15e151561d08ad4a8a7497478e9300a8a3067c736544f87aa0f3c0de8168a89b2c9c6dc8a9aa89750cc03a4bf597ea2752136caf115ba10cc136544996322c4c6918b00a88f10cc56d5445861a2b9aa21c30d119551060538a73143550fe2d9830d1c894ebe9d78ad6a87b0304021543b877e280aa1cc74905d61d3aa1bcaf516fe2b82a1acae115960e3c19d54338f6a0a243a5543182fa023298ec325263950be402863d285b16544934fd188723c747e883d2a85710fc56b54299fa20f3a149c6c905261d2aa0fc17302fa507c03a531f870a0df498f8042a84f180c3e8812b0d92010aa12c63d282e190aa11c79b1bbd508638b8934a83f3fcc046541d9a462bda83acb2d1696348c5874e879d0e41d2a0dcb292806322aa0ccf931b31505e0e9936ca82b095c1c25413872a4e4455f519382b228348c98154a8232bf45a58b5115d21e2c5bf540f9682503658687191571502e21c8af4a81310e457b540791fa13342b5863ca80b10e457e540388722be2a00c22715a54ffe00b8182a7fb007411b53fba79a1f846be8e92a7f30ba417182c6a33f1154190919ea7a7126c24c874f26e62db41f3864503b24f4a9fbc28f0e9d4fd63358b28a7e711ac9e2c1d927894fc63e893ef86520c9c79253ed99b24d5a9f5cb2d15a62ba45cc8aa0a7d31e743a54865821e21929e0c31b278129ee01093c314f6076400d53e797f62bc29f2cafb1c462b429f1c7d11e120c7c04653c3803e15049e153e1963e16cc59653df863a0c7c79253dd96362c8466c8b18a7b706ac0d68358a7b32bc40878a8ea7af39b432253d587664e829e9c59b00354f465a58b55279f1c4455d53cd98862bd29e5c09508d14f2635287071b554f1e191832501214f1604a81d1124e19129e1c645034207440c153c1a3820d629dfc2f11e86496a9decbaf274618f29ddc0170b2647929dcce850c1603043014e03863e380a132c30704c94ede30385ff0c2627da9dac55f0932132a136cadd04da2aba9d9cafb15a20c1c1e85069a0d227329d8c3a121214ebe9b38af11b722a3a6ebc3071bad4eb63579170a75705441b88158a753014c57f4bf797ee27729d3c09708c54e963c587fca747249c24c8090a7430c641ab539f9efa2b029ced39d0c81490e9218acca73b4db42ef539b8d02006c00b8f24a6f34de478e5399892e13d29cbcb510f162d2a9cacf251a154e4e02191caa7230e841c48ae6a71f014c577536d81864db29c6cb4516221c2c5a6538b95fa2b4c4e58abaa71301c4039842ca70f10345655385968a4e0e55e93818e1a2d329bfc32726a14df62fc84f4a6f72c3c3878b4aa6f33e4c80e4219852208629bbc45b08ba00629bacb1716321c34556537385e20ba43a5537183b20744320536f88c2117c00c536d833a060a91cc05315f932a61838ca882af48e4383410382aa055c0d18102a6d72bdc56690c715354da658d86af16314d9e57885b315dd4d964da87f6a0e341c45a75363967e1e2c59e536196864d7e5a5935d8e1a2aea9adcb590cd62cb29acc66b16494d5e3358b269b5736ac59f86af16794d565978daf16414d4e3358b2aa6a31b143e8534f8aca132a5bbcb7706c54d362b78748a69701d429c8f28a6930c6c3a5876b1dd6491e8e09246a68f07540e783f4a68b0bb42354447839e031c09b4445888a111c5b953438d72180c30093418b2e35b2980c0192601230618d88c0a67f44944938642982f178c0678c16a67b1e7c3d08e4ca67736bc2e485b516454ce618a8874a66f1eb440253358fa20c7418f8046a6671f3c1ab53318c1a474a997c5ff0c0213cc0918e4ca65b03ec8b3532b823e181a7b9c1611ee54ca698886fca64b1a3499253278d8a1b0c4c353258d160222991c4b11cf54c8635c836ca63f04741e0530f864a0c8c47f52f38d72495a689c1d306420fd477682b9053513b6276868d0d16200c3ff92e31a261f3c05352e38d1a1a2c928825725c61f3c19193110e0d4b8e12b8385261e17f45395251864a005c12b925089db13b400e92ff25c6117c23092f4a5c74bfc19288050df64942276c4ed100a4b8c70493110c0d13b622f846110024bcc97a929d01221b0c276837b0e0d09962028265209f413c1e8531d8646023298dc8312633) (ReplayFast.packedGroup 6 0xb2c0d98896a5ef2bdc3878aeca4e716649394e75818e39d432285610c7d3f7e37a8f2d0a821bd4a9692f68ee3192c94b87711fbe0adc3a5499f8a7e267a9a6c5392699582657e8b1f165a2ba42d9830d10e9581e2b7863c9a5f2c7c5968d2f15a557d6afa8b48ac0b1174ab5808cac071df464f81792a45541635d9504ac0308cc94b9500abff158432255fda136101492e54b18f3a1d9ca58529186324a42afdc63f0bc607449b655d5abaa18faa58c6bb26e61d2c4eb86e4a6273a043d5845b262652c4afcc3291091536e29f95f729b62e0aadac53f2b6957de7759504abeb3a3c57355f3a13e0ea455c50b587fe30d44559165079e1d4c85a55f18c461782af7cd7d165957b600c801b1269577eaef8b06909318dc42455eb803e1512af4cbaf2bcf3cb4a7955e58bc6280c1ab822d252d578e5928ae12bb62a62af0cae9165a576c55055ddabba2ca2aefcb3d162e52e459253ff95ee2bc457693671a45367e9ff801b1b3d577654e8ae52bb707ac00a55d987f20e841838c16a7174fec9c58b42a843116c79d808ea11f005ca10908eabaf005c00d957aabab4db42f155d3969652e458f482f8d8e150441755d198862b5aae7c7d11cd306047348e56aa2701bca8955cd965a310c578557baaf62612ae5cf6f24f5572622e93770036005c4c4557daafa2c3aae3c11f0085571607c922cab8703640354d679ace3362ae0c7cb1fd156fe0c08090ab7b185c2ed55bb8a724aea671ce4919c62b5aadcc7750fd956de1d08accab6b267cab155b39b722baa9efc1a3034a0d5275ecebd27bd56c65478c43154156be30b91d2a6733f1c99c881094d71dac5355551906220cc41e891103ca5542ad6ceeb2b0556ae19383f2ab530ba41f755a7860e21d2ad2c8c306d1568e14383ecab4322ec1b1559fa67e178aacec5b315b5566e77587a11e85566600e8100a943374ca505597a3ca2622acac1eb01c5564e1fc83a108f956465788307158d563e3358b02ab1b028c04f86a2ab17056c6eb53139e764c4c4c1876d1dd6150494b9112ab130e845614337866e1732a83cef92a0d561e3c48d149aeb17442e480e11ae956160488544ab071b24a82958300314bde01086c725ed560e3d08292ab031b1c2a0899eaaff310c57b557d98862bb2abdcc43125d29ae29c8a6aaa1f06ac03a521f8652543c90f8016aaf305e432252478636491c03a557787523662abad0830d3620cc2bb956592225592ab9cde7153d55c60bf956fa216548a989cf3b13061b1c989556d83020ca4a878c3f07ea1a1414a80169e771b241938f3aaad70ca4a874ed588823b520f1c061106624645b985a703c555a62d3869aaacf115c22a950aaacb2dcc2d381e50d3d558e94b825eaa231b1c2a09510aaa70c6c8e09552aac31dac29c85af0986191c2b8555f813e0284241555d80a62bd2aadc017211d55662d78570aaaf00443f65555921e169aaa9c3ef07da05e4aa655518b4e1a8a4d8c6c71361553e337867116e6410c419554d851e01d2aa5c991186a410aaa4cb9b04bd324617d8c90aa8f0adc9184ed5a0863b52aa2c57f22f1550e205847e85a70b4c39b5541986a35f26a8cacd1aa22cf2a9fc107028154f609584e3008d54ee1d583ad151154e657b878b15f154de07a85e2a00f54dc1198b9b200d54de160876f0d7608c4008853924bd54d61198b9b0fd954ce7248aeeaa633924560552f92d626daa96c64503421dc25b2c61716c954ae08e8042aa53392c4c3551381fa544aa93c405060e0f3aa92c05315ed5236a468b56aa474a5c31f508988ba116c00b9088aa4315148f253bba7762ebaa8fc3052a3b2b0c3898aa4a113116c22e9088a9f353e45c0508986f24224388908eaa37115c22a8018a7eb301c627935719b24fd2a8cc32707ea0bcc0bf80189caf0ca472b5517a45e08cc5cd551599861fd2a89d2970bc553ce18d818129e62ebaa88c4e30945543e0c08baf22160fbc3229297035a158432e510fa21e0fd2840c5e32102176aa86c5b30fc23b5c69154e9932a53a411a550b802e42228d9c32123653a463d08e90aa133c141f85103a20608d2a83ca570c0d418e00d8e4d20c5541629f879f0e91540e20987e0aa03176c2f180fb0c4553fe11993c0a9fb191c9e054fba5fe53d2424d10b252d090610e830904822122a7cc53b012153de29d801a9e5b01cc79654f5a9ce181aa79c6450ac24704a78cc5507e60ba414d54ef858210baa76c93913061c4449954eb881a2b12a74c2c107e1539e35e86bf0085539600d817f0c89538e9ac94bca9c32d2455c870d1681537e2068ad0a9bb19ac58954db83421912a6cc439204146d610f91b4a9af2ab41238adaa9ab334c56754bfa7820c6c15b94bea9a7011c0218604a9a332bc6d754cf864e0a2c1fa52d795fa2c3c5a58b2d15d22c7c26b866b061a4b5aa66c6810d0a006aa65cb0f15761c645a154c996161c6455b54c78d522d42749cb51153a2b3c74994031e0d53161e0837ea98710cc57a545fa8be1fcaa60cac5044e2ab295cc7ed097a4ae2a5dd4bb161552fe8e083eca97b334457054bb96362d1c59494b98b66348aa4fc259293d52de6688ae4905f42c44179439003552d610b87d0a9670fa43a74de99bd21d3a739c7cf0c7639caa4ac327292952c63448329030246a49dd54af956a1e2c55b54ad8b66))))) (q (q (q (q (ReplayFast.packedGroup 6 0xee4b29863f0c1e27dc3004d07946e341cb214ebd90ee461a683cd0700a63af2683c3b5077258b251bcd07146e4b5c57b8b4b16322d34a04957f159a0c1c5438c35153641243098ae30712309ab05d68315a94b5e51b8d070fb236f630786132cc236f4918c70b158528deb218d07146e2bf458f8b4316b22cb49ad8ad30d4e34762d98f1d1ed226ca51bcd071a3a28dc3ec4d1d95fe2d148118ad5060e334c3538f66946f5a0451b861b2cc21a9c68e8ebda5ae2b02683c0ab1a0e2d2c5a694092afe26846038c8b1d7a2c9a683c0ab1d7a341a8c7c10106aa0d5c9c4960aa08f0b0403a4ebd8fb2184c3078ebd2ca5341e3138d0715fa28045228a81163e2d0c5ac8b2d26b6501435385b31e3a26d44d989b91c5e332443b88ab104a3d5c04385ed061a0c4c18a9083020e136c26e8ae9188a2f9440d881905da21bc41a8469212a0fec0d883d304e62102683c0ab0fb2341cb168ebd8c7e0404a3d4d078c36583451bd637208d0406061819d020102ae05596432a4a28dc3ec83870772438251bcf2d24fe1f5c307861321c22a6c8c7839315c502aeb2d8053015628dc3ec83870c02041c2ff8f2d24fe46c41da96291d7a138c68385210f821efc2b3865d03564f6c3809231041a1d2c9ae93fb134e268445e8c072c721c34b175639957a3e1c5534a378156183c51b8af50e162bb251bc0530156183c51b960d968a1c2c5884a379e5a49fc05587d70c1e184c8c78439146e2d0c9e68ae1153259f44d64a378156183c51b870b161d4f2e0f5843911c225144da8d9909064014351844d1c920fec1fe82d10b4a2e5251bcf2d24fe02ac3eb860f087228dc1ff8c43229a269c4d08e2f17fa2eec1e8815b27963c243228a570a82181ca1e8043063e1c029e5c70b2c452eee18187cb17760d528c7c31906aa06ac080801f25fe04ac51184f717ca0bb49e54a378156183c3eb8a37231d4b5eb4089dd14ba2bc457f8afd26ce2bd4335921b28da1fcc64589a70f2e110c7178cc92202411463e85ec81574b5cb40960d2c5a1f641da8053275247fc0558af0ac5b5a04b3996812c7259aab06d2d72d0258344ee8a5d15e22bfc57e8af50cd6486c7a88f1eac1b1f641dc8052a5af5a043eb960d25ae277452e8af115fe2bf457a8a8f0cd6486c89c8f1f2c5a439a96bd68125ae58b4b3086a71a3b34745ac8aa315aa59ee1838a869a3b59b41838d1d2cfd59b6563967515a558b6796927f06320d541a981ab27fa0402b06c61b2cda186cb4092d72cf60c0c3e583072c1a2b1c5658ad52c5a2b0ab06c61b1e5a49fc1aa8353019e051c0d580ed0b962f9432e891b1c5e081c2b58cc5134e0114b33960d27f55a0e5438aa29efb0e1c9c7805315fa51b420689a71c5e22cc9028a8f20923a1c7be8338ad0359e45774dbd9b7a2bbc57e8a8f2cdf51b464792049b7b59bcb408b59280a36f2b40c307150e1c2c548567f965a4d6c89c8aa09a3b51b44d388770b663472b3dd6792cf659fcb1b8b42acff59e4b1b8b2d26b6373c58750e195ee2d2c5a6940915364384abf566f963e2c845498ac528da277c86452d7acf2590cb3592d70c3658e2055c0ab151d59ae5ac8b4515d6408cb375639ac722ba4596935b287f50fc5505639ac7210e4b359031188619ac4d68a952cfb20ac1c9909eacd7276452c8add2436448296bd6792c8659ac18692d72cf72d148118b110d4e12c4b2f52d7ac8658dc5a186a725ad58deb1b870b2c7159e658f8b212cef2c4cb3ac66b206159ce4ee8a5d2ce62bc2b21caf71696590c5a6567395fe2bf457a8ad72ce3486c66a566f98861a9c1868f66acdb2bfc823d04715e959ae5758ad915ba58b457056698e262acab33d35b20e9585e00f96170c89599609591caacc72c4438c8abcacc32bd45658b45162e2a6421c9024acbf30442e4565d8b66333ab2dcaf50e1a2aa2737c4311cdd59661108896985730ac4e55657802e24d2b2ac227073a004ab17d62f1689594e31f863d14ae4edab28c6f50c7a1f4452b86c90c0e4bfc0215437980e50dab27cafd163e2d64b26caa115a64ccea0290249a5f34bc55046938d7e1a4a93ec233266649f4372564b811a02440478d9eac1b26c4b0684faa86f50dc5a2564989622c42b23c2bd057e0d62af6c0172bd959163858b02ac874d5c8185641955e2b7454a901d2c7f317c747563d8cd64de28c9c0fb077218648c955a59bc60da2498cd5b021e0e5cad28930ac77081c0225639a6b240c2b1bd58f2061411e5788aef2c5a2bb2602d047155d28de7849635146e295c322863d03423cb4775842d046e301492f5629ac521802b1ac3b52c6928de784842b0c0e4edc4d8926f0c7e50f429c8f2d0cba06b451b56359e120c64a3d96338fa2472c363943cac63506c3c593e6ac5f2cfca058cd8ac5b19ac6e7518f963e2bbc58d8b171642587c3aa918eac57007c09756298bfe295c9375627965e1e2c5945625a4862b52b11cb0b0f162c42b10d3631689587e58d878b164149be31e926f0c89570e07095c2ac3b2b9c827c30d07fe4594219904e9fdb3fb4595561b8f0a08bc372561995de2b047028a8eac2f16542a25615968e2b947478ab6ac2707ac54e5611872a2b92aedcad715e2576c54753a7812a4e9ab07c45f1009583604a801f0a76060c322560b8582067c03a552da0a2425244bc47d08fe) (ReplayFast.packedGroup 6 0x53661e194d8aa8b1afcb0d45518aa255129bec59726f9494e04b9252a2f315448bc4a838d722a0aa28c3df28a1493e18d924e9a0312646804031858a00c2ad2c3071ece388a62dc43703ca316a9d8c09f0142121282fc66d080f079434e43618156101c9d8876920be2bdc57d8aef15e22b04423899118161c2457a86bb06c154f622087970ff5504e4fe8a4116922c745958ad116ae4d4c2d9830707f210e478e89b5136626e466488771156209481a86b10d664ecc841909520ba3d929d8c4070156417c57b8afb15e22be45608847131e301c95f880915fd4afe3358ec2a0bf4afc203481385fa1202203c0ab2762101c4099412880f02ac9d8840720bd504e05594132a7954163b39504a82756945668ad115a62b543ce946d134e317438487d51596504c3b39505247e2012ad2d5a507421f548488991169631b46a0821b0e1232dc5a155a5860e2d245958b550b66388c73d89a7094a3fb435286a720062d02a9ecb1d163e34fc56253b195f62bf469f8ac0a2c330dc4234407827202ac8b08406a75b3d9ca365161a2c22b44945cad3200351b480089a6a44320141bf87ab0f5251a28b0c30722c20e848488b4b165a4eb45a85161860e2d245958b55169e16ccb478e22880f2c7458f8b1913ca29945898ac516360e84423916107fe0c1c4c8875b0eba30d46369039080e0cec2df907aa0bf417c9d8953d15a22b4ca388da0a0bf2c7458f89e514ca28a45898ac515262c6c9b483a11a5245841ff900d03d60c1c4c8899b0eb61d7421a8c3518da232c4158407251616f4242883320be4882a9ec3072a794ec654f8aa127622a2aa9eca8707f22efc5aa544d8d761dbc80386e0a82351345714fdf936a38bc5dd4ec98c1e1804a9e85fe9d27598c5a240ab901a02aa6ded0c718be2e625dec86902d128de7648b1281573a4c3eb8dbd076a2ef4055880b1fbe28dc57e8b592822378cb394a3781562ef474987d71fbe202c30081071b7a0ee41da83872b4a28da7efcfdf1c3d28de51b8e92ab4b593457f8af915ae2aa421f82472b4a3362b26d4d32c9a590662189df215958fe587963d8e262aeaa69caa320422bac55e963f213d36f67498bbd1b7a1f5cb144dbd977a183c2ff84e30156202c70f8dbd2471387e30086bb0ece1f4437080c90416534a6decbbd0c02041c70f90492c7a47fc1b58dbd15dd387e9d491ff00a6387c56b563dac822c82749c80b1d262ef405587d90c2637acb45963d15fa2d649cb8e49136a22f4b46967396962ba47478abaac7b2ef46f5963d2c872bb457b8713155158f65de87d90c26202cb1e90e1953643841d48ab4ac7b02ac5de87d90c2637ac749968b2c7a5a34b0ad6432c2a317ca32564d953a590e3c5914cac7b2ef43ec86131d26202c5518c43135a20ac735968d15d554c61d48aac9d272ef405587d90c2637acb1e880b21aa59046de964d15f936f66de964128da269c4d089ad1c5e301c4158e930f1654c48a69205151d590656a8b5915fe59ec551563d977a02ac3ec86131bd62c7c5778b19158a2a4c1ff81eb073e202c59090d50872359c58d4d8b8b7e362a8dfc231237d4e262b586dea1ab1aec3b386df0dc24ed486a4e4587120e4c5454bbda7122bf45a58b1f165a16cc4058b5926b6501478e8ccf136a2c3c45e8cc90bda136c26e8e45177a2ba2722d38910162d2c5968b59163e16cca028ccf161e5904b1e4bbd8b662a045228a01061a39145de8aa1070e3f52b1ed389163e2cb45228a0115fa02ac3668ad3060e202c5ac935b1eda3c729c4d3892c63202cb215389ad2a202cb1e80ab2d164e245788aff0cd658c45f693fea71302acb1e96952d16202cb3c83b506321f6430f968127122cbcb13914ca7135a6435e86bf24b24e243f096972af54e264d396731c5e2eec6d78d632712067c25280cf24fa01d2b4cc5b31b2258c4a4c5679ad1259e2b45c6bb0ece1b7c37093b5046608c492f5689ad165a246218add134e22f47478aaead171aecb45569787ee03b41aa56899886269cb448e2f0ece0d82b4ad63d1016014cb49caf115fe51b433589a719924ffab48c43f199d5a3e3578f66ad0f08c45ea5685a872275c3a7563d89fe202cb4296872c7a2bfc93d9641876a0c647a99640a4f72bc4335936714ba277478f89b5136626e47178cc9186a20946d785ed0fc2160c2aa84dd081e49eab1ed6852cb65a14b1e83b52d1b0c64b20d18f24b3496431f563d8156202cb42966b2d161aec3498fdf0fa24b6418f96412c7a24cab45cc432d132684b398c07061a58c45755687acb62c845898aef0872322c4dc88250cd6379c5495685901659f4b41caef15e22bfc560946d0cd6268489c8c07151e3d4c78f567d9016014ab39c9a71342301cb18902316a61abc43b566b952a59d455156619f26322ab2dc3b91fa958e635d8e629cf739eca36562fa74e2012b16d44715b62a4c1c98b1315b62a4c84f960d98be361618683931b094b5e268859f0a2d49fe4d6882b1cd549663228f2d0ac249fc92c865c9efb0b0493f863e9b7b2bdc58c8acd2cf62a6a055c80b0155341e186909f151928de6de9642815728dc68380ab1b7b0e1c5a58b4d281255fc8708c352092184c1dc8e87184e2b8a055d35d1a0e28dc05592d7275251b44d6882b134e22f41c38dbd0c02041c7be8ac1215a3e1c50b52d7876a)) (q (ReplayFast.packedGroup 6 0x322c2588441102d51d63fb87f308621e2479d4ebd860a3af2a26c80b28861f4c0438b1316322c5ca1f8cf3064234249628c8b17f610c43c4956b1e762622a21cb4d168a1a9c590902319a6269c717887726aa481418284b1154649f65758f5316213d9e93e943f19a6373c4d08f67180e54f2a1fd61f163610345fd8cc11af54ce629f95792bed4b468118b5915d63c6c1828fe6a4fb4d6459f92c51d853d9e2d9866b20823d9c184830b102f19ac2d98cd3134e26ac7178cc9104a3d5c6d78c4b20763dbc40b95649ecf21d47c289a129a9376e5968b4b163e2ba45008a4515024d6c21f8389060a376a7afcdc1002e0de47ba801b00324bc48bf893511b62434b384eb3812605fc31f86450ac23c14796865d07e606ac90f8eb30a8a008414d4eb38a820a5c0464cf396262c7c56d8b21258a3352216cf670fbd09ce1868f5e8407302c61a8cf31b5d021e043820315a22bec5a48b2b163a10b49a982730d4e1abc3598b41169e51345aa427395a22cac5ab935316922c742d9843928ea3c744d989b5117a33242f68f650632134481a81071372209484189bb105638bc313849116aa09cc86a86bf1d660ecc8e54eb3953e188402781eb1d6543563bc86e124ea54d2139c4db11562c742d98a4114fa27f45a08f5711960c541898811103220c443683fb212a0f4c14f82730902079463e442d810e080c5688b49085a1a9435386af16822d3ca268e6315f62d54378cc43134e22f47b2442d810e10b43784d7383d60e4c6c28d7300293d96afa8ab8885b080c0438b1d15f62cac2d98ad1169229044fe87db0922310c32f8669134e26ac7178fed104a36bc6b1831506260c3425280cf15ce3d945a0842d094a435492ccab90e262c32801c6bb200543561d98a9f0c42013c0f585210b3e1a8a216c303177649f4216819f24b13d9662189ab104a269c71789a11eae12c42559339109a243c2d386a303d607a40714dd59c5e172a043c0871ba932962bb95ca810f021c3528203194a2b047318f64994b021c1018ca48d671acc35886a70f8e0ffc3f089a7135638bc66488251b5e312c6b194b920763fc434d80af22de3daa652c6a70156197c4058f0d1d2e43544069681287e510c65292d0a887598c59652d18d4e50fc3e487c729b25a245008a81148a2d645748abb1e3a41041c892d1136950fe5a190311689435640690d4810f02ac32f8203010e2c645938af7159a16cca1f8f0d169a3a5c78e89b51366332481a8107188a510c571543f96322bdc055865f164e1244b3d4dd5901a58c2043c0ab0406021c5608dd51ec949ee7cb90349bab0ed45788aef26ce203457e880b1e1a2bfc74b8c45020e375481a4f6595ae2bc45779367101a2bf44058aff087e333c93d40878406021c7b25413ac7258d26eac9291ad3302c61a88cb1c522eea248c5b31886269c4d58e2f199221dc4128c4b1b5e358c81d90df062a0c4c841869d102207ac1b0c84d01c5021e055880b101a3c3474b865f21aa1244622810706c22cb45ac94051baa021a1b0cc45020e43e418c83b52cc616cc6b485f1125230d4abe870b06c258da6b4c7d90c3635c4103825a8923197c6b4965b29b212445968b592cba2c3a248d66309220c34a094d699ad22cb45ac943f15d135a6b3596630b6635a4a09d03115d54356b368ad49ecb202c4069680994b0ed487c8361a37e096a101c203169232943538afb163a2cac1b0865f065a189ca0988091cf72bec73d8b54994b080c58e8b2b0b662becad28627065a504c378c80916a916f6378915a892316cc43c88cb10f626cca5c8f1d1621080e1b0865f0c4e16f43e387c921aa28e458c89f5164e2bdc65283f9100e2d34a048f1d227626d44d98cc9115640d42f683d1079e124482e909504063d92652d0d5164e2c6432f8b4b15ee27d43e38cd3134e40a473d8e2f199217b42bb8ca4a1ab202c35786a7065a306c57a8af9101a4354b418afcad1b275c3a54c1b9016306a711ce2316a158de5a19637168939ee3e3832d28da39ec81489a7005a38bc66488f50bd959ee4038b4aab6756cc5514f75802e006c7ba5679802e006c00c8970ace70e7c5464f758032262268ec38901360cec1108f748b7b0d842de8d1d101a2bf2b32c6bb0ece4dca68ec3612cca16f432f880b101a2cb468e8b58accb16f44068b1e90ff12ec7d345bd865a16f440596832d2516f632f880b10fe16f4b31d031165d21fe32f9031164116f62d995a4867f16f426d892a845720c441a881110fe036419d833f073a08aab26c0e10b950d861968360a55b00fc95650378b6a40daae5c0292b95062600e8188aaeb0074b26539b8d0a4e6a971c45f25c5344e0ec8d1296ef16d4318487d806221f2089c365022604445bb52ad9ede55d281bc029206d20fe2c3883e83c73dbc0f141959ede065290fc181243d3e762d98f9ca2a302848a848f5807e23d20c4d2ad0311410626e9040ac9b0c94b3254f1863653c2971c7b925c5055e36281569a27024c6895109863644223b8c6bb0ee1536e34394daa97f01cca5f54818bb2520253dc6c714f5290e2738a42a4cf008493352718d0649c2032c30700c9360e1828d82a2430f0c89055c58c965712acdc06f2b3550863da942084831acc12053c3a7861bd243ec2c510f936a63628da8ac371ae437f501784ae405a795c6c91e55) (ReplayFast.packedGroup 6 0x3c640580f09d5f1dec75751a78fa6021c69b85f297631aec61040f18fa6021c2f98bb1063603c46979499234e491c35f965d03024fcc885877d04663cb420c924927f24eeab2ec6bf0d7a458c4c0893d0cd62624afbc5b31c494fce18d94f303023c8ca78834d0199491e18d959727e600841188bd700e24f6c20d8179248e3154148846b012a15149b853f3ab2e4fcca6b559780de08cc5eb54d7a38201d40bc94f0a34f52642f980f11a5e1f4c0438bb1237e535c03993f30d7a1f6430f84c50b5e469c79094f3008d4fce3bd86df2cba4fccacb54d7863647048e1835504660404a7853f38ef64fcaa4cc5f301e234bca4c8b1916422c6c56d8cd5136a256cb2d94d71602135c63155978abe12fc2b59596a93317ccafb8b4d2cb65262b2ec55f097e15ac8f28980abef1f4c04385f323721dec1dc91bf01e234bc5d893f30d4a596c2d995c92bee2d2c66a96579ad226caafbc5b3087e335466789b31ad22c3aae4cae3154e1c4c56c53f38b661b7c2af84bf0ad647944c389851b223352697c7d3010e0c6c1da91bf0fb2308435e8d2f0c3e4fcc11986db009e472c1a494e729e253cc8e08f212a2f16bc28d53f3a3864e4e3bd84c50dcd34be1da91bf18420c6c69791ca81e31f4c04385f317620c6c35d8d8f2a0a400c3b38e910dc208c411993932aa6470403a93d308d63bb404680f1243d4e4e2628539097e15ac8f28989130e26044b889390b665a428dcc3b91d530c6c8e091c306aa08cc07b80749b1f1aec1da90cf1a1246fc9c94bb18636107440388171b1e2ec43f3864f1736545ca3b81811cae313414393f30dcd2ec620e922f18761e0c3c28179248e31348848291176211aa6c7c817083a0c6c1da91bf06a6545c61d81792211205e35d876f2a2e1b822f9c80b0be62c4c5638b27102e1f4c0438b2f101a2cb4669840d134e38bc4599205152a363c3c496270d76400c3b38ea90dc22db4265821b1ea6026c56e4d8f965a2c4c66989a71c5e481454a89a1180e1fcc3fa865f086210fcab58add06420edc1bf94e7184132e631c83f08be757dc2f98acd101616cc5a68cb9101a2d2c66989a1180e314464582db2c8932e65a6880d2b922d2a2f9c80b0be526be044801b1c9a45fc8d989ae8be757dc3e98087102e32e440685b31b1e595c56a840d0be60c1466989a71c5e22cc6d7809b094a46e22f9ca85149216ccb1c89a7135638bc66488251b5e48148228dd920be1294551900324fa2d4c26b878f1b6617cab2bc7890f2a1e5cb2292430ece400c5b6924f1975591633585b319a644e44d389a1135638bc6648c07104a411481d903519a2417c7b78db29b1f205c65c880d0f122d649cb86bb0ece363ab1bd10b053532e64058cb9136a58dc65c880d136a269c5fd963999a62d62b1bcbfb15a9577e190837ca4c32d649ad9260a373086c8dc86e29a5f0474a734cb9999238bcafb85b3102e1f4c043880b1a5e2b54406903515a6041c5fd8d631b22033c3e786bd0d7e32e44a44d2f901657dc40b95df1a5e57daaefc40d1c5e16cc6d79637094a400c3f089a1180e2fec55e8b530e261abc58888771ea60c145754d2f9c5e16cc62595df101a38bc69755df901a332445e95de9d7b379c54545bd860a0e242de8ebcabbf2a045ac935b2cce17b47a984dd09b6577c5745637a40a57245515631860a21daafbc7d3010e205c58c8ac5101a2c7c8c3880b101a2c7c20688b32bee587c35d87670dc2086c04d8c2115b557de4058b21101a572458f41e783ce1a72aefc305087e0e240894dd39ba6433aae4ccd319822feaa26c45d2af15086a2695792bda46a6a108329030246a2abcc17f292a510aa26c45b26ee117400d9656a887024c3449605287f1504a7254218f6a0a54a1086c71bb715043a84cd788b6572240bc80d0fa6021c4058ddb102e29544ea8acd158e2b145658ad315aa486c66a8c8b17f62afc2189243064214fc7b391e503023c141f74817901658c44059443102e29a451696371625205e40594431bb6335c2d9881726b2334c89c89a7153238bc6648daf2bbe17b425285ad0c36134428b48178ae6205a7b3c53f0f3e34245e98090902f16cc66989a7134238bc8808c07102d335e40594431bb61f4c0438b19162e50fc679853f0f3e0c845e98d09012247940c08f0519a60fbc4d0843119ad376e40587d3010e513434b8f0d03a6075c0ec8df31bb62afc52a89d5159a2b1c5628acb15a659c456a4ddb8fa6021c405944d1e1a1a5c0e981d703b237cc32f8f6716b22d2c5a186a71bb551e61948eed221638040664df3864237cc1c24f67a8863d9c5898cd3134e26847178c07240a334454a8add064251e27b3cf670b6655e4afb4f6796322c5c3538f67292a33cc19082d6a89b202c3e98087289a29544ea8acd158e2b145658ad315aa486c66a8c8b17f62afc218878924860c84ab58f3b1a122522a26c80b289a58c65a18b1f16961a9c5ac8ddb26b62cb4b3f8dcf076e3f54587544d9016510ca26963114d228b4b1bcb27164a334c35389a7134238bc45e8c07240a2a54b1b8add076e3f54b225637860a10fc1c48ebd1dc20d943fa8c5701763d82b18d44d1016510c2d9957926b257de7168cd31532269c4d58e2f199220946d795df0bda1a6c252861b25ad55e62d98cd3134e26847179101180e314440bcdaf208a))) (q (q (ReplayFast.packedGroup 6 0x2a42734c0f1197e2522656ccad1611363e18d87d11b1e0ed4aba8915041a34bc35e947b2a8e04048594949a93620344a48dad1cd248c47308a9b15221c4c5444e69963230c6556871316012526406894901e2363c6d68c310cbe510c4d98c3519a648c2618c80d01e2363c6d686132ca617fc3008f2d14ae047c322817900ea15bc2b58e692d1e30c4918d51d159939a6a7386de9b5b58fc5a54cf58e262c3a4a4c0f11bd24cf467a80f11bd220344a494cb150e5a0c6d69231159936b61828e611b5a1c645484949a996252467acb1919ea2c5a4a4c0f10642342485f8e69249e398434286810642426c0828948a49f1a1434083212262041449e4e6981e20c846848c21217e59447828e69249e398449e56918e322c3a99ec80d01e237a485f8d8f26c24cf432f968f19a226cc61a8cd3159a33d4565568f99ee2b8299ec0f10c26594c2ff86011e5a295c08f8123267a010c32286c702f24d2ab44c755159d5a0e55f8e6115195a063f089a12b9f301ca2153b7a76e1912831c31b1a123c243e892471ece023c046906298630c14206843f071230c4613524fa17e493cae78948a17f0c9c85f4a8795c22a645438aca96df2dbc36b567f9232169ab3dc7dd19a653543aa8acaa823504456a5443ace24fbea4b87f69fef17fc3008ff709ce510a7afc60f200632ec25d93ee9d2317fc3008a571ebd37a635d90030ece4ed47488de90c8a190ca668d0c950f0c1454356719d8652dab36cc9f0dbd59ae574966799a62afab31ca9307262b6ab2bcd551589582e5f2808b1889579e5768719155155e607895e72ca5527614d83f0a88727dc817c645205e18faa08c3052c153cf679e93d384260e129cdc51d0936133a9a4c6810d0a00649cd52ad8e1a2ada955c38907222a92932c7ed0ae24aea6aac3891aa9486e3508c811d8504160c08d8f0256115406683ef0352041282ccabf1c0a2a32824c4971f4d3fde2ff8601093a3d7e4fb86449cdf115422b80890701373e162842e9b1f0c848248125076e3e8c340951b239535be04583809a5f010c0228380997332e49fb4b9f897e1b7a473c66b0fee2e7c6b145f3a0b23b0a2a8c63d0c8a05e432e40f1901603c208dd49928864bc2078c0f1164e1f4c04385f306362cbc08d8b292c4e1abc4068b2d0aa22c946be8755220a26a44d0870b0cbe25ac6038b030e661fd41388431087e55ac1fa8add02fe0ed46228fd5026115460788b13101a2cb4597811b16522c9c3578a2d14d227a42f98d2f15ba10fc66c89b5136638bc45e895b186a12343ee90430eb61d7441a8831155e091c8ec8c6310323f1c24485c8823703c4593811b1add0c5e21f8ee119a22dccaa78833135a07a420888e684bf38bc43b85c906220c3c7fb411b81e21f4c04385f3101a0c6c35d8d8f2a0a400c3b38a6b2af2565c37092f102fe0c5c011825f02360d3cb314317897e4f4caa940f181e24dd440580f10be620347af87d3010e0f0c313831726c2154459e8b4d168e49945714551a6c215441dc88731b9e1f744d08c07293a19ac95f94b69b9f1d5478d89f914f219ac90d94b690e72d1457093592bee2a6218bc5f3101a3d7c2d980f11b561f4c043831b07860ed473783b506ba189c95585b31b560cb44398dcf1ffa1f746b489a7125238bc81d8c4b1b5e358c25580cf0166280c0fa8316a4cb4d5c5f5c75523f115462d98dab255649949a48ffd1ad21f7449489431366269c4d4903b1c5e25ac6258f571b5e358c25580b3255a2a145a98aeb20be0c3c40c89070aa22f3c3c6878f10811546296855117d54d262d98a0116b24d6c5228b5115d233549cb90411f0a26d44d98e2f1992259c7ab85ed0e62136c2968c99120d499695585b31b5621cc9328f1b0eaa19acb2b94b6a4cb16cc5008b5926b62a045228b5119aa3e143ac8757136a26cc4dc8cc9104a17b484184db24c939be5a68b4b1ad224a44d990351cde322a956ce530dda2fea6e7c5b314022d649ad8a4516a24e5c7c292bf136a26cc6648967206a17b439980b909b6080418b4873a55616cc6d5832d10e63c6c3aa875f0ec219ac4fc8a791ad2373c90d8929128654f495685ec90e716cc5008b5926b62a045a8939720821fcc7c287590eae26d44d989b91992259c41290350bda420c05c84db106a20c443989030402354a955c5b31b562d145a196212cae2fea8d3c311103142ce1a883f29ebf1f4c04385f314d6202c7af4a6b86361b2414b957926921e7c00c817f07e629ac8e04f5f8be6203407887d3010e0c6c8d396351ebe491c78687d3010e17cc18d80f1101a469cb1a8f5f21664aac923818108d6005c9dd910b07de1634018926186021f12859d2470cbe060418d81b102363bb485983f72382033c2a6966724c216cc6638d6309ae246c6629410a48f060473492470c8949862d99261198e358c01f85851236302c66289432b663dbca088797107a243c2d38582998f16cc663566796422b6c58f8e1919a949866b1891b1c5e301c4d3926084bf060418d80950236598c1a88e571dda097ab31c181019a3c8c90f411b81da046c066565d87ee3862abcc7a1052a4d22930c7e124c1543e0f58aa2a4c349845744f5f9a123d9c4c0808f011a3d7aa4cd1a900324ddcabc53f9aa8e08dc1608e56a48f14e48e0425f83020c6c12f956b0c8a0f6429c950f06a9) (ReplayFast.packedGroup 6 0x588c049817f28f25854968849d21623cb4782829b22a54b460558bcd2c4605fc0ec86851a26203469b965d0cbe1bf438195090f1208f43218fd326724b443f989b5136622f461a966b2cf6594e9208ad2ac47597490f96532c2a005cb118ca0aca7597400f9652acbb165c2cd86fcaca71a5c9889578a8f3075c0ec9478ac6f58dc1fa56518f620a543a88ca10a82011a172c2e505c21bfab11c2e705d61bfaa71cacb17332c945708b991531531e5978ad515d62e645515119887e110c50e80849d670a3c3b6874a979b02ac4068bcd0d8a1b0471f8181175e30743228f2d012e14c4b284e3fab3a446260ec1811c7e2eba5e6c0ab183a2f34688962301562f34193880d183a3acc90f4fff8f7a1b82781cf050c7d33ce0388f02979b02ac5e687a52ada1bf432284ef2b7d2f364068c1d0156487c0ea845702fe3ffc2188d371d664f1432283030652148c046849d0dfa30943c48cf326722f34968cad516a62d1435492d0979b1fd45e694e3136a26cc2d9887722ae531a99cc7bd0dbd3ffe406933901563ffc90f56518cba0a6c0d68e56ac47025423582552a3957fe2ca85911b5154be14583f29c7f57fc71f4eb39a6e3aca7ffc17f1ffd487eabc808b17921bfa7ffc0ab1a6e18fc3228f050ac2150432e961503560ca46c7921e9d2b1cc4a9787f4983b02ac406956b1d2a5674446937f18393a56406956b0156446474a87a50dfa13bc7ff8090ac3f2c4c66a8adaa2331b0c36286b90f0e26040228023008e261449a866b22321c1274ac80d2ad602ac60e8021064e344400c817f22160fbc1fa8209041e1c0c27a8e95035a18fa74ac42f21f23a541dc960b826607cc0ed4e959faa3a5260ec80d2ad602ac60e96152c16542424e94e50c8a1e9c0bc86ff0cba0b842b785670f89585602280470e05582e31e863f02fe55e4983c49d008d3076ab593070f363bac50d8179183954264068f2d01561c0c37e87a71ad60a6c0bf8d372a112de62778b78ab53006c00c887eab3b1b0c362887ea9c72c5c592935913e228d45658f6d29c521ce4398b16a8832b2c1828ae09a07340c55e5307aad63d7c4e9801b0032011c9834cf399e62b12983d307288155fe2729266a94b1bfc129820f294a4a7265cc64d25762e6c3278775051e32e25e1c7d12a922f0c3bb87ecaaf31c0c6b586fcaadb16542c886fcaa3b1bfc2cc8702aa233914b3954f58c8a06041f2938d0fa1534eb118b08a99b164428b54ab864e54641f683f5057e52aaa64c6af0e6551ee29a8570a8ef363c72b8327011d3d761828f5ca76f1af435f808ea71b1af435f809099430ca46504cf799ee4e345835393a9922cfa9c6d66916794d261a483f4a67b10fc799528786020ad415f83ec979b2ca45638b25179a2cb2923c2bb1b9e0fca91cc0211f4d48c687086df0ac601d28ffd59d15b9438637182c30dbd418e182838923113d7e748817f2ad652540464e9181260254a1f40ab901602aa4b8d61f163124e64b889330e2624e26b7c9f9147a29e45ca494993e228d45388b9490ff011c0218606871b0e346f243839bae59641e74105824a0edc6b78fa281e311a41c140ab820a02ac32f80f110fe20344a490631d2232fc7af8b4d156a2a6c57b937916953d7e7af90e0a3db378c78f50e19bd6590cb1f96151466534a859d57f1695418e65f90e120c6183c3ec8f5f870e42cc7af91ada9a62bfa859cf5f16b1418e9c68f5f9e3e26e441289b3186a3cf66f395b09d231aec3b3968b0fa21b8430783430fb1252643f80f1020a02ac3428681076a582c2fd87d890ff0414055865f10fe203491c93a900a647fc5548ad7234a3c7a43fc0f1020a203491c90db23fe4e3c0298e61151d15463e78384820b2524078860f101a1f640828551063646c41dc87d110fe4e6c27384e312a63fdca5093610d96197c3428019041a3a441fb968127093a4618d947702f2363a4a9c31b0fa242fc0238181248e1a149438017019a0d346c7487f87720c6c30786bb0d261af47fb93950d021a140c080171b1e47041a593928aa304144a480f10c1e1f6440683bb12a621fc9b093850aa2197ca218de9936630d4b3d45518c1e1f64406842b0c0217fc0a484e709c63fec2d785450aa121fe406860f195a1a043428de91cd23c9435e887e9cd31afc7ff4de98652060408f8017019a03ac64f8d8f1e0a53bc8f289270dcd363ead483f2995b18042ff811f09c6539c7ff8f2492a703c44a4860f0fb204141dd880d1ebe42fc4a9865f0d021a146c78f25270a32b49b04d8f8d8e1504a6687a1235932b6ab6801708620a543fb965d1cad254e21586012a22571a082c0f11292183c3ec880d064230841da92cb12a604149cd94a109ce138c023951b042e0fb479e8f050bfa18f421585450aba3fea082c3210c1e1af435f8f25020a3b224a9c32101e2183c85f8d091d924e54082c10526912526a4d880d1bd239a407889491b1e0c6c3e8906312a6197ca2189b9104a47b4656495381e252846c7831b0fa23a4485986cb041a254a859c4a1093e4eda656ccad160d418e35e86bf2166197ca2189b9104a418c8f6d1ed0d3a07ac3898a9aa1671afc35e80f12af2011ca7a506392e242cc32f95789bd339a407889491b1e37a4831865f271a42cc91894971536493e8f587f6a4631c4c8f6caa723da2a22859cad923da)) (q (ReplayFast.packedGroup 6 0x1c245a1412f86ea1a0c09793371cca4f0c92891732962174c70f525186ea04bc36094db0d064cdc73293c30f5a501c928864b252e191c77585b10e9655c615a87c4aa0326444cd8c35105656c4a3692ff95fa431c5695251abf64cda8b9d3370d822e0c31f81d1243d39963d686c10d062facada8bb7253904be1ba8683025e1ae43d18ebb111a5adc90f412f86ea1a0c3d18ebb025e024c8b9412f86ea1a0c09787a31d76399432392971012202c948929d0b624944171959d0f8a0b0c1628e032dad4a46341809709e65acc97f95fea4a33aec045864b0d061c1c278902f1cda1f42732c12f06ea1e8c75d86830c7a23f4afd412f86ea1e8c3418beb2ae22edc94e84f30c0e17fc3068e65025e0074b654f9182fa40ba1bac3750f5a1b049288f91266e4f0ca6d91d49f230dd43d686c124a2202c3449463123a5404b5f4375a4a23e4494886b90fa21e8c40296b70dfe0dd4b6956a59e6a1f52948cf9125225a94a0387a314754a463d196d10c92191c4058f9124a22014b5b96d725225b4c22f95ff25395b4e40296b32da61b0c90f5291803e4a44b6956d7a81e5b569c58c139e96304ab69c80508c65acc17684f50e095ade04a96b6ada33e44928863d11fa57ec7d456cf8d861b1404655f1965a36145745291a52203d4af85173812a07442309172acd335ec57c5521abf620127c8d52110121e8c40586890d0e197c928929d059259a494b8647053a0bfc2d88f910f8a200c15d82f304ae503cb64d6c707331f54559839915c159a634486870f464a74405880914e64944a8084f50e0a0b8412b96c9099a43c42b287c4aa03087c00f86c32cd228ec37f94250c86125c12b85dd0306111ca8083bd0c46066c0a74f919322266461a88252afa4fec7b78a01148a2cb434e869b20be07a42d28f90a71731b461a938aad7b4594b00caf52bf31c5c55455218d0e1a2453986b92c021304b5f543f9bae2bf2928d43f24a1518e3438689014d2de63618b7900354eee22d95f9011d23fe19388fea4a3518ca7292512775539635c84c11cd254843e853bb97d6501c47e94e4a4a3518c34386891fa64eec9cc95790d861ae4b5e91e5011e4942a31d46317d655c43d1880508ba4a7449e929d26fe5b2e04881810c8a164412c8704927b1b0c49e557197d60d7496e845906421edcab889aeaa430ca4b0a54f9aada1b14a7c546390161a1c34493bb2c021e8c94e8809100654842f185db2d92188c190825728c55b26a8085e30bb6033c31180ef011e1b0c3e883032d965b24b66cb4f16821d545aa56cbad865b265ae87d5132231b4b63943596864e1ca1a56c78e2a1c5c55556c5a8020cf2b61cae716aa2b4495594df143d548694b86470c6e0a1c17f85b12a420fc2b00c80b0d724384371960104693ce66e0909b081a3ce2b60d26f0a8a40bc0388ef8a87f2e8c3d686c1217e46a419495bf14365a9ca1f56bf8d0e1a24b3554e58d8624f4a7256bd8c8e478cabc56bb83d211fab5cc31b2782106415b83f2ad6f20140e8902f0c8a5ad624e8a3aa2e740bc32280210d8612748b956b38f6e58bab02c01f06520604b028135175e175406656b188ba05fcb0556af860a103450f541588be5052affcf5929ee57fcac256ad83d62a3ab55c39d15115aa630c8f50ad4f1a1c344801aa0c7103483156a5892e501aadfc6870f6614fcada86450d8e56fab51c01700360102949c1ef03464a4ab50c6bb24ad5a7e571969d95c25a6e3868aa6ad3303bc2f052378c3248da4dfc9bf1b095836b068e6aad173a1c4d389ad116620acb458e7e9b7b2bf45748aa115a636f4596569591fa5a543a649b1936254dc04756978e262bb2b4ac8fd149e1d4262fcbab18be427ab49ca9915c22bd46b98b24ad1f2a6c5938af71ae62b8ab45c40d06715a0689683f0ace75974ab68644acd713d4abc44cb97aa3e9c11a8073099559a6ab6849d2af14ba69748a02aca715047ac47b18f621d42a4ec17f08ba1a240499637063618fc7818f2d2939588e4058044a94b1e8c94e4a738042006427a87b914e54eee362832700324ddc3dc94a4a4a31ffc94e519f8f72023c2728a3a9a174f7c0f74beb88b6492a49ec7b709de1bf2022c0ab179a359436186c50d8201140bf81d91dd901165f5880d0156359436086c50d861f3c5e68d0b0d020414022801708aa4942022c6c50d864bac0228989011e261449e8be51cc2426a685c6971e1a342c2c6859b03024eecb1b8f2d0602467ca90c0310f894b4612b870497d720340558d650d821b1436187cf179a197c5f581812672025c3d38f0d1b1e51e4a90870501164b42a90c5fd0bf203341a687d8a8f333cc782952082931ae4275860f2736180c3ec8149009d2fae35c86c50d861e1c9938981126a2fac4c2534b917a35525cdcb9b1e094ce62359636a5a30b9c6504eed8126023419496369daf344400c4e199c321fca6b2cbcd01562034b2e8ed700420c9c688801902fe076477694951a6e3c146798d649daf02ac5e6965d101a197c69b92d10f363a0c75986ff09a24d2c11e817926721a14a3c96150a8242c43a48f050ea63bb41909623165e408c56a8b590bda3b5c5be5651887e2ba2b11d623136a26cc45e8cc9186a54243ee9652ac47588c61a8cd12cd5588e4948cd12a132b748ff85eca673487cb28929ca5a302ac69b880d179a) (ReplayFast.packedGroup 6 0x94e00f801d0132178c0799425193e1514373807304690316343868900ca005c3d58683025e031418f953701ea2d9494b86370bc2033494682ff1e46374c12b825317f10a165688afb20522d52062c6870d12019400b80c5003a007c9dd86830cbe2024097880b2e46319c6e9832507824b92062c68700ca1a2400b80990189094e28887c4818b202c341812f00ca5bc43438689002e20242f180cf0182031419594151ba5026600f880903024794194845b07de33cc2a240658d121a1c097880b0132131c25c80651d02022400c95ed008e1c24128cbf906f101960978099098612e426380650d121a1c341865f1012202c3d5808f063a5c34a4082530c964a5c17f8285251a09443e29123147e14547458c6684a71a1c344812f098612e4047970d29020c74341880b267e56bc52596d91c8638e204cc0650d121a1c097951301325a9c0448019008e5a8c5fc851b0b5e01d4b7182529ccb08cc37342538d0e1a241bc880b2d7e3a0204cc0652a2604bc04c93b7193e325204cc065025e2d943418a4b10161a1c32f8809013218d412986ed18ce0c64731845f06fe13f41c3804f0a36382e2cf80670faa2d5434d8e0b27f5319e63389bf95f62d545958ae7153e26fc9fd4c67ad4a264461a8dcb2b611bb622d970a813301942f180cf025e2d943418a4b1016197c4048099284a0cac73196d90942023a195d6932e425a9479a8991133230d463295dd2bc23c54aed4099819e116c18d80992dea0cac1bf8385069a0b9c1f6432b86562d3c5aa8b2b2d9a2b9c54f8b49002a217c6338cc50dda3cda195d6a51e6a266463292a52bc501963448687025e202c03284c706563a04af68709294a0de2195c12f00ca12e4263880b10121a0c3d5808f1cca192c94b86370bb20bfc1428251225a448ca55938b11762644b528afb16560cac573512d88b6533a128c45f04a20bca732c065267e056c09784b9011e1eac263880b10121a0c8968a4b1cca343cb6c96c32c3b2bec5aa96cd2c395b6622f825106460e12b61d6d92d4a26444c78c35171235443848b989ccb4cfc7d887ab025e1a2434388091cca05e46e7842f05fe5a0628985dea25b019499f812f0972023c7e98617225a521aa55c617147e4202896c12f0c2e1eac34486870d062024405845b1cca05e41488dcf085e448ca5582ff04a21f141de85151b85019634486870cbe04bc40580651d025a9c00c909b008e5a8c28e851b0c2e167c8988d2900cf3e6c4cc40658d0e04bc03293b724ae1b8c75790e10c2e4a5c2f18fb10c86019c2a24065825e019431a8253101644b4a7053c98e1a2ae2896c253254d42061de815284a75bcc129432b9b0a2a7a129d4c519da094c04740658f561a1c3418809025e202c2ed90812dee178c30b80cf225a067432185450042128424e93c906564a9c5688afb16aa5b3454f839f00c950d6b7387092d254f2632185230bc6033c09785db0c2e1eac405880908b6363cb408c8d060609c417393c9146650d4b6696c2a86b5a944c8899918da259c63294352bc257743aa8734ae570b141618e02ae533c24047491d8d0e1a2400b87b5025e1b045d1891d018a5ca42ef4ba197422a3ab94c50d0df92e665cc8aca8eef01d43bb8182ae4f1a2434386c900321ed448e54638d821eb4a318d0f143557c6af88afca51b00c49465725a4b2513400b57238c2e5a62b8fc0950a7e3d621cdc80b02fe0e6ca854881a72222026e6ce8716ba5c7caed8dcd2bc15c8657d8ae7165635cc54f571f95162afc00a8ac6ae3b50bc9e28462a017402c569571b8d724382b8cc591093a40bab8bc0710a6a02340c145c7ab7a171a8cbc231232d568e22d95a2ac0b04bc3048617003a5812b8ac45d02fe442a00ac1eb07260052633c861186a259c3998271105a0fb21cdd2f1226226bc1cd81eb16c6319c00a57138d721f42b40cca12d015c466b98ae6ae1f259ca64570da3823992b85c31b10915a062ed85e30c2e3ec4b4057099b962a82687d6f31a1d5c1e5ae87d5132230d43ee9190ae0b555c008928cae07127479057018aaa1a6ab7fcafd2b4e2b4ab7ecb510d522d0aa62c4e50945530e22f94c497332b84a618b98adf730d4b5e56f9809e146a195d0a506555bde03884c321015bd63e896f38d861b1404756f181de177630b85dcaddb5134a85568d8dea18f431f853902e63baca0f55bf8ece5a343705089a1122012a51c6bb21c149663d9853f17a656fa3bbc6490eee528a19fc6b1067d04be405812f24b25bb4b77c70f0e222aaab76c12f2dd72c2438d8ab4add32d2c57b904f15c555c6ab8874cadcf2b34aec8af6adcb0ecc1bf56e384661df43734fdb95a24ecc7ed8f06a4b349645a456db88b25b6ab70c7bd1d755b7e5b18ae2ab13191c94b864b27f61f84acb82330d7e1af41fb8e032c9536c62cf8db0a6f74deca3689a718ba1f54adb870f2b11585e0c08c1d2c2e19142c487c5056a0afc72b56dd968e35f459e56db86ba0c8496e910b0f561ea40bf89aea87f50fc56956d995d22b4c57e8433201750fc8058846ad671c24b594f3980323ce2b69cc3b00ea1fb416086e0ada31eac22d8804ad7f1c24af655b5ab6a2cf4b59c70f160d56d63848715161152c694786dea6ef2c343858b489aa335445a35251abda45ce38483789ccb0c9c00c829126ee0fb270fcb4b06eb)))) (q (q (q (ReplayFast.packedGroup 6 0x26432592970c8e04bc05284b90bb2054c4058809098e060c3d193d12b12269c45e92a71eca2bea0c1c06500ce026432592970c8e04bc05284b90bb2054cb17806500ce026432592970c8e04bc05284b90bb2054c0c193c51009060e25c96c1205e176432392970c9607bc7368d9f1d164a3417f85150f89054e097880b06364704b6d93c12d725c541aa822d030207bc1df804100863a2a052c099252e192c03380a5193e3992052c0a5025e019c5b280990c8e192c03281531cc6060c3d187ab0f52367c3df96f91a6613f20c1c3190c8e192c097960f100a11846cf81831ba603d494f836f2bc9060e32585ad16ca3d640c197192df1054e4058809014a04bc0338b6500ca03161798253137d0296097806716ca0264323929700ca202c404831b23825b6cb8a95a30a22054c05287a90189054eb018e64818b0c6c8e095a3014a16b406293c1251a0af43e240c58baa013c29040a5ae1a26bc00d950b1b8257b44bd8b63186e35f204cc06700ca04bc31e863f0132131c4938095012e0294a4080c5285e37dc23193a31c860c64731820d06b10316a40812f0c7a249c2c88097285a131cb8e8da9253e50bc18c836f140502964058067025e019431e8099285a130c18d93bd29524b748e0822d1bf50266033812f2b5e019431f863d10162024a9b95130bc6419c067834901321e8c3d587a9073657ec05292310d7e1af4b8b9584814b0cac18c8e63070a128410986ca81330194a908067025e419ca89953700ca18fc31e831b02fe0264918938d2e261afc35e93b709fa5a8ca8b958481330194033812f2b5e18f404c85ad0b225be204cc63f02fe202c402845b253a57b48b9950a80cf04bc03384c71016382c04c812f00ce131c405880900ca029479b8804814b019c06285d30c960264a40812f098612e42638065101620149e281ef02a6117c9d58d9f0a1e14549e3859d018e18e494f95ff06f602920a9d3a72d820a12062c06701322024097880b00ca18fc0ad80c5285e10c40a986ed098e3c544e84153a0162d52062c12f00ce0264a40922c813304bc03384b9098e0194404880b013250b43d587a90c7a191460e929702fe5b6c79c4099825e019c26184b9098e202c404806525ba026432592970bb2291c062828505e62014218845b02a64b74097836d253a1b14b6540c5a5ba202409780c508b639349228447026e0ca49239616818b4b74ab58ebb026d026603292dd025e019c263880b101218f431f8baf124e53e40bf8179248a111c04c8fb1018a10c40a9c15310ca2b420a9d6a51322263c61a8b8929c64fac3848d50818b52a49de828b064e04bc1f682c5057e5a0204cc285019e0262033c153018a019409780670c964a5c3238265193e0e9487086e70d7a0af4b258e750f5216b43e24e759f22367a132c0651016099473a4d338c1234ca117c22f0fa909960a982651016202479bc4311e2a27444ef422fab6e08bc791c7091595277e5688afb16aa2a7c9f289df218d3c564c8899b186a20acad893fb25fd09960338647252e192c0a98065025e099464f83a521c25c8c35e964a9ceb382c402426590160994705c7a3018d099603386470c96054c062806510160994b5b80c698cf5c643224265825e185c6cf82652e463d62376d4df1fb62a7a117c7091a522a620a9c06502a6202c09796030b8e42643738c95252e191c11786bd2c2e53b20a9c0c500ca202c404815300ce192c94b96db05e6144463387a92d621bb2633c80b025e019403392972db614440a980c51012291c6334511901204bcb02851098cf1bb42d6804f0a3613a40634a4b8536298a432cb5516562a7c4328ae682a7019409786170a22054c0bf8a470c8a5c643df85168a2330740c082650c89054e032812f1016031430b8511252e5b6c325880902a5291e22e880482a7185c0f786ed0b5a145c2748099248a0ef4067813702a5026695380988ddb006c79c45118c7a18fc5d7817f29ee099400c8545008e5a8c2d78a4684cb16b4a6640c590162024032812f012e024c3d580670c964a5c062960f04ca007c73a902f02b64db414282f30a22327cb8d86e7043628cc9e8968b28d91446129961c85e704bc3048ff6850b07bc30b908084cb031403386470c96024c04b80651eb21514250923110161eac04b80670c8e024c03280c51eb2151432581832e3228ec0634253ad4a26444c78c35171256c49fd95f0818f4a9ca7040c580ca5b4204ccad116aa5b3457393912d5d019e03285c7025d0196405812f00ca1a1c344801700ce1eac7e9809904a6031437684c70d06197c40480c718cd094e261933f23ca521c0bb807505fe5cac28940c780ca026407a831f101620240978067098e1a1c34480170f56197cad792970dda0bfc94692810f8a0e1c70540c5a52e0bfc09784c70f56117c6e982570e0a0bcc28582bb0f89026604c880900ca00743438689002e007c9dd8067025e131c40596d515722b4457d8b412caa2d5204cc6870d12019400b812f00ce130c99f817700ea0bfc06380cb02b602644058809098e3f4c3d592a9290e144c3a994c3018a2b4457d8b5515ce10cc13240c5ad4a4644b7d899080cf01940628067063e54dc07a9297251a3992033c80b00ca03143438689002e1eac00f801d0cbe2024129864b252e4eec64f82ff0f8a167c142806713a1) (ReplayFast.packedGroup 6 0xcae1958aee87371a1c3418689006a1ae4abc93991a223e9a195d62d163d00d601986830cbe00d4404832b1a22467c18f83a507362d045a193fb1566269c1d58992873710a4196839b169e2cac5aa8afb0d5212421cdc32d0f560e6c12b92e517f20e1c26887d50a2326444c78c35198a3fd4ae6439b8736134437e86a523221c5c961850f89222aa21cdc50f16522bc456e8b2d072a0e6a287cff5125221ec61a899927f6118e3ea839515d110a658e8aef163e0ffc1b68387072a4b9456d43a58f56116c0c08ca118aa0b7c8e085af0f8a00c42b191e486570cacb63940c87370ffc77b436d963a2c6c58b8ef7163d0a2e145832b96820bfe7e08ab285170a2cb638b4e85171a0c195803310120a2cb638b0d16aa12c49128d7c85172c74b638b16806b1a1c341865f006600d4688919f003e0bcc145825708be0c9498f428b85161eac74382ff06da2d045658f4b212220245a1436d86565244354815286574b0c59541538b66054c4658c1315cd0bfe743828b15f62be45788af51e961aa48b8406595f64d9c5788ac100ca17b2179c01f00660604194880928f2363a01ac0330d061a243438a73006a2024b6b419b843e1a0c019861d0d121a1c6e181ef0336068c03881a725be190caf58a3e858f1c54576428b963a0a1658b82538e2e2ab201ac45b101200d4190825718421b0c98f4035806a0ef4064939329962a1c3aa9707281d032610f861d1b8607bc0cd81a3034a4b7c06483ee806b2c7458d8b17158a2c7c1d087550069060e2d988bd199221dc1b18ff50d4a33ba0a9c433255624ac3e684d1118633a438240c9819228fa097c6b92af2139499a40a5906645bc34d40678d52569a032cdbb108d00ce0c1929700ca1e743258eeb1fe65604019812f2ac20294033808d283e0c7c07a80cd03aa2012033c153025e01943ce880b03064a5c3258eeb04a6019c404950b1b82497462189a718ba09963ea83ab2ab5054e052812f00ca1e740c192970c963bac1298ff32b02019c019956110125134b9281532d46011c2ec85d50a3902960c1929700ca1e743258eeb1fe656040338033101604bc40480a504ca0234142828b0c1204a43004285900a10c40e584611eb60a144ef428b900a10c40e584611eb60a146de94712d490a1630b80ef21010996032880b025e00cc0338183014a20243ce92970c963bac1298ff30472542a129c5ad0a7e55c211cd09b22c2575a052c79d1012202c92c944d0149060e03280330f3a5a340338b83025e08e4ad791310032202ca858809075a1f544c88c350306575a11cc0651706019c019879d2d1a426c4048dc11016542c31f815b108e2644455818324ba35e4654418380ca2e0c405806700661e74b4680a5a53a4222033c033101604bc03295610f3a20248d4960f0132019c32580a50d764f4495380c58de22bea033c03300ca1e748d48093025e558437a863f26da019caea85df018a05dcb94406780ca46a404980330c7e4db4097818300ce18242ef4183806618fc0ad80650dea1e74b0791a9012604bc404880b15f62d54573843304721bb2033c12f00ce2024019863f00ca1bd43ce960f013246a4263809326da056cab082390bbe5a94062898f02ee2e240478b992b061d4c38496e88133024c04b93370d82487a033c0652352024caea80338d121a1c341865f101604bc032879d0066019c74096a7253a393400c96a31e42026489880fb0c2e4a4c0a8409980325a8c94e8379075a07ac3ea8999104a1a842cf851b098e5afa033c06500ce00cc097880b00ca3c2404c84c70972023c48e80c6818b3bac03a82ff0a25026678491a90d0604bc2f19537136250948cf970280670194019809900cf4a5c31a959a806704bc03384b9098e202c344868700ca3a0400b8019006657b2052ceeb289502664048099085204bc03384b9098e1a2434180651016029411c81f103062bec5958253018a518ca704253825e12e411c880b153e55843ce8eeb00ea560c2899433011e177c3e780cf0182530cb8841838d1204bc0328067097208e40f88809013210a405284c70d06202c12980c528c6023c36490c30305094e4058683025e01943448067097208e404c84c72ac21e7477580752b06144ca19808f0bbe1f3c36080cf0182530cb4987092d1d08e695495c52b5a023a052d5610f860bfcac18075011e57140f880c4813304bc03384c70d121a1c40580650f3a202498991a928424a748b940678d121a1c40580650f3a019c94b97270ee218d4ac0959b211e3a02033c06710161a2434380991d02426caec925c8133202403384290d1204bc03295610132029477580752b060a24a1982c70d7608e20c1c429045e26444cc8c3518da31946e680cf035e18eca1c87532d7a4f42062c1772155029603280a500ce1a0c405879d2006178c067942501e6150404790c31a1e50d4a7040a5ab7a04ba04cc7c305fe560c4178075011e03cc2f140678d121a1c32f880b025e0194404931323525264b9296a7135e5a8c02383950faa146c28e89990b3e185c4128d49226101960338065025e026432592970c8e029426384b90bb2054c06283191cc64a34b2381830f4650b43d486cb24de4dbc9e94183825e583c40287c5278a16b46cf40c580ca019c04c864b252e191c09780a5097217640a9880b1012131c062806500ce)) (q (ReplayFast.packedGroup 6 0x3a341b2891d22da09240888c7d0c3a19a441e88370d1221bc4188b65a12a0f325afcb1f15de1eacb078a8793fe2b6a539c7b9006a26fc40487ab2c1e28fe28883750e122bd457089ff87fe38c24efc7cd0a1e0e663848398937f00d4b6849b196c626644128991186a302c1ca839b22e219a43368311061e2dcc40a87e1208612a420795508a1f143cb6e8b4a93271eac402491d8cda45da3dcc0331012179c01a924b17d61ee422f82ed2c3602643e68865163a2bec5a78b4116aa2b9cb6685b30d52434a432cb610fa91f364c8898f186a4fecb7e96088de32c7c5778adb07fe0e545b1830d06da264436090b48477083411d46b387222ae21e6c3fb08fa0a7c1e64689906e214c3ea899118da302c02f8d21205a038c0fb8d408d0f0fec4194683803e1b0c38380a5893a3d6201ac0330d0e1a2401a80a5294a02aa28ac6b92af102963448687006a0064b538017121a236c01b868325e200cc7ba865f1d0214541bc88091b821bc44d7925d0d66029424846f180663dd41bc8019002e011c0208b631322263c4cc8c0b198a20946d794b90d3612944ff9678814b0c1c89d884707420fe44c8898f1332266c62d8bbf181631b4662882510560cec7f88ff501b213746d98115086a216415380a48a2b00d4343868929490e6e2d983951b9634fc5b18d211322263c4cc8c5d181630d466288251d4e36bc3f090730d36038c2aa840f1ee1032601d8db2806b202c0198683019200d48d4808707364acc593439b80661a0c06488090cbe00d48d480870de21f343f285150faa1c441d08abb0d660e6a28ac0330d0600d48d480c9010e20243e687e50a2a26423f2c71115511f3685989a718ba1dc617987d48de300cc34180352352021c376cb190e222ab231dd5cd0fca2b7230ecff5125214563888c3518862aea288d0b30a1f1f9457144299442297457b8ad716c626444cc85111816209426e84d71b5e417c34d88212e0259fa1d2cc4315d10a2e027939a819300cc34180350f6a46a432f86c110120a2c5958b1d15f62d542d98c4313424514064428b806a3a0c26888090d821ed48d486830cbe0a2c28887d5072a1bfc12b8b5e8517202436087b5235200cc58f8aef155a0ffc1d589a30ea61d2c1738cec819333145c48b2b15ce17b421984d1138208f47c78ab880cb0e547a2403590161a0c019803500ca021c0648809025f57344d38c5d25621f52064c0350d0600cc03280870cbe189c40480c9065a04bc14587d505e61c441cd8abb0d5e1acc57c439b8a1e2aea179c3ab15690a2e1968991131e26642888c35198a20948598ff11ede0a2c57c8b510d661242145c4dd1816312c01f8c350b660b2435788cb051636bc3f097012106417c8eb428b81720c0c08382c915fa5824189845f18fa0dfc08683b3154104be4f28a6514522c6c9b48b1915de2c7c09781958faa0eac556412f87fe26444c78c5d186a22ac6628ea722ca1d743ad8831032a232c2f68315062604ba0cac8690f9616fc6c5827d289d03260198809006a1a0c03280870cbe03242d989d102a726444c78c352166054c57c8e23159d054e357946d2dfd019603284ff0d0600d401982c90cbe20240ca8a4114fa2d3c5958b49163a2d5435785b302a62b441458b411afa269c4d58e2f199220947ab8ff50d36417c26e8ec082a72d245958a7d13fa334c4d389ab19923fb441281531fe906564048065006a1a0c0ca8b27165a34fc563828b0e122c920cac065006a0654953828b874a1a2434393b71d5e565cb8694d6832b2744019865f006a202406485b300ca13fc1648991131e26646058cc5104a3fd47f8903b1ede36bc34d869d2e0215dc2d381b51709054e185830920be31f2064c9e514ca28a458d936916322b1458f840d0742211c4d18991131e266c62e875d0eb631b4662882b1d4e207c41c883110a622a406488750bda0c2c184812f89b62042064c7cb0b7e362c19c833b043a03940f5922280cb00d401986830192021c14580330cbe1a0c01a8153101203240438065065a16cc09787d5032a1c3c5858aed161e1abc2484195865a2d2c57b8491072a1a947318ae2825f26444c78c35198a55f469190b28193202401a86830592197c09780c913fa29045958b49161a2d54a5c8929199230d44a287e120be103c0ca40c9806a1a0c064828b964e1c3c58140c9825e054c18d845b0066202434180350d121a1c32f95b505161f541c391bf019232841f683f5276e023c8e086370ad21dec25f947a8193116c1738def01925a92145c5b31322263c4cc8c0b186a331441294bb1fea41d46d787dd0d36358cb808fbb0eba32920cdcb090e2a2cf2097c033006a04ba0a9c683006a00cc0a9808710124dea0a9c0350d06197c019812f1012054c5958b49161a2d54a6f950c82a720243418153158e066c5c6415393a21a1c14582f30066202401a812f1322263c662815285e70bcc9db419b958e34d459641538d06197c2d9820320e904be58e806596321c3c580403580661a0c3d586890d0e197c01a86cd0d723444abc86ff1012134411e8257033604bc8cf82f300ca3a1c1cd851113a22cac5688e7b02a50e6e58e8ac515b6511c4e88b8b225d066e34180350f561ae437f825700661a1c34488092af2134432f939907361f4467f831b0686066c19585112d4a2cac57395f7153d) (ReplayFast.packedGroup 6 0x2642d981530faa0e1c03389d10ee236843888319254e46fc731938d2396047454440678faa0e1c033822f063246fc4bd825b06f925ee2309315002e34ba117c7d52b6e0e8491f83871b420e845458acf24421abc18193ac80cf1f541c38dab27f6269c4d08877060625ec033822f08c248824bdc9df0e123684af68a9908c225ea4efc3791b4211844bd8a9a82a719fc2d9893d0cda1f3440483751322054c4fd8033186a4fec18c8c0b013200d46b18daf0fc21f743d480cf094a0fdc3a98203100a277c1aa938d06e23cb4066830102ee1f142d5865c93f730d49fd8099006a080c35e86bf205e55ec0be95d693bf398c9c6863f0c7a05dc2988c9f1cca01d249ec809132e1f363368809025e19fc33683750f9a24f47339000927b02643d18035100a118494e893d278e4fec4d38e2f18ba358c3ea80cf070e274449f929b2d8e0eac559493f8d8a280a3e6c8090cda0dd404c80350f46201421884611b821f343ea89911156464435c8e672ce6056ca1f47cd87562aea33fc8090cda00cc58f8aef1886269c0cacc5d032919b61ba835d0066202404c803525ba1ea44d7839ba93a05fc010902e86eb00cc40486270f9a0dd431d85110cfe0e6c57289ff15f10e6e31d893f13be144433f839b0cda2b5a1cdcb630736264480f8a20927f2bbca238b988cff2c7c57e8b5113f62ba21bac7cd0066202404c87ef0c4e0dd44f48a69145a2c4c5968add16522c9c5b183950d5e26444c78999133634fc61a848d171220944158ac70fc2410c3ee831b07ee103c3a9875b106a0184418885b127e264c97885730f522fcc41e867f0876092c6e5811706d12fce0f28d4d140e1a8a4c9c17f08ba0fba1bac7cd101200d461b837513262ba469f8abf17e6080c4c8886497e700cc8b189b18d7e57a24c9c8090f9a30dc1ba8627072a1f544c78cc50f72265c411839b872a1f544cc88252b1a16cc690898f198a24744c88c0b1b5e312c4cd882b186a1f848218d3f0fba103c3ad839b106a0184419866910a2242c5b991790876264c5f986a50405265e9e78b4a86eb143c1ba88b98e122b821bac50f1b560e543ea8991132e263c6058c3512ba2e246628c4b0f720dd43878709167e29c43f089b120861f7420788b898ab45b45d5437586ea143a61bc0330dd92fe63f087dd20be103c70e48b98eb620d4125843b0f1e26fa3e6c033101200d431388b90c761e8c402843117322fe443289910f9a1ae41014bf995fa2ba41ca830d0faa263c3e68b8919d6586a5c6c3ff1a7922e640488b9165a2b745948b63132234fc61a8ac71afa304c59248b9806a1e8c402845d086200cc4048099171a4a7449e88b90d724c84b0d8c1316ba1f544c8898f17122fe245cd1911172523c59f48b98f4622e45708717154d22e604c8035100a117494e85730b6610c41ca8b631172552c4c8898f1336302c61a8b89198a20ac625955f1afa24743f08d631a7e1f74207875b103e252442980e302220c448764bab986a302c2d98f570ee612ac40f883510a632641b28bab0222038a5fcc20317f1304e35c8d3697f308f435c8ae9225e2b4cb43825897e7266c415899112ce123439b80e305963ef24c9c39513260b44188959509052e3601a87a3100a10c40198adb16c6263c5c482850f4600cc35c961b047a44bc69b8ac496bf0eac55b4a73856e0a6a4fdc6af061a0e548b849bf8de60d8c26d8c988d07137434149938e4645c24bdc31902425b923dcc03f007627ec516402f907a2044088802e8d0719a47fa4067a5e2005c00d801924ba57b484d85b300ce25ea214c0cf1181005600a8a9285a72c342588b408133202c01a899308be0b4c4048b55006a264c22d8afb188626845fe89a7117a0ffc2188ae7061a0f440ad842901323d92214c45b15f60bb41788093012e40bc3418f6485c7007c3dc42d385a61ed421489bf101200d4b07863b1d76599404c85110732264461a8035137e202416987b52c1e10a431d82e3188602649e842e3933220944c88c35006a1ed475d8afd193a0b8c04980972b064efc3e28a732142167c5f986a3023e5ab2169c0350f56583c43289bf006a2e343d58033085220245af8ebb05c6189cb07843117320b2428882d3177f264461a8c4327a10b4e4cc8825131e2e244c88967186a27745108a5d15fa2be456b90430fba1abc1ca848d0ea61d6c3ae87c5103e20e4418859f10ba2264351869b03ca07ac41e81170f1a15fc1698368973327945328b1f15de2c6c56d83ff16c60c341ca8991131e552c4d188ab17121d6c3ae83d12a5a0d925c6c035085226fc4048b5f0f563aec176960f012e024c34196c1180613acb0d8b8d134e3174b644b8da7f655f45c5c71516852e1638a8af496bf1eacb07863a94e7024cb29808e90472d1c3888ab68f73138c93b4429806a00cc2f387b908525b4404346898462535a30ecb55169e1abc2d98a7d148227f45a096cd1afa3ff44d38311061e332412f891d108231f441144298f7200cc40480350c4e26fc5398b5f0f56583c288861d085219b672e886488531eacb0785110bce0b244ee8a2114ba2b5c2148b630cd219b44c88841181636bc252868920062be2344cb631322302c6d785b30d5e26c491a90388c3b16cc1648a811402291457e8ae9061a0e5421987d51322263c4cd8c0b11562e24662882b1b0a))) (q (q (ReplayFast.packedGroup 6 0x14ec3d48eba8a7700d4a7a8e690a761872287c049006e143c3d9853f187e0a845e9817903020f9c048863b9dd62e4a287c037006a19a402480950c76528493b88092d66143a334c0331012012404c80350b3216442c5863d0c8a3cb40bc865d0ade498231dc033006e202401a842b0092025404c815789e61edc5bc81570c3b026401a803301222ebc796829b29e62e6c72b45eba4e64e9c75d42b39ba63d62033d65715b5012601b8099006a019c02482b309db118472042b3809213b435d82b3006a026401b80671012513472084312786075460184f7266a0194a8096a48a2300cc312962889db202401b80350132019c024944d056614441178037006a02640338049101239040ea944d27860acc60184f700ca2efcb5242b3809200d404c803700ce2024a268033266e1eb4360811b278607540e581d1190e1804322863f0c4a14e432e81ab27c646d2032c12322d5012601a8099006e019c0438ebb02a61ef4024812d18061804032824d09c61434817931d0dce05f4b1d838480cb054c9534049806e00d404c8067010e3aec3df8065101200cc1599271184a17fca1681070246189479a96a50a3626444cc8049186a31946a195b0856700d401b809900ce021c4048ebb02a601943de8a3f0566138cb60902f0c0205f430880472d4a1a4c4c8946f27a10ace51f824d9ada32ac36f423986ba13b20a9c037006a02640338fa9010f07540e88c671805019e00b95a880cb00dc04c803500663074404839b2b5100de0198067006e019404387ad02a6019c01b803500660194043933708621eb43608afb0132046c573830d10122d5485a88bb0dfe08f43598e8c80cb00dc03380351012019415081fd8a7e1ecc019971f1706191479681771dd6496a0a9c53f0d822f444cf815280cb00d404c806700ca202401b8e4127864dbc2308dc124ba005c1ff82391a7a0c641c38d2e80cb019c03286bb0066202401b80350c7607f415985111c824f0c2f58627049a0e1c5ae8395237e54a22f5cad716c626446058daf06eb129480142b380ce00dc03286bb01321eb4adf4065806a0264033806502363904230925080cb189c01980371012019431d851103fa08bc1268395117109362d987d51322263c4cd8c0b186a22ac5c48cc51056312c1d287b90d06247418684331d1a557c8b68365049609245b9811110d62d94816422f8e122bd20fecb1f150e2bba032c033101200dc0338035266e1eb436084310de218ec37f823d03fa0cb411788651322263c61a8b8900ca0e92117c5b313ba288452e8afd15ae2bd45b183951322263c4cd8d2118162e244158c551b5d07f67438b5d0faa26444c78c351712453c1b195d082a7296c37f412fa5821f5208dd3370f5a1b0423080a6806f019c04c8035006600dc08d96ed0f6614fc5e98b810c8a3cb40bc818100ea07f44c1411b825e542c748845d02a6291a01bc067013200d40198809030600dc08d87b30a7e2f4c5c086451e5a05e40c08075004607f6363934c83070d7422c82a11ebe26ba01bc067006a00dc29f94db0c8a1f3c0c08f66806f060c22e88090132019c8bf845d1b8200cc66b8b631322302c6d784a5072a10c44cd882b22da263c5c485b31a42005c00c801b121a00dc46d8d351756400ca104183806a3904033412f8f6604ba0a9c17f292a054c04687431941054e65c8bc2825f14fc5c095490fce0476147874c805f20d44188819005e044487640679012026401a803300ce04bc5a48087023a2b9c96e83210f52542c0c1817f1e06264a08ec033025e019c58e803510122cac08e892916921a0c5a786af010e25644a188bb16aa29f452089fd0c4e054c56881fd0d9a08bc4d38e2f1b5e129412695970dbe1b8c3bd8688849b00cc4d8928e845f1abc3f087dd20862fe4207875b0876092c3c788330de624444b084d70b4e1c7c34d83910bd60da20fecb4f0d5e2d542d98a4113fa2d0430e8d7d0f1e269c4d48e2f04be25ac6d7890722f22f3a0c1c31b16aa2d3c0198099006a542ca4e817f08ba264c1fa83f7083609c410482170fc226a4402896b0f1253245eb96cc82a7334c1828fed134d04be01a8099006620240338b2b023a22ec5aa8b4f163a3ea4218812f065a054c57d83ff1886269c4d08e2f17fa358c6d780cf03061184a858e6705a607f41b792a083fb0c6423082d3127e4a6a0c1cb2b148227f45738d85061a0f441e78ff9031e02c413e82b282a704bc01a88091f5210c4019806716562c7404c811d1286417c46f862708b21174573950b0ae6304c3598b55169e16cc53e8a4113fa2d04b668d7d0d52269c4d4825f1c5e25ac48388411b5e45b47ab9179106a09d439a412f806a20247d484310dd200cc0338b2b163a2d5404c811d1286417c46f88bb169e16cc53e8a4113fa2b4466989a7134238bc4598bfd2c9a41140978afb02a61184a93950b04f609f413b85732059054e1838ae72722569c74684330d521adc126412f8066019c58e880916aa2b4466989a71c5e411459585b32c9a22cca6f8035023a250c82f88df117629f452089fd0f464b744028ae7272210c4182912f03060a9c0fe82cd0cd240b208ecb5500662c746058c351ac636bc66987e10fba310c06784a515a20fdc3a996cd15f60c6c1ac8231046653cca584067901219b4097893d0cda00d43e6867f06ea) (ReplayFast.packedGroup 6 0x46e4b0d825901263c3409b814f03ba02947a3869d1286250461a8c071e3e2d648b28afe97f31bc475a4bf389ca2e0a33fc80b16e21ae4acb8a83098201d436f8a0f01fa544c09487bd0c161f5c30c85e31e8e3e0401884d10cfe0d5418c8f1f136a26e46648825179617b42fa85bb14552f2e6f38a9492632f2c56f8b1515622a5c378843f12612f2e33985bb0bda24a4456862c97872d645758b2f20462a8c90c8d5a977f2af45758b2f20462a8c810893097572a8455d8b1f280a16cc4984b9b917a33245cc8a8f15e24d9c6ad4b99a9b23d125c1c6b9228e3e025c0caa1157655dc57e45159f021e9428a4b718d72392cb0a44bf95d62ba4546964115ad0fae20d83ea80c7018c0a141ef8d721b7c3d387a52b2e125c25d84bf00361c0c10f807504b2328c1da831927be2dc40f7898d025a07646224b7182422dc25bcc12103da2dc607b814e83df3bbc25d861e838f442c70083ee834b06940e381ee96cb334421f934b13692d763328ade950f237460388e1117a3c7c7e2928493f727ec93548ffa57623fc1f74a7b9b1e11aa523cabf151a432456b4a3f864e54ba4ffc60b21b22f724fdc09503ae32ac96440ff8bc203fc060801f17ba517430149b1860a2d145ac88b3071210344d8833893bf1864b4c49b1844e2af24d7c23300e9267e1038f8293271de464a48ff865223fa4c1c21b068125ee4598e2f1642347c1838aff008a3ab459d496199fa0bec06d8832927b16d471649119022102c418490d8d561ad43b148fba1f60c243b188db8d6e232a2f2c4c30bc920b60a390f91a32280a3ffd54706a51f360eb86908efb208447d85b31fe217b46d9800b09c116a62d785a90f4a15b43e247718f9e128a34bcb2d19e22ce2348c69100661a5a38fc5cb0de316d42d98b228b5313a42d4851a8d670be421a8fcc825303f445880fd00de2c443598aa30ee21bc46518aeb07261c7c1ac8231157a012c2ef9297034207ac50784c10db61b744c080cd020e050443189450d3a1a8c32f8f470b3e17fc0948713169a4bec97a82e50f891c7e37880fd00de3122378c5c519f21acc55186f10e3d1dc63598aa30b8a0c6496c8aeb0982544c5078b3b19f219a62dd86688e3f526c30a84c7141d1bc635c86f10dbe1b8426082311c962602378c1eb0bce03f43a9877916b21bc436e951316763d1c2dd86690d3a2bac4a183b5063230d441683548de303f40388cff2782130457f92d923760ed4b068aea8d67087c0acc0fd0772186494a81588d1316d459d467f86360d548e180fd058601d2334c5e70cd119b62f39623204619a67a38e248cbb033c31d813d20f238f231dcb3b008a03d469b937f0d86260230ec7bd0fd917ae78f8cc128d914ee206843f19a6461c4d688b3117a20ac19c91a322b514c65e3850f917a461a276c5bb1db910ae3ff880103b50e6e324866515e50dde1878a7e85672c84b248b4485430b4c58e424d9c5e358a0c1c2330dc105f63da960e82ef40e4ad041578eb61d7441a411b9196337c1b140a7894a1b9a04ccb71065500ce4058032810f22cc04d4049803659aa01bc1332c16076c0d3863e806b127427a4033806e00d44048087013201240ab80332a16029c60181d51c8100ce01982a10f6614fc61f8b832e3e05dc796865d2c0e496a053c0870092026401a950b09da0264024950b014e021c4048b5502ae2bec01b803515ce1e74b468e4114f6310c27b89ad00ca20ac7358a9e814f021c0248033163a20245aa815715f600dc04c80350c4e4cdc3d686c109e613ac21880a7023606c40ea8ae718860ffcb468601061a269c4d08f2d0c4a38bc45e8bfd291604e41e883cf031609c43a5876705a61bfc2e8823d016244bc0b481539f12038a043c04910122d540ab8afb006e00d404392731d7610c40a98c030bd6310c09289ad153e20acaf94153806e055c04380491012139c2798b0d16921c2c1598b40810f01245a78037013200d4a8580871d761e240c18ae7025a300c300815316925b841bb8b41049a138c286902f263a1b9c0be963b1a8d0dde019880900922d540ab8afb188626ac41289a912d60ffc0d88a7d148200dc01a870b17962f3c586827b0a46019431e8645153e3cb40b981eb00ea1a8c2a685751d81060e01b80990092542c4048b5502ae2bec0c18c0302462a7c171d27f1885060e024815715f60c3401a880916aa310c1ff843313422ff41e8815b18cd055e01a815725ba1ea401a809902ae20240c1839a82af012404c880902ae0b8ca8296ec85c7055c40480370a760e6a0abc809009200dc04c81572dda1ecc29f8c3f05422f4c0bc818107ce18ec4c1415780922d044048037013200d41cd809506ee055c5a4870b161a0b8c93b801d0c39055e01a8099006e00cc404839b012a10ac0ab437796820ddc27393768737012404c803500660e6ca85437789e613c4a8581fd82fe40ba024c037006a0124404850f24e63aec33481fd0566300ca7d83770fa114463be87c4856700d49398095013200cc2c8858b1eb218f43228f2d02ee327c93041fd8a1e00d401b804924e63aec334880903fa14c4019842b0566300c93881250b125be428842b3a4e63aec0fe8531012a16441594531812a13cc948853124e119a601a8037009217ac287c049006a143c3d492dc8a1f01242879505006e143c40480490a77)) (q (ReplayFast.packedGroup 6 0x190434887d106364f5a320ca0d0c16024c12c83190c821754af24037802a28343ec860b134a00dcb5a863b2ada475231dc6c52d9e5bcc048929c806f00544d288fd2a26148c50687d90c163e2c406880b0f121e943d3879b181a18ec2328bcf019e178c31c86470c6a00dc6cf463b934a23f42918a0d063657942ea863a979f182c5e78aeb189e2cba31dc627063633a431d93511a6e10fc35286c30f0e3a544c28755126930363c489a511fa148c30583192bca033c68a8c0d0dee34da68ace93179f182c9f389b5136626ec4318967105651946878bcf15322acc80e8af49a1f2a8455d8d9b161d19063209371188933f654b8ab107523622677ca0301824ba2675ce8309e230fa674c31b0fa24c9ca9b88fd23c9337e5ac935b1951335e3358ca999523352666caa115762ba459c8b0f165a07ac276804b021e41f265cc85f1957301c8fd4ca9936a22f46648c98994b1bf43df851e99434e8c9ca808d277a4e72515c6c31455327618e935081d32c945578719160502fe21f8cd50cd626d44dc89bb10c622f46648825105641a47b78c991512284454891d91922421c41a883110a220646c580e90622044482e80be99333b445e34c4f954635cc57f41ef96762b7c54b8049072607ba515c497229107be6d18b3b16462a5c5588a2b0096313c0f58eb8838720340a7c14f197e013c00a81c318aa07bc5908aa3167607ac2da832b18861f7457f866d14db1b0469b432b9642269c4d58e2f104a172435182b30b3e37b20f7c015197e07bc5468a9315322a5c33291fb0b6a47f44d987530eaa22b41958a9c83df32fc519801503d629b456d8b5d15be16d434e8943186a22b43ee862b0ea607bc4984a6d83d6013c5368a2f162929b621f81eb18fe47ec62b87f5146227b45988a6d156232643518943129630d441587dd0ee6120c3af82d1062d32662cf8ded014931fe4da89b3137226ec7178c35104a20ac63f90430fba1a74351958d0906155c90a86650cde19c44188a31240e2ac262acaa115d22d6459c8c1d83d628be332857b9c2e47ea0e1c015029e32fc4c59623187e070c4d389b52b624fec5408a01148a2aec5748b5915fa28bc668865f27962decabe41c3917a070c5508abb15d22d645a18afd07263e1c0838be32d21070e45e8e2f16f215ec0e193fb15ea277456b8aff144229745548a8f1466476460e4c3f9d061b047848e4b008d30760f589a1135a301c4158ee118ae3f3423f8c9105f2104418b902d0b723d5a0e1c1c315d60b8c55141c3917a179c5bc8a3307fe310c25f96411a2a26841868f87142229346038bfd2062070c62b90088af72a4c59096632c822bba195c62b03df1b043cd8fd8829f30741959623002a2efc7a3814f164a2c4c54a8b2f15ba596c6688b031f9226d20a7c0150656588c7a3880d183a30fc0f78a1d13b2296456d8ae115d22a3456f965b029e2b646458bfb09623e7416d84430af636bc41e8e2f2026269c3b94c3f802a2af4551965b1a0907be00a8bbf065a335421f89b5136626ec71788bd1056053c5088a4d139a2a4c54c8aa1146636bc62a85ca829f26e441289b3186a26d46648e2f002a2efc1dc965b043e17c42f6869d020e13440ee8e83029e033c0f7805b163e30de58b8d7d163530761959623002a20345df8f47074b07ac34e8941180e0e945978bab99a22b721d2c1eb02721a744a08c07128630d44a28e2f10e6389450e89d914b22b6c5758ae918a23d5c3b98ed519150cae4068015183a2eacb2d832b15462a3c54a967515410cae1958b79186e21cc1d28b5915d62bfc735830d22ae237a1d2c66b191626d44d98cc9186a4ebc6dc83a4986f2cb45978af11466590260ecb7917de47fc6029367101a4f8460e83972c8130769f0936723fe2fbcb3b93e126ce2fbc3e585b30b7229a451695cd229a40c41c889a70cde19c445e8f60975700544068bab17f22d625d5cc1316f219ac64589b51366332461a85ed09a23a0c5d593fb2dfa09cc57e4c13964a2c4c58193232b99300e3358ccc97f30acc57f9355191e310a5f9c6731fe92fbe8118033177d2f361f983ed03a246aa5e1c43107da2de251bcadb16262c8451b8b1500da2fb43fa4bbf97f21bc45894bab95c22e6e553871915b12de681094d928552dc657a966915f924c67998ae88cff3d149ec83688cdb3c6c5ac43eb96622ce43aa8b3483e32c3c2588b4283df2cc455880a58e322c12024c43f15bd005602482311fba00543de8f80802b134402482311fba1dec3bc8753237e0ee41da83870d722f5c18e93db1a22008440587d70f7a586c11e820f002a2fbc07e8e84802b4f6c00a809981fa177a00ac6b90dc612945ea932101322e6c6b293c102e23d1c06783eb08621fdc4da89b91c5e218c66488250ba2542400a8bca813312945ac8aeb165e408c551866d0131012635c8b71003e19fc0528ca3076a07bc7c0961b229613c424b84ef04ae187c10f86df00922de464f41ef96e21ef40f740a596e22e0c2788b711706125c35c86df0f7a586c12c8093047a327c3a98cff101a202c268867f014a1f641c383b906960d3c78681f112622f345df8b9b97362ba45d58b2c97371f7425f8b9b134d24c632a8bc3035e056c4988b2d15ba47f459140a596e22fcc33f861f0fae202c406801f0d721b7c5c1821f0ea6327c3bd87bd01ee) (ReplayFast.packedGroup 6 0x2a041fb89ef16e609ec1aa80cf0ba2246c4b28bc50a461912506c80b006e0c640e149ef95fa0fec1fe8aa103d6280454088330b4a234463d48e7961e2914540866f0ce21e4c5b988d10ba224944338d0e8d0f0ff434348d190d62a840f58afd280a29145008a810c4e033c06a80dd02d223442e4965f124a0c0c415835507ee2e02468c8d30f9616dc819827d07ae234441286a30b4a20cc29683fb22a921ce00a880d006e0e9430f8ceb27f6268460389a71c5e202c3ec8069197e183c38f8873151e2bb457a81eb1cb6033c4738ce30fea0c642188c4521f2346467748e78f121fc447383f706aa1f3c18e831f2651239e3f089ad105611fc1d48aa890e720341d280150fb2202c01b80690cde19c430f8cbf0c1e1c7c3138c4308720ffc4d389a1135638bc6038bfd104a56343fc8a1115322a4425885c90ba239243e585b907a23f5c1e747f9802a203401b8c43135a20ac4d08c07134e38bc40583a50fb232fc307871f203a070c18c8aab1566396c72480cf0f12280c49f82550dfd1c7e5908b1f15de2a4ca9896408c3f202c01b80690c3e5374590461f90160e94406806926b6005401b832d0c3e04e4b2d8bf926b219c4337866b2b1e29a451695cd15e2304c25889a7134210e41ff87cb0b7238bc6038bfd1c920f441e785d1031e0b547a7461f901a202c034935b074a1c7c3358aff188630d44d388bb1c5e187a38fc80d101601a49ad83a5165e2bc454a964107522aba30fc80b101a00dc03483a50cbe19ac6b18aa315fe033c6c28aeb06324e848c78f7d06a90e960348037101a202c3ec80150636588c7a385e70c1e29b41d285050fba269c4a88e2f0c3e199467c82b304cd187e58a8b0516622cd472d84b10d52033c36b821b06ad14165ac866516710e96336866507d501a600a880d006e0e940348b1f162632fc54981eb0d3a250c61a8c43186e29b45774069802a1f64405880d006e0e942828069165e32fc3078aa3056607ac34e8945128638bc61a85c9188616d457f9623167501a600a87d91016203401b83a50a0a01a46058e2f1286269c34e869b0fba155c30f95cd197e3cf230fc0150fb2202c4068037074a141471789a70fc20ac41fb8c0b12863dbc48d889f180e0c6cb1183550c3e32fc53683eb2c2616d431585291afa1c9451a89f11daa1fe230fce2f134e302c4a18b25179657bc34780f701da2ca471f864080d300543ec880b101a00dc1d2850500d22c9430f831b2c464cec38f84b1019e2c0c1aa965b07ee38345e5461fa0622bc2034c0150fb2202c4068037074a141465f860f00d2174430f80cf136630d43f083f706aa0c6c18e831f27f64c44741406990e60c6cb1188e709622a640348b3091cf2a44582806983d6016c34e80cf128601a41aa4873905a12c454891352af920b654c91352799187e65f85c90ba216d406787f70862187c78f8319188a43e45118d1925d1187e18d962306aa0d5c024841913de08da282cb59165a32fc3078aa103e207ac34e8945128238bc60385c91e3a16d457e962316710e9600a880d006e0e94b2d861f163e2c3c0f88daf1236302c66289430a0a3fd230fc3a52cb6179c00a880d006e202c30f8b2105662fbc5fc8daf2c46246c7178b3b113e269c31587dd0a461d4ca11866c8c3f00543ec8037074a04e42f386e90c3e269c4d089ab1c5e33246038825200a2fec6458f6f05b610c4367961f063220b462246cfa0aa179c7fa8daf0f723eec21f877c8c3f005401b83a52cb6187c9fd8e8309a240c42f38af515da2bbc9b38ba48c3f005440680370fc20fdc40587d9074a179c18d962306aa1a3c06780f701da051c71f86410c3e30da320ce830f363cac9838f288c3f358c66388e7123613442188c07188a2f3a1d2c0151016203401b86410bce187c8ff83a51519187e00a880b101a00dc32086cf0632187c34e81eb15462a4c8188a8f10e627be36282551b6a577a439c31919de280c62280cf0862239a30fc5e70fb200dc30f8015101625144a18e2f186a310c4398b4516422bfc6be8d6316a6033c360879b14ee3acc9fe93a090e725046038943186a0c643f08c8b07ee10c41a990f9188a081c67746cf95422ba458f81eb06321a744a28e2f1992358c7fa80cf09a24e841aa8da713dd19062f3835d10e6190466f8aa08c83190455195f7164119061ae8641195247e466a8e2f152626cc6d785b30d9e35a2074cc4f154102fe0f58f18806f00543ec89a50c1603a43e9832d002a1f64405880d1f1626943058a0d006e02fc7a38e9319021a740f58a9915221c645444c81863225144a088631992301c3fb843121f2311412a8107140601b40678cfc817f02fc334caeb165e2a8c0f7c669167502fe7a385c503de02fc56e8bcb18bf32048fd40bf9e8e16ec5198ccd0c8233242f684d1179e26cc4dc88ad104a18ac316869d0d36153c0c681eb017e2a325e7c7f319aa1e2499386fc8c8325144da869d19aa07ac54640378fb2182c7c5880d1016005401b86410f121e6c5e786c30fa20c0c18d831916f230343fa89b3137630d4415946518be57bc5924c5fa7f656c4627ccdf15d130365bc8aeb16b22cbc5518aff1466317a5e7ca0d0c162f3c36287871302261401189350cd644125e7ca0d179d190650686410c762f3e64e96148c83182c01086c314761bfc24b84ef2a26)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x5c32f866b10fd03c63fa8f932341011603686731f2d010600d8019002e01044f586048083006400d8017008e0104022967901e245fc9788691099e1854405851d260211ac2618883122e4a4c4978777194124be00d8019002e010472685d91d16335c8984777802e18fc2ef819d019e4db43bb9553141a3702441c01b0032005c26780452cf20104023861510164c0428f859f01e245fc8fd89b9104a3882267c0f122fe4bc400c801b002e0114b3c89890b66133c30d913106f24c0401982b314dd133e00c801b002e011c02080452cf203c48bf84cf0a3e14542cf80ab101629bc9808e7123f5181602296790032006c00b80471c9a2f8c30780ab130a18121bcc10f110640d2022c01b0032005c49980170032006c02380452bda14543898378808b005c00c801b008a27ac978892f2262202c98080f119ae45fa298c3050a6124be366880b26020114078917f0036006400b86191e4a4bc44068dc119aa005c00c801b008a1864792880b260203c48bf80412ab6464c8d2909a8567198471240458032006c00b8989127224d425884ff01e245fc0238089101a202c6e093011436245c05580450e0a0acc49795fd2b0d286e2da8de123f524e600c801b002e13fc02385150036006400b893881e3202c0789301143644c40f58e4d01122f9484d839f06ba006c00c8017101a1f5c6e08f2525e20dac49791b3070a10c46458f932619286e1db880b01e12836831909a81e3006c00c80171a5e0c84078498590161a524c0c06f051e49e243fc87f25e10d161a28c55008a593c0a780aa868b26143ec8981068a177a4c2c0e90c1639dc07493610c1626146d649ef8bc215ac7424985a4ae1af435f84c716ce26124c0c0e90c161f645508b5915d20d1402783bb1316178400a856b099a37746f6865f0b3e37c46a44345868a03d41dd4345868a1b0c3628984868b0eec1a287d081d303a4596426798ba5a920f8c1f104ce2ce2486d14f15fa0c3457448fb8246047c76b804291cf1bf4995959c91a3323c66948738bfa075cabc47f981ba172a3c6d0370fe51e1e01b83b503851d8e30583b902b203ec8a141cb87720c647038fa30396342a38fcc7f19b119fe80c8c8702464bea32ec56b06b24f6c2ec86568c832bc433f88bd1e0115fe6f591b11ff50ebe294878d0e610e9626085e300621b92005cc35181616d43f087dd0b920ac40cb85591062207c030885311e625dc1d7800b01c60cd41d2890d1195002e00580b322ae12da1d7cc0b0b6a17242ac88ad0962129c3b183a501c602cc05888cb0e522dda1d2cc0b0b92156482288fb10210cae00580b116ee42e42bf852e862f19ac3308aeb00662b7a034cf9b1371008e01187db006e0ee41da8387002a01a432f880b15462bac18b81eb021e179c7a3832b0636197469b93510d821b0c4c093f929e601cc9e0432b95d62bfc1868c0c862f01a432f80230fb600dc1da8015029e2af45978ddd1a0901a6011801500d2202c5a281eb0d3a250c61a8c431afa2bfc5368b5280d300dc1dc802310162a8a028c66d00660faa011c7db006e0ee41da80150fde053c18b802300a201a45928a9919522b82011c3b9076a0e1c32f86650cd637745918a952c822bc418d8d3726a21b043618023074a10649f94069806e0ed41dc832b151a07ac34e8943128230d46038d7d00d10cae3f78037076a01443ed814f062e0ee41c383af0fc235f41fb8069136a26e443188bd104a18ec360879b0dfe08f41958b790cfd0cae30a803723620ee41da8387002a0cac18d801d01ea0e942f085df0e0215ac30fc06f0cb50cae18d87870dfe3294272963b06b2033c07e86412bb901a63fb87f31e3e52dc218878906361b0479d8d091c96286a028c037076a1f6c3f7814f062e46c41dc83871bda37742758bf122ba16b43df870503ae4ee404586952e1601a44d08051180e3c4a18bc015006e0ed43ed87ef029e0acc18b83b9070e29b430f871f152e2a341958a9c8e3f1c7c5ae8f33017d1c7e30f87ef0fb61c7c5828ab107d607ac02587dd23f2269c32f8f4710c654fc5ee471f8cca47ec4d989b9186a20946be863bac261a7230fca9916623074570432b8eaa47f218bc31b1a6e4d44361832b062e26cc61a87e107ee0e943c38d7d12690e969fc8e02865734dc361831b26a2261c67480f527f253f218bcd3706364d4421f86c30fee1fd432f8789280e18ec07a93f929fa54da159c037076a1f6c3f7814f07720e1c5bc8069134226ac4d68051180e20944158a8f15da297451089dd15ae2aa40f58fcd19221a8c83787f505a2169418b4069802a1f749fd87531d061b043cd91d1187d01463f78b79134226b461a8c071056322c6838051152a41ac6138a8c80a31fbc5bc909e806f00543ec880b101a00dc03483a505663d1c2828cbf0c1e014438f832b0cca2a5c3fc8af286572cec5518aff0b6a07ac1958c42856700543ec880b101a00dc1d2861f197e183c38f8ceb10e619b45a98b4516b22a8c58882b315fe459435489a7135a2544717882b0dae396c735821b019e4e8457548738c3e33ac405880d006e00541d287d900d232fc307871f0cbe19c4337887316862c3c0f896fd16a2239c50689ef11a224944158b8091a32bf4a028a451502396c2e48e4911a21f2c4d98b73115629de13d83ce93df463c57e8b0f148a) (ReplayFast.packedGroup 6 0x6060c0808c8197032c04640c3818602320c2c325011902b6056808c803f007c0c24133803e04ca00ec01d030904c600e81308d270c645f181251802118422f932525de1a4c12d417d812e024c348817c9dff2b1c5918eff15290ace2dd82b29aa335449d44eff81be05aa77ecd910fe53bdeb288b589d033a0455f4eef9e8217fa76ec1eb1541348e6918b049da347740994ec181f218640a84ebb88664bb45444eb9963e2bbc9768a929c97392c684808c9c3719cc95a4d2ba19e430c0464cb18b6632c43ea49df863e32ea4c1c5b318a10ca62d989c6863f0c9c19441cb8fda1b9c1fb898283931f3c6954103824a0edc10f95750396040a0aac0f90c96177a09bc0fb0772186410f81591c3605540e489df0ec604dc8c9831f0992447c823835693bf05541dc86191c3607244ef932d026d3ad607d93d49d1f04944ff4e13914a488a287c50f225d2f261c88bc8971f18b4315818f09162e3a61fcde3174d23464688dae979f10341828e2a979310341828e12823f40646f8811f25d52e0e01084f11705288e2758bcf190d04161db86131f6e2dac2798a2303b22f243e781049447288c7474bc98c262dac2798fb703b204145e48323064a30fa747d3110bfa3822746c1d9243d05260a48df08cb34a5c2ed85df267e130c32c4e8b983a1c12740c43f15a939ee5458cd7158d0c5e18b8adc9cef2b543368b7c9ceb1f743f094d50cda44149c34e718c26048c8494df19be2321a726c7cf063b0c747264e6589e228ea72ec1a905820d442134e5b87e6363c14d4e59860a14ee1ce853a9caf2a8cb1c8c8f1a59303e1828c0e9c8b3914b558a8a9c8b0e7c1d48aa48f6b3914a888abe8f671ecc3da80169cab198c3154e4d86320c7c98891489c8714a495b4e418ed21d2a71fc665162938c659785bb167538965558aaf1a462ad2711c96116e531d64e58c752191380e70186a906d62be2706c43915e5382e7638ac6819b03340464a47948e2baa701d03f1595049e57f830715a9010e09380428d131a245904df788924e924e1cabf15c2270c5534df18c1e13ac5bd859b194137b655b87551565244601290eb12220d026e9c6731e39373637086e70d7a34343f64d71863a35c2034c0691e39370e5638f550cd600cc56a4db389a236ca6e0d1990c5936f601086bf2d0d36e68cc862a9b671e247c04dad904a2f2a6cfc31d063e02326cdc0f71b170ecc1aa465d8cba1fb23c2c78503053626285934e9b0b344c3484d798b361a426b9c9af06a535c618d831f24be12640464215a8ee363c10a8329865202326b2c59703ae005a6b0c6db0bc5356e30a96a09aa30cb45a28d4d8d7642fc65d8fa70652130404640e78282050c05780e69a8f54743818f83273248e23d0c021003a58ec370479f8f3e1e8400b4d4389c62daa43fc09510fd34ce5648ad5157e2b1c33991f89a5f0c6c1f94953861a44547a242f1861a0c1457e841b15a509963d78efe81230c6c1328ba30121099618d8097052a363c1f6845505e227dc132835906aa42fc3e88953046e0b0c363860b00e63d0cb11854292a7025c18d90bf0fa2180c11b82c30d8e254c03985431e85099618d8d8f052a0fb422a89f708b6030c080860b1a122f7485f939481230c6c048835306aa551c1f683f303a234bc00b409186360ed46a19547052e0d643e886c7011a50f406183ef1a66005c0ec8265012134ce04a8d3308d5350e1f683f31a1e07444fb80171a671a2c698c7d70c0134be061819d0202061430586812c6a49b2693cf5d19a1347e2b585e09a3311548de4d1581f206b42ef41558c320ee407d81549a1f0fcc1f681d108d5342e82f869b02ce23ae2ba88ea9a0f41447b14cfd81be07ac89b85d099f32b247168a9699df117422d80168d1b1a3400b4ceb8cca38525d7c64b015503ce079808c871b0c141c646f58dea2ebc0464ce9969a2bac55e8e8f15fd05ae69387dc828f0c641da91cb0126075412d90f8818346fc18c93a102d6472c0a380c1287a35c4a738cdf89821b8a0b5c6b919fe1b842b691ba81ab16d402d85c9095a037406a816a999b0a5cad5444b8f2e112c3fa4ccba0ae1f72654c6b11f65329625c85169943180c43985fe99031b8436f8233099201d262ad49f002d1ce635c873885870b0c11b4739acba55e22b1c6c10ac6495439c4c4f8fba2d6261fd3110e0e02440454a6f8c0e180427586248123076472c408f8b7629ba046c08d0122023c00b47398e721bf261bd1850d4505ce0b98642983b1e9c3d2801698271b048724c0d8d823ca25fcc1eb1c212f965ff8f1097c70ecc7d14bcf8f123bf25d2c7a3190d2e06103825896ef16d47f34b679d8e2fb40364a6f8ce6332c7634a0d8ad606b432d49eb844200240128339032e41ea244c815206612242e64989913e26824c3c1d900c92616394862a927300ec01e8d31143924d63f982db0fed24ce2308016925f15b42ed487f812e11aa132c6010c1e35b2128ccaf0b9502261da8354808f176c2ef856d0cb1006e35e87d08033301c44f917c802f022413293010032006c00b804710fe094248bc75b0fb9220eb8085c890ff0104a8587112ab51dde3b786bb21ad18162dd86730c5617b4247852e899f395438242658082542c132898f180e1fbc26794530036006400b8e4d011233443fb898723663582267c01b0032)) (q (ReplayFast.packedGroup 6 0x22f44ad8157137e3dba7cdc0331f2f02ac3c38f93ac463e46029800c80a32cfc3ad875d14e227c43ed8ea700c2246434d85a70aee31c486080509f1f3074732812a9f1313c4279812d1dae04aa46dc30f11b523ee27884f311f53df633587d5131e266462e8c07104a3a9c7d590050faa263c6038935242e3dd67b88b3f0ec235ba7b8c75d0eaa252233ec67d23dd3dbe594875516493d9e58d8755162d2c1e5858755160d3d067a083871ede2aec1d5839d2d9a3d9c5694f6f9e820e1c6f683ab073a5b347ae8f67806e3d967ea8cf682b303ec30c8159227d3d067a08ded07523cca7aed68915953d0655d83a915413cce54e87551531388e78587d4982b269c4d08c5d180e1f5460a87f69abf357c0e7801c9abf516c0e7801e84d71a6c34e85571abd02d605a826a9b6b36d41be46798cf2482a367c4d12181105610d8e2a801b00344068afd0d9e0054560880b1c462bfc54784151cb22aa2367c80d15fa0034367802315811b3e7118a8f082a2bd44068afd17922aa220acf41082a186c7994415901a2bf4006841515de1ba452e8aed1e6604e43098af126ce3d7457a86b91ece202c4d389a11356364457f8e2f199220946458c510cd611043674f5d882a2bbc2588daf1c5e269c7b34f33951e388e4068afd082a2bbc00680232cde2b0220ac9dd14ba28847ae8ac11e662a3c1cf8aa9101a2bf4a3581eb19a6269c4d589ad10c620944158ba11e0e0be420a86150d461a7457685a512c2273a20acaa91e662a3c7ae8ac1073e00344068afd28d6334c4d6882b17420be478389ab104a269c43181eb009e10544ee8a5d1442202c57f844316de2bb46db906f0b4a388a5b7c4c721321f04290441595ea3ccc7ae841507762694af344159ede105457980331eba4e7c7998af5151e2b041cf800d116e203457e946b0682033caf386150bc2129425c8b6f1a571b0469544159eba4e7c7998aa915822a3c1cf8f6f116e20ac4068afd1eca51ac20a89a106721f2c44f8f33151e3d74560839f001a1ba44ee8a5d1442202c5d08aff05f20bec7838665088618ac72190f29edf26b47b3c80d1ecb3d745608cd315f93cceb548f329163033c4584f3395523d745608ad7101a2bf472c8f329ebf596c09b4f5d801a20340118afc9eb30ed401b4f3783aa04c2701cf0901192dbe57c8afd28d62bfc57a8e0316e24e7c3aa8b6e8c83178c2ed861924390cae1038234801b0cac32080ab15e62bbc4ee8a5d1442203479b8afd001a04e47a9880b15fe3c7c00589b2801b19040558af315de0cac79b85b5151e38b40068ac08207184c081432b8c8202ac5798aef101a2bf47ac880b15fe1994195891b181638bc6038f5b9286269c3fb8f5d0d393d66576864115de02ac579880d15fa3d6457b8ac128da35dc4d380df19922a3c87183b7197a2bc27acc64115de02ac57985b51f9e2bdc56b8f5b15823a1c1c4880d15fa51ac9d68f591c553d7623887e09eb73ccc3208aef15ae02ac579866523f626d4717832a9eb31abc10d8cb715f119065548af70c825a5a7aac12b13fd19063208fcf1ea618542638a8f009e148428e81eb0b3e162c40590030f822bfca9c8c950d7e13f4764895f8cbe4b6a320c80b15522b5c7aa8ac107222de457f8fcf15ee091cb218615134a131c8d883b9200614743208af909a2257c6314f55901a2bf457b8aa915ae091c56b8b790a1d279e76189b51992256c2fa89e718c53d4635e808c9e9f0e7c5be930d242a11045ca4f4593fe17824afc95f12ba230c4db83691f8a3c7a7a0cf5115ad3cf6b4286e09e73161c168883c920b367c1ac400d8b8a203457e802301560034579432b8b8a16d42e484a50b96277452e880d15fa008c57b800d15da12c42568af520062be419593ff197e2a3c0f5869d1282301c7618f32865716d44948cc9186a22b44a28ea70fc21f74316869d056202c40d9931a801b16d44068afd09fe277452e802315ee003448d8c0b1c5e227c4a189a71d4e18ac34d87e10fba154c2ba82b10f75003640685b50b9213fc195800d134226ac44f88250c561a6cb80848b0aea23be25b88ef0b4d003657a8afd0b6a1724252805b09fe277452e8a210fc21f7415881970ea6156403086df11e61afc35e84b72cb602b40068f3d217a2e3a195c80d15fa16d42e4805b0b8a13fc4ee8a5d1eae12ac4828d7d20861dcc418886912060cac45689431366572c405867715fd0cae2da862d0c560cac0b380830a5d241657785b5134e26844d58e2f113e209402d85c9096212cc79b862d0c5602c40c784070d36059c2ba85a7120a21ba79bc6651e67202c57f4f2d819e0332794d043122e20c476a8d250fe9338632f85fd19c21fca792c671036e1a72005cc0b0016016a790c033101d3c6e18580d906793c5636186c528793c4e304925694ef0c3440c88151082111453b4f0383ae4bf20b7c04302de033273ec5b51cf93c0628085c880c7018c2e54b8f80522e3a41fcfeb107d2a1e1ae8a86820704140814eed81ea4c7a71ac0f5284d07be66b81ee97330d745cc4a2b804228aa1d7c6af075d377e0bd8eec9b370c646cd4c0d8f36303268cce35063d2f8e1908d18864b0c645f141858f5a377a07ac3230309023607a808c82eb05d4046416f82de02320bdc17b011904ae095808c81d703ac04640ef81de0232076c0ed0119) (ReplayFast.packedGroup 6 0x1e1c7cd967b07d611be65589a0856b1f6c090824390165b32090c7db00a224c40a78b63131e301c5c482b50242090c336933d19aa3b84668954b0fea315c7b7865f1eea0b2416c80171e2e13cc6a24243856a0f0c3ed805112622d8c4cc8825131e33144c888ad186a053c01983eb0fc25634158841104863dbc33085bb1c7a1a74316846f1a0d090e3ed803300a224c45b18991186a0fac3f08411056a048460e899b10560e540a782430cbe198c33388051eea10c427a81eb09060be46f644f58fb6090c028893116c6264461a87e1056a048460e83f71a7e3d7418d865f24d24a7427988e71e65090e15a87db00660fac69f8f5d063601444988b63132230d43f0841107ee048460e8999104a263c5c48c07115a0e540a7869b0d3a167c0f2847109ea005c6f4857309e616747ba85230c5637b43e5824289eb053c1648d8f1eea056c2ba862e856b1f6c0288931194e2d8a090c7db00a224c427a8f6f02423ccc091809516c6263c60385910cda0ad466883eb0cbe309427881fc82431f6c028893109ea3dbc0d88b63133620ac4cc8825131e301c1ca814f1cd607ac09085910cda4cf4639954b09061fd41688f748b231e8c5db44f596c6263c6038991115a30d43ed8cd50cda00cc1f586610b7634fc9fd87e10c5a3d7418d845d07ee45ea277cee51eb90ad6332898f1332317460388251d4e401415a44cf983a39940c086c5111a3b5a15ac14f1dc22dc2090caf90eaa2bd2028c2b51ede1f6c37d866d00a23d040908f7d2d99053e3af875b167d048637d8f591f2213bc090805109fe0ad47b7814f0d8630820a7c4f51b521bf4382814f04ae0034267801689df3d647ae87d30df61f6c33682b51ede0484028857309de36a437e8a3b015a1a943e7814f001a16441f586730b76146c669803f09a6269c4d089ab199221dc603882500da19f418489352b1a326c5ba4591812e3d647ae87db0df619b415a8f6f030258dc2188cd31982322a277cf591eba0ad47b787db0df619b426884ef0b2e164433580530a3600341f5864526fe060237dc80b0df50ad615a84f101ea314c737812d070a37b437c80511a623d647ae8c1b18420032737cc53056a13c407a90171f120e12698c7db0e365b3237dc7db0df5314e15a87db09e6314c00b846108ae39bc4074c53856a13c407a87db04ae117c6298f89070234c44074c53856a1f6c22f866d08aa095c21884f101ea197c2fe8381070e1f6c62996cd1cdf3d640068c1b1eb90ad609082b50e0937a632f87db002e1a2c3fb866c856b048415a8de90c06181c3ed8257264a203c0828f590c163ccc7ae8e611ecd37a66d4812b06f61b0c38342b5824236a43ed82b52d9a399437e812b1eee1f5c3014b71926a3dd24a3c7cf128d154612b8551214904863ed81210df75b3415ac0510e3637b2090cc1d02423dbc09681051eb23ccc7ae8c1b001a0c8422b83850df6180c730860b1ecd04860908f590fb61e8c33687890cd62fec4d98c351ce904863ed87a30cda179c3c480512d9a1c547ce40518ea62c1c02880970f4a16b43e281210fb65b347a087d5132230d4868866d06020ad415f8a6327f504860288b070b5a13a47ac8f531eba3ccc0278e610a3e18547b34051960e3e3c7b787db00a2139451d87890f4619b40908f591bd22fea090c7db09ca28ec3d1866d2d9a3e3c7b787891e823bd2028cb0700a2048460e92d1002d04865b88f330fb604847ae8e6f1f525b346538d289f53306c0064e6f9b4e133e22b8dde8243369c3ed8f411eb25b3409087d5131e301c2678ddf194f264461a93fa899f10c4230836f099e19b2090c7db1eb25b3407a81211f1e3dbc7a0837f0862076423081d10cda4a0c81783ea96e3369c07a8b7101da0ecc5014b718242329c07a87db1eba2dc41bf83b71f512dc67c78f6f0fb610c4a358e6f08c219b46458053136630d45b84e6f983a022c3824ca781ea329c737837e994f369c07a8ca7070a095c6c2cddf002d329e1b784571d1501462688b071f1e3dbc3ed8f411bda329cb6687d5131e266462e8c07198a209486083eb006619b4335871700a1329e7c78f6f0fb63d647ae8c1b001a202c336866b0a360fac9bf81811b0a40ba28dc5bb194e17b2090cf8f1ede1f6c7a0851b09a213a4272812106923eccb668f591eba041c7b787db0f9a40bc1f586610b76329c2f74fb3820e1f6c3ea9181131e16ec66283eb0bea00cc604c66b0cd904860908ed72a55146e7c787db1e82369c28d80430d8628ec38187890f460dcc0838f6f0fb619b43358c09008a1f541f596cd134a3e6a28dcda70ea61f6c60e86fd0e0a28ec3e78f1504ae0dcca95893f002e013c7ae85ad0a361f14180807323d226947d4cd3f2d993e3e2758da71f5204b47c74fa98fb613ac80d8f330c0e180c32f860f1b965b327cec7db1f3a3d043ea4f9d931e301c9ac87f29ecb1a1434080169ebf2cf43aa8b46829f1ae4406814f12623d64b3e414f8bce1ae4406835d1eca3ccc40580531ebe053a7b2c80d0d7224c47b78f41101a202c336946719cf378c67349bf8fa626fc1db8f64937f37b43ed96cd167a24c44df824707723d747ce87db12624cf428749bf8fb65b344df8f9d901619b24dfd363167a37b43ed8931048e5b347c58f671b563d0453889f1146a2cfc99e8cd91fc226d44d98411197a))) (q (q (ReplayFast.packedGroup 6 0x38443018107025a3afc4308c351d3a20345ac85151eb23a0c73b4e11957a2c447088e9c9d7f07ac1d481409c233a3c3058aa3101a3d6456a8f8903d6180432f8e1116b13a3e5888e8f157a3a763898b4c9d1f3a4c30587d9002a0eea4dfc60b2592180c0eb89be9aa3354456a4e7f81de177a73ac4c113bd39ce3a5874f0b2a150a737c3ed08ae115400b4d45901635144058389081a39bc20a8cb69cdf10341c48b5311621f8471589a7043638bc43b86a50d5e1b843718b4d0f7a12946449354916322c48314e079fea37d653f862a9bdb58c45754de99d1e3ee47038a0f2245042e086810b16e9371e2e48dab894a3dea5f5c09701261a445f54d7f81ea1f426b0c80d16b135765e393a89a8b596c56a4d318c2a4bca683c7cf0d8a1b0c046893e99cb182c7428c1b0bc1337690b8bed1be9330636186c50119329e35c8cdc994b25144da866505f60e940f38fac98e7186494980ef02a105661dc81588deb0c8468486f498a72f2457146f59842430c37a818117c6190c8928017249239ca624c0cf07ee022261bc79b0e952ece5d98d8f0c7e190c2c98016976705fc5d940f1873a0be4220879301e10e9633c883d1a4a43121adcfb1038d0d5e1ab8233189217841aa84c11b3d0d5e1ab83a506b51efe5f884eb0a3e0dcc3df8704960f3e9c37186df040e1ef437f4a79863e5c4a044c31901110e963e783a51b3d133e74f8423099d230e35f8f50899f194c74f8c3b0466133c1ac87cf1b3e1ce626086e4899f3a7c11986531876176426744018636100474f86490fce08cc32e8359099f1b94aa28f5088030c6c9178c3b0f0603f49e08d610fa1084627586b90e0645241088bc084cf406430881230e7217fa132c98b063d04865528a7915a204843888acc824329e45688abf04ce5a944c78c07024247ec56a412194f22b442678ad32d4a266c4158e7f151629e45688267099e2afc55292ab08025a944618ac7160e09940838120978f0c7c3e8426597d61e8c5db801709e6181a090cad111862b1c583899918ca264461a812117d61eb43609337176e10c400b8369047a0992583c65f1b95048609084eb1f7e2b0a090c7a315a22b4c7c081210fb9230e4c78cc509d9133e1338a7915a22a2c4048e9d15a9100653c8ad11186266cb52426794f22b445458abf25562b2420082671186266c6d04267957e2a2c0878ad100662b5413387891d022f1c1b487cb047a5a944c78cc51ab9100653c8ad1159200cc56a8267158e1e245688ac9154a10040198c8709d61f3c362870500a60964560809305ce0bb426783f494f32c1c563880b14f22b241dd87d90c163e4a53cc3bb157e4aac5838ac710162b547408a8b0c4e20343ec8ad30c162b140f58a78960f202c5458abf19ae2b5253ccc7f23f5099e3f78e810fea099c4da49bfa4d658ac26685e0926306a41f842bb85760fc2473cf991a8d164613883f289eb1b0461044ef8d8604aa15ac05102721864b548ae115ca1aa47c5838707722a9c50b840d16fa089c121c9a712a222cc0a7c6d70682129406785e080a31f6c2c88b0718a65b340a78f3300a23d4c49840518fb6314cb668051029e3ccc4df82431eba2f246f642438fb6314cb66814f1e661644b2d8b06829f164458387db18a65b340a782431ece202c30a866d03d613d44738c25056a197c33886650cde2f7492283eb09de328c0968f5d002e1034164902f19a63dd40ad89ad01b62112277c7db18a65b342c88b0704863d9c405866d027207ac27a82b50cca0fac32f86151fed0ad62c88b070fb6314cb668615101619b434e82b50fb6314cb668051029e250c4a08c35180e24d4a21920d17223dd465184ee91cf164458387db18a65b341218f670c2a13d43ec838703d6202c33682b500a2167c4738f5d194637b4498933d048e29e432f8c730d4129e62cf8bdd020e30dc1b448e78b3e090c7b384f50fb6314cb668591160e202c336861502720ad4672814f065a239c32f866525920fac2858c671f621782473c1eb24361a8451e8a79128625044a58c35180e20ac772920d17223d3a27ac7db18a65b340f5880b0cda0ad47b784f51bda32942cf921b11cd32963ed8c532d9a164458382431ece202c3368f6f19ae24c430a8ca31eba103409c804f1bda13d40f580510ea6147c88885990f8a0bd44ce8379a0ee2392121c591160e1f6c62996cd06f2183c121866d00a2171405583eb1afe19940f58f5d0d3a328c639d5cf12810de63ed82430cda314cb6680510b8a02ac1f585b51b563dbc3398d7f03d60de47ae869d1262250c1da8d6884871f6c62982428ceb16ec33a810d0be1314e02892a6984b138c6524c1b8ad6478a604c3b3223d2dc675f87e091cf1c3459f468d8c16328c1db80fe8b2313fc0288cf689eb1f6c4058c08836b19844c8898f133230d466288250fc20ac40da43c78d161a320dac8ad0b7617c46e3869d2b1a232c31681b5017220c41e39318856b3d7c028c7db00a224c415a87a30cda1e2421f87f509ea3d748d28dec89eb1f6c09080232d990ad63ed81212d9a13d415a866d00a224c42c88f3319ae3dbc30587d900460eea37dc181019916463ed81212d9a13d415a866d00a24cf44988f8b1bda0ee47ae8053234a003466a91fb0fee3dbc1f5865f1cca4b249bf818118cd13d63ed81212d9a014449882b50cda) (ReplayFast.packedGroup 6 0x222e206839d102f278c9d8478580f601e403b805900aa1d4c7ee8f7081431c5c4a4409d8d82027453e83ab014229c43b39003094a1c6c5308be1192a29a41948a64814333a404ec7851502008c40b809d18ee29c204eca550f0a2a04609823d013a103462088e3073a4ec204ec227014202741ce826e902f265410d87851502295436080a1013a027c206839d090a238446f888b1166421413780a90672297411e8a5906061bfca8e87031cde3a8c88747859a0629c4360876f0dbe30dc3c28d712e2504a67bf88170f0a1dbc36f96850252157c9da8e9f2aad205e40b9006986f340c53886c10ede3dfc4ca8c369a072034674c71714f9329e11e8c12989f12e42f047078d8213c438385ff1e06180a624d04924cd060e35d818297c31b048ac426184c21a725e7c541063d2ee609580cc96eb29044fe8b7496df1aec9f449d78e222cca4d8d65d1d1926be2608d7e92f71b0461b4901806628c2478c319180212d47d148b7897248742f048b583020fca458c7111579223e24b8a3a91130c7c1f947bba77a3f4c321410f8c124cb483385e1141e013c046807509c6043a3b1c8f1096d1a26267922a8cdb1e2465344078cce101a334c7cf06062ee20b9c1ad035205cc2a080cc8aff5214a34837e8a3303bc2f04515858206a403a45098302190cadd8bb2898b1fcc26287f488a71aec37084530dbd131670d804889773bc45894453932a131425d8e72848736bc252869b25ae3fd2094c6bb1efe1dbcb4286df1a02131425d809713ae39ca017c02f0486114c56a85090c2a131c4d281292362327c29086e70b5e26ba284c02f0486114c56a8015015614247a983b5154637ac0f58f4718923742284c45315aa00bcb2d802f0486114c56a8abd15d60e4400a80ab0d122cec4068b5916422d3427f804f154619a48d6860f0a12172c2e480cf094a400c2bf851d0b5e138c8e093c1046608c403a817529e114260f58b59150a28146058e2f1286269c34e86a320861f846278663081e484c3dd4453901a2d64121802f09fe2af41ce840d08a6334c4d3897b15463d4c93e83051a8a2fbc34482110155114e4068b5908a622c45754453934a131c30a880d16b210347a992cb15462dbc28e85e10a42033c2cf85ad0f82325437386bf09fa086c76483410cbe22d44128d4884872af45a2824327010e2e19085e10a423ec42d681c717c6115c00b4243957a2d141c58ad5044e00bc27f8a050dd20e744068b59081a090c5908bc91c56334c9d48aeb0f960c2c18489a71342588c72b8cc9113e2cec0828b2f1e8e381a121c38b15aa20345ac840d157a0e740178b45044e18542298b530cda39dc354824288a700bc74184e50d8235741c5d385101a008c5ac422b863255fc6cf410f8ace1462017c02f15aa2c4455e8e93002a3a72086c6c11cc500be55e8b11005e2a8c025822b074604345908bef01be07ac031410d805e2a8c588822b165e0e2c4068b59021a0144087410d901a00bc5518b1104562cbc08684530ea6043e5ac8abd07460cb40258a85149207ac2068b7d134e26ac4d68863104a20ac8c6930d133a0b3c029810e821b0e2c4068b5916a62af40178aa307462c44025822b165e2a145028a491112223c6208c3518ca209447181eb081a2df475f8ee5231a4c344ce875b0eba04341678b9488a70e2c4068b5916a62af40178aa307460cb4588804b04562cbc5428a051492114c4d689010e262d3435c8f7b1a8e3f7425284c1047a081c10d8509046a09bc14e82bd1d4a145477281b116fa0be470e4453916e20345ac8abd005e2a8c1d1949b1ef63f7410d8be129ca00321c5ce930d762af41968b110ece32dc4ca874b0f363a72087c40d1d7e3c1c086810f08a500be55e89b115d61d8c09b8ad5101a2d645e489b115d61d8c09b8ad5157a0e2c115880d16b20c1430c8b11168a10345e78b53005e33a458886b91d3900be575830507162cbc5428a0514921d4c64f8b7d031605544d389ab1e8e38c445988bd199237b441290871076467435b8fab005d33a65ac84150dc12f3e3b189b1026e3542430c5df0bb603e43ba92b88ec704e41158b11101a1d8c3c3886116b126c609c96a904562c444068b590ec63d64430cad5081a389c1158b111c5e340c9aa86b9094a3e946a34763901a2d645908b2f150a28145248b4d01562cec871800b12511ac607d83568457087c430861304562c8435881051bd11ac66b0821f10c208ac59087632752526c10f886104562c843b18ad50c261ac435c8b8327e1054606781cd02a11ac620687db15d6184c5a289b1134e262c6bd8b53095b1b049f8422b90c22c4455e8a85140a29242e2880d16b23a4c366810315d633a4b118689179e2d341158cbf15a908ae1c8906319a610341828e2b01c2269c10e82231c5e22cc43b84ad0d6208aa5e7c80d0b8a2af4430810315d60e447498b590d722e0c65f8bd515aa086c5e74ce9957a21842e2810315d60e444068e9316b2003462189a7117a33a435c8b83197e2f549708ad49a0b0034202918890c338445518abd1d1e341455e83a903d62c84588804b1892218475f8143020e037c56a8f59076a0c646de91ca9d1f384455e880d16b22c845888aeb28221e1c74e4c49901a2d645908c0b186a48146218ad5001a588c59d87e11892016a708cabd16222a8c025860b1d1e)) (q (ReplayFast.packedGroup 6 0x2076001881c801f000c007481b8006206a40ac0031029238e00180551f3d206600188189023000c40848bf800601545b9484180060154420483d80aa000c41e48218006015441048378006015441b408580060154042481f80aa207a41cc0551071018602a8060906b015441a483380aa20ca418c0551061222e0018f6c90cf335c54847b9993e320233fc4d7198d17d667a8b4a8bdf2b1c5578b2d1cb22b722c3cacb15c25104559853b168511465668ab518a62d2a17fd6c705fd0df61c08f3706f90e8ea228afa85472bec5788cb115dd04fe6af860280ff4b4c03a40578c2219fc275898b0c061b14ae3403f80aa000c455830d16fe3c442248f87089e11442c38f61010a02ec05b889911963aac1eb82a3209900f610680ed0d7a08da01dc3cf07ae064484a4039987654d2002cd9f0c2e03ec627400380720014520803f143a0e5409f8939143200f401d836700ae284407d8f17087e29240198a310606000c51c807f145a1e8c99891672e261f448c58c1a827f0014520803f1b1a287203fc5bb000a290483f903a807f00145208a15075604fc0028a41007e28b450a80031472406c03f403f800a290450a83ab20fe00fa01cca15000a290401c8c1f074600145208717146a1c6c5128a29000628e4662809d0f710e8e0028a41007204fe02b8a1080ff1c6c512407d89d61ae464487b70e064be4abc4039800a0eac5204005800a331409f803f1459001642f89a1000a289409f8a2d007a00ec03e8a1d00722844b2d8a19060a0e241b388bd136a01fc66a8a4880ff201c6698a44807f00ec01f85f51c7a19ac1d14039807200ec793407d90be00145128039007601fc50c965b00f901fe03f8a2910be0014512803b1c0a3d4c508407f90be00e401d96a900fb285475f8a10800b001402a813f145a17bc0018a39101a291403f807d007626f401f866b0bea24a46648c35128a26d47d588e317f628444338a3500463a9c50c90fd106610344bc8d7b0f31219e4068a45027e28b40018a39007a00fc35c8015143242144f0800d184228722f7ca2910ce28d4258813f145a16cc01d803f1b5e246c66285ef206a19841d1486791162864514813f145a01fc03e880d10162914b228a4887472404524413f901a04fc30586131422291451480031472008c7308a18827f291450a813f146a000c51c80230e3228942758deb1be2047c30186c30d8a04ac1dd413f827e1f5c1d1800314721ae44468761994213c46bf43a3800628e435c83a3063a1f421d1c00314721ae44068a45027e0e1c50c89391176421400687d1063e0c9c624413f827e222c50c413f985a04fc5189623144232f45088a2901be0c1c50a880d07463414522413f997a28446168a29007200ec3b0892510ce222c50c80df027e0e8c50a488b8006005451c4761800628e475680151431015e01c803b03d6015a001c00312091d7e35e8e62800f18244914003800628d43868a1480070014001880d0fde00f401f8053001a001c6318a3d0ece400c65b89950d761d3c24c89de800f28645228d3512b1000e001880d1489000e001800590162922001c6e9000a28c405592371422000c516860b007a00ec01f8c2d19460e1c50e843f06d222fc45e895d11c2318c8568a3d1b020032002ca15000628b401c803b197e284400283b5143a32e475f4005800628b450a8deb0e262892001c0031492202c4824003920a00fc01e888b146216ec01d86730bee24b44ae8c63125222b461a807f000e001400189bd101a2914315862d13c61f743f087610ebe064450449e3911628c42dd803b007e19cc2fb892d12ba2034522803d18c624a44568c35137a252602a87dd0fc218ac31682b10aa606448a0488b9116241652087111429222e37480ab00662924335888b199225144da88e31bce2842471d6a919aa2872445c033149219ac01d803f0be9163e35f86bd0a31145e35c84eb190e145c2c78ca0902f0c3c8d3478599f22c52371c8ad2171099e14b828f02f605c429b807482b3024c04a8e6f1a1d05064068b3681831b8c24b8bd4813f0f1c997402780aa009c01c8b94813b13ac133407b899e178c26484c10022241203cc8c30bc501de46186e280b305d403a405798de050202aca5100ee01e402b807b00aa016404e8a75013e1c4453e40a1843e056204fc09f101a2a0204fc07700f2015c03d805500b2027453a80a1070e0ea45268fd5013d02860508a55013a03049d8955f07ee0ffc2188a5d04ca296421f880b1509099618d8d9321f2081c12d809705ce39ba060c8e5104a5632051c3b50182328a050c40d073a46bc9d8409f8e26298204ec07b00f201dc02c805500ae02746b780a3060625244f18a55013e29f44068a81081a222c9d8878511c2086c779409f93c629544a480a1013e238c7ee8a810ea6103440b409f93c629544a480a30606086c04f8a81081a4b349d8409f93c6028c3e7894910122a14029809f14ba29a4610826494e3130434449e394e22a0440689e294e3008c4f14a658972176a4f1ca7d01461c6c1158a609293028c1ce8a5506320e4452c40a3ae26028c53e80a180ae016403b807900f6015405040a3813a015c02c807700f201ec02a97131ade20345408f71101a2a04011888b14a9027e04f80a30cd61a8463c87d491c7015c03d805900f2015403b90cd0141) (ReplayFast.packedGroup 6 0x1b6438f906518fd1c7e4ca91028db31af435f8c9f0db203cc0ba85e300620fba2f9c80d06861fbc5998053001a2ce45588ac90a622ec459a85f30ea62df44d08c07257e2c8c7898c7e8be72ccc5588c9518fd14c656f8049048e143a1a1cb330fde17cc56f804903de2c8c3058c2d0a621f3c6cf834319bd14c65588247075214c445e895b06d2041c65d8603166a13446314531936a14c22f9cb3315621f4c65187131b45028e40687ef152e07ac55883a916722c547309641159200343c3831b1666028c6f682310e3e0ed40a38deb239649345918f47020e277c2f98b349bdb2ac454b880d0fde2c5459c8e6115921e1c5998c7f8e262c1238fc80d167239845648ab107525904006831b03d6012463f853199b237b2051c80d1672028c65b80490e3e2cd21c9ca9715be0e4c02483050a622c8c30590dd19a537ce3e981409bdb32ec59a4de983d6383a6f1c1d31be537463b8831e9b27025c0498690933f06ac21283548dc31ae44cf86e090e722b44944143990e37745f887a510e504660f583a91d7e04640a14d8d96962a6c9bc8ab493f727ec4ff4d7f91f221026baca8d1536352454b4d718862333a1bec32306f931169a48c449ac303d409591ca8a4302340a3924c89fb131c28e85210b1613f492b46b18c320ee43584ca5994a14ba6aec90310611a366ae84c10d19357634690bb1ea9354607a83849a93091c2884d458d7a54ac0e44d35812e1ea4930461f80e6187a692c3191811348e04685de9a3b025c049966a9a371f5c2f04d05812e1f4491d951c9a070eec6164cf989820c7a67ace7b157d33a636194c4997319443bf84c32ab120a632f866510522cda652c8d3117d322654d8b3305662b8a63ec6bb0e912c1e5818713164d14468fd8de322b50d16405834486e703d41b980cc857b01bc28882bd17ad24ce35c8b0686af03ec1d9860d06ad117e22f893298f339743724c6f957a36745544c4f911a30748a280169883439c56a4c2381f206ba51dcac9239e2bca3ddc1810f750b1635e86bf01d90aee1908c6f002d073605d811682e728144fa878b13f104ce049817f02e600841628133063658dc0ec864509421f42099c2c502e600840bf81330c9242c431f87bb0a6a310495d87810fd904ce162817300420aec0bf809300663c8463b81330cbe07640e681d71a2658dc3e783031476308c4d98c35189e1eec2ed4c4f83fa03a40a284b90bb24c2a611c033005e308ca214a3b82e60084162817f012604cc0ec96370f9e00cc7908c771a26197c01782bb012a185430c80e9147642c42e981fd0946268427d8c0718471fcc12c8c2294770b140b980950c6a249c2f18c4100de4872099c09302fe0b147908c77006600bc15d81730042025431f864518ce192c49384a118421f441818133028a01440fe89a1189e18640f981db086254549fa87891475313e01981fd1342301c01785e1019e313c019802f2292510a0a2c02f26b62b4c0748ef715d22d0c3fb83890c3226d42f088b3019e5b12099c133028a3e2a63bcf6518ce4b22162c1731d22150436390b1252e0a3c9fb82c522a531be22b963698a734ec0fe4145829605142f041fd80a21f720b9c17f02e618fc3248033101e05fc0b9863f0c92548c019831f221607f4147815908320fdc22b81d5086200bc23390bf019a033c2ea80ef068a1f844d08c070fee313e18b8cd5102d05ce0fe831f03b2075c4248173216107f618f809503fa07640bf83f5296a377a0b9c17f07de442c29c949502e601d2620c02101264a5c14d90b10bc6454c29a92bb1c010aee0bf80931cd20aec94b95232162076462085e3189214d42a08075053606a48a94c499cd2277c6ef4c418982277c99f42bb82fe0aec260831f13be4f1488542bb9cd205fc620910b0f9e0c6ca7486e5058a0aea620c1d9012a4384a5186bd03f922d635e86bf116930de0c086429837222c3fb4bd5876654ac8e54a6b94d6470414781811a5d2ef61d18874972b1d743ad8830971f2cac9a9866100662cda5bfd5c70c012dd60f481e5177a20c2121c82504852dce8018b5088a71d9c2294a859a462cca433c86716052a0640d886e94fb102cb5d4a77958e16ec5644a69902220c2530c83d106111462288b3c94bb2b1c56491f31585205e5969063158d000e001881680ab01545ba4a5980aa4502005c00300aa002a085c00300aa042a135c00300aa09aa1d2c00300aa0e9252ac05500063292528c00300aa29da526c0550006390a524c05500063ce2522c00300aa2e3a520c00300aa3ca2244c00309111a1e02a868693d701544f5491180aa000c48840d58006015406a478d800601543c6496180aa25823bec00300aa1df251ec00300aa44ca0abc05502ad28e602a91188227015408940c980aa032251ac0031a3928c60018f6a84bf000c12f4a2d80aa000cae14a2980060154ab241e38006078a512c00300aa3b52510c0550006553a50ec055000635d250cc0550006346a222c0550006111250ac00300aa3dca355c0030d55284600180551a49057602a800302b9282602a92a293c7000c02a90f291af015446b49e180063f0a4e7c00322a101ae001805500d526f600189ce92f3015463e495d800640ca4acc0031f8d20fe02a8003107d24e60018055201d24b602a80032021241600180552059240600180551ec1)))) (q (q (q (ReplayFast.packedGroup 6 0x2cb4051880b16b2005457496a9163e145c35c87871266014c6a384a515fa0954b1184cb014a125c6d78f8112361e2460390ee8a2f202c0a893e1163e2cb40518b0f26b62d645a580ab2ba6333c82080a51252332421c8443088219fc4568945117e18b44359083230500564058b59087e005428b8aba802b202c0a88b2d01462c3c5ac86b127c200546678b4a8a2f0e441ae81510146202c5ac8ad3060a145c5a586b91a8e24cc11e8a2b0a22347459c88e7170218640aa8bd68a2f028cb1f41518a2e00540a88aa115a61ae42fa86970c160d148548c4e8d2f202c5ac8b73163d17d640581511542145c00a8ad3014a14142fa893d163d17d628b81510d72223430587610689054628b801515a6028c10f880b16b2184c0828cbd15d20e1c4998305094a17d4052850523f614445b289b5047a041c459961b183a1ef47ee8a1b04362c7c19e815117b917d60828b830c261ae44468015043e39c46508ed711f631cc2654517957617d4051c80b0d2e37ac0518f53076a2a84569895f163e145c2528a230a0a33f2511c0ab0d7237c228bc80b12be1a5c30780a31ea63b746f592cb16b2145c8018ffb01564e5c2cf850525b5257e40586970c1e028c7a98edd1bd64b2c5ac8d31098e5a8485d8ffb272e3b242cf895e81471a5c405860f15d23bdc1a280a3098e163c92b40a3acb62b4c1828abb10162d6434b8deb070e2c7c0298afd2c46028c2828d490b6a349c5a586a514451a5e34b80151bc635ec366880b26b62ba45698305163e2d645968a01111633526f1cd310d2d35ee34b8d311af60ed4569880b1ea62a845968b1f26b644e26bdc80b0d2e3d4c5508b2d134a2c7c9ad801522722b4a5b9d6232666003234bcd7b1ea62d2c596880b16b23b746f1861501562c7c34b8945128238bc6038daf257e12945b94de390164d6c6bd8f5315422cb43ec8ca325962b4c27e9139163d35ee5a5880b16b22ba46bd861b2cb63f5455d8ad3070e091c1828511167202ac0aa8c9f135d35ee40580e89a8b116479d4d1980963afa66fd30527e131fe35e8d3698cf1af424c86de8ef71dec9c44bcf8ece3cf25d9c7cf19bd0df61be880b1e8d29ae0cf8d5e8ae3167c2b8459581b20384534437d86fa00342ca8317006600bc63f8053004651f49ab4595806600bc1be800d14d62f3c2ca80332826014a535cc7f006600bc1be800d087229ac055935719b226cc8428dc3076a2694389958e94d700cc017837d001a16567ac836b1b850df632f8033005e588c535837d1a325aa42ca8133183a308463f804f03920e1c3eb83b518ce2eca2cad62302660d2492686450b2a40ba1bec033005e588c5358d1918fe308432f96a9009e0df41c387d7076a2ecc32c806f116e319c9bf84e9195306048174c67a6ae13f438693589767370c2068c7f179e00cc017958f19521ae46a28bb303d62a521bed6231a325aa4019802f14d630843ec8c6704260df2633c3210cbe35ec633863f0c8a548c2b085d50942442c06696b908620dec6e1870519a64fd44d04d7b86420d240c086c323953466019802f2c460c5c68c93570046370c0178c7f1af6368ea7289329af72f249ac4d19806600bc18b843f2c4629ac5e7813319b226ccaa093591cd23464358831b1a6e04d435e88c30df5346618b8dc3234a31fa535c1330cbe558c3cf90bf00e61db414795811a321d3453581810a7e370c8858cd3002e10c44d38be3117a0c5c6aa9063020e3cb26a2c0330cbe4d5c0298d67001a10c419087d11cd2337e35e81812add32a638c935898ff2ecc5574bcf96522ece3358661005e00cc0ce478580961acc3c28118822726444c78ca91712044a542c6492b7205e48898bcf176528fe15b8e9e93f7194c63549df8ca614640c4c6511d3e192495d8189147d26be263858f1929234621c91de8f0b216c42044e989d216b428f45318cca197c7a48b15152e3ee456f43eb881e48544d1419d901602920a7c19f17c5050618d835506a6551c69781590202067400e801f01d902960a0800d014a014a0a0c7d302822ce42988b31006e2c5455880a51592089c1ce840d11a21e1459a83eb0d5235ec4d3871912a222cc6d1814e91a314c45988ab117922b7a3c2c53116622ac4190870d17462cca0e1c615064234245f08e352186139c764812b0d2a024c22b8de2814b1f4c0a08b3900461e1201bc7d3028200bc59c85c5006e2b7c2988b311562396456481c311a100de0528df31672436c54b8e6115920ed401b8785956214c44688b30814b14c45988ab10f0a0292121ce2f1992090a3c2cab10a622cc43c288d18e1a2cca3c2cf530b8a3d1c5df87870f091b668ca89fb1d0917ce3059195141e196a298c0a3101600ba051c80d16722ac405185f30a6200545648933094a143c56f96a9020a2c544688b228a1f4694287866d0fe914c60518ab1101a2ce459989af0db232fc65e8ac9076e14c24d7c0a31562203459c86b12d5214c456446d98fde203459c80a30be62c8c64589b3186a26d46648f47177e334c542965b159117ce21880491c1a0edcb548321197a2c541bf8b23020e40d4494820307271afc35c8d44868720cc4de40a3901a2ce405183430d7200545648933135e0e4a1a1c0a3101a1fbc54b81eb15620ea459c8b3306862b242068053001a14c41908bb1166a359c21885f30d7e) (ReplayFast.packedGroup 6 0x2b425387870e5a205487f8abe830700bc33285b5123638bc44f89a70fba1f84158862d03221d4c31585530a461fdc3f98935037a1e24392858118fa35ba0b5c109005e17140c18453006e02acb11816b001a2de44d68c35191620ac2f5858715c22c941868e6b1532184c61383890f0e2b2a2f5d62316f20034055802f15b22c0c1868e6b1522184c61383890f0e2b0a2c3c02f0212114c01b816b135620944d08bfd134e38bc2e2962316f200340c184b1200a338c22685c90ba21f2c2dc83ff07a20f3c0c782d50a0b05a4237c86b117d114e0c1802f0cca52f41218ba9181638bc7ad4243a3f62b620c1c9b3186a05ac09e819c82d717143f080ab2c461e1ca35413d805e26cc61a81fd0e421f843ee82b1115a16d4332862b0c5a154c0c8816b206204f4006416b93e2296209ec5c5005e26cc61a86650c4e1f841fb89b9104a26d47178ba9081a379c56181411521042601785c502d602ac0ce8665206204f40b5802f0b8a02ac0ce86650b6a13fc0068109134e26844d58c07113e20943f987f7126a52f4315862d292e16040de86a7117e21dc43580bd02ce01740c6811f8ec21a7a084c13d023e05ac01785c50156067433287db0fc20fdc084861b0306090c2f78141877205020c1c02f0fee1034b2d8e80821317140b580ab033a00bc3f083f7027a07f408f8665021213a467a87f728ea0c6c2188bc307de0a3c0808700827b047c0b5802f0b8a02ac0ce866508a604f467a846f09d23c7c3f987f728860c6c3c4843120061d9c35d8183172e144c14a830089d326d44d989b91c5e20945f484bf8d3a07ac005446f8b8a00bc055819d0cca11bc4dc82431b5911be78f8d812885114e01785c50156067433287db0c36596c2f7824308a5047e0b5802f0b8a02ac0ce8665023e1b346f58387097e32fc237845388a6510a237c6650b6a26d44d988bd186a22b43ee87e10c5618b415885530322599c332840d087e27545528acd174e25242378834897f047c6f583870fb600bc2e2816b0156067433283bb09d22a3425f8de706362504603839689d3047c6f583bb02d60e1c01785c50156067433284e920620032274c6cd0cca16d418d8397136630d445687dd0fc218ac31691eb0562154c0c889cd1512296441a8d7508df14ac00143979976510a08fc16b0b8a02ac0ce802f0fb613a408f8ae10b0e1994282882c823f05ac274802f0b8a02ac0ce86650b6a1f6c08f8ab515c62a6c1cb8acd1b1a17aa1cbc397044e303a08fc16b09d200bc2e280ab033a19942da86a7023e11bc13985eb801a14168fd91fd1366014461a8e29012111be0b584e9146600bc2e280ab033a19943ed8a8d097e07ac6f38e0f12860fdc61a809103f9047e0b5802f0b8a02ac0ce811f08dd13a601785c50156067433285b50fb632fc22885870bd61a9c27487970f2a141401489d920c62752282c6a70cca17ac2da85050fee3a0420687e1134e21dc182969a8a0b19942da89b5136621dc61a88ad06061f743f08dbf0c5a0ac41fb815b03220fbc6c7883308d606c445f44e98cca38643f983f7136a26cc43b88ad060618b40ad83ef1b1e261c23542039ca63bfa0b5c02f0fb617140b586b90f0e08441be85ef0bd616cc10196231b2224a40ce87f31d9a2fca0b5c5c5029213fc1be86e9005e1f6c2e287d30f0e17bc2c385eb0b66588c0ce878d17e638f42688c9b1d0601440fe8ccb1a6605ac4d380d9220229fa237c66515162afc62f8de6827b00bc2e281091446067408fc32d19a611bcb414109865a00bc6698e612d0626841af8a94820b1d9c5e793b51ef5029608483fb07fa2412051c1a303e500562828aa10146005409e84e91016197c5bd935a814704f427480a3023e4f8200ac4e90a0a2a8430d880b16b2028c09e878715a61ba458f801516860414596836b15fa588c34b80a4820b1414550880b16b2028c09e878715a613a400a8be1020a5bf46938ae88d2f13fc3c6824321de24d433e8cd11bb21df2282c80b014604f43c38ad3163e1a5c052850512791e364948cc9181626d46d785cb09561e32121c9b5048626e24aac9b3115a26d471785cb031e18b2499c679126a22fa3dfc5b51b5e246c6038cc5113e19e449a806d0c5a02dc06444e995760054b488b42868b3bac14781810e9a2f8c29f8016827b2d2c00a935c814700545a1935f014600545a1880b1576013c38c8b0f0c2a26941a28edd0f7e4d6c09e907712a904f6051804f002a2d0c55d8719161e18541a2880b16b22a842748edd134a0e1c3df83b515a650049ad8c7515fa04f406785e1094a036c5968a010bea1b5c34e8941129613d4603882b16a2485c3f992150eae239e5088830827b2cb44738c7515fa0c84500813d020e1a744a2894111663324603833d004a322c49a87cb086231442f68e09070a042c2688257090e3a0c6c248e790c6251434e476198e219fe41e95548beb1a946104151993a02320a2cce71f0d03a6030891881475aa455d80151686028c596870d1696047cb4840a3802a2aec5a180a30e1a2d2a051cf8b0772202c5ac8ae9002a0e1c0298afd15763bdc569830501462ce42f3935b26fe05145b28a2b020e0c7c07786fa814735248ef85111696329cb7e401581462c3c00a963d1695005600a8edd10160544074935b16b21ae4610800d0a2f385c78e401582a2)) (q (ReplayFast.packedGroup 6 0x2ac44c3d71313ad26160ce8b3712bf1c5c55849499a7e2b2249fcb4d00662cca49ec6b71029245e2758606874f269c4d088bd180e1fdca6343238d72495c30b86151e26131c67f8c950ea613fc3bc8a83193e1d9c19182310412081c1058ced074e22d42f18031221922d67d8851507e5171e32f8f47252e171a1d3c0532752515c1d3432386461ae464a8c9f24ae185c30a84c71f4e08ac07e85e3006238e2191c6b9098e5c4c18c83231f4d0e9e57d8aff15822bf457c8af1151e27741d3482f8bb6177c26180f300e91fa6099882f063e06041fa9125052a005a284c6490fd20c7c28441b5932222b461a87dd130a06d2427cad9105a2b9c38d8aa68cd333e4334482d905a22d4b4f482d905a22d442788f52b9101de616860b01fe17841a7807691eb013c4d28615098e13f428e83bb09c64cd4461892291e70eec4d248b5905a2034574803715b6008c1dd8c2d062e20344168abf15d22fe454647e98c922a143f4882e905b213c30c882d0fb1213e56d8037101a2ba2416c80d15d2213c45a8ae1105a2e6a45ac3b9006618640aa8aa7193e1e5456c8053001a368c3898ae28027334c6498012909f2034574803715b62a9c56f89d91f16202c1c383b915d62afc5ae9667134e26844598c07113e004c427822715c1213e10e821b101a2ba44ec8cb715ca510c35c8fdd17ae1d4c0c584e9881a43d470c879109d1004e2068e2b00260d043e583090c5a18ac70c818f0b0213a2416c7db006e2b6c30a8aa702722b843ec83870772285c20682271c560c0c15a870d174611423cac617135d1a262648688880b27f456884050fc6269c4d0887717fa17042e183d12a4e058c13e8a508f0f30acafa477390d6114a3afc24b08760d8a378cac5064a2c4a01cc77316921bc43af87d5131e301c6148b33132230d42e28f1d0cbe4d5c01c8c43169500e63bc803921aa184435f86bd16fd00e66de803918ce295cae38606807318f432287eb034200e46e646998b4a1a64343847e8ee71ac458c8037101a2d2a378c75f0862525ca0483250de22d2c3b98b490d6200dc58c47738ebe525ca048431064a1bc45a5846d164d1bc61d98ea900e20c64406841d169230241aa83531632033c01c86f11a411d7e3c3877316322d2c01b875e8f0f0bcc4068b488ee71ac43afcab507562d22209c30521d908d635f87cf132a08d445a861e8397178c06781ca874f34a41d389911332268c77a8c351ab2209420987930f22245c0f1472d81ee0b145eb46f58a4a18aa34bc999104a263c6038f24847f263c5c48c071322168411f803e8c37182483045879e3a186c2c3819c8c37510c30d96a90155186e3f9840d0c361e2c6f48a9a8c371034b098e0e8c2700bc66989a711661f6c668832d00a60034722840d033a161c3fb84311c8a12dc18183211a9a270a2c3c02f0fe6103401b81730b0e03942f5c1e91c1d0396499884f19a626ac41289a711661034274800906120cec6f380e48b0f2e443c88b4689d3334c4d0889f0fee110c49a840d1266210443589e10c5a114c27444b786b6177c25b85e089d34624265c30b02cd12fe00b86950c0249ac4fb85df0bc228346c744b78ad6196c0d08bb4868b0c8409990bf0f3e1bd46848baf068a4a5a0f0c1e10886359a01ad56d00690e2636286c301da24fa132c0af06c9080e871800b1251060e97183c6827b3fd462588f5205504263af8d60806f202c01b802f0306067408483b504060cb433284e90fee1fcc49a86790f1209944a1869d200a11c442087e110a204f2132c6650b6a30d44568d690fba07f431586a51cf1080e1da8f590b6a080c4d98d910d4a35a2101c32d0cca40c400687f7126a19e4218826507ee1f844d5813d104a2134802883c827b16d44d389a1135638bc44f88250b9618b46f390830162038a084c02f0306067433290310b6a00dc101813d02121994818800d13aa05ac4d989b9104a12fa0b5c3210fe632ec921413d840600bc0c1819d0cca00dc0b589d515962b3425b90431b7e1dcc419802f0cca0e2409e8795126512de4d389ab1c5e20945d48de715863d4c545416b805e060c0ce8665206205aa101c037005e060c0ce86652062080c09e87f70cf210c40b582030dd200dc0178183033a1994818800d064216d456584b71bce250c4a08c351afa278a25bc6650b6a0d745458a171f460dfc56381070f1a40d209ec02f0cca26cc4dc813d186a20947a98cd31d790e2601786650fe638644dc813d081a20947a98ebc840700bc0c1819d0cca16d435c82030f123bf2101c6b9006e00bc2e28f812c36134412a8fa5092e362426582bd190e3d4c11a8fdd0ea6080a0c1c5c51f2d05ae33285b50213334c20689a11c32301c44f89350cf218ac3168581117e21ac2298d76806f17140848f97006d041605586b92c460412084c02f021226cc61a87dd0cca16d4456862b0aa61f84158862d032226e4412816b0d9a060c016848b00c223cc25b85071c41060e0848e7d1369042601786650b6a05ac0c181090b9212948019442821304240b58183005e19942da85c50d721fcc3c48f810dfe1344060820707121d4c6e34389805e199449a87f30fee16d43ee8ccb1ca6269c4d08581113e18b40de88bf10d60e2478885cb08a702c40c7816687131e24374802f0cca16d42e289d915b22b7473285c913c6) (ReplayFast.packedGroup 6 0x183c4b88ca329d63862081c03702062a4c0f58e0f0d3a10344a08ac5180e008c7628b1881130f0c1909623101a005401b802f09762efc58d8aad13ca00f40728ac5076a008c58c89711d8a441470c89b5162e0fdc66491bf011251240a391cb287a3f5492640e599a610341ce89a11c32301c44f879101ca18b431580131266057c295821d10291976a448b188c371b1c39e817507e5174633b893286830794221847e805700a401583408b7f003457d4505918609a220bc02f16ad0fae295852514d10dce3ea898f180e089c63743699d3e20ba16cc31f13bd0aa61fb92bb090a15340f4883084d3178c03d84c90dba555a11fc8330e8106763649228829b25e418585be807b00f459d40498d72308201ec65d007a012411f8af30642067459b8ab12e26299202ec32118422e8c36286c31bbe04ac9778384807b197401e8ac90a0a263c603899918ca08fc5798c8b0fee2c8c32f805d15be03dc54b8a23033a02ec58a40f7824a0c847db860709e24c247d183851c1205341b9817b202d02ee09c8e05020e29ba02ec19d0cba00f45648505131e301c3fb865f19162c8c5c48d55020e01745118a6e80bb19740ce8b37007a2b24282898f1712490411e899b10560e844c88c6d060a0a9c6aa8c0704ce322c59187f50f12315c53e920d047e2bcc4f681391202002405d893911962c54352860d19bd00f60ce8b37007a2a5c1d68c1f007a2a5c0f5819d166e0eb432e89ed180e0174220826916721f544c88999133630d4412882b07d603dc34e4269980e0174218823f15e631341968a3b007a0c6c154826911810aa6558819d166e261caa342699446040202ec65d241a00f454b823f0fee1fd462b826900ba2ce2134c1eb033a2cdc1d6865d13da1f5469e8c151332266c20788251056120c16880f79442484c3ee405d83d6067459b83ad065a1f6c3ea899913363194412882b090611fc1688a490552228446a890f082e01740cb86a319f6169a01ec23f15e60cb432e819d166e04e401e8adf009203dc20e82690802257c5984269833a2cdc1ca865d162a2d8c4c7899b180e2e24415920d19aa1fd462b82691a420b64426826501c6065cb5d42658166099216cc857107a3e3416c836884d31f2c13442c59a423944134c5b9120103de4a48b38807b067459b803d16720ecc11f8af313863aa42a686cd15620eac32e89ed08da457c3ea8697164626444c7899913360c9461a8c07104a20ac2189043200a32445208a58807b0ecc11f8af313863aa4039831b083a1e0c07b8355245e00f43bd423f833a2cdc4d7819d166e09a456489851672197421c83c30fde27b411f8b150faa26444c7899913361a5c60588ab180e2e24412882b1c923c7464587891e8e186c4eb8a970a622b7c18c83b3180217440f48a0d00e201cc2a68a5b08f211f41fb83fb06aa20c41628a1124f22cd223cc439139e11e44358833053e429a506c3b3063200446cd8d728ba311fc24186a307ee0fec1fe8a4906aa20c406785550ba1275e3c4843903d6120c35182f50b3e1de43e2461b833a2cdc32e87d5131e301c78e8e49133620ac34b84391662186c0f58d9909060fec1688a4911421c5c17e461b8cba1fbc0ce8b370faa263c6038f1d1e8e197c21c8c8b1c922e2434b899104d22b244c28b39152e14c456f8319024a30041d9861b16661a6612a8a03187203b230dc3b30fde3d1c60081250f121ba466c88f103922cd41078e408a63315c186803f0012240211fc9851672067459b865d08721fbc2e287d5131e26644cd8697180e20944158e491e3a322c62b8f470c362cc434c8531047e2ac234cc7ef033a2cdc4c78c071e3a3d1c32f8e49133620ac4cc8825087227b40f584830d460b4445f86990e12405230dc269159227b4267861b26622c1454b81eb1b6e120c34c82d1117d26160ce8b37141a2e3232ec9850cba2ce4506819d166e275c56487d5132230d46218d3715e526164c28b310d722cee599819d16f62cda36dc8c30db6524a03cc4cf099201e2372c6bf0d722f5232ec809167503de20e831b06b203dc1628c3b0cba1b925aec31b076611646cd8c8d1abe0dfa4ebcb3b16ba275a5dac7ed07ee305a39cc6bd0e712e6e6c9960e8fcf1f9c5cd4baf8fda2e6e65a828f1d3d2e5e185881896bb06745ae4b838c2e20ba270cd7f09c113ce2798e8a96ff298c96e8295078d0626329818896f71c445584a2394462ac25b9c19f00392d7659b8a0d1c6d299638b8b30905f29944174b5981de02341e04a858766313408088c094d70c847378a5194d60fd22dfc5bf1195099e182844e80b30a541478267002e14cc92980589447067459b871b0e221c5c5828b3306462cc250bcc3d1a4528360ce89af166d276621e88be914f29ac1f6426987f20c1c1e1819d166e0e844ec8b3b1c1a06cc7248f1d18ae09a423f847d036e29244268505132231b4455833b107e375c0f481eb211514160ce8847166d09a61fc830711c2237c45988ab06760f3c6eb82d5037e02c40c7850483670fe418383a1136a26cc4dd88b3115620ac6a0833b079e375c23f82a708fa09a40c982cb0366229a4ecc19d166e0e843ea8991210a275e4048b38939b228417e4949833a2cdc4a489a718ba1f544d7c3ab156125260ce8b37135e25224e1c985166126be0ce8b3718862bcc18d89851662))) (q (q (ReplayFast.packedGroup 6 0x2242a18d010ac2178a044c80b10fd00c685f80310026057c68486c707c6022423381c30ea2127429e92c903aa1a52044c80d02be34241f186c70062004c00a80890ea21d3c3c481c30ea611740178cc30989022600a815f1a120f8c3638089006200f42188013105a126429e81d5005e03fc2f080cf0a4600f48318ac714ee19cc6dc8ec681ff004c0178015078618641be87b50fee0e9c4dc87dd104a1d4c3a58cf50f122f2ca8180fe83ab117422d804082bf2034405801310fe0c7c0448031086200540af81d50c16119c25f41d5805e0df41d38cd319e9057e18f801301de0474066861f03aa057c53d421d83ce04d430c8d1f0239079e30589ee81130c6c6848013217e34dc6c08e03019a075404481c303ce0a3c1ec870083cf34bc3a692892381070e3d991aa81131d1c69791c10ac2157c2f14031802600cc099846b00620ba469791c10a72498a018d0bf026600cc218801310fe11ac8d580310c7e190c2a08bc7023a1b0409980130d2223cc36c4031806600bc85f8509002a004c94b9581178e085436083f700621f847a189a10c6a301c3fb837d0c162f742ff95c711e6295a009c3210112004c0e18d091a560d120e1c01301120c8440681c3076a0edc0f3835b043a442c94b959e843b004c406832101121f4410e823503860edc1da81e706b633941a483850426060424d8d1a83cf070c1da8013101a005411a821d076e0c8404487d1006600bc2188455056a3ec467281e6856b203400a8033005e31dc0f3c37d03cd08d610e81c300260c8404487d10d721a3411a86bd0d7e0604b1b8d93176508d60098033101a005404483210fa21ae410e81c3076a1a3435e86bf030200bc099843108aa0dc49fa8017019a268489285d901e6327c3f086e707ee08d210ec1c325960edc1da8013101a0c8404487d10c2a196403788b7043a1afc35c892303020d6c27e845518ed087615a8013101a005401981c301120ed41db86150cb201bc10e8a0b06421f442ef81fd135225ac10b821326fe07d4028829d0d4a00bc09983c307ea21241c283ed06920fdc15f92452a3201043c482c91c3219c433788bf112609fc3998b47255a2cfa15ac013101a005401981c30112185410e81fd1342301c965802f0862546c1b88f3f0c020df43fb421d83860ed41db80890c2a004c32c806f116e4b2c19081330302442c22a83710082033489285d908f5070e04489a5011230b4044801306421f440e186bf0d721af40e487d9287a08742e987ba843b004c19080890fa21afc35e8181101a178c323864b252e5ae464f86e729de08d20e1c013101a00541be83210fa200cc0178cf70d8a1b0c0c081c30862079e84b81fc83870c84a429636831b58dc6af806f033e292a0afc1ad085d004e40580128293083c5288ece8027004c03b411d8c3239fa07fc6650b7643bc4dc889b0c5618b441289b510c60114834869d0d3606347b1854f01cb21a44184077901a0052021c3211a1242fc095401380ee00bc009803d01120d7402182b50cca00bc02892091366250c3f996210c7600bc6be89a11356301c4128ec31bce2a6a021c07700261f6c04483211a12052461086c9023a33cc02184c311fa15947aa868f09f203941f683ef052a516c16b40e588ae11540e14043823a02240a487db18421b241908d090026057c02185190bb612dc07f85670ac2115c22a868f09f2070a021c7db0292057c08e8cf30112308436483211a12004c30586190d1e13e402185e31f620d6c5f183f308ae005c3a3874301c9010e04486190c160c8468485670ac2010c3eb83212395010e1a4804317c6070e3cf816b8b3a005a08ec0890fb6308436483211a1200bc009803d02d60df408e8a27038618640f385e30cb606840d680cd07de041c21881470fed079e1909632838702243eb8a2682bf02244d28615076e4b2c1c5411d811205243ed815f0642342403b84cd134a1854b5492cb096e115c22a879f002e16b428f87c524aa0474180416b81120c8468480130fb6070c7aa85f282bf01dc04483211a121f6c3a9876b1dd61f744d08c0702be070c87885f282bf0c84684802f06fa51d43fb87d102ea10c439e83f4829301dc009963481cb16ac2ce407797621f6c009808900ee131c4d28615259613f47fd85af0be501de04496a9002603943058077194627fc0838149136a26cc4318c3519a62a945458d1915850526651802f007a199404496a90026184c0b540e5805e00f433280892d52004c19080e5076a46fc8e581070a420d241aa841b2382327c26485e30ace051c3f987f70f1210c43e28c4505be58da0a3c9b5137233244128e3d17950396009802f007a199404496a91c8a0394962858681cb2b340b58bed14b9004e02480128057269c4d58cc9104a01b45e5401386422e8c01e802f028e3d643ed87dd135620944d089a711660224b5485c5078605241be889f180e391475e840d0056004c0af8ab3164a2cfc2dd80e482bf089c1108ab71512079c274414981125aa4190860b096e0224616845708aa0dbc2798040828f13d4028410389a2146a044c80d002a202c0178089006e2ab44f29623007a38fc0818ac5073a334c4d08c07113e004c10d94c1196e2c5a081c80d002a02241908023197658d2044c80b101a588c044802f002a00dc01e8e3f005e00dc58d81030292) (ReplayFast.packedGroup 6 0x1c84009882d078600bc71f91fd19a226d44d98cc9186a22b43f08cd307ee103c2088ac5063601145df8f09162618b431581ef02b6154c54983ef1b1e20c41dc846b10d2240c1aa81b101da059c24381110a5e15f42fb4045901a005401b802b2c46004c416802f1c7e33444d98c3519a62b143f083f71b0200acb118141012101063e880318f9e186a015d0bf00620104015817b0f3d00c602080311a121b1c1f480450e9e1264023911b2119011e0208d0907d21b1c022874f093214dc29190bf03460c6c0ad8641007a011c01587890cb6201c0178f470c5e46643f940459dd600ac02081710f3d010601587bd006200ac0e18d09217e010404480ff0bc2178c0228619023903fe25e80ff00e9047630a81a3002a011c1be80130d8e3b44684802b0f1200c42e9865b0a6e37442cc84fb0f5a00bc09f811c811342fc018802b0386068c01e80411a120c6c18186c7090e011c00980cf243a1864044801506fa05540d3828f0e8a01d42a684bd1ba22e743ce84d10f1200bc41685bb002a1f4c3f989b51366385470c8cc910ee22b415893870bee18b43568c9b0222064453441a78d8e0fc43a78bdf0932176a0d1c1d5172505560238d0906362b1c01886190112005400990631059022643080458fd63a7c14783f0808300c401581c30d8e42fc0238013008206ac07c81a30fd23b440444041806200ac0e1804109321d1488d85e2808300ac3ce8047002600c401581c30d8e011430c8ed1217e1d3c0ea8d0907ba50e43c4802f0d1e3d1c02081af027f077464240418ba6069c6e881db0b320102022d0bf006200ac0e186c70e9e075403780470bbe3a7c0d380450113022408ec68f03b61e7a044c42b0f650116684831b007a011c0158013020e1e743c4802f008a17ba023c02b0062004c85f8047011204740ba81c2823b182c50780710d8e12e42608499092e26fca1c86030bfe055477781230b361a52044c047217e00ac018808900ea079c08e813f03870c7c6fc8bc6827f42fc023808900ea342436384bd0a6e0c6c6e88b9d09c613c467b411d8186342436385372965022602390bf0c1600c414780890bb63a140e180ff8f9e0c7c24c93f6811300c430580470112107c147807301fe442c18f8b930cb503fe018860b008e022420f828f00e642fc1ef80ff0cb5022614783ed07e21f3c18f93f71726127409f40478c1600ac018873b10fa0fc4775806f2236011a015c03100263cec044828f052a00ac3e7831f023a182c0a381c700ea283c25c84c1092e180c2ff81d718aa33da0e3c56f125d051e3a48b6d0a6e283c03a411d811200ac1f4831f0f9e00c479d81d5052a0a3c009811d0e922db429b853d00ea010450786191da2202c34781db034e068c2f1411d811200ac1f483dd063e1f3c0188f3b03aa0a540098147008207b424b811d100e1f9c3ba868f0bc6071c0d18ed103b50476015831f03da125c0448295028e01041f487cf00623cec0ea8013023a178c2ed86191da2028c11a411d80560c7c0f6849701120a540a3804107d21f3c0188f3b03aa0a3c009856f023a01d430c81a705d107b60448295028e010439f875300560fa41ee831f0f9e00c479d81d5051e004c3b884b9097a01d415a801503da069c1be82bf05d33b4411ac23503b50afe416821f1d82075c40291f9005d07b615f81ed18450afe76882bf0bbe202c0d1868f03b50afe2eb837d035e077478c42b58fb601da0e3c61910c1051e0a3875300560c7c044828f0062004c41681c7092e165c2f188051d3e00bc00a821d86fa47e20e3c0890e7e00c479d81d5038d051e40680890e7e00ac18d80311e7607540098015019e1d4c01e882d038e051c40b41c790161f04347859c828f13442cb8805005e486476d411d8bb6289c2b785610e9100ae0188f3b01120a3c68487d119760ad41f7802b028e348c2ed882f23c633cc0188f3b0fa21b04009802b1a120474044828f028e20bc36c84f90bbe50f40798cbb0bb6478c2b282b50e8e075414a88070d1e07cc2ce81db0081051e40680311e76342415a8147038e03320a3c60b002a0df40188f3b0112075401e80131a1200ac08e8107026a075c402802f002620b40a38cd0805700c415a83ef07ee3cec684808903aa00f414a828f035a3a7c03a8015043a010415f80cd03ce041c90187cd06fa2014017802b0fc10afe0448031051e3a7c15a8d09038d08760188f3b01120a3c74f82b507de06b403a8d090026025410e81c79c06071a10ec21d01990ad604480311e761f4436087471a12075414a828f02ea030c0bd8075002e079c15f856b0ace178430a82b4857f00c479d87d10d8234240618089051e05d403a81e7052a05ec00b874703aa177c2f186150aca0ad627c859d046b202c34741d5852a0a3c0999563252e005c2c99125186e0fa4684408980623cec04480ff0f9e376c18f40ff9a1206041fa408980623cec04480ff0387342406183f481ff03fc04480310f9e0c6c18f87510932176c30c921d1f6224c207fc0890062446c0af80ff0eea196a07fcf3b196a1d2c8e092bb0f9e1b1c06181c6811303fc044815f8ade15843a64089806203fc88d808881ff177c2f186151cea5a52044c0751d6600c403a87cf0d763ba432d85df0bc61854b4a4031802600c41f383e51a1242fc0c080c302ea07440e18eeb0e9a)) (q (ReplayFast.packedGroup 6 0xe1c08392dd0cbe2d540d681d52a5604940a5905b038d0756006865f2e122d520e3cb2d213a2c7a0d7c19108b20c840d781c703aa58dc17583f483ab00cc6af806f033e3a8453141c788b20c841c287a91ad506be0c88459064200cc0d781c387da2dcc1fa41af83220bac0d5c7a9002d069e18583ea832311640198095012606440eb81cf14d64b7415d8077042e3ffa0c8c45906420e140c892dd1a26074c72f4191801a11645aa81911bbe38244cb41a38e222d2a0c8c7a30642008422c8fcb070901663a580590e9103ae07580cc828300348c88b54826f20844bf4133801a27f457d8b4f02ca05841f54105801a17841aa835909360834ae3812b077d03fe20c82871a5d02ae0068dfa8143003454f8ad120a62d52044cc21064200dc066818102f6005c22a838504ae1a548ba8600806f0c84109951b070900be38a8b1080573cc420b4023883a100200ac4391f29004e50a862e801b202c0448013001a008c01783b9101a3f5400a80a1006e02ac58c8b01188600f44d38cc921c600ac58940a1814200ba048c033007900be405880d002a008c099802b06fa03fc009800d005e0244a2f81051b1a0c644dd882b28ca05044f384d7152240745554133832204dc011880d11ea04ca09bc1a3026e00f20d1c0ff0046004c0068033015620340178615002a26940288387076a20b45bc81a7061a48f46134137826e06460c88615194506461da880d032104de3138023101a202c0d14133802a04cc01b966281ff004c0068023026e02ac01e80ff101a005401b8a9307fe07ac4058e0f0cca00ba0c8c0151bd600dc009800d188626ac4128a9303d60df434e4137826e1854651802301fe064440681a7802a202c048c37d0121064609b861501fe004c0068191105a28cc186880d101600540178b79203e309a0d1c01316f200bc00a800d105a0c34519803d0cca363478f8c3f1d75064609b8d5b004658d209bc80d004600ac405801506fa008c07f9413012300bc0098b7914660242082c02f0026008c1c383b500562de41be8091a3da024207fd23707723f5408288070046005401b80ff16310416009800d005e04dcb2d86b1020a00f4332880d2062005209bc0232c6a32fc009800d005e203400a837d204e3c7a09ac6b9063a5c4a099c015006e004c00694471d7104763e783888113004c7c8402b802600344068015006e022458c8ab5185a202c1c3802f28120474416830d150e14ec735802a823b00dc58c860b0026003486d8ca3159a3f949b54089901a005407f8013001a202c6168053076a022207fc03718610226044882c8123004c006882d061a445c7c38fef04d902261ae8013001a02240488a32811302240174091826e014a044c013001a0c343058449184e30d440680150026310c0064077841229ca015ca9b246e2b32009c7d3012201dc0d189b5136622f46648c35026a069c08e8cd3005601443a98013105a10fc07f8089159a33d43ca8aa52556547c5d3411d8026068c4da88bd199204d40d3802b00a2022435888f5002600ac09a8051105a068c4da88bd1992069c358831b01fe064443381330026068c4da8089117a332409a81a70056014435880ff007a04746448b26823b004c35880ff105a3324389811c834f00dc009882d087e1fbc07f80892c462c645df84bb0b7a2b14a24802b011225c4b1180ff0026596c51b41359986068a099c1330fa239a409a86bd0df5068e044801301fe00ac1be9442832303f446187b882832c1c55740ff811200ac009882d01fe20344058015005e01440a09621032105060a0860b005603fc406801500a2202c0178089002620b40d1845119ee32fc8fe803d1fee197c8fc41a38056202c017808903461c34a5741a3901a005401580ff00a2004c405802f105a064621f9514828303fc4068015006e02249ba40ff828237ac1c380ff2c4600f4044802b002620b44068015006e279458d8b19155a202c017897119d638fc7628d490eba38644d987cb061e0c4420888ad07d618aa0a0c077006e03fc5568b01011200dc3898b1881ff03fc01086bd098205043588fa68283182c07f84c10bc2283c35e8d37243903fe73480ff063e182c0158141287a177c0c8806f035a396a0c8c141287a079c03a94ff0282571c0098d02828303fc18f860b0112004c5ee8603019a165c07788f509ed03fe30580891cd2030ca2d80071e89022607f875302821ae404481719ef613045e341559a3a09620a0c0ff0056014403b413f843e44fa07fc0ff0112008c6d140ff8026202c044802b027e00f4099937f02820554616869119520224405813f007a04cc0aa8c2d101a00541be8f8b183a008c36186ff047a03fc3ee4155802620b4405802f101a00540aa898b043905560098023077602243eb81330056202c9bf8141002e3074406831f0302085481785190fa233cc786918b23c5050604b8d050f9e1b0c0c09338827f203400a87dd1342301c009882d101647ec0174023901a008c00a411d951213b455740ff934e22f400987b5105a00bc1d3915b060a3a02044c089006e01da044c077155a02240118ac4811300ac58d8013105a0cb40448755298217a2044c013105a1f4c58b80890123202c20b4089887e143a023c7530a46332a022c6c1052a274c2b187b08057202c4068015006e00ac4f29623007a) (ReplayFast.packedGroup 6 0x17c48398cd102fb24d4064414b8c5618c40df91c48063052c01880c7801a031a0a7c4110bd5044e7a685bb0172417443c889b0c59031638496de808b00340624035801a2ae454f83a9008900c6018879d022606744e98035176e0f1c97a92dd04b2270201ac79d006206140a786c1006903960728166829f00c408989d30f3a06143608033138a1bf42728cef24aa0c7c2ae818c806b00d437e4113806206143ce86c10e9600cc6098a5b00e649547414041801a2d5457d81911312310a018c0330eda00c402085631826296c5e841038b763f9a054c00d2ae5011e2ef85e30c1243c2022c00d16aa2bec9768a9e808300340a580c680633bac3a9814b0f3a00cc0208031176e040c023814f0d820112023c0411012052c8c84031801a01043b58eeb0ea620240a58033007a011c3e786c90d8e1b0439e803102ea0fd48e0843108b233bc440814f0ae61f545008b2d15d22d2c1788112808f01043a988090296011c0548e1f029f34e45b18ae10e122b8a054c04700821d4c0a5879d006600f4390832125ba11646a2817d0cbe02a40c587dd134e332462e87d5070e0dfc0838f4d029d062e404814b0281053e592870919b502a622c83211aca0b5a023c0410ea620240a5879d006600f45f586fd09a2011c677929d100a074c0eb865f01520c84646837f07ee0e1c4d19190815302a476c8b2d15ba48248ed40a9925221ec61a89990fba118a023c79d0dfa01043a988090296165c4e292dd008e2e2c58740478fba269c62e8b63109d01060068eeb0ed61d4c404814b0f3a2d545a087dd134e26b44598cc91056010402386a50d4e2d24054800d0f3a2e3c7658b2a815300340a58b410f3a2024775876b16aa00cc3a987dd134e22cc4d6882b0082011c3538b490d4a2edc022c045111a005a020c00d031600cc01e85bb1656040c0a780a906363c2402040a9801a2b9c2e085c30b6a1f2c4fe94df0151053e0068ae70b82170c2da87cb13fa0fdc8e080a995a222045e480a9146a088411481eb13c2384a023c00d10122d54019803d0ea61f744d0889f0ed63bac3ce8fe70606011c0818ae7060a2b448e0814f052e1cf4725414f87e6056c318852317a600c43a84103a5ba2dfc0a783c6808f00344048b550ea600cc7f38303007a1f744d588251342227c4d38cc907863bac0c5876b0f3a1c845958b8f032218b40ad80bd008e116464683f523821cf40818b490d3617b42a784db1a15040e0068ad1171e2cac5aa8033007a040c37e4047801a20245aa875300663f9c01e8b8f0f3a011c1818eeb0ed62b9c1828ad1238200c472541c3801a4f220d7c5230c5d011e5e98047033906b620681a396e23b7c707414b8d761e743b38749029600cc0d1855d0b12319c2a141a38f8a0b7c8f04191801a00cc01e8b2b0b762e3c315414b8ece2dba0a4c4b9094502fe0988459064200cc0a48093017e0e14b6c82e704ae0fb41fa8d87033e007a05fc149012e04c422c803314d60b9c1758def25ba0e1c32f814b024a02fc6299708817f003409881490066025c22c8a6b02960bac96e81250cbe2d54b6680bf153d052e0a48033012e116453582eb03450526190803308b206440a594b50291052eb1b814b114d06461908459070a00cc0c881ad041e070c1fa81d30f7a4b720d6c00d0262064488e8753064211641bf8387070a00cc01e87ef2c6e096c773815b0f460fb496e87c31b9e0fdc32f8d13078e1a441d9834d2382013c94485a917de0db43168937113638bc4d587df03e106461908459070a1f44109825b0d861bdc6ef92dd253a16340c6d2870f8904c6098832108b20e140c88ecf14c60b9c1908459031a0e120c8c32108b204c41c28191041e0b9c1f0963683230c8422c83f5033e04c41c28033193e06440d6818d078e0084704820703861b9c04a86070c02143427b41ad8262067c64f832108b20dfc1c280972db20bbc17081af0f8a1b9c2b281ad0b62142c30141af86961c7a0d6c5650a2616c20c8c32108b20e140c8818d03570bbc0d1cd9325b906461908459070a1afc3d0418d84b61e8c7c092dd0b2e344c94e413188b20c84019813114a20fb2098c13108b20c84019814b05d64b746c9812b0d7a30820a5d637053601bc6af413188b20c840198149052204c20a4d347038504c60a5813125ba052409681aa8293052c09892dd064200cc22c81491bde0e1c0fa8107031a1f544c88c350fc20fdc64687a9039e005a0c6c00d006600f44fe8b4f16562e3c2dd8f4d1252332445692090c5a18ac3ae872911963a9c05e83ea82630034190803308b205246f78387020e00f432f81d7078e04c41d9818d16562b4466989a719923d320c6c033007a1f544c78cc51e9a34fc563414b801a11641908033007a2d540c881af25ba052c0e18291041e0f1c1c28def165a04c408383b31c7a36ec4e8414b829606340068b5506422aec22c838504ae068a0c6c32108b2052c0d792dd0322005c2cb8f8105ad052e22c8321006606340068107035e4b7432f819116aa11641908033012e29ac17382871bde0e1c0d68e5b28b6357c03881a10a8e071c596924d213a052c82d8b1e838f00345aa8033007a31fc2fe812515a6297c5508b1f01be4b1a0d6c03308b2025c5358287035e4b740d6842f1cc61af40958d92835b00340d7803308b2025c53582e71bde))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32e426185230bc61cdc7d88eb684f30c9c10780e5034f1c2c0ea40e59842017436283c10d8613ec0c082ba810707b409c851f082e3c1c46e8c070fee020632f83a30a7e157c24a40138d9a0d6c13685b1082e1d643ab87530cca004c2f7808308821fec4dc882501ca379c1648017082e199422087fb136622b40f789bb1056259c4da88b30b7e09b435481e701020524917841d0636489c74f82b702b102060f385bf03de09b4148808081cb105c33284410ff626cc45689bb105626e44128967136a22cc2df81ef0d520a446f381e7034e020613581ed02c622cc354800114fa207c41a886f13c20394040426b8642107460441a783ce07bc20b887f029248bc20e831b244e28fc8e74149843a199414881ed076a349c0008a7d13c220d2072c1a710ed0206040873704f2278431784cb10ed020e2f786cd06b607bc00985b1082e09b43ac87570d5209ac13686650fe626cc4568529010616fc148862b0c5e05242e181e901c9052613685290ae619943f992db1366168c4568967041e18ac31787370b76056c1388207064e4aec2a383f30f9e0c7c271814884d717bc13545f783d20794530426b8b62105c332826d0eb20a44641826a8be70c842f945ef8b6209b43ac85ef0e4a105c3c987910cca0a4431788ad128609aa2f9cb6b024a2da461045ef84da1c942d884170f260ef43c886cd06b6004c2df86650eb21d5c148815b0bde10c422182f1189a284442081ed0b7a228441881e90816063c2f9862b126e24ec459882b1b8a488a2f9c321052216ec4f08c21040e07d41e096368bdf105c33282910fee26e4412826a8b7b07b40b1c39d052d004e2d884170b7a16c420b84390786199413687590eae1aa414888ab115a058c009872b0bde17ca009c5b1082e1994148826d0eae1d640b18967115a1aa40094163915a19940b145f38c5a04cc88345ef8f9618a41eb40138e6e18ac13e85c10025058e3c887930e4a18bc0b1816114c117a6240827b05f916f64d98d9c8b631b34404835a826716fc18981328b5722b42d585ad8a5618aa2d5c8ad119642e41898a148b53037411f459b8fd62eea2cac7b71f02162c2ca43d390120f4a2ccccaf1bcd1656acb8d34886f0ecc08e43d387a6165435c84368b2b398c098443780a205021e9c10d026106d60289164826304c43d1809100622b3c0f68f4b10122b4c3ea81b5132230d4a3781fd0d721f44732831e83bf0c0cb89413183da2b340988f22837310dc0b183d307a211f423f829f04fa1f2c18a81df03720fac31941318262202494581ec82632b340188acf03da275404883c310122b4c7a581310b2a2afc3ad875d16c626444c78999186a2e2441287e108222e540ab883310d216643e589e10ebe09241b1843d08e222fc331869c8b3322b446d903906220fac0a5459583da2b4c7a5915e836b27545638dc30369163690180168b131f540f641b58b7626440da875b2411161e2da912887232d8410e8391052d047635c811c8afb1b1412a8db485db30041768324827b198409e44e58ce613920a3c6c7028d146e330851a80030c24000456f9466578a0a5c7cb0295015e80d80568acf01ccb824059833a0162233c6bd08cd158e313865a8ac3189c34a455d8c4e195a00ec6270039007e313801e8a9f189c32a45498c4e15222a3c6270a8d152e313854a830f189c0c345438c4e1a3a01ec6430079150631e803c8a7f18fc01e453da86200f20c0c181007914ee31a803c8a73193c01e45358c7200f2290c637007905e60bc803c82ff05fc01e451f8c9200f228cc5350079143e326803c8a131a1401e44fd8a7e00f227dc681007913de2a0803c89e714e401e44ed8ce61efa274c2f914a913962dd878c800300044f5438f8c2232b2133c38f04cd131601086e0897f16d44aa4269899e09a2019c03316b912ee2aa88ee896f16d437a449d805216520b7c0f502dd126e1d988f0821731a4085402d805a28f224cc0732d71125e0168a3088f74b0c10344679b3e1b92094c6bb0251118e361930488bb0c84737445b8c123092228c6b91a0d10be3d289c48857110451c441b8f46586a20ccc1905210c9e32890e883130c9c0c4440fac2209b2202d455082d100624b8d8887d33d2c14b43e7820e3d321f2d45f0fe61e2489e43e38c8a00f21e0c7cf0d8a095c36183c087b31af435f812a875b07ac1d686a1140e12121e0c12b07090efe07e804681d7571c07540bb87f250a2006c00d01750ef60069070877700343c343b9801a2d621dbc00d08090ed60068880874f00345c743a3801a20a21c5c00d17790e26006943a86fb00341d1436f801a29ba02ac00d00a90a8e00682a286db003486542a1801a0a82169c00d05a50d6e00696cc86930034ab34345801a57d218ec00d1fd90c0600691b485e30034a4642eb801a537a174c00d27650b86006949085bf003477642d7801a41b215fc00d1a2d0ad600683be853700341e04297801a2ae2148c00d13f90a1e006862084db00345a74235801a0ef210ec00d15cd0856006880e842700345aa420f801a2c32104c00d0c45081e0068b2a83e3003431241ef801a2c720f6c00d15a1079e0068a9e83ab00345a441cf801a2d020e3c6c11ad906fe1ca8be4831b0034018880e8317483449a883c830b16cc3f08e0f134e26840f581e51c5e33246038c510b96) (ReplayFast.packedGroup 6 0x250c0b68665210511be3c8866f0fe626d44d98e2f12ce593441c88311132204413f85271789018e21885c50f960c0c2df86cd03ce18940f6830b004f110c2208e2d004e1994337846f02d9009e06f839f03d6110c2208e2d1a5a018c3378925004e102c4224625883a473c62681012a8e0d620deca85122900960128614831f19942da8f84804b035c009826d0b6200942da86a9182216d420b86650eb21d5c35482910b9621dc49b90b9031e207c43781bc8c4313ac067901b03ce037c0f6841d1182551c0278eb108b906f62da8877126e26d431590b90e4a02c40b381bd0ff90096009826d0b62105c3ac87570d520a440128207074e16cc43b8945136a485c84185cf91ce1fca012c6cd06b6035c2df80130b8a16c43a980ff004a10c407282f081ff48bc18d8c9d0fa214e428786c300ea060424c80ff01da3c54311836e804b004c2d8841704da1d643ab81ed004a23844da85bd83da0a443fa8c570b261e4c2fb88310b7a550a2c9d20d14221fd2012c7590eae0a4471788b30a7a079c06f839f1fd2379401288310daa25642e6453d80ae083c38c8296880703dc31184550f4e0f048a241d98b8a079c0aec36f020e381206bc01304da16c420b87590eae1aa4148859302ba197c33286710cde14f40f684390c4a22cc31085cf117e09ec43b86a90b7216dc06b8061103e242c4378d5302d207644b640d78b6e16e4354840301ae0f3c11088cf001e25ac4858d528b9f22cc41985cf01ae08844ae462191661aa43c988771ff216e4310462583da09b414888cd12d2189c1e786250806239a313c1ed04da0a4413d827d117e257441980e1080616f487b462587ae1cdc0ad852307c5188614888bf00aa20cc11080d68a7b105c33786710cca164c13686a9052210e409181d5077a33644da89b310ee3fe445589670b7214f413d861f84fa015229ec3cf1aa60ff46ae4123882e10e41d386650cde19c432f85c50d521b3464e8469043a14f46cf84f10c0e041c1028789183a1fd409189b5146622f46ca4205890e08743548463047a096414b839112a60b2410285b900a914f610e8c9d0872171414887d10d8617a41b790190c0e03b415080cd02b614f497a82c9117e20f42fb868711423aacb2f88cd1156257445e88df23b2204a2f4c7d10d863274ae38f15071111a618c85fc82bb09b436685b10026164c354846902ba17a40f6861f082e10e41e18621249e079a311c50909f6005a128c5b504a2379a1bdc25706f63a5c1b7462186320ecc19282ed1802049474b86988c3f105c10385b3087221dc9b245e9882e17a421c88c90c3117a620b843904fa1c9c20b87590eae1aa42f4461b852e1c6480d820e8c33272c14b45cf81c238bc45985cf0daa035a2f4c291220e1ff44ac89b5106238bc45980d70daa28720aec15d082d02ee10e8449078602ec78f4087810e26d20aec21d0eb21d5c354815d04fa09cc0048449052216d478889b3137222ac41283d716ea1a720aec21d089217a43c887930e4e09cc14885b90b6e256440c883102ba0ff47e845e98522441c3fe8959137220c4412908288d309b43ab87590b62004c2c984170d520a440ea83bd08d208746fb8449136626ec88388ab10561c34368861912ba2564451883107fa07a42f483ce8c3309f4124884a88d309b42d880130b26075402983c3082e3e1476185b31372081c41284690151164e13685930c2b070c0ea4469864a0bb42348e970e16019410746138522081c601908309b629a22c9c30703da0c4c1e1837d062a0c0c2e284170b2626e441285fd015210dc3e845fd8cbe0e9c3e88c9d04c71b0c131459388723c74724920d18ae197c1d3879300aa121c3e88c9d04c710dc095836e83b322741eb41d783a6061a009c6cd06b607bc2d887530026147c3f685fd03a2075c2f185df0a26150401e81d3033e47c413194511b0d075e2df83f70c1e182c2ed8417087209b40ea8cd9137620ac0d3820f0c2e079c3018d9883a3105c2df84390a3e1fb41fb86cd0bfe06a4307860b0bb6075c29f815b26da3be40e88151040e322c4d989bb115620ac17480fb0c25054630686071f6213c40a841d78b7e0fdc20b865f0b26075c60e8691002e18342fd85f903ce076478f8a33283107662a88257214a251c1c08cc10535075e20b85bf087214240eb81d9040e322c4dd882b0c2603ec029461387ee079c00a8d9903da0e1c519834706fd183e2a094170079182e7e9892728fe14fa2ffc4170a3e1fb41fb85e30bbe144c2a0803d03a6067c13185fe8c070ea414b45ff8a3e00f40ad83a30b7e10e42ff87f7043a26cc4dd930f115620ac174843708a2157e0f383871b31144e7e9855f11fa50b429f95570a26067c74445ff8a3e00f41d1815b255e1fda2fec51f0fda0fdc366922f2576108404181e7092a0e9c271820f034e17bc2f185df11fa12f42a0803d2246111e9be817f030230746d48447060117be20b80cf0b4630841788c2f0a8d168e36286c301dd151e0f6821d076a47d2271c61718c1125628f860d064e2d6c2ed820f097a03bc0d382798d8a4fc2041c417010610c413c82f08103147c136849501ca07540408ec2892b0c841368207257e138c0ea4279864204e428f8279040e1254271cc210d8a1b0c0c084cbac6e364c29f449584da1aa40ea83bd257e1c2c4d9820f12ce)) (q (ReplayFast.packedGroup 6 0x18c1ae800303de105c16b87cb0026073c136820f042a029c0ea8049055716fc18381ed01af1a2450640a7a8e64afa031c00303de0c0c00981cf04da1d4c10e837d060a0c3c18881ed0046084c3ae875b0f2a08541078213052202440198207074e053c41a83eb1032018c0c8403381f61f4436d91668007004c155821301ae105c0198303039e09b43a982cd00060a7415280a7064a246c6038cd92e260752192c7cb0ea617242528f7b0f96172425285cb0ea6075466c89bb10561b4c1c3833103da465c5dd841d09360df2053c4170f961f24181826d08620bc42208443024a0c941c281ed047a0cac184830b219a07541de83351236029c2e44335980e255c4b28b9118c61cdc2478054859b1f2c3e483030026073c136854d0aa615642e4891b180e2594b8981d5077a33647248737086216fc13fc27125760fb2001c417027209fc00f87cb05221d940b6896f12ea25dc4b988e903d2164c48488c7136a26e44dd8e2f104a20ac2e585c9210609840cb86710cde129c23f8481117e000c17c83b0803f105c3e58291060e0c2c00f816d136a38bcb26427f882e0a44218843905e21104221832503da0c2c18487cb0f921d940b6896f2c9a22444088a11107a246c13f852712ca1cda155c0d702eb1f6c10a40d78066004c0e78109055607b406b801302120aac0f6809102720a44136800b128617143ed854f00661f2c18181cf0ea60f0c05f821d061e0c440a5805b0b92033c252919718fe571c06681750fa20a5c12e841b03aa0b34401838f05bb1c4c10742cda32e31fcae38091297e01d4166865f0d161a6c2a58570859b2014303838f0f5235b20a5c75d123638bc44f89a720862e541f588690295097612e8d3685571f6c3e587c92b4a091618285bf017e0872084c8090425035e349837c806704e43e587c90606004c0e78753040e0e9c06b8213021207b41668417012200cc7178cc90b9217b42f88113094a156486f8107232e091410e830f0a06125a122c3b307a6472a019c09103da04e43e5826d0522238449b89450c5a18ac8418407017a1c94395852b0a5200cc2df837d02660c3418983c907a60aac3698055102a075416e88c5048a0ec2019c0bd05220f0c20e8167006621b4001821c859b04e406b810903da004c10983a7040e073c3a982cd136a335478e821d0b7e119c506877b245d0b361d3820702721f2c66485f101720b342c1894106be0792166ccc90bda15dc71785c91e02437c25d41098026084c1d382070f960c0c0e78753065a0c1c2df8109121e202420b817d059a0cd44da8e2f199217b42bb8f010b4d0cd6103920d19161fcc49a8431077a1d847ee84ff098a1c7a166c3050616202420b81e5074e1a6a0f2c2070f9625144a08cc9180e314433e80e082fb155c2ac94d10b05042618283a7040e44ec185830904261f2c009826d052220440848409055605f40ccc809082d05f60be88dd0332110c0f284808333215c08a8a1124f505f66038c51031504261858309074e081c14881090122105c0b68557095232bc2c1416d80c225dc3b241098f960fac31589371c5e332486f85c881af0e9c103826d05221f6c3ae875b029e2e54030881f106a246442981090b7e035c182840d043a061405f841681af053c09c829103da035c10e83110006038c6b18cc71816134c26c89432ad1035e08485bf0fb609b405f83b3082e035c5fd8791031504263e48307092103863e58207074e05f42f840d78f961f244da89b31c5e30d46b485cb0fc20cd40f6406390e6421a012ce67021100763e586651b821fca00dc01b0301004e01287cb01ae16fc009826d0b62105c366835b0eb21d5c354829100c6007418283090616087400f89b5136626ec7178cc912b6259c41585cb066a0cc407080df093a0d0423e847f103e20e441881e71422217444c811517b640d439b82070a56149c24784030bee07541668c62803f0cb414887f5241a315c3fb8593049a1e4c2fb8665106221ac2de80e1081605b40cc88de803b1d4c13687570eb21b341ad85b10026035c01280630b8a1f2c18185bf082e1d540f6922f003e007446093db019e0d3c8e495990b9650f448d8c0719b2322c3fb81d5040e197c1b7434f9182033c3a987cb0b8a0ecc10e8dd5136a336464591fb03aa03fc103424d8fea1e4c31a401d870e16fc0f6841d0b8a0c0c366826d082e0a441a7846f00ee068400e8487076608dc0f3862500e607ac1b8855d0a4206043e886c3093e07543038cd91ace081c4da88d7032e0932243c01d0342056c20b821d090e01d42878665233647ea243c417297e11ac1648486803b068400e822d0bfb143c03a4487843a0c44187829703421b342e28291046e01cc2ae8181090e000c40a8913106a18d40f489b9104a1c64130401f81ae16fc366835b0ea648bc20e826d0eae1d642d88013004a018c2e28303082e0d4c1aa899f08de01dc08085fd0c6e01d4287801f003a03b203bcd2f1b1e01da31bc21d06220c3c181835506a6105c14882b7045a343c07682c9090e20547ef8635a41a315c45f45fd860610742e28bbb1236301c66c87f70bfa0752237c09300ee0562031c3030b7e105c366826d08620bc4031846f03da10741d986278ffe473a237c7cb05220c241858443088211bc2fb883d106e20c4437964d01c2102c6058e2f1086) (ReplayFast.packedGroup 6 0xe9c60d40618a4206043f686bd173e4aea025c3bd03aa00540f7826d0006004c0e7804b0b7e01ec030818f0642308473486bd07b235840c080870a7e13ec3118349262d021e7348c210d7a060419083d9019a006c1a680871e09018614b87ef043a0bc4030401b86423084734801b1b1e0aec31194fb07c6139c52b40878a1e4aea03dc207074e52b2025c29703aa0ef4001804b043a1124030c247043a0e4477d404b84da000c00a81ef0fde0ef400981cf1c92014c02589b9006a155c41283b31b6e079a025c2970fde073c1488053006a0ecc0f38e49087226ec41580f0806b075418c86af009626d47618035074d012e18c831d006b2f04012401f8d7a38ca00ac013002a007c0ea81e7039e1d4c3ca820f00471c4c14b401f802a079c00f82130026073c3a986b902e2008c19186b90ea600d432986df043e13042ec85d3227e4c3c11a40358b7e008c0f683f908721ae43a987ed1d32433410d85150dbe2d6c2608207261e322c043821c804f083c1488207210e3eac50a402386461ae407d868914e2133c03d8b5b141a08c40aa8f82802b007c1098013039e000c1368753002a07b401184cf0b7e009c0ea8a832aad009e301843903d6359c66c83fd1372009c4129212802b07ac09c801f042609b43f780030026073c1488753065a0e7c00a85bf006a48540308f0708620bc40258321009226d44d981d5077a22cc4b386af0102352c0b640818a9a09fc7f14061803e084c00a85bf0026073c0f582910ea6043c07485571d3e147c33292db077a1ae4a7290e0806b00542df826d0026073c00f8213065a07ac09c82910ea6238446e88e51166301c412804b006a484c087404b8fde09b421882f100920754762851f01024af201ac39f03d6359c0ea86692e2500561368013039e007c109839f03d6000c3a990c908720fe400a88df11ba359c10388ab180e07541e786b915061c9c36f888d0ff613042a283a2804f0a4401382b102d9009e21c82910c0605b46cc82a5238d007e3f781748007004c136800303ce00d420b8297003e03540f587cb039e0a440308439087e110422185bf0046009c109875d01ce012c4a18c350fc2288420885ce809707ac07386a30d3a40143b0866b1442210402589a710b6218c08c40e7936626e461a882514421a72030c32d0b8a0ea40f587cb039e0a4409985bf0046009c109875d16e2104441a883100c221442c98919136a26e4431882501ce012c130413383d6073c14883c306fa04cc4dc89bb104a20ac90980f08267336473381d481e30ea40f59215213e11fc1fe816c81d30fdc20687ed0425035613687cb0006079c0f58035082e007c02985bf004e07b4182821d052e004c0e7829101aa03a402481d501e2043e204840b02d903c61d481eb1ace078422080f11282237434e9215137a23a43b240f1980e1c4c3b040e983da0ea40f5829105d603c46698b71134e26844d6844310c6301c4158c710ec212144b088be81ab014c2df829b03ce07ac20b8049077a4b6c1d381331841009e3a9854d0aae154c3ad821325761fb428f86650d3e42f4315401f8006079c14b83a9006a07ac009826d03de03540f6805301be009c00f85570ab231ea013c2af0562325c90a401f882e398418587cb004e007a06ac013039e077c06a40dd8b32172206ac00303de079c14b83a9006a105c0f587cb002609b414881d501aa359c66c82b1136a26cc4dc89bb1c5e30d4412882b2426120c17c80dd0ff205b206eca211bcd035601a8417077a004c0e780d504661d4c21884390b7e08549178c4d02b6068400e85fc81ab004c0e78003006a1f2c13687531fba07540f7841705221d4c37384a501aa084c06e8de119b1037620b843108720bc40de85be81ab1d743ad85c91236302c7178c071286269c8028a2519b1018e29c85fc806b004c01a821d060a07b41be8311061e0c34001806301220c0c0e7826d0ea60a5c15a82ab0426097420d81d5021e1d6c3ae81e703d61f2c3e4829103de052c6b4805b01aa250c06e80e904c10aae011841d02030d541a9810100ed04ce1ec81c8806b024409986630cce000c3e5826d02121f6c05f80350b7e0c541898c43086a0f2402a89a10a56227c318413380c6000c1818013039e04cc0f683070b7e308422c83d904b70a6c1bf413380c604cc00981cf065a0f4c0ea80910ea606ae14b810f85ba18242639067232e283c267810f00e6158a099c0910006079c0f587cb03de09446f380df1286252c0f688ad105642e4315829702b60ea490a8133017e116462640638122000c0f387cb0026073c10383a700c607bc14382511bce037c1598945043a38bc66483d31b5e17b402781d5094a134426b851d041d018e0f38207074e01041818063004607b4182821d0fa25c4c5e086bd055606ac12d42ab88b20b7a031c5bf06fa0c1c0f684cf0a0a398a020c09103d6084c1598e0f043a0ffc05f85be8007004c0e7826d0522000c0f78063059a024416b83a70556084c05f875d0b7e010418a831307fe17ac1f542ab86060aac22c87d10d721af435f952b070a096c1778b9a85af0c0c3068dff06ae3ee4092859703da0f1c22f8307070a16fc17380bf14c6308495d84c90b1d0b360318013039e000c0f7830305ae0b343068125064b4d0c3e842d7800607bc00981cf0ea61e52166c2070272))) (q (q (ReplayFast.packedGroup 6 0x1cc3908071043a07244048769082e0bc40cc80fb028a147c74f86530fd647ec332829d052e26d44d989b9117a332445588ad104a47640d7837d0b7e0d14360879b24f21d2413882b707ae02ac11588fd265a009a0d7c31b051e12645e6815b035e4a620a2c0fb043a48bcaab87ed16b60df42df82af07ee081c1d39121028a26d44d989b91376044445e8cc91156209441583631d560f3c23f847d03f607a414f8027112d066640482f1082e01cc3b4821d0392079c0f58199145e147a0ccc21d245e555c3f6837d0b7e0fdc6cc88df11ba22ac60383d123f6056c279803c80e701cc0cc41058c1204145f8415199821f42039c21d087e01c41b680730a3e3a7c8fd8665136622b40a8820719ae16ec8ef81e70c5a0df407d815b09310546039851f043a47ec4da89511d3e108c038836d0006073c0a8932d094a0a5c36b87190436083c002922682a30874039851f23f626e4412866501510416660810480e70874039820719ae079c03881510f7a56bc0e7820f034e03ec2f1888f21e10546136821d00e6081c66a89b3115626d466488bd19ae079c07d83a7087e1fbc03881cf0522072491795570fda0df42df854d055e0fdc8ad820f1d560f3c0d3908703f609dc50a81d080e709a403881c92662087421f826d00e61fdc8fd8cd9074614fc0ea89f717e2180447e81510bc509a610e843f0cbe1fdc3f78071039e072403982070a86364c66b81e701f656bc2f1820f11fa069c01e81d3002e09a4527965c84d348bc2ff4073937620ac0e7933103ce07ac23f83f70fda187463587c1077e116c73281a7041d01c63bc84cf2aae09a428287ed00e201cc1a88f2e8393072414c953a85cb1e7c94c42d788722d9a14cc2990ca203ec15781c90d120bfa166c3ab15790abe26185dc853307241c880111a4a54ea0e4c39105320c641c381c9020e0abc75a8d2505820aee8e683808533035c15741c98722072414b83a903ce3ad407d8d250c2e0b040088e9f0bc90726404839106320e1c14c82070fa20a5c22881c9075204940f342b18fda03f46354299882e0e441c3829906322d9c21884390b7e10743134299853203ec157c60303cd0a6628f85e7041e073c1c88319070e0d542b385e3083a004447e856d007a15040e98d791b260a642ff81a6838b07148f342a58cce22fa13fc43b13b1097603a8e9f0bbe06a43f6414b88721ff40a589b304ee5c3a12cc4b919d108c635282bf0e95087e39a87330f2214b2101c03d0a82074c73641e182f2077c795818083bf13dc3638748837b1f3c363818107e5063e36087af031d06ae0d58748835b1d2475981ab89e601d20d1c7f31b621a6a081c103040d063e27e874882fb1ae4446417782f2308a0bac4f30a8105c60bc803c82db16ec87789350cfa46dc6ec8d7e82af4aec1f74155830214fa0a7cf81250e10043e2414b8b6a10e43fe89b3115a12dc2d5413387663aa208cc6c309e2128a084c6b9189d012e32f853e808b03d41dc9482802b1fb4009ce5d0bc5000e136804b03aa1abc00a84170122000c00981cf0ea601044048213008a081c1d385bb10ea21e44d0887b1136334c62187e121c618b40f685bf07ee083c0ad831b00ee4192022c015082e004c020800300961d4c02240eb8c5642f434e40a1a65a13046cf860d265a474c2b5856327b6068411880ea808b073c4048213014204243ca80450c1a39a408c831f2b8e0c9208ccc7f0e7207b417583b50829042610e88090426079c51982e30b7e042463f873903da0bac20a4109843a079c17185bf1cd207ac519831f021206b40f6808d021e0fdc0d1410f856a0d52084c7ab0f5220046248016814302440e78809017e084c2df8c43134e218c1ff81d5052e06ac0f6839d1c56086c8328739041e03d406a81e701420a6c7d08d1881ab37fca2e8fb88083005420b8109002a105c04881ef0b6a09b402581d50d5e000c00982910fb61d6c06a8207074e597c19f8041029e080c3b1815681ab000c00a8417009603540f6826d0eb61d743ed8015082e02440f785b50096000c00981cf05221d4c08c80bf0b7e310c4d389ab1c5e2094087813303ce07ac6f385cb0d46198c2d44133876646fc24d41198eba07bc2da81d50d5e0a4443c88cb0b0e226c45d8411172a08740f785b505220a5c1c8824702ee1d7c21e883d149a3952087c1ef052e179c3ed80910b6a0d7405f85bf1886269c4d589ad1c5e218c412882b0b92101c25291970936079c3c28db70af2379a06ac09103de09b40ea86af081a161a025c013039e1ae400a84170ea603547ee841b0f461b7c7c080f10b16012a078c2bd0655035600981cf002a105c3a9832d010f0f4c03dc6b91fba106c3d186df046209647c0859505ca1f14025c50b0ad1005606a8013000609b400a81ef009601ec0f681cf010e39341d340e78d7228ac36f40879c9a1d4c6d5808681ab004c0259713039d021e10385b31b5e021c48d409d8636107491780770ef606842ae407b8096004c0e786b904da000c00a836b0b7e01ec0f7809d0b6a2f1c4c5898d0a12313a04ec1cf0d7201ec04e865f131a2f1a04ec07b010e246c4a081cf03de34b40f3809d041e1724283869a80f707bc1488207074e16cc0be8087123625046d7807b11161a6c82a87f3126a1d8428087231255021e60388750e461fca03dc291040e) (ReplayFast.packedGroup 6 0x438c2dd8b4d0f3613d4606819d02fe56cc47e80ef0bc505ae7a587d5131e301c0bd8c29240210c43c48f3b02fe0c7c0b585df0bc6082447e85652d2a303414a83e109f203342ce858c82d73cec077816a82ff1b1c29b874882d708240518fb1243a42dc2ed81db11fa1594b4a8c0d052a13e40b5417b89e600f4061c1e102fe1e7a041c00505fe083c20b81ed040e073c1b683a7034e020c2a185bb1a4e08741908c210d861b1406185df0bc6082447e91e3149e54ac2b287ed019a0f6c0bd8c1d04d5030e61086c50d860c840c38f1501e6030c0f38c6b01d23e54218838504ae58da041c2ff041e073c0d383a7000a07b41018c6b038e03a495d808303ce17bc2ef85e311fa0a6495c8541034a111a135c32118421b146ef952b070a095c37c816a845708aca5e42378faa263c603899118da0234a5e833b0e2a0c1456c422d9e961f544cc8c65131e301c2b7822b8e2a090a101c1790532178c2ed80f9041107ee56581f58e2a2b0a0ebcac303931c3c56641a9882e07b410385bf06da0c1c46841a3958e19cc62041878b4630820a2c1a9033e178c47e803c82171fb421092bb1f62175c85b8be324ca14cc00b845703b5041647e91e30e9d02565098540811b3a0470540798bbe3ec403c81a9083e282c1b44079ab7233340378368808f3ec414c402f8352067c013c2990bc5001600280110ca201e401380470209009e404808d000a0044017832709fe194403c854d083a0fdc01381c90faa26444c789991336068c4568c07198a20944158187012a1c840a28aff165e10d462d85bb035e07ac74d867f0d4102566038327012a2d1457f8b2f16a61aa42dd8cb9035e21d429183c90c65025690087890fe21dfc1d6408d800a004401783270986194403c841d07ee009c0e485e30c1e13cc28c808d193a1f544c78095180e035c5a28709127d035e21c945728bd02564c7899b180e20ac23f96132a1e01ce9f6945e805f001406b8073005e02540e480270faa26646329069133620ac4c78c0718ba10741fb810b03ae2c4401380050022194403c823683af5184a018439151e2e842748c6e812b0c64212841d2186342470187d102560254066410b931e266c603882b08fe30a4a87402f800a107400881c9004e194403c87d50a9a0fdc085802f036f518438a940a821726444c78999133622ac6038c65105641a423e847f2a1e06dc0f581e908f22a3a039c0d7000a0044328854d083a0fdc01381c90412285c0fa80730faa075c390898f198a301c4c888ad0346061c0858145a40210e40a285851db62bc20ebc98f198a301c0fa81a3030e075c085caff16222cbc21a8661218238f484384d50215075e218920103ae10e43f88e0907ce2bc20d1c98f1336301c4158d97030d01ce328807100e6177a0c3ca95151e374c55141458886110421c88bf15e2234c30240d79012001420e80110ca201e401380d700562de478596a481af035c0028011083a194403c842509e6183c1018541007a074c8f8838881af001420e8b7900220fdc01381c901ae0c9c3ea898f1336301c4158145201a2a8a0a2cc8b1b2e2a5206bc005083a00443288079004e072406b8027000a1074008865100f21dfc21280712b6a32740a285e30a26080c1c44145868e0542038c1870bbd00164048145004e07240d18d25000a489c038954703f6147c1068e230055083621891cf16f107ee0d195af0289068e0a2826b00e2083428f8e9f034618242f084b91b3e0d64115822d02562f9c30080cd09ce074c2b041a3841a3a7c28f826b00e2009c0e481fb06324a34b238f310faa263c4cc8c07104a30a490087f1034507ee28f8027039207ec3ea8b79131e26646038825185209a455182b315d508360a2826b00e2009c3f6861d0f020abc18c83590586473410686ff254d0abe2f184b91b3e043a14cc03d1fa614fa135c027028a01c413592a71982050a135c145004e072403882b10a3e17642ea804f1e621f544c78999198a209413488d91db509a60d78bca83af517ca2c8c28838f31ac3f641878c1e182c2ed409583ae061c3038095038d08de38a8b4484570d64116838883f7133c0c4831b071106be3308665165d0666332945e828b01c4082c2ff004d035e3ea898f180e02ac017c02f168902ae5bc8c28808f03ec1574027804e011c03881cf0133043430a4047808e009c74f84231a4a079c0f58297099e073c136851f1012105c332808f09fe026410385bb19ba1a740758945128214ac2948cc9180e3b6c762893509c102660138319008e147c74f8423099e073c692829703ce20240478099020a050a04cc4170cca09b40ea91eb1d89023e38c820e80f3004420e8783099201e463c85e2808f009c0238eb501f609ac1d98d2501ae2d6c1608011040e0abc10781cf0b7e009c18c88090efe105c0d385ff05ae041c15d404783ce072440484170132011c1fb841d002216fc19384391b325984103404780e2202420b81e703d6009c18c87ed0f0231ac3bf80fd06b208dcaa38021008e081c1d385170b7e18743e0845d1a5e473c0bc84310a92150c5d6808e813309b4404841703ce07ac0e4809907ee107400885bf0efe10e46cc8d6711ba07546038a83039e36740e84099815608243f6809918d502ae038802706321fb43c08c6b01fa0efc1ac8021046d01ce279860e804f)) (q (ReplayFast.packedGroup 6 0x4aec21084c309c6178c7d88a0b0995025e28f81c702f20fba04ac0051e961f544cc8825131e301c00084ff0fe652dc3c8851f19a2062c48795690a9a1a7495d81dd03d6071c0bb8a8c80bb147c3b487ed02f64aea01bc51f000a197c29f8179038e107c95d84c30b8d0006749803700020172044cc071b390176002802780a616fa000c005006e00047a5802715da010e5ff8d9c804f001401b80011e961f544c78c071b3a2e12000c0370002001428f80270cbe025402181e703da16fc0f583792191010e0028f4b000200dc3ea899b10562664412898f180e147c013804300ba197c28480951e3a022454740958a3e2d6c7d788fd0c1d022628f879f0ed21fb41fb83ac80bb00147a586230cbe147c03885fb0bf21f544c78c0728be1fdc3f984310f121542021c0050002147c013865f006e0ed47438b79008607b42df821d07f23c7409d89b503ce22cc7698b5a808700141da80010a3e009c32f803700862b845f28af4808700dc5bc80050002147c013865f0e2a2b0c57681b31e3900de01b8e92807b30843628088806f00f4000803700ba010c04a8c2109ea1b1c06a40958002001401e803700ba073c021860d027207b41078769076a087417883050a2208f404a854d257609743f6828f020a0b6438381a6812b0ed40f6821d23f626ec4158a7d060a26d445982a7052217140a488310d4a0afc3558eb3033a051c05640438cca079c0a281eb0086385c1908665000a025a02ec0370002017430696b303361e6c73284ac80bb00147a580370ed200f400087d5131e301c04a87f70fe610c43c48baf257605fc18f80e10086096a01bc03d000200142e2805d041e073c001826d06da05ac09c860d030e30847dc8b6b024a165c24f8561006e0d246ef418783da0ed410e82f123f60c144da89b7137622cc41582a7029212bc29285a50ab505ae01e805d0cca001400081e703d6051470b8c21064219941368ec503aa1b0c362812b012d05160f586650af6087204bc7f70862096a02ec0051e962ffc000805d0c1a02543fb8431012e30847dc8b6b0be64d0204bc03d012a08aa02ec095000a3d2c01e80010faa263c60387f708620384610805d012e3ec40e985610ae605146e58a90828b00147a587d513323194834898f180e24d44128fab028a0c840028f4b0faa263c60387f70862177c2fd825a812f0c841fa82171a2658dc04b856080bb0004002803d012a3d2c3ea898f180e1fcc3fb843101c20174a69871526c5051674f869d053a17da070cf4b0faa263c603822a812b199401e408998420174361845508ae04ac97a8606810714ac40a403d9d260004002851f004e142431180890cbe00f40e7808313722094054851f16b603e40e384952575020e3f987f7077a10c404182f08113147c14a82e50ed213cc95e403d800a3d2c000851f004e13ec284865f0faa263c603803d0bbe178c2fd88fd053205c40e38c6b083e0f7c95c87d10112060411d8219288500f600080050a3e009c32f8f4b0faa263c603803d0c1a3ebc07c81c7257612f4077827901aa510a01ec0050a3e009c32f8f4b0faa263c60387f7086213ec7d88299007a176c2fd80e1012a52f2070cc2101ca00dc2508044812b00147a587d5131e301c38a8cd115b1020e1e08c20804f025429f85410c1a3ec447e85e280030014000802701062b5420b840515fe2d1442383f913220dcc5294083804e000400280830ed203840f68207039e16fc1d3830707f210e478e91df1366391c11840e181061da40138001000a3d2c0fd87d51322263c4cc8c6d180e33144128bf7240230a4a30940b05b61fc47d580e106e60ce419e83f7032e1fb474f90050d2e0a7453040e186061f2cac8830717465072041c027000200140d48f4b0faa263c60381b71851009e04180271d25020e28f8001000a1da43f683f71d32051421382b9020a178c0678053273e16fc5608f4b1241009e28f8001000a01c410482ff041e07b40e785bf074e0fe421c8f1d034e26cc0e888ab18d60ba407c815b004d000600280830a3e3a7c00080e115aa105c5888b2f108e263c66290e3169a1e6c3608eb281c33a7c14789fb0a3e0014066820f03da081c0e783a7046216ec693821d06422e8c7748d7103a9033628f8e9f083e00147a58bff240230a43c484310fcd0006749808303121944329851f000a000410781ed040e073c1b683a70b76069c693821d0642308436191e3015a05ac2f08209027254ac066815b0c5a24dc4568cc910ee250c4d9867b20be03820b5c18703ce05ac0f5843125a90006041851f1d3e107c14e80050b8a3d2c3ea8bff132226649008c2918da22b441287f10862078409c819306420fbc0ad862d0c5e1f2c2e185bb0b8216045fa8ac716062c944998fab000220520c9cf4b17fe30a490087f105b61f544cc8825011a52dc12181a508321e4434b8fab0d3a22fc0c9883283c33d2c5ff8c29086248043f882db0faa2664412898f198a264445683c304d216ec6ec81c50c5a22fc0ad886b07de114c190822c834b3d2c5ff8c2924021fc43ea8999104a37f411b416b9f62487447f4083800a020c3b487ed07ee4aec210817b02d6083c20b81cf034a033c2f188fd181a069a0d2c005041e06941908ba3034d06962a3821d195622ba0b5c17b0a863d2c3ea898f198a05ac5888b2f035e) (ReplayFast.packedGroup 6 0x1c7c1f98431096a516c7638381298d01960038327132a22d202ec02f00ba2c443878b4c80bb00140008f4b00861f544c78c070ef219943fb87f300ba10c43c486bb011a51d43a58eb308420f74041405d80ba010c332802f0fe61c3ca69405d8086199400280011e9600bc009805d0faa263c60387f7008a10c461086bd07b23ddc06a829a80bb1de40d787d51322263c6368c07198a017403280710d761de43fb808d28ea10c41fb841f084219a4041c71f1e5d019602e87d5131e331460381af169a27d45848b27241a480404685bb1bb2421c49a92bb0fd621042648047176901763ea898f198a301c0d7805d00ca3b14038cb1121c62cba032cb291c9e2c2a02ec7d5133220944c78cc5180e06bc5a689f5168e2c24593920d24021e447d58037210e24d453a8841053a102474f87ed2576132460b804786122e5a022d3ef1699010e00980010ef200bc0028f4b0a3e1fb495d84c9176a178c18183050dbe1f5435e86bf131e0554603865f008a0e5c5754013800a3d2c56a80471582010c0238001000a1de4017851f0fda075c263801320c9011e00080050ef22b540178f4b008e19940e48ac3192a1aecb1291f6808f00040028779005e2b3456a8f4b0a3e01743f68acf07ee1c3c5618c950f2a011c3e7903d012e10c46b3402f800a3d2c00083231506433410d8065003e00bc09786b91e962bfc33287d5131e301c3f987890dfe1bf47bc80f0803f00043bc801f14f1019600087791ef62a0c0028f4b15aa019456084391c4600be3bc801f219a2a0c35c83230a3e1fb4b6982c1005e067c12e897b0f3614fc9be8a5b0e0901960008323000a012495d87ed0ca6174c2ec8121046a04fa027c1e9016900064048000806f07a46784001806e000400293a8800300140008037004d0006002803700ca19940388f4b0b8a00044da89b3137622cc62e88ab10562fdc6d09601060e10e41fc8d411bae564c19d83cf03f20594165904b109a22444088fb52145000600080370106019433287f70fe63c7c78e940b0f12013c056c70915ed013e5f88ddd09d6406c0968da90ac204ac0278a4280e33d2c5ff8c4080cb019400080830c12147c2ef803700e226d44598c5d000a3d2c06780370b1238ecb00409597c22b32038c65f0a3e419c25c86090bbe01c478f80ad21860112032c0010106147c30485df006e001429f936d00ca3ec2041c0051e9600dc00084ff0faa26444c78c6d180e331404181a3185248045fb940b05b61fc44568f1d0cf22bc486085bb21f6041404a816c810700147a587d5132200dc4c78c071156147c03c80011332209404187f71e3e502c0568709281102b65d180f509ee0962041c51f000a01c430b80791e3a379c54740798cbe370ca2b853f0872562a023c05d008d00de0158001006e073c03c808317c21852046c7f70fe610c43c48bae8107000403c8037039e0014136836d008e199404189b5137622cc45e882b011a30849818614811b1994136800303da0a441da82f1043a29f41828b652482349c15381070b862fc40ea83bd04920fac74a408399a23b0c10e81d526063082023c609000a147c070804680f300dc0e7800503da0a440008207074e01e402e85430b761da404189b5136626ec6649101115a20ac046821d064213d40ea86a7015a038407481e70cea3c1c76d8441029902b674f87eb0c5a0a3c0ad83f2811b1da466b8d2703ce1a9415f8617130206741b440838ed200143fb87f328ea10c4178878906422ebc77492bb08421fac5c1810b06d101e601b83a7040e073c00281ed000209b41b68079136a26cc45680830b76440443b830b011a1104221862b0a5614a402a408d800a07b403c89b504da081c04185bb10ee0c2c88089bb105626cc4b3895100060a441e184ff0b8a02341de87330e6214ac40c8811112a23b45ed8a670dae0ccc197847c811b01e44da800503da081c04185bb220226cc4568cc9074e13fc37485bb052237d476d4083937220941d3851f01c202a203cc26d074e081c00281ed052224d43fb87f3241a334421882f1077a1e4445f88410642308436186c510b6025c05685bb010624a4036c06d020e04541bf8139053500de0028f4b17fe00dc3328001011a0c9c95d8609000a30a43f984310f1203343f380e100f1033619392bb0c120014066832118420fb410b836900de03e43658d43116d03e62778bf0819b0c9ca21814317e2462c36189f711fd023601b80051e96000427f85430faa263c6038c292402023407c80cd01c201e43b487ed25761084085c4c30b5e07cc08585e281f30b6c3f887d5133220944c78cc5180e26444568c6d01f204944f48b29164a589c33c8791164e22fc4208c210d861b1405680830f962784110869d08e20ce2041c8ad21f6020c315412585b61fc46628c07115a16ec76d81c518a2210447c8105236e1ba4377936302e643ec0a64105891e18aa07cc7f1158e2b3c95f80f8811b00147a587d5131e301c614920105b61fc46628991115a000427f808d083252f45d585bb1db6071487d8c51010a25f40828721012a1e62082d671296e03e62dd85ad02d90256353814c806f0004002851f00ba038401b8609008f419c02385de806f000402e80051e9600dc3ea898f180e02541908827012d038630b84e30bbe4aec07c81c6812f017428f8005012e)))) (q (q (q (ReplayFast.packedGroup 6 0x4ec07f89b305e20df42df824d10ea21dc48d88cd1eae048c3438277079d010e668821d1e3a1fdc2df8431008501b61d3846901fe0df4465400d83d2065c130848508fe243c167883c801300ac0368009001a000408f8b17167e1f540a5c5b5022a05264da89b3137238bc45688250b92050e315869b091614a428384ba823f0b840368001001a00241298da10b6a1aa43ea8715074204544da89b3137212fc7178877115a20942e5802f0c5602ce34d80b30a52169c0718855123104562da87f30fee19e478e879108e624cc34e886b128a250c7178105915a172c22990b880db0024006898f180e1fcc4c888ad1816000433c8f1d00da2c5c59f85b50f2204142e5406d931e301c0048679001a00040368b1b0b6a1c244f1406d931e301c49a87f3132222b41d28791121e01b425b8999104a26446058ba92ad101b64c78c070cf224d43f98791106e217476186a919a23c743fb8431198a26440008b1915de2b6c021832100da37240f58a9320360bfa036cac515b62c4c2dd89db00d903de40883610b990026953800d022a047c0048da10faa2a647a584371cc5002600680f7022a2cfc08f8001131e301c78e87f70fe624d49068af508621e4402180e515963d2c4c78c071e3a2bd41908999104a420c662899118da0d744f88b25028640d409c80c900123c6c55982231271047ea5e89f315c1045607b800d023e04543ea8f4b06321f4421b953a822b003407b811f131e26646038c651e3a045400680010fee1fcc2188789028a053431182570782118c6708d50828b0c6409d87d10782188a08ac00d131e1ba408a8b29180e1fcc49a920d1306004a08ac98f180e3c7466280010d521fdc3f98935241a10c43c8883710ba05147a5811502860c0c190917115e10456354835d02724b0c81a9171017204520a1c98f198a051c0a18a94828f40d4083825a828b010cafc411f823e051438a8b632d4a015c56c4145931e301c08f8cd10286052c5464143a256266208fc001023e1c5c5b18aa6823f263c60394b7133220944c88c0b131e331460386a90fe624d4668920d17561e448ff903511963d5c05c80c90e2a07ac08f410b8862039207bc0010509010e190841d00850036332800d254d019621f88b9292d003603286710cd6197c00080f7167e050c7a587d5131e301c0068e490fea2bd421f803d15c1003658b87d51332319456586710cde19ac32f87f10f2600340a2810b2ab905163ea899118162b2c6368125133620ac4c78b8913e22b84a2082a71202002449c4143800203fc09d8af528162b841ca8b63131e050ca1b40f780ca197c00080f7028e3d2c0a287d5131e26646038c651c9205347a587d5131e301c3fa843f0291053601e814d20360b1a0a6c36f020e58620a4cf4b0faa266463281490297015c38a8ad882934164083836e828b00040a2898f180e1fd4a99843f007a2b6a0a3c00101fe04ec671813f936a317443240f78dd20194338866f0cd6197c00087f1028e3d2c0a487d5131e26644cd8c0717123194415813f00262b3c1688267001a564c5728a9d01ee2be209fc7f10f1219c4337866b0cbe1e4c508813f007a052c80d8053058d052e1b7812d1cca313c362812a827f228442686a90faa266c415898f1712264438a871700ba07a40f5813f15b2015c546413f891a04fc182890082932c6c3548793106e21740a2938f007a019e4c78b8913222b140338adb020e0c141b788cb027207320a3c00101fe000409d8391000204ec3c487d50292050c38a8e65028e2b620a4c00102761c547328aed028f367c2f48916828b368438a8a9300ae2c020a1c991131e301c5c48f870a62041c09c836e80cb19ac032413f9816123407182c48277327418c82630fa103fe64e80ff083a31ac0bc9108826f143c0ba412f83de081c2d98e2d09ca1df425884ec824b5704b2641218ede1d2c3a48995276a2722085c0f702ba2a62082d0b90ee624ca07cc41913a903c662589e881c30bc43fa40cd84da1abc0018291029502d64a78c0b11960cdc36b4097860e0fe48578d40811b1c2458c408399b22c9a03cc44f143101c6336836280cb11ec592405d8906484423f404b907e3922021d1cf0c4a551c907402f8b6a3d5a00fc7750355004e09b8798800b08cc21440019012000400f80050ede1aec64a40058026001413680270026000400f832303aa105c002877913261e5483287cf03ce01940f58207074e385c95f401f800a004c00f8026804710e41fc830706724b3c45782f5180e45a43e2401f8026083c00f802303a900563f28af68027202400080050ef2010c00984c70f2a419400a93a900a60e6c0254013808600bc0028013275200147a58c1f000219946038cc51b3a066478f8af715da1aec87183e515e2295c6ff804b9b962a3a009c043000a3d2c3ea93a9000a00bc00980430a3e00043bc87ed00ba3a647a5898f1336301c5c4882b009601c432f85090c4613ec78e945f0f3e599414986bb0e96077c14482e704ba183416f8aa9148e3a1c5bc8ba680e314fc2a0819f2a0d012e4c78c07132222ac57b94091bae3c740ad804a80bb3d2c3ea8991131e22ac60380791e3a4bda021c01300021de401780051e96010c02e84c7192a1e5483287cf0d7a1afc03287d51322263c4cc8c6d180e2e2441281cb1d3e1fac13482b70536) (ReplayFast.packedGroup 6 0x8cc03187ec80e3107400d406bae26042407a8509025a30e2016c00d06ba003c0048001005a01ac7a587d51322302c078898f198a301c03889351d861fcc9068b270cba2b343c89171196202e406488bf0612037c2444071a6ae19ac959406b801a0024007802d00d6000403689b518ba1f541d58071180a0e1c6648e2f0ef221dc2cd87ed2a760e4c93a8e2480e319ac958406d81ae01ca035c319001e00243bc8001245e14e4287813300ea0aaca9d82330faa23045428991131e033c2188c0b180e358c041402d8002433435c8e6304363d2c3ea8991131e31b46038049005a1fcc78e8db3054500b66e18d4128ad0036007800d005a01864588b4c805b2bac5b1899118da302c1ca80090ef200048668f7b043612940168ad501360fdc3f68329165e08444c58d0c805b04d45f785c8801b00b40068f4b0faa263c60394430ce219bc07c800f0086179c0308ae30e222a9a030c7d5133620ac4c78b89180e26446368c0b087e12346a787f5159a1e4c182912f14fa0a9c480890503ee0e32006c02d10ca263c603944310ca00b43378009001e010c2f387790d9a1f6c4c88967001a2b8c3c58cd919c610c4215820d063648bc040897504e214e4287873300ea0a743b2400d933620ac4c78b89132219c4337843f072a353c24687f50b2609344fa8793114200343e5895d120247640f5805c801b1e4c4fa8991091a0e544cd882b1332209460586710cde236c4658815061a54e491785390a1e34842e484a900ea129c006829d14e9010e021813f2885010e18b9357072a2ffc6a7402d801e00243bc90cd0d723dec10d84a5005a3d2c3ea8991131e301c5c48cc500865c4c0be820b124e019c32f89b11e3e0184a744067a19a082c3bc83e301ce032a021cc6d18163d2c906804319a21fcc49a8bab157e1e4481a8c471e360322021d20d18da19ac33783171b8610fc2468305071a24043fa402d8ef23dec252813507221f544c78b89180e26440168329175500b660580f10cd60c5c557843f23b209344ae85c8801f00240008b21005a2b6c007843f072a1f249b487d5131e301c5c480710fe900b600080090dda000486686b90436398c7a58ac50faa26446368d4118422bba007c0011642002456d843f072a1f544c78c0727ba33449068cd50fea315c32f8b130f121e4c41b97131cca21746cf80668013002400081ef001e105c13681cf06da01040168042809b07bc2da81eb04a2379c06e80eb019e250c25282a10a4622b408c84eb2172369c0ad8bb8808716d4332826d052207541de8ec51f0a1c2c00e89b5136626e425f80bd1c5e259c4128f570b920ebca6484070d3612ac11f820104ea0152016c00103de073c016835d0b6a105c33282910dd2010c0f68e2d03ce186c10384e51fea044c02689b5136638bc88088ad175237d2026c665241a1fcc49a8791025d010e00081ef0b6a105c33281cf065a010c4da89b3137212fc7178877115a20947ab8ba90b9618ac6f380b2805b16d420b866505220bc410e87f704e626d44d989b91c5e097c45688250b9621b485c840708a5003e004800f03aa070c0e7400f80120db41368001008207bc00785b3040e00b402680530b7e00f427d834901c901360f681ef0b66081c3e58417039e0a4417883b5009a1fdc4da89b91376254471788b3104a20ac09282a71bce079c02b820f05a63eac36b883104422562026c21d05e207bc2d982070b721f2c0e784170cbe19bc338804d0272015c169806b04421b5c4a68c0717122404070406b8b7216cc2db829112ba015442c824d022e26d445e8412809b07bc0ec836f10be041c5c48d54805b002400081ef001e16cc10381cf06da09b4020841701fe00b42df804d008626e4412853d0151013610e82f1000207bc20b8291009a22ec4d9824d12ba476414b404d800207bc2d98207039e259c29e84170ce219bc32f82f1000207bc2d98207193a073c1b781070bd227dc6cf83e3040a148c893402d839e04ec0a284fb0a12022c60e8297011e13ac382400f80da00240e7836d04da000402081ef082e003c02681ed023e00b44d98f1d0fee042c2df402d839e07bc6058c6d119643ec7b480b50a7a593418585bf094a0a8401681e70c420e7c875404d80120004020826d06da01b40078417039e07bc148804301fe32744da89b3136e26e44dd85bf1c5e21dc4b3882510563d5c181837d21061f4409d81450a7a1b0c311837b03ce04ac1648381070e0a5c6cc82250e320f140f187910e65003e3748417039e00040f78207024607b408f8d27001e24a44d9867d0fe63c743fb89350f2216fc2188321028e0a5c09c87190ef9003e103913b1a4e0a446058c6d12ce232c87d80b51eae0c2c25584b100d600b4023800f103a204440a890712c6221438e821f073a0bec13a8911049e037c02681e504de28a462888868247081c20b81cf000207bc02189b51366332443b89671fea0c0c2688123052e1c6410787d1086e0a1c145412389a2105c00081ef206a02e418186e9052208741be830f083a0a5c38c8a7f0e6a1cc41388789239e05649a2870480db00241d3865f039e0db4136800103de01b40f6811f007a16fcad388af0c31047e0f6841705e208741da8305119621d446f89b3123622bc1538f570b7901b600483a70cbe105c13681cf06da00040f7829100da)) (q (ReplayFast.packedGroup 6 0x7ac2984011967a2b8c57b80c5072a0c345f2898f0ce2301c5c48078801b1da4061841d245e34bc29c850f2a99002600287690f361b040c7913d03be1d2c2798d9f0022555c29c853b0a6a007c0d6828d056e0a242328359002e03b4a1e80a303b50016002826d000201040f78417052200243bc800d0cca16d400a801b03da00740ea83bd1d8a03347c289b31372011c011c825080d0076002800103de00342da84170cca00240208779002a006c0f690cd1ef6086c25285c91816250c34d859f052e0e7401180490b7d006e0f785b5082e19941368319003607541de86af1d8a03347c2801d136616fc0ad8967083a1644399401b83de16d43bc90cd0d723dec04e84a50b7e1724044891a802b16d420b866504da0a44178821d0fee286c4da89b31372129471788ad12ce236c4128f7b0b9642e425b862b080e07541de80b1148a14a429586af0e66205413a88be801b001400080410012003400a85bf00a6105c2df843904da07bc73381d5077a1abc66c89b5136626e44dd8967104a20ac399827d04ee006c01287cb006a0ecc0544025803638bc73381d5087207bc43b8315078a220c30980630c4642ec176855f0049006e32f8063074d0056006800504da105c000804103de0024366804903aa0ef400d86af040e0e9c95f85b3136a26cc05390411c5e259c3988bd91b5d0036002800d0b7e014c002826d082e00040f78015136a00341be8ff90b7e002410e89bb1056332445e8e2f05e20a443bc832d052e0e441a291d91b2a3dec09a84a5040e0e9c8b68c990b66044407b400d8012001410e8417002a26d445e88b31c5e26cc178800103de1de400681ed076a49041828d55020e0a5c12381d5219a00b410d88cb01360e3419e85b301d2079c06782070a724064033912306010036004831b001a0ad41554015800a087420b800901c2335466883bd040e197c0334005800a00243bc8001002a2c8402185b51322302c2e484a51ef6018200ac015000a00243bc800100d601b43ea86cd07562adc332814a80db16d44c8898f1816301c2e48dab033101ae5778d9d032a26d2021c2cd0fa9005600a804300c1011e45685b50c5601c4295804710d9010e0028001002a2c842da80090ef2433435c8f7b013a010a00ac3c3000a0024366806b002a01b441140738cca30a42e8867910d601c44a189910d3a11cc3ea40718b6a302c082406d8cca16d40a486650fe624d43c88679022a22fc3ea92c710d6264422986e280d700043768015800a199400a832100121de400090cd0d723dec04e8f4b0faa263c6038c290fe610c43c49145029d005600280090ef2000400a806b16422d4c5758aff0b6a2d8c18689912072302c6e38b4c80d72de43668039015626d44d989b918ba22b441287d5081e16d43328143007f16d46f08c2880732b6c5778665037d00560028865131e301c00a8b5323f62b9200ac00910ca26444568c0b000a1de4366800100722c8457585b5002a0e5446d8b4d0b9234843579039019e1234181830515aa107491788c100ee068455e815b0aba18c42a6852b0e26125a01cc00510ca263c60389911816000400780150cca510a00ac5b5002a0022007d1fb15b500363bc922f0a72143c03a82330e5a2302002c00516a600340078af90072506c0388052807326d462e8b5f0fa9003e0068009001e01ac00d400f87860034002800116362d4c4fc80090ef22ca4024866b168e003c7a58acf0faa32c489d8991131e266426e84db18da301c412953d20be22fc4208ab71126011c41d8283048224e2007d22f0a1e372c0998a9c801b00145a994a715ca103c5b18991131e266c6038b891056322c0068af919c6315c906830d1dc614c441e80130e2207ac450805c801b001400488230ef25c4c073831e800b002400686a50d5e001401f800f00d6398ca92400f807e001400686af001e00240398b4d15ee502403689b50366317456687d5007254ea039c7c70d4a1de47bd8e63008712947a589c6807f00142fa800c800b003435787c90f8e0024021800516f200fc5758b4d072a2d8c0338991131e14245c48c1d023500fe0028043001a1abc0078009007e3d2c3ea8991131e22ac6038ce31e3e1cbc32f8067159a3c3c1fc8af680cf1de47bd971302fa249c033403f96f2179c35b86af0f920e443ea8991131e302c4558c071712338c62b87930e5e04d457189f51e1e2bdc906803f014a4a12002c00d0d5e1f1c00780090ef200147a587d51322302c039802d169901ce0048779001e00343e380051e961f544cd882b131e2e24603899118da302c07c86b70d5e1f24016944315c62b34a4b920d0cde113c53e82a71271010e00686af001e00243bc804315d62d3459783951ef612941944043801a003c004877900863dec25288650f8e264460585c8805b1f1c00ac7791b8d00169178b610a72143c0028d20801b00240068015005a01ac00d93a9002a0024006802d00d642ec00080630936197c6e58aa2805b0054007800d005a0182002c00500e900b659780090d72012473181271e9645c200ac00d001200b403580710036014c00a401ba1760c8461086bd07b2060400d81550c46115498b401b8fd6006a038c00900d60004731846700e2018c32f945f136a3174a9d87d480c7398c1ec846721761de4303860103e2143401286e70696) (ReplayFast.packedGroup 6 0x400781ef0b6a105c332800d0632107400c891b1282172c6f380cf1b16079a007c00f059a0024000800f164216d400287690faa264460585c9094a005400bc6bb0dbd00560078f30802719942da8991131e266434b8c0b115a301c4f188251106172431589350cee122c652400f801e0eac00480050e42000455685b50cca004c21c8d9d00d200fc4d985550a0e22b4315848b0aea14bc5c385a6802719942da8013136a26cc4dc8e2f115a209444185cb0b9218ac85c84070d36122c4758452802719942da8679185224d43f9807308e6004c2c080ea802319942da898f0d2e301c00a400f801a0024002872100021f544c78c070cf2005c4c78c07132222b41968665185236742188aef189a056c6e58cb30de22a4a006c009000200343668011076a003c148841703de08740f6866523f616d41828e2d16ca349c4d9888b0a2207fc456862b2172124c05b81bb1036217408b400f80220ed4002800d0012000400d8011000a00243908001076a1f544c78c07001e19e400bc5b50cca278c6ce80728023001400686bb001200041968391002e105c0f782f1043a0a5c33291fb0b6a26d44d989b9117a22b4412862b1bce148c89e879b0f3e0d140d88010802f001400683910012000400b801b964216d43ea899118160dd42e44017802e001400683c30251005e002839100121c8400087d5131e301c00786790b6a199400ac07313c5003600480050ed2000400b800d002a105c0f781cf043a19946ce85b504e600744d94015805600541e180390b6a0e5457087090cca367457189b30f361b04456801a802f005c20b81ef039e08740f691fb0cca16d44d98d27003b22b435282bf00373f64315401780560ed400ac7210cca1f544c78c07001e52f42da87090d2e278a006c00900020cb4006841703de0bc410e85bf0cca16d48fd841d063626d44d989b91c5e22b4412862d1bce056c6268d8f08d606c42e58011019e0e1c1aa4011936a22f471789b30b6a12fc2e5807104ca054a006c009001a2de457f8ad713e630a2006c009000a1da4000841d245e0c6c0068b2115d616d41ca8d21019e2304aa383f3179a06840af855c801b0e44006800514da2ffca5e870900890036015866500130014004800d1976005c35d876901ea13dcb428f7e801b001400480150252009c0028009002a04a40298f4b1d0e2de4002800115fe2b5c4ee8aef16c6263c6038b8922b60d94645823d001a2bdc388875f19a22d8c4cd882b0cde19c45048024801b1e6cb0d4009800a000400881ef039e002400681ed003a058c00b85bf07f20c1c20b84390e42006c0ea87f70d4e26d44d989bb1c5e22cc43b88ab1056049415383390b720e0a00ec011082e001400480170b7e10e400081ef001a07b481281e7039e197c1d38fb70c22083c0d3801b802e00d42df400d8022073c0028099001300440e7800103de105c00287690e420bc410e800903da0ed4182800d002a16fc1fc87f7017626d44d989bb04e222cc455882b0462026c7f482a71d561234b2c4015800a1da401680050ed2030c95d8ccd0036005462c8295037a4dca00ad2bb07e20a3c00e87ec801b004410e800903da0c141da82f1039e00040f784170522001432f866f0ce2003400a81d50d4e006c2df83bb07f2010446688e1136a0f3c23e8e4905aa0a7c52489cc80371da406192bb003e0f8c14784f71111005600d802680130e44004400d8cbe04da004c011082e001400685bf039e00240ea86a706fa0874178800103de0a4439080150fee09cc4da89b3137226ec2db85b9117a22ac412882b17323e1c3af9083049220644368895007642541e68280802b004420b8005001a16fc0e7800903aa1a9c1be832d043a0bc400081ef05221da4390865f0cde19c409b95570a7201d414e8041119a23844a289b5002a112c353883d117e21344358893106212ccb2f85b9141205a42d083d71176428c4a78c0b0dae24b4aca9212808322f443b8a091731004601580050022005c02084392816011c056404180821ba4953404180820014008801700863d2c3ea8991131e31b44558c07008e2b3457b83f900963c72023c7690f36077c6954043800a004400b810d15ee0bcc39087d5131e266c603882b1e3a392462b844d26ae004c1688f09090607ac24d8a9a80830014008801700022c5c577808d006b043402940178ed2030c00b802d8a1e05ea00bcbe306424aec1f783f308ae0a3c00b807509fa14e40b8401f826e14fc00ec53900e90046008802a802b07a41fe847e802300143908001002a007400f8b7926ea3d2c74387d5131e2e246038991115631b407c8ce3241a315c0088797117e08bc44986eb012e232c55f8a0906c500963378671106e021442e88a900ba07ac7c68d20803f001400e80151e961f544c78c0700ca1da43fa87f70f12197c0ef819d02aa14e42878075035a4aec14781bc803b00547a587d5133620ac4c78b89180e001439086e900362de47438f4b19c6483450c8ee305a22b5cac98abe803700143b4879b0d821d2427981df0186274c0ce81ad063e4aec1f78c590a72055200ac009000a00345bc872100220e644c8898f180e3c7c0048005001a2de43908011045e338c3b4865f026e555c29c8075053a5a74338866f1b4a20f4450866b072a2d8c388898f13360bf45c4882b0906))) (q (q (ReplayFast.packedGroup 6 0x470400740459406003a021c0fd001d00fe07d800e805f0c6400740298636003a012c3b3001d005e00b801b00620144008803d16c2457a00fc9910052002a008c01f2a76004400f801b005e2d8400e92b1004a024401f801307a61e8c3ee8f81134e134466490c0807f003c00f802f16c2119c18c802500360e1c75791bf2b2e01fc1fb87e1134e332401f8027801e0c64013403f801e007c1c3801b005e2d8400e92b10632024491991ca807739f44d3402f85fe003c00f801b16c20c641c392a7023a009e023842f08c215fa012c3ab0045007e00d802f004e009401f801f0faa263c66286b901221e8c36786fc804f00bc01d80270e36008a01dc01f007e1ae400d802f09d601f438187d5047a263c5c4803a807f00bc00b40398022003c3a98086806f024400d402f801e007c00d8031005e457c3a9807b00a100be008801f00360f4c8af402d801e03ec30b8922803f013c00f87d50e22264480f8aa8803f34ec01f401d8d26003a00ac0f113c9004eb7796ea80230cb4007c01b0262003c00d813101220054008801d0f463e042688013040e146c01a4013802a007435c801b00620044001826d0262004c0488ba5005a079c107803505d60a4400f8b7d143e07ac35b86b5135a036c0698e2b123e204441585a51aae20c2016c139002a007435c801b174a179c20d823d0f463e04008803505d600c4001826d0262004c148809116fa287c4d38e2b117a086c016821d00be44bc1b381ef038202bc7c68b771ff224f442c402d8d72060c7dc80c0803b004401a82eb003600c4001826d0262004c04881d50d5e007410385bb0859007600d8031002209b40ea86af000604c40098091002a007400fc1e7006a0bac14887dd0b0e287c0f589ab135a07bc06780db1c562dc4412882b000e12146ab820f059e36dc34e85a50685007600d8031002209b40ea86af006a0bac00181310026024400a8587143e07bc067801d0c1a2d6c2f084c90982010c06a806f1a2a0684029804a8023006c0988091002a01743d18f8109a200443ea898f198a34fc86080248023005400d805d083608f435c87a3026202445d2888d1cca00443ea8991131e302c5c4801f005e3ab40168a830ad229e415e803b00ea042412a8044803f005400d87a31cca1ae45e3946e8023005402e86b900362e943d18f81026200c404886cd00b200e43ea8991131e26646368b89198a209400f803700be00b496380d90021007e35c803d0306007c7dc8d410436030202fc01500361e8c7c088fb1cca1ae45d2860d013e024c688929301de0c0202ec04f00b3006c69f813080a70c7c7348e5a809f00ac3888022803b131c00e404b806a1f8c4d08bfd135225ac2df821d0522075435783af07160edc2e185c1088a2054024c27d07aa18a439a4047983a4b9a00cc01903dd0116079816e803b18342c78a0f2cd9005600e8035003602440f681cf052200542e2803100060db400981fd1fce26b42e185c110560bac50f8e2b044e08a411089e110222294426804f2445000600080a0808700042b140418002063201fc001216500f600080be80770004486403980022d4201bc00115d100d60008212805f0004550402d80022c7a015c0011695009e0008b0e804b0004596402380022aea00fc00115f9007600b801b1a7600c40fe401b8002085200ac001002a084c0f681ef031a000c1b6801b0122004c5bb401b802a073c30a8001002a084c0f681ef19a6269c717920503ce0bac0e7853d0033000420b8213074e061410340159e96000400a8b431a7e2b2a00ac01503ea1f544c88c3519a6000438a8b0e802b3d2c00a8e37002f00040a04015800204c45698acb15aa457c028846d0e120254563401380020c1c122400d8b82170c40a88e307d60034317400190120002002cb1b000a2b6a008c305080e302c7568be90b6a3ed446d88cb102a206409e885910da045c6c190ed001a01c2007c39d07d1003633182a480130c6c15a8100800b0e543ea899b10562664412898f198a26444568c5d13ca2fbc58988db0cc224748608e3d006e32cc34d862b022215dc29583eb102a206c45f827f0da60ab413a886f05ee21c41fd8166800300040028009001a003c00881ef082e199400981cf002e19946ce80150b7d005e2da89b5136638bc45685c90c5612942918776802b1aec3b487f30fee1e2421880150035004e20b81ed05221c8400980270cca0f0c1908019136626e4011801680330f0c2da86650cf224d43fb801711be250c802869d0d36062c23a876100be00bc48d801908e60aa200bcc0b208a0072009c5b50cca2ea448d8c070cf21c2c4f14011801e3d2c0068009000a1da400087d51322302c0088b210b6a172425280171e961f544c88c0b16422b542da85c9258e03644cc8825080e28146368b45145a350457f8013003b302c2da85c9095643ec54080708027197c0d7803d27050046000800f1e961f544c78c07001a002400287690e42004435d866518521fcc2188789002a006c009806a80370c8402c8156802b1aec757812080233d2c3ea898f180e367439080110509003e002800f002a04a2007c00f039e0024000800f03de16d420b8665065a001439080150b7e367403489b5136626e425f8e2f115a20942e585c91eae42e43158de7095602c42ba852f01c6215448540158012) (ReplayFast.packedGroup 5 0x18a006c0050016006c0068009006200f42df81b513562094003400d803608e40004009800a0044005801b012200c4136800306da002401e821d0fba26844d6889f10560a5c1c8800d02060644188830f0a5214ac40a827f19220fac20881e916e1003600480290002015c033804b0fa215ac36184cc8013002c002801b00620db40018091039e000414b800906fa040c02b808e801300fc01780250afa0112000c0050016006c018800304da02440ea80c70d9a000410383a70b764824494894321c6083c003802d03de1f74665902b0d06269c2958e2f097636ba003c005074e02a2000c00b000a004400d809103aa00c41368003000207bc3ee85b5134e26a44d589ad1c5e25ac412882b075e001c006829707221c4c00981e7001207ac3fc83f7008e1a8c242854d05f608fa009c00500360244018826d00060004003800d043a07bc2f380c703aa083c00986110cbe32b2003c0050016006c01880030122075413680010fba26a44b583af135a20ac4d588251342227c5fe81ef0b6a031c357803d003a16fc14b81e707fe0ea4359899d03d6101c5b882fb00290006002801b018e0244018800303aa00040f38017043a007c2df805f052e018400382dc803f002c93f9164802f0014005801103d6180c00d809103aa00c413686af000600f42df829722ca0ffc4d489a1135a25ac5fe889f10560ebc84f86b3133a06e442082fb002a1f2c02489e0802b00440028015002e14ac5268161108a0f54068861e802f18c41e58734802b001418a83130792015429586308027002c00886af16ee0c4418785b50fba26a44b583af135620944d0889f134e256c66584b70a56205447b8a2909be1e3c12586f2801b00140058011043a07543ee89a912d60ebc4d0889f17fa1abc2df837d07160ffc219904f079e058413b827d04f60032008c0050521002e01a8005800a005c00880292e250016027801100360014018803d0016002461996a480170014008801b006200f479a92a70052002c0348c330fa9002e0218061193e014a002c005002200a400b80230e225c4c01540058022006c018803d16c202443f78139003e1f544c88c0b0026005400580048027007c0088017003600c401e803f0026106c5f58a8317020142009c017005a004a00fc011003600c401e801716c2007c01c915e803f004400b801b005200cc018803d16c2024409c86ed0faa007c963400f82a2003a004c009001d00ce019800e80d3043c0074067a662003a000c001001d019621b800e80c70e2400740619186003a02fcd37001d0176726800e80b3367c00740539902003a028d3c1001d012e996800e808f)) (q (ReplayFast.packedGroup 3 0x64408983771fe9003e0058005006e00240f7804100061f744d38e2f00b6033c0e78007043a47f420b800d041e000402b8ba50f9e1b140314007801600140048037001e001c15081ef00761f72006c005001607bc3ee8c8f1751001e007801300161f744d089ab180e20940048001000e00340128065004d004e0028001005e00dc004901b09d6079c6d3804d0cbe0dbc4c6812a801f00140208002801b001420b8207074e11dc00c40098002002400d80910f4600e47c084d1001a0174b89400d800a002c10383a724323b62004c0010012008436280590fa100260058005001a002410e800103ce0b8c2df8029001e) (ReplayFast.packedGroup 2 0xb000a001c00481ef0002010400187dd134e332400d87a31f0213440068207074e3fd2006c0010036001c3d18e6500b25c4a003c00b000a0044003821d001207bc01b81cf00021ba4020800306da1f7400691fd134e268420b8cc9113e003c10383a70206)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458313 : (runProg 6 (evenMask 217) (s2458313,get4 s2458313 0) p2458313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h52 h58 h59 h61 h84 h105 h120 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458313 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3246 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z809 1),Z3935,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1486,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u7 Z295 7),Z3498,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z4011,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R u32 Z1611 32) u64 64),Z2419⟩,⟨⟨Z469,Z3660,Z469,Z469⟩,⟨(R (R Z1210 u84 84) u96 96),Z4102,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,Z1800,(R Z2643 u116 116)⟩,⟨⟨Z625,Z3830,Z625,Z625⟩,(R Z1372 u123 123),(R u7 Z1974 7),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3328,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z854,Z3951,Z854,Z854⟩,Z1517,(R Z2272 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3545,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1063 6),Z4030,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1685 65),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z506,Z3712,Z506,Z506⟩,⟨(R u121 Z1255 121),Z4122,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1851 u116 116),Z2700⟩,⟨⟨(R u70 Z668 70),Z3873,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1388 32),(R u48 Z2013 48),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3385,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3973,Z902,Z902⟩,(R u32 Z1543 32),(R Z2326 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3578,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z4049,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1727,(R u121 Z2525 121)⟩,⟨⟨(R Z552 u44 44),Z3758,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1295 u58 58),Z4150,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1895,Z2738⟩,⟨⟨(R u7 Z703 7),Z3897,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1427 u84 84) u96 96),(R u57 Z2081 57),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3433,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z3991,Z957,Z957⟩,Z1579,(R u48 Z2383 48)⟩,⟨⟨Z440,Z3616,Z440,Z440⟩,⟨(R u71 Z1142 71),Z4070,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1769,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z590,Z3794,Z590,Z590⟩,Z1343,(R u70 Z1940 70),Z2771⟩,⟨⟨(R u32 Z745 32),Z3915,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1462,(R (R Z2167 u105 105) u122 122),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R u120 Z3292 120) 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),Z3939,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1492 32),Z2251⟩,⟨⟨(R u71 Z302 71),Z3509,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,(R Z4015 u84 84),Z1034,Z1034⟩,(R u1 Z1644 1),Z2424⟩,⟨⟨Z477,Z3666,Z477,Z477⟩,⟨(R u57 Z1225 57),Z4107,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1821 u44 44),(R u52 Z2649 52)⟩,⟨⟨(R Z631 u69 69),Z3840,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1376 32),(R u71 Z1988 71),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3337,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z863,Z3957,Z863,Z863⟩,(R Z1529 u96 96),Z2294⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3550,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1071 6),(R Z4034 u84 84),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1698,(R u57 Z2493 57)⟩,⟨⟨Z513,Z3718,Z513,Z513⟩,⟨(R u121 Z1261 121),Z4127,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1866,Z2706⟩,⟨⟨(R u70 Z676 70),Z3877,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1392 32),Z2038,(R u120 Z2840 120)⟩⟩,⟨⟨⟨Z141,Z3405,Z141,Z141⟩,⟨Z913,Z3977,Z913,Z913⟩,Z1547,Z2361⟩,⟨⟨(R u65 Z408 65),Z3589,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1110,Z4054,Z1110,Z1110⟩,Z1736,(R u121 Z2532 121)⟩,⟨⟨Z561,Z3763,Z561,Z561⟩,⟨Z1303,Z4155,Z1303,Z1303⟩,(R Z1903 u69 69),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3901,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1440,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3441,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u52 Z964 52),Z3995,(R u52 Z964 52),(R u52 Z964 52)⟩,(R Z1584 u96 96),(R u48 Z2387 48)⟩,⟨⟨Z447,Z3620,Z447,Z447⟩,⟨(R u71 Z1150 71),Z4075,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1778,Z2594⟩,⟨⟨(R Z602 u5 5),Z3805,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1347 u59 59),(R u70 Z1947 70),(R u120 Z2781 120)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3919,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1471,Z2185,(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z832 65),Z3943,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1497 32),Z2258⟩,⟨⟨(R u71 Z310 71),Z3517,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z4020,Z1041,Z1041⟩,(R u1 Z1656 1),(R Z2430 u112 112)⟩,⟨⟨Z490,Z3690,Z490,Z490⟩,⟨(R u57 Z1232 57),Z4112,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1830,(R u52 Z2656 52)⟩,⟨⟨(R u6 Z641 6),Z3859,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1380 32),(R u71 Z1997 71),Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3372,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3961,Z880,Z880⟩,Z1534,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u1 Z373 1),Z3564,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),(R Z4039 u84 84),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1707,(R u57 Z2502 57)⟩,⟨⟨Z522,Z3724,Z522,Z522⟩,⟨Z1272,Z4133,Z1272,Z1272⟩,Z1880,(R Z2721 u61 61)⟩,⟨⟨Z686,Z3881,Z686,Z686⟩,Z1399,(R Z2059 u112 112),Z2845⟩⟩,⟨⟨⟨Z189,Z3415,Z189,Z189⟩,⟨Z935,(R Z3981 u84 84),Z935,Z935⟩,Z1553,Z2372⟩,⟨⟨Z422,Z3595,Z422,Z422⟩,⟨(R u7 Z1120 7),Z4060,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,(R u52 Z2554 52)⟩,⟨⟨Z575,Z3778,Z575,Z575⟩,⟨Z1312,Z4160,Z1312,Z1312⟩,(R u6 Z1912 6),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z726 71),(R Z3905 u84 84),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1451 u61 61),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3452,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z4001,Z1004,Z1004⟩,(R u32 Z1590 32),(R u48 Z2392 48)⟩,⟨⟨Z453,Z3635,Z453,Z453⟩,⟨(R u71 Z1156 71),Z4080,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1786,Z2607⟩,⟨⟨Z609,Z3811,Z609,Z609⟩,Z1354,Z1952,Z2785⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3925,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1478 u125 125),(R (R Z2193 u44 44) u59 59),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z840,Z3947,Z840,Z840⟩,Z1512,Z2265⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3524,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z4025,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1673 65),(R u48 Z2444 48)⟩,⟨⟨Z500,Z3696,Z500,Z500⟩,⟨(R u121 Z1246 121),Z4117,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1847,(R u52 Z2663 52)⟩,⟨⟨(R Z656 u46 46),Z3863,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1384,(R u71 Z2003 71),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3378,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z895 u84 84),Z3967,(R Z895 u84 84),(R Z895 u84 84)⟩,(R u32 Z1538 32),Z2311⟩,⟨⟨(R u1 Z382 1),Z3572,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1091 70),(R Z4045 u84 84),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1721,(R u121 Z2516 121)⟩,⟨⟨Z527,Z3739,Z527,Z527⟩,⟨(R Z1291 u58 58),Z4138,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1886,Z2729⟩,⟨⟨(R u7 Z695 7),Z3885,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1417,(R u57 Z2074 57),Z2850⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3424,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z945 u84 84),Z3985,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1573,(R Z2378 u112 112)⟩,⟨⟨Z431,Z3610,Z431,Z431⟩,⟨(R u7 Z1129 7),Z4065,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1757,Z2573⟩,⟨⟨Z579,Z3786,Z579,Z579⟩,⟨(R Z1320 u122 122),Z4167,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1924 6),Z2760⟩,⟨⟨(R u71 Z732 71),Z3909,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1456,Z2161,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3483,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1017,Z4005,Z1017,Z1017⟩,(R u32 Z1601 32),Z2398⟩,⟨⟨Z460,Z3645,Z460,Z460⟩,⟨(R u32 Z1168 32),Z4085,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1796,Z2636⟩,⟨⟨Z616,Z3820,Z616,Z616⟩,Z1362,(R u7 Z1967 7),(R u120 Z2790 120)⟩,⟨⟨(R u1 Z798 1),Z3929,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1482 32),Z2201,(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3247 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z811 1),Z3936,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1487,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u7 Z296 7),Z3501,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1028 u5 5),Z4012,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R u32 Z1612 32) u64 64),Z2420⟩,⟨⟨Z472,Z3661,Z472,Z472⟩,⟨Z1216,Z4103,Z1216,Z1216⟩,(R u52 Z1802 52),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3833,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1373 u123 123),(R u7 Z1976 7),Z2796⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3331,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z856,Z3952,Z856,Z856⟩,Z1525,(R Z2274 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3546,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1065 6),Z4031,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1687 u105 105),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z507,Z3713,Z507,Z507⟩,⟨(R u121 Z1257 121),Z4123,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1852,Z2701⟩,⟨⟨(R u70 Z670 70),Z3874,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,(R u48 Z2016 48),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3386,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z903,Z3974,Z903,Z903⟩,(R u32 Z1544 32),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3579,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z4051,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1730,(R u121 Z2528 121)⟩,⟨⟨(R Z553 u44 44),Z3759,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1297,Z4151,Z1297,Z1297⟩,(R Z1900 u69 69),Z2739⟩,⟨⟨(R u7 Z704 7),Z3898,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,(R u57 Z2083 57),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3434,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u52 Z958 52),Z3992,(R u52 Z958 52),(R u52 Z958 52)⟩,(R Z1581 u96 96),(R u48 Z2384 48)⟩,⟨⟨Z442,Z3617,Z442,Z442⟩,⟨(R u71 Z1144 71),Z4071,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1774,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z596,Z3800,Z596,Z596⟩,(R Z1344 u59 59),(R u70 Z1941 70),(R Z2776 u56 56)⟩,⟨⟨(R u48 Z746 48),Z3916,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1465,(R (R Z2168 u105 105) u122 122),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R u120 Z3295 120) 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z826 65),Z3940,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1493 32),Z2252⟩,⟨⟨(R u71 Z303 71),Z3510,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,Z4016,Z1035,Z1035⟩,(R u1 Z1647 1),Z2425⟩,⟨⟨Z478,Z3670,Z478,Z478⟩,⟨(R u57 Z1226 57),Z4108,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1826,(R u52 Z2650 52)⟩,⟨⟨Z633,Z3841,Z633,Z633⟩,Z1377,(R u71 Z1991 71),Z2817⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3339,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z868,Z3958,Z868,Z868⟩,(R Z1530 u96 96),(R (R Z2297 u46 46) u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3557,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1073 6),(R Z4036 u84 84),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1701,(R u57 Z2496 57)⟩,⟨⟨Z516,Z3719,Z516,Z516⟩,⟨Z1263,Z4129,Z1263,Z1263⟩,Z1869,Z2710⟩,⟨⟨(R u70 Z677 70),Z3878,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1393 32),(R u120 Z2040 120),(R u120 Z2841 120)⟩⟩,⟨⟨⟨Z161,Z3410,Z161,Z161⟩,⟨Z916,Z3978,Z916,Z916⟩,Z1549,Z2362⟩,⟨⟨(R u65 Z411 65),Z3591,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1113 7),Z4056,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1741,Z2537⟩,⟨⟨Z563,Z3764,Z563,Z563⟩,⟨Z1306,Z4156,Z1306,Z1306⟩,(R Z1904 u69 69),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3902,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1442,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3443,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u52 Z967 52),Z3996,(R u52 Z967 52),(R u52 Z967 52)⟩,(R Z1585 u96 96),(R u48 Z2388 48)⟩,⟨⟨Z448,Z3623,Z448,Z448⟩,⟨(R u71 Z1152 71),Z4076,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1780,(R u52 Z2595 52)⟩,⟨⟨(R Z604 u5 5),Z3806,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1348 u59 59),(R u70 Z1949 70),(R u120 Z2782 120)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3920,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1475,Z2188,(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z834 65),Z3944,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1499,Z2259⟩,⟨⟨(R u71 Z311 71),Z3519,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z4021,Z1043,Z1043⟩,(R u1 Z1659 1),(R Z2431 u112 112)⟩,⟨⟨Z493,Z3691,Z493,Z493⟩,⟨(R u57 Z1234 57),Z4113,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1836,(R u52 Z2657 52)⟩,⟨⟨(R u6 Z644 6),Z3860,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1381 32),(R u71 Z1999 71),Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3373,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3962,Z889,Z889⟩,(R u32 Z1535 32),(R Z2302 u61 61)⟩,⟨⟨(R u1 Z376 1),Z3566,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1079,(R Z4041 u84 84),Z1079,Z1079⟩,Z1710,(R u57 Z2503 57)⟩,⟨⟨Z524,Z3733,Z524,Z524⟩,⟨Z1274,Z4134,Z1274,Z1274⟩,Z1881,(R Z2722 u61 61)⟩,⟨⟨(R u7 Z688 7),Z3882,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1404,(R u57 Z2067 57),Z2846⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3417,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z937,(R Z3982 u84 84),Z937,Z937⟩,Z1560,Z2374⟩,⟨⟨Z424,Z3596,Z424,Z424⟩,⟨(R u7 Z1122 7),Z4061,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1748,(R u52 Z2557 52)⟩,⟨⟨Z576,Z3780,Z576,Z576⟩,⟨(R Z1317 u122 122),Z4161,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1915 6),Z2753⟩,⟨⟨(R u71 Z727 71),(R Z3906 u84 84),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1452 u61 61),Z2154,Z3052⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3454,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1006,Z4002,Z1006,Z1006⟩,(R u32 Z1593 32),Z2394⟩,⟨⟨Z454,Z3641,Z454,Z454⟩,⟨Z1158,Z4081,Z1158,Z1158⟩,Z1789,(R Z2620 u59 59)⟩,⟨⟨Z610,Z3813,Z610,Z610⟩,Z1356,Z1958,Z2786⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3926,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1479 u125 125),(R (R Z2194 u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3323,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z3948,Z845,Z845⟩,Z1513,Z2269⟩,⟨⟨Z315,Z3530,Z315,Z315⟩,⟨(R Z1053 u69 69),Z4026,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1676 65),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z501,Z3707,Z501,Z501⟩,⟨(R u121 Z1249 121),Z4118,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1848 u116 116),(R u52 Z2667 52)⟩,⟨⟨(R u70 Z661 70),Z3864,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1385,(R u71 Z2004 71),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3380,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z896,Z3968,Z896,Z896⟩,(R u32 Z1539 32),Z2317⟩,⟨⟨(R u1 Z383 1),Z3574,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1093 70),(R Z4046 u84 84),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1722,(R u121 Z2519 121)⟩,⟨⟨Z528,Z3741,Z528,Z528⟩,⟨(R Z1292 u58 58),Z4139,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1889,Z2730⟩,⟨⟨(R u7 Z697 7),Z3886,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1422 u84 84) u96 96),(R u57 Z2076 57),Z2858⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3425,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z947 u84 84),Z3986,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1575,(R Z2379 u112 112)⟩,⟨⟨Z433,Z3613,Z433,Z433⟩,⟨(R u7 Z1130 7),Z4066,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1760,Z2577⟩,⟨⟨Z580,Z3787,Z580,Z580⟩,(R Z1321 u122 122),(R Z1926 u46 46),Z2761⟩,⟨⟨Z735,Z3910,Z735,Z735⟩,Z1457,(R (R Z2164 u105 105) u122 122),Z3158⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3486,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,Z4006,Z1019,Z1019⟩,(R u32 Z1608 32),Z2399⟩,⟨⟨Z463,Z3651,Z463,Z463⟩,⟨(R u32 Z1174 32),Z4087,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1797,Z2639⟩,⟨⟨Z618,Z3823,Z618,Z618⟩,Z1365,(R u7 Z1968 7),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z804 1),Z3930,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1483 32),Z2203,(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3263 u123 123) u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z814,Z3937,Z814,Z814⟩,Z1488,(R Z2221 u123 123)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3505,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1031,Z4013,Z1031,Z1031⟩,(R (R u32 Z1613 32) u64 64),Z2421⟩,⟨⟨Z473,Z3663,Z473,Z473⟩,⟨(R u57 Z1220 57),Z4104,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u52 Z1805 52),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R Z628 u69 69),Z3835,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1374 u123 123),(R u7 Z1977 7),Z2797⟩⟩,⟨⟨⟨Z35,Z3333,Z35,Z35⟩,⟨Z858,Z3955,Z858,Z858⟩,Z1526,(R Z2275 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3547,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1067 6),(R Z4032 u84 84),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1693,Z2488⟩,⟨⟨Z510,Z3715,Z510,Z510⟩,⟨(R u121 Z1258 121),Z4125,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1860,Z2703⟩,⟨⟨(R u70 Z673 70),Z3875,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,(R u48 Z2022 48),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3388,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z3975,Z905,Z905⟩,Z1545,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z402 65),Z3582,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1103 70),Z4052,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1731,(R u121 Z2529 121)⟩,⟨⟨Z556,Z3760,Z556,Z556⟩,⟨Z1298,Z4152,Z1298,Z1298⟩,(R Z1901 u69 69),Z2742⟩,⟨⟨(R u7 Z706 7),Z3899,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1433,Z2117,(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3437,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u52 Z960 52),Z3993,(R u52 Z960 52),(R u52 Z960 52)⟩,(R Z1582 u96 96),(R u48 Z2385 48)⟩,⟨⟨Z443,Z3618,Z443,Z443⟩,⟨(R u71 Z1146 71),Z4072,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1775,(R Z2592 u122 122)⟩,⟨⟨Z599,Z3801,Z599,Z599⟩,(R Z1345 u59 59),(R u70 Z1944 70),(R Z2779 u56 56)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3917,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1466,(R Z2169 u122 122),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 (R u120 Z3301 120) 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z828 65),Z3941,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1494 32),Z2253⟩,⟨⟨(R u71 Z308 71),Z3512,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z4017,Z1037,Z1037⟩,(R u1 Z1650 1),Z2427⟩,⟨⟨Z481,Z3675,Z481,Z481⟩,⟨(R u57 Z1229 57),Z4110,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1827,(R u52 Z2651 52)⟩,⟨⟨(R u6 Z635 6),Z3854,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1378,(R u71 Z1993 71),Z2818⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3341,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3959,Z876,Z876⟩,(R Z1531 u96 96),(R (R Z2299 u46 46) u61 61)⟩,⟨⟨Z368,Z3559,Z368,Z368⟩,⟨(R u6 Z1074 6),(R Z4037 u84 84),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1704,(R u57 Z2497 57)⟩,⟨⟨Z519,Z3721,Z519,Z519⟩,⟨Z1269,Z4130,Z1269,Z1269⟩,(R Z1874 u5 5),Z2712⟩,⟨⟨(R u70 Z679 70),Z3879,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1394 32),(R u120 Z2043 120),Z2843⟩⟩,⟨⟨⟨Z163,Z3412,Z163,Z163⟩,⟨Z921,Z3979,Z921,Z921⟩,Z1550,Z2363⟩,⟨⟨(R Z417 u105 105),Z3593,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1116 7),Z4057,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1742,Z2541⟩,⟨⟨Z569,Z3775,Z569,Z569⟩,⟨Z1307,Z4157,Z1307,Z1307⟩,Z1905,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3903,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1449,(R (R Z2141 u44 44) u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3445,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u52 Z970 52),Z3997,(R u52 Z970 52),(R u52 Z970 52)⟩,(R u32 Z1588 32),(R u48 Z2389 48)⟩,⟨⟨Z450,Z3632,Z450,Z450⟩,⟨(R u71 Z1153 71),Z4078,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1783,(R u52 Z2600 52)⟩,⟨⟨(R Z606 u5 5),Z3809,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1349,(R u70 Z1950 70),(R u120 Z2783 120)⟩,⟨⟨Z766,Z3921,Z766,Z766⟩,(R Z1476 u125 125),(R (R Z2191 u44 44) u59 59),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z835 65),(R Z3945 u84 84),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1500,Z2263⟩,⟨⟨(R u71 Z312 71),Z3521,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,Z4022,Z1045,Z1045⟩,Z1661,(R Z2432 u112 112)⟩,⟨⟨Z495,Z3692,Z495,Z495⟩,⟨(R u57 Z1235 57),Z4114,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1838,(R u52 Z2661 52)⟩,⟨⟨(R u6 Z647 6),Z3861,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1382 32),(R u71 Z2000 71),Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3375,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z892 u84 84),Z3965,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u32 Z1536 32),Z2304⟩,⟨⟨(R u1 Z377 1),Z3569,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1086 70),(R Z4042 u84 84),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1715,(R u57 Z2505 57)⟩,⟨⟨Z525,Z3735,Z525,Z525⟩,⟨Z1275,Z4135,Z1275,Z1275⟩,Z1883,(R Z2725 u61 61)⟩,⟨⟨(R u7 Z691 7),Z3883,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1405,(R u57 Z2070 57),Z2847⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3420,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z939,Z3983,Z939,Z939⟩,Z1571,(R Z2376 u112 112)⟩,⟨⟨Z425,Z3598,Z425,Z425⟩,⟨(R u7 Z1126 7),Z4062,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1751,Z2560⟩,⟨⟨Z577,Z3782,Z577,Z577⟩,⟨(R Z1318 u122 122),Z4165,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1918 6),Z2758⟩,⟨⟨(R u71 Z729 71),Z3907,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1453 u61 61),Z2156,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3458,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1008,Z4003,Z1008,Z1008⟩,(R u32 Z1595 32),Z2395⟩,⟨⟨Z457,Z3642,Z457,Z457⟩,⟨Z1163,Z4083,Z1163,Z1163⟩,Z1794,Z2632⟩,⟨⟨Z612,Z3816,Z612,Z612⟩,Z1359,(R u7 Z1962 7),Z2787⟩,⟨⟨Z792,Z3927,Z792,Z792⟩,(R Z1480 u125 125),(R (R Z2195 u44 44) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3325,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z847,Z3949,Z847,Z847⟩,Z1514,(R Z2270 u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3531,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,Z4027,Z1057,Z1057⟩,(R u65 Z1679 65),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z503,Z3708,Z503,Z503⟩,⟨(R u121 Z1251 121),Z4120,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1849 u116 116),(R (R u52 Z2672 52) u56 56)⟩,⟨⟨(R u70 Z664 70),Z3866,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1386 32),Z2005,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3382,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z3969,Z898,Z898⟩,(R u32 Z1540 32),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z385 1),Z3575,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1095 70),(R Z4047 u84 84),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1724,(R u121 Z2522 121)⟩,⟨⟨(R Z550 u44 44),Z3756,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1293 u58 58),Z4147,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1890,Z2733⟩,⟨⟨(R u7 Z700 7),Z3895,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1423 u84 84) u96 96),(R u57 Z2078 57),(R u128 (R u120 Z2887 120) 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3427,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z948 u84 84),Z3987,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1576,(R Z2381 u112 112)⟩,⟨⟨Z434,Z3614,Z434,Z434⟩,⟨Z1132,Z4067,Z1132,Z1132⟩,Z1763,Z2586⟩,⟨⟨Z583,Z3789,Z583,Z583⟩,Z1322,(R u70 Z1935 70),Z2762⟩,⟨⟨Z739,Z3911,Z739,Z739⟩,Z1459,(R Z2165 u105 105),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3488,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1022,Z4009,Z1022,Z1022⟩,(R (R u32 Z1609 32) u64 64),Z2401⟩,⟨⟨Z466,Z3654,Z466,Z466⟩,⟨(R Z1186 u56 56),Z4088,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1798,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z619,Z3824,Z619,Z619⟩,(R Z1370 u123 123),(R u7 Z1971 7),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z806 1),Z3933,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1484 32),Z2214,(R (R Z3237 u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3291 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z821 65),Z3938,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 Z301 71),Z3508,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z4014,Z1032,Z1032⟩,Z1640,Z2422⟩,⟨⟨Z474,Z3665,Z474,Z474⟩,⟨(R u57 Z1223 57),Z4106,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u52 Z1811 52),(R Z2646 u123 123)⟩,⟨⟨(R Z630 u69 69),Z3837,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1375,(R u7 Z1978 7),Z2804⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3335,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z860,Z3956,Z860,Z860⟩,(R Z1528 u96 96),Z2276⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3548,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1069 6),(R Z4033 u84 84),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1695,(R u57 Z2490 57)⟩,⟨⟨Z512,Z3716,Z512,Z512⟩,⟨(R u121 Z1260 121),Z4126,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1864,Z2704⟩,⟨⟨(R u70 Z674 70),Z3876,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,(R Z2034 u56 56),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3390,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z3976,Z907,Z907⟩,Z1546,Z2360⟩,⟨⟨(R u65 Z405 65),Z3587,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z4053,Z1105,Z1105⟩,Z1733,(R u121 Z2531 121)⟩,⟨⟨Z557,Z3762,Z557,Z557⟩,⟨Z1301,Z4153,Z1301,Z1301⟩,(R Z1902 u69 69),Z2745⟩,⟨⟨(R u71 Z714 71),Z3900,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1434,Z2126,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3439,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z963,Z3994,Z963,Z963⟩,(R Z1583 u96 96),(R u48 Z2386 48)⟩,⟨⟨Z446,Z3619,Z446,Z446⟩,⟨(R u71 Z1148 71),Z4074,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1777,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z601 u5 5),Z3803,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1346 u59 59),(R u70 Z1946 70),(R u120 Z2780 120)⟩,⟨⟨(R u48 Z752 48),Z3918,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1468,Z2170,(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z3942,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1496 32),Z2257⟩,⟨⟨(R u71 Z309 71),Z3514,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,Z4018,Z1039,Z1039⟩,(R u1 Z1653 1),(R Z2429 u112 112)⟩,⟨⟨Z484,Z3689,Z484,Z484⟩,⟨(R u57 Z1231 57),Z4111,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1829,(R u52 Z2655 52)⟩,⟨⟨(R u6 Z638 6),Z3858,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1379,(R u71 Z1994 71),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3351,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3960,Z878,Z878⟩,(R Z1533 u96 96),(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u1 Z370 1),Z3563,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),(R Z4038 u84 84),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1705,(R u57 Z2499 57)⟩,⟨⟨Z521,Z3722,Z521,Z521⟩,⟨Z1271,Z4131,Z1271,Z1271⟩,(R Z1875 u5 5),Z2713⟩,⟨⟨Z682,Z3880,Z682,Z682⟩,Z1395,(R u120 Z2049 120),Z2844⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3413,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z924,Z3980,Z924,Z924⟩,Z1552,Z2365⟩,⟨⟨Z421,Z3594,Z421,Z421⟩,⟨(R u7 Z1118 7),Z4058,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1744,Z2547⟩,⟨⟨Z574,Z3776,Z574,Z574⟩,⟨Z1309,Z4159,Z1309,Z1309⟩,(R u6 Z1909 6),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z723 71),Z3904,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1450 u61 61),(R (R Z2142 u46 46) u58 58),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3446,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z972,Z3998,Z972,Z972⟩,(R u32 Z1589 32),(R u48 Z2390 48)⟩,⟨⟨Z451,Z3633,Z451,Z451⟩,⟨(R u71 Z1155 71),Z4079,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1784,Z2606⟩,⟨⟨Z607,Z3810,Z607,Z607⟩,Z1353,(R u70 Z1951 70),Z2784⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3922,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1477 u125 125),(R Z2192 u44 44),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z837 65),(R Z3946 u84 84),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1506,Z2264⟩,⟨⟨(R u71 Z313 71),Z3522,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z4023,Z1048,Z1048⟩,(R u65 Z1670 65),(R Z2433 u112 112)⟩,⟨⟨Z496,Z3694,Z496,Z496⟩,⟨Z1237,Z4116,Z1237,Z1237⟩,(R Z1846 u116 116),(R u52 Z2662 52)⟩,⟨⟨(R u6 Z650 6),Z3862,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1383,(R u71 Z2002 71),Z2824⟩⟩,⟨⟨⟨Z88,Z3376,Z88,Z88⟩,⟨(R Z894 u84 84),Z3966,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u32 Z1537 32),Z2306⟩,⟨⟨(R u1 Z379 1),Z3570,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1089 70),(R Z4043 u84 84),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1716,(R u57 Z2506 57)⟩,⟨⟨Z526,Z3737,Z526,Z526⟩,⟨Z1277,Z4137,Z1277,Z1277⟩,Z1884,(R Z2726 u61 61)⟩,⟨⟨(R u7 Z694 7),Z3884,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,(R u57 Z2072 57),Z2849⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3422,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z942,Z3984,Z942,Z942⟩,Z1572,(R Z2377 u112 112)⟩,⟨⟨Z427,Z3602,Z427,Z427⟩,⟨(R u7 Z1127 7),Z4063,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1754,(R Z2566 u58 58)⟩,⟨⟨Z578,Z3784,Z578,Z578⟩,⟨(R Z1319 u122 122),Z4166,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1921 6),Z2759⟩,⟨⟨(R u71 Z730 71),Z3908,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1454 u61 61),Z2158,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3477,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,Z4004,Z1013,Z1013⟩,(R u32 Z1599 32),Z2396⟩,⟨⟨Z459,Z3644,Z459,Z459⟩,⟨(R u32 Z1165 32),Z4084,(R u32 Z1165 32),(R u32 Z1165 32)⟩,Z1795,Z2633⟩,⟨⟨Z613,Z3817,Z613,Z613⟩,Z1360,(R u7 Z1965 7),Z2788⟩,⟨⟨(R u1 Z795 1),Z3928,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,(R Z2196 u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3327,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z849,Z3950,Z849,Z849⟩,Z1516,(R Z2271 u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3539,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1060 6),Z4029,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1682 65),(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨Z504,Z3710,Z504,Z504⟩,⟨(R u121 Z1252 121),Z4121,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1850 u116 116),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R u70 Z667 70),Z3868,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1387 32),Z2011,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3384,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z900,Z3970,Z900,Z900⟩,(R u32 Z1541 32),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z391,Z3577,Z391,Z391⟩,⟨(R u70 Z1097 70),Z4048,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1725,(R u121 Z2523 121)⟩,⟨⟨(R Z551 u44 44),Z3757,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1294 u58 58),Z4148,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1892,Z2736⟩,⟨⟨(R u7 Z701 7),Z3896,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1426 u84 84) u96 96),(R u57 Z2080 57),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3432,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z3988,Z952,Z952⟩,Z1578,Z2382⟩,⟨⟨Z437,Z3615,Z437,Z437⟩,⟨(R u71 Z1139 71),Z4068,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1768,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z587,Z3792,Z587,Z587⟩,Z1339,(R u70 Z1938 70),Z2770⟩,⟨⟨(R u32 Z742 32),Z3912,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1460,(R (R Z2166 u105 105) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3491,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1025 u5 5),Z4010,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R u32 Z1610 32) u64 64),Z2408⟩,⟨⟨Z468,Z3656,Z468,Z468⟩,⟨(R u120 Z1193 120),Z4089,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1799,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z622,Z3825,Z622,Z622⟩,(R Z1371 u123 123),(R u7 Z1973 7),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z808 1),Z3934,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1485 32),(R (R Z2217 u105 105) u123 123),(R u128 Z3245 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458313 ok2458313)
